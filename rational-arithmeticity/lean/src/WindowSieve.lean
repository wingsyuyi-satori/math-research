module

public import PrimeMoments
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Union

@[expose] public section

-- Source module MomentSieve
section

/-!
# A finite exceptional-conductor estimate from correlation bounds

A single primitive character at each exceptional conductor is enough.
The proof of the finite inequality does not require primitivity.
It requires the stated off-diagonal correlation bound for those rows.
-/

noncomputable section
namespace Route.Moment

open Finset
open scoped ComplexConjugate

def Exceptional {d : ℕ} (P : Finset ℕ) (χ : DirichletCharacter ℂ d) : Prop :=
  (P.card:ℝ) ≤ 2*‖∑ l ∈ P, χ l‖

def evaluate (χ : ∀ d, DirichletCharacter ℂ d) (d r : ℕ) : ℂ := χ d r

variable {P D : Finset ℕ} {x H V k : ℕ}

theorem diagonal (χ : ∀ d, DirichletCharacter ℂ d) (x k d : ℕ) :
    ‖Gram.pair (box x k) (evaluate χ) d d‖ ≤ ((x^k:ℕ):ℝ) := by
  unfold Gram.pair
  refine (norm_sum_le _ _).trans ?_
  rw [←box_card]
  calc
    _ ≤ ∑ _i ∈ box x k, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((χ d).norm_le_one i)).trans
        ((χ d).norm_le_one i)
    _ = _ := by simp

theorem row_lower (χ : ∀ d, DirichletCharacter ℂ d) (k d : ℕ)
    (hP : ∀ l ∈ P, 0 < l ∧ l ≤ x) (he : Exceptional P (χ d)) :
    ((P.card:ℝ)/2)^k ≤ ‖∑ i ∈ box x k,
      ((coeff P x k i:ℝ):ℂ)*evaluate χ d i‖ := by
  have h1 : evaluate χ d 1 = 1 := by simp [evaluate]
  have hf (l r : ℕ) : evaluate χ d (l*r) = evaluate χ d l * evaluate χ d r := by
    simp [evaluate]
  simp only [Complex.ofReal_natCast]
  rw [expansion hP (evaluate χ d) h1 hf,norm_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold Exceptional at he
  unfold evaluate
  linarith only [he]

theorem clear_halves {M N Z W : ℕ}
    (he : (M:ℝ)*(((N:ℝ)/2)^k)^2 ≤ (Z:ℝ)*W) :
    M*(N^k)^2 ≤ Z*(4^k*W) := by
  have hf : (N:ℝ)^k = 2^k*((N:ℝ)/2)^k := by
    rw [←mul_pow,mul_div_cancel₀ _ (by norm_num)]
  have hk : ((2:ℝ)^k)^2 = 4^k := by rw [←pow_mul,mul_comm k,pow_mul];norm_num
  have hc : (M:ℝ)*((N:ℝ)^k)^2 ≤ (Z:ℝ)*(4^k*W) := by
    rw [hf,mul_pow,hk,mul_left_comm,mul_left_comm (Z:ℝ)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  exact_mod_cast hc

theorem exceptional_card (hk : 0 < P.card)
    (hp : ∀ l ∈ P, l.Prime) (hl : ∀ l ∈ P, l ≤ x)
    (hx : x ≤ 2^H)
    (χ : ∀ d, DirichletCharacter ℂ d)
    (he : ∀ d ∈ D, Exceptional P (χ d))
    (hv : ∀ d ∈ D, ∀ e ∈ D, d ≠ e →
      ‖Gram.pair (box x k) (evaluate χ) d e‖ ≤ (V:ℝ)) :
    D.card * P.card^k ≤ (x^k + D.card * V) * ((4*H)^k * k.factorial) := by
  have ha := Gram.bound (Z:=((x^k:ℕ):ℝ)) (V:=(V:ℝ)) (by positivity) (by positivity)
    (fun d _ => diagonal χ x k d) hv (fun i => (coeff P x k i:ℝ))
    (U:=((P.card:ℝ)/2)^k) (by positivity)
    (fun d hd => row_lower χ k d (fun l hh => ⟨(hp l hh).pos,hl l hh⟩) (he d hd))
  have hi : D.card * (P.card^k)^2 ≤
      (x^k+D.card*V)*(4^k*∑ i ∈ box x k, (coeff P x k i)^2) := by
    apply clear_halves
    push_cast at ha ⊢
    exact ha
  apply le_of_mul_le_mul_right _ (pow_pos hk k)
  calc
    _ = D.card*(P.card^k)^2 := by ring
    _ ≤ _ := hi
    _ ≤ (x^k+D.card*V)*(4^k*((H^k*k.factorial)*P.card^k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (square_mass hp hl hx k))
    _ = _ := by rw [mul_pow]; ring

end Route.Moment
end
end

-- Source module MomentScale
section

/-!
# Integer conductor ranges and absorption of the off-diagonal term

Use the (i+1)-st moment for conductors up to (t^220)^(i+1).
The same estimates apply throughout this range. We count at most
one exceptional character for each conductor.
-/

namespace Route.Moment

set_option exponentiation.threshold 512

open Finset

variable {t i : ℕ} {P D : Finset ℕ}

theorem absorb {M N Z V A L : ℕ}
    (hn : 0 < N) (hz : 0 < Z) (hm : M*N ≤ (Z+M*V)*A)
    (hl : Z*A ≤ L*N) (hv : 2*L*V ≤ Z) : M ≤ 2*L := by
  have hu : M*Z ≤ Z*L+M*L*V := by
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = Z*(M*N) := by ring
      _ ≤ Z*((Z+M*V)*A) := Nat.mul_le_mul_left _ hm
      _ = (Z+M*V)*(Z*A) := by ring
      _ ≤ (Z+M*V)*(L*N) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  have h' : 2*(M*L*V) ≤ M*Z := by
    rw [show 2*(M*L*V) = M*(2*L*V) by ring]
    exact Nat.mul_le_mul_left M hv
  apply le_of_mul_le_mul_right _ hz
  rw [show 2*L*Z = 2*(Z*L) by ring]
  omega

theorem fac (j : ℕ) : (j+1).factorial ≤ (j+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ (j+1),pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))

theorem main_term (hi : i < t^104) (hN : 1320*t^329 ≤ P.card) :
    (t^330)^(i+1)*((4*(330*t))^(i+1)*(i+1).factorial)
      ≤ t^(106*i+2)*P.card^(i+1) := by
  have h : t^330*(4*(330*t)) ≤ t^2*P.card := by
    apply le_trans _ (Nat.mul_le_mul_left (t^2) hN)
    rw [pow_succ t 329,sq]
    exact le_of_eq (by ring)
  have hfac : (i+1).factorial ≤ (t^104)^i :=
    (fac i).trans (Nat.pow_le_pow_left hi _)
  rw [←mul_assoc,←mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left h _) hfac).trans
  rw [mul_pow,mul_right_comm,←pow_mul,←pow_mul,←pow_add]
  rw [show 2*(i+1)+104*i = 106*i+2 by omega]

theorem error_term (ht : 2 ≤ t) (i : ℕ) :
    2*t^(106*i+2)*((t^220)^(i+1)*t^106) ≤ (t^330)^(i+1) := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans ?_
  rw [←pow_mul,←pow_mul,←pow_add,←pow_succ',←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem scaled_bound (ht : 2 ≤ t) (hi : i < t^104)
    (hp : ∀ l ∈ P, l.Prime) (hl : ∀ l ∈ P, l ≤ t^330)
    (hN : 1320*t^329 ≤ P.card)
    (χ : ∀ d, DirichletCharacter ℂ d)
    (he : ∀ d ∈ D, Exceptional P (χ d))
    (hv : ∀ d ∈ D, ∀ e ∈ D, d ≠ e →
      ‖Gram.pair (box (t^330) (i+1)) (evaluate χ) d e‖ ≤
        (((t^220)^(i+1)*t^106:ℕ):ℝ)) :
    D.card ≤ 2*t^(106*i+2) := by
  have ht₀ : 0 < t := by omega
  have hm : 0 < P.card := lt_of_lt_of_le (by positivity) hN
  have hx : t^330 ≤ 2^(330*t) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (show t < 2^t from Nat.lt_two_pow_self).le _
  exact absorb (pow_pos hm (i+1)) (by positivity : 0 < (t^330)^(i+1))
    (exceptional_card hm hp hl hx χ he hv) (main_term hi hN) (error_term ht i)

end Route.Moment
end

-- Source module WindowSieve
section

/-!
# Simultaneous avoidance of all exceptional primitive conductors

Only one character per conductor is used in the Gram estimate.
The selected row works for every primitive character, at every
divisor of its squared numerator outside the fixed part.
-/

noncomputable section
namespace Route.Line

set_option exponentiation.threshold 512

open Finset Moment

variable {t i d : ℕ} {P : Finset ℕ}

/-- The precise character-sum bound used at one scale. -/
def Correlation (t : ℕ) : Prop :=
  ∀ i < t^104, ∀ (χ : ∀ d, DirichletCharacter ℂ d) (d e : ℕ),
    0 < d → 0 < e → d ≤ (t^220)^(i+1) → e ≤ (t^220)^(i+1) →
    (χ d).IsPrimitive → (χ e).IsPrimitive → d ≠ e →
    ‖Gram.pair (box (t^330) (i+1)) (evaluate χ) d e‖ ≤
      (((t^220)^(i+1)*t^106:ℕ):ℝ)

def Exc (P : Finset ℕ) (d : ℕ) : Prop :=
  ∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive ∧ Exceptional P χ

def witness (P : Finset ℕ) (d : ℕ) : DirichletCharacter ℂ d := by
  classical
  exact if h : Exc P d then h.choose else 1

theorem witness_spec (hd : Exc P d) :
    (witness P d).IsPrimitive ∧ Exceptional P (witness P d) := by
  rw [witness,dite_eq_left hd]
  exact hd.choose_spec

def window (P : Finset ℕ) (t i : ℕ) : Finset ℕ := by
  classical
  exact (range ((X t)^2+1)).filter fun d =>
    t^52 < d ∧ (t^220)^i < d ∧ d ≤ (t^220)^(i+1) ∧ Exc P d

theorem mem_window : d ∈ window P t i ↔
    d ≤ (X t)^2 ∧ t^52 < d ∧ (t^220)^i < d ∧ d ≤ (t^220)^(i+1) ∧ Exc P d := by
  classical
  simp only [window,mem_filter,mem_range,Nat.lt_succ_iff]

theorem window_card (ht : 660 ≤ t) (hi : i < t^104)
    (hp : ∀ l ∈ P, l.Prime) (hl : ∀ l ∈ P, l ≤ t^330)
    (hN : 1320*t^329 ≤ P.card) (hv : Correlation t) :
    (window P t i).card ≤ limit t i := by
  refine scaled_bound (by omega : 2 ≤ t) hi hp hl hN (witness P)
    (fun d hd => (witness_spec (mem_window.mp hd).2.2.2.2).2) ?_
  intro d hd e he hde
  obtain ⟨_,hd₀,_,hd₁,h₁⟩ := mem_window.mp hd
  obtain ⟨_,he₀,_,he₁,h₂⟩ := mem_window.mp he
  exact hv i hi (witness P) d e (by omega) (by omega) hd₁ he₁
    (witness_spec h₁).1 (witness_spec h₂).1 hde

theorem exists_window {b k : ℕ} (hd : 1 < d) (hb : d ≤ b^k) :
    ∃ i < k, b^i < d ∧ d ≤ b^(i+1) := by
  induction k with
  | zero => simp only [pow_zero] at hb;omega
  | succ k ih =>
    by_cases h : d ≤ b^k
    · obtain ⟨i,hi,h1,h2⟩ := ih h
      exact ⟨i,by omega,h1,h2⟩
    · exact ⟨k,by omega,by omega,hb⟩

theorem window_small (hd : d ∈ window P t i) : (width t i)^2 < d := by
  obtain ⟨_,hd₀,hd₁,_⟩ := mem_window.mp hd
  unfold width
  split
  · rw [←pow_mul]
    exact hd₀
  · rw [←pow_mul,show 110*i*2 = 220*i by omega,pow_mul]
    exact hd₁

theorem window_large (hd : d ∈ window P t i) : t^(110*i) ≤ X t := by
  have hl := ((mem_window.mp hd).2.2.1).le.trans (mem_window.mp hd).1
  rw [←pow_mul,show 220*i = 110*i*2 by omega,pow_mul] at hl
  by_contra! h
  exact (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge hl

variable (L : Grid t)

def bad (P : Finset ℕ) (i : ℕ) := (window P t i).biUnion (fiber L)

def loss (i : ℕ) := limit t i*(L.h*rows t/width t i)

theorem bad_card (ht : 660 ≤ t) (hc : (window P t i).card ≤ limit t i) :
    (bad L P i).card ≤ (window P t i).card + loss L i := by
  calc
    _ ≤ ∑ d ∈ window P t i, (fiber L d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ window P t i, (L.h*rows t/width t i+1) := by
      exact sum_le_sum (fun d hd => fiber_bound L (width_pos (by omega) i) (window_small hd))
    _ = (window P t i).card + (window P t i).card*(L.h*rows t/width t i) := by
      rw [sum_const,smul_eq_mul,mul_add,mul_one,add_comm]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _

theorem all_windows (ht : 660 ≤ t)
    (hc : ∀ i < t^104, (window P t i).card ≤ limit t i) :
    4*(∑ i ∈ range (t^104), (window P t i).card) ≤ rows t := by
  have ht₀ : 0 < t := by omega
  apply le_of_mul_le_mul_left _ (pow_pos ht₀ 104)
  rw [←mul_assoc,mul_comm (t^104),mul_sum]
  calc
    _ ≤ ∑ _i ∈ range (t^104), rows t := by
      refine sum_le_sum ?_
      intro i hi
      rcases (window P t i).eq_empty_or_nonempty with he | ⟨d,hd⟩
      · simp [he]
      · exact (Nat.mul_le_mul_left _ (hc i (mem_range.mp hi))).trans
          (window_cost ht (window_large hd))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem avoid (ht : 660 ≤ t) (hp : ∀ l ∈ P, l.Prime)
    (hl : ∀ l ∈ P, l ≤ t^330) (hN : 1320*t^329 ≤ P.card) (hv : Correlation t) :
    ∃ j < rows t, ∀ d, d ∣ (L.v j)^2 → ¬ d ∣ L.h^2 → ¬ Exc P d := by
  have ht₀ : 0 < t := by omega
  have hc := fun i (hi : i < t^104) => window_card ht hi hp hl hN hv
  let B := (range (t^104)).biUnion (bad L P)
  have hB : B.card < (range (rows t)).card := by
    have hle : B.card ≤ (∑ i ∈ range (t^104), (window P t i).card) +
        ∑ i ∈ range (t^104), loss L i := by
      rw [←sum_add_distrib]
      exact card_biUnion_le.trans (sum_le_sum fun i hi => bad_card L ht (hc i (mem_range.mp hi)))
    have h1 := all_windows ht hc
    have h2 := geom_budget (loss L) (weighted_cost ht L) (t^104)
    have h3 : 0 < rows t := by unfold rows;positivity
    rw [card_range]
    omega
  obtain ⟨j,hj,hnj⟩ := exists_mem_notMem_of_card_lt_card hB
  refine ⟨j,mem_range.mp hj,?_⟩
  intro d hd hnd he
  have h0 := Nat.pos_of_dvd_of_pos hd (pow_pos (L.pos j) _)
  have hd₀ : t^52 < d := lt_of_not_ge fun h => hnd (L.small_part h0 h hd)
  have hd₁ := (Nat.le_of_dvd (pow_pos (L.pos j) _) hd).trans
    (Nat.pow_le_pow_left (L.bound (by omega) (mem_range.mp hj)) 2)
  have htop : X t ^2 ≤ (t^220)^(t^104) := by
    rw [X,←pow_mul,mul_comm (t^104),pow_mul]
    apply Nat.pow_le_pow_left
    exact (show 4 ≤ t by omega).trans (le_self_pow₀ ht₀ (by decide : (220:ℕ) ≠ 0))
  obtain ⟨i,hi,h1,h2⟩ := exists_window (lt_of_le_of_lt (show 1 ≤ t^52 from pow_pos ht₀ _) hd₀)
    (hd₁.trans htop)
  have hmem : d ∈ window P t i := mem_window.mpr ⟨hd₁,hd₀,h1,h2,he⟩
  exact hnj (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
    ⟨d,hmem,mem_filter.mpr ⟨hj,hd⟩⟩⟩)

end Route.Line
end
end
