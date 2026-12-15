module

public import PlaceCode
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

-- Source module SeedDigits
section

/-!
# A two-letter seed without elliptic axes

Write q = s/d. The leading column of a length-m word, after clearing d^m,
has upper entry prime to d. At each new letter the lower entry becomes
a unit modulo d and the ratio of the entries records the sign.
This separates the two choices even at composite d.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open LU.Arithmetic.Propagation Matrix.SpecialLinearGroup Arch Finset

variable {q : ℚ} {a : ℤ} {m : ℕ} {x y : Mat}

theorem Least.large_den (h : Least q) : 2 < q.den := by
  have hp : 0 < (q.num:ℚ) := by
    rw [←Rat.mul_den_eq_num]
    exact mul_pos h.bad.1 (Nat.cast_pos.mpr q.den_pos)
  have h₁ : (1:ℤ) ≤ q.num := by exact (show (0:ℤ) < q.num by exact_mod_cast hp)
  have h₂ : (1:ℚ) ≤ q.num := by exact_mod_cast h₁
  have h₃ := mul_lt_mul_of_pos_right h.bad.2.1 (show 0 < (q.den:ℚ) by exact_mod_cast q.den_pos)
  rw [Rat.mul_den_eq_num] at h₃
  exact_mod_cast (show (2:ℚ) < q.den by linarith)

def digit (q : ℚ) (a : ℤ) : Mat := U (a:ℚ) * L q

theorem digit_entry (q : ℚ) (a : ℤ) (x : Mat) (i : Idx) :
    (digit q a * x).val 1 i = q*x.val 0 i + x.val 1 i ∧
    (digit q a * x).val 0 i = x.val 0 i + (a:ℚ)*(q*x.val 0 i + x.val 1 i) := by
  rw [digit,mul_assoc,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [U,L]

def Column (q : ℚ) (m : ℕ) (x : Mat) : Prop :=
  ∃ u v : ℤ, IsCoprime u (q.den:ℤ) ∧
    (q.den:ℚ)^m*x.val 0 0 = u ∧ (q.den:ℚ)^m*x.val 1 0 = v

theorem column_one (q : ℚ) : Column q 0 1 := by
  refine ⟨1,0,isCoprime_one_left,?_⟩
  simp

theorem read_digit (hx : Column q m x) (a : ℤ) :
    ∃ u v : ℤ, IsCoprime v (q.den:ℤ) ∧
      (q.den:ℚ)^(m+1)*(digit q a * x).val 0 0 = ((q.den:ℤ)*u+a*v:ℤ) ∧
      (q.den:ℚ)^(m+1)*(digit q a * x).val 1 0 = v := by
  obtain ⟨u,w,hu,he,hf⟩ := hx
  have hq : IsCoprime q.num (q.den:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact q.reduced
  let v := q.num*u+(q.den:ℤ)*w
  have hv : IsCoprime v (q.den:ℤ) := (hq.mul_left hu).add_mul_left_left w
  have heq : (q.den:ℚ)^(m+1)*(q*x.val 0 0+x.val 1 0) = v := by
    unfold v
    push_cast
    rw [←he,←hf,←Rat.mul_den_eq_num,pow_succ]
    ring
  refine ⟨u,v,hv,?_,by rwa [(digit_entry _ _ _ _).1]⟩
  rw [(digit_entry _ _ _ _).2]
  push_cast
  rw [←he,←heq,pow_succ]
  ring

theorem column_digit (hx : Column q m x) (ha : a = 1 ∨ a = -1) :
    Column q (m+1) (digit q a * x) := by
  obtain ⟨u,v,hv,he,hf⟩ := read_digit hx a
  exact ⟨_,_,(show IsCoprime (a*v) (q.den:ℤ) by
    rcases ha with rfl|rfl
    · rwa [one_mul]
    · rw [neg_one_mul];exact hv.neg_left).mul_add_left_left u,he,hf⟩

theorem digits_differ (hd : 2 < q.den) (hx : Column q m x) (hy : Column q m y) :
    digit q 1*x ≠ digit q (-1)*y := by
  intro he
  obtain ⟨u,v,hv,h₁,h₂⟩ := read_digit hx 1
  obtain ⟨w,z,_,h₃,h₄⟩ := read_digit hy (-1)
  rw [he] at h₁ h₂
  have hvz : v = z := by exact_mod_cast h₂.symm.trans h₄
  subst z
  have hh : (q.den:ℤ)*u + 1*v = (q.den:ℤ)*w + (-1)*v := by exact_mod_cast h₁.symm.trans h₃
  have hdiv : (q.den:ℤ) ∣ 2*v := ⟨w-u,by linarith⟩
  have ht : q.den ∣ 2 := by exact_mod_cast (hv.symm.dvd_of_dvd_mul_right hdiv)
  exact hd.not_ge (Nat.le_of_dvd (by decide) ht)

def words (q : ℚ) : ℕ → Finset Mat
  | 0 => {1}
  | m+1 => (words q m).image (fun x => digit q 1*x) ∪
      (words q m).image (fun x => digit q (-1)*x)

theorem words_induction {P : ℕ → Mat → Prop}
    (h₀ : P 0 1)
    (hs : ∀ n x, P n x → ∀ a : ℤ, a = 1 ∨ a = -1 → P (n+1) (digit q a*x))
    (hx : x ∈ words q m) : P m x := by
  induction m generalizing x with
  | zero => simp only [words,mem_singleton] at hx;exact hx.symm ▸ h₀
  | succ n ih =>
    rw [words,mem_union] at hx
    rcases hx with hx|hx
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact hs _ u (ih hu) 1 (.inl rfl)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact hs _ u (ih hu) (-1) (.inr rfl)

theorem word_column (hx : x ∈ words q m) : Column q m x :=
  words_induction (P := Column q) (column_one q) (fun _ _ h _ => column_digit h) hx

theorem words_card (hd : 2 < q.den) (m : ℕ) : (words q m).card = 2^m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    rw [words,card_union_of_disjoint,card_image_of_injective _ (mul_right_injective _),
      card_image_of_injective _ (mul_right_injective _),ih,pow_succ,mul_two]
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hy
    exact digits_differ hd (word_column hu) (word_column hv) he.symm

end Route.Core
end
end

-- Source module SeedBound
section

/-!
# Exponentially many words in a ball of slowly growing radius
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open LU.Arithmetic LU.Arithmetic.Propagation Arch

variable {q : ℚ} {a : ℤ} {m k : ℕ} {x : Mat}

theorem digit_member (q : ℚ) (a : ℤ) : digit q a ∈ Γ q :=
  (Γ q).mul_mem (upper_mem q a) (lower_self q)

theorem digit_clears (q : ℚ) (a : ℤ) : Clears q.den (digit q a) := by
  have hu : Clears 1 (U (a:ℚ)) := by
    intro i j
    refine ⟨!![(1:ℤ),a;0,1] i j,?_⟩
    fin_cases i <;> fin_cases j <;> simp [U]
  simpa only [digit,one_mul] using clears_mul hu (gen_clears q).1

theorem words_group (hx : x ∈ words q m) : x ∈ Γ q ∧ Clears (q.den^m) x := by
  refine words_induction (P := fun m x => x ∈ Γ q ∧ Clears (q.den^m) x)
    ⟨(Γ q).one_mem,by simpa using clears_self exact_one⟩ ?_ hx
  intro n x ih a _
  exact ⟨(Γ q).mul_mem (digit_member q a) ih.1,by
    rw [pow_succ'];exact clears_mul (digit_clears q a) ih.2⟩

def Thin (z : ℚ) (x : Mat) : Prop :=
  ∀ i : Idx, |x.val 0 i| ≤ 32*z ∧ |x.val 1 i| ≤ z

theorem Least.thin_step (h : Least q) {z : ℚ} (hz : 0 ≤ z) (hx : Thin z x)
    (ha : a = 1 ∨ a = -1) : Thin (z*(17/16)) (digit q a * x) := by
  intro i
  have he : |(a:ℚ)| = 1 := by rcases ha with rfl|rfl <;> norm_num
  have hu : |q*x.val 0 i| ≤ 1/1024*(32*z) := by
    rw [abs_mul,abs_of_pos h.bad.1]
    exact mul_le_mul h.bad.2.1.le (hx i).1 (abs_nonneg _) (by norm_num)
  have hb : |q*x.val 0 i + x.val 1 i| ≤ 33/32*z :=
    (abs_add_le _ _).trans ((add_le_add hu (hx i).2).trans (by linarith))
  rw [(digit_entry q a x i).1,(digit_entry q a x i).2]
  refine ⟨(abs_add_le _ _).trans ?_,by linarith⟩
  rw [abs_mul,he,one_mul]
  linarith [(hx i).1]

theorem Least.word_thin (h : Least q) (hx : x ∈ words q m) : Thin ((17/16)^m) x := by
  refine words_induction (P := fun n x => Thin ((17/16)^n) x) ?_ ?_ hx
  · intro i
    fin_cases i <;> norm_num
  · intro n x ih a ha
    rw [pow_succ]
    exact h.thin_step (by positivity) ih ha

theorem Least.word_height (h : Least q) (hx : x ∈ words q (8*k)) :
    height x ≤ 2^(k+5) := by
  have he : (17/16:ℚ)^(8*k) ≤ 2^k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hthin := h.word_thin hx
  rw [height_le,pow_add]
  intro i j
  fin_cases i
  · exact (hthin j).1.trans (by linarith)
  · exact (hthin j).2.trans (he.trans (by norm_num))

end Route.Core
end
end

-- Source module PlaceStep
section

/-!
# Representatives of prescribed primitive directions

At a prime p not dividing s, every direction modulo p² is attained
by an explicit word in U(1) and L(s/p). The same construction works
for p^(2n) using L(s/p^n).
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
  Matrix.SpecialLinearGroup

variable {p n D k l : ℕ} {s : ℤ} {x : SL ℚ} {G : Subgroup (SL ℚ)}

theorem lower_mem {q : ℚ} (h : L q ∈ G) (m : ℕ) : L (q*m) ∈ G := by
  induction m with
  | zero =>
    rw [show L (q*((0:ℕ):ℚ)) = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L]]
    exact G.one_mem
  | succ m ih =>
    rw [show L (q*((m+1:ℕ):ℚ)) = L (q*m)*L q by
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [L,mul_add]]
    exact G.mul_mem ih h

theorem lower_divisor {t : ℕ} (ht : 0 < t) (hd : D ∣ t) (h : L ((s:ℚ)/t) ∈ G) :
    L ((s:ℚ)/D) ∈ G := by
  obtain ⟨m,rfl⟩ := hd
  have hD := Nat.pos_of_mul_pos_right ht
  have hm := Nat.pos_of_mul_pos_left ht
  have he : (s:ℚ)/((D*m:ℕ):ℚ)*m = (s:ℚ)/D := by
    push_cast
    field_simp
  rw [←he]
  exact lower_mem h _

theorem lower_neg (q : ℚ) : L (-q) = (L q)⁻¹ := by
  ext i j
  rw [coe_inv,Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [L]

theorem lower_exact (hd : 0 < D) (hc : D.Coprime s.natAbs) :
    ExactDen D (L ((s:ℚ)/D)) := by
  have hD : (D:ℚ) ≠ 0 := by positivity
  have h : Clears D (L ((s:ℚ)/D)) := by
    intro i j
    refine ⟨!![(D:ℤ),0;s,D] i j,?_⟩
    fin_cases i <;> fin_cases j <;> simp [L,mul_div_cancel₀ _ hD]
  refine ⟨hd,fun m => ⟨fun hm => ?_,fun hm => ((exact_den _).2 m).mpr
    ((((exact_den _).2 D).mp h).trans hm)⟩⟩
  obtain ⟨a,ha⟩ := hm 1 0
  change (m:ℚ)*((s:ℚ)/D) = a at ha
  have he : (D:ℤ) ∣ s*m := by
    refine ⟨a,?_⟩
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,←ha]
    field_simp
  have hd' := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr he)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hd'
  exact hc.dvd_of_dvd_mul_left hd'

def spoke (s : ℤ) (D k l : ℕ) : SL ℚ := (L (-(s:ℚ)/D)*turn s k l)⁻¹

theorem spoke_mem (hu : U 1 ∈ G) (hl : L ((s:ℚ)/D) ∈ G) (hD : 0 < D)
    (k l : ℕ) : spoke s D k l ∈ G := by
  have hs := lower_mem hl D
  rw [div_mul_cancel₀ _ (by positivity : (D:ℚ) ≠ 0)] at hs
  rw [spoke,neg_div,lower_neg]
  exact G.inv_mem (G.mul_mem (G.inv_mem hl) (turn_mem hu hs k l))

theorem spoke_exact (hd : 0 < D) (hc : D.Coprime s.natAbs) (k l : ℕ) :
    ExactDen D (spoke s D k l) := by
  rw [spoke,neg_div,lower_neg]
  have he : ExactDen D ((L ((s:ℚ)/D))⁻¹) := by
    simpa only [den_inv,den_eq (lower_exact hd hc)] using exact_den (L ((s:ℚ)/D))⁻¹
  have ht : ExactDen 1 (turn s k l) := by
    have hh := ((exact_den _).2 1).mp (turn_clear s k l)
    simpa only [Nat.eq_one_of_dvd_one hh] using exact_den (turn s k l)
  have h := exact_mul he ht (Nat.coprime_one_right D)
  rw [mul_one] at h
  have hden := den_inv ((L ((s:ℚ)/D))⁻¹*turn s k l)
  rw [den_eq h] at hden
  simpa only [hden] using exact_den (((L ((s:ℚ)/D))⁻¹*turn s k l)⁻¹)

theorem spoke_row (hd : 0 < D) (hc : D.Coprime s.natAbs) (k l : ℕ) :
    row (spoke s D k l)⁻¹ 1 =
      ![-s + ((D:ℤ)-s*k)*s*l, (D:ℤ)-s*k] := by
  funext j
  apply Int.cast_injective (α:=ℚ)
  rw [row_eq,den_inv,den_eq (spoke_exact hd hc k l),spoke,inv_inv]
  simp only [turn,coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases j <;> simp [U,L] <;> field_simp <;> ring

end Route.Place
end
end

-- Source module PlaceDirection
section

/-!
# A step towards any prescribed vertex
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator

variable {p n D k l : ℕ} {s : ℤ} {x : SL ℚ}

theorem coprime_pow (hp : p.Prime) (hs : ¬ (p:ℤ) ∣ s) (n : ℕ) :
    (p^n).Coprime s.natAbs := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hs
  exact (hp.coprime_iff_not_dvd.mpr hs).pow_left n

theorem choose_spoke (hp : p.Prime) (hs : ¬ (p:ℤ) ∣ s) (hn : 0 < n)
    (b : Bool) (t : ℕ) :
    ∃ k < p^(2*n), ∃ l < p^(2*n),
      (p:ℤ)^(2*n) ∣ wedge (line p (spoke s (p^n) k l)⁻¹) (model b t) := by
  let D := p^n
  have hD : 0 < D := pow_pos hp.pos _
  have hc := coprime_pow hp hs n
  have hrow (k l : ℕ) := spoke_row hD hc k l
  have hh (k l : ℕ) := line_row (x:=(spoke s D k l)⁻¹) (k:=2*n) hp
    (by rw [e_inv,e_shell hp (spoke_exact hD hc k l)]) 1
  have hpow : 1 < p^(2*n) := Nat.one_lt_pow (by omega) hp.one_lt
  cases b
  · obtain ⟨k,hk,he⟩ := lin_residue hp hs ((D:ℤ)+s*t) (2*n)
    have hne : ¬ (p:ℤ) ∣ row (spoke s D k 0)⁻¹ 1 0 := by
      rw [hrow]
      simpa using hs
    refine ⟨k,hk,0,by omega,wedge_chain hp hne (hh k 0) ?_⟩
    rw [hrow]
    convert he using 1
    simp [model,wedge]
    ring
  · have ha : ¬ (p:ℤ) ∣ (D:ℤ)-s := by
      intro hh'
      have hd : (p:ℤ) ∣ (D:ℤ) := by
        exact_mod_cast (show p ∣ D from dvd_pow_self p hn.ne')
      apply hs
      simpa using dvd_sub hd hh'
    have hne : ¬ (p:ℤ) ∣ ((D:ℤ)-s)*s := by
      intro h
      exact hs (by simpa using cancel_pow hp (k:=1) (b:=s) ha (by simpa using h))
    obtain ⟨l,hl,he⟩ := lin_residue hp hne (s+((D:ℤ)-s)*t) (2*n)
    have hr : ¬ (p:ℤ) ∣ row (spoke s D 1 l)⁻¹ 1 1 := by
      rw [hrow]
      simpa using ha
    refine ⟨1,hpow,l,hl,wedge_chain hp hr (hh 1 l) ?_⟩
    rw [hrow]
    convert he using 1
    simp [model,wedge]
    ring

theorem towards (hp : p.Prime) (hs : ¬ (p:ℤ) ∣ s) (hn : 0 < n)
    (hx : n ≤ e p x) :
    ∃ k < p^(2*n), ∃ l < p^(2*n),
      e p ((spoke s (p^n) k l)⁻¹*x) + n = e p x := by
  obtain ⟨k,hk,l,hl,hw⟩ := choose_spoke hp hs hn (chart p x⁻¹).1 (chart p x⁻¹).2
  let y := spoke s (p^n) k l
  have hy : e p y = n := e_shell hp (spoke_exact (pow_pos hp.pos _) (coprime_pow hp hs n) k l)
  have h := (line_iff (x:=y⁻¹) (y:=x⁻¹) (k:=2*n) hp (by rw [e_inv,hy])
    (by rw [e_inv];omega)).mpr hw
  have hm := meet_le p y⁻¹ x⁻¹
  rw [e_inv] at hm
  have ha := overlap_add p y x
  unfold overlap at ha
  refine ⟨k,hk,l,hl,?_⟩
  change e p (y⁻¹*x) + n = e p x
  omega

theorem one_step (hp : p.Prime) (hs : ¬ (p:ℤ) ∣ s) (hx : 0 < e p x) :
    ∃ k < p^2, ∃ l < p^2, e p ((spoke s p k l)⁻¹*x) + 1 = e p x := by
  simpa only [mul_one,pow_one] using towards hp hs Nat.one_pos hx

end Route.Place
end
end

-- Source module PlaceHeight
section

/-!
# Representatives of bounded real height at finitely many places

A separate target matrix may be specified at every prime. Only the
vertices are prescribed. Every representative constructed here has
denominator supported on the specified primes.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Finset Arch

variable {p n D C : ℕ} {s : ℤ} {S : Finset ℕ} {G : Subgroup (SL ℚ)}

structure Steps (S : Finset ℕ) (s : ℤ) (G : Subgroup (SL ℚ)) : Prop where
  upper : U 1 ∈ G
  prime : ∀ p ∈ S, Nat.Prime p
  unit : ∀ p ∈ S, ¬ (p:ℤ) ∣ s
  lower : ∀ p ∈ S, L ((s:ℚ)/p) ∈ G

theorem steps_of_divisors {t : ℕ} (ht : 0 < t) (hc : t.Coprime s.natAbs)
    (hu : U 1 ∈ G) (hl : L ((s:ℚ)/t) ∈ G) (hS : S ⊆ t.primeFactors) :
    Steps S s G := by
  refine ⟨hu,fun _ hp => (Nat.mem_primeFactors.mp (hS hp)).1,?_,?_⟩
  · intro p hp
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp (hS hp)
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hprime.coprime_iff_not_dvd.mp (hc.of_dvd_left hdiv)
  · intro p hp
    exact lower_divisor ht (Nat.mem_primeFactors.mp (hS hp)).2.1 hl

def spokes (S : Finset ℕ) (s : ℤ) : Finset (SL ℚ) :=
  S.biUnion fun p =>
    (range (p^2) ×ˢ range (p^2)).image (fun kl => spoke s p kl.1 kl.2)

theorem finite_cost (A : Finset (SL ℚ)) :
    ∃ C : ℕ, ∀ x ∈ A, 2*height x ≤ (2:ℚ)^C := by
  choose c hc using fun x : SL ℚ =>
    pow_unbounded_of_one_lt (2*height x) (by norm_num : (1:ℚ) < 2)
  exact ⟨A.sup c,fun x hx =>
    (hc x).le.trans (pow_le_pow_right₀ (by norm_num) (le_sup (f:=c) hx))⟩

def weight (S : Finset ℕ) (f : ℕ → SL ℚ) := ∏ p ∈ S, p^e p (f p)

theorem weight_pos (h : Steps S s G) (f : ℕ → SL ℚ) : 0 < weight S f :=
  prod_pos fun p hp => pow_pos (h.prime p hp).pos _

theorem weight_drop (h : Steps S s G) (hp : p ∈ S) (f : ℕ → SL ℚ)
    {w : SL ℚ} (hw : Clears p w) (he : e p (w⁻¹*f p) + 1 = e p (f p)) :
    weight S f = p * weight S (fun q => w⁻¹*f q) := by
  unfold weight
  rw [←mul_prod_erase _ _ hp,←mul_prod_erase S (fun q => q^e q (w⁻¹*f q)) hp,
    ←he,pow_succ',mul_assoc]
  congr 2
  apply prod_congr rfl
  intro q hq
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  have hd : ¬ q ∣ p := by
    intro hd
    exact hne ((Nat.dvd_prime (h.prime p hp)).mp hd |>.resolve_left (h.prime q hq).ne_one)
  rw [zero_mul_e (e_clear (h.prime q hq) (clears_inv hw) hd)]

def Representatives (S : Finset ℕ) (G : Subgroup (SL ℚ)) (C : ℕ) : Prop :=
  ∀ f : ℕ → SL ℚ, ∃ z ∈ G, Clears (weight S f) z ∧
    height z ≤ (weight S f : ℚ)^C ∧ ∀ p ∈ S, e p (z⁻¹*f p) = 0

theorem representatives (h : Steps S s G) : ∃ C, Representatives S G C := by
  obtain ⟨C,hC⟩ := finite_cost (spokes S s)
  refine ⟨C,?_⟩
  intro f
  generalize hw : weight S f = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    by_cases hzero : ∀ p ∈ S, e p (f p) = 0
    · have hd : d = 1 := by
        rw [←hw,weight]
        exact prod_eq_one fun p hp => by rw [hzero p hp,pow_zero]
      rw [hd]
      exact ⟨1,G.one_mem,clears_self exact_one,by norm_num [height],
        fun p hp => by simpa using hzero p hp⟩
    push Not at hzero
    obtain ⟨p,hp,hp'⟩ := hzero
    have hprime := h.prime p hp
    obtain ⟨k,hk,l,hl,he⟩ := one_step hprime (h.unit p hp) (Nat.pos_of_ne_zero hp')
    let w := spoke s p k l
    have hm : w ∈ G := spoke_mem h.upper (h.lower p hp) hprime.pos k l
    have hc : p.Coprime s.natAbs := by simpa using coprime_pow hprime (h.unit p hp) 1
    have hd : Clears p w := clears_self (spoke_exact hprime.pos hc k l)
    let g := fun q => w⁻¹*f q
    have hd' : d = p * weight S g := hw.symm.trans (weight_drop h hp f hd he)
    have hlt : weight S g < d := by
      rw [hd']
      exact lt_mul_of_one_lt_left (weight_pos h g) hprime.one_lt
    obtain ⟨z,hz,hz',hb,hv⟩ := ih _ hlt g rfl
    refine ⟨w*z,G.mul_mem hm hz,by rw [hd'];exact clears_mul hd hz',?_,?_⟩
    · have hw' : w ∈ spokes S s := mem_biUnion.mpr ⟨p,hp,mem_image.mpr
        ⟨(k,l),mem_product.mpr ⟨mem_range.mpr hk,mem_range.mpr hl⟩,rfl⟩⟩
      have hcost : 2*height w ≤ (p:ℚ)^C :=
        (hC w hw').trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hprime.two_le) _)
      rw [hd',Nat.cast_mul,mul_pow]
      exact (height_mul w z).trans
        (mul_le_mul hcost hb (height_nonneg z) (by positivity))
    · intro q hq
      rw [mul_inv_rev,mul_assoc]
      exact hv q hq

end Route.Place
end
end

-- Source module PlaceGlobal
section

/-!
# A global vertex and cardinal bounds

On a common denominator layer the tuple of finite vertices detects
an integral right quotient. The bound covers every divisor of the
denominator at once, with no loss depending on its prime exponents.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Finset

variable {p n m D : ℕ} {S : Finset ℕ} {x y : SL ℚ}

def tuple (S : Finset ℕ) (x : SL ℚ) : S → ℕ := fun p => vertex p.val x

theorem clear_one_iff : Clears 1 x ↔ ∀ p : ℕ, p.Prime → e p x = 0 := by
  refine ⟨fun hx _ hp => e_integral hp hx,fun he => ?_⟩
  rw [(exact_den _).2,←Nat.factorization_le_iff_dvd (exact_den x).1.ne' one_ne_zero]
  intro p
  by_cases hp : p.Prime
  · exact (he p hp).le.trans (Nat.zero_le _)
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

theorem tuple_eq (hd : D ≠ 0) (hS : D.primeFactors ⊆ S)
    (hp : ∀ p ∈ S, Nat.Prime p) (hx : Clears D x) (hy : Clears D y) :
    tuple S x = tuple S y ↔ Clears 1 (x⁻¹*y) := by
  rw [clear_one_iff]
  constructor
  · intro ht p hprime
    by_cases h : p ∈ S
    · exact (vertex_eq hprime).mp (congrFun ht ⟨p,h⟩)
    have hn : ¬ p ∣ D := fun hh => h (hS (Nat.mem_primeFactors.mpr ⟨hprime,hh,hd⟩))
    rw [zero_mul_e (e_clear hprime (clears_inv hx) hn),e_clear hprime hy hn]
  intro h
  funext p
  exact (vertex_eq (hp p p.property)).mpr (h p (hp p p.property))

theorem ball_bound (hp : p.Prime) (A : Finset (SL ℚ))
    (ha : ∀ x ∈ A, e p x ≤ n) : (A.image (vertex p)).card ≤ 4 * p^(2*n) := by
  induction n generalizing A with
  | zero =>
    exact (vertex_bound hp A (n:=0) (fun x hx => Nat.eq_zero_of_le_zero (ha x hx))).trans
      (by simp)
  | succ n ih =>
    let B := A.filter fun x => e p x ≤ n
    let C := A.filter fun x => e p x = n+1
    have hb := ih B (fun _ h => (mem_filter.mp h).2)
    have hc := vertex_bound hp C (n:=n+1) (fun _ h => (mem_filter.mp h).2)
    have hsub : A ⊆ B ∪ C := by
      intro x hx
      rcases lt_or_eq_of_le (ha x hx) with h|h
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,Nat.le_of_lt_succ h⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx,h⟩))
    apply (card_le_card (image_mono (f:=vertex p) hsub)).trans
    rw [image_union]
    refine (card_union_le _ _).trans ((Nat.add_le_add hb hc).trans ?_)
    have hpow : 2*p^(2*n) ≤ p^(2*(n+1)) := by
      rw [Nat.mul_add,Nat.mul_one,add_comm,pow_add]
      exact Nat.mul_le_mul_right _ (hp.two_le.trans (Nat.le_self_pow (by decide) _))
    omega

theorem prod_primes (hd : D ≠ 0) (hS : D.primeFactors ⊆ S) :
    ∏ p ∈ S, p^(D.factorization p) = D := by
  refine (prod_subset hS ?_).symm.trans (Nat.prod_primeFactors_pow_factorization hd).symm
  intro p _ hn
  have hf : D.factorization p = 0 := by
    by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd fun h =>
        hn (Nat.mem_primeFactors.mpr ⟨hp,h,hd⟩)
    exact Nat.factorization_eq_zero_of_not_prime _ hp
  rw [hf,pow_zero]

theorem tuple_bound (hd : D ≠ 0) (hS : D.primeFactors ⊆ S)
    (A : Finset (SL ℚ))
    (ha : ∀ p ∈ S, (A.image (vertex p)).card ≤ m*p^(2*D.factorization p)) :
    (A.image (tuple S)).card ≤ m^S.card * D^2 := by
  let F := fun p : S => A.image (vertex p.val)
  have hsub : A.image (tuple S) ⊆ Fintype.piFinset F := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact Fintype.mem_piFinset.mpr fun p => mem_image_of_mem (vertex p.val) hx
  apply (card_le_card hsub).trans
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ p : S, m * p.val^(2*D.factorization p.val) :=
      prod_le_prod fun p _ => ha p p.property
    _ = ∏ p ∈ S, m*p^(2*D.factorization p) :=
      prod_coe_sort S (fun p => m*p^(2*D.factorization p))
    _ = _ := by
      have he (p : ℕ) : p^(2*D.factorization p) = (p^D.factorization p)^2 := by
        rw [←pow_mul,mul_comm]
      simp_rw [he]
      rw [prod_mul_distrib,prod_const,prod_pow,prod_primes hd hS]

theorem tuple_ball (hd : D ≠ 0) (hS : D.primeFactors ⊆ S)
    (hp : ∀ p ∈ S, Nat.Prime p) (A : Finset (SL ℚ)) (ha : ∀ x ∈ A, Clears D x) :
    (A.image (tuple S)).card ≤ 4^S.card * D^2 := by
  refine tuple_bound hd hS A (fun p h => ball_bound (hp p h) A ?_)
  exact fun x hx => (Nat.factorization_le_iff_dvd (exact_den x).1.ne' hd).mpr
    (((exact_den x).2 _).mp (ha x hx)) p

theorem tuple_sphere (hd : D ≠ 0) (hS : D.primeFactors ⊆ S)
    (hp : ∀ p ∈ S, Nat.Prime p) (A : Finset (SL ℚ)) (ha : ∀ x ∈ A, ExactDen D x) :
    (A.image (tuple S)).card ≤ 2^S.card * D^2 := by
  refine tuple_bound hd hS A (fun p h => vertex_bound (hp p h) A ?_)
  intro x hx
  rw [e,den_eq (ha x hx)]

end Route.Place
end
end
