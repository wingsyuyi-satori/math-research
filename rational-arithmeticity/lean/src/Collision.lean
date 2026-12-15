module

public import PlaceWords
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

-- Source module Collision
section

/-!
# A common collision bound for the real and finite-place midpoints

Each element of a finite set in a group is assigned a location and
a bin. At each location count the distinct quotients y⁻¹ x formed
with x at that location and y in its bin. The cube of the set size
is at most the number of bins times the second moment of the location
counts times the sum of these quotient counts.

No regularity or uniform size of the fibers is assumed.
-/

noncomputable section
namespace Route.Collision

open Finset

variable {G : Type*}

theorem cubic (S : Finset G) (b d : G → ℝ)
    (hb : ∀ x ∈ S, 0 < b x) (hd : ∀ x ∈ S, 0 < d x) :
    (S.card:ℝ)^3 ≤ (∑ x ∈ S, b x / d x) *
      (∑ x ∈ S, d x) * ∑ x ∈ S, 1 / b x := by
  let u := fun x => Real.sqrt (b x)
  let v := fun x => Real.sqrt (1/b x)
  have h₁ : (∑ x ∈ S, u x)^2 ≤ (∑ x ∈ S, b x/d x)*(∑ x ∈ S, d x) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun x hx => (div_pos (hb x hx) (hd x hx)).le) (fun x hx => (hd x hx).le) ?_
    intro x hx
    unfold u
    rw [div_mul_cancel₀ _ (hd x hx).ne',Real.sq_sqrt (hb x hx).le]
  have h₂ : (∑ x ∈ S, v x)^2 ≤ (∑ x ∈ S, 1/b x)*S.card := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r:=v)
      (f:=fun x => 1/b x) (g:=fun _ => (1:ℝ))
      (fun x hx => (one_div_pos.mpr (hb x hx)).le) (fun _ _ => zero_le_one)
      (fun x hx => by unfold v;rw [Real.sq_sqrt (one_div_pos.mpr (hb x hx)).le,mul_one])
    simpa using h
  have h₃ : (S.card:ℝ)^2 ≤ (∑ x ∈ S, u x)*(∑ x ∈ S, v x) := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r:=fun _ => (1:ℝ)) (f:=u) (g:=v)
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) (by
        intro x hx
        unfold u v
        rw [←Real.sqrt_mul (hb x hx).le,mul_one_div,div_self (hb x hx).ne',Real.sqrt_one,one_pow])
    simpa using h
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  apply le_of_mul_le_mul_right _ hc
  calc
    _ = ((S.card:ℝ)^2)^2 := by ring
    _ ≤ ((∑ x ∈ S, u x)*(∑ x ∈ S, v x))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₃ _
    _ = (∑ x ∈ S, u x)^2*(∑ x ∈ S, v x)^2 := mul_pow _ _ _
    _ ≤ _ := by
      rw [mul_assoc ((∑ x ∈ S, b x/d x)*(∑ x ∈ S, d x))]
      exact mul_le_mul h₁ h₂ (sq_nonneg _) ((sq_nonneg _).trans h₁)

def part (S : Finset G) (f : G → ℕ) (i : ℕ) := S.filter fun x => f x = i

def degree (S : Finset G) (f : G → ℕ) (x : G) : ℝ := (part S f (f x)).card

theorem degree_pos {S : Finset G} (f : G → ℕ) (x : G) (hx : x ∈ S) :
    0 < degree S f x := by
  unfold degree
  exact_mod_cast card_pos.mpr (show (part S f (f x)).Nonempty from ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

theorem average (S : Finset G) (f : G → ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ S, w (f x) / degree S f x) = ∑ i ∈ S.image f, w i := by
  have h : ∀ x ∈ S, f x ∈ S.image f := fun x hx => mem_image_of_mem f hx
  unfold degree
  rw [←sum_fiberwise_of_maps_to' h (fun i => w i/((part S f i).card:ℝ))]
  apply sum_congr rfl
  intro i hi
  have hp : 0 < ((part S f i).card:ℝ) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact degree_pos f x hx
  change (∑ _x ∈ part S f i, w i/((part S f i).card:ℝ)) = w i
  rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

def energy (S : Finset G) (f : G → ℕ) : ℝ :=
  ∑ i ∈ S.image f, ((part S f i).card:ℝ)^2

theorem energy_eq (S : Finset G) (f : G → ℕ) : (∑ x ∈ S, degree S f x) = energy S f := by
  have h : ∀ x ∈ S, f x ∈ S.image f := fun x hx => mem_image_of_mem f hx
  unfold degree energy
  rw [←sum_fiberwise_of_maps_to' h (fun i => ((part S f i).card:ℝ))]
  apply sum_congr rfl
  intro i _
  change (∑ _x ∈ part S f i, ((part S f i).card:ℝ)) = _
  rw [sum_const,nsmul_eq_mul,sq]

variable [Group G] [DecidableEq G]

def quotients (S : Finset G) (f b : G → ℕ) (i : ℕ) : Finset G :=
  (part S f i).biUnion fun x => (part S b (b x)).image fun y => y⁻¹*x

def support (S : Finset G) (f b : G → ℕ) : ℝ :=
  ∑ i ∈ S.image f, ((quotients S f b i).card:ℝ)

theorem quotient_degree (S : Finset G) (f b : G → ℕ) {x : G} (hx : x ∈ S) :
    degree S b x ≤ ((quotients S f b (f x)).card:ℝ) := by
  have h : (part S b (b x)).card ≤ (quotients S f b (f x)).card := by
    apply card_le_card_of_injOn (fun y => y⁻¹*x)
    · intro y hy
      exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,mem_image_of_mem _ hy⟩
    · intro y _ z _ he
      exact inv_injective (mul_right_cancel he)
  unfold degree
  exact_mod_cast h

theorem bound (S : Finset G) (f b : G → ℕ) :
    (S.card:ℝ)^3 ≤ support S f b * energy S f * (S.image b).card := by
  have h := cubic S (degree S b) (degree S f) (degree_pos b) (degree_pos f)
  have hb : (∑ x ∈ S, 1/degree S b x) = ((S.image b).card:ℝ) := by
    simpa using average S b (fun _ => 1)
  have hf : (∑ x ∈ S, degree S b x/degree S f x) ≤ support S f b := by
    refine le_trans ?_ (average S f (fun i => ((quotients S f b i).card:ℝ))).le
    exact sum_le_sum fun x hx => div_le_div_of_nonneg_right
      (quotient_degree S f b hx) (degree_pos f x hx).le
  rw [hb,energy_eq] at h
  have he : 0 ≤ energy S f := sum_nonneg fun _ _ => sq_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf he) (by positivity))

end Route.Collision
end
end

-- Source module ScaleMass
section

/-!
# Extracting one scale from a geometrically weighted sum

A density may vanish. We use no logarithm or formal infinity. The
estimate for the initial segment is independent of the number of
summands. In particular no logarithmic factor is charged per step.
-/

noncomputable section
namespace Route.Scale

open Finset

def mass (f : ℕ → ℝ) (r : ℕ) : ℝ := ∑ m ∈ range (r+1), (2:ℝ)^m*f m

def loss (f : ℕ → ℝ) (n a : ℕ) : Prop := 1 ≤ (2:ℝ)^a * f n

def Bounded (f : ℕ → ℝ) (K : ℕ) : Prop := ∀ n, 0 ≤ f n ∧ f n ≤ 2^K

variable {f : ℕ → ℝ} {K r a c n b : ℕ}

theorem loss.pos (h : loss f n a) : 0 < f n := by
  have hp : 0 < (2:ℝ)^a * f n := lt_of_lt_of_le zero_lt_one h
  exact pos_of_mul_pos_right hp (by positivity)

theorem loss.mono (h : loss f n a) (hab : a ≤ b) : loss f n b :=
  le_trans h (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab) h.pos.le)

theorem mass_nonneg (hf : Bounded f K) (r : ℕ) : 0 ≤ mass f r :=
  sum_nonneg (fun m _ => mul_nonneg (by positivity) (hf m).1)

theorem mass_succ (f : ℕ → ℝ) (r : ℕ) :
    mass f (r+1) = mass f r+2^(r+1)*f (r+1) := by
  rw [mass,mass,sum_range_succ]

theorem mass_coarse (hf : Bounded f K) (r : ℕ) : mass f r ≤ 2^(r+K+1) := by
  induction r with
  | zero =>
    simp only [mass,zero_add,sum_range_one,pow_zero,one_mul]
    exact (hf 0).2.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  | succ r ih =>
    rw [mass_succ]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left (hf (r+1)).2 (by positivity))).trans ?_
    rw [←pow_add,show r+1+K=r+K+1 by omega,←mul_two,←pow_succ]

theorem mass_split (hf : Bounded f K) (s : ℕ)
    (h : ∀ m ≤ s, r ≤ m+c → (2:ℝ)^c * f m ≤ 1) :
    (2:ℝ)^c * mass f s ≤ 2^(s+1)+2^(r+K+1) := by
  induction s with
  | zero =>
    simp only [mass,zero_add,sum_range_one,pow_zero,one_mul]
    by_cases hr : r ≤ 0+c
    · exact (h 0 le_rfl hr).trans (by rw [pow_one];linarith only [show (0:ℝ) ≤ 2^(r+K+1) by positivity])
    · apply le_add_of_nonneg_of_le (by positivity)
      refine (mul_le_mul_of_nonneg_left (hf 0).2 (by positivity)).trans ?_
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  | succ s ih =>
    by_cases hr : r ≤ s+1+c
    · have hp := ih (fun m hm => h m (by omega))
      rw [mass_succ,mul_add,mul_left_comm ((2:ℝ)^c) ((2:ℝ)^(s+1))]
      refine (add_le_add hp (mul_le_mul_of_nonneg_left (h (s+1) le_rfl hr) (by positivity))).trans ?_
      rw [mul_one,add_right_comm,←mul_two,←pow_succ]
    · apply le_add_of_nonneg_of_le (by positivity)
      refine (mul_le_mul_of_nonneg_left (mass_coarse hf (s+1)) (by positivity)).trans ?_
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem nearby (hf : Bounded f K) (hm : (2:ℝ)^r ≤ 2^a*mass f (r+K)) :
    ∃ m, r ≤ m+(a+K+3) ∧ m ≤ r+K ∧ loss f m (a+K+3) := by
  by_contra! h
  have hs := mass_split (r:=r) (c:=a+K+3) hf (r+K) (by
    intro m h₁ h₂
    exact le_of_not_ge (h m h₂ h₁))
  have ht : (2:ℝ)^(r+K+3) ≤ 2^(r+K+2) := by
    calc
      _ = 2^(K+3)*2^r := by rw [←pow_add,show K+3+r=r+K+3 by omega]
      _ ≤ 2^(K+3)*(2^a*mass f (r+K)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 2^(a+K+3)*mass f (r+K) := by rw [←mul_assoc,←pow_add,show K+3+a=a+K+3 by omega]
      _ ≤ _ := hs.trans (by rw [←mul_two,←pow_succ])
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by omega : r+K+2 < r+K+3)).not_ge ht

end Route.Scale
end
end

-- Source module PlaceSupport
section

/-!
# Summing the finite-place midpoint bound

The input about the bins specifies only which matrices the quotients
can be. All multiplicities of locations are accounted for here.
-/

noncomputable section

namespace Route.Place

open Claim.IV Finset Collision Scale

variable {p n k : ℕ}

def fiber (S : Finset (SL ℚ)) (p : ℕ) (b : SL ℚ → ℕ) (Y : SL ℚ) :=
  (S.image (location p)).filter fun i => Y ∈ quotients S (location p) b i

theorem fiber_card (hp : p.Prime) (S : Finset (SL ℚ)) (b : SL ℚ → ℕ)
    (hs : ∀ x ∈ S, e p x = n) (Y : SL ℚ) :
    (fiber S p b Y).card ≤ 2*p^(2*n - e p Y) := by
  let T := S.filter fun x => e p (x*Y⁻¹) = n
  have ht : ∀ x ∈ T, e p x = n ∧ e p (x*Y⁻¹) = n :=
    fun x hx => ⟨hs x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  refine (card_le_card ?_).trans (midpoint hp T Y ht)
  intro i hi
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp (mem_filter.mp hi).2
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hv'⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa using hs v (mem_filter.mp hv).1⟩,hv'⟩

theorem support_le (hp : p.Prime) (S : Finset (SL ℚ)) (b : SL ℚ → ℕ)
    (hs : ∀ x ∈ S, e p x = n) (Q : Finset (SL ℚ))
    (hq : ∀ x ∈ S, ∀ v ∈ S, b x = b v → v⁻¹*x ∈ Q) :
    support S (location p) b ≤ ∑ Y ∈ Q, 2*(p:ℝ)^(2*n - e p Y) := by
  have hi : ∀ i, quotients S (location p) b i ⊆ Q := by
    intro i Y h
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact hq x (mem_filter.mp hx).1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.symm
  calc
    _ = ∑ i ∈ S.image (location p), ∑ Y ∈ Q,
        if Y ∈ quotients S (location p) b i then (1:ℝ) else 0 := by
      unfold support
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,show Q.filter (· ∈ quotients S (location p) b i) =
          quotients S (location p) b i by
            ext Y
            exact mem_filter.trans (and_iff_right_of_imp fun h => hi i h)]
      simp
    _ = ∑ Y ∈ Q, ((fiber S p b Y).card:ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro Y _
      rw [← sum_filter]
      simp [fiber]
    _ ≤ _ := sum_le_sum fun Y _ => by exact_mod_cast fiber_card hp S b hs Y

theorem support_shells (hp : p.Prime) (S : Finset (SL ℚ)) (b : SL ℚ → ℕ)
    (hs : ∀ x ∈ S, e p x = n) (T : ℕ → Finset (SL ℚ))
    (hq : ∀ x ∈ S, ∀ v ∈ S, b x = b v → v⁻¹*x ∈ T (e p (v⁻¹*x))) :
    support S (location p) b ≤
      ∑ j ∈ range (2*n+1), (T j).card * (2*(p:ℝ)^(2*n-j)) := by
  let Q := (range (2*n+1)).biUnion fun j => (T j).filter fun Y => e p Y = j
  have hQ : ∀ x ∈ S, ∀ v ∈ S, b x = b v → v⁻¹*x ∈ Q := by
    intro x hx v hv he
    have h := e_mul_le p v⁻¹ x
    rw [e_inv,hs v hv,hs x hx] at h
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega : e p (v⁻¹*x) < 2*n+1),
      mem_filter.mpr ⟨hq x hx v hv he,rfl⟩⟩
  refine (support_le hp S b hs Q hQ).trans ?_
  have hdis : (↑(range (2*n+1)) : Set ℕ).PairwiseDisjoint
      (fun j => (T j).filter fun Y => e p Y = j) := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun Y h₁ h₂ =>
      hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  unfold Q
  rw [sum_biUnion hdis]
  refine sum_le_sum fun j _ => ?_
  have hle : ((T j).filter fun Y => e p Y = j).card ≤ (T j).card := card_filter_le _ _
  calc
    _ = ∑ _Y ∈ (T j).filter (fun Y => e p Y = j), 2*(p:ℝ)^(2*n-j) :=
      sum_congr rfl fun Y hY => by rw [(mem_filter.mp hY).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      gcongr

theorem weight_le (hp : p.Prime) {j : ℕ} (hj : j ≤ 2*n) (a : ℕ) :
    (a:ℝ) * (2*(p:ℝ)^(2*n-j)) ≤
      2*((p:ℝ)^(2*n))^2 * ((2:ℝ)^j * ((a:ℝ)/((p:ℝ)^j)^2) / 2^(2*n)) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hp2 (2*n-j)
  conv_rhs =>
    rw [show (p:ℝ)^(2*n) = (p:ℝ)^(2*n-j) * p^j by rw [← pow_add,Nat.sub_add_cancel hj],
      show (2:ℝ)^(2*n) = (2:ℝ)^(2*n-j) * 2^j by rw [← pow_add,Nat.sub_add_cancel hj]]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) a)]

theorem support_mass (hp : p.Prime) (S : Finset (SL ℚ)) (b : SL ℚ → ℕ)
    (hs : ∀ x ∈ S, e p x = n) (T : ℕ → Finset (SL ℚ))
    (hq : ∀ x ∈ S, ∀ v ∈ S, b x = b v → v⁻¹*x ∈ T (e p (v⁻¹*x)))
    (K : ℕ) :
    support S (location p) b ≤ 2*((p:ℝ)^(2*n))^2 *
      (mass (fun j => ((T j).card:ℝ)/((p:ℝ)^j)^2) (2*n+K) / 2^(2*n)) := by
  refine (support_shells hp S b hs T hq).trans ?_
  unfold mass
  rw [Finset.sum_div,mul_sum]
  refine le_trans (b := ∑ j ∈ range (2*n+1), 2*((p:ℝ)^(2*n))^2 *
    ((2:ℝ)^j * (((T j).card:ℝ)/((p:ℝ)^j)^2) / 2^(2*n))) ?_ ?_
  · exact sum_le_sum fun j hj => weight_le hp (Nat.le_of_lt_succ (mem_range.mp hj)) _
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)

end Route.Place
end
end

-- Source module PlaceMultiplier
section

/-!
# Common multipliers of two representations of the same quotient

The estimate is simultaneous at all finite places. It bounds the
ordinary denominator of the common left multiplier, even if that
multiplier is not integral.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator

variable {p n j m D : ℕ} {X V X' V' : SL ℚ} {A : Finset (SL ℚ)}
  {u v w z : List (SL ℚ)} {h k h' k' : SL ℚ}

theorem multiplier (hp : p.Prime)
    (hx : e p X = n) (hv : e p V = n) (hx' : e p X' = n) (hv' : e p V' = n)
    (he : V⁻¹*X = V'⁻¹*X') :
    e p (X'*X⁻¹) ≤ overlap p V X := by
  let Y := V⁻¹*X
  have h₁ : meet p X Y = e p Y :=
    midpoint_prefix hx (by simpa [Y] using hv)
  have h₂ : meet p X' Y = e p Y :=
    midpoint_prefix hx' (by unfold Y; rw [he]; simpa using hv')
  have h₃ : e p Y ≤ meet p X' X :=
    meet_trans hp h₂.ge (by rw [meet_comm,h₁])
  have h₄ := meet_add p X' X
  have h₅ := overlap_add p V X
  unfold Y at h₃
  omega

theorem e_clear (_hp : p.Prime) (hx : Clears D X) (hd : ¬ p ∣ D) : e p X = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h => hd (h.trans (((exact_den _).2 _).mp hx))

theorem e_integral (hp : p.Prime) (hx : Clears 1 X) : e p X = 0 :=
  e_clear hp hx hp.not_dvd_one

theorem prefix_overlap (a : Alphabet p n A) (hu : Letters A u) (hv : Letters A v)
    (h₁ : j ≤ u.length) (h₂ : j ≤ v.length) (hd : u.take j ≠ v.take j)
    (hh : e p h = 0) (hk : e p k = 0) :
    overlap p (v.prod*k) (u.prod*h) < 2*(j*n) := by
  rw [overlap_right _ _ hk hh,overlap_comm]
  exact lt_of_not_ge (fun h => hd (a.decode hu hv h₁ h₂ h))

/-- Common exact denominator and simultaneous reading at all its primes. -/
structure Code (D : ℕ) (A : Finset (SL ℚ)) : Prop where
  pos : 0 < D
  clears : ∀ x ∈ A, Clears D x
  localCode : ∀ p : ℕ, p.Prime → p ∣ D → Alphabet p (D.factorization p) A

theorem Code.height (a : Code D A) (hp : p.Prime) (hu : Letters A u)
    (hh : Clears 1 h) :
    e p (u.prod*h) = u.length * D.factorization p := by
  rw [e_mul_zero u.prod (e_integral hp hh)]
  by_cases hd : p ∣ D
  · exact (a.localCode p hp hd).prod_height hu
  rw [Nat.factorization_eq_zero_of_not_dvd hd,mul_zero]
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨hx,hw⟩ := letters_cons.mp hu
    rw [List.prod_cons,zero_mul_e (e_clear hp (a.clears x hx) hd),ih hw]

theorem Code.exact (a : Code D A) (hu : Letters A u) (hh : Clears 1 h) :
    ExactDen (D^u.length) (u.prod*h) := by
  have he : (denominator (u.prod*h)).factorization = (D^u.length).factorization := by
    ext p
    by_cases hp : p.Prime
    · simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,e] using
        a.height hp hu hh
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]
  have he' : denominator (u.prod*h) = D^u.length := by
    apply Nat.dvd_antisymm
    · exact (Nat.factorization_le_iff_dvd (exact_den _).1.ne'
        (pow_ne_zero _ a.pos.ne')).mp he.le
    · exact (Nat.factorization_le_iff_dvd (pow_ne_zero _ a.pos.ne')
        (exact_den _).1.ne').mp he.ge
  rw [← he']
  exact exact_den _

theorem Code.multiplier_dvd (a : Code D A) (hu : Letters A u) (hv : Letters A v)
    (hw : Letters A w) (hz : Letters A z)
    (lu : u.length = m) (lv : v.length = m) (lw : w.length = m) (lz : z.length = m)
    (hh : Clears 1 h) (hk : Clears 1 k) (hh' : Clears 1 h') (hk' : Clears 1 k')
    (hj : j ≤ m) (hd : u.take j ≠ v.take j)
    (he : (v.prod*k)⁻¹*(u.prod*h) = (z.prod*k')⁻¹*(w.prod*h')) :
    denominator ((w.prod*h')*(u.prod*h)⁻¹) ∣ D^(2*j) := by
  apply (Nat.factorization_le_iff_dvd (exact_den _).1.ne' (pow_ne_zero _ a.pos.ne')).mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  have h₁ := a.height hp hu hh
  have h₂ := a.height hp hv hk
  have h₃ := a.height hp hw hh'
  have h₄ := a.height hp hz hk'
  rw [lu] at h₁
  rw [lv] at h₂
  rw [lw] at h₃
  rw [lz] at h₄
  change e p _ ≤ _
  by_cases hd' : p ∣ D
  · refine (multiplier hp h₁ h₂ h₃ h₄ he).trans ?_
    rw [mul_assoc]
    exact (prefix_overlap (a.localCode p hp hd') hu hv (by omega) (by omega) hd
      (e_integral hp hh) (e_integral hp hk)).le
  · have h₅ := e_mul_le p (w.prod*h') (u.prod*h)⁻¹
    rw [e_inv,h₃,h₁,Nat.factorization_eq_zero_of_not_dvd hd',mul_zero,zero_add] at h₅
    exact h₅.trans (Nat.zero_le _)

theorem Alphabet.unique_product (a : Alphabet p n A) (hu : Letters A u)
    (hv : Letters A v) (hh : Clears 1 h) (hk : Clears 1 k)
    (he : u.prod*h = v.prod*k) : u = v ∧ h = k := by
  have hv' := congrArg (vertex p) he
  rw [vertex_mul a.prime _ (e_integral a.prime hh),vertex_mul a.prime _ (e_integral a.prime hk)]
    at hv'
  have huv := a.injective hu hv hv'
  rw [huv] at he
  exact ⟨huv,mul_left_cancel he⟩

end Route.Place
end
end
