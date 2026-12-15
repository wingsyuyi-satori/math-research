module

public import SmoothTransfer
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

-- Source module SmoothPool
section

/-!
# One exponent for an arbitrary subset of shifted-smooth primes

The proof bounds the exponent by x^(z+1), independently of the size
of the selected subset. We use the largest power below x for every
base from 2 to z. Including composite bases only enlarges the bound.
-/

namespace Route.Smooth

variable {x z m p : ℕ} {S : Finset ℕ}

def common (x z : ℕ) : ℕ :=
  ∏ r ∈ Finset.range (z+1), if 2 ≤ r then r^Nat.log r x else 1

def Good (p x z ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ ≠ p ∧ ℓ ≤ x ∧ ∀ r : ℕ, r.Prime → r ∣ ℓ-1 → r ≤ z

theorem common_pos (x z : ℕ) : 0 < common x z := by
  apply Finset.prod_pos
  intro r _
  split_ifs with h
  · exact pow_pos (by omega : 0 < r) _
  · exact Nat.one_pos

theorem common_le (hx : 0 < x) (z : ℕ) : common x z ≤ x^(z+1) := by
  calc
    common x z ≤ ∏ _r ∈ Finset.range (z+1), x := by
      apply Finset.prod_le_prod
      intro r _
      split_ifs
      · exact Nat.pow_log_le_self _ hx.ne'
      · exact hx
    _ = _ := by rw [Finset.prod_const,Finset.card_range]

theorem dvd_common (hm : 0 < m) (hl : m ≤ x)
    (hs : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ z) : m ∣ common x z := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro r k hr h
  by_cases hk : k = 0
  · simp [hk]
  have hrz := hs r hr ((dvd_pow_self r hk).trans h)
  have hd := Nat.le_log_of_pow_le hr.one_lt ((Nat.le_of_dvd hm h).trans hl)
  refine (pow_dvd_pow r hd).trans ?_
  have hmem : r ∈ Finset.range (z+1) := Finset.mem_range.mpr (by omega)
  have he := Finset.dvd_prod_of_mem
    (fun t => if 2 ≤ t then t^Nat.log t x else 1) hmem
  rw [ite_eq_left hr.two_le] at he
  exact he

theorem pool_divides (hp : p.Prime) (hs : ∀ ℓ ∈ S, Good p x z ℓ) :
    (∏ ℓ ∈ S, (ℓ:ℤ)) ∣ (p:ℤ)^(common x z)-1 := by
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hne
    change IsCoprime (a:ℤ) (b:ℤ)
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.coprime_primes (hs _ ha).1 (hs _ hb).1).mpr hne
  intro ℓ hℓ
  obtain ⟨hl,hne,hx,hsmooth⟩ := hs ℓ hℓ
  obtain ⟨k,hk⟩ := dvd_common (Nat.sub_pos_of_lt hl.one_lt)
    ((Nat.sub_le ℓ 1).trans hx) hsmooth
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hl
    ((Nat.coprime_primes hp hl).mpr hne.symm)).pow k
  rw [one_pow,←pow_mul,←hk] at he
  simpa only [Nat.cast_one,Nat.cast_pow] using Nat.modEq_iff_dvd.mp he.symm

set_option exponentiation.threshold 512 in
/-- An all-integer choice of scales. The shifted-prime exponent 0.2961
is below 98/330. Only the fit of the selected exponent is proved here. -/
theorem scale_fits {t n : ℕ} (ht : 660 ≤ t) (hn : 2^(t^100) ≤ n) :
    common (t^330) (t^98) ≤ n := by
  have ht0 : 0 < t := by omega
  have ht1 : 1 ≤ t^98 := pow_pos ht0 _
  calc
    _ ≤ (t^330)^(t^98+1) := common_le (pow_pos ht0 _) _
    _ ≤ ((2^t)^330)^(t^98+1) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (show t < 2^t from Nat.lt_two_pow_self).le _) _
    _ ≤ 2^(t^100) := by
      refine le_trans (le_of_eq ?_) (Nat.pow_le_pow_right (n:=2) (i:=t*330*(t^98+1)) (by decide) ?_)
      · exact (congrArg (fun a : ℕ => a^(t^98+1)) (pow_mul (2:ℕ) t 330).symm).trans
          (pow_mul (2:ℕ) (t*330) (t^98+1)).symm
      calc
        t*330*(t^98+1) ≤ t*330*(2*t^98) := Nat.mul_le_mul_left _ (by omega)
        _ = 660*t^99 := by rw [pow_succ t 98]; ring
        _ ≤ t*t^99 := Nat.mul_le_mul_right _ ht
        _ = _ := (pow_succ' t 99).symm
    _ ≤ _ := hn

/-- The analytic input may now be stated as the existence of a subset.
The integer scale t is free, and only its lower bound depends on the
fixed numerator and the prime. -/
def Products (cap : ℕ → ℕ) : Prop :=
  ∀ (s : ℤ) (p : ℕ), s ≠ 0 → p.Prime → s.natAbs.Coprime p →
    ∃ N : ℕ, ∀ n ≥ N, ∀ A u : ℤ, IsCoprime A u → u ≠ 0 → u.natAbs ≤ cap n →
      ∃ (k v : ℤ) (t j : ℕ) (S : Finset ℕ), 660 ≤ t ∧ 2^(t^100) ≤ n ∧
        0 < j ∧ j ≤ n ∧ v = A*s-u-k*s*u ∧ v ≠ 0 ∧
        (∀ ℓ ∈ S, Good p (t^330) (t^98) ℓ) ∧
        v^2 ∣ 1-(p:ℤ)^j*(∏ ℓ ∈ S, (ℓ:ℤ))

theorem products_suffice {cap : ℕ → ℕ} (h : Products cap) :
    Transfer.Congruences cap := by
  intro s p hs hp hcop
  obtain ⟨N,hN⟩ := h s p hs hp hcop
  refine ⟨N,?_⟩
  intro n hn A u ha hu hb
  obtain ⟨k,v,t,j,S,ht,hfit,hj,hjn,he,hv,hgood,hd⟩ := hN n hn A u ha hu hb
  refine ⟨k,v,_,j,_,hj,common_pos _ _,?_,he,hv,hd,pool_divides hp hgood⟩
  have := scale_fits ht hfit
  omega

end Route.Smooth
end

-- Source module SubsetMass
section

/-!
# A lower bound at the identity for a subset product

We count subsets with labels, even if different labels have equal
values. The step values must be invertible, but the finite ambient
monoid itself need not be a group.
-/

namespace Route.Binary

variable {M : Type*} [CommMonoid M] [DecidableEq M] [Fintype M]
variable {f : ℕ → M} {a : ℕ} {S : Finset ℕ} {x : M}

def mass (f : ℕ → M) (S : Finset ℕ) (x : M) : ℕ :=
  ∑ T ∈ S.powerset, if ∏ i ∈ T, f i = x then 1 else 0

def states (f : ℕ → M) (S : Finset ℕ) : Finset M :=
  Finset.univ.filter fun x => 0 < mass f S x

theorem mem_states : x ∈ states f S ↔ 0 < mass f S x := by
  simp [states]

omit [Fintype M] in
theorem split_mass (ha : a ∉ S) (u : Mˣ) (hu : f a = u) (x : M) :
    mass f (insert a S) x = mass f S x + mass f S (↑u⁻¹*x) := by
  unfold mass
  rw [Finset.sum_powerset_insert ha]
  congr 1
  apply Finset.sum_congr rfl
  intro T ht
  have h : a ∉ T := fun h => ha (Finset.mem_powerset.mp ht h)
  rw [Finset.prod_insert h,hu]
  have he : (u:M)*(∏ i ∈ T, f i) = x ↔ (∏ i ∈ T, f i) = ↑u⁻¹*x := by
    constructor
    · intro hx
      rw [←hx,←mul_assoc]
      simp
    · intro hx
      rw [hx,←mul_assoc]
      simp
  simp only [he]

omit [Fintype M] in
theorem empty_mass (f : ℕ → M) (x : M) : mass f ∅ x = if 1=x then 1 else 0 := by
  rw [mass,Finset.powerset_empty,Finset.sum_singleton,Finset.prod_empty]

omit [Fintype M] in
theorem mass_one_pos (h : ∀ i ∈ S, IsUnit (f i)) : 0 < mass f S 1 := by
  induction S using Finset.induction_on with
  | empty => simp [empty_mass]
  | @insert a S ha ih =>
    obtain ⟨u,hu⟩ := h a (Finset.mem_insert_self _ _)
    rw [split_mass ha u hu.symm]
    exact Nat.add_pos_left (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) _

/-- If the state set did not grow, multiplication by the step permutes it. -/
theorem permute_if_equal (ha : a ∉ S) (u : Mˣ) (hu : f a = u)
    (he : states f (insert a S) = states f S)
    (hx : x ∈ states f S) : ↑u⁻¹*x ∈ states f S := by
  let F : M → M := fun y => (u:M)*y
  have hle : (states f S).image F ⊆ states f S := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [←he,mem_states,split_mass ha u hu]
    have hz' : ↑u⁻¹*F z = z := by unfold F; rw [←mul_assoc]; simp
    rw [hz']
    exact Nat.add_pos_right _ (mem_states.mp hz)
  have hin : Function.Injective F := by
    intro y z h
    have h' := congrArg (fun w : M => ↑u⁻¹*w) h
    simpa [F,←mul_assoc] using h'
  have heq := Finset.eq_of_subset_of_card_le hle (Finset.card_image_of_injective _ hin).ge
  rw [←heq] at hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  simpa [F,←mul_assoc] using hy

/-- A doubling of the number of subsets either raises the minimum
multiplicity by a factor of two or consumes a new state. -/
theorem lower (h : ∀ i ∈ S, IsUnit (f i)) (hx : 0 < mass f S x) :
    2^(S.card+1) ≤ 2^(states f S).card * mass f S x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have hs : states f ∅ = {1} := by
      ext y
      rw [mem_states,empty_mass]
      by_cases hy : y = 1 <;> simp [eq_comm,hy]
    rw [hs,Finset.card_singleton,Finset.card_empty]
    omega
  | @insert a S ha ih =>
    obtain ⟨u,hu⟩ := h a (Finset.mem_insert_self _ _)
    have hs : ∀ i ∈ S, IsUnit (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hle : states f S ⊆ states f (insert a S) := by
      intro y hy
      rw [mem_states,split_mass ha u hu.symm]
      exact Nat.add_pos_left (mem_states.mp hy) _
    rw [Finset.card_insert_of_notMem ha]
    by_cases he : states f (insert a S) = states f S
    · have hy := mem_states.mpr hx
      rw [he] at hy
      have hz := permute_if_equal ha u hu.symm he hy
      rw [he,split_mass ha u hu.symm,mul_add,pow_succ _ (S.card+1),mul_two]
      exact Nat.add_le_add (ih hs (mem_states.mp hy)) (ih hs (mem_states.mp hz))
    · have hc := Finset.card_lt_card (show states f S ⊂ states f (insert a S) from
        ⟨hle,fun h' => he (Finset.Subset.antisymm h' hle)⟩)
      have hm : 2^(S.card+1) ≤ 2^(states f S).card * mass f (insert a S) x := by
        rw [split_mass ha u hu.symm] at hx ⊢
        by_cases hx' : 0 < mass f S x
        · exact (ih hs hx').trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        · have hy : 0 < mass f S (↑u⁻¹*x) := by omega
          exact (ih hs hy).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      calc
        _ = 2*2^(S.card+1) := pow_succ' _ _
        _ ≤ 2*(2^(states f S).card * mass f (insert a S) x) := Nat.mul_le_mul_left _ hm
        _ ≤ _ := by
          rw [←mul_assoc,←pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc)

theorem at_one (h : ∀ i ∈ S, IsUnit (f i)) :
    2^(S.card+1) ≤ 2^(Fintype.card M) * mass f S 1 :=
  (lower h (mass_one_pos h)).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Finset.card_le_univ _)))

end Route.Binary
end

-- Source module SubsetCharacters
section

/-!
# A subset product from the part of the character spectrum above a divisor

No cancellation estimate is required for characters which factor through
the fixed modulus m. Their combined contribution is positive and the
lower bound is independent of the number of steps.
-/

noncomputable section
namespace Route.Characters

open DirichletCharacter Finset

abbrev Char (n : ℕ) := DirichletCharacter ℂ n

variable {m n a : ℕ} {S : Finset ℕ}

def weight (a : ℕ) (S : Finset ℕ) (χ : Char n) : ℂ :=
  χ a * ∏ l ∈ S, (1 + χ l)

def low (h : m ∣ n) : Finset (Char n) := by
  classical
  exact univ.image (changeLevel (R:=ℂ) h)

theorem change_value (χ : Char m) (h : m ∣ n) {l : ℕ} (hl : l.Coprime n) :
    changeLevel h χ (l:ZMod n) = χ (l:ZMod m) := by
  have hcop : IsCoprime (l:ℤ) (n:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hl
  simpa only [Int.cast_natCast] using changeLevel_eq_cast_of_dvd' χ h hcop

theorem change_weight (h : m ∣ n) (ha : a.Coprime n)
    (hS : ∀ l ∈ S, l.Coprime n) (χ : Char m) :
    weight a S (changeLevel h χ) = weight a S χ := by
  rw [weight,weight,change_value _ _ ha]
  congr 1
  apply prod_congr rfl
  intro l hl
  rw [change_value _ _ (hS l hl)]

theorem total [NeZero n] (a : ℕ) (S : Finset ℕ) :
    ∑ χ : Char n, weight a S χ =
      (n.totient:ℂ) * ∑ T ∈ S.powerset,
        if (a:ZMod n)*(∏ l ∈ T, (l:ZMod n)) = 1 then (1:ℂ) else 0 := by
  have hw (χ : Char n) :
      weight a S χ = ∑ T ∈ S.powerset, χ ((a:ZMod n)*(∏ l ∈ T, (l:ZMod n))) := by
    rw [weight,prod_one_add,mul_sum]
    apply sum_congr rfl
    intro T _
    rw [map_mul,map_prod]
  simp_rw [hw]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T _
  rw [sum_characters_eq]
  split <;> simp

theorem low_sum [NeZero n] [NeZero m] (h : m ∣ n)
    (ha : a.Coprime n) (h₁ : (a:ZMod m) = 1)
    (hS : ∀ l ∈ S, l.Coprime n) :
    ∑ χ ∈ low h, weight a S χ =
      (m.totient:ℂ) * (Binary.mass (fun l : ℕ => (l:ZMod m)) S 1 : ℂ) := by
  classical
  have he : ∑ χ ∈ low h, weight a S χ = ∑ χ : Char m, weight a S χ := by
    unfold low
    rw [sum_image (changeLevel_injective h).injOn]
    exact sum_congr rfl (fun χ _ => change_weight h ha hS χ)
  rw [he,total,Binary.mass,Nat.cast_sum]
  simp [h₁]

theorem low_bound [NeZero n] [NeZero m] (h : m ∣ n)
    (ha : a.Coprime n) (h₁ : (a:ZMod m) = 1)
    (hS : ∀ l ∈ S, l.Coprime n) :
    (2:ℝ)^(S.card+1) ≤ 2^m * ‖∑ χ ∈ low h, weight a S χ‖ := by
  have hu : ∀ l ∈ S, IsUnit (l:ZMod m) := by
    intro l hl
    exact (ZMod.isUnit_iff_coprime _ _).mpr ((hS l hl).of_dvd_right h)
  have hb := Binary.at_one (f:=fun l : ℕ => (l:ZMod m)) hu
  rw [ZMod.card] at hb
  rw [low_sum h ha h₁ hS,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  have ht : 0 < m.totient := Nat.totient_pos.mpr (NeZero.pos _)
  exact_mod_cast hb.trans (Nat.mul_le_mul_left _
    (le_mul_of_one_le_left (Nat.zero_le _) ht))

theorem hit [NeZero n] [NeZero m] (h : m ∣ n)
    (ha : a.Coprime n) (h₁ : (a:ZMod m) = 1)
    (hS : ∀ l ∈ S, l.Coprime n)
    (htail : letI := Classical.decEq (Char n)
             (2:ℝ)^m * ∑ χ ∈ univ \ low h, ‖weight a S χ‖ < 2^(S.card+1)) :
    ∃ T ⊆ S, (a:ZMod n)*(∏ l ∈ T, (l:ZMod n)) = 1 := by
  classical
  by_contra! hb
  have hz : ∑ χ : Char n, weight a S χ = 0 := by
    rw [total]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro T hT
    exact ite_eq_right (hb T (mem_powerset.mp hT))
  have he := sum_sdiff (subset_univ (low h)) (f:=weight a S)
  rw [hz] at he
  have hlu : ‖∑ χ ∈ low h, weight a S χ‖ ≤
      ∑ χ ∈ univ \ low h, ‖weight a S χ‖ := by
    rw [eq_neg_of_add_eq_zero_right he,norm_neg]
    exact norm_sum_le _ _
  exact (not_lt.mpr ((low_bound h ha h₁ hS).trans
    (mul_le_mul_of_nonneg_left hlu (by positivity)))) htail

end Route.Characters
end
end

-- Source module CharacterDecay
section

/-!
# Uniform decay away from the low-conductor characters

All bounds are explicit and the conclusion is an actual subset,
including the possibility of the empty subset. The inequality needed
from the analytic argument involves only real parts of prime sums.
-/

noncomputable section
namespace Route.Characters

open DirichletCharacter Finset Real

theorem one_add_bound {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1+z‖ ≤ 2*Real.exp ((z.re-1)/4) := by
  have h : ‖1+z‖^2 = 1+2*z.re+‖z‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im]
    ring
  have he : (2*Real.exp ((z.re-1)/4))^2 = 4*Real.exp ((z.re-1)/2) := by
    rw [mul_pow,sq (Real.exp _),←Real.exp_add]
    ring_nf
  have hb := Real.add_one_le_exp ((z.re-1)/2)
  have hl : ‖1+z‖^2 ≤ (2*Real.exp ((z.re-1)/4))^2 := by
    rw [he,h]
    nlinarith only [hz,norm_nonneg z,hb]
  exact le_of_sq_le_sq hl (by positivity)

variable {m n a : ℕ} {S : Finset ℕ}

def meanSum (S : Finset ℕ) (χ : Char n) : ℝ := ∑ l ∈ S, (χ l).re

theorem decay (χ : Char n) (a : ℕ) (hb : meanSum S χ ≤ 3/4 * (S.card:ℝ)) :
    ‖weight a S χ‖ ≤ 2^S.card * Real.exp (-(S.card:ℝ)/16) := by
  rw [weight,norm_mul,norm_prod]
  calc
    _ ≤ ∏ l ∈ S, ‖1+χ l‖ := mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
    _ ≤ ∏ l ∈ S, (2*Real.exp (((χ l).re-1)/4)) := by
      apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      intro l _
      exact one_add_bound (χ.norm_le_one _)
    _ = 2^S.card * Real.exp ((meanSum S χ-S.card)/4) := by
      rw [prod_mul_distrib,prod_const,←Real.exp_sum,←Finset.sum_div,
        Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hb])) (by positivity)

theorem subset_product [NeZero n] [NeZero m] (h : m ∣ n)
    (ha : a.Coprime n) (h₁ : (a:ZMod m) = 1)
    (hS : ∀ l ∈ S, l.Coprime n)
    (hlarge : (2:ℝ)^m * n < Real.exp ((S.card:ℝ)/16))
    (hgood : ∀ χ : Char n, ¬ χ.FactorsThrough m → meanSum S χ ≤ 3/4*(S.card:ℝ)) :
    ∃ T ⊆ S, (a:ZMod n)*(∏ l ∈ T, (l:ZMod n)) = 1 := by
  classical
  apply hit h ha h₁ hS
  let H : Finset (Char n) := univ \ low h
  have hcount : (H.card:ℝ) ≤ n := by
    have he : Fintype.card (Char n) = n.totient := by
      rw [←Nat.card_eq_fintype_card]
      exact card_eq_totient_of_hasEnoughRootsOfUnity ℂ n
    exact_mod_cast ((Finset.card_le_univ H).trans (he.le.trans (Nat.totient_le n)))
  have hb (χ : Char n) (hχ : χ ∈ H) : ¬ χ.FactorsThrough m := by
    rintro ⟨_,χ',he⟩
    exact (Finset.mem_sdiff.mp hχ).2 (Finset.mem_image.mpr ⟨χ',Finset.mem_univ _,he.symm⟩)
  have hu : ∑ χ ∈ H, ‖weight a S χ‖ ≤
      (n:ℝ)*(2^S.card * Real.exp (-(S.card:ℝ)/16)) := by
    calc
      _ ≤ ∑ _χ ∈ H, (2^S.card * Real.exp (-(S.card:ℝ)/16)) :=
        sum_le_sum fun χ hχ => decay χ a (hgood χ (hb χ hχ))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcount (by positivity)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by positivity)) ?_
  have he := (mul_lt_mul_of_pos_right hlarge
    (by positivity : 0 < 2^S.card * Real.exp (-(S.card:ℝ)/16)))
  rw [mul_assoc] at he
  apply he.trans_le
  rw [mul_left_comm,←Real.exp_add,show (S.card:ℝ)/16 + -(S.card:ℝ)/16 = 0 by ring,
    Real.exp_zero,mul_one,pow_succ]
  linarith only [show (0:ℝ) ≤ 2^S.card by positivity]

end Route.Characters
end
end

-- Source module PrimeSpectrum
section

/-!
# From a primitive character estimate to the exact congruence group

All hypotheses on the prime set are uniform in the primitive top
coordinate. The set can depend on the entire column and the scale.
-/

namespace Route.Spectrum

open Claim.IV Claim.Greenberg DirichletCharacter Characters Smooth

/-- A pool of shifted-smooth primes with small character sums outside the
fixed part m of the modulus. The exponent j will be the totient of m. -/
def Pool (p m t v : ℕ) (S : Finset ℕ) : Prop :=
  0 < v ∧ 0 < m ∧ m ∣ v^2 ∧ p.Coprime (v^2) ∧
    (∀ l ∈ S, Good p (t^330) (t^98) l ∧ l.Coprime (v^2)) ∧
    (2:ℝ)^m * ((v^2:ℕ):ℝ) < Real.exp ((S.card:ℝ)/16) ∧
    ∀ χ : Characters.Char (v^2), ¬χ.FactorsThrough m → meanSum S χ ≤ 3/4*(S.card:ℝ)

variable {p m t v : ℕ} {S : Finset ℕ}

theorem choose (h : Pool p m t v S) :
    ∃ T ⊆ S, (v:ℤ)^2 ∣ 1-(p:ℤ)^m.totient*(∏ l ∈ T, (l:ℤ)) := by
  obtain ⟨hv,hm,hd,hp,hs,hsize,hgood⟩ := h
  let _ : NeZero (v^2) := ⟨by positivity⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  have he : ((p^m.totient:ℕ):ZMod m) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.ModEq.pow_totient (hp.of_dvd_right hd))
  obtain ⟨T,hT,hx⟩ := Characters.subset_product hd (hp.pow_left m.totient)
    he (fun l hl => (hs l hl).2) hsize hgood
  refine ⟨T,hT,?_⟩
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hx ⊢
  rw [hx,sub_self]

/-- A purely arithmetic hypothesis after the two group counts have
been separated out. It does not assert the existence of a subset
product, a word, or a matrix in the two-generator subgroup. -/
def Supply (cap : ℕ → ℕ) : Prop :=
  ∀ (s : ℤ) (p : ℕ), s ≠ 0 → p.Prime → s.natAbs.Coprime p →
    ∃ N : ℕ, ∀ n ≥ N, ∀ A u : ℤ, IsCoprime A u → u ≠ 0 → u.natAbs ≤ cap n →
      ∃ (k : ℤ) (t v m : ℕ) (S : Finset ℕ), 660 ≤ t ∧ 2^(t^100) ≤ n ∧
        m ≤ n ∧ (v:ℤ) = A*s-u-k*s*u ∧ Pool p m t v S

variable {cap : ℕ → ℕ}

theorem products (h : Supply cap) : Products cap := by
  intro s p hs hp hsp
  obtain ⟨N,hN⟩ := h s p hs hp hsp
  refine ⟨N,?_⟩
  intro n hn A u ha hu hb
  obtain ⟨k,t,v,m,S,ht,htn,hm,he,hpool⟩ := hN n hn A u ha hu hb
  obtain ⟨T,hT,hd⟩ := choose hpool
  refine ⟨k,v,t,m.totient,T,ht,htn,Nat.totient_pos.mpr hpool.2.1,
    (Nat.totient_le m).trans hm,he,?_,fun l hl => (hpool.2.2.2.2.1 l (hT hl)).1,hd⟩
  exact_mod_cast hpool.1.ne'

theorem congruences (h : Supply cap) : Transfer.Congruences cap :=
  products_suffice (products h)

end Route.Spectrum
end
