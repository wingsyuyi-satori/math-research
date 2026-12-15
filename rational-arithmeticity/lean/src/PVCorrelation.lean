module

public import SpecRectangle
public import IVBridge
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

-- Source module PVPrimitive
section

/-!
# Pólya–Vinogradov for a primitive character, with binary logarithms

The absolute value of the Gauss sum follows from Fourier inversion
and the exact Fourier transform of a primitive character. This also
works at composite moduli.
-/

noncomputable section
namespace Route.PV

open Finset ZMod DirichletCharacter
open scoped ComplexConjugate

variable {q H : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem gauss_abs (hp : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ = Real.sqrt q := by
  have he : (∑ j : ZMod q, stdAddChar j * χ⁻¹ (-j)) =
      star (gaussSum χ stdAddChar) := by
    rw [star_gaussSum_eq]
    unfold gaussSum
    refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ ?_
    intro j
    simp [mul_comm]
  have h₁ := congrFun (dft_dft χ) (-1)
  rw [dft_apply] at h₁
  simp only [neg_neg,mul_neg_one,smul_eq_mul,hp.fourierTransform_eq_inv_mul_gaussSum,
    map_one,mul_one,←mul_assoc,←sum_mul] at h₁
  rw [he] at h₁
  have hx := congrArg norm h₁
  rw [norm_mul,norm_star,Complex.norm_natCast,←sq] at hx
  exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hx))

theorem dft_bound (hp : χ.IsPrimitive) (j : ZMod q) : ‖𝓕 χ j‖ ≤ Real.sqrt q := by
  rw [hp.fourierTransform_eq_inv_mul_gaussSum,norm_mul,gauss_abs hp]
  exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one _ _)

theorem dft_zero (hn : χ ≠ 1) : 𝓕 χ (0:ZMod q) = 0 := by
  rw [dft_apply_zero]
  exact MulChar.sum_eq_zero_of_ne_one hn

theorem complete (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (q:ℂ) * (∑ r ∈ Icc 1 X, χ r) = ∑ j : ZMod q, kernel j X * 𝓕 χ j := by
  have he (r : ℕ) : (q:ℂ)*χ r = ∑ j : ZMod q, stdAddChar (j*(r:ZMod q))*𝓕 χ j := by
    have h := congrFun (dft_dft χ) (-(r:ZMod q))
    rw [dft_apply] at h
    simpa only [neg_neg,mul_neg,smul_eq_mul] using h.symm
  rw [mul_sum]
  simp_rw [he]
  rw [sum_comm]
  simp only [kernel,sum_mul]

theorem primitive (hp : χ.IsPrimitive) (hn : χ ≠ 1) (hH : q ≤ 2^H) (X : ℕ) :
    ‖∑ r ∈ Icc 1 X, χ r‖ ≤ 2*(H:ℝ)*Real.sqrt q := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_left _ hq
  rw [←Complex.norm_natCast q,←norm_mul,complete,Complex.norm_natCast]
  have hw : ∑ j : ZMod q, weight (-j) = ∑ j : ZMod q, weight j :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) weight
  calc
    _ ≤ ∑ j : ZMod q, ‖kernel j X * 𝓕 χ j‖ := norm_sum_le _ _
    _ ≤ ∑ j : ZMod q, ((q:ℝ)*(weight j+weight (-j)))*Real.sqrt q := by
      apply sum_le_sum
      intro j _
      by_cases hz : j = 0
      · subst j
        rw [dft_zero hn,mul_zero,norm_zero]
        unfold weight
        positivity
      · rw [norm_mul]
        exact mul_le_mul (kernel_bound hz X) (dft_bound hp j) (norm_nonneg _)
          ((norm_nonneg _).trans (kernel_bound hz X))
    _ = (q:ℝ)*(2*(∑ j : ZMod q, weight j))*Real.sqrt q := by
      rw [←sum_mul,←mul_sum,sum_add_distrib,hw,two_mul]
    _ ≤ _ := by
      rw [←mul_assoc (q:ℝ) (2*(H:ℝ)) (Real.sqrt q)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (total_weight hH) (by norm_num : (0:ℝ) ≤ 2)) hq.le) (Real.sqrt_nonneg _)

end Route.PV
end
end

-- Source module PVSift
section

/-!
# Removing multiples of a set of primes

When a primitive character is lifted, the primes of the quotient
of the two moduli can be omitted at a cost of at most four times
the square root of the quotient. No primitivity is used here.
-/

namespace Route.PV

open Finset

variable {q p m : ℕ} {S : Finset ℕ} {χ : DirichletCharacter ℂ q}

def sift (S : Finset ℕ) (X : ℕ) := (Icc 1 X).filter fun n => ∀ a ∈ S, ¬ a ∣ n

theorem mem_sift {n X : ℕ} : n ∈ sift S X ↔ 1 ≤ n ∧ n ≤ X ∧ ∀ a ∈ S, ¬ a ∣ n := by
  simp only [sift,mem_filter,mem_Icc,and_assoc]

theorem sift_mul (hp : p.Prime) (hn : p ∉ S) (hs : ∀ a ∈ S, a.Prime)
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    χ p * (∑ n ∈ sift S (X/p), χ n) =
      ∑ n ∈ (sift S X).filter (fun n => p ∣ n), χ n := by
  rw [mul_sum]
  apply sum_bij (fun n _ => p*n)
  · intro n hn'
    obtain ⟨hn₀,hl,hc⟩ := mem_sift.mp hn'
    refine mem_filter.mpr ⟨mem_sift.mpr ⟨Nat.mul_pos hp.pos hn₀,?_,?_⟩,dvd_mul_right _ _⟩
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp hl
    · intro a ha had
      rcases (hs a ha).dvd_mul.mp had with h | h
      · have he : a = p := (Nat.prime_dvd_prime_iff_eq (hs a ha) hp).mp h
        exact hn (he ▸ ha)
      · exact hc a ha h
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro n hn'
    obtain ⟨h,⟨b,rfl⟩⟩ := mem_filter.mp hn'
    obtain ⟨hb,hl,hc⟩ := mem_sift.mp h
    refine ⟨b,mem_sift.mpr ⟨?_,?_,fun a ha h => hc a ha (dvd_mul_of_dvd_right h p)⟩,rfl⟩
    · by_contra! h
      have hz : b = 0 := by omega
      rw [hz,mul_zero] at hb
      omega
    · rw [Nat.le_div_iff_mul_le hp.pos,mul_comm]
      exact hl
  · intro n _
    rw [Nat.cast_mul,map_mul]

theorem sift_step (hp : p.Prime) (hn : p ∉ S) (hs : ∀ a ∈ S, a.Prime)
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (∑ n ∈ sift (insert p S) X, χ n) =
      (∑ n ∈ sift S X, χ n) - χ p * (∑ n ∈ sift S (X/p), χ n) := by
  have he : sift (insert p S) X = (sift S X).filter (fun n => ¬p ∣ n) := by
    ext n
    simp only [mem_filter,mem_sift,forall_mem_insert]
    tauto
  rw [he,sift_mul hp hn hs,eq_sub_iff_add_eq,add_comm]
  exact sum_filter_add_sum_filter_not (sift S X) _ _

theorem sift_bound {M : ℝ}
    (hχ : ∀ X : ℕ, ‖∑ r ∈ Icc 1 X, χ r‖ ≤ M)
    (hs : ∀ a ∈ S, a.Prime) (X : ℕ) :
    ‖∑ n ∈ sift S X, χ n‖ ≤ 2^S.card*M := by
  induction S using Finset.induction_on generalizing X with
  | empty => simpa [sift] using hχ X
  | @insert p S hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ a ∈ S, a.Prime := fun a ha => hs a (mem_insert_of_mem ha)
    rw [sift_step hp hn hs',card_insert_of_notMem hn,pow_succ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,show (2:ℝ)^S.card*2*M = 2^S.card*M+2^S.card*M by ring]
    exact add_le_add (ih hs' X) ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one p)).trans
      (ih hs' (X/p)))

theorem prime_cost (hm : 0 < m) :
    (2:ℝ)^m.primeFactors.card ≤ 4*Real.sqrt m := by
  let S := m.primeFactors
  let A := S.filter fun p => p < 4
  let B := S.filter fun p => ¬p < 4
  have ha : A.card ≤ 2 := by
    have h : A ⊆ ({2,3} : Finset ℕ) := by
      intro p hp
      obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
      have h₂ := (Nat.prime_of_mem_primeFactors h₀).two_le
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_le_card h).trans (by decide)
  have hb : 4^B.card ≤ m := by
    calc
      _ = ∏ _p ∈ B, 4 := (prod_const ..).symm
      _ ≤ ∏ p ∈ B, p := prod_le_prod fun p hp => le_of_not_gt (mem_filter.mp hp).2
      _ ≤ m := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset B S (fun p => p)
        (show B ⊆ S from filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))
  have he : A.card+B.card = S.card := card_filter_add_card_filter_not (fun p => p < 4)
  have hb' : (2:ℝ)^B.card ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul,mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    exact_mod_cast hb
  change (2:ℝ)^S.card ≤ _
  rw [←he,pow_add]
  have ha' : (2:ℝ)^A.card ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha).trans (by norm_num)
  exact mul_le_mul ha' hb' (by positivity) (by norm_num)

end Route.PV
end

-- Source module PVInterval
section

/-!
# An elementary interval estimate for all nonprincipal characters

The modulus need not be the conductor. The quotient used to sift
out the extra primes is the full modulus divided by the conductor.
-/

noncomputable section
namespace Route.PV

open Finset DirichletCharacter

variable {q m d H : ℕ}

theorem unlift {r : ℕ} (hm : m ≠ 0) (hq : q = d*m) (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) :
    changeLevel hd χ r = if (∀ p ∈ m.primeFactors, ¬p ∣ r) then χ r else 0 := by
  by_cases hu : r.Coprime q
  · have h : ∀ p ∈ m.primeFactors, ¬p ∣ r := by
      intro p hp hpr
      obtain ⟨hp',hpm,_⟩ := Nat.mem_primeFactors.mp hp
      have hm' : m ∣ q := by rw [hq];exact dvd_mul_left _ _
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',hpr,hpm.trans hm'⟩) hu
    rw [ite_eq_left h,Characters.change_value χ hd hu]
  · have hw : ¬ IsUnit (r:ZMod q) := mt (ZMod.isUnit_iff_coprime r q).mp hu
    rw [MulChar.map_nonunit _ hw]
    split
    next h =>
      have h₁ : r.Coprime m := by
        by_contra hc
        obtain ⟨p,hp,hr,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        exact h p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm⟩) hr
      have h₂ : ¬r.Coprime d := fun hrd => hu (hq.symm ▸ hrd.mul_right h₁)
      exact (χ.map_nonunit (mt (ZMod.isUnit_iff_coprime r d).mp h₂)).symm
    · rfl

theorem interval [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (hb : q ≤ 2^H) (X : ℕ) :
    ‖∑ r ∈ Icc 1 X, χ r‖ ≤ 8*(H:ℝ)*Real.sqrt q := by
  obtain ⟨m,hm⟩ := χ.conductor_dvd_level
  have hm₀ : 0 < m := Nat.pos_of_ne_zero fun h => NeZero.ne q (by rw [hm,h,mul_zero])
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd := (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level).trans hb
  have hne : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hn
    rw [←χ.changeLevel_primitiveCharacter,h,changeLevel_one]
  have he : (∑ r ∈ Icc 1 X, χ r) =
      ∑ r ∈ sift m.primeFactors X, χ.primitiveCharacter r := by
    rw [sift,sum_filter]
    apply sum_congr rfl
    intro r _
    have h := unlift (r:=r) hm₀.ne' hm χ.conductor_dvd_level χ.primitiveCharacter
    rw [χ.changeLevel_primitiveCharacter] at h
    exact h
  rw [he]
  refine (sift_bound (primitive χ.primitiveCharacter_isPrimitive hne hd)
    (fun a ha => Nat.prime_of_mem_primeFactors ha) X).trans ?_
  apply (mul_le_mul_of_nonneg_right (prime_cost hm₀) (by positivity : 0 ≤
    2*(H:ℝ)*Real.sqrt χ.conductor)).trans
  have hq : Real.sqrt q = Real.sqrt χ.conductor * Real.sqrt m := by
    rw [←Real.sqrt_mul (by positivity),←Nat.cast_mul,←hm]
  rw [hq]
  exact le_of_eq (by ring)

end Route.PV
end
end

-- Source module PVCorrelation
section

/-!
# Completing the off-diagonal estimate

At most one primitive character was chosen per conductor. Distinct
conductors give a nonprincipal quotient on the product modulus.
The final arithmetic result needs only the shifted-prime input.
-/

noncomputable section
namespace Route.PV

open Finset DirichletCharacter Moment Characters Line
open Claim.IV Claim.Greenberg
open scoped ComplexConjugate

set_option exponentiation.threshold 512

variable {d e t i X : ℕ}

def quotient (χ : Characters.Char d) (ψ : Characters.Char e) :
    Characters.Char (d*e) :=
  changeLevel (Nat.dvd_mul_right d e) χ * (changeLevel (Nat.dvd_mul_left e d) ψ)⁻¹

theorem nonprincipal [NeZero (d*e)] {χ : Characters.Char d} {ψ : Characters.Char e}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hne : d ≠ e) :
    quotient χ ψ ≠ 1 := by
  intro h
  unfold quotient at h
  have he := mul_inv_eq_one.mp h
  have hc := congrArg (fun a : Characters.Char (d*e) => a.conductor) he
  change (changeLevel (Nat.dvd_mul_right d e) χ).conductor =
    (changeLevel (Nat.dvd_mul_left e d) ψ).conductor at hc
  rw [conductor_changeLevel,conductor_changeLevel,(isPrimitive_def χ).mp hχ,(isPrimitive_def ψ).mp hψ] at hc
  exact hne hc

theorem value (χ : Characters.Char d) (ψ : Characters.Char e) (r : ℕ) :
    quotient χ ψ r = χ r * conj (ψ r) := by
  by_cases h : r.Coprime (d*e)
  · rw [quotient,MulChar.mul_apply,←MulChar.star_apply',Complex.star_def,
      change_value χ _ h,change_value ψ _ h]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime r (d*e)).mp h)]
  by_cases hd : r.Coprime d
  · have he : ¬ r.Coprime e := fun he => h (hd.mul_right he)
    rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime r e).mp he),map_zero,mul_zero]
  · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime r d).mp hd),zero_mul]

theorem correlation (ht : 3520 ≤ t) : Correlation t := by
  intro i hi χ d e hd he hd' he' hd₀ he₀ hne
  let _ : NeZero (d*e) := ⟨by positivity⟩
  let D := (t^220)^(i+1)
  let H := 440*t*(i+1)
  have hb : d*e ≤ D^2 := by rw [sq];exact Nat.mul_le_mul hd' he'
  have hb' : d*e ≤ 2^H := by
    refine hb.trans ?_
    unfold D H
    rw [←pow_mul,←pow_mul]
    refine (Nat.pow_le_pow_left (show t < 2^t from Nat.lt_two_pow_self).le _).trans ?_
    rw [←pow_mul]
    exact le_of_eq (by congr 1;ring)
  have hH : 8*H ≤ t^106 := by
    calc
      _ = 3520*t*(i+1) := by unfold H;ring
      _ ≤ t*t*t^104 := Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hi
      _ = _ := by ring
  have hsq : Real.sqrt ((d*e:ℕ):ℝ) ≤ (D:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by exact_mod_cast hb⟩
  have hsum : Gram.pair (box (t^330) (i+1)) (evaluate χ) d e =
      ∑ r ∈ Icc 1 ((t^330)^(i+1)), quotient (χ d) (χ e) r := by
    unfold Gram.pair box evaluate
    apply sum_congr rfl
    intro r _
    exact (value _ _ _).symm
  rw [hsum]
  refine (interval _ (nonprincipal hd₀ he₀ hne) hb' _).trans ?_
  change _ ≤ ((D*t^106:ℕ):ℝ)
  rw [Nat.cast_mul D (t^106),mul_comm (D:ℝ)]
  exact mul_le_mul (by exact_mod_cast hH) hsq (by positivity) (by positivity)

theorem all_correlations : Correlations := ⟨3520,fun _ => correlation⟩

theorem congruences (hs : ShiftedPrimes) :
    Transfer.Congruences cap := Line.congruences hs all_correlations

end Route.PV
end
end
