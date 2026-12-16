module

public import LUPlus.Simultaneous.Relation
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# The integral linear factor at a rational point

Evaluation of integer polynomials at an element of a possibly noncommutative
ring. The image of the integers is central. The factor is primitive even at
q = 0. No characteristic or cancellation assumption on the target is needed.
-/

namespace LU.Uniform

open Polynomial

noncomputable section

variable {R : Type*} [Ring R]

def atZ (x : R) : ℤ[X] →+* R :=
  Polynomial.eval₂RingHom' (Int.castRingHom R) x (fun n => Int.cast_commute n x)

@[simp] theorem atZ_X (x : R) : atZ x X = x :=
  Polynomial.eval₂_X (Int.castRingHom R) x

@[simp] theorem atZ_C (x : R) (n : ℤ) : atZ x (C n) = n :=
  Polynomial.eval₂_C (Int.castRingHom R) x

def linear (q : ℚ) : ℤ[X] := C (q.den : ℤ) * X - C q.num

theorem primitive_linear (q : ℚ) : (linear q).IsPrimitive := by
  intro r hr
  have he (i : ℕ) : r ∣ (linear q).coeff i := by
    obtain ⟨p,hp⟩ := hr
    exact ⟨p.coeff i, by rw [hp, coeff_C_mul]⟩
  have hn : r ∣ q.num := by
    have h := he 0
    simpa [linear, coeff_C_mul_X] using h
  have hd : r ∣ (q.den : ℤ) := by
    have h := he 1
    rw [linear, coeff_sub, coeff_C_mul_X, coeff_C, ite_eq_left rfl,
      ite_eq_right (by decide : (1:ℕ) ≠ 0), sub_zero] at h
    exact h
  have hc : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.Coprime] using q.reduced
  exact hc.isUnit_of_dvd' hn hd

theorem linear_dvd {q : ℚ} {p : ℤ[X]} (hz : atZ q p = 0) : linear q ∣ p := by
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (primitive_linear q)).mpr
  have hroot : X - C q ∣ p.map (Int.castRingHom ℚ) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_map]
    exact hz
  have he : (linear q).map (Int.castRingHom ℚ) = C (q.den : ℚ) * (X - C q) := by
    rw [linear, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_C]
    change C ((q.den : ℤ) : ℚ) * X - C (q.num : ℚ) = _
    rw [Int.cast_natCast, mul_sub, ← map_mul, Rat.den_mul_eq_num]
  rw [he]
  have hunit : IsUnit (C (q.den : ℚ) : ℚ[X]) :=
    (isUnit_iff_ne_zero.mpr (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).map C
  obtain ⟨u,hu⟩ := (hunit.dvd : C (q.den : ℚ) ∣ (1 : ℚ[X]))
  obtain ⟨v,hv⟩ := hroot
  refine ⟨u*v, ?_⟩
  rw [hv, mul_mul_mul_comm, ← hu, one_mul]

theorem atZ_cast (q : ℚ) (p : ℤ[X]) : (atZ q p : ℝ) = atZ (q:ℝ) p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, Rat.cast_add, hp, hr]
  | monomial i n =>
    have hc : ((q ^ i : ℚ) : ℝ) = (q : ℝ)^i := map_pow (Rat.castHom ℝ) q i
    simp [← C_mul_X_pow_eq_monomial, hc]

end
end LU.Uniform
