module

public import LUPlus.Uniform.Matches
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-!
# Complex roots and integral polynomial divisibility

Each marked relation at a nonzero complex point forces the four integral
coefficients to vanish there. An irreducible polynomial with that root
then divides each coefficient. All products remain over the integers.
-/

namespace LU.Uniform
open Polynomial
noncomputable section

abbrev CM := Matrix (Fin 2) (Fin 2) ℂ

def cLow (z : ℂ) : CM := !![0,0;z,0]
def cHigh : CM := !![0,1;0,0]

theorem cLow_sq (z : ℂ) : cLow z * cLow z = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cLow, Matrix.mul_apply, Fin.sum_univ_two]

theorem cHigh_sq : cHigh * cHigh = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cHigh, Matrix.mul_apply, Fin.sum_univ_two]

theorem cParameter (z : ℂ) : parameter (cLow z) cHigh = Matrix.scalar (Fin 2) z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parameter, cLow, cHigh, Matrix.scalar_apply]

theorem scalar_atZ (z : ℂ) (p : ℤ[X]) :
    atZ (parameter (cLow z) cHigh) p = Matrix.scalar (Fin 2) (atZ z p) := by
  rw [cParameter]
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, hp, hr]
  | monomial i n =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, atZ_C, atZ_X, map_intCast]

/-- Marked relations allow the degenerate point at zero. -/
def Related (z : ℂ) : Prop :=
  ∃ w : Word, Reduced w ∧ w ≠ [] ∧ value (cLow z) cHigh w = 1

theorem complex_form (z : ℂ) (w : Word) :
    value (cLow z) cHigh w =
      !![1+z*atZ z (coeffs w).ul, atZ z (coeffs w).up;
         z*atZ z (coeffs w).lo, 1+z*atZ z (coeffs w).lu] := by
  rw [normal_form (cLow_sq z) cHigh_sq]
  change normal _ _ (atZ (parameter (cLow z) cHigh) _) (atZ (parameter (cLow z) cHigh) _)
    (atZ (parameter (cLow z) cHigh) _) (atZ (parameter (cLow z) cHigh) _) = _
  simp only [scalar_atZ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normal, cLow, cHigh, Matrix.scalar_apply]

theorem complex_zero {z : ℂ} {w : Word} (hz : z ≠ 0)
    (h : value (cLow z) cHigh w = 1) :
    atZ z (coeffs w).lo = 0 ∧ atZ z (coeffs w).up = 0 ∧
    atZ z (coeffs w).lu = 0 ∧ atZ z (coeffs w).ul = 0 := by
  rw [complex_form] at h
  have hb (i j : Fin 2) := congrArg (fun M : CM => M i j) h
  exact ⟨by simpa [hz] using hb 1 0, by simpa using hb 0 1,
    by simpa [hz] using hb 1 1, by simpa [hz] using hb 0 0⟩

theorem rat_irred_dvd {p f : ℚ[X]} {z : ℂ} (hp : Irreducible p)
    (h₁ : eval₂RingHom (Rat.castHom ℂ) z p = 0)
    (h₂ : eval₂RingHom (Rat.castHom ℂ) z f = 0) : p ∣ f := by
  by_contra h
  obtain ⟨a,b,he⟩ := hp.coprime_iff_not_dvd.mpr h
  have hv := congrArg (eval₂RingHom (Rat.castHom ℂ) z) he
  simp only [map_add, map_mul, h₁, h₂, mul_zero, zero_add, map_one] at hv
  exact zero_ne_one hv

theorem atZ_map (z : ℂ) (p : ℤ[X]) :
    eval₂RingHom (Rat.castHom ℂ) z (p.map (Int.castRingHom ℚ)) = atZ z p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [Polynomial.map_add, map_add, hp, hr]
  | monomial i n =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      map_mul, map_pow, map_mul (atZ z), map_pow (atZ z), atZ_X, atZ_C]
    simp [coe_eval₂RingHom]

theorem primitive_nondeg {p : ℤ[X]} (hp : Irreducible p) (hd : p.natDegree ≠ 0) :
    p.IsPrimitive := by
  intro n hn
  obtain ⟨r,hr⟩ := hn
  rcases hp.isUnit_or_isUnit hr with hc|hu
  · exact isUnit_C.mp hc
  · exfalso
    have hl := natDegree_le_of_dvd (hu.dvd : r ∣ (1 : ℤ[X])) one_ne_zero
    rw [natDegree_one] at hl
    apply hd
    rw [hr, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hl), ← map_mul, natDegree_C]

theorem int_irred_dvd {p f : ℤ[X]} {z : ℂ} (hp : Irreducible p) (hd : p.natDegree ≠ 0)
    (h₁ : atZ z p = 0) (h₂ : atZ z f = 0) : p ∣ f := by
  have hpr := primitive_nondeg hp hd
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hpr).mpr
  exact rat_irred_dvd ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hpr).mp hp)
    ((atZ_map z p).trans h₁) ((atZ_map z f).trans h₂)

theorem matches_coefficients {R : Type*} [Ring R] {x y : R} (hx : x*x = 0) (hy : y*y = 0)
    {p : ℤ[X]} {w : Word} (h₁ : p ∣ (coeffs w).lo) (h₂ : p ∣ (coeffs w).up)
    (h₃ : p ∣ (coeffs w).lu) (h₄ : p ∣ (coeffs w).ul) : Matches x y p w := by
  obtain ⟨l,hl⟩ := h₁
  obtain ⟨r,hr⟩ := h₂
  obtain ⟨s,hs⟩ := h₃
  obtain ⟨t,ht⟩ := h₄
  let V := atZ (parameter x y)
  refine ⟨x*V l + y*V r + x*y*V s + y*x*V t,?_⟩
  rw [normal_form hx hy, hl, hr, hs, ht, mul_comm p l, mul_comm p r, mul_comm p s, mul_comm p t]
  simp only [normal, V, parameter, map_mul, add_mul, mul_assoc]
  abel

end
end LU.Uniform
