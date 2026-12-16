module

public import LUPlus.Uniform.LinearLaw
public import LUPlus.Trace.Obstruction

@[expose] public section

/-!
# A syllable obstruction for every nonconstant polynomial law

The extra factor X in the trace comes from the four integral coefficients.
It remains available when the polynomial itself vanishes at zero.
-/

namespace LU.Uniform
open LU.Continuant LU.Simultaneous LU.Trace Polynomial
noncomputable section

variable {p : ℤ[X]} {w : Word}

def qLift : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)

theorem qLift_X : qLift X = X := Polynomial.map_X _

theorem qLift_degree (p : ℤ[X]) : (qLift p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from
    Int.cast_injective) p

theorem symbolic_form (w : Word) :
    symbolic w =
      !![1+X*qLift (coeffs w).ul, qLift (coeffs w).up;
         X*qLift (coeffs w).lo, 1+X*qLift (coeffs w).lu] := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coeffs]
  | cons s w ih =>
    rw [symbolic_cons, ih]
    apply Matrix.ext
    intro i j
    cases s <;> fin_cases i <;> fin_cases j <;>
      simp [symbolicLetter, coeffs, prepend, Matrix.mul_apply, Fin.sum_univ_two, qLift_X] <;>
      ring

/-- A strengthened congruence stable under conjugation by either shear. -/
private def Strong (P : ℚ[X]) (M : QPMat) : Prop :=
  Multiple P (M - 1) ∧ X*P ∣ M 1 0

private theorem strong_conjugate {P : ℚ[X]} (b : Bool) (z : ℤ) (M : QPMat)
    (h : Strong P M) : Strong P (shear b z * M * shear b (-z)) := by
  refine ⟨multiple_conjugate b z M h.1,?_⟩
  cases b with
  | true => simpa [shear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using h.2
  | false =>
    have hu : P ∣ M 0 1 := by simpa using h.1 0 1
    have h₀ : P ∣ M 0 0 - 1 := by simpa using h.1 0 0
    have h₁ : P ∣ M 1 1 - 1 := by simpa using h.1 1 1
    have hh := mul_dvd_mul (dvd_refl (X : ℚ[X]))
      (dvd_mul_of_dvd_right (dvd_sub (dvd_sub h₀ h₁)
        (dvd_mul_of_dvd_right hu (C (z:ℚ)*X))) (C (z:ℚ)))
    convert dvd_add h.2 hh using 1
    simp [shear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring

private theorem strong_excludes {P : ℚ[X]} (hd : 0 < P.natDegree)
    (b : Bool) (n : ℤ) (hn : n ≠ 0) : ¬ Strong P (shear b n) := by
  intro h
  have hh : P ∣ C (n : ℚ) := by
    cases b with
    | true => simpa [shear] using h.1 0 1
    | false =>
      obtain ⟨a,ha⟩ := h.2
      change C (n : ℚ) * X = X * P * a at ha
      refine ⟨a,mul_left_cancel₀ X_ne_zero ?_⟩
      rw [mul_comm _ X, mul_assoc] at ha
      exact ha
  have he := natDegree_le_of_dvd hh (C_ne_zero.mpr (by exact_mod_cast hn))
  rw [natDegree_C] at he
  omega

private theorem strong_symbolic (hd : DividesCoeffs p w) :
    Strong (qLift p) (symbolic w) := by
  have hl := map_dvd qLift hd.1
  have hu := map_dvd qLift hd.2.1
  have hd' := map_dvd qLift hd.2.2.1
  have he := map_dvd qLift hd.2.2.2
  rw [symbolic_form]
  refine ⟨?_,mul_dvd_mul (dvd_refl X) hl⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp
  · exact dvd_mul_of_dvd_right he _
  · exact hu
  · exact dvd_mul_of_dvd_right hl _
  · exact dvd_mul_of_dvd_right hd' _

theorem coeff_gap_square (hd : DividesCoeffs p w) :
    X * (qLift p)^2 ∣ gap (symbolic w) := by
  have h : p^2 ∣ (coeffs w).lu + (coeffs w).ul := by
    rw [pow_two]
    convert dvd_sub (mul_dvd_mul hd.1 hd.2.1)
      (dvd_mul_of_dvd_right (mul_dvd_mul hd.2.2.1 hd.2.2.2) (X : ℤ[X])) using 1
    linear_combination coeff_det w
  have he := map_dvd qLift h
  rw [map_pow,map_add] at he
  convert mul_dvd_mul (dvd_refl (X : ℚ[X])) he using 1
  rw [gap, symbolic_form, Matrix.trace_fin_two]
  simp
  ring

theorem polynomial_syllables (hd : 0 < p.natDegree) (hw : Reduced w) (hne : w ≠ [])
    (h : DividesCoeffs p w) : 4 * p.natDegree + 2 ≤ syllableCount w := by
  have hp : 0 < (qLift p).natDegree := by rwa [qLift_degree]
  obtain ⟨b,hz,hn,he⟩ := compressed_form hw hne
  have hm := strong_symbolic h
  rw [he] at hm
  have hg := gap_by_invariant strong_conjugate (strong_excludes hp) b hz hn hm
  rw [← he] at hg
  have h₀ : qLift p ≠ 0 := by
    intro ha
    simp [ha] at hp
  have hh := natDegree_le_of_dvd (coeff_gap_square h) hg.1
  rw [natDegree_mul X_ne_zero (pow_ne_zero _ h₀), natDegree_X, natDegree_pow, qLift_degree] at hh
  unfold syllableCount
  omega

theorem polynomial_lower (hd : 0 < p.natDegree) {m : ℕ} (hm : 0 < m)
    (hw : Reduced w) (hne : w ≠ [])
    (h : ∀ {R : Type} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
      (atZ (x*y+y*x) p)^m = 0 → value x y w = 1) :
    4 * (m * p.natDegree) + 2 ≤ syllableCount w := by
  have hp : p ≠ 0 := by intro ha; simp [ha] at hd
  have h' : DividesCoeffs (p^m) w := by
    apply (universal_iff_coeffs _ (pow_ne_zero m hp) w).mp
    intro R inst x y hx hy he
    rw [map_pow] at he
    exact h x y hx hy he
  rw [← natDegree_pow]
  exact polynomial_syllables (by rw [natDegree_pow]; exact Nat.mul_pos hm hd) hw hne h'

theorem sharp_at_X :
    ∃ w : Word, Reduced w ∧ w.length = 8 ∧ syllableCount w = 6 ∧
      DividesCoeffs X w := by
  let w : Word := [.a,.bi,.bi,.a,.b,.ai,.ai,.b]
  refine ⟨w, by unfold w Reduced; decide, rfl, by decide, ?_⟩
  simp [DividesCoeffs, X_dvd_iff, coeff_zero_eq_eval_zero, w, coeffs, prepend]

end
end LU.Uniform
