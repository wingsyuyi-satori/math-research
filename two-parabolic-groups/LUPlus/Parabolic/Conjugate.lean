module

public import LUPlus.Parabolic.Pair
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Intertwining and the parabolic subgroup test -/

namespace LU.Parabolic
open Matrix.SpecialLinearGroup

variable {X Y X' Y' : SL2Q} {D : R}

private theorem link_inv (h : X.val * D = D * Y.val) :
    (X⁻¹).val * D = D * (Y⁻¹).val := by
  have hh := congrArg (fun M : R => (X⁻¹).val * M * (Y⁻¹).val) h
  rw [← mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul,
      mul_assoc _ (D * Y.val), mul_assoc D, ← coe_mul, mul_inv_cancel,
      coe_one,mul_one] at hh
  exact hh.symm

theorem link (hx : X.val * D = D * X'.val) (hy : Y.val * D = D * Y'.val) (g : F) :
    (pair X Y g).val * D = D * (pair X' Y' g).val := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of i =>
    cases i
    · change (pair X Y a).val * D = D * (pair X' Y' a).val
      simpa using hx
    · change (pair X Y b).val * D = D * (pair X' Y' b).val
      simpa using hy
  | inv_of i ih =>
    rw [map_inv,map_inv]
    exact link_inv ih
  | mul u v ihu ihv =>
    rw [map_mul, map_mul, coe_mul, coe_mul, mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]

theorem marked_link (hd : D.det ≠ 0) (hx : X.val * D = D * X'.val)
    (hy : Y.val * D = D * Y'.val) : Marked X Y ↔ Marked X' Y' := by
  have hu := isUnit_iff_ne_zero.mpr hd
  constructor
  · intro h
    apply marked_of_kernel
    intro g hg
    apply h
    rw [map_one]
    apply Subtype.ext
    have he := congrArg (fun M : R => M * D⁻¹) (link hx hy g)
    rw [hg, coe_one, mul_one, mul_assoc, Matrix.mul_nonsing_inv D hu, mul_one] at he
    exact he
  · intro h
    apply marked_of_kernel
    intro g hg
    apply h
    rw [map_one]
    apply Subtype.ext
    have he := congrArg (fun M : R => D⁻¹ * M) (link hx hy g)
    rw [hg, coe_one, one_mul, ← mul_assoc, Matrix.nonsing_inv_mul D hu, one_mul] at he
    exact he.symm

theorem det_eq (X : SL2Q) :
    X.val 0 0 * X.val 1 1 - X.val 0 1 * X.val 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using X.property

theorem conjugate_form (X : SL2Q) (d : ℚ) :
    (X * upper d * X⁻¹).val =
    !![1-X.val 0 0 * X.val 1 0 * d, (X.val 0 0)^2*d;
       -(X.val 1 0)^2*d, 1+X.val 0 0 * X.val 1 0 * d] := by
  rw [coe_mul,coe_mul,coe_inv, Matrix.adjugate_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination det_eq X
  · ring
  · ring
  · linear_combination det_eq X

/-- The square is intrinsic. A small lower-left entry produces a
two-parabolic subgroup with a small rational parameter. -/
theorem conjugate_test (X : SL2Q) (d : ℚ) :
    Marked (X * upper d * X⁻¹) (upper d) ↔ 2 ≤ |d * X.val 1 0| := by
  by_cases hz : d * X.val 1 0 = 0
  · rw [hz,abs_zero]
    have h : X * upper d * X⁻¹ * upper d = upper d * (X * upper d * X⁻¹) := by
      apply Subtype.ext
      rw [coe_mul, coe_mul (upper d), conjugate_form,upper_val]
      rcases mul_eq_zero.mp hz with h | h <;> rw [h] <;>
        ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]
    exact iff_of_false (not_marked_of_commute h) (by norm_num)
  let P : R := !![d*X.val 1 0,X.val 0 0;0,X.val 1 0]
  have hp : P.det ≠ 0 := by
    simpa [P,Matrix.det_fin_two] using mul_ne_zero hz (right_ne_zero_of_mul hz)
  let q : ℚ := -(d * X.val 1 0)^2
  have hx : (X * upper d * X⁻¹).val * P = P * (lower q).val := by
    rw [conjugate_form]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,q,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hy : (upper d).val * P = P * (upper 1).val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [marked_link hp hx hy, two_shears]
  unfold q
  rw [abs_neg,abs_pow]
  constructor
  · intro h
    nlinarith [abs_nonneg (d*X.val 1 0)]
  · intro h
    nlinarith

theorem lower_pow (x : ℚ) (n : ℕ) : lower x ^ n = lower (n*x) := by
  induction n with
  | zero =>
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ,ih]
    apply Subtype.ext
    rw [coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    ring

/-- The formal words aⁿ b a⁻ⁿ, b freely generate. Evaluate them on one
large pair to obtain injectivity before specializing to X,Y. -/
theorem marked_conjugate (h : Marked X Y) {n : ℕ} (hn : 0 < n) :
    Marked (X^n*Y*(X^n)⁻¹) Y := by
  have htest : Marked (lower 2^n * upper 1 * (lower 2^n)⁻¹) (upper 1) := by
    rw [conjugate_test,lower_pow]
    have h₁ : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    simp
    linarith
  have hs := marked_substitution (u:=a^n*b*(a^n)⁻¹) (v:=b) h (lower 2) (upper 1)
    (by simpa using htest)
  simpa using hs

end LU.Parabolic
