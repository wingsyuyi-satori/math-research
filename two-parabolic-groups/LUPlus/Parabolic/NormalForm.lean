module

public import LUPlus.Parabolic.Conjugate

@[expose] public section

/-!
# Normalizing a marked pair with second trace two

In the transverse case choose a nonzero column v of Y-I. The second
basis vector is Xv-tr(X)v. The two explicit determinants below avoid
any appeal to Jordan normal form, including at repeated eigenvalues.
-/
namespace LU.Parabolic
open Matrix.SpecialLinearGroup

def tr (X : SL2Q) : ℚ := X.val.trace
def delta (X Y : SL2Q) : ℚ := tr (X*Y) - tr X

private def nil (u v w : ℚ) : R := !![u,v;w,-u]

private def step (X : SL2Q) (u v w : ℚ) : ℚ :=
  (X.val 0 0-X.val 1 1)*u + X.val 0 1*w + X.val 1 0*v

private theorem coordinates (Y : SL2Q) (hy : tr Y = 2) :
    ∃ u v w : ℚ, u^2+v*w = 0 ∧ Y.val = 1+nil u v w := by
  rw [tr,Matrix.trace_fin_two] at hy
  refine ⟨Y.val 0 0-1,Y.val 0 1,Y.val 1 0,?_,?_⟩
  · linear_combination Y.val 0 0 * hy - det_eq Y
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [nil]
    linarith

private theorem delta_eq {Y : SL2Q} {u v w : ℚ} (h : Y.val = 1+nil u v w) (X : SL2Q) :
    delta X Y = step X u v w := by
  simp only [delta,tr,coe_mul,h,Matrix.trace_fin_two]
  simp [nil,step,Matrix.mul_apply,Fin.sum_univ_two]
  ring

private def basis (X : SL2Q) (x y : ℚ) : R :=
  !![x,-X.val 1 1*x + X.val 0 1*y;
     y, X.val 1 0*x - X.val 0 0*y]

private theorem basis_left (X : SL2Q) (x y : ℚ) :
    X.val * basis X x y = basis X x y * (standard (tr X)).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basis,tr,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  · ring
  · linear_combination -x * det_eq X
  · ring
  · linear_combination -y * det_eq X

private theorem basis_right (X : SL2Q) {u v w : ℚ} (hn : u^2+v*w = 0)
    (hs : step X u v w ≠ 0) :
    ∃ x y : ℚ, (basis X x y).det ≠ 0 ∧
      (1+nil u v w) * basis X x y = basis X x y * (upper (step X u v w)).val := by
  by_cases hw : w = 0
  · have hv : v ≠ 0 := by
      intro hz
      have hu : u = 0 := by simpa [hw] using hn
      simp [step,hz,hu,hw] at hs
    refine ⟨v,-u,?_,?_⟩
    · have he : (basis X v (-u)).det = v * step X u v w := by
        simp [basis,step,Matrix.det_fin_two]
        linear_combination -X.val 0 1 * hn
      rw [he]
      exact mul_ne_zero hv hs
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [nil,basis,step,Matrix.mul_apply,Fin.sum_univ_two]
      · ring
      · linear_combination -X.val 0 1 * hn
      · linear_combination hn
      · linear_combination -X.val 1 1 * hn
  · refine ⟨u,w,?_,?_⟩
    · have he : (basis X u w).det = -w * step X u v w := by
        simp [basis,step,Matrix.det_fin_two]
        linear_combination X.val 1 0 * hn
      rw [he]
      exact mul_ne_zero (neg_ne_zero.mpr hw) hs
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [nil,basis,step,Matrix.mul_apply,Fin.sum_univ_two]
      · linear_combination hn
      · linear_combination -X.val 0 0 * hn
      · ring
      · linear_combination -X.val 1 0 * hn

theorem standard_iff (X Y : SL2Q) (hy : tr Y = 2) (hd : delta X Y ≠ 0) :
    Marked X Y ↔ Marked (standard (tr X)) (upper (delta X Y)) := by
  obtain ⟨u,v,w,hn,he⟩ := coordinates Y hy
  rw [delta_eq he] at hd ⊢
  obtain ⟨x,y,hdet,hr⟩ := basis_right X hn hd
  exact marked_link hdet (basis_left X x y) (by rw [he]; exact hr)

private theorem nil_sandwich (X : SL2Q) {u v w : ℚ} (hn : u^2+v*w = 0)
    (hs : step X u v w = 0) : nil u v w * X.val * nil u v w = 0 := by
  unfold step at hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nil,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]
  · linear_combination u * hs + X.val 1 1 * hn
  · linear_combination v * hs - X.val 0 1 * hn
  · linear_combination w * hs - X.val 1 0 * hn
  · linear_combination -u * hs + X.val 0 0 * hn

theorem degenerate (X Y : SL2Q) (hy : tr Y = 2) (hd : delta X Y = 0) :
    ¬ Marked X Y := by
  obtain ⟨u,v,w,hn,he⟩ := coordinates Y hy
  rw [delta_eq he] at hd
  have hi : step X⁻¹ u v w = 0 := by
    rw [step,coe_inv,Matrix.adjugate_fin_two]
    simp
    unfold step at hd
    linear_combination -hd
  have h₀ := nil_sandwich X hn hd
  have h₁ := nil_sandwich X⁻¹ hn hi
  have hh : X*Y*X⁻¹*Y = Y*(X*Y*X⁻¹) := by
    apply Subtype.ext
    have hxy : (X*Y*X⁻¹).val = 1 + X.val * nil u v w * (X⁻¹).val := by
      rw [coe_mul,coe_mul,he,mul_add,mul_one,add_mul,← coe_mul,
        mul_inv_cancel,coe_one]
    rw [coe_mul,coe_mul Y,hxy,he]
    have hz : X.val * nil u v w * (X⁻¹).val * nil u v w = 0 := by
      rw [mul_assoc X.val, mul_assoc X.val, h₁,mul_zero]
    have hz' : nil u v w * (X.val * nil u v w * (X⁻¹).val) = 0 := by
      rw [← mul_assoc,← mul_assoc,h₀,zero_mul]
    simp only [add_mul, mul_add, one_mul, mul_one, hz, hz', add_zero]
    abel
  intro hf
  have h := marked_conjugate hf (show 0 < 1 by decide)
  rw [pow_one] at h
  exact not_marked_of_commute hh h

end LU.Parabolic
