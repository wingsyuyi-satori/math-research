module

public import PaperIIUniform
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace PaperII.Choices
noncomputable section


open Finset Quota Real

def partialSum (x : ℝ) (n : ℕ) := ∑ i ∈ range n, x^(2*i+1) / (2*i+1:ℝ)

theorem sharp_log {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (n : ℕ) :
    0 ≤ log ((1+x)/(1-x)) - 2*partialSum x n ∧
    log ((1+x)/(1-x)) - 2*partialSum x n ≤ 2*x^(2*n+1)/((2*n+1:ℝ)*(1-x^2)) := by
  have hl : partialSum x n ≤ 1/2*log ((1+x)/(1-x)) := sum_range_le_log_div hx hu n
  refine ⟨by linarith,?_⟩
  let F := fun y : ℝ => y^(2*n+1)/((2*n+1:ℝ)*(1-x^2)) -
    (1/2*log ((1+y)/(1-y))-partialSum y n)
  have hp : 0 < 1-x^2 := by nlinarith
  have hd (y : ℝ) (hy : y ∈ Set.Icc 0 x) :
      HasDerivAt F ((y^2)^n/(1-x^2)-(y^2)^n/(1-y^2)) y := by
    have hh := hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n
      (lt_of_lt_of_le (by norm_num) hy.1) (hy.2.trans_lt hu)
    have hm := (hasDerivAt_pow (2*n+1) y).div_const ((2*n+1:ℝ)*(1-x^2))
    apply (hm.sub hh).congr_deriv
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,← pow_mul]
    rw [mul_div_mul_left _ _ (by positivity)]
  have hf : MonotoneOn F (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have h₀ := interior_subset hy
    rw [(hd y h₀).deriv,sub_nonneg]
    exact div_le_div_of_nonneg_left (by positivity) hp
      (sub_le_sub_left (pow_le_pow_left₀ h₀.1 h₀.2 2) _)
  have h₀ : F 0 = 0 := by simp [F,partialSum]
  have h₁ := hf (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  rw [h₀] at h₁
  dsimp only [F] at h₁
  rw [mul_div_assoc]
  linarith

theorem log_error {x : ℝ} (hx : 1 < x) (n : ℕ) :
    let v := (x-1)/(x+1)
    0 ≤ log x - 2*partialSum v n ∧
    log x - 2*partialSum v n ≤ 2*v^(2*n+1)/((2*n+1:ℝ)*(1-v^2)) := by
  let v := (x-1)/(x+1)
  have hp : 0 < x+1 := by linarith
  have hu : v < 1 := (div_lt_one hp).mpr (by linarith)
  have hl : 0 ≤ v := div_nonneg (by linarith) hp.le
  have he : (1+v)/(1-v) = x := by
    rw [div_eq_iff (by linarith : 1-v ≠ 0)]
    unfold v
    field_simp
    ring
  have hh := sharp_log hl hu n
  rwa [he] at hh

end
end PaperII.Choices
