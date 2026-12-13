module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! An elementary chord estimate on [0, π/6]. -/
namespace LU.Continuant

private theorem sine_chord {r : ℝ} (hr : 6 ≤ r) :
    3 / r ≤ Real.sin (Real.pi / r) := by
  have hrp : 0 < r := by linarith
  have h0 : 0 ≤ 6 / r := by positivity
  have h1 : 6 / r ≤ 1 := (div_le_one hrp).mpr hr
  have hc : 6 / r * Real.sin (Real.pi / 6) ≤ Real.sin (6 / r * (Real.pi / 6)) := by
    simpa only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] using
      strictConcaveOn_sin_Icc.concaveOn.2
        (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
        (show Real.pi / 6 ∈ Set.Icc 0 Real.pi from
          ⟨by positivity, div_le_self Real.pi_pos.le (by norm_num)⟩)
        (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 (6/r))
  rw [Real.sin_pi_div_six, show 6 / r * (1 / 2) = 3 / r by ring,
      show 6 / r * (Real.pi / 6) = Real.pi / r by ring] at hc
  exact hc

theorem cos_bound_of_six {r : ℝ} (hr : 6 ≤ r) :
    4 * Real.cos (Real.pi / r)^2 ≤ 4 - 36 / r^2 := by
  have hrp : 0 < r := by linarith
  have hs := pow_le_pow_left₀ (by positivity) (sine_chord hr) 2
  have he := Real.sin_sq_add_cos_sq (Real.pi / r)
  rw [div_pow, div_eq_mul_inv] at hs
  rw [show 36 / r^2 = 36 * (r^2)⁻¹ by ring]
  linarith only [hs, he]

theorem six_mul_le_of_near {n r : ℕ} (hn : 0 < n) (hr : 6 ≤ r)
    (h : 4 - 1 / (n : ℝ)^2 ≤ 4 * Real.cos (Real.pi / (r : ℝ))^2) :
    6 * n ≤ r := by
  have hr' : 6 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrp : 0 < (r : ℝ) := by linarith
  have he := h.trans (cos_bound_of_six hr')
  have hx : 36 / (r : ℝ)^2 ≤ 1 / (n : ℝ)^2 := by linarith only [he]
  have hs := (div_le_div_iff₀ (by positivity) (by positivity)).mp hx
  have hreal : 6 * (n : ℝ) ≤ (r : ℝ) := by
    by_contra! hlt
    have ht := pow_lt_pow_left₀ hlt hrp.le (by decide : (2 : ℕ) ≠ 0)
    linarith only [hs, ht]
  exact_mod_cast hreal

end LU.Continuant
