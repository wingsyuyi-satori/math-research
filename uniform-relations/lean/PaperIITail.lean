module

public import PaperIITelescope

@[expose] public section

/-! Explicit constants for the final residue estimate, including t = 1. -/

namespace PaperII.Residues
open Real
noncomputable section
variable {t u R z : ℕ} {y b : ℝ}

theorem log_bound (ht : 0 < t) (hu : t ≤ 2^u) :
    log (2+4*((t^2:ℕ):ℝ)) ≤ 3+2*(u:ℝ) := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hu' : (t:ℝ) ≤ 2^u := by exact_mod_cast hu
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hc : log (t:ℝ) ≤ (u:ℝ) := by
    have h := log_le_log (by positivity) hu'
    rw [log_pow] at h
    nlinarith
  rw [Nat.cast_pow]
  have he : 2+4*(t:ℝ)^2 ≤ (2:ℝ)^3*(t:ℝ)^2 := by nlinarith
  apply (log_le_log (by positivity) he).trans
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  norm_num
  linarith

theorem tail_cutoff (hz : 0 < z) (hy : y < 1)
    (hR : 1 ≤ (4:ℝ)^R*(1-y)^z) :
    ((2:ℝ)^R)^(-(2/(z:ℝ))) ≤ 1-y := by
  have hh : 0 < 1-y := by linarith
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  rw [← Real.rpow_le_rpow_iff (by positivity) hh.le hz',Real.rpow_natCast (1-y),
    ← Real.rpow_mul (by positivity),neg_mul,div_mul_cancel₀ _ hz'.ne',
    Real.rpow_neg (by positivity),Real.rpow_two,← pow_mul,mul_comm R 2,pow_mul]
  rw [show (2:ℝ)^2 = 4 by norm_num,← one_div,div_le_iff₀ (by positivity),mul_comm]
  exact hR

theorem tail_bound (ht : 0 < t) (hu : t ≤ 2^u) (hz : 0 < z) (hy : y < 1)
    (hz' : b+4*u+6 ≤ (z:ℝ)*y) (hR : 1 ≤ (4:ℝ)^R*(1-y)^z) :
    b*(2/(z:ℝ)) ≤ 2*tail (t^2) R (2/z) := by
  have hz0 : (0:ℝ) < z := by exact_mod_cast hz
  let a : ℝ := 2+4*((t^2:ℕ):ℝ)
  have hlog : log a ≤ 3+2*(u:ℝ) := log_bound ht hu
  have ha : 1 - log a*(2/(z:ℝ)) ≤ a^(-(2/(z:ℝ))) := by
    have hpos : 0 < a := by unfold a; positivity
    rw [rpow_def_of_pos hpos]
    linarith [add_one_le_exp (log a * -(2/(z:ℝ)))]
  have hb := tail_cutoff hz hy hR
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub ha hb) (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  linarith

end
end PaperII.Residues
