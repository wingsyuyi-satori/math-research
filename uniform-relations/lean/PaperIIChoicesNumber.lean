module

public import PaperIIChoicesLog

@[expose] public section

namespace PaperII.Choices
noncomputable section


open Quota Real

set_option maxHeartbeats 1400000

theorem log_two_bounds :
    69314718/100000000 ≤ log 2 ∧ log 2 ≤ 69314719/100000000 := by
  have hh := sharp_log (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 20
  rw [show (1+(1:ℝ)/3)/(1-1/3) = 2 by norm_num] at hh
  norm_num [partialSum,Finset.sum_range_succ] at hh
  constructor <;> linarith only [hh]

theorem log_ratio_bounds :
    84397007/100000000 ≤ log (100/43) ∧ log (100/43) ≤ 84397008/100000000 := by
  have hh := sharp_log (by norm_num : (0:ℝ) ≤ 57/143) (by norm_num) 20
  rw [show (1+(57:ℝ)/143)/(1-57/143) = 100/43 by norm_num] at hh
  norm_num [partialSum,Finset.sum_range_succ] at hh
  constructor <;> linarith only [hh]

theorem decimal : constant (57/100) < 1676087/1000000 := by
  obtain ⟨ha,hb⟩ := log_two_bounds
  obtain ⟨_,hc⟩ := log_ratio_bounds
  unfold constant stretch L logb
  rw [show (1:ℝ)/(1-57/100) = 100/43 by norm_num]
  have hd : log (100/43) / log 2 < 12175915/10000000 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  rw [div_lt_iff₀ (by norm_num)]
  generalize log (100/43) / log 2 = A at hd ⊢
  linarith

end
end PaperII.Choices
