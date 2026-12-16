module

public import PaperIIPrimeLoss
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace PaperII.Quota
open Filter Topology
noncomputable section

def U (t : ℕ) := bits (t+1)

theorem U_pos (t : ℕ) (ht : 0 < t) : 1 ≤ U t := (bits_bounds ht).1
theorem U_ge : Tendsto U atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro k
  filter_upwards [eventually_gt_atTop (2^k)] with t ht
  have hp : 0 < t := lt_trans (by positivity) ht
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (ht.le.trans (bits_bounds hp).2.1)

theorem bigU : Tendsto (fun t => (U t:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp U_ge

theorem U_log : Tendsto (fun t => L (U t)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [((Real.tendsto_log_atTop.comp bigU).eventually
    (eventually_ge_atTop (x*Real.log 2)))] with t ht
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr ht

theorem little_log : Tendsto (fun t => L (U t)/(U t)) atTop (𝓝 0) := by
  have hh : Tendsto (fun t => Real.log (U t) / (U t:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)
      ).tendsto_div_nhds_zero.comp bigU)
  simpa [L,Real.logb,div_right_comm] using hh.div_const (Real.log 2)

theorem little_shift (c : ℝ) (hc : 0 ≤ c) : Tendsto
    (fun t => L (U t+c) / (U t:ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' little_log
    (show Tendsto (fun t => 1/(U t:ℝ)+L (U t)/(U t:ℝ)) atTop (𝓝 0) from
      by simpa using (bigU.const_div_atTop 1).add little_log) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_le_div_of_nonneg_right (log_le (by have := U_pos t ht; positivity)
      (le_add_of_nonneg_right hc)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,bigU.eventually (eventually_ge_atTop c)] with t ht hv
  have hp := U_pos t ht
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := log_le (by positivity : (0:ℝ) < U t+c)
    (show (U t:ℝ)+c ≤ 2*(U t:ℝ) by linarith)
  rw [L,Real.logb_mul (by norm_num) (by positivity),Real.logb_self_eq_one (by norm_num)] at hh
  exact hh

theorem little_tau : Tendsto (fun t => L (tau₀ t)/(U t:ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact hb.trans_le (div_nonneg (log_nonneg (tau_pos ht)) (by positivity))
  intro b hb
  obtain ⟨a,ha⟩ := exists_nat_gt (1/b)
  have hap : (0:ℝ) < a := lt_trans (by positivity) ha
  have h1 := (div_lt_iff₀ hb).mp ha
  have h2 := (little_shift 1 (by norm_num)).const_mul ((a:ℝ)*↑(2^a:ℕ))
  rw [mul_zero] at h2
  filter_upwards [eventually_gt_atTop 0,(tendsto_order.mp h2).2 (a*b-1)
      (by linarith)] with t ht hh
  have hp := U_pos t ht
  have h3 := divisor_log ht (u:=U t) (bits_bounds ht).2.1 a
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ)<U t)] at hh
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<U t)]
  apply lt_of_mul_lt_mul_left _ hap.le
  linarith only [hh,h3]

end
end PaperII.Quota
