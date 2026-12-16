module

public import PaperIILogSlow
public import PaperIILocalError

@[expose] public section

namespace PaperII.Quota
open Filter Topology
noncomputable section

theorem dilation_limit : Tendsto (fun t => dilation (U t)) atTop (𝓝 1) := by
  have h := (bigU.const_div_atTop (Real.log 32)).add
    (((little_shift 1 (by norm_num)).mul_const (Real.log 2)).const_mul 9)
  rw [zero_mul,mul_zero,add_zero] at h
  have he := h.rexp
  rw [Real.exp_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with t _
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [dilation,Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one (overhead_one _)),overhead,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,L,Real.logb]
  push_cast
  congr 1
  field_simp

theorem U_log_lower {t : ℕ} (ht : 0 < t) : (U t:ℝ) ≤ L t+1 := by
  have hl := log_nat (by positivity) (bits_bounds ht).2.2
  rw [log_pow',log_mul (by decide) ht,Nat.cast_ofNat,log_two,add_comm (1:ℝ)] at hl
  exact hl

theorem tiny_divisor :
    ∀ᶠ t : ℕ in atTop, (tau₀ t:ℝ) ≤ Real.sqrt (Real.sqrt (Real.sqrt t)) := by
  filter_upwards [eventually_gt_atTop 0,U_ge.eventually (eventually_ge_atTop 2),
      (tendsto_order.mp little_tau).2 (1/16) (by norm_num)] with t ht hu h
  have hp := tau_pos ht
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity : 0 < (tau₀ t:ℝ))
    (by positivity)).mp
  have hh : L (Real.sqrt (Real.sqrt (Real.sqrt t))) = L t/8 := by
    simp only [L,Real.logb,Real.log_sqrt (by positivity : (0:ℝ) ≤ Real.sqrt (Real.sqrt t)),
      Real.log_sqrt (by positivity : (0:ℝ) ≤ Real.sqrt t),Real.log_sqrt (by positivity : (0:ℝ) ≤ t)]
    ring
  change L _ ≤ L _
  rw [hh]
  have he : 2 ≤ (U t:ℝ) := by exact_mod_cast hu
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < U t)] at h
  linarith only [h,he,U_log_lower ht]

theorem level_error :
    Tendsto (fun t => Δ t / Real.sqrt (Real.sqrt t)) atTop (𝓝 0) := by
  have h := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))).const_div_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun t => div_nonneg (zero_le_one.trans (gain_one _)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,tiny_divisor] with t ht he
  dsimp only [Function.comp_def]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right ((gain_le ht).trans he) (by positivity)).trans
  rw [← sq,Real.sq_sqrt (by positivity)]

def levelRate (t : ℕ) :=
  4*(Δ t/Real.sqrt (Real.sqrt t) + dilation (U t)/(1 + L (U t)))

theorem levelRate_limit : Tendsto levelRate atTop (𝓝 0) := by
  have h : Tendsto (fun t => 1+L (U t)) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro b
    filter_upwards [U_log.eventually (eventually_ge_atTop b)] with t ht
    linarith
  unfold levelRate
  simpa using (level_error.add (dilation_limit.div_atTop h)).const_mul 4

def relative (t : ℕ) : ℝ :=
  1-2*(L (U t+3)+L (tau₀ t)+1)/(U t:ℝ)

def cap (t : ℕ) : ℝ := (2+1/(U t:ℝ))/relative t + 1/(U t:ℝ)

theorem relative_limit : Tendsto relative atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.sub
    ((((little_shift 3 (by norm_num)).add little_tau).add (bigU.const_div_atTop 1)).const_mul 2)
  unfold relative
  simpa only [mul_div_assoc,add_div,add_zero,mul_zero,sub_zero] using h

theorem cap_limit : Tendsto cap atTop (𝓝 2) := by
  have h := bigU.const_div_atTop 1
  unfold cap
  simpa using (((tendsto_const_nhds (x:=(2:ℝ))).add h).div
    relative_limit (by norm_num)).add h

end
end PaperII.Quota
