module

public import PaperIIChoicesBudget

@[expose] public section

namespace PaperII.Choices
noncomputable section


open Quota Columns Paths Filter Topology
variable {t u s p e m : ℕ}

variable {y : ℝ}

theorem ready_if : ∀ᶠ t : ℕ in atTop, ∀ y, 1/2 ≤ y → y < 1 → stretch y ≤ U t → Ready t y := by
  filter_upwards [eventually_ge_atTop 2,(tendsto_order.mp relative_limit).1 0 (by norm_num),
    (tendsto_order.mp cap_limit).2 3 (by norm_num),
    (tendsto_order.mp levelRate_limit).2 1 (by norm_num),
    (tendsto_order.mp factor_limit).2 2 (by norm_num)] with t ht hl hc he hd
  exact fun _ h₁ h₂ h₃ => ⟨ht,by omega,h₁,h₂,h₃,hl,hc.le,he.le,hd.le⟩

theorem ready_fixed (hy : 1/2 ≤ y) (hy' : y < 1) : ∀ᶠ t in atTop, Ready t y := by
  filter_upwards [ready_if,bigU.eventually (eventually_ge_atTop (stretch y))] with t hh he
  exact hh y hy hy' he

theorem ready_moving : ∀ᶠ t in atTop, Ready t (moving t) := by
  filter_upwards [ready_if,eventually_gt_atTop 0] with t hh ht
  have hu : 1 ≤ (U t:ℝ) := by exact_mod_cast U_pos t ht
  have he : 1/((U t:ℝ)+1) ≤ 1/2 := by gcongr; linarith
  apply hh
  · unfold moving; linarith
  · unfold moving; exact sub_lt_self _ (by positivity)
  · simpa only [stretch,moving,sub_sub_cancel,one_div,inv_inv] using
      (show L (U t+1) ≤ U t from log_upper (U t))

theorem letters_limit (hy : 1/2 ≤ y) :
    Tendsto (fun t => lettersRate t y) atTop (𝓝 (constant y)) := by
  have hh := (levelRate_limit.const_mul 869).add
    (((factor_limit.div_const y).div_const 2).mul
      ((cap_limit.log (by norm_num)).add_const (stretch y)))
  have hy₀ : 0 < y := by linarith
  unfold lettersRate constant
  convert hh using 2
  field_simp
  ring

theorem runs_limit :
    Tendsto (fun t => runsRate t (moving t)) atTop (𝓝 (Real.log 2/2)) := by
  have hh := (levelRate_limit.const_mul 868).add
    (((factor_limit.div moving_limit (by norm_num)).div_const 2).mul
      (cap_limit.log (by norm_num)))
  unfold runsRate
  convert hh using 2
  ring


end
end PaperII.Choices
