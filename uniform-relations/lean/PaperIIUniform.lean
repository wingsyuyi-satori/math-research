module

public import PaperIIControl

@[expose] public section

/-!
# Uniform estimates for length and number of syllables

The two sequences of coefficients and the lower cutoff in t do not
depend on s. The two applications use different auxiliary variables.
-/

namespace PaperII.Quota
open LU Runs Filter Topology
noncomputable section

def moving (t : ℕ) := 1-1/((U t:ℝ)+1)
def constant (y : ℝ) := (stretch y+Real.log 2)/(2*y)

variable {y : ℝ}

theorem moving_limit : Tendsto moving atTop (𝓝 1) := by
  have he : Tendsto (fun t => (U t:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro b
    filter_upwards [bigU.eventually (eventually_ge_atTop b)] with t ht
    linarith
  unfold moving
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (he.const_div_atTop 1)

theorem stable_if : ∀ᶠ t : ℕ in atTop, ∀ y, 1/2 ≤ y → y < 1 → stretch y ≤ U t → Stable t y := by
  filter_upwards [eventually_gt_atTop 0,(tendsto_order.mp relative_limit).1 0 (by norm_num),
    (tendsto_order.mp cap_limit).2 3 (by norm_num),
    (tendsto_order.mp levelRate_limit).2 1 (by norm_num),
    (tendsto_order.mp dilation_limit).2 2 (by norm_num)] with t ht hl hc he hd
  exact fun _ h₁ h₂ h₃ => ⟨ht,h₁,h₂,h₃,hl,hc.le,he.le,hd.le⟩

theorem stable_fixed (hy : 1/2 ≤ y) (hy' : y < 1) : ∀ᶠ t in atTop, Stable t y := by
  filter_upwards [stable_if,bigU.eventually (eventually_ge_atTop (stretch y))] with t hh he
  exact hh y hy hy' he

theorem stable_moving : ∀ᶠ t in atTop, Stable t (moving t) := by
  filter_upwards [stable_if,eventually_gt_atTop 0] with t hh ht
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
    (((dilation_limit.div_const y).div_const 2).mul
      ((cap_limit.log (by norm_num)).add_const (stretch y)))
  have hy₀ : 0 < y := by linarith
  unfold lettersRate constant
  convert hh using 2
  field_simp
  ring

theorem runs_limit :
    Tendsto (fun t => runsRate t (moving t)) atTop (𝓝 (Real.log 2/2)) := by
  have hh := (levelRate_limit.const_mul 868).add
    (((dilation_limit.div moving_limit (by norm_num)).div_const 2).mul
      (cap_limit.log (by norm_num)))
  unfold runsRate
  convert hh using 2
  ring

theorem uniform (hy : 1/2 ≤ y) (hy' : y < 1) :
    Tendsto (fun t => lettersRate t y) atTop (𝓝 (constant y)) ∧
    Tendsto (fun t => runsRate t (moving t)) atTop (𝓝 (Real.log 2/2)) ∧
    ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, 0 < s → s.Coprime t → s < 4*t →
      ∀ q : ℚ, |q| = (s:ℚ)/t →
      (∃ w : Word, Relation q w ∧
        L w.length ≤ lettersRate t y * scaleX s t + (7610+12*stretch y)*L (2*(t:ℝ))) ∧
      (∃ w : Word, Relation q w ∧
        L (σ w) ≤ runsRate t (moving t) * scaleX s t + 7600*L (2*(t:ℝ))) := by
  refine ⟨letters_limit hy,runs_limit,?_⟩
  filter_upwards [stable_fixed hy hy',stable_moving] with t ht hm
  intro s hs hc he q hq
  obtain ⟨w,hw,hl,_⟩ := ht.word hs hc he q hq
  obtain ⟨v,hv,_,hf⟩ := hm.word hs hc he q hq
  exact ⟨⟨w,hw,hl⟩,⟨v,hv,hf⟩⟩

end
end PaperII.Quota
