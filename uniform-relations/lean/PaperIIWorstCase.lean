module

public import PaperIIUniform
public import PaperIIWorst

@[expose] public section

namespace PaperII.Quota
open LU Runs Filter Topology
noncomputable section

theorem small_log :
    Tendsto (fun t : ℕ => L (2*(t:ℝ))/Real.sqrt t) atTop (𝓝 0) := by
  have hh : Tendsto (fun t : ℕ => Real.log t / Real.sqrt t) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hw : Tendsto (fun t : ℕ => L t / Real.sqrt t) atTop (𝓝 0) := by
    simpa [L,Real.logb,div_right_comm] using hh.div_const (Real.log 2)
  have hu := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop 1
  have he := hu.add hw
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  change 1/Real.sqrt t + L t/Real.sqrt t = _
  rw [← add_div]
  have ha : L (2*(t:ℝ)) = 1 + L t := by
    rw [L,Real.logb_mul (by norm_num) (by positivity)]
    exact congrArg (· + L t) log_two
  rw [ha]

theorem compress {f : ℕ → ℝ} {c ε : ℝ} (hc : 0 < c) (hf : Tendsto f atTop (𝓝 c))
    (he : 0 < ε) (b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, s < 4*t →
      f t * scaleX s t + b*L (2*(t:ℝ)) ≤ (c+ε)*Real.sqrt t := by
  let δ := ε/(2*c)
  have hd : 0 < δ := by unfold δ; positivity
  have hh := (hf.mul_const (1+δ)).add (small_log.const_mul b)
  have h₁ : c*(1+δ)+b*0 < c+ε := by unfold δ; field_simp; linarith
  filter_upwards [X_upper hd,eventually_gt_atTop 0,(tendsto_order.mp hf).1 0 hc,
    (tendsto_order.mp hh).2 _ h₁] with t hx ht hp hm
  intro s hs
  have hm' := (mul_lt_mul_of_pos_right hm (show 0 < Real.sqrt (t:ℝ) by positivity)).le
  rw [add_mul,mul_assoc b,div_mul_cancel₀ _ (by positivity)] at hm'
  linarith only [hm',mul_le_mul_of_nonneg_left (hx s hs) hp.le]

def cStar := (7/8:ℝ)*(L (7/3)+Real.log 2)

theorem choice_four_sevenths : constant (4/7) = cStar := by
  unfold constant cStar stretch
  rw [show (1:ℝ)/(1-4/7) = 7/3 by norm_num]
  ring

/-- Uniformly above one threshold for all reduced numerators and both signs. -/
theorem worst_case {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, 0 < s → s.Coprime t → s < 4*t →
      ∀ q : ℚ, |q| = (s:ℚ)/t →
      (∃ w : Word, Relation q w ∧ (w.length:ℝ) ≤ 2^((cStar+ε)*Real.sqrt t)) ∧
      (∃ w : Word, Relation q w ∧ (σ w:ℝ) ≤ 2^((Real.log 2/2+ε)*Real.sqrt t)) := by
  have h₁ : (1:ℝ)/2 ≤ 4/7 := by norm_num
  have h₂ : (4:ℝ)/7 < 1 := by norm_num
  have h₃ := stretch_lower h₁ h₂
  have h₄ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h₅ : 0 < constant (4/7) := by unfold constant; positivity
  obtain ⟨hl,hf,hh⟩ := uniform h₁ h₂
  rw [← choice_four_sevenths]
  filter_upwards [hh,compress h₅ hl he (7610+12*stretch (4/7)),
    compress (by positivity) hf he 7600] with t ht hlen hσ
  intro s hs hc hst q hq
  obtain ⟨⟨w,hw,ha⟩,⟨v,hv,hb⟩⟩ := ht s hs hc hst q hq
  refine ⟨⟨w,hw,?_⟩,⟨v,hv,?_⟩⟩
  · have hw' := List.length_pos_iff.mpr hw.1
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp (ha.trans (hlen s hst))
  · have hv' : 0 < σ v := by
      have hn := hv.1
      cases v with
      | nil => contradiction
      | cons x u => exact List.length_pos_iff.mpr (powers_ne x u)
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp (hb.trans (hσ s hst))

end
end PaperII.Quota
