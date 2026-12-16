module

public import PaperIIVolume
public import PaperIIExtract

@[expose] public section

namespace PaperII.Quota
open LU Columns Runs
noncomputable section

variable {s t : ℕ} {y : ℝ}

def lettersRate (t : ℕ) (y : ℝ) :=
  869*levelRate t+dilation (U t)/y/2*(Real.log (cap t)+stretch y)
def runsRate (t : ℕ) (y : ℝ) :=
  868*levelRate t+dilation (U t)/y/2*Real.log (cap t)

private theorem add_costs {z A u w c v r e d x R l f : ℝ} (hu : 1 ≤ u)
    (hz : z ≤ d*x + 23*u) (hz' : 0 ≤ z)
    (hr : r ≤ e*x + 8*u) (hR : R ≤ r+z/2*w+1) (hw : 0 ≤ w)
    (hv : v ≤ 14*u) (hc : A ≤ c) (hc' : 0 ≤ c) (hc'' : c ≤ 3)
    (hl : l ≤ 2*217*(2*r+u)+z/2*A+3*u+3*v+45+R)
    (hf : f ≤ 2*217*(2*r+u)+z/2*A+3*u+3*v+45) :
    l ≤ (869*e+d/2*(c+w))*x+(7610+12*w)*u ∧ f ≤ (868*e+d/2*c)*x+7600*u := by
  have h1 := mul_le_mul_of_nonneg_left hc hz'
  have h2 := mul_le_mul_of_nonneg_right hz hc'
  have h3 := mul_le_mul_of_nonneg_left hc'' (by linarith : 0 ≤ u)
  have h4 := mul_le_mul_of_nonneg_right hz hw
  have h5 := mul_nonneg hw (by linarith : 0 ≤ u)
  constructor
  · linarith only [hu,h1,h2,h3,h4,h5,hr,hR,hv,hl]
  · linarith only [hu,h1,h2,h3,hr,hv,hf]

theorem Stable.budget (h : Stable t y) (hs : 0 < s) (hc : s.Coprime t) (hst : s < 4*t) :
    let p := plan s t y
    L (↑(2*p.d p.N:ℕ)) ≤ lettersRate t y * scaleX s t + (7610+12*stretch y) * U t ∧
    L (↑(2*p.f p.N:ℕ)) ≤ runsRate t y * scaleX s t + 7600 * U t := by
  let p := plan s t y
  have hi := h.input hs hc hst
  have hp : p.Tuned := tune hi
  have hτ : p.τ ≤ cap t := tau_cap hi h.loss
  have hpos : 1 ≤ cap t := hp.tau_lower.trans hτ
  have hlog := Real.log_le_log (zero_lt_one.trans_le hp.tau_lower) hτ
  have ht : Real.log (cap t) ≤ 3 := by
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hpos),h.top]
  have hu : 1 ≤ (U t:ℝ) := by exact_mod_cast U_pos _ h.pos
  have hz : (p.z:ℝ) ≤ dilation (U t)/y*scaleX s t + 23*U t := window_upper hs h.pos h.low
  have hr : (p.R₀:ℝ) ≤ levelRate t*scaleX s t + 8*U t := level_upper hs h.pos
  have hR : (p.R:ℝ) ≤ p.R₀ + p.z/(2:ℝ)*stretch y + 1 := radius_upper h.low h.high _ _
  have hv : L p.V ≤ 14*(U t:ℝ) := h.volume hs hc hst
  obtain ⟨hl,hf⟩ := hp.explicit_logs
  have he : (p.V₀:ℝ) = 2*(p.R₀:ℝ)+p.u := by unfold Data.V₀; push_cast; rfl
  rw [he] at hl hf
  exact add_costs hu hz (by positivity) hr hR (zero_le_one.trans (stretch_lower h.low h.high))
    hv hlog (Real.log_nonneg hpos) ht hl hf

theorem log_two_t (ht : 0 < t) : (U t:ℝ) ≤ L (2*(t:ℝ)) := by
  have hh := U_log_lower ht
  rw [L,Real.logb_mul (by norm_num) (by positivity)]
  change _ ≤ L 2+L t
  rwa [log_two,add_comm]

def Relation (q : ℚ) (w : Word) := w ≠ [] ∧ Reduced w ∧ eval (q:ℝ) w = 1

theorem Stable.word (h : Stable t y) (hs : 0 < s) (hc : s.Coprime t) (hst : s < 4*t)
    (q : ℚ) (he : |q| = (s:ℚ)/t) :
    ∃ w : Word, Relation q w ∧
      L w.length ≤ lettersRate t y * scaleX s t + (7610+12*stretch y)*L (2*(t:ℝ)) ∧
      L (σ w) ≤ runsRate t y * scaleX s t + 7600*L (2*(t:ℝ)) := by
  obtain ⟨w,hn,hr,he',hl,hf⟩ := signed_finite (h.input hs hc hst) q he
  have hw : 0 < σ w := by
    cases w with
    | nil => contradiction
    | cons x u => exact List.length_pos_iff.mpr (powers_ne x u)
  have hy := stretch_lower h.low h.high
  obtain ⟨h₁,h₂⟩ := h.budget hs hc hst
  refine ⟨w,⟨hn,hr,he'⟩,?_,?_⟩
  · exact ((log_nat (List.length_pos_iff.mpr hn) hl).trans h₁).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_two_t h.pos) (by positivity)))
  · exact ((log_nat hw hf).trans h₂).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_two_t h.pos) (by positivity)))

end
end PaperII.Quota
