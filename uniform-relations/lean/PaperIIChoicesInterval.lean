module

public import PaperIIChoicesRates

@[expose] public section

namespace PaperII.Choices
noncomputable section


open Quota Columns Paths Filter Topology
variable {t u s p e m : ℕ}

variable {y : ℝ}

open LU Runs

theorem Ready.word (h : Ready t y) (hm : Range t m) (hs : 0 < s) (hc : s.Coprime t) (hst : s < 4*t)
    (q : ℚ) (he : |q| = (s:ℚ)/t) :
    ∃ w : Word, Relation q w ∧
      L w.length ≤ lettersRate t y * scaleX s t + (7610+12*stretch y)*L (2*(t:ℝ)) ∧
      L (σ w) ≤ runsRate t y * scaleX s t + 7600*L (2*(t:ℝ)) := by
  obtain ⟨w,hn,hr,he',hl,hf⟩ := signed_finite (h.input hm hs hc hst) q he
  have hw : 0 < σ w := by
    cases w with
    | nil => contradiction
    | cons x u => exact List.length_pos_iff.mpr (powers_ne x u)
  have hy := stretch_lower h.low h.high
  obtain ⟨h₁,h₂⟩ := h.budget hm hs hc hst
  refine ⟨w,⟨hn,hr,he'⟩,?_,?_⟩
  · exact ((log_nat (List.length_pos_iff.mpr hn) hl).trans h₁).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_two_t h.pos) (by positivity)))
  · exact ((log_nat hw hf).trans h₂).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_two_t h.pos) (by positivity)))

/-- A single threshold and the same error functions cover every block size
between the two prescriptions in the paper. -/
theorem interval (hy : 1/2 ≤ y) (hy' : y < 1) :
    Tendsto (fun t => lettersRate t y) atTop (𝓝 (constant y)) ∧
    Tendsto (fun t => runsRate t (moving t)) atTop (𝓝 (Real.log 2/2)) ∧
    ∀ᶠ t : ℕ in atTop, shortOrder t ≤ order (U t) ∧
      ∀ m, shortOrder t ≤ m → m ≤ order (U t) →
      ∀ s : ℕ, 0 < s → s.Coprime t → s < 4*t →
       (L (↑(2*(plan s t m y).d (plan s t m y).N:ℕ)) ≤
        lettersRate t y * scaleX s t + (7610+12*stretch y)*U t) ∧
       (L (↑(2*(plan s t m (moving t)).f (plan s t m (moving t)).N:ℕ)) ≤
        runsRate t (moving t)*scaleX s t + 7600*U t) ∧
       ∀ q : ℚ, |q| = (s:ℚ)/t →
        (∃ w : Word, Relation q w ∧
          L w.length ≤ lettersRate t y * scaleX s t + (7610+12*stretch y)*L (2*(t:ℝ))) ∧
        (∃ w : Word, Relation q w ∧
          L (σ w) ≤ runsRate t (moving t) * scaleX s t + 7600*L (2*(t:ℝ))) := by
  refine ⟨letters_limit hy,runs_limit,?_⟩
  filter_upwards [available,ready_fixed hy hy',ready_moving] with t ha hr ht
  refine ⟨ha.2,?_⟩
  intro m h₁ h₂ s hs hc he
  have hm : Range t m := ⟨h₁,h₂⟩
  refine ⟨(hr.budget hm hs hc he).1,(ht.budget hm hs hc he).2,?_⟩
  intro q hq
  obtain ⟨w,hw,hl,_⟩ := hr.word hm hs hc he q hq
  obtain ⟨v,hv,_,hf⟩ := ht.word hm hs hc he q hq
  exact ⟨⟨w,hw,hl⟩,⟨v,hv,hf⟩⟩

end
end PaperII.Choices
