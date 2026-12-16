module

public import PaperIIWorstCase

@[expose] public section

namespace PaperII.Quota
open LU Runs Filter Topology
noncomputable section

def costsOf (q : ℚ) (f : Word → ℕ) := {n : ℕ | ∃ w, Relation q w ∧ f w = n}
def minimumOf (q : ℚ) (f : Word → ℕ) := sInf (costsOf q f)

theorem measure_min {q : ℚ} {f : Word → ℕ} (hf : ∀ w : Word, w ≠ [] → 0 < f w)
    {w : Word} (hw : Relation q w) :
    IsLeast (costsOf q f) (minimumOf q f) ∧ L (minimumOf q f) ≤ L (f w) := by
  have hm : f w ∈ costsOf q f := ⟨w,hw,rfl⟩
  have ha : IsLeast (costsOf q f) (minimumOf q f) :=
    ⟨Nat.sInf_mem ⟨_,hm⟩, fun _ h => Nat.sInf_le h⟩
  refine ⟨ha,log_nat ?_ (ha.2 hm)⟩
  obtain ⟨v,hv,he⟩ := ha.1
  exact he ▸ hf v hv.1

theorem σ_positive (w : Word) (hw : w ≠ []) : 0 < σ w := by
  cases w with
  | nil => contradiction
  | cons x v => exact List.length_pos_iff.mpr (powers_ne x v)

theorem uniform_minima {y : ℝ} (hy : 1/2 ≤ y) (hy' : y < 1) :
    Tendsto (fun t => lettersRate t y) atTop (𝓝 (constant y)) ∧
    Tendsto (fun t => runsRate t (moving t)) atTop (𝓝 (Real.log 2/2)) ∧
    ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, 0 < s → s.Coprime t → s < 4*t →
      ∀ q : ℚ, |q| = (s:ℚ)/t →
      IsLeast (costsOf q List.length) (minimumOf q List.length) ∧
      IsLeast (costsOf q σ) (minimumOf q σ) ∧
      L (minimumOf q List.length) ≤
        lettersRate t y * scaleX s t + (7610+12*stretch y)*L (2*(t:ℝ)) ∧
      L (minimumOf q σ) ≤ runsRate t (moving t) * scaleX s t + 7600*L (2*(t:ℝ)) := by
  obtain ⟨hl,hs,he⟩ := uniform hy hy'
  refine ⟨hl,hs,?_⟩
  filter_upwards [he] with t ht
  intro s hp hc hr q hq
  obtain ⟨⟨w,hw,h₁⟩,⟨v,hv,h₂⟩⟩ := ht s hp hc hr q hq
  obtain ⟨ha,hb⟩ := measure_min (f:=List.length) (fun _ hn => List.length_pos_iff.mpr hn) hw
  obtain ⟨hd,hf⟩ := measure_min σ_positive hv
  exact ⟨ha,hd,hb.trans h₁,hf.trans h₂⟩

end
end PaperII.Quota
