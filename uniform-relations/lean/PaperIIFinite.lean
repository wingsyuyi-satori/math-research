module

public import PaperIIRounds
public import PaperIILoss

@[expose] public section

namespace PaperII.Quota.Data
open LU Runs
noncomputable section

variable (p : Data)

def V₀ := 2*p.R₀+p.u
def target : ℝ := 128*(p.u:ℝ)^2*(p.h+1)

structure Tuned : Prop where
  first : FirstInput p.s p.t p.M p.R₀ p.R p.g p.u p.V p.E
  second : Suffix.Parameters p.s p.t p.M p.R p.z
  bits : p.t ≤ 2^p.u
  angle : 80 ≤ p.h*Real.sqrt (4-p.q)
  height : p.h+1 ≤ 2^(7+p.u)
  gain : p.u ≤ 2*p.g
  weight : 4 ≤ p.z
  scale : p.z ≤ p.V
  early : p.I = rounds p.factor p.target
  late : p.J = rounds p.α p.τ

theorem early_rate : p.factor = 1+p.g*(1/(8*(p.V₀:ℝ))) := by
  unfold factor E V₀
  push_cast
  rfl

variable {p}

theorem Tuned.tau_lower (h : p.Tuned) : 1 ≤ p.τ := by
  have hu := h.first.bits
  have hg := h.gain
  have hg₀ : 0 < p.g := by omega
  have hg' : (p.g:ℝ) ≤ p.u := by exact_mod_cast h.first.gain
  have hf : 1 ≤ (2*p.u+1)/(p.g:ℝ) := (le_div_iff₀ (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α:=ℝ) p.u])
  exact le_add_of_le_of_nonneg hf (by positivity)

theorem Tuned.basic (h : p.Tuned) : p.Basic := by
  have hu := h.first.bits
  have hg := h.gain
  have hg₀ : 0 < p.g := by omega
  have hz : 4 ≤ (p.z:ℝ) := by exact_mod_cast h.weight
  refine ⟨h.first,h.second,h.bits,(div_le_iff₀ (by positivity : (0:ℝ) < p.z)).mpr
    (by linarith),h.angle,h.gain,?_,?_⟩
  · rw [h.early]
    apply reaches
    · rw [p.early_rate]
      have hv : 0 < p.V₀ := by unfold V₀; omega
      exact lt_add_of_pos_right _ (by positivity)
    positivity
  rw [h.late]
  exact reaches (late_rounds h.weight).1 (lt_of_lt_of_le zero_lt_one h.tau_lower)

theorem Tuned.round_bounds (h : p.Tuned) :
    p.I ≤ 217*p.V₀ ∧ (p.J:ℝ) ≤ (p.z:ℝ)/2*Real.log p.τ+1 ∧
      p.J ≤ 2*p.z ∧ p.N ≤ 220*p.V := by
  have he : p.I ≤ 217*p.V₀ := by
    rw [h.early,p.early_rate]
    exact first_upper h.first.bits h.gain h.first.gain
      (by unfold V₀; omega) h.height
  have hl : (p.J:ℝ) ≤ (p.z:ℝ)/2*Real.log p.τ+1 ∧ p.J ≤ 2*p.z := by
    rw [h.late]
    exact second_upper h.weight h.tau_lower h.basic.tau
  have hm := h.second.2.2.2.2.1
  have hr := h.first.level
  have hv : p.V₀ ≤ p.V := by unfold V₀ V C; nlinarith
  have hs := h.scale
  exact ⟨he,hl.1,hl.2,by unfold N; omega⟩

theorem Tuned.find (h : p.Tuned) : p.found p.N :=
  h.basic.finite h.height h.round_bounds.2.2.2

theorem Tuned.certificate (h : p.Tuned) :
    ∃ x : Word, x ≠ [] ∧ Reduced x ∧ eval p.q x = 1 ∧
      x.length ≤ 2*p.d p.N ∧ σ x ≤ 2*p.f p.N := by
  obtain ⟨x,hx,hs,he⟩ := h.find
  exact ⟨x,hx,hs.red,he,hs.len,hs.syl⟩

theorem Tuned.explicit_logs (h : p.Tuned) :
    let b : ℝ := 2*217*p.V₀+(p.z:ℝ)/2*Real.log p.τ+3*p.u+3*L p.V+45
    L (↑(2*p.d p.N:ℕ)) ≤ b+p.R ∧ L (↑(2*p.f p.N:ℕ)) ≤ b := by
  obtain ⟨hI,hJ,_,hn⟩ := h.round_bounds
  obtain ⟨hl,hs⟩ := h.basic.final_logs h.height hn
  have he : (p.I:ℝ) ≤ 217*p.V₀ := by exact_mod_cast hI
  constructor <;> linarith only [hl,hs,he,hJ]

end
end PaperII.Quota.Data
