module

public import PaperIICutoffs

@[expose] public section

namespace PaperII.Quota.Data
open LU Budgets
noncomputable section

variable {p : Data}

theorem Basic.tau (h : p.Basic) : p.τ ≤ 7 := by
  have hu := h.pos.1
  have hg := h.pos.2.1
  have hg' : (p.u:ℝ) ≤ 2*p.g := by exact_mod_cast h.gain
  have hh : 1 ≤ (p.g:ℝ) := by exact_mod_cast hg
  have hu' : 1 ≤ (p.u:ℝ) := by exact_mod_cast hu
  have h1 : (2*p.u+1)/(p.g:ℝ) ≤ 5 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 := one_div_le_one_div_of_le zero_lt_one hu'
  unfold τ
  linarith

theorem Basic.alpha (h : p.Basic) : 1 ≤ p.α := by
  have hb := h.weight
  have hz : 0 ≤ p.β := by unfold β; positivity
  exact one_le_inv₀ (by linarith : 0 < 1-p.β) |>.mpr (by linarith)

theorem Basic.branch₁ (h : p.Basic) (hn : ¬ p.found p.N) (i : ℕ) (hi : i < p.I) :
    Branch (p.state i) (p.state (i+1)) p.factor (1/p.E) p.η (p.loss i) := by
  rintro _ _ ⟨n,hc,A,ha,rfl,rfl⟩
  have he : 3*p.budget i ≤ p.budget (i+1) := by
    rw [budget,budget,p.chi_first hi,mul_assoc]
  exact first_step h.first ha h.bits hc he (p.room h.pos.2.2.2.2.2 i)
    (h.no hn (by unfold N; omega))

theorem Basic.branch₂ (h : p.Basic) (hn : ¬ p.found p.N) (i : ℕ) (hi : p.I ≤ i)
    (hi' : i < p.N) :
    Branch (p.state i) (p.state (i+1)) p.α 0 p.η (p.loss i) := by
  rintro _ _ ⟨n,hc,A,ha,rfl,rfl⟩
  have he : 2*p.budget i ≤ p.budget (i+1) := by
    rw [budget,budget,p.chi_second hi,mul_assoc]
  rw [zero_mul]
  exact second_step h.second (show p.β = _ from rfl) h.weight (show p.C = _ from rfl)
    (Nat.le_add_right p.C p.u) h.pos.1 ha h.bits hc he (p.room h.pos.2.2.2.2.2 i)
    (h.no hn hi'.le) (h.no hn hi')

theorem bigger_loss {P Q : States} {a b c e L₀ : ℝ} (h : Branch P Q a b c e)
    (he : e ≤ L₀) : Branch P Q a b c L₀ := by
  intro x y hp
  obtain ⟨r,s,t,v,h1,h2,h3,h4⟩ := h x y hp
  exact ⟨r,s,t,v,h1,h2,h3,by linarith⟩

theorem Basic.global (h : p.Basic) {L₀ : ℝ} (hl : 0 ≤ L₀)
    (hsmall : ∀ i < p.N, p.loss i ≤ L₀) (hL : (p.N:ℝ)*L₀ ≤ p.r/8)
    (heta : p.N*p.η ≤ p.r) : p.found p.N := by
  by_contra hc
  obtain ⟨y,hy,h₀⟩ := h.init
  have hp := h.pos
  apply impossible (P:=p.state) (I:=p.I) (J:=p.J) (η:=(p.η:ℝ)) (β:=1/(p.E:ℝ))
    (h:=p.h) (g:=p.g) (r:=p.r) (u:=p.u) (by exact_mod_cast hp.1)
    (by exact_mod_cast hp.2.1) (by positivity) (by exact_mod_cast hp.2.2.2.2.1)
    (by positivity) h.alpha hl hy h₀ h.early h.late h.tau hL (by exact_mod_cast heta)
  · exact fun i hi => bigger_loss (h.branch₁ hc i hi) (hsmall i (by unfold N; omega))
  · intro j hj
    have h' : p.I+j < p.N := by unfold N; omega
    rw [← Nat.add_assoc]
    exact bigger_loss (h.branch₂ hc _ (by omega) h') (hsmall _ h')
  rintro _ _ ⟨n,_,A,ha,rfl,rfl⟩
  exact (ha.bounds h.first.tpos h.pos.1 h.bits h.first.mpos hc).2.2

end
end PaperII.Quota.Data
