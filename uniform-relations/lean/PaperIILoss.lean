module

public import PaperIIScale
public import PaperIIAmplify

@[expose] public section

namespace PaperII.Quota.Data
noncomputable section

variable {p : Data}

theorem Basic.logs (h : p.Basic) (hh : p.h+1 ≤ 2^(7+p.u)) (i : ℕ) :
    L (p.d i) ≤ 3*i+9*(p.V:ℝ) := by
  have hh₁ := (h.both_logs hh i).1
  have hv : 9 ≤ (p.V:ℝ) := by exact_mod_cast h.pos.2.2.2.1
  have hu : (p.R:ℝ)+p.u ≤ p.V := by exact_mod_cast h.bounds.2.1
  have hv' := log_small (by linarith : 0 < (p.V:ℝ))
  have hi := p.chi_log i
  have hi' : 2*(↑(min i p.I):ℝ)+↑(i-p.I:ℕ) ≤ 2*i := by
    exact_mod_cast (show 2*min i p.I+(i-p.I) ≤ 2*i by omega)
  linarith only [hh₁,hv,hu,hv',hi,hi',log_upper i,Nat.cast_nonneg (α:=ℝ) p.R]

theorem Basic.bounded_loss (h : p.Basic) (hh : p.h+1 ≤ 2^(7+p.u)) (hn : p.N ≤ 220*p.V)
    (i : ℕ) (hi : i < p.N) : p.loss i ≤ 3400*p.V := by
  have hv : 9 ≤ (p.V:ℝ) := by exact_mod_cast h.pos.2.2.2.1
  have hx : (i:ℝ) ≤ 220*p.V := by exact_mod_cast hi.le.trans hn
  unfold loss
  linarith only [hx,hv,h.logs hh i]

theorem Basic.finite (h : p.Basic) (hh : p.h+1 ≤ 2^(7+p.u)) (hn : p.N ≤ 220*p.V) :
    p.found p.N := by
  apply h.global (by positivity) (h.bounded_loss hh hn)
  · have hx : (p.N:ℝ) ≤ 220*p.V := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ p.V)
    rw [r]
    push_cast
    nlinarith only [hh,sq_nonneg (p.V:ℝ)]
  apply (Nat.mul_le_mul hn h.bounds.1).trans
  unfold r
  nlinarith

theorem Basic.final_logs (h : p.Basic) (hh : p.h+1 ≤ 2^(7+p.u)) (hn : p.N ≤ 220*p.V) :
    let b : ℝ := 2*p.I+p.J+3*p.u+3*L p.V+44
    L (↑(2*p.d p.N:ℕ)) ≤ b+p.R ∧ L (↑(2*p.f p.N:ℕ)) ≤ b := by
  have hv := h.pos.2.2.2.1
  have hpos := h.pos.2.2.2.2.2
  have hx := p.chi_pos p.N
  have hd : 0 < p.d p.N := by unfold d; positivity
  have hf : 0 < p.f p.N := by unfold f; positivity
  have h₁ : L (p.N+1) ≤ 8+L p.V := by
    have he : p.N+1 ≤ 2^8*p.V := by omega
    have hl := log_nat (by positivity) he
    rw [log_mul (by positivity) (by positivity),log_pow'] at hl
    push_cast at hl
    exact hl
  have h₂ : L (p.χ p.N) ≤ 2*p.I+(p.J:ℝ) := by
    have := p.chi_log p.N
    rwa [min_eq_right (by unfold N;omega : p.I ≤ p.N),show p.N-p.I=p.J by unfold N;omega] at this
  obtain ⟨ha,hb⟩ := h.both_logs hh p.N
  rw [log_mul (by decide) hd,log_mul (by decide) hf,Nat.cast_ofNat,log_two]
  constructor <;> linarith only [h₁,h₂,ha,hb,Nat.cast_nonneg (α:=ℝ) p.u]

end
end PaperII.Quota.Data
