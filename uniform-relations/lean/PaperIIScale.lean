module

public import PaperIICutoffs

@[expose] public section

namespace PaperII.Quota.Data
noncomputable section

variable {p : Data}

theorem Basic.bounds (h : p.Basic) :
    p.η ≤ p.V ∧ p.R+p.u ≤ p.V ∧ (p.n₀+2*p.η) ≤ 4*(p.h+1)*p.r := by
  have hu := h.pos.1
  have hm := h.second.2.2.2.2.1
  have h1 : p.η ≤ p.V := by unfold η V C; nlinarith
  have h2 : p.R+p.u ≤ p.V := by unfold V C; nlinarith
  have h3 : p.V ≤ p.r := by
    have := h.pos.2.2.2.1
    unfold r
    nlinarith
  refine ⟨h1,h2,?_⟩
  unfold n₀
  nlinarith

theorem Basic.base_log (h : p.Basic) (hh : p.h+1 ≤ 2^(7+p.u)) :
    L ((p.n₀:ℝ)+2*p.η) ≤ 32+p.u+2*L p.V := by
  have hp := h.pos.2.2.2.1
  have hn := h.pos.2.2.2.2.2
  have hx : p.n₀+2*p.η ≤ 2^(32+p.u)*p.V^2 := by
    apply h.bounds.2.2.trans
    apply (Nat.mul_le_mul_right p.r (Nat.mul_le_mul_left 4 hh)).trans
    rw [r,show 32+p.u=2+(7+p.u)+23 by omega,pow_add (2:ℕ) (2+(7+p.u)) 23,pow_add (2:ℕ) 2 (7+p.u)]
    exact le_of_eq (by ring)
  have hl := log_nat (by positivity) hx
  rw [log_mul (by positivity) (by positivity),log_pow',Nat.cast_pow] at hl
  have h2 : L ((p.V:ℝ)^2) = 2*L p.V := by rw [L,Real.logb_pow]; norm_num
  rw [h2] at hl
  push_cast at hl
  exact hl

theorem Basic.block_log (h : p.Basic) : L p.B ≤ (p.u:ℝ)+p.R+1 := by
  have hh : p.t+1 ≤ 2^(p.u+1) := by
    rw [pow_succ]
    have := h.bits
    have : 0 < 2^p.u := by positivity
    omega
  have hl := log_nat (by positivity) hh
  rw [B,log_mul (by positivity) (by positivity),log_pow']
  rw [log_pow'] at hl
  push_cast at hl ⊢
  linarith only [hl]

theorem chi_log (p : Data) (i : ℕ) :
    L (p.χ i) ≤ 2*(↑(min i p.I):ℝ)+↑(i-p.I:ℕ) := by
  rw [χ,log_mul (by positivity) (by positivity),log_pow']
  apply add_le_add_left
  have h : 3^(min i p.I) ≤ 2^(2*(min i p.I)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hl := log_nat (by positivity) h
  rwa [log_pow',Nat.cast_mul,Nat.cast_ofNat] at hl

theorem scale_log {d A u B χ r i : ℕ} (hd : 0 < d) (hu : 0 < u) (hb : 0 < B)
    (ha : 0 < A) (hc : 0 < χ)
    (hh : d ≤ χ * (A + 2^r*i*u*A*B)) :
    L d ≤ L χ + r + L (i+1) + L u + L A + L B := by
  have h1 : A ≤ 2^r*u*A*B := by
    have h2 : 1 ≤ 2^r*u*B := by exact Nat.succ_le_of_lt (by positivity)
    exact (Nat.le_mul_of_pos_left A h2).trans_eq (by ring)
  have hx : d ≤ χ * (2^r*(i+1)*u*A*B) := by
    apply hh.trans
    apply Nat.mul_le_mul_left
    linarith only [h1]
  have h2 := log_nat hd hx
  rw [log_mul hc (by positivity),log_mul (by positivity) hb,log_mul (by positivity) ha,
    log_mul (by positivity) hu,log_mul (by positivity) (by positivity),log_pow',
    Nat.cast_add,Nat.cast_one] at h2
  linarith only [h2]

theorem Basic.both_logs (h : p.Basic) (hh : p.h+1 ≤ 2^(7+p.u)) (i : ℕ) :
    let b := L (p.χ i)+L (i+1)+2*p.u+2*L p.V
    L (p.d i) ≤ b+p.R+p.u+35 ∧ L (p.f i) ≤ b+35 := by
  have hu := h.pos.1
  have hn := h.pos.2.2.2.2.2
  have hc := p.chi_pos i
  have hb : 0 < p.B := by unfold B; positivity
  have hd : 0 < p.d i := by unfold d; positivity
  have hf : 0 < p.f i := by unfold f; positivity
  have hl : L p.u ≤ p.u := (log_nat hu Nat.lt_two_pow_self.le).trans_eq (log_pow' _)
  have hm : p.n₀ ≤ p.n₀+2*p.η := Nat.le_add_right _ _
  have hn' := hn.trans_le hm
  have h₁ := scale_log (r:=2) (i:=i) hd hu hb hn' hc
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _))
  have h₂ := scale_log (r:=3) (i:=i) hf hu (by decide : 0 < 1) hn' hc (by
    rw [mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _))
  have he : L (↑(1:ℕ)) = 0 := by simp [L]
  rw [he] at h₂
  push_cast at h₁ h₂
  constructor <;> linarith only [h₁,h₂,hl,h.base_log hh,h.block_log]

end
end PaperII.Quota.Data
