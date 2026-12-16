module

public import PaperIIProfit
public import PaperIIFirst

@[expose] public section

namespace PaperII.Quota
open LU Runs Finset Suffix Levels
noncomputable section

variable {s t M a c w b d f n r l d' f' g R₀ R u E j N N' V : ℕ} {U D A : Finset Word} {o : Bool}
  {K : ℝ}

theorem first_choice (h : First s t M R₀ R j g r o D)
    (h₀ : 0 < R₀) (hj : 0 < j) (hE : E = 8*(2*R₀+u))
    (he : (j:ℝ)*E ≤ K) :
    let w := 4+r+2*j
    Tails s t M (j*((t+1)*2^R)) (2*j) w j o D ∧
    (w:ℝ) ≤ 4+K/4 ∧
    (w:ℝ)-4+g*(j:ℝ)-L (K+1) ≤ L (#D) := by
  have hv := h.cardinal
  have hD : 0 < #D := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,mul_zero] at hv
    exact (not_le_of_gt (by positivity)) hv
  have hr := h.bound.2
  have hw : (4+r+2*j:ℝ) ≤ 4+K/4 := by
    have hh : 4*(r+2*j) ≤ j*E := by
      rw [hE]
      nlinarith
    have hh' : (4:ℝ)*(r+2*j) ≤ j*E := by exact_mod_cast hh
    linarith
  refine ⟨⟨card_pos.mp hD,h.decode,?_⟩,by push_cast; exact hw,?_⟩
  · intro x hx
    obtain ⟨⟨hr,hb,_⟩,hs,hl,hc,hx⟩ := h.good x hx
    refine ⟨⟨hr,hl,hs.le⟩,hb,hc,hx.mono ?_⟩
    rw [add_assoc,pow_add _ 4]
    linarith
  have h1 := log_le (by positivity) hv
  rw [log_pow] at h1
  have h2 : L (2*(R₀:ℝ)*j * #D) = L (2*(R₀:ℝ)*j) + L (#D) :=
    Real.logb_mul (by positivity) (by positivity)
  rw [h2] at h1
  have h3 : (2*(R₀:ℝ)*j) ≤ K+1 := by
    have h3 : 2*R₀*j ≤ j*E := by rw [hE]; nlinarith
    have h4 : (2*(R₀:ℝ)*j) ≤ j*E := by exact_mod_cast h3
    linarith
  have h4 := log_le (by positivity) h3
  push_cast at h1 ⊢
  linarith only [h1,h4]

structure FirstInput (s t M R₀ R g u V E : ℕ) : Prop where
  tpos : 0 < t
  spos : 0 < s
  range : s < 4*t
  mpos : 0 < M
  scale : 4 ≤ R₀
  level : R₀ ≤ R
  big : ∃ m : ℕ, 0 < m ∧ m ≤ t ∧ (m = 1 ∨ s/(t:ℝ)*m ≤ 1) ∧ 2^(2+g) ≤ m*R₀^2
  bits : 1 ≤ u
  gain : g ≤ u
  limit : u ≤ V
  size : E = 8*(2*R₀+u)

theorem first_trade (h : FirstInput s t M R₀ R g u V E)
    (hu : Pool s t M d f n U) (hU : Fixed U l o)
    (hl : l ≤ d) (hk : L (#A) ≤ L (#U)+2+L d) (hk' : L (#U) ≤ L (#A))
    (he : j = ⌊L (#U)/E⌋₊) (hj : 0 < j)
    (hd : 2*(d+j*((t+1)*2^R)) ≤ d') (hf : 2*(f+2*j) ≤ f')
    (hn : 2*(n+2*(M+1))+2*j ≤ N') :
    Step s t M d' f' N' n (1/(E:ℝ)*L (#A))
      ((1+g*(1/(E:ℝ)))*L (#A)-(4*V+50+5*L d)) := by
  have hb := h.bits
  have hv := h.limit
  have hG := h.gain
  have hs := h.size
  have hh := h.scale
  have hE : 72 ≤ E := by omega
  have hE' : (0:ℝ) < E := by positivity
  have h₀ : 0 < R₀ := by omega
  have hp := log_nonneg (card_pos.mpr hU.ne)
  have h1 : (j:ℝ) ≤ L (#U)/E := by rw [he]; exact Nat.floor_le (by positivity)
  have h2 := (le_div_iff₀ hE').mp h1
  have h3 : 72 ≤ L (#U) := by
    have h' : 72 ≤ j*E := by nlinarith
    exact (show (72:ℝ) ≤ j*E by exact_mod_cast h').trans h2
  obtain ⟨m,hm,hm',hc,hr⟩ := h.big
  obtain ⟨r,D,hD⟩ := first h.tpos h.spos h.range h.mpos hm hm' hc h₀ h.level hr hj o
  obtain ⟨ht,hw,hc'⟩ := first_choice hD h₀ hj hs h2
  have hw' : 0 < 4+r+2*j := by omega
  have htrade := trade h.mpos hu hU ht hd hf hw' (Or.inl (first_labels hw' h3 hw))
  apply htrade.step hn
  · rw [div_mul_eq_mul_div,one_mul]
    exact h1.trans (div_le_div_of_nonneg_right hk' hE'.le)
  have hv' : (g:ℝ) ≤ V := by exact_mod_cast (hG.trans hv)
  have hd' := log_nonneg (hU.pos.trans_le hl)
  have hg' : (g:ℝ) ≤ E := by exact_mod_cast (show g ≤ E by omega)
  have h4 := first_profit (by positivity) hE' hg' hk hd' he
  have h5 := hU.log hl
  have h6 := log_le (by positivity : (0:ℝ) < ↑(4+r+2*j:ℕ))
    (show (↑(4+r+2*j:ℕ):ℝ) ≤ L (#U)+1 by linarith only [hw,h3])
  linarith only [h4,h5,h6,hc',hv',hd',Nat.cast_nonneg (α:=ℝ) V]

end
end PaperII.Quota
