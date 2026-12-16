module

public import PaperIIChoicesSizes

@[expose] public section

namespace PaperII.Choices
noncomputable section


open Quota Columns Paths Filter Topology
variable {t u s p e m : ℕ}

variable {y : ℝ}

/-- A common estimate for the full interval of block sizes. -/
structure Ready (t : ℕ) (y : ℝ) : Prop where
  base : 2 ≤ t
  pos : 0 < t
  low : 1/2 ≤ y
  high : y < 1
  small : stretch y ≤ U t
  loss : 0 < relative t
  top : cap t ≤ 3
  err : levelRate t ≤ 1
  close : factor t ≤ 2

theorem Ready.input (h : Ready t y) (hm : Range t m) (hs : 0 < s) (hc : s.Coprime t) (hst : s < 4*t) :
    Inputs s t m y :=
  ⟨hs,h.pos,hc,hst,le_trans (by decide : 2 ≤ 3) ((min_order h.base).trans hm.1),h.low,h.high⟩

def plan (s t m : ℕ) (y : ℝ) := setup s t m y

private theorem volume_bound {u r z R w b : ℝ} (hu : 1 ≤ u) (hb : u ≤ b)
    (hr : r ≤ 10*b) (hz : z ≤ 31*b) (hw : w ≤ u) (hw' : 0 ≤ w)
    (hR : R ≤ r+z/2*w+1) (hR' : 0 ≤ R) :
    (u^2+2)*(2*R+2)+u ≤ 2^10*b^4 := by
  have hb' : 1 ≤ b := hu.trans hb
  have h₂ : b ≤ b^2 := le_self_pow₀ hb' (by decide)
  have h₄ : b ≤ b^4 := le_self_pow₀ hb' (by decide)
  have h₁ : u^2+2 ≤ 3*b^2 := by nlinarith
  have h₃ : 2*R+2 ≤ 56*b^2 := by
    nlinarith only [h₂,hR,hr,hb',mul_le_mul_of_nonneg_right hz hw',
      mul_le_mul_of_nonneg_left (hw.trans hb) (by linarith : 0 ≤ b)]
  nlinarith only [hb,hb',h₄,mul_le_mul h₁ h₃ (by positivity) (by positivity)]

theorem Ready.volume (h : Ready t y) (hm : Range t m) (hs : 0 < s) (hc : s.Coprime t) (hst : s < 4*t) :
    L (plan s t m y).V ≤ 14*(U t:ℝ) := by
  let p := plan s t m y
  let B := (2:ℝ)^(U t)
  have hu : 1 ≤ (U t:ℝ) := by exact_mod_cast U_pos _ h.pos
  have hb : (U t:ℝ) ≤ B := by
    unfold B
    exact_mod_cast (Nat.lt_two_pow_self (n:=U t)).le
  have hx : scaleX s t ≤ 2*B := by
    have ha : s ≤ 4*2^(U t) := hst.le.trans (Nat.mul_le_mul_left _ (bits_bounds h.pos).2.1)
    refine (div_le_self (Real.sqrt_nonneg _) (gain_one _)).trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by unfold B; positivity,?_⟩
    have he : (s:ℝ) ≤ 4*B := by unfold B; exact_mod_cast ha
    nlinarith
  have hr : (p.R₀:ℝ) ≤ 10*B := by
    have he : (p.R₀:ℝ) ≤ levelRate t*scaleX s t + 8*U t := level_upper hs h.base hm
    linarith only [hx,hb,he,mul_le_mul_of_nonneg_right h.err (X_pos hs t).le]
  have hz : (p.z:ℝ) ≤ 31*B := by
    have he : (p.z:ℝ) ≤ factor t/y*scaleX s t + 23*U t :=
      window_upper hs h.base hm h.low
    have hy := h.low
    have hy' : factor t/y ≤ 4 := (div_le_iff₀ (by linarith)).mpr
      (by linarith [h.close])
    linarith only [hx,hb,he,mul_le_mul_of_nonneg_right hy' (X_pos hs t).le]
  have hR : (p.R:ℝ) ≤ p.R₀ + p.z/(2:ℝ)*stretch y + 1 := radius_upper h.low h.high _ _
  have hv : (p.V:ℝ) ≤ (2:ℝ)^(10+U t*4) := by
    change (↑(m*(2*p.R+2)+U t:ℕ):ℝ) ≤ _
    refine (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right (2*p.R+2) hm.2) (U t)) :
      (↑(m*(2*p.R+2)+U t:ℕ):ℝ) ≤ ↑(order (U t)*(2*p.R+2)+U t:ℕ)).trans ?_
    change (↑(order (U t)*(2*p.R+2)+U t:ℕ):ℝ) ≤ _
    unfold order
    push_cast
    rw [pow_add,pow_mul]
    exact volume_bound hu hb hr hz h.small (zero_le_one.trans (stretch_lower h.low h.high))
      hR (by positivity)
  have ht : p.Tuned := tune (h.input hm hs hc hst)
  have hp : 0 < p.V := (show 0 < p.z by have := ht.weight; omega).trans_le ht.scale
  have he := log_le (by positivity) hv
  rw [log_pow] at he
  push_cast at he
  change L p.V ≤ _
  linarith only [he,hu]

end
end PaperII.Choices
