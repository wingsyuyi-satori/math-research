module

public import PaperIITrade

@[expose] public section

namespace PaperII.Quota
noncomputable section

theorem log_small {x : ℝ} (hx : 0 < x) : L x ≤ 3+x/4 := by
  have hb : 1/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x:=2) (by norm_num)
    linarith
  have hh : L (x/2^3) ≤ x/4 := by
    rw [L,Real.logb,div_le_iff₀ (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < x/(2:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_left hb hx.le]
  rw [L,Real.logb_div (by positivity) (by positivity),Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hh
  unfold L
  push_cast at hh
  linarith

theorem first_labels {w : ℕ} {K : ℝ} (hw : 0 < w) (hk : 72 ≤ K)
    (h : (w:ℝ) ≤ 4+K/4) : L (Z w)+1 ≤ K := by
  rw [log_Z hw]
  linarith only [log_small (show 0 < (w:ℝ) by positivity),h,hk]

variable {d K k C g E β V : ℝ}

theorem first_profit (hg : 0 ≤ g) (hE : 0 < E) (hG : g ≤ E) (hk : k ≤ K+2+d)
    (hd : 0 ≤ d) {l : ℕ} (hl : l = ⌊K/E⌋₊) :
    (1+g*(1/E))*k ≤ K+g*l+g+4+2*d := by
  have h1 := Nat.lt_floor_add_one (K/E)
  rw [← hl] at h1
  have h2 : 0 ≤ g/E := by positivity
  have h3 : g/E ≤ 1 := (div_le_iff₀ hE).mpr (by simpa)
  have h4 := mul_le_mul_of_nonneg_left hk h2
  have h5 := mul_le_mul_of_nonneg_right h3 hd
  have h6 := mul_le_mul_of_nonneg_left h1.le hg
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at h6
  rw [← mul_div_assoc,mul_one]
  linarith only [hk,h4,h5,h6,h3]

theorem second_profit {x : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/2)
    (hk : k ≤ K+2+d) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hx : x = (K-L (K+1)-2*C-25)/(1-β)) (hk' : L (K+1) ≤ 2+d)
    (hK : 0 ≤ K) :
    (1-β)⁻¹*k ≤ K + β*x + 2*C+33+3*d := by
  have hp : 0 < 1-β := by linarith
  have h1 := (eq_div_iff hp.ne').mp hx
  have h2 : (1-β)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith
  have h3 : (1-β)⁻¹*β ≤ 1 := by nlinarith
  have h4 : 0 ≤ L (K+1) := Real.logb_nonneg (by norm_num) (by linarith)
  have h6 : (1-β)⁻¹*β*(K-L (K+1)-2*C-25) = β*x := by
    rw [← h1]; field_simp
  have h7 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (1-β)⁻¹)
  have h8 := mul_le_mul_of_nonneg_right h2 hd
  have h9 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ L (K+1)+2*C+25)
  have h10 : (1-β)⁻¹*K = K + (1-β)⁻¹*β*K := by field_simp; ring
  linarith only [h6,h7,h8,h9,h10,h2,hk']

end
end PaperII.Quota
