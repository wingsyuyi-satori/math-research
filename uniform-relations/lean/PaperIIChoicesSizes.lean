module

public import PaperIIChoicesFactor

@[expose] public section

namespace PaperII.Choices
noncomputable section


open Quota Columns Paths Filter Topology
variable {t u s p e m : ℕ}

def levelRate (t : ℕ) :=
  4*(Δ t/Real.sqrt (Real.sqrt t) + factor t/(1 + L (U t)))

theorem levelRate_limit : Tendsto levelRate atTop (𝓝 0) := by
  have h : Tendsto (fun t => 1+L (U t)) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro b
    filter_upwards [U_log.eventually (eventually_ge_atTop b)] with t ht
    linarith
  unfold levelRate
  simpa using (level_error.add (factor_limit.div_atTop h)).const_mul 4

theorem close_seed (hs : 0 < s) (ht : 2 ≤ t) (hr : Range t m) :
    (seed s t m:ℝ) ≤ factor t * scaleX s t + 1 := by
  let y := factor t * scaleX s t
  let b := ⌈y⌉₊
  have hd : 0 < Δ t := zero_lt_one.trans_le (gain_one t)
  have he : 0 < factor t := zero_lt_one.trans_le (factor_ge t)
  have hp : 0 < y := mul_pos he (X_pos hs t)
  have hb : 0 < b := Nat.ceil_pos.mpr hp
  have hM := le_trans (by decide : 2 ≤ 3) ((min_order ht).trans hr.1)
  have h : (s:ℝ)^m ≤ y^(2*m)*Dval t m := by
    have hh : y = factor t * Real.sqrt s / Δ t := by unfold y scaleX; rw [mul_div_assoc]
    rw [hh,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_pow,
      pow_mul (Real.sqrt (s:ℝ)), Real.sq_sqrt (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (product ht hr)
      (show (0:ℝ) ≤ (s:ℝ)^m by positivity)
    linarith only [h1]
  have hok : ScaleOK s t m b :=
    ⟨hb,h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le
      (Nat.le_ceil _) _) (zero_le_one.trans (exact_gain (show 0 < t by omega) hM).2))⟩
  exact (Nat.cast_le.mpr ((seed_least s (show 0 < t by omega) hM).2 hok) : (seed s t m:ℝ) ≤ b).trans
    (Nat.ceil_lt_add_one hp.le).le

theorem small_ratio (hs : 0 < s) (ht₀ : 2 ≤ t) (hr : Range t m) :
    (seed s t m:ℝ)/(1+bits s) ≤
    factor t/(1+L (U t))*scaleX s t + U t := by
  have ht : 0 < t := by omega
  have hu := U_pos _ ht
  have hl := log_nonneg hu
  have hx := X_pos hs t
  have hd := factor_ge t
  have h₀ : 1 ≤ (U t:ℝ) := by exact_mod_cast hu
  by_cases h : s ≤ U t
  · have hb := seed_small hs ht (le_trans (by decide : 2 ≤ 3) ((min_order ht₀).trans hr.1))
    have hb' : ⌈Real.sqrt s⌉₊ ≤ U t := by
      rw [Nat.ceil_le,Real.sqrt_le_iff]
      exact ⟨by positivity,by exact_mod_cast (show s ≤ U t ^ 2 by nlinarith)⟩
    have he : (seed s t m:ℝ) ≤ U t := by exact_mod_cast hb.trans hb'
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h₁ : L (U t) ≤ (bits s:ℝ) :=
    (log_nat hu (le_of_not_ge h)).trans (Nat.le_ceil _)
  have he := close_seed hs ht₀ hr
  change (seed s t m:ℝ) ≤ factor t*scaleX s t+1 at he
  calc
    _ ≤ (factor t*scaleX s t+1)/(1+L (U t)) :=
      (div_le_div_of_nonneg_right he (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    _ ≤ _ := by
      rw [add_div,div_mul_eq_mul_div]
      apply add_le_add le_rfl
      exact (div_le_self (by norm_num) (by linarith)).trans h₀

theorem level_upper (hs : 0 < s) (ht₀ : 2 ≤ t) (hr : Range t m) :
    (level s t (bits s) (seed s t m):ℝ) ≤ levelRate t*scaleX s t + 8*U t := by
  have ht : 0 < t := by omega
  have hu := U_pos _ ht
  have hl := log_nonneg hu
  have hx := X_pos hs t
  have hd := factor_ge t
  have h₀ : 1 ≤ (U t:ℝ) := by exact_mod_cast hu
  have he : 0 < Δ t := zero_lt_one.trans_le (gain_one t)
  have h₁ : Real.sqrt (Real.sqrt ((s:ℝ)^2/t)) = Δ t/Real.sqrt (Real.sqrt t)*scaleX s t := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),
      Real.sqrt_div (by positivity),scaleX]
    field_simp
  have h₂ := small_ratio hs ht₀ hr
  unfold level levelRate
  push_cast
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  apply max_le
  · have hh := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.sqrt ((s:ℝ)^2/t)))).le
    have hi : 0 ≤ factor t/(1+L (U t))*scaleX s t := by positivity
    linarith only [hh,h₁,hi,h₀]
  · have hh := (Nat.ceil_lt_add_one (by positivity :
        0 ≤ (seed s t m:ℝ)/(1+bits s))).le
    have hi : 0 ≤ Δ t/Real.sqrt (Real.sqrt t)*scaleX s t := by positivity
    linarith only [hh,h₂,hi,h₀]

theorem window_upper (hs : 0 < s) (ht₀ : 2 ≤ t) (hr : Range t m) (hy : 1/2 ≤ y) :
    (window (seed s t m) (U t) y:ℝ) ≤
      factor t/y*scaleX s t + 23*U t := by
  have ht : 0 < t := by omega
  have hy' : 0 < y := by linarith
  have h₀ : 1 ≤ (U t:ℝ) := by exact_mod_cast U_pos _ ht
  have he := close_seed hs ht₀ hr
  change (seed s t m:ℝ) ≤ factor t*scaleX s t+1 at he
  apply (Nat.ceil_lt_add_one (by positivity :
    0 ≤ ((seed s t m:ℝ)+4*U t+6)/y)).le.trans
  rw [div_mul_eq_mul_div,← le_sub_iff_add_le,div_le_iff₀ hy',sub_mul,add_mul,div_mul_cancel₀ _ hy'.ne']
  nlinarith


end
end PaperII.Choices
