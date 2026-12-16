module

public import PaperIIExplicit
public import PaperIIAsymRates
public import PaperIIDilation

@[expose] public section

namespace PaperII.Quota
open Columns
noncomputable section

variable {s t : ℕ} {y : ℝ}

theorem small_ratio (hs : 0 < s) (ht : 0 < t) :
    (seed s t (order (U t)):ℝ)/(1+bits s) ≤
    dilation (U t)/(1+L (U t))*scaleX s t + U t := by
  have hu := U_pos _ ht
  have hl := log_nonneg hu
  have hx := X_pos hs t
  have hd := dilation_ge (U t)
  have h₀ : 1 ≤ (U t:ℝ) := by exact_mod_cast hu
  by_cases h : s ≤ U t
  · have hb := seed_small hs ht (show 2 ≤ order (U t) by unfold order; omega)
    have hb' : ⌈Real.sqrt s⌉₊ ≤ U t := by
      rw [Nat.ceil_le,Real.sqrt_le_iff]
      exact ⟨by positivity,by exact_mod_cast (show s ≤ U t ^ 2 by nlinarith)⟩
    have he : (seed s t (order (U t)):ℝ) ≤ U t := by exact_mod_cast hb.trans hb'
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h₁ : L (U t) ≤ (bits s:ℝ) :=
    (log_nat hu (le_of_not_ge h)).trans (Nat.le_ceil _)
  have he := close_seed hs ht (bits_bounds ht).2.1 hu
  change (seed s t (order (U t)):ℝ) ≤ dilation (U t)*scaleX s t+1 at he
  calc
    _ ≤ (dilation (U t)*scaleX s t+1)/(1+L (U t)) :=
      (div_le_div_of_nonneg_right he (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    _ ≤ _ := by
      rw [add_div,div_mul_eq_mul_div]
      apply add_le_add le_rfl
      exact (div_le_self (by norm_num) (by linarith)).trans h₀

theorem level_upper (hs : 0 < s) (ht : 0 < t) :
    (level s t (bits s) (seed s t (order (U t))):ℝ) ≤ levelRate t*scaleX s t + 8*U t := by
  have hu := U_pos _ ht
  have hl := log_nonneg hu
  have hx := X_pos hs t
  have hd := dilation_ge (U t)
  have h₀ : 1 ≤ (U t:ℝ) := by exact_mod_cast hu
  have he : 0 < Δ t := zero_lt_one.trans_le (gain_one t)
  have h₁ : Real.sqrt (Real.sqrt ((s:ℝ)^2/t)) = Δ t/Real.sqrt (Real.sqrt t)*scaleX s t := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),
      Real.sqrt_div (by positivity),scaleX]
    field_simp
  have h₂ := small_ratio hs ht
  unfold level levelRate
  push_cast
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  apply max_le
  · have hh := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.sqrt ((s:ℝ)^2/t)))).le
    have hi : 0 ≤ dilation (U t)/(1+L (U t))*scaleX s t := by positivity
    linarith only [hh,h₁,hi,h₀]
  · have hh := (Nat.ceil_lt_add_one (by positivity :
        0 ≤ (seed s t (order (U t)):ℝ)/(1+bits s))).le
    have hi : 0 ≤ Δ t/Real.sqrt (Real.sqrt t)*scaleX s t := by positivity
    linarith only [hh,h₂,hi,h₀]

theorem window_upper (hs : 0 < s) (ht : 0 < t) (hy : 1/2 ≤ y) :
    (window (seed s t (order (U t))) (U t) y:ℝ) ≤
      dilation (U t)/y*scaleX s t + 23*U t := by
  have hy' : 0 < y := by linarith
  have h₀ : 1 ≤ (U t:ℝ) := by exact_mod_cast U_pos _ ht
  have he := close_seed hs ht (bits_bounds ht).2.1 (U_pos _ ht)
  change (seed s t (order (U t)):ℝ) ≤ dilation (U t)*scaleX s t+1 at he
  apply (Nat.ceil_lt_add_one (by positivity :
    0 ≤ ((seed s t (order (U t)):ℝ)+4*U t+6)/y)).le.trans
  rw [div_mul_eq_mul_div,← le_sub_iff_add_le,div_le_iff₀ hy',sub_mul,add_mul,div_mul_cancel₀ _ hy'.ne']
  nlinarith

theorem radius_upper (hy : 1/2 ≤ y) (hy' : y < 1) (a b : ℕ) :
    (radius a b y:ℝ) ≤ a + (b:ℝ)/2*stretch y + 1 := by
  have hp := stretch_lower hy hy'
  unfold radius
  push_cast
  apply max_le
  · have h : 0 ≤ (b:ℝ)/2*stretch y := by positivity
    linarith
  · linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (b:ℝ)/2*stretch y),
      Nat.cast_nonneg (α:=ℝ) a]

end
end PaperII.Quota
