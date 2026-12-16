module

public import PaperIILocalError

@[expose] public section

namespace PaperII.Quota
open Columns
noncomputable section

variable {s t u : ℕ}

theorem X_pos (hs : 0 < s) (t : ℕ) : 0 < scaleX s t :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (zero_lt_one.trans_le (gain_one t))

theorem dilated (ht : 0 < t) (hu : t ≤ 2^u) (hu' : 1 ≤ u) :
    Δ t ^ (2*order u) ≤ Dval t (order u) * dilation u ^ (2*order u) := by
  have he : dilation u^u = overhead u := by
    rw [dilation,← Real.rpow_mul_natCast (zero_le_one.trans (overhead_one u)),
      one_div,inv_mul_cancel₀ (by positivity : (u:ℝ) ≠ 0),Real.rpow_one]
  apply (gain_product ht hu).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (exact_gain ht
    (by unfold order;omega : 2 ≤ order u)).2)
  rw [← he,← pow_mul]
  apply pow_le_pow_right₀ (dilation_ge u)
  unfold order
  nlinarith

theorem close_seed (hs : 0 < s) (ht : 0 < t) (hu : t ≤ 2^u) (hu' : 1 ≤ u) :
    (seed s t (order u):ℝ) ≤ dilation u * scaleX s t + 1 := by
  let y := dilation u * scaleX s t
  let b := ⌈y⌉₊
  have hd : 0 < Δ t := zero_lt_one.trans_le (gain_one t)
  have he : 0 < dilation u := zero_lt_one.trans_le (dilation_ge u)
  have hp : 0 < y := mul_pos he (X_pos hs t)
  have hb : 0 < b := Nat.ceil_pos.mpr hp
  have hM : 2 ≤ order u := by unfold order; omega
  have h : (s:ℝ)^order u ≤ y^(2*order u)*Dval t (order u) := by
    have hh : y = dilation u * Real.sqrt s / Δ t := by unfold y scaleX; rw [mul_div_assoc]
    rw [hh,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_pow,
      pow_mul (Real.sqrt (s:ℝ)), Real.sq_sqrt (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (dilated ht hu hu')
      (show (0:ℝ) ≤ (s:ℝ)^order u by positivity)
    linarith only [h1]
  have hok : ScaleOK s t (order u) b :=
    ⟨hb,h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le
      (Nat.le_ceil _) _) (zero_le_one.trans (exact_gain ht hM).2))⟩
  exact (Nat.cast_le.mpr ((seed_least s ht hM).2 hok) : (seed s t (order u):ℝ) ≤ b).trans
    (Nat.ceil_lt_add_one hp.le).le

theorem lower_seed (s : ℕ) (ht : 0 < t) {M : ℕ} (hM : 2 ≤ M) :
    scaleX s t ≤ (seed s t M:ℝ) := by
  have hd : 0 < Δ t := zero_lt_one.trans_le (gain_one t)
  rw [scaleX,div_le_iff₀ hd]
  apply le_of_pow_le_pow_left₀ (show 2*M ≠ 0 by omega) (by positivity)
  rw [mul_pow,pow_mul (Real.sqrt (s:ℝ)),Real.sq_sqrt (by positivity)]
  have hx : ScaleOK s t M (seed s t M) := (seed_least s ht hM).1
  exact hx.2.trans (mul_le_mul_of_nonneg_left (product_le ht hM) (by positivity))

end
end PaperII.Quota
