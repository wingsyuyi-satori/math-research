module

public import LUPlus.Squares.SumPoles

@[expose] public section

/-!
# The outer range of the sum-one branch

When |n| is at least 8|e| the gap 4k - (j - 2)^2 - 4 must be -1.
Its size also bounds |n/e| and thus |j| absolutely.
-/

namespace LU.Squares

theorem cube_shift {e : ℤ} (he : 40 ≤ |e|) : 10 * |e - 1| ^ 3 ≤ 11 * |e| ^ 3 := by
  have h₁ := abs_sub e 1
  rw [abs_one] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 3
  have h₃ := mul_le_mul_of_nonneg_right he (abs_nonneg e)
  have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg |e|)
  linarith only [he, h₂, h₃, h₄]

theorem SumData.j_bounds {n e m P t j k : ℤ} (h : SumData n e m P t j k) :
    2 * |n| - |t| - 1 ≤ |e| * |j| ∧ |e| * |j| ≤ 2 * |n| + |t| + 1 := by
  have h₁ := lower_abs_add (2 * n) (t + 1)
  have h₂ := abs_add_le (2 * n) (t + 1)
  have h₃ := abs_add_le t 1
  have heq : 2 * n + (t + 1) = e * j := by linarith only [h.hj]
  rw [heq, abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h₁ h₂
  rw [abs_one] at h₃
  omega

private theorem outer_p {n e P : ℤ} (he : 40 ≤ |e|) (hb : 8 * |e| ≤ |n|)
    (hp : P = n ^ 2 + (2 * n - 1) * (e - 1)) :
    11 * |n| ^ 2 ≤ 15 * |P| := by
  have h₁ := lower_abs_add (n ^ 2) ((2 * n - 1) * (e - 1))
  rw [← hp, abs_pow, abs_mul] at h₁
  have h₂ := abs_sub (2 * n) 1
  have h₃ := abs_sub e 1
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), abs_one] at h₂
  rw [abs_one] at h₃
  have h₄ := mul_le_mul h₂ h₃ (abs_nonneg _) (by omega)
  have h₅ := mul_le_mul_of_nonneg_right hb (abs_nonneg n)
  have h₆ := mul_le_mul_of_nonneg_right (show 320 ≤ |n| by omega) (abs_nonneg n)
  linarith only [he, hb, h₁, h₄, h₅, h₆]

private theorem outer_t {n e m P t j k : ℤ} (h : SumData n e m P t j k)
    (hb : 8 * |e| ≤ |n|) :
    2 * |n| ^ 2 * |t| ≤ 3 * |e| ^ 3 ∧ 1 ≤ |t| ∧ 40 * |t| ≤ |e| := by
  have he := h.he
  have h₁ := mul_le_mul_of_nonneg_right (outer_p he hb h.hp) (abs_nonneg t)
  have h₂ : 2 * |n| ^ 2 * |t| ≤ 3 * |e| ^ 3 := by
    linarith only [h₁, h.habst, cube_shift he]
  have h₃ : 1 ≤ |t| := by
    have he' := le_abs.mp he
    have h₀ := pow_ne_zero 3 (show e - 1 ≠ 0 by omega)
    rw [← h.ht] at h₀
    exact Int.one_le_abs (right_ne_zero_of_mul h₀)
  refine ⟨h₂, h₃, ?_⟩
  have h₄ := mul_self_le_mul_self (by omega) hb
  have h₅ := mul_le_mul_of_nonneg_right h₄ (abs_nonneg t)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < |e| by omega))
  linarith only [h₂, h₅, mul_nonneg (sq_nonneg |e|) (abs_nonneg t)]

private theorem outer_error (n e t : ℤ) (hb : 8 * |e| ≤ |n|)
    (ht : 1 ≤ |t|) (ht' : 40 * |t| ≤ |e|) :
    |4 * n - 16 * e + 12 - (20 * n - 12 - 8 * e) * t - (1 + t) ^ 2| ≤
      28 * |n| * |t| := by
  have h₁ := abs_sub (4 * n) (16 * e)
  have h₂ := abs_add_le (4 * n - 16 * e) 12
  have h₃ := abs_sub (4 * n - 16 * e + 12) ((20 * n - 12 - 8 * e) * t)
  have h₄ := abs_sub (4 * n - 16 * e + 12 - (20 * n - 12 - 8 * e) * t) ((1 + t) ^ 2)
  have h₅ := abs_sub (20 * n) 12
  have h₆ := abs_sub (20 * n - 12) (8 * e)
  have h₇ := abs_add_le 1 t
  norm_num [abs_mul, abs_pow] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have h₈ := mul_le_mul_of_nonneg_right h₅ (abs_nonneg t)
  have h₉ := mul_le_mul_of_nonneg_right h₆ (abs_nonneg t)
  have h₁₀ := mul_self_le_mul_self (abs_nonneg _) h₇
  rw [← sq, sq_abs] at h₁₀
  have h₁₁ := mul_le_mul_of_nonneg_left ht (abs_nonneg n)
  have h₁₂ := mul_le_mul_of_nonneg_left ht (abs_nonneg e)
  have h₁₃ := mul_le_mul_of_nonneg_right hb (abs_nonneg t)
  have h₁₄ := mul_le_mul_of_nonneg_right (show 27 + |t| ≤ |n| by omega) (abs_nonneg t)
  linarith only [h₁, h₂, h₃, h₄, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, ht]

theorem SumData.outer_bounds {n e m P t j k : ℤ} (h : SumData n e m P t j k)
    (hb : 8 * |e| ≤ |n|) :
    13 ≤ |j| ∧ |j| < 89 ∧ 4 * k - (j - 2) ^ 2 = 3 := by
  have he := h.he
  obtain ⟨ht, ht₁, ht₂⟩ := outer_t h hb
  let D := 4 * k - (j - 2) ^ 2 - 4
  have h₁ := outer_error n e t hb ht₁ ht₂
  rw [← h.hgap, abs_mul, abs_pow] at h₁
  have h₂ : |D| * |n| ≤ 42 * |e| := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < |e| by omega))
    unfold D
    linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg n), ht]
  have h₃ : |D| < 7 := by
    apply lt_of_mul_lt_mul_right _ (abs_nonneg n)
    linarith only [he, hb, h₂]
  have h₄ := abs_lt.mp h₃
  have h₅ : D % 8 = 7 := h.hgapmod
  have hD : D = -1 := by omega
  rw [hD, abs_neg, abs_one, one_mul] at h₂
  obtain ⟨hlo, hhi⟩ := h.j_bounds
  refine ⟨?_, ?_, by unfold D at hD; omega⟩
  · apply le_of_mul_le_mul_left _ (show 0 < |e| by omega)
    linarith only [he, hb, ht₂, hlo]
  · apply lt_of_mul_lt_mul_left _ (abs_nonneg e)
    linarith only [he, h₂, ht₂, hhi]

end LU.Squares
