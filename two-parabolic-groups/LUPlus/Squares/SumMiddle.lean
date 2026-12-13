module

public import LUPlus.Squares.SumOuter

@[expose] public section

/-!
# Bounds for the middle range

Since n/e is separated from both poles 0 and -2, the denominator P
is large enough to control t. We split at |n/e| = 4 for a sharper
bound on the term multiplying t in the formula for k.
-/

namespace LU.Squares

private theorem pole_product (N E R : ℤ) (he : 0 ≤ E) (hn : 0 ≤ N)
    (hz : E < 4 * N) (ht : E < 16 * R) (ha : 2 * E - N ≤ R) :
    E ^ 2 ≤ 9 * N * R := by
  by_cases h : N ≤ E
  · have h₁ := mul_le_mul hz.le (show E ≤ R by omega) he (by omega)
    linarith only [h₁, sq_nonneg E]
  by_cases h' : 5 * N ≤ 9 * E
  · have h₁ := mul_le_mul (show E ≤ N by omega) (show E ≤ 5 * R by omega) he hn
    linarith only [h₁, sq_nonneg E]
  have h₁ := mul_le_mul (show 9 * E ≤ 5 * N by omega) ht.le he (by omega)
  linarith only [h₁, sq_nonneg E]

private theorem middle_p {n e P : ℤ} (he : 2250 ≤ |e|) (hn : |n| < 8 * |e|)
    (hp : P = n ^ 2 + (2 * n - 1) * (e - 1))
    (hz : |e| < 4 * |n|) (ht : |e| < 16 * |n + 2 * e|) :
    21 * |e| ^ 2 ≤ 200 * |P| ∧ (4 * |e| ≤ |n| → 4 * |e| ^ 2 ≤ |P|) := by
  have hp' : P = n * (n + 2 * e) - (2 * n + e - 1) := by rw [hp]; ring
  have h₁ := abs_sub_abs_le_abs_sub (n * (n + 2 * e)) (2 * n + e - 1)
  rw [← hp', abs_mul] at h₁
  have h₂ := abs_sub (2 * n + e) 1
  have h₃ := abs_add_le (2 * n) e
  rw [abs_one] at h₂
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h₃
  have h₄ := mul_le_mul_of_nonneg_right he (abs_nonneg e)
  have hfar : 4 * |e| ≤ |n| → 4 * |e| ^ 2 ≤ |P| := by
    intro h
    have h₇ := lower_abs_add n (2 * e)
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h₇
    have h₈ := mul_le_mul h (show 2 * |e| ≤ |n + 2 * e| by omega) (by omega) (abs_nonneg n)
    linarith only [h₁, h₂, h₃, h₄, h₈, hn, he]
  refine ⟨?_, hfar⟩
  by_cases h : 4 * |e| ≤ |n|
  · linarith only [hfar h, sq_nonneg |e|]
  · have h₅ := lower_abs_add (2 * e) n
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), add_comm] at h₅
    have h₆ := pole_product _ _ _ (abs_nonneg _) (abs_nonneg _) hz ht h₅
    linarith only [h₁, h₂, h₃, h₄, h₆, h, he]

private theorem middle_t {n e m P t j k : ℤ} (h : SumData n e m P t j k)
    (he : 2250 ≤ |e|) (hn : |n| < 8 * |e|) :
    |t| ≤ 10 * |e| ∧ (4 * |e| ≤ |n| → |t| ≤ |e|) := by
  obtain ⟨hp, hp'⟩ := middle_p he hn h.hp h.away_zero h.away_two
  have h₁ := abs_sub e 1
  rw [abs_one] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 3
  have h₃ := mul_le_mul_of_nonneg_right he (abs_nonneg e)
  have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg |e|)
  have h₅ : 20 * |P| * |t| ≤ 21 * |e| ^ 3 := by
    linarith only [he, h₂, h₃, h₄, h.habst]
  have hpos := sq_pos_of_pos (show 0 < |e| by omega)
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [h₅, mul_le_mul_of_nonneg_right hp (abs_nonneg t)]
  · intro hb
    apply le_of_mul_le_mul_left _ hpos
    linarith only [h₅, mul_le_mul_of_nonneg_right (hp' hb) (abs_nonneg t),
      mul_nonneg (sq_nonneg |e|) (abs_nonneg t)]

private theorem middle_k {n e m P t j k : ℤ} (h : SumData n e m P t j k) :
    |e| ^ 2 * |k| ≤ |n| ^ 2 + (2 + 2 * |e|) * |n| + 2 * |e| ^ 2 + 5 * |e| + 3 +
      (|e| + 3 + 4 * |n|) * |t| := by
  have h₁ := abs_add_le (n ^ 2) ((2 - 2 * e) * n)
  have h₂ := abs_add_le (n ^ 2 + (2 - 2 * e) * n) (2 * e ^ 2)
  have h₃ := abs_sub (n ^ 2 + (2 - 2 * e) * n + 2 * e ^ 2) (5 * e)
  have h₄ := abs_add_le (n ^ 2 + (2 - 2 * e) * n + 2 * e ^ 2 - 5 * e) 3
  have h₅ := abs_add_le (n ^ 2 + (2 - 2 * e) * n + 2 * e ^ 2 - 5 * e + 3)
    ((e + 3 - 4 * n) * t)
  rw [← h.hke] at h₅
  have h₆ := abs_sub 2 (2 * e)
  have h₇ := abs_sub (e + 3) (4 * n)
  have h₈ := abs_add_le e 3
  norm_num [abs_mul] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have h₉ := mul_le_mul_of_nonneg_right h₆ (abs_nonneg n)
  have h₁₀ := mul_le_mul_of_nonneg_right h₇ (abs_nonneg t)
  have h₁₁ := mul_le_mul_of_nonneg_right h₈ (abs_nonneg t)
  rw [sq_abs, sq_abs]
  linarith only [h₁, h₂, h₃, h₄, h₅, h₉, h₁₀, h₁₁]

theorem SumData.middle_bounds {n e m P t j k : ℤ} (h : SumData n e m P t j k)
    (hn : |n| < 8 * |e|) : 1000 ≤ |e| ∧ |j| < 20 ∧ |k| < 200 := by
  have hn' := h.hn
  have he : 2250 ≤ |e| := by omega
  obtain ⟨ht, ht'⟩ := middle_t h he hn
  have hj := h.j_bounds.2
  have hk := middle_k h
  have h₁ := mul_le_mul_of_nonneg_right he (abs_nonneg e)
  refine ⟨by omega, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ (abs_nonneg e)
    by_cases hb : 4 * |e| ≤ |n|
    · linarith only [he, hn, hj, ht' hb]
    · linarith only [he, hb, hj, ht]
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg |e|)
    by_cases hb : 4 * |e| ≤ |n|
    · have h₂ := mul_self_le_mul_self (abs_nonneg n) hn.le
      have h₃ := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ 2 + 2 * |e| by omega)
      have h₄ := mul_le_mul (show |e| + 3 + 4 * |n| ≤ |e| + 3 + 32 * |e| by omega)
        (ht' hb) (abs_nonneg _) (by omega)
      linarith only [hk, h₁, h₂, h₃, h₄, he]
    · have hb' : |n| ≤ 4 * |e| := by omega
      have h₂ := mul_self_le_mul_self (abs_nonneg n) hb'
      have h₃ := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2 + 2 * |e| by omega)
      have h₄ := mul_le_mul (show |e| + 3 + 4 * |n| ≤ |e| + 3 + 16 * |e| by omega)
        ht (abs_nonneg _) (by omega)
      linarith only [hk, h₁, h₂, h₃, h₄, he]

end LU.Squares
