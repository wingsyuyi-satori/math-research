module

public import LUPlus.Squares.SumCore

@[expose] public section

/-!
# The two possible poles in the sum-one branch

We work throughout with integers. Near n/e = 0 we compare k with j.
Near n/e = -2 we use the shifted square (n + 2e)^2 and compare k with
9j + 48. Both differences are even.
-/

namespace LU.Squares

private theorem even_gap {P q : ℤ} (hq : q % 2 = 0) (h0 : P * q ≠ 0)
    (hhi : |P * q| < 2 * |P|) : False := by
  have hq0 := right_ne_zero_of_mul h0
  have hq2 : 2 ≤ |q| := le_abs.mpr (by omega)
  rw [abs_mul, mul_comm 2] at hhi
  exact hhi.not_ge (mul_le_mul_of_nonneg_left hq2 (abs_nonneg P))

theorem lower_abs_add (a b : ℤ) : |a| - |b| ≤ |a + b| := by
  simpa only [abs_neg, sub_neg_eq_add] using abs_sub_abs_le_abs_sub a (-b)

private theorem pole_bounds {N E M c : ℤ} (hN : 0 < N) (hM : 0 ≤ M)
    (hEM : E * M = N ^ 2) (hc : 1 ≤ c) (hb : c * N ≤ E) :
    1 ≤ M ∧ E ≤ N ^ 2 ∧ c * M ≤ N ∧ c ≤ N := by
  have hE : 0 < E := lt_of_lt_of_le (mul_pos (by omega) hN) hb
  have hM1 : 1 ≤ M := by
    by_contra! h
    have h0 : M = 0 := by omega
    rw [h0, mul_zero] at hEM
    exact (sq_pos_of_pos hN).ne hEM
  have hEN : E ≤ N ^ 2 := by
    rw [← hEM]
    simpa using mul_le_mul_of_nonneg_left hM1 hE.le
  have hMN : c * M ≤ N := by
    apply le_of_mul_le_mul_left _ hN
    linarith only [mul_le_mul_of_nonneg_right hb hM, hEM]
  exact ⟨hM1, hEN, hMN, (le_of_mul_le_mul_right (by linarith only [hb, hEN]) hN)⟩

private theorem pole_zero_error (n e m : ℤ) (hn : 18000 ≤ |n|) (hm : |e| * |m| = |n| ^ 2)
    (hb : 4 * |n| ≤ |e|) :
    |m ^ 2 - 2 * n * m + 5 * m + e - 1| ≤ 2 * |n| ^ 2 := by
  obtain ⟨_, hEN, hMN, _⟩ := pole_bounds (by omega : 0 < |n|) (abs_nonneg m) hm (by decide) hb
  have h₁ := abs_sub (m ^ 2) (2 * n * m)
  have h₂ := abs_add_le (m ^ 2 - 2 * n * m) (5 * m)
  have h₃ := abs_add_le (m ^ 2 - 2 * n * m + 5 * m) e
  have h₄ := abs_sub (m ^ 2 - 2 * n * m + 5 * m + e) 1
  rw [abs_pow, abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h₁
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 5)] at h₂
  rw [abs_one] at h₄
  have h₅ := mul_le_mul_of_nonneg_right hMN (abs_nonneg m)
  have h₆ := mul_le_mul_of_nonneg_right hMN (abs_nonneg n)
  have h₇ := mul_le_mul_of_nonneg_right hn (abs_nonneg n)
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, hEN, hMN, hn]

theorem SumData.away_zero {n e m P t j k : ℤ} (h : SumData n e m P t j k) :
    |e| < 4 * |n| := by
  by_contra! hb
  have hn := h.hn
  have hP : 5 * |n| ^ 2 < |P| := by
    have hw := abs_sub_abs_le_abs_sub (2 * n) 1
    have hz := abs_sub_abs_le_abs_sub e 1
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), abs_one] at hw
    rw [abs_one] at hz
    have hwz := mul_le_mul hw (show 4 * |n| - 1 ≤ |e - 1| by omega)
      (by omega) (abs_nonneg _)
    have h₁ := lower_abs_add ((2 * n - 1) * (e - 1)) (n ^ 2)
    rw [add_comm, ← h.hp, abs_mul, abs_pow] at h₁
    linarith only [h₁, hwz, hn, mul_le_mul_of_nonneg_right hn (abs_nonneg n)]
  have herr := pole_zero_error n e m hn h.habsm hb
  rw [← h.hsmall, ← sq_abs n] at herr
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  have hj := h.hjodd
  have hk := h.hkodd
  have hpos := sq_pos_of_pos (show 0 < |n| by omega)
  exact even_gap (P := P) (q := k - j) (by omega) (by omega) (abs_lt.mpr (by omega))

private theorem pole_two_error (r e u : ℤ) (hr : 0 < |r|) (hu : |e| * |u| = |r| ^ 2)
    (hb : 16 * |r| ≤ |e|) :
    |-(3 * e) - 20 * r - 65 - 26 * r * u + 29 * u + u ^ 2| ≤ 8 * |r| ^ 2 := by
  obtain ⟨_, hER, hUR, hr16⟩ := pole_bounds hr (abs_nonneg u) hu (by decide) hb
  have h₁ := abs_sub (-(3 * e)) (20 * r)
  have h₂ := abs_sub (-(3 * e) - 20 * r) 65
  have h₃ := abs_sub (-(3 * e) - 20 * r - 65) (26 * r * u)
  have h₄ := abs_add_le (-(3 * e) - 20 * r - 65 - 26 * r * u) (29 * u)
  have h₅ := abs_add_le (-(3 * e) - 20 * r - 65 - 26 * r * u + 29 * u) (u ^ 2)
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3),
    abs_of_pos (by decide : (0 : ℤ) < 20)] at h₁
  rw [abs_of_pos (by decide : (0 : ℤ) < 65)] at h₂
  rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 26)] at h₃
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 29)] at h₄
  rw [abs_pow] at h₅
  have h₆ := mul_le_mul_of_nonneg_right hUR (abs_nonneg u)
  have h₇ := mul_le_mul_of_nonneg_right hUR (abs_nonneg r)
  have h₈ := mul_le_mul_of_nonneg_right hr16 (abs_nonneg r)
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hER, hUR, hr16]

private theorem away_two_bound (r e P : ℤ) (hr : 16 ≤ |r|) (hb : 16 * |r| ≤ |e|)
    (hp : P = e * (3 - 2 * r) + (r - 1) ^ 2) : 27 * |r| ^ 2 < |P| := by
  have h₁ := lower_abs_add (e * (3 - 2 * r)) ((r - 1) ^ 2)
  rw [← hp, abs_mul, abs_pow] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (2 * r) 3
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), abs_of_pos (by decide : (0 : ℤ) < 3),
    abs_sub_comm] at h₂
  have h₃ := abs_sub r 1
  rw [abs_one] at h₃
  have h₄ := mul_le_mul hb h₂ (by omega) (abs_nonneg e)
  have h₅ := mul_self_le_mul_self (abs_nonneg _) h₃
  have h₆ := mul_le_mul_of_nonneg_right hr (abs_nonneg r)
  linarith only [hr, h₁, h₄, h₅, h₆]

theorem SumData.away_two {n e m P t j k : ℤ} (h : SumData n e m P t j k) :
    |e| < 16 * |n + 2 * e| := by
  by_contra! hb
  let r := n + 2 * e
  let u := m + 4 * n + 4 * e
  have hr : 0 < |r| := by
    have ho := h.ho
    exact abs_pos.mpr (show n + 2 * e ≠ 0 by omega)
  have hu : |e| * |u| = |r| ^ 2 := by
    rw [← abs_mul, sq_abs]
    have hu' : e * u = r ^ 2 := by
      unfold u r
      linear_combination h.hm
    rw [hu', abs_sq]
  have hr16 := (pole_bounds hr (abs_nonneg u) hu (by decide) hb).2.2.2
  have hp : P = e * (3 - 2 * r) + (r - 1) ^ 2 := by
    unfold r
    rw [h.hp]
    ring
  have hP := away_two_bound r e P hr16 hb hp
  have h₁ : P * (k - 9 * j - 48) - 46 * |r| ^ 2 =
      -(3 * e) - 20 * r - 65 - 26 * r * u + 29 * u + u ^ 2 := by
    rw [sq_abs, h.hnear]
    unfold r u
    ring
  have herr := pole_two_error r e u hr hu hb
  rw [← h₁] at herr
  obtain ⟨hl, hh⟩ := abs_le.mp herr
  have hj := h.hjodd
  have hk := h.hkodd
  have hpos := sq_pos_of_pos hr
  exact even_gap (P := P) (q := k - 9 * j - 48) (by omega) (by omega) (abs_lt.mpr (by omega))

end LU.Squares
