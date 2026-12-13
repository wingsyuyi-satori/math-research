module

public import LUPlus.Squares.SumCore

@[expose] public section

/-!
# A quadratic consequence of the two odd quotients

The identity is checked as a polynomial identity after clearing the
common denominator. In particular no converse to elimination is used.
-/

namespace LU.Squares

def sumA (j k : ℤ) : ℤ := (j ^ 2 - 10 * j - 9 * k + 25) ^ 2

def sumB (j k : ℤ) : ℤ :=
  6 * j ^ 4 - 56 * j ^ 3 + 68 * j ^ 2 + 520 * j - 1050 +
    (2 * j ^ 3 + 22 * j ^ 2 + 14 * j + 282) * k - (6 * j + 312) * k ^ 2

def sumC (j k : ℤ) : ℤ :=
  9 * j ^ 4 + 12 * j ^ 3 - 122 * j ^ 2 - 84 * j + 441 +
    (-10 * j ^ 3 - 44 * j ^ 2 - 90 * j + 112) * k +
    (j ^ 2 + 36 * j + 200) * k ^ 2 - 4 * k ^ 3

private def scaled (s j k e : ℤ) : ℤ :=
  (j ^ 2 - 10 * j * s - 9 * k * s + 25 * s ^ 2) ^ 2 +
  (6 * j ^ 4 - 56 * j ^ 3 * s + 68 * j ^ 2 * s ^ 2 + 520 * j * s ^ 3 - 1050 * s ^ 4 +
    (2 * j ^ 3 + 22 * j ^ 2 * s + 14 * j * s ^ 2 + 282 * s ^ 3) * k -
    (6 * j + 312 * s) * k ^ 2 * s) * e +
  (9 * j ^ 4 + 12 * j ^ 3 * s - 122 * j ^ 2 * s ^ 2 - 84 * j * s ^ 3 + 441 * s ^ 4 +
    (-10 * j ^ 3 - 44 * j ^ 2 * s - 90 * j * s ^ 2 + 112 * s ^ 3) * k +
    (j ^ 2 + 36 * j * s + 200 * s ^ 2) * k ^ 2 - 4 * k ^ 3 * s) * e ^ 2

set_option maxHeartbeats 1200000 in
private theorem scaled_eq (s j k e : ℤ) : scaled s (s * j) (s * k) e =
    s ^ 4 * (sumA j k + sumB j k * e + sumC j k * e ^ 2) := by
  unfold scaled sumA sumB sumC
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem scaled_zero (n e P : ℤ) (hp : P = n ^ 2 + (2 * n - 1) * (e - 1)) :
    scaled (e ^ 2 * P) (e * ((e - 1) ^ 3 + (2 * n + 1) * P))
      ((n ^ 2 - e * (e - 1)) ^ 2) e = 0 := by
  unfold scaled
  rw [hp]
  ring

theorem SumData.quadratic {n e m P t j k : ℤ} (h : SumData n e m P t j k) :
    sumA j k + sumB j k * e + sumC j k * e ^ 2 = 0 := by
  have he0 : e ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by decide) h.he)
  have hs0 := pow_ne_zero 4 (mul_ne_zero (pow_ne_zero 2 he0) h.hp0)
  apply mul_left_cancel₀ hs0
  have hj : e ^ 2 * P * j = e * ((e - 1) ^ 3 + (2 * n + 1) * P) := by
    linear_combination e * h.hjp'
  rw [mul_zero, ← scaled_eq, hj, h.hkp']
  exact scaled_zero n e P h.hp

end LU.Squares
