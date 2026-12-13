module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Integral parameters in the sum-one branch

The integer P divides the cube of e - 1. Two odd quotients j and k
will eliminate n and give a quadratic equation in e.
-/

namespace LU.Squares

structure SumData (n e m P t j k : ℤ) : Prop where
  hn : 18000 ≤ |n|
  ho : n % 2 = 1
  he : 40 ≤ |e|
  hm : e * m = n ^ 2
  hp : P = n ^ 2 + (2 * n - 1) * (e - 1)
  ht : P * t = (e - 1) ^ 3
  hj : e * j = t + 2 * n + 1
  hjp : P * j = (e - 1) * (e - 2) + (2 * n + 4 * e - 3) * m
  hkp : P * k = (m - (e - 1)) ^ 2
  hjodd : j % 2 = 1
  hkodd : k % 2 = 1

private theorem odd_factor (x y : ℤ) (h : x * y % 2 = 1) : x % 2 = 1 := by
  by_contra hx
  have h0 : x % 2 = 0 := by omega
  rw [Int.mul_emod, h0, zero_mul] at h
  omega

private theorem sum_parity (n e m P j k : ℤ) (ho : n % 2 = 1) (hm : e * m = n ^ 2)
    (hjp : P * j = (e - 1) * (e - 2) + (2 * n + 4 * e - 3) * m)
    (hkp : P * k = (m - (e - 1)) ^ 2) : j % 2 = 1 ∧ k % 2 = 1 := by
  have hno : e * m % 2 = 1 := by rw [hm, sq, Int.mul_emod, ho]; decide
  have he := odd_factor e m hno
  have hmo := odd_factor m e (by rw [mul_comm]; exact hno)
  have he' : (e - 1) % 2 = 0 := by omega
  have hm' : (m - (e - 1)) % 2 = 1 := by omega
  have hn' : (2 * n + 4 * e - 3) % 2 = 1 := by omega
  constructor
  · apply odd_factor j P
    rw [mul_comm, hjp, Int.add_emod, Int.mul_emod, he', zero_mul,
      Int.mul_emod (2 * n + 4 * e - 3), hn', hmo]
    decide
  · apply odd_factor k P
    rw [mul_comm, hkp, sq, Int.mul_emod, hm']
    decide

theorem sumData_of_eq (n e d : ℤ) (hn : 18000 ≤ |n|) (ho : n % 2 = 1) (he : 40 ≤ |e|)
    (hd : e * d * (n ^ 2 + (2 * n - 1) * (e - 1)) = -(n ^ 2) * (e - 1) ^ 2) :
    ∃ m P t j k : ℤ, SumData n e m P t j k := by
  let P := n ^ 2 + (2 * n - 1) * (e - 1)
  let m := n ^ 2 * (2 - e) - d * P
  have he0 : e ≠ 0 := abs_pos.mp (by omega)
  have hm : e * m = n ^ 2 := by
    unfold m P
    linear_combination -hd
  have hd' : d * P = -m * (e - 1) ^ 2 := by
    apply mul_left_cancel₀ he0
    unfold P
    linear_combination hd + (e - 1) ^ 2 * hm
  let t := 4 * (e - 1) ^ 3 - (2 * n + 1 + 4 * (e - 1)) * ((e - 1) ^ 2 + e * d)
  have ht : P * t = (e - 1) ^ 3 := by
    unfold t P
    linear_combination -(2 * n + 1 + 4 * (e - 1)) * hd
  let F := (2 * n - 3) * m + 4 * n ^ 2 - 1
  have hF : P * (2 * n + 1) = 1 + e * F := by
    unfold P F
    linear_combination -(2 * n - 3) * hm
  let j := (2 * n + 1) * (e ^ 2 - 3 * e + 3) - F * t
  have hj : e * j = t + 2 * n + 1 := by
    unfold j
    linear_combination t * hF - (2 * n + 1) * ht
  have hjp : P * j = (e - 1) * (e - 2) + (2 * n + 4 * e - 3) * m := by
    apply mul_left_cancel₀ he0
    unfold F at hF
    linear_combination P * hj + ht + hF - 4 * e * hm
  let k := P - 2 * (e - 1) * (m + 2 * n) - d * (m + 4 * n + 4 * e)
  have hkp : P * k = (m - (e - 1)) ^ 2 := by
    have hP : P - (e - 1) * (m + 2 * n) = m - (e - 1) := by
      unfold P
      linear_combination -hm
    rw [← hP]
    unfold k
    linear_combination -(m + 4 * n + 4 * e) * hd' + 4 * (e - 1) ^ 2 * hm
  obtain ⟨hjodd, hkodd⟩ := sum_parity n e m P j k ho hm hjp hkp
  exact ⟨m, P, t, j, k, hn, ho, he, hm, rfl, ht, hj, hjp, hkp, hjodd, hkodd⟩

namespace SumData

variable {n e m P t j k : ℤ} (h : SumData n e m P t j k)
include h

theorem hp0 : P ≠ 0 := by
  have he := le_abs.mp h.he
  have h0 := pow_ne_zero 3 (show e - 1 ≠ 0 by omega)
  rw [← h.ht] at h0
  exact left_ne_zero_of_mul h0

theorem habsm : |e| * |m| = |n| ^ 2 := by
  rw [← abs_mul, h.hm, abs_pow]

theorem habst : |P| * |t| = |e - 1| ^ 3 := by
  rw [← abs_mul, h.ht, abs_pow]

theorem hjp' : e * P * j = (e - 1) ^ 3 + (2 * n + 1) * P := by
  linear_combination P * h.hj + h.ht

theorem hkp' : e ^ 2 * P * k = (n ^ 2 - e * (e - 1)) ^ 2 := by
  rw [mul_assoc, h.hkp, ← mul_pow, mul_sub, h.hm]

theorem hke : e ^ 2 * k = n ^ 2 + (2 - 2 * e) * n + 2 * e ^ 2 - 5 * e + 3 +
    (e + 3 - 4 * n) * t := by
  apply mul_left_cancel₀ h.hp0
  have ht := h.ht
  have hk := h.hkp'
  rw [h.hp] at ht hk ⊢
  linear_combination hk - (e + 3 - 4 * n) * ht

theorem hgap : e ^ 2 * (4 * k - (j - 2) ^ 2 - 4) =
    4 * n - 16 * e + 12 - (20 * n - 12 - 8 * e) * t - (1 + t) ^ 2 := by
  linear_combination 4 * h.hke - (e * j + t + 2 * n + 1 - 4 * e) * h.hj

theorem hgapmod : (4 * k - (j - 2) ^ 2 - 4) % 8 = 7 := by
  have hk := h.hkodd
  have hj := h.hjodd
  have hodd : (j - 2) % 8 = 1 ∨ (j - 2) % 8 = 3 ∨
      (j - 2) % 8 = 5 ∨ (j - 2) % 8 = 7 := by omega
  have hs : (j - 2) ^ 2 % 8 = 1 := by
    rw [sq, Int.mul_emod]
    rcases hodd with h' | h' | h' | h' <;> rw [h'] <;> decide
  omega

theorem hsmall : P * (k - j) + 6 * n ^ 2 = m ^ 2 - 2 * n * m + 5 * m + e - 1 := by
  linear_combination h.hkp - h.hjp - 6 * h.hm

theorem hnear : P * (k - 9 * j - 48) =
    46 * (n + 2 * e) ^ 2 - 3 * e - 20 * (n + 2 * e) - 65 -
      26 * (n + 2 * e) * (m + 4 * n + 4 * e) + 29 * (m + 4 * n + 4 * e) +
      (m + 4 * n + 4 * e) ^ 2 := by
  linear_combination h.hkp - 9 * h.hjp - 48 * h.hp + 6 * h.hm

end SumData

end LU.Squares
