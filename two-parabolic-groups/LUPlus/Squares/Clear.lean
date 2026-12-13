module

public import LUPlus.Squares.FiveCore
public import LUPlus.Continuant.IntegerCheck

@[expose] public section

/-!
# Clearing denominators in the square family

A zero at even length forces n - 1 to divide one. At lengths three
and five clearing the denominator gives explicit integer equations.
-/

namespace LU.Squares

open LU.Arithmetic LU.Continuant

theorem square_ne {n : ℤ} (hn : 1 < |n|) : square n ≠ 0 := by
  rw [Int.abs_eq_natAbs] at hn
  have h0 : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : (n:ℚ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
  exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h1)) (pow_ne_zero _ h0)

private theorem sq_cast (n : ℤ) : (↑(n.natAbs ^ 2) : ℤ) = n^2 := by
  rw [← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg _)]

private theorem clear_zero {n : ℤ} {w : List ℤ} (hn : 1 < |n|)
    (hz : D (square n) w = 0) :
    (integralPair ((n-1).natAbs^2) (n.natAbs^2) w).1 = 0 := by
  rw [Int.abs_eq_natAbs] at hn
  have ht : n.natAbs^2 ≠ 0 := pow_ne_zero 2 (by omega)
  have h := (integralPair_eq ((n-1).natAbs^2) (n.natAbs^2) ht w).1
  have hq : (↑((n-1).natAbs^2):ℚ) / ↑(n.natAbs^2) = square n := by
    rw [← Int.cast_natCast ((n-1).natAbs^2),← Int.cast_natCast (n.natAbs^2),sq_cast,sq_cast]
    push_cast
    rfl
  rw [hq,hz,mul_zero] at h
  exact_mod_cast h

private theorem residue (n : ℤ) (w : List ℤ) :
    let v := integerRev ((n-1).natAbs^2) (n.natAbs^2) w
    (w.length % 2 = 0 → n-1 ∣ v.1-1) ∧ (w.length % 2 = 1 → n-1 ∣ v.2-1) := by
  induction w with
  | nil => simp [integerRev]
  | cons a w ih =>
    simp only [integerRev,List.length_cons,sq_cast]
    constructor
    · intro h
      have ho : w.length % 2 = 1 := by omega
      rw [ite_eq_right (by omega : w.length % 2 ≠ 0)]
      obtain ⟨k,hk⟩ := ih.2 ho
      refine ⟨a*(n-1)*(integerRev ((n-1).natAbs^2) (n.natAbs^2) w).1+
        (n+1)*(integerRev ((n-1).natAbs^2) (n.natAbs^2) w).2+k,?_⟩
      linear_combination hk
    · intro h
      obtain ⟨k,hk⟩ := ih.1 (by omega)
      refine ⟨(n+1)*(integerRev ((n-1).natAbs^2) (n.natAbs^2) w).1+k,?_⟩
      linear_combination hk

theorem exclude_even {n : ℤ} {w : List ℤ} (hn : 1 < |n|) (h2 : n ≠ 2)
    (hz : D (square n) w = 0) (he : w.length % 2 = 0) : False := by
  have h := (residue n w.reverse).1 (by simpa using he)
  have ht := clear_zero hn hz
  unfold integralPair at ht
  rw [ht] at h
  obtain ⟨k,hk⟩ := h
  have hh : (n-1)*(-k) = 1 := by rw [mul_neg,← hk]; norm_num
  rw [Int.abs_eq_natAbs] at hn
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hh with h|h <;> omega

theorem clear_three {n a b c : ℤ} (hn : 1 < |n|)
    (hz : D (square n) [a,b,c] = 0) : n^2*(a+c)+(n-1)^2*a*b*c = 0 := by
  have h := clear_zero hn hz
  rw [Int.abs_eq_natAbs] at hn
  simp [integralPair,integerRev] at h
  apply mul_left_cancel₀ (pow_ne_zero 4 (show n ≠ 0 by omega))
  linear_combination h

theorem clear_five {n a b c d e : ℤ} (hn : 1 < |n|)
    (hz : D (square n) [a,b,c,d,e] = 0) : zeroFive n a b c d e := by
  have h := clear_zero hn hz
  rw [Int.abs_eq_natAbs] at hn
  simp [integralPair,integerRev] at h
  unfold zeroFive X
  apply mul_left_cancel₀ (pow_ne_zero 6 (show n ≠ 0 by omega))
  linear_combination h

end LU.Squares
