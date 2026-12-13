module

public import LUPlus.Arithmetic.Inner

@[expose] public section

/-!
# Three unit fractions for the small odd square parameters

The target exceeds 13/18. At least one summand exceeds 1/5, and after
choosing it, at least one other summand exceeds 1/9. Both have negative
denominators under our sign convention. We check the resulting 168
triples of integers by reduction in the kernel. The last denominator
need not be bounded, since clearing fractions gives a divisibility test.
-/

namespace LU.Arithmetic

private def smallOddCases : List ℤ := [-11, -9, -7, -5, -3, 7, 9, 11]

private theorem small_odd_check :
    ∀ n ∈ smallOddCases, 13 * n ^ 2 < (n - 1) ^ 2 * 18 ∧
      ∀ a ∈ ([-4, -3, -2] : List ℤ), ∀ b ∈ ([-8, -7, -6, -5, -4, -3, -2] : List ℤ),
        n ^ 2 * a * b % ((n - 1) ^ 2 * a * b + n ^ 2 * (a + b)) ≠ 0 := by
  decide

private def negUnit (a : ℤ) : ℚ := -1 / (a : ℚ)

private theorem negUnit_le {a k : ℤ} (hk : 0 < k) (ha : a ≤ -k ∨ 0 < a) :
    negUnit a ≤ 1 / (k : ℚ) := by
  unfold negUnit
  rcases ha with h | h
  · rw [neg_div, ← div_neg]
    exact one_div_le_one_div_of_le (by exact_mod_cast hk)
      (by exact_mod_cast (show k ≤ -a by omega))
  · have h' : (0 : ℚ) < a := by exact_mod_cast h
    have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) h'.le) (by positivity)

private theorem fraction_remainder (n a b c : ℤ) (hn : n ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : ((n : ℚ) - 1) ^ 2 / (n : ℚ) ^ 2 = negUnit a + negUnit b + negUnit c) :
    n ^ 2 * a * b % ((n - 1) ^ 2 * a * b + n ^ 2 * (a + b)) = 0 := by
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-c, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  unfold negUnit at hs
  field_simp at hs
  have h : (n : ℚ) ^ 2 * a * b =
      (((n : ℚ) - 1) ^ 2 * a * b + (n : ℚ) ^ 2 * (a + (b : ℚ))) * (-(c : ℚ)) := by
    linarith only [hs]
  exact_mod_cast h

theorem no_small_fraction (n a b c : ℤ) (hn : 1 < |n|) (hu : |n| < 13)
    (ho : n % 2 = 1) (h3 : n ≠ 3) (h5 : n ≠ 5)
    (ha : 2 ≤ |a|) (hb : 2 ≤ |b|) (hc : 2 ≤ |c|)
    (hs : ((n : ℚ) - 1) ^ 2 / (n : ℚ) ^ 2 =
      -1 / (a : ℚ) - 1 / (b : ℚ) - 1 / (c : ℚ)) : False := by
  have hlo := lt_abs.mp hn
  have hhi := abs_lt.mp hu
  replace ha := le_abs.mp ha
  replace hb := le_abs.mp hb
  replace hc := le_abs.mp hc
  have hmem : n ∈ smallOddCases := by
    simp [smallOddCases]
    omega
  obtain ⟨hl, hcheck⟩ := small_odd_check n hmem
  have hn0 : n ≠ 0 := by omega
  have hq : (13 : ℚ) / 18 < ((n : ℚ) - 1) ^ 2 / (n : ℚ) ^ 2 := by
    have hpos : 0 < (n : ℚ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hn0)
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    exact_mod_cast hl
  have hsum : ((n : ℚ) - 1) ^ 2 / (n : ℚ) ^ 2 =
      negUnit a + negUnit b + negUnit c := by
    rw [hs]
    unfold negUnit
    ring
  have step (x y z : ℤ) (hx : 2 ≤ x ∨ 2 ≤ -x) (hy : 2 ≤ y ∨ 2 ≤ -y) (hz : 2 ≤ z ∨ 2 ≤ -z)
      (he : ((n : ℚ) - 1) ^ 2 / (n : ℚ) ^ 2 = negUnit x + negUnit y + negUnit z) :
      negUnit x ≤ 1 / 5 := by
    by_contra! hlarge
    have hx' : x ∈ ([-4, -3, -2] : List ℤ) := by
      by_contra h
      simp at h
      exact hlarge.not_ge (negUnit_le (k := 5) (by decide) (by omega))
    have small (y z : ℤ) (hy : 2 ≤ y ∨ 2 ≤ -y) (hz : 2 ≤ z ∨ 2 ≤ -z)
        (he : ((n : ℚ) - 1) ^ 2 / (n : ℚ) ^ 2 = negUnit x + negUnit y + negUnit z) :
        negUnit y ≤ 1 / 9 := by
      by_contra! hlarge'
      have hy' : y ∈ ([-8, -7, -6, -5, -4, -3, -2] : List ℤ) := by
        by_contra h
        simp at h
        exact hlarge'.not_ge (negUnit_le (k := 9) (by decide) (by omega))
      exact hcheck x hx' y hy' (fraction_remainder n x y z hn0
        (by omega) (by omega) (by omega) he)
    have h₁ : negUnit x ≤ 1 / 2 := negUnit_le (k := 2) (by decide) (by omega)
    have h₂ := small y z hy hz he
    have h₃ := small z y hz hy (by linarith only [he])
    linarith only [h₁, h₂, h₃, he, hq]
  have h₁ := step a b c ha hb hc hsum
  have h₂ := step b a c hb ha hc (by linarith only [hsum])
  have h₃ := step c a b hc ha hb (by linarith only [hsum])
  linarith only [h₁, h₂, h₃, hsum, hq]

end LU.Arithmetic
