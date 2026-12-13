module

public import LUPlus.Squares.CentralBound

@[expose] public section

/-!
# Integer size estimates for equal middle exponents

After clearing denominators, the bound on the reduced entries
controls the coefficient of the square of the gap.
-/

namespace LU.Squares.Central

theorem abs_fourth (n : ℤ) : |n^4| = n^4 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, abs_sq]

private theorem fourth_bound {n : ℤ} (hn : 18000 ≤ |n|) :
    39*n^4 ≤ 40*(n-1)^4 := by
  have hs : 99*n^2 ≤ 100*(n-1)^2 := by
    linarith only [le_abs_self n, scale_square hn, hn]
  have hh := pow_le_pow_left₀ (by positivity) hs 2
  linarith only [hh, show 0 ≤ n^4 by positivity]

private theorem tail_bound {n k x y c : ℤ} (hn : 18000 ≤ |n|)
    (hk : n^4 = k*x*y) (hx : |n| < c*|x|) :
    |k| * |y|^2*n^2 ≤ c^2*n^8 := by
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_mul] at hk
    exact pow_ne_zero 4 (nonzero_base hn) hk
  have hk1 : 1 ≤ |k| := by have := abs_pos.mpr hk0; omega
  have hk2 : |k| ≤ |k|^2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hk1 (abs_nonneg k)
  have hx2 : n^2 ≤ c^2*|x|^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg n) hx.le 2
    rwa [sq_abs, mul_pow] at h
  have he : |k| * |x| * |y| = n^4 := by
    rw [← abs_mul, ← abs_mul, ← hk, abs_fourth]
  calc
    _ ≤ |k|^2 * |y|^2 * (c^2*|x|^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)) hx2
        (sq_nonneg _) (by positivity)
    _ = c^2 * (|k| * |x| * |y|)^2 := by ring
    _ = _ := by rw [he]; ring

private theorem estimate_ordered {n k x y u c : ℤ} (hn : 18000 ≤ |n|)
    (hk : n^4 = k*x*y) (hu : y-x = 2*(n-1)^2*u)
    (hxy : |x| ≤ |y|) (hx : |n| < c*|x|) :
    39*|k*u^2| ≤ 30+10*c^2*n^2 := by
  have h1 : (y-x)^2 ≤ 3*|x| * |y| + |y|^2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub y x) 2
    rw [sq_abs] at h2
    linarith only [h2, mul_le_mul_of_nonneg_left hxy (abs_nonneg x)]
  have h2 : 4*(n-1)^4 * |k*u^2| * n^2 ≤ 3*n^6+c^2*n^8 := by
    have he : |k| * |x| * |y| = n^4 := by
      rw [← abs_mul, ← abs_mul, ← hk, abs_fourth]
    calc
      _ = |k| * (y-x)^2 * n^2 := by rw [hu, abs_mul, abs_sq]; ring
      _ ≤ |k| * (3*|x| * |y| + |y|^2) * n^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (sq_nonneg _)
      _ = 3*n^6 + |k| * |y|^2*n^2 := by linear_combination 3*n^2*he
      _ ≤ _ := add_le_add_right (tail_bound hn hk hx) _
  have h3 := mul_le_mul_of_nonneg_right (fourth_bound hn)
    (show 0 ≤ |k*u^2| * n^2 by positivity)
  have hpos : 0 < n^6 := by have := nonzero_base hn; positivity
  apply le_of_mul_le_mul_right _ hpos
  linarith only [h2,h3]

theorem estimate_equal {n k x y u : ℤ} (hn : 18000 ≤ |n|)
    (hk : n^4 = k*x*y) (hu : y-x = 2*(n-1)^2*u) (hne : x ≠ y) :
    |k*u^2| ≤ 21*n^2 ∧ (0 < k → |k*u^2| ≤ 7*n^2) := by
  have hd : (n-1)^2 ∣ y-x := ⟨2*u, by linear_combination hu⟩
  have hd' : (n-1)^2 ∣ x-y := ⟨-2*u, by linear_combination -hu⟩
  have hk' : n^4 = k*y*x := by linear_combination hk
  have hu' : x-y = 2*(n-1)^2*(-u) := by linear_combination -hu
  obtain ⟨hx,hx'⟩ := reduced_bound n x y k hn hk hd hne
  obtain ⟨hy,hy'⟩ := reduced_bound n y x k hn hk' hd' (Ne.symm hne)
  have est (c : ℤ) (h1 : |n| < c*|x|) (h2 : |n| < c*|y|) :
      39*|k*u^2| ≤ 30+10*c^2*n^2 := by
    rcases le_total |x| |y| with h | h
    · exact estimate_ordered hn hk hu h h1
    · simpa only [neg_sq] using estimate_ordered hn hk' hu' h h2
  constructor
  · linarith only [est 9 hx hy, scale_square hn, hn]
  · intro h
    linarith only [est 5 (hx' h) (hy' h), scale_square hn, hn]

theorem estimate_gap {n k u t : ℤ} (hn : 18000 ≤ |n|)
    (hsize : |k*u^2| ≤ 21*n^2 ∧ (0 < k → |k*u^2| ≤ 7*n^2))
    (ht : k*u^2 = t*(2*n-1)^2-8*(2*n-1)-1) :
    -6 < t ∧ t < 2 := by
  have hl := abs_le.mp hsize.1
  have hed := scale_square hn
  have hw : 0 ≤ (2*n-1)^2 := sq_nonneg _
  constructor
  · by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h hw, ht, hl.1, hed, le_abs_self n, hn]
  · by_contra! h
    have hv := mul_le_mul_of_nonneg_right h hw
    have hp : 0 < k*u^2 := by
      linarith only [hv, ht, hed, le_abs_self n, hn]
    have hk : 0 < k := pos_of_mul_pos_left hp (sq_nonneg u)
    linarith only [hv, ht, (abs_le.mp (hsize.2 hk)).2, hed, le_abs_self n, hn]

end LU.Squares.Central
