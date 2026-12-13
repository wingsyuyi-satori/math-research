module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Lower bounds for reduced entries of a short diagonal

All estimates are over the integers. In particular, the two scale
factors 9 and 5 below are used without rounding a rational quotient.
-/

namespace LU.Squares.Central

theorem abs_le_dvd {a b : ℤ} (h : a ∣ b) (hb : b ≠ 0) : |a| ≤ |b| := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero h hb

theorem transfer_power {a b d : ℤ} {m : ℕ} (h : d ∣ a^m) (hd : d ∣ b-a) :
    d ∣ b^m := by
  have he : a ≡ b [ZMOD d] := Int.modEq_iff_dvd.mpr hd
  simpa using dvd_add (he.pow m).dvd h

theorem scale_square {n : ℤ} (hn : 18000 ≤ |n|) : 18000 * |n| ≤ n^2 := by
  have h := mul_le_mul_of_nonneg_right hn (abs_nonneg n)
  rwa [← pow_two, sq_abs] at h

theorem nonzero_base {n : ℤ} (hn : 18000 ≤ |n|) : n ≠ 0 := by
  exact abs_pos.mp (by omega)

private theorem factor_lower {n b z : ℤ} (hn : 18000 ≤ |n|)
    (hb : |b| ≤ 5*|n|) (hz : z ≠ 0) :
    99*|z| * n^2 ≤ 100*|b + z*(n-1)^2| := by
  have ht : 99*n^2 + 500*|n| ≤ 100*(n-1)^2 := by
    linarith only [hn, scale_square hn, le_abs_self n]
  have hp : 1 ≤ |z| := by have := abs_pos.mpr hz; omega
  have hb' : |z| * (n-1)^2 ≤ |b+z*(n-1)^2|+|b| := by
    have h := abs_sub (b+z*(n-1)^2) b
    rwa [add_sub_cancel_left, abs_mul, abs_sq] at h
  linarith only [hb, hb', mul_le_mul_of_nonneg_left ht (abs_nonneg z),
    mul_le_mul_of_nonneg_right hp (abs_nonneg n)]

private theorem small_coefficients {n x j l : ℤ} (hn : 18000 ≤ |n|)
    (hx : 5*|x| ≤ |n|) (hj : j ≠ 0) (hl : l ≠ 0)
    (he : (x + j*(n-1)^2)*(4*n-3+l*(n-1)^2) = x*n^4) :
    20*|j| ≤ 21*|x| ∧ 20*|l| ≤ 21*|x| := by
  have hx1 : |x| ≤ 5*|n| := by omega
  have ht : |4*n-3| ≤ 5*|n| := by
    rw [abs_le]
    have := le_abs_self n
    have := neg_le_abs n
    omega
  have hm := mul_le_mul (factor_lower hn hx1 hj) (factor_lower hn ht hl)
    (by positivity) (by positivity)
  have he' := congrArg (fun t : ℤ => |t|) he
  rw [abs_mul, abs_mul x, abs_pow] at he'
  have hp : |n|^4 = n^4 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]
  rw [hp] at he'
  have hm' : 9801 * (|j| * |l|) * n^4 ≤ 10000*|x| * n^4 := by
    linarith only [hm, he']
  have hprod := le_of_mul_le_mul_right hm' (by
    have := nonzero_base hn
    positivity)
  have hj1 : 1 ≤ |j| := by have := abs_pos.mpr hj; omega
  have hl1 : 1 ≤ |l| := by have := abs_pos.mpr hl; omega
  have hu := mul_le_mul_of_nonneg_right hj1 (abs_nonneg l)
  have hv := mul_le_mul_of_nonneg_left hl1 (abs_nonneg j)
  constructor <;> linarith only [hprod, hu, hv, abs_nonneg x]

private theorem diff_small {n x j k : ℤ} (hn : 18000 ≤ |n|)
    (h : 9*|x| ≤ |n| ∨ (0 < k ∧ 5*|x| ≤ |n|))
    (hj' : 20*|j| ≤ 21*|x|)
    (he : n^4 = k*x*(x+j*(n-1)^2)) :
    13*|j-x| ≤ 3*|n| := by
  rcases h with h | ⟨hk, h⟩
  · have := abs_sub j x
    omega
  have hs : |x| < (n-1)^2 := by
    linarith only [h, hn, scale_square hn, le_abs_self n]
  have hp : 0 < x*(x+j*(n-1)^2) := by
    apply pos_of_mul_pos_right _ hk.le
    rw [← mul_assoc, ← he]
    have := nonzero_base hn
    positivity
  have hab : |j-x| ≤ max |j| |x| := by
    rcases mul_pos_iff.mp hp with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · have hjp : 0 ≤ j := by
        by_contra hjn
        have hz : j ≤ -1 := by omega
        linarith only [hy, hs, le_abs_self x,
          mul_le_mul_of_nonneg_right hz (sq_nonneg (n-1))]
      rw [abs_of_nonneg hjp, abs_of_pos hx, abs_le]
      omega
    · have hjn : j ≤ 0 := by
        by_contra hjp
        have hz : 1 ≤ j := by omega
        linarith only [hy, hs, neg_le_abs x,
          mul_le_mul_of_nonneg_right hz (sq_nonneg (n-1))]
      rw [abs_of_nonpos hjn, abs_of_neg hx, abs_le]
      omega
  omega

private theorem error_lt_square {n x j l : ℤ} (hn : 18000 ≤ |n|)
    (hx : 5*|x| ≤ |n|) (hj : 20*|j| ≤ 21*|x|)
    (hl : 20*|l| ≤ 21*|x|) (hd : 13*|j-x| ≤ 3*|n|) :
    |4*(j-x)*(n-1) + x*l + j - 6*x| < (n-1)^2 := by
  have he : |4*(j-x)*(n-1) + x*l + j - 6*x| ≤
      4*|j-x| * |n-1| + |x| * |l| + |j| + 6*|x| := by
    have h1 := abs_sub (4*(j-x)*(n-1) + x*l + j) (6*x)
    have h2 := abs_add_le (4*(j-x)*(n-1) + x*l) j
    have h3 := abs_add_le (4*(j-x)*(n-1)) (x*l)
    rw [abs_mul 6] at h1
    rw [abs_mul, abs_mul 4, abs_mul x] at h3
    norm_num at h1 h3
    linarith only [h1,h2,h3]
  have hr : |n-1| ≤ |n|+1 := by simpa using abs_sub n 1
  have h1 := mul_le_mul hd hr (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hx (show 4*|l| ≤ |n| by omega) (by positivity) (abs_nonneg n)
  have h3 : |j| + 6*|x| ≤ 2*|n| := by omega
  linarith only [he, h1, h2, h3, sq_abs n, le_abs_self n, scale_square hn, hn]

private theorem impossible_product {n j l : ℤ} (hn : 18000 ≤ |n|)
    (hj : j ≠ 0)
    (he : 4*(j-j*l)*(n-1) + j*l*l + j - 6*(j*l) = 0) : False := by
  have hp : (l-1)*(l-5-4*(n-1)) = 4 := by
    apply mul_left_cancel₀ hj
    linear_combination he
  have h1 : |l-1| ≤ 4 := by
    simpa using abs_le_dvd (show l-1 ∣ 4 from ⟨_, hp.symm⟩) (by decide)
  have h2 : |l-5-4*(n-1)| ≤ 4 := by
    have hd : l-5-4*(n-1) ∣ 4 := ⟨l-1, by rw [mul_comm, hp]⟩
    simpa using abs_le_dvd hd (by decide)
  rw [abs_le] at h1 h2
  rw [le_abs] at hn
  omega

/-- If the two reduced entries differ, neither is too small. -/
theorem reduced_bound (n x y k : ℤ) (hn : 18000 ≤ |n|)
    (he : n^4 = k*x*y) (hd : (n-1)^2 ∣ y-x) (hne : x ≠ y) :
    |n| < 9*|x| ∧ (0 < k → |n| < 5*|x|) := by
  by_contra h
  have hh : 9*|x| ≤ |n| ∨ (0 < k ∧ 5*|x| ≤ |n|) := by omega
  have hx : 5*|x| ≤ |n| := by omega
  obtain ⟨j,hj⟩ := hd
  have hj' : y = x+j*(n-1)^2 := by linear_combination hj
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, zero_mul, add_zero] at hj'
    exact hne hj'.symm
  let l := n^2+2*n+3-k*x*j
  have hl : k*x^2 = 4*n-3+l*(n-1)^2 := by
    dsimp only [l]
    linear_combination -he - k*x*hj
  have hl0 : l ≠ 0 := by
    intro hz
    rw [hz, zero_mul, add_zero] at hl
    have hv : 4*n-3 ∣ n^8 := by
      refine ⟨k*y^2, ?_⟩
      rw [← hl, show (8:ℕ) = 4*2 by decide, pow_mul, he]
      ring
    have hv' : 4*n-3 ∣ (4*n)^8 := by
      rw [mul_pow]
      exact dvd_mul_of_dvd_right hv _
    have ha : 4*n-3 ∣ (3:ℤ)^8 :=
      transfer_power hv' ⟨-1, by ring⟩
    have hb := abs_le_dvd ha (by decide)
    norm_num at hb
    rw [abs_le] at hb
    rw [le_abs] at hn
    omega
  have hprod : (x+j*(n-1)^2)*(4*n-3+l*(n-1)^2) = x*n^4 := by
    rw [← hj', ← hl, he]
    ring
  obtain ⟨hjb,hlb⟩ := small_coefficients hn hx hj0 hl0 hprod
  have hdiff := diff_small hn hh hjb (by rw [← hj']; exact he)
  have herr := error_lt_square hn hx hjb hlb hdiff
  have hn1 : n-1 ≠ 0 := by rw [le_abs] at hn; omega
  have hex : (j*l-x)*(n-1)^2 + (4*(j-x)*(n-1) + x*l + j - 6*x) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn1)
    linear_combination hprod
  have hzero : j*l-x = 0 := by
    by_contra hz
    have h1 : (n-1)^2 ∣ 4*(j-x)*(n-1) + x*l + j - 6*x :=
      ⟨-(j*l-x), by linear_combination hex⟩
    have h2 : 4*(j-x)*(n-1) + x*l + j - 6*x ≠ 0 := by
      intro h2
      rw [h2, add_zero] at hex
      exact mul_ne_zero hz (pow_ne_zero 2 hn1) hex
    have hh' := abs_le_dvd h1 h2
    rw [abs_sq] at hh'
    exact (not_lt_of_ge hh') herr
  rw [hzero, zero_mul, zero_add, ← sub_eq_zero.mp hzero] at hex
  exact impossible_product hn hj0 hex

end LU.Squares.Central
