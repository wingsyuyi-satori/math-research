module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The length-three obstruction in the square family

The equation becomes a sum of two signed unit fractions after
multiplication by the middle digit. An integral denominator argument
handles every sign of the index.
-/

namespace LU.Squares

private theorem large_three_product {n p q : ℤ} (hn : 1 < |n|) (hp : p ≠ 0)
    (he : n^2*(p+q)+(n-1)^2*p*q = 0) : 2 ≤ |p| := by
  by_contra hs
  have hpu : |p| = 1 := by have := abs_pos.mpr hp; omega
  rw [lt_abs] at hn
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hpu with h | h
  · subst p
    have hd : n^2+(n-1)^2 ∣ n^2 := ⟨-q, by linear_combination he⟩
    have hl := Int.le_of_dvd (sq_pos_of_ne_zero (show n ≠ 0 by omega)) hd
    linarith only [hl, sq_pos_of_ne_zero (show n-1 ≠ 0 by omega)]
  · subst p
    have hv : (2*n-1)*(4*q-(2*n+1)) = 1 := by linear_combination 4*he
    have hl : |2*n-1| ≤ 1 :=
      Int.le_of_dvd (by decide) ⟨|4*q-(2*n+1)|, by rw [← abs_mul,hv,abs_one]⟩
    rw [abs_le] at hl
    omega

private theorem three_ordered {u v : ℤ} (hu : 2 ≤ u) (hv : u ≤ v)
    (he : 16*u*v ≤ 25*(u+v)) : u*v ≤ 21 := by
  have hu3 : u ≤ 3 := by
    by_contra h
    have h4 : 4 ≤ u := by omega
    have hh := mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr (h4.trans hv))
    linarith only [he,hh,h4,hv]
  have hv7 : v ≤ 7 := by
    by_contra h
    have h8 : 8 ≤ v := by omega
    have hh := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h8)
    linarith only [he,hh,hu,h8]
  exact mul_le_mul hu3 hv7 (by omega) (by decide)

/-- Apart from the positive indices two, three and four, a square
parameter of the form (n-1)^2/n^2 admits no three-term zero. -/
theorem excludeThree (n a b c : ℤ) (hn : 1 < |n|) (h2 : n ≠ 2)
    (h3 : n ≠ 3) (h4 : n ≠ 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : n^2*(a+c)+(n-1)^2*a*b*c = 0) : False := by
  let p := a*b
  let q := b*c
  have he : n^2*(p+q)+(n-1)^2*p*q = 0 := by
    dsimp only [p,q]
    linear_combination b*hz
  have hp := large_three_product hn (show p ≠ 0 from mul_ne_zero ha hb) he
  have hq := large_three_product hn (show q ≠ 0 from mul_ne_zero hb hc)
    (q := p) (by linear_combination he)
  have hpos : 0 < |p| * |q| := mul_pos (by omega) (by omega)
  have he' : (n-1)^2*(|p| * |q|) ≤ n^2*(|p|+|q|) := by
    have hx : (n-1)^2*(p*q) = -(n^2*(p+q)) := by linear_combination he
    have h := congrArg (fun z : ℤ => |z|) hx
    rw [abs_neg, abs_mul, abs_mul (n^2), abs_mul p, abs_sq, abs_sq] at h
    rw [h]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
  have hsum : |p|+|q| ≤ |p| * |q| := by
    have hh := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)
    linarith only [hh,hp,hq]
  have hst := le_of_mul_le_mul_right
    (he'.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg n))) hpos
  have hn5 : 5 ≤ n := by
    have hsg : 1 ≤ 2*n := by linarith only [hst]
    rw [lt_abs] at hn
    omega
  have hn25 : 25 ≤ n^2 := by nlinarith only [hn5]
  have hst' : 16*n^2 ≤ 25*(n-1)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hn5) (show 0 ≤ 9*n-5 by omega)]
  have hi : 16*|p| * |q| ≤ 25*(|p|+|q|) := by
    apply le_of_mul_le_mul_left _ (show 0 < n^2 by omega)
    linarith only [he', mul_le_mul_of_nonneg_right hst' hpos.le]
  have hprod : |p| * |q| ≤ 21 := by
    rcases le_total |p| |q| with h | h
    · exact three_ordered hp h hi
    · rw [mul_comm]
      exact three_ordered hq h (by linear_combination hi)
  have hd : n^2 ∣ p*q := by
    refine ⟨-(2*n+1)*(p+q)-(2*n-3)*(p*q), ?_⟩
    linear_combination (2*n+1)*he
  obtain ⟨k,hk⟩ := hd
  have hd' : n^2 ∣ |p| * |q| := ⟨|k|, by rw [← abs_mul, hk, abs_mul, abs_sq]⟩
  have := Int.le_of_dvd hpos hd'
  omega

end LU.Squares
