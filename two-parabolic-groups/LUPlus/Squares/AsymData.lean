module

public import LUPlus.Squares.AsymBase

@[expose] public section

/-!
# Estimates for the smaller factor

The smaller factor H is close to u h². In the first approximation we
bound the integer remainder r of the equality j u = 2 h + r. Expansion
to one higher order gives a second integer L divisible by four.
-/

namespace LU.Squares.Asym

def tail (r u h : ℤ) : ℤ :=
  (-224*u^2+(248-16*r)*u+32*r+48)*h-16*u^3-72*u^2+(252-8*r)*u+24*r

structure Branch (h u j C H r L A : ℤ) : Prop where
  hn : 18000 ≤ |h|
  hu : 11 ≤ |u|
  hj : 1 ≤ |j|
  hC : |C| ≤ |j| + 2
  hH : H = u*(h+1)^2-4*h-3
  hMax : |H| ≤ |h|^4
  eqn : ((j+1)*(2*h+1)+C)*H =
    (2*h+u-3)*(2*h^3-5*h^2-1+4*(2*h+u-3))+h^2
  hr : r = j*u-2*h
  hL : L = u*(j*(2*h+1)+C+10)-4*h^2+24*h-8*(j+1)-76
  hA : A = (r+13)*j+C+10
  div4 : 4 ∣ L
  plus : j+C+2 ≠ 0 → |j+1| ≤ 4 * |j+C+2|
  minus : j-C+2 ≠ 0 → |j+1| ≤ 4 * |j-C+2|

namespace Branch

variable {h u j C H r L A : ℤ} (p : Branch h u j C H r L A)
include p

theorem gEq :
    L*u*H = (64-(8*r+116)*u)*h^2 + 32*u^3*h + 4*u^4 + tail r u h := by
  rw [p.hL, p.hr, tail]
  linear_combination u^2*p.eqn +
    (u^2*(9-2*h)-u*(4*h^2-24*h+8*(j+1)+76))*p.hH

theorem aEq : A*u = L + 8*(j+1)+(r+6)^2+40 := by
  rw [p.hA, p.hL, p.hr]
  ring

theorem hNorm : 99 * |u| * |h|^2 ≤ 100 * |H| ∧ |H| ≤ 2 * |u| * |h|^2 :=
  absH p.hn (by have := p.hu; omega) p.hH

theorem diff : |H-u*h^2| ≤ 3 * |u| * |h| := by
  apply (absDiff p.hH).trans
  have hn := p.hn
  have hu := p.hu
  linarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hu),hn,hu]

private theorem uBound : |u| ≤ 2 * |h|^2 := by
  have hp : 0 < |h|^2 := sq_pos_of_ne_zero (by have := p.hn; omega)
  apply le_of_mul_le_mul_right _ hp
  linarith only [p.hNorm.1,p.hMax,sq_nonneg (|h|^2)]

private theorem jBound : |2*h+u-3| ≤ |u| + 3 * |h| := by
  have ht : |2*h+u-3| ≤ 2 * |h| + |u| + 3 :=
    absSub (absAdd (by norm_num [abs_mul]) le_rfl) (by norm_num)
  linarith only [ht,p.hn]

private theorem etaBound :
    |-(5*h^2)-1+4*(2*h+u-3)| ≤ 14 * |h|^2 := by
  have ht : |-(5*h^2)-1+4*(2*h+u-3)| ≤ 5 * |h|^2 + 1 + 4*(|u|+3*|h|) :=
    absAdd (absSub (by norm_num [abs_mul,abs_pow]) (by norm_num))
      (absMul (by norm_num) p.jBound)
  linarith only [ht,p.uBound,p.hn,mul_le_mul_of_nonneg_right p.hn (abs_nonneg h)]

private theorem rStep : 2 * |h| * |r| ≤ 36 * |j| * |u| + 49 * |h| := by
  have hj := p.hj
  have hj' : |j+1| ≤ 2 * |j| :=
    (absAdd le_rfl (by norm_num : |(1:ℤ)| ≤ 1)).trans (by omega)
  have hc : |j+1+C| ≤ 5 * |j| :=
    (absAdd hj' p.hC).trans (by omega)
  have he : 2*h^3*r =
      (2*h+u-3)*(-(5*h^2)-1+4*(2*h+u-3))+h^2-6*h^3
        -(j+1+C)*H-2*h*(j+1)*(H-u*h^2) := by
    rw [p.hr]
    linear_combination p.eqn
  have hbound : |2*h^3*r| ≤
      (|u|+3*|h|)*(14*|h|^2) + |h|^2 + 6*|h|^3 +
      (5*|j|)*(2*|u| * |h|^2) + (2*|h| * (2*|j|))*(3*|u| * |h|) := by
    rw [he]
    exact absSub (absSub (absSub
      (absAdd (absMul p.jBound p.etaBound) (by norm_num [abs_pow]))
      (by norm_num [abs_mul,abs_pow]))
      (absMul hc p.hNorm.2))
      (absMul (absMul (by norm_num [abs_mul]) hj') p.diff)
  rw [abs_mul, abs_mul, abs_pow, show |(2:ℤ)| = 2 by decide] at hbound
  have hp : 0 < |h|^2 := sq_pos_of_ne_zero (by have := p.hn; omega)
  apply le_of_mul_le_mul_right _ hp
  have h1 := mul_le_mul_of_nonneg_right hj
    (show 0 ≤ |u| * |h|^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ |h| by have := p.hn; omega) hp.le
  linarith only [hbound,h1,h2]

theorem rBound : |r| ≤ 61 := by
  have ht : |j| * |u| ≤ |r| + 2 * |h| := by
    rw [← abs_mul, show j*u = r+2*h by rw [p.hr]; ring]
    exact absAdd le_rfl (by norm_num [abs_mul])
  by_contra hbad
  have hr : 62 ≤ |r| := by omega
  have hn := p.hn
  linarith only [ht,p.rStep,hr,hn,mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hr)]

theorem window : 199 * |h| ≤ 100 * |j| * |u| ∧ 100 * |j| * |u| ≤ 201 * |h| := by
  have ht := abs_le.mp (abs_abs_sub_abs_le (j*u) (2*h))
  rw [← p.hr, abs_mul, abs_mul, show |(2:ℤ)| = 2 by decide] at ht
  constructor <;> linarith only [ht.1, ht.2, p.hn, p.rBound]

theorem uScale : 100 * |u| ≤ 201 * |h| := by
  linarith only [p.window.2,mul_le_mul_of_nonneg_right p.hj (abs_nonneg u)]

/-- Bound the lower order terms of the expansion. The parameters can be
tightened as more information about r and u becomes available. -/
theorem tailBound (a b c : ℤ) (ha : 248+16*|r| ≤ a*|u|)
    (hb : 32*|r|+48 ≤ b*|u|^2) (hc : 16*|u| ≤ c*|h|) :
    |tail r u h| ≤ (225+a+b+c) * |u|^2 * |h| := by
  have h1 : |(248-16*r)*u| ≤ (a*|u|)*|u| :=
    absMul ((absSub (by norm_num) (by norm_num [abs_mul])).trans ha) le_rfl
  have h2 : |32*r+48| ≤ b*|u|^2 :=
    (absAdd (by norm_num [abs_mul]) (by norm_num)).trans hb
  have h3 : |252-8*r| ≤ 740 :=
    (absSub (by norm_num : |(252:ℤ)| ≤ 252)
      (by norm_num [abs_mul] : |8*r| ≤ 8*|r|)).trans (by have := p.rBound; omega)
  have he : |tail r u h| ≤
      ((224*|u|^2+(a*|u|)*|u|)+b*|u|^2)*|h|+
      16*|u|^3+72*|u|^2+740*|u|+24*|r| := by
    unfold tail
    rw [add_assoc (-224*u^2+(248-16*r)*u) (32*r) 48]
    exact absAdd (absAdd (absSub (absSub
      (absMul (absAdd (absAdd (by norm_num [abs_mul,abs_pow]) h1) h2) le_rfl)
      (by norm_num [abs_mul,abs_pow])) (by norm_num [abs_mul,abs_pow]))
      (absMul h3 le_rfl)) (by norm_num [abs_mul])
  have h4 := mul_le_mul_of_nonneg_right hc (sq_nonneg |u|)
  have h5 := mul_le_mul_of_nonneg_right p.hn (sq_nonneg |u|)
  have h6 := mul_le_mul_of_nonneg_right p.hu (abs_nonneg u)
  linarith only [he,h4,h5,h6,p.rBound,p.hu]

end Branch
end LU.Squares.Asym
