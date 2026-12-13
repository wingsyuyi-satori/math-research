module

public import LUPlus.Squares.AsymData

@[expose] public section

/-!
# The second integer approximation

Bounding L before estimating r+13 avoids a search over small u.
-/

namespace LU.Squares.Asym.Branch

variable {h u j C H r L A : ℤ} (p : Branch h u j C H r L A)
include p

theorem productLower : 35000 ≤ |j| * |u| := by linarith only [p.window.1,p.hn]

theorem absAu : |A| * |u| ≤ |L| + 8*(|j|+1) + (|r|+6)^2 + 40 := by
  have hsq : |(r+6)^2| ≤ (|r|+6)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (absAdd le_rfl (by norm_num)) 2
  rw [← abs_mul, p.aEq]
  exact absAdd (absAdd (absAdd le_rfl
    (absMul (by norm_num) (absAdd le_rfl (by norm_num)))) hsq) (by norm_num)

private theorem estimate (a b c M : ℤ) (hm : |8*r+116| ≤ M)
    (ha : 10*(M*|u|+64) ≤ a*|u|^2)
    (hb : 320*|u| ≤ b*|h|) (hc : 40*|u|^2 ≤ c*|h|^2)
    (ht : |tail r u h| ≤ 400 * |u|^2 * |h|) :
    99*|L| ≤ 10*(a+b+c+1) := by
  have hg : |L| * |u| * |H| ≤
      (M*|u|+64)*|h|^2 + 32*|u|^3*|h| + 4*|u|^4 + 400*|u|^2*|h| := by
    rw [← abs_mul, ← abs_mul,p.gEq]
    have hc' : |64-(8*r+116)*u| ≤ M*|u|+64 := by
      rw [add_comm (M * |u|) 64]
      exact absSub (by norm_num) (absMul hm le_rfl)
    exact absAdd (absAdd (absAdd
      (absMul hc' (by norm_num [abs_pow])) (by norm_num [abs_mul,abs_pow]))
      (by norm_num [abs_mul,abs_pow])) ht
  have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg |h|)
  have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ |u|^2 * |h| by positivity)
  have h3 := mul_le_mul_of_nonneg_right hc (sq_nonneg |u|)
  have h4 := mul_le_mul_of_nonneg_right (show 4000 ≤ |h| by have := p.hn; omega)
    (show 0 ≤ |u|^2 * |h| by positivity)
  have h5 := mul_le_mul_of_nonneg_right p.hNorm.1 (show 0 ≤ |L| * |u| by positivity)
  have hp : 0 < |u|^2 * |h|^2 :=
    mul_pos (sq_pos_of_ne_zero (by have := p.hu; omega))
      (sq_pos_of_ne_zero (by have := p.hn; omega))
  apply le_of_mul_le_mul_right _ hp
  linarith only [hg,h1,h2,h3,h4,h5]

theorem tailCoarse : |tail r u h| ≤ 400 * |u|^2 * |h| := by
  have hu := p.hu
  have hr := p.rBound
  have hs := p.uScale
  have ht := p.tailBound 112 17 33 (by omega)
    (by linarith only [hr,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 11) hu 2])
    (by omega)
  linarith only [ht, show 0 ≤ |u|^2 * |h| by positivity]

theorem lBound : |L| ≤ 150 := by
  have hr := p.rBound
  have hu := p.hu
  have hs := p.uScale
  have hm : |8*r+116| ≤ 604 :=
    (absAdd (by norm_num [abs_mul] : |8*r| ≤ 8*|r|) (by norm_num : |(116:ℤ)| ≤ 116)).trans
      (by omega)
  have h1 : 10*(604*|u|+64) ≤ 560*|u|^2 := by
    linarith only [hu,mul_le_mul_of_nonneg_right hu (abs_nonneg u)]
  have h3 : 40 * |u|^2 ≤ 170 * |h|^2 := by
    linarith only [pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ 100*|u|) hs 2,sq_nonneg |h|]
  have := p.estimate 560 650 170 604 hm h1 (by omega) h3 p.tailCoarse
  omega

private theorem align :
    |r+13| * |j| * |u| ≤ (|j|+12)*|u| + 8*|j| + 4687 := by
  have he : |r+13| * |j| ≤ |A| + (|j|+2) + 10 := by
    rw [← abs_mul, show (r+13)*j = A-C-10 by rw [p.hA]; ring]
    exact absSub (absSub le_rfl p.hC) (by norm_num)
  have he' := mul_le_mul_of_nonneg_right he (abs_nonneg u)
  have hr : (|r|+6)^2 ≤ 67^2 := pow_le_pow_left₀ (by positivity)
    (by have := p.rBound; omega) 2
  linarith only [p.absAu,p.lBound,he',hr]

theorem smallJ (hs : |j| < 20) : 1800 ≤ |u| ∧ |r| ≤ 27 ∧ A = 0 := by
  have hu : 1800 ≤ |u| := by
    linarith only [p.productLower,
      mul_le_mul_of_nonneg_right (show |j| ≤ 19 by omega) (abs_nonneg u)]
  have hr : |r+13| ≤ 14 := by
    by_contra hbad
    have hprod := mul_le_mul_of_nonneg_right (show 15 ≤ |r+13| by omega)
      (show 0 ≤ |j| * |u| by positivity)
    linarith only [p.align,hprod,p.productLower,hs,
      mul_le_mul_of_nonneg_right p.hj (abs_nonneg u)]
  have hr' : |r| ≤ 27 := by
    have := abs_le.mp hr
    apply abs_le.mpr
    constructor <;> omega
  refine ⟨hu,hr',?_⟩
  by_contra hbad
  have hsq : (|r|+6)^2 ≤ 33^2 := pow_le_pow_left₀ (by positivity) (by omega) 2
  linarith only [p.absAu,p.lBound,hs,hsq,hu,
    mul_le_mul_of_nonneg_right (oneAbs hbad) (abs_nonneg u)]

theorem largeJ (hs : 20 ≤ |j|) : |r+13| ≤ 1 ∧ L = 0 := by
  have hu := p.hu
  have hs' : 320*|u| ≤ 33*|h| := by
    linarith only [p.window.2,mul_le_mul_of_nonneg_right hs (abs_nonneg u),abs_nonneg h]
  have hs'' : 40 * |u|^2 ≤ 1 * |h|^2 := by
    linarith only [pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ 320*|u|) hs' 2,sq_nonneg |h|]
  have hr : |r+13| ≤ 1 := by
    by_contra hbad
    have hprod := mul_le_mul_of_nonneg_right (show 2 ≤ |r+13| by omega)
      (show 0 ≤ |j| * |u| by positivity)
    rcases le_total 100 |j| with h100 | h100
    · linarith only [p.align,hprod,p.productLower,
        mul_le_mul_of_nonneg_right h100 (abs_nonneg u),
        mul_le_mul_of_nonneg_right hu (abs_nonneg j)]
    · linarith only [p.align,hprod,p.productLower,h100,
        mul_le_mul_of_nonneg_right hs (abs_nonneg u)]
  have hm : |8*r+116| ≤ 20 := by
    have := abs_le.mp hr
    apply abs_le.mpr
    constructor <;> omega
  have hsmall : |L| < 4 := by
    rcases le_total 100 |j| with h100 | h100
    · have h2 : 320 * |u| ≤ 7 * |h| := by
        linarith only [p.window.2,mul_le_mul_of_nonneg_right h100 (abs_nonneg u),abs_nonneg h]
      have h1 : 10*(20*|u|+64) ≤ 25*|u|^2 := by
        linarith only [hu,mul_le_mul_of_nonneg_right hu (abs_nonneg u)]
      have := p.estimate 25 7 1 20 hm h1 h2 hs'' p.tailCoarse
      omega
    · have hu' : 350 ≤ |u| := by
        linarith only [p.productLower,mul_le_mul_of_nonneg_right h100 (abs_nonneg u)]
      have h1 : 10*(20*|u|+64) ≤ 1*|u|^2 := by
        linarith only [hu',mul_le_mul_of_nonneg_right hu' (abs_nonneg u)]
      have := p.estimate 1 33 1 20 hm h1 hs' hs'' p.tailCoarse
      omega
  have := abs_le.mp (show |L| ≤ 3 by omega)
  have := p.div4
  exact ⟨hr,by omega⟩

theorem largeJScale (hs : 20 ≤ |j|) : 9 * |u| ≤ |h| := by
  linarith only [p.window.2,mul_le_mul_of_nonneg_right hs (abs_nonneg u),abs_nonneg h]

end LU.Squares.Asym.Branch
