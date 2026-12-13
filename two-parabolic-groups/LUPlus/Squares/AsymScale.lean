module

public import LUPlus.Squares.AsymApprox

@[expose] public section

/-!
# The scale of h when the second remainder vanishes
-/

namespace LU.Squares.Asym.Branch

variable {h u j C H r L A : ℤ} (p : Branch h u j C H r L A)
include p

theorem casesR (hs : 20 ≤ |j|) : r = -14 ∨ r = -13 ∨ r = -12 := by
  have := abs_le.mp (p.largeJ hs).1
  omega

private theorem close (hs : 20 ≤ |j|) (a b : ℤ)
    (ht : |tail r u h| ≤ a * |u|^2 * |h|)
    (hk : 2*a ≤ (2*b-1)*|u|) :
    |((8*r+116)*u-64)*h-32*u^3| ≤ b*|u|^3 := by
  have hg := p.gEq
  rw [(p.largeJ hs).2] at hg
  have he : (((8*r+116)*u-64)*h-32*u^3)*h = 4*u^4+tail r u h := by
    linear_combination hg
  have hb : |(((8*r+116)*u-64)*h-32*u^3)*h| ≤ 4*|u|^4+a*|u|^2*|h| := by
    rw [he]
    exact absAdd (by norm_num [abs_mul,abs_pow]) ht
  rw [abs_mul] at hb
  have h1 := mul_le_mul_of_nonneg_right hk (show 0 ≤ |u|^2 * |h| by positivity)
  have h2 := mul_le_mul_of_nonneg_right (p.largeJScale hs)
    (show 0 ≤ |u|^3 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < |h| by have := p.hn; omega)
  linarith only [hb,h1,h2,show 0 ≤ |u|^4 by positivity]

private theorem smallPositive (hs : 20 ≤ |j|) (hu : |u| ≤ 32)
    (hr : r = -14) : u < 0 := by
  by_contra hbad
  have hpos : 0 ≤ u := by omega
  have he : (u+8)*j = (C+10)*u-112 := by
    have h := p.aEq
    rw [p.hA,hr,(p.largeJ hs).2] at h
    linear_combination -h
  have hb : (|u|+8)*|j| ≤ (|j|+2+10)*|u|+112 := by
    rw [abs_of_nonneg hpos,← abs_of_nonneg (show 0 ≤ u+8 by omega),← abs_mul,he,
      ← abs_of_nonneg hpos]
    exact absSub (absMul (absAdd p.hC (by norm_num)) (by simp)) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hu (abs_nonneg j)
  linarith only [hb,h1,p.productLower,hu]

theorem scaleU (hs : 20 ≤ |j|) : 33 ≤ |u| := by
  by_contra hbad
  have hu := p.hu
  have hunt : |u| ≤ 32 := by omega
  have hr := abs_le.mp (p.largeJ hs).1
  have hr' : |r| ≤ 14 := abs_le.mpr (by constructor <;> omega)
  have ht := p.tailBound 43 5 2 (by omega)
    (by linarith only [hr',pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 11) hu 2])
    (by have := p.largeJScale hs; omega)
  have he := p.close hs 275 26 ht (by omega)
  have hl : 4*|u| ≤ |(8*r+116)*u-64| := by
    by_cases hr14 : r = -14
    · have hneg := p.smallPositive hs hunt hr14
      rw [hr14,abs_of_neg hneg]
      linarith only [neg_le_abs ((8*(-14:ℤ)+116)*u-64)]
    · have h1 : 12 ≤ |8*r+116| := le_trans (by omega) (le_abs_self _)
      have h2 := abs_sub_abs_le_abs_sub ((8*r+116)*u) 64
      rw [abs_mul,show |(64:ℤ)| = 64 by decide] at h2
      linarith only [h2,hu,mul_le_mul_of_nonneg_right h1 (abs_nonneg u)]
  have hupp := abs_sub_abs_le_abs_sub (((8*r+116)*u-64)*h) (32*u^3)
  rw [abs_mul,abs_mul (32:ℤ),abs_pow,show |(32:ℤ)| = 32 by decide] at hupp
  have hn' : 4*|h| ≤ 58*|u|^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < |u| by omega)
    linarith only [hupp,he,mul_le_mul_of_nonneg_right hl (abs_nonneg h)]
  linarith only [hn',p.hn,pow_le_pow_left₀ (abs_nonneg _) hunt 2]

private theorem products (hs : 20 ≤ |j|) :
    24*|u|^4 ≤ ((8*r+116)*|u|^2-64*u)*h ∧
    ((8*r+116)*|u|^2-64*u)*h ≤ 40*|u|^4 := by
  have hu := p.scaleU hs
  have hr := abs_le.mp (p.largeJ hs).1
  have hr' : |r| ≤ 14 := abs_le.mpr (by constructor <;> omega)
  have ht := p.tailBound 15 1 2 (by omega)
    (by linarith only [hr',pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 33) hu 2])
    (by have := p.largeJScale hs; omega)
  have he := p.close hs 243 8 ht (by omega)
  have hpow : |u|^4 = u^4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
  have hb : |((8*r+116)*|u|^2-64*u)*h-32*|u|^4| ≤ 8*|u|^4 := by
    have heq : ((8*r+116)*|u|^2-64*u)*h-32*|u|^4 =
        (((8*r+116)*u-64)*h-32*u^3)*u := by rw [sq_abs,hpow]; ring
    rw [heq]
    apply (absMul he (le_refl |u|)).trans
    exact le_of_eq (by ring)
  have hab := abs_le.mp hb
  constructor <;> linarith only [hab.1,hab.2]

private theorem scaleH (hs : 20 ≤ |j|) :
    24*|u|^2 ≤ 22*h ∧ (r = -13 → h ≤ 4*|u|^2) := by
  have hu := p.scaleU hs
  have hp : 0 < |u| := by omega
  have hr := abs_le.mp (p.largeJ hs).1
  have hb := p.products hs
  have h1 := mul_le_mul_of_nonneg_right hu hp.le
  have hlow : 2*|u|^2 ≤ (8*r+116)*|u|^2-64*u := by
    have h2 := mul_le_mul_of_nonneg_right
      (show 4 ≤ 8*r+116 by omega) (sq_nonneg |u|)
    linarith only [h1,h2,hp,le_abs_self u]
  have hhigh : (8*r+116)*|u|^2-64*u ≤ 22*|u|^2 := by
    have h2 := mul_le_mul_of_nonneg_right
      (show 8*r+116 ≤ 20 by omega) (sq_nonneg |u|)
    linarith only [h1,h2,hp,neg_le_abs u]
  have hn' : 0 ≤ h := by
    by_contra hbad
    have hnneg : h ≤ 0 := by omega
    have hprod := mul_nonpos_of_nonneg_of_nonpos
      (le_trans (by positivity) hlow) hnneg
    linarith only [hprod,hb.1,pow_pos hp 4]
  constructor
  · apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    linarith only [hb.1,mul_le_mul_of_nonneg_right hhigh hn']
  · intro hr13
    have hlow' : 10*|u|^2 ≤ (8*r+116)*|u|^2-64*u := by
      rw [hr13]
      linarith only [h1,hp,le_abs_self u]
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    linarith only [hb.2,mul_le_mul_of_nonneg_right hlow' hn']

theorem hEq (hs : 20 ≤ |j|) :
    16*h = A*u^2-((r+6)^2+48)*u-8*r := by
  have he := p.aEq
  rw [(p.largeJ hs).2] at he
  linear_combination -u*he+8*p.hr

theorem scaleA (hs : 20 ≤ |j|) : 14 ≤ A ∧ (r = -13 → 60 ≤ |u| ∧ A ≤ 66) := by
  have hu := p.scaleU hs
  have hp : 0 < |u| := by omega
  have hr := abs_le.mp (p.largeJ hs).1
  have hr' : |r| ≤ 14 := abs_le.mpr (by constructor <;> omega)
  have h1 : |(r+6)^2+48| ≤ 112 := by
    have hx : |r+6| ≤ 8 := abs_le.mpr (by constructor <;> omega)
    have hx' : |(r+6)^2| ≤ 8^2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    exact (absAdd hx' (by norm_num : |(48:ℤ)| ≤ 48)).trans (by decide)
  have h2 : |8*r| ≤ 112 := by rw [abs_mul]; norm_num; omega
  have he : |A*|u|^2-16*h| ≤ 112*|u|+112 := by
    rw [show A*|u|^2-16*h = ((r+6)^2+48)*u+8*r by
      rw [sq_abs]; linear_combination -p.hEq hs]
    exact absAdd (absMul h1 le_rfl) h2
  have hbound := abs_le.mp he
  have hscale := p.scaleH hs
  constructor
  · have hl : 13 < A := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg |u|)
      linarith only [hscale.1,hbound.1,hu,mul_le_mul_of_nonneg_right hu hp.le]
    omega
  · intro hr13
    have hu' : 60 ≤ |u| := by
      by_contra hbad
      have hmax := pow_le_pow_left₀ (abs_nonneg _) (show |u| ≤ 59 by omega) 2
      have hn := p.hn
      have hn' : 0 ≤ h := by linarith only [hscale.1,sq_nonneg |u|]
      rw [abs_of_nonneg hn'] at hn
      linarith only [hn,hmax,hscale.2 hr13]
    refine ⟨hu',?_⟩
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    linarith only [hscale.2 hr13,hbound.2,hu',mul_le_mul_of_nonneg_right hu' hp.le]

end LU.Squares.Asym.Branch
