module

public import LUPlus.Squares.AsymApprox
public import LUPlus.Squares.AsymFinite

@[expose] public section

/-!
# The case of a small nonzero coefficient j
-/

namespace LU.Squares.Asym.Branch

variable {h u j C H r L A : ℤ} (p : Branch h u j C H r L A)
include p

private theorem smallError (hs : |j| < 20) :
    2 * |(64-(8*r+116)*u)*h^2+tail r u h-L*u*(H-u*h^2)| ≤ |u|^2 * |h|^2 := by
  obtain ⟨hu,hr,_⟩ := p.smallJ hs
  have h1 : |8*r+116| ≤ 332 :=
    (absAdd (by norm_num [abs_mul] : |8*r| ≤ 8 * |r|)
      (by norm_num : |(116:ℤ)| ≤ 116)).trans (by omega)
  have h2 : |64-(8*r+116)*u| ≤ 333 * |u| :=
    (absSub (by norm_num : |(64:ℤ)| ≤ 64) (absMul h1 le_rfl)).trans (by omega)
  have hb : |(64-(8*r+116)*u)*h^2+tail r u h-L*u*(H-u*h^2)| ≤
      (333*|u|)*|h|^2+400*|u|^2*|h|+(150*|u|)*(3*|u| * |h|) :=
    absSub (absAdd (absMul h2 (by norm_num [abs_pow])) p.tailCoarse)
      (absMul (absMul p.lBound le_rfl) p.diff)
  have hu' := mul_le_mul_of_nonneg_right hu (show 0 ≤ |u| * |h|^2 by positivity)
  have hn' := mul_le_mul_of_nonneg_right p.hn (show 0 ≤ |u|^2 * |h| by positivity)
  linarith only [hb,hu',hn',show 0 ≤ |u|^2 * |h|^2 by positivity]

private theorem smallCorrection (hs : |j| < 20) :
    2 * |u^2*r*(32*h*j+4*j*u+8*h)| < |j|^2 * |u|^2 * |h|^2 := by
  obtain ⟨hu,hr,_⟩ := p.smallJ hs
  have hh : |32*h*j+4*j*u+8*h| ≤ 52 * |j| * |h| := by
    have hh' : |32*h*j+4*j*u+8*h| ≤
        32*|h| * |j| + 4*|j| * |u| + 8*|h| :=
      absAdd (absAdd (by norm_num [abs_mul]) (by norm_num [abs_mul]))
        (by norm_num [abs_mul])
    linarith only [hh',mul_le_mul_of_nonneg_right p.hj (abs_nonneg h),
      mul_le_mul_of_nonneg_right p.uScale (abs_nonneg j),
      show 0 ≤ |j| * |h| by positivity]
  have hb : |u^2*r*(32*h*j+4*j*u+8*h)| ≤
      (|u|^2*27)*(52*|j| * |h|) :=
    absMul (absMul (by norm_num [abs_pow]) hr) hh
  have hp : 0 < |j| * |u|^2 * |h| := by
    have : 0 < |j| := by have := p.hj; omega
    have : 0 < |h| := by have := p.hn; omega
    have : 0 < |u| := by omega
    positivity
  have hh' : 18000 ≤ |j| * |h| := by
    linarith only [p.hn,mul_le_mul_of_nonneg_right p.hj (abs_nonneg h)]
  linarith only [hb,hp,mul_le_mul_of_nonneg_right hh' hp.le]

theorem noSmall (hs : |j| < 20) : False := by
  obtain ⟨hu,hr,ha⟩ := p.smallJ hs
  have hc : |(r+13)*j+10| ≤ |j|+2 := by
    rw [show (r+13)*j+10 = -C by linarith only [p.hA,ha], abs_neg]
    exact p.hC
  have hl : L = -8*(j+1)-(r+6)^2-40 := by
    have he := p.aEq
    rw [ha] at he
    linarith only [he]
  have lower := smallBound hs hr hc p.div4 hl
  have he : (j^2*L-64*j-16)*u^2*h^2 =
      j^2*((64-(8*r+116)*u)*h^2+tail r u h-L*u*(H-u*h^2))
      +u^2*r*(32*h*j+4*j*u+8*h) := by
    have hg := p.gEq
    rw [p.hr] at hg ⊢
    linear_combination j^2*hg
  have hb := abs_add_le
    (j^2*((64-(8*r+116)*u)*h^2+tail r u h-L*u*(H-u*h^2)))
    (u^2*r*(32*h*j+4*j*u+8*h))
  rw [← he,abs_mul,abs_mul,abs_pow,abs_pow,abs_mul,abs_pow] at hb
  have lower' : |j|^2 ≤ |j^2*L-64*j-16| := by rw [sq_abs]; exact lower
  have hl' := mul_le_mul_of_nonneg_right lower' (show 0 ≤ |u|^2 * |h|^2 by positivity)
  have he' := mul_le_mul_of_nonneg_right (p.smallError hs) (sq_nonneg |j|)
  linarith only [hl',hb,he',p.smallCorrection hs]

end LU.Squares.Asym.Branch
