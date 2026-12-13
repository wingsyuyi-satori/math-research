module

public import LUPlus.Squares.AsymSmall
public import LUPlus.Squares.AsymScale

@[expose] public section

/-!
# Eliminating the three possible values of the first remainder
-/

namespace LU.Squares.Asym.Branch

variable {h u j C H r L A : ℤ} (p : Branch h u j C H r L A)
include p

private theorem central (hs : 20 ≤ |j|) (hr : r = -13) : False := by
  have hp := p.scaleA hs
  obtain ⟨hu,ha⟩ := hp.2 hr
  have hx : 16*h = A*u^2-97*u+104 := by
    have he := p.hEq hs
    rw [hr] at he
    linear_combination he
  have hg : (64-12*u)*h^2+(32*u^3-224*u^2+456*u-368)*h+
      (4*u^4-16*u^3-72*u^2+356*u-312) = 0 := by
    have he := p.gEq
    rw [(p.largeJ hs).2,hr,tail] at he
    linear_combination -he
  apply noCubic hp.1 ha hu
  apply mul_left_cancel₀ (show (4:ℤ)*u^2 ≠ 0 from
    mul_ne_zero (by decide) (pow_ne_zero 2 (abs_ne_zero.mp (by omega))))
  unfold lead second third last
  linear_combination -256*hg + ((64-12*u)*(16*h+(A*u^2-97*u+104))+
    16*(32*u^3-224*u^2+456*u-368))*hx

theorem noLarge (hs : 20 ≤ |j|) : False := by
  have hu := p.scaleU hs
  have ha := (p.scaleA hs).1
  have hr := abs_le.mp (p.largeJ hs).1
  have hsq : |(r+6)^2| ≤ 64 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      (show |r+6| ≤ 8 from abs_le.mpr (by constructor <;> omega)) 2).trans (by decide)
  have hb : A * |u| ≤ 8 * |j+1| + 104 := by
    have he : A*u = 8*(j+1)+(r+6)^2+40 := by
      rw [p.aEq,(p.largeJ hs).2,zero_add]
    rw [← abs_of_nonneg (show 0 ≤ A by omega),← abs_mul,he]
    have hx : |8*(j+1)| ≤ 8*|j+1| := by norm_num [abs_mul]
    exact (absAdd (absAdd hx hsq) (by norm_num : |(40:ℤ)| ≤ 40)).trans (by omega)
  have hlow := mul_le_mul_of_nonneg_left hu (show 0 ≤ A by omega)
  have hA := p.hA
  rcases p.casesR hs with h | h | h
  · rw [h] at hA
    have hx : j-C+2 = 12-A := by linarith only [hA]
    have h' := p.minus (by omega)
    rw [hx,abs_of_nonpos (by omega : 12-A ≤ 0)] at h'
    linarith only [hlow,hb,h',ha]
  · exact p.central hs h
  · rw [h] at hA
    have hx : j+C+2 = A-8 := by linarith only [hA]
    have h' := p.plus (by omega)
    rw [hx,abs_of_nonneg (by omega : 0 ≤ A-8)] at h'
    linarith only [hlow,hb,h',ha]

theorem impossible : False := by
  by_cases hs : |j| < 20
  · exact p.noSmall hs
  · exact p.noLarge (by omega)

end LU.Squares.Asym.Branch
