module

public import LUPlus.Squares.AsymContradiction

@[expose] public section

/-!
# Exclusion of the asymmetric five-term branch

The two factors X and Y satisfy the same auxiliary identity. Choosing
the smaller one puts us in the range of the integer estimates.
-/

namespace LU.Squares

open Asym

private theorem asymUnit {h m d e X Y : ℤ} (hn : 18000 ≤ |h|)
    (he : e ≠ 0) (hk : (2*h-4*d-1) % 4 = 1) (hb : m*(2*h-4*d-1) = 1)
    (prod : X*Y = h^8) (hx : e*X = h^2*((h+1)^2*(1+m*(2*h+1))-e*(2*h+1)))
    (hy : Y=(h+1)^2*e*(h^2-(2*h+1)*d)-h^2*(2*h+1)) : False := by
  have hu : |2*h-4*d-1| ≤ 1 := by
    have hdiv : 2*h-4*d-1 ∣ 1 := ⟨m,by rw [mul_comm,hb]⟩
    simpa using absLeDvd hdiv one_ne_zero
  have hh := abs_le.mp hu
  have hk' : 2*h-4*d-1 = 1 := by omega
  rw [hk',mul_one] at hb
  have hd : 2*d = h-1 := by omega
  subst m
  have h1 : e*X = h^2*(2*(h+1)^3-e*(2*h+1)) := by linear_combination hx
  have h2 : 2*Y = e*(h+1)^3-2*h^2*(2*h+1) := by
    linear_combination 2*hy-((h+1)^2*e*(2*h+1))*hd
  obtain ⟨h0,hp,hq⟩ := hBounds hn
  apply unitEquation hn he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) hq)
    (pow_ne_zero 2 hp))
  linear_combination 2*Y*h1+h^2*(2*(h+1)^3-e*(2*h+1))*h2-2*e*prod

private theorem asymFactor {m K t : ℤ} (ht : |t| = 1)
    (hp : (m+t)*(K+t) ≠ 0) : |m*K| ≤ 4 * |(m+t)*(K+t)| := by
  have h (x : ℤ) (hx : x+t ≠ 0) : |x| ≤ 2 * |x+t| := by
    have he := abs_sub_abs_le_abs_sub x (x+t)
    rw [show x-(x+t) = -t by ring,abs_neg,ht] at he
    linarith only [he,oneAbs hx]
  have h1 := h m (left_ne_zero_of_mul hp)
  have h2 := h K (right_ne_zero_of_mul hp)
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]

private theorem asymDiv {h m K : ℤ} (ho : h % 2 = 1) (hk : K % 4 = 1) :
    4 ∣ (m*K-1)*(2*h+1)+(m+K)+10 := by
  obtain ⟨x,hx⟩ : ∃ x : ℤ, 2*h+1 = 4*x+3 := ⟨h/2,by omega⟩
  obtain ⟨y,hy⟩ : ∃ y : ℤ, K = 4*y+1 := ⟨K/4,by omega⟩
  refine ⟨x*(m*K-1)+m*(3*y+1)+y+2,?_⟩
  rw [hx,hy]
  ring

private theorem asymBranch {h m K H J : ℤ} (hn : 18000 ≤ |h|)
    (ho : h % 2 = 1) (hm : m ≠ 0) (hk : K % 4 = 1) (hb : m*K ≠ 1)
    (hd : H ∣ h^8) (hmax : |H| ≤ |h|^4)
    (hh : H = (h+1)^2*J-h^2*(2*h+1))
    (heq : (m*K*(2*h+1)+(m+K))*H = J*(2*h^3-5*h^2-1+4*J)+h^2) :
    False := by
  let u := J-2*h+3
  let j := m*K-1
  let C := m+K
  let r := j*u-2*h
  let L := u*(j*(2*h+1)+C+10)-4*h^2+24*h-8*(j+1)-76
  let A := (r+13)*j+C+10
  have hH : H = u*(h+1)^2-4*h-3 := by dsimp [u]; linear_combination hh
  have hj' : j+1 = m*K := by dsimp [j]; ring
  have hC : |C| ≤ |j| + 2 := by
    have hmk := mul_nonneg (sub_nonneg.mpr (oneAbs hm))
      (sub_nonneg.mpr (oneAbs (show K ≠ 0 by omega)))
    have hx : |m| * |K| ≤ |j|+1 := by
      rw [← abs_mul,← hj']
      exact absAdd le_rfl (by norm_num)
    dsimp [C]
    linarith only [abs_add_le m K,hmk,hx]
  refine Branch.impossible (h := h) (u := u) (j := j) (C := C)
    (H := H) (r := r) (L := L) (A := A) ⟨hn,uLower hn hd hH,
      oneAbs (sub_ne_zero.mpr hb),hC,hH,hmax,?_,rfl,rfl,rfl,?_,?_,?_⟩
  · dsimp [u,j,C]
    linear_combination heq
  · obtain ⟨w,hw⟩ := asymDiv (m := m) ho hk
    change j*(2*h+1)+C+10 = 4*w at hw
    refine ⟨u*w-h^2+6*h-2*(j+1)-19,?_⟩
    dsimp only [L]
    rw [hw]
    ring
  · have hx : j+C+2 = (m+1)*(K+1) := by dsimp [j,C]; ring
    rw [hx,hj']
    exact asymFactor (by decide)
  · have hx : j-C+2 = (m+(-1))*(K+(-1)) := by dsimp [j,C]; ring
    rw [hx,hj']
    exact asymFactor (by decide)

private theorem asymIdentity {h m K X Y J J' : ℤ} (hn : 18000 ≤ |h|)
    (prod : X*Y=h^8) (hx : X=(h+1)^2*J-h^2*(2*h+1))
    (hy : Y=(h+1)^2*J'-h^2*(2*h+1))
    (hp : 4*J*J'=h^2*(1+m*(2*h+1))*(1+K*(2*h+1))) :
    (m*K*(2*h+1)+(m+K))*X = J*(2*h^3-5*h^2-1+4*J)+h^2 := by
  obtain ⟨h0,h1,h2⟩ := hBounds hn
  have hi : X*J' = h^2*(h^2*(h^2-(2*h+1))+(2*h+1)*J) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h1)
    linear_combination prod-X*hy+h^2*(2*h+1)*hx
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 h0) h2)
  linear_combination -X*hp+4*J*hi-h^2*hx

/-- The asymmetric triple cannot produce the two complementary
integer factors when the end sum differs from one. -/
theorem excludeAsym (h m d e X Y : ℤ) (hn : 18000 ≤ |h|) (ho : h % 2 = 1)
    (hm : m ≠ 0) (he : e ≠ 0) (prod : X*Y = h^8)
    (hx : e*X = h^2*((h+1)^2*(1+m*(2*h+1))-e*(2*h+1)))
    (hy : Y=(h+1)^2*e*(h^2-(2*h+1)*d)-h^2*(2*h+1)) : False := by
  let K := 2*h-4*d-1
  have hk : K % 4 = 1 := by dsimp [K]; omega
  by_cases hb : m*K = 1
  · exact asymUnit hn he hk hb prod hx hy
  let J' := e*(h^2-(2*h+1)*d)
  have hy' : Y=(h+1)^2*J'-h^2*(2*h+1) := by dsimp [J']; linear_combination hy
  -- The inverse of h⁴ modulo (h+1)² is 4h+5.
  let J := h^2-(4*h+5)*X*(J'-h^2)-(4*h^3-3*h^2+2*h-1)*(X-h^4)
  have hx' : X=(h+1)^2*J-h^2*(2*h+1) := by
    dsimp only [J]
    linear_combination (4*h+5)*prod-(4*h+5)*X*hy'
  have heJ : e*J = h^2*(1+m*(2*h+1)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (hBounds hn).2.1)
    linear_combination hx-e*hx'
  have hp : 4*J*J'=h^2*(1+m*(2*h+1))*(1+K*(2*h+1)) := by
    dsimp only [J',K]
    linear_combination 4*(h^2-(2*h+1)*d)*heJ
  rcases le_total |X| (|h|^4) with hX | hX
  · exact asymBranch hn ho hm hk hb ⟨Y,prod.symm⟩ hX hx'
      (asymIdentity hn prod hx' hy' hp)
  · have hprod : |X| * |Y| = (|h|^4)^2 := by rw [← abs_mul,prod,abs_pow]; ring
    have hY : |Y| ≤ |h|^4 := by
      apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr (hBounds hn).1) 4)
      linarith only [mul_le_mul_of_nonneg_right hX (abs_nonneg Y),hprod]
    have hprod' : Y*X=h^8 := by rw [mul_comm,prod]
    have hp' : 4*J'*J=h^2*(1+m*(2*h+1))*(1+K*(2*h+1)) := by
      linear_combination hp
    exact asymBranch hn ho hm hk hb ⟨X,hprod'.symm⟩ hY hy'
      (asymIdentity hn hprod' hy' hx' hp')

end LU.Squares
