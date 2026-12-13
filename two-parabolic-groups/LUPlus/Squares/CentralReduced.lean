module

public import LUPlus.Squares.CentralBound
public import Mathlib.Data.Int.GCD

@[expose] public section

/-!
# Two end products and the associated reduced diagonal fraction

A Bézout identity supplies the common factor of the coordinates and
a single signed quotient of the fourth power by the reduced product.
-/

namespace LU.Squares.Central

def coord (n p : ℤ) : ℤ := n^2 + (n-1)^2*p

structure Links (n p q : ℤ) : Prop where
  diff : p ≠ q
  fwd : coord n p ∣ n^4 * coord n q
  bwd : coord n q ∣ n^4 * coord n p

variable {n p q : ℤ}

theorem Links.symm (h : Links n p q) : Links n q p :=
  ⟨Ne.symm h.diff, h.bwd, h.fwd⟩

theorem coord_odd (ho : n % 2 = 1) (p : ℤ) : coord n p % 2 = 1 := by
  have h : (n-1) % 2 = 0 := by omega
  unfold coord
  rw [Int.add_emod, Int.mul_emod ((n-1)^2), pow_two, pow_two,
    Int.mul_emod n n, Int.mul_emod (n-1) (n-1), ho, h]
  norm_num

theorem coord_ne (ho : n % 2 = 1) (p : ℤ) : coord n p ≠ 0 := by
  have := coord_odd ho p
  omega

theorem Links.reduced (h : Links n p q) (hn : 18000 ≤ |n|) (ho : n % 2 = 1) :
    ∃ g x y k : ℤ, g ≠ 0 ∧ coord n p = g*x ∧ coord n q = g*y ∧
      n^4 = k*x*y ∧ (n-1)^2 ∣ y-x ∧ x ≠ y := by
  let g := (Int.gcd (coord n p) (coord n q) : ℤ)
  let a := Int.gcdA (coord n p) (coord n q)
  let b := Int.gcdB (coord n p) (coord n q)
  have hg : g ≠ 0 := by
    have hh := Int.gcd_pos_of_ne_zero_left (coord n q) (coord_ne ho p)
    dsimp only [g]
    exact_mod_cast hh.ne'
  obtain ⟨x,hx⟩ : g ∣ coord n p := Int.gcd_dvd_left _ _
  obtain ⟨y,hy⟩ : g ∣ coord n q := Int.gcd_dvd_right _ _
  have hab : x*a+y*b = 1 := by
    have hbez : g = coord n p*a + coord n q*b := Int.gcd_eq_gcd_ab _ _
    rw [hx,hy] at hbez
    apply mul_left_cancel₀ hg
    linear_combination -hbez
  obtain ⟨u,hu⟩ := h.fwd
  obtain ⟨v,hv⟩ := h.bwd
  rw [hx,hy] at hu hv
  have hu' : n^4*y = x*u := by
    apply mul_left_cancel₀ hg
    linear_combination hu
  have hv' : n^4*x = y*v := by
    apply mul_left_cancel₀ hg
    linear_combination hv
  refine ⟨g, x, y, v*a^2 + 2*n^4*a*b + u*b^2, hg, hx, hy, ?_, ?_, ?_⟩
  · calc
      n^4 = n^4*(x*a+y*b)^2 := by rw [hab]; ring
      _ = _ := by linear_combination x*a^2*hv' + y*b^2*hu'
  · have he : n^2*(y-x) = (n-1)^2*(q*x-p*y) := by
      unfold coord at hx hy
      linear_combination y*hx - x*hy
    refine ⟨(3-2*n)*(q*x-p*y)+(2*n+1)*(y-x), ?_⟩
    linear_combination (3-2*n)*he
  · intro he
    apply h.diff
    have hn1 : (n-1)^2 ≠ 0 := pow_ne_zero 2 (by rw [le_abs] at hn; omega)
    apply mul_left_cancel₀ hn1
    rw [he] at hx
    unfold coord at hx hy
    linear_combination hx - hy

private theorem product_dvd {x : ℤ} (hX : x ∣ coord n p) (ht : x ∣ n^4) :
    x ∣ p^2 := by
  have h1 : x ∣ (-n^2)^2 := by
    rw [show (-n^2)^2 = n^4 by ring]
    exact ht
  have h2 : x ∣ ((n-1)^2*p)^2 := by
    apply transfer_power h1
    rw [sub_neg_eq_add, add_comm]
    exact hX
  have h3 := dvd_sub (dvd_mul_of_dvd_left h2 (1+4*n+10*n^2+20*n^3))
    (dvd_mul_of_dvd_left ht ((-35+84*n-70*n^2+20*n^3)*p^2))
  convert h3 using 1
  ring

theorem Links.large (h : Links n p q) (hn : 18000 ≤ |n|) (ho : n % 2 = 1)
    (hp0 : p ≠ 0) : 41 ≤ |p| := by
  obtain ⟨g,x,y,k,_,hx,_,hk,hd,hne⟩ := h.reduced hn ho
  have hbound := (reduced_bound n x y k hn hk hd hne).1
  have hx1 : x ∣ coord n p := ⟨g, by rw [mul_comm, hx]⟩
  have hx2 : x ∣ n^4 := ⟨k*y, by rw [hk]; ring⟩
  have hp := abs_le_dvd (product_dvd hx1 hx2) (pow_ne_zero 2 hp0)
  rw [abs_sq] at hp
  by_contra hh
  have hsmall : |p| ≤ 40 := by omega
  have ht := pow_le_pow_left₀ (abs_nonneg p) hsmall 2
  rw [sq_abs] at ht
  omega

end LU.Squares.Central
