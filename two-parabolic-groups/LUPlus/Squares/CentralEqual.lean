module

public import LUPlus.Squares.CentralReduced
public import LUPlus.Squares.CentralEstimate

@[expose] public section

/-!
# Equal upper exponents

The sum of the reduced entries is divisible by the gap, and their
difference is divisible by twice the numerator. Combining the two
facts leaves only two possible residue classes for a small integer.
-/

namespace LU.Squares.Central

private theorem odd_square {z : ℤ} (h : z % 2 = 1) : z^2 % 8 = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, z = 4*a+1 ∨ z = 4*a-1 :=
    ⟨(z+1)/4, by omega⟩
  rcases ha with h | h
  · rw [h, show (4*a+1)^2 = 8*(2*a^2+a)+1 by ring]
    omega
  · rw [h, show (4*a-1)^2 = 8*(2*a^2-a)+1 by ring]
    omega

private theorem odd_fourth {n : ℤ} (ho : n % 2 = 1) : n^4 % 8 = 1 := by
  have hs := odd_square ho
  rw [show n^4 = (n^2)^2 by ring]
  exact odd_square (by omega)

private theorem odd_factor {x y : ℤ} (h : (x*y)%2 = 1) : x%2 = 1 := by
  by_contra hh
  have h0 : x%2 = 0 := by omega
  rw [Int.mul_emod, h0, zero_mul] at h
  norm_num at h

private theorem cancel_two_power {k : ℤ} (ho : k % 2 = 1)
    (m : ℕ) (hd : k ∣ (2:ℤ)^m) : k ∣ 1 := by
  induction m with
  | zero => simpa using hd
  | succ m ih =>
    apply ih
    obtain ⟨r,hr⟩ := hd
    rw [pow_succ] at hr
    have he : k*r % 2 = 0 := by rw [← hr]; omega
    rw [Int.mul_emod, ho, one_mul, Int.emod_emod] at he
    obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero he
    rw [hz] at hr
    refine ⟨z, ?_⟩
    apply mul_right_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination hr

private theorem parity_products {n p q : ℤ} (hn : 18000 ≤ |n|) (ho : n % 2 = 1)
    (he : 2*(2*n-1)*coord n p*coord n q = n^4*(coord n p+coord n q)) :
    (q-p)%2 = 0 := by
  have hn1 : n-1 ≠ 0 := by rw [le_abs] at hn; omega
  have hpq : n^4*(p+q-2) + 2*((n-1)^2*(n^2*(p*q-p-q)-(n-1)^2*p*q)) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn1)
    unfold coord at he
    linear_combination he
  have ha : (n^4*(p+q-2))%2 = 0 := by omega
  have hodd : n^4%2 = 1 := by have := odd_fourth ho; omega
  rw [Int.mul_emod, hodd, one_mul, Int.emod_emod] at ha
  omega

private theorem even_gap {n p q g x y : ℤ} (hn : 18000 ≤ |n|) (ho : n % 2 = 1)
    (hx : coord n p = g*x) (hy : coord n q = g*y)
    (hd : (n-1)^2 ∣ y-x) (hpq : (q-p)%2 = 0) :
    ∃ u : ℤ, y-x = 2*(n-1)^2*u := by
  have hm := coord_odd ho p
  rw [hx] at hm
  have hg := odd_factor hm
  obtain ⟨j,hj⟩ := hd
  have he : q-p = g*j := by
    have hn1 : n-1 ≠ 0 := by rw [le_abs] at hn; omega
    apply mul_left_cancel₀ (pow_ne_zero 2 hn1)
    unfold coord at hx hy
    linear_combination hy - hx + g*hj
  rw [he, Int.mul_emod, hg, one_mul, Int.emod_emod] at hpq
  obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hpq
  refine ⟨u, ?_⟩
  rw [hj, hu]
  ring

private theorem sum_gap {n p q g x y : ℤ} (hg : g ≠ 0)
    (hx : coord n p = g*x) (hy : coord n q = g*y)
    (he : 2*(2*n-1)*coord n p*coord n q = n^4*(coord n p+coord n q)) :
    2*n-1 ∣ x+y := by
  have ha : 2*(2*n-1)*g*x*y = n^4*(x+y) := by
    rw [hx,hy] at he
    apply mul_left_cancel₀ hg
    linear_combination he
  refine ⟨32*g*x*y - (8*n^3+4*n^2+2*n+1)*(x+y), ?_⟩
  linear_combination -16*ha

private theorem gap_congruence {n x y k u : ℤ} (hk : n^4 = k*x*y)
    (hu : y-x = 2*(n-1)^2*u) (hd : 2*n-1 ∣ x+y) :
    ∃ t : ℤ, k*u^2 = t*(2*n-1)^2 - 8*(2*n-1) - 1 := by
  let w := 2*n-1
  obtain ⟨r,hr⟩ := hd
  have hr' : (x+y)^2 = w^2*r^2 := by rw [hr, mul_pow]
  have h1 : (w-1)^4*(k*u^2) = 4*k*(y-x)^2 := by
    rw [hu]
    dsimp only [w]
    ring
  have h2 : (w+1)^4+(w-1)^4*(k*u^2) = 4*k*(w^2*r^2) := by
    rw [h1, ← hr', show (w+1)^4 = 16*n^4 by dsimp only [w]; ring]
    linear_combination 16*hk
  refine ⟨(1+4*w)*(4*k*r^2-(w^2+4*w+6)-(w^2-4*w+6)*(k*u^2)) +
    16*(k*u^2-1), ?_⟩
  change k*u^2 = _ * w^2 - 8*w - 1
  linear_combination (1+4*w)*h2

private theorem residue_eight {n x y k u : ℤ} (ho : n%2 = 1)
    (hk : n^4 = k*x*y) (hu : y-x = 2*(n-1)^2*u) :
    k%8 = 1 := by
  have hn4 := odd_fourth ho
  have hxy : y%8 = x%8 := by
    obtain ⟨s,hs⟩ := Int.dvd_of_emod_eq_zero (show (n-1)%2 = 0 by omega)
    rw [hs] at hu
    have hg : y-x = 8*(s^2*u) := by linear_combination hu
    omega
  have hxo : x%2 = 1 := by
    have h : (x*(k*y))%2 = 1 := by
      rw [show x*(k*y) = n^4 by linear_combination -hk]
      omega
    exact odd_factor h
  have hm : (x*y)%8 = 1 := by
    rw [Int.mul_emod, hxy, ← Int.mul_emod, ← pow_two]
    exact odd_square hxo
  rw [hk, mul_assoc, Int.mul_emod k, hm, mul_one, Int.emod_emod] at hn4
  exact hn4

private theorem small_residue {n k u t : ℤ} (hk8 : k%8 = 1)
    (ht : k*u^2 = t*(2*n-1)^2-8*(2*n-1)-1) (htb : -6 < t ∧ t < 2) :
    t = 1 ∨ t = -3 := by
  have hw := odd_square (show (2*n-1)%2 = 1 by omega)
  have h1 : (t*(2*n-1)^2)%8 = t%8 := by
    rw [Int.mul_emod, hw, mul_one, Int.emod_emod]
  have h2 : (k*u^2)%8 = u^2%8 := by
    rw [Int.mul_emod, hk8, one_mul, Int.emod_emod]
  have h3 : u^2%8 = 0 ∨ u^2%8 = 1 ∨ u^2%8 = 4 := by
    rcases Int.emod_two_eq_zero_or_one u with h | h
    · obtain ⟨s,hs⟩ := Int.dvd_of_emod_eq_zero h
      rw [hs, show (2*s)^2 = 4*s^2 by ring]
      omega
    · exact Or.inr (Or.inl (odd_square h))
  omega

private theorem force_one {n k u t : ℤ} (hk8 : k%8 = 1)
    (hd : k ∣ n^4) (ht : k*u^2 = t*(2*n-1)^2-8*(2*n-1)-1)
    (htv : t = 1 ∨ t = -3) : k = 1 := by
  have hm : k ∣ (n*(16-t*(4*n-4)))^4 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_left hd _
  have h4 : k ∣ (t+7)^4 :=
    transfer_power hm ⟨u^2, by linear_combination -ht⟩
  have hv : k ∣ 1 := by
    have hko : k%2 = 1 := by omega
    rcases htv with rfl | rfl
    · exact cancel_two_power hko 12 (by convert h4 using 1; decide)
    · exact cancel_two_power hko 8 (by convert h4 using 1; decide)
  have hh := abs_le_dvd hv (by decide)
  rw [abs_one, abs_le] at hh
  omega

private theorem no_square_gap {n u : ℤ} (hn : 18000 ≤ |n|)
    (ht : 1*u^2 = 1*(2*n-1)^2-8*(2*n-1)-1) : False := by
  have he : (2*n-5-u)*(2*n-5+u) = 17 := by linear_combination -ht
  have h1 := abs_le_dvd (show 2*n-5-u ∣ 17 from ⟨_, he.symm⟩) (by decide)
  have h2 := abs_le_dvd (show 2*n-5+u ∣ 17 from ⟨2*n-5-u, by rw [mul_comm, he]⟩)
    (by decide)
  rw [abs_of_pos (by decide : (0:ℤ) < 17), abs_le] at h1 h2
  rw [le_abs] at hn
  omega

/-- The equal-middle equation has no solutions with distinct end products. -/
theorem Links.not_equal_middle {n p q : ℤ} (h : Links n p q)
    (hn : 18000 ≤ |n|) (ho : n%2 = 1)
    (he : 2*(2*n-1)*coord n p*coord n q = n^4*(coord n p+coord n q)) : False := by
  obtain ⟨g,x,y,k,hg,hx,hy,hk,hd,hne⟩ := h.reduced hn ho
  obtain ⟨u,hu⟩ := even_gap hn ho hx hy hd (parity_products hn ho he)
  obtain ⟨t,ht⟩ := gap_congruence hk hu (sum_gap hg hx hy he)
  have hk8 := residue_eight ho hk hu
  have herr := estimate_equal hn hk hu hne
  have htb := estimate_gap hn herr ht
  have htv := small_residue hk8 ht htb
  have hk1 := force_one hk8 (show k ∣ n^4 from ⟨x*y, by rw [hk]; ring⟩) ht htv
  have ht1 : t = 1 := by
    rcases htv with h1 | h1
    · exact h1
    · rw [hk1,h1] at ht
      have hn0 := scale_square hn
      linarith only [ht, sq_nonneg u, neg_le_abs n, hn0, hn]
  rw [hk1,ht1] at ht
  exact no_square_gap hn ht

end LU.Squares.Central
