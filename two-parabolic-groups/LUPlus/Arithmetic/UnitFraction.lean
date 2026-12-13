module

public import LUPlus.Arithmetic.Inner

@[expose] public section

/-!
# Unit denominators in five-syllable translations

If one adjacent product is a unit, the other two denominators can
be ordered so that one divides the other. Clearing the fractions
then gives a divisor of the square with a prescribed residue.
-/

namespace LU.Arithmetic

private theorem abs_le_of_int_dvd {a b : ℤ} (hd : a ∣ b) (hb : b ≠ 0) :
    |a| ≤ |b| := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd hb

/-- An odd square cannot have a divisor congruent to -1 modulo
    its signed gap from the previous square, except -1 itself. -/
private theorem no_gap_divisor (n m : ℤ) (ho : n % 2 = 1)
    (hw : 5 < |2*n - 1|) (hm : m ∣ n^2)
    (hd : 2*n - 1 ∣ m + 1) (hne : m + 1 ≠ 0) : False := by
  obtain ⟨l, hl⟩ := hm
  obtain ⟨k, hk⟩ := hd
  have hmo : m % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
    · have h := congrArg (fun x : ℤ => x % 2) hl
      rw [pow_two, Int.mul_emod n n, ho, Int.mul_emod m l, hm0] at h
      norm_num at h
    · exact hm1
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    contradiction
  have hkp : k ≠ 1 := by
    intro h
    rw [h, mul_one] at hk
    omega
  have hkn : k ≠ -1 := by
    intro h
    rw [h, mul_neg_one] at hk
    omega
  have hk2 : 2 ≤ |k| := by
    rw [le_abs]
    omega
  have hm' : 2 * |2*n-1| - 1 ≤ |m| := by
    have ha : 2 * |2*n-1| ≤ |m| + 1 := calc
      _ ≤ |k| * |2*n-1| := mul_le_mul_of_nonneg_right hk2 (abs_nonneg _)
      _ = |m+1| := by rw [hk, abs_mul, mul_comm]
      _ ≤ _ := by simpa using abs_add_le m 1
    omega
  have hld : 2*n-1 ∣ 4*l+1 := by
    refine ⟨4*k*l - (2*n+1), ?_⟩
    linear_combination 4 * hl + 4*l * hk
  have hl' : |2*n-1| - 1 ≤ 4 * |l| := by
    have ha : |2*n-1| ≤ 4*|l| + 1 := calc
      _ ≤ |4*l+1| := abs_le_of_int_dvd hld (by omega)
      _ ≤ |4*l| + |(1:ℤ)| := abs_add_le _ _
      _ = _ := by rw [abs_mul]; norm_num
    omega
  have hprod := mul_le_mul hm' hl' (by omega) (abs_nonneg m)
  have hprod' : |m| * (4 * |l|) = 4 * n^2 := calc
    _ = 4 * |m*l| := by rw [abs_mul]; ring
    _ = _ := by rw [← hl, abs_sq]
  rw [hprod'] at hprod
  have htop : 4*n^2 ≤ (|2*n-1| + 1)^2 := by
    nlinarith only [le_abs_self (2*n-1), sq_abs (2*n-1)]
  have hpos := mul_pos (show 0 < |2*n-1| by omega)
    (show 0 < |2*n-1|-5 by omega)
  nlinarith only [hprod, htop, hpos]

private theorem no_linked_fraction (n p q r : ℤ) (hn : n ≤ -3 ∨ 7 ≤ n)
    (ho : n % 2 = 1) (hp : |p| = 1) (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ∣ r)
    (hs : ((n:ℚ)-1)^2 / (n:ℚ)^2 = -1 / (p:ℚ) - 1 / (q:ℚ) - 1 / (r:ℚ)) :
    False := by
  obtain ⟨m, rfl⟩ := hqr
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hr
  have hp' : p = 1 ∨ p = -1 := (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp hp
  have hpu : (-1:ℚ) / p = -(p:ℚ) := by
    rcases hp' with rfl | rfl <;> norm_num
  let x := (n-1)^2 + p*n^2
  have heq : x*(q*m) = -(n^2)*(m+1) := by
    have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn0
    have hqq : (q:ℚ) ≠ 0 := by exact_mod_cast hq
    have hmq : (m:ℚ) ≠ 0 := by exact_mod_cast hm0
    rw [hpu, Int.cast_mul] at hs
    field_simp at hs
    apply Int.cast_injective (α := ℚ)
    dsimp only [x]
    push_cast
    linear_combination hs
  have hm : m ∣ n^2 := by
    refine ⟨-x*q - n^2, ?_⟩
    linear_combination heq
  have hd0 : x ∣ n^2 * (m+1) := by
    refine ⟨-(q*m), ?_⟩
    linear_combination heq
  have hd : x ∣ m+1 := by
    have h := dvd_sub (dvd_mul_right x ((2*n+1)*(m+1)))
      (dvd_mul_of_dvd_right hd0 ((1+p)*(2*n+1)-4))
    convert h using 1
    dsimp only [x]
    ring
  have hw : 5 < |2*n-1| := by rw [lt_abs]; omega
  have hlarge : n^2 + 1 < (n-1)^2 + n^2 := by
    rcases hn with hh | hh <;> nlinarith
  have hx : x ≠ 0 := by
    dsimp only [x]
    rcases hp' with h | h
    · rw [h, one_mul]
      nlinarith
    · rw [h, neg_one_mul]
      intro he
      have : 2*n = 1 := by linear_combination -he
      omega
  have hne : m + 1 ≠ 0 := by
    intro h
    apply mul_ne_zero hx hr
    rw [heq, h, mul_zero]
  rcases hp' with h | h
  · have h1 := abs_le_of_int_dvd hd hne
    have h2 := abs_le_of_int_dvd hm (pow_ne_zero 2 hn0)
    have h3 := abs_add_le m 1
    dsimp only [x] at h1
    rw [h, one_mul] at h1
    rw [abs_sq] at h2
    rw [abs_one] at h3
    have h4 := le_abs_self ((n-1)^2 + n^2)
    omega
  · apply no_gap_divisor n m ho hw hm _ hne
    have he : x = -(2*n-1) := by dsimp only [x]; rw [h]; ring
    rwa [he, neg_dvd] at hd

private theorem right_dvd_one {x y : ℤ} (h : |x*y| = 1) : y ∣ 1 := by
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp h with h' | h'
  · exact ⟨x, by rw [mul_comm, h']⟩
  · exact ⟨-x, by rw [mul_neg, mul_comm, h']; norm_num⟩

theorem no_unit_fraction (n a b c d : ℤ) (hn : 1 < |n|) (ho : n % 2 = 1)
    (h3 : n ≠ 3) (h5 : n ≠ 5) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hdv : d ∣ a*b)
    (hs : ((n:ℚ)-1)^2 / (n:ℚ)^2 =
      -1 / ((a:ℚ)*b) - 1 / ((b:ℚ)*c) - 1 / ((c:ℚ)*d))
    (hu : |a*b| = 1 ∨ |b*c| = 1 ∨ |c*d| = 1) : False := by
  have hn' : n ≤ -3 ∨ 7 ≤ n := by rw [lt_abs] at hn; omega
  rcases hu with hu | hu | hu
  · have hv : b*c ∣ c*d := by
      simpa [mul_comm] using mul_dvd_mul (right_dvd_one hu) (dvd_mul_right c d)
    apply no_linked_fraction n (a*b) (b*c) (c*d) hn' ho hu
      (mul_ne_zero hb hc) (mul_ne_zero hc hd) hv
    simpa only [Int.cast_mul] using hs
  · have hv : c*d ∣ a*b := by
      simpa using mul_dvd_mul (right_dvd_one hu) hdv
    apply no_linked_fraction n (b*c) (c*d) (a*b) hn' ho hu
      (mul_ne_zero hc hd) (mul_ne_zero ha hb) hv
    push_cast
    rw [hs]
    ring
  · have hc1 : c ∣ 1 := right_dvd_one (x:=d) (by rwa [mul_comm])
    have hv : b*c ∣ a*b := by
      simpa using mul_dvd_mul (dvd_mul_left b a) hc1
    apply no_linked_fraction n (c*d) (b*c) (a*b) hn' ho hu
      (mul_ne_zero hb hc) (mul_ne_zero ha hb) hv
    push_cast
    rw [hs]
    ring

end LU.Arithmetic
