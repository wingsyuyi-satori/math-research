module

public import LUPlus.Squares.FiveCore
public import LUPlus.Squares.Prefix

@[expose] public section

/-!
# Ruling out the smaller diagonal in the finite parameter range

Only divisors of n^8 are enumerated in the first step. There is no bound
on the input exponents. Three surviving divisors require a separate test.
-/

namespace LU.Squares

private theorem minus_five (v : ℤ) (hd : v ∣ (-5:ℤ)^8)
    (hlt : |v| < (-5:ℤ)^4) (hm : ((-5:ℤ)-1)^2 ∣ v - (-5:ℤ)^4) : False := by
  have h := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow] at h
  change v.natAbs ∣ 5 ^ 8 at h
  obtain ⟨k,hk,hv⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp h
  norm_num at hlt hm
  rw [Int.abs_eq_natAbs] at hlt
  have hcases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hv <;> omega

private theorem small_entry {n a b c d e : ℤ} (hn : 7 ≤ |n| ∨ n = -5)
    (hmax : |n| < 18000) (ho : n%2 = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hz : zeroFive n a b c d e) (hl : |H n a b c d| < n^4) : False := by
  have hdv : H n a b c d ∣ n^8 := ⟨H n e d c b,(hz.prod ho).symm⟩
  have hm := H_mod n a b c d
  rcases hn with hn|rfl
  · obtain ⟨hs,hx⟩ := Sieve.small_abs Sieve.certified n _ hn hmax ho hdv hl hm
    apply Prefix.no_prefix n a b c d hs ha hb hc hd
    simpa only [H,X,mul_assoc] using hx
  · exact minus_five _ hdv hl hm

theorem five_finite {n a b c d e : ℤ} (hn : 7 ≤ |n| ∨ n = -5)
    (hmax : |n| < 18000) (ho : n%2 = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hz : zeroFive n a b c d e) (hne : a*b ≠ d*e) : False := by
  have h1 : 1 < |n| := by
    rcases hn with h|rfl
    · omega
    · norm_num
  rcases lt_or_gt_of_ne (hz.ne_abs h1 ho hne) with hl|hg
  · exact small_entry hn hmax ho ha hb hc hd hz hl
  apply small_entry hn hmax ho he hd hc hb hz.reverse
  by_contra! hu
  have hp := congrArg abs (hz.prod ho)
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ n^8)] at hp
  have hn0 : n ≠ 0 := by intro h; simp [h] at h1
  have ht : n^4*n^4 < |H n a b c d| * |H n e d c b| := by
    calc
      _ < |H n a b c d| * n^4 := mul_lt_mul_of_pos_right hg (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  rw [hp,← pow_add] at ht
  exact lt_irrefl _ ht

end LU.Squares
