module

public import LUPlus.Squares.SieveSound
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LU.Squares.Sieve

theorem cell_of_range (checked : ∀ i : ℕ, i < 90 → batch i = true)
    (n : ℕ) (hn : 7 ≤ n) (hmax : n < 18000) (ho : n % 2 = 1) :
    cell n = true := by
  let i := (n-7)/200
  have h : i < 90 := by unfold i; omega
  have v := checked i h
  unfold batch at v
  have h' := groupCheck_spec _ _ ((n-7)%200/2) (by omega : (n-7)%200/2 < 100) v
  rwa [show 200*i+7+2*((n-7)%200/2) = n by unfold i; omega] at h'

private theorem possibleDiv (a t : ℕ) (H : ℤ) (hm : (a:ℤ) ∣ H - t) :
    excluded a t H.natAbs ≠ true := by
  suffices h : H.natAbs % a = t % a ∨ (H.natAbs+t)%a = 0 by
    have w : (Nat.beq (H.natAbs%a) (t%a) || Nat.beq ((H.natAbs+t)%a) 0) = true := by
      rwa [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq]
    change (! (Nat.beq (H.natAbs%a) (t%a) || Nat.beq ((H.natAbs+t)%a) 0)) ≠ true
    rw [w]
    decide
  rcases Int.natAbs_eq H with hp|hp
  · rw [hp] at hm
    exact Or.inl (show Nat.ModEq a t H.natAbs from Nat.modEq_iff_dvd.mpr hm).symm
  · rw [hp] at hm
    right
    have h : (a:ℤ) ∣ -((H.natAbs:ℤ)+t) := by convert hm using 1; ring
    have hk : (a:ℤ) ∣ ((H.natAbs:ℤ)+t) := by
      obtain ⟨r,hr⟩ := h
      exact ⟨-r,by rw [mul_neg,← hr,neg_neg]⟩
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast hk)

theorem small_abs (checked : ∀ i : ℕ, i < 90 → batch i = true)
    (n H : ℤ) (hn : 7 ≤ |n|) (hmax : |n| < 18000) (ho : n % 2 = 1)
    (hd : H ∣ n^8) (hlt : |H| < n^4) (hm : (n-1)^2 ∣ H - n^4) :
    (n = 21 ∨ n = 183 ∨ n = 1641) ∧ H = 4*n-3 := by
  rw [Int.abs_eq_natAbs] at hn hmax hlt
  have ht : ((n.natAbs^4:ℕ):ℤ) = n^4 := by
    rw [Nat.cast_pow]
    rcases Int.natAbs_eq n with hp|hp
    · exact congrArg (fun a : ℤ => a^4) hp.symm
    · calc
        _ = (-(n.natAbs:ℤ))^4 := by ring
        _ = _ := congrArg (fun a : ℤ => a^4) hp.symm
  have hlt' : H.natAbs < n.natAbs^4 := by
    rw [← ht] at hlt
    exact_mod_cast hlt
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow] at hd'
  have ok := cell_of_range checked n.natAbs (by omega) (by omega) (by omega)
  have a := cell_spec _ _ ok hd' hlt'
  rw [testDiv,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,
    Bool.or_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq,Nat.beq_eq] at a
  rcases a with h|⟨hh,h⟩
  · exfalso
    rw [← ht] at hm
    rcases Int.natAbs_eq n with hp|hp
    · refine possibleDiv _ _ H ?_ h.1
      have he : (((n.natAbs-1)^2:ℕ):ℤ) = (n-1)^2 := by
        rw [Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ n.natAbs),Nat.cast_one,← hp]
      rwa [he]
    · refine possibleDiv _ _ H ?_ h.2
      have he : (((n.natAbs+1)^2:ℕ):ℤ) = (n-1)^2 := by
        rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
        have hn' : (n.natAbs:ℤ) = -n := by omega
        rw [hn']; ring
      rwa [he]
  · have hchoices : n=21 ∨ n= -21 ∨ n=183 ∨ n= -183 ∨ n=1641 ∨ n= -1641 := by omega
    rcases hchoices with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num at hh hm ⊢ <;> omega

end LU.Squares.Sieve
