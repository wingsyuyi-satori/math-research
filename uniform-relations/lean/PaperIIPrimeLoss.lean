module

public import PaperIISeeds

@[expose] public section

namespace PaperII.Quota
open Finset Paths Columns
noncomputable section

variable {t u p e : ℕ}

theorem factor (ht : 0 < t) :
    ∏ p ∈ t.primeFactors, p^(t.factorization p) = t :=
  Nat.prod_factorization_pow_eq_self ht.ne'

theorem base_two (hp : p ∈ t.primeFactors) : 2 ≤ p^(t.factorization p) := by
  obtain ⟨h₁,h₂,_⟩ := prime_data hp
  exact h₁.two_le.trans (Nat.le_self_pow h₂.ne' _)

theorem exponent_limit (hu : t ≤ 2^u) (hp : p ∈ t.primeFactors) : t.factorization p ≤ u := by
  have h := (prime_data hp).1
  have ht := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))]
  apply (Nat.pow_le_pow_left h.two_le _).trans
  apply le_trans _ hu
  have h1 : p^t.factorization p ≤ ∏ r ∈ t.primeFactors, r^(t.factorization r) :=
    single_le_prod (fun r hr => le_trans (by decide) (base_two hr)) hp
  exact h1.trans_eq (factor ht)

theorem prime_limit (ht : 0 < t) (hu : t ≤ 2^u) : #t.primeFactors ≤ u := by
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))]
  apply le_trans _ hu
  have h : (∏ _p ∈ t.primeFactors, 2) ≤ ∏ p ∈ t.primeFactors, p^(t.factorization p) :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ hp => base_two hp)
  rw [prod_const,factor ht] at h
  exact h

/-- Elementary divisor estimate with an arbitrary splitting point 2^a. -/
theorem divisor_split (ht : 0 < t) (hu : t ≤ 2^u) (a : ℕ) :
    (tau₀ t)^a ≤ (u+1)^(a*2^a)*t := by
  let f := fun p : ℕ => if p < 2^a then (u+1)^a else 1
  have hx (p : ℕ) (hp : p ∈ t.primeFactors) :
      (t.factorization p+1)^a ≤ f p * p^t.factorization p := by
    unfold f
    split
    next h =>
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (exponent_limit hu hp) 1) a).trans
        (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) (base_two hp)))
    next h =>
      rw [one_mul]
      apply (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=t.factorization p))) a).trans
      rw [pow_right_comm]
      exact Nat.pow_le_pow_left (not_lt.mp h) _
  have hf : ∏ p ∈ t.primeFactors, f p ≤ (u+1)^(a*2^a) := by
    let S := t.primeFactors.filter (fun p => p < 2^a)
    have hc : #S ≤ 2^a := by
      rw [← card_range (2^a)]
      exact card_le_card (fun _ hp => mem_range.mpr (mem_filter.mp hp).2)
    unfold f
    rw [← prod_filter,prod_const,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hc)
  rw [tau₀,Nat.card_divisors ht.ne',← prod_pow]
  apply le_trans (prod_le_prod₀ (fun _ _ => Nat.zero_le _) hx)
  rw [prod_mul_distrib,factor ht]
  exact Nat.mul_le_mul_right _ hf

theorem divisor_log (ht : 0 < t) (hu : t ≤ 2^u) (a : ℕ) :
    (a:ℝ)*L (tau₀ t) ≤ (a:ℝ)*↑(2^a:ℕ)*L (u+1)+u := by
  have hn := tau_pos ht
  have hh := log_nat (by positivity) (divisor_split ht hu a)
  rw [log_mul (by positivity) ht,Nat.cast_pow,Nat.cast_pow,L,Real.logb_pow,Real.logb_pow] at hh
  push_cast at hh ⊢
  have he := log_nat ht hu
  rw [log_pow'] at he
  exact hh.trans (add_le_add_right he _)

end
end PaperII.Quota
