module

public import PaperIIPackedWeight
public import PaperIIPackedNumbers
public import PaperIISeeds

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Quota Columns

variable {s t e M b A B : ℕ}

theorem primes_ten (he : 0 < e) : (10^e : ℕ).primeFactors = {2,5} := by
  rw [Nat.primeFactors_pow _ he.ne',show (10:ℕ) = 2*5 by rfl,
    Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,
    (show Nat.Prime 5 by decide).primeFactors]
  rfl

theorem exponents (e : ℕ) :
    (10^e : ℕ).factorization 2 = e ∧ (10^e : ℕ).factorization 5 = e := by
  rw [Nat.factorization_pow,show (10:ℕ) = 2*5 by rfl,
    Nat.factorization_mul (by decide) (by decide)]
  simp [Nat.prime_two.factorization,(show Nat.Prime 5 by decide).factorization]

theorem tau_ten (he : 0 < e) : tau₀ (10^e) = (e+1)^2 := by
  rw [tau₀,Nat.card_divisors (by positivity),primes_ten he,Finset.prod_insert (by decide),
    Finset.prod_singleton,(exponents e).1,(exponents e).2,sq]

theorem exact_ten (he : 0 < e) (h₁ : size 2 e^128 < 2^768) (h₂ : size 5 e^128 < 2^768) :
    Dval (10^e) 64 =
      ((value 768 2 e 128 * value 768 5 e 128:ℕ):ℝ)/((10:ℕ)^128:ℕ) := by
  rw [product_formula (by positivity) (by decide),primes_ten he,Finset.prod_insert (by decide),
    Finset.prod_singleton,(exponents e).1,(exponents e).2,local_eq (M:=64) (d:=768) (by decide) h₁,
    local_eq (M:=64) (d:=768) (by decide) h₂,Nat.cast_mul,Nat.cast_pow,div_mul_div_comm,← mul_pow]
  rw [show ((2:ℕ):ℝ)*((5:ℕ):ℝ) = ((10:ℕ):ℝ) by norm_num]

theorem seed_exact (ht : 0 < t) (hm : 2 ≤ M) (hb : 0 < b) (hd : 0 < B)
    (h : Dval t M = (A:ℝ)/B)
    (hl : (b-1)^(2*M)*A < s^M*B) (hu : s^M*B ≤ b^(2*M)*A) : seed s t M = b := by
  have hp : (0:ℝ) < B := by positivity
  have he (a : ℕ) : ScaleOK s t M a ↔ 0 < a ∧ s^M*B ≤ a^(2*M)*A := by
    rw [ScaleOK,h,← mul_div_assoc,le_div_iff₀ hp]
    norm_cast
  have hh := seed_least s ht hm
  have hs := (he _).mp hh.1
  refine le_antisymm (hh.2 ((he b).mpr ⟨hb,hu⟩)) ?_
  by_contra! ha
  exact (not_le.mpr hl) (hs.2.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (show seed s t M ≤ b-1 by omega) _)))

end
end PaperII.Packed
