import Shuffle.Residue
import Shuffle.Totals

namespace Shuffle
variable {S L W n m e p : ℕ}

private theorem vanish {a b : ℕ} (co : a.Coprime b)
    (hp : Nat.Prime p) (hd : p ∣ a) : b.factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes co hd h)

private theorem ord_min {a k i : ℕ} (ha : 0 < a) (h : p ∈ (a^k).primeFactors)
    (hki : i ≤ k) : i ≤ (a^k).factorization p := by
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := hp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h)
  have h1 := (hp.dvd_iff_one_le_factorization ha.ne').mp hd
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact le_trans hki (Nat.le_mul_of_pos_right _ h1)

private theorem ord_even {a k : ℕ} (ha : 0 < a) (h : 4 ∣ a) :
    2*k ≤ (a^k).factorization 2 := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left k (order_two ha h)

theorem Case.local_short (t : Case S L W m n e) (hm : 9 ≤ m)
    (h : p ∈ (S^m).primeFactors) :
    AllowedX p ((S^m).factorization p) (goalAt (S^m) (L^n) W p) := by
  have hs : 0 < S := by have := t.s; omega
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := Nat.dvd_of_mem_primeFactors h
  have hd' := hp.dvd_of_dvd_pow hd
  have h0 := vanish ((t.slco.pow_left m).pow_right n) hp hd
  have h1 := vanish (t.swco.pow_left m) hp hd
  have low : (9:ℝ) ≤ ((S^m).factorization p : ℝ) := by exact_mod_cast ord_min hs h hm
  unfold goalAt
  rw [h0,h1]
  by_cases h2 : p=2
  · subst p
    have hu := ord_even (k := m) hs (t.residue.2.2.1 hd')
    have hh : (18:ℝ) ≤ ((S^m).factorization 2 : ℝ) := by
      exact_mod_cast (show 18 ≤ (S^m).factorization 2 by omega)
    simpa using short_two (W := W) hh
  by_cases h3 : p=3
  · subst p
    have nd : ¬3 ∣ W := fun hh => hp.ne_one (Nat.eq_one_of_dvd_coprimes t.swco hd' hh)
    simpa using short_three low nd
  simpa [h2,h3] using short_other low h2 h3

theorem Case.local_long (t : Case S L W m n e) (hn : 7 ≤ n)
    (h : p ∈ (L^n).primeFactors) :
    AllowedY p ((L^n).factorization p) (goalAt (S^m) (L^n) W p) := by
  have hl : 0 < L := by have := t.l; omega
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := Nat.dvd_of_mem_primeFactors h
  have hd' := hp.dvd_of_dvd_pow hd
  have h0 := vanish ((t.slco.symm.pow_left n).pow_right m) hp hd
  have h1 := vanish (t.lwco.pow_left n) hp hd
  have low : (7:ℝ) ≤ ((L^n).factorization p : ℝ) := by exact_mod_cast ord_min hl h hn
  unfold goalAt
  rw [h0,h1]
  by_cases h2 : p=2
  · subst p
    have hu := ord_even (k := n) hl (t.residue.2.2.2.1 hd')
    have hh : (14:ℝ) ≤ ((L^n).factorization 2 : ℝ) := by
      exact_mod_cast (show 14 ≤ (L^n).factorization 2 by omega)
    simpa using long_two hh (t.residue.2.2.2.2.2 hd')
  by_cases h3 : p=3
  · subst p
    have nd : ¬3 ∣ W := fun hh => hp.ne_one (Nat.eq_one_of_dvd_coprimes t.lwco hd' hh)
    simpa using long_three low nd
  simpa [h2,h3] using long_other low h2 h3

theorem Case.local_gap (t : Case S L W m n e) (h : p ∈ (W^e).primeFactors) :
    AllowedD p ((W^e).factorization p) (goalAt (S^m) (L^n) W p) := by
  have hw : 0 < W := by have := t.w; omega
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := hp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h)
  have h0 := vanish (t.swco.symm.pow_right m) hp hd
  have h1 := vanish (t.lwco.symm.pow_right n) hp hd
  have low : (1:ℝ) ≤ (W.factorization p : ℝ) := by
    exact_mod_cast (hp.dvd_iff_one_le_factorization hw.ne').mp hd
  have up : (W.factorization p : ℝ) ≤ ((W^e).factorization p : ℝ) := by
    have ht : W.factorization p ≤ (W^e).factorization p := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact Nat.le_mul_of_pos_left _ (by have := t.ee; omega)
    exact_mod_cast ht
  have h2 : p=2 → (2:ℝ) ≤ (W.factorization p : ℝ) := by
    rintro rfl
    exact_mod_cast order_two hw (t.residue.2.2.2.2.1 hd)
  have h3 : p=3 → 3 ∣ W := by rintro rfl; exact hd
  unfold goalAt
  rw [h0,h1]
  simpa using gap_allowed low up h2 h3

end Shuffle
