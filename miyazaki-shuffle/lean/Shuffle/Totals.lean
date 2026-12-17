import Shuffle.Profile
noncomputable section
namespace Shuffle
open Real

def goalAt (X Y W p : ℕ) : ℝ :=
   0.1527 * X.factorization p + 0.0605 * Y.factorization p - 0.309 * W.factorization p +
   (if p=2 then bonus W else 0) - (if p=3 then loss W else 0)

private theorem log_decomp {x : ℕ} {P : Finset ℕ} (h : x.primeFactors ⊆ P) :
    ∑ p ∈ P, (x.factorization p : ℝ) * log p = log x := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  symm
  refine Finset.sum_subset ?_ ?_
  · simpa only [Nat.support_factorization] using h
  · intro p _ hp
    rw [Finsupp.mem_support_iff,not_not] at hp
    simp [hp]

theorem exact_sum {P : Finset ℕ} {X Y W : ℕ}
    (hx : X.primeFactors ⊆ P) (hy : Y.primeFactors ⊆ P) (hw : W.primeFactors ⊆ P)
    (h2 : 2 ∈ P) (h3 : 3 ∈ P) :
    (∑ p ∈ P, goalAt X Y W p * log p) =
    0.1527*log X + 0.0605*log Y - 0.309*log W + bonus W*log 2 - loss W*log 3 := by
  have hb : (∑ p ∈ P, (if p=2 then bonus W else 0) * log p) = bonus W*log 2 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', h2, ite_true, Nat.cast_ofNat]
  have hl : (∑ p ∈ P, (if p=3 then loss W else 0) * log p) = loss W*log 3 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', h3, ite_true, Nat.cast_ofNat]
  simp only [goalAt, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hb, hl]
  simp only [mul_assoc, ← Finset.mul_sum, log_decomp hx, log_decomp hy, log_decomp hw]

theorem fee_regular (W : ℕ) :
    0.2405 + log 3 / 4 - 0.371 - bonus W*log 2 + loss W*log 3 < 0.162 := by
  unfold bonus loss
  split <;> linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

theorem fee_tiny (W : ℕ) :
    0.2331 + log 3 / 4 - 0.371 - bonus W*log 2 + loss W*log 3 < 0.155 := by
  linarith [fee_regular W]

end Shuffle
