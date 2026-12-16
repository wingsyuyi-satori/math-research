import SignedNL.Local
import SignedNL.Gamma
import SignedNL.FeeTable
import SignedNL.Reduction

/-! Conditional assembly. The specialized comparison below has no
fullness, perfect-power or classification hypothesis. It is the stage
between the six-root local calculation and the numerical argument. -/
namespace SignedNL
open Real

/-- A consequence sought from the cited spectral principle together
with the geometric admissibility of the tests in Section 4. -/
def SixRootComparison : Prop :=
  ∀ (a : Profile) (x : ℤ) (n : ℕ), 10000 ≤ x.natAbs → 5 ≤ n → Nat.Coprime n 6 →
    ∀ (score : ℕ → ℝ),
      (∀ p ∈ support x n, Test a n p (x.natAbs.factorization p)
        ((B x n).factorization p) (score p)) →
      (∑ p ∈ support x n, score p * log p) ≤
        archCost x n + a.cost (eulerMascheroniConstant + log (2*π))

theorem priced_of_comparison (comp : SixRootComparison) : PricedComparison := by
  intro s x n hx hn hf
  obtain ⟨len,cop⟩ := Mode.admissible hn
  let score (p : ℕ) := s.demand x n p - s.charge p
  have h := comp s.a x n hx len cop score
    (fun _ hp => local_estimate s hx hn hf (support_prime hp))
  exact ⟨score, h.trans (add_le_add le_rfl (s.a.cost_le gamma_pi)),fun _ _ => le_rfl⟩

theorem height_of_comparison (comp : SixRootComparison) : HeightBounds :=
  height_of_sum (summed_of_priced (priced_of_comparison comp))

theorem classification_of_comparison (bl : BennettLevin) (comp : SixRootComparison) :
    Classification :=
  classification_of_size bl (discrete_bounds (height_of_comparison comp))

#print axioms height_of_comparison
#print axioms classification_of_comparison
end SignedNL
