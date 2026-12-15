module

public import IVStatement

@[expose] public section

/-!
# Paper IV in terms of stabilizers and kernels of reduction

IVStatement defines both the column tests and the congruence subgroup condition.
The quotient may be the zero ring, including when the numerator is a unit.
-/

noncomputable section
namespace PaperIV.Statement

def StabilizerTheorem : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    let R := Subring.closure {(q.den : ℚ)⁻¹}
    pair 1 q = (gammaOne R q.num).map (includeSL R) ∧ indexFormula q (pair 1 q)

def CongruenceTheorem : Prop :=
  ∀ G : Subgroup SL,
    (realDenseUnipotent G ↔
      ∃ S : Set ℕ, S.Nonempty ∧ (∀ p ∈ S, Nat.Prime p) ∧ congruentOver G (integersAt S)) ∧
    ∀ S : Set ℕ, S.Nonempty → (∀ p ∈ S, Nat.Prime p) → congruentOver G (integersAt S) →
      S = unboundedPrimes G ∧ (Group.FG G ↔ S.Finite) ∧
      G.Commensurable (includeSL (integersAt S)).range ∧
      ∀ h : S.Finite, G.Commensurable (ambient (∏ p ∈ h.toFinset, p))

end PaperIV.Statement
