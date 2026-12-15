module

public import CoreClosure
public import SpecFullPlace

@[expose] public section

/-!
# The exact group and index from the real growth statement
-/

namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic Scale

def RealGrowth : Prop := ∀ q : ℚ, Least q → Seeds (loss (realRate (Γ q)))

theorem growth (hr : RealGrowth) : JointGrowth := by
  intro q h
  have hb := real_blocks h.bad.1.ne' (hr q h)
  exact ⟨hb,Spec.full_place h hb⟩

theorem reduced (hr : RealGrowth) (hs : Xu.Supply)
    {q : ℚ} (h0 : 0 < |q|) (hl : |q| < 4) :
    (Γ q : Set (SL ℚ)) = level q.num q.den ∧
      (Γ q).IsFiniteRelIndex (SL₂ (rationalsAt q.den)) ∧
      ((Γ q).relIndex (SL₂ (rationalsAt q.den)) : ℚ) = (q.num:ℚ)^2 *
        ∏ p ∈ q.num.natAbs.primeFactors, (1 - 1/(p:ℚ)^2) :=
  exact_group (growth hr) hs h0 hl

#print axioms growth
#print axioms reduced

end Route.Core
