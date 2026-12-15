module

public import IVGeometry
public import XU078

@[expose] public section

/-!
# Paper IV. Exact rational arithmeticity and its index

This file uses the proved smooth-shifted-prime theorem in the same
Lean environment as the geometric argument. No external proposition
is supplied as a hypothesis of the result.
-/

namespace PaperIV

open Claim.IV

theorem supply_statement : Route.Xu.Supply = Erdos821.SmoothShiftedPrimeSupply := rfl

theorem prime_supply : Route.Xu.Supply := Erdos821.Final.supply

theorem exact_group (q : ℚ) (h0 : 0 < |q|) (h4 : |q| < 4) :
    (Γ q : Set (SL ℚ)) = level q.num q.den ∧
      (Γ q).IsFiniteRelIndex (SL₂ (rationalsAt q.den)) ∧
      ((Γ q).relIndex (SL₂ (rationalsAt q.den)) : ℚ) = (q.num:ℚ)^2 *
        ∏ p ∈ q.num.natAbs.primeFactors, (1 - 1/(p:ℚ)^2) :=
  Route.PaperIV.of_prime_supply prime_supply h0 h4

theorem interval : Claim.IV.Interval := fun q h0 h4 => (exact_group q h0 h4).2.1

#print axioms Erdos821.Final.supply
#print axioms supply_statement
#print axioms prime_supply
#print axioms exact_group
#print axioms interval

end PaperIV
