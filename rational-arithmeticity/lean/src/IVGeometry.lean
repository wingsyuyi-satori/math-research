module

public import GrowthFinish
public import FlatResult

@[expose] public section

/-!
# Paper IV. Closing the geometric argument

No structural, spectral or group-growth hypothesis is an input.
Only the number-theoretic theorem on shifted primes remains here.
-/

namespace Route.PaperIV

open Claim.IV Claim.Greenberg LU.Arithmetic

theorem real_growth : Core.RealGrowth := Growth.real_growth Flat.real_estimate

theorem joint_growth : Core.JointGrowth := Core.growth real_growth

theorem of_prime_supply (hs : Xu.Supply)
    {q : ℚ} (h0 : 0 < |q|) (hl : |q| < 4) :
    (Γ q : Set (SL ℚ)) = level q.num q.den ∧
      (Γ q).IsFiniteRelIndex (SL₂ (rationalsAt q.den)) ∧
      ((Γ q).relIndex (SL₂ (rationalsAt q.den)) : ℚ) = (q.num:ℚ)^2 *
        ∏ p ∈ q.num.natAbs.primeFactors, (1 - 1/(p:ℚ)^2) :=
  Core.exact_group joint_growth hs h0 hl

#print axioms Flat.real_estimate
#print axioms real_growth
#print axioms joint_growth
#print axioms of_prime_supply

end Route.PaperIV
