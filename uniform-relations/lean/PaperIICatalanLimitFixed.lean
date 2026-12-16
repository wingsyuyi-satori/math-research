module

public import PaperIICatalanLimitContinuous
public import PaperIICatalanLimitReturn
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace PaperII.CatalanLimit
noncomputable section


open Columns Filter Topology
variable {m : ℕ}

theorem fixed_order (hm : 2 ≤ m) :
    Tendsto (fun p : ℕ => Dval p m) (atTop ⊓ 𝓟 {p | Nat.Prime p})
      (𝓝 (((2*m).choose m:ℝ)/(m+1))) ∧
    Tendsto (fun p : ℕ => Dval p m ^ (1/((2*m:ℕ):ℝ))) (atTop ⊓ 𝓟 {p | Nat.Prime p})
      (𝓝 ((catalan m:ℝ) ^ (1/((2*m:ℕ):ℝ)))) ∧
    (catalan m:ℝ) ^ (1/((2*m:ℕ):ℝ)) < 2 := by
  have hh := at_primes hm
  refine ⟨by rwa [← closed],?_,below (by omega)⟩
  rw [count] at hh
  exact hh.rpow_const (.inr (by positivity))

theorem arbitrarily_large (N : ℕ) : ∃ p : ℕ, N ≤ p ∧ Nat.Prime p :=
  Nat.exists_infinite_primes _

end
end PaperII.CatalanLimit
