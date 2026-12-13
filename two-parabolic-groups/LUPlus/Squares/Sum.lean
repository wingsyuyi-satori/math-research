module

public import LUPlus.Squares.SumMiddle
public import LUPlus.Squares.SumCheck

@[expose] public section

/-!
# Exclusion of the sum-one branch for odd square parameters
-/

namespace LU.Squares

/-- No integral solution remains in the sum-one branch for large odd n. -/
theorem excludeSum (n e d : ℤ) (hn : 18000 ≤ |n|) (ho : n % 2 = 1)
    (he : 40 ≤ |e|)
    (hd : e * d * (n ^ 2 + (2 * n - 1) * (e - 1)) = -(n ^ 2) * (e - 1) ^ 2) : False := by
  obtain ⟨m, P, t, j, k, h⟩ := sumData_of_eq n e d hn ho he hd
  by_cases hb : 8 * |e| ≤ |n|
  · obtain ⟨hlo, hhi, hgap⟩ := h.outer_bounds hb
    exact h.exclude_outer hlo hhi hgap
  · obtain ⟨he', hj, hk⟩ := h.middle_bounds (lt_of_not_ge hb)
    exact h.exclude_middle he' hj hk

end LU.Squares
