module

public import Statement
public import LUPlus.Relative.Matrices
public import LUPlus.Parabolic.Separation

public section

namespace Audit
open LU

/-- The two matrix conventions and the free-group kernel follow afresh. -/
theorem rational : Statement.rational := LU.Relative.rational_matrices
theorem kimKoberda : Statement.kimKoberda := LU.Relative.kim_koberda
theorem kernel : Statement.kernel := LU.Relative.explicit_kernel

theorem oneParabolic : Statement.oneParabolic := LU.Parabolic.criterion

theorem yaari : Statement.yaari := by
  intro q
  let X : SL2Q := ⟨!![1+2*q,2;q,1],by simp [Matrix.det_fin_two]⟩
  have he : X = LU.Parabolic.deformation q := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [X, LU.Parabolic.deformation]
  change LU.Parabolic.Marked X (LU.Parabolic.lower 2) ↔ _
  rw [he]
  exact LU.Parabolic.yaari q

theorem discreteFree : Statement.discreteFree := by
  intro Γ h Y hy hn
  exact LU.Parabolic.discrete_of_free Y hy hn

theorem discreteVirtuallyFree : Statement.discreteVirtuallyFree := by
  intro Γ H h hidx hfree Y hy hn
  exact LU.Parabolic.discrete_of_virtually_free h Y hy hn

theorem cuspGap : Statement.cuspGap := by
  intro Γ h X Y hy
  exact LU.Parabolic.commutator_gap X Y hy

end Audit
