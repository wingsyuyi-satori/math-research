module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Rat

@[expose] public section

/-!
# Rational freeness with a unipotent generator

The main assertion is the equivalence in `Statement.oneParabolic` for a marked
pair. We also give the even-integer criterion for Yaari's rational deformation.
The last three statements are necessary conditions on subgroups of arbitrary
rank. The opening statements record the classical rational conjecture in two
matrix conventions and as a kernel statement. They are consequences of the
growth argument and are included to fix the comparison with earlier work.
-/

namespace Statement

open Polynomial
noncomputable section

/-- Kim–Koberda convention, with the two matrices in SL₂(ℂ). -/
def kimKoberda : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    ¬ IsFreeGroup (Subgroup.closure
      ({⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩,
        ⟨!![1, (q : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩} :
        Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)))

/-- Rational convention used in the paper, with the two matrices in SL₂(ℚ). -/
def rational : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    ¬ IsFreeGroup (Subgroup.closure
      ({⟨!![1, 0; q, 1], by simp [Matrix.det_fin_two]⟩,
        ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩} :
        Set (Matrix.SpecialLinearGroup (Fin 2) ℚ)))

/-- The associated homomorphism from the free group has a nontrivial kernel. -/
def kernel : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    ∀ f : FreeGroup Bool →* Matrix.SpecialLinearGroup (Fin 2) ℚ,
      (f (FreeGroup.of false) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; q, 1] →
      (f (FreeGroup.of true) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] →
      ∃ g : FreeGroup Bool, g ≠ 1 ∧ f g = 1

/-- One parabolic generator. Only the two traces and the trace of
their product enter the arithmetic progression. -/
def oneParabolic : Prop :=
  ∀ X Y : Matrix.SpecialLinearGroup (Fin 2) ℚ, Y.val.trace = 2 →
    (Function.Injective (FreeGroup.lift (fun i : Bool => if i then Y else X)) ↔
      (X*Y).val.trace - X.val.trace ≠ 0 ∧
      ∀ n : ℤ, 2 ≤ |X.val.trace + n*((X*Y).val.trace - X.val.trace)|)

/-- The hyperbolic deformation in Yaari's question (3) at rational parameters. -/
def yaari : Prop :=
  ∀ q : ℚ,
    let X : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
      ⟨!![1+2*q,2;q,1],by simp [Matrix.det_fin_two]⟩
    let Y : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1,0;2,1],by simp [Matrix.det_fin_two]⟩
    Function.Injective (FreeGroup.lift (fun i : Bool => if i then Y else X)) ↔
      ∃ m : ℤ, q = 2*m

/-- In the usual topology on rational matrices, with no rank assumption. -/
def discreteFree : Prop :=
  ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ)), IsFreeGroup Γ →
    ∀ Y : Γ, Y.val.val.trace = 2 → Y ≠ 1 → DiscreteTopology Γ

/-- The finite-index free subgroup need not contain the given unipotent. -/
def discreteVirtuallyFree : Prop :=
  ∀ Γ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ), H ≤ Γ →
    H.IsFiniteRelIndex Γ → IsFreeGroup H →
    ∀ Y : Γ, Y.val.val.trace = 2 → Y ≠ 1 → DiscreteTopology Γ

/-- An invariant trace gap for each such pair in an abstract free group. -/
def cuspGap : Prop :=
  ∀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ), IsFreeGroup Γ →
    ∀ X Y : Γ, Y.val.val.trace = 2 →
    let c := (X.val * Y.val * X.val⁻¹ * Y.val⁻¹).val.trace - 2
    c = 0 ∨ 16 ≤ c

end
end Statement

/- These are the unproved questions. No proof imports this file. -/
theorem Audit.rational : Statement.rational := by sorry
theorem Audit.kimKoberda : Statement.kimKoberda := by sorry
theorem Audit.kernel : Statement.kernel := by sorry
theorem Audit.oneParabolic : Statement.oneParabolic := by sorry
theorem Audit.yaari : Statement.yaari := by sorry
theorem Audit.discreteFree : Statement.discreteFree := by sorry
theorem Audit.discreteVirtuallyFree : Statement.discreteVirtuallyFree := by sorry
theorem Audit.cuspGap : Statement.cuspGap := by sorry
