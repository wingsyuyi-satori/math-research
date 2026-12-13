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
# Uniform laws for pairs of square-zero elements

One freely reduced word must work simultaneously in all unital rings of the
indicated universe. The law at a complex root can vary from root to root.
The last assertion gives linear growth in the multiplicity when a law exists
at multiplicity one. No commutativity of the ambient ring is assumed.
-/

namespace Statement

open Polynomial
noncomputable section

/-- The first bit chooses the generator. The second bit is its positive sign. -/
abbrev Letters := List (Bool × Bool)

/-- Multiply the letters in order. The inverse of 1+t is 1-t when t² = 0. -/
def product {R : Type} [Ring R] (x y : R) (w : Letters) : R :=
  (w.map fun s =>
    let t := if s.1 then y else x
    if s.2 then 1 + t else 1 - t).prod

/-- Rationally split constraints, including repeated roots and zero. -/
def splitLaw : Prop :=
  ∀ S : List ℚ,
    (∃ w : Letters, w ≠ [] ∧ FreeGroup.IsReduced w ∧
      ∀ {R : Type} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        (S.map fun q => (q.den : R)*(x*y+y*x) - (q.num : R)).prod = 0 →
        product x y w = 1) ↔
    ∀ q ∈ S, |q| < 4

/-- The word on the left works in all rings at once. A word on the right
may depend on the complex root. -/
def polynomialLaw : Prop :=
  ∀ p : ℤ[X], p ≠ 0 → (
    (∃ w : Letters, w ≠ [] ∧ FreeGroup.IsReduced w ∧
      ∀ {R : Type} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        p.eval₂ (Int.castRingHom R) (x*y+y*x) = 0 → product x y w = 1) ↔
    ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 →
      ∃ w : Letters, w ≠ [] ∧ FreeGroup.IsReduced w ∧
        product !![0,0;z,0] (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℂ) w = 1)

/-- A nonempty reduced identity for all pairs with p(xy+yx) raised to m equal to zero. -/
def isLaw (p : ℤ[X]) (m : ℕ) (w : Letters) : Prop :=
  w ≠ [] ∧ FreeGroup.IsReduced w ∧
    ∀ {R : Type} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
      (p.eval₂ (Int.castRingHom R) (x*y+y*x))^m = 0 → product x y w = 1

/-- From a law at order one to optimal linear growth. -/
def lengthWindow : Prop :=
  ∀ p : ℤ[X], p ≠ 0 → p ≠ 1 → p ≠ -1 → (∃ w, isLaw p 1 w) →
    ∃ C₀ : ℕ, ∀ m : ℕ, 0 < m →
      (∀ w, isLaw p m w → m < 2*w.length) ∧
      (∃ w, isLaw p m w ∧ w.length ≤ C₀*m)

end
end Statement

/- These are the unproved questions. No proof imports this file. -/
theorem Audit.splitLaw : Statement.splitLaw := by sorry
theorem Audit.polynomialLaw : Statement.polynomialLaw := by sorry
theorem Audit.lengthWindow : Statement.lengthWindow := by sorry
