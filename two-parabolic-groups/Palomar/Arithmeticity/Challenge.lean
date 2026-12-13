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
# Arithmeticity tests and exact minima for neighboring squares

The first results concern translations and equivalent membership tests.
The last equivalence reduces one universal problem to a second universal
problem and leaves both sides open. Between these tests we give exact least
lengths and least polynomial degree for a signed family. The conclusions
are stated directly in terms of subgroups of rational matrices or digit lists.
No identification with a congruence subgroup is an assumption or conclusion.
-/

namespace Statement

open Polynomial
noncomputable section

/-- The rational normalization from the companion statement file. Placing
this proposition first preserves the names Lean gives the two determinant
proofs shared with matrices below. It is neither assumed nor a target here. -/
def rational : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    ¬ IsFreeGroup (Subgroup.closure
      ({⟨!![1, 0; q, 1], by simp [Matrix.det_fin_two]⟩,
        ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩} :
        Set (Matrix.SpecialLinearGroup (Fin 2) ℚ)))

/-- True starts with the upper shear. A digit is a signed exponent. -/
def alternating (q : ℚ) : Bool → List ℤ → Matrix (Fin 2) (Fin 2) ℚ
  | _, [] => 1
  | b, n :: ns =>
    (if b then !![1,(n:ℚ);0,1] else !![1,0;(n:ℚ)*q,1]) * alternating q (!b) ns

/-- Membership statements in the rational pair, independent of its presentation. -/
def matrices (q : ℚ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ) :=
  Subgroup.closure
    {⟨!![1, 0; q, 1], by simp [Matrix.det_fin_two]⟩,
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩}

/-- The upper unipotent matrix with upper-right entry x. -/
def shift (x : ℚ) : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- A fractional translation for an infinite family, using either parity. -/
def squareTranslation : Prop :=
  ∀ n : ℤ, n ≠ 0 →
    shift (1 / (n:ℚ)) ∈ matrices (((n:ℚ)-1)^2 / (n:ℚ)^2)

/-- Once a solution of the two linear equations is chosen, the matrix
on the right has integer entries and the same membership answer. -/
def integralTarget : Prop :=
  ∀ s t c d a : ℤ, t ≠ 0 → 1 + s*c = t*d → c - 1 - d = t*a →
    (shift (1 / (t:ℚ)) ∈ matrices (s/t) ↔
      ∃ g ∈ matrices (s/t), g.val = !![1+(s:ℚ)*a,1+d;(s:ℚ)*(c-d),1+(s:ℚ)*c])

/-- Denominator lifting for every reduced, signed, nonintegral input. -/
def denominatorLifting : Prop :=
  ∀ (s : ℤ) (t : ℕ), s ≠ 0 → 1 < t → s.natAbs.Coprime t →
    ((∃ x : ℚ, (∀ n : ℤ, x ≠ (n:ℚ)) ∧ shift x ∈ matrices (s/t)) ↔
      shift (1 / (t:ℚ)) ∈ matrices (s/t))

/-- Membership of the two elementary families over the localization. -/
def allShifts : Prop :=
  ∀ (s : ℤ) (t : ℕ), s ≠ 0 → 1 < t → s.natAbs.Coprime t →
    (∃ x : ℚ, (∀ n : ℤ, x ≠ (n:ℚ)) ∧ shift x ∈ matrices (s/t)) →
    ∀ (a : ℤ) (k : ℕ), shift ((a:ℚ)/(t:ℚ)^k) ∈ matrices (s/t) ∧
      ⟨!![1,0;(s:ℚ)*a/(t:ℚ)^k,1], by simp [Matrix.det_fin_two]⟩ ∈ matrices (s/t)

/-- Existence of the integral target and equivalence with a fractional shift. -/
def prescribedTarget : Prop :=
  ∀ (s : ℤ) (t : ℕ), s ≠ 0 → 1 < t → s.natAbs.Coprime t →
    ∃ c d a : ℤ, 1+s*c=(t:ℤ)*d ∧ c-1-d=(t:ℤ)*a ∧
      ((∃ x : ℚ, (∀ n : ℤ, x ≠ (n:ℚ)) ∧ shift x ∈ matrices (s/t)) ↔
        ∃ g ∈ matrices (s/t), g.val = !![1+(s:ℚ)*a,1+d;(s:ℚ)*(c-d),1+(s:ℚ)*c])

/-- Terminal and preceding rational continuants, read from a reversed list. -/
def backward (q : ℚ) : List ℤ → ℚ × ℚ
  | [] => (1, 0)
  | n :: ns =>
    let p := backward q ns
    ((if ns.length % 2 = 0 then (n:ℚ) else (n:ℚ)*q) * p.1 + p.2, p.1)

/-- The inner value is prescribed exactly, with both endpoint tests. -/
def innerSpectrum : Prop :=
  ∀ q x : ℚ, q ≠ 0 →
    ((∃ ns : List ℤ, (∀ n ∈ ns, n ≠ 0) ∧ ns.length % 2 = 1 ∧ 5 ≤ ns.length ∧
      (backward q ns.reverse).1 = 0 ∧ (backward q ns.reverse).2 = 1 ∧
      (backward q ns.tail.dropLast.reverse).1 = x) ↔
    |q| < 4 ∧ shift x ∈ matrices q)

/-- One even continuant value suffices for any admissible exponent k. -/
def exactEven : Prop :=
  ∀ s t k : ℕ, 0 < s → 1 < t → s.Coprime t → 0 < k → s ∣ t^k - 1 →
    ((∃ x : ℚ, (∀ n : ℤ, x ≠ (n:ℚ)) ∧ shift x ∈ matrices (s/t)) ↔
      ∃ ns : List ℤ, (∀ n ∈ ns, n ≠ 0) ∧ 2 ≤ ns.length ∧ ns.length % 2 = 0 ∧
        (backward (s/t) ns.reverse).1 = 1/(t:ℚ)^k)

/-- The least number of syllables of a nonintegral upper translation.
Both starting generators, all signs and all nonzero integer exponents are allowed. -/
def shortestShift : Prop :=
  ∀ (n : ℤ), 1 < |n| → ∀ q : ℚ,
    (q = ((n:ℚ)-1)^2/(n:ℚ)^2 ∨ q = -(((n:ℚ)-1)^2/(n:ℚ)^2)) →
    IsLeast {k : ℕ | ∃ (b : Bool) (w : List ℤ) (x : ℚ),
      (∀ a ∈ w, a ≠ 0) ∧ w.length = k ∧ (∀ a : ℤ, x ≠ (a:ℚ)) ∧
      alternating q b w = !![1,x;0,1]}
      (if n % 2 = 0 ∨ n = 3 ∨ n = 5 then 5 else 7)

/-- Least length of a continuant zero, over lists of both parities.
The sign of n determines which of the two neighboring squares occurs. -/
def shortestZero : Prop :=
  ∀ (n : ℤ), 1 < |n| → ∀ q : ℚ,
    (q = ((n:ℚ)-1)^2/(n:ℚ)^2 ∨ q = -(((n:ℚ)-1)^2/(n:ℚ)^2)) →
    IsLeast {k : ℕ | ∃ w : List ℤ, (∀ a ∈ w, a ≠ 0) ∧ w.length = k ∧
      (backward q w.reverse).1 = 0}
      (if n = 2 then 2 else if n = 3 ∨ n = 4 then 3 else
        if n%2 = 0 ∨ n = -3 ∨ n = 5 then 5 else 7)

/-- Least actual degree of a generalized Chebyshev polynomial with root u. -/
def shortestDegree : Prop :=
  ∀ (n : ℤ), 1 < |n| → ∀ q : ℚ,
    (q = ((n:ℚ)-1)^2/(n:ℚ)^2 ∨ q = -(((n:ℚ)-1)^2/(n:ℚ)^2)) →
    ∀ u : ℂ, u^2 = -(q : ℂ) →
    IsLeast {k : ℕ | ∃ w : List ℤ, (∀ a ∈ w, a ≠ 0) ∧
      (let p := (w.foldl (fun v a => (C a * (X * v.1) - v.2, v.1))
        ((1, 0) : ℤ[X] × ℤ[X])).1
       p.natDegree = k ∧ p.eval₂ (Int.castRingHom ℂ) u = 0)}
      (if n = 2 then 2 else if n = 3 ∨ n = 4 then 3 else
        if n%2 = 0 ∨ n = -3 ∨ n = 5 then 5 else 7)

/-- A global equivalence, with one explicit parabolic per reduced input
in the upper half of the interval. Neither side is assumed true. -/
def parabolicReduction : Prop :=
  (∀ (s : ℤ) (t : ℕ), 1 < t → s.natAbs.Coprime t → 0 < s.natAbs → s.natAbs < 4*t →
    shift (1/(t:ℚ)) ∈ matrices ((s:ℚ)/t)) ↔
  ∀ s t : ℕ, 1 < t → s.Coprime t → 2*t < s → s < 4*t →
    let q := (s:ℚ)/t
    let x := 1/(t.minFac:ℚ)
    ∃ g ∈ matrices q, g.val = !![1+q*x,-q*x^2;q,1-q*x]

end
end Statement

/- These are the unproved questions. No proof imports this file. -/
theorem Audit.squareTranslation : Statement.squareTranslation := by sorry
theorem Audit.integralTarget : Statement.integralTarget := by sorry
theorem Audit.denominatorLifting : Statement.denominatorLifting := by sorry
theorem Audit.allShifts : Statement.allShifts := by sorry
theorem Audit.prescribedTarget : Statement.prescribedTarget := by sorry
theorem Audit.innerSpectrum : Statement.innerSpectrum := by sorry
theorem Audit.exactEven : Statement.exactEven := by sorry
theorem Audit.shortestShift : Statement.shortestShift := by sorry
theorem Audit.shortestZero : Statement.shortestZero := by sorry
theorem Audit.shortestDegree : Statement.shortestDegree := by sorry
theorem Audit.parabolicReduction : Statement.parabolicReduction := by sorry
