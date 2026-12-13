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

/- These propositions use only mathlib. The audit supplies their proofs. -/

/-- Kim–Koberda convention, with the two matrices in SL₂(ℂ). -/
def Statement.kimKoberda : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    ¬ IsFreeGroup (Subgroup.closure
      ({⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩,
        ⟨!![1, (q : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩} :
        Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)))

/-- Rational convention used in the paper, with the two matrices in SL₂(ℚ). -/
def Statement.rational : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    ¬ IsFreeGroup (Subgroup.closure
      ({⟨!![1, 0; q, 1], by simp [Matrix.det_fin_two]⟩,
        ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩} :
        Set (Matrix.SpecialLinearGroup (Fin 2) ℚ)))

/-- The associated homomorphism from the free group has a nontrivial kernel. -/
def Statement.kernel : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    ∀ f : FreeGroup Bool →* Matrix.SpecialLinearGroup (Fin 2) ℚ,
      (f (FreeGroup.of false) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; q, 1] →
      (f (FreeGroup.of true) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] →
      ∃ g : FreeGroup Bool, g ≠ 1 ∧ f g = 1

/-- One parabolic generator. Only the two traces and the trace of
their product enter the arithmetic progression. -/
def Statement.oneParabolic : Prop :=
  ∀ X Y : Matrix.SpecialLinearGroup (Fin 2) ℚ, Y.val.trace = 2 →
    (Function.Injective (FreeGroup.lift (fun i : Bool => if i then Y else X)) ↔
      (X*Y).val.trace - X.val.trace ≠ 0 ∧
      ∀ n : ℤ, 2 ≤ |X.val.trace + n*((X*Y).val.trace - X.val.trace)|)

/-- The hyperbolic deformation in Yaari's question (3) at rational parameters. -/
def Statement.yaari : Prop :=
  ∀ q : ℚ,
    let X : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
      ⟨!![1+2*q,2;q,1],by simp [Matrix.det_fin_two]⟩
    let Y : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1,0;2,1],by simp [Matrix.det_fin_two]⟩
    Function.Injective (FreeGroup.lift (fun i : Bool => if i then Y else X)) ↔
      ∃ m : ℤ, q = 2*m

namespace Statement

open Polynomial
noncomputable section

/-- The first bit chooses the generator. The second bit is its positive sign. -/
abbrev Letters := List (Bool × Bool)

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

/-- The rational root criterion in the sign convention u² = -q. -/
def continuants : Prop :=
  ∀ (q : ℚ) (u : ℂ), u^2 = -(q : ℂ) →
    (|q| < 4 ↔ ∃ ns : List ℤ, (∀ n ∈ ns, n ≠ 0) ∧
      (ns.foldl (fun p n => (C n * (X * p.1) - p.2, p.1))
        ((1, 0) : ℤ[X] × ℤ[X])).1.eval₂ (Int.castRingHom ℂ) u = 0)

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

/-- True starts with the upper shear. A digit is a signed exponent. -/
def alternating (q : ℚ) : Bool → List ℤ → Matrix (Fin 2) (Fin 2) ℚ
  | _, [] => 1
  | b, n :: ns =>
    (if b then !![1,(n:ℚ);0,1] else !![1,0;(n:ℚ)*q,1]) * alternating q (!b) ns

/-- Both witnesses exist for every reduced positive input in the range.
The length bounds refer to the digit count, with no bound on digit size. -/
def atlas22 : Prop :=
  ∀ s t : ℕ, 0 < s → 0 < t → t ≤ 22 → s < 4*t → s.Coprime t →
    ∀ u : ℂ, u^2 = -((s:ℂ)/t) →
      ∃ z w : List ℤ, (∀ n ∈ z, n ≠ 0) ∧ z.length ≤ 51 ∧ z.length % 2 = 1 ∧
        (z.foldl (fun p n => (C n * (X * p.1) - p.2, p.1))
          ((1, 0) : ℤ[X] × ℤ[X])).1.eval₂ (Int.castRingHom ℂ) u = 0 ∧
        w ≠ [] ∧ (∀ n ∈ w, n ≠ 0) ∧ w.length ≤ 100 ∧ w.length % 2 = 0 ∧
        alternating (s/t) true w = 1

/-- Membership statements in the rational pair, independent of its presentation. -/
def matrices (q : ℚ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ) :=
  Subgroup.closure
    {⟨!![1, 0; q, 1], by simp [Matrix.det_fin_two]⟩,
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩}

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

/-- All 596 nonintegral inputs in the table have a strictly larger
upper translation subgroup than that generated by the unit shift. -/
def fractional22 : Prop :=
  ∀ s t : ℕ, 0 < s → 1 < t → t ≤ 22 → s < 4*t → s.Coprime t →
    ∃ x : ℚ, (∀ n : ℤ, x ≠ (n:ℚ)) ∧ shift x ∈ matrices (s/t)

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

/-- All 596 nonintegral inputs yield the prescribed reciprocal denominator. -/
def denominator22 : Prop :=
  ∀ s t : ℕ, 0 < s → 1 < t → t ≤ 22 → s < 4*t → s.Coprime t →
    shift (1 / (t:ℚ)) ∈ matrices (s/t)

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
