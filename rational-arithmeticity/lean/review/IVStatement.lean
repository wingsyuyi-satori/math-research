module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs

@[expose] public section

/-!
# Independent statements of the two theorems of Paper IV

Only Mathlib is imported. IVMatch proves the coordinate statements.
The column tests in coordinates and over the quotient ring share the same index.
-/

noncomputable section
namespace PaperIV.Statement

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℚ
abbrev M := Matrix (Fin 2) (Fin 2) ℚ

def upper (x : ℚ) : SL := ⟨!![1,x;0,1], by simp [Matrix.det_fin_two]⟩
def lower (y : ℚ) : SL := ⟨!![1,0;y,1], by simp [Matrix.det_fin_two]⟩
def pair (x y : ℚ) : Subgroup SL := Subgroup.closure {upper x, lower y}

def ambient (t : ℕ) : Subgroup SL :=
  let R := Subring.closure {(t : ℚ)⁻¹}
  (Matrix.SpecialLinearGroup.map (n := Fin 2) R.subtype).range

/-- The first column is e₁ modulo the numerator in the localized ring. -/
def fixesColumn (q : ℚ) (g : SL) : Prop :=
  g ∈ ambient q.den ∧ ∀ i : Fin 2, ∃ z ∈ Subring.closure {(q.den : ℚ)⁻¹},
    g.val i 0 - (1 : M) i 0 = (q.num : ℚ) * z

/-- Literal containment and a finite coset space, with its cardinality. -/
def indexFormula (q : ℚ) (H : Subgroup SL) : Prop :=
  let A := ambient q.den
  H ≤ A ∧ Finite (A ⧸ H.subgroupOf A) ∧
    (Nat.card (A ⧸ H.subgroupOf A) : ℚ) =
      (q.num : ℚ)^2 * ∏ p ∈ q.num.natAbs.primeFactors, (1 - 1 / (p : ℚ)^2)

def TheoremA : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    (∀ g : SL, g ∈ pair 1 q ↔ fixesColumn q g) ∧ indexFormula q (pair 1 q)

/-- Every prime factor of the reduced denominator belongs to S. -/
def allowed (S : Set ℕ) (x : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x.den → p ∈ S

/-- In the P-basis every matrix is S-integral and a whole principal
congruence subgroup is present at one positive level m. -/
def arithmetic (G : Subgroup SL) (S : Set ℕ) : Prop :=
  S.Nonempty ∧ (∀ p ∈ S, Nat.Prime p) ∧
  ∃ P : M, P.det ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧
    (∀ g ∈ G, ∀ i j, allowed S ((P⁻¹ * g.val * P) i j)) ∧
    (∀ g : SL, (∀ i j, ∃ x : ℚ, allowed S x ∧
       (P⁻¹ * g.val * P - 1) i j = (m : ℚ) * x) → g ∈ G)

def realDenseUnipotent (G : Subgroup SL) : Prop :=
  Dense ((Matrix.SpecialLinearGroup.map (n := Fin 2) (Rat.castHom ℝ)) '' (G : Set SL)) ∧
    ∃ u ∈ G, u ≠ 1 ∧ IsNilpotent (u.val - 1)

def unboundedPrimes (G : Subgroup SL) : Set ℕ :=
  {p | p.Prime ∧ ∀ B : ℚ, ∃ g ∈ G, ∃ i j, B < padicNorm p (g.val i j)}

def TheoremB : Prop :=
  ∀ G : Subgroup SL,
    (realDenseUnipotent G ↔ ∃ S : Set ℕ, arithmetic G S) ∧
    ∀ S : Set ℕ, arithmetic G S →
      S = unboundedPrimes G ∧ (Group.FG G ↔ S.Finite) ∧
      ∀ h : S.Finite, G.Commensurable (ambient (∏ p ∈ h.toFinset, p))

abbrev GroupOver (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

def includeSL (R : Subring ℚ) : GroupOver R →* SL :=
  Matrix.SpecialLinearGroup.map R.subtype

def residue (R : Subring ℚ) (s : ℤ) := Ideal.span ({(s : R)} : Set R)

def reduction (R : Subring ℚ) (s : ℤ) : GroupOver R →* GroupOver (R ⧸ residue R s) :=
  Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk _)

def gammaOne (R : Subring ℚ) (s : ℤ) : Subgroup (GroupOver R) :=
  (MulAction.stabilizer (GroupOver (R ⧸ residue R s))
    (Pi.single (0 : Fin 2) 1 : Fin 2 → R ⧸ residue R s)).comap (reduction R s)

def integersAt (S : Set ℕ) : Subring ℚ :=
  Subring.closure ((fun p : ℕ => (p : ℚ)⁻¹) '' S)

/-- The conjugated subgroup is the image of an actual subgroup over R
containing the kernel of reduction at one positive integral level. -/
def congruentOver (G : Subgroup SL) (R : Subring ℚ) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℚ, ∃ H : Subgroup (GroupOver R),
    (∃ m : ℕ, 0 < m ∧ (reduction R m).ker ≤ H) ∧
    ∀ g : SL, g ∈ G ↔ ∃ x ∈ H, (includeSL R x).val = P.val⁻¹ * g.val * P.val

end PaperIV.Statement
