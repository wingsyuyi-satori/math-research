module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import XUCommon

@[expose] public section

-- Source module Erdos821.Blueprint.Analytic
section
/-! Planning interfaces for §§3–4. These declarations are deliberately not an
acceptance artifact: lemma proofs are placeholders, definitions are complete.
All divisions in analytic quantities take place in ℝ or ℂ. -/

open scoped BigOperators ContDiff
open Filter MeasureTheory

namespace Erdos821.Blueprint.Analytic

noncomputable section
attribute [local instance] Classical.propDecidable

def L (x : ℝ) : ℝ := Real.log x
def T (x : ℝ) : ℝ := Real.log (L x)
def W (x : ℝ) : ℝ := Real.exp (Real.sqrt (L x))
def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
def mellin (n t : ℝ) : ℂ := Complex.exp (Complex.I * t * Real.log n)
def rough (y : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → y < (p : ℝ)

def dp (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, c n * mellin n t

def sqNorm (s : Finset ℕ) (c : ℕ → ℂ) : ℝ := ∑ n ∈ s, ‖c n‖ ^ 2

structure Geometry where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  c₀ : ℝ
  C₀ : ℝ
  vmin : ℝ
  vmax : ℝ
  q : ℝ
  ell : ℕ
  ordered : 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < 0.47
  positive : 0 < c₀ ∧ 0 < C₀ ∧ 0 < vmin ∧ vmin ≤ vmax
  damping : 0 < q ∧ q < 1
  marks : 1 ≤ ell

structure PrimeGroups where
  size : ℕ
  primes : Fin size → Finset ℕ
  small : Finset (Fin size)
  prime : ∀ g p, p ∈ primes g → p.Prime
  disjoint : ∀ g h, g ≠ h → Disjoint (primes g) (primes h)

def PrimeGroups.big (G : PrimeGroups) : Finset (Fin G.size) := Finset.univ \ G.small
def mass (G : PrimeGroups) (g : Fin G.size) : ℝ := ∑ p ∈ G.primes g, 1 / (p : ℝ)
def mu (G : PrimeGroups) (g : Fin G.size) (p : ℕ) : ℝ := 1 / (mass G g * p)

def Admissible (P : Geometry) (x : ℝ) (G : PrimeGroups) : Prop :=
  (P.c₀ * T x ≤ G.small.card ∧ (G.small.card : ℝ) ≤ P.C₀ * T x) ∧
  (P.c₀ * T x ≤ G.big.card ∧ (G.big.card : ℝ) ≤ P.C₀ * T x) ∧
  (∀ g, P.vmin ≤ mass G g ∧ mass G g ≤ P.vmax) ∧
  (∀ g p, p ∈ G.primes g →
    if g ∈ G.small then Real.exp (L x ^ P.a) ≤ p ∧ (p : ℝ) ≤ Real.exp (L x ^ P.b)
    else Real.exp (L x ^ P.c) ≤ p ∧ (p : ℝ) ≤ Real.exp (L x ^ P.d)) ∧
  (∀ g, g ∈ G.big → ∃ lo hi : ℝ, ∀ p : ℕ,
    p ∈ G.primes g ↔ p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi)

abbrev Label (G : PrimeGroups) (g : Fin G.size) := {p : ℕ // p ∈ G.primes g}
abbrev Tuple (G : PrimeGroups) (k : Fin G.size → ℕ) := ∀ g, Fin (k g) → Label G g

def product (G : PrimeGroups) (k : Fin G.size → ℕ) (z : Tuple G k) : ℕ :=
  ∏ g, ∏ j, (z g j).val

def tupleWeight (G : PrimeGroups) (k : Fin G.size → ℕ) (z : Tuple G k) : ℝ :=
  ∏ g, ∏ j, mu G g (z g j).val

def expect (G : PrimeGroups) (k : Fin G.size → ℕ) (f : Tuple G k → ℂ) : ℂ :=
  ∑ z, (tupleWeight G k z : ℂ) * f z

def tupleNorm (G : PrimeGroups) (k : Fin G.size → ℕ) (f : Tuple G k → ℂ) : ℝ :=
  Real.sqrt (∑ z, tupleWeight G k z * ‖f z‖ ^ 2)

def rho (G : PrimeGroups) (k : Fin G.size → ℕ) (n : ℕ) : ℝ :=
  ∑ z, if product G k z = n then tupleWeight G k z else 0

def collapse (G : PrimeGroups) (k : Fin G.size → ℕ)
    (f : Tuple G k → ℂ) (n : ℕ) : ℂ :=
  expect G k (fun z => if product G k z = n then f z else 0)

def bigSlots (G : PrimeGroups) (k : Fin G.size → ℕ) (m : ℕ) : Prop :=
  (∑ g, k g) > 0 ∧ ∀ g, k g ≤ m ∧ (g ∈ G.small → k g = 0)

abbrev CharacterIndex (Q : ℕ) := (r : Fin Q) × DirichletCharacter ℂ (r.val + 1)

def primitiveCharacters (Q : ℕ) : Finset (CharacterIndex Q) :=
  Finset.univ.filter fun χ => χ.2.IsPrimitive

def charValue {Q : ℕ} (χ : CharacterIndex Q) (n : ℕ) : ℂ := χ.2 (n : ZMod (χ.1.val + 1))

def cell (h : ℝ) (n : ℕ) : ℤ := ⌊Real.log n / h⌋
def cellMass (G : PrimeGroups) (k : Fin G.size → ℕ) (h : ℝ) (j : ℤ) : ℝ :=
  ∑ z, if cell h (product G k z) = j then tupleWeight G k z else 0

def cellKernel (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ) (h ξ : ℝ)
    (D X : ℕ) : ℂ :=
  if cell h D = cell h X ∧ ξ ≤ cellMass G k h (cell h X) then
    (cellMass G k h (cell h X) : ℂ)⁻¹ *
      ∑ χ ∈ primitiveCharacters Q, star (charValue χ D) * charValue χ X
  else 0

/-- §3, eq. ideal-product-atom, including all zero-probability fibers. -/
abbrev product_atom_bound_statement : Prop :=
  ∀ (P : Geometry) (m : ℕ),
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ k, bigSlots G k m → ∀ n : ℕ, 0 < n →
      rho G k n ≤ L x ^
        (P.C₀ * (Real.log (Nat.factorial m) + m * Real.log (max 1 P.vmin⁻¹))) / n
/-- §3, eq. ideal-collapse; tests retain their ordered tuple dependence. -/
abbrev collapse_l2_statement : Prop :=
  ∀ (G : PrimeGroups) (k : Fin G.size → ℕ)
    (f : Tuple G k → ℂ) (s : Finset ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hρ : ∀ n ∈ s, rho G k n ≤ R),
    sqNorm s (collapse G k f) ≤ R * (tupleNorm G k f) ^ 2
/-- §3, Lemma integer bilinear estimate. Origins N and M are unrestricted. -/
abbrev integer_bilinear_statement : Prop :=
  ∀ (C : ℝ) (hC : 0 < C),
    ∃ K : ℝ, 0 < K ∧ ∀ (U V N M α β : ℝ) (u : ℤ) (r : ℕ)
      (s t : Finset ℤ) (a b : ℤ → ℂ),
      1 ≤ U → 1 ≤ V → 1 ≤ r → Nat.Coprime u.natAbs r →
      α = (u : ℝ) / r + β → |β| ≤ (r : ℝ) ^ (-2 : ℤ) →
      (∀ n ∈ s, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ N + C * U) →
      (∀ n ∈ t, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ M + C * V) →
      ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * e (α * n * v)‖ ≤
        K * Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) * Real.sqrt (∑ v ∈ t, ‖b v‖ ^ 2) *
          Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r)))
abbrev cell_kernel_sup_statement : Prop :=
  ∀ (G : PrimeGroups) (k : Fin G.size → ℕ)
    (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ) (D X : ℕ),
    ‖cellKernel G k Q h ξ D X‖ ≤ (Q : ℝ) ^ 2 / ξ
def comparisonError (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ α ζ : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ) : ℂ :=
  expect G b fun XB => expect G a fun XA =>
    star (f XB) * g XA *
      (mellin (product G a XA * product G b XB) ζ * e (α * product G a XA * product G b XB) -
      expect G a fun DA => expect G b fun DB =>
        cellKernel G a Q h ξ (product G a DA) (product G a XA) *
        cellKernel G b Q h ξ (product G b DB) (product G b XB) *
        mellin (product G a DA * product G b DB) ζ * e (α * product G a DA * product G b DB))

/-- §3 comparison kernel; Q is rounded down, h and ξ are exact real powers. -/
abbrev comparison_kernel_statement : Prop :=
  ∀ (P : Geometry) (m : ℕ) (A C₄ : ℝ)
    (hA : 0 < A) (hC₄ : 0 ≤ C₄),
    ∃ qexp hexp ξexp : ℝ, 0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
        ∀ a b, bigSlots G a m → bigSlots G b m →
        ∀ (α ζ : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ),
        |ζ| ≤ L x ^ C₄ →
        ‖comparisonError G a b ⌊L x ^ qexp⌋₊ (L x ^ (-hexp))
            (L x ^ (-ξexp)) α ζ f g‖ ≤ L x ^ (-A) * tupleNorm G b f * tupleNorm G a g
/-- §3 Hoeffding fraction; cast BEFORE division, and require feasible cardinalities. -/
abbrev hoeffding_fraction_statement : Prop :=
  ∀ (M m ell j : ℕ) (hml : m + ell ≤ M)
    (hmj : m ≤ j) (hje : j + ell ≤ M),
    (Nat.choose (M - m - ell) (j - m) : ℝ) / Nat.choose M j =
      ((Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell) /
        Nat.descFactorial M (m + ell)
abbrev hoeffding_fraction_bound_statement : Prop :=
  ∀ (M m ell j : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell)
    (hM : (m + ell) * (m + ell - 1) ≤ M) (hj : j ≤ M),
    ((Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell) /
      Nat.descFactorial M (m + ell) ≤ 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell
-- `inclusion_exclusion` is proved in `Erdos821/Leaves/`.

def omegaGroup (G : PrimeGroups) (g : Fin G.size) (n : ℕ) : ℕ :=
  ((G.primes g).filter fun p => p ∣ n).card
def omega (G : PrimeGroups) (n : ℕ) : ℕ := ∑ g, omegaGroup G g n

def groupFreePart (G : PrimeGroups) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors \ (Finset.univ.biUnion G.primes), p ^ n.factorization p

def markWeight (G : PrimeGroups) (q : ℝ) (t : Fin G.size → ℕ) (n : ℕ) : ℝ :=
  q ^ ((omega G n : ℤ) - ∑ g, (t g : ℤ)) *
    ∏ g, (Nat.descFactorial (omegaGroup G g n) (t g) : ℝ) / mass G g ^ t g

def admissibleMarks (G : PrimeGroups) (t : Fin G.size → ℕ)
    (n : ℕ) (z : Tuple G t) : Prop :=
  ∀ g, Function.Injective (z g) ∧ ∀ j, (z g j).val ∣ n

def weightedMarks (G : PrimeGroups) (q : ℝ) (t : Fin G.size → ℕ)
    (b : Tuple G t → ℂ) (n : ℕ) : ℂ :=
  (q ^ ((omega G n : ℤ) - ∑ g, (t g : ℤ)) * ∏ g, (mass G g)⁻¹ ^ t g : ℝ) *
    ∑ z, if admissibleMarks G t n z then b z else 0

-- `mark_sup` is proved in `Erdos821/Leaves/`.

structure Endpoint where
  alpha : ℕ → ℂ
  residual : ℕ → ℂ
  modulus : ℕ
  positive : 0 < modulus
  chi : DirichletCharacter ℂ modulus
  sigma₀ : ℝ
  sigma₁ : ℝ
  lo : ℝ
  hi : ℝ

def endpoint (G : PrimeGroups) (x : ℝ) (E : Endpoint) (n : ℕ) : ℂ :=
  let N := groupFreePart G n
  ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 N,
    if m * p * r = N ∧ E.lo ≤ p ∧ (p : ℝ) ≤ E.hi ∧ rough (W x) p then
      E.alpha m * E.chi (m : ZMod E.modulus) * mellin m E.sigma₀ *
        mellin p E.sigma₁ * E.residual r else 0

def EndpointBound (x C τ η : ℝ) (E : Endpoint) : Prop :=
  0 < τ ∧ τ < η ∧ η < 1 / 4 ∧
  (∀ n, ‖E.alpha n‖ ≤ L x ^ C ∧ ‖E.residual n‖ ≤ L x ^ C) ∧
  (∀ n, E.alpha n ≠ 0 → rough (W x) n) ∧
  (E.modulus : ℝ) ≤ L x ^ C ∧ |E.sigma₀| ≤ L x ^ C ∧ |E.sigma₁| ≤ L x ^ C ∧
  x ^ τ ≤ E.lo ∧ E.lo ≤ E.hi ∧ E.hi ≤ x ^ η

def discrepancy (x B : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ (lo hi u : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r),
    1 ≤ lo → lo ≤ hi → hi ≤ x ^ (2 : ℕ) → 1 ≤ r → (r : ℝ) ≤ L x ^ B →
    |u| ≤ L x ^ B →
    ‖∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
      a n * χ (n : ZMod r) * mellin n u / (n : ℂ)‖ ≤ L x ^ (-B)

def CutoffBound (x C lo hi : ℝ) (Ψ : ℝ → ℂ) (bounds : ℕ → ℝ) : Prop :=
  ContDiff ℝ ∞ Ψ ∧ Function.support Ψ ⊆ Set.Icc lo hi ∧
  ∀ j y, ‖iteratedDeriv j Ψ y‖ ≤ bounds j * L x ^ (C * (j + 1))

def shiftCorrelation (P : Geometry) (G : PrimeGroups) (x Z a₁ a₂ : ℝ)
    (k : ℤ) (F H : Endpoint) (Ψ : ℝ → ℂ) (lo hi : ℝ) : ℂ :=
  ∑ z ∈ Finset.Icc ⌈lo * Z⌉₊ ⌊hi * Z⌋₊,
    if 0 < z ∧ 0 < (z : ℤ) + k then
      Ψ (z / Z) / (z : ℂ) * mellin z a₁ * mellin ((z : ℤ) + k) a₂ *
      star (endpoint G x F z) * endpoint G x H ((z : ℤ) + k).toNat *
      markWeight G P.q (fun _ => P.ell) z *
      markWeight G P.q (fun _ => P.ell) ((z : ℤ) + k).toNat else 0

abbrev lifted_shift_statement : Prop :=
  ∀ (P : Geometry) (D C τ η lo hi : ℝ) (bounds : ℕ → ℝ)
    (hD : 0 < D) (hC : 0 < C) (hI : 0 < lo ∧ lo < hi),
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x in atTop,
      ∀ (G : PrimeGroups) (F H : Endpoint) (k : ℤ) (Z a₁ a₂ : ℝ) (Ψ : ℝ → ℂ),
      Admissible P x G → EndpointBound x C τ η F → EndpointBound x C τ η H →
      k ≠ 0 → |(k : ℝ)| ≤ L x ^ C → x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
      |a₁| ≤ L x ^ C → |a₂| ≤ L x ^ C → CutoffBound x C lo hi Ψ bounds →
      discrepancy x B F.alpha →
      ‖shiftCorrelation P G x Z a₁ a₂ k F H Ψ lo hi‖ ≤ K * L x ^ (-D)
def primePolynomial (s : Finset ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  dp s (fun p => b p / (p : ℂ)) t
def occupied (s : Finset ℕ) (b : ℕ → ℂ) (threshold Tmax : ℝ) : Set ℤ :=
  {j | ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ (j : ℝ) + 1 ∧
    |t| ≤ Tmax ∧ threshold < ‖primePolynomial s b t‖}

-- `exceptional_times` is proved in `Erdos821/P5/ExceptionalTheorem.lean`.

/-- §4 sparse residual estimate with quantitative slack in cardinality and length. -/
abbrev sparse_residual_statement : Prop :=
  ∃ K Y₀ : ℝ, 0 < K ∧ 1 < Y₀ ∧
    ∀ (Y U A : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (E : Finset ℤ),
      Y₀ ≤ Y → Y ^ (0.6 : ℝ) ≤ U → U ≤ Y → 0 ≤ A →
      (∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) →
      sqNorm s c ≤ A / U → (E.card : ℝ) ≤ Y ^ (0.05 : ℝ) →
      (∀ j ∈ E, |(j : ℝ)| ≤ Y) →
      ∑ j ∈ E, ⨆ t : Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖dp s c t‖ ^ 2 ≤
        K * A * Real.log (2 * Y)
/-- §4 long rough-integer polynomial. The variable n ranges over integers, not primes. -/
abbrev long_rough_polynomial_statement : Prop :=
  ∀ (τ η C A : ℝ) (hτ : 0 < τ) (hη : η < 1 / 4)
    (hC : 0 < C) (hA : 0 < A),
    ∃ B₀ K : ℝ, 0 < B₀ ∧ 0 < K ∧ ∀ᶠ x in atTop,
      ∀ (P lo hi σ t : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r),
      x ^ τ / 2 ≤ P → P ≤ x ^ η → P ≤ lo → lo ≤ hi → hi ≤ 2 * P →
      1 ≤ r → (r : ℝ) ≤ L x ^ C → |σ| ≤ L x ^ C →
      L x ^ B₀ ≤ |t| → |t + σ| ≤ x ^ (2 : ℕ) →
      ‖∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough (W x)),
        χ (n : ZMod r) * mellin n (t + σ) / (n : ℂ)‖ ≤ K * L x ^ (-A)
end
end Erdos821.Blueprint.Analytic

end

-- Source module Erdos821.Blueprint.Classical
section
/-! Package P1. Each proposition spells out the needed uniformity. -/
noncomputable section
open scoped BigOperators ContDiff
open Filter MeasureTheory
attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint
open Analytic

def primesUpTo (y : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
def sieveProduct (y : ℝ) : ℝ := ∏ p ∈ primesUpTo y, (1 - (p : ℝ)⁻¹)
def shiftedSieveProduct (y : ℝ) : ℝ :=
  ∏ p ∈ (primesUpTo y).erase 2, (1 - ((p : ℝ) - 1)⁻¹)
def li (y : ℝ) : ℝ := ∫ t : ℝ in (2 : ℝ)..y, (Real.log t)⁻¹

def PrimeProgressions : Prop :=
  ∀ A C : ℝ, 0 < A → 0 < C → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ y : ℝ in atTop, ∀ r a : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log y ^ C →
      Nat.Coprime a r →
      |(((primesUpTo y).filter (fun p => p % r = a % r)).card : ℝ) -
          li y / (Nat.totient r : ℝ)| ≤ K * y * Real.log y ^ (-A)

def MertensEstimates : Prop :=
  (∃ K : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ primesUpTo y, (p : ℝ)⁻¹) - Real.log (Real.log y)| ≤ K) ∧
  Tendsto (fun y : ℝ => Real.log y * sieveProduct y) atTop
    (nhds (Real.exp (-Real.eulerMascheroniConstant)))

def HarmonicCharacters : Prop :=
  ∀ c C B A : ℝ, 0 < c → 0 < C → 0 < B → 0 < A →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (lo hi t : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r),
        Real.exp (L x ^ c) ≤ lo → lo ≤ hi → hi ≤ x ^ C →
        1 ≤ r → (r : ℝ) ≤ L x ^ B → χ ≠ 1 → |t| ≤ L x ^ B →
        ‖∑ p ∈ ((Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime),
          χ (p : ZMod r) * mellin p t / (p : ℂ)‖ ≤ K * L x ^ (-A)

def DivisorMoments : Prop :=
  ∀ k : ℕ, ∃ C K : ℝ, 0 < K ∧ ∀ Y : ℝ, 1 ≤ Y →
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ k / n) ≤
      K * Real.log (2 * Y) ^ C ∧
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ k) ≤
      K * Y * Real.log (2 * Y) ^ C

def MeanSquares : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (Y : ℕ) (a : ℕ → ℂ) (lo hi : ℝ), lo ≤ hi →
    (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      K * (hi - lo + Y * Real.log (2 * Y)) * sqNorm (Finset.Icc 1 Y) a ∧
    ∀ E : Finset ℝ, (∀ t ∈ E, lo ≤ t ∧ t ≤ hi) →
      (∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) →
      (∑ t ∈ E, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
        K * (hi - lo + 1 + Y * Real.log (2 * Y)) * Real.log (2 * Y) ^ 2 *
          sqNorm (Finset.Icc 1 Y) a

/-- Logarithmic loss in the available OAI large sieve is harmless here. -/
def MultiplicativeLargeSieve : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (N R : ℕ) (a : ℕ → ℂ),
    (∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) / Nat.totient (r.val + 1) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (r.val + 1))).filter
        DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod (r.val + 1))‖ ^ 2) ≤
      K * (N + 1 + (R : ℝ) ^ 2 * Real.log (2 * R)) * sqNorm (Finset.Icc 1 N) a

def DerivativeTests : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ (lo hi lam : ℝ) (j : ℤ) (f : ℝ → ℝ),
    lo ≤ hi → 0 < lam → lam ≤ 1 / 2 → DifferentiableOn ℝ f (Set.Icc lo hi) →
    (MonotoneOn (deriv f) (Set.Icc lo hi) ∨ AntitoneOn (deriv f) (Set.Icc lo hi)) →
    (∀ y ∈ Set.Icc lo hi, j + lam ≤ deriv f y ∧ deriv f y ≤ j + 1 - lam) →
    ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, e (f n)‖ ≤ K / lam) ∧
  (∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ (lo hi lam : ℝ) (f : ℝ → ℝ),
    lo ≤ hi → 0 < lam → ContDiffOn ℝ 2 f (Set.Icc lo hi) →
    (∀ y ∈ Set.Icc lo hi, lam ≤ |iteratedDeriv 2 f y| ∧
      |iteratedDeriv 2 f y| ≤ C * lam) →
    ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, e (f n)‖ ≤
      K * ((hi - lo + 1) * Real.sqrt lam + (Real.sqrt lam)⁻¹))

/-- A Fourier coefficient measure is an explicit factorization, not an abstract oracle.
The derivatives can grow by a fixed power per order; the frequency cutoff is fixed
before the requested saving A. -/
def FourierSeparation : Prop :=
  ∀ b : ℕ, ∀ C R : ℝ, 0 < C → 0 < R → ∀ bounds : ℕ → ℝ,
    (∀ j, 0 ≤ bounds j) → ∃ C' K : ℝ, C < C' ∧ 0 < K ∧
      ∀ A : ℝ, 0 < A → ∃ KA : ℝ, 0 < KA ∧
      ∀ᶠ x : ℝ in atTop, ∀ F : (Fin b → ℝ) → ℂ,
        ContDiff ℝ ∞ F → Function.support F ⊆ Metric.closedBall 0 R →
        (∀ j y, ‖iteratedFDeriv ℝ j F y‖ ≤ bounds j * L x ^ (C * (j + 1))) →
        ∃ a : (Fin b → ℝ) → ℂ,
          Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ L x ^ K ∧
          (∀ y, F y = ∫ ξ, a ξ * e (∑ i, ξ i * y i)) ∧
          (∫ ξ in {ξ : Fin b → ℝ | L x ^ C' < ‖ξ‖}, ‖a ξ‖) ≤ KA * L x ^ (-A)

structure ClassicalInputs : Prop where
  progressions : PrimeProgressions
  mertens : MertensEstimates
  harmonic : HarmonicCharacters
  divisors : DivisorMoments
  means : MeanSquares
  largeSieve : MultiplicativeLargeSieve
  derivatives : DerivativeTests
  separation : FourierSeparation

-- `classical_inputs` is proved in `Erdos821/P1/ClassicalInputs.lean`.

end Erdos821.Blueprint

end
end

-- Source module Erdos821.Blueprint.Candidate
section
/-! P7: geometric slot lists, their literal coefficient and uniform candidate bounds. -/
noncomputable section
open scoped BigOperators ContDiff
open Filter
attribute [local instance] Classical.propDecidable
namespace Erdos821.Blueprint
open Analytic

structure BandData where
  geometry : Geometry
  groups : ℝ → PrimeGroups
  r₀ : ℕ
  c₁ : ℝ
  c₂ : ℝ
  s' : ℝ
  ratio : ℝ
  last : ℝ → ℕ

namespace BandData
variable (D : BandData)
def scale (x : ℝ) (j : ℕ) : ℝ := D.s' * L x / D.ratio ^ j
def band (x : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x j)⌉₊
    ⌊Real.exp (D.c₂ * D.scale x j)⌋₊).filter Nat.Prime

def Valid : Prop :=
  1 ≤ D.r₀ ∧ 0 < D.c₁ ∧ D.c₁ < D.c₂ ∧ 0 < D.s' ∧
  1 < D.ratio ∧ D.c₂ * D.s' < 1 / 4 ∧
  ((D.r₀ : ℝ) - 1) * D.c₁ / D.ratio ≥ D.c₂ + 1 ∧
  Tendsto D.last atTop atTop ∧
  ∃ cmin cmax : ℝ, 0 < cmin ∧ 0 < cmax ∧ ∀ᶠ x : ℝ in atTop,
    Admissible D.geometry x (D.groups x) ∧
    cmin * T x ≤ D.scale x (D.last x) ∧ D.scale x (D.last x) ≤ cmax * T x ∧
    (∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j → Disjoint (D.band x i) (D.band x j)) ∧
    (∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g))

abbrev Slot (x : ℝ) := Fin (D.last x + 1) × Fin D.r₀

def slotValues (x : ℝ) (jstar : ℕ) (s : D.Slot x) : Finset ℕ :=
  let lo := Real.exp (D.c₁ * D.scale x s.1.val)
  let hi := Real.exp (D.c₂ * D.scale x s.1.val)
  if s.1.val = jstar ∧ s.2.val = 0 then
    (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough (W x))
  else D.band x s.1.val

abbrev SlotValue (x : ℝ) (jstar : ℕ) (s : D.Slot x) :=
  {v : ℕ // v ∈ D.slotValues x jstar s}
abbrev Lists (x : ℝ) (jstar : ℕ) := (s : D.Slot x) → D.SlotValue x jstar s

def listProduct {x : ℝ} {jstar : ℕ} (z : D.Lists x jstar) : ℕ := ∏ s, (z s).val
def aQ (x : ℝ) (jstar v : ℕ) : ℝ :=
  ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ *
    (Finset.univ.filter (fun z : D.Lists x jstar => D.listProduct z = v)).card

def weight (x : ℝ) (jstar u : ℕ) : ℝ :=
  D.aQ x jstar (groupFreePart (D.groups x) u) *
    markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u

def harmonicQ (x : ℝ) (jstar : ℕ) : ℝ :=
  ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ *
    ∏ s : D.Slot x, ∑ v ∈ D.slotValues x jstar s, (v : ℝ)⁻¹

def harmonicP (x : ℝ) : ℝ := ∑' r : ℕ,
  if 0 < r ∧ groupFreePart (D.groups x) r = 1 then
    markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) r / r
  else 0
end BandData

structure CandidateData where
  bands : BandData
  j₀ : ℕ
  prefixLen : ℕ
  micro : ℕ
  theta : ℝ
  psi : ℝ → ℝ

namespace CandidateData
variable (C : CandidateData)
def Geometry (δ : ℝ) : Prop :=
  C.bands.Valid ∧ C.bands.c₁ = 1 ∧ C.bands.c₂ = 6 / 5 ∧ C.bands.ratio = 2 ∧
  C.bands.s' = 1 / ((C.bands.r₀ : ℝ) * (C.bands.c₁ + C.bands.c₂)) ∧
  C.bands.c₂ * C.bands.s' < δ ∧
  (∀ᶠ x : ℝ in atTop,
    20 * T x ≤ C.bands.c₁ * C.bands.scale x (C.bands.last x) ∧
    C.bands.c₁ * C.bands.scale x (C.bands.last x + 1) < 20 * T x) ∧
  C.prefixLen < C.j₀ ∧
  2 * C.bands.r₀ * C.bands.c₂ * C.bands.s' / 2 ^ (C.prefixLen + 1) <
    (C.bands.c₂ - C.bands.c₁) * C.bands.s' / 24 ∧
  C.bands.geometry.q = 1 / 2 ∧ C.bands.geometry.ell = 1 ∧
  C.bands.geometry.a = 1 / 10 ∧ C.bands.geometry.b = 1 / 5 ∧
  C.bands.geometry.c = 3 / 10 ∧ C.bands.geometry.d = 2 / 5 ∧
  C.micro ≤ C.j₀ ∧ C.bands.c₂ * C.bands.s' / 2 ^ C.micro < C.theta ∧
  C.theta < 2 * C.bands.c₁ * C.bands.s' / 2 ^ C.micro ∧
  10 * C.theta ≤ 1 / 20 ∧
  2 * C.bands.r₀ * C.bands.c₂ * C.bands.s' / 2 ^ C.micro ≤ 1 / 25 ∧
  ContDiff ℝ ∞ C.psi ∧ Function.support C.psi ⊆ Set.Icc 1 2 ∧
  (∀ y, 0 ≤ C.psi y) ∧
  (∃ a b c : ℝ, 1 < a ∧ a < b ∧ b < 2 ∧ 0 < c ∧
    ∀ y ∈ Set.Icc a b, c ≤ C.psi y)

def weighted (x : ℝ) (jstar u : ℕ) : ℝ := C.bands.weight x jstar u * C.psi (u / x)
def mass (x : ℝ) (jstar : ℕ) : ℝ := ∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊, C.weighted x jstar u
def primeMass (x : ℝ) (jstar : ℕ) : ℝ :=
  ∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => Nat.Prime (2 * u + 1)), C.weighted x jstar u

def Bounds (δ : ℝ) : Prop :=
  ∃ K CA cmin cmax : ℝ, 0 < K ∧ 0 < cmin ∧ 0 < cmax ∧
    ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
      x * L x ^ (-CA) ≤ C.mass x jstar ∧
      cmin * (x / L x) * C.bands.harmonicQ x jstar * C.bands.harmonicP x ≤ C.mass x jstar ∧
      C.mass x jstar ≤ cmax * (x / L x) * C.bands.harmonicQ x jstar * C.bands.harmonicP x ∧
      (∀ u : ℕ, 0 ≤ C.weighted x jstar u) ∧
      (∀ u : ℕ, C.weighted x jstar u ≤ Real.exp (K * Real.sqrt (L x))) ∧
      (∀ u : ℕ, C.weighted x jstar u ≠ 0 → x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x ∧
        ∀ p : ℕ, p.Prime → p ∣ u → L x ^ (20 : ℕ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ^ δ)

def remainder (x : ℝ) (jstar d : ℕ) : ℝ :=
  (∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1), C.weighted x jstar u) -
    C.mass x jstar / (Nat.totient d : ℝ)

def TypeI : Prop :=
  ∀ θ D : ℝ, θ < 1 / 2 → 0 < D →
    ∀ jstar : ℕ, C.j₀ ≤ jstar → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
        |C.remainder x jstar d|) ≤
        K * (x * L x ^ (-D) + C.mass x jstar * L x ^ (-18 : ℝ))
end CandidateData

/-- P7 geometry is chosen before the gap, rough slot, accuracy and proxy precision. -/
abbrev candidate_geometry_statement : Prop :=
  ∀ (_hc : ClassicalInputs) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 4),
    ∃ C : CandidateData, C.Geometry δ
abbrev candidate_bounds_statement : Prop :=
  ∀ (_hc : ClassicalInputs) (δ : ℝ) (C : CandidateData)
    (_hC : C.Geometry δ),
    C.Bounds δ
abbrev candidate_typeI_statement : Prop :=
  ∀ (_hc : ClassicalInputs) (δ : ℝ) (C : CandidateData)
    (_hC : C.Geometry δ) (_hb : C.Bounds δ),
    C.TypeI
end Erdos821.Blueprint

end
end

-- Source module Erdos821.Blueprint.Graph
section
/-! Exact finite data and leaf contracts for §2 of Weighted dilation graphs.
Most theorem proofs are deferred; integrated proofs are audited in Audit.lean. -/

noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint.Graph

/-- §1 logarithmic scales. -/
def L (x : ℝ) : ℝ := Real.log x
def T (x : ℝ) : ℝ := Real.log (L x)
def W (x : ℝ) : ℝ := Real.exp (Real.sqrt (L x))
def phase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
def imaginaryPower (n : ℕ) (ζ : ℝ) : ℂ := Complex.exp (ζ * Real.log n * Complex.I)

structure FixedData where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  c₀ : ℝ
  C₀ : ℝ
  vMin : ℝ
  vMax : ℝ
  q : ℝ
  ell : ℕ
  a_pos : 0 < a
  ab : a < b
  bc : b < c
  cd : c < d
  d_lt : d < (47 : ℝ) / 100
  c₀_pos : 0 < c₀
  C₀_pos : 0 < C₀
  vMin_pos : 0 < vMin
  vMax_pos : 0 < vMax
  q_pos : 0 < q
  q_lt : q < 1
  ell_pos : 1 ≤ ell

/-- def:prime-groups. Small and big groups are separated by a Boolean flag. -/
structure PrimeGroups where
  count : ℕ
  primes : Fin count → Finset ℕ
  big : Fin count → Bool
  prime : ∀ g p, p ∈ primes g → Nat.Prime p
  disjoint : ∀ g h, g ≠ h → Disjoint (primes g) (primes h)

namespace PrimeGroups
variable (P : PrimeGroups)
abbrev Group := Fin P.count
abbrev Prime (g : P.Group) := {p : ℕ // p ∈ P.primes g}
def smallGroups : Finset P.Group := Finset.univ.filter (fun g => P.big g = false)
def bigGroups : Finset P.Group := Finset.univ.filter (fun g => P.big g = true)
def allPrimes : Finset ℕ := Finset.univ.biUnion P.primes
def V (g : P.Group) : ℝ := ∑ p ∈ P.primes g, (p : ℝ)⁻¹
def mu (g : P.Group) (p : P.Prime g) : ℝ := (P.V g * p.val)⁻¹
def omegaGroup (g : P.Group) (n : ℤ) : ℕ := (P.primes g |>.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
def omega (n : ℤ) : ℕ := ∑ g, P.omegaGroup g n

def Admissible (F : FixedData) (x : ℝ) : Prop :=
  F.c₀ * T x ≤ (P.smallGroups.card : ℝ) ∧
  (P.smallGroups.card : ℝ) ≤ F.C₀ * T x ∧
  F.c₀ * T x ≤ (P.bigGroups.card : ℝ) ∧
  (P.bigGroups.card : ℝ) ≤ F.C₀ * T x ∧
  (∀ g, F.vMin ≤ P.V g ∧ P.V g ≤ F.vMax) ∧
  (∀ g p, p ∈ P.primes g →
    if P.big g then Real.exp ((L x) ^ F.c) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((L x) ^ F.d)
    else Real.exp ((L x) ^ F.a) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((L x) ^ F.b))

abbrev Labels (M : ℕ) := (g : P.Group) → Fin M → P.Prime g
abbrev BigGroup := {g : P.Group // P.big g = true}
abbrev BigLabels (M : ℕ) := (g : P.BigGroup) → Fin M → P.Prime g.val
abbrev Aux (J : ℕ) := (g : P.Group) → Fin J → P.Prime g
abbrev BigAux (J : ℕ) := (g : P.BigGroup) → Fin J → P.Prime g.val
abbrev Permutations (M : ℕ) := P.Group → Equiv.Perm (Fin M)
abbrev BigPermutations (M : ℕ) := P.BigGroup → Equiv.Perm (Fin M)

def restrictBig {M : ℕ} (a : P.Labels M) : P.BigLabels M := fun g => a g.val

def physical (M : ℕ) (n : ℤ) (a : P.Labels M) : Prop :=
  ∀ g, Function.Injective (a g) ∧ ∀ i, ((a g i).val : ℤ) ∣ n

def markMass (M : ℕ) : ℝ := ∏ g, (P.V g) ^ (-(M : ℤ))
def idealMass {M : ℕ} (a : P.BigLabels M) : ℝ := ∏ g, ∏ i, P.mu g.val (a g i)

def act {M : ℕ} (π : P.Permutations M) (a : P.Labels M) : P.Labels M :=
  fun g i => a g (π g i)
def actBig {M : ℕ} (π : P.BigPermutations M) (a : P.BigLabels M) : P.BigLabels M :=
  fun g i => a g (π g i)
end PrimeGroups

/-- Patterns and coefficients; K has only big-label arguments. -/
structure Pattern (P : PrimeGroups) (J ell m : ℕ) where
  changed : P.Group → Finset (Fin J)
  small : ∀ g, P.big g = false → changed g = ∅
  bound : ∀ g, (changed g).card ≤ m
  coefficient : P.BigLabels (J + ell) → P.BigLabels (J + ell) → P.BigAux J → ℂ
  coefficient_aux_ext : ∀ a b u v,
    (∀ g i, i ∈ changed g.val → u g i = v g i) → coefficient a b u = coefficient a b v

namespace Pattern
variable {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
def slot (_ν : Pattern P J ell m) (i : Fin J) : Fin (J + ell) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right J ell)⟩
def shared (g : P.Group) (i : Fin (J + ell)) : Prop :=
  ∃ j : Fin J, ν.slot j = i ∧ j ∉ ν.changed g
def t (g : P.Group) : ℕ := ell + (ν.changed g).card

def D (a : P.Labels (J + ell)) (u : P.Aux J) : ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val

def DBig (a : P.BigLabels (J + ell)) (u : P.BigAux J) : ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g.val then (u g i).val else (a g (ν.slot i)).val

def compatible (a b : P.Labels (J + ell)) : Prop :=
  ∀ g i, ν.shared g i → a g i = b g i

def matchesBig (a b : P.BigLabels (J + ell)) : Prop :=
  ∀ g i, ν.shared g.val i → a g i = b g i

def ban (a b : P.Labels (J + ell)) (u : P.Aux J) : Prop :=
  ∀ g i, i ∈ ν.changed g → ∀ j, u g i ≠ a g j ∧ u g i ≠ b g j

def auxMass (_ν : Pattern P J ell m) (u : P.Aux J) : ℝ := ∏ g, ∏ i, P.mu g (u g i)
def bigAuxMass (_ν : Pattern P J ell m) (u : P.BigAux J) : ℝ := ∏ g, ∏ i, P.mu g.val (u g i)
def freshMass (b : P.BigLabels (J + ell)) : ℝ :=
  ∏ g, ∏ i, if ν.shared g.val i then 1 else P.mu g.val (b g i)
def physicalTargetMass : ℝ := ∏ g, (P.V g) ^ (-(ν.t g : ℤ))
end Pattern

/-- Finite family; supremum is a finite maximum including zero. -/
structure Model (F : FixedData) (P : PrimeGroups) (J m : ℕ) where
  patternCount : ℕ
  pattern : Fin patternCount → Pattern P J F.ell m
  k : ℤ
  zeta : ℝ

namespace Model
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)
abbrev Labels (_A : Model F P J m) := P.Labels (J + F.ell)
abbrev BigLabels (_A : Model F P J m) := P.BigLabels (J + F.ell)
abbrev State := ℤ × A.Labels

/-- def:ideal-operator, before both symmetrizing projections. -/
def idealRaw (θ : ℝ) (a b : A.BigLabels) : ℂ :=
  ∑ v, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b then
      ((A.pattern v).bigAuxMass u * (A.pattern v).freshMass b : ℝ) *
      (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
      phase (θ * (A.pattern v).DBig a u)
    else 0

def idealKernel (θ : ℝ) (a b : A.BigLabels) : ℂ :=
  ((Fintype.card (P.BigPermutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.BigPermutations (J + F.ell), ∑ τ : P.BigPermutations (J + F.ell),
      A.idealRaw θ (P.actBig π a) (P.actBig τ b)

def damping (_A : Model F P J m) (n : ℤ) : ℝ := F.q ^ (((P.omega n : ℝ) - (J + F.ell) * P.count) / 2)

/-- def:physical-operator. Unused auxiliary coordinates integrate to one. -/
def physicalRaw (absolute : Bool) (z z' : A.State) : ℂ :=
  if P.physical (J + F.ell) z.1 z.2 ∧ P.physical (J + F.ell) z'.1 z'.2 then
    ∑ v, ∑ u : P.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
        let c := (A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
          (fun g => u g.val) * imaginaryPower ((A.pattern v).D z.2 u) A.zeta
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping z.1 * A.damping z'.1 : ℝ) * (if absolute then (‖c‖ : ℂ) else c)
      else 0
  else 0

def physicalKernel (absolute : Bool) (z z' : A.State) : ℂ :=
  ((Fintype.card (P.Permutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      A.physicalRaw absolute (z.1, P.act π z.2) (z'.1, P.act τ z'.2)

def stateMass (z : A.State) : ℝ :=
  if P.physical (J + F.ell) z.1 z.2 then P.markMass (J + F.ell) else 0

-- The maximum does not require a nonempty label space when evaluated via `sSup`.
def patternMass : ℝ := ∑ v, sSup (Set.range (fun (z : A.BigLabels × A.BigLabels × P.BigAux J) =>
  ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
end Model

/-- Finite integer dyad: integer n satisfies X ≤ n < 2X exactly. -/
def dyad (X : ℝ) : Finset ℤ := Finset.Ico ⌈X⌉ ⌈2 * X⌉
def R (x : ℝ) : ℕ := ⌈(L x) ^ ((52 : ℝ) / 100)⌉₊
def N (x : ℝ) : ℕ := 2 * R x

def kernelComp {α : Type*} (K H : α → α → ℂ) (a b : α) : ℂ := ∑' z, K a z * H z b

def kernelPower {α : Type*} (K : α → α → ℂ) : ℕ → α → α → ℂ
  | 0, a, b => if a = b then 1 else 0
  | n + 1, a, b => kernelComp K (kernelPower K n) a b

namespace Model
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)
def adjointKernel (a b : A.State) : ℂ := star (A.physicalKernel false b a)
def rootMoment (r : ℕ) (n : ℤ) : ℝ :=
  (∑ a : A.Labels, ∑ b : A.Labels, (A.stateMass (n, a) : ℂ) *
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) r (n, a) (n, b)).re

def averageMoment (x X : ℝ) : ℝ :=
  ((dyad X).card : ℝ)⁻¹ * ∑ n ∈ dyad X, A.rootMoment (R x) n

/-- Finite-support functions suffice since I contains finitely many mark lists. -/
def pair (s t : Finset A.State) (f g : A.State → ℂ) : ℂ :=
  ∑ a ∈ s, ∑ b ∈ t, (A.stateMass a : ℂ) * star (f a) * A.physicalKernel false a b * g b

def normSq (s : Finset A.State) (f : A.State → ℂ) : ℝ :=
  ∑ z ∈ s, A.stateMass z * ‖f z‖ ^ 2
end Model

namespace PrimeGroups
variable (P : PrimeGroups)
abbrev GroupPrime := {p : ℕ // p ∈ P.allPrimes}
abbrev Residues := (p : P.GroupPrime) → Fin p.val

def pathFactor (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ) : ℝ :=
  ∏ p ∈ P.allPrimes, ∏ i : Fin (n + 1),
    if p ∈ active i then (if (p : ℤ) ∣ z + h i then 1 else 0)
    else if (p : ℤ) ∣ z + h i then q i else 1

def residuePathFactor (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (y : P.Residues) : ℝ :=
  ∏ p : P.GroupPrime, ∏ i : Fin (n + 1),
    if p.val ∈ active i then (if (p.val : ℤ) ∣ (y p).val + h i then 1 else 0)
    else if (p.val : ℤ) ∣ (y p).val + h i then q i else 1

def residueExpectation (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) : ℝ :=
  (Fintype.card P.Residues : ℝ)⁻¹ * ∑ y : P.Residues, P.residuePathFactor n q h active y
end PrimeGroups

def visitQ (q : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 ∨ i.val = n then Real.sqrt q else q

/-- Dual finite-support formulation of the L² norm, valid also for countable states.
K already includes target integration. Positive masses are the inner-product measure. -/
def NormBound {α : Type*} (mass : α → ℝ) (K : α → α → ℂ) (C : ℝ) : Prop :=
  ∀ (s t : Finset α) (f g : α → ℂ),
    ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
      C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)

/-- eq:lifespan-baseline and its tilted label weights. -/
def eta (F : FixedData) (n : ℕ) (i : Fin (n + 1)) : ℝ := 1 - visitQ F.q n i
def baselinePrime (F : FixedData) (n p : ℕ) : ℝ :=
  1 - (p : ℝ)⁻¹ * ∑ i : Fin (n + 1), eta F n i

def tiltedMu (F : FixedData) (P : PrimeGroups) (n : ℕ) (g : P.Group) (p : P.Prime g) : ℝ :=
  (P.V g * p.val * baselinePrime F n p.val)⁻¹

def bigBaseline (F : FixedData) (P : PrimeGroups) (n : ℕ) : ℝ :=
  ∏ g ∈ P.bigGroups, ∏ p ∈ P.primes g, baselinePrime F n p

def omissionNumber (F : FixedData) (P : PrimeGroups) (J : ℕ) : ℕ :=
  Nat.choose (J + F.ell) F.ell ^ P.smallGroups.card

def memoryCutoff (x : ℝ) : ℕ := ⌈(L x) ^ (2 : ℕ)⌉₊

namespace PrimeGroups
variable (P : PrimeGroups)
abbrev SmallGroup := {g : P.Group // P.big g = false}
instance primeNeZero (g : P.Group) (p : P.Prime g) : NeZero p.val :=
  ⟨(P.prime g p.val p.property).ne_zero⟩
abbrev SmallResidues := (g : P.SmallGroup) → (p : P.Prime g.val) → ZMod p.val
abbrev Particle (g : P.Group) := (p : P.Prime g) × ZMod p.val
abbrev Memory (g : P.Group) := Multiset (P.Particle g)
abbrev MemoryState (M : ℕ) := P.SmallResidues × P.Labels M × ((g : P.BigGroup) → P.Memory g.val)

def smallPhysical {M : ℕ} (y : P.SmallResidues) (a : P.Labels M) : Prop :=
  ∀ g : P.SmallGroup, Function.Injective (a g.val) ∧ ∀ i, y g (a g.val i) = 0

def memorySize {M : ℕ} (z : P.MemoryState M) : ℕ := ∑ g, (z.2.2 g).card
def memoryWeight {M : ℕ} (v : ℝ) (z : P.MemoryState M) : ℝ := v ^ P.memorySize z

def emptyBoundary {M : ℕ} (z : P.MemoryState M) : ℂ :=
  if ∀ g, z.2.2 g = 0 then 1 else 0

/-- Pushforward of λ^j/j! from ordered particles to their multiset.
The denominator keeps the index multiplicities of coincident particles. -/
def groupMemoryMass (F : FixedData) (n : ℕ) (g : P.Group) (z : P.Memory g) : ℝ :=
  (z.map (fun u => tiltedMu F P n g u.1)).prod /
    ∏ u ∈ z.toFinset, ((z.count u).factorial : ℝ)

def memoryMass (F : FixedData) (J n : ℕ) (z : P.MemoryState (J + F.ell)) : ℝ :=
  if P.smallPhysical z.1 z.2.1 then
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
      (∏ g : P.BigGroup, ∏ i, tiltedMu F P n g.val (z.2.1 g.val i)) *
      ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (z.2.2 g)
  else 0
end PrimeGroups

/-- Absolute row and column sums used before Schur. Summability is explicit
because a nonsummable real `tsum` is zero. -/
def WeightedBounds {α : Type*} (mass w : α → ℝ) (K : α → α → ℂ) (C : ℝ) : Prop :=
  (∀ a, Summable (fun b => ‖K a b‖ * w b) ∧
    ∑' b, ‖K a b‖ * w b ≤ C * w a) ∧
  (∀ b, Summable (fun a => mass a * ‖K a b‖ * w a) ∧
    ∑' a, mass a * ‖K a b‖ * w a ≤ C * mass b * w b)

def projectKernel {α : Type*} (keep : α → Prop) (K : α → α → ℂ) (a b : α) : ℂ :=
  if keep a ∧ keep b then K a b else 0

/-- Birth collections are disjoint nonsingleton blocks of potential addresses. -/
def BirthCollection {a : ℕ} (π : Finset (Finset (Fin a))) : Prop :=
  (∀ B ∈ π, 2 ≤ B.card) ∧ (π : Set (Finset (Fin a))).Pairwise Disjoint

def birthRank {a : ℕ} (π : Finset (Finset (Fin a))) : ℕ := ∑ B ∈ π, (B.card - 1)

def birthMobius {a : ℕ} (π : Finset (Finset (Fin a))) : ℤ :=
  ∏ B ∈ π, (-1 : ℤ) ^ (B.card - 1) * (Nat.factorial (B.card - 1) : ℤ)

def birthEvent {a : ℕ} (performed : Finset (Fin a)) (value : Fin a → ℕ)
    (π : Finset (Finset (Fin a))) : Prop :=
  ∀ B ∈ π, B ⊆ performed ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j

/-- eq:distinct-indicator. Unperformed addresses do not generate an equality constraint. -/
abbrev distinct_birth_expansion_statement : Prop :=
  ∀ (a : ℕ) (performed : Finset (Fin a)) (value : Fin a → ℕ),
    (if Set.InjOn value performed then (1 : ℤ) else 0) =
      ∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        if birthEvent performed value π then birthMobius π else 0
/-- Every equality rank r touches at most 2r addresses. -/
theorem birth_support_le {a : ℕ} (π : Finset (Finset (Fin a))) (hπ : BirthCollection π) :
    (π.biUnion id).card ≤ 2 * birthRank π := by
  classical
  calc
    (π.biUnion id).card ≤ ∑ B ∈ π, B.card := Finset.card_biUnion_le
    _ ≤ ∑ B ∈ π, 2 * (B.card - 1) := by
      apply Finset.sum_le_sum
      intro B hB
      have hB' := hπ.1 B hB
      omega
    _ = 2 * birthRank π := by
      unfold birthRank
      exact (Finset.mul_sum π (fun B => B.card - 1) 2).symm

/-- eq:rank-coefficient-count, an entirely finite combinatorial bound. -/
abbrev rank_coefficient_count_statement : Prop :=
  ∀ (a r : ℕ),
    (∑ π ∈ Finset.univ.powerset.powerset.filter
      (fun π : Finset (Finset (Fin a)) => BirthCollection π ∧ birthRank π = r),
        (birthMobius π).natAbs) ≤ a ^ (2 * r)
/-- The same rho/v choice is used by absolute, rare and clean memory estimates. -/
structure MemoryParameters (F : FixedData) where
  rho : ℝ
  v : ℝ
  rho_pos : 0 < rho
  rho_lt : rho < 1
  rho_q : Real.sqrt F.q < rho ^ (2 : ℕ)
  v_gt : 1 < v
  damping : ∀ q' : ℝ, q' = F.q ∨ q' = Real.sqrt F.q →
    q' / rho ^ (2 : ℕ) + 2 * max 1 F.vMax * (1 - q') / (rho * v) < 1

abbrev memory_parameters_exist_statement : Prop :=
  ∀ (F : FixedData),
    Nonempty (MemoryParameters F)
/-- lem:physical-schur. Both orientations use the same constant state mass. -/
abbrev physical_schur_statement : Prop :=
  ∀ (F : FixedData) (m : ℕ) (C₁ : ℝ),
    ∃ Cabs : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : PrimeGroups),
      P.Admissible F x → ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      (∀ z : A.State, ∑' z', (A.physicalKernel true z z').re ≤ (L x) ^ Cabs) ∧
      (∀ z : A.State, ∑' z', (A.physicalKernel true z' z).re ≤ (L x) ^ Cabs)
/-- thm:transference specialized to the positive mark length used in §§3–6. -/
abbrev local_transference_statement : Prop :=
  ∀ (F : FixedData) (E : ℝ) (hE : 0 < E),
    ∃ Eid : ℝ, 0 < Eid ∧ ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀,
      ∀ (C₂ γ : ℝ), 0 < γ → ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : PrimeGroups),
        P.Admissible F x → ∀ A : Model F P J m,
        A.patternMass ≤ (L x) ^ C₁ → 0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
        (∀ θ : ℝ, NormBound P.idealMass (A.idealKernel θ) ((L x) ^ (-Eid))) →
        ∀ X : ℝ, x ^ γ ≤ X → X ≤ x ^ γ⁻¹ →
          A.averageMoment x X ≤ (L x) ^ (-E * (N x : ℝ))
/-- lem:transference-crt. Its relative bound also forces both models to vanish
when the active congruences are incompatible. Offsets may be arbitrary. -/
abbrev uniform_residue_replacement_statement : Prop :=
  ∀ (F : FixedData) (J : ℕ) (A γ : ℝ)
    (hA : 0 < A) (hγ : 0 < γ),
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : PrimeGroups), P.Admissible F x →
      ∀ (h : Fin (N x + 1) → ℤ) (active : Fin (N x + 1) → Finset ℕ),
      (∀ i, active i ⊆ P.allPrimes ∧ (active i).card ≤ (J + F.ell) * P.count) →
      ∀ X : ℝ, x ^ γ ≤ X → X ≤ x ^ γ⁻¹ →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (N x) (visitQ F.q (N x)) h active z -
          P.residueExpectation (N x) (visitQ F.q (N x)) h active| ≤
        Real.exp (-A * N x * T x) *
          P.residueExpectation (N x) (visitQ F.q (N x)) h active
/-- eq:weighted-schur; target masses have been kept explicit. -/
abbrev weighted_schur_statement : Prop :=
  ∀ {α : Type*} [Fintype α] (mass w : α → ℝ)
    (K : α → α → ℝ) (R C : ℝ)
    (hm : ∀ a, 0 < mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ a b, 0 ≤ K a b) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ a, ∑ b, K a b * w b ≤ R * w a)
    (hcol : ∀ b, ∑ a, mass a * K a b * w a ≤ C * mass b * w b),
    NormBound mass (fun a b => (K a b : ℂ)) (Real.sqrt (R * C))
-- `prefix_ghost` is proved in `Erdos821/Leaves/`.

-- `suffix_ghost` is proved in `Erdos821/Leaves/`.

-- `orphan_polynomial` is proved in `Erdos821/Leaves/`.

-- `orphan_expansion` is proved in `Erdos821/Leaves/`.

-- `active_both_divides_step` is proved in `Erdos821/Leaves/`.

/-- eq:initial-factorial-mass, stripped of its normalization. -/
abbrev distinct_list_mass_le_statement : Prop :=
  ∀ {α : Type*} [Fintype α] (M : ℕ) (μ : α → ℝ)
    (hμ : ∀ a, 0 ≤ μ a),
    (∑ a : Fin M → α, if Function.Injective a then ∏ i, μ (a i) else 0) ≤
      (∑ a, μ a) ^ M
-- `damped_factorial_bound` is proved in `Erdos821/Leaves/`.

-- `ghost_factorial` is proved in `Erdos821/Leaves/`.

-- `edge_factorial` is proved in `Erdos821/Leaves/`.

-- `lifespan_weight` is proved in `Erdos821/Leaves/`.

-- `tilted_density_bound` is proved in `Erdos821/Leaves/`.

-- `omission_congruence_unique` is proved in `Erdos821/Leaves/`.

-- `return_fourier` is proved in `Erdos821/Leaves/`.

-- `omission_number_grows` is proved in `Erdos821/Leaves/`.

end Erdos821.Blueprint.Graph

end
end

-- Source module Erdos821.Blueprint.Memory
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

/-- Particle indices retain their multiplicity when numerical particles coincide. -/
def memoryEntry {g : P.Group} (z : P.Memory g) (i : Fin z.card) : P.Particle g :=
  z.toList.get ⟨i.val, by simpa using i.isLt⟩

def zeroMemoryIndices {g : P.Group} (z : P.Memory g) : Finset (Fin z.card) :=
  Finset.univ.filter (fun i => (memoryEntry z i).2 = 0)

def deleteMemoryIndices {g : P.Group} (z : P.Memory g) (A : Finset (Fin z.card)) : P.Memory g :=
  ((Finset.univ \ A).toList.map (memoryEntry z) : List (P.Particle g))

def zeroBirthBatch {g : P.Group} {b : ℕ} (p : Fin b → P.Prime g) : P.Memory g :=
  (List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g)) : List (P.Particle g))

/-- A matrix entry only needs batches no longer than its target memory. -/
abbrev GhostChoice {M : ℕ} (s t : P.MemoryState M) :=
  ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)) ×
    ((b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1)) ×
      ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val))

def ghostChoiceValid {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : Prop :=
  ∀ g : P.BigGroup,
    c.1 g ⊆ zeroMemoryIndices (s.2.2 g) ∧
    deleteMemoryIndices (s.2.2 g) (c.1 g) + zeroBirthBatch (c.2.2 g) = t.2.2 g

/-- The source paper's coefficient, with all divisions performed in ℝ. -/
def ghostChoiceWeight (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : ℝ :=
  ∏ g : P.BigGroup,
    (-eta F n i / rho) ^ (c.1 g).card *
    (visitQ F.q n i / rho ^ (2 : ℕ)) ^
      ((zeroMemoryIndices (s.2.2 g)).card - (c.1 g).card) *
    ((c.2.1 g).val.factorial : ℝ)⁻¹ *
    (-eta F n i * P.V g.val / rho) ^ (c.2.1 g).val *
    ∏ h : Fin (c.2.1 g).val, tiltedMu F P n g.val (c.2.2 g h)

/-- Local multipliers are inserted before any signed choices are combined. -/
def localisedMemoryGhostKernel (F : FixedData) (J n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then (ghostChoiceWeight F n rho i c : ℂ) * phi s t c else 0
  else 0

def absoluteMemoryGhostKernel (F : FixedData) (J n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| else 0
  else 0

def ghostBirthCount {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : ℕ :=
  ∑ g : P.BigGroup, (c.2.1 g).val

/-- A scale d multiplies each original ghost birth by d; d=2 is used for tails. -/
def absoluteScaledMemoryGhostKernel (F : FixedData) (J n : ℕ) (rho d : ℝ)
    (i : Fin (n + 1)) (s t : P.MemoryState (J + F.ell)) : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0
  else 0

/-- The factorial adjoint swaps birth and termination normalizations. -/
def ghostReversalFactor (d : ℝ) {M : ℕ} (s t : P.MemoryState M) : ℝ :=
  ∏ g : P.BigGroup, (d * P.V g.val) ^
    (((s.2.2 g).card : ℤ) - ((t.2.2 g).card : ℤ))

/-- The unmodified visit operator; patterns do not enter a ghost visit. -/
def memoryGhostKernel {F : FixedData} {J m : ℕ} (_A : Model F P J m)
    (n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  localisedMemoryGhostKernel F J n rho i (fun _ _ _ => 1) s t

/-- Birth scale and local multipliers are inserted before signed summation.
The choice d=2 supplies the ghost-birth majorant used for memory tails. -/
def localisedScaledMemoryGhostKernel (F : FixedData) (J n : ℕ) (rho d : ℝ)
    (i : Fin (n + 1))
    (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then
        (ghostChoiceWeight F n rho i c * d ^ ghostBirthCount c : ℝ) * phi s t c
      else 0
  else 0

end Erdos821.Blueprint.Graph

end
end

-- Source module Erdos821.Blueprint.MemoryEdge
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

inductive TransferMode where
  | all
  | clean
  | dirty
  deriving DecidableEq

def translateParticle (delta : ℤ) {g : P.Group} (z : P.Particle g) : P.Particle g :=
  ⟨z.1, z.2 + (delta : ZMod z.1.val)⟩

def translateMemory (delta : ℤ) {g : P.Group} (z : P.Memory g) : P.Memory g :=
  z.map (translateParticle delta)

def translateSmallResidues (delta : ℤ) (y : P.SmallResidues) : P.SmallResidues :=
  fun g p => y g p + (delta : ZMod p.val)

def permuteActive {M : ℕ} (π : P.Permutations M) (s : P.MemoryState M) : P.MemoryState M :=
  (s.1, P.act π s.2.1, s.2.2)

abbrev TransferChoice {M : ℕ} (s : P.MemoryState M) :=
  ((g : P.BigGroup) → Finset (Fin M)) ×
    ((A : (g : P.BigGroup) → Finset (Fin M)) ×
      ((g : P.BigGroup) → (i : {i : Fin M // i ∈ A g}) → Fin (s.2.2 g).card))

/-- Both endpoint permutations, pattern/free labels and canonical transfer choices. -/
abbrev EdgeChoice (A : Model F P J m) (s : P.MemoryState (J + F.ell)) :=
  P.Permutations (J + F.ell) × P.Permutations (J + F.ell) ×
    Fin A.patternCount × P.Aux J × TransferChoice s

def transferModeAccept {M : ℕ} {s : P.MemoryState M} (mode : TransferMode)
    (c : TransferChoice s) : Prop :=
  match mode with
  | .all => True
  | .clean => ∀ g, c.1 g = ∅ ∧ c.2.1 g = ∅
  | .dirty => ∃ g, c.1 g ≠ ∅ ∨ c.2.1 g ≠ ∅

def storedMemory {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) : P.Memory g :=
  (B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g)) : List (P.Particle g))

def retrievedIndices {M : ℕ} {s : P.MemoryState M} (c : TransferChoice s) (g : P.BigGroup) :
    Finset (Fin (s.2.2 g).card) := Finset.univ.image (c.2.2 g)

def edgeForward {n : ℕ} (i : Fin n) : Bool := i.val % 2 == 0

def edgeDelta (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (a : P.Labels (J + F.ell)) (u : P.Aux J) : ℤ :=
  if forward then A.k * (ν.D a u : ℤ) else -(A.k * (ν.D a u : ℤ))

def smallOmega (y : P.SmallResidues) : ℕ :=
  ∑ g : P.SmallGroup, (Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card

def smallDamping (F : FixedData) (J : ℕ) (y : P.SmallResidues) : ℝ :=
  F.q ^ (((smallOmega y : ℝ) - (J + F.ell) * Fintype.card P.SmallGroup) / 2)

def smallTargetFactor (F : FixedData) : ℝ :=
  ∏ g : P.SmallGroup, (P.V g.val) ^ (-(F.ell : ℤ))

def freshBigFactor (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (prom : P.BigGroup → Finset (Fin (J + F.ell)))
    (a : P.Labels (J + F.ell)) : ℝ :=
  ∏ g : P.BigGroup, ∏ i : Fin (J + F.ell),
    if ν.shared g.val i ∨ i ∈ prom g then 1 else tiltedMu F P n g.val (a g.val i)

/-- Retrievals refer only to old source indices; stores cannot be promoted here. -/
def rawEdgeValid (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s) : Prop :=
  let delta := edgeDelta A ν forward s.2.1 u
  P.smallPhysical s.1 s.2.1 ∧ P.smallPhysical t.1 t.2.1 ∧
  ν.compatible s.2.1 t.2.1 ∧ ν.ban s.2.1 t.2.1 u ∧
  t.1 = translateSmallResidues delta s.1 ∧
  ∀ g : P.BigGroup,
    (∀ i ∈ c.1 g, ¬ ν.shared g.val i ∧ ¬ (s.2.1 g.val i).val ∣ ν.D s.2.1 u) ∧
    (∀ i ∈ c.2.1 g, ¬ ν.shared g.val i) ∧
    Function.Injective (c.2.2 g) ∧
    (∀ i : {i : Fin (J + F.ell) // i ∈ c.2.1 g},
      let z := memoryEntry (s.2.2 g) (c.2.2 g i)
      z.1 = t.2.1 g.val i.val ∧ z.2 + (delta : ZMod z.1.val) = 0 ∧
      ¬ z.1.val ∣ ν.D s.2.1 u) ∧
    t.2.2 g = translateMemory delta
      (deleteMemoryIndices (s.2.2 g) (retrievedIndices c g) + storedMemory (s.2.1 g.val) (c.1 g))

/-- Small endpoints stay physical; big endpoints use fresh/promoted birth weights. -/
def rawEdgeWeight (A : Model F P J m) (n : ℕ) (rho : ℝ)
    (ν : Pattern P J F.ell m) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s) : ℝ :=
  ν.auxMass u * freshBigFactor F n ν c.2.1 t.2.1 *
    (∏ g : P.BigGroup, (P.V g.val) ^ (-((c.2.1 g).card : ℤ))) *
    smallTargetFactor (P := P) F * smallDamping F J s.1 * smallDamping F J t.1 *
    rho ^ ((∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card) +
      (∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card))

def edgeChoiceCoefficient (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) : ℂ :=
  let ss := permuteActive c.1 s
  let tt := permuteActive c.2.1 t
  let ν := A.pattern c.2.2.1
  let u := c.2.2.2.1
  let transfers := c.2.2.2.2
  let forward := edgeForward i
  let D := ν.D ss.2.1 u
  let z := ν.coefficient (P.restrictBig ss.2.1) (P.restrictBig tt.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig tt.2.1) (P.restrictBig ss.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta)
  (rawEdgeWeight A n rho ν u ss tt transfers : ℂ) * (if forward then z else zr) *
    phase (theta * (edgeDelta A ν forward ss.2.1 u : ℝ))

def edgeChoiceValid (A : Model F P J m) (mode : TransferMode) {n : ℕ} (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) : Prop :=
  rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 ∧
  transferModeAccept mode c.2.2.2.2

def edgeSymmetryFactor (P : PrimeGroups) (M : ℕ) : ℝ :=
  ((Fintype.card (P.Permutations M) : ℝ) ^ (2 : ℕ))⁻¹

def localisedMemoryEdgeKernel (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (mode : TransferMode)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  (edgeSymmetryFactor P (J + F.ell) : ℂ) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0

def absoluteMemoryEdgeKernel (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (mode : TransferMode) (s t : P.MemoryState (J + F.ell)) : ℝ :=
  edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0

/-- The complete edge with its original signed choices. -/
def memoryEdgeKernel (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  localisedMemoryEdgeKernel A n rho theta i .all (fun _ _ _ => 1) s t

/-- Clean choices have no stores or promotions. -/
def memoryCleanKernel (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  localisedMemoryEdgeKernel A n rho theta i .clean (fun _ _ _ => 1) s t

/-- Dirty choices have at least one store or promotion. -/
def memoryDirtyKernel (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  localisedMemoryEdgeKernel A n rho theta i .dirty (fun _ _ _ => 1) s t

end Erdos821.Blueprint.Graph

end
end

-- Source module Erdos821.Blueprint.ResiduePaths
section
/-! Literal finite alternating paths, before independent residues are averaged. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint.Graph


variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

structure ResiduePath (A : Model F P J m) (n : ℕ) where
  labels : Fin (n + 1) → P.Labels (J + F.ell)
  sourcePerm : Fin n → P.Permutations (J + F.ell)
  targetPerm : Fin n → P.Permutations (J + F.ell)
  pattern : Fin n → Fin A.patternCount
  free : Fin n → P.Aux J

instance (A : Model F P J m) (n : ℕ) : Fintype (ResiduePath A n) := by
  classical
  exact Fintype.ofEquiv
    ((Fin (n + 1) → P.Labels (J + F.ell)) ×
      (Fin n → P.Permutations (J + F.ell)) ×
      (Fin n → P.Permutations (J + F.ell)) ×
      (Fin n → Fin A.patternCount) × (Fin n → P.Aux J))
    { toFun := fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
      invFun := fun Q => ⟨Q.labels, Q.sourcePerm, Q.targetPerm, Q.pattern, Q.free⟩
      left_inv := fun v => by rcases v with ⟨a, b, c, d, e⟩; rfl
      right_inv := fun Q => by cases Q; rfl }

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def source (i : Fin n) : P.Labels (J + F.ell) := P.act (Q.sourcePerm i) (Q.labels i.castSucc)
def target (i : Fin n) : P.Labels (J + F.ell) := P.act (Q.targetPerm i) (Q.labels i.succ)
def step (i : Fin n) : ℤ := edgeDelta A (A.pattern (Q.pattern i)) (edgeForward i) (Q.source i) (Q.free i)
def offset (i : Fin (n + 1)) : ℤ := ∑ e : Fin n, if e.val < i.val then Q.step e else 0

def active (i : Fin (n + 1)) : Finset ℕ :=
  Finset.univ.biUnion (fun g : P.Group => Finset.univ.image (fun h => (Q.labels i g h).val))

def Valid : Prop :=
  (∀ i g, Function.Injective (Q.labels i g)) ∧
  (∀ i, (A.pattern (Q.pattern i)).compatible (Q.source i) (Q.target i) ∧
    (A.pattern (Q.pattern i)).ban (Q.source i) (Q.target i) (Q.free i))

def edgeCoefficient (theta : ℝ) (i : Fin n) : ℂ :=
  let ν := A.pattern (Q.pattern i)
  let D := ν.D (Q.source i) (Q.free i)
  let uBig : P.BigAux J := fun g => Q.free i g.val
  let z := ν.coefficient (P.restrictBig (Q.source i)) (P.restrictBig (Q.target i)) uBig *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig (Q.target i)) (P.restrictBig (Q.source i)) uBig *
    imaginaryPower D A.zeta)
  (edgeSymmetryFactor P (J + F.ell) * ν.auxMass (Q.free i) * ν.physicalTargetMass : ℝ) *
    (if edgeForward i then z else zr) * phase (theta * (Q.step i : ℝ))

def Weight (theta : ℝ) : ℂ :=
  (P.markMass (J + F.ell) : ℂ) * (∏ i, Q.edgeCoefficient theta i) *
    (P.residueExpectation n (visitQ F.q n) Q.offset Q.active : ℂ)

end ResiduePath

/-- All orientations, permutations, patterns and free draws remain inside this sum. -/
def residueExpression (A : Model F P J m) (n : ℕ) (theta : ℝ) : ℂ :=
  ∑ Q : ResiduePath A n, if Q.Valid then Q.Weight theta else 0

end Erdos821.Blueprint.Graph

end
end

-- Source module Erdos821.Blueprint.MemoryHistory
section
/-! Expanded histories record births before global distinctness is imposed. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint.Graph


variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- At each visit, before/after refer to the ghost operation.
Edges go from `after i.castSucc` to `before i.succ`. -/
structure MemoryHistory (A : Model F P J m) (n : ℕ) where
  before : Fin (n + 1) → P.MemoryState (J + F.ell)
  after : Fin (n + 1) → P.MemoryState (J + F.ell)
  ghost : (i : Fin (n + 1)) → GhostChoice (before i) (after i)
  edge : (i : Fin n) → EdgeChoice A (after i.castSucc)

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def Valid : Prop :=
  (∀ g, (H.before 0).2.2 g = 0) ∧
  (∀ g, (H.after (Fin.last n)).2.2 g = 0) ∧
  (∀ i, (H.before i).1 = (H.after i).1 ∧
    (H.before i).2.1 = (H.after i).2.1 ∧ ghostChoiceValid (H.ghost i)) ∧
  (∀ i, edgeChoiceValid A .all i (H.after i.castSucc) (H.before i.succ) (H.edge i))

def Truncated (B : ℕ) : Prop :=
  ∀ i, P.memorySize (H.before i) ≤ B ∧ P.memorySize (H.after i) ≤ B

def initialBirthValues : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ i : Fin (J + F.ell), {((H.before 0).2.1 g.val i).val}

def ghostBirthValues (i : Fin (n + 1)) : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h : Fin ((H.ghost i).2.1 g).val, {((H.ghost i).2.2 g h).val}

def freshTargetSlots (i : Fin n) (g : P.BigGroup) : Finset (Fin (J + F.ell)) :=
  Finset.univ.filter (fun h => ¬ (A.pattern (H.edge i).2.2.1).shared g.val h ∧
    h ∉ (H.edge i).2.2.2.2.2.1 g)

def freshBirthValues (i : Fin n) : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h ∈ H.freshTargetSlots i g,
    {((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).val}

/-- Initial slots, fresh target slots and ghost batches; auxiliary draws are absent. -/
def birthValues : Multiset ℕ :=
  H.initialBirthValues + ∑ i, H.ghostBirthValues i + ∑ i, H.freshBirthValues i

def DistinctBirths : Prop := H.birthValues.Nodup

def totalGhostBirths : ℕ := ∑ i, ghostBirthCount (H.ghost i)

def Weight (rho theta : ℝ) : ℂ :=
  (P.memoryMass F J n (H.before 0) : ℂ) *
    (∏ i : Fin (n + 1), (ghostChoiceWeight F n rho i (H.ghost i) : ℂ)) *
    (∏ i : Fin n, (edgeSymmetryFactor P (J + F.ell) : ℂ) *
      edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i))

end MemoryHistory

/-- This is a sum over individual histories, with global birth distinctness
inside the expansion. Summability must be proved before tsum manipulations. -/
def distinctMemoryExpression (A : Model F P J m) (n : ℕ) (rho theta : ℝ) : ℂ :=
  ∑' H : MemoryHistory A n, if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0

/-- Fixed potential addresses after memory truncation. -/
abbrev BirthAddress (P : PrimeGroups) (M n B : ℕ) :=
  (P.BigGroup × Fin M) ⊕ ((Fin n × P.BigGroup × Fin M) ⊕
    (Fin (n + 1) × P.BigGroup × Fin B))

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def addressPerformed (B : ℕ) : BirthAddress P (J + F.ell) n B → Prop
  | .inl _ => True
  | .inr (.inl (i, g, h)) => h ∈ H.freshTargetSlots i g
  | .inr (.inr (i, g, h)) => h.val < ((H.ghost i).2.1 g).val

def addressValue (B : ℕ) : BirthAddress P (J + F.ell) n B → ℕ
  | .inl (g, h) => ((H.before 0).2.1 g.val h).val
  | .inr (.inl (i, g, h)) =>
      ((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).val
  | .inr (.inr (i, g, h)) =>
      if hh : h.val < ((H.ghost i).2.1 g).val then ((H.ghost i).2.2 g ⟨h.val, hh⟩).val else 0

end MemoryHistory

end Erdos821.Blueprint.Graph

end
end

-- Source module Erdos821.Blueprint.Sieve
section
/-! P2: the block sieve, including its coefficient and level certificates. -/
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.Blueprint

structure SieveData (α : Type) where
  objects : Finset α
  weight : α → ℝ
  primes : Finset ℕ
  bad : ℕ → α → Prop
  X : ℝ
  density : ℕ → ℝ
  nonneg : ∀ a ∈ objects, 0 ≤ weight a
  prime : ∀ p ∈ primes, p.Prime
  X_nonneg : 0 ≤ X

namespace SieveData
variable {α : Type} (S : SieveData α)
def monomial (d : ℕ) (a : α) : ℝ := if ∀ p ∈ d.primeFactors, S.bad p a then 1 else 0
def g (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, S.density p
def remainder (d : ℕ) : ℝ :=
  (∑ a ∈ S.objects, S.weight a * S.monomial d a) - S.X * S.g d
def sifted : ℝ := ∑ a ∈ S.objects,
  if ∀ p ∈ S.primes, ¬ S.bad p a then S.weight a else 0
def product : ℝ := ∏ p ∈ S.primes, (1 - S.density p)
def products (D : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊D⌋₊).filter
  (fun d => Squarefree d ∧ d.primeFactors ⊆ S.primes)
def remainderSum (D : ℝ) : ℝ := ∑ d ∈ S.products D, |S.remainder d|
def polynomial (D : ℝ) (lam : ℕ → ℝ) (a : α) : ℝ :=
  ∑ d ∈ S.products D, lam d * S.monomial d a
def densityBounds (z η C : ℝ) : Prop :=
  1 < z ∧ 0 < η ∧ (∀ p ∈ S.primes, (p : ℝ) ≤ z ∧
    0 ≤ S.density p ∧ S.density p ≤ 1 - η) ∧
  ∀ w : ℝ, 1 < w →
    (∑ p ∈ S.primes.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w ^ (2 : ℕ)),
      S.density p) ≤ C
end SieveData

/-- Includes h=2 upper-only bound and coefficient-one upper/lower polynomials. -/
def BlockSieve : Prop :=
  ∀ η C : ℝ, 0 < η → 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ h₀ : ℕ,
    ∀ (α : Type) (S : SieveData α) (z : ℝ), S.densityBounds z η C →
      (S.sifted ≤ K * S.X * S.product + K * S.remainderSum (z ^ (10 : ℕ))) ∧
      ∀ h : ℕ, h₀ ≤ h → Even h →
        |S.sifted - S.X * S.product| ≤
          K * Real.exp (-(h : ℝ)) * S.X * S.product +
            K * S.remainderSum (z ^ (4 * h + 2)) ∧
        ∃ u v : ℕ → ℝ,
          (∀ d, |u d| ≤ 1 ∧ |v d| ≤ 1 ∧ |u d - v d| ≤ 1) ∧
          (∀ d, d ∉ S.products (z ^ (4 * h + 2)) → u d = 0 ∧ v d = 0) ∧
          ∀ a ∈ S.objects,
            let D := z ^ (4 * h + 2)
            let I : ℝ := if ∀ p ∈ S.primes, ¬ S.bad p a then 1 else 0
            S.polynomial D v a ≤ I ∧ I ≤ S.polynomial D u a ∧
              0 ≤ S.polynomial D u a ∧
              S.polynomial D u a - I ≤ S.polynomial D (fun d => u d - v d) a

/-- The polynomial is chosen before its counting interval. -/
def RoughPolynomial : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → Even h →
    ∀ z : ℝ, 2 ≤ z → ∃ lam : ℕ → ℝ,
      (∀ d, |lam d| ≤ 1) ∧
      (∀ d, lam d ≠ 0 → Squarefree d ∧ (d : ℝ) ≤ z ^ (4 * h + 2) ∧
        d.primeFactors ⊆ primesUpTo z) ∧
      (∀ n : ℕ, 0 < n →
        (if Analytic.rough z n then 1 else 0 : ℝ) ≤ ∑ d ∈ n.divisors, lam d) ∧
      (∑ d ∈ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊, |lam d| / d) ≤
        K * Real.log (2 * z) ∧
      ∀ lo hi : ℝ, 1 ≤ lo → lo ≤ hi →
        (∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
          ((∑ d ∈ n.divisors, lam d) - (if Analytic.rough z n then 1 else 0))) ≤
          K * ((hi - lo) * Real.exp (-(h : ℝ)) + z ^ (4 * h + 2))

structure SieveInputs : Prop where
  block : BlockSieve
  roughPolynomial : RoughPolynomial

/-- P2 boundary. -/
abbrev sieve_inputs_statement : Prop :=
  ∀ (_hc : ClassicalInputs),
    SieveInputs
end Erdos821.Blueprint

end
end

-- Source module Erdos821.Blueprint.Transference
section
/-! P3 boundary on the literal finite row kernels of Graph.lean. -/
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable
namespace Erdos821.Blueprint.Graph

namespace Model
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)
def stepBound : ℕ := A.k.natAbs * (P.allPrimes.sup id) ^ (J * P.count)
def neighbors (n : ℤ) : Finset A.State :=
  (Finset.Icc (n - A.stepBound) (n + A.stepBound)).product Finset.univ
def averagedMoment (R : ℕ) (X : ℝ) : ℝ :=
  let I := Finset.Ico ⌈X⌉ ⌈2 * X⌉
  (∑ n ∈ I, A.rootMoment R n) / I.card

def normOn (s : Finset A.State) (f : A.State → ℂ) : ℝ :=
  Real.sqrt (∑ z ∈ s, A.stateMass z * ‖f z‖ ^ 2)
def pairing (X : ℝ) (t : Finset A.State) (f : ℤ → ℂ) (g : A.State → ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico ⌈X⌉ ⌈2 * X⌉, ∑ a : A.Labels, ∑ z ∈ t,
    (A.stateMass (n, a) : ℂ) * star (f n) * A.physicalKernel false (n, a) z * g z
end Model

def AbsolutePhysicalBounds : Prop :=
  ∀ F : FixedData, ∀ m : ℕ, ∀ C₁ : ℝ, ∃ Cabs : ℝ,
    ∀ J : ℕ, ∀ᶠ x : ℝ in atTop, ∀ (P : PrimeGroups) (A : Model F P J m),
      P.Admissible F x → A.patternMass ≤ L x ^ C₁ →
      (∀ z, (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z z'‖) ≤ L x ^ Cabs) ∧
      (∀ z, (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z' z‖) ≤ L x ^ Cabs)

/-- E_id precedes m,C₁,J. The threshold for x follows every fixed choice. -/
def TransferenceEstimate : Prop :=
  ∀ F : FixedData, ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ γ C₂ : ℝ, 0 < γ → 0 < C₂ →
        ∀ᶠ x : ℝ in atTop, ∀ (P : PrimeGroups) (A : Model F P J m),
          P.Admissible F x → A.patternMass ≤ L x ^ C₁ →
          A.k ≠ 0 → |(A.k : ℝ)| ≤ L x ^ C₂ →
          (∀ θ : ℝ, NormBound (P.idealMass (M := J + F.ell))
            (A.idealKernel θ) (L x ^ (-Eid))) →
          ∀ X : ℝ, x ^ γ ≤ X → X ≤ x ^ γ⁻¹ →
            A.averagedMoment ⌈L x ^ (0.52 : ℝ)⌉₊ X ≤
              L x ^ (-E * (2 * (⌈L x ^ (0.52 : ℝ)⌉₊ : ℝ)))

/-- The only mark-independent endpoint is f. No equal root norms are assumed. -/
def TransferencePairing : Prop :=
  ∀ F : FixedData, ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ γ C₂ C₃ Cf : ℝ, 0 < γ → 0 < C₂ →
        ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
          ∀ (P : PrimeGroups) (A : Model F P J m) (X : ℝ)
            (t : Finset A.State) (f : ℤ → ℂ) (g : A.State → ℂ),
            P.Admissible F x → A.patternMass ≤ L x ^ C₁ →
            A.k ≠ 0 → |(A.k : ℝ)| ≤ L x ^ C₂ →
            (∀ θ : ℝ, NormBound (P.idealMass (M := J + F.ell))
              (A.idealKernel θ) (L x ^ (-Eid))) →
            x ^ γ ≤ X → X ≤ x ^ γ⁻¹ →
            (∀ n ∈ Finset.Ico ⌈X⌉ ⌈2 * X⌉, ‖f n‖ ≤ Real.exp (Cf * Real.sqrt (L x))) →
            A.normOn ((Finset.Ico ⌈X⌉ ⌈2 * X⌉).product Finset.univ)
              (fun z => f z.1) ≤ Real.sqrt X * L x ^ C₃ →
            A.normOn t g ≤ Real.sqrt X * L x ^ C₃ →
            ‖A.pairing X t f g‖ ≤ K * X * L x ^ (-E + 2 * C₃)

end Erdos821.Blueprint.Graph
namespace Erdos821.Blueprint

structure TransferenceInputs : Prop where
  absolute : Graph.AbsolutePhysicalBounds
  moment : Graph.TransferenceEstimate
  pairing : Graph.TransferencePairing

/-- P3 boundary: CRT, exact memory identity, truncation, rare/clean edges and rank restoration. -/
abbrev transference_inputs_statement : Prop :=
  ∀ (_hc : ClassicalInputs),
    TransferenceInputs
end Erdos821.Blueprint

end
end

-- Source module Erdos821.Blueprint.Ideal
section
/-! P4: an actual raw-plus-comparison model, independent of θ and ζ. -/
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable
namespace Erdos821.Blueprint.Graph

structure Family (F : FixedData) (P : PrimeGroups) (J m : ℕ) where
  count : ℕ
  pattern : Fin count → Pattern P J F.ell m

def Family.model {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (B : Family F P J m) (k : ℤ) (ζ : ℝ) : Model F P J m :=
  { patternCount := B.count, pattern := B.pattern, k := k, zeta := ζ }

def intervalBigGroups (P : PrimeGroups) : Prop :=
  ∀ g : P.BigGroup, ∃ lo hi : ℝ, ∀ p : ℕ,
    p ∈ P.primes g.val ↔ p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi

def selectedProduct {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (u : P.BigAux J) : ℕ :=
  ∏ g : P.BigGroup, ∏ i : Fin J,
    if block g = side ∧ i ∈ ν.changed g.val then (u g i).val else 1

def selectedEndpoint {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (a : P.BigLabels (J + ell)) : ℕ :=
  ∏ g : P.BigGroup, ∏ i : Fin J,
    if block g = side ∧ i ∈ ν.changed g.val then (a g (ν.slot i)).val else 1

def selectedCellMass {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (h : ℝ) (j : ℤ) : ℝ :=
  ∑ u : P.BigAux J, if Analytic.cell h (selectedProduct ν block side u) = j
    then ν.bigAuxMass u else 0

def selectedKernel {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (Q : ℕ) (h ξ : ℝ) (D X : ℕ) : ℂ :=
  let v := selectedCellMass ν block side h (Analytic.cell h X)
  if Analytic.cell h D = Analytic.cell h X ∧ ξ ≤ v then
    (v : ℂ)⁻¹ * ∑ χ ∈ Analytic.primitiveCharacters Q,
      star (Analytic.charValue χ D) * Analytic.charValue χ X
  else 0

/-- Explicit shape of all signed comparison coefficients; two nonempty blocks. -/
def Family.Residual {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (B : Family F P J m) (Q : ℕ) (h ξ : ℝ) : Prop :=
  ∃ raw : Fin B.count, ∃ block : P.BigGroup → Bool,
    (∀ g, (B.pattern raw).changed g = ∅) ∧
    (∀ a b u, (B.pattern raw).coefficient a b u = 1) ∧
    (∀ v, v ≠ raw →
      (∀ g i, i ∈ (B.pattern v).changed g → i.val < m) ∧
      (∀ side : Bool, ∃ g : P.BigGroup,
        block g = side ∧ ((B.pattern v).changed g.val).Nonempty) ∧
      ∀ a b u,
        let ν := B.pattern v
        ν.coefficient a b u =
          -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
          selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
            (selectedEndpoint ν block false b) *
          selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
            (selectedEndpoint ν block true a))

def IdealConstruction : Prop :=
  ∀ F : FixedData, ∀ E C₄ : ℝ, 0 < E → 0 ≤ C₄ →
    ∃ m J₀ : ℕ, ∃ C₁ qexp hexp ξexp : ℝ,
      0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ J : ℕ, J₀ ≤ J → ∀ᶠ x : ℝ in atTop,
        ∀ P : PrimeGroups, P.Admissible F x → intervalBigGroups P →
          ∃ B : Family F P J m,
            B.Residual ⌊L x ^ qexp⌋₊ (L x ^ (-hexp)) (L x ^ (-ξexp)) ∧
            (B.model 1 0).patternMass ≤ L x ^ C₁ ∧
            ∀ θ ζ : ℝ, |ζ| ≤ L x ^ C₄ →
              NormBound (P.idealMass (M := J + F.ell))
                ((B.model 1 ζ).idealKernel θ) (L x ^ (-E))

end Erdos821.Blueprint.Graph
namespace Erdos821.Blueprint

def ComparisonEstimate : Prop :=
  ∀ (P : Analytic.Geometry) (m : ℕ) (A C₄ : ℝ), 0 < A → 0 ≤ C₄ →
    ∃ qexp hexp ξexp : ℝ, 0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ᶠ x in atTop, ∀ G : Analytic.PrimeGroups, Analytic.Admissible P x G →
        ∀ a b, Analytic.bigSlots G a m → Analytic.bigSlots G b m →
          ∀ (α ζ : ℝ) (f : Analytic.Tuple G b → ℂ) (g : Analytic.Tuple G a → ℂ),
            |ζ| ≤ Analytic.L x ^ C₄ →
            ‖Analytic.comparisonError G a b ⌊Analytic.L x ^ qexp⌋₊
                (Analytic.L x ^ (-hexp)) (Analytic.L x ^ (-ξexp)) α ζ f g‖ ≤
              Analytic.L x ^ (-A) * Analytic.tupleNorm G b f * Analytic.tupleNorm G a g

structure IdealInputs : Prop where
  comparison : ComparisonEstimate
  construction : Graph.IdealConstruction

/-- P4 boundary: integer bilinear, character cells, tuple collapse and probe decomposition. -/
abbrev ideal_inputs_statement : Prop :=
  ∀ (_hc : ClassicalInputs),
    IdealInputs
end Erdos821.Blueprint

end
end

-- Source module Erdos821.Blueprint.Adapters
section
/-! Both models use the same group indices and prime sets. P5 needs this bridge. -/
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Erdos821.Blueprint.Analytic

abbrev Geometry.graph (F : Geometry) : Graph.FixedData where
  a := F.a
  b := F.b
  c := F.c
  d := F.d
  c₀ := F.c₀
  C₀ := F.C₀
  vMin := F.vmin
  vMax := F.vmax
  q := F.q
  ell := F.ell
  a_pos := F.ordered.1
  ab := F.ordered.2.1
  bc := F.ordered.2.2.1
  cd := F.ordered.2.2.2.1
  d_lt := by convert F.ordered.2.2.2.2 using 1 <;> norm_num
  c₀_pos := F.positive.1
  C₀_pos := F.positive.2.1
  vMin_pos := F.positive.2.2.1
  vMax_pos := lt_of_lt_of_le F.positive.2.2.1 F.positive.2.2.2
  q_pos := F.damping.1
  q_lt := F.damping.2
  ell_pos := F.marks

abbrev PrimeGroups.graph (P : PrimeGroups) : Graph.PrimeGroups where
  count := P.size
  primes := P.primes
  big := fun g => decide (g ∉ P.small)
  prime := P.prime
  disjoint := P.disjoint

@[simp] theorem graph_small (P : PrimeGroups) : P.graph.smallGroups = P.small := by
  ext g
  simp [Graph.PrimeGroups.smallGroups, PrimeGroups.graph, Finset.mem_filter]

@[simp] theorem graph_big (P : PrimeGroups) : P.graph.bigGroups = P.big := by
  ext g
  simp [Graph.PrimeGroups.bigGroups, PrimeGroups.graph, PrimeGroups.big, Finset.mem_filter]

@[simp] theorem graph_mass (P : PrimeGroups) (g : Fin P.size) : P.graph.V g = mass P g := by
  simp [Graph.PrimeGroups.V, PrimeGroups.graph, mass, one_div]

/-- P5's adapter uses no pending graph theorem. -/
theorem graph_admissible (F : Geometry) (x : ℝ) (P : PrimeGroups)
    (h : Admissible F x P) : P.graph.Admissible F.graph x := by
  rcases h with ⟨hs, hb, hv, hp, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Geometry.graph, Graph.T, Graph.L, T, L] using hs.1
  · simpa [Geometry.graph, Graph.T, Graph.L, T, L] using hs.2
  · simpa [Geometry.graph, Graph.T, Graph.L, T, L] using hb.1
  · simpa [Geometry.graph, Graph.T, Graph.L, T, L] using hb.2
  · intro g
    change F.vmin ≤ P.graph.V g ∧ P.graph.V g ≤ F.vmax
    rw [graph_mass]
    exact hv g
  · intro g p hpg
    have h := hp g p hpg
    dsimp [PrimeGroups.graph, Geometry.graph, Graph.L, L] at h ⊢
    split_ifs at h ⊢ <;> simp_all

end Erdos821.Blueprint.Analytic

end
end

-- Source module Erdos821.Blueprint.Shift
section
noncomputable section
open Filter
namespace Erdos821.Blueprint
open Analytic

/-- §4 thm:shift, including all sequence restrictions in the discrepancy input. -/
def ShiftEstimate : Prop :=
  ∀ (P : Geometry) (D C τ η lo hi : ℝ) (bounds : ℕ → ℝ),
    0 < D → 0 < C → 0 < lo ∧ lo < hi →
      ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x in atTop,
        ∀ (G : PrimeGroups) (F H : Endpoint) (k : ℤ) (Z a₁ a₂ : ℝ) (Ψ : ℝ → ℂ),
          Admissible P x G → EndpointBound x C τ η F → EndpointBound x C τ η H →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C → x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
          |a₁| ≤ L x ^ C → |a₂| ≤ L x ^ C → CutoffBound x C lo hi Ψ bounds →
          discrepancy x B F.alpha →
          ‖shiftCorrelation P G x Z a₁ a₂ k F H Ψ lo hi‖ ≤ K * L x ^ (-D)

/-- P5 boundary. Long rough integers and sparse Fourier energy are internal to this package. -/
abbrev shifted_cancellation_statement : Prop :=
  ∀ (_hc : ClassicalInputs) (_hs : SieveInputs)
    (_ht : TransferenceInputs) (_hi : IdealInputs),
    ShiftEstimate
end Erdos821.Blueprint

end
end

-- Source module Erdos821.Blueprint.TypeII
section
noncomputable section
open scoped BigOperators ContDiff
open Filter
attribute [local instance] Classical.propDecidable
namespace Erdos821.Blueprint
open Analytic

def restricted (U : ℝ) (a : ℕ → ℂ) : ℕ → ℂ :=
  fun n => if U ≤ (n : ℝ) ∧ (n : ℝ) < 2 * U then a n else 0

def typeIISum (D : BandData) (x : ℝ) (jstar : ℕ) (U V : ℝ)
    (psi : ℝ → ℝ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ico ⌈U⌉₊ ⌈2 * U⌉₊, ∑ n ∈ Finset.Ico ⌈V⌉₊ ⌈2 * V⌉₊,
    if Odd (m * n) ∧ 1 < m * n then
      (D.weight x jstar ((m * n - 1) / 2) * psi (((m * n - 1) / 2 : ℕ) / x) : ℝ) * a m * b n
    else 0

/-- b_* and the coefficient exponent are fixed before B, and B before proxy S. -/
def TypeIIEstimate : Prop :=
  ∀ D : BandData, D.Valid → ∀ Dsave bstar C : ℝ,
    0 < Dsave → 0 < bstar → 0 < C → ∀ jstar : ℕ,
      D.c₂ * D.s' / D.ratio ^ jstar < bstar / 4 →
      ∀ psi : ℝ → ℝ, ContDiff ℝ ∞ psi →
        Function.support psi ⊆ Set.Icc 1 2 →
        ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
          ∀ (U V : ℝ) (a b : ℕ → ℂ),
            x / 8 ≤ U * V → U * V ≤ 8 * x →
            x ^ bstar ≤ U → U ≤ x ^ (1 - bstar) →
            x ^ bstar ≤ V → V ≤ x ^ (1 - bstar) →
            (∀ n, ‖a n‖ ≤ L x ^ C ∧ ‖b n‖ ≤ L x ^ C) →
            (∀ n, a n ≠ 0 → rough (W x) n) →
            discrepancy x B (restricted U a) →
            ‖typeIISum D x jstar U V psi a b‖ ≤ K * x * L x ^ (-Dsave)

-- `determinant_forward` is proved in `Erdos821/S56/BlueprintDeterminant.lean`.

-- `determinant_converse` is proved in `Erdos821/S56/BlueprintDeterminant.lean`.

/-- P6 boundary: smooth slot splitting, Cauchy diagonal, determinant and §4. -/
abbrev typeII_estimate_statement : Prop :=
  ∀ (_hc : ClassicalInputs) (_hshift : ShiftEstimate),
    TypeIIEstimate
end Erdos821.Blueprint

end
end

-- Source module Erdos821.Blueprint.Proxy
section
/-! P8: full-cell matching and ordinary rough-integer densities, independent of Type II. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
attribute [local instance] Classical.propDecidable
namespace Erdos821.Blueprint
open Analytic

inductive FactorTest where
  | prime
  | rough (gamma : ℝ)

def test (I : FactorTest) (x : ℝ) (n : ℕ) : ℝ :=
  match I with
  | .prime => if n.Prime then 1 else 0
  | .rough gamma => if rough (x ^ gamma) n then 1 else 0

def logCell (x S : ℝ) (n : ℕ) : Finset ℕ :=
  let delta := L x ^ (-S)
  let j : ℤ := ⌈Real.log n / delta⌉ - 1
  Finset.Ioc ⌊Real.exp ((j : ℝ) * delta)⌋₊ ⌊Real.exp (((j : ℝ) + 1) * delta)⌋₊

def proxyDenominator (x S : ℝ) (n : ℕ) : ℕ :=
  ((logCell x S n).filter (rough (W x))).card

def proxyConstant (I : FactorTest) (x S : ℝ) (n : ℕ) : ℝ :=
  (∑ m ∈ logCell x S n, test I x m) / proxyDenominator x S n

def proxy (I : FactorTest) (x S : ℝ) (n : ℕ) : ℝ :=
  if rough (W x) n then proxyConstant I x S n else 0

def proxyDifference (I : FactorTest) (x S lo hi : ℝ) : ℕ → ℂ :=
  fun n => if lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi then
    ((test I x n - proxy I x S n : ℝ) : ℂ) else 0

def TestAllowed (b kappa : ℝ) (I : FactorTest) : Prop :=
  match I with
  | .prime => True
  | .rough gamma => b ≤ gamma ∧ gamma ≤ 1 / 2 - kappa

def ProxyDiscrepancy : Prop :=
  ∀ b kappa B : ℝ, 0 < b → 0 < kappa → kappa < 1 / 50 → 0 < B →
    ∀ S : ℝ, 2 * B + 3 < S → ∀ᶠ x : ℝ in atTop,
      ∀ (I : FactorTest) (lo hi : ℝ), TestAllowed b kappa I →
        x ^ (b / 4) ≤ lo → lo ≤ hi → hi ≤ x ^ (1 - b / 4) →
        discrepancy x B (proxyDifference I x S lo hi) ∧
        (∀ n : ℕ, lo ≤ (n : ℝ) → (n : ℝ) ≤ hi →
          0 < proxyDenominator x S n ∧ 0 ≤ proxy I x S n ∧ proxy I x S n ≤ 1)

/-- eq:rough-density-definition, with finite Pi-volume for every simplex term. -/
def densityTerm (gamma w : ℝ) (l : ℕ) : ℝ :=
  ∫ t : Fin (l - 1) → ℝ,
    if (∀ i, gamma ≤ t i) ∧ (∑ i, t i) ≤ w - gamma then
      (w - ∑ i, t i)⁻¹ * ∏ i, (t i)⁻¹
    else 0

def roughDensity (gamma w : ℝ) : ℝ :=
  w⁻¹ + ∑ l ∈ Finset.Icc 2 ⌊w / gamma⌋₊, densityTerm gamma w l / (l.factorial : ℝ)

def singularSeries : ℝ :=
  2 * ∏' p : Nat.Primes, if p.val = 2 then 1 else 1 - (((p.val : ℝ) - 1)⁻¹) ^ 2

def SieveProducts : Prop :=
  0 < singularSeries ∧
  Tendsto (fun y : ℝ => shiftedSieveProduct y / sieveProduct y) atTop (nhds singularSeries)

def DensityIdentities : Prop :=
  ContinuousOn (fun v : ℝ × ℝ => roughDensity v.1 v.2) {v | 0 < v.1 ∧ v.1 < v.2} ∧
  (∀ b : ℝ, 0 < b → b < 1 / 2 →
    (∫ a : ℝ in b..(1 / 2 : ℝ), roughDensity a (1 - a) / a) = roughDensity b 1 - 1) ∧
  (∃ c K b₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ →
    roughDensity b 1 ≤ Real.exp (-Real.eulerMascheroniConstant) / b *
      (1 + K * Real.exp (-c / b)))

def ProxyDensities : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ kappa S : ℝ, 0 < kappa → kappa < 1 / 50 → 0 < S →
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ,
      x ^ (1 / 2 - 2 * kappa) ≤ (m : ℝ) → (m : ℝ) ≤ x ^ (1 / 2 + 2 * kappa) →
      proxyConstant .prime x S m ≤ K / (L x * sieveProduct (W x))) ∧
  (∀ b kappa S gamma gamma' eps : ℝ, 0 < b → 0 < kappa → kappa < 1 / 50 →
    0 < S → b ≤ gamma → gamma < gamma' → gamma' ≤ 1 / 2 - kappa → 0 < eps →
    ∀ᶠ x : ℝ in atTop, ∀ m n u : ℕ,
      m * n = 2 * u + 1 → x ≤ (u : ℝ) → (u : ℝ) ≤ 2 * x →
      gamma < Real.log n / L x → Real.log n / L x ≤ gamma' →
      proxyConstant (.rough gamma) x S m ≤
        (sSup ((fun a : ℝ => roughDensity gamma (1 - a)) '' Set.Icc gamma gamma') + eps) /
          (L x * sieveProduct (W x)))

structure ProxyInputs : Prop where
  discrepancy : ProxyDiscrepancy
  densities : ProxyDensities
  identities : DensityIdentities
  products : SieveProducts

/-- P8 boundary: no Type II input, so S is chosen after Type II's B. -/
abbrev proxy_inputs_statement : Prop :=
  ∀ (_hc : ClassicalInputs) (_hs : SieveInputs),
    ProxyInputs
end Erdos821.Blueprint

end
end

-- Source module Erdos821.Blueprint.Balanced
section
/-! P9: a positive two-variable sieve bound whose constant precedes the gap. -/
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable
namespace Erdos821.Blueprint
open Analytic

def balancedRoughSum (C : CandidateData) (x M N : ℝ) (jstar : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊).filter (rough (W x)),
    ∑ n ∈ (Finset.Ico ⌈N⌉₊ ⌈2 * N⌉₊).filter (rough (W x)),
      if Odd (m * n) ∧ 1 < m * n then C.weighted x jstar ((m * n - 1) / 2) else 0

def BalancedRoughBound (C : CandidateData) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ jstar : ℕ, C.j₀ ≤ jstar →
    ∀ᶠ x : ℝ in atTop, ∀ M N : ℝ,
      x ^ (0.46 : ℝ) ≤ M → M ≤ x ^ (0.54 : ℝ) →
      x ^ (0.46 : ℝ) ≤ N → N ≤ x ^ (0.54 : ℝ) →
      balancedRoughSum C x M N jstar ≤ K * C.mass x jstar * sieveProduct (W x) ^ 2

/-- P9 boundary. K does not depend on κ,b₁,jstar,S or later analytic accuracies. -/
abbrev balanced_rough_bound_statement : Prop :=
  ∀ (_hc : ClassicalInputs) (_hs : SieveInputs)
    (δ : ℝ) (C : CandidateData) (_hC : C.Geometry δ) (_hb : C.Bounds δ),
    BalancedRoughBound C
end Erdos821.Blueprint

end
end

-- Source module Erdos821.Supply
section
/-!
# The smooth shifted-prime supply

Theorem 1.2 of the source paper: for every fixed `0 < δ < 1/4`, at least `x ^ (1 - o(1))` primes
`p` with `2x < p ≤ 5x` have no prime factor of `p - 1` above `x ^ δ`.
-/

namespace Erdos821

open Filter

open scoped Classical in
/-- The primes `p` with `2x < p ≤ 5x` all of whose prime factors of `p - 1` are at most `x ^ δ`. -/
noncomputable def smoothShiftedPrimes (δ x : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊2 * x⌋₊ ⌊5 * x⌋₊).filter fun p =>
    p.Prime ∧ ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ δ

/-- Theorem 1.2 of the source, with `x ^ (1 - o(1))` written as: for every `σ > 0`, eventually at
least `x ^ (1 - σ)`. -/
def SmoothShiftedPrimeSupply : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ σ : ℝ, 0 < σ →
    ∀ᶠ x : ℝ in atTop, x ^ (1 - σ) ≤ ((smoothShiftedPrimes δ x).card : ℝ)

end Erdos821

end

-- Source module Erdos821.Blueprint.Extraction
section
/-! P10: subtract unbalanced and balanced composites, then remove the weights. -/
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.Blueprint
open Analytic

def PrimeExtraction (C : CandidateData) : Prop :=
  ∃ jstar : ℕ, C.j₀ ≤ jstar ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, c * C.mass x jstar / L x ≤ C.primeMass x jstar

/-- P10 analytic boundary. Choose κ using P9, b₁ and jstar next, B next, S last. -/
abbrev prime_extraction_statement : Prop :=
  ∀ (_hc : ClassicalInputs) (_hs : SieveInputs)
    (_hii : TypeIIEstimate) (_hp : ProxyInputs) (δ : ℝ) (C : CandidateData)
    (_hC : C.Geometry δ) (_hb : C.Bounds δ) (_htI : C.TypeI)
    (_hbal : BalancedRoughBound C),
    PrimeExtraction C
-- `count_from_weighted_mass` is proved in `Erdos821/Count/Count.lean`.

end Erdos821.Blueprint

end
end

-- Source module Erdos821.Count.Count
section
open Filter
open Erdos821.Blueprint.Analytic

attribute [local instance] Classical.propDecidable

noncomputable section

namespace Erdos821.Count

/-- For `y > 0`, `log y ≤ 2 * sqrt y`. From `log t ≤ t - 1` with `t = sqrt y`. -/
lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have htpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_cast
  rw [hlog]
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos htpos
  linarith [Real.sqrt_nonneg y]

/-- `L x = log x` tends to infinity. -/
lemma tendsto_L : Tendsto (Erdos821.Blueprint.Analytic.L) atTop atTop := by
  unfold Erdos821.Blueprint.Analytic.L
  exact Real.tendsto_log_atTop

/-- Eventually `L x` exceeds any constant. -/
lemma eventually_L_ge (C : ℝ) : ∀ᶠ x : ℝ in atTop, C ≤ Erdos821.Blueprint.Analytic.L x :=
  tendsto_L.eventually_ge_atTop C

/-- Eventually `sqrt (L x)` exceeds any nonnegative constant. -/
lemma eventually_sqrt_ge {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ x : ℝ in atTop, M ≤ Real.sqrt (Erdos821.Blueprint.Analytic.L x) := by
  have h : ∀ᶠ x : ℝ in atTop, M ^ 2 ≤ Erdos821.Blueprint.Analytic.L x :=
    eventually_L_ge (M ^ 2)
  filter_upwards [h] with x hx
  have hLnn : 0 ≤ Erdos821.Blueprint.Analytic.L x :=
    le_trans (sq_nonneg M) hx
  rw [Real.le_sqrt hM hLnn]
  exact hx

/-- Absorption of `L`-powers and `exp (K sqrt L)` into `x ^ σ`:
for fixed `K > 0`, `e`, `σ > 0`, `c > 0`, eventually
`L x ^ e * exp (K sqrt (L x)) * c⁻¹ ≤ x ^ σ`. -/
lemma absorb (K e σ c : ℝ) (hK : 0 < K) (hσ : 0 < σ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      Erdos821.Blueprint.Analytic.L x ^ e *
        Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) *
        c⁻¹ ≤ x ^ σ := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  -- Thresholds for `sqrt (L x)` and `L x`.
  set S : ℝ := max (3 * K / σ) (max (6 * e / σ) 0) with hSdef
  have hS1 : 3 * K / σ ≤ S := le_max_left _ _
  have hS2 : 6 * e / σ ≤ S :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hSnn : 0 ≤ S := by
    have h1 : 0 < 3 * K / σ := by positivity
    exact le_trans (le_of_lt h1) hS1
  -- `L x` must exceed `S ^ 2` (for the sqrt bounds), `1` (for sign control),
  -- and `3 log (c⁻¹) / σ` (for the constant).
  set C₀ : ℝ := max 1 (max (S ^ 2) (3 * Real.log (c⁻¹) / σ)) with hC₀def
  have hC1 : 1 ≤ C₀ := le_max_left _ _
  have hCS : S ^ 2 ≤ C₀ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hCc : 3 * Real.log (c⁻¹) / σ ≤ C₀ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  filter_upwards [eventually_L_ge C₀, eventually_ge_atTop (Real.exp 1)]
    with x hxL hxx
  have hexp1pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hxpos : 0 < x := lt_of_lt_of_le hexp1pos hxx
  have hLpos : 0 < Erdos821.Blueprint.Analytic.L x := by
    linarith [hxL, hC1]
  have hLnn : 0 ≤ Erdos821.Blueprint.Analytic.L x := le_of_lt hLpos
  have hLge1 : 1 ≤ Erdos821.Blueprint.Analytic.L x := le_trans hC1 hxL
  have hlogLnn : 0 ≤ Real.log (Erdos821.Blueprint.Analytic.L x) :=
    Real.log_nonneg hLge1
  have hsqrt_nn : 0 ≤ Real.sqrt (Erdos821.Blueprint.Analytic.L x) :=
    Real.sqrt_nonneg _
  -- `sqrt (L x) ≥ S`.
  have hsqrtS : S ≤ Real.sqrt (Erdos821.Blueprint.Analytic.L x) := by
    have hSq : S ^ 2 ≤ Erdos821.Blueprint.Analytic.L x := le_trans hCS hxL
    rw [Real.le_sqrt hSnn hLnn]
    exact hSq
  have hLsq : Erdos821.Blueprint.Analytic.L x =
      Real.sqrt (Erdos821.Blueprint.Analytic.L x) ^ 2 :=
    (Real.sq_sqrt hLnn).symm
  -- Three log-domain bounds, each `≤ (σ / 3) * L x`.
  have hB1 : K * Real.sqrt (Erdos821.Blueprint.Analytic.L x) ≤
      σ / 3 * Erdos821.Blueprint.Analytic.L x := by
    have hKle : K ≤ σ / 3 * Real.sqrt (Erdos821.Blueprint.Analytic.L x) := by
      have h1 : 3 * K / σ ≤ Real.sqrt (Erdos821.Blueprint.Analytic.L x) :=
        le_trans hS1 hsqrtS
      have hσ3 : 0 < σ / 3 := by linarith
      have heq : σ / 3 * (3 * K / σ) = K := by
        apply mul_right_cancel₀ hσne
        calc (σ / 3 * (3 * K / σ)) * σ
            = σ / 3 * ((3 * K / σ) * σ) := by ring
          _ = σ / 3 * (3 * K) := by rw [div_mul_cancel₀ (3 * K) hσne]
          _ = σ * K := by ring
          _ = K * σ := by ring
      calc K = σ / 3 * (3 * K / σ) := heq.symm
        _ ≤ σ / 3 * Real.sqrt (Erdos821.Blueprint.Analytic.L x) := by
            apply mul_le_mul_of_nonneg_left h1 (le_of_lt hσ3)
    calc K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)
        ≤ (σ / 3 * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) *
          Real.sqrt (Erdos821.Blueprint.Analytic.L x) :=
          mul_le_mul_of_nonneg_right hKle hsqrt_nn
      _ = σ / 3 * (Real.sqrt (Erdos821.Blueprint.Analytic.L x) ^ 2) := by ring
      _ = σ / 3 * Erdos821.Blueprint.Analytic.L x := by rw [Real.sq_sqrt hLnn]
  have hB2 : e * Real.log (Erdos821.Blueprint.Analytic.L x) ≤
      σ / 3 * Erdos821.Blueprint.Analytic.L x := by
    by_cases he : e ≤ 0
    · have h1 : e * Real.log (Erdos821.Blueprint.Analytic.L x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg he hlogLnn
      have h2 : 0 ≤ σ / 3 * Erdos821.Blueprint.Analytic.L x := by
        apply mul_nonneg _ hLnn
        linarith
      linarith
    · have hepos : 0 < e := lt_of_not_ge he
      have hlogle : Real.log (Erdos821.Blueprint.Analytic.L x) ≤
          2 * Real.sqrt (Erdos821.Blueprint.Analytic.L x) :=
        log_le_two_sqrt hLpos
      have h1 : e * Real.log (Erdos821.Blueprint.Analytic.L x) ≤
          e * (2 * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) :=
        mul_le_mul_of_nonneg_left hlogle (le_of_lt hepos)
      have h2 : e * (2 * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) ≤
          σ / 3 * Erdos821.Blueprint.Analytic.L x := by
        have heS : 6 * e / σ ≤ Real.sqrt (Erdos821.Blueprint.Analytic.L x) :=
          le_trans hS2 hsqrtS
        have hσ3 : 0 < σ / 3 := by linarith
        have he_le : 2 * e ≤ σ / 3 * Real.sqrt (Erdos821.Blueprint.Analytic.L x) := by
          have heq : 6 * e / σ * (σ / 3) = 2 * e := by
            calc 6 * e / σ * (σ / 3) = (6 * e / σ * σ) / 3 := by rw [← mul_div_assoc]
              _ = (6 * e) / 3 := by rw [div_mul_cancel₀ (6 * e) hσne]
              _ = 2 * e := by ring
          calc 2 * e = 6 * e / σ * (σ / 3) := heq.symm
            _ ≤ Real.sqrt (Erdos821.Blueprint.Analytic.L x) * (σ / 3) :=
                mul_le_mul_of_nonneg_right heS (le_of_lt hσ3)
            _ = σ / 3 * Real.sqrt (Erdos821.Blueprint.Analytic.L x) := by ring
        calc e * (2 * Real.sqrt (Erdos821.Blueprint.Analytic.L x))
            = (2 * e) * Real.sqrt (Erdos821.Blueprint.Analytic.L x) := by ring
          _ ≤ (σ / 3 * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) *
              Real.sqrt (Erdos821.Blueprint.Analytic.L x) :=
              mul_le_mul_of_nonneg_right he_le hsqrt_nn
          _ = σ / 3 * (Real.sqrt (Erdos821.Blueprint.Analytic.L x) ^ 2) := by ring
          _ = σ / 3 * Erdos821.Blueprint.Analytic.L x := by rw [Real.sq_sqrt hLnn]
      linarith
  have hB3 : Real.log (c⁻¹) ≤ σ / 3 * Erdos821.Blueprint.Analytic.L x := by
    by_cases hc1 : c ≥ 1
    · have hlogle : Real.log (c⁻¹) ≤ 0 := by
        rw [Real.log_inv]
        have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
        linarith
      have h2 : 0 ≤ σ / 3 * Erdos821.Blueprint.Analytic.L x := by
        apply mul_nonneg _ hLnn
        linarith
      linarith
    · have hclt : c < 1 := lt_of_not_ge hc1
      have h1 : 3 * Real.log (c⁻¹) / σ ≤ Erdos821.Blueprint.Analytic.L x :=
        le_trans hCc hxL
      have hσ3 : 0 < σ / 3 := by linarith
      have heq : σ / 3 * (3 * Real.log (c⁻¹) / σ) = Real.log (c⁻¹) := by
        apply mul_right_cancel₀ hσne
        calc (σ / 3 * (3 * Real.log (c⁻¹) / σ)) * σ
            = σ / 3 * ((3 * Real.log (c⁻¹) / σ) * σ) := by ring
          _ = σ / 3 * (3 * Real.log (c⁻¹)) := by rw [div_mul_cancel₀ (3 * Real.log (c⁻¹)) hσne]
          _ = Real.log (c⁻¹) * σ := by ring
      calc Real.log (c⁻¹) = σ / 3 * (3 * Real.log (c⁻¹) / σ) := heq.symm
        _ ≤ σ / 3 * Erdos821.Blueprint.Analytic.L x :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hσ3)
  have hlog_sum : e * Real.log (Erdos821.Blueprint.Analytic.L x) +
      K * Real.sqrt (Erdos821.Blueprint.Analytic.L x) + Real.log (c⁻¹) ≤
      σ * Erdos821.Blueprint.Analytic.L x := by
    have hσ3 : σ / 3 * Erdos821.Blueprint.Analytic.L x * 3 =
        σ * Erdos821.Blueprint.Analytic.L x := by ring
    linarith [hB1, hB2, hB3]
  -- Exponentiate.
  have hLrpow : Erdos821.Blueprint.Analytic.L x ^ e =
      Real.exp (Real.log (Erdos821.Blueprint.Analytic.L x) * e) :=
    Real.rpow_def_of_pos hLpos e
  have hxrpow : x ^ σ = Real.exp (Real.log x * σ) :=
    Real.rpow_def_of_pos hxpos σ
  have hLdef : Erdos821.Blueprint.Analytic.L x = Real.log x := rfl
  have hcInv : c⁻¹ = Real.exp (Real.log (c⁻¹)) :=
    (Real.exp_log (inv_pos.mpr hc)).symm
  calc Erdos821.Blueprint.Analytic.L x ^ e *
        Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) * c⁻¹
      = Real.exp (Real.log (Erdos821.Blueprint.Analytic.L x) * e +
          K * Real.sqrt (Erdos821.Blueprint.Analytic.L x) + Real.log (c⁻¹)) := by
        conv_lhs => rw [hLrpow, hcInv, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (Real.log x * σ) := by
        apply Real.exp_le_exp.mpr
        rw [← hLdef]
        linarith [hlog_sum]
    _ = x ^ σ := hxrpow.symm

/-- Eventually `2 ≤ x ^ δ` for `δ > 0`, via `L x ≥ log 2 / δ`. -/
lemma eventually_two_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := Real.log 2 / δ with hCdef
  filter_upwards [eventually_L_ge C, eventually_ge_atTop (Real.exp 1)]
    with x hxL hxx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxx
  have hxrpow : x ^ δ = Real.exp (Real.log x * δ) :=
    Real.rpow_def_of_pos hxpos δ
  have hLdef : Erdos821.Blueprint.Analytic.L x = Real.log x := rfl
  have h2 : (2 : ℝ) = Real.exp (Real.log 2) :=
    (Real.exp_log (by norm_num)).symm
  rw [h2, hxrpow]
  apply Real.exp_le_exp.mpr
  have h1 : Real.log 2 ≤ Erdos821.Blueprint.Analytic.L x * δ := by
    have hC_le : C ≤ Erdos821.Blueprint.Analytic.L x := hxL
    rw [hCdef] at hC_le
    have hδne : δ ≠ 0 := ne_of_gt hδ
    have : Real.log 2 / δ * δ = Real.log 2 := div_mul_cancel₀ _ hδne
    calc Real.log 2 = Real.log 2 / δ * δ := this.symm
      _ ≤ Erdos821.Blueprint.Analytic.L x * δ :=
          mul_le_mul_of_nonneg_right hC_le (le_of_lt hδ)
  rw [← hLdef]
  linarith [h1]

/-- Injection image: `2 * u + 1` lies in the smooth shifted primes when `u`
is supported, prime-generating, and `u`-smooth, given `2 ≤ x ^ δ`. -/
lemma mem_smooth_of_support {δ x : ℝ} (hx5 : 5 ≤ x)
    (h2le : (2 : ℝ) ≤ x ^ δ)
    {u : ℕ} (hxu : x ≤ (u : ℝ)) (hxu2 : (u : ℝ) ≤ 2 * x)
    (hprime : Nat.Prime (2 * u + 1))
    (hsmooth_u : ∀ q : ℕ, q.Prime → q ∣ u → (q : ℝ) ≤ x ^ δ) :
    (2 * u + 1) ∈ Erdos821.smoothShiftedPrimes δ x := by
  unfold Erdos821.smoothShiftedPrimes
  rw [Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨?_, ?_⟩, hprime, ?_⟩
  · -- `⌊2 * x⌋₊ < 2 * u + 1`
    have hfl : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * x :=
      Nat.floor_le (by positivity)
    have hlt : ((⌊2 * x⌋₊ : ℕ) : ℝ) < ((2 * u + 1 : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) * x ≤ 2 * (u : ℝ) := by linarith [hxu]
      have h2 : 2 * (u : ℝ) < 2 * (u : ℝ) + 1 := by linarith
      have h3 : ((2 * u + 1 : ℕ) : ℝ) = 2 * (u : ℝ) + 1 := by push_cast; ring
      linarith [hfl, h1, h2, h3]
    exact_mod_cast hlt
  · -- `2 * u + 1 ≤ ⌊5 * x⌋₊`
    have hle : ((2 * u + 1 : ℕ) : ℝ) ≤ 5 * x := by
      have h3 : ((2 * u + 1 : ℕ) : ℝ) = 2 * (u : ℝ) + 1 := by push_cast; ring
      have hx1 : (1 : ℝ) ≤ x := by linarith
      linarith [hxu2, hx1, h3]
    exact Nat.le_floor hle
  · -- smoothness of `(2 * u + 1) - 1 = 2 * u`
    intro q hq hqdvd
    have hsub : (2 * u + 1) - 1 = 2 * u := Nat.add_sub_cancel _ _
    rw [hsub] at hqdvd
    have hqdvd2 : q ∣ 2 * u := hqdvd
    rw [hq.dvd_mul] at hqdvd2
    cases hqdvd2 with
    | inl h2 =>
      have hq2 : q = 2 := by
        have h := (Nat.dvd_prime Nat.prime_two).mp h2
        cases h with
        | inl h1 => exact absurd h1 (hq.ne_one)
        | inr h2 => exact h2
      rw [hq2]
      exact h2le
    | inr hu => exact hsmooth_u q hq hu

/-- Pointwise prime-mass upper bound via the smooth count. -/
lemma primeMass_le_card_mul {δ x : ℝ} {C : Erdos821.Blueprint.CandidateData}
    {jstar : ℕ} {K : ℝ}
    (hx5 : 5 ≤ x) (h2le : (2 : ℝ) ≤ x ^ δ)
    (hup : ∀ u : ℕ, C.weighted x jstar u ≤
      Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)))
    (hsupp : ∀ u : ℕ, C.weighted x jstar u ≠ 0 →
      x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x ∧
        ∀ p : ℕ, p.Prime → p ∣ u → (p : ℝ) ≤ x ^ δ) :
    C.primeMass x jstar ≤
      ((Erdos821.smoothShiftedPrimes δ x).card : ℝ) *
        Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) := by
  open Erdos821.Blueprint.CandidateData in
  -- Abbreviations for the two Finsets and the maximal weight.
  set F : Finset ℕ :=
    (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => Nat.Prime (2 * u + 1)) with hFdef
  set S : Finset ℕ :=
    F.filter (fun u => C.weighted x jstar u ≠ 0) with hSdef
  set T : Finset ℕ := Erdos821.smoothShiftedPrimes δ x with hTdef
  set W : ℝ := Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) with hWdef
  have hprime_eq : C.primeMass x jstar = ∑ u ∈ F, C.weighted x jstar u := rfl
  have hSF : S ⊆ F := Finset.filter_subset _ _
  have hsum_eq : ∑ u ∈ F, C.weighted x jstar u = ∑ u ∈ S, C.weighted x jstar u := by
    symm
    apply Finset.sum_subset hSF
    intro u huF huS
    have hne : ¬ (C.weighted x jstar u ≠ 0) := by
      intro hne
      exact huS (Finset.mem_filter.mpr ⟨huF, hne⟩)
    exact not_ne_iff.mp hne
  have hsum_le : ∑ u ∈ S, C.weighted x jstar u ≤ (S.card : ℝ) * W := by
    have h := Finset.sum_le_card_nsmul S (fun u => C.weighted x jstar u) W
      (fun u _ => hup u)
    rw [nsmul_eq_mul] at h
    exact h
  have hcard_le : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun u => 2 * u + 1)
    · -- MapsTo
      intro u huS
      have huS_fin : u ∈ S := Finset.mem_coe.mp huS
      have huF : u ∈ F := hSF huS_fin
      have hprime : Nat.Prime (2 * u + 1) :=
        (Finset.mem_filter.mp huF).2
      have hwne : C.weighted x jstar u ≠ 0 :=
        (Finset.mem_filter.mp huS_fin).2
      obtain ⟨hxu, hxu2, hsmooth⟩ := hsupp u hwne
      have hmem := mem_smooth_of_support hx5 h2le hxu hxu2 hprime hsmooth
      show (2 * u + 1) ∈ (T : Set ℕ)
      rw [hTdef]
      exact Finset.mem_coe.mpr hmem
    · -- InjOn
      intro a _ b _ hab
      dsimp only at hab
      omega
  have hWnn : 0 ≤ W := le_of_lt (Real.exp_pos _)
  calc C.primeMass x jstar = ∑ u ∈ S, C.weighted x jstar u := by
          rw [hprime_eq, hsum_eq]
    _ ≤ (S.card : ℝ) * W := hsum_le
    _ ≤ (T.card : ℝ) * W := by
          apply mul_le_mul_of_nonneg_right _ hWnn
          exact_mod_cast hcard_le

end Erdos821.Count

/-- P10 elementary boundary proof: from weighted bounds and prime extraction,
inject `u ↦ 2 * u + 1` and absorb `L`-losses into `x ^ σ`. -/
theorem Erdos821.Blueprint.count_from_weighted_mass (δ : ℝ) (hδ : 0 < δ)
    (C : Erdos821.Blueprint.CandidateData)
    (hb : C.Bounds δ) (hp : Erdos821.Blueprint.PrimeExtraction C) :
    ∀ σ : ℝ, 0 < σ → ∀ᶠ x : ℝ in atTop,
      x ^ (1 - σ) ≤ ((Erdos821.smoothShiftedPrimes δ x).card : ℝ) := by
  open Erdos821.Blueprint.CandidateData in
  open Erdos821.Count in
  intro σ hσ
  rcases hb with ⟨K, CA, cmin, cmax, hK, _, _, hBounds⟩
  rcases hp with ⟨jstar, hjstar, c, hc, hPrime⟩
  have hBj := hBounds jstar hjstar
  have hAbs := Erdos821.Count.absorb K (CA + 1) σ c hK hσ hc
  have hTwo := Erdos821.Count.eventually_two_le_rpow hδ
  have hGe5 : ∀ᶠ x : ℝ in atTop, (5 : ℝ) ≤ x := Filter.eventually_ge_atTop 5
  filter_upwards [hBj, hPrime, hAbs, hTwo, hGe5] with x hB hP hA h2 h5
  rcases hB with ⟨hmass_lo, _, _, _, hup, hsupp_full⟩
  -- Simplify support to the upper smoothness bound only.
  have hsupp : ∀ u : ℕ, C.weighted x jstar u ≠ 0 →
      x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x ∧
        ∀ q : ℕ, q.Prime → q ∣ u → (q : ℝ) ≤ x ^ δ := by
    intro u hu
    obtain ⟨hxu, hxu2, hs⟩ := hsupp_full u hu
    exact ⟨hxu, hxu2, fun q hq hqdvd => (hs q hq hqdvd).2⟩
  have hxpos : 0 < x := by linarith
  have hxnn : 0 ≤ x := le_of_lt hxpos
  have hLpos : 0 < Erdos821.Blueprint.Analytic.L x :=
    Real.log_pos (by linarith : (1 : ℝ) < x)
  have hLnn : 0 ≤ Erdos821.Blueprint.Analytic.L x := le_of_lt hLpos
  have hWpos : 0 < Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) :=
    Real.exp_pos _
  have hWnn : 0 ≤ Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) :=
    le_of_lt hWpos
  -- Upper bound: prime mass by smooth count times maximal weight.
  have hle1 : C.primeMass x jstar ≤
      ((Erdos821.smoothShiftedPrimes δ x).card : ℝ) *
        Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) :=
    Erdos821.Count.primeMass_le_card_mul h5 h2 hup hsupp
  -- Lower bound chain: `c * (x * L ^ (-CA)) / L ≤ card * W`.
  have hLneg : Erdos821.Blueprint.Analytic.L x ^ (-CA) =
      (Erdos821.Blueprint.Analytic.L x ^ CA)⁻¹ :=
    Real.rpow_neg hLnn CA
  have hLrpow_pos : 0 < Erdos821.Blueprint.Analytic.L x ^ CA :=
    Real.rpow_pos_of_pos hLpos CA
  have hLneg_pos : 0 < Erdos821.Blueprint.Analytic.L x ^ (-CA) :=
    Real.rpow_pos_of_pos hLpos (-CA)
  have hlow : c * (x * Erdos821.Blueprint.Analytic.L x ^ (-CA)) /
      Erdos821.Blueprint.Analytic.L x ≤
      ((Erdos821.smoothShiftedPrimes δ x).card : ℝ) *
        Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) := by
    have h1 : c * (x * Erdos821.Blueprint.Analytic.L x ^ (-CA)) ≤
        c * C.mass x jstar := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hc)
      exact hmass_lo
    have h3 : c * (x * Erdos821.Blueprint.Analytic.L x ^ (-CA)) /
        Erdos821.Blueprint.Analytic.L x ≤
        c * C.mass x jstar / Erdos821.Blueprint.Analytic.L x := by
      have hLinvnn : 0 ≤ (Erdos821.Blueprint.Analytic.L x)⁻¹ :=
        inv_nonneg.mpr (le_of_lt hLpos)
      calc c * (x * Erdos821.Blueprint.Analytic.L x ^ (-CA)) /
            Erdos821.Blueprint.Analytic.L x
          = (c * (x * Erdos821.Blueprint.Analytic.L x ^ (-CA))) *
            (Erdos821.Blueprint.Analytic.L x)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ (c * C.mass x jstar) * (Erdos821.Blueprint.Analytic.L x)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 hLinvnn
        _ = c * C.mass x jstar / Erdos821.Blueprint.Analytic.L x := by
            rw [div_eq_mul_inv]
    exact le_trans h3 (le_trans hP hle1)
  -- Combine with absorption to get `x ^ (1 - σ) ≤ card`.
  have hLadd : Erdos821.Blueprint.Analytic.L x ^ (CA + 1) =
      Erdos821.Blueprint.Analytic.L x ^ CA *
        Erdos821.Blueprint.Analytic.L x := by
    have h := Real.rpow_add hLpos CA (1 : ℝ)
    rwa [Real.rpow_one] at h
  have hLadd_pos : 0 < Erdos821.Blueprint.Analytic.L x ^ (CA + 1) :=
    Real.rpow_pos_of_pos hLpos (CA + 1)
  set D : ℝ := Erdos821.Blueprint.Analytic.L x ^ (CA + 1) *
    Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) * c⁻¹ with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]
    exact mul_pos (mul_pos hLadd_pos hWpos) (inv_pos.mpr hc)
  have hDnn : 0 ≤ D := le_of_lt hDpos
  have hAle : D ≤ x ^ σ := hA
  -- `x / D ≤ card`: from `hlow` via `x / D = (c * (x * L ^ (-CA)) / L) / W`.
  have hEq : x / D =
      (c * (x * Erdos821.Blueprint.Analytic.L x ^ (-CA)) /
        Erdos821.Blueprint.Analytic.L x) /
        Real.exp (K * Real.sqrt (Erdos821.Blueprint.Analytic.L x)) := by
    rw [hDdef, hLadd, hLneg]
    field_simp
  have hxD : x / D ≤ ((Erdos821.smoothShiftedPrimes δ x).card : ℝ) := by
    rw [hEq]
    exact (div_le_iff₀ hWpos).mpr hlow
  -- `x ^ (1 - σ) = x / x ^ σ ≤ x / D`.
  have hxσpos : 0 < x ^ σ := Real.rpow_pos_of_pos hxpos σ
  have hrw : x ^ (1 - σ) = x / x ^ σ := by
    have h1 : x ^ (1 - σ) = x ^ (1 : ℝ) / x ^ σ := Real.rpow_sub hxpos 1 σ
    rwa [Real.rpow_one] at h1
  calc x ^ (1 - σ) = x / x ^ σ := hrw
    _ ≤ x / D :=
        div_le_div_of_nonneg_left hxnn hDpos hAle
    _ ≤ ((Erdos821.smoothShiftedPrimes δ x).card : ℝ) := hxD

/-- Explicit type agreement check with the blueprint interface. -/
example (δ : ℝ) (hδ : 0 < δ) (C : Erdos821.Blueprint.CandidateData)
    (hb : C.Bounds δ) (hp : Erdos821.Blueprint.PrimeExtraction C)
    (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (1 - σ) ≤ ((Erdos821.smoothShiftedPrimes δ x).card : ℝ) :=
  Erdos821.Blueprint.count_from_weighted_mass δ hδ C hb hp σ hσ

end
end
