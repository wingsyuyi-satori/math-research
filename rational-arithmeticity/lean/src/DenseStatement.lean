module

public import IVBase.Support

@[expose] public section

/-!
# Paper IV. Dense rational groups containing a unipotent

The support may be infinite. A congruence subgroup is required both
to be integral over the displayed ring and to contain one principal
level. A change of basis is by a nonsingular rational matrix.
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg

def Primes (S : Set ℕ) : Prop := ∀ p ∈ S, Nat.Prime p

def ringOf (S : Set ℕ) : Subring ℚ :=
  Subring.closure ((fun p : ℕ => (p:ℚ)⁻¹) '' S)

def Principal (R : Subring ℚ) (m : ℕ) (g : SL ℚ) : Prop :=
  ∀ i j, ∃ x ∈ R, g.val i j = (1 : Matrix (Fin 2) (Fin 2) ℚ) i j + (m:ℚ)*x

def Contains (G : Subgroup (SL ℚ)) (R : Subring ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ g : SL ℚ, Principal R m g → g ∈ G

def Congruence (G : Subgroup (SL ℚ)) (R : Subring ℚ) : Prop :=
  G ≤ SL₂ R ∧ Contains G R

def Form (G : Subgroup (SL ℚ)) (S : Set ℕ) : Prop :=
  ∃ (P : Matrix (Fin 2) (Fin 2) ℚ) (hp : P.det ≠ 0),
    Congruence (G.map (basis P hp).toMonoidHom) (ringOf S)

def UnipotentIn (G : Subgroup (SL ℚ)) : Prop :=
  ∃ u ∈ G, u ≠ 1 ∧ u.val.trace = 2

def placesOf (G : Subgroup (SL ℚ)) : Set ℕ :=
  {p | p.Prime ∧ UnboundedAt G p}

def Classification : Prop :=
  ∀ G : Subgroup (SL ℚ), (DenseReal G ∧ UnipotentIn G) ↔
    ∃ S : Set ℕ, S.Nonempty ∧ Primes S ∧ Form G S

end Route.DenseIV
