module

public import IVCore
public import IVColumn
public import DenseForward

@[expose] public section

/-!
# Paper IV. Review targets

The rational pair theorem and its index are in IVCore. This file
derives the first-column membership test and the full classification,
including groups that are not finitely generated.
-/

namespace PaperIV

open Claim.IV Claim.Greenberg Route.DenseIV

theorem membership (q : ℚ) (h0 : 0 < |q|) (h4 : |q| < 4) (g : SL ℚ) :
    g ∈ Γ q ↔ g ∈ SL₂ (rationalsAt q.den) ∧
      (∃ a ∈ rationalsAt q.den, g.val 0 0 = 1 + (q.num:ℚ)*a) ∧
      (∃ c ∈ rationalsAt q.den, g.val 1 0 = (q.num:ℚ)*c) := by
  change g ∈ (Γ q : Set (SL ℚ)) ↔ _
  rw [(exact_group q h0 h4).1,first_column]

theorem dense_classification (G : Subgroup (SL ℚ)) :
    (DenseReal G ∧ ∃ u ∈ G, u ≠ 1 ∧ u.val.trace = 2) ↔
      ∃ S : Set ℕ, S.Nonempty ∧ Primes S ∧ Form G S :=
  classification interval G

theorem support (G : Subgroup (SL ℚ)) (S : Set ℕ)
    (hs : Primes S) (hne : S.Nonempty) (h : Form G S) :
    S = {p | p.Prime ∧ UnboundedAt G p} ∧
      (Group.FG G ↔ S.Finite) ∧
      (∀ hf : S.Finite, G.Commensurable (SL₂ (rationalsAt (∏ p ∈ hf.toFinset, p)))) :=
  ⟨form_places hs h,finite_iff hs hne h,form_comm hs hne h⟩

theorem canonical (G : Subgroup (SL ℚ)) (hd : DenseReal G)
    (hu : ∃ u ∈ G, u ≠ 1 ∧ u.val.trace = 2) :
    (placesOf G).Nonempty ∧ Form G (placesOf G) ∧
      G.Commensurable (SL₂ (ringOf (placesOf G))) ∧
      G.IsFiniteRelIndex integral ∧ (Group.FG G ↔ (placesOf G).Finite) := by
  obtain ⟨S,hne,hs,h⟩ := (dense_classification G).mp ⟨hd,hu⟩
  rw [←form_places hs h]
  exact ⟨hne,h,form_comm_ring h,form_integral h,finite_iff hs hne h⟩

#print axioms exact_group
#print axioms membership
#print axioms dense_classification
#print axioms support
#print axioms canonical

end PaperIV
