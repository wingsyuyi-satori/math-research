module

public import IVTheorems
public import IVNorm

@[expose] public section

/-!
# Matching the Paper IV proofs with the independent specifications

The following checks use the actual map from SL₂ over the localized ring,
the ordinary coset space, rational conjugacy, nilpotence and p-adic norms.
-/

namespace PaperIV.Statement

open Claim.Greenberg Route.DenseIV LU.Arithmetic.Greenberg
open Claim.IV hiding SL

theorem ambient_eq (t : ℕ) : ambient t = SL₂ (rationalsAt t) := by
  let R := rationalsAt t
  ext g
  constructor
  · rintro ⟨a, rfl⟩ i j
    exact (a.val i j).property
  intro hg
  let a : Matrix (Fin 2) (Fin 2) R := fun i j => ⟨g.val i j, hg i j⟩
  have ha : a.det = 1 := by
    apply Subtype.ext
    rw [Matrix.det_fin_two]
    exact (Matrix.det_fin_two g.val).symm.trans g.property
  exact ⟨⟨a,ha⟩,rfl⟩

theorem pair_eq (q : ℚ) : pair 1 q = Γ q := by
  rw [pair, Set.pair_comm]
  rfl

theorem column_iff (q : ℚ) (g : SL) :
    fixesColumn q g ↔ g ∈ SL₂ (rationalsAt q.den) ∧
      (∃ a ∈ rationalsAt q.den, g.val 0 0 = 1 + (q.num:ℚ)*a) ∧
      (∃ c ∈ rationalsAt q.den, g.val 1 0 = (q.num:ℚ)*c) := by
  unfold fixesColumn
  rw [ambient_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := h 0
    obtain ⟨c,hc,hf⟩ := h 1
    refine ⟨⟨a,ha,?_⟩,⟨c,hc,?_⟩⟩
    · simpa [sub_eq_iff_eq_add', Matrix.one_apply] using he
    · simpa [Matrix.one_apply] using hf
  rintro ⟨⟨a,ha,he⟩,⟨c,hc,hf⟩⟩ i
  fin_cases i
  · exact ⟨a,ha,by simp [he, Matrix.one_apply]⟩
  · exact ⟨c,hc,by simp [hf]⟩

theorem theoremA : TheoremA := by
  intro q h0 h4
  rw [pair_eq]
  constructor
  · intro g
    exact (PaperIV.membership q h0 h4 g).trans (column_iff q g).symm
  unfold indexFormula
  rw [ambient_eq]
  obtain ⟨_,hf,hi⟩ := PaperIV.exact_group q h0 h4
  exact ⟨fun g hg => ((PaperIV.membership q h0 h4 g).mp hg).1,
    Subgroup.finiteIndex_iff_finite_quotient.mp
      (Subgroup.isFiniteRelIndex_iff_finiteIndex.mp hf),hi⟩

theorem real_iff (G : Subgroup SL) :
    realDenseUnipotent G ↔ DenseReal G ∧ UnipotentIn G := by
  unfold realDenseUnipotent UnipotentIn
  simp only [nilpotent_iff]
  rfl

theorem arithmetic_iff (G : Subgroup SL) (S : Set ℕ) :
    arithmetic G S ↔ S.Nonempty ∧ Primes S ∧ Form G S := by
  constructor
  · rintro ⟨hne,hs,P,hp,m,hm,hint,hlev⟩
    refine ⟨hne,hs,P,hp,?_,m,hm,?_⟩
    · rintro _ ⟨g,hg,rfl⟩ i j
      exact (mem_ring hs).mpr (hint g hg i j)
    intro x hx
    let g := (basis P hp).symm x
    have he : basis P hp g = x := (basis P hp).apply_symm_apply x
    refine ⟨g,hlev g ?_,he⟩
    intro i j
    obtain ⟨z,hz,hij⟩ := hx i j
    refine ⟨z,(mem_ring hs).mp hz,?_⟩
    rw [← basis_val P hp, he, Matrix.sub_apply, hij, add_sub_cancel_left]
  rintro ⟨hne,hs,P,hp,hint,m,hm,hlev⟩
  refine ⟨hne,hs,P,hp,m,hm,?_,?_⟩
  · intro g hg i j
    exact (mem_ring hs).mp (hint (show basis P hp g ∈ G.map (basis P hp).toMonoidHom from ⟨g,hg,rfl⟩) i j)
  intro g hg
  have h : Principal (ringOf S) m (basis P hp g) := by
    intro i j
    obtain ⟨z,hz,hij⟩ := hg i j
    rw [Matrix.sub_apply, sub_eq_iff_eq_add'] at hij
    exact ⟨z,(mem_ring hs).mpr hz,hij⟩
  obtain ⟨x,hx,he⟩ := hlev _ h
  exact (basis P hp).injective he ▸ hx

theorem primes_eq (G : Subgroup SL) : placesOf G = unboundedPrimes G := by
  ext p
  apply and_congr_right
  intro hp
  exact (Denominator.entry_unbounded hp).trans (norm_iff G p hp).symm

theorem theoremB : TheoremB := by
  intro G
  constructor
  · rw [real_iff]
    exact (PaperIV.dense_classification G).trans
      (exists_congr fun S => (arithmetic_iff G S).symm)
  intro S h
  obtain ⟨hne,hs,hf⟩ := (arithmetic_iff G S).mp h
  obtain ⟨hu,hfg,hc⟩ := PaperIV.support G S hs hne hf
  refine ⟨hu.trans (primes_eq G),hfg,?_⟩
  intro hfin
  rw [ambient_eq]
  exact hc hfin

#print axioms theoremA
#print axioms theoremB

end PaperIV.Statement
