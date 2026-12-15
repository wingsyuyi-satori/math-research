module

public import IVCoordinates

@[expose] public section

/-!
# The reciprocal translation and the integral sections in Paper IV

This file isolates the nonintegral upper translation that motivated the
argument and checks the scope paragraph that follows the two proofs.
All congruences in the integral section are literal integer divisibilities.
-/

namespace PaperIV.Statement

open Claim.IV hiding SL
open Claim.Greenberg
open LU.Arithmetic

theorem upper_iff (q : ℚ) (h0 : 0 < |q|) (h4 : |q| < 4) (z : ℚ) :
    upper z ∈ pair 1 q ↔ z ∈ rationalsAt q.den := by
  rw [pair_eq, PaperIV.membership q h0 h4]
  constructor
  · exact fun h => h.1 0 1
  intro hz
  refine ⟨?_,⟨0, (rationalsAt _).zero_mem, by simp [upper]⟩,
    ⟨0, (rationalsAt _).zero_mem, by simp [upper]⟩⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper,hz]

theorem reciprocal (q : ℚ) (h0 : 0 < |q|) (h4 : |q| < 4) (ht : 1 < q.den) :
    upper (1/(q.den : ℚ)) ∈ pair 1 q ∧ ∀ a : ℤ, 1/(q.den : ℚ) ≠ (a : ℚ) := by
  constructor
  · rw [upper_iff q h0 h4, one_div]
    exact Subring.subset_closure (Set.mem_singleton _)
  intro a ha
  rw [one_div] at ha
  have hd := congrArg Rat.den ha
  rw [Rat.inv_natCast_den_of_pos q.den_pos, Rat.den_intCast] at hd
  exact ht.ne hd.symm

theorem integral_section (q : ℚ) (h0 : 0 < |q|) (h4 : |q| < 4) (g : SL) :
    g ∈ pair 1 q ⊓ ambient 1 ↔
      (∀ i j, ∃ a : ℤ, g.val i j = (a : ℚ)) ∧
      (∀ i, ∃ a : ℤ, g.val i 0 - (1 : M) i 0 = (q.num : ℚ) * (a : ℚ)) := by
  rw [Subgroup.mem_inf, (theoremA q h0 h4).1, fixesColumn, ambient_eq, ambient_eq]
  have hi : g ∈ SL₂ (rationalsAt 1) ↔ ∀ i j, ∃ a : ℤ, g.val i j = (a : ℚ) := by
    rw [Certified.IV.rat_ring Nat.one_pos]
    exact Width.integral_iff
  rw [hi]
  constructor
  · rintro ⟨⟨_,hcol⟩,h⟩
    refine ⟨h,?_⟩
    intro i
    obtain ⟨x,hx,he⟩ := hcol i
    have hx' : x ∈ Local.loc q.den := by rwa [← Certified.IV.rat_ring q.den_pos]
    have hz : g.val i 0 - (1 : M) i 0 ∈ Local.loc 1 := by
      apply (Local.loc 1).sub_mem (Width.integer_iff.mpr (h i 0))
      rw [Matrix.one_apply]
      split
      · exact (Local.loc 1).one_mem
      · exact (Local.loc 1).zero_mem
    obtain ⟨z,hz⟩ := Width.integer_iff.mp hz
    obtain ⟨a,ha⟩ := Local.cancel_level q.reduced hx' (hz.symm.trans he)
    exact ⟨a, by rw [hz, ha, Int.cast_mul]⟩
  rintro ⟨h,hcol⟩
  refine ⟨⟨?_,?_⟩,h⟩
  · intro i j
    obtain ⟨a,ha⟩ := h i j
    rw [ha]
    exact intCast_mem _ _
  intro i
  obtain ⟨a,ha⟩ := hcol i
  exact ⟨_,intCast_mem _ a,ha⟩

theorem section_index (q : ℚ) (h0 : 0 < |q|) (h4 : |q| < 4) :
    (pair 1 q ⊓ ambient 1).IsFiniteRelIndex (ambient 1) ∧
    ((pair 1 q ⊓ ambient 1).relIndex (ambient 1) : ℚ) =
      (q.num : ℚ)^2 * ∏ p ∈ q.num.natAbs.primeFactors, (1 - 1/(p : ℚ)^2) := by
  rw [pair_eq, ambient_eq]
  obtain ⟨_,hf,hc⟩ := PaperIV.exact_group q h0 h4
  have he : (cut q).relIndex integral = (Γ q).relIndex (SL₂ (rationalsAt q.den)) := by
    rcases (show 1 ≤ q.den from q.den_pos).eq_or_lt with ht|ht
    · have hsub : Γ q ≤ integral := by
        unfold integral
        rw [ht]
        exact fun _ hg => ((PaperIV.membership q h0 h4 _).mp hg).1
      rw [cut, inf_eq_left.mpr hsub, ← ht]
      rfl
    exact Certified.Greenberg.index_cut ht
  change (cut q).IsFiniteRelIndex integral ∧ ((cut q).relIndex integral : ℚ) = _
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, he]
  exact ⟨hf.relIndex_ne_zero,hc⟩

theorem section_case (q : ℚ) (h0 : 0 < |q|) (h4 : |q| < 4) (ht : 1 < q.den) :
    SectionHypotheses q ∧
      realGroup (Γ q) ≤ Subgroup.Commensurable.commensurator (realGroup (cut q)) ∧
      (realGroup (cut q)).Commensurable (realGroup integral) := by
  have hi : Interior q := ⟨h0,h4,ht⟩
  exact ⟨Certified.Greenberg.hypotheses hi, Certified.Greenberg.comm_cut q,
    Certified.Greenberg.interval_sections.mp PaperIV.interval q hi (Certified.Greenberg.hypotheses hi)⟩

theorem dense_section (G : Subgroup SL) (h : realDenseUnipotent G) :
    Finite ((ambient 1) ⧸ (G ⊓ ambient 1).subgroupOf (ambient 1)) := by
  obtain ⟨hd,hu⟩ := (real_iff G).mp h
  rw [ambient_eq]
  apply Subgroup.finiteIndex_iff_finite_quotient.mp
  apply Subgroup.isFiniteRelIndex_iff_finiteIndex.mp
  exact (PaperIV.canonical G hd hu).2.2.2.1.inf (by unfold integral; infer_instance)

#print axioms upper_iff
#print axioms reciprocal
#print axioms integral_section
#print axioms section_index
#print axioms section_case
#print axioms dense_section

end PaperIV.Statement
