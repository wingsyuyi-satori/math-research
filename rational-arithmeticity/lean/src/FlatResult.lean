module

public import FlatSegment
public import SpecSlab

@[expose] public section

/-!
# Uniform real distribution for coded rational alphabets

This proof works with the original list samples and rational matrix
heights. The auxiliary energies and radii occur only in the proof.
-/

noncomputable section
namespace Route.Flat

open Finset


open Filter

theorem real_estimate : Growth.Estimate := by
  by_contra h
  obtain ⟨ε,K,T,he,hk,ht,⟨C⟩⟩ := failures h
  obtain ⟨W,H,hW⟩ := obstruction_sequence C he hk (large_energy C he hk)
  let a := min (ε/2000) (1/200)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have hs : a < 1/100 :=
    lt_of_le_of_lt (min_le_right _ (1/200:ℝ)) (by norm_num)
  have hi : 18-ε/4 < 18*(1-16*a) := by
    have hh : a ≤ ε/2000 := min_le_left _ _
    linarith
  obtain ⟨m,P⟩ := precision ht ha hs
  obtain ⟨k,v,hv⟩ := assemble (S:=sequence C) (W:=W) ha hs
    (fun _ h₁ h₂ => H.segment P h₁ h₂) _ hi
  obtain ⟨i,hl,hu⟩ := (hv.and (hW k)).exists
  exact (lt_irrefl _) (hu _ _ hl)

#print axioms real_estimate

end Route.Flat
