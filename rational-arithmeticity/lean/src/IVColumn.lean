module

public import IVBase.Support
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Reading the level as a first-column condition

The determinant-one equation supplies the second diagonal congruence.
This argument uses just the definitions of the theorem and mathlib.
-/

namespace PaperIV

open Claim.IV

theorem first_column {s : ℤ} {t : ℕ} {g : SL ℚ} :
    g ∈ level s t ↔ g ∈ SL₂ (rationalsAt t) ∧
      (∃ a ∈ rationalsAt t, g.val 0 0 = 1 + (s:ℚ)*a) ∧
      (∃ c ∈ rationalsAt t, g.val 1 0 = (s:ℚ)*c) := by
  let R := rationalsAt t
  have hs : (s:ℚ) ∈ R := intCast_mem R s
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,he⟩
    refine ⟨?_,⟨a,ha,by rw [he];rfl⟩,⟨c,hc,by rw [he];rfl⟩⟩
    intro i j
    rw [he]
    fin_cases i <;> fin_cases j
    · exact R.add_mem R.one_mem (R.mul_mem hs ha)
    · exact hb
    · exact R.mul_mem hs hc
    · exact R.add_mem R.one_mem (R.mul_mem hs hd)
  rintro ⟨hg,⟨a,ha,hx⟩,⟨c,hc,hy⟩⟩
  let d := c*g.val 0 1 - a*g.val 1 1
  have hd : d ∈ R := R.sub_mem (R.mul_mem hc (hg 0 1)) (R.mul_mem ha (hg 1 1))
  have he : g.val 1 1 = 1+(s:ℚ)*d := by
    have ht := g.property
    rw [Matrix.det_fin_two,hx,hy] at ht
    unfold d
    linear_combination ht
  refine ⟨a,g.val 0 1,c,d,ha,hg 0 1,hc,hd,?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact hx
  · rfl
  · exact hy
  · exact he

#print axioms first_column

end PaperIV
