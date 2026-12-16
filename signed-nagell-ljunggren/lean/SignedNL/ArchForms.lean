import SignedNL.Integral
import SignedNL.Fees

/-! Constant-mark archimedean forms in reciprocal coordinates. In the
difference kernel the two intervals may touch. The endpoint is discarded
only inside an equality of interval integrals. -/
namespace SignedNL
open Real MeasureTheory Set intervalIntegral
noncomputable section
namespace Cell

def proper (i : Cell) : Prop := 0 < i.l ∧ i.l < i.h
def entropy (u : ℝ) := (u * log u - (u-1)*log (u-1))/(u-1)

def diagonalForm (G : ℝ) (i : Cell) :=
  i.b^2 * (i.h-i.l) * (entropy (i.h/i.l)-G)/2

def differenceForm (i j : Cell) :=
  if i.h ≤ j.l then
    i.b*j.b * (∫ x in i.l..i.h, ∫ y in j.l..j.h, (y-x)⁻¹)/2
  else 0

def sumForm (i j : Cell) :=
  i.b*j.b * (∫ x in i.l..i.h, ∫ y in j.l..j.h, (x+y)⁻¹)/4

theorem diagonal_eq {i : Cell} (hi : i.proper) (G : ℝ) :
    i.diagonalForm G = i.diagonal G := by
  obtain ⟨hl,h⟩ := hi
  have hh := hl.trans h
  have hd := sub_pos.mpr h
  have eq : i.h/i.l-1=(i.h-i.l)/i.l := div_sub_one hl.ne'
  unfold diagonalForm entropy diagonal F
  rw [eq,log_div hh.ne' hl.ne',log_div hd.ne' hl.ne']
  field_simp
  ring

private theorem logMinus (d a b : ℝ) :
    IntervalIntegrable (fun x => log (d-x)) volume a b := by
  have h : IntervalIntegrable log volume (d-a) (d-b) := intervalIntegrable_log'
  simpa only [sub_sub_cancel] using h.comp_sub_left d

private theorem logPlus (d a b : ℝ) :
    IntervalIntegrable (fun x => log (x+d)) volume a b := by
  have h : IntervalIntegrable log volume (a+d) (b+d) := intervalIntegrable_log'
  simpa only [add_sub_cancel_right] using h.comp_add_right d

theorem difference_eq {i j : Cell} (hi : i.proper) (hj : j.proper) :
    i.differenceForm j = i.cross j := by
  unfold differenceForm cross
  split
  next he =>
    have ht : (∫ x in i.l..i.h, ∫ y in j.l..j.h, (y-x)⁻¹) =
        ∫ x in i.l..i.h, log (j.h-x) - log (j.l-x) := by
      apply integral_congr_uIoo
      rw [uIoo_of_le hi.2.le]
      intro x hx
      have h1 := sub_pos.mpr (hx.2.trans_le he)
      have h2 := sub_pos.mpr ((hx.2.trans_le he).trans hj.2)
      dsimp
      rw [integral_comp_sub_right (fun y : ℝ => y⁻¹),integral_inv_of_pos h1 h2,
        log_div h2.ne' h1.ne']
    rw [ht,integral_sub (logMinus _ _ _) (logMinus _ _ _),
      integral_comp_sub_left log,integral_comp_sub_left log,integral_log,integral_log]
    unfold F
    ring
  rfl

theorem sum_eq {i j : Cell} (hi : i.proper) (hj : j.proper) :
    i.sumForm j = i.reflection j := by
  have ht : (∫ x in i.l..i.h, ∫ y in j.l..j.h, (x+y)⁻¹) =
      ∫ x in i.l..i.h, log (x+j.h) - log (x+j.l) := by
    apply integral_congr_uIoo
    rw [uIoo_of_le hi.2.le]
    intro x hx
    have h1 := add_pos (hi.1.trans hx.1) hj.1
    have h2 := add_pos (hi.1.trans hx.1) (hj.1.trans hj.2)
    dsimp
    rw [integral_comp_add_left (fun y : ℝ => y⁻¹),integral_inv_of_pos h1 h2,
      log_div h2.ne' h1.ne']
  rw [sumForm,reflection,ht,integral_sub (logPlus _ _ _) (logPlus _ _ _),
    integral_comp_add_right log,integral_comp_add_right log,integral_log,integral_log]
  unfold F
  ring

theorem pairs_congr (cs : List Cell) {f g : Cell → Cell → ℝ}
    (h : ∀ i ∈ cs, ∀ j ∈ cs, f i j = g i j) : pairs f cs = pairs g cs := by
  unfold pairs
  congr 1
  apply List.map_congr_left
  intro i hi
  congr 1
  exact List.map_congr_left (h i hi)
end Cell

namespace Profile
def sameForm (a : Profile) (G : ℝ) :=
  (a.cells.map (Cell.diagonalForm G)).sum - Cell.pairs Cell.differenceForm a.cells
def reflectionForm (a : Profile) := Cell.pairs Cell.sumForm a.cells

theorem proper (a : Profile) : ∀ i ∈ a.cells, i.proper := by
  cases a <;> norm_num [cells,Cell.proper]

theorem same_eq (a : Profile) (G : ℝ) : a.sameForm G = a.same G := by
  have h : a.cells.map (Cell.diagonalForm G) = a.cells.map (Cell.diagonal G) :=
    List.map_congr_left fun i hi => Cell.diagonal_eq (a.proper i hi) G
  rw [sameForm,same,h]
  exact congrArg (_ - ·) (Cell.pairs_congr a.cells fun i hi j hj =>
    Cell.difference_eq (a.proper i hi) (a.proper j hj))

theorem reflection_eq (a : Profile) : a.reflectionForm = a.reflect :=
  Cell.pairs_congr a.cells fun i hi j hj => Cell.sum_eq (a.proper i hi) (a.proper j hj)
end Profile

end
end SignedNL
