module

public import LyndonUllman.Words
public import LyndonUllman.Algebra
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

/-!
# Interpretation in Mathlib's free group on two generators

The generator `false` is the lower unipotent and `true` the upper unipotent.
The Boolean in the second coordinate of a signed letter records its sign.
-/
namespace LU

abbrev SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The matrices assigned to the two generators. -/
def generators (q : ℝ) : Bool → SL2R
  | false => ⟨!![1, 0; q, 1], by simp [Matrix.det_fin_two]⟩
  | true => ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The canonical homomorphism sending the free generators to A and B. -/
def representation (q : ℝ) : FreeGroup Bool →* SL2R :=
  FreeGroup.lift (generators q)

@[simp] theorem representation_lower (q : ℝ) :
    (representation q (FreeGroup.of false) : Mat) = !![1, 0; q, 1] := by
  rw [representation, FreeGroup.lift_apply_of]
  rfl

@[simp] theorem representation_upper (q : ℝ) :
    (representation q (FreeGroup.of true) : Mat) = !![1, 1; 0, 1] := by
  rw [representation, FreeGroup.lift_apply_of]
  rfl

def signed : Letter → Bool × Bool
  | .a => (false, true)
  | .ai => (false, false)
  | .b => (true, true)
  | .bi => (true, false)

def freeWord (w : Word) : FreeGroup Bool := FreeGroup.mk (w.map signed)

theorem Reduced.signed {w : Word} (hw : Reduced w) :
    FreeGroup.IsReduced (w.map LU.signed) := by
  rw [FreeGroup.IsReduced, List.isChain_map]
  apply List.IsChain.imp _ hw
  intro x y
  cases x <;> cases y <;> decide

theorem freeWord_ne_one {w : Word} (hw : Reduced w) (hne : w ≠ []) :
    freeWord w ≠ 1 := by
  intro h
  have h' := FreeGroup.toWord_eq_nil_iff.mpr h
  rw [freeWord, FreeGroup.toWord_mk, hw.signed.reduce_eq] at h'
  exact hne (List.map_eq_nil_iff.mp h')

theorem representation_signed (q : ℝ) (x : Letter) :
    (representation q (FreeGroup.mk [signed x]) : Mat) = mat q x := by
  rw [representation, FreeGroup.lift_mk, List.map_singleton, List.prod_singleton]
  cases x with
  | a => rfl
  | b => rfl
  | ai =>
      change ((generators q false)⁻¹ : SL2R).val = A (-q)
      exact (Matrix.SpecialLinearGroup.coe_inv (generators q false)).trans
        ((Matrix.adjugate_fin_two (A q)).trans (by simp [A]))
  | bi =>
      change ((generators q true)⁻¹ : SL2R).val = !![1, -1; 0, 1]
      exact (Matrix.SpecialLinearGroup.coe_inv (generators q true)).trans
        ((Matrix.adjugate_fin_two B).trans (by simp [B]))

theorem representation_eval (q : ℝ) (w : Word) :
    (representation q (freeWord w) : Mat) = eval q w := by
  induction w with
  | nil =>
    change (representation q 1 : Mat) = eval q []
    rw [map_one, Matrix.SpecialLinearGroup.coe_one, eval_nil]
  | cons x w ih =>
    have hx : freeWord (x :: w) = FreeGroup.mk [signed x] * freeWord w := by
      rw [freeWord, freeWord, FreeGroup.mul_mk]
      rfl
    rw [hx, map_mul, Matrix.SpecialLinearGroup.coe_mul, ih, representation_signed, eval_cons]

theorem kernel_of_relation {q : ℝ}
    (hr : ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval q w = 1) :
    ∃ g : FreeGroup Bool, g ≠ 1 ∧ representation q g = 1 := by
  obtain ⟨w, hw, hne, he⟩ := hr
  refine ⟨freeWord w, freeWord_ne_one hw hne, ?_⟩
  apply Subtype.ext
  exact (representation_eval q w).trans he

theorem not_injective_of_relation {q : ℝ}
    (hr : ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval q w = 1) :
    ¬ Function.Injective (representation q) := by
  obtain ⟨g, hne, hg⟩ := kernel_of_relation hr
  exact fun hi => hne (hi (hg.trans (map_one (representation q)).symm))

end LU
