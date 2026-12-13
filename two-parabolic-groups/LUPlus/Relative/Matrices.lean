module

public import LyndonUllman.Abstract
public import LUPlus.Relative.Rational
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

/-!
# Kim–Koberda normalization

Conjugating by the coordinate swap exchanges the two off-diagonal entries.
The rational lower generator becomes the complex upper generator with
parameter q, and the rational upper generator becomes the lower generator
with parameter 1.
-/
namespace LU.Relative

private abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ
private abbrev MatC := Matrix (Fin 2) (Fin 2) ℂ
private abbrev swapTwo : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private noncomputable def swapSL : SL2C →* SL2C where
  toFun X := ⟨Matrix.reindexAlgEquiv ℂ ℂ swapTwo X.val,
    (Matrix.det_reindexAlgEquiv ℂ ℂ swapTwo X.val).trans X.property⟩
  map_one' := Subtype.ext (map_one (Matrix.reindexAlgEquiv ℂ ℂ swapTwo))
  map_mul' X Y := Subtype.ext (map_mul (Matrix.reindexAlgEquiv ℂ ℂ swapTwo) X.val Y.val)

private noncomputable def swapCast : SL2Q →* SL2C :=
  swapSL.comp (Matrix.SpecialLinearGroup.map (Rat.castHom ℂ))

private theorem swapCast_apply (X : SL2Q) (i j : Fin 2) :
    (swapCast X : MatC) i j = ((X (swapTwo i) (swapTwo j) : ℚ) : ℂ) := by
  rw [swapCast, MonoidHom.comp_apply]
  change (Matrix.reindexAlgEquiv ℂ ℂ swapTwo
    (Matrix.SpecialLinearGroup.map (Rat.castHom ℂ) X : MatC)) i j = _
  rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    swapTwo, Equiv.symm_swap]
  rfl

private theorem swapCast_injective : Function.Injective swapCast := by
  intro X Y he
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  obtain ⟨i, rfl⟩ := swapTwo.surjective i
  obtain ⟨j, rfl⟩ := swapTwo.surjective j
  have h := congrArg (fun g : SL2C => (g : MatC) i j) he
  simpa only [swapCast_apply, Rat.cast_inj] using h

private theorem swapCast_lower (q : ℚ) :
    swapCast (generatorsQ q false) =
      ⟨!![1, (q : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩ := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [swapCast_apply]
  fin_cases i <;> fin_cases j <;> simp [swapTwo, generatorsQ]

private theorem swapCast_upper (q : ℚ) :
    swapCast (generatorsQ q true) =
      ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [swapCast_apply]
  fin_cases i <;> fin_cases j <;> simp [swapTwo, generatorsQ]

/-- The Kim–Koberda Main Conjecture for the explicit subgroup of SL₂(ℂ). -/
theorem kim_koberda (q : ℚ) (hpos : 0 < |q|) (hb : |q| < 4) :
    ¬ IsFreeGroup (Subgroup.closure ({
      ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩,
      ⟨!![1, (q : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩} :
      Set (Matrix.SpecialLinearGroup (Fin 2) ℂ))) := by
  have hq := abs_pos.mp hpos
  let f := swapCast.comp (representationQ q)
  have hn : ¬ Function.Injective f := by
    intro hi
    exact not_injectiveQ_of_relation (rational_relation q hq hb) (fun _ _ h => hi (congrArg swapCast h))
  have hnc : f (FreeGroup.of false) * f (FreeGroup.of true) ≠
      f (FreeGroup.of true) * f (FreeGroup.of false) := by
    intro he
    simp only [f, MonoidHom.comp_apply, ← map_mul swapCast] at he
    exact representationQ_noncomm hq (swapCast_injective he)
  have hh := not_isFreeGroup_range_of_noncomm f hnc hn
  rw [show f = swapCast.comp (representationQ q) from rfl, MonoidHom.range_comp,
    representationQ_range_eq_closure, Set.pair_comm, MonoidHom.map_closure, Set.image_pair,
    swapCast_lower, swapCast_upper] at hh
  exact hh

/-- The full subgroup statement, with both matrices written out. The
    statement uses only standard mathematical objects from mathlib. -/
theorem rational_matrices (q : ℚ) (h : 0 < |q|) (hb : |q| < 4) :
    ¬ IsFreeGroup (Subgroup.closure
      ({⟨!![1, 0; q, 1], by simp [Matrix.det_fin_two]⟩,
        ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩} :
        Set (Matrix.SpecialLinearGroup (Fin 2) ℚ))) :=
  not_isFreeGroup_closureQ (abs_pos.mp h)
    (not_injectiveQ_of_relation (rational_relation q (abs_pos.mp h) hb))

/-- Stated using only mathlib objects in the hypotheses and conclusion.
    The generator values determine the homomorphism uniquely. -/
theorem explicit_kernel (q : ℚ) (h : 0 < |q|) (b : |q| < 4)
    (f : FreeGroup Bool →* Matrix.SpecialLinearGroup (Fin 2) ℚ)
    (hA : (f (FreeGroup.of false) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; q, 1])
    (hB : (f (FreeGroup.of true) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1]) :
    ∃ g : FreeGroup Bool, g ≠ 1 ∧ f g = 1 := by
  have e : f = LU.representationQ q := by
    apply FreeGroup.ext_hom
    intro x
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    cases x
    · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M i j)
        (hA.trans (LU.representationQ_lower q).symm)
    · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M i j)
        (hB.trans (LU.representationQ_upper q).symm)
  rw [e]
  exact rational_kernel q (abs_pos.mp h) b

end LU.Relative
