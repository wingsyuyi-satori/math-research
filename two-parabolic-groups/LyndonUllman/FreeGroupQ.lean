module

public import LyndonUllman.FreeGroup

@[expose] public section

/-! The canonical representation of the free group on two generators in SL₂(ℚ). -/
namespace LU

abbrev SL2Q := Matrix.SpecialLinearGroup (Fin 2) ℚ

def generatorsQ (q : ℚ) : Bool → SL2Q
  | false => ⟨!![1, 0; q, 1], by simp [Matrix.det_fin_two]⟩
  | true => ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

def representationQ (q : ℚ) : FreeGroup Bool →* SL2Q :=
  FreeGroup.lift (generatorsQ q)

@[simp] theorem representationQ_lower (q : ℚ) :
    (representationQ q (FreeGroup.of false) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; q, 1] := by
  rw [representationQ, FreeGroup.lift_apply_of]
  rfl

@[simp] theorem representationQ_upper (q : ℚ) :
    (representationQ q (FreeGroup.of true) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] := by
  rw [representationQ, FreeGroup.lift_apply_of]
  rfl

noncomputable def realEmbedding : SL2Q →* SL2R :=
  Matrix.SpecialLinearGroup.map (Rat.castHom ℝ)

theorem realEmbedding_apply (X : SL2Q) (i j : Fin 2) :
    (realEmbedding X : Mat) i j = ((X i j : ℚ) : ℝ) := by
  rw [realEmbedding, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rfl

theorem realEmbedding_injective : Function.Injective realEmbedding := by
  intro X Y he
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hh : (realEmbedding X : Mat) i j = (realEmbedding Y : Mat) i j := by rw [he]
  rw [realEmbedding_apply, realEmbedding_apply] at hh
  exact Rat.cast_inj.mp hh

theorem realEmbedding_representationQ (q : ℚ) :
    realEmbedding.comp (representationQ q) = representation (q : ℝ) := by
  apply FreeGroup.ext_hom
  intro x
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [MonoidHom.comp_apply, realEmbedding_apply, representationQ, FreeGroup.lift_apply_of]
  cases x <;> fin_cases i <;> fin_cases j <;>
    simp [generatorsQ, Matrix.SpecialLinearGroup.coe_mk]

theorem kernelQ_of_relation {q : ℚ}
    (hr : ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval (q : ℝ) w = 1) :
    ∃ g : FreeGroup Bool, g ≠ 1 ∧ representationQ q g = 1 := by
  obtain ⟨g, hne, hg⟩ := kernel_of_relation hr
  refine ⟨g, hne, realEmbedding_injective ?_⟩
  rw [← realEmbedding_representationQ, MonoidHom.comp_apply] at hg
  exact hg.trans (map_one realEmbedding).symm

theorem not_injectiveQ_of_relation {q : ℚ}
    (hr : ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval (q : ℝ) w = 1) :
    ¬ Function.Injective (representationQ q) := by
  obtain ⟨g, hne, hg⟩ := kernelQ_of_relation hr
  exact fun hi => hne (hi (hg.trans (map_one (representationQ q)).symm))

end LU
