module

public import LyndonUllman.FreeGroupQ
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.GroupTheory.Perm.Finite

@[expose] public section

/-!
# Non-freeness as an abstract group

A noncommutative free group maps onto the free group on two generators.
For a quotient of the latter, such a surjection forces the original quotient
map to be injective. We prove this Hopfian property by extending left
translations along a finite path to permutations of its vertices.
-/
namespace LU

namespace FreeSeparation

variable {α : Type*} [DecidableEq α]

private def vertices : List (α × Bool) → Finset (FreeGroup α)
  | [] => {1}
  | x :: w => insert (FreeGroup.mk (x :: w)) (vertices w)

private theorem one_mem (w : List (α × Bool)) : 1 ∈ vertices w := by
  induction w with
  | nil => simp [vertices]
  | cons x w ih => exact Finset.mem_insert_of_mem ih

private theorem mk_mem (w : List (α × Bool)) : FreeGroup.mk w ∈ vertices w := by
  cases w with
  | nil => exact one_mem []
  | cons x w => exact Finset.mem_insert_self _ _

omit [DecidableEq α] in
/-- Extend left translation by a generator on the part where it stays in S. -/
private theorem extend_translation (S : Finset (FreeGroup α)) (a : α) :
    ∃ σ : Equiv.Perm S, ∀ x y : S, FreeGroup.of a * x.val = y.val → σ x = y := by
  let D := {x : S // FreeGroup.of a * x.val ∈ S}
  let f : D → S := fun x => x.val
  let g : D → S := fun x => ⟨FreeGroup.of a * x.val.val, x.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ, ?_⟩
  intro x y h
  have hx : FreeGroup.of a * x.val ∈ S := h.symm ▸ y.property
  exact (hσ ⟨x, hx⟩).trans (Subtype.ext h)

private theorem walk (S : Finset (FreeGroup α)) (σ : α → Equiv.Perm S)
    (hσ : ∀ a (x y : S), FreeGroup.of a * x.val = y.val → σ a x = y)
    (e : S) (he : e.val = 1) (w : List (α × Bool)) (hw : vertices w ⊆ S) :
    ((FreeGroup.lift σ (FreeGroup.mk w)) e).val = FreeGroup.mk w := by
  induction w with
  | nil =>
    change ((FreeGroup.lift σ 1) e).val = 1
    rw [map_one, Equiv.Perm.one_apply, he]
  | cons x w ih =>
    have htail : vertices w ⊆ S := fun _ h => hw (Finset.mem_insert_of_mem h)
    let z : S := (FreeGroup.lift σ (FreeGroup.mk w)) e
    have hz : z.val = FreeGroup.mk w := ih htail
    let y : S := ⟨FreeGroup.mk (x :: w), hw (mk_mem _)⟩
    have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    suffices hh : (FreeGroup.lift σ (FreeGroup.mk [x])) z = y by
      rw [hx, map_mul, Equiv.Perm.mul_apply]
      exact (congrArg Subtype.val hh).trans hx
    rcases x with ⟨a, b⟩
    cases b with
    | true =>
      change (FreeGroup.lift σ (FreeGroup.of a)) z = y
      rw [FreeGroup.lift_apply_of]
      exact hσ a z y (by rw [hz]; exact hx.symm)
    | false =>
      have hneg : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
        change FreeGroup.mk [(a, false)] = (FreeGroup.mk [(a, true)])⁻¹
        rw [FreeGroup.inv_mk]
        rfl
      rw [hneg, map_inv, FreeGroup.lift_apply_of]
      have hh : σ a y = z := by
        apply hσ a
        rw [hz]
        change FreeGroup.of a * FreeGroup.mk ((a, false) :: w) = FreeGroup.mk w
        rw [hx, hneg, mul_inv_cancel_left]
      exact (σ a).symm_apply_eq.mpr hh.symm

omit [DecidableEq α] in
/-- Any nonidentity element can be detected by a finite permutation group. -/
theorem separate (x : FreeGroup α) (hx : x ≠ 1) :
    ∃ (S : Finset (FreeGroup α)) (ρ : FreeGroup α →* Equiv.Perm S), ρ x ≠ 1 := by
  classical
  let S := vertices x.toWord
  let e : S := ⟨1, one_mem _⟩
  choose σ hσ using extend_translation S
  refine ⟨S, FreeGroup.lift σ, ?_⟩
  intro h
  have hw := walk S σ hσ e rfl x.toWord (Finset.Subset.refl S)
  rw [FreeGroup.mk_toWord, h, Equiv.Perm.one_apply] at hw
  exact hx hw.symm

omit [DecidableEq α] in
/-- A surjective endomorphism of a free group of finite rank is injective. -/
theorem hopfian [Finite α] (f : FreeGroup α →* FreeGroup α)
    (hf : Function.Surjective f) : Function.Injective f := by
  intro x y h
  by_contra hne
  obtain ⟨S, ρ, hρ⟩ := separate (x / y) (mt div_eq_one.mp hne)
  let H := FreeGroup α →* Equiv.Perm S
  let : Finite H := Finite.of_injective
    (FreeGroup.lift.symm : H → (α → Equiv.Perm S)) (FreeGroup.lift.symm.injective)
  let pre : H → H := fun ψ => ψ.comp f
  have hi : Function.Injective pre := by
    intro ψ χ hψχ
    apply MonoidHom.ext
    intro z
    obtain ⟨w, rfl⟩ := hf z
    exact DFunLike.congr_fun hψχ w
  obtain ⟨ψ, hψ⟩ := Finite.surjective_of_injective hi ρ
  apply hρ
  rw [← hψ]
  change ψ (f (x / y)) = 1
  rw [map_div, div_eq_one.mpr h, map_one]

end FreeSeparation

private theorem commute_of_small_basis {α : Type*} [Subsingleton α] (x y : FreeGroup α) :
    x * y = y * x := by
  cases isEmpty_or_nonempty α with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    let : Unique α := uniqueOfSubsingleton h.some
    apply FreeGroup.mulEquivIntOfUnique.injective
    rw [map_mul, map_mul, mul_comm]

private theorem surj_free_bool {G : Type*} [Group G] [IsFreeGroup G]
    (h : ∃ x y : G, x * y ≠ y * x) :
    ∃ f : G →* FreeGroup Bool, Function.Surjective f := by
  classical
  let α := IsFreeGroup.Generators G
  let e : G ≃* FreeGroup α := IsFreeGroup.toFreeGroup G
  have hα : Nontrivial α := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hα
    obtain ⟨x, y, hxy⟩ := h
    apply hxy
    apply e.injective
    rw [map_mul, map_mul]
    exact commute_of_small_basis _ _
  obtain ⟨a, b, hab⟩ := nontrivial_iff.mp hα
  let t : α → Bool := fun x => decide (x = a)
  have ht : Function.Surjective t := by
    rintro (_ | _)
    · exact ⟨b, by simp [t, hab.symm]⟩
    · exact ⟨a, by simp [t]⟩
  exact ⟨(FreeGroup.map t).comp e.toMonoidHom, (FreeGroup.map_surjective ht).comp e.surjective⟩

theorem representationQ_noncomm {q : ℚ} (hne : q ≠ 0) :
    representationQ q (FreeGroup.of false) * representationQ q (FreeGroup.of true) ≠
      representationQ q (FreeGroup.of true) * representationQ q (FreeGroup.of false) := by
  intro h
  have hh := congrArg (fun g : SL2Q => (g : Matrix (Fin 2) (Fin 2) ℚ) 1 1) h
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hh
  exact hne hh

/-- A noncommuting pair in a group with a nontrivial relation generates
a subgroup which is not even abstractly free. -/
theorem not_isFreeGroup_range_of_noncomm {G : Type*} [Group G]
    (f : FreeGroup Bool →* G)
    (hnc : f (FreeGroup.of false) * f (FreeGroup.of true) ≠
      f (FreeGroup.of true) * f (FreeGroup.of false))
    (hr : ¬ Function.Injective f) : ¬ IsFreeGroup f.range := by
  intro hfree
  have h : ∃ x y : f.range, x * y ≠ y * x := by
    refine ⟨f.rangeRestrict (FreeGroup.of false), f.rangeRestrict (FreeGroup.of true), ?_⟩
    exact fun he => hnc (congrArg Subtype.val he)
  obtain ⟨g, hg⟩ := surj_free_bool h
  have hi := FreeSeparation.hopfian (g.comp f.rangeRestrict)
    (hg.comp f.rangeRestrict_surjective)
  apply hr
  intro x y he
  apply hi
  exact congrArg g (Subtype.ext he)

theorem not_isFreeGroup_rangeQ {q : ℚ} (hne : q ≠ 0)
    (hr : ¬ Function.Injective (representationQ q)) :
    ¬ IsFreeGroup (representationQ q).range :=
  not_isFreeGroup_range_of_noncomm _ (representationQ_noncomm hne) hr

/-- The image is the subgroup generated by the two explicit matrices. -/
theorem representationQ_range_eq_closure (q : ℚ) :
    (representationQ q).range =
      Subgroup.closure ({generatorsQ q false, generatorsQ q true} : Set SL2Q) := by
  rw [representationQ, FreeGroup.range_lift_eq_closure]
  apply congrArg Subgroup.closure
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨(_ | _), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

theorem not_isFreeGroup_closureQ {q : ℚ} (hne : q ≠ 0)
    (hr : ¬ Function.Injective (representationQ q)) :
    ¬ IsFreeGroup (Subgroup.closure ({generatorsQ q false, generatorsQ q true} : Set SL2Q)) := by
  rw [← representationQ_range_eq_closure]
  exact not_isFreeGroup_rangeQ hne hr

end LU
