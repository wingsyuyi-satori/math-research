module

public import PaperIIRuns
public import LyndonUllman.FreeGroup

@[expose] public section

/-!
# Syllable budgets and a cut lifted through arbitrary free cancellation
-/
namespace PaperII.Runs
open LU LU.Continuant

variable {u v w : Word}

def join (u v : Word) : ℕ :=
  match u.getLast?, v.head? with
  | some x, some y => if upper x = upper y then 1 else 0
  | _, _ => 0

@[simp] theorem σ_nil : σ [] = 0 := rfl
@[simp] theorem σ_one (x : Letter) : σ [x] = 1 := rfl

theorem σ_join (u v : Word) : σ (u++v) + join u v = σ u + σ v := by
  induction u with
  | nil => simp [join]
  | cons x u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons y v =>
        rw [List.cons_append,List.nil_append,σ_step,σ_one]
        simp only [join,List.getLast?_singleton,List.head?_cons]
        split <;> omega
    | cons y u =>
      rw [List.cons_append,List.cons_append,σ_step,σ_step x y u]
      have he : join (x::y::u) v = join (y::u) v := by simp [join]
      rw [he]
      rw [List.cons_append] at ih
      omega

theorem σ_subadd (u v : Word) : σ (u++v) ≤ σ u + σ v :=
  (Nat.le_add_right _ _).trans_eq (σ_join u v)

theorem σ_cut (u v : Word) : σ u + σ v ≤ σ (u++v) + 1 := by
  have he : join u v ≤ 1 := by
    unfold join
    split
    · split <;> decide
    all_goals decide
  rw [← σ_join]
  omega

theorem σ_length (w : Word) : σ w ≤ w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have h := σ_subadd [x] w
    rw [σ_one,List.singleton_append] at h
    rw [List.length_cons]
    omega

@[simp] theorem upper_inv (x : Letter) : upper x.inv = upper x := by cases x <;> rfl

theorem join_inv (u v : Word) : join (invWord v) (invWord u) = join u v := by
  simp only [join,invWord,List.getLast?_map,List.head?_map,List.getLast?_reverse,
    List.head?_reverse]
  cases v.head? <;> cases u.getLast? <;> simp [eq_comm]

@[simp] theorem σ_inv (w : Word) : σ (invWord w) = σ w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have he : σ (invWord [x]) = 1 := rfl
    have h1 := σ_join (invWord w) (invWord [x])
    have h2 := σ_join [x] w
    rw [join_inv,← invWord_append,ih,he] at h1
    rw [σ_one] at h2
    rw [← List.singleton_append]
    omega

theorem free_append (u v : Word) : freeWord (u++v) = freeWord u * freeWord v := by
  simp only [freeWord,List.map_append,FreeGroup.mul_mk]

theorem free_inv (w : Word) : freeWord (invWord w) = (freeWord w)⁻¹ := by
  rw [freeWord,freeWord,FreeGroup.inv_mk]
  simp only [invWord,FreeGroup.invRev,List.map_reverse,List.map_map]
  congr 3
  funext x
  cases x <;> rfl

theorem free_eval (h : freeWord u = freeWord v) (q : ℝ) : eval q u = eval q v := by
  rw [← representation_eval,← representation_eval,h]

theorem free_eq (hu : Reduced u) (hv : Reduced v) (h : freeWord u = freeWord v) : u = v := by
  have he := congrArg FreeGroup.toWord h
  rw [freeWord,freeWord,FreeGroup.toWord_mk,FreeGroup.toWord_mk,hu.signed.reduce_eq,
    hv.signed.reduce_eq] at he
  have hi : Function.Injective signed := by
    intro x y
    cases x <;> cases y <;> simp [signed]
  exact (List.map_injective_iff.mpr hi) he

theorem visit (hr : Reduced (u++v)) (hw : freeWord w = freeWord (u++v)) :
    ∃ x y, w = x++y ∧ freeWord x = freeWord u ∧ freeWord y = freeWord v := by
  obtain ⟨z,hz,h'⟩ := FreeGroup.Red.exact.mp hw
  have he := hr.signed.red_iff_eq.mp h'
  rw [he,List.map_append] at hz
  obtain ⟨l,r,hl,hl',hr'⟩ := FreeGroup.Red.to_append_iff.mp hz
  obtain ⟨x,y,hxy,rfl,rfl⟩ := List.map_eq_append_iff.mp hl
  exact ⟨x,y,hxy,FreeGroup.Red.exact.mpr ⟨_,hl',FreeGroup.Red.refl⟩,
    FreeGroup.Red.exact.mpr ⟨_,hr',FreeGroup.Red.refl⟩⟩

end PaperII.Runs
