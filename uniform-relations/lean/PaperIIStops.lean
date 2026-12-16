module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
/-!
# A stopping construction for a finite weighted alphabet

Letters are listed in the order in which they are read from the right
of a matrix word. A finite depth bound is part of the construction.
-/
namespace PaperII.Stop
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

def value (c : α → ℝ) (l : List α) := (l.map c).prod

def branch (S : Finset α) (T : α → Finset (List α)) :=
  S.biUnion fun a => (T a).image (List.cons a)

def leaves (S : Finset α) (c : α → ℝ) : ℕ → ℝ → Finset (List α)
  | 0, _ => {[]}
  | n+1, x => if x ≤ 1 then {[]} else
      branch S (fun a => leaves S c n (x/c a))

variable {S : Finset α} {c : α → ℝ} {T : α → Finset (List α)} {n : ℕ} {x β : ℝ}
  {l u v : List α} {a : α}

omit [DecidableEq α] in
@[simp] theorem nil_value : value c [] = 1 := by simp [value]
omit [DecidableEq α] in
@[simp] theorem cons_value : value c (a::l) = c a * value c l := by simp [value]
omit [DecidableEq α] in
@[simp] theorem append_value : value c (l++u) = value c l * value c u := by simp [value]

theorem branch_iff : l ∈ branch S T ↔ ∃ a ∈ S, ∃ t ∈ T a, l = a::t := by
  simp [branch,eq_comm]

theorem branch_cons : a::l ∈ branch S T ↔ a ∈ S ∧ l ∈ T a := by
  simp [branch_iff]

theorem branch_nil : [] ∉ branch S T := by simp [branch_iff]

theorem leaves_cons : a::l ∈ leaves S c (n+1) x ↔
    1 < x ∧ a ∈ S ∧ l ∈ leaves S c n (x/c a) := by
  rw [leaves]
  split_ifs with h
  · simp [not_lt.mpr h]
  simp [branch_cons,lt_of_not_ge h]

theorem leaves_nil : [] ∈ leaves S c (n+1) x ↔ x ≤ 1 := by
  rw [leaves]
  split_ifs with h <;> simp [h,branch_nil]

theorem letters (hl : l ∈ leaves S c n x) : ∀ a ∈ l, a ∈ S := by
  induction n generalizing l x with
  | zero => simp [leaves] at hl; simp [hl]
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      obtain ⟨_,ha,h⟩ := leaves_cons.mp hl
      exact List.forall_mem_cons.mpr ⟨ha,ih h⟩

theorem prefix_free (hu : u ∈ leaves S c n x) (hv : u++v ∈ leaves S c n x) : v = [] := by
  induction n generalizing u x with
  | zero =>
    simp only [leaves,mem_singleton] at hu hv
    simpa [hu] using hv
  | succ n ih =>
    cases u with
    | nil =>
      have hx := leaves_nil.mp hu
      simpa [leaves,hx] using hv
    | cons a u => exact ih (leaves_cons.mp hu).2.2 (leaves_cons.mp hv).2.2

theorem branch_sum (S : Finset α) (T : α → Finset (List α)) (f : List α → ℝ) :
    (∑ l ∈ branch S T, f l) = ∑ a ∈ S, ∑ l ∈ T a, f (a::l) := by
  rw [branch,sum_biUnion]
  · exact sum_congr rfl fun a _ => sum_image (show Function.Injective (List.cons a) from fun _ _ h => (List.cons.inj h).2).injOn
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro l ha hb
  obtain ⟨u,_,hu⟩ := mem_image.mp ha
  obtain ⟨v,_,hv⟩ := mem_image.mp hb
  exact hab (List.cons.inj (hu.trans hv.symm)).1

omit [DecidableEq α] in
theorem value_pos (hc : ∀ a ∈ S, 0 < c a) (hl : ∀ a ∈ l, a ∈ S) : 0 < value c l := by
  induction l with
  | nil => exact one_pos
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := List.forall_mem_cons.mp hl
    rw [cons_value]
    exact mul_pos (hc _ h1) (ih h2)

theorem mass (hc : ∀ a ∈ S, 0 < c a) (hs : 1 ≤ ∑ a ∈ S, (c a)^β)
    (n : ℕ) (x : ℝ) :
    1 ≤ ∑ l ∈ leaves S c n x, (value c l)^β := by
  induction n generalizing x with
  | zero => simp [leaves]
  | succ n ih =>
    rw [leaves]
    split_ifs
    · simp
    rw [branch_sum]
    apply hs.trans
    apply sum_le_sum
    intro a ha
    have he := mul_le_mul_of_nonneg_left (ih (x/c a))
      (Real.rpow_nonneg (hc _ ha).le β)
    rw [mul_one,Finset.mul_sum] at he
    apply he.trans
    exact sum_le_sum fun l hl => le_of_eq (by
      rw [cons_value,Real.mul_rpow (hc _ ha).le (value_pos hc (letters hl)).le])

end
end PaperII.Stop
