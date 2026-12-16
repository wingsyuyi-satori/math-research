module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Duration-weighted local paths

A symbol some r removes r from a column pair and takes one unit of time.
The symbol none is the two-position transition. A rotation is allowed
only at a symbol boundary.
-/
namespace PaperII.Paths
noncomputable section
open Finset
variable {e : ℕ}

abbrev Move (e : ℕ) := Option (Fin (e+1))
abbrev Walk (e : ℕ) := List (Move e)

def duration : Move e → ℕ
  | none => 2
  | some _ => 1

def delta : Move e → ℤ
  | none => 0
  | some r => (e:ℤ) - 2*r.val

def charge (f b : ℝ) : Move e → ℝ
  | none => b
  | some _ => f

def time (w : Walk e) : ℕ := (w.map duration).sum
def drift (w : Walk e) : ℤ := (w.map delta).sum
def mass (f b : ℝ) (w : Walk e) : ℝ := (w.map (charge f b)).prod

@[simp] theorem time_nil : time ([] : Walk e) = 0 := rfl
@[simp] theorem drift_nil : drift ([] : Walk e) = 0 := rfl
@[simp] theorem mass_nil (f b : ℝ) : mass f b ([] : Walk e) = 1 := rfl
@[simp] theorem time_cons (v : Move e) (w : Walk e) : time (v::w) = duration v + time w := by
  simp [time]
@[simp] theorem drift_cons (v : Move e) (w : Walk e) : drift (v::w) = delta v + drift w := by
  simp [drift]
@[simp] theorem mass_cons (f b : ℝ) (v : Move e) (w : Walk e) :
    mass f b (v::w) = charge f b v * mass f b w := by simp [mass]
@[simp] theorem time_append (u w : Walk e) : time (u++w) = time u + time w := by simp [time]
@[simp] theorem drift_append (u w : Walk e) : drift (u++w) = drift u + drift w := by simp [drift]
@[simp] theorem mass_append (f b : ℝ) (u w : Walk e) :
    mass f b (u++w) = mass f b u * mass f b w := by simp [mass]

theorem length_le_time (w : Walk e) : w.length ≤ time w := by
  induction w with
  | nil => simp
  | cons v w ih => cases v <;> simp only [List.length_cons,time_cons,duration] <;> omega

theorem time_eq_zero {w : Walk e} (h : time w = 0) : w = [] :=
  List.length_eq_zero_iff.mp ((length_le_time w).trans_eq h |>.antisymm (Nat.zero_le _))

theorem drift_bound (w : Walk e) :
    -((time w:ℤ)*e) ≤ drift w ∧ drift w ≤ (time w:ℤ)*e := by
  induction w with
  | nil => simp
  | cons v w ih =>
    cases v <;> simp only [drift_cons,time_cons,delta,duration,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat,add_mul,one_mul] <;> omega

theorem nonneg {f b : ℝ} (hf : 0 ≤ f) (hb : 0 ≤ b) (w : Walk e) : 0 ≤ mass f b w := by
  induction w with
  | nil => simp
  | cons v w ih =>
    rw [mass_cons]
    exact mul_nonneg (by cases v <;> assumption) ih

def paths (e n : ℕ) : Finset (Walk e) :=
  ((range (n+1)).biUnion fun k =>
    (univ : Finset (Fin k → Move e)).image List.ofFn).filter fun w => time w = n

@[simp] theorem mem_paths {w : Walk e} {n : ℕ} : w ∈ paths e n ↔ time w = n := by
  rw [paths,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact mem_biUnion.mpr ⟨w.length,mem_range.mpr (by have := length_le_time w; omega),
    mem_image.mpr ⟨w.get,mem_univ _,List.ofFn_get w⟩⟩

theorem paths_zero (e : ℕ) : paths e 0 = {[]} := by
  ext w
  rw [mem_paths,mem_singleton]
  exact ⟨time_eq_zero,by rintro rfl; rfl⟩

def one (e n : ℕ) := (univ : Finset (Fin (e+1))) ×ˢ paths e n

theorem paths_succ (e n : ℕ) :
    paths e (n+1) =
      ((one e n).image fun a => some a.1 :: a.2) ∪
        if n = 0 then ∅ else (paths e (n-1)).image (List.cons none) := by
  ext w
  cases w with
  | nil =>
    by_cases h : n = 0 <;> simp [one,mem_image,h]
  | cons v w =>
    cases v <;> by_cases h : n = 0 <;>
      simp [one,mem_image,h,duration] <;> omega

theorem split {n : ℕ} (F : Walk e → ℝ) :
    ∑ w ∈ paths e (n+1), F w =
      (∑ r : Fin (e+1), ∑ w ∈ paths e n, F (some r :: w)) +
        if n = 0 then 0 else ∑ w ∈ paths e (n-1), F (none :: w) := by
  rw [paths_succ,sum_union]
  · rw [sum_image,one,sum_product]
    · split
      · simp
      · rw [sum_image]
        exact fun _ _ _ _ he => (List.cons.inj he).2
    rintro ⟨i,u⟩ _ ⟨j,v⟩ _ he
    simp only [List.cons.injEq,Option.some.injEq] at he
    exact Prod.ext he.1 he.2
  rw [Finset.disjoint_left]
  rintro w h₁ h₂
  obtain ⟨⟨i,u⟩,_,rfl⟩ := mem_image.mp h₁
  split at h₂
  · exact notMem_empty _ h₂
  obtain ⟨v,_,hv⟩ := mem_image.mp h₂
  cases (List.cons.inj hv).1

theorem split_unique {a b c d : Walk e} (h : a++b = c++d) (he : time a = time c) :
    a = c ∧ b = d := by
  rcases List.append_eq_append_iff.mp h with ⟨v,hv,ht⟩|⟨v,hv,ht⟩
  · rw [hv,time_append] at he
    have := time_eq_zero (w := v) (by omega)
    subst v
    simp_all
  rw [hv,time_append] at he
  have := time_eq_zero (w := v) (by omega)
  subst v
  simp_all

def flip (w : Walk e) : Walk e := w.map (Option.map Fin.rev)

@[simp] theorem flip_flip (w : Walk e) : flip (flip w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold flip at *
    cases x <;> simp only [List.map_cons,Option.map_none,Option.map_some,Fin.rev_rev,ih]

@[simp] theorem time_flip (w : Walk e) : time (flip w) = time w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold flip at *
    cases x <;> simp only [List.map_cons,Option.map_none,Option.map_some,time_cons,duration,ih]

@[simp] theorem mass_flip (f b : ℝ) (w : Walk e) : mass f b (flip w) = mass f b w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold flip at *
    cases x <;> simp only [List.map_cons,Option.map_none,Option.map_some,mass_cons,charge,ih]

@[simp] theorem drift_flip (w : Walk e) : drift (flip w) = -drift w := by
  induction w with
  | nil => simp [flip]
  | cons x w ih =>
    unfold flip at *
    cases x <;> simp only [List.map_cons,Option.map_none,Option.map_some,drift_cons,delta,ih]
    · omega
    simp only [Fin.val_rev]
    omega

end
end PaperII.Paths
