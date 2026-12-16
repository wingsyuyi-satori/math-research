module

public import PaperIICuts
public import LyndonUllman.Algebra

@[expose] public section

namespace PaperII.Runs
open LU

/-- Cancel a maximal common prefix in two reduced words. -/
def diff (u v : Word) : Word :=
  invWord (v.drop (commonLen u v)) ++ u.drop (commonLen u v)

theorem diff_free (u v : Word) : freeWord (diff u v) = (freeWord v)⁻¹ * freeWord u := by
  let p := commonLen u v
  have h1 : freeWord u = freeWord (u.take p) * freeWord (u.drop p) := by
    rw [← free_append,List.take_append_drop]
  have h2 : freeWord v = freeWord (u.take p) * freeWord (v.drop p) := by
    rw [show u.take p = v.take p from common_take u v,← free_append,List.take_append_drop]
  rw [diff,free_append,free_inv,h2,h1,mul_inv_rev, mul_assoc,inv_mul_cancel_left]

theorem diff_eval (q : ℝ) (u v : Word) : eval q (diff u v) = adj (eval q v)*eval q u := by
  rw [← eval_invWord,← eval_append]
  exact free_eval (by rw [diff_free,free_append,free_inv]) _

theorem diff_length (u v : Word) : (diff u v).length ≤ v.length + u.length := by
  simp only [diff,List.length_append,invWord_length,List.length_drop]
  omega

theorem σ_drop (w : Word) (n : ℕ) : σ (w.drop n) ≤ σ w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp
    | cons x w =>
      rw [List.drop_succ_cons]
      apply (ih w).trans
      cases w with
      | nil => simp
      | cons y w => rw [σ_step]; omega

theorem σ_diff (u v : Word) : σ (diff u v) ≤ σ v + σ u := by
  unfold diff
  apply (σ_subadd _ _).trans
  rw [σ_inv]
  exact Nat.add_le_add (σ_drop _ _) (σ_drop _ _)

theorem diff_reduced {u v : Word} (hu : Reduced u) (hv : Reduced v) :
    Reduced (diff u v) := by
  by_cases h : u = v
  · subst v
    have he : ∀ w : Word, commonLen w w = w.length := by
      intro w
      induction w with
      | nil => rfl
      | cons x w ih => simp [commonLen,ih]
    simp [diff,he,invWord,Reduced]
  exact (common_cut hu hv h).1

theorem diff_inj {u v : Word} (hu : Reduced u) (hv : Reduced v) (x : Word)
    (h : diff u x = diff v x) : u = v := by
  apply free_eq hu hv
  have := congrArg freeWord h
  rwa [diff_free,diff_free,mul_right_inj] at this

theorem close_word {q : ℝ} {u v : Word} (hu : Reduced u) (hv : Reduced v) (hne : u ≠ v)
    (he : eval q u = eval q v) :
    Reduced (diff u v) ∧ diff u v ≠ [] ∧ eval q (diff u v) = 1 :=
  ⟨diff_reduced hu hv, (common_cut hu hv hne).2, by rw [diff_eval,he,adj_times (det_eval _ _)]⟩

end PaperII.Runs
