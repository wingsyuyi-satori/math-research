module

public import LyndonUllman.Base
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace LU

variable {D E t n m : ℕ} {X Y : Mat} {q : ℝ}

@[simp] theorem eval_nil (q : ℝ) : eval q [] = 1 := by simp [eval]

@[simp] theorem eval_cons (q : ℝ) (x : Letter) (w : Word) :
    eval q (x :: w) = mat q x * eval q w := by simp [eval]

@[simp] theorem eval_append (q : ℝ) (u v : Word) :
    eval q (u ++ v) = eval q u * eval q v := by simp [eval]

@[simp] theorem det_mat (q : ℝ) (x : Letter) : (mat q x).det = 1 := by
  cases x <;> simp [mat, A, B, Matrix.det_fin_two]

@[simp] theorem det_eval (q : ℝ) (w : Word) : (eval q w).det = 1 := by
  induction w with
  | nil => simp
  | cons x w ih => simp [Matrix.det_mul, ih]

theorem adj_mul (X Y : Mat) : adj (X * Y) = adj Y * adj X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem adj_times (hX : X.det = 1) : adj X * X = 1 := by
  rw [Matrix.det_fin_two] at hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

theorem times_adj (hX : X.det = 1) : X * adj X = 1 := by
  rw [Matrix.det_fin_two] at hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

@[simp] theorem adj_one : adj 1 = 1 := by
  simpa using (adj_times (X := 1) (by simp))

theorem eval_invWord (q : ℝ) (w : Word) : eval q (invWord w) = adj (eval q w) := by
  have h : ∀ x : Letter, mat q x.inv = adj (mat q x) := by
    intro x
    cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [mat, Letter.inv, adj, A, B]
  induction w with
  | nil => simp [invWord]
  | cons x w ih =>
    have hh : invWord (x :: w) = invWord w ++ [x.inv] := by simp [invWord]
    simp [hh, ih, h, adj_mul]

theorem Bound.mono (hx : Bound D X) (h : D ≤ E) : Bound E X := by
  intro i j
  exact (hx i j).trans (by exact_mod_cast h)

theorem Bound.mul (hx : Bound D X) (hy : Bound E Y) : Bound (D*E) (X*Y) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_mul]
  have h0 := mul_le_mul (hx i 0) (hy 0 j) (by positivity) (by positivity)
  have h1 := mul_le_mul (hx i 1) (hy 1 j) (by positivity) (by positivity)
  have h2 := abs_add_le (X i 0 * Y 0 j) (X i 1 * Y 1 j)
  rw [abs_mul, abs_mul] at h2
  linarith only [h0,h1,h2]

theorem Den.mul (hx : Den t n X) (hy : Den t m Y) : Den t (n+m) (X*Y) := by
  intro i j
  obtain ⟨a, ha⟩ := hx i 0
  obtain ⟨b, hb⟩ := hx i 1
  obtain ⟨c, hc⟩ := hy 0 j
  obtain ⟨d, hd⟩ := hy 1 j
  refine ⟨a*c+b*d, ?_⟩
  rw [Matrix.mul_apply, Fin.sum_univ_two, pow_add, Int.cast_add, Int.cast_mul,
      Int.cast_mul, ← ha, ← hb, ← hc, ← hd]
  ring

theorem Den.adj (hx : Den t n X) : Den t n (LU.adj X) := by
  intro i j
  obtain ⟨a, ha⟩ := hx 0 0
  obtain ⟨b, hb⟩ := hx 0 1
  obtain ⟨c, hc⟩ := hx 1 0
  obtain ⟨d, hd⟩ := hx 1 1
  fin_cases i <;> fin_cases j
  · exact ⟨d, by simpa [LU.adj] using hd⟩
  · exact ⟨-b, by simp [LU.adj, hb]⟩
  · exact ⟨-c, by simp [LU.adj, hc]⟩
  · exact ⟨a, by simpa [LU.adj] using ha⟩

theorem den_one (t : ℕ) : Den t 0 1 := by
  intro i j
  refine ⟨if i = j then 1 else 0, ?_⟩
  simp [Matrix.one_apply]

theorem den_letter (s t : ℕ) (ht : 0<t) (x : Letter) :
    Den t 1 (mat ((s:ℝ)/t) x) := by
  have hh : (t:ℝ) ≠ 0 := by positivity
  have he : (t:ℝ) * (s/t) = s := by field_simp
  intro i j
  cases x <;> fin_cases i <;> fin_cases j <;> simp [mat,A,B,he] <;>
    first | (refine ⟨0, ?_⟩; simp; done) | (refine ⟨t, ?_⟩; simp; done) | (refine ⟨s, ?_⟩; simp; done) |
            (refine ⟨-(t:ℤ), ?_⟩; simp; done) | (refine ⟨-(s:ℤ), ?_⟩; simp)

theorem den_eval (s t : ℕ) (ht : 0<t) (w : Word) :
    Den t w.length (eval ((s:ℝ)/t) w) := by
  induction w with
  | nil => simpa using den_one t
  | cons x w ih =>
      simpa [Nat.add_comm] using (den_letter s t ht x).mul ih

theorem eval_replicate_a (q : ℝ) (n : ℕ) :
    eval q (List.replicate n .a) = A (n*q) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  | succ n ih =>
    rw [List.replicate_succ, eval_cons, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, A, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring

theorem eval_replicate_b (q : ℝ) (n : ℕ) :
    eval q (List.replicate n .b) = !![1, (n:ℝ); 0, 1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [List.replicate_succ, eval_cons, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, B, Matrix.mul_apply, Fin.sum_univ_two]

theorem eval_pad (s t : ℕ) (ht : 0<t) :
    eval ((s:ℝ)/t) (List.replicate t .a) = A s := by
  rw [eval_replicate_a]
  have h : (t:ℝ) ≠ 0 := by positivity
  congr 1
  field_simp

theorem bound_A (s : ℕ) : Bound (2*(s+1)) (A s) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [A]
  all_goals norm_cast
  all_goals omega

theorem den_A (s t : ℕ) : Den t 0 (A s) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [A] <;>
    first | (refine ⟨0, ?_⟩; simp; done) | (refine ⟨1, ?_⟩; simp; done) | (refine ⟨s, ?_⟩; simp)

theorem bound_Bpow (q : ℝ) (n : ℕ) :
    Bound (2 * (n+1)) (eval q (List.replicate n .b)) := by
  rw [eval_replicate_b]
  intro i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals norm_cast
  all_goals omega

theorem den_Bpow (q : ℝ) (n t : ℕ) :
    Den t 0 (eval q (List.replicate n .b)) := by
  rw [eval_replicate_b]
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | (refine ⟨0, ?_⟩; simp; done) | (refine ⟨1, ?_⟩; simp; done) | (refine ⟨n, ?_⟩; simp)

end LU
