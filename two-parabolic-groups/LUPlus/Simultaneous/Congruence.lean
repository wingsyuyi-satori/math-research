module

public import LUPlus.Simultaneous.Relation
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Congruences of arbitrary order for the ordinary relation itself

The parameter now varies in ℚ[X]. The commutator of words congruent
to the identity modulo f and g is congruent to it modulo f g.
-/
namespace LU.Simultaneous
open Polynomial

abbrev QPMat := Matrix (Fin 2) (Fin 2) (Polynomial ℚ)

noncomputable def symbolicLetter : Letter → QPMat
  | .a => !![1, 0; X, 1]
  | .ai => !![1, 0; -X, 1]
  | .b => !![1, 1; 0, 1]
  | .bi => !![1, -1; 0, 1]

noncomputable def symbolic (w : Word) : QPMat := (w.map symbolicLetter).prod

@[simp] theorem symbolic_nil : symbolic [] = 1 := rfl

theorem symbolic_cons (x : Letter) (w : Word) :
    symbolic (x :: w) = symbolicLetter x * symbolic w := by simp [symbolic]

theorem symbolic_append (u v : Word) :
    symbolic (u ++ v) = symbolic u * symbolic v := by simp [symbolic]

private theorem symbolic_letter_inv (x : Letter) :
    symbolicLetter x * symbolicLetter x.inv = 1 := by
  ext i j
  cases x <;> fin_cases i <;> fin_cases j <;>
    simp [symbolicLetter, Letter.inv, Matrix.mul_apply, Fin.sum_univ_two]

theorem symbolic_inv (w : Word) : symbolic w * symbolic (invWord w) = 1 := by
  induction w with
  | nil => simp [invWord]
  | cons x w ih =>
    have hi : invWord (x :: w) = invWord w ++ [x.inv] := by simp [invWord]
    rw [hi, symbolic_append, symbolic_cons, symbolic_cons, symbolic_nil, mul_one,
      ← mul_assoc, mul_assoc (symbolicLetter x), ih, mul_one, symbolic_letter_inv]

private theorem symbolic_letter_real (q : ℝ) (x : Letter) :
    (eval₂RingHom (Rat.castHom ℝ) q).mapMatrix (symbolicLetter x) = mat q x := by
  ext i j
  cases x <;> fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, symbolicLetter, mat, A, B, coe_eval₂RingHom]

theorem symbolic_real (q : ℝ) (w : Word) :
    (eval₂RingHom (Rat.castHom ℝ) q).mapMatrix (symbolic w) = LU.eval q w := by
  induction w with
  | nil => rw [symbolic_nil, map_one, eval_nil]
  | cons x w ih =>
    rw [symbolic_cons, map_mul, symbolic_letter_real, ih, eval_cons]

/-- Entrywise divisibility over the polynomial ring. -/
def Multiple (f : Polynomial ℚ) (M : QPMat) : Prop := ∀ i j, f ∣ M i j

variable {f g : Polynomial ℚ} {M N : QPMat}

theorem Multiple.one (M : QPMat) : Multiple 1 M := fun _ _ => one_dvd _

theorem Multiple.mul (hM : Multiple f M) (hN : Multiple g N) :
    Multiple (f*g) (M*N) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (mul_dvd_mul (hM _ _) (hN _ _)) (mul_dvd_mul (hM _ _) (hN _ _))

theorem Multiple.left (hM : Multiple f M) (N : QPMat) : Multiple f (N*M) := by
  simpa only [one_mul] using (Multiple.one N).mul hM

theorem Multiple.right (hM : Multiple f M) (N : QPMat) : Multiple f (M*N) := by
  simpa only [mul_one] using hM.mul (Multiple.one N)

theorem Multiple.sub (hM : Multiple f M) (hN : Multiple f N) :
    Multiple f (M - N) := by
  intro i j
  exact dvd_sub (hM i j) (hN i j)

theorem Multiple.weaken (hM : Multiple f M) (hg : g ∣ f) : Multiple g M :=
  fun i j => hg.trans (hM i j)

variable {w u v : Word}

theorem symbolic_initial {q : ℚ} (he : LU.eval (q : ℝ) w = 1) :
    Multiple (X - C q) (symbolic w - 1) := by
  have h : (eval₂RingHom (Rat.castHom ℝ) q).mapMatrix (symbolic w - 1) = 0 := by
    rw [map_sub, symbolic_real, he, map_one, sub_self]
  intro i j
  rw [dvd_iff_isRoot, IsRoot]
  have hc := congrArg (fun A : Mat => A i j) h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
    coe_eval₂RingHom] at hc
  have hinj : Function.Injective (Rat.castHom ℝ) := Rat.cast_injective
  apply hinj
  rw [map_zero, ← eval₂_at_apply]
  exact hc

theorem symbolic_conjugate (t : Word) (h : Multiple f (symbolic w - 1)) :
    Multiple f (symbolic (conjugate t w) - 1) := by
  have hm := (h.left (symbolic t)).right (symbolic (invWord t))
  rw [mul_sub, mul_one, sub_mul, symbolic_inv] at hm
  rw [conjugate, symbolic_append, symbolic_append]
  exact hm

theorem symbolic_comm (hu : Multiple f (symbolic u - 1))
    (hv : Multiple g (symbolic v - 1)) :
    Multiple (f*g) (symbolic (comm u v) - 1) := by
  have hg := hv.mul hu
  rw [mul_comm g f] at hg
  have hh := (hu.mul hv).sub hg
  have heq : (symbolic u - 1) * (symbolic v - 1) -
      (symbolic v - 1) * (symbolic u - 1) =
      symbolic u * symbolic v - symbolic v * symbolic u := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [heq] at hh
  have hc := (hh.right (symbolic (invWord u))).right (symbolic (invWord v))
  rw [sub_mul, sub_mul, mul_assoc (symbolic v) (symbolic u), symbolic_inv, mul_one,
    symbolic_inv] at hc
  simp only [comm, symbolic_append]
  exact hc

/-- One word satisfies the full matrix congruences simultaneously at all
targets, including the auxiliary parameter 1. Each stage doubles the order. -/
theorem simultaneous_matrix_power (S : Finset ℚ) (hS : Admissible S) (n : ℕ) :
    ∃ w : Word, Framed .a .bi w ∧ ∀ q ∈ insert (1 : ℚ) S,
      LU.eval (q : ℝ) w = 1 ∧
      Multiple ((X - C q)^(2^n : ℕ)) (symbolic w - 1) := by
  induction n with
  | zero =>
    obtain ⟨w, hw, he⟩ := finite_frame S hS
    refine ⟨w, hw, ?_⟩
    intro q hq
    exact ⟨he q hq, by simpa using symbolic_initial (he q hq)⟩
  | succ n ih =>
    obtain ⟨w, hw, he⟩ := ih
    obtain ⟨s, _, hs⟩ := frame .a hw.reduced hw.ne_nil
    obtain ⟨t, _, ht⟩ := frame .b hw.reduced hw.ne_nil
    refine ⟨_, comm_frame hs ht, ?_⟩
    intro q hq
    obtain ⟨heq, hm⟩ := he q hq
    refine ⟨eval_comm (Or.inl (eval_conjugate s heq)), ?_⟩
    rw [pow_succ, pow_mul, pow_two]
    exact symbolic_comm (symbolic_conjugate s hm) (symbolic_conjugate t hm)

theorem simultaneous_matrix (S : Finset ℚ) (hS : Admissible S) (m : ℕ) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ ∀ q ∈ S, LU.eval (q : ℝ) w = 1 ∧
      ∀ i j : Fin 2, (X - C q)^m ∣ (symbolic w - 1) i j := by
  obtain ⟨w, hw, he⟩ := simultaneous_matrix_power S hS m
  refine ⟨w, hw.reduced, hw.ne_nil, ?_⟩
  intro q hq
  obtain ⟨heq, hm⟩ := he q (Finset.mem_insert_of_mem hq)
  exact ⟨heq, hm.weaken (pow_dvd_pow _ (Nat.lt_two_pow_self (n := m)).le)⟩

end LU.Simultaneous
