module

public import LUPlus.Simultaneous.Certificate

@[expose] public section

/-!
# Linear word length for prescribed multiplicity

Conjugating the upper generator by a matrix with lower-left entry c
squares that entry up to sign. A final commutator kills the residual
upper unipotent. This construction costs linear length in the order,
once the initial list of distinct parameters is fixed.
-/

namespace LU.Simultaneous

open Polynomial
open LU.Continuant

def tower (w : Word) : ℕ → Word
  | 0 => w
  | n+1 => conjugate (tower w n) [.b]

def closeTower (w : Word) (n : ℕ) : Word :=
  comm (tower w (n+1)) [.b]

private theorem fb : Framed .b .b [.b] := ⟨by simp [Reduced],rfl,rfl⟩

theorem tower_framed {w : Word} (hw : Framed .a .ai w) (n : ℕ) :
    Framed .a .ai (tower w n) := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    exact (ih.append fb (by decide)).append ih.inv (by decide)

theorem close_framed {w : Word} (hw : Framed .a .ai w) (n : ℕ) :
    Framed .a .bi (closeTower w n) := by
  have h := tower_framed hw (n+1)
  exact ((h.append fb (by decide)).append h.inv (by decide)).append fb.inv (by decide)

theorem tower_length (w : Word) (n : ℕ) :
    (tower w n).length + 1 = 2^n*(w.length+1) := by
  induction n with
  | zero => simp [tower]
  | succ n ih =>
    simp only [tower, conjugate, List.length_append, List.length_singleton, invWord_length]
    rw [pow_succ', mul_assoc, ← ih]
    omega

theorem close_length (w : Word) (n : ℕ) :
    (closeTower w n).length = 4*(2^n)*(w.length+1) := by
  rw [closeTower, comm_length, List.length_singleton, tower_length, pow_succ]
  ring

theorem symbolic_det (w : Word) : (symbolic w).det = 1 := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [symbolic_cons, Matrix.det_mul, ih, mul_one]
    cases s <;> simp [symbolicLetter, Matrix.det_fin_two]

theorem symbolic_inverse_entries (w : Word) :
    symbolic (invWord w) =
      !![symbolic w 1 1, -symbolic w 0 1; -symbolic w 1 0, symbolic w 0 0] := by
  have hx : (symbolic w).adjugate * symbolic w = 1 := by
    rw [Matrix.adjugate_mul, symbolic_det, one_smul]
  calc
    _ = (symbolic w).adjugate * (symbolic w * symbolic (invWord w)) := by
      rw [← mul_assoc, hx, one_mul]
    _ = _ := by rw [symbolic_inv, mul_one, Matrix.adjugate_fin_two]

theorem symbolic_tower_step (w : Word) :
    symbolic (conjugate w [.b]) =
    !![1 - symbolic w 0 0 * symbolic w 1 0, (symbolic w 0 0)^2;
       -(symbolic w 1 0)^2, 1 + symbolic w 0 0 * symbolic w 1 0] := by
  have h := symbolic_det w
  rw [Matrix.det_fin_two] at h
  rw [conjugate, symbolic_append, symbolic_append, symbolic_inverse_entries,
      symbolic_cons, symbolic_nil, mul_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [symbolicLetter, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← h]
    ring
  · ring
  · ring
  · rw [← h]
    ring

theorem tower_divisor {w : Word} {P : ℚ[X]} (hc : P ∣ symbolic w 1 0) (n : ℕ) :
    P^(2^n) ∣ symbolic (tower w n) 1 0 := by
  induction n with
  | zero => simpa [tower] using hc
  | succ n ih =>
    rw [tower, symbolic_tower_step, pow_succ, pow_mul]
    simpa using dvd_neg.mpr (pow_dvd_pow_of_dvd ih 2)

theorem close_multiple {w : Word} {P : ℚ[X]} (hc : P ∣ symbolic w 1 0) (n : ℕ) :
    Multiple (P^(2^n)) (symbolic (closeTower w n) - 1) := by
  have h := tower_divisor hc n
  let V := tower w (n+1)
  have hh : Multiple (P^(2^n)) (symbolic V * symbolic [.b] - symbolic [.b] * symbolic V) := by
    unfold V
    rw [tower, symbolic_tower_step, symbolic_cons, symbolic_nil, mul_one]
    have hs := dvd_mul_of_dvd_left h (symbolic (tower w n) 1 0)
    have hd := dvd_mul_of_dvd_right h (symbolic (tower w n) 0 0)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [symbolicLetter, pow_two]
    all_goals first
      | exact hs
      | convert dvd_sub (dvd_neg.mpr hd) hd using 1; ring
  have hk := (hh.right (symbolic (invWord V))).right (symbolic (invWord [.b]))
  rw [sub_mul, sub_mul, mul_assoc (symbolic [.b]) (symbolic V), symbolic_inv, mul_one,
    symbolic_inv] at hk
  simp only [closeTower, Simultaneous.comm, symbolic_append]
  exact hk

theorem double_order (P : ℚ[X]) {u : Word} (hu : Reduced u) (hne : u ≠ [])
    (h : Multiple P (symbolic u - 1)) (n : ℕ) :
    ∃ w : Word, Framed .a .bi w ∧ w.length = 4*(2^n)*(u.length+5) ∧
      Multiple (P^(2^n)) (symbolic w - 1) := by
  obtain ⟨t,ht,hf⟩ := frame .a hu hne
  have hc : P ∣ symbolic (conjugate t u) 1 0 := by
    simpa using symbolic_conjugate t h 1 0
  refine ⟨_,close_framed hf n,?_,close_multiple hc n⟩
  rw [close_length]
  simp only [conjugate, List.length_append, invWord_length, ht]
  have he : 2 + u.length + 2 + 1 = u.length+5 := by omega
  rw [he]

theorem dyadic (m : ℕ) (hm : 0 < m) : ∃ n : ℕ, m ≤ 2^n ∧ 2^n < 2*m := by
  have hex : ∃ n : ℕ, m ≤ 2^n := ⟨m, Nat.lt_two_pow_self.le⟩
  let n := Nat.find hex
  refine ⟨n,Nat.find_spec hex,?_⟩
  cases hn : n with
  | zero => simp; omega
  | succ k =>
    have hk : 2^k < m := lt_of_not_ge (Nat.find_min hex (show k < n by omega))
    rw [pow_succ]
    omega

/-- One uniform length constant for all positive orders at a fixed finite set. -/
theorem linear_multiplicity (S : Finset ℚ) (hS : Admissible S) :
    ∃ C₀ : ℕ, ∀ m : ℕ, 0 < m → ∃ w : Word, Framed .a .bi w ∧ w.length ≤ C₀*m ∧
      Multiple (parameterPolynomial S ^ m) (symbolic w - 1) := by
  obtain ⟨u,hu,hne,_,h⟩ := simultaneous_matrix_product S hS 1
  simp only [pow_one] at h
  refine ⟨8*(u.length+5),?_⟩
  intro m hm
  obtain ⟨n,hn,hlt⟩ := dyadic m hm
  obtain ⟨w,hw,hl,hp⟩ := double_order _ hu hne h n
  refine ⟨w,hw,?_,hp.weaken (pow_dvd_pow _ hn)⟩
  rw [hl]
  calc
    _ ≤ 4*(2*m)*(u.length+5) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlt.le)
    _ = _ := by ring

end LU.Simultaneous
