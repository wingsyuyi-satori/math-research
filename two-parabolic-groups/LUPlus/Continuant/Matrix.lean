module

public import LUPlus.Continuant.Polynomial

@[expose] public section

/-!
# Rational form of the two-parabolic matrix formula

The two rows of an alternating product are determined by the positive
continuant on the full list and its tail. Together with `eval_pair`,
these identities give the signs in arXiv:2406.11378v1, Theorem 3.2.
-/
namespace LU.Continuant

def row (b : Bool) : Fin 2 := if b then 0 else 1

def scale (q : ℚ) (b : Bool) : ℚ := if b then 1 else q

theorem scale_ne_zero {q : ℚ} (hq : q ≠ 0) (b : Bool) : scale q b ≠ 0 := by
  cases b <;> simp [scale, hq]

theorem one_off (b : Bool) : (1 : QMat) (row b) (row (!b)) = 0 := by
  cases b <;> simp [row]

theorem block_off (q : ℚ) (b : Bool) (n : ℤ) :
    block q b n (row b) (row (!b)) = n * scale q b := by
  cases b <;> simp [block, scale, row]

private theorem mul_block_same (M : QMat) (q : ℚ) (b : Bool) (n : ℤ) (i : Fin 2) :
    (M * block q b n) i (row b) = M i (row b) := by
  cases b <;> simp [block, row, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_block_diff (M : QMat) (q : ℚ) (b : Bool) (n : ℤ) (i : Fin 2) :
    (M * block q b n) i (row (!b)) = M i (row (!b)) + n * scale q b * M i (row b) := by
  cases b <;> simp [block, scale, row, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem mul_block_opp (M : QMat) (q : ℚ) (b : Bool) (n : ℤ) (i : Fin 2) :
    (M * block q (!b) n) i (row b) = M i (row b) + n * scale q (!b) * M i (row (!b)) := by
  simpa using mul_block_diff M q (!b) n i

theorem alt_tail_row (q : ℚ) (b : Bool) (n : ℤ) (ns : List ℤ) (j : Fin 2) :
    alt q b (n :: ns) (row (!b)) j = alt q (!b) ns (row (!b)) j := by
  rw [alt]
  cases b <;> simp [block, row, Matrix.mul_apply, Fin.sum_univ_two]

theorem alt_snoc (q : ℚ) (b : Bool) (ns : List ℤ) (n : ℤ) :
    alt q b (ns ++ [n]) = alt q b ns * block q (if ns.length % 2 = 0 then b else !b) n := by
  induction ns generalizing b with
  | nil => simp [alt]
  | cons m ns ih =>
    rw [List.cons_append, alt, ih, alt, mul_assoc, List.length_cons]
    by_cases hh : ns.length % 2 = 0
    · rw [ite_eq_left hh, ite_eq_right (by omega : (ns.length + 1) % 2 ≠ 0)]
    · rw [ite_eq_right hh, ite_eq_left (by omega : (ns.length + 1) % 2 = 0), Bool.not_not]

/-- For an upper initial block this computes the first row.
For a lower initial block it computes the second row. The other row is
obtained by `alt_tail_row`, which discards the initial block. -/
theorem alt_row (q : ℚ) (b : Bool) (ns : List ℤ) :
    (ns.length % 2 = 0 →
      alt q b ns (row b) (row b) = D q ns ∧
      alt q b ns (row b) (row (!b)) = scale q b * prevD q ns) ∧
    (ns.length % 2 = 1 →
      alt q b ns (row b) (row b) = prevD q ns ∧
      alt q b ns (row b) (row (!b)) = scale q b * D q ns) := by
  induction ns using List.reverseRecOn with
  | nil => simp [alt, one_off]
  | append_singleton ns n ih =>
    constructor
    · intro h
      simp only [List.length_append, List.length_singleton] at h
      have hp : ns.length % 2 ≠ 0 := by omega
      obtain ⟨h1,h2⟩ := ih.2 (by omega)
      rw [alt_snoc, D_snoc, prevD_snoc, ite_eq_right hp, ite_eq_right hp,
        mul_block_opp, mul_block_same, h1, h2]
      refine ⟨?_, rfl⟩
      cases b <;> simp [scale] <;> ring
    · intro h
      simp only [List.length_append, List.length_singleton] at h
      have hp : ns.length % 2 = 0 := by omega
      obtain ⟨h1,h2⟩ := ih.1 hp
      rw [alt_snoc, D_snoc, prevD_snoc, ite_eq_left hp, ite_eq_left hp,
        mul_block_same, mul_block_diff, h1, h2]
      refine ⟨rfl, ?_⟩
      ring

/-- The odd initial segments have no square roots in their zero test. -/
theorem off_zero_iff {q : ℚ} (hq : q ≠ 0) (b : Bool) (ns : List ℤ) :
    alt q b ns (row b) (row (!b)) = 0 ↔
      (if ns.length % 2 = 0 then prevD q ns else D q ns) = 0 := by
  by_cases hh : ns.length % 2 = 0
  · rw [ite_eq_left hh, ((alt_row q b ns).1 hh).2]
    simp [scale_ne_zero hq]
  · rw [ite_eq_right hh, ((alt_row q b ns).2 (by omega)).2]
    simp [scale_ne_zero hq]

end LU.Continuant
