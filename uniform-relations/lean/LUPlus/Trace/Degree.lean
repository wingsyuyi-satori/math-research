module

public import LUPlus.Simultaneous.Certificate
public import LUPlus.Continuant.Syllables
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Degree of the trace for a cyclically alternating product

The variable is the lower shear parameter X. A pair of alternating
syllables has matrix degree one. For 2h syllables, the coefficient
of degree h in the trace is the product of their signed exponents.
-/
namespace LU.Trace
open LU.Continuant LU.Simultaneous Polynomial
noncomputable section

def shear (b : Bool) (n : ℤ) : QPMat :=
  if b then !![1, C (n : ℚ); 0, 1] else !![1, 0; C (n : ℚ)*X, 1]

def altP : Bool → List ℤ → QPMat
  | _, [] => 1
  | b, n :: ns => shear b n * altP (!b) ns

def gap (M : QPMat) : ℚ[X] := M.trace - 2

variable {w : Word} {b : Bool} {ns : List ℤ}

theorem shear_zero (b : Bool) : shear b 0 = 1 := by
  apply Matrix.ext
  intro i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [shear]

theorem shear_add (b : Bool) (n m : ℤ) :
    shear b (n+m) = shear b n * shear b m := by
  apply Matrix.ext
  intro i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem shear_letter (z : Letter) : shear (upper z) (sign z) = symbolicLetter z := by
  cases z <;> simp [shear, upper, sign, symbolicLetter]

theorem compress_symbolic {z : Letter} {t : Word} (hw : Reduced (z :: t)) :
    symbolic (z :: t) = altP (upper z) (powers (z :: t)) := by
  induction t generalizing z with
  | nil => simp [symbolic_cons, powers, altP, shear_letter]
  | cons y ys ih =>
    rw [Reduced, List.isChain_cons_cons] at hw
    have hp := ih hw.2
    obtain ⟨n, ns, he, _⟩ := compress_exact 0 y ys hw.2
    rw [symbolic_cons, hp, powers]
    by_cases h : upper z = upper y
    · rw [ite_eq_left h, he, List.modifyHead_cons, altP, altP, shear_add,
        shear_letter, h, mul_assoc]
    · have hn : (!upper z) = upper y := (Bool.eq_not_of_ne (Ne.symm h)).symm
      rw [ite_eq_right h, altP, hn, shear_letter]

theorem altP_snoc (b : Bool) (ns : List ℤ) (n : ℤ) :
    altP b (ns ++ [n]) = altP b ns * shear (if ns.length % 2 = 0 then b else !b) n := by
  induction ns generalizing b with
  | nil => simp [altP]
  | cons m ns ih =>
    rw [List.cons_append, altP, ih, altP, mul_assoc, List.length_cons]
    by_cases hh : ns.length % 2 = 0
    · rw [ite_eq_left hh, ite_eq_right (by omega : (ns.length + 1) % 2 ≠ 0)]
    · rw [ite_eq_right hh, ite_eq_left (by omega : (ns.length + 1) % 2 = 0), Bool.not_not]

private theorem pair_top (n m : ℤ) (ns : List ℤ) (j : Fin 2) :
    altP false (n :: m :: ns) 0 j =
      altP false ns 0 j + C (m:ℚ) * altP false ns 1 j := by
  simp [altP, shear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

private theorem pair_bot (n m : ℤ) (ns : List ℤ) (j : Fin 2) :
    altP false (n :: m :: ns) 1 j =
      C (n:ℚ) * (X * altP false (n :: m :: ns) 0 j) + altP false ns 1 j := by
  rw [pair_top]
  simp [altP, shear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, mul_assoc]

/-- The last two conditions record the degree-h column in a form stable
under adding a pair of letters at the front. -/
theorem top_layer {h : ℕ} (he : ns.length = 2*h) :
    (∀ i j : Fin 2, ∀ k : ℕ, h < k → (altP false ns i j).coeff k = 0) ∧
    (altP false ns 0 1).coeff h = 0 ∧
    (altP false ns 1 1).coeff h = (ns.prod : ℚ) ∧
    (0 < h → (altP false ns 0 0).coeff h = 0) := by
  induction h generalizing ns with
  | zero =>
    have hp : ns = [] := List.length_eq_zero_iff.mp (by omega)
    subst ns
    simp only [altP, Matrix.one_apply, List.prod_nil, Int.cast_one]
    refine ⟨?_, by simp, by simp, by simp⟩
    intro i j k hk
    split <;> simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
  | succ h ih =>
    obtain ⟨n, m, ts, rfl⟩ : ∃ n m ts, ns = n :: m :: ts := by
      cases ns with
      | nil => simp at he
      | cons n ns =>
        cases ns with
        | nil => simp at he; omega
        | cons m ts => exact ⟨_, _, _, rfl⟩
    simp only [List.length_cons] at he
    obtain ⟨hvan,h01,h11,_⟩ := ih (ns:=ts) (by omega)
    have htop (j : Fin 2) (k : ℕ) (hk : h < k) :
        (altP false (n :: m :: ts) 0 j).coeff k = 0 := by
      rw [pair_top, coeff_add, coeff_C_mul, hvan _ _ k hk, hvan _ _ k hk, mul_zero, add_zero]
    refine ⟨?_, htop 1 _ (by omega), ?_, fun _ => htop 0 _ (by omega)⟩
    · intro i j k hk
      fin_cases i
      · exact htop j _ (by omega)
      · cases k with
        | zero => omega
        | succ k =>
          change (altP false (n :: m :: ts) 1 j).coeff (k+1) = 0
          rw [pair_bot, coeff_add, coeff_C_mul, coeff_X_mul, htop _ _ (by omega), mul_zero,
            zero_add, hvan _ _ _ (by omega)]
    · rw [pair_bot, coeff_add, coeff_C_mul, coeff_X_mul, pair_top, coeff_add, coeff_C_mul,
        h01, h11, hvan 1 1 _ (by omega), zero_add, add_zero]
      simp only [List.prod_cons, Int.cast_mul]

theorem gap_cyclic (b : Bool) (n : ℤ) (ts : List ℤ) (ho : ts.length % 2 = 1) :
    gap (altP b (n :: ts)) = gap (altP (!b) (ts ++ [n])) := by
  rw [gap, gap, altP, altP_snoc, ite_eq_right (by omega : ts.length % 2 ≠ 0),
      Bool.not_not, Matrix.trace_mul_comm]

theorem prod_ne_zero {ts : List ℤ} (h : Nonzero ts) : (ts.prod : ℚ) ≠ 0 := by
  induction ts with
  | nil => simp
  | cons n ts ih =>
    obtain ⟨hn,ht⟩ := (nonzero_cons _ _).mp h
    rw [List.prod_cons, Int.cast_mul]
    exact mul_ne_zero (by exact_mod_cast hn) (ih ht)

private theorem gap_nonzero_lower {h : ℕ} (hp : 0 < h) (he : ns.length = 2*h) (hz : Nonzero ns) :
    let p := gap (altP false ns)
    p ≠ 0 ∧ p.natDegree = h ∧ p.leadingCoeff = (ns.prod : ℚ) := by
  obtain ⟨hv,h01,h11,h00⟩ := top_layer he
  let p := gap (altP false ns)
  have calc_coeff (k : ℕ) (hk : 0 < k) :
      p.coeff k = (altP false ns 0 0).coeff k + (altP false ns 1 1).coeff k := by
    unfold p gap
    rw [Matrix.trace_fin_two, coeff_sub_eq_left_of_lt, coeff_add]
    simpa using hk
  have hcap : p.natDegree ≤ h := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [calc_coeff _ (by omega), hv _ _ _ hk, hv _ _ _ hk, add_zero]
  have htop : p.coeff h = (ns.prod : ℚ) := by
    rw [calc_coeff _ hp, h00 hp, h11, zero_add]
  have hn : p.coeff h ≠ 0 := htop.trans_ne (prod_ne_zero hz)
  have hd : p.natDegree = h := le_antisymm hcap (le_of_not_gt fun h => hn (coeff_eq_zero_of_natDegree_lt h))
  exact ⟨fun h => hn (by change p = 0 at h; rw [h, coeff_zero]), hd, by
    change p.leadingCoeff = _
    rw [← coeff_natDegree, hd, htop]⟩

theorem gap_even {h : ℕ} (b : Bool) (hp : 0 < h) (he : ns.length = 2*h) (hz : Nonzero ns) :
    let p := gap (altP b ns)
    p ≠ 0 ∧ p.natDegree = h ∧ p.leadingCoeff = (ns.prod : ℚ) := by
  cases b with
  | false => exact gap_nonzero_lower hp he hz
  | true =>
    cases ns with
    | nil => simp at he; omega
    | cons n ts =>
      simp only [List.length_cons] at he
      have hts : Nonzero (ts ++ [n]) := by
        exact (nonzero_snoc _ _).mpr ((nonzero_cons _ _).mp hz).symm
      have hlen : (ts ++ [n]).length = 2*h := by simpa using he
      rw [gap_cyclic true n ts (by omega)]
      have hh := gap_nonzero_lower hp hlen hts
      rw [List.prod_append, List.prod_singleton, mul_comm ts.prod n] at hh
      rw [List.prod_cons]
      exact hh

end
end LU.Trace
