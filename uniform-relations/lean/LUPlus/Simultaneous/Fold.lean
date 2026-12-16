module

public import LUPlus.Continuant.Polynomial
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

/-!
# Folding an integer list doubles the vanishing order

For M(n) = [[nX,−1],[1,0]], one has M(−n) = −M(n)ᵀ.
The central letter 1 between a list and its negative reversal makes the
top left entry a signed square times X. The preceding polynomial also
has a prescribed residue modulo the original continuant.
-/
namespace LU.Simultaneous
open LU.Continuant Polynomial

abbrev PMat := Matrix (Fin 2) (Fin 2) (Polynomial ℤ)

noncomputable def step (n : ℤ) : PMat := !![C n * X, -1; 1, 0]
noncomputable def transfer (ns : List ℤ) : PMat := (ns.map step).prod

def mirror (ns : List ℤ) : List ℤ := ns.reverse.map (fun n => -n)
def fold (ns : List ℤ) : List ℤ := ns ++ [1] ++ mirror ns

@[simp] theorem transfer_nil : transfer [] = 1 := rfl

theorem transfer_cons (n : ℤ) (ns : List ℤ) :
    transfer (n :: ns) = step n * transfer ns := by simp [transfer]

theorem transfer_append (xs ys : List ℤ) :
    transfer (xs ++ ys) = transfer xs * transfer ys := by simp [transfer]

theorem transfer_snoc (ns : List ℤ) (n : ℤ) :
    transfer (ns ++ [n]) = transfer ns * step n := by
  rw [transfer_append, transfer_cons, transfer_nil, mul_one]

theorem transfer_det (ns : List ℤ) : (transfer ns).det = 1 := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [transfer_cons, Matrix.det_mul, ih]
    simp [step, Matrix.det_fin_two]

theorem transfer_top (ns : List ℤ) :
    transfer ns 0 0 = K ns ∧ transfer ns 0 1 = -prevK ns := by
  induction ns using List.reverseRecOn with
  | nil => simp
  | append_singleton ns n ih =>
    rw [transfer_snoc, K_snoc, prevK_snoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
    constructor <;> simp [step]
    ring

theorem step_neg (n : ℤ) : step (-n) = -(step n).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step]

theorem transfer_mirror (ns : List ℤ) :
    transfer (mirror ns) =
      if ns.length % 2 = 0 then (transfer ns).transpose else -(transfer ns).transpose := by
  induction ns with
  | nil => simp [mirror]
  | cons n ns ih =>
    have h : mirror (n :: ns) = mirror ns ++ [-n] := by simp [mirror]
    rw [h, transfer_snoc, ih, step_neg, transfer_cons, Matrix.transpose_mul, List.length_cons]
    by_cases h0 : ns.length % 2 = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega : (ns.length + 1) % 2 ≠ 0), mul_neg]
    · rw [ite_eq_right h0, ite_eq_left (by omega : (ns.length + 1) % 2 = 0), neg_mul_neg]

theorem fold_transfer {ns : List ℤ} (ho : ns.length % 2 = 1) :
    transfer (fold ns) = transfer ns * step 1 * (-(transfer ns).transpose) := by
  rw [fold, transfer_append, transfer_snoc, transfer_mirror, ite_eq_right (by omega)]

/-- Exact identities in ℤ[X], before any specialization of X. -/
theorem fold_identity {ns : List ℤ} (ho : ns.length % 2 = 1) :
    K (fold ns) = -X * K ns ^ 2 ∧
    prevK (fold ns) + 1 = X * K ns * transfer ns 1 0 := by
  have hd := transfer_det ns
  rw [Matrix.det_fin_two] at hd
  have ht := transfer_top (fold ns)
  constructor
  · rw [← ht.1, fold_transfer ho, ← (transfer_top ns).1]
    simp [step, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · calc
      _ = -(transfer (fold ns) 0 1) +
          (transfer ns 0 0 * transfer ns 1 1 - transfer ns 0 1 * transfer ns 1 0) := by
        rw [ht.2, hd, neg_neg]
      _ = _ := by
        rw [fold_transfer ho, ← (transfer_top ns).1]
        simp [step, Matrix.mul_apply, Fin.sum_univ_two]
        ring

theorem fold_nonzero {ns : List ℤ} (hn : Nonzero ns) : Nonzero (fold ns) := by
  intro n h
  simp only [fold, mirror, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_reverse] at h
  rcases h with (h|rfl)|⟨m, hm, rfl⟩
  · exact hn n h
  · decide
  · exact neg_ne_zero.mpr (hn m hm)

theorem fold_length (ns : List ℤ) : (fold ns).length = 2*ns.length + 1 := by
  simp [fold, mirror]
  omega

theorem fold_odd (ns : List ℤ) : (fold ns).length % 2 = 1 := by
  rw [fold_length]
  omega

def boost (ns : List ℤ) : ℕ → List ℤ
  | 0 => ns
  | n+1 => fold (boost ns n)

theorem boost_nonzero {ns : List ℤ} (hn : Nonzero ns) (n : ℕ) :
    Nonzero (boost ns n) := by
  induction n with
  | zero => exact hn
  | succ n ih => exact fold_nonzero ih

theorem boost_odd {ns : List ℤ} (ho : ns.length % 2 = 1) (n : ℕ) :
    (boost ns n).length % 2 = 1 := by
  cases n with
  | zero => exact ho
  | succ n => exact fold_odd _

theorem boost_length (ns : List ℤ) (n : ℕ) :
    (boost ns n).length + 1 = 2^n * (ns.length + 1) := by
  induction n with
  | zero => simp [boost]
  | succ n ih =>
    rw [boost, fold_length, pow_succ']
    rw [mul_assoc, ← ih]
    omega

theorem boost_dvd {ns : List ℤ} (ho : ns.length % 2 = 1) (n : ℕ) :
    (K ns) ^ (2^n : ℕ) ∣ K (boost ns n) := by
  induction n with
  | zero => simp [boost]
  | succ n ih =>
    rw [boost, (fold_identity (boost_odd ho n)).1, pow_succ, pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ih 2) _

theorem boost_prev_dvd {ns : List ℤ} (ho : ns.length % 2 = 1) (n : ℕ) :
    (K ns) ^ (2^n : ℕ) ∣ prevK (boost ns (n+1)) + 1 := by
  rw [boost, (fold_identity (boost_odd ho n)).2]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (boost_dvd ho n) _) _

theorem prev_add_ne_zero {ns : List ℤ} (hn : Nonzero ns) (hl : 2 ≤ ns.length) :
    prevK ns + 1 ≠ 0 := by
  induction ns using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton ns n _ =>
    rw [prevK_snoc]
    intro h
    have hk : K ns = -1 := eq_neg_of_add_eq_zero_left h
    have hd := K_degree ((nonzero_snoc _ _).mp hn).1
    rw [hk, natDegree_neg, natDegree_one] at hd
    simp only [List.length_append, List.length_singleton] at hl
    omega

end LU.Simultaneous
