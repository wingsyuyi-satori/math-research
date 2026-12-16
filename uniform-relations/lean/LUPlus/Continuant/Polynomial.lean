module

public import LUPlus.Continuant.Syllables
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

/-!
# Generalized Chebyshev polynomials and the rational recursion

The convention is Choi, Jo, Kim and Lee, arXiv:2406.11378v1, Definition 2.1.
For k exponents the two components of `polyPair` are s_{k+1} and s_k.
The sign in the relation between the parameters is u² = −q.
-/
namespace LU.Continuant
open Polynomial

noncomputable def polyPair (ns : List ℤ) : Polynomial ℤ × Polynomial ℤ :=
  ns.foldl (fun p n => (C n * (X * p.1) - p.2, p.1)) (1, 0)

noncomputable def K (ns : List ℤ) : Polynomial ℤ := (polyPair ns).1
noncomputable def prevK (ns : List ℤ) : Polynomial ℤ := (polyPair ns).2

@[simp] theorem K_nil : K [] = 1 := rfl
@[simp] theorem prevK_nil : prevK [] = 0 := rfl

@[simp] theorem K_snoc (ns : List ℤ) (n : ℤ) :
    K (ns ++ [n]) = C n * (X * K ns) - prevK ns := by
  simp only [K, prevK, polyPair, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[simp] theorem prevK_snoc (ns : List ℤ) (n : ℤ) :
    prevK (ns ++ [n]) = K ns := by
  simp only [K, prevK, polyPair, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[simp] theorem nonzero_snoc (ns : List ℤ) (n : ℤ) :
    Nonzero (ns ++ [n]) ↔ Nonzero ns ∧ n ≠ 0 := by
  simp [Nonzero]
  grind

private theorem deg_aux (ns : List ℤ) (hn : Nonzero ns) :
    K ns ≠ 0 ∧ (K ns).natDegree = ns.length ∧
      (prevK ns).natDegree ≤ ns.length ∧ (K ns).leadingCoeff = ns.prod := by
  induction ns using List.reverseRecOn with
  | nil => simp
  | append_singleton ns n ih =>
    obtain ⟨ht, hn⟩ := (nonzero_snoc _ _).mp hn
    obtain ⟨hne, hd, hdp, hl⟩ := ih ht
    have ha : (C n * (X * K ns)).natDegree = ns.length + 1 := by
      rw [natDegree_C_mul hn, natDegree_X_mul hne, hd]
    have hlt : (prevK ns).natDegree < (C n * (X * K ns)).natDegree := by omega
    have hk : (K (ns ++ [n])).natDegree = ns.length + 1 := by
      rw [K_snoc, natDegree_sub_eq_left_of_natDegree_lt hlt, ha]
    refine ⟨?_, by simpa using hk, ?_, ?_⟩
    · intro h
      simp [h] at hk
    · simp [hd]
    · rw [K_snoc, leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt),
        leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, hl]
      simp [mul_comm]

theorem K_degree {ns : List ℤ} (hn : Nonzero ns) : (K ns).natDegree = ns.length :=
  (deg_aux ns hn).2.1

theorem K_ne_zero {ns : List ℤ} (hn : Nonzero ns) : K ns ≠ 0 := (deg_aux ns hn).1

theorem K_leadingCoeff {ns : List ℤ} (hn : Nonzero ns) :
    (K ns).leadingCoeff = ns.prod := (deg_aux ns hn).2.2.2

/-- Evaluating the positive continuant at n₁,n₂q,n₃,n₄q,... uses only
rational addition and multiplication. The arguments here are reversed. -/
def ratRev (q : ℚ) : List ℤ → ℚ × ℚ
  | [] => (1, 0)
  | n :: ns =>
    let p := ratRev q ns
    ((if ns.length % 2 = 0 then (n : ℚ) else (n : ℚ) * q) * p.1 + p.2, p.1)

def D (q : ℚ) (ns : List ℤ) : ℚ := (ratRev q ns.reverse).1
def prevD (q : ℚ) (ns : List ℤ) : ℚ := (ratRev q ns.reverse).2

@[simp] theorem D_nil (q : ℚ) : D q [] = 1 := rfl
@[simp] theorem prevD_nil (q : ℚ) : prevD q [] = 0 := rfl

@[simp] theorem D_snoc (q : ℚ) (ns : List ℤ) (n : ℤ) :
    D q (ns ++ [n]) =
      (if ns.length % 2 = 0 then (n : ℚ) else (n : ℚ) * q) * D q ns + prevD q ns := by
  simp [D, prevD, List.reverse_append, ratRev]

@[simp] theorem prevD_snoc (q : ℚ) (ns : List ℤ) (n : ℤ) :
    prevD q (ns ++ [n]) = D q ns := by
  simp [D, prevD, List.reverse_append, ratRev]

/-- Both parities of the identity comparing the negative continuant K
and the positive continuant D. -/
theorem eval_pair (q : ℚ) (u : ℂ) (hu : u^2 = -(q : ℂ)) (ns : List ℤ) (m : ℕ) :
    (ns.length = 2*m →
      (K ns).eval₂ (Int.castRingHom ℂ) u = (-1 : ℂ)^m * (D q ns : ℂ) ∧
      (prevK ns).eval₂ (Int.castRingHom ℂ) u = -(-1 : ℂ)^m * u * (prevD q ns : ℂ)) ∧
    (ns.length = 2*m+1 →
      (K ns).eval₂ (Int.castRingHom ℂ) u = (-1 : ℂ)^m * u * (D q ns : ℂ) ∧
      (prevK ns).eval₂ (Int.castRingHom ℂ) u = (-1 : ℂ)^m * (prevD q ns : ℂ)) := by
  induction ns using List.reverseRecOn generalizing m with
  | nil =>
    constructor
    · intro h
      have hm : m = 0 := by simpa using h
      simp [hm]
    · simp
  | append_singleton ns n ih =>
    constructor
    · intro h
      simp only [List.length_append, List.length_singleton] at h
      cases m with
      | zero => omega
      | succ m =>
        have ho := (ih m).2 (by omega)
        have hp : ns.length % 2 ≠ 0 := by omega
        rw [K_snoc, prevK_snoc, D_snoc, ite_eq_right hp, prevD_snoc, eval₂_sub, eval₂_mul,
          eval₂_C, eval₂_mul, eval₂_X, ho.1, ho.2, pow_succ]
        simp only [Int.coe_castRingHom, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
        rw [show (q : ℂ) = -u^2 by rw [hu, neg_neg]]
        constructor <;> ring
    · intro h
      simp only [List.length_append, List.length_singleton] at h
      have he := (ih m).1 (by omega)
      have hp : ns.length % 2 = 0 := by omega
      rw [K_snoc, prevK_snoc, D_snoc, ite_eq_left hp, prevD_snoc, eval₂_sub, eval₂_mul,
        eval₂_C, eval₂_mul, eval₂_X, he.1, he.2]
      simp only [Int.coe_castRingHom, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
      exact ⟨by ring, trivial⟩

theorem K_root_of_D {q : ℚ} {ns : List ℤ} {m : ℕ}
    (hl : ns.length = 2*m+1) (hd : D q ns = 0) (u : ℂ) (hu : u^2 = -(q : ℂ)) :
    (K ns).eval₂ (Int.castRingHom ℂ) u = 0 := by
  rw [((eval_pair q u hu ns m).2 hl).1, hd, Rat.cast_zero, mul_zero]

end LU.Continuant
