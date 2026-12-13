module

public import LUPlus.Trace.Obstruction
public import LUPlus.Uniform.ComplexPair
public import LUPlus.Continuant.Gap
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section

/-!
# Algebraic degree, conjugate parameters and the open disk

The same word is a relation at every algebraic conjugate. The trace
estimate bounds the degree by the syllables of the original word.
-/

namespace LU.Trace
open LU.Continuant LU.Simultaneous LU.Uniform Polynomial
noncomputable section

variable {z : ℂ} {w : Word}

def specialize (z : ℂ) : ℚ[X] →+* ℂ := (aeval z).toRingHom

theorem specialize_letter (z : ℂ) (s : Letter) :
    (specialize z).mapMatrix (symbolicLetter s) = Uniform.step (cLow z) cHigh s := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp [specialize, RingHom.mapMatrix_apply, symbolicLetter, Uniform.step, cLow, cHigh]

theorem complex_value (z : ℂ) (w : Word) :
    (specialize z).mapMatrix (symbolic w) = value (cLow z) cHigh w := by
  induction w with
  | nil => rw [symbolic_nil, map_one, value_nil]
  | cons s w ih => rw [symbolic_cons, map_mul, specialize_letter, ih, value_cons]

theorem complex_relation_iff (z : ℂ) (w : Word) :
    value (cLow z) cHigh w = 1 ↔ ∀ i j, aeval z ((symbolic w - 1) i j) = 0 := by
  rw [← complex_value, ← sub_eq_zero, ← map_one (specialize z).mapMatrix, ← map_sub]
  exact Matrix.ext_iff.symm

theorem symbolic_ne_one (hw : Reduced w) (hne : w ≠ []) : symbolic w ≠ 1 := by
  intro he
  have hh := symbolic_real 4 w
  rw [he, map_one] at hh
  have hb := syllable_gap (q:=4) (by norm_num) hw hne (by simpa using hh.symm)
  norm_num at hb

theorem algebraic (hw : Reduced w) (hne : w ≠ []) (he : value (cLow z) cHigh w = 1) :
    IsAlgebraic ℚ z := by
  by_contra hn
  apply symbolic_ne_one hw hne
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  change (symbolic w - 1) i j = 0
  by_contra ht
  exact hn ⟨_, ht, (complex_relation_iff z w).mp he i j⟩

theorem minimal_divides (he : value (cLow z) cHigh w = 1) :
    Multiple (minpoly ℚ z) (symbolic w - 1) := by
  intro i j
  exact minpoly.dvd ℚ z ((complex_relation_iff z w).mp he i j)

theorem conjugate_relation (he : value (cLow z) cHigh w = 1)
    {z' : ℂ} (h : aeval z' (minpoly ℚ z) = 0) :
    value (cLow z') cHigh w = 1 := by
  apply (complex_relation_iff z' w).mpr
  intro i j
  obtain ⟨r,hr⟩ := minimal_divides he i j
  rw [hr, map_mul, h, zero_mul]

theorem algebraic_degree_bound (hz : z ≠ 0) (hw : Reduced w) (hne : w ≠ [])
    (he : value (cLow z) cHigh w = 1) :
    4 * (minpoly ℚ z).natDegree + 2 ≤ syllableCount w := by
  have hi := (algebraic hw hne he).isIntegral
  apply degree_bound hw hne _ (minpoly.natDegree_pos hi) (minimal_divides he)
  rw [← coeff_zero_eq_eval_zero]
  exact minpoly.coeff_zero_ne_zero hi hz

private theorem complex_frame (h : Related z) :
    ∃ v : Word, Framed .a .bi v ∧ LU.eval 1 v = 1 ∧ value (cLow z) cHigh v = 1 := by
  obtain ⟨w,hw,hn,he⟩ := h
  obtain ⟨v,hv,hvn,he'⟩ := Relative.rational_relation 1 (by norm_num) (by norm_num)
  obtain ⟨t,_,ht⟩ := frame .a hw hn
  obtain ⟨s,_,hs⟩ := frame .b hv hvn
  have h₁ := cLow_sq z
  have h₂ := cHigh_sq
  have hc : value (cLow z) cHigh (conjugate t w) = 1 := by
    rw [conjugate, value_append, value_append, he, mul_one, value_inverse h₁ h₂]
  have hi : value (cLow z) cHigh (invWord (conjugate t w)) = 1 := by
    simpa only [hc,one_mul] using value_inverse h₁ h₂ (conjugate t w)
  refine ⟨_,comm_frame ht hs,eval_comm (Or.inr (eval_conjugate s (by simpa using he'))),?_⟩
  simp only [Simultaneous.comm, value_append, hc, hi, one_mul, mul_one, value_inverse h₁ h₂]

theorem complex_certificate (h : Related z) {u : ℂ} (hu : u^2 = -z) :
    ∃ ns : List ℤ, Nonzero ns ∧ 5 ≤ ns.length ∧ ns.length % 2 = 1 ∧
      (K ns).eval₂ (Int.castRingHom ℂ) u = 0 ∧
      (prevK ns).eval₂ (Int.castRingHom ℂ) u = (-1 : ℂ)^(ns.length/2) := by
  obtain ⟨w,hf,hr,he⟩ := complex_frame h
  obtain ⟨hn,ho,hl,_⟩ := extract_valid (q:=1) (by norm_num) hf.reduced hf.ne_nil
    (by simpa using hr)
  have hs (i j : Fin 2) : (pull (symbolic w i j)).eval u = (1 : CM) i j := by
    rw [pull_eval,hu,neg_neg]
    have h := (complex_value z w).trans he
    exact congrArg (fun A : CM => A i j) h
  obtain ⟨hK,hP⟩ := symbolic_chebyshev hf (k:=(extract w).length/2) (by omega)
  refine ⟨extract w,hn,hl,ho,?_,?_⟩
  · rw [← eval_overC, hK, eval_mul, hs]
    simp
  · rw [← eval_overC, hP, eval_mul, hs, eval_C]
    simp

theorem disk (h : Related z) : ‖z‖ < 4 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-z) (by decide : 0 < 2)
  obtain ⟨_,hn,_,_,he,_⟩ := complex_certificate h hu
  have hb : ‖u‖^2 < (4 : ℝ) := by nlinarith [root_lt_two hn he, norm_nonneg u]
  rwa [← norm_pow, hu, norm_neg] at hb

/-- Every conjugate obeys the same marked relation and the strict radius bound. -/
theorem all_conjugates (h : Related z) :
    IsAlgebraic ℚ z ∧ ∀ z' : ℂ, aeval z' (minpoly ℚ z) = 0 → Related z' ∧ ‖z'‖ < 4 := by
  obtain ⟨w,hw,hn,he⟩ := h
  refine ⟨algebraic hw hn he,fun z' hz' => ?_⟩
  have hr : Related z' := ⟨w,hw,hn,conjugate_relation he hz'⟩
  exact ⟨hr,disk hr⟩

end
end LU.Trace
