module

public import LUPlus.Uniform.Matches
public import LUPlus.Continuant.Gap

@[expose] public section

/-!
# A uniform law for square-zero pairs over arbitrary rings

The same nonempty reduced word works for every ring, in every characteristic,
and in all dimensions. The list of rational roots can contain repetitions,
and zero is allowed. The reverse implication already holds on 2 by 2 matrices.
-/

namespace LU.Uniform

open LU.Simultaneous
open Polynomial

universe u

noncomputable section

def annihilator {R : Type*} [Ring R] (S : List ℚ) (t : R) : R :=
  (S.map fun q => (q.den : R)*t - (q.num : R)).prod

theorem eval_annihilator {R : Type*} [Ring R] (t : R) (S : List ℚ) :
    atZ t (S.map linear).prod = annihilator S t := by
  simp [annihilator, map_list_prod, List.map_map, Function.comp_def, linear]

theorem simultaneous_matches (S : List ℚ) (hs : ∀ q ∈ S, |q| < 4) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧
      ∀ {R : Type u} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        Matches x y (S.map linear).prod w := by
  induction S with
  | nil =>
    refine ⟨[.a], by unfold Reduced; simp, by simp, ?_⟩
    intro R inst x y _ _
    exact ⟨value x y [.a] - 1, by simp⟩
  | cons q S ih =>
    obtain ⟨r,hr,hrn,hpoint⟩ := at_point q (hs q (by simp))
    obtain ⟨s,hs',hsn,hms⟩ := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    obtain ⟨a₀,_,ha⟩ := frame .a hr hrn
    obtain ⟨b₀,_,hb⟩ := frame .b hs' hsn
    have hf := comm_frame ha hb
    refine ⟨_,hf.reduced,hf.ne_nil,?_⟩
    intro R inst x y hx hy
    rw [List.map_cons, List.prod_cons]
    exact Matches.product hx hy ((matches_linear hx hy hpoint).conjugated hx hy a₀)
      ((hms x y hx hy).conjugated hx hy b₀)

/-- One law, with the ring and the elements quantified after the word. -/
theorem square_zero_law (S : List ℚ) (hs : ∀ q ∈ S, |q| < 4) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧
      ∀ {R : Type u} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        annihilator S (x*y + y*x) = 0 → value x y w = 1 := by
  obtain ⟨w,hw,hn,h⟩ := simultaneous_matches.{u} S hs
  refine ⟨w,hw,hn,?_⟩
  intro R inst x y hx hy ha
  obtain ⟨d,hd⟩ := h x y hx hy
  rw [eval_annihilator, parameter, ha, mul_zero] at hd
  exact sub_eq_zero.mp hd

def low (t : ℝ) : Mat := !![0,0;t,0]
def high : Mat := !![0,1;0,0]

theorem low_sq (t : ℝ) : low t * low t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [low, Matrix.mul_apply, Fin.sum_univ_two]

theorem high_sq : high * high = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [high, Matrix.mul_apply, Fin.sum_univ_two]

theorem scalar_parameter (t : ℝ) :
    low t * high + high * low t = Matrix.scalar (Fin 2) t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [low, high, Matrix.scalar_apply]

theorem scalar_annihilator {q : ℚ} {S : List ℚ} (hq : q ∈ S) :
    annihilator S (low q * high + high * low q) = 0 := by
  have he : (q.den : ℝ)*(q:ℝ) - (q.num : ℝ) = 0 := by
    exact sub_eq_zero.mpr (by exact_mod_cast q.den_mul_eq_num)
  have hm := congrArg (Matrix.scalar (Fin 2)) he
  rw [map_sub, map_mul, map_natCast, map_intCast, map_zero] at hm
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hq
  rw [scalar_parameter, annihilator, List.map_append, List.prod_append, List.map_cons,
    List.prod_cons]
  simp only [hm, zero_mul, mul_zero]

theorem value_standard (t : ℝ) (w : Word) :
    value (low t) high w = eval t w := by
  have h : step (low t) high = mat t := by
    funext s
    ext i j
    cases s <;> fin_cases i <;> fin_cases j <;>
      simp [step, low, high, mat, A, B]
  simp only [value, eval, h]

/-- The threshold is necessary and sufficient. The universal quantifier in
this equivalence can be restricted to small rings, since the obstruction is
detected already in the ring of real matrices of order two. -/
theorem square_zero_iff (S : List ℚ) :
    (∃ w : Word, Reduced w ∧ w ≠ [] ∧
      ∀ {R : Type} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        annihilator S (x*y + y*x) = 0 → value x y w = 1) ↔
    ∀ q ∈ S, |q| < 4 := by
  refine ⟨?_, square_zero_law S⟩
  rintro ⟨w,hw,hn,h⟩ q hq
  by_cases hz : q = 0
  · simp [hz]
  have he := h (low q) high (low_sq _) high_sq (scalar_annihilator hq)
  rw [value_standard] at he
  have hgap := LU.Continuant.syllable_gap hz hw hn he
  by_contra! hle
  have hnp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
    (sq_nonneg (LU.Continuant.syllableCount w : ℚ))
  linarith

end
end LU.Uniform
