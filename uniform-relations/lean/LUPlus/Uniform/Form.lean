module

public import LUPlus.Uniform.Linear

@[expose] public section

/-!
# Universal evaluation on a pair of square-zero elements

The four integer polynomials record the coefficients of a, b, ab and ba,
respectively. Their argument is the anticommutator ab + ba. The letter a is
the lower shear and b the upper one, consistently with the base theorem.
-/
namespace LU.Uniform
open Polynomial
noncomputable section

structure Coeffs where
  lo : ℤ[X]
  up : ℤ[X]
  lu : ℤ[X]
  ul : ℤ[X]

def prepend (s : Letter) (p : Coeffs) : Coeffs :=
  match s with
  | .a  => ⟨p.lo+1+X*p.ul, p.up, p.lu+p.up, p.ul⟩
  | .ai => ⟨p.lo-1-X*p.ul, p.up, p.lu-p.up, p.ul⟩
  | .b  => ⟨p.lo, p.up+1+X*p.lu, p.lu, p.ul+p.lo⟩
  | .bi => ⟨p.lo, p.up-1-X*p.lu, p.lu, p.ul-p.lo⟩

def coeffs : Word → Coeffs
  | [] => ⟨0,0,0,0⟩
  | s :: w => prepend s (coeffs w)

variable {R : Type*} [Ring R]

def step (x y : R) : Letter → R
  | .a => 1+x
  | .ai => 1-x
  | .b => 1+y
  | .bi => 1-y

def value (x y : R) (w : Word) : R := (w.map (step x y)).prod

@[simp] theorem value_nil (x y : R) : value x y [] = 1 := rfl

theorem value_cons (x y : R) (s : Letter) (w : Word) :
    value x y (s :: w) = step x y s * value x y w := by simp [value]

theorem value_append (x y : R) (w v : Word) :
    value x y (w ++ v) = value x y w * value x y v := by simp [value]

def normal (x y l u d e : R) : R := 1 + x*l + y*u + (x*y)*d + (y*x)*e

private theorem times_x {x y : R} (hx : x*x = 0) (l u d e : R) :
    x * normal x y l u d e = x + x*y*u + x*((x*y+y*x)*e) := by
  simp only [normal, add_mul, mul_add, mul_one, ← mul_assoc, hx, zero_mul, add_zero, zero_add]

private theorem times_y {x y : R} (hy : y*y = 0) (l u d e : R) :
    y * normal x y l u d e = y + y*x*l + y*((x*y+y*x)*d) := by
  simp only [normal, add_mul, mul_add, mul_one, ← mul_assoc, hy, zero_mul, add_zero]

theorem normal_form {x y : R} (hx : x*x = 0) (hy : y*y = 0) (w : Word) :
    value x y w = normal x y (atZ (x*y+y*x) (coeffs w).lo) (atZ (x*y+y*x) (coeffs w).up)
      (atZ (x*y+y*x) (coeffs w).lu) (atZ (x*y+y*x) (coeffs w).ul) := by
  induction w with
  | nil => simp [normal, coeffs]
  | cons s w ih =>
    rw [value_cons, ih]
    cases s <;>
      simp only [step, add_mul, sub_mul, one_mul, times_x hx, times_y hy,
        coeffs, prepend, map_add, map_mul, map_one, atZ_X, map_sub] <;>
      unfold normal <;> noncomm_ring

theorem real_form (t : ℝ) (w : Word) :
    eval t w =
      !![1+t*atZ t (coeffs w).ul, atZ t (coeffs w).up;
         t*atZ t (coeffs w).lo, 1+t*atZ t (coeffs w).lu] := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coeffs]
  | cons s w ih =>
    rw [eval_cons, ih]
    ext i j
    cases s <;> fin_cases i <;> fin_cases j <;>
      simp [mat, A, B, coeffs, prepend, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def Vanish (q : ℚ) (w : Word) : Prop :=
  atZ q (coeffs w).lo = 0 ∧ atZ q (coeffs w).up = 0 ∧
  atZ q (coeffs w).lu = 0 ∧ atZ q (coeffs w).ul = 0

theorem vanish_nonzero {q : ℚ} {w : Word} (hq : q ≠ 0) (h : eval (q:ℝ) w = 1) :
    Vanish q w := by
  rw [real_form] at h
  have hr : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have hb (i j : Fin 2) := congrArg (fun M : Mat => M i j) h
  have h₀ := hb 0 0
  have h₁ := hb 0 1
  have h₂ := hb 1 0
  have h₃ := hb 1 1
  simp [hr] at h₀ h₁ h₂ h₃
  unfold Vanish
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply Rat.cast_injective (α:=ℝ)
    rwa [Rat.cast_zero, atZ_cast]

/-- A triple commutator handles the central parameter zero. -/
def nilWord : Word := [.a,.b,.ai,.bi,.a,.b,.a,.bi,.ai,.ai]

theorem vanish_zero : Vanish 0 nilWord := by
  unfold Vanish
  simp only [nilWord, coeffs, prepend, map_add, map_sub, map_mul, map_one, map_zero, atZ_X]
  norm_num

theorem at_point (q : ℚ) (hb : |q| < 4) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ Vanish q w := by
  by_cases hq : q = 0
  · subst q
    exact ⟨nilWord, by unfold Reduced nilWord; decide, by decide, vanish_zero⟩
  obtain ⟨w,hw,hn,he⟩ := LU.Relative.rational_relation q hq hb
  exact ⟨w,hw,hn,vanish_nonzero hq he⟩

end
end LU.Uniform
