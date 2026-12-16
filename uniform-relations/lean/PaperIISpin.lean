module

public import PaperIINorm
public import LyndonUllman.Orbit
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
/-! A shared near-return for the two elliptic generators in the same coordinates. -/
namespace PaperII.Start
noncomputable section
open LU Real Blocks

def spin (w b a : ℝ) : Mat :=
  !![cos a+w*sin a,-b*sin a;b*sin a,cos a-w*sin a]

theorem spin_add {w b : ℝ} (h : b^2-w^2 = 1) (x y : ℝ) :
    spin w b (x+y) = spin w b x * spin w b y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,Matrix.mul_apply,Fin.sum_univ_two,Real.cos_add,Real.sin_add]
  all_goals first | ring1 | linear_combination (sin x*sin y)*h

theorem spin_pow {w b : ℝ} (h : b^2-w^2 = 1) (x : ℝ) (n : ℕ) :
    (spin w b x)^n = spin w b (n*x) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [spin]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,spin_add h]

theorem near (x : ℝ) {h : ℕ} (hh : 0 < h) :
    ∃ m : ℕ, 0 < m ∧ m ≤ h ∧ |sin (m*x)| * h ≤ 10/3 := by
  obtain ⟨m,hp,hm,hd⟩ := Real.exists_nat_abs_mul_sub_round_le (x/π) hh
  let k := round ((m:ℝ)*(x/π))
  have hπ := Real.pi_pos
  have hs : |sin (m*x)| ≤ 1 / ((h:ℝ)+1)*π := by
    have he : (m:ℝ)*x - k*π = ((m:ℝ)*(x/π)-k)*π := by field_simp
    have h := Real.abs_sin_le_abs (x:= (m:ℝ)*x - k*π)
    rw [sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul,he,
      abs_mul,abs_of_pos hπ] at h
    exact h.trans (mul_le_mul_of_nonneg_right hd hπ.le)
  refine ⟨m,hp,hm,?_⟩
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hs
  linarith [abs_nonneg (sin (m*x)),Real.pi_lt_d2]

theorem spin_small {w b a : ℝ} (h : (|w|+|b|)*|sin a| ≤ 1/6) :
    Small (7/6) (spin w b a) := by
  intro j
  fin_cases j <;> simp [spin]
  · have h₁ := abs_add_le (cos a) (w*sin a)
    rw [abs_mul] at h₁
    linarith [Real.abs_cos_le_one a]
  · have h₁ := abs_sub (cos a) (w*sin a)
    rw [abs_mul] at h₁
    linarith [Real.abs_cos_le_one a]

def scale (r : ℝ) (X : Mat) : Mat :=
  !![X 0 0,r*X 0 1;X 1 0/r,X 1 1]

theorem scale_mul {r : ℝ} (hr : 0 < r) (X Y : Mat) :
    scale r (X*Y) = scale r X * scale r Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scale,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp

@[simp] theorem scale_one (r : ℝ) : scale r 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scale]

theorem scale_pow {r : ℝ} (hr : 0 < r) (X : Mat) (n : ℕ) :
    scale r (X^n) = scale r X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,scale_mul hr,ih,pow_succ]

end
end PaperII.Start
