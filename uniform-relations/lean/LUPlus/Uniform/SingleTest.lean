module

public import LUPlus.Uniform.AllPolynomials
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Deciding whether a fixed word is a universal law

Only one pair over the quotient of the integer polynomial ring is needed.
The proof recovers divisibility of all four integral coefficients,
including when the polynomial vanishes at zero or has nonunit content.
-/

namespace LU.Uniform
open Polynomial
noncomputable section

def DividesCoeffs (p : ℤ[X]) (w : Word) : Prop :=
  p ∣ (coeffs w).lo ∧ p ∣ (coeffs w).up ∧
  p ∣ (coeffs w).lu ∧ p ∣ (coeffs w).ul

theorem coeff_det (w : Word) :
    (coeffs w).lu + (coeffs w).ul + X*(coeffs w).lu*(coeffs w).ul -
      (coeffs w).lo*(coeffs w).up = 0 := by
  induction w with
  | nil => simp [coeffs]
  | cons s w ih =>
    cases s <;> simp only [coeffs, prepend] <;> linear_combination ih

theorem cancel_two_X {p e : ℤ[X]} (hp : p ≠ 0) (hx : p ∣ X*e) (h₂ : p ∣ 2*e) :
    p ∣ e := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h₂
  have he : X*b = 2*a := by
    apply mul_left_cancel₀ hp
    rw [mul_left_comm p X, ← hb, mul_left_comm p 2, ← ha, mul_left_comm X]
  have haz : a.eval 0 = 0 := by
    have hv := congrArg (Polynomial.eval (0:ℤ)) he
    norm_num at hv
    exact hv
  have hxa : X ∣ a := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero a).trans haz)
  obtain ⟨r,hr⟩ := hxa
  refine ⟨r,?_⟩
  rw [hr, mul_left_comm p X] at ha
  exact mul_left_cancel₀ X_ne_zero ha

theorem recover_coeffs {p : ℤ[X]} {w : Word} (hp : p ≠ 0)
    (hl : p ∣ (coeffs w).lo) (hu : p ∣ (coeffs w).up)
    (hde : p ∣ (coeffs w).lu - (coeffs w).ul) (he : p ∣ X*(coeffs w).ul) :
    DividesCoeffs p w := by
  have hsum : p ∣ (coeffs w).lu + (coeffs w).ul := by
    have h := dvd_sub (dvd_mul_of_dvd_left hl (coeffs w).up)
      (dvd_mul_of_dvd_left he (coeffs w).lu)
    convert h using 1
    linear_combination coeff_det w
  have h₂ : p ∣ 2*(coeffs w).ul := by
    convert dvd_sub hsum hde using 1
    ring
  have h := cancel_two_X hp he h₂
  exact ⟨hl,hu,by simpa using dvd_add hde h,h⟩

abbrev Four (R : Type) := Matrix (Fin 4) (Fin 4) R

def testX (R : Type) [CommRing R] : Four R :=
  !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,0,1,0]

def testY {R : Type} [CommRing R] (t : R) : Four R :=
  !![0,t,0,0; 0,0,0,0; 1,0,0,t; 0,-1,0,0]

variable {R : Type} [CommRing R]

theorem testX_sq (R : Type) [CommRing R] : testX R * testX R = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [testX, Matrix.mul_apply, Fin.sum_univ_succ]

theorem testY_sq (t : R) : testY t * testY t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [testY, Matrix.mul_apply, Fin.sum_univ_succ]

theorem testParameter (t : R) :
    testX R * testY t + testY t * testX R = Matrix.scalar (Fin 4) t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [testX, testY, Matrix.scalar_apply]

theorem atZ_hom {T : Type*} [Ring T] (f : ℤ[X] →+* T) (p : ℤ[X]) :
    atZ (f X) p = f p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add f,hp,hq]
  | monomial i n =>
    have h : C n = (n : ℤ[X]) := by simp
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, atZ_C, atZ_X,
      map_mul f, map_pow f, h, map_intCast]

private theorem first_column (t l u d e : R) (h :
    normal (testX R) (testY t) (Matrix.scalar (Fin 4) l) (Matrix.scalar (Fin 4) u)
      (Matrix.scalar (Fin 4) d) (Matrix.scalar (Fin 4) e) = 1) :
    l = 0 ∧ u = 0 ∧ d-e = 0 ∧ t*e = 0 := by
  have h₀ (i : Fin 4) := congrArg (fun M : Four R => M i 0) h
  have h₁ := h₀ 1
  have h₂ := h₀ 2
  have h₃ := h₀ 3
  have h₄ := h₀ 0
  simp [normal, testX, testY, Matrix.scalar_apply]
    at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,by simpa [sub_eq_add_neg] using h₃,h₄⟩

abbrev TestRing (p : ℤ[X]) := ℤ[X] ⧸ Ideal.span ({p} : Set ℤ[X])

def project (p : ℤ[X]) : ℤ[X] →+* TestRing p := Ideal.Quotient.mk _

def pairLaw (p : ℤ[X]) (w : Word) : Prop :=
  value (testX (TestRing p)) (testY (project p X)) w = 1

theorem project_zero {p f : ℤ[X]} : project p f = 0 ↔ p ∣ f := by
  rw [project, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem pairLaw_coeffs {p : ℤ[X]} {w : Word} (hp : p ≠ 0) (h : pairLaw p w) :
    DividesCoeffs p w := by
  let f := (Matrix.scalar (Fin 4)).comp (project p)
  have hm (g : ℤ[X]) : atZ (Matrix.scalar (Fin 4) (project p X)) g =
      Matrix.scalar (Fin 4) (project p g) := atZ_hom f g
  unfold pairLaw at h
  rw [normal_form (testX_sq _) (testY_sq _), testParameter, hm, hm, hm, hm] at h
  obtain ⟨hl,hu,hde,he⟩ := first_column _ _ _ _ _ h
  rw [← map_sub] at hde
  rw [← map_mul] at he
  exact recover_coeffs hp (project_zero.mp hl) (project_zero.mp hu)
    (project_zero.mp hde) (project_zero.mp he)

theorem DividesCoeffs.law {p : ℤ[X]} {w : Word} (h : DividesCoeffs p w)
    {T : Type*} [Ring T] (x y : T) (hx : x*x = 0) (hy : y*y = 0)
    (he : atZ (x*y+y*x) p = 0) : value x y w = 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  obtain ⟨r,hr⟩ := matches_coefficients hx hy ha hb hc hd
  rw [parameter,he,mul_zero] at hr
  exact sub_eq_zero.mp hr

theorem pair_iff_universal (p : ℤ[X]) (hp : p ≠ 0) (w : Word) :
    pairLaw p w ↔ ∀ {T : Type} [Ring T] (x y : T), x*x = 0 → y*y = 0 →
      atZ (x*y+y*x) p = 0 → value x y w = 1 := by
  refine ⟨fun h => (pairLaw_coeffs hp h).law,?_⟩
  intro h
  apply h _ _ (testX_sq _) (testY_sq _)
  rw [testParameter]
  refine (atZ_hom ((Matrix.scalar (Fin 4)).comp (project p)) p).trans ?_
  simp [RingHom.comp_apply, project_zero.mpr (dvd_refl p)]

theorem universal_iff_coeffs (p : ℤ[X]) (hp : p ≠ 0) (w : Word) :
    (∀ {T : Type} [Ring T] (x y : T), x*x = 0 → y*y = 0 →
      atZ (x*y+y*x) p = 0 → value x y w = 1) ↔ DividesCoeffs p w := by
  exact ⟨fun h => pairLaw_coeffs hp ((pair_iff_universal p hp w).mpr h),fun h => h.law⟩

end
end LU.Uniform
