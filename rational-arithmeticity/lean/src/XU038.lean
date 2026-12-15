module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.OperatorNorm
public import XU012
public import XU021
public import XU022
public import XU023
public import XU024
public import XU025
public import XU026
public import XU035
public import XU036
public import XU037
public import XUCommon

@[expose] public section

-- Source module Erdos821.P6Cut.Separation
section
noncomputable section
open scoped BigOperators ContDiff
open Filter MeasureTheory

namespace Erdos821.P6Cut
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- The exact smooth weights in logarithmic variables after determinant
reconstruction. The compact localization is fixed before all precisions. -/
def pulledCutoff (U V Z E : ℝ) (k : ℤ) (etae etan : ℝ → ℝ)
    (localizer : (Fin 3 → ℝ) → ℝ) (t : Fin 3 → ℝ) : ℂ :=
  let m := U * Real.exp (t 0)
  let m' := U * Real.exp (t 1)
  let z := Z * Real.exp (t 2)
  (localizer t * etae ((m' - m) / (2 * k * E)) *
    etan ((m' - m) * z / (k * m * m' * V) + 1 / (m * V)) : ℝ)

/-- Quantitative three-variable Fourier separation. All exponents and
constants are fixed before the tail saving A and before discrepancy B. -/
def PulledCutoffSeparationTask : Prop :=
  ClassicalInputs →
  ∀ (C K0 CZ R : ℝ) (bounds localBounds : ℕ → ℝ)
    (localizer : (Fin 3 → ℝ) → ℝ),
    0 < C → 0 < K0 → 0 < CZ → 0 < R →
    (∀ j, 0 ≤ bounds j ∧ 0 ≤ localBounds j) →
    ContDiff ℝ ∞ localizer →
    Function.support localizer ⊆ Metric.closedBall 0 R →
    (∀ j y, ‖iteratedFDeriv ℝ j localizer y‖ ≤ localBounds j) →
    ∃ Cf K : ℝ, 0 < Cf ∧ 0 < K ∧
      ∀ A : ℝ, 0 < A → ∃ KA : ℝ, 0 < KA ∧ ∀ᶠ x : ℝ in atTop,
        ∀ (U V Z : ℝ) (k : ℤ) (etae etan : ℝ → ℝ),
          1 ≤ U → 1 ≤ V → x / 8 ≤ U * V → U * V ≤ 8 * x →
          0 < Z → Z ≤ x * L x ^ CZ → k ≠ 0 →
          ContDiff ℝ ∞ etae → ContDiff ℝ ∞ etan →
          (∀ j y, ‖iteratedDeriv j etae y‖ ≤ bounds j * L x ^ (C * (j + 1)) ∧
            ‖iteratedDeriv j etan y‖ ≤ bounds j * L x ^ (C * (j + 1))) →
          ∃ a : (Fin 3 → ℝ) → ℂ,
            Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ L x ^ K ∧
            (∀ t, pulledCutoff U V Z (U * L x ^ (-K0)) k etae etan localizer t =
              ∫ ξ, a ξ * e (∑ i, ξ i * t i)) ∧
            (∫ ξ in {ξ : Fin 3 → ℝ | L x ^ Cf < ‖ξ‖}, ‖a ξ‖) ≤
              KA * L x ^ (-A)

-- Helper: 1D exp has all iterated Fréchet derivatives of norm exp.
lemma norm_iteratedFDeriv_exp (n : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp y‖ = Real.exp y := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    Real.iter_deriv_exp]
  simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

-- Tight bound for exp of a continuous linear form (no factorial).
lemma norm_iteratedFDeriv_exp_comp_linear
    (Lin : (Fin 3 → ℝ) →L[ℝ] ℝ) (x : Fin 3 → ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun t => Real.exp (Lin t)) x‖ ≤
      Real.exp (Lin x) * ‖Lin‖ ^ i := by
  have heq : (fun t => Real.exp (Lin t)) = Real.exp ∘ ⇑Lin := rfl
  rw [heq, Lin.iteratedFDeriv_comp_right Real.contDiff_exp x le_top]
  calc ‖(iteratedFDeriv ℝ i Real.exp (Lin x)).compContinuousLinearMap
        fun _ => Lin‖
      ≤ ‖iteratedFDeriv ℝ i Real.exp (Lin x)‖ * ∏ _ : Fin i, ‖Lin‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = Real.exp (Lin x) * ‖Lin‖ ^ i := by
        rw [norm_iteratedFDeriv_exp]
        simp [Finset.prod_const, Finset.card_univ]

lemma norm_proj_le (i : Fin 3) :
    ‖(ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa using norm_le_pi_norm x i

-- Linear forms appearing in the pulled-back arguments.
def l0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)
def l1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)
def l20 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)
def l21 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)
def lm0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  -(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)

@[simp] lemma l0_apply (t : Fin 3 → ℝ) : l0 t = t 0 := rfl
@[simp] lemma l1_apply (t : Fin 3 → ℝ) : l1 t = t 1 := rfl
lemma l20_apply (t : Fin 3 → ℝ) : l20 t = t 2 - t 0 := by
  simp [l20]
lemma l21_apply (t : Fin 3 → ℝ) : l21 t = t 2 - t 1 := by
  simp [l21]
lemma lm0_apply (t : Fin 3 → ℝ) : lm0 t = -(t 0) := by
  simp [lm0]

lemma norm_l0_le : ‖l0‖ ≤ 1 := norm_proj_le 0
lemma norm_l1_le : ‖l1‖ ≤ 1 := norm_proj_le 1
lemma norm_l20_le : ‖l20‖ ≤ 2 := by
  have h2 := norm_proj_le (2 : Fin 3)
  have h0 := norm_proj_le (0 : Fin 3)
  dsimp [l20]
  calc ‖ContinuousLinearMap.proj (2 : Fin 3) -
        ContinuousLinearMap.proj (0 : Fin 3)‖
      ≤ ‖(ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)‖ +
        ‖(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 := by gcongr
    _ = 2 := by norm_num
lemma norm_l21_le : ‖l21‖ ≤ 2 := by
  have h2 := norm_proj_le (2 : Fin 3)
  have h1 := norm_proj_le (1 : Fin 3)
  dsimp [l21]
  calc ‖ContinuousLinearMap.proj (2 : Fin 3) -
        ContinuousLinearMap.proj (1 : Fin 3)‖
      ≤ ‖(ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)‖ +
        ‖(ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 := by gcongr
    _ = 2 := by norm_num
lemma norm_lm0_le : ‖lm0‖ ≤ 1 := by
  have h0 := norm_proj_le (0 : Fin 3)
  dsimp [lm0]
  calc ‖-(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)‖
      = ‖(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)‖ := norm_neg _
    _ ≤ 1 := h0

-- Membership in the localizer ball gives a norm bound.
lemma norm_le_of_mem_ball {R : ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) : ‖y‖ ≤ R := by
  have h := Metric.mem_closedBall.mp hy
  simpa [dist_eq_norm] using h

-- Coordinate bound on the ball.
lemma abs_coord_le_of_mem_ball {R : ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) (i : Fin 3) :
    |y i| ≤ R := by
  have hnorm := norm_le_of_mem_ball hy
  calc |y i| = ‖y i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖y‖ := norm_le_pi_norm y i
    _ ≤ R := hnorm

-- Exponential bounds on the ball.
lemma exp_l0_le_of_mem_ball {R : ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) :
    Real.exp (l0 y) ≤ Real.exp R := by
  apply Real.exp_le_exp.mpr
  have h := abs_coord_le_of_mem_ball hy 0
  have hle : y 0 ≤ R := le_trans (le_abs_self _) h
  simpa [l0] using hle

lemma exp_l1_le_of_mem_ball {R : ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) :
    Real.exp (l1 y) ≤ Real.exp R := by
  apply Real.exp_le_exp.mpr
  have h := abs_coord_le_of_mem_ball hy 1
  have hle : y 1 ≤ R := le_trans (le_abs_self _) h
  simpa [l1] using hle

lemma exp_l20_le_of_mem_ball {R : ℝ} {y : Fin 3 → ℝ} (hR : 0 ≤ R)
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) :
    Real.exp (l20 y) ≤ Real.exp (2 * R) := by
  apply Real.exp_le_exp.mpr
  have h2 := abs_coord_le_of_mem_ball hy 2
  have h0 := abs_coord_le_of_mem_ball hy 0
  have : y 2 - y 0 ≤ 2 * R := by
    have h2' : y 2 ≤ R := le_trans (le_abs_self _) h2
    have h0' : -(y 0) ≤ R := le_trans (neg_le_abs _) h0
    linarith
  simpa [l20] using this

lemma exp_l21_le_of_mem_ball {R : ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) :
    Real.exp (l21 y) ≤ Real.exp (2 * R) := by
  apply Real.exp_le_exp.mpr
  have h2 := abs_coord_le_of_mem_ball hy 2
  have h1 := abs_coord_le_of_mem_ball hy 1
  have : y 2 - y 1 ≤ 2 * R := by
    have h2' : y 2 ≤ R := le_trans (le_abs_self _) h2
    have h1' : -(y 1) ≤ R := le_trans (neg_le_abs _) h1
    linarith
  simpa [l21] using this

lemma exp_lm0_le_of_mem_ball {R : ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) :
    Real.exp (lm0 y) ≤ Real.exp R := by
  apply Real.exp_le_exp.mpr
  have h0 := abs_coord_le_of_mem_ball hy 0
  have : -(y 0) ≤ R := le_trans (neg_le_abs _) h0
  simpa [lm0] using this

-- Smoothness of exp of linear forms.
lemma contDiff_exp_l0 : ContDiff ℝ ∞ (fun t : Fin 3 → ℝ => Real.exp (l0 t)) :=
  Real.contDiff_exp.comp_continuousLinearMap
lemma contDiff_exp_l1 : ContDiff ℝ ∞ (fun t : Fin 3 → ℝ => Real.exp (l1 t)) :=
  Real.contDiff_exp.comp_continuousLinearMap
lemma contDiff_exp_l20 : ContDiff ℝ ∞ (fun t : Fin 3 → ℝ => Real.exp (l20 t)) :=
  Real.contDiff_exp.comp_continuousLinearMap
lemma contDiff_exp_l21 : ContDiff ℝ ∞ (fun t : Fin 3 → ℝ => Real.exp (l21 t)) :=
  Real.contDiff_exp.comp_continuousLinearMap
lemma contDiff_exp_lm0 : ContDiff ℝ ∞ (fun t : Fin 3 → ℝ => Real.exp (lm0 t)) :=
  Real.contDiff_exp.comp_continuousLinearMap

-- Clean inner maps (exp of linear forms with constant coefficients).
def PhiE (Lpow : ℝ) (k : ℤ) (t : Fin 3 → ℝ) : ℝ :=
  Lpow / (2 * k) * (Real.exp (l1 t) - Real.exp (l0 t))

def PhiN (cN1 cN2 : ℝ) (t : Fin 3 → ℝ) : ℝ :=
  cN1 * (Real.exp (l20 t) - Real.exp (l21 t)) + cN2 * Real.exp (lm0 t)

-- Smoothness of clean inner maps (coefficients are constant in t).
lemma contDiff_PhiE (Lpow : ℝ) (k : ℤ) : ContDiff ℝ ∞ (PhiE Lpow k) := by
  have h : PhiE Lpow k =
      fun t : Fin 3 → ℝ => Lpow / (2 * (k : ℝ)) *
        (Real.exp (l1 t) - Real.exp (l0 t)) := rfl
  rw [h]
  exact contDiff_const.mul (contDiff_exp_l1.sub contDiff_exp_l0)
lemma contDiff_PhiN (cN1 cN2 : ℝ) : ContDiff ℝ ∞ (PhiN cN1 cN2) := by
  have h : PhiN cN1 cN2 = fun t : Fin 3 → ℝ =>
      cN1 * (Real.exp (l20 t) - Real.exp (l21 t)) + cN2 * Real.exp (lm0 t) := rfl
  rw [h]
  exact (contDiff_const.mul (contDiff_exp_l20.sub contDiff_exp_l21)).add
    (contDiff_const.mul contDiff_exp_lm0)

-- Derivative bound for PhiE on the ball (uniform in order).
lemma norm_PhiE_le (Lpow : ℝ) (k : ℤ) (R : ℝ) (y : Fin 3 → ℝ) (i : ℕ)
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) :
    ‖iteratedFDeriv ℝ i (PhiE Lpow k) y‖ ≤
      ‖Lpow / (2 * (k : ℝ))‖ * (2 * Real.exp R) := by
  have hE1 : ContDiffAt ℝ i (fun t : Fin 3 → ℝ => Real.exp (l1 t)) y :=
    (contDiff_exp_l1.of_le (by simp)).contDiffAt
  have hE0 : ContDiffAt ℝ i (fun t : Fin 3 → ℝ => Real.exp (l0 t)) y :=
    (contDiff_exp_l0.of_le (by simp)).contDiffAt
  have hExp1 : ‖iteratedFDeriv ℝ i (fun t : Fin 3 → ℝ => Real.exp (l1 t)) y‖ ≤
      Real.exp R := by
    calc ‖iteratedFDeriv ℝ i (fun t => Real.exp (l1 t)) y‖
        ≤ Real.exp (l1 y) * ‖l1‖ ^ i :=
          norm_iteratedFDeriv_exp_comp_linear l1 y i
      _ ≤ Real.exp R * 1 := by
          apply mul_le_mul (exp_l1_le_of_mem_ball hy)
            (pow_le_one₀ (norm_nonneg _) norm_l1_le)
            (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
      _ = Real.exp R := mul_one _
  have hExp0 : ‖iteratedFDeriv ℝ i (fun t : Fin 3 → ℝ => Real.exp (l0 t)) y‖ ≤
      Real.exp R := by
    calc ‖iteratedFDeriv ℝ i (fun t => Real.exp (l0 t)) y‖
        ≤ Real.exp (l0 y) * ‖l0‖ ^ i :=
          norm_iteratedFDeriv_exp_comp_linear l0 y i
      _ ≤ Real.exp R * 1 := by
          apply mul_le_mul (exp_l0_le_of_mem_ball hy)
            (pow_le_one₀ (norm_nonneg _) norm_l0_le)
            (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
      _ = Real.exp R := mul_one _
  have hPhiEq : PhiE Lpow k =
      (Lpow / (2 * (k : ℝ))) • ((fun t : Fin 3 → ℝ => Real.exp (l1 t)) -
        (fun t : Fin 3 → ℝ => Real.exp (l0 t))) := by
    funext t
    simp [PhiE, smul_eq_mul, Pi.sub_apply]
  have hSub : ContDiffAt ℝ i ((fun t : Fin 3 → ℝ => Real.exp (l1 t)) -
      (fun t : Fin 3 → ℝ => Real.exp (l0 t))) y := hE1.sub hE0
  rw [hPhiEq, iteratedFDeriv_const_smul_apply hSub,
    iteratedFDeriv_sub_apply hE1 hE0]
  calc ‖(Lpow / (2 * (k : ℝ))) •
        (iteratedFDeriv ℝ i (fun t => Real.exp (l1 t)) y -
          iteratedFDeriv ℝ i (fun t => Real.exp (l0 t)) y)‖
      = ‖Lpow / (2 * (k : ℝ))‖ *
        ‖iteratedFDeriv ℝ i (fun t => Real.exp (l1 t)) y -
          iteratedFDeriv ℝ i (fun t => Real.exp (l0 t)) y‖ := norm_smul _ _
    _ ≤ ‖Lpow / (2 * (k : ℝ))‖ * (Real.exp R + Real.exp R) := by
        gcongr
        calc ‖iteratedFDeriv ℝ i (fun t => Real.exp (l1 t)) y -
              iteratedFDeriv ℝ i (fun t => Real.exp (l0 t)) y‖
            ≤ ‖iteratedFDeriv ℝ i (fun t => Real.exp (l1 t)) y‖ +
              ‖iteratedFDeriv ℝ i (fun t => Real.exp (l0 t)) y‖ := norm_sub_le _ _
          _ ≤ Real.exp R + Real.exp R := add_le_add hExp1 hExp0
    _ = ‖Lpow / (2 * (k : ℝ))‖ * (2 * Real.exp R) := by ring

-- Derivative bound for PhiN on the ball.
-- Gives the form E * Q^i with Q = 2, E depending on coefficients and R.
lemma norm_PhiN_le (cN1 cN2 R : ℝ) (y : Fin 3 → ℝ) (i : ℕ)
    (hR : 0 < R) (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) :
    ‖iteratedFDeriv ℝ i (PhiN cN1 cN2) y‖ ≤
      ((‖cN1‖ * 2 + ‖cN2‖) * Real.exp (2 * R)) * 2 ^ i := by
  have hE20 : ContDiffAt ℝ i (fun t : Fin 3 → ℝ => Real.exp (l20 t)) y :=
    (contDiff_exp_l20.of_le (by simp)).contDiffAt
  have hE21 : ContDiffAt ℝ i (fun t : Fin 3 → ℝ => Real.exp (l21 t)) y :=
    (contDiff_exp_l21.of_le (by simp)).contDiffAt
  have hEm0 : ContDiffAt ℝ i (fun t : Fin 3 → ℝ => Real.exp (lm0 t)) y :=
    (contDiff_exp_lm0.of_le (by simp)).contDiffAt
  have hRnonneg : 0 ≤ R := hR.le
  have hExpR_le_2R : Real.exp R ≤ Real.exp (2 * R) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hExp20 : ‖iteratedFDeriv ℝ i (fun t : Fin 3 → ℝ => Real.exp (l20 t)) y‖ ≤
      Real.exp (2 * R) * 2 ^ i := by
    calc ‖iteratedFDeriv ℝ i (fun t => Real.exp (l20 t)) y‖
        ≤ Real.exp (l20 y) * ‖l20‖ ^ i :=
          norm_iteratedFDeriv_exp_comp_linear l20 y i
      _ ≤ Real.exp (2 * R) * 2 ^ i := by
          apply mul_le_mul (exp_l20_le_of_mem_ball hRnonneg hy)
            (pow_le_pow_left₀ (norm_nonneg _) norm_l20_le _)
            (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  have hExp21 : ‖iteratedFDeriv ℝ i (fun t : Fin 3 → ℝ => Real.exp (l21 t)) y‖ ≤
      Real.exp (2 * R) * 2 ^ i := by
    calc ‖iteratedFDeriv ℝ i (fun t => Real.exp (l21 t)) y‖
        ≤ Real.exp (l21 y) * ‖l21‖ ^ i :=
          norm_iteratedFDeriv_exp_comp_linear l21 y i
      _ ≤ Real.exp (2 * R) * 2 ^ i := by
          apply mul_le_mul (exp_l21_le_of_mem_ball hy)
            (pow_le_pow_left₀ (norm_nonneg _) norm_l21_le _)
            (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  have hExpm0 : ‖iteratedFDeriv ℝ i (fun t : Fin 3 → ℝ => Real.exp (lm0 t)) y‖ ≤
      Real.exp (2 * R) * 2 ^ i := by
    calc ‖iteratedFDeriv ℝ i (fun t => Real.exp (lm0 t)) y‖
        ≤ Real.exp (lm0 y) * ‖lm0‖ ^ i :=
          norm_iteratedFDeriv_exp_comp_linear lm0 y i
      _ ≤ Real.exp R * 1 := by
          apply mul_le_mul (exp_lm0_le_of_mem_ball hy)
            (pow_le_one₀ (norm_nonneg _) norm_lm0_le)
            (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * R) * 2 ^ i := by
          apply mul_le_mul hExpR_le_2R (one_le_pow₀ (by norm_num))
            zero_le_one (Real.exp_pos _).le
  have hPhiEq : PhiN cN1 cN2 =
      cN1 • ((fun t : Fin 3 → ℝ => Real.exp (l20 t)) -
        (fun t : Fin 3 → ℝ => Real.exp (l21 t))) +
      cN2 • (fun t : Fin 3 → ℝ => Real.exp (lm0 t)) := by
    funext t
    simp [PhiN, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
  have hSub : ContDiffAt ℝ i ((fun t : Fin 3 → ℝ => Real.exp (l20 t)) -
      (fun t : Fin 3 → ℝ => Real.exp (l21 t))) y := hE20.sub hE21
  rw [hPhiEq]
  have hAdd : iteratedFDeriv ℝ i (cN1 •
      ((fun t : Fin 3 → ℝ => Real.exp (l20 t)) -
        (fun t : Fin 3 → ℝ => Real.exp (l21 t))) +
      cN2 • (fun t : Fin 3 → ℝ => Real.exp (lm0 t))) y =
      cN1 • (iteratedFDeriv ℝ i (fun t => Real.exp (l20 t)) y -
        iteratedFDeriv ℝ i (fun t => Real.exp (l21 t)) y) +
      cN2 • iteratedFDeriv ℝ i (fun t => Real.exp (lm0 t)) y := by
    have h1 : ContDiffAt ℝ i (cN1 •
        ((fun t : Fin 3 → ℝ => Real.exp (l20 t)) -
          (fun t : Fin 3 → ℝ => Real.exp (l21 t)))) y :=
      hSub.const_smul cN1
    have h2 : ContDiffAt ℝ i (cN2 •
        (fun t : Fin 3 → ℝ => Real.exp (lm0 t))) y :=
      hEm0.const_smul cN2
    rw [iteratedFDeriv_add_apply h1 h2,
      iteratedFDeriv_const_smul_apply hSub,
      iteratedFDeriv_sub_apply hE20 hE21,
      iteratedFDeriv_const_smul_apply hEm0]
  rw [hAdd]
  calc ‖cN1 • (iteratedFDeriv ℝ i (fun t => Real.exp (l20 t)) y -
        iteratedFDeriv ℝ i (fun t => Real.exp (l21 t)) y) +
      cN2 • iteratedFDeriv ℝ i (fun t => Real.exp (lm0 t)) y‖
      ≤ ‖cN1 • (iteratedFDeriv ℝ i (fun t => Real.exp (l20 t)) y -
          iteratedFDeriv ℝ i (fun t => Real.exp (l21 t)) y)‖ +
        ‖cN2 • iteratedFDeriv ℝ i (fun t => Real.exp (lm0 t)) y‖ :=
        norm_add_le _ _
    _ ≤ (‖cN1‖ * (Real.exp (2 * R) * 2 ^ i + Real.exp (2 * R) * 2 ^ i)) +
        (‖cN2‖ * (Real.exp (2 * R) * 2 ^ i)) := by
        apply add_le_add
        · rw [norm_smul]
          gcongr
          calc ‖iteratedFDeriv ℝ i (fun t => Real.exp (l20 t)) y -
                iteratedFDeriv ℝ i (fun t => Real.exp (l21 t)) y‖
              ≤ ‖iteratedFDeriv ℝ i (fun t => Real.exp (l20 t)) y‖ +
                ‖iteratedFDeriv ℝ i (fun t => Real.exp (l21 t)) y‖ :=
                norm_sub_le _ _
            _ ≤ Real.exp (2 * R) * 2 ^ i + Real.exp (2 * R) * 2 ^ i :=
                add_le_add hExp20 hExp21
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left hExpm0 (norm_nonneg _)
    _ = ((‖cN1‖ * 2 + ‖cN2‖) * Real.exp (2 * R)) * 2 ^ i := by ring

-- The original pulled-back arguments equal the clean ones when
-- E = U * L^{-K0} and cN1 = Z/(k*U*V), cN2 = 1/(U*V).
-- Proved by unfolding `pulledCutoff` (its `let`s are definitionally transparent)
-- and field simplifications with exp/U/V/k nonzero.
lemma PhiE_eq (U E Lpow : ℝ) (k : ℤ) (t : Fin 3 → ℝ)
    (_hU : U ≠ 0) (_hk : (k : ℝ) ≠ 0) (_hE : E ≠ 0)
    (hUE : U / (2 * (k : ℝ) * E) = Lpow / (2 * (k : ℝ))) :
    (U * Real.exp (t 1) - U * Real.exp (t 0)) / (2 * (k : ℝ) * E) =
      PhiE Lpow k t := by
  dsimp [PhiE]
  rw [← hUE]
  ring

lemma PhiN_eq (U V Z : ℝ) (k : ℤ) (t : Fin 3 → ℝ)
    (hU : U ≠ 0) (hV : V ≠ 0) (hk : (k : ℝ) ≠ 0) :
    ((U * Real.exp (t 1) - U * Real.exp (t 0)) * (Z * Real.exp (t 2)) /
      ((k : ℝ) * (U * Real.exp (t 0)) * (U * Real.exp (t 1)) * V) +
      1 / ((U * Real.exp (t 0)) * V)) =
      PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V)) t := by
  have he0 : Real.exp (t 0) ≠ 0 := Real.exp_ne_zero _
  have he1 : Real.exp (t 1) ≠ 0 := Real.exp_ne_zero _
  have he2 : Real.exp (t 2) ≠ 0 := Real.exp_ne_zero _
  dsimp [PhiN]
  rw [l20_apply, l21_apply, lm0_apply]
  have hexp20 : Real.exp (t 2 - t 0) = Real.exp (t 2) / Real.exp (t 0) := by
    rw [Real.exp_sub]
  have hexp21 : Real.exp (t 2 - t 1) = Real.exp (t 2) / Real.exp (t 1) := by
    rw [Real.exp_sub]
  have hexpm0 : Real.exp (-(t 0)) = 1 / Real.exp (t 0) := by
    rw [Real.exp_neg, one_div]
  rw [hexp20, hexp21, hexpm0]
  field_simp
  try ring

lemma PhiE_coeff_eq (U x K0 : ℝ) (k : ℤ) (hU : U ≠ 0) (hk : (k : ℝ) ≠ 0)
    (hLpos : 0 < L x) :
    U / (2 * (k : ℝ) * (U * L x ^ (-K0))) = L x ^ K0 / (2 * (k : ℝ)) := by
  have hLne : L x ≠ 0 := ne_of_gt hLpos
  have hpow_ne : L x ^ (-K0) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
  have hpowK_ne : L x ^ K0 ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
  have hKK : L x ^ K0 * L x ^ (-K0) = 1 := by
    rw [← Real.rpow_add hLpos]
    simp
  have h2k : (2 : ℝ) * (k : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hk
  have h1 : U / (2 * (k : ℝ) * (U * L x ^ (-K0))) =
      1 / (2 * (k : ℝ) * L x ^ (-K0)) := by
    field_simp
  rw [h1]
  have h2 : (1 : ℝ) / (2 * (k : ℝ) * L x ^ (-K0)) =
      L x ^ K0 / (2 * (k : ℝ)) := by
    field_simp
    nlinarith [hKK, sq_nonneg (L x ^ K0), sq_nonneg (L x ^ (-K0)),
      mul_pos (Real.rpow_pos_of_pos hLpos K0) (Real.rpow_pos_of_pos hLpos (-K0))]
  exact h2

lemma pulledCutoff_eq_clean (U V Z x K0 : ℝ) (k : ℤ) (etae etan : ℝ → ℝ)
    (localizer : (Fin 3 → ℝ) → ℝ) (t : Fin 3 → ℝ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hk : k ≠ 0)
    (hLpos : 0 < L x) :
    pulledCutoff U V Z (U * L x ^ (-K0)) k etae etan localizer t =
      ((localizer t *
        etae (PhiE (L x ^ K0) k t) *
        etan (PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V)) t) : ℝ) : ℂ) := by
  have hU0 : U ≠ 0 := by linarith
  have hV0 : V ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hE0 : U * L x ^ (-K0) ≠ 0 :=
    mul_ne_zero hU0 (Real.rpow_pos_of_pos hLpos _).ne'
  have hCoeff := PhiE_coeff_eq U x K0 k hU0 hk0 hLpos
  have hEarg : (U * Real.exp (t 1) - U * Real.exp (t 0)) /
      (2 * (k : ℝ) * (U * L x ^ (-K0))) = PhiE (L x ^ K0) k t :=
    PhiE_eq U _ _ k t hU0 hk0 hE0 hCoeff
  have hNarg : ((U * Real.exp (t 1) - U * Real.exp (t 0)) *
      (Z * Real.exp (t 2)) /
      ((k : ℝ) * (U * Real.exp (t 0)) * (U * Real.exp (t 1)) * V) +
      1 / ((U * Real.exp (t 0)) * V)) =
      PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V)) t :=
    PhiN_eq U V Z k t hU0 hV0 hk0
  -- Unfold `pulledCutoff`; its `let`s are definitionally the inline form.
  have hUnfold : pulledCutoff U V Z (U * L x ^ (-K0)) k etae etan localizer t =
      Complex.ofReal (localizer t *
        etae ((U * Real.exp (t 1) - U * Real.exp (t 0)) /
          (2 * (k : ℝ) * (U * L x ^ (-K0)))) *
        etan (((U * Real.exp (t 1) - U * Real.exp (t 0)) *
          (Z * Real.exp (t 2)) /
          ((k : ℝ) * (U * Real.exp (t 0)) * (U * Real.exp (t 1)) * V) +
          1 / ((U * Real.exp (t 0)) * V)))) := rfl
  have hClean : (Complex.ofReal (localizer t *
        etae (PhiE (L x ^ K0) k t) *
        etan (PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V)) t)) : ℂ) =
      ((localizer t *
        etae (PhiE (L x ^ K0) k t) *
        etan (PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V)) t) : ℝ) : ℂ) := rfl
  rw [hUnfold, hEarg, hNarg, ← hClean]

-- Integer shift is at least one in absolute value.
lemma one_le_abs_intCast (k : ℤ) (hk : k ≠ 0) : 1 ≤ |(k : ℝ)| := by
  by_contra hcon
  have h : |(k : ℝ)| < 1 := not_le.mp hcon
  have habs_ne : |k| ≠ 0 := fun heq => hk (abs_eq_zero.mp heq)
  have hpos : 0 < |k| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm habs_ne)
  have h1le : 1 ≤ |k| := Int.add_one_le_of_lt hpos
  have h1 : ((|k| : ℤ) : ℝ) < 1 := by
    have hcast : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := Int.cast_abs
    rw [hcast]
    exact h
  have h1' : |k| < 1 := by
    have hcast1 : ((1 : ℤ) : ℝ) = (1 : ℝ) := Int.cast_one
    have hlt : ((|k| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [hcast1]
      exact h1
    exact_mod_cast hlt
  have hcontra : (1 : ℤ) < 1 := lt_of_le_of_lt h1le h1'
  exact lt_irrefl _ hcontra

-- Coefficient of PhiE is bounded by L^{K0}.
lemma norm_PhiE_coeff_le (x K0 : ℝ) (k : ℤ) (hk : k ≠ 0)
    (hL1 : 1 ≤ L x) :
    ‖L x ^ K0 / (2 * (k : ℝ))‖ ≤ L x ^ K0 := by
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  have hpow_pos : 0 < L x ^ K0 := Real.rpow_pos_of_pos hLpos _
  have hk1 : 1 ≤ |(k : ℝ)| := one_le_abs_intCast k hk
  have h1le : (1 : ℝ) ≤ |(2 : ℝ) * (k : ℝ)| := by
    calc (1 : ℝ) ≤ 2 * 1 := by norm_num
      _ ≤ 2 * |(k : ℝ)| := by gcongr
      _ = |(2 : ℝ) * (k : ℝ)| := by rw [abs_mul]; norm_num
  calc ‖L x ^ K0 / (2 * (k : ℝ))‖
      = (L x ^ K0) / |(2 : ℝ) * (k : ℝ)| := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hpow_pos]
    _ ≤ (L x ^ K0) / 1 :=
        div_le_div_of_nonneg_left hpow_pos.le zero_lt_one h1le
    _ = L x ^ K0 := div_one _

-- Coefficients of PhiN are bounded by 8 * L^{CZ}.
lemma norm_cN1_le (x U V Z CZ : ℝ) (k : ℤ) (hk : k ≠ 0)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hUVlow : x / 8 ≤ U * V)
    (hZ : Z ≤ x * L x ^ CZ) (hZpos : 0 < Z) (hxpos : 0 < x)
    (hL1 : 1 ≤ L x) (hCZ : 0 < CZ) :
    ‖Z / ((k : ℝ) * U * V)‖ ≤ 8 * L x ^ CZ := by
  have hUpos : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hVpos : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hUVpos : 0 < U * V := mul_pos hUpos hVpos
  have hk1 : 1 ≤ |(k : ℝ)| := one_le_abs_intCast k hk
  have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hkuv_ne : (k : ℝ) * U * V ≠ 0 :=
    mul_ne_zero (mul_ne_zero hk0 hUpos.ne') hVpos.ne'
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  have hpow_pos : 0 < L x ^ CZ := Real.rpow_pos_of_pos hLpos _
  have hZUV : Z / (U * V) ≤ 8 * L x ^ CZ := by
    have hx8pos : 0 < x / 8 := by linarith
    have hxcpos : 0 < x * L x ^ CZ := mul_pos hxpos hpow_pos
    have h1 : Z / (U * V) ≤ (x * L x ^ CZ) / (x / 8) :=
      div_le_div₀ hxcpos.le hZ hx8pos hUVlow
    have h2 : (x * L x ^ CZ) / (x / 8) = 8 * L x ^ CZ := by
      field_simp
    rw [h2] at h1
    exact h1
  have hleUV : U * V ≤ |(k : ℝ)| * (U * V) := by
    calc U * V = 1 * (U * V) := (one_mul _).symm
      _ ≤ |(k : ℝ)| * (U * V) := by gcongr
  calc ‖Z / ((k : ℝ) * U * V)‖
      = Z / (|(k : ℝ)| * (U * V)) := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hZpos]
        congr 1
        rw [abs_mul, abs_mul, abs_of_pos hUpos, abs_of_pos hVpos]
        ring
    _ ≤ Z / (U * V) :=
        div_le_div_of_nonneg_left hZpos.le hUVpos hleUV
    _ ≤ 8 * L x ^ CZ := hZUV

-- Second PhiN coefficient is also bounded by 8 * L^{CZ} (using L^{CZ} ≥ 1, x ≥ 1).
lemma norm_cN2_le (x U V CZ : ℝ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hUVlow : x / 8 ≤ U * V)
    (hx1 : 1 ≤ x) (hL1 : 1 ≤ L x) (hCZ : 0 ≤ CZ) :
    ‖(1 : ℝ) / (U * V)‖ ≤ 8 * L x ^ CZ := by
  have hUpos : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hVpos : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hUVpos : 0 < U * V := mul_pos hUpos hVpos
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  have hpow_ge1 : 1 ≤ L x ^ CZ := Real.one_le_rpow hL1 hCZ
  have h1 : (1 : ℝ) / (U * V) ≤ 8 / x := by
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hx8pos : 0 < x / 8 := by linarith
    have hle : (1 : ℝ) / (U * V) ≤ 1 / (x / 8) :=
      one_div_le_one_div_of_le hx8pos hUVlow
    -- 1/(x/8) = 8/x
    have heq : (1 : ℝ) / (x / 8) = 8 / x := by field_simp
    rw [heq] at hle
    exact hle
  have h2 : 8 / x ≤ 8 := by
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    rw [div_le_iff₀ hxpos]
    calc (8 : ℝ) = 8 * 1 := (mul_one _).symm
      _ ≤ 8 * x := by gcongr
  calc ‖(1 : ℝ) / (U * V)‖
      = 1 / (U * V) := by
        rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hUVpos)]
    _ ≤ 8 := le_trans h1 h2
    _ ≤ 8 * L x ^ CZ := by
        calc (8 : ℝ) = 8 * 1 := (mul_one _).symm
          _ ≤ 8 * L x ^ CZ := by gcongr

-- Nat pow of rpow equals rpow of product (for L > 0).
lemma rpow_nat_pow (L K : ℝ) (hLpos : 0 < L) (n : ℕ) :
    (L ^ K) ^ n = L ^ (K * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hLpos)]

-- Max of bounds up to n (as a sum, dominating each term).
def Bmax (bounds : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), bounds i

lemma Bmax_nonneg (bounds : ℕ → ℝ) (hb : ∀ j, 0 ≤ bounds j) (n : ℕ) :
    0 ≤ Bmax bounds n := by
  dsimp [Bmax]
  exact Finset.sum_nonneg (fun i _ => hb i)

lemma bounds_le_Bmax (bounds : ℕ → ℝ) (hb : ∀ j, 0 ≤ bounds j)
    {n i : ℕ} (hi : i ≤ n) : bounds i ≤ Bmax bounds n := by
  dsimp [Bmax]
  apply Finset.single_le_sum (fun j _ => hb j)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)

-- Upgrade a derivative bound from exponent P to larger P'.
lemma upgrade_exp_bound {B : ℕ → ℝ} {P P' : ℝ} {Lpow : ℝ}
    (hBnonneg : ∀ i, 0 ≤ B i) (hL1 : 1 ≤ Lpow)
    (hPle : P ≤ P') :
    ∀ i, B i * Lpow ^ (P * ((i : ℝ) + 1)) ≤ B i * Lpow ^ (P' * ((i : ℝ) + 1)) := by
  intro i
  apply mul_le_mul_of_nonneg_left _ (hBnonneg i)
  apply Real.rpow_le_rpow_of_exponent_le hL1
  apply mul_le_mul_of_nonneg_right hPle (by positivity)

-- Product of two functions with same exponent P gives exponent 2*P.
-- Coefficients combine via binomial sums; L-powers factor out using L ≥ 1.
lemma norm_prod_le_of_bounds {f g : (Fin 3 → ℝ) → ℝ}
    {Bf Bg : ℕ → ℝ} {P Lpow : ℝ} {y : Fin 3 → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n : ℕ∞) f) (hg : ContDiff ℝ (n : ℕ∞) g)
    (hBfnonneg : ∀ i, 0 ≤ Bf i) (hBgnonneg : ∀ i, 0 ≤ Bg i)
    (hPnonneg : 0 ≤ P) (hL1 : 1 ≤ Lpow) (hLpos : 0 < Lpow)
    (hfB : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i f y‖ ≤ Bf i * Lpow ^ (P * ((i : ℝ) + 1)))
    (hgB : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g y‖ ≤ Bg i * Lpow ^ (P * ((i : ℝ) + 1))) :
    ‖iteratedFDeriv ℝ n (fun t => f t * g t) y‖ ≤
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * Bf i * Bg (n - i)) *
        Lpow ^ (2 * P * ((n : ℝ) + 1)) := by
  have hbase := norm_iteratedFDeriv_mul_le hf hg y (le_refl _)
  -- Each summand is bounded by coefficient times final L-power.
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ *
        ‖iteratedFDeriv ℝ (n - i) g y‖ ≤
      ((n.choose i : ℝ) * Bf i * Bg (n - i)) *
        Lpow ^ (2 * P * ((n : ℝ) + 1)) := by
    intro i hi
    have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hni_le : n - i ≤ n := Nat.sub_le n i
    have hfi := hfB i hi_le
    have hgi := hgB (n - i) hni_le
    have hchoose_nonneg : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
    have hBf_nonneg : 0 ≤ Bf i := hBfnonneg i
    have hBg_nonneg : 0 ≤ Bg (n - i) := hBgnonneg _
    have hLpow_exp : Lpow ^ (P * ((i : ℝ) + 1)) * Lpow ^ (P * (((n - i : ℕ) : ℝ) + 1)) ≤
        Lpow ^ (2 * P * ((n : ℝ) + 1)) := by
      have hexp_le : P * ((i : ℝ) + 1) + P * (((n - i : ℕ) : ℝ) + 1) ≤
          2 * P * ((n : ℝ) + 1) := by
        -- P*(i+1) + P*(n-i+1) = P*(i + (n-i) + 2) ≤ P*(n+1+2?) ...
        -- Actually P*(i+1)+P*(n-i+1) = P*(i + (n-i) + 2) ≤ P*(n+1+2)? Hmm need ≤2*P*(n+1).
        -- Since i + (n-i) ≤ n+? Actually i + (n-i) = n (as reals, when i≤n).
        -- So sum = P*(n+2) ≤ 2*P*(n+1) because P*n ≥ 0.
        have hsum_eq : P * ((i : ℝ) + 1) + P * (((n - i : ℕ) : ℝ) + 1) =
            P * (((i : ℝ) + ((n - i : ℕ) : ℝ)) + 2) := by ring
        have hn_eq2 : (i : ℝ) + ((n - i : ℕ) : ℝ) = (n : ℝ) := by
          calc (i : ℝ) + ((n - i : ℕ) : ℝ) = ((i + (n - i) : ℕ) : ℝ) :=
                (Nat.cast_add _ _).symm
            _ = (n : ℝ) := by rw [Nat.add_sub_of_le hi_le]
        rw [hsum_eq, hn_eq2]
        -- Need P*(n+2) ≤ 2*P*(n+1): since P*n ≥ 0.
        have hPn_nonneg : 0 ≤ P * (n : ℝ) := mul_nonneg hPnonneg (Nat.cast_nonneg _)
        nlinarith
      calc Lpow ^ (P * ((i : ℝ) + 1)) * Lpow ^ (P * (((n - i : ℕ) : ℝ) + 1))
          = Lpow ^ (P * ((i : ℝ) + 1) + P * (((n - i : ℕ) : ℝ) + 1)) := by
            rw [← Real.rpow_add hLpos]
        _ ≤ Lpow ^ (2 * P * ((n : ℝ) + 1)) :=
            Real.rpow_le_rpow_of_exponent_le hL1 hexp_le
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ *
          ‖iteratedFDeriv ℝ (n - i) g y‖
        ≤ (n.choose i : ℝ) * (Bf i * Lpow ^ (P * ((i : ℝ) + 1))) *
          (Bg (n - i) * Lpow ^ (P * (((n - i : ℕ) : ℝ) + 1))) := by
          gcongr
        _ = ((n.choose i : ℝ) * Bf i * Bg (n - i)) *
          (Lpow ^ (P * ((i : ℝ) + 1)) * Lpow ^ (P * (((n - i : ℕ) : ℝ) + 1))) := by
          ring
        _ ≤ ((n.choose i : ℝ) * Bf i * Bg (n - i)) *
          Lpow ^ (2 * P * ((n : ℝ) + 1)) := by gcongr
  calc ‖iteratedFDeriv ℝ n (fun t => f t * g t) y‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (n - i) g y‖ := hbase
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (((n.choose i : ℝ) * Bf i * Bg (n - i)) *
          Lpow ^ (2 * P * ((n : ℝ) + 1))) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * Bf i * Bg (n - i)) *
        Lpow ^ (2 * P * ((n : ℝ) + 1)) := by
        rw [Finset.sum_mul]

-- Outer composition bound for etae ∘ PhiE on the ball.
-- Uses `norm_iteratedFDeriv_comp_le` with uniform outer C_n and inner D^i.
lemma norm_Ge_le (bounds : ℕ → ℝ) (x C K0 R Lpow : ℝ) (k : ℤ)
    (etae : ℝ → ℝ) (y : Fin 3 → ℝ) (n : ℕ)
    (hC : 0 < C) (hK0 : 0 < K0) (hR : 0 < R)
    (hb : ∀ j, 0 ≤ bounds j)
    (hL1 : 1 ≤ L x) (hk : k ≠ 0)
    (hLpow_eq : Lpow = L x ^ K0)
    (hLpow_pos : 0 < Lpow)
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R)
    (hetae : ContDiff ℝ ∞ etae)
    (hDeriv : ∀ j y, ‖iteratedDeriv j etae y‖ ≤ bounds j * L x ^ (C * (j + 1))) :
    ‖iteratedFDeriv ℝ n (etae ∘ PhiE Lpow k) y‖ ≤
      (n.factorial : ℝ) * (Bmax bounds n * L x ^ (C * (n + 1))) *
        (2 * Real.exp R * L x ^ K0) ^ n := by
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  have hpowK_pos : 0 < L x ^ K0 := Real.rpow_pos_of_pos hLpos _
  have hpowK_ge1 : 1 ≤ L x ^ K0 := Real.one_le_rpow hL1 hK0.le
  have hexp_ge1 : 1 ≤ Real.exp R := Real.one_le_exp hR.le
  have hD_ge1 : 1 ≤ 2 * Real.exp R * L x ^ K0 := by
    calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
      _ ≤ 2 * Real.exp R * L x ^ K0 := by gcongr
  -- Outer uniform bound C_n.
  have hCbound : ∀ i, i ≤ n →
      ‖iteratedFDeriv ℝ i etae (PhiE Lpow k y)‖ ≤
        Bmax bounds n * L x ^ (C * (n + 1)) := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    calc ‖iteratedDeriv i etae (PhiE Lpow k y)‖
        ≤ bounds i * L x ^ (C * (i + 1)) := hDeriv i _
      _ ≤ Bmax bounds n * L x ^ (C * (n + 1)) := by
          apply mul_le_mul (bounds_le_Bmax bounds hb hi)
            (Real.rpow_le_rpow_of_exponent_le hL1 ?_)
            (Real.rpow_nonneg (le_trans zero_le_one hL1) _) (Bmax_nonneg bounds hb n)
          -- C*(i+1) ≤ C*(n+1)
          have hi' : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hi
          have hi1 : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
          have hCexp : C * ((i : ℝ) + 1) ≤ C * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hi1 hC.le
          -- need to match C*(↑i+1) vs C*(↑(i+1))? Elaborator uses ↑i+1 or ↑(i+1)?
          -- `C * (j+1)` in task elaborates to `C * (↑j + 1)`; our goal has same.
          simpa using hCexp
  -- Inner exponential bound D^i.
  have hDbound : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (PhiE Lpow k) y‖ ≤
        (2 * Real.exp R * L x ^ K0) ^ i := by
    intro i hi1 _hi2
    have hPhi : ‖iteratedFDeriv ℝ i (PhiE Lpow k) y‖ ≤
        ‖Lpow / (2 * (k : ℝ))‖ * (2 * Real.exp R) :=
      norm_PhiE_le Lpow k R y i hy
    have hCoeff : ‖Lpow / (2 * (k : ℝ))‖ ≤ L x ^ K0 := by
      rw [hLpow_eq]
      exact norm_PhiE_coeff_le x K0 k hk hL1
    have hUpper : ‖iteratedFDeriv ℝ i (PhiE Lpow k) y‖ ≤
        2 * Real.exp R * L x ^ K0 := by
      calc ‖iteratedFDeriv ℝ i (PhiE Lpow k) y‖
          ≤ ‖Lpow / (2 * (k : ℝ))‖ * (2 * Real.exp R) := hPhi
        _ ≤ L x ^ K0 * (2 * Real.exp R) :=
            mul_le_mul_of_nonneg_right hCoeff (by positivity)
        _ = 2 * Real.exp R * L x ^ K0 := by ring
    calc ‖iteratedFDeriv ℝ i (PhiE Lpow k) y‖
        ≤ 2 * Real.exp R * L x ^ K0 := hUpper
      _ ≤ (2 * Real.exp R * L x ^ K0) ^ i :=
          le_self_pow₀ hD_ge1 (by omega : i ≠ 0)
  exact norm_iteratedFDeriv_comp_le hetae (contDiff_PhiE Lpow k) (by simp) y
    hCbound hDbound

-- Outer composition bound for etan ∘ PhiN on the ball.
lemma norm_Gn_le (bounds : ℕ → ℝ) (x C CZ R : ℝ) (U V Z : ℝ) (k : ℤ)
    (etan : ℝ → ℝ) (y : Fin 3 → ℝ) (n : ℕ)
    (hC : 0 < C) (hCZ : 0 < CZ) (hR : 0 < R)
    (hb : ∀ j, 0 ≤ bounds j)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hUVlow : x / 8 ≤ U * V)
    (hZ : Z ≤ x * L x ^ CZ) (hZpos : 0 < Z)
    (hx1 : 1 ≤ x) (hL1 : 1 ≤ L x)
    (hk : k ≠ 0)
    (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R)
    (hetan : ContDiff ℝ ∞ etan)
    (hDeriv : ∀ j y, ‖iteratedDeriv j etan y‖ ≤ bounds j * L x ^ (C * (j + 1))) :
    ‖iteratedFDeriv ℝ n
      (etan ∘ PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V))) y‖ ≤
      (n.factorial : ℝ) * (Bmax bounds n * L x ^ (C * (n + 1))) *
        (48 * Real.exp (2 * R) * L x ^ CZ) ^ n := by
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  have hpowCZ_pos : 0 < L x ^ CZ := Real.rpow_pos_of_pos hLpos _
  have hpowCZ_ge1 : 1 ≤ L x ^ CZ := Real.one_le_rpow hL1 hCZ.le
  have hexp2R_ge1 : 1 ≤ Real.exp (2 * R) := Real.one_le_exp (by linarith : 0 ≤ 2 * R)
  have hEupper_ge1 : 1 ≤ 24 * L x ^ CZ * Real.exp (2 * R) := by
    calc (1 : ℝ) ≤ 24 * 1 * 1 := by norm_num
      _ ≤ 24 * L x ^ CZ * Real.exp (2 * R) := by gcongr
  have hD_ge1 : 1 ≤ 48 * Real.exp (2 * R) * L x ^ CZ := by
    calc (1 : ℝ) ≤ 48 * 1 * 1 := by norm_num
      _ ≤ 48 * Real.exp (2 * R) * L x ^ CZ := by gcongr
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  -- Outer uniform bound.
  have hCbound : ∀ i, i ≤ n →
      ‖iteratedFDeriv ℝ i etan (PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V)) y)‖ ≤
        Bmax bounds n * L x ^ (C * (n + 1)) := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    calc ‖iteratedDeriv i etan _‖
        ≤ bounds i * L x ^ (C * (i + 1)) := hDeriv i _
      _ ≤ Bmax bounds n * L x ^ (C * (n + 1)) := by
          apply mul_le_mul (bounds_le_Bmax bounds hb hi)
            (Real.rpow_le_rpow_of_exponent_le hL1 ?_)
            (Real.rpow_nonneg (le_trans zero_le_one hL1) _) (Bmax_nonneg bounds hb n)
          have hi' : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hi
          have hi1 : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
          have hCexp : C * ((i : ℝ) + 1) ≤ C * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hi1 hC.le
          simpa using hCexp
  -- Inner bound with upper coefficients.
  have hcN1 : ‖Z / ((k : ℝ) * U * V)‖ ≤ 8 * L x ^ CZ :=
    norm_cN1_le x U V Z CZ k hk hU hV hUVlow hZ hZpos hxpos hL1 hCZ
  have hcN2 : ‖(1 : ℝ) / (U * V)‖ ≤ 8 * L x ^ CZ :=
    norm_cN2_le x U V CZ hU hV hUVlow hx1 hL1 hCZ.le
  have hDbound : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V))) y‖ ≤
        (48 * Real.exp (2 * R) * L x ^ CZ) ^ i := by
    intro i hi1 _hi2
    have hPhi : ‖iteratedFDeriv ℝ i
          (PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V))) y‖ ≤
          ((‖Z / ((k : ℝ) * U * V)‖ * 2 + ‖(1 : ℝ) / (U * V)‖) *
            Real.exp (2 * R)) * 2 ^ i :=
      norm_PhiN_le _ _ R y i hR hy
    have hEupper : ((‖Z / ((k : ℝ) * U * V)‖ * 2 + ‖(1 : ℝ) / (U * V)‖) *
        Real.exp (2 * R)) ≤ 24 * L x ^ CZ * Real.exp (2 * R) := by
      have h1 : ‖Z / ((k : ℝ) * U * V)‖ * 2 + ‖(1 : ℝ) / (U * V)‖ ≤
          8 * L x ^ CZ * 2 + 8 * L x ^ CZ := by gcongr
      calc ((‖Z / ((k : ℝ) * U * V)‖ * 2 + ‖(1 : ℝ) / (U * V)‖) *
          Real.exp (2 * R))
          ≤ (8 * L x ^ CZ * 2 + 8 * L x ^ CZ) * Real.exp (2 * R) := by gcongr
        _ = 24 * L x ^ CZ * Real.exp (2 * R) := by ring
    have hUpper : ‖iteratedFDeriv ℝ i
          (PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V))) y‖ ≤
          24 * L x ^ CZ * Real.exp (2 * R) * 2 ^ i := by
      calc ‖iteratedFDeriv ℝ i _ y‖
          ≤ ((‖Z / ((k : ℝ) * U * V)‖ * 2 + ‖(1 : ℝ) / (U * V)‖) *
            Real.exp (2 * R)) * 2 ^ i := hPhi
        _ ≤ (24 * L x ^ CZ * Real.exp (2 * R)) * 2 ^ i := by gcongr
    calc ‖iteratedFDeriv ℝ i _ y‖
        ≤ (24 * L x ^ CZ * Real.exp (2 * R)) * 2 ^ i := hUpper
      _ ≤ (24 * L x ^ CZ * Real.exp (2 * R)) ^ i * 2 ^ i :=
          mul_le_mul_of_nonneg_right
            (le_self_pow₀ hEupper_ge1 (by omega : i ≠ 0))
            (pow_nonneg (by norm_num) _)
      _ = (48 * Real.exp (2 * R) * L x ^ CZ) ^ i := by
          have hDE : (48 : ℝ) * Real.exp (2 * R) * L x ^ CZ =
              (24 * L x ^ CZ * Real.exp (2 * R)) * 2 := by ring
          rw [hDE]
          exact (mul_pow _ _ _).symm
  exact norm_iteratedFDeriv_comp_le hetan
    (contDiff_PhiN _ _) (by simp) y hCbound hDbound

theorem PulledCutoffSeparationTask_proof : PulledCutoffSeparationTask := by
  intro hClass C K0 CZ R bounds localBounds localizer hC hK0 hCZ hR hb hLoc hSupp hLocDeriv
  have hSep := hClass.separation
  -- Fixed exponents: P0 = C+K0+CZ, C1 = 4*P0 (two doublings for two products).
  set P0 : ℝ := C + K0 + CZ with hP0
  have hP0pos : 0 < P0 := by linarith
  set C1 : ℝ := 4 * P0 with hC1def
  have hC1pos : 0 < C1 := by linarith
  -- Coefficient bounds for the three factors (all with exponent P0).
  -- BGe/BGn from outer compositions, BLoc = localBounds.
  set BGe : ℕ → ℝ := fun n =>
    (n.factorial : ℝ) * Bmax bounds n * (2 * Real.exp R) ^ n with hBGe
  set BGn : ℕ → ℝ := fun n =>
    (n.factorial : ℝ) * Bmax bounds n * (48 * Real.exp (2 * R)) ^ n with hBGn
  -- bounds1 for F = H*Gn with 4*P0 = C1, inline double sum (no BH name to avoid unfolding).
  -- Inner sum for H_i is ∑ k∈range(i+1), C(i,k)*localBounds_k*BGe_{i-k} (same as hHAll explicit).
  set bounds1 : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) *
      (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * localBounds k * BGe (i - k)) *
      BGn (n - i) with hbounds1
  have hBmaxnonneg : ∀ n, 0 ≤ Bmax bounds n := fun n => Bmax_nonneg bounds (fun j => (hb j).1) n
  have hBGenonneg : ∀ i, 0 ≤ BGe i := by
    intro i
    dsimp [BGe]
    apply mul_nonneg
    · apply mul_nonneg
      · exact Nat.cast_nonneg _
      · exact hBmaxnonneg i
    · exact pow_nonneg (by positivity) _
  have hBGnnonneg : ∀ i, 0 ≤ BGn i := by
    intro i
    dsimp [BGn]
    apply mul_nonneg
    · apply mul_nonneg
      · exact Nat.cast_nonneg _
      · exact hBmaxnonneg i
    · exact pow_nonneg (by positivity) _
  have hbounds1nonneg : ∀ i, 0 ≤ bounds1 i := by
    intro i
    dsimp [bounds1]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg
    · apply mul_nonneg
      · exact Nat.cast_nonneg _
      · apply Finset.sum_nonneg
        intro k _
        apply mul_nonneg
        · apply mul_nonneg
          · exact Nat.cast_nonneg _
          · exact (hb k).2
        · exact hBGenonneg _
    · exact hBGnnonneg _
  -- Apply Fourier separation with b = 3, C1, R, bounds1.
  -- hSep gives C1 < Cf; task needs 0 < Cf (from 0 < C1 < Cf).
  obtain ⟨Cf, K, hCf_lt, hKpos, hFourier⟩ :=
    hSep 3 C1 R hC1pos hR bounds1 hbounds1nonneg
  have hCfpos : 0 < Cf := lt_trans hC1pos hCf_lt
  refine ⟨Cf, K, hCfpos, hKpos, ?_⟩
  intro A hA
  obtain ⟨KA, hKApos, hEv⟩ := hFourier A hA
  refine ⟨KA, hKApos, ?_⟩
  -- Eventual largeness: 1 ≤ x and 1 ≤ L x (hence 0 < x, 0 < L x).
  have hEv_x1 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have hEv_L1 : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := by
    have hlog : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
    simpa [L] using hlog
  filter_upwards [hEv, hEv_x1, hEv_L1] with x hxF hx1 hL1
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  intro U V Z k etae etan hU hV hUVlow hUVhigh hZpos hZle hk hetae hetan hDeriv
  -- Define F as the pulled-back cutoff (original form) for this x.
  set F : (Fin 3 → ℝ) → ℂ :=
    fun t => pulledCutoff U V Z (U * L x ^ (-K0)) k etae etan localizer t with hFdef
  -- Clean real and complex versions.
  set cE : ℝ := L x ^ K0 / (2 * (k : ℝ)) with hcE
  set cN1 : ℝ := Z / ((k : ℝ) * U * V) with hcN1
  set cN2 : ℝ := 1 / (U * V) with hcN2
  set Ge : (Fin 3 → ℝ) → ℝ := etae ∘ PhiE (L x ^ K0) k with hGe
  set Gn : (Fin 3 → ℝ) → ℝ := etan ∘ PhiN cN1 cN2 with hGn
  set FR : (Fin 3 → ℝ) → ℝ := fun t => localizer t * Ge t * Gn t with hFR
  set Fclean : (Fin 3 → ℝ) → ℂ := fun t => ((FR t : ℝ) : ℂ) with hFclean
  have hFeq : F = Fclean := by
    funext t
    dsimp [F, Fclean, FR, Ge, Gn]
    exact pulledCutoff_eq_clean U V Z x K0 k etae etan localizer t hU hV hk hLpos
  have hGeCont : ContDiff ℝ ∞ Ge := hetae.comp (contDiff_PhiE _ _)
  have hGnCont : ContDiff ℝ ∞ Gn := hetan.comp (contDiff_PhiN _ _)
  have hFRCont : ContDiff ℝ ∞ FR := (hLoc.mul hGeCont).mul hGnCont
  have hCleanCont : ContDiff ℝ ∞ Fclean := by
    have hEq : Fclean = Complex.ofRealCLM ∘ FR := by
      funext t
      simp [hFclean, hFR]
    rw [hEq]
    exact Complex.ofRealCLM.contDiff.comp hFRCont
  have hCleanSupp : Function.support Fclean ⊆ Metric.closedBall 0 R := by
    intro t ht
    have hLocMem : t ∈ Function.support localizer := by
      simp only [Function.mem_support] at ht ⊢
      intro hEq
      apply ht
      simp [hFclean, hFR, hGe, hGn, hEq]
    exact hSupp hLocMem
  have hP0pos : 0 < P0 := by simp [hP0]; linarith
  have hC1pos2 : 0 < C1 := hC1pos
  have hLpos2 : 0 < L x := hLpos
  have hL1_2 : 1 ≤ L x := hL1
  have hTsupportSub : tsupport Fclean ⊆ Metric.closedBall 0 R :=
    closure_minimal hCleanSupp Metric.isClosed_closedBall
  have hP0eq : P0 = C + K0 + CZ := hP0
  have hC1eq : C1 = 4 * P0 := hC1def
  have hP0nonneg : 0 ≤ P0 := hP0pos.le
  have hCleanBound : ∀ j y, ‖iteratedFDeriv ℝ j Fclean y‖ ≤ bounds1 j * L x ^ (C1 * (j + 1)) := by
    intro j y
    by_cases hyBall : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) R
    · -- Inside the ball: combine Loc, Ge, Gn via two products.
      -- Per-factor bounds with P0.
      have hLocP0 : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i localizer y‖ ≤
          localBounds i * L x ^ (P0 * ((i : ℝ) + 1)) := by
        intro i _
        calc ‖iteratedFDeriv ℝ i localizer y‖ ≤ localBounds i := hLocDeriv i y
          _ = localBounds i * 1 := (mul_one _).symm
          _ ≤ localBounds i * L x ^ (P0 * ((i : ℝ) + 1)) := by
            gcongr
            · exact (hb i).2
            · exact Real.one_le_rpow hL1 (by positivity)
      -- Ge with P0 (from norm_Ge_le + exponent upgrade C*(i+1)+K0*i ≤ P0*(i+1)).
      have hGeP0 : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i Ge y‖ ≤
          BGe i * L x ^ (P0 * ((i : ℝ) + 1)) := by
        intro i hi
        have hGeEq : Ge = etae ∘ PhiE (L x ^ K0) k := hGe
        have hLpowEq : L x ^ K0 = L x ^ K0 := rfl
        have hBase := norm_Ge_le bounds x C K0 R (L x ^ K0) k etae y i
          hC hK0 hR (fun j => (hb j).1) hL1 hk rfl
          (Real.rpow_pos_of_pos hLpos _) hyBall hetae (fun j y => (hDeriv j y).1)
        -- hBase : ‖D^i (etae ∘ PhiE ...)‖ ≤ i! * (Bmax*L^{C*(i+1)}) * (2*exp(R)*L^{K0})^i
        -- Need to rewrite Ge to ... and BGe unfolding + exponent upgrade to P0.
        rw [hGeEq]
        simp only [hBGe]
        -- hBase gives i!*(Bmax*L^{C*(i+1)})*D_e^i with D_e = 2*exp(R)*L^{K0}.
        -- Rewrite D_e^i and combine L-powers, then upgrade exponent to P0.
        have hBGe_nonneg : 0 ≤ (i.factorial : ℝ) * Bmax bounds i * (2 * Real.exp R) ^ i := by
          have h0 := hBGenonneg i
          simpa [hBGe] using h0
        -- Upgrade L-exponent from C*(i+1)+K0*i to P0*(i+1).
        have hexp_le : C * ((i : ℝ) + 1) + K0 * (i : ℝ) ≤ P0 * ((i : ℝ) + 1) := by
          simp only [hP0]
          have hi_nonneg : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
          nlinarith [hC, hK0, hCZ, hi_nonneg]
        have hLpow_eq : L x ^ (C * ((i : ℝ) + 1)) * L x ^ (K0 * (i : ℝ)) =
            L x ^ (C * ((i : ℝ) + 1) + K0 * (i : ℝ)) := by
          rw [← Real.rpow_add hLpos]
        have hLpow_le : L x ^ (C * ((i : ℝ) + 1) + K0 * (i : ℝ)) ≤
            L x ^ (P0 * ((i : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hL1 hexp_le
        -- Rewrite hBase D_e^i and combine.
        have hDe_eq : (2 * Real.exp R * L x ^ K0) ^ i =
            (2 * Real.exp R) ^ i * L x ^ (K0 * (i : ℝ)) := by
          have h1 : (2 * Real.exp R * L x ^ K0) =
              (2 * Real.exp R) * L x ^ K0 := by ring
          rw [h1, mul_pow, rpow_nat_pow _ _ hLpos i]
        calc ‖iteratedFDeriv ℝ i (etae ∘ PhiE (L x ^ K0) k) y‖
            ≤ (i.factorial : ℝ) * (Bmax bounds i * L x ^ (C * ((i : ℝ) + 1))) *
              (2 * Real.exp R * L x ^ K0) ^ i := hBase
          _ = ((i.factorial : ℝ) * Bmax bounds i * (2 * Real.exp R) ^ i) *
              (L x ^ (C * ((i : ℝ) + 1)) * L x ^ (K0 * (i : ℝ))) := by
              rw [hDe_eq]
              ring
          _ = ((i.factorial : ℝ) * Bmax bounds i * (2 * Real.exp R) ^ i) *
              L x ^ (C * ((i : ℝ) + 1) + K0 * (i : ℝ)) := by
              rw [hLpow_eq]
          _ ≤ ((i.factorial : ℝ) * Bmax bounds i * (2 * Real.exp R) ^ i) *
              L x ^ (P0 * ((i : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hLpow_le hBGe_nonneg
      -- Gn with P0 (from norm_Gn_le + exponent upgrade).
      have hGnP0 : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i Gn y‖ ≤
          BGn i * L x ^ (P0 * ((i : ℝ) + 1)) := by
        intro i hi
        have hGnEq : Gn = etan ∘ PhiN (Z / ((k : ℝ) * U * V)) (1 / (U * V)) := by
          simp [hGn, hcN1, hcN2]
        have hBase := norm_Gn_le bounds x C CZ R U V Z k etan y i
          hC hCZ hR (fun j => (hb j).1) hU hV hUVlow hZle hZpos hx1 hL1 hk hyBall hetan
          (fun j y => (hDeriv j y).2)
        rw [hGnEq]
        simp only [hBGn]
        -- hBase : ‖...‖ ≤ i!*(Bmax*L^{C...})*(48*exp*L^{CZ})^i, upgrade to P0.
        have hBGn_nonneg : 0 ≤ (i.factorial : ℝ) * Bmax bounds i * (48 * Real.exp (2 * R)) ^ i := by
          have h0 := hBGnnonneg i
          simpa [hBGn] using h0
        have hexp_le : C * ((i : ℝ) + 1) + CZ * (i : ℝ) ≤ P0 * ((i : ℝ) + 1) := by
          simp only [hP0]
          have hi_nonneg : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
          nlinarith [hC, hK0, hCZ, hi_nonneg]
        have hLpow_eq : L x ^ (C * ((i : ℝ) + 1)) * L x ^ (CZ * (i : ℝ)) =
            L x ^ (C * ((i : ℝ) + 1) + CZ * (i : ℝ)) := by
          rw [← Real.rpow_add hLpos]
        have hLpow_le : L x ^ (C * ((i : ℝ) + 1) + CZ * (i : ℝ)) ≤
            L x ^ (P0 * ((i : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hL1 hexp_le
        have hDe_eq : (48 * Real.exp (2 * R) * L x ^ CZ) ^ i =
            (48 * Real.exp (2 * R)) ^ i * L x ^ (CZ * (i : ℝ)) := by
          have h1 : (48 * Real.exp (2 * R) * L x ^ CZ) =
              (48 * Real.exp (2 * R)) * L x ^ CZ := by ring
          rw [h1, mul_pow, rpow_nat_pow _ _ hLpos i]
        calc ‖iteratedFDeriv ℝ i (etan ∘ PhiN (Z / (↑k * U * V)) (1 / (U * V))) y‖
            ≤ (i.factorial : ℝ) * (Bmax bounds i * L x ^ (C * ((i : ℝ) + 1))) *
              (48 * Real.exp (2 * R) * L x ^ CZ) ^ i := hBase
          _ = ((i.factorial : ℝ) * Bmax bounds i * (48 * Real.exp (2 * R)) ^ i) *
              (L x ^ (C * ((i : ℝ) + 1)) * L x ^ (CZ * (i : ℝ))) := by
              rw [hDe_eq]
              ring
          _ = ((i.factorial : ℝ) * Bmax bounds i * (48 * Real.exp (2 * R)) ^ i) *
              L x ^ (C * ((i : ℝ) + 1) + CZ * (i : ℝ)) := by
              rw [hLpow_eq]
          _ ≤ ((i.factorial : ℝ) * Bmax bounds i * (48 * Real.exp (2 * R)) ^ i) *
              L x ^ (P0 * ((i : ℝ) + 1)) := by
              have hCoeffNonneg : 0 ≤ (i.factorial : ℝ) * Bmax bounds i *
                  (48 * Real.exp (2 * R)) ^ i := by
                have h0 := hBGnnonneg i
                simpa [hBGn] using h0
              exact mul_le_mul_of_nonneg_left hLpow_le hCoeffNonneg
      -- Combine Loc*Ge = H with 2*P0, then H*Gn = FR with 4*P0 = C1, then to complex.
      have hHCont : ContDiff ℝ (j : ℕ∞) (fun t : Fin 3 → ℝ => localizer t * Ge t) :=
        (hLoc.of_le (by simp)).mul (hGeCont.of_le (by simp))
      have hFRCont : ContDiff ℝ (j : ℕ∞) FR := by
        have hHeq : FR = (fun t : Fin 3 → ℝ => localizer t * Ge t) * Gn := by
          funext t
          simp [hFR, Pi.mul_apply]
        rw [hHeq]
        exact hHCont.mul (hGnCont.of_le (by simp))
      -- First product H = Loc*Ge with P0 -> 2*P0 (explicit sum, no BH name to avoid unfolding).
      have hHAll : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i
          (fun t : Fin 3 → ℝ => localizer t * Ge t) y‖ ≤
          (∑ k ∈ Finset.range (i + 1),
            (i.choose k : ℝ) * localBounds k * BGe (i - k)) *
            L x ^ ((2 * P0) * ((i : ℝ) + 1)) := by
        intro i hi
        have hLocCont_i : ContDiff ℝ (i : ℕ∞) localizer := hLoc.of_le (by simp)
        have hGeCont_i : ContDiff ℝ (i : ℕ∞) Ge :=
          (hGeCont.of_le (by simp) : ContDiff ℝ (i : ℕ∞) Ge)
        have hLocP0_i : ∀ k, k ≤ i → ‖iteratedFDeriv ℝ k localizer y‖ ≤
            localBounds k * L x ^ (P0 * ((k : ℝ) + 1)) := fun k hk => hLocP0 k (le_trans hk hi)
        have hGeP0_i : ∀ k, k ≤ i → ‖iteratedFDeriv ℝ k Ge y‖ ≤
            BGe k * L x ^ (P0 * ((k : ℝ) + 1)) := fun k hk => hGeP0 k (le_trans hk hi)
        exact norm_prod_le_of_bounds (f := localizer) (g := Ge)
          (Bf := localBounds) (Bg := BGe) (P := P0) (Lpow := L x) (y := y) (n := i)
          hLocCont_i hGeCont_i (fun k => (hb k).2) hBGenonneg hP0pos.le hL1 hLpos
          hLocP0_i hGeP0_i
      -- Upgrade Gn from P0 to 2*P0 (same coefficient BGn).
      have hP0le2P0 : P0 ≤ 2 * P0 := by linarith [hP0pos]
      have hGn2P0 : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i Gn y‖ ≤
          BGn i * L x ^ ((2 * P0) * ((i : ℝ) + 1)) := by
        intro i hi
        calc ‖iteratedFDeriv ℝ i Gn y‖ ≤ BGn i * L x ^ (P0 * ((i : ℝ) + 1)) :=
              hGnP0 i hi
          _ ≤ BGn i * L x ^ ((2 * P0) * ((i : ℝ) + 1)) :=
              upgrade_exp_bound hBGnnonneg hL1 hP0le2P0 i
      -- Second product FR = H*Gn with P=2*P0 -> 4*P0 = C1, explicit (no BH name).
      have h2P0nonneg : 0 ≤ 2 * P0 := by linarith [hP0pos]
      have hHCont_j : ContDiff ℝ (j : ℕ∞) (fun t : Fin 3 → ℝ => localizer t * Ge t) :=
        hHCont
      have hGnCont_j : ContDiff ℝ (j : ℕ∞) Gn := hGnCont.of_le (by simp)
      -- Bf for H is explicit inner sum (same as hHAll explicit, no BH name).
      -- Use hHAll explicit directly as hfB with Bf explicit.
      -- Bf for H is explicit inner sum (same as hHAll explicit, no BH name).
      -- Directly prove FR bound (for FR real) as hFRBound2 (no outer duplicate wrapper to avoid unsolved).
      have hBfNonneg : ∀ i, 0 ≤
            (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * localBounds k * BGe (i - k)) := by
          intro i
          apply Finset.sum_nonneg
          intro k _
          apply mul_nonneg
          · apply mul_nonneg
            · exact Nat.cast_nonneg _
            · exact (hb k).2
          · exact hBGenonneg _
      have hHfB : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i
          (fun t : Fin 3 → ℝ => localizer t * Ge t) y‖ ≤
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * localBounds k * BGe (i - k)) *
            L x ^ ((2 * P0) * ((i : ℝ) + 1)) :=
        hHAll
      have hGfB : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i Gn y‖ ≤
          BGn i * L x ^ ((2 * P0) * ((i : ℝ) + 1)) := fun i hi => hGn2P0 i hi
      have hHCont2 : ContDiff ℝ (j : ℕ∞) (fun t : Fin 3 → ℝ => localizer t * Ge t) :=
        hHCont
      have hFREq2 : FR =
          (fun t : Fin 3 → ℝ => localizer t * Ge t) * Gn := by
        funext t
        simp [hFR, Pi.mul_apply]
      have hProd2 := norm_prod_le_of_bounds
        (f := fun t : Fin 3 → ℝ => localizer t * Ge t) (g := Gn)
        (Bf := fun i => ∑ k ∈ Finset.range (i + 1),
          (i.choose k : ℝ) * localBounds k * BGe (i - k))
        (Bg := BGn) (P := 2 * P0) (Lpow := L x) (y := y) (n := j)
        hHCont_j hGnCont_j hBfNonneg hBGnnonneg h2P0nonneg hL1 hLpos hHfB hGfB
      -- hProd2 gives double sum with 4*P0 = C1; matches bounds1 inline (no BH) via single unfoldings.
      have hC1eq3 : (2 : ℝ) * (2 * P0) = C1 := by simp [hC1def]; ring
      have hFRBound2 : ‖iteratedFDeriv ℝ j FR y‖ ≤
          bounds1 j * L x ^ (C1 * ((j : ℝ) + 1)) := by
        simpa [hbounds1, hC1eq3] using hProd2
      -- Transfer FR (real) bound to Fclean (complex) via ofRealCLM (norm 1).
      -- This proves the pos-branch goal ‖D^j Fclean‖ ≤ ... (for y in ball).
      have hFcleanEq2 : Fclean = Complex.ofRealCLM ∘ FR := by
        funext t
        simp [hFclean, hFR, Complex.ofRealCLM_apply]
      have hNormL2 : ‖Complex.ofRealCLM‖ = 1 := Complex.ofRealCLM_norm
      have hContAt2 : ContDiffAt ℝ (j : ℕ∞) FR y :=
        (hFRCont.of_le (by simp)).contDiffAt
      calc ‖iteratedFDeriv ℝ j Fclean y‖
          = ‖iteratedFDeriv ℝ j (Complex.ofRealCLM ∘ FR) y‖ := by rw [← hFcleanEq2]
        _ ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ j FR y‖ :=
            Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hContAt2 (by simp)
        _ = ‖iteratedFDeriv ℝ j FR y‖ := by rw [hNormL2, one_mul]
        _ ≤ bounds1 j * L x ^ (C1 * ((j : ℝ) + 1)) := hFRBound2
    · -- Outside the ball, the derivative is zero via support.
      have hyTs : y ∉ tsupport Fclean := fun hmem => hyBall (hTsupportSub hmem)
      have hySuppIter : y ∉ Function.support (iteratedFDeriv ℝ j Fclean) :=
        fun hmem => hyTs ((support_iteratedFDeriv_subset j) hmem)
      have hDerivZero : iteratedFDeriv ℝ j Fclean y = 0 := by
        by_contra hNe
        exact hySuppIter (Function.mem_support.mpr hNe)
      rw [hDerivZero]
      simp only [norm_zero]
      apply mul_nonneg _ (Real.rpow_nonneg (le_trans zero_le_one hL1) _)
      exact hbounds1nonneg j
  obtain ⟨a, haInt, haMass, haRepClean, haTail⟩ := hxF Fclean hCleanCont hCleanSupp hCleanBound
  -- Transfer representation from Fclean to pulledCutoff via hFeq and F definition.
  have haRep : ∀ t, pulledCutoff U V Z (U * L x ^ (-K0)) k etae etan localizer t =
      ∫ ξ, a ξ * e (∑ i, ξ i * t i) := by
    intro t
    have hFt : F t = pulledCutoff U V Z (U * L x ^ (-K0)) k etae etan localizer t := by
      simp [hFdef]
    have hFCt : F t = Fclean t := congrFun hFeq t
    rw [← hFt, hFCt]
    exact haRepClean t
  exact ⟨a, haInt, haMass, haRep, haTail⟩

end Erdos821.P6Cut

end
end

-- Source module Erdos821.P6Off.SeparationBridge
section
namespace Erdos821.P6Off

theorem pulledCutoffSeparationTask_proof : PulledCutoffSeparationTask :=
  Erdos821.P6Cut.PulledCutoffSeparationTask_proof

example : PulledCutoffSeparationTask = Erdos821.P6Cut.PulledCutoffSeparationTask := rfl


end Erdos821.P6Off

end

-- Source module Erdos821.P6Sq.AbsoluteDeterminantDyad
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Sq
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- Verbatim local copy of the absolute Fourier-error mass from `TailTask`. -/
def absoluteDeterminantDyad (P : Geometry) (G : PrimeGroups) (x U Z lo hi rho sigma : ℝ)
    (N : ℕ) (k : ℤ) (psi : ℝ → ℝ) (c alpha : ℕ → ℂ) : ℝ :=
  ∑ z ∈ Finset.Icc 1 N, ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
    if 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat then
      ‖(psi (z / Z) : ℂ) *
        (alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
          star (alpha m' * hCoefficient P G x lo hi rho sigma c (((z : ℤ) + k).toNat / m))‖
    else 0

/-- Local copy of the §5 absolute dyad task. -/
def AbsoluteDeterminantDyadTask : Prop :=
  ClassicalInputs → EndpointSquareTask → ∀ (P : Geometry) (C : ℝ), 0 < C →
    ∃ C' K : ℝ, 0 < C' ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (U Z lo hi rho sigma : ℝ)
        (N : ℕ) (k : ℤ) (psi : ℝ → ℝ) (c alpha : ℕ → ℂ),
        Admissible P x G → 0 < U → 1 ≤ Z → 3 * Z ≤ x ^ (2 : ℕ) →
        |(k : ℝ)| ≤ Z →
        Function.support psi ⊆ Set.Icc (1 / 2) 2 → (∀ t, |psi t| ≤ 1) →
        (∀ n, ‖alpha n‖ ≤ L x ^ C ∧ ‖c n‖ ≤ L x ^ C) →
        (∀ n, alpha n ≠ 0 → rough (W x) n) →
        absoluteDeterminantDyad P G x U Z lo hi rho sigma N k psi c alpha ≤
          K * Z * L x ^ C'

private def normSeq (a : ℕ → ℂ) : ℕ → ℂ := fun n => (‖a n‖ : ℂ)

private def absCoreReal (x lo hi : ℝ) (c : ℕ → ℂ) (t : ℕ) : ℝ :=
  ∑ pr ∈ t.divisorsAntidiagonal,
    if lo ≤ (pr.1 : ℝ) ∧ (pr.1 : ℝ) ≤ hi ∧ rough (W x) pr.1 then ‖c pr.2‖ else 0

private def absHReal (P : Geometry) (G : PrimeGroups) (x lo hi : ℝ)
    (c : ℕ → ℂ) (n : ℕ) : ℝ :=
  markWeight G P.q (fun _ => P.ell) n * absCoreReal x lo hi c (groupFreePart G n)

private def absFactor (U : ℝ) (c alpha : ℕ → ℂ) (P : Geometry) (G : PrimeGroups)
    (x lo hi : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ dyad U, if m ∣ n then ‖alpha m‖ * absHReal P G x lo hi c (n / m) else 0

private theorem absCoreReal_nonneg (x lo hi : ℝ) (c : ℕ → ℂ) (t : ℕ) :
    0 ≤ absCoreReal x lo hi c t := by
  unfold absCoreReal
  apply Finset.sum_nonneg
  intro pr hpr
  split_ifs <;> positivity

private theorem absHReal_nonneg (P : Geometry) (G : PrimeGroups) (x lo hi : ℝ)
    (hG : Admissible P x G) (c : ℕ → ℂ) (n : ℕ) :
    0 ≤ absHReal P G x lo hi c n := by
  unfold absHReal
  exact mul_nonneg (Erdos821.P6Sq.markWeight_nonneg P G x hG n)
    (absCoreReal_nonneg x lo hi c _)

private theorem hCoefficient_norm_le_absHReal (P : Geometry) (G : PrimeGroups)
    (x lo hi rho sigma : ℝ) (hG : Admissible P x G) (c : ℕ → ℂ) (n : ℕ) :
    ‖hCoefficient P G x lo hi rho sigma c n‖ ≤ absHReal P G x lo hi c n := by
  have hw := Erdos821.P6Sq.markWeight_nonneg P G x hG n
  have hcore :
      ‖roughCore x lo hi sigma c (groupFreePart G n)‖ ≤
        absCoreReal x lo hi c (groupFreePart G n) := by
    unfold roughCore absCoreReal
    calc
      _ ≤ ∑ pr ∈ (groupFreePart G n).divisorsAntidiagonal,
          ‖if lo ≤ (pr.1 : ℝ) ∧ (pr.1 : ℝ) ≤ hi ∧ rough (W x) pr.1 then
              mellin pr.1 sigma * c pr.2 else 0‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro pr hpr
        split_ifs <;> simp [norm_mul, Erdos821.P5Core.norm_mellin]
  unfold hCoefficient absHReal
  rw [norm_mul, norm_mul]
  have hw' : ‖(markWeight G P.q (fun _ => P.ell) n : ℂ)‖ =
      markWeight G P.q (fun _ => P.ell) n := by
    simp [Complex.norm_real, abs_of_nonneg hw]
  rw [Erdos821.P5Core.norm_mellin, hw', one_mul]
  exact mul_le_mul_of_nonneg_left hcore hw

private theorem hCoefficient_normSeq_eq_absHReal (P : Geometry) (G : PrimeGroups)
    (x lo hi : ℝ) (hG : Admissible P x G) (c : ℕ → ℂ) (n : ℕ) :
    hCoefficient P G x lo hi 0 0 (normSeq c) n = (absHReal P G x lo hi c n : ℂ) := by
  have hcore : roughCore x lo hi 0 (normSeq c) (groupFreePart G n) =
      (absCoreReal x lo hi c (groupFreePart G n) : ℂ) := by
    unfold roughCore absCoreReal
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro pr hpr
    split_ifs <;> simp [normSeq, Erdos821.Blueprint.Analytic.mellin]
  unfold hCoefficient absHReal
  rw [show Erdos821.Blueprint.Analytic.mellin n 0 = 1 by
    simp [Erdos821.Blueprint.Analytic.mellin], hcore]
  simp only [Complex.ofReal_mul, one_mul]

private theorem absFactor_nonneg (U : ℝ) (c alpha : ℕ → ℂ) (P : Geometry)
    (G : PrimeGroups) (x lo hi : ℝ) (hG : Admissible P x G) (n : ℕ) :
    0 ≤ absFactor U c alpha P G x lo hi n := by
  unfold absFactor
  apply Finset.sum_nonneg
  intro m hm
  split_ifs with hdiv
  · exact mul_nonneg (norm_nonneg _) (absHReal_nonneg P G x lo hi hG c (n / m))
  · exact le_rfl

private theorem absFactor_endpoint_eq (P : Geometry) (G : PrimeGroups)
    (x U lo hi : ℝ) (hU : 0 < U) (hG : Admissible P x G)
    (hxL : 1 ≤ L x) (c alpha : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0)
    (hfree : ∀ m, normSeq alpha m ≠ 0 → GroupFree G m) :
    (absFactor U c alpha P G x lo hi n : ℂ) =
      endpoint G x
        (Erdos821.P6Off.shiftEndpoint U lo hi 0 0 0 (normSeq c) (normSeq alpha)
          1 (by norm_num) 1) n * (markWeight G P.q (fun _ => P.ell) n : ℂ) := by
  let F := Erdos821.P6Off.shiftEndpoint U lo hi 0 0 0 (normSeq c) (normSeq alpha)
    1 (by norm_num) 1
  have hid := Erdos821.P6Off.shiftEndpoint_identity P G x U lo hi 0 0 0
    (normSeq c) (normSeq alpha) 1 (by norm_num) 1 n hn hfree
  have htrivial : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    intro m
    have hm1 : (m : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hm1]
    exact map_one _
  have hanti :
      endpoint G x F n * (markWeight G P.q (fun _ => P.ell) n : ℂ) =
        ∑ m ∈ n.divisors,
          Erdos821.Blueprint.restricted U (normSeq alpha) m *
            hCoefficient P G x lo hi 0 0 (normSeq c) (n / m) := by
    rw [Nat.sum_divisorsAntidiagonal
      (fun m h => (Erdos821.Blueprint.restricted U (normSeq alpha) m *
        (1 : DirichletCharacter ℂ 1) (m : ZMod 1) * mellin m 0) *
          star (hCoefficient P G x lo hi 0 0 (normSeq c) h))] at hid
    simpa [F, Erdos821.P6Off.shiftEndpoint, Erdos821.Blueprint.Analytic.mellin,
      htrivial, hCoefficient_normSeq_eq_absHReal P G x lo hi hG c] using hid
  have hfactor :
      (absFactor U c alpha P G x lo hi n : ℂ) =
        ∑ m ∈ n.divisors,
          Erdos821.Blueprint.restricted U (normSeq alpha) m *
            hCoefficient P G x lo hi 0 0 (normSeq c) (n / m) := by
    unfold absFactor
    rw [← Finset.sum_filter]
    let s₁ := (dyad U).filter (fun m => m ∣ n)
    let s₂ := n.divisors.filter (fun m => m ∈ dyad U)
    have hs : s₁ = s₂ := by
      ext m
      simp only [s₁, s₂, Finset.mem_filter]
      change (m ∈ dyad U ∧ m ∣ n) ↔ (m ∈ n.divisors ∧ m ∈ dyad U)
      constructor
      · rintro ⟨hm, hmn⟩
        exact ⟨Nat.mem_divisors.mpr ⟨hmn, hn⟩, hm⟩
      · rintro ⟨hmdiv, hm⟩
        exact ⟨hm, (Nat.mem_divisors.mp hmdiv).1⟩
    change (((∑ m ∈ s₁, ‖alpha m‖ * absHReal P G x lo hi c (n / m) : ℝ) : ℂ)) = _
    rw [Complex.ofReal_sum, hs]
    have hlocal :
        (∑ m ∈ s₂,
          Erdos821.Blueprint.restricted U (normSeq alpha) m *
            hCoefficient P G x lo hi 0 0 (normSeq c) (n / m)) =
          ∑ m ∈ s₂, ((‖alpha m‖ * absHReal P G x lo hi c (n / m) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmD : m ∈ dyad U := (Finset.mem_filter.mp hm).2
      have hmres : Erdos821.Blueprint.restricted U (normSeq alpha) m = normSeq alpha m := by
        exact if_pos ((Erdos821.P6Off.mem_dyad_iff U m).mp hmD)
      rw [hmres, hCoefficient_normSeq_eq_absHReal P G x lo hi hG c]
      simp [normSeq, Complex.ofReal_mul]
    calc
      (∑ m ∈ s₂,
        ((‖alpha m‖ * absHReal P G x lo hi c (n / m) : ℝ) : ℂ)) =
          ∑ m ∈ s₂,
            Erdos821.Blueprint.restricted U (normSeq alpha) m *
              hCoefficient P G x lo hi 0 0 (normSeq c) (n / m) := hlocal.symm
      _ = ∑ m ∈ n.divisors,
            Erdos821.Blueprint.restricted U (normSeq alpha) m *
              hCoefficient P G x lo hi 0 0 (normSeq c) (n / m) := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro m hm hmnot
          have hmD : m ∉ dyad U := by
            intro hmD
            exact hmnot (Finset.mem_filter.mpr ⟨hm, hmD⟩)
          have hres : Erdos821.Blueprint.restricted U (normSeq alpha) m = 0 := by
            unfold Erdos821.Blueprint.restricted
            split_ifs with h
            · exact False.elim (hmD ((Erdos821.P6Off.mem_dyad_iff U m).mpr h))
            · rfl
          simp [hres]
  calc
    (absFactor U c alpha P G x lo hi n : ℂ) =
        ∑ m ∈ n.divisors,
          Erdos821.Blueprint.restricted U (normSeq alpha) m *
            hCoefficient P G x lo hi 0 0 (normSeq c) (n / m) := hfactor
    _ = endpoint G x F n * (markWeight G P.q (fun _ => P.ell) n : ℂ) := hanti.symm

private theorem absFactor_eq_endpoint_norm (P : Geometry) (G : PrimeGroups)
    (x U lo hi : ℝ) (hU : 0 < U) (hG : Admissible P x G)
    (hxL : 1 ≤ L x) (c alpha : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0)
    (hfree : ∀ m, normSeq alpha m ≠ 0 → GroupFree G m) :
    absFactor U c alpha P G x lo hi n =
      ‖endpoint G x
        (Erdos821.P6Off.shiftEndpoint U lo hi 0 0 0 (normSeq c) (normSeq alpha)
          1 (by norm_num) 1) n * (markWeight G P.q (fun _ => P.ell) n : ℂ)‖ := by
  have hEq := absFactor_endpoint_eq P G x U lo hi hU hG hxL c alpha n hn hfree
  have hnonneg := absFactor_nonneg U c alpha P G x lo hi hG n
  calc
    absFactor U c alpha P G x lo hi n = ‖(absFactor U c alpha P G x lo hi n : ℂ)‖ := by
      simp [Complex.norm_real, abs_of_nonneg hnonneg]
    _ = ‖endpoint G x
        (Erdos821.P6Off.shiftEndpoint U lo hi 0 0 0 (normSeq c) (normSeq alpha)
          1 (by norm_num) 1) n * (markWeight G P.q (fun _ => P.ell) n : ℂ)‖ := by
      rw [hEq]

private theorem absCross_pair_le (P : Geometry) (G : PrimeGroups)
    (x U lo hi rho sigma : ℝ) (hG : Admissible P x G) (c alpha : ℕ → ℂ)
    (z : ℕ) (k : ℤ) (hzshift : 0 < (z : ℤ) + k)
    (z' : ℕ) (hz' : z' = ((z : ℤ) + k).toNat) :
    (∑ m ∈ dyad U, ∑ m' ∈ dyad U,
      if 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat then
        ‖(alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
          star (alpha m' * hCoefficient P G x lo hi rho sigma c (z' / m))‖
      else 0) ≤
      absFactor U c alpha P G x lo hi z' * absFactor U c alpha P G x lo hi z := by
  have hterms (m m' : ℕ) :
      (if 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat then
        ‖(alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
          star (alpha m' * hCoefficient P G x lo hi rho sigma c (z' / m))‖
      else 0) ≤
        (if m ∣ z' then ‖alpha m‖ * absHReal P G x lo hi c (z' / m) else 0) *
          (if m' ∣ z then ‖alpha m'‖ * absHReal P G x lo hi c (z / m') else 0) := by
    by_cases hm : m ∣ z'
    · by_cases hm' : m' ∣ z
      · have hnorm :
            ‖(alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
              star (alpha m' * hCoefficient P G x lo hi rho sigma c (z' / m))‖ =
              (‖alpha m‖ * ‖hCoefficient P G x lo hi rho sigma c (z / m')‖) *
                (‖alpha m'‖ * ‖hCoefficient P G x lo hi rho sigma c (z' / m)‖) := by
          simp only [norm_mul, norm_star]
        have hleft := hCoefficient_norm_le_absHReal P G x lo hi rho sigma hG c (z / m')
        have hright := hCoefficient_norm_le_absHReal P G x lo hi rho sigma hG c (z' / m)
        have hleft' := mul_le_mul_of_nonneg_left hleft (norm_nonneg (alpha m))
        have hright' := mul_le_mul_of_nonneg_left hright (norm_nonneg (alpha m'))
        have hB : 0 ≤ ‖alpha m'‖ * ‖hCoefficient P G x lo hi rho sigma c (z' / m)‖ :=
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hA' : 0 ≤ ‖alpha m‖ * absHReal P G x lo hi c (z / m') :=
          mul_nonneg (norm_nonneg _) (absHReal_nonneg P G x lo hi hG c _)
        rw [if_pos ⟨hzshift, hm', by simpa [hz'] using hm⟩,
          if_pos hm, if_pos hm']
        calc
          _ = (‖alpha m‖ * ‖hCoefficient P G x lo hi rho sigma c (z / m')‖) *
                (‖alpha m'‖ * ‖hCoefficient P G x lo hi rho sigma c (z' / m)‖) := hnorm
          _ ≤ (‖alpha m‖ * absHReal P G x lo hi c (z / m')) *
                (‖alpha m'‖ * absHReal P G x lo hi c (z' / m)) :=
            mul_le_mul hleft' hright' hB hA'
          _ = (‖alpha m‖ * absHReal P G x lo hi c (z' / m)) *
                (‖alpha m'‖ * absHReal P G x lo hi c (z / m')) := by ring
      · simp [hzshift, hm, hm', hz']
    · have hmNat : ¬ m ∣ ((z : ℤ) + k).toNat := by
        rw [← hz']
        exact hm
      simp [hzshift, hm, hmNat]
  calc
    _ ≤ ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
        (if m ∣ z' then ‖alpha m‖ * absHReal P G x lo hi c (z' / m) else 0) *
          (if m' ∣ z then ‖alpha m'‖ * absHReal P G x lo hi c (z / m') else 0) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro m' hm'
      exact hterms m m'
    _ = absFactor U c alpha P G x lo hi z' * absFactor U c alpha P G x lo hi z := by
      rw [← Finset.sum_mul_sum]
      rfl

theorem absoluteDeterminantDyadTask_proof : AbsoluteDeterminantDyadTask := by
  intro inputs hEndpointSquare P C hC
  obtain ⟨C', K, hC', hK, hEndpointSquare⟩ := hEndpointSquare inputs P C hC
  let Kfinal := 3 * K
  refine ⟨C', Kfinal, hC', ?_, ?_⟩
  · dsimp [Kfinal]
    positivity
  filter_upwards [hEndpointSquare,
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hxSquare hxL
  intro G U Z lo hi rho sigma N k psi c alpha hG hU hZ h3Z hk hsupport hpsi hcoeff hrough
  let M : ℕ := ⌊3 * Z⌋₊
  let F := Erdos821.P6Off.shiftEndpoint U lo hi 0 0 0 (normSeq c) (normSeq alpha)
    1 (by norm_num) 1
  let q (z : ℕ) : ℕ := ((z : ℤ) + k).toNat
  let g (n : ℕ) : ℝ :=
    ‖endpoint G x F n * (markWeight G P.q (fun _ => P.ell) n : ℂ)‖
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun z =>
    psi ((z : ℝ) / Z) ≠ 0 ∧ 0 < (z : ℤ) + k)
  let T (z : ℕ) : ℝ :=
    ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
      if 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat then
        ‖((psi ((z : ℝ) / Z) : ℂ) *
          (alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
            star (alpha m' * hCoefficient P G x lo hi rho sigma c (q z / m)) )‖
      else 0
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hxL
  have hPowpos : 0 < L x ^ C := Real.rpow_pos_of_pos hLpos C
  have hPownonneg : 0 ≤ L x ^ C := hPowpos.le
  have hMcast : (M : ℝ) ≤ 3 * Z := by
    dsimp [M]
    exact Nat.floor_le (by positivity)
  have hMle : (M : ℝ) ≤ x ^ (2 : ℕ) := hMcast.trans h3Z
  have hAlphaNorm : ∀ n, ‖normSeq alpha n‖ ≤ L x ^ C := by
    intro n
    simpa [normSeq] using (hcoeff n).1
  have hCNorm : ∀ n, ‖normSeq c n‖ ≤ L x ^ C := by
    intro n
    simpa [normSeq] using (hcoeff n).2
  have hRestricted := Erdos821.P6Off.restricted_bound U (L x ^ C) (normSeq alpha)
    hPownonneg hAlphaNorm
  have hFcoeff : ∀ n, ‖F.alpha n‖ ≤ L x ^ C ∧ ‖F.residual n‖ ≤ L x ^ C := by
    intro n
    constructor
    · change ‖Erdos821.Blueprint.restricted U (normSeq alpha) n‖ ≤ L x ^ C
      exact hRestricted n
    · change ‖star (normSeq c n)‖ ≤ L x ^ C
      simpa using hCNorm n
  have hAlphaRough : ∀ n, normSeq alpha n ≠ 0 → rough (W x) n := by
    intro n hn
    apply hrough n
    intro hzero
    apply hn
    simp [normSeq, hzero]
  have hfree : ∀ m, normSeq alpha m ≠ 0 → GroupFree G m := by
    intro m hm
    exact Erdos821.P6Off.rough_groupFree P x G hxL hG m (hAlphaRough m hm)
  have hSquare := hxSquare G F M hG hMle hFcoeff
  have hSsub : S ⊆ Finset.Icc 1 M := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzN, hpsiNZ, hzshift⟩
    have hrange := hsupport hpsiNZ
    have hzupper : (z : ℝ) ≤ 2 * Z := by
      apply (div_le_iff₀ (by linarith : 0 < Z)).mp
      exact hrange.2
    have hzfloor : z ≤ M := by
      change z ≤ ⌊3 * Z⌋₊
      apply Nat.le_floor
      linarith
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hzN).1, hzfloor⟩
  have hqcastInt (z : ℕ) (hzshift : 0 < (z : ℤ) + k) :
      ((q z : ℕ) : ℤ) = (z : ℤ) + k := by
    dsimp [q]
    exact Int.toNat_of_nonneg hzshift.le
  have hShiftInjective : ∀ a ∈ S, ∀ b ∈ S, q a = q b → a = b := by
    intro a ha b hb hab
    have haShift := (Finset.mem_filter.mp ha).2.2
    have hbShift := (Finset.mem_filter.mp hb).2.2
    have haCast := hqcastInt a haShift
    have hbCast := hqcastInt b hbShift
    have habInt : (q a : ℤ) = (q b : ℤ) := congrArg Int.ofNat hab
    rw [haCast, hbCast] at habInt
    omega
  have hSimageSub : S.image q ⊆ Finset.Icc 1 M := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨z, hz, rfl⟩
    rcases Finset.mem_filter.mp hz with ⟨hzN, hpsiNZ, hzshift⟩
    have hrange := hsupport hpsiNZ
    have hzupper : (z : ℝ) ≤ 2 * Z := by
      apply (div_le_iff₀ (by linarith : 0 < Z)).mp
      exact hrange.2
    have hqR : (q z : ℝ) = (z : ℝ) + (k : ℝ) := by
      exact_mod_cast hqcastInt z hzshift
    have hqUpper : (q z : ℝ) ≤ 3 * Z := by
      rw [hqR]
      calc
        (z : ℝ) + (k : ℝ) ≤ (z : ℝ) + |(k : ℝ)| := by linarith [le_abs_self (k : ℝ)]
        _ ≤ 2 * Z + Z := by nlinarith [hzupper, hk]
        _ = 3 * Z := by ring
    have hqFloor : q z ≤ M := by
      change q z ≤ ⌊3 * Z⌋₊
      exact Nat.le_floor hqUpper
    have hqpos : 1 ≤ q z := by
      have hqInt : (0 : ℤ) < (q z : ℤ) := by
        rw [hqcastInt z hzshift]
        exact hzshift
      exact_mod_cast hqInt
    exact Finset.mem_Icc.mpr ⟨hqpos, hqFloor⟩
  have hSsum : (∑ z ∈ Finset.Icc 1 N, T z) ≤ ∑ z ∈ S, g z * g (q z) := by
    have hpoint (z : ℕ) (hz : z ∈ Finset.Icc 1 N) :
        T z ≤ if z ∈ S then g z * g (q z) else 0 := by
      by_cases hpsiNZ : psi ((z : ℝ) / Z) = 0
      · simp [T, S, hpsiNZ]
      by_cases hzshift : 0 < (z : ℤ) + k
      · have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz, hpsiNZ, hzshift⟩
        have hpair := absCross_pair_le P G x U lo hi rho sigma hG c alpha z k hzshift
          (q z) rfl
        have hinner :
            T z ≤
              (∑ m ∈ dyad U, ∑ m' ∈ dyad U,
                if 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat then
                  ‖(alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
                    star (alpha m' * hCoefficient P G x lo hi rho sigma c (q z / m))‖
                else 0) := by
          unfold T
          apply Finset.sum_le_sum
          intro m hm
          apply Finset.sum_le_sum
          intro m' hm'
          by_cases hcond : 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat
          · rw [if_pos hcond, if_pos hcond]
            have hpsiBound := hpsi ((z : ℝ) / Z)
            let A := alpha m * hCoefficient P G x lo hi rho sigma c (z / m')
            let B := star (alpha m' * hCoefficient P G x lo hi rho sigma c (q z / m))
            have hterm : ‖((psi ((z : ℝ) / Z) : ℂ) * A) * B‖ ≤ ‖A * B‖ := by
              calc
                _ = |psi ((z : ℝ) / Z)| * ‖A‖ * ‖B‖ := by
                  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                _ ≤ 1 * ‖A‖ * ‖B‖ := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpsiBound (norm_nonneg A))
                    (norm_nonneg B)
                _ = ‖A * B‖ := by simp [norm_mul]
            simpa [A, B] using hterm
          · simp [hcond]
        have hzposNat : 0 < z := by
          exact lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hz).1
        have hfactorZ := absFactor_eq_endpoint_norm P G x U lo hi hU hG hxL c alpha z
          hzposNat.ne' hfree
        have hqpos : 0 < q z := by
          have hqInt : (0 : ℤ) < (q z : ℤ) := by
            rw [hqcastInt z hzshift]
            exact hzshift
          exact_mod_cast hqInt
        have hfactorShift := absFactor_eq_endpoint_norm P G x U lo hi hU hG hxL c alpha
          (q z) hqpos.ne' hfree
        have hgZ : absFactor U c alpha P G x lo hi z = g z := by
          change absFactor U c alpha P G x lo hi z =
            ‖endpoint G x F z * (markWeight G P.q (fun _ => P.ell) z : ℂ)‖
          exact hfactorZ
        have hgShift : absFactor U c alpha P G x lo hi (q z) = g (q z) := by
          change absFactor U c alpha P G x lo hi (q z) =
            ‖endpoint G x F (q z) * (markWeight G P.q (fun _ => P.ell) (q z) : ℂ)‖
          exact hfactorShift
        have hbound : T z ≤ g z * g (q z) := by
          calc
            T z ≤ absFactor U c alpha P G x lo hi (q z) *
                absFactor U c alpha P G x lo hi z := hinner.trans hpair
            _ = g (q z) * g z := by rw [hgShift, hgZ]
            _ = g z * g (q z) := by ring
        simpa [hzS] using hbound
      · have hzNotS : z ∉ S := by
          intro hzS
          exact hzshift (Finset.mem_filter.mp hzS).2.2
        simp [T, hzNotS, hzshift]
    calc
      _ ≤ ∑ z ∈ Finset.Icc 1 N, if z ∈ S then g z * g (q z) else 0 := by
        apply Finset.sum_le_sum
        intro z hz
        exact hpoint z hz
      _ = ∑ z ∈ S, g z * g (q z) := by
        calc
          _ = ∑ z ∈ Finset.Icc 1 N,
              if psi ((z : ℝ) / Z) ≠ 0 ∧ 0 < (z : ℤ) + k then
                g z * g (q z) else 0 := by
                apply Finset.sum_congr rfl
                intro z hz
                simp [S, hz]
          _ = ∑ z ∈ S, g z * g (q z) := by
                rw [← Finset.sum_filter]
  have hFirstSq :
      (∑ z ∈ S, g z ^ (2 : ℕ)) ≤
        ∑ n ∈ Finset.Icc 1 M, g n ^ (2 : ℕ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSsub
    intro n hn hnot
    positivity
  have hShiftedSq :
      (∑ z ∈ S, g (q z) ^ (2 : ℕ)) ≤
        ∑ n ∈ Finset.Icc 1 M, g n ^ (2 : ℕ) := by
    calc
      _ = ∑ n ∈ S.image q, g n ^ (2 : ℕ) := by
        rw [Finset.sum_image hShiftInjective]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSimageSub
        intro n hn hnot
        positivity
  have hCS :
      (∑ z ∈ S, g z * g (q z)) ^ (2 : ℕ) ≤
        (∑ z ∈ S, g z ^ (2 : ℕ)) * (∑ z ∈ S, g (q z) ^ (2 : ℕ)) :=
    Finset.sum_mul_sq_le_sq_mul_sq S g (fun z => g (q z))
  have hProdNonneg : 0 ≤ ∑ z ∈ S, g z * g (q z) := by
    apply Finset.sum_nonneg
    intro z hz
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hRootCS :
      (∑ z ∈ S, g z * g (q z)) ≤
        Real.sqrt (∑ z ∈ S, g z ^ (2 : ℕ)) *
          Real.sqrt (∑ z ∈ S, g (q z) ^ (2 : ℕ)) := by
    have hrootSq := Real.sqrt_sq_eq_abs (∑ z ∈ S, g z * g (q z))
    have hA0 : 0 ≤ ∑ z ∈ S, g z ^ (2 : ℕ) := by
      apply Finset.sum_nonneg
      intro z hz
      positivity
    have hrootMul :
        Real.sqrt ((∑ z ∈ S, g z ^ (2 : ℕ)) *
          (∑ z ∈ S, g (q z) ^ (2 : ℕ))) =
        Real.sqrt (∑ z ∈ S, g z ^ (2 : ℕ)) *
          Real.sqrt (∑ z ∈ S, g (q z) ^ (2 : ℕ)) := by
      exact Real.sqrt_mul hA0 _
    calc
      _ = Real.sqrt ((∑ z ∈ S, g z * g (q z)) ^ (2 : ℕ)) := by
        rw [hrootSq, abs_of_nonneg hProdNonneg]
      _ ≤ Real.sqrt ((∑ z ∈ S, g z ^ (2 : ℕ)) *
          (∑ z ∈ S, g (q z) ^ (2 : ℕ))) := Real.sqrt_le_sqrt hCS
      _ = _ := hrootMul
  have hSquareBound :
      (∑ n ∈ Finset.Icc 1 M, g n ^ (2 : ℕ)) ≤ K * (M : ℝ) * L x ^ C' := by
    simpa [g] using hSquare
  have hBoundNonneg : 0 ≤ K * (M : ℝ) * L x ^ C' := by positivity
  have hRootsBound :
      Real.sqrt (∑ z ∈ S, g z ^ (2 : ℕ)) *
        Real.sqrt (∑ z ∈ S, g (q z) ^ (2 : ℕ)) ≤ K * (M : ℝ) * L x ^ C' := by
    have hA := Real.sqrt_le_sqrt (hFirstSq.trans hSquareBound)
    have hB := Real.sqrt_le_sqrt (hShiftedSq.trans hSquareBound)
    calc
      _ ≤ Real.sqrt (K * (M : ℝ) * L x ^ C') *
          Real.sqrt (K * (M : ℝ) * L x ^ C') :=
        mul_le_mul hA hB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = K * (M : ℝ) * L x ^ C' := by
        rw [← pow_two, Real.sq_sqrt hBoundNonneg]
  have hAbsolute := hSsum.trans (hRootCS.trans hRootsBound)
  have hMbound : K * (M : ℝ) ≤ (3 * K) * Z := by
    calc
      K * (M : ℝ) ≤ K * (3 * Z) := mul_le_mul_of_nonneg_left hMcast (le_of_lt hK)
      _ = (3 * K) * Z := by ring
  have hFinal : K * (M : ℝ) * L x ^ C' ≤ Kfinal * Z * L x ^ C' := by
    dsimp [Kfinal]
    exact mul_le_mul_of_nonneg_right hMbound (Real.rpow_nonneg (le_of_lt hLpos) C')
  calc
    absoluteDeterminantDyad P G x U Z lo hi rho sigma N k psi c alpha =
        ∑ z ∈ Finset.Icc 1 N, T z := by rfl
    _ ≤ K * (M : ℝ) * L x ^ C' := hAbsolute
    _ ≤ Kfinal * Z * L x ^ C' := hFinal


end Erdos821.P6Sq

end
end

-- Source module Erdos821.P6Off.TailBridge
section
namespace Erdos821.P6Off

theorem absoluteDeterminantDyadTask_proof : AbsoluteDeterminantDyadTask :=
  Erdos821.P6Sq.absoluteDeterminantDyadTask_proof

example : AbsoluteDeterminantDyadTask = Erdos821.P6Sq.AbsoluteDeterminantDyadTask := rfl


end Erdos821.P6Off

end

-- Source module Erdos821.P6Off.AbsoluteBridge
section
namespace Erdos821.P6Off

theorem endpointSquareTask_proof : EndpointSquareTask :=
  Erdos821.P6Sq.endpointSquareTask_proof

example : EndpointSquareTask = Erdos821.P6Sq.EndpointSquareTask := rfl


end Erdos821.P6Off

end

-- Source module Erdos821.P6Off.Proof
section
namespace Erdos821.P6Off

/-- The literal off-diagonal estimate, with all derivative data and K₀ fixed
before the discrepancy exponent. -/
theorem offDiagonalShiftTask_proof : OffDiagonalShiftTask :=
  offDiagonalShiftTask_of_tasks offDiagonalReindexTask_proof pulledCutoffSeparationTask_proof
    absoluteDeterminantDyadTask_proof endpointSquareTask_proof

example : Erdos821.S56Core.OffDiagonalShiftTask := offDiagonalShiftTask_proof


end Erdos821.P6Off

end

-- Source module Erdos821.S56.SeparatedSaving
section
noncomputable section
open Filter
open scoped ContDiff

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem off_diagonal_shift : OffDiagonalShiftTask :=
  Erdos821.P6Off.offDiagonalShiftTask_proof

/-- The saving calculation after Cauchy. All logarithmic costs are fixed
before K0; the outside factor supplies L^(-K0). -/
theorem separated_saving (x U V A C Cd Kd Ko : ℝ)
    (ae ah alpha beta : ℕ → ℂ) (etae etan : ℝ → ℝ) (emin : ℝ)
    (hx : 0 < x) (hL : 1 ≤ L x) (hV : 1 ≤ V) (hU : 0 < U)
    (hUV : U * V ≤ 8 * x) (hA : 0 < A) (hC : 0 ≤ C)
    (hCd : 0 < Cd) (hKd : 0 < Kd) (hKo : 0 < Ko)
    (hemin : 1 ≤ emin)
    (hae : ∀ e, ‖ae e‖ ≤ L x ^ C) (hbeta : ∀ n, ‖beta n‖ ≤ L x ^ C)
    (hetae : ∀ y, 0 ≤ etae y) (hetan : ∀ y, 0 ≤ etan y)
    (hecover : ∀ e ∈ Finset.Icc ⌈emin⌉₊ ⌊U * L x ^ (-(4*C+Cd+2*A+1))⌋₊,
      1 ≤ etae (e / (U * L x ^ (-(4*C+Cd+2*A+1)))))
    (hncover : ∀ n ∈ dyad V, 1 ≤ etan (n / V))
    (hdiag : diagonalSum (U * L x ^ (-(4*C+Cd+2*A+1))) U V etae etan ah alpha ≤
      Kd * x * L x ^ Cd)
    (hoff : ‖offDiagonalSum (U * L x ^ (-(4*C+Cd+2*A+1))) U V etae etan ah alpha‖ ≤
      Ko * x * L x ^ (-1 : ℝ)) :
    ‖separatedSum emin (U * L x ^ (-(4*C+Cd+2*A+1))) U V ae ah alpha beta‖ ≤
      (16*(Kd+Ko)+1) * x * L x ^ (-A) := by
  have hLpos : 0 < L x := zero_lt_one.trans_le hL
  have hE : 0 < U * L x ^ (-(4*C+Cd+2*A+1)) := by positivity
  have hsq := smoothed_cauchy emin _ U V (L x ^ C) ae ah alpha beta etae etan
    hemin hE hV (by positivity) hae hbeta hetae hetan hecover hncover
  have hsmall : L x ^ (-1 : ℝ) ≤ L x ^ Cd :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hsquare : smoothedSquare (U * L x ^ (-(4*C+Cd+2*A+1))) U V etae etan ah alpha ≤
      (Kd+Ko) * x * L x ^ Cd := by
    rw [smoothed_square_eq]
    have hre := (Complex.re_le_norm _).trans hoff
    have ho := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hKo.le hx.le)
    calc
      _ ≤ Kd*x*L x^Cd + Ko*x*L x^(-1:ℝ) := add_le_add hdiag hre
      _ ≤ Kd*x*L x^Cd + Ko*x*L x^Cd := add_le_add le_rfl ho
      _ = _ := by ring
  have hfac : 2 * (U * L x ^ (-(4*C+Cd+2*A+1))) * V * (L x ^ C)^4 ≤
      16 * x * L x ^ (-(4*C+Cd+2*A+1)) * (L x ^ C)^4 := by
    have h := mul_le_mul_of_nonneg_right hUV
      (by positivity : 0 ≤ 2 * L x ^ (-(4*C+Cd+2*A+1)) * (L x ^ C)^4)
    convert h using 1 <;> ring
  have hsecond0 : 0 ≤ (Kd+Ko) * x * L x ^ Cd := by positivity
  have hpow : (L x ^ C)^4 = L x ^ (4*C) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    congr 1
    ring
  have hcombine : (16*x*L x ^ (-(4*C+Cd+2*A+1))*(L x^C)^4) *
      ((Kd+Ko)*x*L x^Cd) = 16*(Kd+Ko)*x^2*L x^(-2*A-1) := by
    rw [hpow]
    rw [show -2*A-1 = -(4*C+Cd+2*A+1)+(4*C)+Cd by ring,
      Real.rpow_add hLpos, Real.rpow_add hLpos]
    ring
  have hbound : ‖separatedSum emin (U * L x ^ (-(4*C+Cd+2*A+1))) U V ae ah alpha beta‖^2 ≤
      16*(Kd+Ko)*(x*L x^(-A))^2 := by
    calc
      _ ≤ _ := hsq
      _ ≤ (16*x*L x ^ (-(4*C+Cd+2*A+1))*(L x^C)^4)*((Kd+Ko)*x*L x^Cd) :=
        (mul_le_mul_of_nonneg_left hsquare (by positivity)).trans
          (mul_le_mul_of_nonneg_right hfac hsecond0)
      _ = 16*(Kd+Ko)*x^2*L x^(-2*A-1) := hcombine
      _ ≤ 16*(Kd+Ko)*x^2*L x^(-2*A) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)
      _ = _ := by
        have hp2 : (L x^(-A))^2 = L x^(-2*A) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
          congr 1
          ring
        rw [mul_pow, hp2]
        ring
  have hconstant : 16*(Kd+Ko) ≤ (16*(Kd+Ko)+1)^2 := by nlinarith [sq_nonneg (Kd+Ko)]
  have hbound' := hbound.trans (mul_le_mul_of_nonneg_right hconstant (sq_nonneg (x*L x^(-A))))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa only [mul_pow, mul_assoc] using hbound'

/-- Uniform separated estimate, with splitting precision chosen after the
coefficient, mark and majorant costs and before discrepancy precision B. -/
theorem separated_estimate (hc : ClassicalInputs) (hshift : ShiftEstimate)
    (P : Geometry) (A b C0 Cs tau eta : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hC0 : 0 < C0) (hCs : 0 < Cs)
    (htau : 0 < tau) (htaueta : tau < eta) (heta : eta < 1/4) (hetab : eta < b/4) :
    ∃ K0 B K : ℝ, 0 < K0 ∧ 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (U V lo hi rho sigma : ℝ) (ae c alpha beta : ℕ → ℂ),
        Admissible P x G → x/8 ≤ U*V → U*V ≤ 8*x →
        x^b ≤ U → U ≤ x^(1-b) → x^b ≤ V → V ≤ x^(1-b) →
        x^tau ≤ lo → lo ≤ hi → hi ≤ x^eta →
        |rho| ≤ L x^C0 → |sigma| ≤ L x^C0 →
        (∀ n, ‖ae n‖ ≤ L x^C0 ∧ ‖c n‖ ≤ L x^C0 ∧
          ‖alpha n‖ ≤ L x^C0 ∧ ‖beta n‖ ≤ L x^C0) →
        (∀ n, alpha n ≠ 0 → rough (W x) n) →
        discrepancy x B (restricted U alpha) →
        ‖separatedSum (U*L x^(-K0)*L x^(-Cs)) (U*L x^(-K0)) U V ae
          (hCoefficient P G x lo hi rho sigma c) alpha beta‖ ≤ K*x*L x^(-A) := by
  obtain ⟨Cm, hCm, hm⟩ := Erdos821.P6Sq.markWeight_log_bound P
  obtain ⟨Cmaj, hCmaj, bounds, hbounds, hmaj⟩ := dyadic_majorants Cs hCs
  let C := C0 + Cm + Cmaj + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC0C : C0 ≤ C := by dsimp [C]; linarith
  have hCmajC : Cmaj ≤ C := by dsimp [C]; linarith
  have hCmC : Cm+C0 ≤ C := by dsimp [C]; linarith
  obtain ⟨Cd, Kd, hCd, hKd, hd⟩ := diagonal_polylog hc C hC.le
  let K0 := 4*C+Cd+2*A+1
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  obtain ⟨B, Ko, hB, hKo, ho⟩ := off_diagonal_shift hc hshift P 1 b C Cs K0 tau eta bounds
    (by norm_num) hb hC hCs hK0 htau htaueta heta hetab hbounds
  refine ⟨K0, B, 16*(Kd+Ko)+1, hK0, hB, by positivity, ?_⟩
  filter_upwards [hm, hmaj, hd, ho, eventually_splitting_scale b (K0+Cs) hb (by positivity),
    eventually_gt_atTop 1, tendsto_L.eventually (eventually_ge_atTop 1)]
    with x hm hmaj hd ho hscale hx hL
  intro G U V lo hi rho sigma ae c alpha beta hG hUVlo hUVhi hUlo hUhi hVlo hVhi
    hlo hlohi hhi hrho hsigma hcoeff hrough hdisc
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hLpos : 0 < L x := zero_lt_one.trans_le hL
  have hU : 1 ≤ U := (Real.one_le_rpow hx.le hb.le).trans hUlo
  have hV : 1 ≤ V := (Real.one_le_rpow hx.le hb.le).trans hVlo
  have hUC : 0 < U := zero_lt_one.trans_le hU
  have hpow : L x^C0 ≤ L x^C := Real.rpow_le_rpow_of_exponent_le hL hC0C
  have halpha : ∀ n, ‖alpha n‖ ≤ L x^C := fun n => (hcoeff n).2.2.1.trans hpow
  have hc0 : ∀ n, ‖c n‖ ≤ L x^C0 := fun n => (hcoeff n).2.1
  have hh : ∀ h : ℕ, 0 < h → ‖hCoefficient P G x lo hi rho sigma c h‖ ≤
      L x^C*(h.divisors.card : ℝ) := by
    intro h hh
    have hraw := hCoefficient_norm_bound P G x lo hi rho sigma (L x^C0) (L x^Cm) c
      (by positivity) (by positivity) hc0 (hm G hG) h hh
    have hprod : L x^Cm*L x^C0 ≤ L x^C := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL hCmC
    exact hraw.trans (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _))
  obtain ⟨etae, etan, hse, hsn, hsuppe, hsuppn, h01, heone, hnone, hderiv⟩ := hmaj
  have hd' := hd (U*L x^(-K0)) U V etae etan
    (hCoefficient P G x lo hi rho sigma c) alpha hU hV hUVhi
    (fun y => ⟨(h01 y).1, (h01 y).2.1⟩)
    (fun y => ⟨(h01 y).2.2.1, (h01 y).2.2.2⟩) halpha hh
  have hderiv' : ∀ j y, ‖iteratedDeriv j etae y‖ ≤ bounds j*L x^(C*(j+1)) ∧
      ‖iteratedDeriv j etan y‖ ≤ bounds j*L x^(C*(j+1)) := by
    intro j y
    have hp := Real.rpow_le_rpow_of_exponent_le hL
      (mul_le_mul_of_nonneg_right hCmajC (by positivity : (0:ℝ) ≤ j+1))
    have hh := mul_le_mul_of_nonneg_left hp (hbounds j)
    exact ⟨(hderiv j y).1.trans hh, (hderiv j y).2.trans hh⟩
  have ho' := ho G U V lo hi rho sigma c alpha etae etan hG hUVlo hUVhi hUlo hUhi hVlo hVhi
    hlo hlohi hhi (hrho.trans hpow) (hsigma.trans hpow)
    (fun n => ⟨halpha n, (hc0 n).trans hpow⟩) hrough hdisc hse hsn hsuppe hsuppn hderiv'
  have hE : 0 < U*L x^(-K0) := by positivity
  have hemin : 1 ≤ U*L x^(-K0)*L x^(-Cs) := by
    have hs := hscale U hUlo
    rwa [show -(K0+Cs) = -K0 + -Cs by ring, Real.rpow_add hLpos, ← mul_assoc] at hs
  have hecover : ∀ e ∈ Finset.Icc ⌈U*L x^(-K0)*L x^(-Cs)⌉₊ ⌊U*L x^(-K0)⌋₊,
      1 ≤ etae (e/(U*L x^(-K0))) := by
    intro e he
    have helo := Nat.ceil_le.mp (Finset.mem_Icc.mp he).1
    have hehi := (Nat.le_floor_iff hE.le).mp (Finset.mem_Icc.mp he).2
    have hmem : (e:ℝ)/(U*L x^(-K0)) ∈ Set.Icc (L x^(-Cs)) 1 := by
      constructor
      · apply (le_div_iff₀ hE).mpr
        simpa [mul_comm] using helo
      · exact (div_le_one hE).mpr hehi
    rw [heone _ hmem]
  have hncover : ∀ n ∈ dyad V, 1 ≤ etan (n/V) := by
    intro n hn
    have hnlo := Nat.ceil_le.mp (Finset.mem_Ico.mp hn).1
    have hnhi := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
    have hmem : (n:ℝ)/V ∈ Set.Icc 1 2 := by
      constructor
      · exact (one_le_div (zero_lt_one.trans_le hV)).mpr hnlo
      · exact (div_le_iff₀ (zero_lt_one.trans_le hV)).mpr hnhi.le
    rw [hnone _ hmem]
  simpa only [K0] using separated_saving x U V A C Cd Kd Ko ae
    (hCoefficient P G x lo hi rho sigma c) alpha beta etae etan
    (U*L x^(-K0)*L x^(-Cs)) hxpos hL hV hUC hUVhi hA hC.le hCd hKd hKo hemin
    (fun n => (hcoeff n).1.trans hpow) (fun n => (hcoeff n).2.2.2.trans hpow)
    (fun y => (h01 y).1) (fun y => (h01 y).2.2.1) hecover hncover hd' ho'



end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.PureMultiplicity
section
namespace Erdos821.S56Core

theorem pure_slot_multiplicity : PureSlotMultiplicityTask :=
  Erdos821.P6Slot.pureSlotMultiplicityTask_proof

example : PureSlotMultiplicityTask = Erdos821.P6Slot.PureSlotMultiplicityTask := rfl


end Erdos821.S56Core

end

-- Source module Erdos821.S56.BandEndpoint
section
noncomputable section

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem band_endpoint_power (D : BandData) (x c : ℝ) (j : ℕ) (hx : 0 < x) :
    Real.exp (c*D.scale x j) = x^(c*D.s'/D.ratio^j) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  unfold BandData.scale L
  ring

theorem exceptional_exponents (D : BandData) (hD : D.Valid) (jstar : ℕ) :
    0 < D.c₁*D.s'/D.ratio^jstar ∧
    D.c₁*D.s'/D.ratio^jstar < D.c₂*D.s'/D.ratio^jstar ∧
    D.c₂*D.s'/D.ratio^jstar < 1/4 := by
  have hc1 := hD.2.1
  have hc12 := hD.2.2.1
  have hs := hD.2.2.2.1
  have hr := hD.2.2.2.2.1
  have heta := hD.2.2.2.2.2.1
  have hden : 0 < D.ratio^jstar := pow_pos (zero_lt_one.trans hr) _
  have hden1 : 1 ≤ D.ratio^jstar := one_le_pow₀ hr.le
  have hnum : 0 < D.c₂*D.s' := mul_pos (hc1.trans hc12) hs
  have hle : D.c₂*D.s'/D.ratio^jstar ≤ D.c₂*D.s' := by
    apply (div_le_iff₀ hden).mpr
    exact le_mul_of_one_le_right hnum.le hden1
  exact ⟨div_pos (mul_pos hc1 hs) hden,
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hc12 hs) hden, hle.trans_lt heta⟩


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.SeparatedBranchBound
section
noncomputable section
open Filter
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- The post-Cauchy theorem applies to every reconstructed Fourier branch.
Partial slot counts bound all frequencies, so the xi variables need no
restriction here. Only the fixed cutoff's frequency t is truncated. -/
theorem separated_branch_estimate (hc : ClassicalInputs) (hshift : ShiftEstimate)
    (hProcessed : ProcessedCoefficientBoundTask) (D : BandData) (hD : D.Valid)
    (A b C0 Cs : ℝ) (hA : 0 < A) (hb : 0 < b) (hC0 : 0 < C0) (hCs : 0 < Cs)
    (jstar : ℕ) (heta : D.c₂*D.s'/D.ratio^jstar < b/4) :
    ∃ K0 B K : ℝ, 0 < K0 ∧ 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ U V : ℝ, ∀ alpha beta : ℕ → ℂ,
        x/8 ≤ U*V → U*V ≤ 8*x →
        x^b ≤ U → U ≤ x^(1-b) → x^b ≤ V → V ≤ x^(1-b) →
        (∀ n, ‖alpha n‖ ≤ L x^C0 ∧ ‖beta n‖ ≤ L x^C0) →
        (∀ n, alpha n ≠ 0 → rough (W x) n) →
        discrepancy x B (restricted U alpha) →
        ∀ (delta : ProcessedIndex D x jstar → Bool) (xi : ProcessedIndex D x jstar → ℝ) (t : ℝ),
          ‖t‖ ≤ L x → ‖branchSeparatedValue D x jstar Cs K0 U V alpha beta delta xi t‖ ≤ K*x*L x^(-A) := by
  obtain ⟨Cp, hCp, hp⟩ := hProcessed pure_slot_multiplicity D hD
  let C := max (max C0 Cp) 2+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC0C : C0 ≤ C := by
    have h := (le_max_left C0 Cp).trans (le_max_left (max C0 Cp) 2)
    change C0 ≤ max (max C0 Cp) 2+1
    linarith
  have hCpC : Cp ≤ C := by
    have h := (le_max_right C0 Cp).trans (le_max_left (max C0 Cp) 2)
    change Cp ≤ max (max C0 Cp) 2+1
    linarith
  have h2C : (2:ℝ) ≤ C := by
    change (2:ℝ) ≤ max (max C0 Cp) 2+1
    linarith [le_max_right (max C0 Cp) 2]
  obtain ⟨htau, htaueta, hetaquarter⟩ := exceptional_exponents D hD jstar
  obtain ⟨K0, B, K, hK0, hB, hK, hsep⟩ := separated_estimate hc hshift D.geometry A b C Cs
    (D.c₁*D.s'/D.ratio^jstar) (D.c₂*D.s'/D.ratio^jstar)
    hA hb hC hCs htau htaueta hetaquarter heta
  have hdata := hD
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, hcmin, hcmax, hvalid⟩ := hdata
  refine ⟨K0, B, K, hK0, hB, hK, ?_⟩
  filter_upwards [hp, hsep, hvalid, eventually_ge_atTop 1,
    tendsto_L.eventually (eventually_ge_atTop (max 1 (2*Real.pi)))] with x hp hsep hvalid hx hL
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hL1 : 1 ≤ L x := (le_max_left _ _).trans hL
  have hLpi : 2*Real.pi ≤ L x := (le_max_right _ _).trans hL
  have hLp : 0 < L x := zero_lt_one.trans_le hL1
  intro U V alpha beta hUVlo hUVhi hUlo hUhi hVlo hVhi hcoeff hrough hdisc delta xi t ht
  let nu := branchFrequency D x jstar delta xi
  have hpC : L x^Cp ≤ L x^C := Real.rpow_le_rpow_of_exponent_le hL1 hCpC
  have hC0pow : L x^C0 ≤ L x^C := Real.rpow_le_rpow_of_exponent_le hL1 hC0C
  have hrho : |2*Real.pi*t| ≤ L x^C := by
    have hraw := mul_le_mul hLpi (by simpa only [Real.norm_eq_abs] using ht)
      (abs_nonneg t) (by positivity : (0:ℝ) ≤ L x)
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
    calc
      _ ≤ L x*L x := hraw
      _ = L x^(2:ℝ) := by rw [Real.rpow_two]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 h2C
  have hae : ∀ v : ℕ,
      ‖((((D.r₀.factorial:ℝ)^(D.last x+1))⁻¹:ℝ):ℂ)*
        Erdos821.Blueprint.Analytic.mellin v (2*Real.pi*t)*processedCoefficient D x jstar delta true nu v‖ ≤ L x^C := by
    intro v
    obtain ⟨hn0, hn1⟩ := factorial_normalization_le_one D x
    rw [norm_mul, norm_mul, norm_mellin, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn0]
    calc
      _ ≤ ‖processedCoefficient D x jstar delta true nu v‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1
          (norm_nonneg (processedCoefficient D x jstar delta true nu v))
      _ ≤ _ := (hp jstar delta true nu v).trans hpC
  have hh := hsep (D.groups x) U V
    (Real.exp (D.c₁*D.scale x jstar)) (Real.exp (D.c₂*D.scale x jstar)) (2*Real.pi*t) 0
    (fun v => ((((D.r₀.factorial:ℝ)^(D.last x+1))⁻¹:ℝ):ℂ)*
      Erdos821.Blueprint.Analytic.mellin v (2*Real.pi*t)*processedCoefficient D x jstar delta true nu v)
    (processedCoefficient D x jstar delta false nu) alpha beta
    hvalid.1 hUVlo hUVhi hUlo hUhi hVlo hVhi
    (by rw [band_endpoint_power D x D.c₁ jstar hxpos])
    (by rw [band_endpoint_power D x D.c₁ jstar hxpos, band_endpoint_power D x D.c₂ jstar hxpos]
        exact Real.rpow_le_rpow_of_exponent_le hx htaueta.le)
    (by rw [band_endpoint_power D x D.c₂ jstar hxpos]) hrho
    (by simp; positivity)
    (fun n => ⟨hae n, (hp jstar delta false nu n).trans hpC,
      (hcoeff n).1.trans hC0pow, (hcoeff n).2.trans hC0pow⟩) hrough hdisc
  simpa only [branchSeparatedValue, norm_mul, norm_e, one_mul] using hh


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.ExpansionBound
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- After pre-Cauchy reconstruction, integration pays only the fixed cutoff
mass and the already bounded total variation of the branch coefficients. -/
theorem pre_cauchy_expansion_bound (D : BandData) (x : ℝ) (jstar : ℕ)
    (Cs K0 U V M : ℝ) (a : Bool → ℝ → ℂ) (f : ℝ → ℂ) (alpha beta : ℕ → ℂ)
    (ha : ∀ b, Integrable (a b)) (hf : Integrable f) (hM : 0 ≤ M)
    (hsep : ∀ (delta : ProcessedIndex D x jstar → Bool) (xi : ProcessedIndex D x jstar → ℝ)
      (t : ℝ), ‖t‖ ≤ L x → ‖branchSeparatedValue D x jstar Cs K0 U V alpha beta delta xi t‖ ≤ M) :
    ‖preCauchyExpansion D x jstar Cs K0 U V a f alpha beta‖ ≤
      M*(∫ t, ‖f t‖)*∑ delta : ProcessedIndex D x jstar → Bool,
        ∫ xi : ProcessedIndex D x jstar → ℝ,
          ‖branchFourierCoefficient (pureIndices D x jstar).card a delta xi‖ := by
  let Mf := ∫ t, ‖f t‖
  have hMf : 0 ≤ Mf := integral_nonneg (fun _ => norm_nonneg _)
  have hs : MeasurableSet {t : ℝ | ‖t‖ ≤ L x} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hinner (delta : ProcessedIndex D x jstar → Bool) (xi : ProcessedIndex D x jstar → ℝ) :
      ‖∫ t in {t : ℝ | ‖t‖ ≤ L x}, f t*branchSeparatedValue D x jstar Cs K0 U V alpha beta delta xi t‖ ≤
        M*Mf := by
    calc
      _ ≤ ∫ t in {t : ℝ | ‖t‖ ≤ L x}, M*‖f t‖ :=
        norm_integral_le_of_norm_le (hf.norm.const_mul M).integrableOn (by
          filter_upwards [ae_restrict_mem hs] with t ht
          rw [norm_mul]
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hsep delta xi t ht) (norm_nonneg _))
      _ = M*∫ t in {t : ℝ | ‖t‖ ≤ L x}, ‖f t‖ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hf.norm (Eventually.of_forall (fun _ => norm_nonneg _))) hM
  have houter (delta : ProcessedIndex D x jstar → Bool) :
      ‖∫ xi in {xi : ProcessedIndex D x jstar → ℝ | ∀ i, ‖xi i‖ ≤ L x},
        branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
          ∫ t in {t : ℝ | ‖t‖ ≤ L x}, f t*branchSeparatedValue D x jstar Cs K0 U V alpha beta delta xi t‖ ≤
        (M*Mf)*∫ xi : ProcessedIndex D x jstar → ℝ,
          ‖branchFourierCoefficient (pureIndices D x jstar).card a delta xi‖ := by
    have hab := branch_coefficient_integrable (pureIndices D x jstar).card a ha delta
    calc
      _ ≤ ∫ xi in {xi : ProcessedIndex D x jstar → ℝ | ∀ i, ‖xi i‖ ≤ L x},
          (M*Mf)*‖branchFourierCoefficient (pureIndices D x jstar).card a delta xi‖ :=
        norm_integral_le_of_norm_le (hab.norm.const_mul (M*Mf)).integrableOn (by
          filter_upwards with xi
          rw [norm_mul]
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hinner delta xi) (norm_nonneg _))
      _ = (M*Mf)*∫ xi in {xi : ProcessedIndex D x jstar → ℝ | ∀ i, ‖xi i‖ ≤ L x},
          ‖branchFourierCoefficient (pureIndices D x jstar).card a delta xi‖ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hab.norm (Eventually.of_forall (fun _ => norm_nonneg _))) (mul_nonneg hM hMf)
  calc
    _ ≤ ∑ delta : ProcessedIndex D x jstar → Bool,
        ‖∫ xi in {xi : ProcessedIndex D x jstar → ℝ | ∀ i, ‖xi i‖ ≤ L x},
          branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
            ∫ t in {t : ℝ | ‖t‖ ≤ L x}, f t*branchSeparatedValue D x jstar Cs K0 U V alpha beta delta xi t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ delta : ProcessedIndex D x jstar → Bool, (M*Mf)*
        ∫ xi : ProcessedIndex D x jstar → ℝ,
          ‖branchFourierCoefficient (pureIndices D x jstar).card a delta xi‖ :=
      Finset.sum_le_sum (fun delta _ => houter delta)
    _ = _ := by rw [Finset.mul_sum]


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.ProcessedCoefficientBound
section
namespace Erdos821.S56Core

theorem processed_coefficient_bound : ProcessedCoefficientBoundTask :=
  Erdos821.P6Slot.processedCoefficientBoundTask_proof


end Erdos821.S56Core

end

-- Source module Erdos821.S56.TypeIIAssembly
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators ContDiff

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem typeII_of_tasks (hc : ClassicalInputs) (hshift : ShiftEstimate)
    (hSplit : SlotCoefficientSplitTask) (hProcessed : ProcessedCoefficientBoundTask)
    (hApprox : PreCauchyApproximationTask) : TypeIIEstimate := by
  intro D hD Dsave b C hDsave hb hC jstar heta psi hpsi hsupp
  obtain ⟨a, ha, hm, hrep⟩ := transition_fourier_coefficients (argumentRadius D)
  obtain ⟨f, hf, hfm, hfRep⟩ := fixed_fourier (logCutoff psi)
    (log_cutoff_smooth psi hpsi) (log_cutoff_compact psi hsupp)
  obtain ⟨Cs, hCs, hApprox⟩ := hApprox hSplit hc D hD psi hpsi hsupp a f ha hm hrep hf hfm hfRep
  obtain ⟨Cf, hCf, hmass⟩ := branch_mass_polylog D hD a
  obtain ⟨K0, B, K, hK0, hB, hK, hsep⟩ := separated_branch_estimate hc hshift hProcessed D hD
    (Dsave+Cf) b C Cs (by positivity) hb hC hCs jstar heta
  obtain ⟨Ke, hKe, herr⟩ := hApprox b C hb hC jstar heta Dsave K0 hDsave hK0
  let Mf := ∫ t, ‖f t‖
  have hMf : 0 ≤ Mf := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨B, Ke+K*Mf+1, hB, by positivity, ?_⟩
  filter_upwards [herr, hsep, hmass, eventually_ge_atTop 1,
    tendsto_L.eventually (eventually_ge_atTop 1)] with x herr hsep hmass hx hL
  intro U V alpha beta hUVlo hUVhi hUlo hUhi hVlo hVhi hcoeff hrough hdisc
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hLp : 0 < L x := zero_lt_one.trans_le hL
  have hbranch := hsep U V alpha beta hUVlo hUVhi hUlo hUhi hVlo hVhi hcoeff hrough hdisc
  have hraw := pre_cauchy_expansion_bound D x jstar Cs K0 U V (K*x*L x^(-(Dsave+Cf)))
    a f alpha beta ha hf (by positivity) hbranch
  have hexpansion : ‖preCauchyExpansion D x jstar Cs K0 U V a f alpha beta‖ ≤
      K*Mf*x*L x^(-Dsave) := by
    calc
      _ ≤ _ := hraw
      _ ≤ (K*x*L x^(-(Dsave+Cf)))*Mf*L x^Cf :=
        mul_le_mul_of_nonneg_left (hmass jstar) (by positivity)
      _ = _ := by
        rw [show -Dsave = -(Dsave+Cf)+Cf by ring, Real.rpow_add hLp]
        ring
  calc
    ‖typeIISum D x jstar U V psi alpha beta‖ =
        ‖(typeIISum D x jstar U V psi alpha beta-preCauchyExpansion D x jstar Cs K0 U V a f alpha beta)+
          preCauchyExpansion D x jstar Cs K0 U V a f alpha beta‖ := by congr 1; ring
    _ ≤ ‖typeIISum D x jstar U V psi alpha beta-preCauchyExpansion D x jstar Cs K0 U V a f alpha beta‖+
        ‖preCauchyExpansion D x jstar Cs K0 U V a f alpha beta‖ := norm_add_le _ _
    _ ≤ Ke*x*L x^(-Dsave)+K*Mf*x*L x^(-Dsave) := add_le_add
      (herr U V alpha beta hUVlo hUVhi hUlo hUhi hVlo hVhi hcoeff hrough) hexpansion
    _ ≤ (Ke+K*Mf+1)*x*L x^(-Dsave) := by
      have hp : 0 ≤ x*L x^(-Dsave) := by positivity
      nlinarith


/-- The partial-slot coefficient task is discharged by its accepted proof.
Only finite splitting and pre-Cauchy reconstruction remain as hypotheses. -/
theorem typeII_of_two_tasks (hc : ClassicalInputs) (hshift : ShiftEstimate)
    (hSplit : SlotCoefficientSplitTask) (hApprox : PreCauchyApproximationTask) : TypeIIEstimate :=
  typeII_of_tasks hc hshift hSplit processed_coefficient_bound hApprox


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.GoodTuple
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem eventually_exceptional_present (D : BandData) (hD : D.Valid) (jstar : ℕ) :
    ∀ᶠ x : ℝ in atTop, jstar ≤ D.last x := by
  obtain ⟨_, _, _, _, _, _, _, hl, _⟩ := hD
  exact hl.eventually (eventually_ge_atTop jstar)

/-- The two preallocated factors use at most b/2 of the logarithmic size:
the group part is good, and the exceptional rough slot has eta<b/4. -/
theorem good_tuple_available (D : BandData) (hD : D.Valid) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (hj : jstar ≤ D.last x) (u : ℕ)
    (hz : D.listProduct z = groupFreePart (D.groups x) u)
    (hx : 1 < x) (hu : x ≤ (u : ℝ)) (b U K0 : ℝ) (hb : 0 < b)
    (hU : 0 < U) (hUhi : U ≤ x ^ (1 - b)) (hK0 : 0 ≤ K0) (hT : 0 ≤ T x)
    (heta : D.c₂ * D.s' / D.ratio ^ jstar < b / 4)
    (hgood : (groupPart (D.groups x) u : ℝ) ≤ x ^ (b / 4)) :
    Real.log (U * L x ^ (-K0)) ≤ ∑ i, processedLog D z i := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hupos : 0 < u := by exact_mod_cast (hxpos.trans_le hu)
  have hL : 0 < L x := Real.log_pos hx
  let p := (z (exceptionalSlot D x jstar hj hD.1)).val
  have hppos : (0 : ℝ) < p := by exact_mod_cast slot_value_pos D z _
  have hfree := groupPart_mul_freePart (D.groups x) u hupos
  have hprod := pure_product_exceptional D z hj hD.1
  have htotal : (u : ℝ) = (groupPart (D.groups x) u : ℝ) * (pureProduct D z : ℝ) * p := by
    have heq : u = groupPart (D.groups x) u * pureProduct D z * p := by
      calc
        u = groupPart (D.groups x) u * groupFreePart (D.groups x) u := hfree.symm
        _ = groupPart (D.groups x) u * D.listProduct z := by rw [hz]
        _ = groupPart (D.groups x) u * (pureProduct D z * p) := by rw [hprod]
        _ = _ := (Nat.mul_assoc _ _ _).symm
    exact_mod_cast heq
  have hgpos : (0 : ℝ) < groupPart (D.groups x) u := by
    exact_mod_cast groupPart_pos (D.groups x) u
  have hqpos : (0 : ℝ) < pureProduct D z := by exact_mod_cast pure_product_pos D z
  have hlogu : Real.log (u : ℝ) = Real.log (groupPart (D.groups x) u) +
      Real.log (pureProduct D z) + Real.log p := by
    rw [htotal, Real.log_mul (mul_ne_zero hgpos.ne' hqpos.ne') hppos.ne',
      Real.log_mul hgpos.ne' hqpos.ne']
  have hlogg := Real.log_le_log hgpos hgood
  rw [Real.log_rpow hxpos] at hlogg
  have hlogp : Real.log p ≤ (b / 4) * L x := by
    have hbound := (slot_log_bounds D z (exceptionalSlot D x jstar hj hD.1)).2
    have heq : D.c₂ * D.scale x jstar = (D.c₂ * D.s' / D.ratio ^ jstar) * L x := by
      unfold BandData.scale
      ring
    change Real.log p ≤ D.c₂ * D.scale x jstar at hbound
    rw [heq] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right heta.le hL.le)
  have hloglo : L x ≤ Real.log (u : ℝ) := Real.log_le_log hxpos hu
  have hlogU := Real.log_le_log hU hUhi
  rw [Real.log_rpow hxpos] at hlogU
  have hlogE : Real.log (U * L x ^ (-K0)) = Real.log U - K0 * T x := by
    rw [Real.log_mul hU.ne' (Real.rpow_pos_of_pos hL _).ne', Real.log_rpow hL]
    unfold T
    ring
  rw [hlogE, ← log_pure_product]
  have hK : 0 ≤ K0 * T x := mul_nonneg hK0 hT
  change Real.log x ≤ _ at hloglo
  unfold L at hL hlogp
  nlinarith [mul_pos hb hL]


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.SmoothAllocation
section
noncomputable section
open Filter
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem argumentRadius_pos (D : BandData) (hD : D.Valid) : 0 < argumentRadius D := by
  have hc2 : 0 < D.c₂ := hD.2.1.trans hD.2.2.1
  have hr : 1 < D.ratio := hD.2.2.2.2.1
  have hden : 0 < 1 - D.ratio⁻¹ := by
    have hi : D.ratio⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hr)).mpr hr
    linarith
  unfold argumentRadius
  positivity

/-- The complete positive smooth allocation of a good literal slot tuple.
Cs is chosen from fixed band data before b, jstar, K₀ or any Fourier saving. -/
theorem smooth_allocation (D : BandData) (hD : D.Valid) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ b : ℝ, 0 < b → ∀ jstar : ℕ,
      D.c₂ * D.s' / D.ratio ^ jstar < b / 4 → ∀ K0 : ℝ, 0 ≤ K0 →
        ∀ᶠ x : ℝ in atTop, ∀ (U : ℝ) (u : ℕ) (z : D.Lists x jstar),
          x ^ b ≤ U → U ≤ x ^ (1 - b) → x ≤ (u : ℝ) →
          D.listProduct z = groupFreePart (D.groups x) u →
          (groupPart (D.groups x) u : ℝ) ≤ x ^ (b / 4) →
          (∑ delta : ProcessedIndex D x jstar → Bool,
            clippedBranchMass (pureIndices D x jstar).card (Real.log (U * L x ^ (-K0)))
              (processedLog D z) (processedScale D x jstar) (argumentRadius D) delta) = 1 ∧
          ∀ delta : ProcessedIndex D x jstar → Bool,
            0 < clippedBranchMass (pureIndices D x jstar).card (Real.log (U * L x ^ (-K0)))
              (processedLog D z) (processedScale D x jstar) (argumentRadius D) delta →
            (U * L x ^ (-K0)) * L x ^ (-Cs) ≤ (processedFactor D z delta : ℝ) ∧
              (processedFactor D z delta : ℝ) ≤ U * L x ^ (-K0) := by
  have hdata := hD
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, hcmin, hcmax, hevent⟩ := hdata
  have hc2 : 0 < D.c₂ := hD.2.1.trans hD.2.2.1
  let Cs := (D.c₂ + 1) * cmax
  refine ⟨Cs, mul_pos (by linarith) hcmax, ?_⟩
  intro b hb jstar heta K0 hK0
  filter_upwards [hevent, eventually_exceptional_present D hD jstar,
    eventually_splitting_scale b K0 hb hK0, tendsto_L.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with x hx hj hEsc hL1 hx1
  intro U u z hUlo hUhi hu hz hgood
  have hL : 0 < L x := zero_lt_one.trans_le hL1
  have hT : 0 ≤ T x := Real.log_nonneg hL1
  have hU : 0 < U := (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) b).trans_le hUlo
  let E := U * L x ^ (-K0)
  have hE1 : 1 ≤ E := hEsc U hUlo
  have hE : 0 < E := zero_lt_one.trans_le hE1
  have ht : 0 ≤ Real.log E := Real.log_nonneg hE1
  have hterm0 : 0 ≤ (D.c₂ + 1) * D.scale x (D.last x) :=
    mul_nonneg (by linarith) (scale_pos D hD x hL _).le
  have hinit0 := good_tuple_available D hD z hj u hz hx1 hu b U K0 hb hU hUhi hK0 hT heta hgood
  have hinit : Real.log E ≤ (∑ i, processedLog D z i) + (D.c₂ + 1) * D.scale x (D.last x) :=
    hinit0.trans (le_add_of_nonneg_right hterm0)
  refine ⟨literal_clipped_partition D hD z hL (Real.log E) ht hinit, ?_⟩
  intro delta hmass
  obtain ⟨hlo, hhi⟩ := literal_allocation_range D hD z hL (Real.log E) ht hinit delta hmass
  have htermb : (D.c₂ + 1) * D.scale x (D.last x) ≤ Cs * T x := by
    simpa only [Cs, mul_assoc] using
      mul_le_mul_of_nonneg_left hx.2.2.1 (by linarith : 0 ≤ D.c₂ + 1)
  have hbase : E * L x ^ (-Cs) = Real.exp (Real.log E - Cs * T x) := by
    symm
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hE, Real.rpow_def_of_pos hL]
    congr 1
    unfold T
    congr 1
    ring
  constructor
  · calc
      _ = Real.exp (Real.log E - Cs * T x) := hbase
      _ ≤ Real.exp (Real.log E - (D.c₂ + 1) * D.scale x (D.last x)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := hlo
  · simpa only [Real.exp_log hE] using hhi


end Erdos821.S56Core

end
end

-- Source module Erdos821.P6Off.PreCauchyFourier
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

theorem integral_box_prod (n : ℕ) (R : ℝ) (g : Fin n → ℝ → ℂ) :
    (∫ xi in {xi : Fin n → ℝ | ∀ i, ‖xi i‖ ≤ R}, ∏ i, g i (xi i)) =
      ∏ i, ∫ xi in {xi : ℝ | ‖xi‖ ≤ R}, g i xi := by
  have hbox : {xi : Fin n → ℝ | ∀ i, ‖xi i‖ ≤ R} =
      Set.pi Set.univ (fun _ : Fin n => {xi : ℝ | ‖xi‖ ≤ R}) := by
    ext xi
    simp
  rw [hbox, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod g

theorem truncated_branch_fourier_identity (n : ℕ) (R target : ℝ)
    (v s : Fin n → ℝ) (a : Bool → ℝ → ℂ) (delta : Fin n → Bool) :
    (∏ i, ∫ xi in {xi : ℝ | ‖xi‖ ≤ R},
      a (delta i) xi * e (xi * ((Erdos821.S56.residual target v delta i.val-v i)/s i))) =
    ∫ xi in {xi : Fin n → ℝ | ∀ i, ‖xi i‖ ≤ R},
      branchFourierCoefficient n a delta xi * e (target*∑ i, xi i/s i) *
        ∏ i, e (Erdos821.S56.slotFrequency s xi delta i*v i) := by
  rw [← integral_box_prod]
  apply integral_congr_ae
  filter_upwards with xi
  simp only [Finset.prod_mul_distrib]
  have hsep := slot_phase_separation n target v s xi delta
  simp only [mul_div_assoc] at hsep
  rw [hsep]
  simp only [branchFourierCoefficient, mul_assoc]

theorem processed_phase_mellin (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : ProcessedIndex D x jstar → Bool)
    (xi : ProcessedIndex D x jstar → ℝ) :
    (∏ i, e (Erdos821.S56.slotFrequency (processedScale D x jstar) xi delta i *
      processedLog D z i)) =
    ∏ i, mellin (z (processedSlot D x jstar i)).val
      (2*Real.pi*Erdos821.S56.slotFrequency (processedScale D x jstar) xi delta i) := by
  apply Finset.prod_congr rfl
  intro i _
  unfold e Erdos821.Blueprint.Analytic.mellin processedLog
  congr 1
  push_cast
  ring


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.PreCauchyAllocation
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

theorem clipped_branch_nonneg (n : ℕ) (target R : ℝ) (v s : Fin n → ℝ)
    (delta : Fin n → Bool) : 0 ≤ clippedBranchMass n target v s R delta :=
  Finset.prod_nonneg (fun i _ => (transition_bounds R _ (delta i)).1)

theorem clipped_branch_sum_le_one (n : ℕ) (target R : ℝ) (v s : Fin n → ℝ) :
    (∑ delta : Fin n → Bool, clippedBranchMass n target v s R delta) ≤ 1 := by
  rw [← Erdos821.S56.branch_partition_proved n target v s Real.smoothTransition]
  apply Finset.sum_le_sum
  intro delta _
  unfold clippedBranchMass Erdos821.S56.branchMass
  apply Finset.prod_le_prod₀
  · intro i _
    exact (transition_bounds R _ (delta i)).1
  · intro i _
    have hw := window_bounds R ((Erdos821.S56.residual target v delta i.val-v i)/s i)
    have hg := Real.smoothTransition.nonneg ((Erdos821.S56.residual target v delta i.val-v i)/s i)
    have hg1 := Real.smoothTransition.le_one ((Erdos821.S56.residual target v delta i.val-v i)/s i)
    cases delta i <;> simp only [transition, Bool.false_eq_true, ↓reduceIte]
    · nlinarith
    · nlinarith

def allocationMass (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (emin E : ℝ) : ℝ :=
  ∑ delta : ProcessedIndex D x jstar → Bool,
    if processedFactor D z delta ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊ then
      clippedBranchMass (pureIndices D x jstar).card (Real.log E)
        (processedLog D z) (processedScale D x jstar) (argumentRadius D) delta
    else 0

theorem allocationMass_bounds (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (emin E : ℝ) :
    0 ≤ allocationMass D z emin E ∧ allocationMass D z emin E ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro delta _
    split_ifs
    · exact clipped_branch_nonneg _ _ _ _ _ _
    · exact le_rfl
  · apply le_trans _ (clipped_branch_sum_le_one (pureIndices D x jstar).card
      (Real.log E) (argumentRadius D) (processedLog D z) (processedScale D x jstar))
    apply Finset.sum_le_sum
    intro delta _
    split_ifs
    · exact le_rfl
    · exact clipped_branch_nonneg _ _ _ _ _ _

def factorialNormalization (D : BandData) (x : ℝ) : ℝ :=
  ((D.r₀.factorial : ℝ)^(D.last x+1))⁻¹

theorem factorialNormalization_pos (D : BandData) (x : ℝ) :
    0 < factorialNormalization D x := by
  unfold factorialNormalization
  positivity

def allocatedWeight (D : BandData) (x : ℝ) (jstar : ℕ) (emin E : ℝ) (u : ℕ) : ℝ :=
  factorialNormalization D x * markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u *
    ∑ z : D.Lists x jstar,
      if D.listProduct z = groupFreePart (D.groups x) u then allocationMass D z emin E else 0

theorem weight_as_list_sum (D : BandData) (x : ℝ) (jstar u : ℕ) :
    D.weight x jstar u =
      factorialNormalization D x * markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u *
        ∑ z : D.Lists x jstar, if D.listProduct z = groupFreePart (D.groups x) u then (1:ℝ) else 0 := by
  simp only [BandData.weight, BandData.aQ, factorialNormalization]
  simp
  ring

theorem allocatedWeight_bounds (D : BandData) (x : ℝ) (jstar : ℕ) (emin E : ℝ) (u : ℕ) :
    0 ≤ allocatedWeight D x jstar emin E u ∧ allocatedWeight D x jstar emin E u ≤ D.weight x jstar u := by
  have hmark := markWeight_nonneg (D.groups x) D.geometry.q D.geometry.damping.1.le
    (fun _ => D.geometry.ell) u
  have hfac := (factorialNormalization_pos D x).le
  constructor
  · unfold allocatedWeight
    apply mul_nonneg (mul_nonneg hfac hmark)
    apply Finset.sum_nonneg
    intro z _
    split_ifs
    · exact (allocationMass_bounds D z emin E).1
    · exact le_rfl
  · rw [weight_as_list_sum]
    unfold allocatedWeight
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hfac hmark)
    apply Finset.sum_le_sum
    intro z _
    split_ifs
    · exact (allocationMass_bounds D z emin E).2
    · exact le_rfl

theorem allocationMass_eq_one (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (emin E : ℝ) (hE : 0 ≤ E)
    (hpart : (∑ delta : ProcessedIndex D x jstar → Bool,
      clippedBranchMass (pureIndices D x jstar).card (Real.log E)
        (processedLog D z) (processedScale D x jstar) (argumentRadius D) delta) = 1)
    (hrange : ∀ delta : ProcessedIndex D x jstar → Bool,
      0 < clippedBranchMass (pureIndices D x jstar).card (Real.log E)
        (processedLog D z) (processedScale D x jstar) (argumentRadius D) delta →
      emin ≤ (processedFactor D z delta : ℝ) ∧ (processedFactor D z delta : ℝ) ≤ E) :
    allocationMass D z emin E = 1 := by
  rw [allocationMass, ← hpart]
  apply Finset.sum_congr rfl
  intro delta _
  by_cases hpos : 0 < clippedBranchMass (pureIndices D x jstar).card (Real.log E)
      (processedLog D z) (processedScale D x jstar) (argumentRadius D) delta
  · have hr := hrange delta hpos
    have hmem : processedFactor D z delta ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hr.1, (Nat.le_floor_iff hE).mpr hr.2⟩
    rw [if_pos hmem]
  · have hz := le_antisymm (le_of_not_gt hpos) (clipped_branch_nonneg _ _ _ _ _ _)
    simp only [hz, ite_self]

theorem allocatedWeight_eq_of_partition (D : BandData) (x : ℝ) (jstar : ℕ)
    (emin E : ℝ) (u : ℕ)
    (h : ∀ z : D.Lists x jstar, D.listProduct z = groupFreePart (D.groups x) u →
      allocationMass D z emin E = 1) :
    allocatedWeight D x jstar emin E u = D.weight x jstar u := by
  rw [weight_as_list_sum]
  unfold allocatedWeight
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with hz
  · exact h z hz
  · rfl


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.PreCauchyError
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

theorem real_cast_ite (p : Prop) [Decidable p] (r s : ℝ) :
    ((if p then r else s : ℝ) : ℂ) = if p then (r:ℂ) else (s:ℂ) := by
  split_ifs <;> rfl

def truncatedAllocationMass (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (emin E : ℝ) (a : Bool → ℝ → ℂ) : ℂ :=
  ∑ delta : ProcessedIndex D x jstar → Bool,
    if processedFactor D z delta ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊ then
      truncatedBranch (pureIndices D x jstar).card a (L x) (Real.log E)
        (processedLog D z) (processedScale D x jstar) delta
    else 0

def truncatedAllocatedWeight (D : BandData) (x : ℝ) (jstar : ℕ) (emin E : ℝ)
    (a : Bool → ℝ → ℂ) (u : ℕ) : ℂ :=
  (factorialNormalization D x * markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℝ) *
    ∑ z : D.Lists x jstar,
      if D.listProduct z = groupFreePart (D.groups x) u then truncatedAllocationMass D z emin E a else 0

theorem allocationMass_truncation_error (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (emin E eps : ℝ) (a : Bool → ℝ → ℂ)
    (he : (∑ delta : ProcessedIndex D x jstar → Bool,
      ‖(clippedBranchMass (pureIndices D x jstar).card (Real.log E)
        (processedLog D z) (processedScale D x jstar) (argumentRadius D) delta : ℂ)-
        truncatedBranch (pureIndices D x jstar).card a (L x) (Real.log E)
          (processedLog D z) (processedScale D x jstar) delta‖) ≤ eps) :
    ‖(allocationMass D z emin E : ℂ)-truncatedAllocationMass D z emin E a‖ ≤ eps := by
  simp only [allocationMass, truncatedAllocationMass, Complex.ofReal_sum,
    real_cast_ite, Complex.ofReal_zero, ← Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _) (le_trans _ he)
  apply Finset.sum_le_sum
  intro delta _
  split_ifs
  · exact le_rfl
  · simp

set_option maxHeartbeats 800000 in
theorem allocatedWeight_truncation_error (D : BandData) (x : ℝ) (jstar : ℕ)
    (emin E eps : ℝ) (a : Bool → ℝ → ℂ) (u : ℕ)
    (he : ∀ z : D.Lists x jstar,
      ‖(allocationMass D z emin E : ℂ)-truncatedAllocationMass D z emin E a‖ ≤ eps) :
    ‖(allocatedWeight D x jstar emin E u : ℂ)-truncatedAllocatedWeight D x jstar emin E a u‖ ≤
      eps*D.weight x jstar u := by
  have hmark := markWeight_nonneg (D.groups x) D.geometry.q D.geometry.damping.1.le
    (fun _ => D.geometry.ell) u
  have hfac := (factorialNormalization_pos D x).le
  rw [weight_as_list_sum]
  simp only [allocatedWeight, truncatedAllocatedWeight, Complex.ofReal_mul, Complex.ofReal_sum,
    real_cast_ite, Complex.ofReal_zero, ← mul_sub, ← Finset.sum_sub_distrib,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfac, abs_of_nonneg hmark]
  calc
    _ ≤ factorialNormalization D x * markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u *
        ∑ z : D.Lists x jstar,
          ‖(if D.listProduct z = groupFreePart (D.groups x) u then (allocationMass D z emin E : ℂ) else 0)-
            (if D.listProduct z = groupFreePart (D.groups x) u then truncatedAllocationMass D z emin E a else 0)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg hfac hmark)
    _ ≤ factorialNormalization D x * markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u *
        ∑ z : D.Lists x jstar, if D.listProduct z = groupFreePart (D.groups x) u then eps else 0 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hfac hmark)
      apply Finset.sum_le_sum
      intro z _
      split_ifs
      · exact he z
      · simp
    _ = eps*(factorialNormalization D x*markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u*
        ∑ z : D.Lists x jstar, if D.listProduct z = groupFreePart (D.groups x) u then (1:ℝ) else 0) := by
      have hid : (∑ z : D.Lists x jstar,
          if D.listProduct z = groupFreePart (D.groups x) u then eps else 0) =
          eps*∑ z : D.Lists x jstar,
            if D.listProduct z = groupFreePart (D.groups x) u then (1:ℝ) else 0 := by
        simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [hid]
      ring

def truncatedCutoff (f : ℝ → ℂ) (R : ℝ) (x : ℝ) (u : ℕ) : ℂ :=
  ∫ t in {t : ℝ | ‖t‖ ≤ R}, f t*e (t*(Real.log (u:ℝ)-Real.log x))

theorem allocated_cutoff_error (D : BandData) (x : ℝ) (jstar : ℕ)
    (emin E epsa epsf Mf : ℝ) (a : Bool → ℝ → ℂ) (f : ℝ → ℂ)
    (psi : ℝ → ℝ) (u : ℕ) (hea : 0 ≤ epsa) (hef : 0 ≤ epsf) (hMf : 0 ≤ Mf)
    (ha : ‖(allocatedWeight D x jstar emin E u : ℂ)-truncatedAllocatedWeight D x jstar emin E a u‖ ≤
      epsa*D.weight x jstar u)
    (hf : ‖(psi ((u:ℝ)/x) : ℂ)-truncatedCutoff f (L x) x u‖ ≤ epsf)
    (hfmass : ‖truncatedCutoff f (L x) x u‖ ≤ Mf) :
    ‖(allocatedWeight D x jstar emin E u*psi ((u:ℝ)/x) : ℝ)-
      truncatedAllocatedWeight D x jstar emin E a u*truncatedCutoff f (L x) x u‖ ≤
      (epsf+epsa*Mf)*D.weight x jstar u := by
  obtain ⟨hw0, hw⟩ := allocatedWeight_bounds D x jstar emin E u
  have hid : (allocatedWeight D x jstar emin E u*psi ((u:ℝ)/x) : ℝ)-
      truncatedAllocatedWeight D x jstar emin E a u*truncatedCutoff f (L x) x u =
      (allocatedWeight D x jstar emin E u : ℂ)*
        ((psi ((u:ℝ)/x) : ℂ)-truncatedCutoff f (L x) x u)+
      ((allocatedWeight D x jstar emin E u : ℂ)-truncatedAllocatedWeight D x jstar emin E a u)*
        truncatedCutoff f (L x) x u := by push_cast; ring
  rw [hid]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
  have h1 := mul_le_mul hw hf (norm_nonneg _) (band_weight_nonneg D x jstar u)
  have h2 := mul_le_mul ha hfmass (norm_nonneg _) (mul_nonneg hea (band_weight_nonneg D x jstar u))
  calc
    _ ≤ D.weight x jstar u*epsf+(epsa*D.weight x jstar u)*Mf := add_le_add h1 h2
    _ = _ := by ring


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.PreCauchyPairs
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

def pairSum (U V : ℝ) (H alpha beta : ℕ → ℂ) : ℂ :=
  ∑ m ∈ dyad U, ∑ n ∈ dyad V,
    if Odd (m*n) ∧ 1 < m*n then H ((m*n-1)/2)*alpha m*beta n else 0

theorem odd_shift_identity (v : ℕ) (hv : Odd v) (hv1 : 1 < v) :
    0 < (v-1)/2 ∧ 2*((v-1)/2)+1 = v := by
  obtain ⟨k, hk⟩ := hv
  constructor <;> omega

theorem shifted_gate (v e : ℕ) (he : 0 < e) :
    (1 < v ∧ 2*e ∣ v-1) ↔ (Odd v ∧ 1 < v ∧ e ∣ (v-1)/2) := by
  constructor
  · rintro ⟨hv, ⟨k, hk⟩⟩
    rw [mul_assoc] at hk
    have hvodd : Odd v := ⟨e*k, by omega⟩
    refine ⟨hvodd, hv, k, ?_⟩
    omega
  · rintro ⟨hvodd, hv, ⟨k, hk⟩⟩
    refine ⟨hv, k, ?_⟩
    have hid := (odd_shift_identity v hvodd hv).2
    rw [mul_assoc]
    omega

theorem separatedSum_as_pairSum (emin E U V : ℝ) (ae ah alpha beta : ℕ → ℂ)
    (hepos : ∀ e ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊, 0 < e) :
    separatedSum emin E U V ae ah alpha beta =
      pairSum U V (fun u => ∑ e ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊,
        if e ∣ u then ae e*ah (u/e) else 0) alpha beta := by
  unfold separatedSum pairSum
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases ho : Odd (m*n) ∧ 1 < m*n
  · rw [if_pos ho]
    apply Finset.sum_congr rfl
    intro e he
    have hep := hepos e he
    have hg := shifted_gate (m*n) e hep
    have hquot : ((m*n-1)/2)/e = (m*n-1)/(2*e) := Nat.div_div_eq_div_mul _ _ _
    by_cases hd : e ∣ (m*n-1)/2
    · have hgate : 0 < e ∧ 1 < m*n ∧ 2*e ∣ m*n-1 := ⟨hep, (hg.mpr ⟨ho.1, ho.2, hd⟩)⟩
      simp only [if_pos ho, if_pos hd, if_pos hgate, hquot]
      ring
    · have hgate : ¬(0 < e ∧ 1 < m*n ∧ 2*e ∣ m*n-1) :=
        fun h => hd (hg.mp h.2).2.2
      simp only [ite_eq_right hgate, ite_eq_right hd, mul_zero, zero_mul]
  · rw [if_neg ho]
    apply Finset.sum_eq_zero
    intro e he
    have hg := shifted_gate (m*n) e (hepos e he)
    have hgate : ¬(0 < e ∧ 1 < m*n ∧ 2*e ∣ m*n-1) :=
      fun h => ho ⟨(hg.mp h.2).1, h.2.1⟩
    simp [hgate]

theorem sum_shifted_rough_pairs_le (s t : Finset ℕ) (N : ℕ) (R : ℝ) (H : ℕ → ℝ)
    (hH : ∀ u, 0 ≤ H u) :
    (∑ m ∈ s, ∑ n ∈ t,
      if Odd (m*n) ∧ 1 < m*n ∧ rough R m ∧ (m*n-1)/2 ≤ N then H ((m*n-1)/2) else 0) ≤
    ∑ u ∈ Finset.Icc 1 N, (((2*u+1).divisors.filter (rough R)).card : ℝ)*H u := by
  let q := (s ×ˢ t).filter (fun p => Odd (p.1*p.2) ∧ 1 < p.1*p.2 ∧
    rough R p.1 ∧ (p.1*p.2-1)/2 ≤ N)
  have heq : (∑ m ∈ s, ∑ n ∈ t,
      if Odd (m*n) ∧ 1 < m*n ∧ rough R m ∧ (m*n-1)/2 ≤ N then H ((m*n-1)/2) else 0) =
      ∑ p ∈ q, H ((p.1*p.2-1)/2) := by
    simp only [q, Finset.sum_filter, Finset.sum_product]
  have hmap : ∀ p ∈ q, (p.1*p.2-1)/2 ∈ Finset.Icc 1 N := by
    intro p hp
    obtain ⟨_, ho, hv, hr, hn⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(odd_shift_identity _ ho hv).1, hn⟩
  rw [heq, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1*p.2-1)/2)
    hmap (fun p => H ((p.1*p.2-1)/2))]
  apply Finset.sum_le_sum
  intro u hu
  let fiber := q.filter (fun p => (p.1*p.2-1)/2 = u)
  have hproduct (p : ℕ × ℕ) (hp : p ∈ fiber) : p.1*p.2 = 2*u+1 := by
    obtain ⟨hpq, hpu⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, ho, hv, _, _⟩ := Finset.mem_filter.mp hpq
    rw [← hpu]
    exact (odd_shift_identity _ ho hv).2.symm
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (↑fiber : Set (ℕ × ℕ)) := by
    intro p hp p' hp' h
    change p.1 = p'.1 at h
    have hprod := (hproduct p hp).trans (hproduct p' hp').symm
    have hp1 : 0 < p.1 := by
      have h := hproduct p hp
      nlinarith
    apply Prod.ext h
    rw [← h] at hprod
    exact Nat.eq_of_mul_eq_mul_left hp1 hprod
  have hsub : fiber.image Prod.fst ⊆ (2*u+1).divisors.filter (rough R) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hpq, _⟩ := Finset.mem_filter.mp hp
    have hr := (Finset.mem_filter.mp hpq).2.2.2.1
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, hr⟩
    exact ⟨p.2, (hproduct p hp).symm⟩
  have hcard : (fiber.card : ℝ) ≤ ((2*u+1).divisors.filter (rough R)).card := by
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  calc
    _ = (fiber.card : ℝ)*H u := by
      have hf : (∑ p ∈ fiber, H ((p.1*p.2-1)/2)) = ∑ _p ∈ fiber, H u := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      rw [hf]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (hH u)


end Erdos821.P6Off

end
end
