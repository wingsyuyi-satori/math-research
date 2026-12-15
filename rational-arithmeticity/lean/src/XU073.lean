module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU013
public import XU014
public import XU019
public import XU021
public import XU023
public import XU067
public import XU068
public import XU070
public import XUCommon

@[expose] public section

-- Source module Erdos821.P5MarkedEnergy.MellinBox
section
/-! The weighted energy of a finite sum of Mellin-separated box polynomials:
Cauchy--Schwarz in the separation variable and Tonelli. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P5Marked

theorem sq_le_of_forall_amgm {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → x ≤ (l * A + B / l) / 2) : x ^ 2 ≤ A * B := by
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · rw [← hx0]; simp; positivity
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · exfalso
    have hl : 0 < B / x + 1 := by positivity
    have h1 := h _ hl
    rw [← hA0, mul_zero, zero_add] at h1
    have : B / (B / x + 1) / 2 < x := by
      rw [div_div, div_lt_iff₀ (by positivity)]
      have : B / x * x = B := by field_simp
      nlinarith
    linarith
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · exfalso
    have hl : 0 < x / (A + 1) := by positivity
    have h1 := h _ hl
    rw [← hB0, zero_div, add_zero] at h1
    have : x / (A + 1) * A / 2 < x := by
      rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hl : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (by positivity)
  have h1 := h _ hl
  have e1 : Real.sqrt (B / A) * A = Real.sqrt (A * B) := by
    rw [show A * B = (B / A) * A ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hA]
  have e2 : B / Real.sqrt (B / A) = Real.sqrt (A * B) := by
    rw [div_eq_iff hl.ne', show A * B = (B / A) * A ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hA, mul_comm, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
    field_simp
  rw [e1, e2] at h1
  have h2 : x ≤ Real.sqrt (A * B) := by linarith
  calc x ^ 2 ≤ Real.sqrt (A * B) ^ 2 := pow_le_pow_left₀ hx h2 2
    _ = A * B := Real.sq_sqrt (by positivity)

/-- Cauchy--Schwarz against a finite measure `‖f‖`. -/
theorem norm_integral_mul_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : X → ℂ) (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ) (M : ℝ)
    (hgM : ∀ x, ‖g x‖ ≤ M) :
    ‖∫ x, f x * g x ∂μ‖ ^ 2 ≤ (∫ x, ‖f x‖ ∂μ) * ∫ x, ‖f x‖ * ‖g x‖ ^ 2 ∂μ := by
  have hfn := hf.norm
  have hmeas1 : AEStronglyMeasurable (fun x => ‖f x‖ * ‖g x‖) μ :=
    hf.aestronglyMeasurable.norm.mul hg.norm
  have hmeas2 : AEStronglyMeasurable (fun x => ‖f x‖ * ‖g x‖ ^ 2) μ :=
    hf.aestronglyMeasurable.norm.mul (hg.norm.pow 2)
  have hI1 : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := by
    refine (hfn.mul_const M).mono' hmeas1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hgM x) (norm_nonneg _)
  have hI2 : Integrable (fun x => ‖f x‖ * ‖g x‖ ^ 2) μ := by
    refine (hfn.mul_const (M ^ 2)).mono' hmeas2 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hgM x) 2) (norm_nonneg _)
  have hx : ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul]
  apply sq_le_of_forall_amgm (norm_nonneg _) (integral_nonneg fun x => norm_nonneg _)
    (integral_nonneg fun x => by positivity)
  intro l hl
  refine hx.trans ?_
  have hpt : ∀ x, ‖f x‖ * ‖g x‖ ≤ (l * ‖f x‖ + ‖f x‖ * ‖g x‖ ^ 2 / l) / 2 := by
    intro x
    have h0 : 0 ≤ ‖f x‖ * (l - ‖g x‖) ^ 2 / l := by positivity
    have e : (l * ‖f x‖ + ‖f x‖ * ‖g x‖ ^ 2 / l) / 2 - ‖f x‖ * ‖g x‖ =
        ‖f x‖ * (l - ‖g x‖) ^ 2 / l / 2 := by field_simp; ring
    linarith
  calc ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ∫ x, (l * ‖f x‖ + ‖f x‖ * ‖g x‖ ^ 2 / l) / 2 ∂μ :=
        integral_mono hI1 (((hfn.const_mul l).add (hI2.div_const l)).div_const 2) hpt
    _ = (l * ∫ x, ‖f x‖ ∂μ + (∫ x, ‖f x‖ * ‖g x‖ ^ 2 ∂μ) / l) / 2 := by
        rw [integral_div, integral_add (hfn.const_mul l) (hI2.div_const l), integral_const_mul,
          integral_div]

theorem norm_sum_sq_le_card {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- Energy of a finite sum of Mellin-separated box polynomials. -/
theorem mellin_box_energy {ι : Type*} (Rel : Finset ι) (b : (Fin 1 → ℝ) → ℂ)
    (hb : Integrable b) (Pb : ι → ℝ → ℂ) (hPc : ∀ β, Continuous (Pb β)) (Mb : ι → ℝ)
    (hPb : ∀ β t, ‖Pb β t‖ ≤ Mb β)
    (w : ℝ → ℝ) (hw : Integrable w) (hwc : Continuous w) (hwnn : ∀ t, 0 ≤ w t)
    (c R A1 εt : ℝ) (Jm Ja : ι → ℝ) (hJm0 : ∀ β, 0 ≤ Jm β) (hJa0 : ∀ β, 0 ≤ Ja β)
    (hA1 : ∫ ξ, ‖b ξ‖ ≤ A1) (htail : ∫ ξ in {ξ : Fin 1 → ℝ | R < ‖ξ‖}, ‖b ξ‖ ≤ εt)
    (hJm : ∀ β ∈ Rel, ∀ ξ : Fin 1 → ℝ, ‖ξ‖ ≤ R →
      ∫ t, w t * ‖Pb β (t + c + 2 * Real.pi * ξ 0)‖ ^ 2 ≤ Jm β)
    (hJa : ∀ β ∈ Rel, ∀ ξ : Fin 1 → ℝ,
      ∫ t, w t * ‖Pb β (t + c + 2 * Real.pi * ξ 0)‖ ^ 2 ≤ Ja β)
    (D : ℝ → ℂ)
    (hD : ∀ t, D t = ∑ β ∈ Rel, ∫ ξ, b ξ * Pb β (t + c + 2 * Real.pi * ξ 0)) :
    ∫ t, w t * ‖D t‖ ^ 2 ≤ Rel.card * A1 * ∑ β ∈ Rel, (A1 * Jm β + εt * Ja β) := by
  have hA1nn : 0 ≤ A1 := (integral_nonneg fun ξ => norm_nonneg (b ξ)).trans hA1
  -- the integrand on the product
  let arg : ℝ → (Fin 1 → ℝ) → ℝ := fun t ξ => t + c + 2 * Real.pi * ξ 0
  have harg : Continuous (fun z : ℝ × (Fin 1 → ℝ) => arg z.1 z.2) := by
    simp only [arg]; fun_prop
  let F : ι → ℝ → (Fin 1 → ℝ) → ℝ := fun β t ξ => w t * (‖b ξ‖ * ‖Pb β (arg t ξ)‖ ^ 2)
  have hFint : ∀ β, Integrable (Function.uncurry (F β)) (volume.prod volume) := by
    intro β
    have hdom : Integrable (fun z : ℝ × (Fin 1 → ℝ) => (Mb β) ^ 2 * (w z.1 * ‖b z.2‖))
        (volume.prod volume) := (hw.mul_prod hb.norm).const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · have h1 : AEStronglyMeasurable (fun z : ℝ × (Fin 1 → ℝ) => w z.1) (volume.prod volume) :=
        hwc.aestronglyMeasurable.comp_fst
      have h2 : AEStronglyMeasurable (fun z : ℝ × (Fin 1 → ℝ) => ‖b z.2‖) (volume.prod volume) :=
        hb.aestronglyMeasurable.norm.comp_snd
      have h3 : AEStronglyMeasurable (fun z : ℝ × (Fin 1 → ℝ) => ‖Pb β (arg z.1 z.2)‖ ^ 2)
          (volume.prod volume) :=
        (((hPc β).comp harg).norm.pow 2).aestronglyMeasurable
      exact h1.mul (h2.mul h3)
    · simp only [Function.uncurry, F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwnn _) (by positivity))]
      have hP2 : ‖Pb β (arg z.1 z.2)‖ ^ 2 ≤ Mb β ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hPb _ _) 2
      calc w z.1 * (‖b z.2‖ * ‖Pb β (arg z.1 z.2)‖ ^ 2)
          ≤ w z.1 * (‖b z.2‖ * Mb β ^ 2) := by gcongr; exact hwnn _
        _ = Mb β ^ 2 * (w z.1 * ‖b z.2‖) := by ring
  have hFi' : ∀ β, Integrable (fun t => ∫ ξ, F β t ξ) := fun β => (hFint β).integral_prod_left
  -- pointwise bound
  let RHS : ℝ → ℝ := fun t => Rel.card * A1 * ∑ β ∈ Rel, ∫ ξ, F β t ξ
  have hRHSint : Integrable RHS := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro β _
    exact hFi' β
  have hpt : ∀ t, w t * ‖D t‖ ^ 2 ≤ RHS t := by
    intro t
    have hG : ∀ β, ‖∫ ξ, b ξ * Pb β (arg t ξ)‖ ^ 2 ≤ A1 * ∫ ξ, ‖b ξ‖ * ‖Pb β (arg t ξ)‖ ^ 2 := by
      intro β
      have hcs := norm_integral_mul_sq_le b (fun ξ => Pb β (arg t ξ)) hb
        (((hPc β).comp (by simp only [arg]; fun_prop)).aestronglyMeasurable) (Mb β)
        (fun ξ => hPb _ _)
      refine hcs.trans (mul_le_mul_of_nonneg_right hA1 (integral_nonneg fun ξ => by positivity))
    have hDt : ‖D t‖ ^ 2 ≤ Rel.card * ∑ β ∈ Rel, A1 * ∫ ξ, ‖b ξ‖ * ‖Pb β (arg t ξ)‖ ^ 2 := by
      rw [hD t]
      refine (norm_sum_sq_le_card Rel _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun β _ => hG β
    calc w t * ‖D t‖ ^ 2
        ≤ w t * (Rel.card * ∑ β ∈ Rel, A1 * ∫ ξ, ‖b ξ‖ * ‖Pb β (arg t ξ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hDt (hwnn t)
      _ = RHS t := by
          simp only [RHS, F, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro β _
          rw [integral_const_mul]
          ring
  have hint : ∫ t, w t * ‖D t‖ ^ 2 ≤ ∫ t, RHS t :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => mul_nonneg (hwnn t)
      (by positivity)) hRHSint (Filter.Eventually.of_forall hpt)
  refine hint.trans ?_
  simp only [RHS]
  rw [integral_const_mul, integral_finsetSum _ (fun β _ => hFi' β)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro β hβ
  rw [integral_integral_swap (hFint β)]
  -- inner integral in t
  have hinner : ∀ ξ, ∫ t, F β t ξ ≤ Jm β * ‖b ξ‖ +
      Ja β * ({ξ : Fin 1 → ℝ | R < ‖ξ‖}.indicator (fun ξ => ‖b ξ‖) ξ) := by
    intro ξ
    have e : ∫ t, F β t ξ = ‖b ξ‖ * ∫ t, w t * ‖Pb β (arg t ξ)‖ ^ 2 := by
      simp only [F]
      rw [← integral_const_mul]
      congr 1; funext t; ring
    rw [e]
    by_cases hR : ‖ξ‖ ≤ R
    · have := hJm β hβ ξ hR
      have hind : 0 ≤ Ja β * ({ξ : Fin 1 → ℝ | R < ‖ξ‖}.indicator (fun ξ => ‖b ξ‖) ξ) := by
        apply mul_nonneg (hJa0 β)
        simp only [Set.indicator]; split_ifs <;> positivity
      have : ‖b ξ‖ * ∫ t, w t * ‖Pb β (arg t ξ)‖ ^ 2 ≤ Jm β * ‖b ξ‖ := by
        rw [mul_comm (Jm β)]
        exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
      linarith
    · rw [not_le] at hR
      have hmem : ξ ∈ {ξ : Fin 1 → ℝ | R < ‖ξ‖} := hR
      rw [Set.indicator_of_mem hmem]
      have := hJa β hβ ξ
      have : ‖b ξ‖ * ∫ t, w t * ‖Pb β (arg t ξ)‖ ^ 2 ≤ Ja β * ‖b ξ‖ := by
        rw [mul_comm (Ja β)]
        exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
      have : 0 ≤ Jm β * ‖b ξ‖ := mul_nonneg (hJm0 β) (norm_nonneg _)
      linarith
  have hmeasS : MeasurableSet {ξ : Fin 1 → ℝ | R < ‖ξ‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hindint : Integrable ({ξ : Fin 1 → ℝ | R < ‖ξ‖}.indicator (fun ξ => ‖b ξ‖)) :=
    hb.norm.indicator hmeasS
  calc ∫ ξ, ∫ t, F β t ξ
      ≤ ∫ ξ, (Jm β * ‖b ξ‖ + Ja β * ({ξ : Fin 1 → ℝ | R < ‖ξ‖}.indicator (fun ξ => ‖b ξ‖) ξ)) :=
        integral_mono (hFint β).integral_prod_right
          ((hb.norm.const_mul _).add (hindint.const_mul _)) hinner
    _ = Jm β * (∫ ξ, ‖b ξ‖) + Ja β * ∫ ξ, {ξ : Fin 1 → ℝ | R < ‖ξ‖}.indicator (fun ξ => ‖b ξ‖) ξ := by
        rw [integral_add (hb.norm.const_mul _) (hindint.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ Jm β * A1 + Ja β * εt := by
        have htail' := htail
        rw [← integral_indicator hmeasS] at htail'
        exact add_le_add (mul_le_mul_of_nonneg_left hA1 (hJm0 β))
          (mul_le_mul_of_nonneg_left htail' (hJa0 β))
    _ = A1 * Jm β + εt * Ja β := by ring

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.WeightedMean
section
/-! A weighted mean value for Dirichlet polynomials, uniform under shifts,
from the proved mean-square input on unit-scale intervals. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- The quadratic decay weight `(1+|h t|)⁻²`. -/
def wt (h t : ℝ) : ℝ := ((1 + |h * t|) ^ 2)⁻¹

theorem wt_nonneg (h t : ℝ) : 0 ≤ wt h t := by unfold wt; positivity

theorem wt_le_one (h t : ℝ) : wt h t ≤ 1 := by
  unfold wt
  apply inv_le_one_of_one_le₀
  have : 1 ≤ 1 + |h * t| := by linarith [abs_nonneg (h * t)]
  nlinarith

theorem continuous_wt (h : ℝ) : Continuous (wt h) := by
  unfold wt
  apply Continuous.inv₀ (by fun_prop)
  intro t; positivity

theorem wt_le_inv_one_add_sq (h t : ℝ) : wt h t ≤ (1 + (h * t) ^ 2)⁻¹ := by
  unfold wt
  apply inv_anti₀ (by positivity)
  nlinarith [sq_abs (h * t), abs_nonneg (h * t)]

theorem wt_le_of_le_abs (h t d : ℝ) (hd : 0 ≤ d) (hdt : d ≤ |h * t|) :
    wt h t ≤ ((1 + d) ^ 2)⁻¹ := by
  unfold wt
  apply inv_anti₀ (by positivity)
  have : 1 + d ≤ 1 + |h * t| := by linarith
  nlinarith

theorem integrable_inv_one_add_sq_mul {h : ℝ} (hh : h ≠ 0) :
    Integrable (fun t : ℝ => (1 + (h * t) ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.comp_mul_left' hh

theorem integral_inv_one_add_sq_mul {h : ℝ} (hh : 0 < h) :
    ∫ t : ℝ, (1 + (h * t) ^ 2)⁻¹ = Real.pi / h := by
  have := Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) h
  rw [this, integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.mpr hh), smul_eq_mul]
  field_simp

theorem intervalIntegral_inv_one_add_sq_mul {h : ℝ} (hh : 0 < h) (T : ℝ) :
    ∫ t in (-T)..T, (1 + (h * t) ^ 2)⁻¹ = 2 * Real.arctan (h * T) / h := by
  have := intervalIntegral.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹)
    (a := -T) (b := T) hh.ne'
  rw [this, integral_inv_one_add_sq, smul_eq_mul, mul_neg, Real.arctan_neg]
  field_simp
  ring

theorem norm_dp_le_sum (s : Finset ℕ) (g : ℕ → ℂ) (t : ℝ) :
    ‖dp s g t‖ ≤ ∑ n ∈ s, ‖g n‖ := by
  unfold dp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, P5Core.norm_mellin, mul_one]

theorem sum_norm_sq_le_card (s : Finset ℕ) (g : ℕ → ℂ) :
    (∑ n ∈ s, ‖g n‖) ^ 2 ≤ (s.card : ℝ) * sqNorm s g := by
  unfold sqNorm
  exact sq_sum_le_card_mul_sum_sq

theorem sum_inv_succ_sq_le_two (n : ℕ) :
    ∑ m ∈ Finset.range n, (((m : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  have key : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), (((m : ℝ) + 1) ^ 2)⁻¹ ≤
      2 - ((n : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [h1]
      push_cast
      have hstep : (((k : ℝ) + 2) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
        have e : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ = (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
          field_simp; ring
        rw [e]
        exact inv_anti₀ (by positivity) (by nlinarith)
      linarith
  rcases n with _ | n
  · simp
  · have := key n
    have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith

theorem nat_mul_log_nonneg' (N : ℕ) : 0 ≤ (N : ℝ) * Real.log (2 * N) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))

/-- Weighted mean value, uniform in the shift `c`. -/
theorem weighted_mean_value : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (g : ℕ → ℂ) (h c : ℝ), 0 < h →
    Integrable (fun t => wt h t * ‖dp (Finset.Icc 1 N) g (t + c)‖ ^ 2) ∧
    ∫ t, wt h t * ‖dp (Finset.Icc 1 N) g (t + c)‖ ^ 2 ≤
      K * (1 / h + N * Real.log (2 * N)) * sqNorm (Finset.Icc 1 N) g := by
  obtain ⟨KMS, hKMS, hMS⟩ := Erdos821.Classical.blueprint_meanSquares
  refine ⟨4 * KMS + 2, by positivity, ?_⟩
  intro N g h c hh
  set s := Finset.Icc 1 N with hs
  set D : ℝ → ℂ := fun t => dp s g (t + c) with hD
  set M := ∑ n ∈ s, ‖g n‖ with hMdef
  set q := sqNorm s g with hqdef
  have hq : 0 ≤ q := Finset.sum_nonneg (fun _ _ => by positivity)
  have hNlog := nat_mul_log_nonneg' N
  have hDc : Continuous D := (P5Core.continuous_dp s g).comp (continuous_id.add continuous_const)
  have hDle : ∀ t, ‖D t‖ ≤ M := fun t => norm_dp_le_sum s g _
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hM2 : M ^ 2 ≤ N * q := by
    have := sum_norm_sq_le_card s g
    simpa [s, Nat.card_Icc] using this
  set f : ℝ → ℝ := fun t => wt h t * ‖D t‖ ^ 2 with hfdef
  have hfc : Continuous f := (continuous_wt h).mul (hDc.norm.pow 2)
  have hfnn : ∀ t, 0 ≤ f t := fun t => mul_nonneg (wt_nonneg h t) (by positivity)
  have hv : Integrable (fun t : ℝ => (1 + (h * t) ^ 2)⁻¹) := integrable_inv_one_add_sq_mul hh.ne'
  have hfle : ∀ t, f t ≤ M ^ 2 * (1 + (h * t) ^ 2)⁻¹ := by
    intro t
    have h1 := wt_le_inv_one_add_sq h t
    have h2 : ‖D t‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDle t) 2
    have h3 : 0 ≤ (1 + (h * t) ^ 2)⁻¹ := by positivity
    calc f t = wt h t * ‖D t‖ ^ 2 := rfl
      _ ≤ (1 + (h * t) ^ 2)⁻¹ * M ^ 2 :=
          mul_le_mul h1 h2 (by positivity) h3
      _ = _ := mul_comm _ _
  have hfi : Integrable f := by
    refine (hv.const_mul (M ^ 2)).mono' hfc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnn t)]
    exact hfle t
  refine ⟨hfi, ?_⟩
  set n : ℕ := N + 1 with hn
  have hnpos : (0 : ℝ) < n := by positivity
  set T : ℝ := (n : ℝ) / h with hT
  have hT0 : 0 ≤ T := by positivity
  have hhT : h * T = n := by rw [hT]; field_simp
  rw [← integral_add_compl measurableSet_Icc hfi]
  -- tail
  have htail : ∫ t in (Set.Icc (-T) T)ᶜ, f t ≤ 2 * q / h := by
    have h1 : ∫ t in (Set.Icc (-T) T)ᶜ, f t ≤
        ∫ t in (Set.Icc (-T) T)ᶜ, M ^ 2 * (1 + (h * t) ^ 2)⁻¹ :=
      setIntegral_mono hfi.integrableOn (hv.const_mul _).integrableOn hfle
    have h2 : ∫ t in (Set.Icc (-T) T)ᶜ, (1 + (h * t) ^ 2)⁻¹ =
        Real.pi / h - 2 * Real.arctan (h * T) / h := by
      have hsplit := integral_add_compl (measurableSet_Icc (a := -T) (b := T)) hv
      rw [integral_inv_one_add_sq_mul hh] at hsplit
      have hI : ∫ t in Set.Icc (-T) T, (1 + (h * t) ^ 2)⁻¹ = 2 * Real.arctan (h * T) / h := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral_inv_one_add_sq_mul hh]
      linarith
    have h3 : Real.pi / h - 2 * Real.arctan (h * T) / h ≤ 2 / (n * h) := by
      rw [hhT]
      have harc := Real.arctan_inv_of_pos hnpos
      have hle := Real.arctan_le_self (inv_nonneg.mpr hnpos.le)
      have : Real.pi / h - 2 * Real.arctan n / h = 2 * Real.arctan (n : ℝ)⁻¹ / h := by
        rw [harc]; ring
      rw [this]
      calc 2 * Real.arctan (n : ℝ)⁻¹ / h ≤ 2 * (n : ℝ)⁻¹ / h := by gcongr
        _ = 2 / (n * h) := by field_simp
    rw [integral_const_mul, h2] at h1
    have hNn : (N : ℝ) ≤ n := by rw [hn]; push_cast; linarith
    have hpos3 : 0 ≤ Real.pi / h - 2 * Real.arctan (h * T) / h := by
      have := Real.arctan_lt_pi_div_two (h * T)
      have e : Real.pi / h - 2 * Real.arctan (h * T) / h =
          (Real.pi - 2 * Real.arctan (h * T)) / h := by ring
      rw [e]
      apply div_nonneg _ hh.le
      linarith
    have hfrac : (N : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr hNn
    calc ∫ t in (Set.Icc (-T) T)ᶜ, f t ≤ M ^ 2 * (Real.pi / h - 2 * Real.arctan (h * T) / h) := h1
      _ ≤ (N * q) * (2 / (n * h)) := mul_le_mul hM2 h3 hpos3 (by positivity)
      _ = 2 * q / h * (N / n) := by field_simp
      _ ≤ 2 * q / h * 1 := by
          apply mul_le_mul_of_nonneg_left hfrac
          positivity
      _ = 2 * q / h := mul_one _
  -- middle
  set B := KMS * (1 / h + N * Real.log (2 * N)) * q with hBdef
  have hB0 : 0 ≤ B := by positivity
  let a : ℕ → ℝ := fun k => ((k : ℝ) - n) / h
  let d : ℕ → ℕ := fun k => if n ≤ k then k - n else n - 1 - k
  let sk : ℕ → ℝ := fun k => ((1 + (d k : ℝ)) ^ 2)⁻¹
  have hpiece : ∀ k : ℕ, ∫ t in (a k)..(a (k + 1)), f t ≤ sk k * B := by
    intro k
    have hak : a k ≤ a (k + 1) := by
      simp only [a]; apply div_le_div_of_nonneg_right _ hh.le; push_cast; linarith
    have hw : ∀ t ∈ Set.Icc (a k) (a (k + 1)), f t ≤ sk k * ‖D t‖ ^ 2 := by
      intro t ht
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply wt_le_of_le_abs h t _ (Nat.cast_nonneg _)
      simp only [d]
      split_ifs with hk
      · have : ((k : ℝ) - n) ≤ h * t := by
          have := ht.1; simp only [a] at this
          rw [div_le_iff₀ hh] at this; linarith
        rw [Nat.cast_sub hk]
        exact this.trans (le_abs_self _)
      · have hk' : k + 1 ≤ n := by omega
        have : h * t ≤ ((k : ℝ) + 1 - n) := by
          have := ht.2; simp only [a] at this
          rw [le_div_iff₀ hh] at this; push_cast at this; linarith
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have hk'' : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk'
        rw [Nat.cast_one]
        calc (n : ℝ) - 1 - k ≤ -(h * t) := by linarith
          _ ≤ |h * t| := neg_le_abs _
    calc ∫ t in (a k)..(a (k + 1)), f t ≤ ∫ t in (a k)..(a (k + 1)), sk k * ‖D t‖ ^ 2 :=
          intervalIntegral.integral_mono_on hak (hfc.intervalIntegrable _ _)
            ((continuous_const.mul (hDc.norm.pow 2)).intervalIntegrable _ _) hw
      _ = sk k * ∫ t in (a k + c)..(a (k + 1) + c), ‖dp s g t‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          exact intervalIntegral.integral_comp_add_right (fun t => ‖dp s g t‖ ^ 2) c
      _ ≤ sk k * (KMS * ((a (k + 1) + c) - (a k + c) + N * Real.log (2 * N)) * q) :=
          mul_le_mul_of_nonneg_left (hMS N g _ _ (by linarith)).1 (by positivity)
      _ = sk k * B := by
          congr 1
          simp only [hBdef, a]
          congr 2
          push_cast
          field_simp
          ring
  have hsum : ∑ k ∈ Finset.range (n + n), sk k ≤ 4 := by
    rw [Finset.sum_range_add]
    have e1 : ∑ k ∈ Finset.range n, sk k = ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← Finset.sum_range_reflect (fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹) n]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [sk, d, if_neg (show ¬ n ≤ k by omega)]
      ring_nf
    have e2 : ∑ k ∈ Finset.range n, sk (n + k) =
        ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 2)⁻¹ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [sk, d, if_pos (show n ≤ n + k by omega), Nat.add_sub_cancel_left]
      ring_nf
    rw [e1, e2]
    linarith [sum_inv_succ_sq_le_two n]
  have hmid : ∫ t in Set.Icc (-T) T, f t ≤ 4 * B := by
    have ha0 : a 0 = -T := by simp only [a, hT]; push_cast; ring
    have ha2 : a (n + n) = T := by simp only [a, hT]; push_cast; ring
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← ha0, ← ha2, ← intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ => hfc.intervalIntegrable _ _)]
    calc ∑ k ∈ Finset.range (n + n), ∫ t in (a k)..(a (k + 1)), f t
        ≤ ∑ k ∈ Finset.range (n + n), sk k * B := Finset.sum_le_sum fun k _ => hpiece k
      _ = (∑ k ∈ Finset.range (n + n), sk k) * B := by rw [Finset.sum_mul]
      _ ≤ 4 * B := mul_le_mul_of_nonneg_right hsum hB0
  have hfin : 2 * q / h ≤ 2 * (1 / h + N * Real.log (2 * N)) * q := by
    have : 2 * q / h = 2 * (1 / h) * q := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ hq
    linarith
  calc (∫ t in Set.Icc (-T) T, f t) + ∫ t in (Set.Icc (-T) T)ᶜ, f t
      ≤ 4 * B + 2 * q / h := add_le_add hmid htail
    _ ≤ 4 * B + 2 * (1 / h + N * Real.log (2 * N)) * q := by linarith
    _ = (4 * KMS + 2) * (1 / h + N * Real.log (2 * N)) * q := by rw [hBdef]; ring

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.Weights
section
/-! The local-energy weight `(1+|h t|)^(-j)` and the split of its weighted
integral into a medium time range and a weighted tail. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- The weight of `LocalMellinEnergyTask`. -/
def wj (j : ℕ) (h t : ℝ) : ℝ := (1 + |h * t|) ^ (-(j : ℤ))

theorem wj_eq (j : ℕ) (h t : ℝ) : wj j h t = ((1 + |h * t|) ^ j)⁻¹ := by
  unfold wj; rw [zpow_neg, zpow_natCast]

theorem wj_nonneg (j : ℕ) (h t : ℝ) : 0 ≤ wj j h t := by rw [wj_eq]; positivity

theorem wj_le_one (j : ℕ) (h t : ℝ) : wj j h t ≤ 1 := by
  rw [wj_eq]
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by linarith [abs_nonneg (h * t)])

theorem wj_le_wt {j : ℕ} (hj : 2 ≤ j) (h t : ℝ) : wj j h t ≤ wt h t := by
  rw [wj_eq]; unfold wt
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by linarith [abs_nonneg (h * t)]) hj

theorem continuous_wj (j : ℕ) (h : ℝ) : Continuous (wj j h) := by
  have : wj j h = fun t => ((1 + |h * t|) ^ j)⁻¹ := funext (wj_eq j h)
  rw [this]
  apply Continuous.inv₀ (by fun_prop)
  intro t; positivity

theorem integrable_wt {h : ℝ} (hh : h ≠ 0) : Integrable (wt h) := by
  refine (integrable_inv_one_add_sq_mul hh).mono' (continuous_wt h).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wt_nonneg h t)]
  exact wt_le_inv_one_add_sq h t

theorem integrable_wj {j : ℕ} (hj : 2 ≤ j) {h : ℝ} (hh : h ≠ 0) : Integrable (wj j h) := by
  refine (integrable_wt hh).mono' (continuous_wj j h).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wj_nonneg j h t)]
  exact wj_le_wt hj h t

/-- Pointwise: beyond `L/h` the weight gains `(1+L)^(4-j)` against the shifted `wt`. -/
theorem wj_le_shift {j : ℕ} (hj : 4 ≤ j) {h L c t : ℝ} (hh : 0 < h) (hL : 1 ≤ L)
    (hc : |c| ≤ L / h) (ht : L / h < |t|) :
    wj j h t ≤ ((1 + L) ^ (j - 4))⁻¹ * wt h (t + c) := by
  rw [wj_eq]; unfold wt
  have hht : L < |h * t| := by
    rw [abs_mul, abs_of_pos hh]
    rwa [div_lt_iff₀ hh, mul_comm] at ht
  have hhc : |h * c| ≤ L := by
    rw [abs_mul, abs_of_pos hh]
    rwa [le_div_iff₀ hh, mul_comm] at hc
  set u := 1 + |h * t| with hu
  have hu2 : 2 ≤ u := by linarith
  have hshift : 1 + |h * (t + c)| ≤ 2 * u := by
    have : |h * (t + c)| ≤ |h * t| + |h * c| := by rw [mul_add]; exact abs_add_le _ _
    linarith
  have hsplit : u ^ j = u ^ (j - 4) * u ^ 4 := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, mul_inv]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · apply inv_anti₀ (by positivity)
    calc (1 + |h * (t + c)|) ^ 2 ≤ (2 * u) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hshift 2
      _ = 4 * u ^ 2 := by ring
      _ ≤ u ^ 4 := by
          have h4 : 4 ≤ u ^ 2 := by nlinarith
          nlinarith [sq_nonneg u]

/-- Split of the weighted integral of a shifted continuous function. -/
theorem wj_integral_split {j : ℕ} (hj : 4 ≤ j) {h L c : ℝ} (hh : 0 < h) (hL : 1 ≤ L)
    (hc : |c| ≤ L / h) (F : ℝ → ℂ) (hF : Continuous F)
    (hFi : Integrable (fun s => wt h s * ‖F s‖ ^ 2)) :
    ∫ t, wj j h t * ‖F (t + c)‖ ^ 2 ≤
      (∫ s in (-(2 * L / h))..(2 * L / h), ‖F s‖ ^ 2) +
        ((1 + L) ^ (j - 4))⁻¹ * ∫ s, wt h s * ‖F s‖ ^ 2 := by
  have hLh : 0 ≤ L / h := by positivity
  set I := Set.Icc (-(L / h)) (L / h) with hI
  let g1 : ℝ → ℝ := I.indicator (fun t => ‖F (t + c)‖ ^ 2)
  let g2 : ℝ → ℝ := fun t => ((1 + L) ^ (j - 4))⁻¹ * (wt h (t + c) * ‖F (t + c)‖ ^ 2)
  have hFc : Continuous (fun t => ‖F (t + c)‖ ^ 2) := by fun_prop
  have hg1 : Integrable g1 := (hFc.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg2 : Integrable g2 := (hFi.comp_add_right c).const_mul _
  have hpt : ∀ t, wj j h t * ‖F (t + c)‖ ^ 2 ≤ g1 t + g2 t := by
    intro t
    have hg1n : 0 ≤ g1 t := by
      simp only [g1, Set.indicator]; split_ifs <;> positivity
    have hg2n : 0 ≤ g2 t := by
      simp only [g2]; have := wt_nonneg h (t + c); positivity
    by_cases ht : |t| ≤ L / h
    · have hmem : t ∈ I := abs_le.mp ht
      have : g1 t = ‖F (t + c)‖ ^ 2 := Set.indicator_of_mem hmem _
      have hw := wj_le_one j h t
      have : wj j h t * ‖F (t + c)‖ ^ 2 ≤ ‖F (t + c)‖ ^ 2 := by
        have := sq_nonneg ‖F (t + c)‖
        nlinarith [wj_nonneg j h t]
      linarith
    · rw [not_le] at ht
      have hw := wj_le_shift hj hh hL hc ht
      have : wj j h t * ‖F (t + c)‖ ^ 2 ≤ g2 t := by
        simp only [g2]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hw (by positivity)
      linarith
  have hmono : ∫ t, wj j h t * ‖F (t + c)‖ ^ 2 ≤ ∫ t, (g1 t + g2 t) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
      mul_nonneg (wj_nonneg j h t) (by positivity)) (hg1.add hg2)
      (Filter.Eventually.of_forall hpt)
  rw [integral_add hg1 hg2] at hmono
  refine hmono.trans (add_le_add ?_ ?_)
  · simp only [g1]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right (fun s => ‖F s‖ ^ 2) c]
    have hcabs := abs_le.mp hc
    have h2L : 2 * L / h = L / h + L / h := by ring
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall fun s => by positivity
    · exact (hF.norm.pow 2).intervalIntegrable _ _
  · simp only [g2]
    rw [integral_const_mul]
    apply le_of_eq
    congr 1
    exact integral_add_right_eq_self (fun s => wt h s * ‖F s‖ ^ 2) c

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.MarkRemoval
section
/-! Removal of one designated small mark (paper eq. small-mark-removal).
Removing the designated slot of a small group is a bijection of ordered lists,
exact for every `n`; the residual list sum is a function of the cofactor alone
away from square multiples of the removed prime. -/

noncomputable section
open scoped BigOperators
open Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic

variable {G : PrimeGroups} {t : Fin G.size → ℕ} {gs : Fin G.size}

/-- Residual admissibility: every slot except the designated one divides `k`. -/
def admR (G : PrimeGroups) (t : Fin G.size → ℕ) (gs : Fin G.size) (ls : Fin (t gs))
    (k : ℕ) (z : Tuple G t) : Prop :=
  (∀ g, Function.Injective (z g)) ∧ (∀ g, g ≠ gs → ∀ j, (z g j).val ∣ k) ∧
    (∀ j, j ≠ ls → (z gs j).val ∣ k)

/-- The residual list sum with the designated slot fixed to `p`. -/
def Wpre (G : PrimeGroups) (t : Fin G.size → ℕ) (gs : Fin G.size) (ls : Fin (t gs))
    (b : Tuple G t → ℂ) (k : ℕ) (p : Label G gs) : ℂ :=
  ∑ z, if z gs ls = p ∧ admR G t gs ls k z then b z else 0

theorem label_prime {g : Fin G.size} (p : Label G g) : p.val.Prime := G.prime g p.val p.2

theorem label_ne_of_ne_group {g h : Fin G.size} (hgh : g ≠ h) (p : Label G g) (q : Label G h) :
    p.val ≠ q.val := by
  intro heq
  have := Finset.disjoint_left.mp (G.disjoint g h hgh) p.2
  exact this (heq ▸ q.2)

theorem prime_dvd_div_of_ne {q p n : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≠ p)
    (hpn : p ∣ n) (hqn : q ∣ n) : q ∣ n / p := by
  obtain ⟨m, rfl⟩ := hpn
  rw [Nat.mul_div_cancel_left _ hp.pos]
  rcases (Nat.Prime.dvd_mul hq).mp hqn with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h) hqp
  · exact h

theorem adm_iff_admR (ls : Fin (t gs)) (n : ℕ) (z : Tuple G t) :
    admissibleMarks G t n z ↔ ((z gs ls).val ∣ n ∧ admR G t gs ls (n / (z gs ls).val) z) := by
  constructor
  · intro hz
    have hp := hz gs
    refine ⟨hp.2 ls, fun g => (hz g).1, ?_, ?_⟩
    · intro g hg j
      exact prime_dvd_div_of_ne (label_prime _) (label_prime _)
        (label_ne_of_ne_group hg _ _) (hp.2 ls) ((hz g).2 j)
    · intro j hj
      have hne : (z gs j).val ≠ (z gs ls).val := fun h => hj (hp.1 (Subtype.ext h))
      exact prime_dvd_div_of_ne (label_prime _) (label_prime _) hne (hp.2 ls) (hp.2 j)
  · rintro ⟨hpn, hinj, hother, hgs⟩
    have hdiv : n / (z gs ls).val ∣ n := Nat.div_dvd_of_dvd hpn
    intro g
    refine ⟨hinj g, fun j => ?_⟩
    by_cases hg : g = gs
    · subst hg
      by_cases hj : j = ls
      · subst hj; exact hpn
      · exact (hgs j hj).trans hdiv
    · exact (hother g hg j).trans hdiv

/-- Exact removal of the designated slot, for every `n`. -/
theorem marks_sum_removal (ls : Fin (t gs)) (b : Tuple G t → ℂ) (n : ℕ) :
    (∑ z, if admissibleMarks G t n z then b z else 0) =
      ∑ p : Label G gs, if p.val ∣ n then Wpre G t gs ls b (n / p.val) p else 0 := by
  unfold Wpre
  have : ∀ p : Label G gs, (if p.val ∣ n then
      ∑ z, (if z gs ls = p ∧ admR G t gs ls (n / p.val) z then b z else 0) else 0) =
      ∑ z, if z gs ls = p ∧ (p.val ∣ n ∧ admR G t gs ls (n / p.val) z) then b z else 0 := by
    intro p
    split_ifs with h
    · apply Finset.sum_congr rfl; intro z _
      simp only [h, true_and]
    · symm; apply Finset.sum_eq_zero; intro z _
      simp only [h, false_and, and_false, if_false]
  simp_rw [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (z gs ls)]
  · simp only [true_and]
    exact if_congr (adm_iff_admR ls n z) rfl rfl
  · intro p _ hp
    simp only [Ne.symm hp, false_and, if_false]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Changing the removed prime -/

/-- Replace the designated slot by `p`. -/
def swapS (ls : Fin (t gs)) (z : Tuple G t) (p : Label G gs) : Tuple G t :=
  Function.update z gs (Function.update (z gs) ls p)

theorem swapS_self (ls : Fin (t gs)) (z : Tuple G t) (p : Label G gs) :
    swapS ls z p gs ls = p := by
  simp [swapS]

theorem swapS_gs_ne (ls : Fin (t gs)) (z : Tuple G t) (p : Label G gs) {j : Fin (t gs)}
    (hj : j ≠ ls) : swapS ls z p gs j = z gs j := by
  simp [swapS, Function.update_of_ne hj]

theorem swapS_ne (ls : Fin (t gs)) (z : Tuple G t) (p : Label G gs) {g : Fin G.size}
    (hg : g ≠ gs) : swapS ls z p g = z g := by
  simp [swapS, Function.update_of_ne hg]

theorem swapS_swapS (ls : Fin (t gs)) (z : Tuple G t) (p : Label G gs) :
    swapS ls (swapS ls z p) (z gs ls) = z := by
  funext g
  by_cases hg : g = gs
  · subst hg
    funext j
    by_cases hj : j = ls
    · subst hj; rw [swapS_self]
    · rw [swapS_gs_ne ls _ _ hj, swapS_gs_ne ls _ _ hj]
  · rw [swapS_ne ls _ _ hg, swapS_ne ls _ _ hg]

theorem admR_swapS (ls : Fin (t gs)) (k : ℕ) (z : Tuple G t) (p : Label G gs)
    (hz : admR G t gs ls k z) (hp : ¬ p.val ∣ k) : admR G t gs ls k (swapS ls z p) := by
  obtain ⟨hinj, hother, hgs⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · intro g
    by_cases hg : g = gs
    · subst hg
      intro j1 j2 h12
      by_cases h1 : j1 = ls <;> by_cases h2 : j2 = ls
      · rw [h1, h2]
      · exfalso
        rw [h1, swapS_self, swapS_gs_ne ls _ _ h2] at h12
        exact hp (h12 ▸ hgs j2 h2)
      · exfalso
        rw [h2, swapS_self, swapS_gs_ne ls _ _ h1] at h12
        exact hp (h12 ▸ hgs j1 h1)
      · rw [swapS_gs_ne ls _ _ h1, swapS_gs_ne ls _ _ h2] at h12
        exact hinj _ h12
    · rw [swapS_ne ls _ _ hg]; exact hinj g
  · intro g hg j
    rw [swapS_ne ls _ _ hg]; exact hother g hg j
  · intro j hj
    rw [swapS_gs_ne ls _ _ hj]; exact hgs j hj

/-- With mark weights independent of small labels, the residual sum does not depend on
which removed prime (not dividing the cofactor) is used. -/
theorem Wpre_congr (ls : Fin (t gs)) (hgs : gs ∈ G.small) (b : Tuple G t → ℂ)
    (hb : ∀ z z' : Tuple G t, (∀ g, g ∈ G.big → z g = z' g) → b z = b z')
    (k : ℕ) (p p' : Label G gs) (hp : ¬ p.val ∣ k) (hp' : ¬ p'.val ∣ k) :
    Wpre G t gs ls b k p = Wpre G t gs ls b k p' := by
  unfold Wpre
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hgsbig : gs ∉ G.big := by simp [PrimeGroups.big, hgs]
  have hbs : ∀ z q, b (swapS ls z q) = b z := by
    intro z q
    apply hb
    intro g hg
    have : g ≠ gs := fun h => hgsbig (h ▸ hg)
    rw [swapS_ne ls _ _ this]
  apply Finset.sum_nbij' (fun z => swapS ls z p') (fun z => swapS ls z p)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨swapS_self ls z p', admR_swapS ls k z p' hz.2 hp'⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨swapS_self ls z p, admR_swapS ls k z p hz.2 hp⟩
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have := swapS_swapS ls z p'
    rw [hz.1] at this
    exact this
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have := swapS_swapS ls z p
    rw [hz.1] at this
    exact this
  · intro z _
    exact (hbs z p').symm

/-! ### The residual mark function -/

theorem dvd_mul_iff_of_prime_ne {q p m : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≠ p) :
    q ∣ p * m ↔ q ∣ m := by
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h) hqp
    · exact h
  · intro h; exact dvd_mul_of_dvd_right h p

/-- Removing a prime dividing `n` exactly once lowers `ω` by one. -/
theorem omega_mul_label (p : Label G gs) (m : ℕ) (hp : ¬ p.val ∣ m) :
    omega G (p.val * m) = omega G m + 1 := by
  unfold omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ gs),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ gs)]
  have hrest : ∑ g ∈ Finset.univ.erase gs, omegaGroup G g (p.val * m) =
      ∑ g ∈ Finset.univ.erase gs, omegaGroup G g m := by
    apply Finset.sum_congr rfl
    intro g hg
    have hg' : g ≠ gs := Finset.ne_of_mem_erase hg
    unfold omegaGroup
    congr 1
    apply Finset.filter_congr
    intro q hq
    exact dvd_mul_iff_of_prime_ne (G.prime g q hq) (label_prime p)
      (label_ne_of_ne_group hg' ⟨q, hq⟩ p)
  have hgs : omegaGroup G gs (p.val * m) = omegaGroup G gs m + 1 := by
    unfold omegaGroup
    have : (G.primes gs).filter (fun q => q ∣ p.val * m) =
        insert p.val ((G.primes gs).filter (fun q => q ∣ m)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hdvd⟩
        by_cases hqp : q = p.val
        · left; exact hqp
        · right; exact ⟨hq, (dvd_mul_iff_of_prime_ne (G.prime gs q hq) (label_prime p) hqp).mp hdvd⟩
      · rintro (rfl | ⟨hq, hdvd⟩)
        · exact ⟨p.2, dvd_mul_right _ _⟩
        · exact ⟨hq, dvd_mul_of_dvd_right hdvd _⟩
    rw [this, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, not_and]
    intro _; exact hp
  rw [hrest, hgs]
  ring

/-- The residual mark function of the cofactor. -/
def Wres (G : PrimeGroups) (t : Fin G.size → ℕ) (gs : Fin G.size) (ls : Fin (t gs))
    (q : ℝ) (b : Tuple G t → ℂ) (k : ℕ) : ℂ :=
  if h : ∃ p : Label G gs, ¬ p.val ∣ k then
    ((q ^ ((omega G k : ℤ) + 1 - ∑ g, (t g : ℤ)) * (∏ g, (mass G g)⁻¹ ^ t g) * mass G gs : ℝ) : ℂ) *
      Wpre G t gs ls b k (Classical.choose h)
  else 0

/-- The mark weight as a sum over the removed prime, exact for every `n`. -/
theorem weightedMarks_eq_removal (ls : Fin (t gs)) (q : ℝ) (b : Tuple G t → ℂ) (n : ℕ) :
    weightedMarks G q t b n = ∑ p : Label G gs, if p.val ∣ n then
      ((q ^ ((omega G n : ℤ) - ∑ g, (t g : ℤ)) * ∏ g, (mass G g)⁻¹ ^ t g : ℝ) : ℂ) *
        Wpre G t gs ls b (n / p.val) p else 0 := by
  unfold weightedMarks
  rw [marks_sum_removal ls b n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

/-- Away from square multiples of the removed prime, the term is the residual function. -/
theorem removal_term_eq (ls : Fin (t gs)) (hgs : gs ∈ G.small) (q : ℝ) (hq : 0 < q)
    (b : Tuple G t → ℂ) (hb : ∀ z z' : Tuple G t, (∀ g, g ∈ G.big → z g = z' g) → b z = b z')
    (hmass : 0 < mass G gs) (p : Label G gs) (m : ℕ) (hp : ¬ p.val ∣ m) :
    ((q ^ ((omega G (p.val * m) : ℤ) - ∑ g, (t g : ℤ)) * ∏ g, (mass G g)⁻¹ ^ t g : ℝ) : ℂ) *
        Wpre G t gs ls b m p = ((mass G gs)⁻¹ : ℝ) * Wres G t gs ls q b m := by
  have h : ∃ p : Label G gs, ¬ p.val ∣ m := ⟨p, hp⟩
  unfold Wres
  rw [dif_pos h, Wpre_congr ls hgs b hb m (Classical.choose h) p (Classical.choose_spec h) hp,
    omega_mul_label p m hp]
  rw [← mul_assoc]
  congr 1
  have hm : (mass G gs : ℂ) ≠ 0 := by exact_mod_cast hmass.ne'
  push_cast
  rw [mul_comm ((mass G gs : ℂ))⁻¹, mul_inv_cancel_right₀ hm]

/-! ### Invariance under group-free factors and the sup bound -/

theorem label_dvd_mul_groupFree_iff {g : Fin G.size} (p : Label G g) {e k : ℕ}
    (he : S56Core.GroupFree G e) : p.val ∣ e * k ↔ p.val ∣ k := by
  have hpg : p.val ∈ S56Core.groupPrimes G := Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, p.2⟩
  constructor
  · intro h
    exact ((label_prime p).dvd_mul.mp h).resolve_left (he p.val hpg)
  · intro h; exact dvd_mul_of_dvd_right h e

theorem omega_mul_groupFree {e k : ℕ} (he : S56Core.GroupFree G e) : omega G (e * k) = omega G k := by
  unfold omega
  exact Finset.sum_congr rfl fun g _ => S56Core.omegaGroup_mul G e k he g

theorem admR_mul_groupFree (ls : Fin (t gs)) {e k : ℕ} (he : S56Core.GroupFree G e) (z : Tuple G t) :
    admR G t gs ls (e * k) z ↔ admR G t gs ls k z := by
  unfold admR
  simp only [label_dvd_mul_groupFree_iff _ he]

theorem Wpre_mul_groupFree (ls : Fin (t gs)) (b : Tuple G t → ℂ) {e k : ℕ}
    (he : S56Core.GroupFree G e) (p : Label G gs) :
    Wpre G t gs ls b (e * k) p = Wpre G t gs ls b k p := by
  unfold Wpre
  simp only [admR_mul_groupFree ls he]

theorem Wres_mul_groupFree (ls : Fin (t gs)) (hgs : gs ∈ G.small) (q : ℝ) (b : Tuple G t → ℂ)
    (hb : ∀ z z' : Tuple G t, (∀ g, g ∈ G.big → z g = z' g) → b z = b z')
    {e k : ℕ} (he : S56Core.GroupFree G e) :
    Wres G t gs ls q b (e * k) = Wres G t gs ls q b k := by
  unfold Wres
  have hiff : (∃ p : Label G gs, ¬ p.val ∣ e * k) ↔ (∃ p : Label G gs, ¬ p.val ∣ k) := by
    simp only [label_dvd_mul_groupFree_iff _ he]
  by_cases h : ∃ p : Label G gs, ¬ p.val ∣ k
  · have h1 : ∃ p : Label G gs, ¬ p.val ∣ e * k := hiff.mpr h
    rw [dif_pos h1, dif_pos h, omega_mul_groupFree he, Wpre_mul_groupFree ls b he]
    congr 1
    apply Wpre_congr ls hgs b hb
    · have := Classical.choose_spec h1
      rwa [label_dvd_mul_groupFree_iff _ he] at this
    · exact Classical.choose_spec h
  · have h1 : ¬ ∃ p : Label G gs, ¬ p.val ∣ e * k := fun h' => h (hiff.mp h')
    rw [dif_neg h1, dif_neg h]

/-- The residual function is bounded by the marked sup bound. -/
theorem norm_Wres_le (P : Geometry) (tmax : ℕ) : ∃ C : ℝ, ∀ᶠ x in Filter.atTop,
    ∀ G : PrimeGroups, Admissible P x G →
      ∀ (t : Fin G.size → ℕ) (gs : Fin G.size) (ls : Fin (t gs)) (b : Tuple G t → ℂ),
        (∀ g, t g ≤ tmax) → (∀ z, ‖b z‖ ≤ 1) →
        ∀ k, ‖Wres G t gs ls P.q b k‖ ≤ mass G gs * L x ^ C := by
  obtain ⟨C, hC⟩ := mark_sup P tmax
  refine ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  intro G hG t gs ls b htm hb1 k
  have hmass : 0 < mass G gs := P.positive.2.2.1.trans_le (hG.2.2.1 gs).1
  have hq : 0 < P.q := P.damping.1
  have hLC : 0 ≤ L x ^ C := by
    have := hx G hG t (fun _ => 1) 1 htm zero_le_one (fun _ => by simp) 0
    exact (norm_nonneg _).trans (by simpa using this)
  unfold Wres
  by_cases h : ∃ p : Label G gs, ¬ p.val ∣ k
  · rw [dif_pos h]
    set p := Classical.choose h with hpdef
    have hp : ¬ p.val ∣ k := Classical.choose_spec h
    set A := (Finset.univ : Finset (Tuple G t)).filter
      (fun z => z gs ls = p ∧ admR G t gs ls k z) with hA
    set A' := (Finset.univ : Finset (Tuple G t)).filter
      (fun z => admissibleMarks G t (p.val * k) z) with hA'
    have hWpre : ‖Wpre G t gs ls b k p‖ ≤ A.card := by
      unfold Wpre
      rw [← Finset.sum_filter]
      calc ‖∑ z ∈ A, b z‖ ≤ ∑ z ∈ A, ‖b z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ A, (1 : ℝ) := Finset.sum_le_sum fun z _ => hb1 z
        _ = A.card := by simp
    have hAA : A.card ≤ A'.card := by
      apply Finset.card_le_card
      intro z hz
      simp only [hA, hA', Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [adm_iff_admR ls, hz.1]
      refine ⟨dvd_mul_right _ _, ?_⟩
      rw [Nat.mul_div_cancel_left _ (label_prime p).pos]
      exact hz.2
    have hwm := hx G hG t (fun _ => 1) 1 htm zero_le_one (fun _ => by simp) (p.val * k)
    have hwmeq : weightedMarks G P.q t (fun _ => 1) (p.val * k) =
        ((P.q ^ ((omega G k : ℤ) + 1 - ∑ g, (t g : ℤ)) * ∏ g, (mass G g)⁻¹ ^ t g : ℝ) : ℂ) *
          (A'.card : ℂ) := by
      unfold weightedMarks
      rw [omega_mul_label p k hp]
      congr 1
      rw [Finset.sum_boole]
    rw [hwmeq, one_mul] at hwm
    have hcoef : 0 ≤ P.q ^ ((omega G k : ℤ) + 1 - ∑ g, (t g : ℤ)) * ∏ g, (mass G g)⁻¹ ^ t g := by
      apply mul_nonneg (zpow_nonneg hq.le _)
      exact Finset.prod_nonneg fun g _ => pow_nonneg (inv_nonneg.mpr
        (P.positive.2.2.1.le.trans (hG.2.2.1 g).1)) _
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hcoef] at hwm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcoef hmass.le)]
    calc (P.q ^ ((omega G k : ℤ) + 1 - ∑ g, (t g : ℤ)) * ∏ g, (mass G g)⁻¹ ^ t g) * mass G gs *
          ‖Wpre G t gs ls b k p‖
        ≤ (P.q ^ ((omega G k : ℤ) + 1 - ∑ g, (t g : ℤ)) * ∏ g, (mass G g)⁻¹ ^ t g) * mass G gs *
          A'.card := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hcoef hmass.le)
          exact hWpre.trans (by exact_mod_cast hAA)
      _ = mass G gs * ((P.q ^ ((omega G k : ℤ) + 1 - ∑ g, (t g : ℤ)) *
          ∏ g, (mass G g)⁻¹ ^ t g) * A'.card) := by ring
      _ ≤ mass G gs * L x ^ C := mul_le_mul_of_nonneg_left hwm hmass.le
  · rw [dif_neg h, norm_zero]
    exact mul_nonneg hmass.le hLC

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.Factorization
section
/-! The full integer factorization `w = m p_s p r` of a marked endpoint (paper
§4, four-factor endpoint): the endpoint times the residual mark sum is a
four-fold Dirichlet convolution. -/

noncomputable section
open scoped BigOperators
open Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- Three-fold convolution with variables in `[1, N]`. -/
def tri (f1 f3 f4 : ℕ → ℂ) (N k : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 N,
    if m * p * r = k then f1 m * f3 p * f4 r else 0

/-- Four-fold convolution with variables in `[1, N]`. -/
def quad (f1 f2 f3 f4 : ℕ → ℂ) (N n : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 N,
    if m * s * p * r = n then f1 m * f2 s * f3 p * f4 r else 0

theorem quad_eq_sum_tri (f1 f2 f3 f4 : ℕ → ℂ) (N n : ℕ) :
    quad f1 f2 f3 f4 N n =
      ∑ s ∈ Finset.Icc 1 N, f2 s * (if s ∣ n then tri f1 f3 f4 N (n / s) else 0) := by
  unfold quad tri
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  split_ifs with hsn
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    obtain ⟨c, rfl⟩ := hsn
    rw [Nat.mul_div_cancel_left _ (by omega)]
    have hiff : m * s * p * r = s * c ↔ m * p * r = c := by
      constructor
      · intro h
        apply Nat.eq_of_mul_eq_mul_left (show 0 < s by omega)
        rw [← h]; ring
      · intro h; rw [← h]; ring
    by_cases h : m * p * r = c
    · rw [if_pos (hiff.mpr h), if_pos h]; ring
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
  · rw [mul_zero]
    apply Finset.sum_eq_zero; intro m _
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro r _
    rw [if_neg]
    intro h
    exact hsn ⟨m * p * r, by rw [← h]; ring⟩

/-! ### Group-part facts -/

theorem groupFree_of_dvd {G : PrimeGroups} {d n : ℕ} (hn : S56Core.GroupFree G n) (hd : d ∣ n) :
    S56Core.GroupFree G d := fun p hp hpd => hn p hp (hpd.trans hd)

theorem groupPart_primeFactors (G : PrimeGroups) (n : ℕ) :
    (S56Core.groupPart G n).primeFactors ⊆ Finset.univ.biUnion G.primes := by
  unfold S56Core.groupPart
  apply P5Core.primeFactors_prod_supported
  · intro p hp
    exact pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1) _
  · intro p hp q hq
    have hp' := (Finset.mem_inter.mp hp)
    have hqp : q = p := by
      have hqprime := Nat.prime_of_mem_primeFactors hq
      have hqdvd := Nat.dvd_of_mem_primeFactors hq
      exact (Nat.prime_dvd_prime_iff_eq hqprime (Nat.prime_of_mem_primeFactors hp'.1)).mp
        (hqprime.dvd_of_dvd_pow hqdvd)
    rw [hqp]; exact hp'.2

theorem groupFreePart_groupPart_mul (G : PrimeGroups) (n r : ℕ) :
    groupFreePart G (S56Core.groupPart G n * r) = groupFreePart G r :=
  P5Core.groupFreePart_mul_supported G _ r (S56Core.groupPart_pos G n).ne'
    (groupPart_primeFactors G n)

/-! ### Endpoint coefficient functions -/

/-- The `m` coefficient. -/
def A0 (E : Endpoint) (m : ℕ) : ℂ :=
  E.alpha m * E.chi (m : ZMod E.modulus) * Blueprint.Analytic.mellin m E.sigma₀

/-- The rough long-factor coefficient. -/
def P0 (E : Endpoint) (x : ℝ) (p : ℕ) : ℂ :=
  if E.lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ E.hi ∧ rough (W x) p then Blueprint.Analytic.mellin p E.sigma₁ else 0

theorem endpoint_eq_triples (G : PrimeGroups) (x : ℝ) (E : Endpoint) (n : ℕ) :
    endpoint G x E n = ∑ u ∈ P5Core.factorTriples (groupFreePart G n),
      A0 E u.1 * P0 E x u.2.1 * E.residual u.2.2 := by
  rw [P5Core.endpoint_factorization]
  apply Finset.sum_congr rfl
  intro u _
  unfold A0 P0
  split_ifs <;> ring

theorem endpoint_mul_supported (G : PrimeGroups) (x : ℝ) (E : Endpoint) (D n : ℕ) (hD : D ≠ 0)
    (hprime : D.primeFactors ⊆ Finset.univ.biUnion G.primes) :
    endpoint G x E (D * n) = endpoint G x E n := by
  unfold endpoint
  rw [P5Core.groupFreePart_mul_supported G D n hD hprime]

/-- The three-fold identity: endpoint times an invariant residual function. -/
theorem endpoint_mul_eq_tri (G : PrimeGroups) (x : ℝ) (E : Endpoint) (Wr : ℕ → ℂ)
    (hfree : ∀ m, rough (W x) m → S56Core.GroupFree G m)
    (hαrough : ∀ m, E.alpha m ≠ 0 → rough (W x) m)
    (hinv : ∀ e k, S56Core.GroupFree G e → Wr (e * k) = Wr k)
    (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    endpoint G x E k * Wr k =
      tri (A0 E) (P0 E x) (fun r => E.residual (groupFreePart G r) * Wr r) N k := by
  set R0 : ℕ → ℂ := fun r => E.residual (groupFreePart G r) * Wr r with hR0
  have hA0 : ∀ m, A0 E m ≠ 0 → S56Core.GroupFree G m := by
    intro m hm
    apply hfree
    apply hαrough
    intro h; apply hm; simp [A0, h]
  have hP0 : ∀ p, P0 E x p ≠ 0 → S56Core.GroupFree G p := by
    intro p hp
    apply hfree
    unfold P0 at hp
    split_ifs at hp with h
    · exact h.2.2
    · exact absurd rfl hp
  rw [endpoint_eq_triples, Finset.sum_mul]
  set gk := groupFreePart G k with hgk
  set pk := S56Core.groupPart G k with hpk
  have hkfac : pk * gk = k := S56Core.groupPart_mul_freePart G k (by omega)
  have hgkpos : 0 < gk := S56Core.groupFreePart_pos G k
  have hpkpos : 0 < pk := S56Core.groupPart_pos G k
  have hgkfree : S56Core.GroupFree G gk := S56Core.groupFreePart_groupFree G k
  -- the right side as a sum over filtered triples
  have hrhs : tri (A0 E) (P0 E x) R0 N k = ∑ v ∈ ((Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ
      Finset.Icc 1 N)).filter (fun v : ℕ × ℕ × ℕ => v.1 * v.2.1 * v.2.2 = k)),
      A0 E v.1 * P0 E x v.2.1 * R0 v.2.2 := by
    unfold tri
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.sum_product]
  rw [hrhs]
  apply Finset.sum_bij_ne_zero (fun u _ _ => (u.1, u.2.1, k / (u.1 * u.2.1)))
  · intro u hu hne
    obtain ⟨hm, hp, hr, hprod⟩ := P5Core.factorTriples_info gk u hu
    have hkdiv : k = u.1 * u.2.1 * (u.2.2 * pk) := by rw [← hkfac, ← hprod]; ring
    have hq : k / (u.1 * u.2.1) = u.2.2 * pk := by
      rw [hkdiv]; exact Nat.mul_div_cancel_left _ (by positivity)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    rw [hq]
    have hle : u.2.2 * pk ≤ k := by
      rw [hkdiv]; apply Nat.le_mul_of_pos_left; positivity
    refine ⟨⟨⟨hm, ?_⟩, ⟨hp, ?_⟩, ⟨Nat.mul_pos hr hpkpos, hle.trans hkN⟩⟩, by rw [← hkdiv]⟩
    · have : u.1 ≤ k := by
        calc u.1 ≤ u.1 * (u.2.1 * (u.2.2 * pk)) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = k := by rw [hkdiv]; ring
      omega
    · have : u.2.1 ≤ k := by
        calc u.2.1 ≤ u.1 * u.2.1 := Nat.le_mul_of_pos_left _ hm
          _ ≤ u.1 * u.2.1 * (u.2.2 * pk) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = k := hkdiv.symm
      omega
  · intro u hu _ u' hu' _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2, _⟩ := heq
    obtain ⟨hm, hp, _, hprod⟩ := P5Core.factorTriples_info gk u hu
    obtain ⟨_, _, _, hprod'⟩ := P5Core.factorTriples_info gk u' hu'
    have h3 : u.2.2 = u'.2.2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < u.1 * u.2.1 by positivity)
      rw [hprod, h1, h2, hprod']
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro v hv hne
    obtain ⟨⟨⟨hv1, _⟩, ⟨hv2, _⟩, ⟨hv3, _⟩⟩, hvprod⟩ := by
      simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] using hv
    have hA : A0 E v.1 ≠ 0 := fun h => hne (by rw [h]; ring)
    have hP : P0 E x v.2.1 ≠ 0 := fun h => hne (by rw [h]; ring)
    have hf1 := hA0 _ hA
    have hf2 := hP0 _ hP
    have hgk' : gk = v.1 * v.2.1 * groupFreePart G v.2.2 := by
      rw [hgk, ← hvprod, mul_assoc, S56Core.groupFreePart_mul G _ _ (by omega) (by positivity) hf1,
        S56Core.groupFreePart_mul G _ _ (by omega) (by omega) hf2, mul_assoc]
    have hWk : Wr k = Wr v.2.2 := by
      rw [← hvprod, mul_assoc, hinv _ _ hf1, hinv _ _ hf2]
    have hgpos := S56Core.groupFreePart_pos G v.2.2
    refine ⟨(v.1, v.2.1, groupFreePart G v.2.2), ?_, ?_, ?_⟩
    · unfold P5Core.factorTriples
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv1, ?_⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv2, ?_⟩, Finset.mem_Icc.mpr ⟨hgpos, ?_⟩⟩⟩,
        hgk'.symm⟩
      · rw [hgk', mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
      · rw [hgk']
        calc v.2.1 ≤ v.1 * v.2.1 := Nat.le_mul_of_pos_left _ hv1
          _ ≤ _ := Nat.le_mul_of_pos_right _ hgpos
      · rw [hgk']; exact Nat.le_mul_of_pos_left _ (by positivity)
    · simp only
      rw [hWk]
      simpa [hR0, mul_assoc] using hne
    · have h3 : v.1 * v.2.1 * v.2.2 / (v.1 * v.2.1) = v.2.2 :=
        Nat.mul_div_cancel_left _ (by positivity)
      simp only
      rw [← hvprod, h3]
  · intro u hu _
    obtain ⟨hm, hp, hr, hprod⟩ := P5Core.factorTriples_info gk u hu
    have hkdiv : k = u.1 * u.2.1 * (u.2.2 * pk) := by rw [← hkfac, ← hprod]; ring
    have hq : k / (u.1 * u.2.1) = u.2.2 * pk := by
      rw [hkdiv]; exact Nat.mul_div_cancel_left _ (by positivity)
    simp only [hR0]
    rw [hq]
    by_cases hz : A0 E u.1 * P0 E x u.2.1 = 0
    · rw [hz]; ring
    · have hA : A0 E u.1 ≠ 0 := fun h => hz (by rw [h]; ring)
      have hP : P0 E x u.2.1 ≠ 0 := fun h => hz (by rw [h]; ring)
      have hf1 := hA0 _ hA
      have hf2 := hP0 _ hP
      have hu3free : S56Core.GroupFree G u.2.2 :=
        groupFree_of_dvd hgkfree ⟨u.1 * u.2.1, by rw [← hprod]; ring⟩
      have hg3 : groupFreePart G (u.2.2 * pk) = u.2.2 := by
        rw [mul_comm, groupFreePart_groupPart_mul, S56Core.groupFreePart_eq_self G _ hr hu3free]
      have hW3 : Wr k = Wr (u.2.2 * pk) := by
        rw [hkdiv, mul_assoc, hinv _ _ hf1, hinv _ _ hf2]
      rw [hg3, hW3]
      ring

/-! ### The four-fold identity -/

/-- The small-prime coefficient. -/
def S0 (G : PrimeGroups) (gs : Fin G.size) (s : ℕ) : ℂ :=
  if s ∈ G.primes gs then ((mass G gs)⁻¹ : ℝ) else 0

/-- The removal sum with the residual function. -/
def Wtil (G : PrimeGroups) (gs : Fin G.size) (Wr : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p : Label G gs, if p.val ∣ n then ((mass G gs)⁻¹ : ℝ) * Wr (n / p.val) else 0

theorem label_dvd_le {G : PrimeGroups} {gs : Fin G.size} (p : Label G gs) {n : ℕ} (hn : 1 ≤ n)
    (hp : p.val ∣ n) : 1 ≤ p.val ∧ p.val ≤ n :=
  ⟨(label_prime p).one_lt.le, Nat.le_of_dvd (by omega) hp⟩

theorem endpoint_mul_Wtil_eq_quad (G : PrimeGroups) (gs : Fin G.size) (x : ℝ) (E : Endpoint)
    (Wr : ℕ → ℂ) (hfree : ∀ m, rough (W x) m → S56Core.GroupFree G m)
    (hαrough : ∀ m, E.alpha m ≠ 0 → rough (W x) m)
    (hinv : ∀ e k, S56Core.GroupFree G e → Wr (e * k) = Wr k)
    (N n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    endpoint G x E n * Wtil G gs Wr n =
      quad (A0 E) (S0 G gs) (P0 E x) (fun r => E.residual (groupFreePart G r) * Wr r) N n := by
  rw [quad_eq_sum_tri]
  unfold Wtil
  rw [Finset.mul_sum]
  -- both sides as sums over group primes dividing `n`
  have hL : ∀ p : Label G gs, endpoint G x E n * (if p.val ∣ n then
      ((mass G gs)⁻¹ : ℝ) * Wr (n / p.val) else 0) =
      (fun s : ℕ => if s ∣ n then S0 G gs s * tri (A0 E) (P0 E x)
        (fun r => E.residual (groupFreePart G r) * Wr r) N (n / s) else 0) p.val := by
    intro p
    simp only
    split_ifs with hp
    · have hle := label_dvd_le p hn1 hp
      have hk1 : 1 ≤ n / p.val := Nat.div_pos (Nat.le_of_dvd (by omega) hp) (by omega)
      have hkN : n / p.val ≤ N := (Nat.div_le_self _ _).trans hnN
      rw [← endpoint_mul_eq_tri G x E Wr hfree hαrough hinv N (n / p.val) hk1 hkN]
      have hend : endpoint G x E n = endpoint G x E (n / p.val) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hp]
        apply endpoint_mul_supported G x E _ _ (label_prime p).ne_zero
        rw [Nat.Prime.primeFactors (label_prime p)]
        intro q hq
        rw [Finset.mem_singleton.mp hq]
        exact Finset.mem_biUnion.mpr ⟨gs, Finset.mem_univ _, p.2⟩
      rw [hend, S0, if_pos p.2]
      ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl (fun p _ => hL p)]
  rw [Finset.sum_coe_sort (G.primes gs) (fun s : ℕ => if s ∣ n then S0 G gs s * tri (A0 E) (P0 E x)
        (fun r => E.residual (groupFreePart G r) * Wr r) N (n / s) else 0)]
  rw [← Finset.sum_filter, ← Finset.sum_subset (s₁ := (G.primes gs).filter (· ∣ n))
    (s₂ := Finset.Icc 1 N)]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [if_pos (Finset.mem_filter.mp hs).2]
  · intro s hs
    obtain ⟨hsP, hsn⟩ := Finset.mem_filter.mp hs
    have := label_dvd_le (⟨s, hsP⟩ : Label G gs) hn1 hsn
    exact Finset.mem_Icc.mpr ⟨this.1, this.2.trans hnN⟩
  · intro s _ hs
    by_cases hsn : s ∣ n
    · have hsP : s ∉ G.primes gs := fun h => hs (Finset.mem_filter.mpr ⟨h, hsn⟩)
      rw [if_pos hsn, S0, if_neg hsP, zero_mul]
    · rw [if_neg hsn, mul_zero]

/-- For `n` with no square of a removed prime, the mark weight is the removal sum. -/
theorem weightedMarks_eq_Wtil {G : PrimeGroups} {t : Fin G.size → ℕ} {gs : Fin G.size}
    (ls : Fin (t gs)) (hgs : gs ∈ G.small) (q : ℝ) (hq : 0 < q)
    (b : Tuple G t → ℂ) (hb : ∀ z z' : Tuple G t, (∀ g, g ∈ G.big → z g = z' g) → b z = b z')
    (hmass : 0 < mass G gs) (n : ℕ) (hgood : ∀ p ∈ G.primes gs, ¬ p ^ 2 ∣ n) :
    weightedMarks G q t b n = Wtil G gs (Wres G t gs ls q b) n := by
  rw [weightedMarks_eq_removal ls q b n]
  unfold Wtil
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hp
  · have hpk : ¬ p.val ∣ n / p.val := by
      intro h
      apply hgood p.val p.2
      obtain ⟨c, hc⟩ := h
      exact ⟨c, by rw [pow_two, mul_assoc, ← hc, Nat.mul_div_cancel' hp]⟩
    have := removal_term_eq ls hgs q hq b hb hmass p (n / p.val) hpk
    rw [Nat.mul_div_cancel' hp] at this
    exact this
  · rfl

/-! ### Rational phases by characters -/

theorem e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have : (2 * (Real.pi : ℂ) * ((k : ℝ) : ℂ) * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem e_add' (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_periodic (a : ℝ) (k : ℤ) : e (a + k) = e a := by
  rw [e_add', e_int, mul_one]

/-- The character coefficient of the rational phase. -/
def cchi (r : ℕ) (u : ℤ) (χ : DirichletCharacter ℂ r) (k : ℕ) : ℂ :=
  ((Nat.totient r : ℂ))⁻¹ * ∑ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r),
    χ ((a : ZMod r)⁻¹) * e (u * a * k / r)

theorem norm_cchi_le (r : ℕ) (u : ℤ) (χ : DirichletCharacter ℂ r) (k : ℕ) : ‖cchi r u χ k‖ ≤ 1 := by
  unfold cchi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard : ((Finset.range r).filter (fun a => Nat.Coprime a r)).card = Nat.totient r := by
    rw [Nat.totient]
    congr 1
    ext a
    simp only [Finset.mem_filter]
    rw [Nat.coprime_comm]
  rcases Nat.eq_zero_or_pos (Nat.totient r) with h0 | hpos
  · rw [h0]; simp
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hpos), mul_one]
    calc ‖∑ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r), χ ((a : ZMod r)⁻¹) *
          e (u * a * k / r)‖
        ≤ ∑ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r), ‖χ ((a : ZMod r)⁻¹) *
          e (u * a * k / r)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro a _
          rw [norm_mul]
          have h1 := χ.norm_le_one ((a : ZMod r)⁻¹)
          have h2 : ‖e (u * a * k / r)‖ = 1 := by
            unfold e; rw [Complex.norm_exp]; simp
          rw [h2, mul_one]; exact h1
      _ = Nat.totient r := by rw [Finset.sum_const, hcard]; simp

/-- Character expansion of the rational phase on units. -/
theorem e_eq_sum_cchi (r : ℕ) (hr : 1 ≤ r) (u : ℤ) (v k : ℕ) (hv : Nat.Coprime v r) :
    e (u * (v * k : ℕ) / r) = ∑ χ : DirichletCharacter ℂ r, cchi r u χ k * χ (v : ZMod r) := by
  haveI : NeZero r := ⟨by omega⟩
  unfold cchi
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r),
      ∑ χ : DirichletCharacter ℂ r, ((Nat.totient r : ℂ))⁻¹ * (χ ((a : ZMod r)⁻¹) *
        e (u * a * k / r)) * χ (v : ZMod r) =
      if a = v % r then e (u * a * k / r) else 0 := by
    intro a ha
    have hau : IsUnit (a : ZMod r) :=
      (ZMod.isUnit_iff_coprime a r).mpr (Finset.mem_filter.mp ha).2
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau (v : ZMod r)
    have hrw : ∀ χ : DirichletCharacter ℂ r, ((Nat.totient r : ℂ))⁻¹ * (χ ((a : ZMod r)⁻¹) *
        e (u * a * k / r)) * χ (v : ZMod r) =
        ((Nat.totient r : ℂ))⁻¹ * e (u * a * k / r) * (χ ((a : ZMod r)⁻¹) * χ (v : ZMod r)) := by
      intro χ; ring
    rw [Finset.sum_congr rfl (fun χ _ => hrw χ), ← Finset.mul_sum, horth]
    have hiff : (a : ZMod r) = (v : ZMod r) ↔ a = v % r := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp
        (Finset.mem_filter.mp ha).1)]
    have htot : (Nat.totient r : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    by_cases h : a = v % r
    · rw [if_pos (hiff.mpr h), if_pos h]; field_simp
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have hmem : v % r ∈ (Finset.range r).filter (fun a => Nat.Coprime a r) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    show Nat.gcd (v % r) r = 1
    rw [← Nat.gcd_rec r v]
    exact hv.symm
  rw [if_pos hmem]
  -- periodicity
  have hdecomp : (u : ℝ) * ((v * k : ℕ) : ℝ) / r =
      (u : ℝ) * ((v % r : ℕ) : ℝ) * k / r + ((u * ((v / r : ℕ) : ℤ) * k : ℤ) : ℝ) := by
    have hv' : (v : ℝ) = ((v % r : ℕ) : ℝ) + r * ((v / r : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div v r).symm
    have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [hv']
    field_simp
  rw [hdecomp, e_periodic]

theorem sum_comm4 {α ι : Type*} [AddCommMonoid α] (S : Finset ι) (A B C D : Finset ℕ)
    (F : ι → ℕ → ℕ → ℕ → ℕ → α) :
    ∑ i ∈ S, ∑ m ∈ A, ∑ s ∈ B, ∑ p ∈ C, ∑ k ∈ D, F i m s p k =
      ∑ m ∈ A, ∑ s ∈ B, ∑ p ∈ C, ∑ k ∈ D, ∑ i ∈ S, F i m s p k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]

/-- The rational phase times a four-fold convolution, expanded by characters. -/
theorem e_mul_quad (r : ℕ) (hr : 1 ≤ r) (u : ℤ) (f1 f2 f3 f4 : ℕ → ℂ) (N n : ℕ)
    (hcop : ∀ m s p, f1 m * f2 s * f3 p ≠ 0 → Nat.Coprime (m * s * p) r) :
    e (u * n / r) * quad f1 f2 f3 f4 N n =
      ∑ χ : DirichletCharacter ℂ r, quad (fun m => f1 m * χ (m : ZMod r))
        (fun s => f2 s * χ (s : ZMod r)) (fun p => f3 p * χ (p : ZMod r))
        (fun k => f4 k * cchi r u χ k) N n := by
  unfold quad
  rw [sum_comm4]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro k _
  by_cases hprod : m * s * p * k = n
  · simp only [if_pos hprod]
    by_cases hz : f1 m * f2 s * f3 p = 0
    · have : ∀ χ : DirichletCharacter ℂ r, f1 m * χ (m : ZMod r) * (f2 s * χ (s : ZMod r)) *
          (f3 p * χ (p : ZMod r)) * (f4 k * cchi r u χ k) = 0 := by
        intro χ
        have : f1 m * χ (m : ZMod r) * (f2 s * χ (s : ZMod r)) * (f3 p * χ (p : ZMod r)) *
            (f4 k * cchi r u χ k) = (f1 m * f2 s * f3 p) * (χ (m : ZMod r) * χ (s : ZMod r) *
            χ (p : ZMod r) * f4 k * cchi r u χ k) := by ring
        rw [this, hz, zero_mul]
      rw [Finset.sum_congr rfl (fun χ _ => this χ), Finset.sum_const_zero]
      have : f1 m * f2 s * f3 p * f4 k = 0 := by rw [hz, zero_mul]
      rw [this, mul_zero]
    · have hc := hcop m s p hz
      have he := e_eq_sum_cchi r hr u (m * s * p) k hc
      rw [← hprod, he, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      have hχ : χ ((m * s * p : ℕ) : ZMod r) = χ (m : ZMod r) * χ (s : ZMod r) * χ (p : ZMod r) := by
        push_cast; rw [map_mul, map_mul]
      rw [hχ]; ring
  · simp only [if_neg hprod, mul_zero, Finset.sum_const_zero]

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.Parseval
section
/-! Parseval's identity on an interval of length at most one, as an upper bound
for the additive energy of a finite exponential sum. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P5Marked
open Blueprint.Analytic

theorem continuous_e : Continuous e := by unfold e; fun_prop

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

theorem conj_e (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem integral_e_int (k : ℤ) (a : ℝ) :
    ∫ θ in a..(a + 1), e (k * θ) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [e]
  · have hc : (2 * Real.pi * k * Complex.I : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, this, Complex.I_ne_zero]
    have h := integral_exp_mul_complex (a := a) (b := a + 1) hc
    have hfun : (fun θ : ℝ => e (k * θ)) = fun θ : ℝ => Complex.exp (2 * Real.pi * k * Complex.I * θ) := by
      funext θ; unfold e; congr 1; push_cast; ring
    rw [hfun, h]
    have hper : Complex.exp (2 * Real.pi * k * Complex.I * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * k * Complex.I * (a : ℂ)) := by
      have : (2 * Real.pi * k * Complex.I * ((a + 1 : ℝ) : ℂ)) =
          2 * Real.pi * k * Complex.I * (a : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

/-- Parseval on a unit interval. -/
theorem parseval_unit (s : Finset ℕ) (c : ℕ → ℂ) (a : ℝ) :
    ∫ θ in a..(a + 1), ‖∑ n ∈ s, c n * e (θ * n)‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  set z : ℝ → ℂ := fun θ => ∑ n ∈ s, c n * e (θ * n) with hz
  have hpt : ∀ θ : ℝ, (((‖z θ‖ ^ 2 : ℝ)) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, c n * (starRingEnd ℂ) (c m) * e (((n : ℤ) - m : ℤ) * θ) := by
    intro θ
    have h1 : (((‖z θ‖ ^ 2 : ℝ)) : ℂ) = z θ * (starRingEnd ℂ) (z θ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    simp only [hz, map_sum, map_mul, conj_e]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    have he : e (θ * n) * e (-(θ * m)) = e (((n : ℤ) - m : ℤ) * θ) := by
      rw [← e_add']; congr 1; push_cast; ring
    rw [← he]; ring
  have hcont : ∀ n m : ℕ, Continuous (fun θ : ℝ => c n * (starRingEnd ℂ) (c m) *
      e (((n : ℤ) - m : ℤ) * θ)) := by
    intro n m
    exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  apply Complex.ofReal_injective
  have hint : ∫ θ in a..(a + 1), (((‖z θ‖ ^ 2 : ℝ)) : ℂ) = ∫ θ in a..(a + 1),
      ∑ n ∈ s, ∑ m ∈ s, c n * (starRingEnd ℂ) (c m) * e (((n : ℤ) - m : ℤ) * θ) :=
    intervalIntegral.integral_congr (fun θ _ => hpt θ)
  rw [← intervalIntegral.integral_ofReal, hint]
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (continuous_finsetSum _ fun m _ => hcont n m).intervalIntegrable _ _)]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [intervalIntegral.integral_finsetSum (fun m _ => (hcont n m).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
  rw [Finset.sum_eq_single n]
  · simp only [sub_self, if_true, mul_one]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro m _ hmn
    have : ((n : ℤ) - m : ℤ) ≠ 0 := by
      intro h; apply hmn; omega
    rw [if_neg this, mul_zero]
  · intro h; exact absurd hn h

/-- Parseval as an upper bound on any interval of length at most one. -/
theorem parseval_le (s : Finset ℕ) (c : ℕ → ℂ) (a b : ℝ) (hab : a ≤ b) (hba : b ≤ a + 1) :
    ∫ θ in a..b, ‖∑ n ∈ s, c n * e (θ * n)‖ ^ 2 ≤ ∑ n ∈ s, ‖c n‖ ^ 2 := by
  rw [← parseval_unit s c a]
  have hcont : Continuous (fun θ : ℝ => ‖∑ n ∈ s, c n * e (θ * n)‖ ^ 2) := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const))
  apply intervalIntegral.integral_mono_interval le_rfl hab hba
  · exact Filter.Eventually.of_forall fun θ => by positivity
  · exact hcont.intervalIntegrable _ _

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.Decomposition
section
/-! Splitting the arc energy into finitely many pieces and a square-summable
error. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P5Marked
open Blueprint.Analytic P5Core

theorem continuous_localAdditivePolynomial' (s : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (localAdditivePolynomial s a) := by
  unfold localAdditivePolynomial
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const))

theorem energy_decomposition {ι : Type*} [Fintype ι] (S : Finset ℕ) (coeff : ℕ → ℂ)
    (θ0 H : ℝ) (hH : 2 ≤ H) (s : ι → Finset ℕ) (bb : ι → ℕ → ℂ) (ε : ℕ → ℂ)
    (hdec : ∀ n ∈ S, coeff n * e (θ0 * n) = ∑ i, bb i n + ε n)
    (hsupp : ∀ i, ∀ n ∈ S, n ∉ s i → bb i n = 0) (hsub : ∀ i, s i ⊆ S) :
    ∫ β in (-1 / H)..(1 / H), ‖localAdditivePolynomial S coeff (θ0 + β)‖ ^ 2 ≤
      2 * (Fintype.card ι : ℝ) * (∑ i, ∫ β in (-1 / H)..(1 / H),
          ‖localAdditivePolynomial (s i) (bb i) β‖ ^ 2) +
        2 * ∑ n ∈ S, ‖ε n‖ ^ 2 := by
  have hHpos : 0 < H := by linarith
  set Z : ℝ → ℂ := fun β => ∑ n ∈ S, ε n * e (β * n) with hZ
  have hpt : ∀ β, localAdditivePolynomial S coeff (θ0 + β) =
      ∑ i, localAdditivePolynomial (s i) (bb i) β + Z β := by
    intro β
    unfold localAdditivePolynomial
    have h1 : ∀ n ∈ S, coeff n * e ((θ0 + β) * n) = (∑ i, bb i n + ε n) * e (β * n) := by
      intro n hn
      rw [← hdec n hn, add_mul, e_add', mul_assoc]
    rw [Finset.sum_congr rfl h1]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    symm
    apply Finset.sum_subset (hsub i)
    intro n hn hns
    rw [hsupp i n hn hns, zero_mul]
  have hcX : ∀ i, Continuous (localAdditivePolynomial (s i) (bb i)) :=
    fun i => continuous_localAdditivePolynomial' _ _
  have hcZ : Continuous Z := continuous_localAdditivePolynomial' S ε
  have hle : ∀ β, ‖localAdditivePolynomial S coeff (θ0 + β)‖ ^ 2 ≤
      2 * (Fintype.card ι : ℝ) * ∑ i, ‖localAdditivePolynomial (s i) (bb i) β‖ ^ 2 +
        2 * ‖Z β‖ ^ 2 := by
    intro β
    rw [hpt β]
    have h1 := norm_add_le (∑ i, localAdditivePolynomial (s i) (bb i) β) (Z β)
    have h2 := norm_sum_sq_le_card (Finset.univ : Finset ι)
      (fun i => localAdditivePolynomial (s i) (bb i) β)
    rw [Finset.card_univ] at h2
    have h3 : ‖∑ i, localAdditivePolynomial (s i) (bb i) β + Z β‖ ^ 2 ≤
        2 * ‖∑ i, localAdditivePolynomial (s i) (bb i) β‖ ^ 2 + 2 * ‖Z β‖ ^ 2 := by
      calc _ ≤ (‖∑ i, localAdditivePolynomial (s i) (bb i) β‖ + ‖Z β‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖∑ i, localAdditivePolynomial (s i) (bb i) β‖ - ‖Z β‖)]
    nlinarith
  have hab : -1 / H ≤ 1 / H := by
    rw [neg_div]; have : 0 < 1 / H := by positivity
    linarith
  have hlen : 1 / H ≤ -1 / H + 1 := by
    have : 1 / H ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hHpos (by norm_num)]; linarith
    rw [neg_div]; linarith
  have hint_le : ∫ β in (-1 / H)..(1 / H), ‖localAdditivePolynomial S coeff (θ0 + β)‖ ^ 2 ≤
      ∫ β in (-1 / H)..(1 / H), (2 * (Fintype.card ι : ℝ) *
        ∑ i, ‖localAdditivePolynomial (s i) (bb i) β‖ ^ 2 + 2 * ‖Z β‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on hab
    · exact (((continuous_localAdditivePolynomial' S coeff).comp
        (continuous_const.add continuous_id)).norm.pow 2).intervalIntegrable _ _
    · apply Continuous.intervalIntegrable
      exact (continuous_const.mul (continuous_finsetSum _ fun i _ => (hcX i).norm.pow 2)).add
        (continuous_const.mul (hcZ.norm.pow 2))
    · intro β _; exact hle β
  refine hint_le.trans ?_
  have ii1 : IntervalIntegrable (fun β => 2 * (Fintype.card ι : ℝ) *
      ∑ i, ‖localAdditivePolynomial (s i) (bb i) β‖ ^ 2) volume (-1 / H) (1 / H) :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ => (hcX i).norm.pow 2)).intervalIntegrable _ _
  have ii2 : IntervalIntegrable (fun β => 2 * ‖Z β‖ ^ 2) volume (-1 / H) (1 / H) :=
    (continuous_const.mul (hcZ.norm.pow 2)).intervalIntegrable _ _
  have ii3 : ∀ i ∈ (Finset.univ : Finset ι), IntervalIntegrable
      (fun β => ‖localAdditivePolynomial (s i) (bb i) β‖ ^ 2) volume (-1 / H) (1 / H) :=
    fun i _ => ((hcX i).norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ii1 ii2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum ii3]
  have hpars : ∫ β in (-1 / H)..(1 / H), ‖Z β‖ ^ 2 ≤ ∑ n ∈ S, ‖ε n‖ ^ 2 :=
    parseval_le S ε _ _ hab hlen
  have h2 : 2 * ∫ β in (-1 / H)..(1 / H), ‖Z β‖ ^ 2 ≤ 2 * ∑ n ∈ S, ‖ε n‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hpars (by norm_num)
  linarith

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.PieceCore
section
/-! The energy of one smooth piece: local Mellin energy, Mellin-separated box
sum, and the split of each box integral into the medium range and the tail. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P5Marked
open Blueprint.Analytic P5Core

theorem piece_energy_core {ι : Type*} (Rel : Finset ι) (Pb : ι → ℝ → ℂ)
    (hPc : ∀ β, Continuous (Pb β)) (Mb : ι → ℝ) (hPb : ∀ β t, ‖Pb β t‖ ≤ Mb β)
    (s : Finset ℕ) (bco : ℕ → ℂ) (Y Yi H Lx v R A1 εt J3 WM KLM : ℝ) (j : ℕ)
    (b : (Fin 1 → ℝ) → ℂ) (hb : Integrable b)
    (hj : 4 ≤ j) (hL : 1 ≤ Lx) (hYi : 0 < Yi) (hH : 0 < H) (hKLM : 0 ≤ KLM)
    (hJ30 : 0 ≤ J3) (hWM0 : 0 ≤ WM) (hR : 0 ≤ R)
    (hLM : ∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s bco θ‖ ^ 2 ≤
      KLM / Yi * (∫ t : ℝ, (1 + |H / Yi * t|) ^ (-(j : ℤ)) * ‖dp s bco t‖ ^ 2) +
        KLM * (H / Yi) ^ 2 * sqNorm s bco)
    (hD : ∀ t, dp s bco t = (Y : ℂ) * ∑ β ∈ Rel, ∫ ξ, b ξ * Pb β (t + v + 2 * Real.pi * ξ 0))
    (hA1 : ∫ ξ, ‖b ξ‖ ≤ A1) (htail : ∫ ξ in {ξ : Fin 1 → ℝ | R < ‖ξ‖}, ‖b ξ‖ ≤ εt)
    (hJ3 : ∀ β ∈ Rel, ∫ t in (-(2 * Lx / (H / Yi)))..(2 * Lx / (H / Yi)), ‖Pb β t‖ ^ 2 ≤ J3)
    (hWM : ∀ β ∈ Rel, ∀ c : ℝ, Integrable (fun t => wt (H / Yi) t * ‖Pb β (t + c)‖ ^ 2) ∧
      ∫ t, wt (H / Yi) t * ‖Pb β (t + c)‖ ^ 2 ≤ WM)
    (hfreq : |v| + 2 * Real.pi * R ≤ Lx / (H / Yi)) :
    ∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s bco θ‖ ^ 2 ≤
      KLM / Yi * (Y ^ 2 * (Rel.card * A1 * ∑ β ∈ Rel,
          (A1 * (J3 + ((1 + Lx) ^ (j - 4))⁻¹ * WM) + εt * WM))) +
        KLM * (H / Yi) ^ 2 * sqNorm s bco := by
  set h' := H / Yi with hh'
  have hh'pos : 0 < h' := by positivity
  refine hLM.trans ?_
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- the weight is `wj`
  have hwj : ∀ t, (1 + |h' * t|) ^ (-(j : ℤ)) = wj j h' t := fun t => rfl
  simp_rw [hwj]
  set D' : ℝ → ℂ := fun t => ∑ β ∈ Rel, ∫ ξ, b ξ * Pb β (t + v + 2 * Real.pi * ξ 0) with hD'
  have hdp : ∀ t, ‖dp s bco t‖ ^ 2 = Y ^ 2 * ‖D' t‖ ^ 2 := by
    intro t
    rw [hD t, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hdp]
  have heq : ∫ t, wj j h' t * (Y ^ 2 * ‖D' t‖ ^ 2) = Y ^ 2 * ∫ t, wj j h' t * ‖D' t‖ ^ 2 := by
    rw [← integral_const_mul]; congr 1; funext t; ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg Y)
  have hj2 : 2 ≤ j := by omega
  have hJm : ∀ β ∈ Rel, ∀ ξ : Fin 1 → ℝ, ‖ξ‖ ≤ R →
      ∫ t, wj j h' t * ‖Pb β (t + v + 2 * Real.pi * ξ 0)‖ ^ 2 ≤
        J3 + ((1 + Lx) ^ (j - 4))⁻¹ * WM := by
    intro β hβ ξ hξ
    have hc : |v + 2 * Real.pi * ξ 0| ≤ Lx / h' := by
      have hξ0 : |ξ 0| ≤ R := (norm_le_pi_norm ξ 0).trans hξ
      calc |v + 2 * Real.pi * ξ 0| ≤ |v| + |2 * Real.pi * ξ 0| := abs_add_le _ _
        _ = |v| + 2 * Real.pi * |ξ 0| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        _ ≤ |v| + 2 * Real.pi * R := by gcongr
        _ ≤ _ := hfreq
    have hint0 := (hWM β hβ 0).1
    simp only [add_zero] at hint0
    have hsplit := wj_integral_split hj hh'pos hL hc (Pb β) (hPc β) hint0
    have hfun : (fun t => wj j h' t * ‖Pb β (t + v + 2 * Real.pi * ξ 0)‖ ^ 2) =
        fun t => wj j h' t * ‖Pb β (t + (v + 2 * Real.pi * ξ 0))‖ ^ 2 := by
      funext t; rw [add_assoc]
    rw [hfun]
    refine hsplit.trans (add_le_add (hJ3 β hβ) ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := (hWM β hβ 0).2
    simp only [add_zero] at this
    exact this
  have hJa : ∀ β ∈ Rel, ∀ ξ : Fin 1 → ℝ,
      ∫ t, wj j h' t * ‖Pb β (t + v + 2 * Real.pi * ξ 0)‖ ^ 2 ≤ WM := by
    intro β hβ ξ
    obtain ⟨hint, hle⟩ := hWM β hβ (v + 2 * Real.pi * ξ 0)
    have hfun : (fun t => wj j h' t * ‖Pb β (t + v + 2 * Real.pi * ξ 0)‖ ^ 2) =
        fun t => wj j h' t * ‖Pb β (t + (v + 2 * Real.pi * ξ 0))‖ ^ 2 := by
      funext t; rw [add_assoc]
    rw [hfun]
    refine le_trans ?_ hle
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
      mul_nonneg (wj_nonneg j h' t) (by positivity)) hint
    exact Filter.Eventually.of_forall fun t =>
      mul_le_mul_of_nonneg_right (wj_le_wt hj2 h' t) (by positivity)
  exact mellin_box_energy Rel b hb Pb hPc Mb hPb (wj j h') (integrable_wj hj2 hh'pos.ne')
    (continuous_wj j h') (wj_nonneg j h') v R A1 εt
    (fun _ => J3 + ((1 + Lx) ^ (j - 4))⁻¹ * WM) (fun _ => WM)
    (fun _ => by positivity) (fun _ => hWM0) hA1 htail hJm hJa D' (fun t => rfl)

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.ThreeRange
section
/-! Abstract three-range integral estimate (paper §4, completion): on a time
range, a product of four continuous functions is controlled by
(i) smallness of the second factor off finitely many unit intervals,
(ii) smallness of the third factor at large times on those intervals, and
(iii) smallness of the first factor at low times. -/

noncomputable section
open MeasureTheory

namespace Erdos821.P5Marked

theorem setIntegral_indicator_Icc_le {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    (a b c d : ℝ) (hab : a ≤ b) :
    ∫ s in Set.Icc c d, (Set.Icc a b).indicator h s ≤ ∫ s in a..b, h s := by
  rw [setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_mono_set
  · exact (hh.integrableOn_Icc)
  · exact Filter.Eventually.of_forall (fun s => hnn s)
  · exact Filter.Eventually.of_forall Set.inter_subset_right

theorem three_range_integral
    (F1 F2 F3 F4 : ℝ → ℂ) (hc1 : Continuous F1) (hc2 : Continuous F2)
    (hc3 : Continuous F3) (hc4 : Continuous F4)
    (T0 T1 θ ε1 ε3 M4 Q3 Q14 : ℝ) (occ : Finset ℤ)
    (hT0 : 0 ≤ T0) (hT1 : 0 ≤ T1) (hθ : 0 ≤ θ) (hε3 : 0 ≤ ε3)
    (hoff : ∀ s, |s| ≤ T1 → (∀ j ∈ occ, s ∉ Set.Icc (j : ℝ) (j + 1)) → ‖F2 s‖ ≤ θ)
    (h2 : ∀ s, ‖F2 s‖ ≤ 1) (h3 : ∀ s, ‖F3 s‖ ≤ 1) (h4 : ∀ s, ‖F4 s‖ ≤ M4)
    (h3hi : ∀ s, T0 ≤ |s| → |s| ≤ T1 → ‖F3 s‖ ≤ ε3)
    (h1lo : ∀ s, |s| ≤ T0 → ‖F1 s‖ ≤ ε1)
    (hQ3 : ∫ s in (-T1)..T1, ‖F1 s * F3 s * F4 s‖ ^ 2 ≤ Q3)
    (hQ14 : ∑ j ∈ occ, ∫ s in (j : ℝ)..(j + 1), ‖F1 s * F4 s‖ ^ 2 ≤ Q14) :
    ∫ s in (-T1)..T1, ‖F1 s * F2 s * F3 s * F4 s‖ ^ 2 ≤
      θ ^ 2 * Q3 + ε3 ^ 2 * Q14 + 2 * T0 * (ε1 ^ 2 * M4 ^ 2) := by
  have hM4 : 0 ≤ M4 := (norm_nonneg _).trans (h4 0)
  set cA : ℝ := ε1 ^ 2 * M4 ^ 2 with hcA
  have hcA0 : 0 ≤ cA := by positivity
  let gA : ℝ → ℝ := (Set.Icc (-T0) T0).indicator (fun _ => cA)
  let h14 : ℝ → ℝ := fun s => ‖F1 s * F4 s‖ ^ 2
  let gB : ℝ → ℝ := fun s => ε3 ^ 2 * ∑ j ∈ occ, (Set.Icc (j : ℝ) (j + 1)).indicator h14 s
  let gC : ℝ → ℝ := fun s => θ ^ 2 * ‖F1 s * F3 s * F4 s‖ ^ 2
  let f : ℝ → ℝ := fun s => ‖F1 s * F2 s * F3 s * F4 s‖ ^ 2
  have hh14c : Continuous h14 := by fun_prop
  have hh14nn : ∀ s, 0 ≤ h14 s := fun s => by positivity
  have hgAnn : ∀ s, 0 ≤ gA s := fun s => by
    simp only [gA, Set.indicator]; split_ifs <;> positivity
  have hgBnn : ∀ s, 0 ≤ gB s := fun s => by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro j _
    simp only [Set.indicator]; split_ifs
    · exact hh14nn s
    · exact le_refl 0
  have hgCnn : ∀ s, 0 ≤ gC s := fun s => by positivity
  -- pointwise domination on the range
  have hpt : ∀ s ∈ Set.Icc (-T1) T1, f s ≤ gA s + gB s + gC s := by
    intro s hs
    have hsT1 : |s| ≤ T1 := abs_le.mpr ⟨hs.1, hs.2⟩
    have hf : f s = ‖F1 s‖ ^ 2 * ‖F2 s‖ ^ 2 * ‖F3 s‖ ^ 2 * ‖F4 s‖ ^ 2 := by
      simp only [f, norm_mul]; ring
    have n1 := norm_nonneg (F1 s); have n2 := norm_nonneg (F2 s)
    have n3 := norm_nonneg (F3 s); have n4 := norm_nonneg (F4 s)
    have h2s := h2 s; have h3s := h3 s; have h4s := h4 s
    by_cases hlo : |s| ≤ T0
    · have hA : gA s = cA :=
        Set.indicator_of_mem (show s ∈ Set.Icc (-T0) T0 from abs_le.mp hlo) _
      have h1s := h1lo s hlo
      have : f s ≤ cA := by
        rw [hf, hcA]
        have e1 : ‖F1 s‖ ^ 2 ≤ ε1 ^ 2 := pow_le_pow_left₀ n1 h1s 2
        have e2 : ‖F2 s‖ ^ 2 ≤ 1 := by nlinarith
        have e3 : ‖F3 s‖ ^ 2 ≤ 1 := by nlinarith
        have e4 : ‖F4 s‖ ^ 2 ≤ M4 ^ 2 := pow_le_pow_left₀ n4 h4s 2
        calc ‖F1 s‖ ^ 2 * ‖F2 s‖ ^ 2 * ‖F3 s‖ ^ 2 * ‖F4 s‖ ^ 2
            ≤ ε1 ^ 2 * 1 * 1 * M4 ^ 2 := by gcongr
          _ = ε1 ^ 2 * M4 ^ 2 := by ring
      linarith [hgBnn s, hgCnn s]
    · rw [not_le] at hlo
      by_cases hocc : ∃ j ∈ occ, s ∈ Set.Icc (j : ℝ) (j + 1)
      · obtain ⟨j, hj, hsj⟩ := hocc
        have h3e := h3hi s hlo.le hsT1
        have hB : ε3 ^ 2 * h14 s ≤ gB s := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (Set.Icc (j : ℝ) (j + 1)).indicator h14 s = h14 s :=
            Set.indicator_of_mem hsj _
          rw [← this]
          apply Finset.single_le_sum (f := fun j : ℤ =>
            (Set.Icc (j : ℝ) (j + 1)).indicator h14 s) _ hj
          intro i _
          simp only [Set.indicator]; split_ifs
          · exact hh14nn s
          · exact le_refl 0
        have : f s ≤ ε3 ^ 2 * h14 s := by
          rw [hf]
          simp only [h14, norm_mul]
          have e2 : ‖F2 s‖ ^ 2 ≤ 1 := by nlinarith
          have e3 : ‖F3 s‖ ^ 2 ≤ ε3 ^ 2 := pow_le_pow_left₀ n3 h3e 2
          calc ‖F1 s‖ ^ 2 * ‖F2 s‖ ^ 2 * ‖F3 s‖ ^ 2 * ‖F4 s‖ ^ 2
              ≤ ‖F1 s‖ ^ 2 * 1 * ε3 ^ 2 * ‖F4 s‖ ^ 2 := by gcongr
            _ = ε3 ^ 2 * (‖F1 s‖ * ‖F4 s‖) ^ 2 := by ring
        linarith [hgAnn s, hgCnn s]
      · simp only [not_exists, not_and] at hocc
        have h2θ := hoff s hsT1 hocc
        have : f s ≤ gC s := by
          rw [hf]
          simp only [gC, norm_mul]
          have e2 : ‖F2 s‖ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ n2 h2θ 2
          calc ‖F1 s‖ ^ 2 * ‖F2 s‖ ^ 2 * ‖F3 s‖ ^ 2 * ‖F4 s‖ ^ 2
              ≤ ‖F1 s‖ ^ 2 * θ ^ 2 * ‖F3 s‖ ^ 2 * ‖F4 s‖ ^ 2 := by gcongr
            _ = θ ^ 2 * (‖F1 s‖ * ‖F3 s‖ * ‖F4 s‖) ^ 2 := by ring
        linarith [hgAnn s, hgBnn s]
  -- integrability
  have hT : -T1 ≤ T1 := by linarith
  have hfc : Continuous f := by fun_prop
  have hgAi : IntegrableOn gA (Set.Icc (-T1) T1) :=
    (continuous_const.integrableOn_Icc).indicator measurableSet_Icc
  have hgBi : IntegrableOn gB (Set.Icc (-T1) T1) := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro j _
    exact (hh14c.integrableOn_Icc).indicator measurableSet_Icc
  have hgCc : Continuous gC := by fun_prop
  have hgCi : IntegrableOn gC (Set.Icc (-T1) T1) := hgCc.integrableOn_Icc
  have hconv : ∀ g : ℝ → ℝ, ∫ s in (-T1)..T1, g s = ∫ s in Set.Icc (-T1) T1, g s := by
    intro g
    rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
  have hmain : ∫ s in Set.Icc (-T1) T1, f s ≤ ∫ s in Set.Icc (-T1) T1, (gA s + gB s + gC s) :=
    setIntegral_mono_on hfc.integrableOn_Icc ((hgAi.add hgBi).add hgCi) measurableSet_Icc hpt
  have hsplit : ∫ s in Set.Icc (-T1) T1, (gA s + gB s + gC s) =
      (∫ s in Set.Icc (-T1) T1, gA s) + (∫ s in Set.Icc (-T1) T1, gB s) +
        ∫ s in Set.Icc (-T1) T1, gC s := by
    have hAB : IntegrableOn (fun s => gA s + gB s) (Set.Icc (-T1) T1) := hgAi.add hgBi
    rw [integral_add hAB hgCi, integral_add hgAi hgBi]
  rw [hsplit] at hmain
  have hA : ∫ s in Set.Icc (-T1) T1, gA s ≤ 2 * T0 * cA := by
    simp only [gA]
    rw [setIntegral_indicator measurableSet_Icc]
    calc ∫ s in Set.Icc (-T1) T1 ∩ Set.Icc (-T0) T0, cA
        ≤ ∫ s in Set.Icc (-T0) T0, cA := by
          apply setIntegral_mono_set (continuous_const.integrableOn_Icc)
            (Filter.Eventually.of_forall (fun _ => hcA0))
            (Filter.Eventually.of_forall Set.inter_subset_right)
      _ = 2 * T0 * cA := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
  have hB : ∫ s in Set.Icc (-T1) T1, gB s ≤ ε3 ^ 2 * Q14 := by
    simp only [gB]
    rw [integral_const_mul, integral_finsetSum]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) hQ14
      exact setIntegral_indicator_Icc_le hh14c hh14nn _ _ _ _ (by linarith)
    · intro j _
      exact (hh14c.integrableOn_Icc).indicator measurableSet_Icc
  have hC : ∫ s in Set.Icc (-T1) T1, gC s ≤ θ ^ 2 * Q3 := by
    simp only [gC]
    rw [integral_const_mul, ← hconv]
    exact mul_le_mul_of_nonneg_left hQ3 (by positivity)
  rw [hconv]
  change ∫ s in Set.Icc (-T1) T1, f s ≤ _
  linarith

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.Collapse
section
/-! Dyadic harmonic Dirichlet polynomials and their products. A product of
`k` dyadic polynomials is one Dirichlet polynomial whose coefficient square sum
is controlled by a fixed divisor moment. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- The dyad `[2^i, 2^(i+1))`. -/
def dyad (i : ℕ) : Finset ℕ := Finset.Ico (2 ^ i) (2 ^ (i + 1))

theorem mem_dyad {i m : ℕ} : m ∈ dyad i ↔ 2 ^ i ≤ m ∧ m < 2 ^ (i + 1) := Finset.mem_Ico

theorem dyad_pos {i m : ℕ} (hm : m ∈ dyad i) : 0 < m :=
  lt_of_lt_of_le (Nat.two_pow_pos i) (mem_dyad.mp hm).1

/-- The harmonic dyadic polynomial `∑_{m ∈ dyad i} f(m) m^{-1+it}`. -/
def hpoly (f : ℕ → ℂ) (i : ℕ) (t : ℝ) : ℂ := dp (dyad i) (fun m => f m / m) t

theorem continuous_hpoly (f : ℕ → ℂ) (i : ℕ) : Continuous (hpoly f i) :=
  P5Core.continuous_dp _ _

theorem card_dyad (i : ℕ) : (dyad i).card = 2 ^ i := by
  simp only [dyad, Nat.card_Ico, pow_succ]; omega

/-- A dyadic polynomial is bounded by the coefficient bound. -/
theorem norm_hpoly_le (f : ℕ → ℂ) (i : ℕ) (B : ℝ) (hB : ∀ m ∈ dyad i, ‖f m‖ ≤ B) (t : ℝ) :
    ‖hpoly f i t‖ ≤ B := by
  have hB0 : 0 ≤ B := by
    have h := hB (2 ^ i) (mem_dyad.mpr ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩)
    exact (norm_nonneg _).trans h
  unfold hpoly dp
  calc ‖∑ m ∈ dyad i, f m / m * mellin m t‖ ≤ ∑ m ∈ dyad i, ‖f m / m * mellin m t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ dyad i, B / 2 ^ i := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 := (mem_dyad.mp hm).1
        have hmpos : (0 : ℝ) < m := by exact_mod_cast dyad_pos hm
        have hm2 : (2 : ℝ) ^ i ≤ m := by exact_mod_cast hm1
        rw [norm_mul, P5Core.norm_mellin, mul_one, norm_div, Complex.norm_natCast]
        calc ‖f m‖ / m ≤ B / m := div_le_div_of_nonneg_right (hB m hm) hmpos.le
          _ ≤ B / 2 ^ i := div_le_div_of_nonneg_left hB0 (by positivity) hm2
    _ = B := by
        rw [Finset.sum_const, card_dyad, nsmul_eq_mul]
        push_cast
        field_simp

/-! ### Boxes of `k` dyads -/

/-- The box of tuples. -/
def boxSet {k : ℕ} (i : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun j => dyad (i j)

/-- The collapsed coefficient of a product of dyadic polynomials. -/
def coll {k : ℕ} (f : Fin k → ℕ → ℂ) (i : Fin k → ℕ) (n : ℕ) : ℂ :=
  (∑ z ∈ (boxSet i).filter (fun z => ∏ j, z j = n), ∏ j, f j (z j)) / n

theorem box_prod_bounds {k : ℕ} (i : Fin k → ℕ) (z : Fin k → ℕ) (hz : z ∈ boxSet i) :
    2 ^ (∑ j, i j) ≤ ∏ j, z j ∧ ∏ j, z j ≤ 2 ^ (∑ j, i j + k) := by
  have hz' : ∀ j, z j ∈ dyad (i j) := fun j => Fintype.mem_piFinset.mp hz j
  constructor
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun j _ => (mem_dyad.mp (hz' j)).1
  · have : 2 ^ (∑ j, i j + k) = ∏ j : Fin k, 2 ^ (i j + 1) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
      simp
    rw [this]
    exact Finset.prod_le_prod fun j _ => (mem_dyad.mp (hz' j)).2.le

/-- Product of `k` dyadic polynomials as one Dirichlet polynomial. -/
theorem prod_hpoly_eq {k : ℕ} (f : Fin k → ℕ → ℂ) (i : Fin k → ℕ) (t : ℝ) :
    ∏ j, hpoly (f j) (i j) t = dp (Finset.Icc 1 (2 ^ (∑ j, i j + k))) (coll f i) t := by
  classical
  have hzpos : ∀ z ∈ boxSet i, ∀ j, 0 < z j := fun z hz j =>
    dyad_pos (Fintype.mem_piFinset.mp hz j)
  unfold hpoly dp
  rw [Finset.prod_univ_sum]
  have hterm : ∀ z ∈ boxSet i, (∏ j, f j (z j) / (z j : ℕ) * mellin (z j : ℕ) t) =
      (∏ j, f j (z j)) / ((∏ j, z j : ℕ) : ℂ) * mellin ((∏ j, z j : ℕ) : ℕ) t := by
    intro z hz
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
    congr 1
    · push_cast; rfl
    · push_cast
      rw [P5Core.mellin_prod _ _ _ (fun j _ => by exact_mod_cast hzpos z hz j)]
  change ∑ z ∈ boxSet i, ∏ j, f j (z j) / (z j : ℕ) * mellin (z j : ℕ) t = _
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun z => ∏ j, z j)
    (t := Finset.Icc 1 (2 ^ (∑ j, i j + k)))]
  · apply Finset.sum_congr rfl
    intro n _
    unfold coll
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  · intro z hz
    have hb := box_prod_bounds i z hz
    have h1 : 1 ≤ ∏ j, z j := le_trans (Nat.one_le_two_pow) hb.1
    exact Finset.mem_Icc.mpr ⟨h1, hb.2⟩

/-- Fiber count: tuples with a given product are tuples of divisors. -/
theorem box_fiber_card_le {k : ℕ} (i : Fin k → ℕ) (n : ℕ) (hn : 0 < n) :
    ((boxSet i).filter (fun z => ∏ j, z j = n)).card ≤ n.divisors.card ^ k := by
  classical
  have hsub : (boxSet i).filter (fun z => ∏ j, z j = n) ⊆
      Fintype.piFinset (fun _ : Fin k => n.divisors) := by
    intro z hz
    obtain ⟨_, hprod⟩ := Finset.mem_filter.mp hz
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hn.ne'⟩
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  calc _ ≤ (Fintype.piFinset (fun _ : Fin k => n.divisors)).card := Finset.card_le_card hsub
    _ = n.divisors.card ^ k := by simp [Fintype.card_piFinset]

theorem norm_coll_le {k : ℕ} (f : Fin k → ℕ → ℂ) (i : Fin k → ℕ) (B : Fin k → ℝ)
    (hB0 : ∀ j, 0 ≤ B j) (hB : ∀ j, ∀ m ∈ dyad (i j), ‖f j m‖ ≤ B j) (n : ℕ) (hn : 0 < n) :
    ‖coll f i n‖ ≤ (n.divisors.card : ℝ) ^ k * (∏ j, B j) / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold coll
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ hnpos.le
  calc ‖∑ z ∈ (boxSet i).filter (fun z => ∏ j, z j = n), ∏ j, f j (z j)‖
      ≤ ∑ z ∈ (boxSet i).filter (fun z => ∏ j, z j = n), ‖∏ j, f j (z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ (boxSet i).filter (fun z => ∏ j, z j = n), ∏ j, B j := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_prod]
        apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
        intro j _
        exact hB j _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hz).1 j)
    _ = ((boxSet i).filter (fun z => ∏ j, z j = n)).card * ∏ j, B j := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) ^ k * ∏ j, B j := by
        have hBnn : 0 ≤ ∏ j, B j := Finset.prod_nonneg fun j _ => hB0 j
        apply mul_le_mul_of_nonneg_right _ hBnn
        exact_mod_cast box_fiber_card_le i n hn

theorem divisor_pow_count (k : ℕ) :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ k) ≤ K * Y * Real.log (2 * Y) ^ c := by
  obtain ⟨c₀, K, hK, hm⟩ := Blueprint.DivisorMoments_proof k
  let c := max c₀ 0
  let M := max 1 (Real.log 2 ^ c₀)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := by linarith
  refine ⟨c, K * M, le_max_right _ _, mul_pos hK hMpos, ?_⟩
  intro Y hY
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2 * Y) := Real.log_le_log (by norm_num) (by linarith)
  have hlogpos : 0 < Real.log (2 * Y) := hlog2.trans_le hlog
  have hpow : Real.log (2 * Y) ^ c₀ ≤ M * Real.log (2 * Y) ^ c := by
    by_cases hc : 0 ≤ c₀
    · have heq : c = c₀ := max_eq_left hc
      rw [heq]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hlogpos.le _) hM1
    · have hc₀ : c₀ ≤ 0 := le_of_not_ge hc
      have heq : c = 0 := max_eq_right hc₀
      rw [heq, Real.rpow_zero, mul_one]
      exact (Real.rpow_le_rpow_of_nonpos hlog2 hlog hc₀).trans (le_max_right _ _)
  calc
    _ ≤ K * Y * Real.log (2 * Y) ^ c₀ := (hm Y hY).2
    _ ≤ K * Y * (M * Real.log (2 * Y) ^ c) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- Coefficient square sum of a collapsed box product. -/
theorem sqNorm_coll_le (k : ℕ) : ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
    ∀ (f : Fin k → ℕ → ℂ) (i : Fin k → ℕ) (B : Fin k → ℝ),
      (∀ j, 0 ≤ B j) → (∀ j, ∀ m ∈ dyad (i j), ‖f j m‖ ≤ B j) →
      sqNorm (Finset.Icc 1 (2 ^ (∑ j, i j + k))) (coll f i) ≤
        K * (∏ j, B j) ^ 2 * Real.log (2 * 2 ^ (∑ j, i j + k)) ^ c / 2 ^ (∑ j, i j) := by
  obtain ⟨c, K, hc, hK, hcount⟩ := divisor_pow_count (2 * k)
  refine ⟨c, K * 2 ^ k, hc, by positivity, ?_⟩
  intro f i B hB0 hB
  set N : ℕ := 2 ^ (∑ j, i j + k) with hN
  set S : ℕ := ∑ j, i j with hS
  have hBnn : 0 ≤ ∏ j, B j := Finset.prod_nonneg fun j _ => hB0 j
  have hpt : ∀ n ∈ Finset.Icc 1 N, ‖coll f i n‖ ^ 2 ≤
      ((n.divisors.card : ℝ) ^ (2 * k)) * ((∏ j, B j) ^ 2 / (2 ^ S) ^ 2) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    by_cases hne : ((boxSet i).filter (fun z => ∏ j, z j = n)).Nonempty
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨hzbox, hzprod⟩ := Finset.mem_filter.mp hz
      have hlo : 2 ^ S ≤ n := hzprod ▸ (box_prod_bounds i z hzbox).1
      have hloR : (2 : ℝ) ^ S ≤ n := by exact_mod_cast hlo
      have h1 := norm_coll_le f i B hB0 hB n (by omega)
      have h2 : (n.divisors.card : ℝ) ^ k * (∏ j, B j) / n ≤
          (n.divisors.card : ℝ) ^ k * (∏ j, B j) / 2 ^ S :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hloR
      calc ‖coll f i n‖ ^ 2 ≤ ((n.divisors.card : ℝ) ^ k * (∏ j, B j) / 2 ^ S) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
        _ = _ := by rw [pow_mul]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : coll f i n = 0 := by simp [coll, hne]
      rw [this, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_two_pow
  calc sqNorm (Finset.Icc 1 N) (coll f i)
      ≤ ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ (2 * k)) *
          ((∏ j, B j) ^ 2 / (2 ^ S) ^ 2) := Finset.sum_le_sum hpt
    _ = (∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, (n.divisors.card : ℝ) ^ (2 * k)) *
          ((∏ j, B j) ^ 2 / (2 ^ S) ^ 2) := by
        rw [Finset.sum_mul, Nat.floor_natCast]
    _ ≤ (K * N * Real.log (2 * N) ^ c) * ((∏ j, B j) ^ 2 / (2 ^ S) ^ 2) :=
        mul_le_mul_of_nonneg_right (hcount N hNR) (by positivity)
    _ = K * 2 ^ k * (∏ j, B j) ^ 2 * Real.log (2 * 2 ^ (S + k)) ^ c / 2 ^ S := by
        rw [hN]
        push_cast
        rw [pow_add]
        field_simp

theorem coll_eq_zero_of_lt {k : ℕ} (f : Fin k → ℕ → ℂ) (i : Fin k → ℕ) (n : ℕ)
    (hn : n < 2 ^ (∑ j, i j)) : coll f i n = 0 := by
  unfold coll
  have : (boxSet i).filter (fun z => ∏ j, z j = n) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro z hz hprod
    have := (box_prod_bounds i z hz).1
    omega
  rw [this, Finset.sum_empty, zero_div]

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5.HarmonicRows
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core

/-- An integer distance has at most two preimages, including distance zero. -/
theorem distance_fiber_card (E : Finset ℤ) (j : ℤ) (n : ℕ) :
    (E.filter (fun k => (j - k).natAbs = n)).card ≤ 2 := by
  calc
    _ ≤ ({j - n, j + n} : Finset ℤ).card := by
      apply Finset.card_le_card
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      have h' : (j - k).natAbs = (n : ℤ).natAbs := by simpa using h
      have hsign := Int.natAbs_eq_natAbs_iff.mp h'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    _ ≤ _ := Finset.card_le_two

/-- The reciprocal integer-distance row is a harmonic sum with multiplicity at most two. -/
theorem integer_harmonic_row (E : Finset ℤ) (j : ℤ) (N : ℕ)
    (hN : ∀ k ∈ E, (j - k).natAbs ≤ N) :
    (∑ k ∈ E, 1 / (1 + (|(j : ℝ) - k|))) ≤ 2 * (harmonic (N + 1) : ℝ) := by
  classical
  have hparts : ∑ n ∈ Finset.range (N + 1),
      ∑ k ∈ E.filter (fun k => (j - k).natAbs = n), 1 / (1 + (n : ℝ)) =
      ∑ k ∈ E, 1 / (1 + ((j - k).natAbs : ℝ)) := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := E) (t := Finset.range (N + 1)) (g := fun k => (j - k).natAbs)
      (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (hN k hk)))
      (fun k => 1 / (1 + ((j - k).natAbs : ℝ)))
    rw [← h]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro k hk
    rw [(Finset.mem_filter.mp hk).2]
  calc
    _ = ∑ k ∈ E, 1 / (1 + ((j - k).natAbs : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (j - k)).symm
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using h
    _ = _ := hparts.symm
    _ ≤ ∑ n ∈ Finset.range (N + 1), 2 / (1 + (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro n _
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((E.filter (fun k => (j - k).natAbs = n)).card : ℝ) ≤ 2 := by
        exact_mod_cast distance_fiber_card E j n
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ 1 / (1 + (n : ℝ)) by positivity)
    _ = _ := by
      simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv,
        Finset.mul_sum, add_comm]

/-- Bounded integer cells give a logarithmic reciprocal row bound. -/
theorem integer_harmonic_row_log (E : Finset ℤ) (j : ℤ) (Y : ℝ)
    (hY : Real.exp 1 ≤ Y) (hj : |(j : ℝ)| ≤ Y)
    (hE : ∀ k ∈ E, |(k : ℝ)| ≤ Y) :
    (∑ k ∈ E, 1 / (1 + |(j : ℝ) - k|)) ≤ 8 * Real.log (2 * Y) := by
  have hY1 : 1 ≤ Y := by
    have h : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    exact h.trans hY
  have hYpos : 0 < Y := by linarith
  have hlogY : 1 ≤ Real.log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2Y : 1 ≤ Real.log (2 * Y) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hYpos.ne']
    linarith
  have hlogY2Y : Real.log Y ≤ Real.log (2 * Y) :=
    Real.log_le_log hYpos (by linarith)
  let N := ⌊2 * Y⌋₊
  have hN (k : ℤ) (hk : k ∈ E) : (j - k).natAbs ≤ N := by
    apply Nat.le_floor
    have hdist : |(j : ℝ) - k| ≤ |(j : ℝ)| + |(k : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (j : ℝ) (-(k : ℝ))
    have hcast : ((j - k).natAbs : ℝ) = |(j : ℝ) - k| := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    rw [hcast]
    linarith [hE k hk]
  have hN3Y : ((N + 1 : ℕ) : ℝ) ≤ 3 * Y := by
    have hfloor := Nat.floor_le (show 0 ≤ 2 * Y by positivity)
    dsimp [N]
    push_cast
    linarith
  have hlogN : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log 3 + Real.log Y := by
    have h := Real.log_le_log (show (0 : ℝ) < (N + 1 : ℕ) by positivity) hN3Y
    rwa [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hYpos.ne'] at h
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h := integer_harmonic_row E j N hN
  have hH := harmonic_le_one_add_log (N + 1)
  nlinarith only [h, hH, hlogN, hlog3, hlogY2Y, hlog2Y]

/-- Moving the sample within its unit cell changes the reciprocal row by a factor ≤2. -/
theorem reciprocal_cell_distance (j k : ℤ) (t : ℤ → ℝ)
    (hj : (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1)
    (hk : (k : ℝ) ≤ t k ∧ t k ≤ (k : ℝ) + 1) :
    1 / (1 + |t j - t k|) ≤ 2 / (1 + |(j : ℝ) - k|) := by
  have hdiff : |(j : ℝ) - k| ≤ 1 + |t j - t k| := by
    apply abs_le.mpr
    have hleft := neg_abs_le (t j - t k)
    have hright := le_abs_self (t j - t k)
    constructor <;> linarith
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + |t j - t k|)
    (by positivity : 0 < 1 + |(j : ℝ) - k|)).mpr
  linarith [abs_nonneg (t j - t k)]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SparseRows
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Cardinality slack absorbs the square-root error of the Gram kernel. -/
theorem sparse_card_sqrt_le (Y U : ℝ) (E : Finset ℤ) (hY : 1 ≤ Y)
    (hU : Y ^ (0.6 : ℝ) ≤ U) (hE : (E.card : ℝ) ≤ Y ^ (0.05 : ℝ)) :
    (E.card : ℝ) * Real.sqrt Y ≤ U := by
  have hYpos : 0 < Y := by linarith
  calc
    _ ≤ Y ^ (0.05 : ℝ) * Real.sqrt Y :=
      mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _)
    _ = Y ^ ((0.05 : ℝ) + 1 / 2) := by rw [Real.sqrt_eq_rpow, Real.rpow_add hYpos]
    _ ≤ Y ^ (0.6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ ≤ U := hU

/-- The full-interval Gram estimate has logarithmic row sums for samples in integer cells. -/
theorem sparse_gram_rows (K Y U : ℝ) (E : Finset ℤ) (t : ℤ → ℝ)
    (hK : 0 < K) (hY : Real.exp 1 ≤ Y) (hU : Y ^ (0.6 : ℝ) ≤ U)
    (hcard : (E.card : ℝ) ≤ Y ^ (0.05 : ℝ))
    (hE : ∀ j ∈ E, |(j : ℝ)| ≤ Y)
    (hcell : ∀ j ∈ E, (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1)
    (hgram : ∀ z : ℝ, |z| ≤ 4 * Y →
      ‖dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z‖ ≤
        K * (U / (1 + |z|) + Real.sqrt (4 * Y))) :
    ∀ j ∈ E, ∑ k ∈ E,
      ‖dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) (t j - t k)‖ ≤
        20 * K * U * Real.log (2 * Y) := by
  have hY1 : 1 ≤ Y := by
    have h : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    exact h.trans hY
  have hYpos : 0 < Y := by linarith
  have hU1 : 1 ≤ U := (Real.one_le_rpow hY1 (by norm_num : (0 : ℝ) ≤ 0.6)).trans hU
  have hUpos : 0 < U := by linarith
  have hlogY : 1 ≤ Real.log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  have hlog : 1 ≤ Real.log (2 * Y) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hYpos.ne']
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have htime (j : ℤ) (hj : j ∈ E) : |t j| ≤ Y + 1 := by
    obtain ⟨hjlo, hjhi⟩ := abs_le.mp (hE j hj)
    apply abs_le.mpr
    constructor <;> linarith [(hcell j hj).1, (hcell j hj).2]
  have hdiff (j k : ℤ) (hj : j ∈ E) (hk : k ∈ E) : |t j - t k| ≤ 4 * Y := by
    have h := abs_add_le (t j) (-(t k))
    rw [abs_neg] at h
    change |t j - t k| ≤ |t j| + |t k| at h
    linarith [htime j hj, htime k hk]
  have hsqrt : Real.sqrt (4 * Y) = 2 * Real.sqrt Y := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hsmall := sparse_card_sqrt_le Y U E hY1 hU hcard
  intro j hj
  have hrecip : (∑ k ∈ E, 1 / (1 + |t j - t k|)) ≤ 16 * Real.log (2 * Y) := by
    calc
      _ ≤ ∑ k ∈ E, 2 / (1 + |(j : ℝ) - k|) := Finset.sum_le_sum
        (fun k hk => reciprocal_cell_distance j k t (hcell j hj) (hcell k hk))
      _ = 2 * ∑ k ∈ E, 1 / (1 + |(j : ℝ) - k|) := by
        simp only [div_eq_mul_inv, one_mul, Finset.mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (integer_harmonic_row_log E j Y hY (hE j hj) hE)
          (show (0 : ℝ) ≤ 2 by norm_num)
        nlinarith only [h]
  have hrecipU := mul_le_mul_of_nonneg_left hrecip hUpos.le
  have hsmall4 : (E.card : ℝ) * Real.sqrt (4 * Y) ≤ 2 * U := by
    rw [hsqrt]
    nlinarith only [hsmall]
  calc
    _ ≤ ∑ k ∈ E, K * (U / (1 + |t j - t k|) + Real.sqrt (4 * Y)) :=
      Finset.sum_le_sum (fun k hk => hgram _ (hdiff j k hj hk))
    _ = K * (U * (∑ k ∈ E, 1 / (1 + |t j - t k|)) +
        (E.card : ℝ) * Real.sqrt (4 * Y)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
    _ ≤ K * (16 * U * Real.log (2 * Y) + 2 * U) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hrecipU, hsmall4]) hK.le
    _ ≤ _ := by
      have hscale := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * U by positivity)
      have h : 16 * U * Real.log (2 * Y) + 2 * U ≤ 20 * U * Real.log (2 * Y) := by
        nlinarith only [hscale, hUpos]
      have h' := mul_le_mul_of_nonneg_left h hK.le
      convert h' using 1 <;> ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.IntervalMaxima
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Every closed unit interval has a genuine maximizing point for the finite polynomial. -/
theorem dp_unit_interval_max (s : Finset ℕ) (c : ℕ → ℂ) (j : ℤ) :
    ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ (j : ℝ) + 1 ∧
      (⨆ u : Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖dp s c u‖ ^ 2) = ‖dp s c t‖ ^ 2 := by
  have hcont : Continuous (fun t : ℝ => ‖dp s c t‖ ^ 2) := (continuous_dp s c).norm.pow 2
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)) hcont.continuousOn
  haveI : Nonempty (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := ⟨⟨t, ht⟩⟩
  have hbounded : BddAbove (Set.range (fun u : Set.Icc (j : ℝ) ((j : ℝ) + 1) =>
      ‖dp s c u‖ ^ 2)) := ⟨‖dp s c t‖ ^ 2, by
    rintro _ ⟨u, rfl⟩
    exact hmax u.property⟩
  refine ⟨t, ht.1, ht.2, le_antisymm ?_ ?_⟩
  · exact ciSup_le (fun u => hmax u.property)
  · exact le_ciSup hbounded ⟨t, ht⟩

/-- The supremum sum is exactly a sum at points in the original closed cells. -/
theorem dp_maximizing_samples (s : Finset ℕ) (c : ℕ → ℂ) (E : Finset ℤ) :
    ∃ t : ℤ → ℝ,
      (∀ j : ℤ, (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1) ∧
      (∑ j ∈ E, ⨆ u : Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖dp s c u‖ ^ 2) =
        ∑ j ∈ E, ‖dp s c (t j)‖ ^ 2 := by
  classical
  choose t ht using dp_unit_interval_max s c
  refine ⟨t, fun j => ⟨(ht j).1, (ht j).2.1⟩, ?_⟩
  exact Finset.sum_congr rfl (fun j _ => (ht j).2.2)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.Tasks
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- §4 sparse-gram-kernel: the full containing interval, never an arbitrary subset.
For |z|<1 use the number of terms. For 1≤|z|≤cU apply the first derivative
test to z log(v)/(2π), whose derivative stays below 1/2 in absolute value.
For cU<|z|≤Y apply the second derivative test, obtaining
O(sqrt(|z|)+U/sqrt(|z|))=O(sqrt(Y)). Handle both signs by conjugation.
The conversion between natural-index dp and integer-index e must retain
the ceiling/floor endpoints. Only the two P1 derivative fields are inputs. -/
def SparseGramKernelTask : Prop :=
  Blueprint.DerivativeTests → ∃ K : ℝ, 0 < K ∧ ∀ (Y U z : ℝ),
    1 ≤ U → U ≤ Y → |z| ≤ Y →
    ‖dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z‖ ≤
      K * (U / (1 + |z|) + Real.sqrt Y)

/-- §4 log-phase-sum on arbitrary subintervals. For |u|≤cN use the first
derivative test. Otherwise select 2≤k≤ceil(4/τ)+3 with
N^(k−2+1/10)≤|u|≤N^(k−1/10). For k=2 use the second derivative test.
For k>2 use k−2 van der Corput differences with integer shifts at most
floor(N^(1/(20k))). Their second derivatives are iterated integrals of the
kth log derivative and have constant sign and size between
c_k N^(−2+1/10) and C_k N^(−1/20). The second derivative bound is then
O(N^(1−1/40)). Zero-extend inside a containing interval of length O(N);
every correlation support is an interval. Iterate B_j²≤C(H⁻¹+B_(j+1)).
The final δ may be any smaller fixed positive exponent. All constants
must be uniform in q,a; a<q makes qy+a comparable to qN. -/
def LogPhaseSumTask : Prop :=
  Blueprint.DerivativeTests → ∀ τ : ℝ, 0 < τ →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (N lo hi u : ℝ) (q a : ℕ),
      x ^ (τ / 2) ≤ N → N ≤ lo → lo ≤ hi → hi ≤ 2 * N →
      1 ≤ q → a < q → 1 ≤ |u| → |u| ≤ x ^ (2 : ℕ) →
      ‖∑ y ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋,
        mellin (q * (y : ℝ) + a) u‖ ≤ K * N * (|u|⁻¹ + N ^ (-δ))

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SparseResidual
section
noncomputable section
open scoped BigOperators InnerProductSpace

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- §4 sparse residual, reduced to the full-interval Gram kernel task.
All other steps, including the closed-interval suprema, are proved here. -/
theorem sparse_residual_of_gram (hg : SparseGramKernelTask) :
    ∃ K Y₀ : ℝ, 0 < K ∧ 1 < Y₀ ∧
      ∀ (Y U A : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (E : Finset ℤ),
      Y₀ ≤ Y → Y ^ (0.6 : ℝ) ≤ U → U ≤ Y → 0 ≤ A →
      (∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) →
      sqNorm s c ≤ A / U → (E.card : ℝ) ≤ Y ^ (0.05 : ℝ) →
      (∀ j ∈ E, |(j : ℝ)| ≤ Y) →
      ∑ j ∈ E, ⨆ t : Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖dp s c t‖ ^ 2 ≤
        K * A * Real.log (2 * Y) := by
  classical
  obtain ⟨K, hK, hkernel⟩ := hg Blueprint.DerivativeTests_proof
  refine ⟨20 * K, Real.exp 1 + 1, by positivity, by linarith [Real.exp_pos 1], ?_⟩
  intro Y U A s c E hY hU hUY _hA hs hcoeff hcard hE
  have hYbig : Real.exp 1 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by
    have h : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    exact h.trans hYbig
  have hYpos : 0 < Y := by linarith
  have hU1 : 1 ≤ U := (Real.one_le_rpow hY1 (by norm_num : (0 : ℝ) ≤ 0.6)).trans hU
  have hUpos : 0 < U := by linarith
  let I := Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊
  have hSI : s ⊆ I := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hs n hn).1, Nat.le_floor (hs n hn).2⟩
  obtain ⟨t, ht, hsup⟩ := dp_maximizing_samples s c E
  have hgram : ∀ z : ℝ, |z| ≤ 4 * Y →
      ‖dp I (fun _ => 1) z‖ ≤ K * (U / (1 + |z|) + Real.sqrt (4 * Y)) := by
    intro z hz
    exact hkernel (4 * Y) U z hU1 (by linarith) hz
  have hrows := sparse_gram_rows K Y U E t hK hYbig hU hcard hE (fun j _ => ht j) hgram
  let R := 20 * K * U * Real.log (2 * Y)
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hframe := gram_bessel_bound E (fun j => mellinVector I (t j))
    (dpVector I (extendCoefficients s c)) R hR (by
      intro j hj
      simp_rw [mellinVector_gram]
      exact hrows j hj)
  have hsample (j : ℤ) :
      ⟪mellinVector I (t j), dpVector I (extendCoefficients s c)⟫_ℂ = dp s c (t j) := by
    rw [mellinVector_sample, dp_extend s I c hSI]
  rw [hsup]
  calc
    _ = ∑ j ∈ E, ‖⟪mellinVector I (t j), dpVector I (extendCoefficients s c)⟫_ℂ‖ ^ 2 := by
      simp_rw [hsample]
    _ ≤ R * ‖dpVector I (extendCoefficients s c)‖ ^ 2 := hframe
    _ = R * sqNorm s c := by rw [dpVector_norm_sq, sqNorm_extend s I c hSI]
    _ ≤ R * (A / U) := mul_le_mul_of_nonneg_left hcoeff hR
    _ = (20 * K) * A * Real.log (2 * Y) := by
      dsimp [R]
      field_simp <;> ring

example (hg : SparseGramKernelTask) : Erdos821.Blueprint.Analytic.sparse_residual_statement :=
  sparse_residual_of_gram hg

end Erdos821.P5Core

end
end
