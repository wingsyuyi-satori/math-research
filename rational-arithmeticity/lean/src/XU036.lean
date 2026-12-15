module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU019
public import XU022
public import XU024
public import XU035
public import XUCommon

@[expose] public section

-- Source module Erdos821.P6Maj.Basic
section
noncomputable section
open Filter
open scoped ContDiff

namespace Erdos821.P6Maj
open Erdos821.Blueprint.Analytic

/-- The §5 Cauchy majorants. Only the lower e edge moves, by L^(-Cs),
so every derivative costs a fixed power of L per order. Cs and all these
costs are fixed before K₀. A scaled smoothTransition construction suffices. -/
def DyadicMajorantsTask : Prop :=
  ∀ Cs : ℝ, 0 < Cs → ∃ C : ℝ, 0 < C ∧ ∃ bounds : ℕ → ℝ,
    (∀ j, 0 ≤ bounds j) ∧ ∀ᶠ x : ℝ in atTop,
      ∃ etae etan : ℝ → ℝ,
        ContDiff ℝ ∞ etae ∧ ContDiff ℝ ∞ etan ∧
        Function.support etae ⊆ Set.Icc (L x ^ (-Cs) / 2) 2 ∧
        Function.support etan ⊆ Set.Icc (1 / 2) 4 ∧
        (∀ y, 0 ≤ etae y ∧ etae y ≤ 1 ∧ 0 ≤ etan y ∧ etan y ≤ 1) ∧
        (∀ y ∈ Set.Icc (L x ^ (-Cs)) 1, etae y = 1) ∧
        (∀ y ∈ Set.Icc 1 2, etan y = 1) ∧
        ∀ j y, ‖iteratedDeriv j etae y‖ ≤ bounds j * L x ^ (C * (j + 1)) ∧
          ‖iteratedDeriv j etan y‖ ≤ bounds j * L x ^ (C * (j + 1))

-- Helpers for the smoothTransition construction.

private lemma S_eventually_zero {y : ℝ} (hy : y < 0) :
    Real.smoothTransition =ᶠ[nhds y] fun _ => 0 := by
  have hmem : Set.Iio (0 : ℝ) ∈ nhds y := Iio_mem_nhds hy
  filter_upwards [hmem] with z hz
  exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)

private lemma S_eventually_one {y : ℝ} (hy : 1 < y) :
    Real.smoothTransition =ᶠ[nhds y] fun _ => 1 := by
  have hmem : Set.Ioi (1 : ℝ) ∈ nhds y := Ioi_mem_nhds hy
  filter_upwards [hmem] with z hz
  exact Real.smoothTransition.one_of_one_le (le_of_lt hz)

private lemma iteratedDeriv_S_zero_left {j : ℕ} (hj : j ≠ 0) {y : ℝ} (hy : y < 0) :
    iteratedDeriv j Real.smoothTransition y = 0 := by
  have h := (S_eventually_zero hy).iteratedDeriv_eq j
  simpa [hj] using h

private lemma iteratedDeriv_S_zero_right {j : ℕ} (hj : j ≠ 0) {y : ℝ} (hy : 1 < y) :
    iteratedDeriv j Real.smoothTransition y = 0 := by
  have h := (S_eventually_one hy).iteratedDeriv_eq j
  rw [iteratedDeriv_const] at h
  simp [hj] at h
  exact h

private lemma S_norm_le_one (y : ℝ) : ‖Real.smoothTransition y‖ ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg y
  have h1 := Real.smoothTransition.le_one y
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

private lemma exists_Sbound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖iteratedDeriv j Real.smoothTransition y‖ ≤ B := by
  by_cases hj : j = 0
  · subst hj
    refine ⟨1, zero_le_one, fun y => ?_⟩
    simpa using S_norm_le_one y
  · have hcont : Continuous (iteratedDeriv j Real.smoothTransition) := by
      have hS : ContDiff ℝ (∞ : ℕ∞ω) Real.smoothTransition :=
        Real.smoothTransition.contDiff
      exact hS.continuous_iteratedDeriv j (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn
        (f := iteratedDeriv j Real.smoothTransition) hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy0 : y < 0
    · rw [iteratedDeriv_S_zero_left hj hy0, norm_zero]
      exact le_max_right _ _
    · by_cases hy1 : 1 < y
      · rw [iteratedDeriv_S_zero_right hj hy1, norm_zero]
        exact le_max_right _ _
      · have hmem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_gt hy0, le_of_not_gt hy1⟩
        calc ‖iteratedDeriv j _ y‖ ≤ C := hC y hmem
          _ ≤ max C 0 := le_max_left _ _

-- Uniform bounds for the transition function itself.
private noncomputable def Sbound : ℕ → ℝ :=
  fun j => Classical.choose (exists_Sbound j)

private lemma hSbound_nonneg (j : ℕ) : 0 ≤ Sbound j :=
  (Classical.choose_spec (exists_Sbound j)).1

private lemma hSbound_le (j : ℕ) (y : ℝ) :
    ‖iteratedDeriv j Real.smoothTransition y‖ ≤ Sbound j :=
  (Classical.choose_spec (exists_Sbound j)).2 y

-- Affine reparametrizations.
private lemma iteratedDeriv_affine (a b : ℝ) (j : ℕ) (y : ℝ) :
    iteratedDeriv j (fun y : ℝ => Real.smoothTransition (a * y + b)) y =
      a ^ j * iteratedDeriv j Real.smoothTransition (a * y + b) := by
  have hg : ContDiff ℝ ((j : ℕ) : ℕ∞ω)
      (fun z : ℝ => Real.smoothTransition (z + b)) := by
    have hS : ContDiff ℝ ((j : ℕ) : ℕ∞ω) Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := ⊤)).of_le (by exact_mod_cast le_top)
    have haff : ContDiff ℝ ((j : ℕ) : ℕ∞ω) (fun z : ℝ => z + b) := by fun_prop
    exact hS.comp haff
  have hscale := iteratedDeriv_comp_const_mul (𝕜 := ℝ) (n := j)
    (f := fun z : ℝ => Real.smoothTransition (z + b)) hg a
  have htrans := iteratedDeriv_comp_add_const (𝕜 := ℝ) (n := j)
    (f := Real.smoothTransition) (s := b)
  have heq : (fun y : ℝ => Real.smoothTransition (a * y + b))
      = (fun y : ℝ => (fun z : ℝ => Real.smoothTransition (z + b)) (a * y)) := rfl
  rw [heq, congrFun hscale y]
  congr 1
  have h2 := congrFun htrans (a * y)
  simpa using h2

private lemma norm_iteratedDeriv_affine_le (a b : ℝ) (i : ℕ) (y : ℝ) :
    ‖iteratedDeriv i (fun y : ℝ => Real.smoothTransition (a * y + b)) y‖ ≤
      |a| ^ i * Sbound i := by
  rw [iteratedDeriv_affine a b i y]
  calc ‖a ^ i * iteratedDeriv i Real.smoothTransition (a * y + b)‖
      = ‖a ^ i‖ * ‖iteratedDeriv i Real.smoothTransition (a * y + b)‖ := norm_mul _ _
    _ = |a| ^ i * ‖iteratedDeriv i Real.smoothTransition (a * y + b)‖ := by
        rw [Real.norm_eq_abs, abs_pow]
    _ ≤ |a| ^ i * Sbound i := by
        exact mul_le_mul_of_nonneg_left (hSbound_le i _)
          (pow_nonneg (abs_nonneg _) _)

private lemma contDiff_affine_S (a b : ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun y : ℝ => Real.smoothTransition (a * y + b)) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma contDiffAt_affine_S (a b : ℝ) (j : ℕ) (y : ℝ) :
    ContDiffAt ℝ ((j : ℕ) : ℕ∞ω)
      (fun y : ℝ => Real.smoothTransition (a * y + b)) y :=
  ((contDiff_affine_S a b).contDiffAt).of_le (by exact_mod_cast le_top)

-- Product bound in terms of the uniform transition bounds.
private lemma norm_iteratedDeriv_mul_affine (a1 b1 a2 b2 : ℝ) (j : ℕ) (y : ℝ) :
    ‖iteratedDeriv j
        (fun y : ℝ => Real.smoothTransition (a1 * y + b1) *
          Real.smoothTransition (a2 * y + b2)) y‖ ≤
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (|a1| ^ i * Sbound i) * (|a2| ^ (j - i) * Sbound (j - i)) := by
  have h1 := contDiffAt_affine_S a1 b1 j y
  have h2 := contDiffAt_affine_S a2 b2 j y
  have hmul := iteratedDeriv_mul (𝕜 := ℝ) (n := j)
    (f := fun y : ℝ => Real.smoothTransition (a1 * y + b1))
    (g := fun y : ℝ => Real.smoothTransition (a2 * y + b2)) h1 h2
  have heq : (fun y : ℝ => Real.smoothTransition (a1 * y + b1) *
      Real.smoothTransition (a2 * y + b2))
      = ((fun y : ℝ => Real.smoothTransition (a1 * y + b1)) *
        (fun y : ℝ => Real.smoothTransition (a2 * y + b2))) := by
    rfl
  rw [heq, hmul]
  calc ‖∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * iteratedDeriv i _ y * iteratedDeriv (j - i) _ y‖
      ≤ ∑ i ∈ Finset.range (j + 1),
        ‖(j.choose i : ℝ) * iteratedDeriv i _ y * iteratedDeriv (j - i) _ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (|a1| ^ i * Sbound i) * (|a2| ^ (j - i) * Sbound (j - i)) := by
        apply Finset.sum_le_sum
        intro i _
        have hc : (0 : ℝ) ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
        have hri := norm_iteratedDeriv_affine_le a1 b1 i y
        have hfa := norm_iteratedDeriv_affine_le a2 b2 (j - i) y
        calc ‖(j.choose i : ℝ) * iteratedDeriv i _ y * iteratedDeriv (j - i) _ y‖
            = ‖(j.choose i : ℝ)‖ * (‖iteratedDeriv i _ y‖ * ‖iteratedDeriv (j - i) _ y‖) := by
              rw [norm_mul, norm_mul]
              ring
          _ = (j.choose i : ℝ) * (‖iteratedDeriv i _ y‖ * ‖iteratedDeriv (j - i) _ y‖) := by
              rw [Real.norm_eq_abs, abs_of_nonneg hc]
          _ ≤ (j.choose i : ℝ) * ((|a1| ^ i * Sbound i) * (|a2| ^ (j - i) * Sbound (j - i))) := by
              apply mul_le_mul_of_nonneg_left _ hc
              exact mul_le_mul hri hfa (norm_nonneg _)
                (mul_nonneg (pow_nonneg (abs_nonneg _) _) (hSbound_nonneg _))
          _ = _ := by ring

-- The concrete bump functions.
private noncomputable def riseE (δ : ℝ) : ℝ → ℝ :=
  fun y => Real.smoothTransition ((2 / δ) * y + (-1))

private noncomputable def fallE : ℝ → ℝ :=
  fun y => Real.smoothTransition ((-1) * y + 2)

private noncomputable def riseN : ℝ → ℝ :=
  fun y => Real.smoothTransition (2 * y + (-1))

private noncomputable def fallN : ℝ → ℝ :=
  fun y => Real.smoothTransition (((-1) / 2) * y + 2)

private noncomputable def etaeOf (δ : ℝ) : ℝ → ℝ :=
  fun y => riseE δ y * fallE y

private noncomputable def etanOf : ℝ → ℝ :=
  fun y => riseN y * fallN y

private lemma contDiff_riseE (δ : ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (riseE δ) :=
  contDiff_affine_S _ _

private lemma contDiff_fallE : ContDiff ℝ (∞ : ℕ∞ω) fallE :=
  contDiff_affine_S _ _

private lemma contDiff_riseN : ContDiff ℝ (∞ : ℕ∞ω) riseN :=
  contDiff_affine_S _ _

private lemma contDiff_fallN : ContDiff ℝ (∞ : ℕ∞ω) fallN :=
  contDiff_affine_S _ _

private lemma contDiff_etaeOf (δ : ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (etaeOf δ) :=
  (contDiff_riseE δ).mul contDiff_fallE

private lemma contDiff_etanOf : ContDiff ℝ (∞ : ℕ∞ω) etanOf :=
  contDiff_riseN.mul contDiff_fallN

-- Pointwise range for each factor.
private lemma riseE_nonneg (δ y : ℝ) : 0 ≤ riseE δ y :=
  Real.smoothTransition.nonneg _
private lemma riseE_le_one (δ y : ℝ) : riseE δ y ≤ 1 :=
  Real.smoothTransition.le_one _
private lemma fallE_nonneg (y : ℝ) : 0 ≤ fallE y :=
  Real.smoothTransition.nonneg _
private lemma fallE_le_one (y : ℝ) : fallE y ≤ 1 :=
  Real.smoothTransition.le_one _
private lemma riseN_nonneg (y : ℝ) : 0 ≤ riseN y :=
  Real.smoothTransition.nonneg _
private lemma riseN_le_one (y : ℝ) : riseN y ≤ 1 :=
  Real.smoothTransition.le_one _
private lemma fallN_nonneg (y : ℝ) : 0 ≤ fallN y :=
  Real.smoothTransition.nonneg _
private lemma fallN_le_one (y : ℝ) : fallN y ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma riseE_eq_zero (δ : ℝ) (hδ : 0 < δ) {y : ℝ} (hy : y < δ / 2) :
    riseE δ y = 0 := by
  unfold riseE
  apply Real.smoothTransition.zero_of_nonpos
  have hae : (0 : ℝ) < 2 / δ := div_pos zero_lt_two hδ
  have h1 : (2 / δ) * y < (2 / δ) * (δ / 2) :=
    mul_lt_mul_of_pos_left hy hae
  have h2 : (2 / δ) * (δ / 2) = 1 := by field_simp
  linarith

private lemma riseE_eq_one (δ : ℝ) (hδ : 0 < δ) {y : ℝ} (hy : δ ≤ y) :
    riseE δ y = 1 := by
  unfold riseE
  apply Real.smoothTransition.one_of_one_le
  have hae : (0 : ℝ) ≤ 2 / δ := le_of_lt (div_pos zero_lt_two hδ)
  have h1 : (2 / δ) * δ ≤ (2 / δ) * y :=
    mul_le_mul_of_nonneg_left hy hae
  have h2 : (2 / δ) * δ = 2 := by field_simp
  linarith

private lemma fallE_eq_zero {y : ℝ} (hy : 2 < y) : fallE y = 0 := by
  unfold fallE
  apply Real.smoothTransition.zero_of_nonpos
  linarith

private lemma fallE_eq_one {y : ℝ} (hy : y ≤ 1) : fallE y = 1 := by
  unfold fallE
  apply Real.smoothTransition.one_of_one_le
  linarith

private lemma riseN_eq_zero {y : ℝ} (hy : y < 1 / 2) : riseN y = 0 := by
  unfold riseN
  apply Real.smoothTransition.zero_of_nonpos
  linarith

private lemma riseN_eq_one {y : ℝ} (hy : 1 ≤ y) : riseN y = 1 := by
  unfold riseN
  apply Real.smoothTransition.one_of_one_le
  linarith

private lemma fallN_eq_zero {y : ℝ} (hy : 4 < y) : fallN y = 0 := by
  unfold fallN
  apply Real.smoothTransition.zero_of_nonpos
  linarith

private lemma fallN_eq_one {y : ℝ} (hy : y ≤ 2) : fallN y = 1 := by
  unfold fallN
  apply Real.smoothTransition.one_of_one_le
  linarith

private lemma etaeOf_eq_zero_left (δ : ℝ) (hδ : 0 < δ) {y : ℝ} (hy : y < δ / 2) :
    etaeOf δ y = 0 := by
  unfold etaeOf
  rw [riseE_eq_zero δ hδ hy, zero_mul]

private lemma etaeOf_eq_zero_right (δ : ℝ) {y : ℝ} (hy : 2 < y) :
    etaeOf δ y = 0 := by
  unfold etaeOf
  rw [fallE_eq_zero hy, mul_zero]

private lemma etanOf_eq_zero_left {y : ℝ} (hy : y < 1 / 2) : etanOf y = 0 := by
  unfold etanOf
  rw [riseN_eq_zero hy, zero_mul]

private lemma etanOf_eq_zero_right {y : ℝ} (hy : 4 < y) : etanOf y = 0 := by
  unfold etanOf
  rw [fallN_eq_zero hy, mul_zero]

private lemma etaeOf_eq_one (δ : ℝ) (hδ : 0 < δ) {y : ℝ}
    (hy1 : δ ≤ y) (hy2 : y ≤ 1) : etaeOf δ y = 1 := by
  unfold etaeOf
  rw [riseE_eq_one δ hδ hy1, fallE_eq_one hy2, one_mul]

private lemma etanOf_eq_one {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    etanOf y = 1 := by
  unfold etanOf
  rw [riseN_eq_one hy1, fallN_eq_one hy2, one_mul]

private lemma etaeOf_nonneg (δ y : ℝ) : 0 ≤ etaeOf δ y :=
  mul_nonneg (riseE_nonneg _ _) (fallE_nonneg _)

private lemma etaeOf_le_one (δ y : ℝ) : etaeOf δ y ≤ 1 := by
  have h1 := riseE_le_one δ y
  have h2 := fallE_le_one y
  have h0 := fallE_nonneg y
  calc riseE δ y * fallE y ≤ 1 * fallE y :=
        mul_le_mul_of_nonneg_right h1 h0
    _ = fallE y := one_mul _
    _ ≤ 1 := h2

private lemma etanOf_nonneg (y : ℝ) : 0 ≤ etanOf y :=
  mul_nonneg (riseN_nonneg _) (fallN_nonneg _)

private lemma etanOf_le_one (y : ℝ) : etanOf y ≤ 1 := by
  have h1 := riseN_le_one y
  have h2 := fallN_le_one y
  have h0 := fallN_nonneg y
  calc riseN y * fallN y ≤ 1 * fallN y :=
        mul_le_mul_of_nonneg_right h1 h0
    _ = fallN y := one_mul _
    _ ≤ 1 := h2

private lemma support_etaeOf (δ : ℝ) (hδ : 0 < δ) :
    Function.support (etaeOf δ) ⊆ Set.Icc (δ / 2) 2 := by
  intro y hy
  simp only [Function.mem_support, ne_eq] at hy
  by_cases h1 : y < δ / 2
  · exfalso; exact hy (etaeOf_eq_zero_left δ hδ h1)
  · by_cases h2 : 2 < y
    · exfalso; exact hy (etaeOf_eq_zero_right δ h2)
    · exact ⟨le_of_not_gt h1, le_of_not_gt h2⟩

private lemma support_etanOf :
    Function.support etanOf ⊆ Set.Icc (1 / 2) 4 := by
  intro y hy
  simp only [Function.mem_support, ne_eq] at hy
  by_cases h1 : y < 1 / 2
  · exfalso; exact hy (etanOf_eq_zero_left h1)
  · by_cases h2 : 4 < y
    · exfalso; exact hy (etanOf_eq_zero_right h2)
    · exact ⟨le_of_not_gt h1, le_of_not_gt h2⟩

-- Absolute values of the fixed scalings.
private lemma abs_two_div (δ : ℝ) (hδ : 0 < δ) : |2 / δ| = 2 / δ :=
  abs_of_pos (div_pos zero_lt_two hδ)

private lemma abs_neg_one : |(-1 : ℝ)| = 1 := by simp

private lemma abs_neg_half : |(((-1) / 2) : ℝ)| = 1 / 2 := by norm_num

private lemma abs_two : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two

-- Coefficient bounds built from the uniform transition bounds.
private noncomputable def Be (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * 2 ^ i * Sbound i * Sbound (j - i)

private noncomputable def Bn (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * 2 ^ i * ((1 / 2 : ℝ) ^ (j - i)) * Sbound i * Sbound (j - i)

private noncomputable def majorBounds (j : ℕ) : ℝ := max (Be j) (Bn j)

private lemma term_nonneg_e (j i : ℕ) :
    0 ≤ (j.choose i : ℝ) * 2 ^ i * Sbound i * Sbound (j - i) := by
  have hC : (0 : ℝ) ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ i := pow_nonneg (by norm_num) _
  have hSi : (0 : ℝ) ≤ Sbound i := hSbound_nonneg _
  have hSj : (0 : ℝ) ≤ Sbound (j - i) := hSbound_nonneg _
  exact mul_nonneg (mul_nonneg (mul_nonneg hC h2) hSi) hSj

private lemma term_nonneg_n (j i : ℕ) :
    0 ≤ (j.choose i : ℝ) * 2 ^ i * ((1 / 2 : ℝ) ^ (j - i)) * Sbound i * Sbound (j - i) := by
  have hC : (0 : ℝ) ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ i := pow_nonneg (by norm_num) _
  have h12 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j - i) := pow_nonneg (by norm_num) _
  have hSi : (0 : ℝ) ≤ Sbound i := hSbound_nonneg _
  have hSj : (0 : ℝ) ≤ Sbound (j - i) := hSbound_nonneg _
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC h2) h12) hSi) hSj

private lemma Be_nonneg (j : ℕ) : 0 ≤ Be j :=
  Finset.sum_nonneg fun i _ => term_nonneg_e j i

private lemma Bn_nonneg (j : ℕ) : 0 ≤ Bn j :=
  Finset.sum_nonneg fun i _ => term_nonneg_n j i

private lemma majorBounds_nonneg (j : ℕ) : 0 ≤ majorBounds j :=
  le_trans (Be_nonneg j) (le_max_left _ _)

private lemma norm_etanOf_le_Bn (j : ℕ) (y : ℝ) :
    ‖iteratedDeriv j etanOf y‖ ≤ Bn j := by
  have h := norm_iteratedDeriv_mul_affine (2 : ℝ) (-1) (((-1) / 2) : ℝ) (2 : ℝ) j y
  rw [abs_two, abs_neg_half] at h
  have heq : etanOf =
      (fun y : ℝ => Real.smoothTransition (2 * y + (-1)) *
        Real.smoothTransition (((-1) / 2) * y + 2)) := by
    rfl
  rw [heq]
  have hsum : (∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (2 ^ i * Sbound i) * ((1 / 2 : ℝ) ^ (j - i) * Sbound (j - i)))
      = Bn j := by
    unfold Bn
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← hsum]
  exact h

private lemma norm_etaeOf_le_abs (δ : ℝ) (hδ : 0 < δ) (j : ℕ) (y : ℝ) :
    ‖iteratedDeriv j (etaeOf δ) y‖ ≤
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ((2 / δ) ^ i * Sbound i) * Sbound (j - i) := by
  have h := norm_iteratedDeriv_mul_affine (2 / δ) (-1) (-1 : ℝ) (2 : ℝ) j y
  rw [abs_two_div δ hδ, abs_neg_one] at h
  have heq : etaeOf δ =
      (fun y : ℝ => Real.smoothTransition ((2 / δ) * y + (-1)) *
        Real.smoothTransition ((-1) * y + 2)) := by
    rfl
  rw [heq]
  have hsum : (∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ((2 / δ) ^ i * Sbound i) * ((1 : ℝ) ^ (j - i) * Sbound (j - i)))
      = ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ((2 / δ) ^ i * Sbound i) * Sbound (j - i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp [one_pow]
  rw [← hsum]
  exact h

private lemma pow_two_div_delta (x Cs : ℝ) (hLpos : 0 < L x) (i : ℕ) :
    ((2 / (L x ^ (-Cs))) ^ i : ℝ) = 2 ^ i * L x ^ (Cs * (i : ℝ)) := by
  have hLnonneg : 0 ≤ L x := le_of_lt hLpos
  have hδ : L x ^ (-Cs) = (L x ^ Cs)⁻¹ := Real.rpow_neg hLnonneg Cs
  have hδinv : (L x ^ (-Cs))⁻¹ = L x ^ Cs := by
    rw [hδ, inv_inv]
  have h2δ : (2 : ℝ) / (L x ^ (-Cs)) = 2 * L x ^ Cs := by
    rw [div_eq_mul_inv, hδinv]
  rw [h2δ, mul_pow]
  congr 1
  rw [← Real.rpow_natCast _ i, ← Real.rpow_mul hLnonneg]

private lemma exp_le_aux (Cs : ℝ) (hCs : 0 < Cs) (j i : ℕ) (hi : i ≤ j) :
    Cs * (i : ℝ) ≤ (Cs + 1) * ((j : ℝ) + 1) := by
  have hij : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi
  calc Cs * (i : ℝ) ≤ Cs * (j : ℝ) :=
        mul_le_mul_of_nonneg_left hij (le_of_lt hCs)
    _ ≤ (Cs + 1) * ((j : ℝ) + 1) := by
        have heq : (Cs + 1) * ((j : ℝ) + 1) = Cs * (j : ℝ) + (Cs + (j : ℝ) + 1) := by
          ring
        rw [heq]
        apply le_add_of_nonneg_right
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        linarith

private lemma eventually_one_le_L : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := by
  have h : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 1 ≤ x :=
    Filter.eventually_ge_atTop _
  filter_upwards [h] with x hx
  have hlog : Real.log (Real.exp 1) ≤ Real.log x :=
    Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hlog
  show 1 ≤ L x
  rw [show L x = Real.log x from rfl]
  linarith

theorem DyadicMajorantsTask_proof : DyadicMajorantsTask := by
  intro Cs hCs
  refine ⟨Cs + 1, by linarith, majorBounds, majorBounds_nonneg, ?_⟩
  filter_upwards [eventually_one_le_L] with x hx
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hx
  have hδpos0 : 0 < L x ^ (-Cs) := Real.rpow_pos_of_pos hLpos _
  set δ : ℝ := L x ^ (-Cs) with hδdef
  have hδpos : 0 < δ := hδpos0
  refine ⟨etaeOf δ, etanOf, contDiff_etaeOf δ, contDiff_etanOf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- support etae
    have h := support_etaeOf δ hδpos
    simpa [hδdef] using h
  · exact support_etanOf
  · intro y
    exact ⟨etaeOf_nonneg δ y, etaeOf_le_one δ y, etanOf_nonneg y, etanOf_le_one y⟩
  · intro y hy
    simp only [Set.mem_Icc] at hy
    have hy1 : δ ≤ y := by rw [hδdef]; exact hy.1
    exact etaeOf_eq_one δ hδpos hy1 hy.2
  · intro y hy
    simp only [Set.mem_Icc] at hy
    exact etanOf_eq_one hy.1 hy.2
  · intro j y
    constructor
    · -- etae derivative bound
      have hCpos : (0 : ℝ) < Cs + 1 := by linarith
      have hj1pos : (0 : ℝ) < ((j : ℝ) + 1) := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        linarith
      have hExpNonneg : (0 : ℝ) ≤ (Cs + 1) * ((j : ℝ) + 1) :=
        le_of_lt (mul_pos hCpos hj1pos)
      have hLpow1 : (1 : ℝ) ≤ L x ^ ((Cs + 1) * ((j : ℝ) + 1)) :=
        Real.one_le_rpow hx hExpNonneg
      have hLpow_nonneg : (0 : ℝ) ≤ L x ^ ((Cs + 1) * ((j : ℝ) + 1)) :=
        Real.rpow_nonneg (le_of_lt hLpos) _
      have h_abs := norm_etaeOf_le_abs δ hδpos j y
      -- rewrite (2/δ)^i
      have hpow_eq : ∀ i ∈ Finset.range (j + 1),
          ((2 / δ) ^ i : ℝ) = 2 ^ i * L x ^ (Cs * (i : ℝ)) := by
        intro i _
        rw [hδdef]
        exact pow_two_div_delta x Cs hLpos i
      -- each term bound
      have hterm : ∀ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ((2 / δ) ^ i * Sbound i) * Sbound (j - i)
            ≤ ((j.choose i : ℝ) * 2 ^ i * Sbound i * Sbound (j - i))
              * L x ^ ((Cs + 1) * ((j : ℝ) + 1)) := by
        intro i hi
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hexp := exp_le_aux Cs hCs j i hi_le
        have hrpow := Real.rpow_le_rpow_of_exponent_le hx hexp
        have hcoeff : (0 : ℝ) ≤ (j.choose i : ℝ) * 2 ^ i * Sbound i * Sbound (j - i) :=
          term_nonneg_e j i
        have hpow_rw : ((2 / δ) ^ i : ℝ) = 2 ^ i * L x ^ (Cs * (i : ℝ)) :=
          hpow_eq i hi
        calc (j.choose i : ℝ) * ((2 / δ) ^ i * Sbound i) * Sbound (j - i)
            = ((j.choose i : ℝ) * 2 ^ i * Sbound i * Sbound (j - i))
              * L x ^ (Cs * (i : ℝ)) := by
              rw [hpow_rw]; ring
          _ ≤ ((j.choose i : ℝ) * 2 ^ i * Sbound i * Sbound (j - i))
              * L x ^ ((Cs + 1) * ((j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hrpow hcoeff
      have hsum_le : (∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ((2 / δ) ^ i * Sbound i) * Sbound (j - i))
          ≤ Be j * L x ^ ((Cs + 1) * ((j : ℝ) + 1)) := by
        calc (∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * ((2 / δ) ^ i * Sbound i) * Sbound (j - i))
            ≤ ∑ i ∈ Finset.range (j + 1),
              (((j.choose i : ℝ) * 2 ^ i * Sbound i * Sbound (j - i))
                * L x ^ ((Cs + 1) * ((j : ℝ) + 1))) :=
              Finset.sum_le_sum hterm
          _ = Be j * L x ^ ((Cs + 1) * ((j : ℝ) + 1)) := by
              unfold Be
              rw [Finset.sum_mul]
      have hBe_le : Be j ≤ majorBounds j := le_max_left _ _
      calc ‖iteratedDeriv j (etaeOf δ) y‖
          ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ((2 / δ) ^ i * Sbound i) * Sbound (j - i) := h_abs
        _ ≤ Be j * L x ^ ((Cs + 1) * ((j : ℝ) + 1)) := hsum_le
        _ ≤ majorBounds j * L x ^ ((Cs + 1) * ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hBe_le hLpow_nonneg
    · -- etan derivative bound
      have hCpos : (0 : ℝ) < Cs + 1 := by linarith
      have hj1pos : (0 : ℝ) < ((j : ℝ) + 1) := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        linarith
      have hExpNonneg : (0 : ℝ) ≤ (Cs + 1) * ((j : ℝ) + 1) :=
        le_of_lt (mul_pos hCpos hj1pos)
      have hLpow1 : (1 : ℝ) ≤ L x ^ ((Cs + 1) * ((j : ℝ) + 1)) :=
        Real.one_le_rpow hx hExpNonneg
      have hBn := norm_etanOf_le_Bn j y
      have hBn_le : Bn j ≤ majorBounds j := le_max_right _ _
      have hMb : (0 : ℝ) ≤ majorBounds j := majorBounds_nonneg j
      calc ‖iteratedDeriv j etanOf y‖
          ≤ Bn j := hBn
        _ ≤ majorBounds j := hBn_le
        _ = majorBounds j * 1 := (mul_one _).symm
        _ ≤ majorBounds j * L x ^ ((Cs + 1) * ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hLpow1 hMb


example : DyadicMajorantsTask := DyadicMajorantsTask_proof

end Erdos821.P6Maj

end
end

-- Source module Erdos821.S56.Majorants
section
namespace Erdos821.S56Core

theorem dyadic_majorants : DyadicMajorantsTask :=
  Erdos821.P6Maj.DyadicMajorantsTask_proof

example : DyadicMajorantsTask = Erdos821.P6Maj.DyadicMajorantsTask := rfl


end Erdos821.S56Core

end

-- Source module Erdos821.P6Off.Convolution
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

set_option backward.isDefEq.respectTransparency false in
/-- Reindex three positive factors without changing the endpoint coefficient. -/
theorem triple_factor_sum (N : ℕ) (hN : N ≠ 0) (f : ℕ → ℕ → ℕ → ℂ) :
    (∑ mh ∈ N.divisorsAntidiagonal, ∑ pr ∈ mh.2.divisorsAntidiagonal,
      f mh.1 pr.1 pr.2) =
    ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 N,
      if m * p * r = N then f m p r else 0 := by
  let s := N.divisorsAntidiagonal.sigma (fun mh => mh.2.divisorsAntidiagonal)
  let t := (((Finset.Icc 1 N).product (Finset.Icc 1 N)).product
    (Finset.Icc 1 N)).filter (fun mpr => mpr.1.1 * mpr.1.2 * mpr.2 = N)
  calc
    _ = ∑ a ∈ s, f a.1.1 a.2.1 a.2.2 := by rw [Finset.sum_sigma']
    _ = ∑ a ∈ t, f a.1.1 a.1.2 a.2 := by
      apply Finset.sum_bij (fun a _ => ((a.1.1, a.2.1), a.2.2))
      · intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_sigma.mp ha
        obtain ⟨heq1, _⟩ := Nat.mem_divisorsAntidiagonal.mp ha1
        obtain ⟨heq2, hpos⟩ := Nat.mem_divisorsAntidiagonal.mp ha2
        have hm : 0 < a.1.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal ha1)
        have hp : 0 < a.2.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal ha2)
        have hr : 0 < a.2.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal ha2)
        have heq : a.1.1 * a.2.1 * a.2.2 = N := by rw [Nat.mul_assoc, heq2, heq1]
        have hmle : a.1.1 ≤ N := by
          rw [← heq, Nat.mul_assoc]
          exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hr)
        have hple : a.2.1 ≤ N := by
          rw [← heq]
          calc
            a.2.1 ≤ a.1.1 * a.2.1 := Nat.le_mul_of_pos_left _ hm
            _ ≤ a.1.1 * a.2.1 * a.2.2 := Nat.le_mul_of_pos_right _ hr
        have hrle : a.2.2 ≤ N := heq ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmle⟩,
            Finset.mem_Icc.mpr ⟨hp, hple⟩⟩, Finset.mem_Icc.mpr ⟨hr, hrle⟩⟩, heq⟩
      · intro a ha b hb hab
        obtain ⟨_, ha2⟩ := Finset.mem_sigma.mp ha
        obtain ⟨_, hb2⟩ := Finset.mem_sigma.mp hb
        have haeq := (Nat.mem_divisorsAntidiagonal.mp ha2).1
        have hbeq := (Nat.mem_divisorsAntidiagonal.mp hb2).1
        have hm : a.1.1 = b.1.1 := congrArg (fun v => v.1.1) hab
        have hp : a.2.1 = b.2.1 := congrArg (fun v => v.1.2) hab
        have hr : a.2.2 = b.2.2 := congrArg (fun v : (ℕ × ℕ) × ℕ => v.2) hab
        have hh : a.1.2 = b.1.2 := by rw [← haeq, ← hbeq, hp, hr]
        have hfirst : a.1 = b.1 := Prod.ext hm hh
        have hsecond : a.2 = b.2 := Prod.ext hp hr
        exact Sigma.ext hfirst (heq_of_eq hsecond)
      · intro b hb
        obtain ⟨hb0, heq⟩ := Finset.mem_filter.mp hb
        obtain ⟨hbmp, hbr⟩ := Finset.mem_product.mp hb0
        obtain ⟨hbm, hbp⟩ := Finset.mem_product.mp hbmp
        have hp : 0 < b.1.2 := (Finset.mem_Icc.mp hbp).1
        have hr : 0 < b.2 := (Finset.mem_Icc.mp hbr).1
        refine ⟨⟨(b.1.1, b.1.2 * b.2), (b.1.2, b.2)⟩, ?_, rfl⟩
        exact Finset.mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
          ⟨by simpa [Nat.mul_assoc] using heq, hN⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hp hr).ne'⟩⟩
      · intro a _
        rfl
    _ = _ := by
      simp only [t, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]

/-- The outside part is a product of positive prime powers even at n=0. -/
theorem groupFreePart_ne_zero (G : PrimeGroups) (n : ℕ) : groupFreePart G n ≠ 0 := by
  unfold groupFreePart
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).ne_zero

/-- The literal endpoint is the convolution of its original m sequence with
its rough-slot coefficient. This identity preserves every coefficient twist. -/
theorem endpoint_as_convolution (G : PrimeGroups) (x : ℝ) (F : Endpoint) (n : ℕ) :
    endpoint G x F n =
      ∑ mh ∈ (groupFreePart G n).divisorsAntidiagonal,
        (F.alpha mh.1 * F.chi (mh.1 : ZMod F.modulus) * mellin mh.1 F.sigma₀) *
          roughCore x F.lo F.hi F.sigma₁ F.residual mh.2 := by
  symm
  calc
    _ = ∑ mh ∈ (groupFreePart G n).divisorsAntidiagonal,
        ∑ pr ∈ mh.2.divisorsAntidiagonal,
          if F.lo ≤ (pr.1 : ℝ) ∧ (pr.1 : ℝ) ≤ F.hi ∧ rough (W x) pr.1 then
            F.alpha mh.1 * F.chi (mh.1 : ZMod F.modulus) * mellin mh.1 F.sigma₀ *
              mellin pr.1 F.sigma₁ * F.residual pr.2 else 0 := by
      apply Finset.sum_congr rfl
      intro mh _
      unfold roughCore
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro pr _
      split_ifs <;> ring
    _ = _ := by
      rw [triple_factor_sum _ (groupFreePart_ne_zero G n) (fun m p r =>
        if F.lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ F.hi ∧ rough (W x) p then
          F.alpha m * F.chi (m : ZMod F.modulus) * mellin m F.sigma₀ *
            mellin p F.sigma₁ * F.residual r else 0)]
      unfold endpoint
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro r _
      by_cases heq : m * p * r = groupFreePart G n
      · simp [heq]
      · simp [heq]


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Discrepancy
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

theorem discrepancy_mono (x B B' : ℝ) (hx : 1 ≤ L x) (hB : B ≤ B')
    (a : ℕ → ℂ) (ha : discrepancy x B' a) : discrepancy x B a := by
  intro lo hi u r χ hlo hI hhi hr hrbound hu
  have hp : L x ^ B ≤ L x ^ B' := Real.rpow_le_rpow_of_exponent_le hx hB
  exact (ha lo hi u r χ hlo hI hhi hr (hrbound.trans hp) (hu.trans hp)).trans
    (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hB))

theorem restricted_bound (U M : ℝ) (a : ℕ → ℂ) (hM : 0 ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ M) : ∀ n, ‖restricted U a n‖ ≤ M := by
  intro n
  unfold restricted
  split_ifs
  · exact ha n
  · simpa using hM

theorem restricted_rough (U y : ℝ) (a : ℕ → ℂ)
    (ha : ∀ n, a n ≠ 0 → rough y n) :
    ∀ n, restricted U a n ≠ 0 → rough y n := by
  intro n hn
  unfold restricted at hn
  split_ifs at hn with h
  · exact ha n hn
  · exact False.elim (hn rfl)

theorem mem_dyad_iff (U : ℝ) (m : ℕ) :
    m ∈ dyad U ↔ U ≤ (m : ℝ) ∧ (m : ℝ) < 2 * U := by
  simp [dyad, Nat.ceil_le, Nat.lt_ceil]

theorem restricted_eq_on_dyad (U : ℝ) (a : ℕ → ℂ) (m : ℕ) (hm : m ∈ dyad U) :
    restricted U a m = a m := by
  exact if_pos ((mem_dyad_iff U m).mp hm)


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Endpoint
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

theorem groupFreePart_dvd (G : PrimeGroups) (n : ℕ) (hn : n ≠ 0) :
    groupFreePart G n ∣ n := by
  calc
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
        Finset.sdiff_subset
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

theorem groupFreePart_div (G : PrimeGroups) (n m : ℕ)
    (hn : n ≠ 0) (hm : m ∣ n) (hfree : GroupFree G m) :
    groupFreePart G n = m * groupFreePart G (n / m) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by intro h; apply hn; simpa [h] using hm)
  have hhpos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm) hmpos
  conv_lhs => rw [← Nat.mul_div_cancel' hm]
  exact groupFreePart_mul G m (n / m) hmpos hhpos hfree

/-- Group-free m coefficients make the endpoint convolution over actual
integer divisors identical to the convolution over the outside part. -/
theorem endpoint_as_actual_convolution (G : PrimeGroups) (x : ℝ) (F : Endpoint) (n : ℕ)
    (hn : n ≠ 0) (hfree : ∀ m, F.alpha m ≠ 0 → GroupFree G m) :
    endpoint G x F n =
      ∑ mh ∈ n.divisorsAntidiagonal,
        (F.alpha mh.1 * F.chi (mh.1 : ZMod F.modulus) * mellin mh.1 F.sigma₀) *
          roughCore x F.lo F.hi F.sigma₁ F.residual (groupFreePart G mh.2) := by
  let a := fun m => F.alpha m * F.chi (m : ZMod F.modulus) * mellin m F.sigma₀
  rw [endpoint_as_convolution]
  change (∑ mh ∈ (groupFreePart G n).divisorsAntidiagonal,
    a mh.1 * roughCore x F.lo F.hi F.sigma₁ F.residual mh.2) =
      ∑ mh ∈ n.divisorsAntidiagonal,
        a mh.1 * roughCore x F.lo F.hi F.sigma₁ F.residual (groupFreePart G mh.2)
  rw [Nat.sum_divisorsAntidiagonal (fun m h => a m * roughCore x F.lo F.hi F.sigma₁ F.residual h),
    Nat.sum_divisorsAntidiagonal (fun m h => a m * roughCore x F.lo F.hi F.sigma₁ F.residual (groupFreePart G h))]
  have hsub : (groupFreePart G n).divisors ⊆ n.divisors :=
    Nat.divisors_subset_of_dvd hn (groupFreePart_dvd G n hn)
  calc
    _ = ∑ m ∈ (groupFreePart G n).divisors,
        a m * roughCore x F.lo F.hi F.sigma₁ F.residual (groupFreePart G (n / m)) := by
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hα : F.alpha m = 0
      · simp [a, hα]
      · have hmdiv : m ∣ n := Nat.dvd_of_mem_divisors (hsub hm)
        have hmpos : 0 < m := Nat.pos_of_ne_zero (by intro h; apply hn; simpa [h] using hmdiv)
        have heq := groupFreePart_div G n m hn hmdiv (hfree m hα)
        rw [heq, Nat.mul_div_cancel_left _ hmpos]
    _ = ∑ m ∈ n.divisors,
        a m * roughCore x F.lo F.hi F.sigma₁ F.residual (groupFreePart G (n / m)) := by
      apply Finset.sum_subset hsub
      intro m hm hmnot
      have hα : F.alpha m = 0 := by
        by_contra hα
        have heq := groupFreePart_div G n m hn (Nat.dvd_of_mem_divisors hm) (hfree m hα)
        apply hmnot
        exact Nat.mem_divisors.mpr ⟨heq ▸ dvd_mul_right m _, groupFreePart_ne_zero G n⟩
      simp [a, hα]
    _ = _ := rfl


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Twists
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

theorem mellin_add (n s t : ℝ) : mellin n (s + t) = mellin n s * mellin n t := by
  simp [Blueprint.Analytic.mellin, mul_add, add_mul, Complex.exp_add]

theorem star_mellin (n t : ℝ) : star (mellin n t) = mellin n (-t) := by
  simp [Blueprint.Analytic.mellin, Complex.star_def, ← Complex.exp_conj] <;> congr 1 <;> ring

theorem mellin_mul_neg (n t : ℝ) : mellin n t * mellin n (-t) = 1 := by
  rw [← mellin_add]
  simp [Blueprint.Analytic.mellin]

/-- Conjugation changes the rough-slot frequency and residual together. -/
theorem star_roughCore (x lo hi sigma : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    star (roughCore x lo hi sigma c n) =
      roughCore x lo hi (-sigma) (fun r => star (c r)) n := by
  unfold roughCore
  simp only [star_sum]
  apply Finset.sum_congr rfl
  intro pr _
  split_ifs
  · simp only [star_mul, star_mellin]
    ring
  · simp

/-- Mellin exponents after cross-pairing. -/
theorem endpoint_twist_factor (m h : ℝ) (hm : 0 < m) (hh : 0 < h) (rho xi : ℝ) :
    mellin (m * h) (-rho) * mellin m (rho + xi) =
      mellin m xi * mellin h (-rho) := by
  rw [Erdos821.P5Core.mellin_mul _ _ _ hm hh, mellin_add]
  calc
    _ = (mellin m rho * mellin m (-rho)) * mellin m xi * mellin h (-rho) := by ring
    _ = _ := by rw [mellin_mul_neg]; ring


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.ShiftEndpoints
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- Both §5 endpoints use the original restricted alpha and the conjugated
residual, with only explicit character and Mellin factors changed. -/
def shiftEndpoint (U lo hi rho sigma xi : ℝ) (c alpha : ℕ → ℂ)
    (r : ℕ) (hr : 0 < r) (chi : DirichletCharacter ℂ r) : Endpoint where
  alpha := restricted U alpha
  residual := fun n => star (c n)
  modulus := r
  positive := hr
  chi := chi
  sigma₀ := rho + xi
  sigma₁ := -sigma
  lo := lo
  hi := hi

theorem star_real_cast (a : ℝ) : star (a : ℂ) = (a : ℂ) := by
  simp [Complex.star_def]

/-- Exact endpoint identification before the outer shifted correlation is summed. -/
theorem shiftEndpoint_identity (P : Geometry) (G : PrimeGroups)
    (x U lo hi rho sigma xi : ℝ) (c alpha : ℕ → ℂ)
    (r : ℕ) (hr : 0 < r) (chi : DirichletCharacter ℂ r) (n : ℕ)
    (hn : n ≠ 0) (hfree : ∀ m, alpha m ≠ 0 → GroupFree G m) :
    mellin n (-rho) * endpoint G x (shiftEndpoint U lo hi rho sigma xi c alpha r hr chi) n *
        markWeight G P.q (fun _ => P.ell) n =
      ∑ mh ∈ n.divisorsAntidiagonal,
        (restricted U alpha mh.1 * chi (mh.1 : ZMod r) * mellin mh.1 xi) *
          star (hCoefficient P G x lo hi rho sigma c mh.2) := by
  have hfree' : ∀ m, (shiftEndpoint U lo hi rho sigma xi c alpha r hr chi).alpha m ≠ 0 →
      GroupFree G m := by
    intro m hm
    apply hfree m
    change restricted U alpha m ≠ 0 at hm
    intro hzero
    exact hm (by simp [restricted, hzero])
  rw [endpoint_as_actual_convolution G x _ n hn hfree', Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro mh hmh
  have heq := (Nat.mem_divisorsAntidiagonal.mp hmh).1
  have hmpos := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hmh)
  have hhpos := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hmh)
  by_cases hα : restricted U alpha mh.1 = 0
  · simp [shiftEndpoint, hα]
  · have hmf := hfree' mh.1 hα
    have hweight : markWeight G P.q (fun _ => P.ell) n =
        markWeight G P.q (fun _ => P.ell) mh.2 := by
      rw [← heq, markWeight_mul G mh.1 mh.2 hmf]
    have htwist : mellin n (-rho) * mellin mh.1 (rho + xi) =
        mellin mh.1 xi * mellin mh.2 (-rho) := by
      rw [← heq, Nat.cast_mul]
      exact endpoint_twist_factor _ _ (by exact_mod_cast hmpos) (by exact_mod_cast hhpos) rho xi
    simp only [shiftEndpoint, hCoefficient, star_mul, star_mellin, star_roughCore,
      star_real_cast, hweight]
    calc
      _ = (restricted U alpha mh.1 * chi (mh.1 : ZMod r)) *
          (mellin n (-rho) * mellin mh.1 (rho + xi)) *
          roughCore x lo hi (-sigma) (fun r => star (c r)) (groupFreePart G mh.2) *
          (markWeight G P.q (fun _ => P.ell) mh.2 : ℂ) := by ac_rfl
      _ = _ := by rw [htwist]; ac_rfl


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Correlation
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

def twistedHConvolution (P : Geometry) (G : PrimeGroups) (x U lo hi rho sigma xi : ℝ)
    (c alpha : ℕ → ℂ) (r : ℕ) (chi : DirichletCharacter ℂ r) (n : ℕ) : ℂ :=
  ∑ mh ∈ n.divisorsAntidiagonal,
    (restricted U alpha mh.1 * chi (mh.1 : ZMod r) * mellin mh.1 xi) *
      star (hCoefficient P G x lo hi rho sigma c mh.2)

def harmonicCutoff (psi : ℝ → ℂ) (t : ℝ) : ℂ := (t : ℂ) * psi t

/-- The separated determinant summand has the first endpoint conjugated and
exactly the frequencies rho+xi3 and -rho outside the endpoints. -/
theorem shifted_endpoint_product (P : Geometry) (G : PrimeGroups)
    (x U lo hi rho sigma xi1 xi2 xi3 : ℝ) (c alpha : ℕ → ℂ)
    (r : ℕ) (hr : 0 < r) (chi : DirichletCharacter ℂ r) (n n' : ℕ)
    (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hfree : ∀ m, alpha m ≠ 0 → GroupFree G m) :
    mellin n xi3 * star (twistedHConvolution P G x U lo hi rho sigma (-xi2) c alpha r chi n) *
      twistedHConvolution P G x U lo hi rho sigma xi1 c alpha r chi n' =
    mellin n (rho + xi3) * mellin n' (-rho) *
      star (endpoint G x (shiftEndpoint U lo hi rho sigma (-xi2) c alpha r hr chi) n) *
      endpoint G x (shiftEndpoint U lo hi rho sigma xi1 c alpha r hr chi) n' *
      markWeight G P.q (fun _ => P.ell) n * markWeight G P.q (fun _ => P.ell) n' := by
  unfold twistedHConvolution
  rw [← shiftEndpoint_identity P G x U lo hi rho sigma (-xi2) c alpha r hr chi n hn hfree,
    ← shiftEndpoint_identity P G x U lo hi rho sigma xi1 c alpha r hr chi n' hn' hfree]
  simp only [star_mul, star_mellin, neg_neg, star_real_cast, mellin_add]
  ac_rfl

/-- Exact harmonic normalization used by ShiftEstimate, including all signed
shift positivity guards and the literal finite z interval. -/
theorem separated_sum_eq_shiftCorrelation (P : Geometry) (G : PrimeGroups)
    (x U elo ehi rho sigma xi1 xi2 xi3 Z clo chi : ℝ) (c alpha : ℕ → ℂ)
    (r : ℕ) (hr : 0 < r) (character : DirichletCharacter ℂ r) (k : ℤ) (psi : ℝ → ℂ)
    (hZ : Z ≠ 0) (hfree : ∀ m, alpha m ≠ 0 → GroupFree G m) :
    (∑ z ∈ Finset.Icc ⌈clo * Z⌉₊ ⌊chi * Z⌋₊,
      if 0 < z ∧ 0 < (z : ℤ) + k then
        psi (z / Z) * mellin z xi3 *
          star (twistedHConvolution P G x U elo ehi rho sigma (-xi2) c alpha r character z) *
          twistedHConvolution P G x U elo ehi rho sigma xi1 c alpha r character ((z : ℤ) + k).toNat
      else 0) =
    (Z : ℂ) * shiftCorrelation P G x Z (rho + xi3) (-rho) k
      (shiftEndpoint U elo ehi rho sigma (-xi2) c alpha r hr character)
      (shiftEndpoint U elo ehi rho sigma xi1 c alpha r hr character)
      (harmonicCutoff psi) clo chi := by
  unfold shiftCorrelation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with hz
  · have hz0 : z ≠ 0 := hz.1.ne'
    have hz'0 : ((z : ℤ) + k).toNat ≠ 0 := by omega
    have hcast : (((z : ℤ) + k).toNat : ℝ) = ((z : ℤ) + k : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg hz.2.le
    rw [mul_assoc (psi _), mul_assoc (psi _), shifted_endpoint_product P G x U elo ehi rho sigma xi1 xi2 xi3
      c alpha r hr character z ((z : ℤ) + k).toNat hz0 hz'0 hfree]
    have hnormalize : (Z : ℂ) * (harmonicCutoff psi (z / Z) / (z : ℂ)) = psi (z / Z) := by
      unfold harmonicCutoff
      push_cast
      field_simp [show (Z : ℂ) ≠ 0 by exact_mod_cast hZ,
        show (z : ℂ) ≠ 0 by exact_mod_cast hz0]
    rw [hcast]
    push_cast
    rw [← hnormalize]
    ring
  · simp


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.DivisorDyad
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- The endpoint's actual alpha restriction gives exactly the same m sum as
an explicit dyadic range; no discrepancy is transferred to another sequence. -/
theorem restricted_divisor_sum (U : ℝ) (alpha f : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0) :
    (∑ m ∈ n.divisors, restricted U alpha m * f m) =
      ∑ m ∈ dyad U, if m ∣ n then alpha m * f m else 0 := by
  calc
    _ = ∑ m ∈ n.divisors.filter (fun m => m ∈ dyad U), alpha m * f m := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m ∈ dyad U
      · simp [restricted, (mem_dyad_iff U m).mp hm, hm]
      · have hnot : ¬(U ≤ (m : ℝ) ∧ (m : ℝ) < 2 * U) :=
          fun h => hm ((mem_dyad_iff U m).mpr h)
        simp [restricted, hm, hnot]
    _ = ∑ m ∈ (dyad U).filter (fun m => m ∈ n.divisors), alpha m * f m := by
      congr 1
      ext m
      simp [and_comm]
    _ = _ := by simp [Finset.sum_filter, Nat.mem_divisors, hn]

theorem twistedHConvolution_as_dyad (P : Geometry) (G : PrimeGroups)
    (x U lo hi rho sigma xi : ℝ) (c alpha : ℕ → ℂ) (r : ℕ)
    (chi : DirichletCharacter ℂ r) (n : ℕ) (hn : n ≠ 0) :
    twistedHConvolution P G x U lo hi rho sigma xi c alpha r chi n =
      ∑ m ∈ dyad U,
        if m ∣ n then (alpha m * chi (m : ZMod r) * mellin m xi) *
          star (hCoefficient P G x lo hi rho sigma c (n / m)) else 0 := by
  unfold twistedHConvolution
  rw [Nat.sum_divisorsAntidiagonal (fun m h =>
    (restricted U alpha m * chi (m : ZMod r) * mellin m xi) *
      star (hCoefficient P G x lo hi rho sigma c h))]
  calc
    _ = ∑ m ∈ n.divisors, restricted U alpha m *
        (chi (m : ZMod r) * mellin m xi * star (hCoefficient P G x lo hi rho sigma c (n / m))) := by
      apply Finset.sum_congr rfl
      intro m _
      ac_rfl
    _ = _ := by
      rw [restricted_divisor_sum U alpha _ n hn]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> ac_rfl


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Characters
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

theorem character_congruence_nat (r : ℕ) [NeZero r] (m m' : ℕ)
    (hm : IsUnit (m : ZMod r)) (hm' : IsUnit (m' : ZMod r)) :
    (if Nat.ModEq r m m' then (1 : ℂ) else 0) =
      (∑ chi : DirichletCharacter ℂ r, chi (m : ZMod r) * star (chi (m' : ZMod r))) /
        (r.totient : ℂ) := by
  simpa only [ZMod.natCast_eq_natCast_iff] using
    Erdos821.S56.character_congruence_proved r m m' hm hm'

/-- Exact character projection for two coefficient sequences supported on units. -/
theorem finite_character_projection (r : ℕ) [NeZero r] (s t : Finset ℕ) (f g : ℕ → ℂ)
    (hf : ∀ m, f m ≠ 0 → IsUnit (m : ZMod r))
    (hg : ∀ m, g m ≠ 0 → IsUnit (m : ZMod r)) :
    (∑ m ∈ s, ∑ m' ∈ t, if Nat.ModEq r m m' then f m * star (g m') else 0) =
      (r.totient : ℂ)⁻¹ * ∑ chi : DirichletCharacter ℂ r,
        (∑ m ∈ s, f m * chi (m : ZMod r)) * star (∑ m' ∈ t, g m' * chi (m' : ZMod r)) := by
  have hpoint (m m' : ℕ) :
      (if Nat.ModEq r m m' then f m * star (g m') else 0) =
        (r.totient : ℂ)⁻¹ * ∑ chi : DirichletCharacter ℂ r,
          (f m * chi (m : ZMod r)) * star (g m' * chi (m' : ZMod r)) := by
    by_cases hf0 : f m = 0
    · simp [hf0]
    by_cases hg0 : g m' = 0
    · simp [hg0]
    calc
      _ = (if Nat.ModEq r m m' then (1 : ℂ) else 0) * (f m * star (g m')) := by
        split_ifs <;> simp
      _ = _ := by
        rw [character_congruence_nat r m m' (hf m hf0) (hg m' hg0)]
        simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro chi _
        rw [star_mul]
        ring
  simp_rw [hpoint]
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := t) (t := (Finset.univ : Finset (DirichletCharacter ℂ r)))]
  rw [Finset.sum_comm (s := s) (t := (Finset.univ : Finset (DirichletCharacter ℂ r)))]
  apply Finset.sum_congr rfl
  intro chi _
  exact Finset.sum_comm


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Range
section
noncomputable section
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

/-- Algebraic z range from the enlarged smooth e,n ranges. -/
theorem cross_product_bounds (x U V E e n m m' h : ℝ)
    (hx : 32 ≤ x) (hU : 0 < U) (hV : 0 < V) (hE : 0 < E)
    (he : 0 < e) (hh : 0 < h)
    (hUVlo : x / 8 ≤ U * V) (hUVhi : U * V ≤ 8 * x)
    (hmlo : U ≤ m) (hmhi : m ≤ 2 * U)
    (hm'lo : U ≤ m') (hm'hi : m' ≤ 2 * U)
    (hnlo : V / 2 ≤ n) (hnhi : n ≤ 4 * V)
    (hehi : e ≤ 2 * E) (heq : m * n = 2 * e * h + 1) :
    U * x / (128 * E) ≤ m' * h ∧
      m' * h ≤ 64 * U * x / e := by
  have hxpos : 0 < x := by linarith
  have hmpos : 0 < m := hU.trans_le hmlo
  have hm'pos : 0 < m' := hU.trans_le hm'lo
  have hnpos : 0 < n := (half_pos hV).trans_le hnlo
  have hprodlo : x / 16 ≤ m * n := by
    have h := mul_le_mul hmlo hnlo (half_pos hV).le hmpos.le
    nlinarith [hUVlo]
  have hprodhi : m * n ≤ 64 * x := by
    have h := mul_le_mul hmhi hnhi hnpos.le (by positivity : 0 ≤ 2 * U)
    nlinarith [hUVhi]
  have hlow : x / 32 ≤ m * n - 1 := by nlinarith
  have hhigh : m * n - 1 ≤ 64 * x := by linarith
  have hcross : 2 * e * (m' * h) = m' * (m * n - 1) := by nlinarith [heq]
  have hzpos : 0 < m' * h := mul_pos hm'pos hh
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 128 * E)).mpr
    have hright := mul_le_mul hm'lo hlow (by positivity : 0 ≤ x / 32) hm'pos.le
    have hez := mul_le_mul_of_nonneg_right hehi hzpos.le
    nlinarith [hcross]
  · apply (le_div_iff₀ he).mpr
    have hright := mul_le_mul hm'hi hhigh (by nlinarith : 0 ≤ m * n - 1)
      (by positivity : 0 ≤ 2 * U)
    nlinarith [hcross]

/-- The logarithmic e scale converts the cross-product bounds to powers of L. -/
theorem cross_product_log_bounds (x U V e n m m' h K0 Cs : ℝ)
    (hx : 32 ≤ x) (hL : 0 < L x) (hU : 0 < U) (hV : 0 < V)
    (he : 0 < e) (hh : 0 < h)
    (hUVlo : x / 8 ≤ U * V) (hUVhi : U * V ≤ 8 * x)
    (hmlo : U ≤ m) (hmhi : m ≤ 2 * U)
    (hm'lo : U ≤ m') (hm'hi : m' ≤ 2 * U)
    (hnlo : V / 2 ≤ n) (hnhi : n ≤ 4 * V)
    (helo : U * L x ^ (-K0) * L x ^ (-Cs) / 2 ≤ e)
    (hehi : e ≤ 2 * (U * L x ^ (-K0))) (heq : m * n = 2 * e * h + 1) :
    x * L x ^ K0 / 128 ≤ m' * h ∧
      m' * h ≤ 128 * x * L x ^ (K0 + Cs) := by
  have hE : 0 < U * L x ^ (-K0) := mul_pos hU (Real.rpow_pos_of_pos hL _)
  obtain ⟨hlo, hhi⟩ := cross_product_bounds x U V (U * L x ^ (-K0)) e n m m' h
    hx hU hV hE he hh hUVlo hUVhi hmlo hmhi hm'lo hm'hi hnlo hnhi hehi heq
  constructor
  · convert hlo using 1
    rw [Real.rpow_neg hL.le]
    field_simp [hU.ne', (Real.rpow_pos_of_pos hL K0).ne']
  · have hmin : 0 < U * L x ^ (-K0) * L x ^ (-Cs) / 2 := by positivity
    have hzpos : 0 < m' * h := mul_pos (hU.trans_le hm'lo) hh
    apply hhi.trans
    calc
      _ ≤ 64 * U * x / (U * L x ^ (-K0) * L x ^ (-Cs) / 2) := by
        gcongr
      _ = _ := by
        rw [Real.rpow_neg hL.le K0, Real.rpow_neg hL.le Cs, Real.rpow_add hL]
        field_simp [hU.ne', (Real.rpow_pos_of_pos hL K0).ne',
          (Real.rpow_pos_of_pos hL Cs).ne']
        ring


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Precision
section
noncomputable section
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

def shiftCount (x K0 Cs : ℝ) : ℕ := ⌈L x ^ (K0 + Cs)⌉₊

/-- The logarithmic shift cutoff is large enough for all e in the smooth range. -/
theorem shiftCount_covers (x U K0 Cs : ℝ) (hL : 0 < L x) (hU : 0 < U) :
    U ≤ 2 * (U * L x ^ (-K0) * L x ^ (-Cs) / 2) * shiftCount x K0 Cs := by
  have hp : L x ^ (K0 + Cs) ≤ (shiftCount x K0 Cs : ℝ) := Nat.le_ceil _
  have hnegpos : 0 ≤ U * L x ^ (-K0) * L x ^ (-Cs) := by positivity
  calc
    U = (U * L x ^ (-K0) * L x ^ (-Cs)) * L x ^ (K0 + Cs) := by
      rw [Real.rpow_add hL, Real.rpow_neg hL.le K0, Real.rpow_neg hL.le Cs]
      field_simp [(Real.rpow_pos_of_pos hL K0).ne', (Real.rpow_pos_of_pos hL Cs).ne']
    _ ≤ (U * L x ^ (-K0) * L x ^ (-Cs)) * shiftCount x K0 Cs :=
      mul_le_mul_of_nonneg_left hp hnegpos
    _ = _ := by ring

/-- Both the shift count and its character modulus lie below W eventually. -/
theorem eventually_shiftCount_bounds (K0 Cs : ℝ) (hK : 0 < K0) (hCs : 0 < Cs) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ shiftCount x K0 Cs ∧
      (2 * shiftCount x K0 Cs : ℝ) ≤ L x ^ (K0 + Cs + 2) ∧
      (2 * shiftCount x K0 Cs : ℝ) ≤ W x := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hL.eventually (eventually_ge_atTop 2),
    eventually_log_rpow_le_W (K0 + Cs + 2)] with x hx hW
  have hLpos : 0 < L x := by linarith
  have hpowpos : 0 < L x ^ (K0 + Cs) := Real.rpow_pos_of_pos hLpos _
  have hpow1 : 1 ≤ L x ^ (K0 + Cs) := Real.one_le_rpow (by linarith) (by linarith)
  have hceil : (shiftCount x K0 Cs : ℝ) ≤ L x ^ (K0 + Cs) + 1 :=
    (Nat.ceil_lt_add_one hpowpos.le).le
  have hmul : (2 * shiftCount x K0 Cs : ℝ) ≤ L x ^ (K0 + Cs + 2) := by
    rw [Real.rpow_add hLpos (K0 + Cs) 2, Real.rpow_two]
    have hsq : (4 : ℝ) ≤ L x ^ (2 : ℕ) := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hsq hpowpos.le
    nlinarith
  refine ⟨?_, hmul, hmul.trans hW⟩
  exact Nat.one_le_ceil_iff.mpr hpowpos

theorem rough_unit_small_modulus (y : ℝ) (n r : ℕ)
    (hn : rough y n) (hr : 0 < r) (hsmall : (r : ℝ) ≤ y) : IsUnit (n : ZMod r) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpn hpr
  have hle : (p : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd hr hpr
  exact (not_lt_of_ge (hle.trans hsmall)) (hn.2 p hp hpn)


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.CharacterPairing
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- Character orthogonality pairs the two literal determinant factors into
shifted endpoint convolutions. The original alpha is supported on units. -/
theorem character_endpoint_pairing (P : Geometry) (G : PrimeGroups)
    (x U lo hi rho sigma xi1 xi2 : ℝ) (c alpha : ℕ → ℂ)
    (r n n' : ℕ) [NeZero r] (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hunit : ∀ m, alpha m ≠ 0 → IsUnit (m : ZMod r)) :
    (∑ m ∈ dyad U, ∑ m' ∈ dyad U,
      if m' ∣ n ∧ m ∣ n' ∧ Nat.ModEq r m m' then
        (alpha m * hCoefficient P G x lo hi rho sigma c (n / m')) *
          star (alpha m' * hCoefficient P G x lo hi rho sigma c (n' / m)) *
          mellin m xi1 * mellin m' xi2 else 0) =
    (r.totient : ℂ)⁻¹ * ∑ chi : DirichletCharacter ℂ r,
      star (twistedHConvolution P G x U lo hi rho sigma (-xi2) c alpha r chi n) *
        twistedHConvolution P G x U lo hi rho sigma xi1 c alpha r chi n' := by
  let f := fun m => if m ∣ n' then alpha m * mellin m xi1 *
    star (hCoefficient P G x lo hi rho sigma c (n' / m)) else 0
  let g := fun m => if m ∣ n then alpha m * mellin m (-xi2) *
    star (hCoefficient P G x lo hi rho sigma c (n / m)) else 0
  have hf : ∀ m, f m ≠ 0 → IsUnit (m : ZMod r) := by
    intro m hm
    apply hunit m
    intro hzero
    exact hm (by simp [f, hzero])
  have hg : ∀ m, g m ≠ 0 → IsUnit (m : ZMod r) := by
    intro m hm
    apply hunit m
    intro hzero
    exact hm (by simp [g, hzero])
  calc
    _ = ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
        if Nat.ModEq r m m' then f m * star (g m') else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro m' _
      by_cases hd : m' ∣ n <;> by_cases hd' : m ∣ n' <;>
        by_cases hc : Nat.ModEq r m m' <;>
        simp [f, g, hd, hd', hc, star_mul, star_mellin] <;> ring
    _ = _ := finite_character_projection r (dyad U) (dyad U) f g hf hg
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro chi _
      have hfchi : (∑ m ∈ dyad U, f m * chi (m : ZMod r)) =
          twistedHConvolution P G x U lo hi rho sigma xi1 c alpha r chi n' := by
        rw [twistedHConvolution_as_dyad P G x U lo hi rho sigma xi1 c alpha r chi n' hn']
        apply Finset.sum_congr rfl
        intro m _
        by_cases hd : m ∣ n'
        · simp only [f, hd, ite_true]
          ac_rfl
        · simp [f, hd]
      have hgchi : (∑ m ∈ dyad U, g m * chi (m : ZMod r)) =
          twistedHConvolution P G x U lo hi rho sigma (-xi2) c alpha r chi n := by
        rw [twistedHConvolution_as_dyad P G x U lo hi rho sigma (-xi2) c alpha r chi n hn]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hd : m ∣ n
        · simp only [g, hd, ite_true]
          ac_rfl
        · simp [g, hd]
      rw [hfchi, hgchi]
      ac_rfl


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.PulledCutoff
section
noncomputable section
open scoped BigOperators ContDiff
open Filter MeasureTheory

namespace Erdos821.P6Off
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

end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Localizer
section
noncomputable section
open scoped BigOperators ContDiff

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

def logBump : ContDiffBump (0 : Fin 3 → ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def logLocalizer : (Fin 3 → ℝ) → ℝ := logBump

def logCoordinates (U Z m m' z : ℝ) : Fin 3 → ℝ :=
  ![Real.log (m / U), Real.log (m' / U), Real.log (z / Z)]

theorem logLocalizer_contDiff : ContDiff ℝ ∞ logLocalizer := logBump.contDiff

theorem logLocalizer_support : Function.support logLocalizer ⊆ Metric.closedBall 0 2 := by
  rw [logLocalizer, logBump.support_eq]
  exact Metric.ball_subset_closedBall

theorem logLocalizer_compact : HasCompactSupport logLocalizer := logBump.hasCompactSupport

theorem logLocalizer_derivative_bounds :
    ∃ bounds : ℕ → ℝ, (∀ j, 0 ≤ bounds j) ∧
      ∀ j y, ‖iteratedFDeriv ℝ j logLocalizer y‖ ≤ bounds j := by
  have hb (j : ℕ) := logLocalizer_compact.exists_bound_iteratedFDeriv
    logLocalizer_contDiff j
  choose bounds hpos hb using hb
  exact ⟨bounds, hpos, fun j y => hb j j le_rfl y⟩

theorem abs_log_le_one {u : ℝ} (hlo : 1 / 2 ≤ u) (hhi : u ≤ 2) : |Real.log u| ≤ 1 := by
  have hpos : 0 < u := by linarith
  have hinv : u⁻¹ ≤ 2 := by
    calc
      _ ≤ (1 / 2 : ℝ)⁻¹ := by gcongr
      _ = 2 := by norm_num
  exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hpos],
    by linarith [Real.log_le_sub_one_of_pos hpos]⟩

theorem logLocalizer_one (U Z m m' z : ℝ)
    (hm : 1 / 2 ≤ m / U ∧ m / U ≤ 2)
    (hm' : 1 / 2 ≤ m' / U ∧ m' / U ≤ 2)
    (hz : 1 / 2 ≤ z / Z ∧ z / Z ≤ 2) :
    logLocalizer (logCoordinates U Z m m' z) = 1 := by
  apply logBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  fin_cases i <;> simp only [logCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Real.norm_eq_abs]
  · exact abs_log_le_one hm.1 hm.2
  · exact abs_log_le_one hm'.1 hm'.2
  · exact abs_log_le_one hz.1 hz.2

/-- Fourier separation leaves exactly the pulled-back weights on the ranges in use. -/
theorem pulledCutoff_on_ranges (U V Z E m m' z : ℝ) (k : ℤ) (etae etan : ℝ → ℝ)
    (hU : 0 < U) (hZ : 0 < Z) (hm : 0 < m) (hm' : 0 < m') (hz : 0 < z)
    (hloc : logLocalizer (logCoordinates U Z m m' z) = 1) :
    pulledCutoff U V Z E k etae etan logLocalizer (logCoordinates U Z m m' z) =
      (etae ((m' - m) / (2 * k * E)) *
        etan ((m' - m) * z / (k * m * m' * V) + 1 / (m * V)) : ℝ) := by
  have he1 : U * Real.exp (Real.log (m / U)) = m := by
    rw [Real.exp_log (div_pos hm hU)]
    field_simp
  have he2 : U * Real.exp (Real.log (m' / U)) = m' := by
    rw [Real.exp_log (div_pos hm' hU)]
    field_simp
  have he3 : Z * Real.exp (Real.log (z / Z)) = z := by
    rw [Real.exp_log (div_pos hz hZ)]
    field_simp
  have hloc' : logLocalizer ![Real.log (m / U), Real.log (m' / U), Real.log (z / Z)] = 1 := hloc
  simp [pulledCutoff, logCoordinates, he1, he2, he3, hloc']


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Phases
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

/-- The additive Fourier character in log(m/U) is a Mellin power and a
scalar of modulus one. -/
theorem e_log_div (xi m U : ℝ) (hm : 0 < m) (hU : 0 < U) :
    e (xi * Real.log (m / U)) =
      mellin m (2 * Real.pi * xi) * mellin U (-2 * Real.pi * xi) := by
  unfold Blueprint.Analytic.e Blueprint.Analytic.mellin
  rw [Real.log_div hm.ne' hU.ne', ← Complex.exp_add]
  congr 1
  push_cast
  ring

def phaseScalar (U Z : ℝ) (xi : Fin 3 → ℝ) : ℂ :=
  mellin U (-2 * Real.pi * (xi 0 + xi 1)) * mellin Z (-2 * Real.pi * xi 2)

@[simp] theorem norm_phaseScalar (U Z : ℝ) (xi : Fin 3 → ℝ) :
    ‖phaseScalar U Z xi‖ = 1 := by
  simp [phaseScalar, norm_mul, Erdos821.P5Core.norm_mellin]

/-- The exact three powers used by the shifted endpoints. -/
theorem e_logCoordinates (xi : Fin 3 → ℝ) (U Z m m' z : ℝ)
    (hU : 0 < U) (hZ : 0 < Z) (hm : 0 < m) (hm' : 0 < m') (hz : 0 < z) :
    e (∑ i, xi i * logCoordinates U Z m m' z i) =
      phaseScalar U Z xi * mellin m (2 * Real.pi * xi 0) *
        mellin m' (2 * Real.pi * xi 1) * mellin z (2 * Real.pi * xi 2) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, logCoordinates,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change e (xi 0 * Real.log (m / U) +
    (xi 1 * Real.log (m' / U) + xi 2 * Real.log (z / Z))) = _
  have he (s t : ℝ) : e (s + t) = e s * e t := by
    simp [Blueprint.Analytic.e, add_mul, mul_add, Complex.exp_add]
  rw [he, he, e_log_div _ _ _ hm hU, e_log_div _ _ _ hm' hU, e_log_div _ _ _ hz hZ]
  unfold phaseScalar
  have hfreq : -2 * Real.pi * (xi 0 + xi 1) = -2 * Real.pi * xi 0 + -2 * Real.pi * xi 1 := by ring
  rw [hfreq, mellin_add]
  ac_rfl


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.FrequencyPairing
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- A logarithmic Fourier atom in the literal determinant sum becomes the
character average of the two shifted endpoint convolutions. -/
theorem frequency_pair_at_z (P : Geometry) (G : PrimeGroups)
    (x U Z lo hi rho sigma : ℝ) (xi : Fin 3 → ℝ) (c alpha : ℕ → ℂ)
    (r n n' : ℕ) [NeZero r] (hU : 0 < U) (hZ : 0 < Z) (hn : 0 < n) (hn' : n' ≠ 0)
    (hunit : ∀ m, alpha m ≠ 0 → IsUnit (m : ZMod r)) :
    (∑ m ∈ dyad U, ∑ m' ∈ dyad U,
      if m' ∣ n ∧ m ∣ n' ∧ Nat.ModEq r m m' then
        (alpha m * hCoefficient P G x lo hi rho sigma c (n / m')) *
          star (alpha m' * hCoefficient P G x lo hi rho sigma c (n' / m)) *
          e (∑ i, xi i * logCoordinates U Z m m' n i) else 0) =
    phaseScalar U Z xi * mellin n (2 * Real.pi * xi 2) * (r.totient : ℂ)⁻¹ *
      ∑ chi : DirichletCharacter ℂ r,
        star (twistedHConvolution P G x U lo hi rho sigma (-2 * Real.pi * xi 1) c alpha r chi n) *
          twistedHConvolution P G x U lo hi rho sigma (2 * Real.pi * xi 0) c alpha r chi n' := by
  calc
    _ = phaseScalar U Z xi * mellin n (2 * Real.pi * xi 2) *
        (∑ m ∈ dyad U, ∑ m' ∈ dyad U,
          if m' ∣ n ∧ m ∣ n' ∧ Nat.ModEq r m m' then
            (alpha m * hCoefficient P G x lo hi rho sigma c (n / m')) *
              star (alpha m' * hCoefficient P G x lo hi rho sigma c (n' / m)) *
              mellin m (2 * Real.pi * xi 0) * mellin m' (2 * Real.pi * xi 1) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m' hm'
      have hmpos : (0 : ℝ) < m := hU.trans_le ((mem_dyad_iff U m).mp hm).1
      have hm'pos : (0 : ℝ) < m' := hU.trans_le ((mem_dyad_iff U m').mp hm').1
      split_ifs
      · rw [e_logCoordinates xi U Z m m' n hU hZ hmpos hm'pos (by exact_mod_cast hn)]
        ring
      · simp
    _ = _ := by
      rw [character_endpoint_pairing P G x U lo hi rho sigma (2 * Real.pi * xi 0)
        (2 * Real.pi * xi 1) c alpha r n n' hn.ne' hn' hunit]
      simp only [neg_mul, mul_assoc]


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Dyadic
section
noncomputable section
open scoped BigOperators ContDiff

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

/-- A fixed smooth transition from scale one-half to scale one. -/
def dyadicStep (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

/-- A fixed smooth dyadic partition function supported in [1/2,2]. -/
def dyadicCutoff (t : ℝ) : ℝ := dyadicStep t - dyadicStep (t / 2)

theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff := by
  unfold dyadicCutoff dyadicStep
  fun_prop

theorem dyadicCutoff_support : Function.support dyadicCutoff ⊆ Set.Icc (1 / 2) 2 := by
  intro t ht
  have hne : dyadicCutoff t ≠ 0 := ht
  constructor
  · by_contra h
    have ht : t < 1 / 2 := lt_of_not_ge h
    apply hne
    unfold dyadicCutoff dyadicStep
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · by_contra h
    have ht : 2 < t := lt_of_not_ge h
    apply hne
    unfold dyadicCutoff dyadicStep
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring

theorem dyadicCutoff_compact : HasCompactSupport dyadicCutoff :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc dyadicCutoff_support

/-- Fixed bounds for every derivative, chosen independently of all analytic precisions. -/
theorem dyadicCutoff_derivative_bounds :
    ∃ bounds : ℕ → ℝ, (∀ j, 0 ≤ bounds j) ∧
      ∀ j y, ‖iteratedDeriv j dyadicCutoff y‖ ≤ bounds j := by
  have hb (j : ℕ) := dyadicCutoff_compact.exists_bound_iteratedFDeriv
    dyadicCutoff_contDiff j
  choose bounds hpos hb using hb
  exact ⟨bounds, hpos, fun j y => by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb j j le_rfl y⟩

/-- The finite partition telescopes exactly. -/
theorem dyadicCutoff_sum (z Z : ℝ) (hZ : Z ≠ 0) (N : ℕ) :
    (∑ j ∈ Finset.range N, dyadicCutoff (z / (Z * 2 ^ j))) =
      dyadicStep (z / Z) - dyadicStep (z / (Z * 2 ^ N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, dyadicCutoff]
    have heq : z / (Z * 2 ^ N) / 2 = z / (Z * 2 ^ (N + 1)) := by
      rw [pow_succ]
      field_simp
    rw [heq]
    ring

/-- Partition of unity on every positive range covered by the chosen dyads. -/
theorem dyadicCutoff_sum_one (z Z : ℝ) (hZ : 0 < Z) (N : ℕ)
    (hlow : Z ≤ z) (hhigh : z ≤ Z * 2 ^ N / 2) :
    (∑ j ∈ Finset.range N, dyadicCutoff (z / (Z * 2 ^ j))) = 1 := by
  rw [dyadicCutoff_sum z Z hZ.ne' N]
  unfold dyadicStep
  have hlow' : 1 ≤ z / Z := (le_div_iff₀ hZ).mpr (by simpa using hlow)
  have hhigh' : z / (Z * 2 ^ N) ≤ 1 / 2 :=
    (div_le_iff₀ (mul_pos hZ (by positivity))).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.ZSupport
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P6Off

/-- A fixed dyadic cutoff reduces any larger positive integer truncation to
its literal support interval. -/
theorem sum_dyadic_support_interval (Z : ℝ) (hZ : 0 < Z) (N : ℕ) (hN : 2 * Z ≤ (N : ℝ))
    (psi : ℝ → ℂ) (hs : Function.support psi ⊆ Set.Icc (1 / 2) 2) (g : ℕ → ℂ) :
    (∑ z ∈ Finset.Icc 1 N, psi (z / Z) * g z) =
      ∑ z ∈ Finset.Icc ⌈(1 / 2 : ℝ) * Z⌉₊ ⌊2 * Z⌋₊, psi (z / Z) * g z := by
  have hlow : 1 ≤ ⌈(1 / 2 : ℝ) * Z⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  have hhigh : ⌊2 * Z⌋₊ ≤ N := Nat.floor_le_of_le hN
  symm
  apply Finset.sum_subset
  · intro z hz
    obtain ⟨hzlo, hzhi⟩ := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨hlow.trans hzlo, hzhi.trans hhigh⟩
  · intro z hz hznot
    have hzero : psi (z / Z) = 0 := by
      by_contra hne
      have hrange := hs hne
      apply hznot
      refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩
      · exact (le_div_iff₀ hZ).mp hrange.1
      · exact (div_le_iff₀ hZ).mp hrange.2
    simp [hzero]

theorem dyadicCutoff_complex_support :
    Function.support (fun t => (dyadicCutoff t : ℂ)) ⊆ Set.Icc (1 / 2) 2 := by
  intro t ht
  apply dyadicCutoff_support
  intro hzero
  exact ht (by simp [hzero])


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Average
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P6Off

/-- The exact totient normalization makes character averaging cost-free. -/
theorem norm_character_average_le (r : ℕ) [NeZero r]
    (f : DirichletCharacter ℂ r → ℂ) (M : ℝ) (hbound : ∀ chi, ‖f chi‖ ≤ M) :
    ‖(r.totient : ℂ)⁻¹ * ∑ chi : DirichletCharacter ℂ r, f chi‖ ≤ M := by
  have hphi : 0 < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  have hcard : Fintype.card (DirichletCharacter ℂ r) = r.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
  have hsum : ‖∑ chi : DirichletCharacter ℂ r, f chi‖ ≤ (r.totient : ℝ) * M := by
    calc
      _ ≤ ∑ chi : DirichletCharacter ℂ r, ‖f chi‖ := norm_sum_le _ _
      _ ≤ ∑ _chi : DirichletCharacter ℂ r, M := Finset.sum_le_sum (fun chi _ => hbound chi)
      _ = _ := by simp [hcard]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (r.totient : ℝ)⁻¹ * ((r.totient : ℝ) * M) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hphi.le)
    _ = _ := by field_simp


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.ShiftBound
section
noncomputable section
open scoped BigOperators ContDiff
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

def dyadicHarmonicCutoff (t : ℝ) : ℂ := (t : ℂ) * (dyadicCutoff t : ℂ)

theorem dyadicHarmonicCutoff_contDiff : ContDiff ℝ ∞ dyadicHarmonicCutoff := by
  exact (Complex.ofRealCLM.contDiff).mul
    (Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)

theorem dyadicHarmonicCutoff_support :
    Function.support dyadicHarmonicCutoff ⊆ Set.Icc (1 / 2) 2 := by
  intro t ht
  apply dyadicCutoff_support
  intro hzero
  apply ht
  simp [dyadicHarmonicCutoff, hzero]

theorem dyadicHarmonicCutoff_derivative_bounds :
    ∃ bounds : ℕ → ℝ, (∀ j, 0 ≤ bounds j) ∧
      ∀ j y, ‖iteratedDeriv j dyadicHarmonicCutoff y‖ ≤ bounds j := by
  have hc : HasCompactSupport dyadicHarmonicCutoff :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc dyadicHarmonicCutoff_support
  have hb (j : ℕ) := hc.exists_bound_iteratedFDeriv dyadicHarmonicCutoff_contDiff j
  choose bounds hpos hb using hb
  exact ⟨bounds, hpos, fun j y => by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb j j le_rfl y⟩

theorem shiftEndpoint_bound (x U lo hi rho sigma xi C tau eta : ℝ) (c alpha : ℕ → ℂ)
    (r : ℕ) (hr : 0 < r) (chi : DirichletCharacter ℂ r)
    (htau : 0 < tau) (htaueta : tau < eta) (heta : eta < 1 / 4)
    (hcoef : ∀ n, ‖alpha n‖ ≤ L x ^ C ∧ ‖c n‖ ≤ L x ^ C)
    (hrough : ∀ n, alpha n ≠ 0 → rough (W x) n)
    (hrbound : (r : ℝ) ≤ L x ^ C) (hfreq0 : |rho + xi| ≤ L x ^ C)
    (hfreq1 : |sigma| ≤ L x ^ C)
    (hlo : x ^ tau ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ x ^ eta) :
    EndpointBound x C tau eta (shiftEndpoint U lo hi rho sigma xi c alpha r hr chi) := by
  refine ⟨htau, htaueta, heta, ?_, ?_, hrbound, hfreq0, ?_, hlo, hlohi, hhi⟩
  · intro n
    refine ⟨restricted_bound U _ alpha
      ((norm_nonneg (alpha 0)).trans (hcoef 0).1) (fun n => (hcoef n).1) n, ?_⟩
    simpa [shiftEndpoint] using (hcoef n).2
  · exact restricted_rough U (W x) alpha hrough
  · simpa [shiftEndpoint] using hfreq1

/-- Uniform ShiftEstimate application after the exact endpoint identification.
The dyadic cutoff and its derivative data are fixed before B. -/
theorem separated_correlation_bound (hshift : ShiftEstimate) (P : Geometry)
    (D C tau eta : ℝ) (hD : 0 < D) (hC : 0 < C) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (U lo hi rho sigma xi1 xi2 xi3 Z : ℝ)
        (c alpha : ℕ → ℂ) (r : ℕ) (hr : 0 < r)
        (character : DirichletCharacter ℂ r) (k : ℤ),
        Admissible P x G →
        EndpointBound x C tau eta (shiftEndpoint U lo hi rho sigma (-xi2) c alpha r hr character) →
        EndpointBound x C tau eta (shiftEndpoint U lo hi rho sigma xi1 c alpha r hr character) →
        k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
        x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
        0 < Z → |rho + xi3| ≤ L x ^ C → |rho| ≤ L x ^ C →
        (∀ m, alpha m ≠ 0 → GroupFree G m) → discrepancy x B (restricted U alpha) →
        ‖∑ z ∈ Finset.Icc ⌈(1 / 2 : ℝ) * Z⌉₊ ⌊2 * Z⌋₊,
          if 0 < z ∧ 0 < (z : ℤ) + k then
            (dyadicCutoff (z / Z) : ℂ) * mellin z xi3 *
              star (twistedHConvolution P G x U lo hi rho sigma (-xi2) c alpha r character z) *
              twistedHConvolution P G x U lo hi rho sigma xi1 c alpha r character ((z : ℤ) + k).toNat
          else 0‖ ≤ K * Z * L x ^ (-D) := by
  obtain ⟨bounds, hbounds, hderiv⟩ := dyadicHarmonicCutoff_derivative_bounds
  obtain ⟨B, K, hB, hK, hbound⟩ := hshift P D C tau eta (1 / 2) 2 bounds hD hC (by norm_num)
  refine ⟨B, K, hB, hK, ?_⟩
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hbound, hL.eventually (eventually_ge_atTop 1)] with x hbound hx
  intro G U lo hi rho sigma xi1 xi2 xi3 Z c alpha r hr character k hG hF hH hk hkbound hZlo hZhi hZ hfreq3 hrho hfree hdisc
  have hcut : CutoffBound x C (1 / 2) 2 dyadicHarmonicCutoff bounds := by
    refine ⟨dyadicHarmonicCutoff_contDiff, dyadicHarmonicCutoff_support, ?_⟩
    intro j y
    exact (hderiv j y).trans (by
      have hone : 1 ≤ L x ^ (C * (j + 1)) := Real.one_le_rpow hx (by positivity)
      simpa using mul_le_mul_of_nonneg_left hone (hbounds j))
  have hb := hbound G _ _ k Z (rho + xi3) (-rho) dyadicHarmonicCutoff hG hF hH hk hkbound
    hZlo hZhi hfreq3 (by simpa using hrho) hcut hdisc
  rw [separated_sum_eq_shiftCorrelation P G x U lo hi rho sigma xi1 xi2 xi3 Z (1 / 2) 2
    c alpha r hr character k (fun t => (dyadicCutoff t : ℂ)) hZ.ne' hfree]
  change ‖(Z : ℂ) * shiftCorrelation P G x Z (rho + xi3) (-rho) k _ _ dyadicHarmonicCutoff (1 / 2) 2‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  calc
    _ ≤ Z * (K * L x ^ (-D)) := mul_le_mul_of_nonneg_left hb hZ.le
    _ = _ := by ring


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.FrequencyDyad
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic Erdos821.S56Core

def frequencyDyad (P : Geometry) (G : PrimeGroups) (x U Z lo hi rho sigma : ℝ)
    (xi : Fin 3 → ℝ) (N r : ℕ) (k : ℤ) (c alpha : ℕ → ℂ) : ℂ :=
  ∑ z ∈ Finset.Icc 1 N,
    if 0 < (z : ℤ) + k then
      (dyadicCutoff (z / Z) : ℂ) *
        ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
          if m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat ∧ Nat.ModEq r m m' then
            (alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
              star (alpha m' * hCoefficient P G x lo hi rho sigma c (((z : ℤ) + k).toNat / m)) *
                e (∑ i, xi i * logCoordinates U Z m m' z i) else 0
    else 0

def dyadicSeparatedCorrelation (P : Geometry) (G : PrimeGroups)
    (x U lo hi rho sigma xi1 xi2 xi3 Z : ℝ) (c alpha : ℕ → ℂ)
    (r : ℕ) (chi : DirichletCharacter ℂ r) (k : ℤ) : ℂ :=
  ∑ z ∈ Finset.Icc ⌈(1 / 2 : ℝ) * Z⌉₊ ⌊2 * Z⌋₊,
    if 0 < z ∧ 0 < (z : ℤ) + k then
      (dyadicCutoff (z / Z) : ℂ) * mellin z xi3 *
        star (twistedHConvolution P G x U lo hi rho sigma (-xi2) c alpha r chi z) *
        twistedHConvolution P G x U lo hi rho sigma xi1 c alpha r chi ((z : ℤ) + k).toNat
    else 0

/-- Exact Fourier-frequency reduction on a fixed dyad, with no divisor or
congruence condition dropped. -/
theorem frequencyDyad_eq_character_average (P : Geometry) (G : PrimeGroups)
    (x U Z lo hi rho sigma : ℝ) (xi : Fin 3 → ℝ) (N r : ℕ) [NeZero r]
    (k : ℤ) (c alpha : ℕ → ℂ) (hU : 0 < U) (hZ : 0 < Z) (hN : 2 * Z ≤ (N : ℝ))
    (hunit : ∀ m, alpha m ≠ 0 → IsUnit (m : ZMod r)) :
    frequencyDyad P G x U Z lo hi rho sigma xi N r k c alpha =
      phaseScalar U Z xi * (r.totient : ℂ)⁻¹ * ∑ chi : DirichletCharacter ℂ r,
        dyadicSeparatedCorrelation P G x U lo hi rho sigma (2 * Real.pi * xi 0)
          (2 * Real.pi * xi 1) (2 * Real.pi * xi 2) Z c alpha r chi k := by
  let f := fun z : ℕ =>
    if 0 < (z : ℤ) + k then
      ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
        if m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat ∧ Nat.ModEq r m m' then
          (alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
            star (alpha m' * hCoefficient P G x lo hi rho sigma c (((z : ℤ) + k).toNat / m)) *
              e (∑ i, xi i * logCoordinates U Z m m' z i) else 0
    else 0
  have hform : frequencyDyad P G x U Z lo hi rho sigma xi N r k c alpha =
      ∑ z ∈ Finset.Icc 1 N, (dyadicCutoff (z / Z) : ℂ) * f z := by
    unfold frequencyDyad
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [f]
    split_ifs <;> simp
  rw [hform, sum_dyadic_support_interval Z hZ N hN _ dyadicCutoff_complex_support]
  unfold dyadicSeparatedCorrelation
  rw [Finset.sum_comm (s := (Finset.univ : Finset (DirichletCharacter ℂ r)))
    (t := Finset.Icc ⌈(1 / 2 : ℝ) * Z⌉₊ ⌊2 * Z⌋₊), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have hzpos : 0 < z :=
    (Nat.one_le_ceil_iff.mpr (by positivity : 0 < (1 / 2 : ℝ) * Z)).trans (Finset.mem_Icc.mp hz).1
  dsimp only [f]
  by_cases hzk : 0 < (z : ℤ) + k
  · have hzk0 : ((z : ℤ) + k).toNat ≠ 0 := by omega
    simp only [hzk, hzpos, and_self, ite_true]
    rw [frequency_pair_at_z P G x U Z lo hi rho sigma xi c alpha r z
      ((z : ℤ) + k).toNat hU hZ hzpos hzk0 hunit]
    simp only [Finset.mul_sum, neg_mul]
    apply Finset.sum_congr rfl
    intro chi _
    ring
  · simp [hzk]


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.FourierSum
section
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

@[simp] theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simp [Blueprint.Analytic.e, Complex.norm_exp]

def frequencySum {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (y : ι → (Fin 3 → ℝ)) (xi : Fin 3 → ℝ) : ℂ :=
  ∑ i ∈ s, w i * e (∑ j, xi j * y i j)

theorem continuous_frequencySum {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (y : ι → (Fin 3 → ℝ)) : Continuous (frequencySum s w y) := by
  unfold frequencySum Blueprint.Analytic.e
  fun_prop

theorem norm_frequencySum_le {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (y : ι → (Fin 3 → ℝ)) (xi : Fin 3 → ℝ) :
    ‖frequencySum s w y xi‖ ≤ ∑ i ∈ s, ‖w i‖ := by
  simpa [frequencySum, norm_mul] using
    (norm_sum_le s (fun i => w i * e (∑ j, xi j * y i j)))

theorem integrable_frequencySum_mul {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (y : ι → (Fin 3 → ℝ)) (a : (Fin 3 → ℝ) → ℂ) (ha : Integrable a) :
    Integrable (fun xi => a xi * frequencySum s w y xi) :=
  ha.mul_bdd (continuous_frequencySum s w y).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_frequencySum_le s w y))

/-- A finite weighted sum may be passed through the exact Fourier integral. -/
theorem finite_Fourier_sum {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (y : ι → (Fin 3 → ℝ)) (F a : (Fin 3 → ℝ) → ℂ) (ha : Integrable a)
    (hF : ∀ t, F t = ∫ xi, a xi * e (∑ j, xi j * t j)) :
    (∑ i ∈ s, w i * F (y i)) = ∫ xi, a xi * frequencySum s w y xi := by
  have hphase_cont (i : ι) : Continuous (fun xi : Fin 3 → ℝ => e (∑ j, xi j * y i j)) := by
    unfold Blueprint.Analytic.e
    fun_prop
  have hphase (i : ι) : Integrable (fun xi : Fin 3 → ℝ => a xi * e (∑ j, xi j * y i j)) :=
    ha.mul_bdd (hphase_cont i).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun _ => le_of_eq (norm_e _)))
  calc
    _ = ∑ i ∈ s, ∫ xi, w i * (a xi * e (∑ j, xi j * y i j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hF, integral_const_mul]
    _ = ∫ xi, ∑ i ∈ s, w i * (a xi * e (∑ j, xi j * y i j)) :=
      (integral_finsetSum s (fun i _ => (hphase i).const_mul (w i))).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun xi => by
        simp only [frequencySum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring)

/-- The Fourier main range uses its correlation bound; the complement uses
an absolute finite-sum bound. Both pieces read the same coefficient measure. -/
theorem frequency_integral_bound {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (y : ι → (Fin 3 → ℝ)) (a : (Fin 3 → ℝ) → ℂ) (ha : Integrable a)
    (S : Set (Fin 3 → ℝ)) (hS : MeasurableSet S) (M : ℝ)
    (hmain : ∀ xi ∈ S, ‖frequencySum s w y xi‖ ≤ M) :
    ‖∫ xi, a xi * frequencySum s w y xi‖ ≤
      (∫ xi in S, ‖a xi‖) * M +
        (∫ xi in Sᶜ, ‖a xi‖) * ∑ i ∈ s, ‖w i‖ := by
  have hglobal := integrable_frequencySum_mul s w y a ha
  rw [← integral_add_compl hS hglobal]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ∫ xi in S, ‖a xi‖ * M := norm_integral_le_of_norm_le
        (ha.norm.integrableOn.mul_const M) (by
          filter_upwards [ae_restrict_mem hS] with xi hxi
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hmain xi hxi) (norm_nonneg _))
      _ = _ := integral_mul_const M _
  · calc
      _ ≤ ∫ xi in Sᶜ, ‖a xi‖ * ∑ i ∈ s, ‖w i‖ := norm_integral_le_of_norm_le
        (ha.norm.integrableOn.mul_const _) (Filter.Eventually.of_forall (fun xi => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_frequencySum_le s w y xi) (norm_nonneg _)))
      _ = _ := integral_mul_const _ _


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.DyadicScales
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

def dyadicCount (x C : ℝ) : ℕ := ⌈(2 * C + 1) * T x / Real.log 2⌉₊
def dyadicBase (x C : ℝ) : ℝ := x * L x ^ (-C)
def dyadicScale (x C : ℝ) (j : ℕ) : ℝ := dyadicBase x C * 2 ^ j

/-- The ceil precision costs a factor at most two in the last dyadic scale. -/
theorem dyadicCount_power_bounds (x C : ℝ) (hL : 2 ≤ L x) (hC : 0 < C) :
    L x ^ (2 * C + 1) ≤ (2 : ℝ) ^ dyadicCount x C ∧
      (2 : ℝ) ^ dyadicCount x C ≤ 2 * L x ^ (2 * C + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < L x := by linarith
  have hTnonneg : 0 ≤ T x := Real.log_nonneg (by linarith : 1 ≤ L x)
  have htpos : 0 ≤ (2 * C + 1) * T x / Real.log 2 := by
    positivity
  have hceilLo : (2 * C + 1) * T x / Real.log 2 ≤ (dyadicCount x C : ℝ) := Nat.le_ceil _
  have hceilHi : (dyadicCount x C : ℝ) ≤ (2 * C + 1) * T x / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one htpos).le
  have heq : (2 : ℝ) ^ ((2 * C + 1) * T x / Real.log 2) = L x ^ (2 * C + 1) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hLpos]
    congr 1
    unfold T
    field_simp
  constructor
  · rw [← heq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceilLo
  · calc
      _ = (2 : ℝ) ^ (dyadicCount x C : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ ((2 * C + 1) * T x / Real.log 2 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hceilHi
      _ = _ := by rw [Real.rpow_add (by norm_num), heq]; norm_num; ring

/-- All dyadic scales lie in a fixed logarithmic window and their number is
bounded by L². These parameters are chosen before the discrepancy precision. -/
theorem eventually_dyadic_scales (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop,
      0 < dyadicBase x C ∧ (dyadicCount x C : ℝ) ≤ L x ^ (2 : ℕ) ∧
      (∀ j ∈ Finset.range (dyadicCount x C),
        x * L x ^ (-(C + 2)) ≤ dyadicScale x C j ∧
          dyadicScale x C j ≤ x * L x ^ (C + 2)) ∧
      (∀ z : ℝ, x * L x ^ (-C) ≤ z → z ≤ x * L x ^ C →
        (∑ j ∈ Finset.range (dyadicCount x C), dyadicCutoff (z / dyadicScale x C j)) = 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually (eventually_ge_atTop 2),
    hL.eventually (eventually_ge_atTop ((2 * C + 1) / Real.log 2 + 1))] with x hx hL2 hLK
  have hLpos : 0 < L x := by linarith
  have hTnonneg : 0 ≤ T x := Real.log_nonneg (by linarith : 1 ≤ L x)
  have hbase : 0 < dyadicBase x C := mul_pos hx (Real.rpow_pos_of_pos hLpos _)
  obtain ⟨hpowLo, hpowHi⟩ := dyadicCount_power_bounds x C hL2 hC
  have htpos : 0 ≤ (2 * C + 1) * T x / Real.log 2 := by
    positivity
  have hceilHi : (dyadicCount x C : ℝ) ≤ (2 * C + 1) * T x / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one htpos).le
  refine ⟨hbase, ?_, ?_, ?_⟩
  · have hT : T x ≤ L x := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
    have hcoef : 0 ≤ (2 * C + 1) / Real.log 2 := by positivity
    have hcount : (dyadicCount x C : ℝ) ≤ ((2 * C + 1) / Real.log 2 + 1) * L x := by
      calc
        _ ≤ (2 * C + 1) / Real.log 2 * T x + 1 := by convert hceilHi using 1 <;> ring
        _ ≤ (2 * C + 1) / Real.log 2 * L x + L x :=
          add_le_add (mul_le_mul_of_nonneg_left hT hcoef) (by linarith)
        _ = _ := by ring
    exact hcount.trans (by nlinarith)
  · intro j hj
    have hjle : j ≤ dyadicCount x C := (Finset.mem_range.mp hj).le
    have hpowj : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ dyadicCount x C := pow_le_pow_right₀ (by norm_num) hjle
    constructor
    · calc
        _ ≤ dyadicBase x C := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L x) (by linarith)) hx.le
        _ ≤ _ := by
          unfold dyadicScale
          exact le_mul_of_one_le_right hbase.le (one_le_pow₀ (by norm_num))
    · calc
        _ ≤ dyadicBase x C * (2 * L x ^ (2 * C + 1)) :=
          mul_le_mul_of_nonneg_left (hpowj.trans hpowHi) hbase.le
        _ = 2 * x * L x ^ (C + 1) := by
          unfold dyadicBase
          have heq : L x ^ (-C) * L x ^ (2 * C + 1) = L x ^ (C + 1) := by
            rw [← Real.rpow_add hLpos]
            congr 1
            ring
          calc
            _ = 2 * x * (L x ^ (-C) * L x ^ (2 * C + 1)) := by ring
            _ = _ := by rw [heq]
        _ ≤ x * L x ^ (C + 2) := by
          rw [show C + 2 = (C + 1) + 1 by ring,
            Real.rpow_add hLpos (C + 1) 1, Real.rpow_one]
          have h := mul_le_mul_of_nonneg_left hL2
            (mul_nonneg hx.le (Real.rpow_nonneg hLpos.le (C + 1)))
          nlinarith
  · intro z hlo hhi
    apply dyadicCutoff_sum_one z (dyadicBase x C) hbase (dyadicCount x C) hlo
    have hmul : x * L x ^ C ≤ dyadicBase x C * (2 : ℝ) ^ dyadicCount x C / 2 := by
      have hLpow : 2 * L x ^ (2 * C) ≤ L x ^ (2 * C + 1) := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hLpos.le (2 * C))
      calc
        _ = dyadicBase x C * (2 * L x ^ (2 * C)) / 2 := by
          unfold dyadicBase
          have heq : L x ^ (-C) * L x ^ (2 * C) = L x ^ C := by
            rw [← Real.rpow_add hLpos]
            congr 1
            ring
          calc
            _ = x * (L x ^ (-C) * L x ^ (2 * C)) := by rw [heq]
            _ = _ := by ring
        _ ≤ _ := by gcongr; exact hLpow.trans hpowLo
    exact hhi.trans hmul


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.PulledRange
section
noncomputable section

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic Erdos821.S56Core

def pulledE (k : ℤ) (m m' : ℝ) : ℝ := (m' - m) / (2 * k)
def pulledN (k : ℤ) (m m' z : ℝ) : ℝ := (m' - m) * z / (k * m * m') + 1 / m

theorem pulled_cutoff_arguments (k : ℤ) (m m' z E V : ℝ) :
    (m' - m) / (2 * k * E) = pulledE k m m' / E ∧
      (m' - m) * z / (k * m * m' * V) + 1 / (m * V) = pulledN k m m' z / V := by
  unfold pulledE pulledN
  constructor <;> field_simp <;> ring

theorem pulled_factor_equation (k : ℤ) (m m' z : ℝ)
    (hk : k ≠ 0) (hm : m ≠ 0) (hm' : m' ≠ 0) :
    m * pulledN k m m' z = 2 * pulledE k m m' * (z / m') + 1 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold pulledE pulledN
  field_simp [hk', hm, hm'] <;> ring

theorem absorb_cross_product_window (x K0 Cs z : ℝ)
    (hx : 0 < x) (hL : 128 ≤ L x) (hK : 0 < K0) (hCs : 0 < Cs)
    (hlo : x * L x ^ K0 / 128 ≤ z) (hhi : z ≤ 128 * x * L x ^ (K0 + Cs)) :
    x * L x ^ (-(K0 + Cs + 1)) ≤ z ∧ z ≤ x * L x ^ (K0 + Cs + 1) := by
  have hLpos : 0 < L x := by linarith
  constructor
  · have hinv : L x ^ (-(K0 + Cs + 1)) ≤ (128 : ℝ)⁻¹ := by
      calc
        _ ≤ L x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
          (by linarith : 1 ≤ L x) (by linarith)
        _ = (L x)⁻¹ := Real.rpow_neg_one _
        _ ≤ (128 : ℝ)⁻¹ := by gcongr
    have hone : 1 ≤ L x ^ K0 := Real.one_le_rpow (by linarith) hK.le
    apply (mul_le_mul_of_nonneg_left hinv hx.le).trans
    have h := mul_le_mul_of_nonneg_left hone hx.le
    nlinarith
  · apply hhi.trans
    rw [Real.rpow_add hLpos (K0 + Cs) 1, Real.rpow_one]
    have h := mul_le_mul_of_nonneg_left hL
      (mul_nonneg hx.le (Real.rpow_nonneg hLpos.le (K0 + Cs)))
    nlinarith

/-- The pulled-back smooth cutoffs themselves impose the same z window;
this bound does not use or discard any integer divisibility condition. -/
theorem pulled_cutoff_z_range (x U V K0 Cs : ℝ) (etae etan : ℝ → ℝ)
    (hx : 32 ≤ x) (hL : 128 ≤ L x) (hU : 0 < U) (hV : 0 < V)
    (hK : 0 < K0) (hCs : 0 < Cs)
    (hUVlo : x / 8 ≤ U * V) (hUVhi : U * V ≤ 8 * x)
    (hse : Function.support etae ⊆ Set.Icc (L x ^ (-Cs) / 2) 2)
    (hsn : Function.support etan ⊆ Set.Icc (1 / 2) 4)
    (k : ℤ) (hk : k ≠ 0) (m m' z : ℝ) (hz : 0 < z)
    (hm : U ≤ m ∧ m ≤ 2 * U) (hm' : U ≤ m' ∧ m' ≤ 2 * U)
    (hweight : etae ((m' - m) / (2 * k * (U * L x ^ (-K0)))) *
      etan ((m' - m) * z / (k * m * m' * V) + 1 / (m * V)) ≠ 0) :
    x * L x ^ (-(K0 + Cs + 1)) ≤ z ∧ z ≤ x * L x ^ (K0 + Cs + 1) := by
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hE : 0 < U * L x ^ (-K0) := by positivity
  have hmpos : 0 < m := hU.trans_le hm.1
  have hm'pos : 0 < m' := hU.trans_le hm'.1
  obtain ⟨hearg, hnarg⟩ := pulled_cutoff_arguments k m m' z (U * L x ^ (-K0)) V
  rw [hearg, hnarg] at hweight
  have heRange := hse (mul_ne_zero_iff.mp hweight).1
  have hnRange := hsn (mul_ne_zero_iff.mp hweight).2
  have helo : U * L x ^ (-K0) * L x ^ (-Cs) / 2 ≤ pulledE k m m' := by
    have h := (le_div_iff₀ hE).mp heRange.1
    nlinarith
  have hehi : pulledE k m m' ≤ 2 * (U * L x ^ (-K0)) := (div_le_iff₀ hE).mp heRange.2
  have hepos : 0 < pulledE k m m' := lt_of_lt_of_le (by positivity) helo
  have hnlo : V / 2 ≤ pulledN k m m' z := by
    have h := (le_div_iff₀ hV).mp hnRange.1
    nlinarith
  have hnhi : pulledN k m m' z ≤ 4 * V := (div_le_iff₀ hV).mp hnRange.2
  obtain ⟨hlo, hhi⟩ := cross_product_log_bounds x U V (pulledE k m m')
    (pulledN k m m' z) m m' (z / m') K0 Cs hx hLpos hU hV hepos (div_pos hz hm'pos)
    hUVlo hUVhi hm.1 hm.2 hm'.1 hm'.2 hnlo hnhi helo hehi
    (pulled_factor_equation k m m' z hk hmpos.ne' hm'pos.ne')
  have hcancel : m' * (z / m') = z := by field_simp
  rw [hcancel] at hlo hhi
  exact absorb_cross_product_window x K0 Cs z hxpos hL hK hCs hlo hhi


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.ReindexTask
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- Literal finite determinant reindexing before character orthogonality.
The generous z bound is algebraic; the cutoffs later give z = x L^{O(1)}. -/
def determinantSum (M N : ℕ) (E U V : ℝ) (etae etan : ℝ → ℝ)
    (ah alpha : ℕ → ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ∑ z ∈ Finset.Icc 1 N,
    ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
      if k ≠ 0 ∧ 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat ∧
          Nat.ModEq (2 * k.natAbs) m m' then
        (etae (((m' : ℝ) - m) / (2 * k * E)) *
          etan (((m' : ℝ) - m) * z / (k * m * m' * V) + 1 / (m * V)) : ℝ) *
          (alpha m * ah (z / m')) * star (alpha m' * ah (((z : ℤ) + k).toNat / m))
      else 0

/-- Only finite arithmetic is required. Nonzero alpha forces the rough
coprimality needed by the converse; support removes nonpositive e and n. -/
def OffDiagonalReindexTask : Prop :=
  ∀ (M : ℕ) (E U V emin y : ℝ) (etae etan : ℝ → ℝ) (ah alpha : ℕ → ℂ),
    0 < E → 1 ≤ U → 1 ≤ V → 0 < emin → U ≤ 2 * emin * M →
    (2 * M : ℝ) ≤ y → (∀ n, alpha n ≠ 0 → rough y n) →
    Function.support etae ⊆ Set.Icc (emin / E) 2 →
    Function.support etan ⊆ Set.Icc (1 / 2) 4 →
    offDiagonalSum E U V etae etan ah alpha =
      determinantSum M (⌈2 * U⌉₊ ^ 2 * ⌊4 * V⌋₊) E U V etae etan ah alpha

end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Partition
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- Insert a finite z partition into a finite four-variable weighted sum. -/
theorem insert_finite_partition (ks : Finset ℤ) (zs ms mts js : Finset ℕ)
    (w : ℤ → ℕ → ℕ → ℕ → ℂ) (phi : ℕ → ℕ → ℂ)
    (hpart : ∀ k ∈ ks, ∀ z ∈ zs, ∀ m ∈ ms, ∀ m' ∈ mts,
      w k z m m' ≠ 0 → (∑ j ∈ js, phi j z) = 1) :
    (∑ k ∈ ks, ∑ z ∈ zs, ∑ m ∈ ms, ∑ m' ∈ mts, w k z m m') =
      ∑ j ∈ js, ∑ k ∈ ks, ∑ z ∈ zs, ∑ m ∈ ms, ∑ m' ∈ mts,
        phi j z * w k z m m' := by
  simp_rw [Finset.sum_comm (s := js) (t := ks), Finset.sum_comm (s := js) (t := zs),
    Finset.sum_comm (s := js) (t := ms), Finset.sum_comm (s := js) (t := mts)]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro m' hm'
  rw [← Finset.sum_mul]
  by_cases hw : w k z m m' = 0
  · simp [hw]
  · rw [hpart k hk z hz m hm m' hm' hw, one_mul]

/-- The literal determinant summand, with its original positivity and
integer divisibility guards. -/
def determinantTerm (E V : ℝ) (etae etan : ℝ → ℝ) (ah alpha : ℕ → ℂ)
    (k : ℤ) (z m m' : ℕ) : ℂ :=
  if k ≠ 0 ∧ 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat ∧
      Nat.ModEq (2 * k.natAbs) m m' then
    (etae (((m' : ℝ) - m) / (2 * k * E)) *
      etan (((m' : ℝ) - m) * z / (k * m * m' * V) + 1 / (m * V)) : ℝ) *
      (alpha m * ah (z / m')) * star (alpha m' * ah (((z : ℤ) + k).toNat / m))
  else 0

theorem determinantTerm_z_window (x U V K0 Cs : ℝ) (etae etan : ℝ → ℝ) (ah alpha : ℕ → ℂ)
    (hx : 32 ≤ x) (hL : 128 ≤ L x) (hU : 0 < U) (hV : 0 < V)
    (hK : 0 < K0) (hCs : 0 < Cs)
    (hUVlo : x / 8 ≤ U * V) (hUVhi : U * V ≤ 8 * x)
    (hse : Function.support etae ⊆ Set.Icc (L x ^ (-Cs) / 2) 2)
    (hsn : Function.support etan ⊆ Set.Icc (1 / 2) 4)
    (k : ℤ) (z m m' : ℕ) (hz : 0 < z) (hm : m ∈ dyad U) (hm' : m' ∈ dyad U)
    (hw : determinantTerm (U * L x ^ (-K0)) V etae etan ah alpha k z m m' ≠ 0) :
    x * L x ^ (-(K0 + Cs + 1)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ x * L x ^ (K0 + Cs + 1) := by
  unfold determinantTerm at hw
  split_ifs at hw with hguard
  · have hweight : etae (((m' : ℝ) - m) / (2 * k * (U * L x ^ (-K0)))) *
        etan (((m' : ℝ) - m) * z / (k * m * m' * V) + 1 / (m * V)) ≠ 0 := by
      intro hzero
      apply hw
      rw [hzero]
      simp
    have hmR := (mem_dyad_iff U m).mp hm
    have hm'R := (mem_dyad_iff U m').mp hm'
    exact pulled_cutoff_z_range x U V K0 Cs etae etan hx hL hU hV hK hCs hUVlo hUVhi
      hse hsn k hguard.1 m m' z (by exact_mod_cast hz) ⟨hmR.1, hmR.2.le⟩
      ⟨hm'R.1, hm'R.2.le⟩ hweight
  · exact False.elim (hw rfl)


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.DeterminantDyads
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic Erdos821.S56Core

def dyadicDeterminantSum (M N : ℕ) (E U V Z : ℝ) (etae etan : ℝ → ℝ)
    (ah alpha : ℕ → ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ∑ z ∈ Finset.Icc 1 N,
    ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
      (dyadicCutoff (z / Z) : ℂ) * determinantTerm E V etae etan ah alpha k z m m'

/-- Insert the fixed finite smooth dyadic partition into the exact determinant sum. -/
theorem determinantSum_dyadic_partition (x U V K0 Cs : ℝ) (etae etan : ℝ → ℝ)
    (ah alpha : ℕ → ℂ) (M N : ℕ)
    (hx : 32 ≤ x) (hL : 128 ≤ L x) (hU : 0 < U) (hV : 0 < V)
    (hK : 0 < K0) (hCs : 0 < Cs)
    (hUVlo : x / 8 ≤ U * V) (hUVhi : U * V ≤ 8 * x)
    (hse : Function.support etae ⊆ Set.Icc (L x ^ (-Cs) / 2) 2)
    (hsn : Function.support etan ⊆ Set.Icc (1 / 2) 4)
    (hpart : ∀ z : ℝ, x * L x ^ (-(K0 + Cs + 1)) ≤ z →
      z ≤ x * L x ^ (K0 + Cs + 1) →
      (∑ j ∈ Finset.range (dyadicCount x (K0 + Cs + 1)),
        dyadicCutoff (z / dyadicScale x (K0 + Cs + 1) j)) = 1) :
    determinantSum M N (U * L x ^ (-K0)) U V etae etan ah alpha =
      ∑ j ∈ Finset.range (dyadicCount x (K0 + Cs + 1)),
        dyadicDeterminantSum M N (U * L x ^ (-K0)) U V
          (dyadicScale x (K0 + Cs + 1) j) etae etan ah alpha := by
  change (∑ k ∈ Finset.Icc (-(M : ℤ)) M, ∑ z ∈ Finset.Icc 1 N,
    ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
      determinantTerm (U * L x ^ (-K0)) V etae etan ah alpha k z m m') = _
  unfold dyadicDeterminantSum
  apply insert_finite_partition
  intro k _ z hz m hm m' hm' hw
  have hzpos : 0 < z := (Finset.mem_Icc.mp hz).1
  obtain ⟨hlo, hhi⟩ := determinantTerm_z_window x U V K0 Cs etae etan ah alpha hx hL
    hU hV hK hCs hUVlo hUVhi hse hsn k z m m' hzpos hm hm' hw
  exact_mod_cast hpart z hlo hhi

/-- The partition is uniform in every finite determinant truncation. -/
theorem eventually_determinantSum_dyadic_partition (K0 Cs : ℝ) (hK : 0 < K0) (hCs : 0 < Cs) :
    ∀ᶠ x : ℝ in atTop, ∀ (U V : ℝ) (etae etan : ℝ → ℝ) (ah alpha : ℕ → ℂ) (M N : ℕ),
      0 < U → 0 < V → x / 8 ≤ U * V → U * V ≤ 8 * x →
      Function.support etae ⊆ Set.Icc (L x ^ (-Cs) / 2) 2 →
      Function.support etan ⊆ Set.Icc (1 / 2) 4 →
      determinantSum M N (U * L x ^ (-K0)) U V etae etan ah alpha =
        ∑ j ∈ Finset.range (dyadicCount x (K0 + Cs + 1)),
          dyadicDeterminantSum M N (U * L x ^ (-K0)) U V
            (dyadicScale x (K0 + Cs + 1) j) etae etan ah alpha := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_dyadic_scales (K0 + Cs + 1) (by linarith),
    eventually_ge_atTop (32 : ℝ), hL.eventually (eventually_ge_atTop 128)] with x hpart hx hL128
  intro U V etae etan ah alpha M N hU hV hUVlo hUVhi hse hsn
  exact determinantSum_dyadic_partition x U V K0 Cs etae etan ah alpha M N hx hL128 hU hV hK hCs
    hUVlo hUVhi hse hsn hpart.2.2.2


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.AbsoluteTask
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- Absolute control for Fourier tails; the twists and slot interval need
no size bounds because their modulus and indicator are at most one. -/
def EndpointSquareTask : Prop :=
  ClassicalInputs → ∀ (P : Geometry) (C : ℝ), 0 < C →
    ∃ C' K : ℝ, 0 < C' ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (F : Endpoint) (N : ℕ),
        Admissible P x G → (N : ℝ) ≤ x ^ (2 : ℕ) →
        (∀ n, ‖F.alpha n‖ ≤ L x ^ C ∧ ‖F.residual n‖ ≤ L x ^ C) →
        (∑ n ∈ Finset.Icc 1 N,
          ‖endpoint G x F n * (markWeight G P.q (fun _ => P.ell) n : ℂ)‖ ^ 2) ≤
            K * N * L x ^ C'

end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.TailTask
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- Absolute Fourier-error mass on one dyad, after dropping congruence. -/
def absoluteDeterminantDyad (P : Geometry) (G : PrimeGroups) (x U Z lo hi rho sigma : ℝ)
    (N : ℕ) (k : ℤ) (psi : ℝ → ℝ) (c alpha : ℕ → ℂ) : ℝ :=
  ∑ z ∈ Finset.Icc 1 N, ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
    if 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat then
      ‖(psi (z / Z) : ℂ) *
        (alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
          star (alpha m' * hCoefficient P G x lo hi rho sigma c (((z : ℤ) + k).toNat / m))‖
    else 0

/-- Endpoint square sums control every Fourier tail on a fixed dyad. The
absolute endpoints use norm(alpha), norm(c), trivial character and zero twists.
Both z and z+k lie below floor(3Z), even if the original truncation N is larger. -/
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

end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.DyadAtoms
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic Erdos821.S56Core

abbrev DyadIndex := ℕ × ℕ × ℕ

def dyadIndexSet (N : ℕ) (U : ℝ) : Finset DyadIndex :=
  (Finset.Icc 1 N) ×ˢ (dyad U ×ˢ dyad U)

def dyadAtomWeight (P : Geometry) (G : PrimeGroups) (x Z lo hi rho sigma : ℝ)
    (r : ℕ) (k : ℤ) (c alpha : ℕ → ℂ) (i : DyadIndex) : ℂ :=
  let z := i.1
  let m := i.2.1
  let m' := i.2.2
  if 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat ∧ Nat.ModEq r m m' then
    (dyadicCutoff (z / Z) : ℂ) *
      (alpha m * hCoefficient P G x lo hi rho sigma c (z / m')) *
        star (alpha m' * hCoefficient P G x lo hi rho sigma c (((z : ℤ) + k).toNat / m))
  else 0

def determinantAtShift (P : Geometry) (G : PrimeGroups) (x E U V Z lo hi rho sigma : ℝ)
    (N : ℕ) (k : ℤ) (etae etan : ℝ → ℝ) (c alpha : ℕ → ℂ) : ℂ :=
  ∑ z ∈ Finset.Icc 1 N, ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
    (dyadicCutoff (z / Z) : ℂ) * determinantTerm E V etae etan
      (hCoefficient P G x lo hi rho sigma c) alpha k z m m'

/-- The abstract finite Fourier sum reads the actual dyadic determinant coefficients. -/
theorem frequencySum_dyadAtoms (P : Geometry) (G : PrimeGroups)
    (x U Z lo hi rho sigma : ℝ) (N r : ℕ) (k : ℤ) (c alpha : ℕ → ℂ) (xi : Fin 3 → ℝ) :
    frequencySum (dyadIndexSet N U) (dyadAtomWeight P G x Z lo hi rho sigma r k c alpha)
      (fun i => logCoordinates U Z i.2.1 i.2.2 i.1) xi =
      frequencyDyad P G x U Z lo hi rho sigma xi N r k c alpha := by
  simp only [frequencySum, dyadIndexSet, Finset.sum_product]
  unfold frequencyDyad
  apply Finset.sum_congr rfl
  intro z _
  by_cases hzk : 0 < (z : ℤ) + k
  · simp only [hzk, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro m' _
    simp only [dyadAtomWeight, hzk, true_and]
    split_ifs <;> ring
  · simp [dyadAtomWeight, hzk]

/-- Dropping the congruence only increases the absolute Fourier-error mass. -/
theorem norm_dyadAtoms_le_absolute (P : Geometry) (G : PrimeGroups)
    (x U Z lo hi rho sigma : ℝ) (N r : ℕ) (k : ℤ) (c alpha : ℕ → ℂ) :
    (∑ i ∈ dyadIndexSet N U, ‖dyadAtomWeight P G x Z lo hi rho sigma r k c alpha i‖) ≤
      absoluteDeterminantDyad P G x U Z lo hi rho sigma N k dyadicCutoff c alpha := by
  simp only [dyadIndexSet, Finset.sum_product]
  unfold absoluteDeterminantDyad
  apply Finset.sum_le_sum
  intro z _
  apply Finset.sum_le_sum
  intro m _
  apply Finset.sum_le_sum
  intro m' _
  by_cases hzk : 0 < (z : ℤ) + k <;> by_cases hm' : m' ∣ z <;>
    by_cases hm : m ∣ ((z : ℤ) + k).toNat <;> by_cases hcong : Nat.ModEq r m m' <;>
    simp [dyadAtomWeight, hzk, hm, hm', hcong] <;> positivity

/-- Exact use of the localized pulled-back cutoff in the literal dyadic sum. -/
theorem determinantAtShift_as_weighted_cutoff (P : Geometry) (G : PrimeGroups)
    (x E U V Z lo hi rho sigma : ℝ) (N : ℕ) (k : ℤ) (etae etan : ℝ → ℝ) (c alpha : ℕ → ℂ)
    (hk : k ≠ 0) (hU : 0 < U) (hZ : 0 < Z) :
    determinantAtShift P G x E U V Z lo hi rho sigma N k etae etan c alpha =
      ∑ i ∈ dyadIndexSet N U,
        dyadAtomWeight P G x Z lo hi rho sigma (2 * k.natAbs) k c alpha i *
          pulledCutoff U V Z E k etae etan logLocalizer (logCoordinates U Z i.2.1 i.2.2 i.1) := by
  unfold determinantAtShift
  simp only [dyadIndexSet, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro m' hm'
  have hzpos : (0 : ℝ) < z := by exact_mod_cast (Finset.mem_Icc.mp hz).1
  have hmR := (mem_dyad_iff U m).mp hm
  have hm'R := (mem_dyad_iff U m').mp hm'
  have hmpos : (0 : ℝ) < m := hU.trans_le hmR.1
  have hm'pos : (0 : ℝ) < m' := hU.trans_le hm'R.1
  by_cases hphi : dyadicCutoff (z / Z) = 0
  · simp [dyadAtomWeight, hphi]
  · have hzrange := dyadicCutoff_support hphi
    have hmr : 1 / 2 ≤ (m : ℝ) / U ∧ (m : ℝ) / U ≤ 2 := by
      constructor
      · apply (le_div_iff₀ hU).mpr
        linarith
      · apply (div_le_iff₀ hU).mpr
        linarith
    have hm'r : 1 / 2 ≤ (m' : ℝ) / U ∧ (m' : ℝ) / U ≤ 2 := by
      constructor
      · apply (le_div_iff₀ hU).mpr
        linarith
      · apply (div_le_iff₀ hU).mpr
        linarith
    rw [pulledCutoff_on_ranges U V Z E m m' z k etae etan hU hZ hmpos hm'pos hzpos
      (logLocalizer_one U Z m m' z hmr hm'r hzrange)]
    have hguard :
        (k ≠ 0 ∧ 0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat ∧
          Nat.ModEq (2 * k.natAbs) m m') ↔
        (0 < (z : ℤ) + k ∧ m' ∣ z ∧ m ∣ ((z : ℤ) + k).toNat ∧
          Nat.ModEq (2 * k.natAbs) m m') := ⟨And.right, fun h => ⟨hk, h⟩⟩
    simp only [dyadAtomWeight, determinantTerm, hguard]
    split_ifs <;> ring


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.DyadIntegral
section
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

/-- Exact Fourier integral for the literal dyadic determinant sum at one shift. -/
theorem determinantAtShift_eq_integral (P : Geometry) (G : PrimeGroups)
    (x E U V Z lo hi rho sigma : ℝ) (N : ℕ) (k : ℤ) (etae etan : ℝ → ℝ)
    (c alpha : ℕ → ℂ) (a : (Fin 3 → ℝ) → ℂ) (hk : k ≠ 0) (hU : 0 < U) (hZ : 0 < Z)
    (ha : Integrable a)
    (hF : ∀ t, pulledCutoff U V Z E k etae etan logLocalizer t =
      ∫ xi, a xi * e (∑ j, xi j * t j)) :
    determinantAtShift P G x E U V Z lo hi rho sigma N k etae etan c alpha =
      ∫ xi, a xi * frequencyDyad P G x U Z lo hi rho sigma xi N (2 * k.natAbs) k c alpha := by
  rw [determinantAtShift_as_weighted_cutoff P G x E U V Z lo hi rho sigma N k etae etan c alpha hk hU hZ,
    finite_Fourier_sum _ _ _ _ a ha hF]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun xi => by dsimp only; rw [frequencySum_dyadAtoms])

/-- One dyad is bounded by its main-frequency correlation and the absolute
error mass on the complement of that frequency range. -/
theorem determinantAtShift_norm_le (P : Geometry) (G : PrimeGroups)
    (x E U V Z lo hi rho sigma : ℝ) (N : ℕ) (k : ℤ) (etae etan : ℝ → ℝ)
    (c alpha : ℕ → ℂ) (a : (Fin 3 → ℝ) → ℂ) (hk : k ≠ 0) (hU : 0 < U) (hZ : 0 < Z)
    (ha : Integrable a)
    (hF : ∀ t, pulledCutoff U V Z E k etae etan logLocalizer t =
      ∫ xi, a xi * e (∑ j, xi j * t j))
    (S : Set (Fin 3 → ℝ)) (hS : MeasurableSet S) (M : ℝ)
    (hmain : ∀ xi ∈ S,
      ‖frequencyDyad P G x U Z lo hi rho sigma xi N (2 * k.natAbs) k c alpha‖ ≤ M) :
    ‖determinantAtShift P G x E U V Z lo hi rho sigma N k etae etan c alpha‖ ≤
      (∫ xi in S, ‖a xi‖) * M + (∫ xi in Sᶜ, ‖a xi‖) *
        absoluteDeterminantDyad P G x U Z lo hi rho sigma N k dyadicCutoff c alpha := by
  rw [determinantAtShift_eq_integral P G x E U V Z lo hi rho sigma N k etae etan c alpha a hk hU hZ ha hF]
  have hfrequency : (fun xi => a xi * frequencyDyad P G x U Z lo hi rho sigma xi N (2 * k.natAbs) k c alpha) =
      (fun xi => a xi * frequencySum (dyadIndexSet N U)
        (dyadAtomWeight P G x Z lo hi rho sigma (2 * k.natAbs) k c alpha)
        (fun i => logCoordinates U Z i.2.1 i.2.2 i.1) xi) := by
    funext xi
    rw [frequencySum_dyadAtoms]
  rw [hfrequency]
  have hbound := frequency_integral_bound (dyadIndexSet N U)
    (dyadAtomWeight P G x Z lo hi rho sigma (2 * k.natAbs) k c alpha)
    (fun i => logCoordinates U Z i.2.1 i.2.2 i.1) a ha S hS M
    (fun xi hxi => by rw [frequencySum_dyadAtoms]; exact hmain xi hxi)
  apply hbound.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left
  · exact norm_dyadAtoms_le_absolute P G x U Z lo hi rho sigma N (2 * k.natAbs) k c alpha
  · exact integral_nonneg (fun _ => norm_nonneg _)


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.DyadPowerBound
section
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

/-- The separated main term and Fourier tail give a uniform logarithmic
power bound on the literal dyadic determinant sum at one signed shift. -/
theorem determinantAtShift_power_bound (P : Geometry) (G : PrimeGroups)
    (x E U V Z lo hi rho sigma Cf Kf D At Ct Kmain Kat Ktail : ℝ)
    (N : ℕ) (k : ℤ) (etae etan : ℝ → ℝ) (c alpha : ℕ → ℂ)
    (a : (Fin 3 → ℝ) → ℂ) (hk : k ≠ 0) (hU : 0 < U) (hZ : 0 < Z) (hL : 0 < L x)
    (hKmain : 0 ≤ Kmain) (hKat : 0 ≤ Kat) (hKtail : 0 ≤ Ktail)
    (ha : Integrable a)
    (hF : ∀ t, pulledCutoff U V Z E k etae etan logLocalizer t =
      ∫ xi, a xi * e (∑ j, xi j * t j))
    (hL1 : (∫ xi, ‖a xi‖) ≤ L x ^ Kf)
    (htail : (∫ xi in {xi : Fin 3 → ℝ | L x ^ Cf < ‖xi‖}, ‖a xi‖) ≤ Kat * L x ^ (-At))
    (hmain : ∀ xi : Fin 3 → ℝ, ‖xi‖ ≤ L x ^ Cf →
      ‖frequencyDyad P G x U Z lo hi rho sigma xi N (2 * k.natAbs) k c alpha‖ ≤
        Kmain * Z * L x ^ (-D))
    (habsolute : absoluteDeterminantDyad P G x U Z lo hi rho sigma N k dyadicCutoff c alpha ≤
      Ktail * Z * L x ^ Ct) :
    ‖determinantAtShift P G x E U V Z lo hi rho sigma N k etae etan c alpha‖ ≤
      Kmain * Z * L x ^ (Kf - D) + Kat * Ktail * Z * L x ^ (Ct - At) := by
  let S := {xi : Fin 3 → ℝ | ‖xi‖ ≤ L x ^ Cf}
  have hS : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
  have hcompl : Sᶜ = {xi : Fin 3 → ℝ | L x ^ Cf < ‖xi‖} := by ext xi; simp [S]
  have hmass : (∫ xi in S, ‖a xi‖) ≤ L x ^ Kf :=
    (setIntegral_le_integral ha.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))).trans hL1
  have htail' : (∫ xi in Sᶜ, ‖a xi‖) ≤ Kat * L x ^ (-At) := by rw [hcompl]; exact htail
  have hbound := determinantAtShift_norm_le P G x E U V Z lo hi rho sigma N k etae etan
    c alpha a hk hU hZ ha hF S hS (Kmain * Z * L x ^ (-D)) (fun xi hxi => hmain xi hxi)
  apply hbound.trans
  calc
    _ ≤ L x ^ Kf * (Kmain * Z * L x ^ (-D)) +
        (Kat * L x ^ (-At)) * (Ktail * Z * L x ^ Ct) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hmass (by positivity)
      · apply mul_le_mul htail' habsolute
        · unfold absoluteDeterminantDyad
          positivity
        · positivity
    _ = _ := by
      have hmainpow : L x ^ Kf * L x ^ (-D) = L x ^ (Kf - D) := by
        rw [← Real.rpow_add hL]
        congr 1 <;> ring
      have htailpow : L x ^ (-At) * L x ^ Ct = L x ^ (Ct - At) := by
        rw [← Real.rpow_add hL]
        congr 1 <;> ring
      calc
        _ = Kmain * Z * (L x ^ Kf * L x ^ (-D)) +
            Kat * Ktail * Z * (L x ^ (-At) * L x ^ Ct) := by ring
        _ = _ := by rw [hmainpow, htailpow]


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Growth
section
noncomputable section
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint.Analytic

theorem eventually_log_rpow_le_x_rpow (A b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, L x ^ A ≤ x ^ b := by
  have hsmall := isLittleO_log_rpow_rpow_atTop A hb
  have hbound : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ A‖ ≤ ‖x ^ b‖ := by
    simpa using hsmall.bound (c := 1) zero_lt_one
  filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := Real.log_pos hx1
  exact (le_abs_self (L x ^ A)).trans (by
    simpa only [L, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxpos b)] using hx)

/-- Fixed scalar Fourier factors can be absorbed by increasing the power
bound once; that increase occurs before the discrepancy exponent. -/
theorem eventually_frequency_power (C Cf : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ rho t : ℝ,
      |rho| ≤ L x ^ C → |t| ≤ L x ^ Cf →
        |rho + 2 * Real.pi * t| ≤ L x ^ (max C Cf + 1) := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hL.eventually (eventually_ge_atTop (1 + 2 * Real.pi))] with x hx
  have hL1 : 1 ≤ L x := by linarith [Real.pi_pos]
  have hLpos : 0 < L x := by linarith
  intro rho t hrho ht
  have hC : L x ^ C ≤ L x ^ max C Cf :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hCf : L x ^ Cf ≤ L x ^ max C Cf :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  calc
    _ ≤ |rho| + |2 * Real.pi * t| := abs_add_le _ _
    _ = |rho| + (2 * Real.pi) * |t| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ (1 + 2 * Real.pi) * L x ^ max C Cf := by
      have ht' := ht.trans hCf
      have hrho' := hrho.trans hC
      nlinarith [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2 * Real.pi)]
    _ ≤ L x ^ max C Cf * L x := by
      have h := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hLpos.le (max C Cf))
      nlinarith
    _ = _ := by simpa only [Real.rpow_one] using (Real.rpow_add hLpos (max C Cf) 1).symm


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.EndpointBounds
section
noncomputable section
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem endpointBound_mono (x C C' tau eta : ℝ) (F : Endpoint)
    (hx : 1 ≤ L x) (hC : C ≤ C') (hF : EndpointBound x C tau eta F) :
    EndpointBound x C' tau eta F := by
  obtain ⟨htau, htaueta, heta, hcoef, hrough, hr, hfreq0, hfreq1, hlo, hlohi, hhi⟩ := hF
  have hp : L x ^ C ≤ L x ^ C' := Real.rpow_le_rpow_of_exponent_le hx hC
  exact ⟨htau, htaueta, heta, fun n => ⟨(hcoef n).1.trans hp, (hcoef n).2.trans hp⟩,
    hrough, hr.trans hp, hfreq0.trans hp, hfreq1.trans hp, hlo, hlohi, hhi⟩

/-- Uniform endpoint bounds for every Fourier frequency in the fixed main
range. A single exponent C' controls coefficients, moduli and all twists. -/
theorem eventually_shiftEndpoint_frequency_bounds (C Cf Cm : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (U lo hi rho sigma tau eta : ℝ) (xi : Fin 3 → ℝ) (c alpha : ℕ → ℂ)
        (r : ℕ) (hr : 0 < r) (chi : DirichletCharacter ℂ r),
        0 < tau → tau < eta → eta < 1 / 4 →
        x ^ tau ≤ lo → lo ≤ hi → hi ≤ x ^ eta →
        (∀ n, ‖alpha n‖ ≤ L x ^ C ∧ ‖c n‖ ≤ L x ^ C) →
        (∀ n, alpha n ≠ 0 → rough (W x) n) →
        |rho| ≤ L x ^ C → |sigma| ≤ L x ^ C → ‖xi‖ ≤ L x ^ Cf →
        (r : ℝ) ≤ L x ^ Cm →
        let C' := max (max C Cf + 1) Cm;
        EndpointBound x C' tau eta
          (shiftEndpoint U lo hi rho sigma (-2 * Real.pi * xi 1) c alpha r hr chi) ∧
        EndpointBound x C' tau eta
          (shiftEndpoint U lo hi rho sigma (2 * Real.pi * xi 0) c alpha r hr chi) ∧
        |rho + 2 * Real.pi * xi 2| ≤ L x ^ C' ∧ |rho| ≤ L x ^ C' := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_frequency_power C Cf, hL.eventually (eventually_ge_atTop 1)] with x hfreq hx
  intro U lo hi rho sigma tau eta xi c alpha r hr chi htau htaueta heta hlo hlohi hhi hcoef hrough hrho hsigma hxi hrbound
  let C' := max (max C Cf + 1) Cm
  have hCC' : C ≤ C' := by
    unfold C'
    exact (le_max_left C Cf).trans ((by linarith : max C Cf ≤ max C Cf + 1).trans (le_max_left _ _))
  have hp : L x ^ C ≤ L x ^ C' := Real.rpow_le_rpow_of_exponent_le hx hCC'
  have hpFreq : L x ^ (max C Cf + 1) ≤ L x ^ C' :=
    Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
  have hpMod : L x ^ Cm ≤ L x ^ C' := Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
  have hcoefs : ∀ n, ‖alpha n‖ ≤ L x ^ C' ∧ ‖c n‖ ≤ L x ^ C' :=
    fun n => ⟨(hcoef n).1.trans hp, (hcoef n).2.trans hp⟩
  have hcomp (i : Fin 3) : |xi i| ≤ L x ^ Cf := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm xi i).trans hxi
  refine ⟨?_, ?_, ?_, hrho.trans hp⟩
  · apply shiftEndpoint_bound x U lo hi rho sigma (-2 * Real.pi * xi 1) C' tau eta c alpha r hr chi
      htau htaueta heta hcoefs hrough (hrbound.trans hpMod) _ (hsigma.trans hp) hlo hlohi hhi
    have h := (hfreq rho (-(xi 1)) hrho (by simpa using hcomp 1)).trans hpFreq
    simpa only [mul_neg, neg_mul] using h
  · exact shiftEndpoint_bound x U lo hi rho sigma (2 * Real.pi * xi 0) C' tau eta c alpha r hr chi
      htau htaueta heta hcoefs hrough (hrbound.trans hpMod)
      ((hfreq rho (xi 0) hrho (hcomp 0)).trans hpFreq) (hsigma.trans hp) hlo hlohi hhi
  · exact (hfreq rho (xi 2) hrho (hcomp 2)).trans hpFreq


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.FrequencyBound
section
noncomputable section
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

theorem frequencyDyad_norm_le (P : Geometry) (G : PrimeGroups)
    (x U Z lo hi rho sigma : ℝ) (xi : Fin 3 → ℝ) (N r : ℕ) [NeZero r]
    (k : ℤ) (c alpha : ℕ → ℂ) (hU : 0 < U) (hZ : 0 < Z) (hN : 2 * Z ≤ (N : ℝ))
    (hunit : ∀ m, alpha m ≠ 0 → IsUnit (m : ZMod r)) (M : ℝ)
    (hbound : ∀ chi : DirichletCharacter ℂ r,
      ‖dyadicSeparatedCorrelation P G x U lo hi rho sigma (2 * Real.pi * xi 0)
        (2 * Real.pi * xi 1) (2 * Real.pi * xi 2) Z c alpha r chi k‖ ≤ M) :
    ‖frequencyDyad P G x U Z lo hi rho sigma xi N r k c alpha‖ ≤ M := by
  rw [frequencyDyad_eq_character_average P G x U Z lo hi rho sigma xi N r k c alpha hU hZ hN hunit,
    mul_assoc, norm_mul, norm_phaseScalar, one_mul]
  exact norm_character_average_le r _ M hbound

/-- A single ShiftEstimate application bounds the Fourier main range on each
dyad, uniformly in every character and frequency satisfying the fixed bounds. -/
theorem frequencyDyad_bound (hshift : ShiftEstimate) (P : Geometry)
    (D C tau eta : ℝ) (hD : 0 < D) (hC : 0 < C) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (U Z lo hi rho sigma : ℝ) (xi : Fin 3 → ℝ)
        (N r : ℕ) (hr : 0 < r) (k : ℤ) (c alpha : ℕ → ℂ),
        Admissible P x G → 0 < U → 0 < Z → 2 * Z ≤ (N : ℝ) →
        (∀ chi : DirichletCharacter ℂ r,
          EndpointBound x C tau eta
            (shiftEndpoint U lo hi rho sigma (-2 * Real.pi * xi 1) c alpha r hr chi) ∧
          EndpointBound x C tau eta
            (shiftEndpoint U lo hi rho sigma (2 * Real.pi * xi 0) c alpha r hr chi)) →
        k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
        x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
        |rho + 2 * Real.pi * xi 2| ≤ L x ^ C → |rho| ≤ L x ^ C →
        (∀ m, alpha m ≠ 0 → GroupFree G m) →
        (∀ m, alpha m ≠ 0 → IsUnit (m : ZMod r)) →
        discrepancy x B (restricted U alpha) →
        ‖frequencyDyad P G x U Z lo hi rho sigma xi N r k c alpha‖ ≤ K * Z * L x ^ (-D) := by
  obtain ⟨B, K, hB, hK, hb⟩ := separated_correlation_bound hshift P D C tau eta hD hC
  refine ⟨B, K, hB, hK, hb.mono ?_⟩
  intro x hb G U Z lo hi rho sigma xi N r hr k c alpha hG hU hZ hN hE hk hkbound hZlo hZhi hfreq hrho hfree hunit hdisc
  letI : NeZero r := ⟨hr.ne'⟩
  apply frequencyDyad_norm_le P G x U Z lo hi rho sigma xi N r k c alpha hU hZ hN hunit
  intro chi
  have hF := (hE chi).1
  have hH := (hE chi).2
  have hbchi := hb G U lo hi rho sigma (2 * Real.pi * xi 0) (2 * Real.pi * xi 1)
    (2 * Real.pi * xi 2) Z c alpha r hr chi k hG (by simpa only [neg_mul] using hF) hH
    hk hkbound hZlo hZhi hZ hfreq hrho hfree hdisc
  exact hbchi


end Erdos821.P6Off

end
end
