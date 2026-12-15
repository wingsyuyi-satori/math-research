module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import XU012
public import XU013
public import XU067
public import XU068
public import XU070
public import XU073
public import XUCommon

@[expose] public section

-- Source module Erdos821.P5Gram.Sparse
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Gram
open Blueprint.Analytic
open Blueprint

attribute [local instance] Classical.propDecidable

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

-- Phase function for the exponential sum.
def phase (z : ℝ) (v : ℝ) : ℝ := z * Real.log v / (2 * Real.pi)

lemma phase_eq (z v : ℝ) : phase z v = (z / (2 * Real.pi)) * Real.log v := by
  unfold phase; ring

lemma deriv_phase_eq (z : ℝ) : deriv (phase z) = fun x => (z / (2 * Real.pi)) * x⁻¹ := by
  have h : phase z = fun v => (z / (2 * Real.pi)) * Real.log v := by
    funext v; unfold phase; ring
  rw [h, deriv_const_mul_field', Real.deriv_log']

lemma deriv_phase_apply (z x : ℝ) : deriv (phase z) x = (z / (2 * Real.pi)) * x⁻¹ := by
  rw [deriv_phase_eq]

lemma iteratedDeriv2_phase_eq (z : ℝ) :
    iteratedDeriv 2 (phase z) = fun x => (z / (2 * Real.pi)) * (-(x ^ 2)⁻¹) := by
  have h1 : iteratedDeriv 2 (phase z) = deriv (deriv (phase z)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h1, deriv_phase_eq, deriv_const_mul_field', deriv_inv']

lemma iteratedDeriv2_phase_apply (z x : ℝ) :
    iteratedDeriv 2 (phase z) x = (z / (2 * Real.pi)) * (-(x ^ 2)⁻¹) := by
  rw [iteratedDeriv2_phase_eq]

lemma mellin_eq_phase (n z : ℝ) : Blueprint.Analytic.mellin n z = Blueprint.Analytic.e (phase z n) := by
  unfold Blueprint.Analytic.mellin Blueprint.Analytic.e phase
  congr 1
  push_cast
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma norm_mellin (n z : ℝ) : ‖Blueprint.Analytic.mellin n z‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]

lemma norm_mellin_nat (n : ℕ) (z : ℝ) : ‖Blueprint.Analytic.mellin (n : ℝ) z‖ = 1 :=
  norm_mellin _ _

lemma dp_eq_phase_sum (U z : ℝ) :
    Blueprint.Analytic.dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z =
      ∑ n ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, Blueprint.Analytic.e (phase z (n : ℝ)) := by
  unfold Blueprint.Analytic.dp
  apply Finset.sum_congr rfl
  intro n _
  simp only [one_mul]
  exact mellin_eq_phase (n : ℝ) z

lemma norm_dp_le_card (U z : ℝ) :
    ‖Blueprint.Analytic.dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z‖ ≤
      ((Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊).card : ℝ) := by
  calc ‖Blueprint.Analytic.dp _ _ _‖
      ≤ ∑ _n ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, ‖(1 : ℂ) * Blueprint.Analytic.mellin _ _‖ :=
        norm_sum_le _ _
    _ = ((Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊).card : ℝ) := by
        have h : ∀ n : ℕ, n ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊ →
            ‖(1 : ℂ) * Blueprint.Analytic.mellin (n : ℝ) z‖ = 1 := by
          intro n _
          rw [one_mul, norm_mellin_nat]
        rw [Finset.sum_congr rfl (fun n hn => h n hn)]
        simp [Finset.sum_const, nsmul_eq_mul]

lemma card_le_succ (U : ℝ) (hU : 1 ≤ U) :
    ((Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊).card : ℝ) ≤ U + 1 := by
  have h0U : (0 : ℝ) ≤ U := by linarith
  have hfloor : ((⌊2 * U⌋₊ : ℕ) : ℝ) ≤ 2 * U := Nat.floor_le (by positivity)
  have hceil : U ≤ ((⌈U⌉₊ : ℕ) : ℝ) := Nat.le_ceil U
  have hcard : (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊).card = ⌊2 * U⌋₊ + 1 - ⌈U⌉₊ :=
    Nat.card_Icc _ _
  by_cases hle : ⌈U⌉₊ ≤ ⌊2 * U⌋₊
  · rw [hcard]
    have hcast : (((⌊2 * U⌋₊ + 1 - ⌈U⌉₊ : ℕ)) : ℝ) =
        ((⌊2 * U⌋₊ : ℝ)) + 1 - ((⌈U⌉₊ : ℝ)) := by
      rw [Nat.cast_sub (by omega : ⌈U⌉₊ ≤ ⌊2 * U⌋₊ + 1)]
      push_cast
      ring
    rw [hcast]
    linarith
  · have hle' : ⌊2 * U⌋₊ + 1 ≤ ⌈U⌉₊ := by omega
    rw [hcard, Nat.sub_eq_zero_of_le hle']
    simp
    linarith

lemma differentiableOn_phase (z U : ℝ) (hU : 1 ≤ U) :
    DifferentiableOn ℝ (phase z) (Set.Icc U (2 * U)) := by
  have hsub : Set.Icc U (2 * U) ⊆ {0}ᶜ := by
    intro y hy
    simp only [Set.mem_Icc] at hy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  have hlog : DifferentiableOn ℝ Real.log (Set.Icc U (2 * U)) :=
    Real.differentiableOn_log.mono hsub
  have hphase : phase z = fun v => (z / (2 * Real.pi)) * Real.log v := by
    funext v; unfold phase; ring
  rw [hphase]
  exact hlog.const_mul _

lemma contDiffOn_phase (z U : ℝ) (hU : 1 ≤ U) :
    ContDiffOn ℝ 2 (phase z) (Set.Icc U (2 * U)) := by
  have hsub : Set.Icc U (2 * U) ⊆ {0}ᶜ := by
    intro y hy
    simp only [Set.mem_Icc] at hy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  have hlog : ContDiffOn ℝ (2 : ℕ) Real.log (Set.Icc U (2 * U)) :=
    Real.contDiffOn_log.mono hsub
  have hphase : phase z = fun v => (z / (2 * Real.pi)) * Real.log v := by
    funext v; unfold phase; ring
  rw [hphase]
  exact (contDiffOn_const).mul hlog

lemma antitoneOn_deriv_phase_of_nonneg (z U : ℝ) (hz : 0 ≤ z) (hU : 1 ≤ U) :
    AntitoneOn (deriv (phase z)) (Set.Icc U (2 * U)) := by
  rw [deriv_phase_eq]
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  have ha0 : (0 : ℝ) < a := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hinv : b⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hb0 ha0).mpr hab
  have hC : (0 : ℝ) ≤ z / (2 * Real.pi) := by
    apply div_nonneg hz
    linarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_left hinv hC

lemma monotoneOn_deriv_phase_of_nonpos (z U : ℝ) (hz : z ≤ 0) (hU : 1 ≤ U) :
    MonotoneOn (deriv (phase z)) (Set.Icc U (2 * U)) := by
  rw [deriv_phase_eq]
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  have ha0 : (0 : ℝ) < a := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hinv : b⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hb0 ha0).mpr hab
  have hC : z / (2 * Real.pi) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg hz
    linarith [Real.pi_pos]
  exact mul_le_mul_of_nonpos_left hinv hC

lemma abs_deriv_phase (z y : ℝ) (hy : 0 < y) :
    |deriv (phase z) y| = (|z| / (2 * Real.pi)) * y⁻¹ := by
  rw [deriv_phase_apply, abs_mul]
  congr 1
  · rw [abs_div]
    have hpi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    rw [abs_of_pos hpi]
  · rw [abs_of_pos (inv_pos.mpr hy)]

lemma abs_iter2_phase (z y : ℝ) (hy : 0 < y) :
    |iteratedDeriv 2 (phase z) y| = (|z| / (2 * Real.pi)) * ((y ^ 2)⁻¹) := by
  rw [iteratedDeriv2_phase_apply, abs_mul]
  congr 1
  · rw [abs_div]
    have hpi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    rw [abs_of_pos hpi]
  · rw [abs_neg, abs_inv]
    have hy2 : (0 : ℝ) < y ^ 2 := by positivity
    rw [abs_of_pos hy2]

lemma lam1_pos (z U : ℝ) (hz : 0 < |z|) (hU : 0 < U) :
    (0 : ℝ) < |z| / (4 * Real.pi * U) := by
  apply div_pos hz
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

lemma lam1_le_half (z U : ℝ) (hU : 1 ≤ U) (hzU : |z| ≤ U) :
    |z| / (4 * Real.pi * U) ≤ 1 / 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hU0 : (0 : ℝ) < U := by linarith
  have h4piU : (0 : ℝ) < 4 * Real.pi * U := by
    have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  rw [div_le_iff₀ h4piU]
  nlinarith [abs_nonneg z, hzU, hpi, hU0, Real.pi_pos]

lemma three_lam1_le_one (z U : ℝ) (hU : 1 ≤ U) (hzU : |z| ≤ U) :
    3 * (|z| / (4 * Real.pi * U)) ≤ 1 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hU0 : (0 : ℝ) < U := by linarith
  have h4piU : (0 : ℝ) < 4 * Real.pi * U := by
    have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  have h1 : 3 * (|z| / (4 * Real.pi * U)) = (3 * |z|) / (4 * Real.pi * U) := by ring
  rw [h1, div_le_one h4piU]
  nlinarith [abs_nonneg z, hzU, hpi, hU0, Real.pi_pos]

lemma first_abs_lower (z U y : ℝ) (hU : 1 ≤ U) (hy : y ∈ Set.Icc U (2 * U)) :
    |z| / (4 * Real.pi * U) ≤ (|z| / (2 * Real.pi)) * y⁻¹ := by
  simp only [Set.mem_Icc] at hy
  obtain ⟨hUy, hyU⟩ := hy
  have hU0 : (0 : ℝ) < U := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have h2U0 : (0 : ℝ) < 2 * U := by linarith
  have hC0 : (0 : ℝ) ≤ |z| / (2 * Real.pi) := by
    apply div_nonneg (abs_nonneg _)
    linarith [Real.pi_pos]
  have hinv : (2 * U)⁻¹ ≤ y⁻¹ := (inv_le_inv₀ h2U0 hy0).mpr hyU
  have hle : (|z| / (2 * Real.pi)) * (2 * U)⁻¹ ≤ (|z| / (2 * Real.pi)) * y⁻¹ :=
    mul_le_mul_of_nonneg_left hinv hC0
  have heq : (|z| / (2 * Real.pi)) * (2 * U)⁻¹ = |z| / (4 * Real.pi * U) := by
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hU' : U ≠ 0 := ne_of_gt hU0
    field_simp
    ring
  rw [heq] at hle
  exact hle

lemma first_abs_upper (z U y : ℝ) (hU : 1 ≤ U) (hzU : |z| ≤ U)
    (hy : y ∈ Set.Icc U (2 * U)) :
    (|z| / (2 * Real.pi)) * y⁻¹ ≤ 1 - |z| / (4 * Real.pi * U) := by
  simp only [Set.mem_Icc] at hy
  obtain ⟨hUy, hyU⟩ := hy
  have hU0 : (0 : ℝ) < U := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hC0 : (0 : ℝ) ≤ |z| / (2 * Real.pi) := by
    apply div_nonneg (abs_nonneg _)
    linarith [Real.pi_pos]
  have hinv : y⁻¹ ≤ U⁻¹ := (inv_le_inv₀ hy0 hU0).mpr hUy
  have hle : (|z| / (2 * Real.pi)) * y⁻¹ ≤ (|z| / (2 * Real.pi)) * U⁻¹ :=
    mul_le_mul_of_nonneg_left hinv hC0
  have heq : (|z| / (2 * Real.pi)) * U⁻¹ = 2 * (|z| / (4 * Real.pi * U)) := by
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hU' : U ≠ 0 := ne_of_gt hU0
    field_simp
    ring
  rw [heq] at hle
  have h3 : 3 * (|z| / (4 * Real.pi * U)) ≤ 1 := three_lam1_le_one z U hU hzU
  linarith

lemma lam2_pos (z U : ℝ) (hz : 0 < |z|) (hU : 0 < U) :
    (0 : ℝ) < |z| / (8 * Real.pi * U ^ 2) := by
  apply div_pos hz
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

lemma second_abs_bounds (z U y : ℝ) (hU : 1 ≤ U) (hy : y ∈ Set.Icc U (2 * U)) :
    |z| / (8 * Real.pi * U ^ 2) ≤ (|z| / (2 * Real.pi)) * ((y ^ 2)⁻¹) ∧
      (|z| / (2 * Real.pi)) * ((y ^ 2)⁻¹) ≤ 4 * (|z| / (8 * Real.pi * U ^ 2)) := by
  simp only [Set.mem_Icc] at hy
  obtain ⟨hUy, hyU⟩ := hy
  have hU0 : (0 : ℝ) < U := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hy20 : (0 : ℝ) < y ^ 2 := by positivity
  have hU20 : (0 : ℝ) < U ^ 2 := by positivity
  have h4U20 : (0 : ℝ) < 4 * U ^ 2 := by positivity
  have hC0 : (0 : ℝ) ≤ |z| / (2 * Real.pi) := by
    apply div_nonneg (abs_nonneg _)
    linarith [Real.pi_pos]
  have hy2_lo : U ^ 2 ≤ y ^ 2 := by
    exact pow_le_pow_left₀ (by linarith) hUy 2
  have hy2_hi : y ^ 2 ≤ (2 * U) ^ 2 := by
    exact pow_le_pow_left₀ (by linarith) hyU 2
  have h4U_eq : (2 * U) ^ 2 = 4 * U ^ 2 := by ring
  rw [h4U_eq] at hy2_hi
  have hinv_lo : (4 * U ^ 2)⁻¹ ≤ ((y ^ 2))⁻¹ := (inv_le_inv₀ h4U20 hy20).mpr hy2_hi
  have hinv_hi : ((y ^ 2))⁻¹ ≤ (U ^ 2)⁻¹ := (inv_le_inv₀ hy20 hU20).mpr hy2_lo
  constructor
  · have hle : (|z| / (2 * Real.pi)) * (4 * U ^ 2)⁻¹ ≤
        (|z| / (2 * Real.pi)) * ((y ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hinv_lo hC0
    have heq : (|z| / (2 * Real.pi)) * (4 * U ^ 2)⁻¹ = |z| / (8 * Real.pi * U ^ 2) := by
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      have hU' : U ≠ 0 := ne_of_gt hU0
      field_simp
      ring
    rw [heq] at hle
    exact hle
  · have hle : (|z| / (2 * Real.pi)) * ((y ^ 2)⁻¹) ≤
        (|z| / (2 * Real.pi)) * (U ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_hi hC0
    have heq : (|z| / (2 * Real.pi)) * (U ^ 2)⁻¹ = 4 * (|z| / (8 * Real.pi * U ^ 2)) := by
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      have hU' : U ≠ 0 := ne_of_gt hU0
      field_simp
      ring
    rw [heq] at hle
    exact hle

lemma toNat_cast (m : ℤ) (hm : 0 ≤ m) : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
  have h : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
  have hR : ((((m.toNat : ℕ) : ℤ)) : ℝ) = (m : ℝ) := by rw [h]
  have hC : ((((m.toNat : ℕ) : ℤ)) : ℝ) = ((m.toNat : ℕ) : ℝ) :=
    Int.cast_natCast _
  rw [← hC] at *
  exact hR

lemma ceil_nonneg (U : ℝ) (hU : 1 ≤ U) : (0 : ℤ) ≤ ⌈U⌉ := by
  have hle : (U : ℝ) ≤ ((⌈U⌉ : ℤ) : ℝ) := Int.le_ceil U
  have h1 : (1 : ℝ) ≤ ((⌈U⌉ : ℤ) : ℝ) := le_trans hU hle
  have h0 : (0 : ℝ) < ((⌈U⌉ : ℤ) : ℝ) := lt_of_lt_of_le (by norm_num) h1
  exact le_of_lt (Int.cast_pos.mp h0)

lemma floor_nonneg (U : ℝ) (hU : 1 ≤ U) : (0 : ℤ) ≤ ⌊2 * U⌋ := by
  have hlt : (2 * U - 1 : ℝ) < ((⌊2 * U⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor _
  have h0 : (0 : ℝ) < (((⌊2 * U⌋ : ℤ)) : ℝ) := by linarith
  exact le_of_lt (Int.cast_pos.mp h0)

lemma image_eq (U : ℝ) (hU : 1 ≤ U) :
    Finset.image Int.toNat (Finset.Icc ⌈U⌉ ⌊2 * U⌋) =
      Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊ := by
  have ha0 : (0 : ℤ) ≤ ⌈U⌉ := ceil_nonneg U hU
  have hb0 : (0 : ℤ) ≤ ⌊2 * U⌋ := floor_nonneg U hU
  have ha_eq : (⌈U⌉).toNat = ⌈U⌉₊ := Int.ceil_toNat U
  have hb_eq : (⌊2 * U⌋).toNat = ⌊2 * U⌋₊ := Int.floor_toNat _
  apply Finset.ext
  intro x
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨ham, hmb⟩, rfl⟩
    rw [← ha_eq, ← hb_eq]
    exact ⟨Int.toNat_le_toNat ham, Int.toNat_le_toNat hmb⟩
  · intro hx
    obtain ⟨hax, hxb⟩ := hx
    rw [← ha_eq] at hax
    rw [← hb_eq] at hxb
    refine ⟨(x : ℤ), ⟨?_, ?_⟩, Int.toNat_natCast x⟩
    · rw [Int.toNat_le] at hax
      exact hax
    · have hxb' : x ≤ (⌊2 * U⌋).toNat := hxb
      rw [Int.le_toNat hb0] at hxb'
      exact hxb'

lemma sum_eq (U z : ℝ) (hU : 1 ≤ U) :
    (∑ n ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, Blueprint.Analytic.e (phase z (n : ℝ))) =
      ∑ m ∈ Finset.Icc ⌈U⌉ ⌊2 * U⌋, Blueprint.Analytic.e (phase z (m : ℝ)) := by
  have ha0 : (0 : ℤ) ≤ ⌈U⌉ := ceil_nonneg U hU
  have him : Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊ =
      Finset.image Int.toNat (Finset.Icc ⌈U⌉ ⌊2 * U⌋) := (image_eq U hU).symm
  rw [him, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_Icc] at hm
    obtain ⟨ham, _⟩ := hm
    have hm0 : (0 : ℤ) ≤ m := le_trans ha0 ham
    have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := toNat_cast m hm0
    rw [hcast]
  · intro x hx y hy hxy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
    obtain ⟨hax, _⟩ := hx
    obtain ⟨hay, _⟩ := hy
    have hx0 : (0 : ℤ) ≤ x := le_trans ha0 hax
    have hy0 : (0 : ℤ) ≤ y := le_trans ha0 hay
    have hx_eq : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0
    have hy_eq : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
    have h : ((x.toNat : ℕ) : ℤ) = ((y.toNat : ℕ) : ℤ) := by rw [hxy]
    rw [hx_eq, hy_eq] at h
    exact h

lemma first_pos_apply (K1 : ℝ) (hK1 : ∀ (lo hi lam : ℝ) (j : ℤ) (f : ℝ → ℝ),
      lo ≤ hi → 0 < lam → lam ≤ 1 / 2 → DifferentiableOn ℝ f (Set.Icc lo hi) →
      (MonotoneOn (deriv f) (Set.Icc lo hi) ∨ AntitoneOn (deriv f) (Set.Icc lo hi)) →
      (∀ y ∈ Set.Icc lo hi, j + lam ≤ deriv f y ∧ deriv f y ≤ j + 1 - lam) →
      ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, Blueprint.Analytic.e (f n)‖ ≤ K1 / lam)
    (_Y U z : ℝ) (hU : 1 ≤ U) (hz1 : 1 ≤ z) (hzU : z ≤ U) :
    ‖Blueprint.Analytic.dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z‖ ≤
      K1 / (|z| / (4 * Real.pi * U)) := by
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hz_abs : |z| = z := abs_of_nonneg hz0
  have hU0 : (0 : ℝ) < U := by linarith
  have hzU_abs : |z| ≤ U := by rw [hz_abs]; exact hzU
  have hz_pos_abs : (0 : ℝ) < |z| := by rw [hz_abs]; linarith
  have hlam_pos : (0 : ℝ) < |z| / (4 * Real.pi * U) := lam1_pos z U hz_pos_abs hU0
  have hlam_half : |z| / (4 * Real.pi * U) ≤ 1 / 2 := lam1_le_half z U hU hzU_abs
  have hlohi : U ≤ 2 * U := by linarith
  have hdiff : DifferentiableOn ℝ (phase z) (Set.Icc U (2 * U)) :=
    differentiableOn_phase z U hU
  have hmono : (MonotoneOn (deriv (phase z)) (Set.Icc U (2 * U)) ∨
      AntitoneOn (deriv (phase z)) (Set.Icc U (2 * U))) :=
    Or.inr (antitoneOn_deriv_phase_of_nonneg z U hz0 hU)
  have hbds : ∀ y ∈ Set.Icc U (2 * U),
      (0 : ℤ) + |z| / (4 * Real.pi * U) ≤ deriv (phase z) y ∧
        deriv (phase z) y ≤ (0 : ℤ) + 1 - |z| / (4 * Real.pi * U) := by
    intro y hy
    have hlow : |z| / (4 * Real.pi * U) ≤ (|z| / (2 * Real.pi)) * y⁻¹ :=
      first_abs_lower z U y hU hy
    have hhigh : (|z| / (2 * Real.pi)) * y⁻¹ ≤ 1 - |z| / (4 * Real.pi * U) :=
      first_abs_upper z U y hU hzU_abs hy
    have hderiv_eq : deriv (phase z) y = (|z| / (2 * Real.pi)) * y⁻¹ := by
      rw [deriv_phase_apply, hz_abs]
    rw [hderiv_eq]
    constructor
    · simpa using hlow
    · simpa using hhigh
  have hbound := hK1 U (2 * U) (|z| / (4 * Real.pi * U)) 0 (phase z)
    hlohi hlam_pos hlam_half hdiff hmono hbds
  have hdp_eq : Blueprint.Analytic.dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z =
      ∑ m ∈ Finset.Icc ⌈U⌉ ⌊2 * U⌋, Blueprint.Analytic.e (phase z (m : ℝ)) := by
    rw [dp_eq_phase_sum, sum_eq U z hU]
  rw [hdp_eq]
  exact hbound

lemma first_neg_apply (K1 : ℝ) (hK1 : ∀ (lo hi lam : ℝ) (j : ℤ) (f : ℝ → ℝ),
      lo ≤ hi → 0 < lam → lam ≤ 1 / 2 → DifferentiableOn ℝ f (Set.Icc lo hi) →
      (MonotoneOn (deriv f) (Set.Icc lo hi) ∨ AntitoneOn (deriv f) (Set.Icc lo hi)) →
      (∀ y ∈ Set.Icc lo hi, j + lam ≤ deriv f y ∧ deriv f y ≤ j + 1 - lam) →
      ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, Blueprint.Analytic.e (f n)‖ ≤ K1 / lam)
    (_Y U z : ℝ) (hU : 1 ≤ U) (hz1 : z ≤ -1) (hzU : -U ≤ z) :
    ‖Blueprint.Analytic.dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z‖ ≤
      K1 / (|z| / (4 * Real.pi * U)) := by
  have hz0 : z ≤ (0 : ℝ) := by linarith
  have hz_abs : |z| = -z := abs_of_nonpos hz0
  have hU0 : (0 : ℝ) < U := by linarith
  have hzU_abs : |z| ≤ U := by rw [hz_abs]; linarith
  have hz_pos_abs : (0 : ℝ) < |z| := by rw [hz_abs]; linarith
  have hlam_pos : (0 : ℝ) < |z| / (4 * Real.pi * U) := lam1_pos z U hz_pos_abs hU0
  have hlam_half : |z| / (4 * Real.pi * U) ≤ 1 / 2 := lam1_le_half z U hU hzU_abs
  have hlohi : U ≤ 2 * U := by linarith
  have hdiff : DifferentiableOn ℝ (phase z) (Set.Icc U (2 * U)) :=
    differentiableOn_phase z U hU
  have hmono : (MonotoneOn (deriv (phase z)) (Set.Icc U (2 * U)) ∨
      AntitoneOn (deriv (phase z)) (Set.Icc U (2 * U))) :=
    Or.inl (monotoneOn_deriv_phase_of_nonpos z U hz0 hU)
  have hbds : ∀ y ∈ Set.Icc U (2 * U),
      (-1 : ℤ) + |z| / (4 * Real.pi * U) ≤ deriv (phase z) y ∧
        deriv (phase z) y ≤ (-1 : ℤ) + 1 - |z| / (4 * Real.pi * U) := by
    intro y hy
    have hlow : |z| / (4 * Real.pi * U) ≤ (|z| / (2 * Real.pi)) * y⁻¹ :=
      first_abs_lower z U y hU hy
    have hhigh : (|z| / (2 * Real.pi)) * y⁻¹ ≤ 1 - |z| / (4 * Real.pi * U) :=
      first_abs_upper z U y hU hzU_abs hy
    have hy_mem : y ∈ Set.Icc U (2 * U) := hy
    simp only [Set.mem_Icc] at hy_mem
    obtain ⟨hUy, _⟩ := hy_mem
    have hy0 : (0 : ℝ) < y := by linarith
    have hderiv_abs : |deriv (phase z) y| = (|z| / (2 * Real.pi)) * y⁻¹ :=
      abs_deriv_phase z y hy0
    have hderiv_nonpos : deriv (phase z) y ≤ 0 := by
      rw [deriv_phase_apply]
      apply mul_nonpos_of_nonpos_of_nonneg
      · apply div_nonpos_of_nonpos_of_nonneg hz0
        linarith [Real.pi_pos]
      · exact inv_nonneg.mpr hy0.le
    have hderiv_eq : deriv (phase z) y = -(((|z| / (2 * Real.pi)) * y⁻¹)) := by
      have h := abs_of_nonpos hderiv_nonpos
      rw [hderiv_abs] at h
      linarith
    rw [hderiv_eq]
    constructor
    · simp only [Int.cast_neg, Int.cast_one]
      linarith
    · simp only [Int.cast_neg, Int.cast_one]
      linarith
  have hbound := hK1 U (2 * U) (|z| / (4 * Real.pi * U)) (-1) (phase z)
    hlohi hlam_pos hlam_half hdiff hmono hbds
  have hdp_eq : Blueprint.Analytic.dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z =
      ∑ m ∈ Finset.Icc ⌈U⌉ ⌊2 * U⌋, Blueprint.Analytic.e (phase z (m : ℝ)) := by
    rw [dp_eq_phase_sum, sum_eq U z hU]
  rw [hdp_eq]
  exact hbound

lemma second_apply (K2 : ℝ) (hK2 : ∀ (lo hi lam : ℝ) (f : ℝ → ℝ),
      lo ≤ hi → 0 < lam → ContDiffOn ℝ 2 f (Set.Icc lo hi) →
      (∀ y ∈ Set.Icc lo hi, lam ≤ |iteratedDeriv 2 f y| ∧
        |iteratedDeriv 2 f y| ≤ 4 * lam) →
      ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, Blueprint.Analytic.e (f n)‖ ≤
        K2 * ((hi - lo + 1) * Real.sqrt lam + (Real.sqrt lam)⁻¹))
    (_Y U z : ℝ) (hU : 1 ≤ U) (hzU : U < |z|) :
    ‖Blueprint.Analytic.dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z‖ ≤
      K2 * ((U + 1) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) +
        (Real.sqrt (|z| / (8 * Real.pi * U ^ 2)))⁻¹) := by
  have hU0 : (0 : ℝ) < U := by linarith
  have hz_pos : (0 : ℝ) < |z| := lt_trans hU0 hzU
  have hlam_pos : (0 : ℝ) < |z| / (8 * Real.pi * U ^ 2) :=
    lam2_pos z U hz_pos hU0
  have hlohi : U ≤ 2 * U := by linarith
  have hcont : ContDiffOn ℝ 2 (phase z) (Set.Icc U (2 * U)) :=
    contDiffOn_phase z U hU
  have hbds : ∀ y ∈ Set.Icc U (2 * U),
      |z| / (8 * Real.pi * U ^ 2) ≤ |iteratedDeriv 2 (phase z) y| ∧
        |iteratedDeriv 2 (phase z) y| ≤ 4 * (|z| / (8 * Real.pi * U ^ 2)) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by
      simp only [Set.mem_Icc] at hy
      linarith
    have habs : |iteratedDeriv 2 (phase z) y| = (|z| / (2 * Real.pi)) * ((y ^ 2)⁻¹) :=
      abs_iter2_phase z y hy0
    rw [habs]
    exact second_abs_bounds z U y hU hy
  have hbound := hK2 U (2 * U) (|z| / (8 * Real.pi * U ^ 2)) (phase z)
    hlohi hlam_pos hcont hbds
  have hdp_eq : Blueprint.Analytic.dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z =
      ∑ m ∈ Finset.Icc ⌈U⌉ ⌊2 * U⌋, Blueprint.Analytic.e (phase z (m : ℝ)) := by
    rw [dp_eq_phase_sum, sum_eq U z hU]
  rw [hdp_eq]
  have hhi : (2 * U - U + 1 : ℝ) = U + 1 := by ring
  simpa [hhi] using hbound

lemma U_mul_sqrt_lam (U z : ℝ) (hU : 0 < U) (hz : 0 ≤ |z|) :
    U * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) = Real.sqrt (|z| / (8 * Real.pi)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
  have hU2 : (0 : ℝ) < U ^ 2 := by positivity
  have h1 : |z| / (8 * Real.pi * U ^ 2) = (|z| / (8 * Real.pi)) / (U ^ 2) := by
    rw [div_mul_eq_div_div]
  rw [h1, Real.sqrt_div (div_nonneg hz (le_of_lt h8pi)) _,
    Real.sqrt_sq hU.le, mul_comm, div_mul_cancel₀ _ (ne_of_gt hU)]

lemma first_final_le (K1 Y U z : ℝ) (hK1 : 0 < K1) (hU : 1 ≤ U)
    (hz1 : 1 ≤ |z|) :
    K1 / (|z| / (4 * Real.pi * U)) ≤ K1 * 8 * Real.pi * (U / (1 + |z|) + Real.sqrt Y) := by
  have hU0 : (0 : ℝ) < U := by linarith [hU]
  have hz0 : (0 : ℝ) < |z| := lt_of_lt_of_le (by norm_num) hz1
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h4piU : (0 : ℝ) < 4 * Real.pi * U := by positivity
  have h1pz : (0 : ℝ) < 1 + |z| := by positivity
  have hz_ne : |z| ≠ 0 := ne_of_gt hz0
  have hU_ne : U ≠ 0 := ne_of_gt hU0
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_eq : K1 / (|z| / (4 * Real.pi * U)) = K1 * 4 * Real.pi * U / |z| := by
    field_simp
  rw [h_eq]
  have h_one_div : (1 : ℝ) / |z| ≤ 2 / (1 + |z|) := by
    rw [div_le_div_iff₀ hz0 h1pz]
    linarith
  have hC_nonneg : (0 : ℝ) ≤ K1 * 4 * Real.pi * U := by positivity
  have h_step1 : K1 * 4 * Real.pi * U / |z| ≤ K1 * 4 * Real.pi * U * (2 / (1 + |z|)) := by
    have h1 : K1 * 4 * Real.pi * U / |z| = (K1 * 4 * Real.pi * U) * (1 / |z|) := by
      rw [div_eq_mul_one_div]
    have h2 : K1 * 4 * Real.pi * U * (2 / (1 + |z|)) =
        (K1 * 4 * Real.pi * U) * (2 / (1 + |z|)) := rfl
    rw [h1]
    exact mul_le_mul_of_nonneg_left h_one_div hC_nonneg
  have h_step2 : K1 * 4 * Real.pi * U * (2 / (1 + |z|)) =
      K1 * 8 * Real.pi * (U / (1 + |z|)) := by
    field_simp
    ring
  rw [h_step2] at h_step1
  have h_sqrt_nonneg : (0 : ℝ) ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hK8pi_nonneg : (0 : ℝ) ≤ K1 * 8 * Real.pi := by positivity
  have h_le_add : U / (1 + |z|) ≤ U / (1 + |z|) + Real.sqrt Y :=
    le_add_of_nonneg_right h_sqrt_nonneg
  have h_step3 : K1 * 8 * Real.pi * (U / (1 + |z|)) ≤
      K1 * 8 * Real.pi * (U / (1 + |z|) + Real.sqrt Y) :=
    mul_le_mul_of_nonneg_left h_le_add hK8pi_nonneg
  linarith

lemma succ_mul_sqrt_le (U Y z : ℝ) (hU : 1 ≤ U) (hUY : U ≤ Y) (hzY : |z| ≤ Y) :
    (U + 1) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) ≤ 2 * Real.sqrt Y := by
  have hU0 : (0 : ℝ) < U := by linarith
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
  have h8pi_ge : (1 : ℝ) ≤ 8 * Real.pi := by linarith
  have hU1 : U + 1 ≤ 2 * U := by linarith
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) :=
    Real.sqrt_nonneg _
  have hle1 : (U + 1) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) ≤
      (2 * U) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) :=
    mul_le_mul_of_nonneg_right hU1 hsqrt_nonneg
  have hU_mul : U * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) =
      Real.sqrt (|z| / (8 * Real.pi)) :=
    U_mul_sqrt_lam U z hU0 (abs_nonneg _)
  have h2U_eq : (2 * U) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) =
      2 * Real.sqrt (|z| / (8 * Real.pi)) := by
    calc (2 * U) * Real.sqrt _ = 2 * (U * Real.sqrt _) := by ring
      _ = 2 * Real.sqrt (|z| / (8 * Real.pi)) := by rw [hU_mul]
  rw [h2U_eq] at hle1
  have hdiv_le : |z| / (8 * Real.pi) ≤ Y := by
    have h1 : |z| / (8 * Real.pi) ≤ Y / (8 * Real.pi) :=
      (div_le_div_iff_of_pos_right h8pi).mpr hzY
    have h2 : Y / (8 * Real.pi) ≤ Y :=
      div_le_self hY0 h8pi_ge
    linarith
  have hsqrt_le : Real.sqrt (|z| / (8 * Real.pi)) ≤ Real.sqrt Y :=
    Real.sqrt_le_sqrt hdiv_le
  have hle2 : 2 * Real.sqrt (|z| / (8 * Real.pi)) ≤ 2 * Real.sqrt Y :=
    mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
  linarith

lemma inv_sqrt_le (U Y z : ℝ) (hU : 1 ≤ U) (hUY : U ≤ Y) (_hzY : |z| ≤ Y)
    (hzU : U < |z|) :
    (Real.sqrt (|z| / (8 * Real.pi * U ^ 2)))⁻¹ ≤
      Real.sqrt (8 * Real.pi) * Real.sqrt Y := by
  have hU0 : (0 : ℝ) < U := by linarith
  have hz0 : (0 : ℝ) < |z| := lt_trans hU0 hzU
  have hY0 : (0 : ℝ) < Y := lt_of_lt_of_le hU0 hUY
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
  have hsqrt_z_pos : (0 : ℝ) < Real.sqrt |z| := Real.sqrt_pos.mpr hz0
  have hU_div_le : U / Real.sqrt |z| ≤ Real.sqrt Y := by
    have hU_eq : U = Real.sqrt U * Real.sqrt U :=
      (Real.mul_self_sqrt hU0.le).symm
    have hdiv_eq : U / Real.sqrt |z| =
        Real.sqrt U * (Real.sqrt U / Real.sqrt |z|) := by
      conv_lhs => rw [hU_eq]
      rw [mul_div_assoc]
    rw [hdiv_eq]
    have hsqrt_div : Real.sqrt U / Real.sqrt |z| = Real.sqrt (U / |z|) := by
      rw [Real.sqrt_div hU0.le _]
    rw [hsqrt_div]
    have hUdiv_le_one : U / |z| ≤ 1 := by
      rw [div_le_one hz0]
      linarith
    have hsqrt_le_one : Real.sqrt (U / |z|) ≤ 1 := by
      have h1 : Real.sqrt (U / |z|) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt hUdiv_le_one
      rwa [Real.sqrt_one] at h1
    have hsqrtU_nonneg : (0 : ℝ) ≤ Real.sqrt U := Real.sqrt_nonneg _
    have hle1 : Real.sqrt U * Real.sqrt (U / |z|) ≤ Real.sqrt U * 1 :=
      mul_le_mul_of_nonneg_left hsqrt_le_one hsqrtU_nonneg
    rw [mul_one] at hle1
    have hle2 : Real.sqrt U ≤ Real.sqrt Y := Real.sqrt_le_sqrt hUY
    linarith
  have hsqrt_lam_eq : Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) =
      Real.sqrt |z| / (Real.sqrt (8 * Real.pi) * U) := by
    have h8pi_nonneg : (0 : ℝ) ≤ 8 * Real.pi := le_of_lt h8pi
    have hU2_nonneg : (0 : ℝ) ≤ U ^ 2 := by positivity
    have h1 : (8 : ℝ) * Real.pi * U ^ 2 = (8 * Real.pi) * (U ^ 2) := by ring
    rw [h1, Real.sqrt_div (abs_nonneg z) _,
      Real.sqrt_mul h8pi_nonneg _, Real.sqrt_sq hU0.le]
  have h_inv_eq : (Real.sqrt (|z| / (8 * Real.pi * U ^ 2)))⁻¹ =
      (Real.sqrt (8 * Real.pi) * U) / Real.sqrt |z| := by
    rw [hsqrt_lam_eq, inv_div]
  rw [h_inv_eq, mul_div_assoc]
  have h8pi_sqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (8 * Real.pi) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_left hU_div_le h8pi_sqrt_nonneg

lemma trivial_final_le (Y U z : ℝ) (hU : 1 ≤ U) (hUY : U ≤ Y) (hz : |z| < 1) :
    ‖Blueprint.Analytic.dp (Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) (fun _ => 1) z‖ ≤
      2 * (U / (1 + |z|) + Real.sqrt Y) := by
  have hcard := norm_dp_le_card U z
  have hcard_le := card_le_succ U hU
  have hY1 : (1 : ℝ) ≤ Y := le_trans hU hUY
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
  have hU0 : (0 : ℝ) < U := by linarith
  have h1pz_pos : (0 : ℝ) < 1 + |z| := by positivity
  have h1pz_le : 1 + |z| ≤ 2 := by
    have h := abs_nonneg z
    linarith
  have h_one_div : (1 : ℝ) / 2 ≤ 1 / (1 + |z|) :=
    one_div_le_one_div_of_le h1pz_pos h1pz_le
  have hU_div_ge : U / 2 ≤ U / (1 + |z|) := by
    have h1 : U / 2 = U * (1 / 2) := by rw [div_eq_mul_one_div]
    have h2 : U / (1 + |z|) = U * (1 / (1 + |z|)) := by rw [div_eq_mul_one_div]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left h_one_div hU0.le
  have hU_le : U ≤ 2 * (U / (1 + |z|)) := by
    have h1 : 2 * (U / 2) = U := by field_simp
    have h2 : 2 * (U / 2) ≤ 2 * (U / (1 + |z|)) :=
      mul_le_mul_of_nonneg_left hU_div_ge (by norm_num)
    linarith
  have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt Y := by linarith [Real.sqrt_nonneg Y]
  have hU1_le : U + 1 ≤ 2 * (U / (1 + |z|)) + 2 * Real.sqrt Y := by linarith
  have h2_eq : 2 * (U / (1 + |z|)) + 2 * Real.sqrt Y =
      2 * (U / (1 + |z|) + Real.sqrt Y) := by ring
  rw [h2_eq] at hU1_le
  linarith

lemma second_final_le (K2 Y U z : ℝ) (hK2 : 0 < K2) (hU : 1 ≤ U) (hUY : U ≤ Y)
    (hzY : |z| ≤ Y) (hzU : U < |z|) :
    K2 * ((U + 1) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) +
      (Real.sqrt (|z| / (8 * Real.pi * U ^ 2)))⁻¹) ≤
      K2 * (2 + Real.sqrt (8 * Real.pi)) * (U / (1 + |z|) + Real.sqrt Y) := by
  have hU0 : (0 : ℝ) < U := by linarith
  have h1 : (U + 1) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) ≤ 2 * Real.sqrt Y :=
    succ_mul_sqrt_le U Y z hU hUY hzY
  have h2 : (Real.sqrt (|z| / (8 * Real.pi * U ^ 2)))⁻¹ ≤
      Real.sqrt (8 * Real.pi) * Real.sqrt Y :=
    inv_sqrt_le U Y z hU hUY hzY hzU
  have hsum_le : (U + 1) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) +
      (Real.sqrt (|z| / (8 * Real.pi * U ^ 2)))⁻¹ ≤
      (2 + Real.sqrt (8 * Real.pi)) * Real.sqrt Y := by
    have h3 : (U + 1) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) +
        (Real.sqrt (|z| / (8 * Real.pi * U ^ 2)))⁻¹ ≤
        2 * Real.sqrt Y + Real.sqrt (8 * Real.pi) * Real.sqrt Y := by
      exact add_le_add h1 h2
    have h4 : 2 * Real.sqrt Y + Real.sqrt (8 * Real.pi) * Real.sqrt Y =
        (2 + Real.sqrt (8 * Real.pi)) * Real.sqrt Y := by ring
    linarith
  have hY_nonneg : (0 : ℝ) ≤ U / (1 + |z|) := by
    apply div_nonneg (le_of_lt hU0)
    positivity
  have hle_add : Real.sqrt Y ≤ U / (1 + |z|) + Real.sqrt Y :=
    le_add_of_nonneg_left hY_nonneg
  have hle_mul : (2 + Real.sqrt (8 * Real.pi)) * Real.sqrt Y ≤
      (2 + Real.sqrt (8 * Real.pi)) * (U / (1 + |z|) + Real.sqrt Y) := by
    apply mul_le_mul_of_nonneg_left hle_add
    positivity
  have hK2_nonneg : (0 : ℝ) ≤ K2 := le_of_lt hK2
  have h_le : (U + 1) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) +
      (Real.sqrt (|z| / (8 * Real.pi * U ^ 2)))⁻¹ ≤
      (2 + Real.sqrt (8 * Real.pi)) * (U / (1 + |z|) + Real.sqrt Y) :=
    le_trans hsum_le hle_mul
  calc K2 * ((U + 1) * Real.sqrt (|z| / (8 * Real.pi * U ^ 2)) +
      (Real.sqrt (|z| / (8 * Real.pi * U ^ 2)))⁻¹) ≤
      K2 * ((2 + Real.sqrt (8 * Real.pi)) * (U / (1 + |z|) + Real.sqrt Y)) :=
        mul_le_mul_of_nonneg_left h_le hK2_nonneg
    _ = K2 * (2 + Real.sqrt (8 * Real.pi)) * (U / (1 + |z|) + Real.sqrt Y) := by ring

theorem SparseGramKernelTask_proof : SparseGramKernelTask := by
  intro hD
  obtain ⟨K1, hK1pos, hK1⟩ := hD.1
  obtain ⟨K2, hK2pos, hK2⟩ := hD.2 4 (by norm_num)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h8pi_sqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (8 * Real.pi) := Real.sqrt_nonneg _
  have hK1_8pi_pos : (0 : ℝ) < K1 * 8 * Real.pi := by positivity
  have hK2_2pi_pos : (0 : ℝ) < K2 * (2 + Real.sqrt (8 * Real.pi)) := by
    apply mul_pos hK2pos
    linarith
  let K := max (max 2 (K1 * 8 * Real.pi)) (K2 * (2 + Real.sqrt (8 * Real.pi)))
  have hK_pos : (0 : ℝ) < K := by
    unfold K
    apply lt_max_of_lt_left
    apply lt_max_of_lt_left
    norm_num
  refine ⟨K, hK_pos, fun Y U z hU hUY hzY => ?_⟩
  have hU0 : (0 : ℝ) < U := by linarith
  have hR_nonneg : (0 : ℝ) ≤ U / (1 + |z|) + Real.sqrt Y := by
    have h1 : (0 : ℝ) ≤ U / (1 + |z|) := by
      apply div_nonneg (le_of_lt hU0)
      positivity
    linarith [Real.sqrt_nonneg Y]
  have h2_le_K : (2 : ℝ) ≤ K := by
    unfold K
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hK1_le_K : K1 * 8 * Real.pi ≤ K := by
    unfold K
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hK2_le_K : K2 * (2 + Real.sqrt (8 * Real.pi)) ≤ K := by
    unfold K
    exact le_max_right _ _
  by_cases h_triv : |z| < 1
  · have hbound := trivial_final_le Y U z hU hUY h_triv
    calc ‖Blueprint.Analytic.dp _ _ _‖ ≤ 2 * (U / (1 + |z|) + Real.sqrt Y) := hbound
      _ ≤ K * (U / (1 + |z|) + Real.sqrt Y) :=
        mul_le_mul_of_nonneg_right h2_le_K hR_nonneg
  · push Not at h_triv
    have h1_le : (1 : ℝ) ≤ |z| := h_triv
    by_cases h_first : |z| ≤ U
    · rcases le_total 0 z with hz_nonneg | hz_nonpos
      · have hz_abs : |z| = z := abs_of_nonneg hz_nonneg
        have hz1 : (1 : ℝ) ≤ z := by rw [← hz_abs]; exact h1_le
        have hzU : z ≤ U := by rw [← hz_abs]; exact h_first
        have hbound1 := first_pos_apply K1 hK1 Y U z hU hz1 hzU
        have hbound2 := first_final_le K1 Y U z hK1pos hU h1_le
        have hbound : ‖Blueprint.Analytic.dp _ _ _‖ ≤
            K1 * 8 * Real.pi * (U / (1 + |z|) + Real.sqrt Y) :=
          le_trans hbound1 hbound2
        calc ‖Blueprint.Analytic.dp _ _ _‖ ≤ _ := hbound
          _ ≤ K * _ := mul_le_mul_of_nonneg_right hK1_le_K hR_nonneg
      · have hz_abs : |z| = -z := abs_of_nonpos hz_nonpos
        have hz1 : z ≤ (-1 : ℝ) := by
          have h : (1 : ℝ) ≤ -z := by rw [← hz_abs]; exact h1_le
          linarith
        have hzU : -U ≤ z := by
          have h : -z ≤ U := by rw [← hz_abs]; exact h_first
          linarith
        have hbound1 := first_neg_apply K1 hK1 Y U z hU hz1 hzU
        have hbound2 := first_final_le K1 Y U z hK1pos hU h1_le
        have hbound : ‖Blueprint.Analytic.dp _ _ _‖ ≤
            K1 * 8 * Real.pi * (U / (1 + |z|) + Real.sqrt Y) :=
          le_trans hbound1 hbound2
        calc ‖Blueprint.Analytic.dp _ _ _‖ ≤ _ := hbound
          _ ≤ K * _ := mul_le_mul_of_nonneg_right hK1_le_K hR_nonneg
    · push Not at h_first
      have hzU : U < |z| := h_first
      have hbound1 := second_apply K2 hK2 Y U z hU hzU
      have hbound2 := second_final_le K2 Y U z hK2pos hU hUY hzY hzU
      have hbound : ‖Blueprint.Analytic.dp _ _ _‖ ≤
          K2 * (2 + Real.sqrt (8 * Real.pi)) * (U / (1 + |z|) + Real.sqrt Y) :=
        le_trans hbound1 hbound2
      calc ‖Blueprint.Analytic.dp _ _ _‖ ≤ _ := hbound
        _ ≤ K * _ := mul_le_mul_of_nonneg_right hK2_le_K hR_nonneg

end Erdos821.P5Gram

end
end

-- Source module Erdos821.P5Gram.Bridge
section
theorem Erdos821.P5Core.sparseGramKernelTask_proof : Erdos821.P5Core.SparseGramKernelTask :=
  Erdos821.P5Gram.SparseGramKernelTask_proof

end

-- Source module Erdos821.P5.SparseTheorem
section
noncomputable section
open scoped BigOperators

namespace Erdos821.Blueprint.Analytic

/-- §4 sparse residual estimate, using the proved full-interval Gram bound. -/
theorem sparse_residual_proof : ∃ K Y₀ : ℝ, 0 < K ∧ 1 < Y₀ ∧
    ∀ (Y U A : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (E : Finset ℤ),
      Y₀ ≤ Y → Y ^ (0.6 : ℝ) ≤ U → U ≤ Y → 0 ≤ A →
      (∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) →
      sqNorm s c ≤ A / U → (E.card : ℝ) ≤ Y ^ (0.05 : ℝ) →
      (∀ j ∈ E, |(j : ℝ)| ≤ Y) →
      ∑ j ∈ E, ⨆ t : Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖dp s c t‖ ^ 2 ≤
        K * A * Real.log (2 * Y) :=
  P5Core.sparse_residual_of_gram P5Core.sparseGramKernelTask_proof

example : Erdos821.Blueprint.Analytic.sparse_residual_statement := @sparse_residual_proof

end Erdos821.Blueprint.Analytic

end
end

-- Source module Erdos821.P5MarkedEnergy.BoxThree
section
/-! The three-range estimate for one box of four dyadic polynomials, with the
mean square for the complementary product and the sparse residual mean square
on the exceptional unit intervals made explicit. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P5Marked
open Blueprint.Analytic

theorem integral_unit_le_iSup (G : ℝ → ℂ) (hG : Continuous G) (a : ℝ) :
    ∫ s in a..(a + 1), ‖G s‖ ^ 2 ≤ ⨆ t : Set.Icc a (a + 1), ‖G t‖ ^ 2 := by
  have hc : Continuous fun s => ‖G s‖ ^ 2 := by fun_prop
  have hbdd : BddAbove (Set.range fun t : Set.Icc a (a + 1) => ‖G t‖ ^ 2) := by
    have := (isCompact_Icc (a := a) (b := a + 1)).bddAbove_image hc.continuousOn
    obtain ⟨M, hM⟩ := this
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hM ⟨t.1, t.2, rfl⟩
  have hle : ∀ s ∈ Set.Icc a (a + 1), ‖G s‖ ^ 2 ≤ ⨆ t : Set.Icc a (a + 1), ‖G t‖ ^ 2 :=
    fun s hs => le_ciSup hbdd ⟨s, hs⟩
  calc ∫ s in a..(a + 1), ‖G s‖ ^ 2 ≤ ∫ _s in a..(a + 1), ⨆ t : Set.Icc a (a + 1), ‖G t‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
          intervalIntegrable_const hle
    _ = _ := by simp

theorem dp_split_three (g : ℕ → ℂ) (U : ℕ) (hU : 1 ≤ U) (hg : ∀ n, n < U → g n = 0) (t : ℝ) :
    dp (Finset.Icc 1 (4 * U)) g t = dp (Finset.Ico U (2 * U)) g t + dp (Finset.Icc (2 * U) (4 * U)) g t := by
  unfold dp
  have h1 : Finset.Icc 1 (4 * U) = Finset.Ico 1 U ∪ (Finset.Ico U (2 * U) ∪ Finset.Icc (2 * U) (4 * U)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  rw [h1, Finset.sum_union, Finset.sum_union]
  · have : ∑ n ∈ Finset.Ico 1 U, g n * mellin n t = 0 :=
      Finset.sum_eq_zero fun n hn => by rw [hg n (Finset.mem_Ico.mp hn).2, zero_mul]
    rw [this, zero_add]
  · rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  · rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_union] at h1 h2; omega

/-- The three-range estimate for one box. -/
theorem box_three_range :
    ∃ K c Y₀ : ℝ, 0 < K ∧ 0 ≤ c ∧ 1 < Y₀ ∧
      ∀ (f1 f2 f3 f4 : ℕ → ℂ) (i1 i2 i3 i4 : ℕ) (B1 B4 Y T0 T1 θ ε1 ε3 : ℝ) (occ : Finset ℤ),
        0 ≤ B1 → 0 ≤ B4 → (∀ m ∈ dyad i1, ‖f1 m‖ ≤ B1) → (∀ m ∈ dyad i3, ‖f3 m‖ ≤ 1) →
        (∀ m ∈ dyad i4, ‖f4 m‖ ≤ B4) →
        0 ≤ T0 → 0 ≤ T1 → 0 ≤ θ → 0 ≤ ε3 → Y₀ ≤ Y →
        Y ^ (0.6 : ℝ) ≤ (2 : ℝ) ^ (i1 + i4) → 2 * (2 : ℝ) ^ (i1 + i4) ≤ Y →
        (occ.card : ℝ) ≤ Y ^ (0.05 : ℝ) → (∀ j ∈ occ, |(j : ℝ)| ≤ Y) →
        (∀ s, |s| ≤ T1 → (∀ j ∈ occ, s ∉ Set.Icc (j : ℝ) (j + 1)) → ‖hpoly f2 i2 s‖ ≤ θ) →
        (∀ s, ‖hpoly f2 i2 s‖ ≤ 1) →
        (∀ s, T0 ≤ |s| → |s| ≤ T1 → ‖hpoly f3 i3 s‖ ≤ ε3) →
        (∀ s, |s| ≤ T0 → ‖hpoly f1 i1 s‖ ≤ ε1) →
        ∫ s in (-T1)..T1, ‖hpoly f1 i1 s * hpoly f2 i2 s * hpoly f3 i3 s * hpoly f4 i4 s‖ ^ 2 ≤
          θ ^ 2 * (K * (2 * T1 + 2 ^ (i1 + i3 + i4 + 3) *
              Real.log (2 * 2 ^ (i1 + i3 + i4 + 3))) * (B1 * B4) ^ 2 *
              Real.log (2 * 2 ^ (i1 + i3 + i4 + 3)) ^ c / 2 ^ (i1 + i3 + i4)) +
          ε3 ^ 2 * (K * (B1 * B4) ^ 2 * Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ c *
              Real.log (2 * Y)) +
          2 * T0 * (ε1 ^ 2 * B4 ^ 2) := by
  obtain ⟨KMS, hKMS, hMS⟩ := Erdos821.Classical.blueprint_meanSquares
  obtain ⟨c3, K3, hc3, hK3, hcoll3⟩ := sqNorm_coll_le 3
  obtain ⟨c2, K2, hc2, hK2, hcoll2⟩ := sqNorm_coll_le 2
  obtain ⟨Ksp, Y₀, hKsp, hY₀, hsp⟩ := Erdos821.Blueprint.Analytic.sparse_residual_proof
  refine ⟨KMS * K3 + 6 * Ksp * K2, max c3 c2, Y₀, by positivity, le_max_of_le_left hc3, hY₀, ?_⟩
  intro f1 f2 f3 f4 i1 i2 i3 i4 B1 B4 Y T0 T1 θ ε1 ε3 occ hB1 hB4 hf1 hf3 hf4 hT0 hT1 hθ hε3
    hY hU1 hU2 hocc hoccY hoff hF2 hlong hdisc
  have hYpos : 0 < Y := by linarith
  have hlogY : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  -- logarithm comparisons for the unified exponent
  have hlogge1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ Real.log (2 * 2 ^ n) := by
    intro n hn
    rw [← pow_succ']
    rw [Real.log_pow]
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
    nlinarith
  have hpowc : ∀ (n : ℕ) (c' : ℝ), 1 ≤ n → c' ≤ max c3 c2 →
      Real.log (2 * 2 ^ n) ^ c' ≤ Real.log (2 * 2 ^ n) ^ max c3 c2 :=
    fun n c' hn hc' => Real.rpow_le_rpow_of_exponent_le (hlogge1 n hn) hc'
  -- the three-factor mean square
  set S3 := i1 + i3 + i4 with hS3
  set N3 : ℕ := 2 ^ (S3 + 3) with hN3
  let F3v : Fin 3 → ℕ → ℂ := ![f1, f3, f4]
  let I3 : Fin 3 → ℕ := ![i1, i3, i4]
  have hsum3 : ∑ j, I3 j = S3 := by simp [I3, Fin.sum_univ_three, hS3]
  have hprod3 : ∀ s, hpoly f1 i1 s * hpoly f3 i3 s * hpoly f4 i4 s =
      dp (Finset.Icc 1 N3) (coll F3v I3) s := by
    intro s
    have := prod_hpoly_eq F3v I3 s
    rw [Fin.prod_univ_three, hsum3] at this
    simpa [F3v, I3] using this
  have hsq3 : sqNorm (Finset.Icc 1 N3) (coll F3v I3) ≤
      K3 * (B1 * 1 * B4) ^ 2 * Real.log (2 * 2 ^ (S3 + 3)) ^ c3 / 2 ^ S3 := by
    have := hcoll3 F3v I3 ![B1, 1, B4]
      (fun j => by fin_cases j <;> simp [hB1, hB4])
      (fun j => by fin_cases j <;> simpa [F3v, I3] using ‹_›)
    rw [Fin.prod_univ_three, hsum3] at this
    simpa using this
  have hQ3 : ∫ s in (-T1)..T1, ‖hpoly f1 i1 s * hpoly f3 i3 s * hpoly f4 i4 s‖ ^ 2 ≤
      KMS * K3 * (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) * (B1 * B4) ^ 2 *
        Real.log (2 * 2 ^ (S3 + 3)) ^ max c3 c2 / 2 ^ S3 := by
    simp_rw [hprod3]
    have hms := (hMS N3 (coll F3v I3) (-T1) T1 (by linarith)).1
    have hN3R : ((N3 : ℕ) : ℝ) = 2 ^ (S3 + 3) := by rw [hN3]; push_cast; ring
    rw [hN3R] at hms
    have hA0 : 0 ≤ 2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3)) := by
      have := hlogge1 (S3 + 3) (by omega); positivity
    refine hms.trans ?_
    have hpw := hpowc (S3 + 3) c3 (by omega) (le_max_left _ _)
    calc KMS * (T1 - -T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
          sqNorm (Finset.Icc 1 N3) (coll F3v I3)
        ≤ KMS * (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
          (K3 * (B1 * 1 * B4) ^ 2 * Real.log (2 * 2 ^ (S3 + 3)) ^ c3 / 2 ^ S3) := by
          rw [show T1 - -T1 = 2 * T1 by ring]
          exact mul_le_mul_of_nonneg_left hsq3 (by positivity)
      _ ≤ KMS * (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
          (K3 * (B1 * B4) ^ 2 * Real.log (2 * 2 ^ (S3 + 3)) ^ max c3 c2 / 2 ^ S3) := by
          rw [mul_one]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpw (by positivity)
      _ = _ := by ring
  -- the two-factor sparse mean square
  set S2 := i1 + i4 with hS2
  set U : ℕ := 2 ^ S2 with hU
  let F2v : Fin 2 → ℕ → ℂ := ![f1, f4]
  let I2 : Fin 2 → ℕ := ![i1, i4]
  have hsum2 : ∑ j, I2 j = S2 := by simp [I2, Fin.sum_univ_two, hS2]
  have hN2 : 2 ^ (S2 + 2) = 4 * U := by rw [hU, pow_add]; ring
  have hprod2 : ∀ s, hpoly f1 i1 s * hpoly f4 i4 s =
      dp (Finset.Icc 1 (4 * U)) (coll F2v I2) s := by
    intro s
    have := prod_hpoly_eq F2v I2 s
    rw [Fin.prod_univ_two, hsum2, hN2] at this
    simpa [F2v, I2] using this
  set A : ℝ := K2 * (B1 * B4) ^ 2 * Real.log (2 * 2 ^ (S2 + 2)) ^ c2 with hA
  have hA0 : 0 ≤ A := by
    have := hlogge1 (S2 + 2) (by omega); positivity
  have hsq2 : sqNorm (Finset.Icc 1 (4 * U)) (coll F2v I2) ≤ A / U := by
    have := hcoll2 F2v I2 ![B1, B4]
      (fun j => by fin_cases j <;> simp [hB1, hB4])
      (fun j => by fin_cases j <;> simpa [F2v, I2] using ‹_›)
    rw [Fin.prod_univ_two, hsum2, hN2] at this
    simpa [hA, hU] using this
  have hUone : 1 ≤ U := Nat.one_le_two_pow
  have hUR : ((U : ℕ) : ℝ) = (2 : ℝ) ^ (i1 + i4) := by rw [hU, hS2]; push_cast; ring
  have hvan : ∀ n, n < U → coll F2v I2 n = 0 := fun n hn =>
    coll_eq_zero_of_lt F2v I2 n (by rw [hsum2]; exact hn)
  have hsub1 : sqNorm (Finset.Ico U (2 * U)) (coll F2v I2) ≤ A / U := by
    refine le_trans ?_ hsq2
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega
    · intros; positivity
  have hsub2 : sqNorm (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) ≤ (2 * A) / ((2 * U : ℕ) : ℝ) := by
    refine le_trans ?_ (hsq2.trans_eq ?_)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intros; positivity
    · push_cast; field_simp
  have hsp1 := hsp Y U A (Finset.Ico U (2 * U)) (coll F2v I2) occ hY (by rw [hUR]; exact hU1)
    (by rw [hUR]; linarith [show (0 : ℝ) ≤ 2 ^ (i1 + i4) by positivity]) hA0
    (fun n hn => by
      simp only [Finset.mem_Ico] at hn
      constructor <;> norm_cast <;> omega) hsub1 hocc hoccY
  have hsp2 := hsp Y (2 * U : ℕ) (2 * A) (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) occ hY
    (by push_cast; rw [hUR]; linarith [show (0 : ℝ) ≤ 2 ^ (i1 + i4) by positivity])
    (by push_cast; rw [hUR]; exact hU2) (by positivity)
    (fun n hn => by
      simp only [Finset.mem_Icc] at hn
      constructor <;> norm_cast <;> omega) hsub2 hocc hoccY
  have hQ14 : ∑ j ∈ occ, ∫ s in (j : ℝ)..(j + 1), ‖hpoly f1 i1 s * hpoly f4 i4 s‖ ^ 2 ≤
      6 * Ksp * A * Real.log (2 * Y) := by
    have hpiece : ∀ j : ℤ, ∫ s in (j : ℝ)..(j + 1), ‖hpoly f1 i1 s * hpoly f4 i4 s‖ ^ 2 ≤
        2 * (⨆ t : Set.Icc (j : ℝ) (j + 1), ‖dp (Finset.Ico U (2 * U)) (coll F2v I2) t‖ ^ 2) +
        2 * (⨆ t : Set.Icc (j : ℝ) (j + 1),
          ‖dp (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) t‖ ^ 2) := by
      intro j
      have hc1 := P5Core.continuous_dp (Finset.Ico U (2 * U)) (coll F2v I2)
      have hc2 := P5Core.continuous_dp (Finset.Icc (2 * U) (4 * U)) (coll F2v I2)
      have e1 := integral_unit_le_iSup _ hc1 (j : ℝ)
      have e2 := integral_unit_le_iSup _ hc2 (j : ℝ)
      have hpt : ∀ s ∈ Set.Icc (j : ℝ) (j + 1), ‖hpoly f1 i1 s * hpoly f4 i4 s‖ ^ 2 ≤
          2 * ‖dp (Finset.Ico U (2 * U)) (coll F2v I2) s‖ ^ 2 +
          2 * ‖dp (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) s‖ ^ 2 := by
        intro s _
        rw [hprod2 s, dp_split_three _ U hUone hvan s]
        set a1 := dp (Finset.Ico U (2 * U)) (coll F2v I2) s
        set a2 := dp (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) s
        have hadd := norm_add_le a1 a2
        calc ‖a1 + a2‖ ^ 2 ≤ (‖a1‖ + ‖a2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hadd 2
          _ ≤ 2 * ‖a1‖ ^ 2 + 2 * ‖a2‖ ^ 2 := by nlinarith [sq_nonneg (‖a1‖ - ‖a2‖)]
      have ii1 : IntervalIntegrable (fun s => 2 * ‖dp (Finset.Ico U (2 * U)) (coll F2v I2) s‖ ^ 2)
          volume (j : ℝ) (j + 1) := ((hc1.norm.pow 2).const_mul 2).intervalIntegrable _ _
      have ii2 : IntervalIntegrable
          (fun s => 2 * ‖dp (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) s‖ ^ 2)
          volume (j : ℝ) (j + 1) := ((hc2.norm.pow 2).const_mul 2).intervalIntegrable _ _
      calc ∫ s in (j : ℝ)..(j + 1), ‖hpoly f1 i1 s * hpoly f4 i4 s‖ ^ 2
          ≤ ∫ s in (j : ℝ)..(j + 1), (2 * ‖dp (Finset.Ico U (2 * U)) (coll F2v I2) s‖ ^ 2 +
            2 * ‖dp (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) s‖ ^ 2) :=
            intervalIntegral.integral_mono_on (by linarith)
              (((continuous_hpoly f1 i1).mul (continuous_hpoly f4 i4)).norm.pow 2
                |>.intervalIntegrable _ _)
              (ii1.add ii2) hpt
        _ = 2 * (∫ s in (j : ℝ)..(j + 1), ‖dp (Finset.Ico U (2 * U)) (coll F2v I2) s‖ ^ 2) +
            2 * ∫ s in (j : ℝ)..(j + 1), ‖dp (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) s‖ ^ 2 := by
            rw [intervalIntegral.integral_add ii1 ii2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ _ := by linarith
    calc ∑ j ∈ occ, ∫ s in (j : ℝ)..(j + 1), ‖hpoly f1 i1 s * hpoly f4 i4 s‖ ^ 2
        ≤ ∑ j ∈ occ, (2 * (⨆ t : Set.Icc (j : ℝ) (j + 1),
              ‖dp (Finset.Ico U (2 * U)) (coll F2v I2) t‖ ^ 2) +
            2 * (⨆ t : Set.Icc (j : ℝ) (j + 1),
              ‖dp (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) t‖ ^ 2)) :=
          Finset.sum_le_sum fun j _ => hpiece j
      _ = 2 * (∑ j ∈ occ, ⨆ t : Set.Icc (j : ℝ) (j + 1),
              ‖dp (Finset.Ico U (2 * U)) (coll F2v I2) t‖ ^ 2) +
          2 * (∑ j ∈ occ, ⨆ t : Set.Icc (j : ℝ) (j + 1),
              ‖dp (Finset.Icc (2 * U) (4 * U)) (coll F2v I2) t‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (Ksp * A * Real.log (2 * Y)) + 2 * (Ksp * (2 * A) * Real.log (2 * Y)) := by
          linarith
      _ = 6 * Ksp * A * Real.log (2 * Y) := by ring
  -- apply the abstract estimate
  have hF3b : ∀ s, ‖hpoly f3 i3 s‖ ≤ 1 := norm_hpoly_le f3 i3 1 hf3
  have hF4b : ∀ s, ‖hpoly f4 i4 s‖ ≤ B4 := norm_hpoly_le f4 i4 B4 hf4
  have hmain := three_range_integral (hpoly f1 i1) (hpoly f2 i2) (hpoly f3 i3) (hpoly f4 i4)
    (continuous_hpoly _ _) (continuous_hpoly _ _) (continuous_hpoly _ _) (continuous_hpoly _ _)
    T0 T1 θ ε1 ε3 B4 _ _ occ hT0 hT1 hθ hε3 hoff hF2 hF3b hF4b hlong hdisc hQ3 hQ14
  refine hmain.trans ?_
  have hpw2 := hpowc (S2 + 2) c2 (by omega) (le_max_right _ _)
  have hQ14' : 6 * Ksp * A * Real.log (2 * Y) ≤ 6 * Ksp * K2 * (B1 * B4) ^ 2 *
      Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ max c3 c2 * Real.log (2 * Y) := by
    rw [hA]
    have : 0 ≤ 6 * Ksp * K2 * (B1 * B4) ^ 2 := by positivity
    calc 6 * Ksp * (K2 * (B1 * B4) ^ 2 * Real.log (2 * 2 ^ (S2 + 2)) ^ c2) * Real.log (2 * Y)
        = (6 * Ksp * K2 * (B1 * B4) ^ 2) * Real.log (2 * 2 ^ (S2 + 2)) ^ c2 * Real.log (2 * Y) := by
          ring
      _ ≤ (6 * Ksp * K2 * (B1 * B4) ^ 2) * Real.log (2 * 2 ^ (S2 + 2)) ^ max c3 c2 *
          Real.log (2 * Y) := by gcongr
  have hlog3 := hlogge1 (S3 + 3) (by omega)
  have hlog2 := hlogge1 (i1 + i4 + 2) (by omega)
  have hX3 : 0 ≤ (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) * (B1 * B4) ^ 2 *
      Real.log (2 * 2 ^ (S3 + 3)) ^ max c3 c2 / 2 ^ S3 := by positivity
  have hX2 : 0 ≤ (B1 * B4) ^ 2 * Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ max c3 c2 *
      Real.log (2 * Y) := by positivity
  have hθ2 : 0 ≤ θ ^ 2 := by positivity
  have hε32 : 0 ≤ ε3 ^ 2 := by positivity
  have k1 : KMS * K3 ≤ KMS * K3 + 6 * Ksp * K2 := by
    have : 0 ≤ 6 * Ksp * K2 := by positivity
    linarith
  have k2 : 6 * Ksp * K2 ≤ KMS * K3 + 6 * Ksp * K2 := by
    have : 0 ≤ KMS * K3 := by positivity
    linarith
  have t1 : θ ^ 2 * (KMS * K3 * (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
      (B1 * B4) ^ 2 * Real.log (2 * 2 ^ (S3 + 3)) ^ max c3 c2 / 2 ^ S3) ≤
      θ ^ 2 * ((KMS * K3 + 6 * Ksp * K2) * (2 * T1 + 2 ^ (S3 + 3) *
        Real.log (2 * 2 ^ (S3 + 3))) * (B1 * B4) ^ 2 *
        Real.log (2 * 2 ^ (S3 + 3)) ^ max c3 c2 / 2 ^ S3) := by
    apply mul_le_mul_of_nonneg_left _ hθ2
    have e1 : KMS * K3 * (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
      (B1 * B4) ^ 2 * Real.log (2 * 2 ^ (S3 + 3)) ^ max c3 c2 / 2 ^ S3 = KMS * K3 *
      ((2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) * (B1 * B4) ^ 2 *
        Real.log (2 * 2 ^ (S3 + 3)) ^ max c3 c2 / 2 ^ S3) := by ring
    have e2 : (KMS * K3 + 6 * Ksp * K2) * (2 * T1 + 2 ^ (S3 + 3) *
        Real.log (2 * 2 ^ (S3 + 3))) * (B1 * B4) ^ 2 *
        Real.log (2 * 2 ^ (S3 + 3)) ^ max c3 c2 / 2 ^ S3 = (KMS * K3 + 6 * Ksp * K2) *
      ((2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) * (B1 * B4) ^ 2 *
        Real.log (2 * 2 ^ (S3 + 3)) ^ max c3 c2 / 2 ^ S3) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right k1 hX3
  have t2 : ε3 ^ 2 * (6 * Ksp * A * Real.log (2 * Y)) ≤
      ε3 ^ 2 * ((KMS * K3 + 6 * Ksp * K2) * (B1 * B4) ^ 2 *
        Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ max c3 c2 * Real.log (2 * Y)) := by
    apply mul_le_mul_of_nonneg_left _ hε32
    refine hQ14'.trans ?_
    have e1 : 6 * Ksp * K2 * (B1 * B4) ^ 2 * Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ max c3 c2 *
      Real.log (2 * Y) = 6 * Ksp * K2 * ((B1 * B4) ^ 2 *
        Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ max c3 c2 * Real.log (2 * Y)) := by ring
    have e2 : (KMS * K3 + 6 * Ksp * K2) * (B1 * B4) ^ 2 *
        Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ max c3 c2 * Real.log (2 * Y) =
        (KMS * K3 + 6 * Ksp * K2) * ((B1 * B4) ^ 2 *
        Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ max c3 c2 * Real.log (2 * Y)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right k2 hX2
  linarith

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5.Exceptional
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- The occupied cells are finite before any analytic estimate is used. -/
theorem occupied_finite (s : Finset ℕ) (b : ℕ → ℂ) (threshold Tmax : ℝ) :
    (occupied s b threshold Tmax).Finite := by
  apply (Set.finite_Icc (⌈-Tmax - 1⌉ : ℤ) ⌊Tmax⌋).subset
  intro j hj
  obtain ⟨t, hjt, htj, ht, _⟩ := hj
  have ht' := abs_le.mp ht
  constructor
  · apply Int.ceil_le.mpr
    linarith
  · apply Int.le_floor.mpr
    linarith

/-- Each occupied cell has a witness, with its closed interval and time bound. -/
theorem occupied_witnesses (s : Finset ℕ) (b : ℕ → ℂ) (threshold Tmax : ℝ) :
    ∃ t : ℤ → ℝ, ∀ j ∈ occupied s b threshold Tmax,
      (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1 ∧ |t j| ≤ Tmax ∧
      threshold < ‖primePolynomial s b (t j)‖ := by
  classical
  choose t ht using fun j : occupied s b threshold Tmax => j.property
  refine ⟨fun j => if h : j ∈ occupied s b threshold Tmax then t ⟨j, h⟩ else 0, ?_⟩
  intro j hj
  simpa only [dite_eq_left hj] using ht ⟨j, hj⟩

/-- Selecting from cells with a common residue modulo three gives separated times. -/
theorem cell_times_separated (t : ℤ → ℝ) (j k : ℤ)
    (hj : (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1)
    (hk : (k : ℝ) ≤ t k ∧ t k ≤ (k : ℝ) + 1)
    (hne : j ≠ k) (hmod : j % 3 = k % 3) :
    1 ≤ |t j - t k| := by
  have hgap : j + 3 ≤ k ∨ k + 3 ≤ j := by omega
  rcases hgap with hgap | hgap
  · have hgap' : (j : ℝ) + 3 ≤ k := by exact_mod_cast hgap
    have h : t j - t k ≤ -1 := by linarith
    exact (le_abs_self (-(t j - t k))).trans' (by linarith) |>.trans_eq (abs_neg _)
  · have hgap' : (k : ℝ) + 3 ≤ j := by exact_mod_cast hgap
    exact (le_abs_self (t j - t k)).trans' (by linarith)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5MarkedEnergy.BoxInputs
section
/-! The arithmetic inputs of one box: the small-prime polynomial and its
exceptional unit intervals, the long rough-integer polynomial, and the
discrepancy-bearing `m` polynomial, all expressed as dyadic polynomials. -/

noncomputable section
open scoped BigOperators
open Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-! ### A product character -/

theorem exists_prod_char (M r : ℕ) (χ0 : DirichletCharacter ℂ M) (χ : DirichletCharacter ℂ r) :
    ∃ ψ : DirichletCharacter ℂ (M * r), ∀ m : ℕ, Nat.Coprime m (M * r) →
      ψ (m : ZMod (M * r)) = χ0 (m : ZMod M) * χ (m : ZMod r) := by
  refine ⟨χ0.changeLevel (dvd_mul_right M r) * χ.changeLevel (dvd_mul_left r M), ?_⟩
  intro m hm
  rw [MulChar.mul_apply]
  have hc : IsCoprime (m : ℤ) ((M * r : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hm
  have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ0 (dvd_mul_right M r) hc
  have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_left r M) hc
  simp only [Int.cast_natCast] at h1 h2
  rw [h1, h2]

/-! ### Dyadic polynomials of the four coefficient functions -/

theorem hpoly_mul_char_eq (f : ℕ → ℂ) (i : ℕ) (t : ℝ) :
    hpoly f i t = ∑ m ∈ dyad i, f m * mellin m t / m := by
  unfold hpoly dp
  apply Finset.sum_congr rfl; intro m _; ring

/-- The small-prime polynomial is a prime polynomial. -/
theorem hpoly_S0_eq (G : PrimeGroups) (gs : Fin G.size) (r : ℕ) (χ : DirichletCharacter ℂ r)
    (i : ℕ) (t : ℝ) :
    hpoly (fun s => S0 G gs s * χ (s : ZMod r)) i t =
      ((mass G gs)⁻¹ : ℝ) * primePolynomial ((G.primes gs).filter (fun p : ℕ => p ∈ dyad i))
        (fun p => χ (p : ZMod r)) t := by
  unfold hpoly primePolynomial dp
  have hf : (G.primes gs).filter (fun p : ℕ => p ∈ dyad i) = (dyad i).filter (fun p : ℕ => p ∈ G.primes gs) := by
    ext m; simp only [Finset.mem_filter]; tauto
  rw [hf, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold S0
  by_cases h : m ∈ G.primes gs
  · simp only [h, if_true]; push_cast; ring
  · simp only [h, if_false]; ring

theorem norm_hpoly_S0_le (G : PrimeGroups) (gs : Fin G.size) (r : ℕ) (χ : DirichletCharacter ℂ r)
    (i : ℕ) (hmass : 0 < mass G gs) (t : ℝ) :
    ‖hpoly (fun s => S0 G gs s * χ (s : ZMod r)) i t‖ ≤ 1 := by
  rw [hpoly_S0_eq]
  unfold primePolynomial dp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmass)]
  have hsum : ‖∑ p ∈ (G.primes gs).filter (fun p : ℕ => p ∈ dyad i), χ (p : ZMod r) / (p : ℂ) *
      Blueprint.Analytic.mellin p t‖ ≤ mass G gs := by
    refine (norm_sum_le _ _).trans ?_
    unfold mass
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun p : ℕ => p ∈ dyad i) (G.primes gs))
      (fun p _ _ => by positivity))
    apply Finset.sum_le_sum
    intro p _
    rw [norm_mul, P5Core.norm_mellin, mul_one, norm_div, Complex.norm_natCast]
    rw [one_div]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (Nat.cast_nonneg _)
      |>.trans_eq (by rw [one_div])
  calc (mass G gs)⁻¹ * ‖∑ p ∈ (G.primes gs).filter (fun p : ℕ => p ∈ dyad i), χ (p : ZMod r) / (p : ℂ) *
      Blueprint.Analytic.mellin p t‖ ≤ (mass G gs)⁻¹ * mass G gs :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hmass.le)
    _ = 1 := inv_mul_cancel₀ hmass.ne'

/-- Off the occupied unit intervals, the small-prime polynomial is small. -/
theorem hpoly_S0_off_occ (G : PrimeGroups) (gs : Fin G.size) (r : ℕ) (χ : DirichletCharacter ℂ r)
    (i : ℕ) (hmass : 0 < mass G gs) (thr T1 : ℝ) (occ : Finset ℤ)
    (hocc : ∀ j, j ∈ occupied ((G.primes gs).filter (fun p : ℕ => p ∈ dyad i)) (fun p => χ (p : ZMod r))
      thr T1 → j ∈ occ)
    (t : ℝ) (ht : |t| ≤ T1) (hoff : ∀ j ∈ occ, t ∉ Set.Icc (j : ℝ) (j + 1)) :
    ‖hpoly (fun s => S0 G gs s * χ (s : ZMod r)) i t‖ ≤ (mass G gs)⁻¹ * thr := by
  rw [hpoly_S0_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hmass)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hmass.le)
  by_contra hgt
  rw [not_le] at hgt
  have hj : ⌊t⌋ ∈ occupied ((G.primes gs).filter (fun p : ℕ => p ∈ dyad i)) (fun p => χ (p : ZMod r)) thr T1 :=
    ⟨t, Int.floor_le t, (Int.lt_floor_add_one t).le, ht, hgt⟩
  exact hoff _ (hocc _ hj) ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩

theorem occupied_abs_le (s : Finset ℕ) (b : ℕ → ℂ) (thr T1 : ℝ) (j : ℤ)
    (hj : j ∈ occupied s b thr T1) : |(j : ℝ)| ≤ T1 + 1 := by
  obtain ⟨t, hjt, htj, ht, _⟩ := hj
  have := abs_le.mp ht
  rw [abs_le]; constructor <;> linarith

/-- The long rough-integer polynomial of a dyad. -/
theorem hpoly_P0_eq (E : Endpoint) (x : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) (i : ℕ)
    (hlo : 0 ≤ E.lo) (hlohi : E.lo ≤ E.hi) (t : ℝ) :
    hpoly (fun p => P0 E x p * χ (p : ZMod r)) i t =
      ∑ n ∈ (Finset.Icc ⌈max ((2 : ℝ) ^ i) E.lo⌉₊ ⌊min ((2 : ℝ) ^ (i + 1) - 1) E.hi⌋₊).filter
        (rough (W x)), χ (n : ZMod r) * Blueprint.Analytic.mellin n (t + E.sigma₁) / n := by
  unfold hpoly dp P0
  have hset : (dyad i).filter (fun n : ℕ => E.lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ E.hi ∧ rough (W x) n) =
      (Finset.Icc ⌈max ((2 : ℝ) ^ i) E.lo⌉₊ ⌊min ((2 : ℝ) ^ (i + 1) - 1) E.hi⌋₊ : Finset ℕ).filter
        (rough (W x)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_dyad]
    have hmin : 0 ≤ min ((2 : ℝ) ^ (i + 1) - 1) E.hi := by
      apply le_min _ (hlo.trans hlohi)
      have : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
      linarith
    rw [Nat.ceil_le, Nat.le_floor_iff hmin, max_le_iff, le_min_iff]
    have e1 : (2 ^ i ≤ n) ↔ ((2 : ℝ) ^ i ≤ n) := by exact_mod_cast Iff.rfl
    have e2 : (n < 2 ^ (i + 1)) ↔ ((n : ℝ) ≤ 2 ^ (i + 1) - 1) := by
      constructor
      · intro h
        have : n + 1 ≤ 2 ^ (i + 1) := h
        have : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      · intro h
        have : ((n : ℕ) : ℝ) < ((2 ^ (i + 1) : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    rw [e1, e2]
    tauto
  rw [← hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : E.lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ E.hi ∧ rough (W x) n
  · simp only [h, and_self, if_true]
    rw [P5Core.mellin_add (n : ℝ) t E.sigma₁]; ring
  · simp only [h, if_false]; ring

/-- The `m` polynomial of a dyad, with the product character. -/
theorem hpoly_A0_eq (E : Endpoint) (r : ℕ) (χ : DirichletCharacter ℂ r) (i : ℕ)
    (ψ : DirichletCharacter ℂ (E.modulus * r))
    (hψ : ∀ m : ℕ, Nat.Coprime m (E.modulus * r) →
      ψ (m : ZMod (E.modulus * r)) = E.chi (m : ZMod E.modulus) * χ (m : ZMod r))
    (hcop : ∀ m, E.alpha m ≠ 0 → Nat.Coprime m (E.modulus * r)) (t : ℝ) :
    hpoly (fun m => A0 E m * χ (m : ZMod r)) i t =
      ∑ m ∈ Finset.Icc ⌈((2 : ℝ) ^ i)⌉₊ ⌊((2 : ℝ) ^ (i + 1) - 1)⌋₊,
        E.alpha m * ψ (m : ZMod (E.modulus * r)) * Blueprint.Analytic.mellin m (t + E.sigma₀) /
          (m : ℂ) := by
  unfold hpoly dp A0
  have hset : dyad i = Finset.Icc ⌈((2 : ℝ) ^ i)⌉₊ ⌊((2 : ℝ) ^ (i + 1) - 1)⌋₊ := by
    ext n
    simp only [mem_dyad, Finset.mem_Icc]
    have h1 : ⌈((2 : ℝ) ^ i)⌉₊ = 2 ^ i := by exact_mod_cast Nat.ceil_natCast (2 ^ i)
    have h2 : ⌊((2 : ℝ) ^ (i + 1) - 1)⌋₊ = 2 ^ (i + 1) - 1 := by
      have : ((2 : ℝ) ^ (i + 1) - 1) = ((2 ^ (i + 1) - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [h1, h2]
    have := Nat.one_le_two_pow (n := i + 1)
    omega
  rw [← hset]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hα : E.alpha m = 0
  · simp [hα]
  · rw [hψ m (hcop m hα), P5Core.mellin_add (m : ℝ) t E.sigma₀]
    ring

/-- Coprimality from roughness. -/
theorem coprime_of_rough {x : ℝ} {m q : ℕ} (hm : rough (W x) m) (hq : 1 ≤ q) (hqW : (q : ℝ) < W x) :
    Nat.Coprime m q := by
  apply Nat.coprime_of_dvd
  intro k hk hkm hkq
  have h1 := hm.2 k hk hkm
  have h2 : (k : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hkq
  linarith

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.BoxIdentity
section
/-! The Mellin box identity: a smoothly cut four-fold convolution, as a Dirichlet
polynomial, is `Y` times a finite sum over relevant dyadic boxes of
Mellin-separated products of four dyadic polynomials. Irrelevant boxes vanish
exactly before separation. -/

noncomputable section
open scoped BigOperators
open MeasureTheory Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic

abbrev Q4 := ℕ × ℕ × ℕ × ℕ

def prod4 (z : Q4) : ℕ := z.1 * z.2.1 * z.2.2.1 * z.2.2.2

def box4 (β : Q4) : Finset Q4 := dyad β.1 ×ˢ dyad β.2.1 ×ˢ dyad β.2.2.1 ×ˢ dyad β.2.2.2

def allBoxes (K : ℕ) : Finset Q4 :=
  Finset.range (K + 1) ×ˢ Finset.range (K + 1) ×ˢ Finset.range (K + 1) ×ˢ Finset.range (K + 1)

def icc4 (N : ℕ) : Finset Q4 :=
  Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N

def bsize (β : Q4) : ℕ := β.1 + β.2.1 + β.2.2.1 + β.2.2.2

/-- The box polynomial. -/
def boxPoly (f1 f2 f3 f4 : ℕ → ℂ) (β : Q4) (τ : ℝ) : ℂ :=
  hpoly f1 β.1 τ * hpoly f2 β.2.1 τ * hpoly f3 β.2.2.1 τ * hpoly f4 β.2.2.2 τ

/-- The relevant boxes for a piece supported in `[α, 2α]`. -/
def relBoxes (K : ℕ) (αY : ℝ) : Finset Q4 :=
  (allBoxes K).filter fun β => αY < 16 * (2 : ℝ) ^ bsize β ∧ (2 : ℝ) ^ bsize β ≤ 2 * αY

theorem quad_eq_sum_icc4 (f1 f2 f3 f4 : ℕ → ℂ) (N n : ℕ) :
    quad f1 f2 f3 f4 N n = ∑ z ∈ icc4 N,
      if prod4 z = n then f1 z.1 * f2 z.2.1 * f3 z.2.2.1 * f4 z.2.2.2 else 0 := by
  unfold quad icc4 prod4
  simp only [Finset.sum_product]

theorem dyad_disjoint {i j : ℕ} (hij : i ≠ j) : Disjoint (dyad i) (dyad j) := by
  rw [Finset.disjoint_left]
  intro m hi hj
  have h1 := Nat.log_eq_of_pow_le_of_lt_pow (mem_dyad.mp hi).1 (mem_dyad.mp hi).2
  have h2 := Nat.log_eq_of_pow_le_of_lt_pow (mem_dyad.mp hj).1 (mem_dyad.mp hj).2
  exact hij (h1.symm.trans h2)

theorem mem_dyad_log {m : ℕ} (hm : 1 ≤ m) : m ∈ dyad (Nat.log 2 m) :=
  mem_dyad.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) m⟩

theorem box4_disjoint {K : ℕ} : (allBoxes K : Set Q4).PairwiseDisjoint box4 := by
  intro β _ β' _ hne
  simp only [Function.onFun]
  unfold box4
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [Finset.mem_product] at hz hz'
  apply hne
  have e1 : β.1 = β'.1 := by
    by_contra h; exact Finset.disjoint_left.mp (dyad_disjoint h) hz.1 hz'.1
  have e2 : β.2.1 = β'.2.1 := by
    by_contra h; exact Finset.disjoint_left.mp (dyad_disjoint h) hz.2.1 hz'.2.1
  have e3 : β.2.2.1 = β'.2.2.1 := by
    by_contra h; exact Finset.disjoint_left.mp (dyad_disjoint h) hz.2.2.1 hz'.2.2.1
  have e4 : β.2.2.2 = β'.2.2.2 := by
    by_contra h; exact Finset.disjoint_left.mp (dyad_disjoint h) hz.2.2.2 hz'.2.2.2
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

/-- Decomposition of the tuple range into dyadic boxes. -/
theorem sum_icc4_eq_boxes (N : ℕ) (hN : 1 ≤ N) (Gf : Q4 → ℂ)
    (hG : ∀ z, 1 ≤ z.1 → 1 ≤ z.2.1 → 1 ≤ z.2.2.1 → 1 ≤ z.2.2.2 → N < prod4 z → Gf z = 0) :
    ∑ z ∈ icc4 N, Gf z = ∑ β ∈ allBoxes (Nat.log 2 N), ∑ z ∈ box4 β, Gf z := by
  set K := Nat.log 2 N
  rw [← Finset.sum_biUnion (box4_disjoint (K := K))]
  apply Finset.sum_subset
  · intro z hz
    simp only [icc4, Finset.mem_product, Finset.mem_Icc] at hz
    apply Finset.mem_biUnion.mpr
    refine ⟨(Nat.log 2 z.1, Nat.log 2 z.2.1, Nat.log 2 z.2.2.1, Nat.log 2 z.2.2.2), ?_, ?_⟩
    · simp only [allBoxes, Finset.mem_product, Finset.mem_range]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Nat.lt_succ_of_le <;> apply Nat.log_mono_right <;> omega
    · simp only [box4, Finset.mem_product]
      exact ⟨mem_dyad_log hz.1.1, mem_dyad_log hz.2.1.1, mem_dyad_log hz.2.2.1.1,
        mem_dyad_log hz.2.2.2.1⟩
  · intro z hz hnot
    obtain ⟨β, hβ, hzβ⟩ := Finset.mem_biUnion.mp hz
    simp only [box4, Finset.mem_product] at hzβ
    have h1 := dyad_pos hzβ.1
    have h2 := dyad_pos hzβ.2.1
    have h3 := dyad_pos hzβ.2.2.1
    have h4 := dyad_pos hzβ.2.2.2
    apply hG z h1 h2 h3 h4
    by_contra hle
    rw [not_lt] at hle
    apply hnot
    have c1 : z.1 ≤ prod4 z := by
      unfold prod4; rw [mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have c2 : z.2.1 ≤ prod4 z := by
      unfold prod4
      calc z.2.1 ≤ z.1 * z.2.1 := Nat.le_mul_of_pos_left _ h1
        _ ≤ z.1 * z.2.1 * z.2.2.1 := Nat.le_mul_of_pos_right _ h3
        _ ≤ _ := Nat.le_mul_of_pos_right _ h4
    have c3 : z.2.2.1 ≤ prod4 z := by
      unfold prod4
      calc z.2.2.1 ≤ z.1 * z.2.1 * z.2.2.1 := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := Nat.le_mul_of_pos_right _ h4
    have c4 : z.2.2.2 ≤ prod4 z := by
      unfold prod4; exact Nat.le_mul_of_pos_left _ (by positivity)
    simp only [icc4, Finset.mem_product, Finset.mem_Icc]
    omega

theorem box4_prod_bounds (β : Q4) (z : Q4) (hz : z ∈ box4 β) :
    2 ^ bsize β ≤ prod4 z ∧ prod4 z < 16 * 2 ^ bsize β := by
  simp only [box4, Finset.mem_product] at hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have a1 := mem_dyad.mp h1; have a2 := mem_dyad.mp h2
  have a3 := mem_dyad.mp h3; have a4 := mem_dyad.mp h4
  unfold bsize prod4
  constructor
  · rw [pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1.1 a2.1) a3.1) a4.1
  · have : 16 * 2 ^ (β.1 + β.2.1 + β.2.2.1 + β.2.2.2) =
        2 ^ (β.1 + 1) * 2 ^ (β.2.1 + 1) * 2 ^ (β.2.2.1 + 1) * 2 ^ (β.2.2.2 + 1) := by
      rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    rw [this]
    exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' a1.2 a2.2) a3.2) a4.2

theorem sum_mul_sum_product {α β : Type*} (A : Finset α) (B : Finset β) (f : α → ℂ) (g : β → ℂ) :
    (∑ x ∈ A, f x) * (∑ y ∈ B, g y) = ∑ w ∈ A ×ˢ B, f w.1 * g w.2 := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

theorem term4_eq (a b c d M1 M2 M3 M4 : ℂ) (m s p k : ℕ) (hm : 0 < m) (hs : 0 < s)
    (hp : 0 < p) (hk : 0 < k) :
    a / (m : ℂ) * M1 * (b / (s : ℂ) * M2 * (c / (p : ℂ) * M3 * (d / (k : ℂ) * M4))) =
      a * b * c * d / ((m * s * p * k : ℕ) : ℂ) * (M1 * M2 * M3 * M4) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp

theorem boxPoly_eq_sum (f1 f2 f3 f4 : ℕ → ℂ) (β : Q4) (τ : ℝ) :
    boxPoly f1 f2 f3 f4 β τ = ∑ z ∈ box4 β,
      f1 z.1 * f2 z.2.1 * f3 z.2.2.1 * f4 z.2.2.2 / (prod4 z : ℂ) * mellin (prod4 z : ℕ) τ := by
  have h1 : boxPoly f1 f2 f3 f4 β τ =
      hpoly f1 β.1 τ * (hpoly f2 β.2.1 τ * (hpoly f3 β.2.2.1 τ * hpoly f4 β.2.2.2 τ)) := by
    unfold boxPoly; ring
  rw [h1]
  unfold hpoly dp box4
  rw [sum_mul_sum_product, sum_mul_sum_product, sum_mul_sum_product]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [Finset.mem_product] at hz
  have hm0 := dyad_pos hz.1; have hs0 := dyad_pos hz.2.1
  have hp0 := dyad_pos hz.2.2.1; have hk0 := dyad_pos hz.2.2.2
  have hmel : mellin ((prod4 z : ℕ) : ℝ) τ =
      mellin (z.1 : ℝ) τ * mellin (z.2.1 : ℝ) τ * mellin (z.2.2.1 : ℝ) τ *
        mellin (z.2.2.2 : ℝ) τ := by
    unfold prod4
    push_cast
    rw [P5Core.mellin_mul _ _ _ (by positivity) (by positivity),
      P5Core.mellin_mul _ _ _ (by positivity) (by positivity),
      P5Core.mellin_mul _ _ _ (by positivity) (by positivity)]
  rw [hmel]
  exact term4_eq _ _ _ _ _ _ _ _ _ _ _ _ hm0 hs0 hp0 hk0

theorem continuous_mellin_freq (y : ℝ) : Continuous (fun ξ : Fin 1 → ℝ => Blueprint.Analytic.mellin y (2 * Real.pi * ξ 0)) := by
  unfold Blueprint.Analytic.mellin; fun_prop

theorem integrable_mul_mellin {a : (Fin 1 → ℝ) → ℂ} (ha : Integrable a) (y : ℝ) (h : (Fin 1 → ℝ) → ℂ)
    (hh : Continuous h) (C : ℝ) (hC : ∀ ξ, ‖h ξ‖ ≤ C) :
    Integrable (fun ξ => a ξ * h ξ) :=
  ha.mul_bdd hh.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- The Mellin box identity. -/
theorem mellin_box_identity (f1 f2 f3 f4 : ℕ → ℂ) (Ψi : ℝ → ℂ) (a : (Fin 1 → ℝ) → ℂ)
    (ha : Integrable a) (Y α v : ℝ) (hY : 0 < Y) (hα : 0 < α)
    (hsupp : ∀ y, Ψi y ≠ 0 → α ≤ y ∧ y ≤ 2 * α)
    (hrep : ∀ y : ℝ, 0 < y → (y : ℂ) * Ψi y = ∫ ξ, a ξ * Blueprint.Analytic.mellin y (2 * Real.pi * ξ 0))
    (N : ℕ) (hN : 1 ≤ N) (S : Finset ℕ) (hS : ∀ n : ℕ, Ψi (n / Y) ≠ 0 → n ∈ S)
    (hSN : S ⊆ Finset.Icc 1 N) (t : ℝ) :
    dp S (fun n => Ψi (n / Y) * Blueprint.Analytic.mellin n v * quad f1 f2 f3 f4 N n) t =
      (Y : ℂ) * ∑ β ∈ relBoxes (Nat.log 2 N) (α * Y),
        ∫ ξ, (a ξ * Blueprint.Analytic.mellin (1 / Y) (2 * Real.pi * ξ 0)) *
          boxPoly f1 f2 f3 f4 β (t + v + 2 * Real.pi * ξ 0) := by
  set F : Q4 → ℂ := fun z => f1 z.1 * f2 z.2.1 * f3 z.2.2.1 * f4 z.2.2.2 with hF
  set g : ℕ → ℂ := fun n => Ψi (n / Y) * Blueprint.Analytic.mellin n (t + v) with hg
  have hgS : ∀ n, n ∉ S → g n = 0 := by
    intro n hn
    simp only [hg]
    by_contra h
    exact hn (hS n (left_ne_zero_of_mul h))
  -- Step A, B
  have hA : dp S (fun n => Ψi (n / Y) * Blueprint.Analytic.mellin n v * quad f1 f2 f3 f4 N n) t =
      ∑ n ∈ Finset.Icc 1 N, g n * quad f1 f2 f3 f4 N n := by
    unfold dp
    rw [← Finset.sum_subset hSN]
    · apply Finset.sum_congr rfl
      intro n _
      simp only [hg]
      rw [P5Core.mellin_add (n : ℝ) t v]
      ring
    · intro n _ hn
      rw [hgS n hn, zero_mul]
  -- Step C
  have hC : ∑ n ∈ Finset.Icc 1 N, g n * quad f1 f2 f3 f4 N n =
      ∑ z ∈ icc4 N, g (prod4 z) * F z := by
    simp_rw [quad_eq_sum_icc4, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · symm
      have : prod4 z ∉ S := fun h => hmem (hSN h)
      rw [hgS _ this, zero_mul]
  -- Step D
  have hD : ∑ z ∈ icc4 N, g (prod4 z) * F z =
      ∑ β ∈ allBoxes (Nat.log 2 N), ∑ z ∈ box4 β, g (prod4 z) * F z := by
    apply sum_icc4_eq_boxes N hN
    intro z _ _ _ _ hz
    have : prod4 z ∉ S := fun h => by
      have := (Finset.mem_Icc.mp (hSN h)).2; omega
    rw [hgS _ this, zero_mul]
  -- Step E
  have hE : ∑ β ∈ allBoxes (Nat.log 2 N), ∑ z ∈ box4 β, g (prod4 z) * F z =
      ∑ β ∈ relBoxes (Nat.log 2 N) (α * Y), ∑ z ∈ box4 β, g (prod4 z) * F z := by
    unfold relBoxes
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hrel
    · rfl
    · apply Finset.sum_eq_zero
      intro z hz
      have hb := box4_prod_bounds β z hz
      have hzero : Ψi (prod4 z / Y) = 0 := by
        by_contra hne
        have h := hsupp _ hne
        apply hrel
        have hb1 : (2 : ℝ) ^ bsize β ≤ prod4 z := by exact_mod_cast hb.1
        have hb2 : (prod4 z : ℝ) < 16 * 2 ^ bsize β := by exact_mod_cast hb.2
        have e1 : α * Y ≤ prod4 z := by
          have := h.1; rw [le_div_iff₀ hY] at this; linarith
        have e2 : (prod4 z : ℝ) ≤ 2 * (α * Y) := by
          have := h.2; rw [div_le_iff₀ hY] at this; linarith
        constructor <;> linarith
      simp only [hg, hzero, zero_mul]
  -- Step F
  have hF' : ∀ β, ∑ z ∈ box4 β, g (prod4 z) * F z =
      (Y : ℂ) * ∫ ξ, (a ξ * Blueprint.Analytic.mellin (1 / Y) (2 * Real.pi * ξ 0)) *
        boxPoly f1 f2 f3 f4 β (t + v + 2 * Real.pi * ξ 0) := by
    intro β
    have hterm : ∀ z ∈ box4 β, g (prod4 z) * F z = (Y : ℂ) * ∫ ξ,
        (a ξ * Blueprint.Analytic.mellin (1 / Y) (2 * Real.pi * ξ 0)) *
          (F z / (prod4 z : ℂ) * Blueprint.Analytic.mellin (prod4 z : ℕ) (t + v + 2 * Real.pi * ξ 0)) := by
      intro z hz
      have hpos : 0 < prod4 z := lt_of_lt_of_le (Nat.two_pow_pos _) (box4_prod_bounds β z hz).1
      have hposR : (0 : ℝ) < prod4 z := by exact_mod_cast hpos
      set y : ℝ := prod4 z / Y with hy
      have hy0 : 0 < y := div_pos hposR hY
      have hΨ : Ψi y = (Y / prod4 z : ℂ) * ∫ ξ, a ξ * Blueprint.Analytic.mellin y (2 * Real.pi * ξ 0) := by
        rw [← hrep y hy0]
        have hyc : (y : ℂ) = (prod4 z : ℂ) / Y := by rw [hy]; push_cast; ring
        rw [hyc]
        have : (prod4 z : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        have : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
        field_simp
      have hmy : ∀ s : ℝ, Blueprint.Analytic.mellin y s = Blueprint.Analytic.mellin (prod4 z : ℕ) s * Blueprint.Analytic.mellin (1 / Y) s := by
        intro s
        rw [hy, div_eq_mul_one_div]
        exact P5Core.mellin_mul _ _ _ hposR (by positivity)
      have hpc : (prod4 z : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      calc g (prod4 z) * F z
          = (Y / prod4 z : ℂ) * (∫ ξ, a ξ * Blueprint.Analytic.mellin y (2 * Real.pi * ξ 0)) *
              (Blueprint.Analytic.mellin (prod4 z : ℕ) (t + v) * F z) := by
            simp only [hg]; rw [hΨ]; ring
        _ = ∫ ξ, (Y / prod4 z : ℂ) * (a ξ * Blueprint.Analytic.mellin y (2 * Real.pi * ξ 0)) *
              (Blueprint.Analytic.mellin (prod4 z : ℕ) (t + v) * F z) := by
            rw [integral_mul_const, integral_const_mul]
        _ = ∫ ξ, (Y : ℂ) * ((a ξ * Blueprint.Analytic.mellin (1 / Y) (2 * Real.pi * ξ 0)) *
              (F z / (prod4 z : ℂ) * Blueprint.Analytic.mellin (prod4 z : ℕ)
                (t + v + 2 * Real.pi * ξ 0))) := by
            congr 1; funext ξ
            rw [hmy, P5Core.mellin_add (prod4 z : ℕ) (t + v) (2 * Real.pi * ξ 0)]
            field_simp
        _ = _ := integral_const_mul _ _
    have hint : ∀ z ∈ box4 β, Integrable (fun ξ : Fin 1 → ℝ =>
        (a ξ * Blueprint.Analytic.mellin (1 / Y) (2 * Real.pi * ξ 0)) *
          (F z / (prod4 z : ℂ) * Blueprint.Analytic.mellin (prod4 z : ℕ)
            (t + v + 2 * Real.pi * ξ 0))) := by
      intro z _
      have h1 : Integrable (fun ξ : Fin 1 → ℝ =>
          a ξ * Blueprint.Analytic.mellin (1 / Y) (2 * Real.pi * ξ 0)) :=
        ha.mul_bdd (continuous_mellin_freq _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => (P5Core.norm_mellin _ _).le)
      refine h1.mul_bdd (c := ‖F z / (prod4 z : ℂ)‖) ?_ (Filter.Eventually.of_forall fun ξ => ?_)
      · apply Continuous.aestronglyMeasurable
        unfold Blueprint.Analytic.mellin; fun_prop
      · rw [norm_mul, P5Core.norm_mellin, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← integral_finset_sum _ hint]
    congr 1
    congr 1
    funext ξ
    rw [← Finset.mul_sum, boxPoly_eq_sum]
  rw [hA, hC, hD, hE, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun β _ => hF' β)

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.BoxBounds
section
/-! Weighted mean values of box polynomials. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P5Marked
open Blueprint.Analytic

def boxF (f1 f2 f3 f4 : ℕ → ℂ) : Fin 4 → ℕ → ℂ := ![f1, f2, f3, f4]
def boxI (β : Q4) : Fin 4 → ℕ := ![β.1, β.2.1, β.2.2.1, β.2.2.2]

theorem sum_boxI (β : Q4) : ∑ j, boxI β j = bsize β := by
  simp [boxI, Fin.sum_univ_four, bsize]

theorem boxPoly_eq_dp (f1 f2 f3 f4 : ℕ → ℂ) (β : Q4) (τ : ℝ) :
    boxPoly f1 f2 f3 f4 β τ =
      dp (Finset.Icc 1 (2 ^ (bsize β + 4))) (coll (boxF f1 f2 f3 f4) (boxI β)) τ := by
  have h := prod_hpoly_eq (boxF f1 f2 f3 f4) (boxI β) τ
  rw [Fin.prod_univ_four, sum_boxI] at h
  rw [← h]
  simp [boxPoly, boxF, boxI]

theorem continuous_boxPoly (f1 f2 f3 f4 : ℕ → ℂ) (β : Q4) : Continuous (boxPoly f1 f2 f3 f4 β) := by
  unfold boxPoly
  exact (((continuous_hpoly _ _).mul (continuous_hpoly _ _)).mul (continuous_hpoly _ _)).mul
    (continuous_hpoly _ _)

theorem norm_boxPoly_le (f1 f2 f3 f4 : ℕ → ℂ) (β : Q4) (B1 B2 B3 B4 : ℝ)
    (h1 : ∀ m ∈ dyad β.1, ‖f1 m‖ ≤ B1) (h2 : ∀ m ∈ dyad β.2.1, ‖f2 m‖ ≤ B2)
    (h3 : ∀ m ∈ dyad β.2.2.1, ‖f3 m‖ ≤ B3) (h4 : ∀ m ∈ dyad β.2.2.2, ‖f4 m‖ ≤ B4) (τ : ℝ) :
    ‖boxPoly f1 f2 f3 f4 β τ‖ ≤ B1 * B2 * B3 * B4 := by
  unfold boxPoly
  rw [norm_mul, norm_mul, norm_mul]
  have e1 := norm_hpoly_le f1 _ B1 h1 τ
  have e2 := norm_hpoly_le f2 _ B2 h2 τ
  have e3 := norm_hpoly_le f3 _ B3 h3 τ
  have e4 := norm_hpoly_le f4 _ B4 h4 τ
  have n2 := norm_nonneg (hpoly f2 β.2.1 τ)
  have n3 := norm_nonneg (hpoly f3 β.2.2.1 τ)
  have n4 := norm_nonneg (hpoly f4 β.2.2.2 τ)
  have b1 : 0 ≤ B1 := (norm_nonneg _).trans e1
  have b2 : 0 ≤ B2 := n2.trans e2
  have b3 : 0 ≤ B3 := n3.trans e3
  gcongr

/-- Weighted mean value of a box polynomial, uniform in the shift. -/
theorem box_wmv : ∃ K c : ℝ, 0 < K ∧ 0 ≤ c ∧
    ∀ (f1 f2 f3 f4 : ℕ → ℂ) (β : Q4) (B1 B2 B3 B4 h c' : ℝ),
      0 ≤ B1 → 0 ≤ B2 → 0 ≤ B3 → 0 ≤ B4 →
      (∀ m ∈ dyad β.1, ‖f1 m‖ ≤ B1) → (∀ m ∈ dyad β.2.1, ‖f2 m‖ ≤ B2) →
      (∀ m ∈ dyad β.2.2.1, ‖f3 m‖ ≤ B3) → (∀ m ∈ dyad β.2.2.2, ‖f4 m‖ ≤ B4) → 0 < h →
      Integrable (fun t => wt h t * ‖boxPoly f1 f2 f3 f4 β (t + c')‖ ^ 2) ∧
      ∫ t, wt h t * ‖boxPoly f1 f2 f3 f4 β (t + c')‖ ^ 2 ≤
        K * (1 / h + 2 ^ (bsize β + 4) * Real.log (2 * 2 ^ (bsize β + 4))) *
          ((B1 * B2 * B3 * B4) ^ 2 * Real.log (2 * 2 ^ (bsize β + 4)) ^ c / 2 ^ bsize β) := by
  obtain ⟨KW, hKW, hW⟩ := weighted_mean_value
  obtain ⟨c, K4, hc, hK4, hcoll⟩ := sqNorm_coll_le 4
  refine ⟨KW * K4, c, by positivity, hc, ?_⟩
  intro f1 f2 f3 f4 β B1 B2 B3 B4 h c' hB1 hB2 hB3 hB4 h1 h2 h3 h4 hh
  have hsq := hcoll (boxF f1 f2 f3 f4) (boxI β) ![B1, B2, B3, B4]
    (fun j => by fin_cases j <;> simp [hB1, hB2, hB3, hB4])
    (fun j => by fin_cases j <;> simpa [boxF, boxI] using ‹_›)
  rw [Fin.prod_univ_four, sum_boxI] at hsq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons] at hsq
  have hw := hW (2 ^ (bsize β + 4)) (coll (boxF f1 f2 f3 f4) (boxI β)) h c' hh
  simp_rw [boxPoly_eq_dp]
  refine ⟨hw.1, hw.2.trans ?_⟩
  push_cast
  have hpos : 0 ≤ (1 / h + 2 ^ (bsize β + 4) * Real.log (2 * 2 ^ (bsize β + 4))) := by
    have : 0 ≤ Real.log (2 * 2 ^ (bsize β + 4)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 2 ^ (bsize β + 4) := one_le_pow₀ (by norm_num)
      linarith)
    positivity
  calc KW * (1 / h + 2 ^ (bsize β + 4) * Real.log (2 * 2 ^ (bsize β + 4))) *
        sqNorm (Finset.Icc 1 (2 ^ (bsize β + 4))) (coll (boxF f1 f2 f3 f4) (boxI β))
      ≤ KW * (1 / h + 2 ^ (bsize β + 4) * Real.log (2 * 2 ^ (bsize β + 4))) *
        (K4 * (B1 * B2 * B3 * B4) ^ 2 * Real.log (2 * 2 ^ (bsize β + 4)) ^ c / 2 ^ bsize β) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.BoxJ3
section
/-! The three-range estimate for an actual box of the marked endpoint. -/

noncomputable section
open scoped BigOperators
open MeasureTheory Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- The four coefficient functions of the marked endpoint after the character expansion. -/
def cf1 (E : Endpoint) (r : ℕ) (χ : DirichletCharacter ℂ r) (m : ℕ) : ℂ := A0 E m * χ (m : ZMod r)
def cf2 (G : PrimeGroups) (gs : Fin G.size) (r : ℕ) (χ : DirichletCharacter ℂ r) (s : ℕ) : ℂ :=
  S0 G gs s * χ (s : ZMod r)
def cf3 (E : Endpoint) (x : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) (p : ℕ) : ℂ :=
  P0 E x p * χ (p : ZMod r)
def cf4 (G : PrimeGroups) (E : Endpoint) (Wr : ℕ → ℂ) (r : ℕ) (u : ℤ) (χ : DirichletCharacter ℂ r)
    (k : ℕ) : ℂ := E.residual (groupFreePart G k) * Wr k * cchi r u χ k

theorem norm_cf1_le {x C τ η : ℝ} {E : Endpoint} (hE : EndpointBound x C τ η E) (r : ℕ)
    (χ : DirichletCharacter ℂ r) (m : ℕ) : ‖cf1 E r χ m‖ ≤ L x ^ C := by
  unfold cf1 A0
  rw [norm_mul, norm_mul, norm_mul, P5Core.norm_mellin, mul_one]
  have h1 := (hE.2.2.2.1 m).1
  have h2 := E.chi.norm_le_one (m : ZMod E.modulus)
  have h3 := χ.norm_le_one (m : ZMod r)
  have hLC : 0 ≤ L x ^ C := (norm_nonneg _).trans h1
  calc ‖E.alpha m‖ * ‖E.chi (m : ZMod E.modulus)‖ * ‖χ (m : ZMod r)‖ ≤ L x ^ C * 1 * 1 :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hLC) h3 (norm_nonneg _) (by positivity)
    _ = L x ^ C := by ring

theorem norm_cf2_le (G : PrimeGroups) (gs : Fin G.size) (hmass : 0 < mass G gs) (r : ℕ)
    (χ : DirichletCharacter ℂ r) (s : ℕ) : ‖cf2 G gs r χ s‖ ≤ (mass G gs)⁻¹ := by
  unfold cf2 S0
  rw [norm_mul]
  have h3 := χ.norm_le_one (s : ZMod r)
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmass)]
    calc (mass G gs)⁻¹ * ‖χ (s : ZMod r)‖ ≤ (mass G gs)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hmass.le)
      _ = _ := mul_one _
  · simp only [norm_zero, zero_mul]; positivity

theorem norm_cf3_le (E : Endpoint) (x : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) (p : ℕ) :
    ‖cf3 E x r χ p‖ ≤ 1 := by
  unfold cf3 P0
  rw [norm_mul]
  have h3 := χ.norm_le_one (p : ZMod r)
  split_ifs
  · rw [P5Core.norm_mellin, one_mul]; exact h3
  · simp

theorem norm_cf4_le {x C τ η : ℝ} (G : PrimeGroups) {E : Endpoint} (hE : EndpointBound x C τ η E)
    (Wr : ℕ → ℂ) (Wb : ℝ) (hWb : ∀ k, ‖Wr k‖ ≤ Wb) (r : ℕ) (u : ℤ) (χ : DirichletCharacter ℂ r)
    (k : ℕ) : ‖cf4 G E Wr r u χ k‖ ≤ L x ^ C * Wb := by
  unfold cf4
  rw [norm_mul, norm_mul]
  have h1 := (hE.2.2.2.1 (groupFreePart G k)).2
  have h2 := hWb k
  have h3 := norm_cchi_le r u χ k
  have hW0 : 0 ≤ Wb := (norm_nonneg _).trans h2
  have hLC : 0 ≤ L x ^ C := (norm_nonneg _).trans h1
  calc ‖E.residual (groupFreePart G k)‖ * ‖Wr k‖ * ‖cchi r u χ k‖ ≤ L x ^ C * Wb * 1 :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hLC) h3 (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- A box whose small-prime dyad misses the removed group vanishes. -/
theorem hpoly_cf2_eq_zero (G : PrimeGroups) (gs : Fin G.size) (r : ℕ) (χ : DirichletCharacter ℂ r)
    (i : ℕ) (h : ¬ ((G.primes gs).filter (fun p : ℕ => p ∈ dyad i)).Nonempty) (t : ℝ) :
    hpoly (cf2 G gs r χ) i t = 0 := by
  have := hpoly_S0_eq G gs r χ i t
  unfold cf2
  rw [this, Finset.not_nonempty_iff_eq_empty.mp h]
  simp [primePolynomial, dp]

theorem hpoly_cf3_eq_zero (E : Endpoint) (x : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) (i : ℕ)
    (hlo : 0 ≤ E.lo) (hlohi : E.lo ≤ E.hi)
    (h : ¬ (max ((2 : ℝ) ^ i) E.lo ≤ min ((2 : ℝ) ^ (i + 1) - 1) E.hi)) (t : ℝ) :
    hpoly (cf3 E x r χ) i t = 0 := by
  unfold cf3
  rw [hpoly_P0_eq E x r χ i hlo hlohi t]
  apply Finset.sum_eq_zero
  intro n hn
  exfalso
  obtain ⟨hn1, _⟩ := Finset.mem_filter.mp hn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn1
  apply h
  have hmin : 0 ≤ min ((2 : ℝ) ^ (i + 1) - 1) E.hi := by
    apply le_min _ (hlo.trans hlohi)
    have : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
    linarith
  have a1 := Nat.ceil_le.mp h1
  have a2 := (Nat.le_floor_iff hmin).mp h2
  linarith

/-- The exceptional-times conclusion at a fixed `x`. -/
def ExcAt (a b A K x : ℝ) : Prop :=
  ∀ (Y P Tmax : ℝ) (s : Finset ℕ) (coeff : ℕ → ℂ),
    x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ (2 : ℕ) → 0 ≤ Tmax → Tmax ≤ Y →
    Real.exp (L x ^ a) / 2 ≤ P → P ≤ Real.exp (L x ^ b) →
    (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
    (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
    (occupied s coeff (L x ^ (-A)) Tmax).Finite ∧
    ((occupied s coeff (L x ^ (-A)) Tmax).ncard : ℝ) ≤
      Real.exp (K * (L x ^ b + L x ^ (1 - a) * Real.log (L x)))

/-- The long rough-polynomial conclusion at a fixed `x`. -/
def LongAt (τ η C B0 K A x : ℝ) : Prop :=
  ∀ (P lo hi σ t : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r),
    x ^ τ / 2 ≤ P → P ≤ x ^ η → P ≤ lo → lo ≤ hi → hi ≤ 2 * P →
    1 ≤ r → (r : ℝ) ≤ L x ^ C → |σ| ≤ L x ^ C →
    L x ^ B0 ≤ |t| → |t + σ| ≤ x ^ (2 : ℕ) →
    ‖∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough (W x)),
      χ (n : ZMod r) * mellin n (t + σ) / (n : ℂ)‖ ≤ K * L x ^ (-A)

theorem pow_bsize (β : Q4) : (2 : ℝ) ^ bsize β =
    2 ^ (β.1 + β.2.2.2) * 2 ^ β.2.1 * 2 ^ β.2.2.1 := by
  unfold bsize; rw [← pow_add, ← pow_add]; congr 1; ring

theorem j3_simplify (K3r c3r T1 Lx θ ε3 BB T3 Y : ℝ) (i1 i3 i4 : ℕ) (hK : 0 ≤ K3r) (hc : 0 ≤ c3r)
    (hT10 : 0 ≤ T1) (h2L : 0 ≤ 2 * Lx) (hT1S3 : 2 * T1 ≤ 2 ^ (i1 + i3 + i4))
    (hℓ3 : Real.log (2 * 2 ^ (i1 + i3 + i4 + 3)) ≤ 2 * Lx)
    (hℓ3' : 0 ≤ Real.log (2 * 2 ^ (i1 + i3 + i4 + 3)))
    (hℓ2 : Real.log (2 * 2 ^ (i1 + i4 + 2)) ≤ 2 * Lx) (hℓ2' : 0 ≤ Real.log (2 * 2 ^ (i1 + i4 + 2)))
    (hlY : Real.log (2 * Y) ≤ 2 * Lx) (hlY' : 0 ≤ Real.log (2 * Y)) :
    θ ^ 2 * (K3r * (2 * T1 + 2 ^ (i1 + i3 + i4 + 3) * Real.log (2 * 2 ^ (i1 + i3 + i4 + 3))) *
        BB ^ 2 * Real.log (2 * 2 ^ (i1 + i3 + i4 + 3)) ^ c3r / 2 ^ (i1 + i3 + i4)) +
      ε3 ^ 2 * (K3r * BB ^ 2 * Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ c3r * Real.log (2 * Y)) + T3 ≤
      K3r * (θ ^ 2 * (1 + 16 * Lx) * BB ^ 2 * (2 * Lx) ^ c3r +
        ε3 ^ 2 * BB ^ 2 * (2 * Lx) ^ c3r * (2 * Lx)) + T3 := by
  set S3 := i1 + i3 + i4 with hS3
  have hS3pos : (0 : ℝ) < 2 ^ S3 := by positivity
  have hA : (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
      Real.log (2 * 2 ^ (S3 + 3)) ^ c3r / 2 ^ S3 ≤ (1 + 16 * Lx) * (2 * Lx) ^ c3r := by
    have e : (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
        Real.log (2 * 2 ^ (S3 + 3)) ^ c3r / 2 ^ S3 =
        (2 * T1 / 2 ^ S3 + 8 * Real.log (2 * 2 ^ (S3 + 3))) * Real.log (2 * 2 ^ (S3 + 3)) ^ c3r := by
      field_simp; ring
    rw [e]
    have h1 : 2 * T1 / 2 ^ S3 ≤ 1 := (div_le_one hS3pos).mpr hT1S3
    have h2 : Real.log (2 * 2 ^ (S3 + 3)) ^ c3r ≤ (2 * Lx) ^ c3r :=
      Real.rpow_le_rpow hℓ3' hℓ3 hc
    have h3 : 0 ≤ Real.log (2 * 2 ^ (S3 + 3)) ^ c3r := Real.rpow_nonneg hℓ3' _
    have h4 : 0 ≤ 2 * T1 / 2 ^ S3 := by positivity
    apply mul_le_mul _ h2 h3 (by linarith)
    linarith
  have hB2 : Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ c3r * Real.log (2 * Y) ≤ (2 * Lx) ^ c3r * (2 * Lx) :=
    mul_le_mul (Real.rpow_le_rpow hℓ2' hℓ2 hc) hlY hlY' (Real.rpow_nonneg h2L _)
  have t1 : θ ^ 2 * (K3r * (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
      BB ^ 2 * Real.log (2 * 2 ^ (S3 + 3)) ^ c3r / 2 ^ S3) ≤
      K3r * (θ ^ 2 * (1 + 16 * Lx) * BB ^ 2 * (2 * Lx) ^ c3r) := by
    have e1 : θ ^ 2 * (K3r * (2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
        BB ^ 2 * Real.log (2 * 2 ^ (S3 + 3)) ^ c3r / 2 ^ S3) =
        (K3r * θ ^ 2 * BB ^ 2) * ((2 * T1 + 2 ^ (S3 + 3) * Real.log (2 * 2 ^ (S3 + 3))) *
          Real.log (2 * 2 ^ (S3 + 3)) ^ c3r / 2 ^ S3) := by ring
    have e2 : K3r * (θ ^ 2 * (1 + 16 * Lx) * BB ^ 2 * (2 * Lx) ^ c3r) =
        (K3r * θ ^ 2 * BB ^ 2) * ((1 + 16 * Lx) * (2 * Lx) ^ c3r) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have t2 : ε3 ^ 2 * (K3r * BB ^ 2 * Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ c3r * Real.log (2 * Y)) ≤
      K3r * (ε3 ^ 2 * BB ^ 2 * (2 * Lx) ^ c3r * (2 * Lx)) := by
    have e1 : ε3 ^ 2 * (K3r * BB ^ 2 * Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ c3r * Real.log (2 * Y)) =
        (K3r * ε3 ^ 2 * BB ^ 2) * (Real.log (2 * 2 ^ (i1 + i4 + 2)) ^ c3r * Real.log (2 * Y)) := by
      ring
    have e2 : K3r * (ε3 ^ 2 * BB ^ 2 * (2 * Lx) ^ c3r * (2 * Lx)) =
        (K3r * ε3 ^ 2 * BB ^ 2) * ((2 * Lx) ^ c3r * (2 * Lx)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hB2 (by positivity)
  have : K3r * (θ ^ 2 * (1 + 16 * Lx) * BB ^ 2 * (2 * Lx) ^ c3r +
        ε3 ^ 2 * BB ^ 2 * (2 * Lx) ^ c3r * (2 * Lx)) =
      K3r * (θ ^ 2 * (1 + 16 * Lx) * BB ^ 2 * (2 * Lx) ^ c3r) +
        K3r * (ε3 ^ 2 * BB ^ 2 * (2 * Lx) ^ c3r * (2 * Lx)) := by ring
  rw [this]
  linarith

set_option maxHeartbeats 1000000 in
/-- The three-range bound for an actual relevant box. -/
theorem box_J3 : ∃ K3r c3r Y0sp : ℝ, 0 < K3r ∧ 0 ≤ c3r ∧ 1 < Y0sp ∧
    ∀ (P : Geometry) (x C τ η B A_s A_l B0 K_ex K_l : ℝ),
      ExcAt P.a P.b A_s K_ex x → LongAt τ η C B0 K_l A_l x → 0 < K_l →
    ∀ (G : PrimeGroups) (E : Endpoint) (gs : Fin G.size) (r : ℕ) (χ : DirichletCharacter ℂ r)
      (u : ℤ) (Wr : ℕ → ℂ) (Wb Y α T1 : ℝ) (β : Q4) (K : ℕ),
      Admissible P x G → EndpointBound x C τ η E → discrepancy x B E.alpha →
      gs ∈ G.small → 1 ≤ r → (r : ℝ) ≤ L x ^ C → (∀ k, ‖Wr k‖ ≤ Wb) →
      β ∈ relBoxes K (α * Y) → 1 ≤ x → 1 ≤ L x → 0 < C → 0 < α → 0 < Y →
      Y0sp ≤ Y → x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ (2 : ℕ) →
      0 ≤ T1 → T1 + 1 ≤ Y → T1 + L x ^ C ≤ x ^ (2 : ℕ) →
      (∀ P1 P2 : ℝ, Real.exp (L x ^ P.a) / 2 ≤ P1 → P1 ≤ Real.exp (L x ^ P.b) →
        x ^ τ / 2 ≤ P2 → P2 ≤ x ^ η →
        Y ^ (0.6 : ℝ) * (16 * P1 * P2) ≤ α * Y ∧ 4 * α * Y ≤ Y * (P1 * P2)) →
      2 * T1 * (16 * Real.exp (L x ^ P.b)) ≤ α * Y →
      32 * α * Y ≤ x ^ (2 : ℕ) → 2 * Y ≤ x ^ (2 : ℕ) →
      Real.exp (K_ex * (L x ^ P.b + L x ^ (1 - P.a) * Real.log (L x))) ≤ Y ^ (0.05 : ℝ) →
      L x ^ (2 * C) ≤ L x ^ B → L x ^ B0 + L x ^ C ≤ L x ^ B → L x ^ (2 * C) < W x →
      ∫ s in (-T1)..T1, ‖boxPoly (cf1 E r χ) (cf2 G gs r χ) (cf3 E x r χ) (cf4 G E Wr r u χ) β s‖ ^ 2 ≤
        K3r * ((((mass G gs)⁻¹ * L x ^ (-A_s)) ^ 2 * (1 + 16 * L x) *
            (L x ^ C * (L x ^ C * Wb)) ^ 2 * (2 * L x) ^ c3r) +
          (K_l * L x ^ (-A_l)) ^ 2 * (L x ^ C * (L x ^ C * Wb)) ^ 2 * (2 * L x) ^ c3r * (2 * L x)) +
          2 * L x ^ B0 * ((L x ^ (-B)) ^ 2 * (L x ^ C * Wb) ^ 2) := by
  obtain ⟨K3r, c3r, Y0sp, hK3r, hc3r, hY0sp, hthree⟩ := box_three_range
  refine ⟨K3r, c3r, Y0sp, hK3r, hc3r, hY0sp, ?_⟩
  intro P x C τ η B A_s A_l B0 K_ex K_l hexc hlong hKl G E gs r χ u Wr Wb Y α T1 β K
    hG hE hdisc hgs hr1 hrC hWb hβ hx1 hL1 hC hα hY hY0 hYx1 hYx2 hT10 hT1Y hT1x hz1 hz2 hz3 hz3'
    hcount hBC hBB0 hWC
  set f1 := cf1 E r χ with hf1
  set f2 := cf2 G gs r χ with hf2
  set f3 := cf3 E x r χ with hf3
  set f4 := cf4 G E Wr r u χ with hf4
  set Lx := L x with hLx
  have hLpos : 0 < Lx := by linarith
  have hmass : 0 < mass G gs := P.positive.2.2.1.trans_le (hG.2.2.1 gs).1
  have hWb0 : 0 ≤ Wb := (norm_nonneg _).trans (hWb 0)
  have hLC : 0 ≤ Lx ^ C := Real.rpow_nonneg hLpos.le _
  have hboxzero : (∀ s, boxPoly f1 f2 f3 f4 β s = 0) →
      ∫ s in (-T1)..T1, ‖boxPoly f1 f2 f3 f4 β s‖ ^ 2 = 0 := by
    intro h; simp [h]
  have hJ0 : 0 ≤ K3r * ((((mass G gs)⁻¹ * Lx ^ (-A_s)) ^ 2 * (1 + 16 * Lx) *
            (Lx ^ C * (Lx ^ C * Wb)) ^ 2 * (2 * Lx) ^ c3r) +
          (K_l * Lx ^ (-A_l)) ^ 2 * (Lx ^ C * (Lx ^ C * Wb)) ^ 2 * (2 * Lx) ^ c3r * (2 * Lx)) +
          2 * Lx ^ B0 * ((Lx ^ (-B)) ^ 2 * (Lx ^ C * Wb) ^ 2) := by
    have : 0 ≤ (2 * Lx) ^ c3r := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ Lx ^ B0 := Real.rpow_nonneg hLpos.le _
    positivity
  obtain ⟨hβall, hrel1, hrel2⟩ := Finset.mem_filter.mp hβ
  set i1 := β.1 with hi1
  set i2 := β.2.1 with hi2
  set i3 := β.2.2.1 with hi3
  set i4 := β.2.2.2 with hi4
  set s2 := (G.primes gs).filter (fun p : ℕ => p ∈ dyad i2) with hs2
  by_cases h2e : s2.Nonempty
  swap
  · rw [hboxzero (fun s => by
      simp only [boxPoly]
      rw [show hpoly f2 β.2.1 s = 0 from hpoly_cf2_eq_zero G gs r χ i2 h2e s]
      ring)]
    exact hJ0
  have hxτ : 0 < x ^ τ := Real.rpow_pos_of_pos (by linarith) τ
  have hElo' : x ^ τ ≤ E.lo := hE.2.2.2.2.2.2.2.2.1
  have hElo : 0 ≤ E.lo := hxτ.le.trans hElo'
  have hlohi : E.lo ≤ E.hi := hE.2.2.2.2.2.2.2.2.2.1
  have hEhi : E.hi ≤ x ^ η := hE.2.2.2.2.2.2.2.2.2.2
  by_cases h3e : max ((2 : ℝ) ^ i3) E.lo ≤ min ((2 : ℝ) ^ (i3 + 1) - 1) E.hi
  swap
  · rw [hboxzero (fun s => by
      simp only [boxPoly]
      rw [show hpoly f3 β.2.2.1 s = 0 from hpoly_cf3_eq_zero E x r χ i3 hElo hlohi h3e s]
      ring)]
    exact hJ0
  -- the dyadic scales
  obtain ⟨p2, hp2⟩ := h2e
  obtain ⟨hp2G, hp2d⟩ := Finset.mem_filter.mp hp2
  have hp2adm := hG.2.2.2.1 gs p2 hp2G
  rw [if_pos hgs] at hp2adm
  have hp2dy := mem_dyad.mp hp2d
  set P1 : ℝ := (2 : ℝ) ^ i2 with hP1
  have hP1ge1 : 1 ≤ P1 := one_le_pow₀ (by norm_num)
  have hp2R1 : P1 ≤ (p2 : ℝ) := by rw [hP1]; exact_mod_cast hp2dy.1
  have hp2R2 : (p2 : ℝ) < 2 * P1 := by
    have : ((p2 : ℕ) : ℝ) < ((2 ^ (i2 + 1) : ℕ) : ℝ) := by exact_mod_cast hp2dy.2
    rw [hP1]; push_cast at this; rw [pow_succ] at this; linarith
  have hP1lo : Real.exp (Lx ^ P.a) / 2 ≤ P1 := by linarith [hp2adm.1]
  have hP1hi : P1 ≤ Real.exp (Lx ^ P.b) := hp2R1.trans hp2adm.2
  set P2 : ℝ := (2 : ℝ) ^ i3 with hP2
  have hP2ge1 : 1 ≤ P2 := one_le_pow₀ (by norm_num)
  have hP2hi : P2 ≤ x ^ η :=
    (le_max_left _ _).trans (h3e.trans ((min_le_right _ _).trans hEhi))
  have hP2lo : x ^ τ / 2 ≤ P2 := by
    have h1 : E.lo ≤ (2 : ℝ) ^ (i3 + 1) - 1 := (le_max_right _ _).trans (h3e.trans (min_le_left _ _))
    have h2 : (2 : ℝ) ^ (i3 + 1) = 2 * P2 := by rw [hP2, pow_succ]; ring
    linarith
  obtain ⟨hz1a, hz1b⟩ := hz1 P1 P2 hP1lo hP1hi hP2lo hP2hi
  have hbs : (2 : ℝ) ^ bsize β = 2 ^ (i1 + i4) * P1 * P2 := pow_bsize β
  have hPP : 0 < P1 * P2 := by positivity
  have hU1 : Y ^ (0.6 : ℝ) ≤ (2 : ℝ) ^ (i1 + i4) := by
    have h : Y ^ (0.6 : ℝ) * (16 * P1 * P2) < (2 : ℝ) ^ (i1 + i4) * (16 * P1 * P2) := by
      calc Y ^ (0.6 : ℝ) * (16 * P1 * P2) ≤ α * Y := hz1a
        _ < 16 * (2 : ℝ) ^ bsize β := hrel1
        _ = (2 : ℝ) ^ (i1 + i4) * (16 * P1 * P2) := by rw [hbs]; ring
    exact (lt_of_mul_lt_mul_right h (by positivity)).le
  have hU2 : 2 * (2 : ℝ) ^ (i1 + i4) ≤ Y := by
    have h : 2 * (2 : ℝ) ^ (i1 + i4) * (P1 * P2) ≤ Y * (P1 * P2) := by
      calc 2 * (2 : ℝ) ^ (i1 + i4) * (P1 * P2) = 2 * (2 : ℝ) ^ bsize β := by rw [hbs]; ring
        _ ≤ 2 * (2 * (α * Y)) := by linarith
        _ = 4 * α * Y := by ring
        _ ≤ Y * (P1 * P2) := hz1b
    exact le_of_mul_le_mul_right h hPP
  -- exceptional unit intervals
  have hs2prime : ∀ p ∈ s2, p.Prime ∧ P1 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P1 := by
    intro p hp
    obtain ⟨hpG, hpd⟩ := Finset.mem_filter.mp hp
    have hpdy := mem_dyad.mp hpd
    refine ⟨G.prime gs p hpG, by rw [hP1]; exact_mod_cast hpdy.1, ?_⟩
    have : ((p : ℕ) : ℝ) < ((2 ^ (i2 + 1) : ℕ) : ℝ) := by exact_mod_cast hpdy.2
    rw [hP1]; push_cast at this; rw [pow_succ] at this; linarith
  have hexc' := hexc Y P1 T1 s2 (fun p => χ (p : ZMod r)) hYx1 hYx2 hT10 (by linarith) hP1lo
    hP1hi hs2prime (fun p _ => χ.norm_le_one _)
  set occ := hexc'.1.toFinset with hocc
  have hocc_card : (occ.card : ℝ) ≤ Y ^ (0.05 : ℝ) := by
    rw [hocc, ← Set.ncard_eq_toFinset_card _ hexc'.1]
    exact hexc'.2.trans hcount
  have hoccY : ∀ j ∈ occ, |(j : ℝ)| ≤ Y := by
    intro j hj
    rw [hocc, Set.Finite.mem_toFinset] at hj
    exact (occupied_abs_le _ _ _ _ j hj).trans hT1Y
  have hoff : ∀ s, |s| ≤ T1 → (∀ j ∈ occ, s ∉ Set.Icc (j : ℝ) (j + 1)) →
      ‖hpoly f2 i2 s‖ ≤ (mass G gs)⁻¹ * Lx ^ (-A_s) := by
    intro s hs hsoff
    exact hpoly_S0_off_occ G gs r χ i2 hmass (Lx ^ (-A_s)) T1 occ
      (fun j hj => by rw [hocc, Set.Finite.mem_toFinset]; exact hj) s hs hsoff
  have hF2 : ∀ s, ‖hpoly f2 i2 s‖ ≤ 1 := fun s => norm_hpoly_S0_le G gs r χ i2 hmass s
  -- the long rough-integer polynomial
  have hσ1 : |E.sigma₁| ≤ Lx ^ C := hE.2.2.2.2.2.2.2.1
  have hσ0 : |E.sigma₀| ≤ Lx ^ C := hE.2.2.2.2.2.2.1
  have hlong' : ∀ s, Lx ^ B0 ≤ |s| → |s| ≤ T1 → ‖hpoly f3 i3 s‖ ≤ K_l * Lx ^ (-A_l) := by
    intro s hs1 hs2
    rw [show hpoly f3 i3 s = hpoly (fun p => P0 E x p * χ (p : ZMod r)) i3 s from rfl,
      hpoly_P0_eq E x r χ i3 hElo hlohi s]
    apply hlong P2 _ _ E.sigma₁ s r χ hP2lo hP2hi (le_max_left _ _) h3e
    · have : (2 : ℝ) ^ (i3 + 1) = 2 * P2 := by rw [hP2, pow_succ]; ring
      linarith [min_le_left ((2 : ℝ) ^ (i3 + 1) - 1) E.hi]
    · exact hr1
    · exact hrC
    · exact hσ1
    · exact hs1
    · calc |s + E.sigma₁| ≤ |s| + |E.sigma₁| := abs_add_le _ _
        _ ≤ T1 + Lx ^ C := add_le_add hs2 hσ1
        _ ≤ _ := hT1x
  -- the discrepancy-bearing polynomial
  have hMr1 : 1 ≤ E.modulus * r := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero E.positive.ne' (by omega))
  have hMrL : ((E.modulus * r : ℕ) : ℝ) ≤ Lx ^ (2 * C) := by
    push_cast
    rw [show 2 * C = C + C by ring, Real.rpow_add hLpos]
    exact mul_le_mul hE.2.2.2.2.2.1 hrC (Nat.cast_nonneg _) hLC
  obtain ⟨ψ, hψ⟩ := exists_prod_char E.modulus r E.chi χ
  have hcop : ∀ m, E.alpha m ≠ 0 → Nat.Coprime m (E.modulus * r) := by
    intro m hm
    exact coprime_of_rough (hE.2.2.2.2.1 m hm) hMr1 (lt_of_le_of_lt hMrL hWC)
  have hdisc' : ∀ s, |s| ≤ Lx ^ B0 → ‖hpoly f1 i1 s‖ ≤ Lx ^ (-B) := by
    intro s hs
    rw [show hpoly f1 i1 s = hpoly (fun m => A0 E m * χ (m : ZMod r)) i1 s from rfl,
      hpoly_A0_eq E r χ i1 ψ hψ hcop s]
    have hi1le : (2 : ℝ) ^ i1 ≤ 2 ^ bsize β := pow_le_pow_right₀ (by norm_num) (by
      simp only [bsize, hi1]; omega)
    apply hdisc
    · exact one_le_pow₀ (by norm_num)
    · have : (2 : ℝ) ^ (i1 + 1) = 2 * 2 ^ i1 := by ring
      have : (1 : ℝ) ≤ 2 ^ i1 := one_le_pow₀ (by norm_num)
      linarith
    · have : (2 : ℝ) ^ (i1 + 1) = 2 * 2 ^ i1 := by ring
      linarith
    · exact hMr1
    · exact hMrL.trans hBC
    · calc |s + E.sigma₀| ≤ |s| + |E.sigma₀| := abs_add_le _ _
        _ ≤ Lx ^ B0 + Lx ^ C := add_le_add hs hσ0
        _ ≤ Lx ^ B := hBB0
  have hthr := hthree f1 f2 f3 f4 i1 i2 i3 i4 (Lx ^ C) (Lx ^ C * Wb) Y (Lx ^ B0) T1
    ((mass G gs)⁻¹ * Lx ^ (-A_s)) (Lx ^ (-B)) (K_l * Lx ^ (-A_l)) occ hLC (mul_nonneg hLC hWb0)
    (fun m _ => norm_cf1_le hE r χ m) (fun m _ => norm_cf3_le E x r χ m)
    (fun m _ => norm_cf4_le G hE Wr Wb hWb r u χ m) (Real.rpow_nonneg hLpos.le _) hT10
    (by have := Real.rpow_nonneg hLpos.le (-A_s); positivity)
    (by have := Real.rpow_nonneg hLpos.le (-A_l); positivity) hY0 hU1 hU2 hocc_card hoccY
    hoff hF2 hlong' hdisc'
  -- simplification of the bound
  have hx0 : 0 < x := by linarith
  have hlogx2 : Real.log (x ^ (2 : ℕ)) = 2 * Lx := by rw [Real.log_pow]; push_cast; rfl
  set S3 := i1 + i3 + i4 with hS3
  have h2S3 : (2 : ℝ) ^ S3 * P1 = 2 ^ bsize β := by
    rw [hP1, ← pow_add]; congr 1; simp only [bsize, hS3, hi1, hi2, hi3, hi4]; ring
  have hS3pos : (0 : ℝ) < 2 ^ S3 := by positivity
  have hT1S3 : 2 * T1 ≤ 2 ^ S3 := by
    have hexp : 0 < Real.exp (Lx ^ P.b) := Real.exp_pos _
    have h : 2 * T1 * (16 * Real.exp (Lx ^ P.b)) ≤ 2 ^ S3 * (16 * Real.exp (Lx ^ P.b)) := by
      calc 2 * T1 * (16 * Real.exp (Lx ^ P.b)) ≤ α * Y := hz2
        _ ≤ 16 * 2 ^ bsize β := hrel1.le
        _ = 16 * (2 ^ S3 * P1) := by rw [h2S3]
        _ ≤ 2 ^ S3 * (16 * Real.exp (Lx ^ P.b)) := by
          have := mul_le_mul_of_nonneg_left hP1hi (show (0 : ℝ) ≤ 16 * 2 ^ S3 by positivity)
          linarith
    exact le_of_mul_le_mul_right h (by positivity)
  have hbig : 16 * (2 : ℝ) ^ bsize β ≤ x ^ (2 : ℕ) := by linarith
  have hS3le : (2 : ℝ) ^ S3 ≤ 2 ^ bsize β := by
    rw [← h2S3]; exact le_mul_of_one_le_right hS3pos.le hP1ge1
  have hℓ3 : Real.log (2 * 2 ^ (S3 + 3)) ≤ 2 * Lx := by
    rw [← hlogx2]
    apply Real.log_le_log (by positivity)
    have : (2 : ℝ) * 2 ^ (S3 + 3) = 16 * 2 ^ S3 := by ring
    rw [this]; linarith
  have hℓ3' : 0 ≤ Real.log (2 * 2 ^ (S3 + 3)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ 2 ^ (S3 + 3) := one_le_pow₀ (by norm_num); linarith)
  have h14le : (2 : ℝ) ^ (i1 + i4) ≤ 2 ^ bsize β := by
    rw [hbs, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hP1ge1 hP2ge1)
  have hℓ2 : Real.log (2 * 2 ^ (i1 + i4 + 2)) ≤ 2 * Lx := by
    rw [← hlogx2]
    apply Real.log_le_log (by positivity)
    have : (2 : ℝ) * 2 ^ (i1 + i4 + 2) = 8 * 2 ^ (i1 + i4) := by ring
    rw [this]; linarith
  have hℓ2' : 0 ≤ Real.log (2 * 2 ^ (i1 + i4 + 2)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ 2 ^ (i1 + i4 + 2) := one_le_pow₀ (by norm_num); linarith)
  have hlY : Real.log (2 * Y) ≤ 2 * Lx := by
    rw [← hlogx2]; exact Real.log_le_log (by positivity) hz3'
  have hlY' : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have h2L : 0 ≤ 2 * Lx := by positivity
  refine hthr.trans ?_
  exact j3_simplify K3r c3r T1 Lx _ _ _ _ Y i1 i3 i4 hK3r.le hc3r hT10 h2L hT1S3 hℓ3 hℓ3' hℓ2 hℓ2'
    hlY hlY'

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.SmoothPartition
section
/-! A fixed smooth partition of unity on `[lo, hi]` whose pieces have supports
of ratio at most two, and the derivative bounds of the pieces of a cutoff
multiplied by `y`. -/

noncomputable section
open scoped BigOperators ContDiff
open Filter

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- Geometric partition points; `ptA lo 1 = lo`. -/
def ptA (lo : ℝ) (k : ℕ) : ℝ := 3 * lo / 4 * (4 / 3) ^ k

theorem ptA_pos {lo : ℝ} (hlo : 0 < lo) (k : ℕ) : 0 < ptA lo k := by unfold ptA; positivity

theorem ptA_succ (lo : ℝ) (k : ℕ) : ptA lo (k + 1) = 4 / 3 * ptA lo k := by
  unfold ptA; rw [pow_succ]; ring

theorem ptA_one (lo : ℝ) : ptA lo 1 = lo := by unfold ptA; ring

theorem ptA_lt_succ {lo : ℝ} (hlo : 0 < lo) (k : ℕ) : ptA lo k < ptA lo (k + 1) := by
  rw [ptA_succ]; have := ptA_pos hlo k; linarith

theorem ptA_mono {lo : ℝ} (hlo : 0 < lo) {k l : ℕ} (hkl : k ≤ l) : ptA lo k ≤ ptA lo l := by
  unfold ptA
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) hkl

theorem ptA_two_step (lo : ℝ) (k : ℕ) : ptA lo (k + 2) = 16 / 9 * ptA lo k := by
  rw [ptA_succ, ptA_succ]; ring

theorem ptA_two_step_le {lo : ℝ} (hlo : 0 < lo) (k : ℕ) : ptA lo (k + 2) ≤ 2 * ptA lo k := by
  rw [ptA_two_step]; have := ptA_pos hlo k; linarith

/-- The `k`th smooth step, from `0` at `ptA k` to `1` at `ptA (k+1)`. -/
def gstep (lo : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition ((y - ptA lo k) / (ptA lo (k + 1) - ptA lo k))

/-- The partition pieces. -/
def psi (lo : ℝ) (k : ℕ) (y : ℝ) : ℝ := gstep lo k y - gstep lo (k + 1) y

theorem gstep_zero {lo : ℝ} (hlo : 0 < lo) {k : ℕ} {y : ℝ} (hy : y ≤ ptA lo k) :
    gstep lo k y = 0 := by
  unfold gstep
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg (by linarith)
  linarith [ptA_lt_succ hlo k]

theorem gstep_one {lo : ℝ} (hlo : 0 < lo) {k : ℕ} {y : ℝ} (hy : ptA lo (k + 1) ≤ y) :
    gstep lo k y = 1 := by
  unfold gstep
  apply Real.smoothTransition.one_of_one_le
  have h := ptA_lt_succ hlo k
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem contDiff_gstep (lo : ℝ) (k : ℕ) : ContDiff ℝ ∞ (gstep lo k) := by
  unfold gstep
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const _)

theorem contDiff_psi (lo : ℝ) (k : ℕ) : ContDiff ℝ ∞ (psi lo k) :=
  (contDiff_gstep lo k).sub (contDiff_gstep lo (k + 1))

theorem psi_eq_zero {lo : ℝ} (hlo : 0 < lo) (k : ℕ) {y : ℝ}
    (hy : y ∉ Set.Icc (ptA lo k) (ptA lo (k + 2))) : psi lo k y = 0 := by
  unfold psi
  rcases not_and_or.mp hy with h | h
  · rw [not_le] at h
    rw [gstep_zero hlo h.le, gstep_zero hlo (h.le.trans (ptA_lt_succ hlo k).le), sub_zero]
  · rw [not_le] at h
    rw [gstep_one hlo (le_trans (ptA_lt_succ hlo (k + 1)).le h.le), gstep_one hlo h.le, sub_self]

theorem sum_psi (lo : ℝ) (n : ℕ) (y : ℝ) :
    ∑ k ∈ Finset.range n, psi lo k y = gstep lo 0 y - gstep lo n y := by
  unfold psi
  exact Finset.sum_range_sub' (fun k => gstep lo k y) n

theorem sum_psi_eq_one {lo hi : ℝ} (hlo : 0 < lo) (n : ℕ) (hn : hi ≤ ptA lo n) {y : ℝ}
    (hy : y ∈ Set.Icc lo hi) : ∑ k ∈ Finset.range n, psi lo k y = 1 := by
  rw [sum_psi, gstep_one hlo (by rw [zero_add, ptA_one]; exact hy.1),
    gstep_zero hlo (hy.2.trans hn), sub_zero]

theorem exists_ptA_ge {lo : ℝ} (hlo : 0 < lo) (hi : ℝ) : ∃ n : ℕ, hi ≤ ptA lo n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (hi / (3 * lo / 4)) (by norm_num : (1 : ℝ) < 4 / 3)
  refine ⟨n, ?_⟩
  unfold ptA
  have hc : 0 < 3 * lo / 4 := by positivity
  rw [div_lt_iff₀ hc] at hn
  linarith

/-- The weight `y ψ_k(y)` as a complex function. -/
def chiW (lo : ℝ) (k : ℕ) (y : ℝ) : ℂ := ((y * psi lo k y : ℝ) : ℂ)

theorem contDiff_chiW (lo : ℝ) (k : ℕ) : ContDiff ℝ ∞ (chiW lo k) := by
  unfold chiW
  exact Complex.ofRealCLM.contDiff.comp (contDiff_id.mul (contDiff_psi lo k))

theorem chiW_eq_zero {lo : ℝ} (hlo : 0 < lo) (k : ℕ) {y : ℝ}
    (hy : y ∉ Set.Icc (ptA lo k) (ptA lo (k + 2))) : chiW lo k y = 0 := by
  simp [chiW, psi_eq_zero hlo k hy]

theorem hasCompactSupport_chiW {lo : ℝ} (hlo : 0 < lo) (k : ℕ) : HasCompactSupport (chiW lo k) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := ptA lo k)
    (b := ptA lo (k + 2)))
  intro y hy
  by_contra h
  exact hy (chiW_eq_zero hlo k h)

theorem chiW_deriv_bound {lo : ℝ} (hlo : 0 < lo) (k j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖iteratedFDeriv ℝ j (chiW lo k) y‖ ≤ M := by
  have hc : Continuous (iteratedFDeriv ℝ j (chiW lo k)) :=
    (contDiff_chiW lo k).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support
    ((hasCompactSupport_chiW hlo k).iteratedFDeriv j)
  exact ⟨max M 0, le_max_right _ _, fun y => (hM y).trans (le_max_left _ _)⟩

/-- A fixed choice of the derivative bounds of `chiW`. -/
def chiBound (lo : ℝ) (k j : ℕ) : ℝ :=
  if h : 0 < lo then Classical.choose (chiW_deriv_bound h k j) else 0

theorem chiBound_spec {lo : ℝ} (hlo : 0 < lo) (k j : ℕ) :
    0 ≤ chiBound lo k j ∧ ∀ y, ‖iteratedFDeriv ℝ j (chiW lo k) y‖ ≤ chiBound lo k j := by
  unfold chiBound
  simp only [hlo, dite_true]
  exact Classical.choose_spec (chiW_deriv_bound hlo k j)

/-- Bounds of the pieces of the partitioned cutoff. -/
def pieceBounds (lo : ℝ) (bounds : ℕ → ℝ) (k j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * bounds i * chiBound lo k (j - i)

theorem pieceBounds_nonneg {lo : ℝ} (hlo : 0 < lo) {bounds : ℕ → ℝ} (hb : ∀ j, 0 ≤ bounds j)
    (k j : ℕ) : 0 ≤ pieceBounds lo bounds k j := by
  unfold pieceBounds
  apply Finset.sum_nonneg
  intro i _
  have := (chiBound_spec hlo k (j - i)).1
  have := hb i
  positivity

/-- The pieces `Ψ(y) y ψ_k(y)` satisfy the cutoff hypotheses on `[ptA k, ptA (k+2)]`. -/
theorem cutoff_piece {x C lo hi : ℝ} {Ψ : ℝ → ℂ} {bounds : ℕ → ℝ} (hlo : 0 < lo) (hC : 0 ≤ C)
    (hL : 1 ≤ L x) (hb : ∀ j, 0 ≤ bounds j) (hΨ : CutoffBound x C lo hi Ψ bounds) (k : ℕ) :
    CutoffBound x C (ptA lo k) (ptA lo (k + 2)) (fun y => Ψ y * chiW lo k y)
      (pieceBounds lo bounds k) := by
  obtain ⟨hsmooth, hsupp, hder⟩ := hΨ
  refine ⟨hsmooth.mul (contDiff_chiW lo k), ?_, ?_⟩
  · intro y hy
    by_contra h
    exact hy (by simp [chiW_eq_zero hlo k h])
  · intro j y
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_mul_le hsmooth (contDiff_chiW lo k) y
      (by exact_mod_cast le_top)).trans ?_
    unfold pieceBounds
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ‖iteratedFDeriv ℝ i Ψ y‖ ≤ bounds i * L x ^ (C * (i + 1)) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hder i y
    have h2 := (chiBound_spec hlo k (j - i)).2 y
    have hpow : L x ^ (C * (i + 1)) ≤ L x ^ (C * (j + 1)) := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      nlinarith
    have hLp : 0 ≤ L x ^ (C * (i + 1)) := Real.rpow_nonneg (by linarith) _
    have hcb := (chiBound_spec hlo k (j - i)).1
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i Ψ y‖ * ‖iteratedFDeriv ℝ (j - i) (chiW lo k) y‖
        ≤ (j.choose i : ℝ) * (bounds i * L x ^ (C * (i + 1))) * chiBound lo k (j - i) := by
          have := hb i
          gcongr
      _ ≤ (j.choose i : ℝ) * (bounds i * L x ^ (C * (j + 1))) * chiBound lo k (j - i) := by
          gcongr
          exact hb i
      _ = (j.choose i : ℝ) * bounds i * chiBound lo k (j - i) * L x ^ (C * (j + 1)) := by ring

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.ErrorBound
section
/-! The square-multiple error of small-mark removal (paper §4): the endpoint
square sum over multiples of `p_s^2`, summed over the removed group. -/

noncomputable section
open scoped BigOperators
open Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic

theorem sum_biUnion_le_of_nonneg {ι : Type*} (s : Finset ι) (t : ι → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) : ∑ n ∈ s.biUnion t, f n ≤ ∑ i ∈ s, ∑ n ∈ t i, f n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ n ∈ t i ∩ s.biUnion t, f n := Finset.sum_nonneg fun n _ => hf n
    linarith

/-- The number of distinct primes of a finite set dividing `n`. -/
theorem card_primes_dvd_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (n : ℕ) (hn : 1 ≤ n)
    (hdvd : ∀ p ∈ T, p ∣ n) : (T.card : ℝ) ≤ Real.log n / Real.log 2 := by
  have hsub : T ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨hT p hp, hdvd p hp, by omega⟩
  have hprod : ∏ p ∈ T, p ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
  have hpow : 2 ^ T.card ≤ ∏ p ∈ T, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (hT p hp).two_le)
  have hle : 2 ^ T.card ≤ n := hpow.trans (Nat.le_of_dvd (by omega) hprod)
  have hleR : (2 : ℝ) ^ T.card ≤ n := by exact_mod_cast hle
  have hlog := Real.log_le_log (by positivity) hleR
  rw [Real.log_pow] at hlog
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  exact hlog

/-- Covering a size range by dyadic intervals. -/
theorem exists_dyadic_index (lo Y : ℝ) (hlo : 0 < lo) (hY : 0 < Y) (J0 : ℕ) (hi : ℝ)
    (hJ : hi ≤ lo * 2 ^ J0) (n : ℕ) (hn1 : lo * Y ≤ n) (hn2 : (n : ℝ) ≤ hi * Y) :
    ∃ j ∈ Finset.range (J0 + 1), n ∈ Finset.Icc ⌈lo * Y * 2 ^ j⌉₊ ⌊2 * (lo * Y * 2 ^ j)⌋₊ := by
  have hX : 0 < lo * Y := by positivity
  set z := (n : ℝ) / (lo * Y) with hz
  have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ hX]; linarith
  set j := Nat.log 2 ⌊z⌋₊ with hj
  have hf1 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz1)
  have hjlo : 2 ^ j ≤ ⌊z⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hjhi : ⌊z⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hjloR : (2 : ℝ) ^ j ≤ z := by
    have : ((2 ^ j : ℕ) : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hjlo
    push_cast at this
    exact this.trans (Nat.floor_le (by linarith))
  have hjhiR : z < (2 : ℝ) ^ (j + 1) := by
    have : (⌊z⌋₊ + 1 : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hjhi
    push_cast at this
    linarith [Nat.lt_floor_add_one z]
  refine ⟨j, ?_, ?_⟩
  · apply Finset.mem_range.mpr
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : (2 : ℝ) ^ (J0 + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hcon
    have h2 : z ≤ hi / lo := by
      rw [hz, div_le_div_iff₀ hX hlo]; nlinarith
    have h3 : hi / lo ≤ 2 ^ J0 := by rw [div_le_iff₀ hlo]; linarith
    have : (2 : ℝ) ^ (J0 + 1) = 2 * 2 ^ J0 := by ring
    have h4 : (0 : ℝ) < 2 ^ J0 := by positivity
    linarith
  · apply Finset.mem_Icc.mpr
    constructor
    · apply Nat.ceil_le.mpr
      have := hjloR
      rw [hz, le_div_iff₀ hX] at this
      linarith
    · apply Nat.le_floor
      have := hjhiR.le
      rw [hz, div_le_iff₀ hX] at this
      have e : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
      rw [e] at this
      linarith

/-- The endpoint square sum over all multiples of squares of the removed primes. -/
theorem bad_endpoint_sum :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
      ∀ (G : PrimeGroups) (x C τ η lo hi Y : ℝ) (E : Endpoint) (J0 : ℕ) (Pset : Finset ℕ),
        1 ≤ L x → EndpointBound x C τ η E → 0 < lo → 0 < Y → hi ≤ lo * 2 ^ J0 →
        (∀ p ∈ Pset, p.Prime ∧ p ∈ Finset.univ.biUnion G.primes ∧ ((p ^ 2 : ℕ) : ℝ) ≤ lo * Y) →
        (∑ n ∈ (Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊).filter (fun n => ∃ p ∈ Pset, p ^ 2 ∣ n),
          ‖endpoint G x E n‖ ^ 2) ≤
          (J0 + 1) * K * (lo * Y * 2 ^ J0) * L x ^ (4 * C) *
            Real.log (4 * (lo * Y * 2 ^ J0)) ^ c * ∑ p ∈ Pset, 1 / ((p : ℝ) ^ 2) := by
  obtain ⟨c, K, hc, hK, hmult⟩ := P5Core.endpoint_square_sum_multiples
  refine ⟨c, K, hc, hK, ?_⟩
  intro G x C τ η lo hi Y E J0 Pset hL hE hlo hY hJ hP
  set S := Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊ with hS
  set X : ℕ → ℝ := fun j => lo * Y * 2 ^ j with hXdef
  set Xs := lo * Y * 2 ^ J0 with hXs
  have hX0 : 0 < lo * Y := by positivity
  have hLpos : 0 < L x := by linarith
  have hf : ∀ n, 0 ≤ ‖endpoint G x E n‖ ^ 2 := fun n => by positivity
  -- union bound over the removed primes
  have hsub : S.filter (fun n => ∃ p ∈ Pset, p ^ 2 ∣ n) ⊆
      Pset.biUnion (fun p => S.filter (fun n => p ^ 2 ∣ n)) := by
    intro n hn
    obtain ⟨hnS, p, hp, hpn⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hnS, hpn⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)).trans ?_
  refine (sum_biUnion_le_of_nonneg _ _ _ hf).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpprime, hpG, hpsq⟩ := hP p hp
  set D := p ^ 2 with hD
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ hpprime.pos
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDprime : D.primeFactors ⊆ Finset.univ.biUnion G.primes := by
    rw [hD, Nat.primeFactors_pow _ (by norm_num), Nat.Prime.primeFactors hpprime]
    intro q hq; rw [Finset.mem_singleton.mp hq]; exact hpG
  -- dyadic cover of the size range
  have hcover : S.filter (fun n => D ∣ n) ⊆ (Finset.range (J0 + 1)).biUnion
      (fun j => (Finset.Icc ⌈X j⌉₊ ⌊2 * X j⌋₊).filter (fun n => D ∣ n)) := by
    intro n hn
    obtain ⟨hnS, hDn⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnS
    have hn1 : lo * Y ≤ n := Nat.ceil_le.mp h1
    have hn0 : n ≠ 0 := by
      intro h; rw [h] at hn1; push_cast at hn1; linarith
    have hn2 : (n : ℝ) ≤ hi * Y := (Nat.le_floor_iff' hn0).mp h2
    obtain ⟨j, hj, hnj⟩ := exists_dyadic_index lo Y hlo hY J0 hi hJ n hn1 hn2
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hnj, hDn⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun n _ _ => hf n)).trans ?_
  refine (sum_biUnion_le_of_nonneg _ _ _ hf).trans ?_
  have hpiece : ∀ j ∈ Finset.range (J0 + 1),
      ∑ n ∈ (Finset.Icc ⌈X j⌉₊ ⌊2 * X j⌋₊).filter (fun n => D ∣ n), ‖endpoint G x E n‖ ^ 2 ≤
        K * Xs * L x ^ (4 * C) * Real.log (4 * Xs) ^ c * (1 / ((p : ℝ) ^ 2)) := by
    intro j hj
    have hjle : j ≤ J0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hXj : lo * Y ≤ X j := by
      simp only [hXdef]; exact le_mul_of_one_le_right hX0.le (one_le_pow₀ (by norm_num))
    have hXjs : X j ≤ Xs := by
      simp only [hXdef, hXs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hjle) hX0.le
    have hDX : (D : ℝ) ≤ X j := by
      have : ((D : ℕ) : ℝ) = ((p ^ 2 : ℕ) : ℝ) := rfl
      linarith
    have h := hmult G x C τ η (X j) E D hL hE hD1 hDX hDprime
    refine h.trans ?_
    have hXjpos : 0 < X j := lt_of_lt_of_le hX0 hXj
    have hDpos : (0 : ℝ) < D := by linarith
    have hlogpos : 0 ≤ Real.log (4 * X j / D) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hDpos]; linarith
    have hlog : Real.log (4 * X j / D) ≤ Real.log (4 * Xs) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hDpos]; nlinarith
    have hpow : Real.log (4 * X j / D) ^ c ≤ Real.log (4 * Xs) ^ c :=
      Real.rpow_le_rpow hlogpos hlog hc
    have hDp : (D : ℝ) = (p : ℝ) ^ 2 := by rw [hD]; push_cast; ring
    have hLc : 0 ≤ L x ^ (4 * C) := Real.rpow_nonneg hLpos.le _
    calc K * (X j / D) * L x ^ (4 * C) * Real.log (4 * X j / D) ^ c
        ≤ K * (Xs / D) * L x ^ (4 * C) * Real.log (4 * Xs) ^ c := by
          gcongr
      _ = K * Xs * L x ^ (4 * C) * Real.log (4 * Xs) ^ c * (1 / ((p : ℝ) ^ 2)) := by
          rw [hDp]; ring
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring_nf
  rfl

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.PiecewiseIdentity
section
/-! The coefficientwise decomposition of the marked endpoint energy coefficient
into smooth pieces and characters, plus the square-multiple error. -/

noncomputable section
open scoped BigOperators
open Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- A smooth piece of the expanded coefficient. -/
def bpiece (G : PrimeGroups) (x Y v lo : ℝ) (E : Endpoint) (Ψ : ℝ → ℂ) (gs : Fin G.size)
    (Wr : ℕ → ℂ) (r : ℕ) (u : ℤ) (N : ℕ) (i : ℕ) (χ : DirichletCharacter ℂ r) (n : ℕ) : ℂ :=
  (Ψ (n / Y) * (psi lo i (n / Y) : ℂ)) * mellin n v *
    quad (cf1 E r χ) (cf2 G gs r χ) (cf3 E x r χ) (cf4 G E Wr r u χ) N n

/-- The square-multiple error. -/
def epsf (P : Geometry) (G : PrimeGroups) (x Y v : ℝ) (E : Endpoint) (t : Fin G.size → ℕ)
    (b : Tuple G t → ℂ) (Ψ : ℝ → ℂ) (gs : Fin G.size) (Wr : ℕ → ℂ) (r : ℕ) (u : ℤ) (n : ℕ) : ℂ :=
  Ψ (n / Y) * mellin n v * e (u * n / r) * endpoint G x E n *
    (weightedMarks G P.q t b n - Wtil G gs Wr n)

theorem pointwise_decomposition (P : Geometry) (G : PrimeGroups) (x Y v lo hi : ℝ) (E : Endpoint)
    (t : Fin G.size → ℕ) (b : Tuple G t → ℂ) (Ψ : ℝ → ℂ) (gs : Fin G.size) (Wr : ℕ → ℂ)
    (r : ℕ) (u : ℤ) (kk : ℕ) (hr : 1 ≤ r) (hlo : 0 < lo) (hY : 0 < Y)
    (hkk : hi ≤ ptA lo kk) (hsupp : Function.support Ψ ⊆ Set.Icc lo hi)
    (hfree : ∀ m, rough (W x) m → S56Core.GroupFree G m)
    (hαrough : ∀ m, E.alpha m ≠ 0 → rough (W x) m)
    (hinv : ∀ e k, S56Core.GroupFree G e → Wr (e * k) = Wr k)
    (hcop : ∀ m s p, A0 E m * S0 G gs s * P0 E x p ≠ 0 → Nat.Coprime (m * s * p) r)
    (n : ℕ) (hn : n ∈ Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊) :
    P5Core.markedEnergyCoefficient P G x Y v E t b Ψ n * e ((u : ℝ) / r * n) =
      ∑ p : Fin kk × DirichletCharacter ℂ r,
          bpiece G x Y v lo E Ψ gs Wr r u ⌊hi * Y⌋₊ p.1 p.2 n +
        epsf P G x Y v E t b Ψ gs Wr r u n := by
  set N := ⌊hi * Y⌋₊ with hN
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hnpos : 1 ≤ n := by
    have : (0 : ℝ) < lo * Y := by positivity
    have : 0 < ⌈lo * Y⌉₊ := Nat.ceil_pos.mpr this
    omega
  have he : e ((u : ℝ) / r * n) = e (u * n / r) := by congr 1; ring
  have hquad := endpoint_mul_Wtil_eq_quad G gs x E Wr hfree hαrough hinv N n hnpos hn2
  have hchar := e_mul_quad r hr u (A0 E) (S0 G gs) (P0 E x)
    (fun k => E.residual (groupFreePart G k) * Wr k) N n hcop
  -- the partition of unity
  have hpsi : Ψ (n / Y) = ∑ i ∈ Finset.range kk, Ψ (n / Y) * (psi lo i (n / Y) : ℂ) := by
    by_cases hΨ : Ψ (n / Y) = 0
    · simp [hΨ]
    · have hmem := hsupp hΨ
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_psi_eq_one hlo kk hkk hmem]
      simp
  unfold P5Core.markedEnergyCoefficient epsf
  rw [he]
  have hsplit : Ψ (n / Y) * mellin n v * endpoint G x E n * weightedMarks G P.q t b n *
      e (u * n / r) = Ψ (n / Y) * mellin n v * (e (u * n / r) * (endpoint G x E n *
        Wtil G gs Wr n)) + Ψ (n / Y) * mellin n v * e (u * n / r) * endpoint G x E n *
        (weightedMarks G P.q t b n - Wtil G gs Wr n) := by ring
  rw [hsplit]
  congr 1
  rw [hquad, hchar, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  simp only [bpiece]
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => Ψ (n / Y) * (psi lo i (n / Y) : ℂ)) kk, ← hpsi]
  rfl

theorem epsf_eq_zero_of_good (P : Geometry) (G : PrimeGroups) (x Y v : ℝ) (E : Endpoint)
    (t : Fin G.size → ℕ) (b : Tuple G t → ℂ) (Ψ : ℝ → ℂ) (gs : Fin G.size) (ls : Fin (t gs))
    (r : ℕ) (u : ℤ) (hgs : gs ∈ G.small)
    (hb : ∀ z z' : Tuple G t, (∀ g, g ∈ G.big → z g = z' g) → b z = b z')
    (hmass : 0 < mass G gs) (n : ℕ) (hgood : ∀ p ∈ G.primes gs, ¬ p ^ 2 ∣ n) :
    epsf P G x Y v E t b Ψ gs (Wres G t gs ls P.q b) r u n = 0 := by
  unfold epsf
  rw [weightedMarks_eq_Wtil ls hgs P.q P.damping.1 b hb hmass n hgood, sub_self, mul_zero]

theorem norm_Wtil_le (G : PrimeGroups) (gs : Fin G.size) (Wr : ℕ → ℂ) (Wb : ℝ)
    (hWb : ∀ k, ‖Wr k‖ ≤ Wb) (hmass : 0 < mass G gs) (n : ℕ) :
    ‖Wtil G gs Wr n‖ ≤ ((G.primes gs).filter (fun p => p ∣ n)).card * ((mass G gs)⁻¹ * Wb) := by
  unfold Wtil
  have hWb0 : 0 ≤ Wb := (norm_nonneg _).trans (hWb 0)
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p : Label G gs, ‖if p.val ∣ n then ((mass G gs)⁻¹ : ℝ) * Wr (n / p.val) else 0‖ ≤
      if p.val ∣ n then (mass G gs)⁻¹ * Wb else 0 := by
    intro p
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmass)]
      exact mul_le_mul_of_nonneg_left (hWb _) (inv_nonneg.mpr hmass.le)
    · simp
  refine (Finset.sum_le_sum fun p _ => hterm p).trans (le_of_eq ?_)
  rw [Finset.sum_coe_sort (G.primes gs) (fun p => if p ∣ n then (mass G gs)⁻¹ * Wb else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem norm_quad_le (f1 f2 f3 f4 : ℕ → ℂ) (B1 B2 B3 B4 : ℝ) (h1 : ∀ m, ‖f1 m‖ ≤ B1)
    (h2 : ∀ m, ‖f2 m‖ ≤ B2) (h3 : ∀ m, ‖f3 m‖ ≤ B3) (h4 : ∀ m, ‖f4 m‖ ≤ B4) (N n : ℕ)
    (hn : 1 ≤ n) :
    ‖quad f1 f2 f3 f4 N n‖ ≤ (n.divisors.card : ℝ) ^ 3 * (B1 * B2 * B3 * B4) := by
  rw [quad_eq_sum_icc4, ← Finset.sum_filter]
  have hB : ∀ z : Q4, ‖f1 z.1 * f2 z.2.1 * f3 z.2.2.1 * f4 z.2.2.2‖ ≤ B1 * B2 * B3 * B4 := by
    intro z
    rw [norm_mul, norm_mul, norm_mul]
    have b1 : 0 ≤ B1 := (norm_nonneg _).trans (h1 0)
    have b2 : 0 ≤ B2 := (norm_nonneg _).trans (h2 0)
    have b3 : 0 ≤ B3 := (norm_nonneg _).trans (h3 0)
    gcongr
    · exact h1 _
    · exact h2 _
    · exact h3 _
    · exact h4 _
  have hB0 : 0 ≤ B1 * B2 * B3 * B4 := (norm_nonneg _).trans (hB (0, 0, 0, 0))
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => hB z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hB0
  have hcard : ((icc4 N).filter (fun z => prod4 z = n)).card ≤ n.divisors.card ^ 3 := by
    have hinj : Set.InjOn (fun z : Q4 => (z.1, z.2.1, z.2.2.1))
        ((icc4 N).filter (fun z => prod4 z = n) : Set Q4) := by
      intro z hz z' hz' heq
      simp only [Finset.coe_filter, Set.mem_setOf_eq, icc4, Finset.mem_product,
        Finset.mem_Icc] at hz hz'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2, e3⟩ := heq
      have hp := hz.2; have hp' := hz'.2
      unfold prod4 at hp hp'
      have hpos : 0 < z.1 * z.2.1 * z.2.2.1 := by
        have := hz.1.1.1; have := hz.1.2.1.1; have := hz.1.2.2.1.1; positivity
      have e4 : z.2.2.2 = z'.2.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hpos
        rw [← e1, ← e2, ← e3] at hp'
        rw [hp, hp']
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
    have hmaps : ∀ z ∈ (icc4 N).filter (fun z => prod4 z = n),
        (z.1, z.2.1, z.2.2.1) ∈ n.divisors ×ˢ n.divisors ×ˢ n.divisors := by
      intro z hz
      simp only [Finset.mem_filter] at hz
      have hp := hz.2
      unfold prod4 at hp
      simp only [Finset.mem_product, Nat.mem_divisors]
      refine ⟨⟨⟨z.2.1 * z.2.2.1 * z.2.2.2, by rw [← hp]; ring⟩, by omega⟩,
        ⟨⟨z.1 * z.2.2.1 * z.2.2.2, by rw [← hp]; ring⟩, by omega⟩,
        ⟨⟨z.1 * z.2.1 * z.2.2.2, by rw [← hp]; ring⟩, by omega⟩⟩
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa [Finset.card_product, pow_succ, mul_assoc] using this
  exact_mod_cast hcard

end Erdos821.P5Marked

end
end
