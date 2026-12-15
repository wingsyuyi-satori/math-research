module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU013
public import XU019
public import XU067
public import XU073
public import XU074
public import XU075
public import XUCommon

@[expose] public section

-- Source module Erdos821.P5Energy.Schur
section
/-! Schur bound for the weighted `u`-energy of the log-coordinate amplitude transform:
expanding the square, Fubini, the Mellin kernel decay and AM–GM. No Plancherel or
Minkowski inequality in `u` is needed. -/

noncomputable section
open scoped BigOperators ContDiff FourierTransform ComplexConjugate
open MeasureTheory

namespace Erdos821.P5Energy
open Blueprint.Analytic

theorem inv_scale_le_omega (h : ℝ) (N : ℕ) (x : ℝ) :
    ((1 + |h * x / (2 * Real.pi)|) ^ N)⁻¹ ≤ (2 * Real.pi) ^ N * omega h N x := by
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hscale : (1 + |h * x|) ^ N ≤ (2 * Real.pi) ^ N * (1 + |h * x / (2 * Real.pi)|) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : |h * x| = 2 * Real.pi * |h * x / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      field_simp
    rw [this]
    nlinarith [abs_nonneg (h * x / (2 * Real.pi))]
  unfold omega
  have hp1 : 0 < (1 + |h * x|) ^ N := by positivity
  have hp2 : 0 < (1 + |h * x / (2 * Real.pi)|) ^ N := by positivity
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hp2, div_mul_eq_mul_div, le_div_iff₀ hp1]
  linarith

theorem ampE_le_omega (N : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ h t u : ℝ, u ≤ 2 →
    ‖ampE h t u‖ ≤ B * omega h N t := by
  obtain ⟨B, hB, hamp⟩ := amp_iter_bound_le_two N
  refine ⟨B * (2 * Real.pi) ^ N, by positivity, ?_⟩
  intro h t u hu
  have h0 := hamp 0 (by norm_num) (h * t / (2 * Real.pi)) u hu
  rw [norm_iteratedFDeriv_zero] at h0
  rw [ampE, norm_mul, norm_phase, mul_one]
  refine h0.trans ?_
  rw [div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (inv_scale_le_omega h N t) hB.le

theorem logCompactWeight_integrable : Integrable logCompactWeight :=
  logCompactWeight_contDiff.continuous.integrable_of_hasCompactSupport
    logCompactWeight_hasCompactSupport

theorem logCutoff_nonneg (u : ℝ) : 0 ≤ logCutoff u := logCutoffBump.nonneg

/-- Integrand of the log-coordinate amplitude transform. -/
def EE (h : ℝ) (P : ℝ → ℂ) (u t : ℝ) : ℂ := ampE h t u * P t

/-- Weighted density in the Schur bound. -/
def FF (h : ℝ) (N : ℕ) (P : ℝ → ℂ) (t : ℝ) : ℝ := omega h N t ^ 2 * ‖P t‖ ^ 2

/-- The weighted energy bound in log coordinates. -/
theorem weighted_energy_bound (N : ℕ) (hN : 2 ≤ N) : ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℝ), 0 < h → ∀ (P : ℝ → ℂ) (S : ℝ), Continuous P → (∀ t, ‖P t‖ ≤ S) →
      (∫ u : ℝ, logCutoff u * Real.exp (-u) * ‖∫ t : ℝ, ampE h t u * P t‖ ^ 2) ≤
        C * ∫ t : ℝ, omega h N t * ‖P t‖ ^ 2 := by
  obtain ⟨Cm, hCm, hM⟩ := Mker_bound N
  obtain ⟨B, hB, hamp⟩ := ampE_le_omega N
  refine ⟨Cm * Real.pi, by positivity, ?_⟩
  intro h hh P S hP hS
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  set w := logCompactWeight with hw_def
  set E : ℝ → ℝ → ℂ := EE h P with hE_def
  set I : ℝ → ℂ := fun u => ∫ t, E u t with hI_def
  set F : ℝ → ℝ := FF h N P with hF_def
  have homega := integrable_omega hh.ne' hN
  -- continuity facts
  have hKc : Continuous localKernelFourier := localKernelFourier_contDiff.continuous
  have hwc : Continuous w := logCompactWeight_contDiff.continuous
  have hEc : Continuous (fun q : ℝ × ℝ => E q.1 q.2) := by
    simp only [E, EE, ampE, amp, phase]
    fun_prop
  have hFc : Continuous F := by
    simp only [F, FF]
    exact ((continuous_omega h N).pow 2).mul (hP.norm.pow 2)
  -- pointwise bound on E on the support of the weight
  have hEb : ∀ u t, w u ≠ 0 → ‖E u t‖ ≤ B * omega h N t * S := by
    intro u t hu
    have hu2 : u ≤ 2 := (logCompactWeight_support_subset (Function.mem_support.mpr hu)).2
    simp only [E, EE, norm_mul]
    exact mul_le_mul (hamp h t u hu2) (hS t) (norm_nonneg _)
      (mul_nonneg hB.le (omega_nonneg _ _ _))
  -- Step 1: the real energy as a complex integral
  have hkey : ∀ u, ((logCutoff u * Real.exp (-u) * ‖I u‖ ^ 2 : ℝ) : ℂ) =
      w u * (I u * conj (I u)) := by
    intro u
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [w, logCompactWeight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
  -- Step 2: the square as a double integral
  have hsq : ∀ u, I u * conj (I u) = ∫ p : ℝ × ℝ, E u p.1 * conj (E u p.2) := by
    intro u
    simp only [I]
    rw [← integral_conj, Measure.volume_eq_prod]
    exact (integral_prod_mul (E u) (fun t => conj (E u t))).symm
  -- Step 3: Fubini
  let f3 : ℝ → ℝ × ℝ → ℂ := fun u p => w u * (E u p.1 * conj (E u p.2))
  have hint3 : Integrable (Function.uncurry f3) (volume.prod volume) := by
    have hmaj : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        ‖w q.1‖ * ((B * S) ^ 2 * (omega h N q.2.1 * omega h N q.2.2))) (volume.prod volume) := by
      refine logCompactWeight_integrable.norm.mul_prod
        (g := fun p : ℝ × ℝ => (B * S) ^ 2 * (omega h N p.1 * omega h N p.2)) ?_
      rw [Measure.volume_eq_prod]
      exact (homega.mul_prod homega).const_mul _
    refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · apply Continuous.aestronglyMeasurable
      simp only [f3]
      have h1 : Continuous (fun q : ℝ × (ℝ × ℝ) => E q.1 q.2.1) :=
        hEc.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1)) (by fun_prop)
      have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) => E q.1 q.2.2) :=
        hEc.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.2)) (by fun_prop)
      exact (hwc.comp continuous_fst).mul (h1.mul (Complex.continuous_conj.comp h2))
    · simp only [Function.uncurry, f3, norm_mul, Complex.norm_conj]
      by_cases hw0 : w q.1 = 0
      · rw [hw0, norm_zero, zero_mul, zero_mul]
      · have e1 := hEb q.1 q.2.1 hw0
        have e2 := hEb q.1 q.2.2 hw0
        have : ‖E q.1 q.2.1‖ * ‖E q.1 q.2.2‖ ≤
            (B * S) ^ 2 * (omega h N q.2.1 * omega h N q.2.2) := by
          calc ‖E q.1 q.2.1‖ * ‖E q.1 q.2.2‖ ≤
              (B * omega h N q.2.1 * S) * (B * omega h N q.2.2 * S) :=
                mul_le_mul e1 e2 (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hB.le (omega_nonneg _ _ _)) hS0)
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  -- Step 4: the inner integral is the Mellin kernel
  have hinner : ∀ p : ℝ × ℝ, ∫ u, f3 u p = P p.1 * conj (P p.2) * Mker h p.1 p.2 := by
    intro p
    rw [Mker, ← integral_const_mul]
    congr 1
    funext u
    simp only [f3, E, EE, map_mul]
    ring
  have hJ : ((∫ u : ℝ, logCutoff u * Real.exp (-u) * ‖I u‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, P p.1 * conj (P p.2) * Mker h p.1 p.2 := by
    rw [← integral_complex_ofReal]
    simp_rw [hkey, hsq]
    calc (∫ u, w u * ∫ p : ℝ × ℝ, E u p.1 * conj (E u p.2)) = ∫ u, ∫ p, f3 u p := by
          congr 1; funext u; rw [← integral_const_mul]
      _ = ∫ p, ∫ u, f3 u p := by
          exact integral_integral_swap hint3
      _ = _ := by congr 1; funext p; exact hinner p
  -- Step 5: Schur majorant
  have hFint : Integrable F := by
    refine (homega.const_mul (S ^ 2)).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [F, FF]
    have ho := omega_nonneg h N t
    have ho1 := omega_le_one h N t
    have hPt : ‖P t‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hS t) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc omega h N t ^ 2 * ‖P t‖ ^ 2 ≤ omega h N t * S ^ 2 := by
          apply mul_le_mul _ hPt (by positivity) ho
          nlinarith
      _ = S ^ 2 * omega h N t := by ring
  let G1 : ℝ × ℝ → ℝ := fun p => F p.1 * kern (p.1 - p.2)
  let G2 : ℝ × ℝ → ℝ := fun p => F p.2 * kern (p.1 - p.2)
  have hG1int : Integrable G1 (volume.prod volume) := by
    rw [integrable_prod_iff]
    · constructor
      · exact Filter.Eventually.of_forall fun t =>
          (integrable_kern.comp_sub_left t).const_mul (F t)
      · have : (fun t => ∫ t', ‖G1 (t, t')‖) = fun t => F t * Real.pi := by
          funext t
          simp only [G1]
          have hF0 : 0 ≤ F t := by simp only [F, FF]; positivity
          simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hF0 (kern_nonneg _))]
          rw [integral_const_mul, integral_kern_sub]
        rw [this]
        exact hFint.mul_const _
    · exact (hFc.comp continuous_fst |>.mul (continuous_kern.comp (by fun_prop))).aestronglyMeasurable
  have hG2eq : G2 = G1 ∘ Prod.swap := by
    funext p
    simp only [G1, G2, Function.comp, Prod.fst_swap, Prod.snd_swap, kern]
    congr 2
    ring
  have hG2int : Integrable G2 (volume.prod volume) := by
    rw [hG2eq]; exact hG1int.swap
  have hG1 : ∫ p, G1 p ∂(volume.prod volume) = Real.pi * ∫ t, F t := by
    rw [integral_prod G1 hG1int]
    simp only [G1]
    simp_rw [integral_const_mul, integral_kern_sub]
    rw [integral_mul_const]; ring
  have hG2 : ∫ p, G2 p ∂(volume.prod volume) = Real.pi * ∫ t, F t := by
    rw [hG2eq, ← hG1]
    exact integral_prod_swap G1
  have hpt : ∀ p : ℝ × ℝ, ‖P p.1 * conj (P p.2) * Mker h p.1 p.2‖ ≤
      Cm / 2 * (G1 p + G2 p) := by
    intro p
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hMp := hM h p.1 p.2
    have hk := kern_nonneg (p.1 - p.2)
    have ha := mul_nonneg (norm_nonneg (P p.1)) (omega_nonneg h N p.1)
    have hb := mul_nonneg (norm_nonneg (P p.2)) (omega_nonneg h N p.2)
    have hamgm : (‖P p.1‖ * omega h N p.1) * (‖P p.2‖ * omega h N p.2) ≤
        ((‖P p.1‖ * omega h N p.1) ^ 2 + (‖P p.2‖ * omega h N p.2) ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖P p.1‖ * omega h N p.1 - ‖P p.2‖ * omega h N p.2)]
    calc ‖P p.1‖ * ‖P p.2‖ * ‖Mker h p.1 p.2‖ ≤
        ‖P p.1‖ * ‖P p.2‖ * (Cm * (omega h N p.1 * omega h N p.2) * kern (p.1 - p.2)) :=
          mul_le_mul_of_nonneg_left hMp (by positivity)
      _ = Cm * kern (p.1 - p.2) *
          ((‖P p.1‖ * omega h N p.1) * (‖P p.2‖ * omega h N p.2)) := by ring
      _ ≤ Cm * kern (p.1 - p.2) *
          (((‖P p.1‖ * omega h N p.1) ^ 2 + (‖P p.2‖ * omega h N p.2) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = Cm / 2 * (G1 p + G2 p) := by simp only [G1, G2, F, FF]; ring
  have hnorm : ‖∫ p : ℝ × ℝ, P p.1 * conj (P p.2) * Mker h p.1 p.2‖ ≤
      Cm * Real.pi * ∫ t, F t := by
    rw [Measure.volume_eq_prod]
    refine (norm_integral_le_of_norm_le ((hG1int.add hG2int).const_mul (Cm / 2))
      (Filter.Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_const_mul]
    change Cm / 2 * ∫ a, (G1 a + G2 a) ∂(volume.prod volume) = _
    rw [integral_add hG1int hG2int, hG1, hG2]
    ring
  -- Step 6: conclude
  have hJle : (∫ u : ℝ, logCutoff u * Real.exp (-u) * ‖I u‖ ^ 2) ≤ Cm * Real.pi * ∫ t, F t := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hJ]
    exact hnorm
  have hFle : ∫ t, F t ≤ ∫ t, omega h N t * ‖P t‖ ^ 2 := by
    apply integral_mono hFint
    · refine (homega.const_mul (S ^ 2)).mono'
        ((continuous_omega h N).mul (hP.norm.pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      have ho := omega_nonneg h N t
      have hPt : ‖P t‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hS t) 2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith
    · intro t
      simp only [F, FF]
      have ho := omega_nonneg h N t
      have ho1 := omega_le_one h N t
      have : omega h N t ^ 2 ≤ omega h N t := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
  exact hJle.trans (mul_le_mul_of_nonneg_left hFle (by positivity))

end Erdos821.P5Energy

end
end

-- Source module Erdos821.P5Energy.ErrorStep
section
/-! Replacing the additive kernel `K((n-v)/H)` by the dilation kernel `K(v log(n/v)/H)`
on the range `Y/2 ≤ v ≤ 5Y/2`: support, Lipschitz error, counting and integration. -/

noncomputable section
open scoped BigOperators ContDiff
open MeasureTheory

namespace Erdos821.P5Energy
open Blueprint.Analytic

theorem kernelRadius_lt : 1 / (8 * Real.pi) < 1 / 4 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]

theorem localKernel_eq_zero_of_far (x : ℝ) (hx : 1 / 4 ≤ |x|) : localKernel x = 0 :=
  localKernel_eq_zero_of_radius x (kernelRadius_lt.le.trans hx)

theorem localKernel_continuous : Continuous localKernel := localKernel_contDiff.continuous

theorem localKernel_lipschitz : ∃ L : NNReal, LipschitzWith L localKernel :=
  ContDiff.lipschitzWith_of_hasCompactSupport localKernel_hasCompactSupport localKernel_contDiff
    (by simp)

/-- Both kernels vanish when `|n - v| > H` on the working range. -/
theorem kernels_vanish_far {Y H n v : ℝ} (hY : 0 < Y) (hH : 0 < H) (hHY : H ≤ Y / 10)
    (hv1 : Y / 2 ≤ v) (hn1 : Y ≤ n) (hn2 : n ≤ 2 * Y) (hfar : H < |n - v|) :
    localKernel ((n - v) / H) = 0 ∧ localKernel (v * Real.log (n / v) / H) = 0 := by
  have hv : 0 < v := by linarith
  have hn : 0 < n := by linarith
  constructor
  · apply localKernel_eq_zero_of_far
    rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
    linarith
  · apply localKernel_eq_zero_of_far
    rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
    rcases lt_abs.mp hfar with h | h
    · have hlog : 1 - (n / v)⁻¹ ≤ Real.log (n / v) :=
        Real.one_sub_inv_le_log_of_pos (div_pos hn hv)
      have hinv : 1 - (n / v)⁻¹ = (n - v) / n := by field_simp
      rw [hinv] at hlog
      have h1 : v * ((n - v) / n) ≤ v * Real.log (n / v) := mul_le_mul_of_nonneg_left hlog hv.le
      have h2 : 1 / 4 * H ≤ v * ((n - v) / n) := by
        rw [mul_div_assoc', le_div_iff₀ hn]
        nlinarith
      calc 1 / 4 * H ≤ v * Real.log (n / v) := h2.trans h1
        _ ≤ |v * Real.log (n / v)| := le_abs_self _
    · have hlog : Real.log (n / v) ≤ n / v - 1 := Real.log_le_sub_one_of_pos (div_pos hn hv)
      have h1 : v * Real.log (n / v) ≤ v * (n / v - 1) := mul_le_mul_of_nonneg_left hlog hv.le
      have h2 : v * (n / v - 1) = n - v := by field_simp
      rw [h2] at h1
      calc 1 / 4 * H ≤ -(v * Real.log (n / v)) := by linarith
        _ ≤ |v * Real.log (n / v)| := neg_le_abs _

theorem abs_log_one_add_sub_self_le {z : ℝ} (hz : -1 < z) :
    |Real.log (1 + z) - z| ≤ z ^ 2 / (1 + z) := by
  have hpos : 0 < 1 + z := by linarith
  have hup := Real.log_le_sub_one_of_pos hpos
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have hform : (1 + z)⁻¹ - 1 = -z / (1 + z) := by field_simp; ring
  rw [hform] at hinv
  have hlo : z / (1 + z) ≤ Real.log (1 + z) := by
    have hn := neg_le_neg hinv
    simpa [neg_div] using hn
  have hu : Real.log (1 + z) - z ≤ 0 := by linarith
  have hl : -(z ^ 2 / (1 + z)) ≤ Real.log (1 + z) - z := by
    have heq : z / (1 + z) - z = -(z ^ 2 / (1 + z)) := by field_simp; ring
    rw [← heq]
    linarith
  rw [abs_le]
  exact ⟨hl, hu.trans (div_nonneg (sq_nonneg z) hpos.le)⟩

theorem log_argument_error {Y H n v : ℝ} (hY : 0 < Y) (hv : 0 < v) (hn : Y ≤ n)
    (hnv : |n - v| ≤ H) :
    |v * Real.log (n / v) - (n - v)| ≤ H ^ 2 / Y := by
  have hnpos : 0 < n := hY.trans_le hn
  have hH : 0 ≤ H := (abs_nonneg _).trans hnv
  let z : ℝ := (n - v) / v
  have h1pz : 1 + z = n / v := by
    dsimp [z]; field_simp; ring
  have hz : -1 < z := by
    have htmp : 0 < 1 + z := by rw [h1pz]; exact div_pos hnpos hv
    linarith
  have ht := abs_log_one_add_sub_self_le hz
  have hsquare : (n - v) ^ 2 ≤ H ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnv 2
  have hmain : v * |Real.log (1 + z) - z| ≤ H ^ 2 / Y := by
    calc _ ≤ v * (z ^ 2 / (1 + z)) := mul_le_mul_of_nonneg_left ht hv.le
      _ = (n - v) ^ 2 / n := by rw [h1pz]; dsimp [z]; field_simp
      _ ≤ H ^ 2 / n := div_le_div_of_nonneg_right hsquare hnpos.le
      _ ≤ H ^ 2 / Y := div_le_div_of_nonneg_left (sq_nonneg H) hY hn
  have hdiff : v * Real.log (n / v) - (n - v) = v * (Real.log (1 + z) - z) := by
    rw [h1pz]; dsimp [z]; field_simp
  rw [hdiff, abs_mul, abs_of_pos hv]
  exact hmain

theorem kernel_diff_le {L : NNReal} (hL : LipschitzWith L localKernel) {Y H n v : ℝ}
    (hY : 0 < Y) (hH : 0 < H) (hHY : H ≤ Y / 10)
    (hv1 : Y / 2 ≤ v) (hn1 : Y ≤ n) (hn2 : n ≤ 2 * Y) :
    |localKernel ((n - v) / H) - localKernel (v * Real.log (n / v) / H)| ≤ L * (H / Y) := by
  by_cases hnear : |n - v| ≤ H
  · have hv : 0 < v := by linarith
    have harg := log_argument_error hY hv hn1 hnear
    have hd : |(n - v) / H - v * Real.log (n / v) / H| ≤ H / Y := by
      rw [← sub_div, abs_div, abs_of_pos hH, div_le_iff₀ hH, abs_sub_comm]
      calc |v * Real.log (n / v) - (n - v)| ≤ H ^ 2 / Y := harg
        _ = H / Y * H := by ring
    have hlip := hL.dist_le_mul ((n - v) / H) (v * Real.log (n / v) / H)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hd L.2)
  · obtain ⟨h1, h2⟩ := kernels_vanish_far hY hH hHY hv1 hn1 hn2 (lt_of_not_ge hnear)
    rw [h1, h2, sub_zero, abs_zero]
    positivity

/-- Indicator of `|n - v| ≤ H`. -/
def chi (H : ℝ) (n : ℕ) : ℝ → ℝ := Set.indicator (Set.Icc ((n : ℝ) - H) (n + H)) 1

theorem chi_apply (H : ℝ) (n : ℕ) (v : ℝ) :
    chi H n v = if |(n : ℝ) - v| ≤ H then 1 else 0 := by
  unfold chi
  rw [Set.indicator_apply]
  have : v ∈ Set.Icc ((n : ℝ) - H) (n + H) ↔ |(n : ℝ) - v| ≤ H := by
    rw [Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [this, Pi.one_apply]

theorem chi_nonneg (H : ℝ) (n : ℕ) (v : ℝ) : 0 ≤ chi H n v := by
  rw [chi_apply]; split_ifs <;> norm_num

theorem chi_sq (H : ℝ) (n : ℕ) (v : ℝ) : chi H n v ^ 2 = chi H n v := by
  rw [chi_apply]; split_ifs <;> norm_num

theorem integrable_chi (H : ℝ) (n : ℕ) : Integrable (chi H n) := by
  unfold chi
  exact (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc

theorem integral_chi_le {H : ℝ} (hH : 0 ≤ H) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∫ v in a..b, chi H n v ≤ 2 * H := by
  rw [intervalIntegral.integral_of_le hab]
  refine (setIntegral_le_integral (integrable_chi H n)
    (Filter.Eventually.of_forall (chi_nonneg H n))).trans ?_
  unfold chi
  rw [integral_indicator_one measurableSet_Icc]
  simp only [Measure.real, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by linarith)]
  linarith

/-- At most `2H + 1` integers lie within `H` of `v`. -/
theorem sum_chi_le (s : Finset ℕ) {H v : ℝ} (hH : 0 ≤ H) (hvH : H ≤ v) :
    ∑ n ∈ s, chi H n v ≤ 2 * H + 1 := by
  simp_rw [chi_apply]
  rw [Finset.sum_boole]
  have hsub : s.filter (fun n : ℕ => |(n : ℝ) - v| ≤ H) ⊆ Finset.Icc ⌈v - H⌉₊ ⌊v + H⌋₊ := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨-, hn⟩ := hn
    rw [abs_le] at hn
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.ceil_le.mpr (by linarith [hn.2])
    · exact Nat.le_floor (by linarith [hn.1])
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hcast : ((s.filter (fun n : ℕ => |(n : ℝ) - v| ≤ H)).card : ℝ) ≤
      ((⌊v + H⌋₊ + 1 - ⌈v - H⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
  refine hcast.trans ?_
  have hfl : (⌊v + H⌋₊ : ℝ) ≤ v + H := Nat.floor_le (by linarith)
  have hce : v - H ≤ (⌈v - H⌉₊ : ℝ) := Nat.le_ceil _
  by_cases hle : ⌈v - H⌉₊ ≤ ⌊v + H⌋₊ + 1
  · rw [Nat.cast_sub hle]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge hle))]
    simp
    linarith

theorem localLogConvolution_continuousOn (s : Finset ℕ) (a : ℕ → ℂ) (H : ℝ) :
    ContinuousOn (localLogConvolution s a H) (Set.Ioi 0) := by
  unfold localLogConvolution
  apply continuousOn_finsetSum
  intro n hn
  unfold localLogConvolutionTerm
  apply ContinuousOn.mul continuousOn_const
  apply Complex.continuous_ofReal.comp_continuousOn
  apply localKernel_continuous.comp_continuousOn
  apply ContinuousOn.div_const
  apply ContinuousOn.mul continuousOn_id
  by_cases hn0 : (n : ℝ) = 0
  · simp only [hn0, zero_div]; exact continuousOn_const
  · apply ContinuousOn.log
    · exact continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx)
    · intro x hx; exact div_ne_zero hn0 (ne_of_gt hx)

theorem diff_pointwise_sq {L : NNReal} (hL : LipschitzWith L localKernel) (s : Finset ℕ)
    (a : ℕ → ℂ) {Y H v : ℝ} (hY : 0 < Y) (hH1 : 1 ≤ H) (hHY : H ≤ Y / 10)
    (hs : ∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) (hv1 : Y / 2 ≤ v) :
    ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2 ≤
      (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 * ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2 := by
  set δ : ℝ := (L : ℝ) * (H / Y) with hδ
  have hH : 0 < H := by linarith
  have hdiff : localConvolution s a H v - localLogConvolution s a H v =
      ∑ n ∈ s, a n * ((localKernel (((n : ℝ) - v) / H) : ℂ) -
        (localKernel (v * Real.log ((n : ℝ) / v) / H) : ℂ)) := by
    unfold localConvolution localLogConvolution localConvolutionTerm localLogConvolutionTerm
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have hterm : ∀ n ∈ s, ‖a n * ((localKernel (((n : ℝ) - v) / H) : ℂ) -
        (localKernel (v * Real.log ((n : ℝ) / v) / H) : ℂ))‖ ≤
      chi H n v * (chi H n v * (‖a n‖ * δ)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := hs n hn
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, chi_apply]
    split_ifs with hnear
    · rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (kernel_diff_le hL hY hH hHY hv1 hn1 hn2) (norm_nonneg _)
    · obtain ⟨h1, h2⟩ := kernels_vanish_far hY hH hHY hv1 hn1 hn2 (lt_of_not_ge hnear)
      rw [h1, h2]; simp
  have hnorm : ‖localConvolution s a H v - localLogConvolution s a H v‖ ≤
      ∑ n ∈ s, chi H n v * (chi H n v * (‖a n‖ * δ)) := by
    rw [hdiff]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s (fun n => chi H n v)
    (fun n => chi H n v * (‖a n‖ * δ))
  have e1 : ∑ n ∈ s, (chi H n v) ^ 2 = ∑ n ∈ s, chi H n v :=
    Finset.sum_congr rfl (fun n _ => chi_sq H n v)
  have e2 : ∑ n ∈ s, (chi H n v * (‖a n‖ * δ)) ^ 2 = δ ^ 2 * ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [mul_pow, chi_sq]; ring)
  have hcount := sum_chi_le s hH.le (show H ≤ v by linarith)
  have hsum0 : 0 ≤ ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (chi_nonneg H n v) (sq_nonneg _))
  calc ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2 ≤
      (∑ n ∈ s, chi H n v * (chi H n v * (‖a n‖ * δ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ n ∈ s, (chi H n v) ^ 2) * ∑ n ∈ s, (chi H n v * (‖a n‖ * δ)) ^ 2 := hCS
    _ = (∑ n ∈ s, chi H n v) * (δ ^ 2 * ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2) := by rw [e1, e2]
    _ ≤ (2 * H + 1) * (δ ^ 2 * ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by ring

/-- The squared `L²` norm of the kernel replacement error on `[Y/2, 5Y/2]`. -/
theorem error_energy {L : NNReal} (hL : LipschitzWith L localKernel) (s : Finset ℕ)
    (a : ℕ → ℂ) {Y H : ℝ} (hY : 0 < Y) (hH1 : 1 ≤ H) (hHY : H ≤ Y / 10)
    (hs : ∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) :
    ∫ v in (Y / 2)..(5 * Y / 2),
        ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2 ≤
      6 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * H ^ 2 * sqNorm s a := by
  have hab : Y / 2 ≤ 5 * Y / 2 := by linarith
  have hH : 0 < H := by linarith
  have hsubset : Set.uIcc (Y / 2) (5 * Y / 2) ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hab]; intro x hx; exact lt_of_lt_of_le (by linarith) hx.1
  have hcont : ContinuousOn
      (fun v => ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2)
      (Set.uIcc (Y / 2) (5 * Y / 2)) :=
    (((localConvolution_contDiff s a H).continuous.continuousOn.sub
      ((localLogConvolution_continuousOn s a H).mono hsubset)).norm).pow 2
  have hgint : Integrable (fun v => (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 *
      ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2) :=
    (integrable_finset_sum s (fun n _ => (integrable_chi H n).mul_const _)).const_mul _
  have hsq0 : 0 ≤ sqNorm s a := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  calc ∫ v in (Y / 2)..(5 * Y / 2),
        ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2 ≤
      ∫ v in (Y / 2)..(5 * Y / 2), (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 *
        ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2 :=
        intervalIntegral.integral_mono_on hab hcont.intervalIntegrable hgint.intervalIntegrable
          (fun v hv => diff_pointwise_sq hL s a hY hH1 hHY hs hv.1)
    _ = (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 *
        ∑ n ∈ s, (∫ v in (Y / 2)..(5 * Y / 2), chi H n v) * ‖a n‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum
          (fun n _ => ((integrable_chi H n).mul_const _).intervalIntegrable)]
        congr 1
        exact Finset.sum_congr rfl (fun n _ => intervalIntegral.integral_mul_const _ _)
    _ ≤ (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 * ∑ n ∈ s, (2 * H) * ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_right (integral_chi_le hH.le n hab) (sq_nonneg _)) (by positivity)
    _ = ((2 * H + 1) * (2 * H)) * ((L : ℝ) ^ 2 * (H / Y) ^ 2) * sqNorm s a := by
        rw [sqNorm, ← Finset.mul_sum]; ring
    _ ≤ (6 * H ^ 2) * ((L : ℝ) ^ 2 * (H / Y) ^ 2) * sqNorm s a := by
        apply mul_le_mul_of_nonneg_right _ hsq0
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
    _ = _ := by ring

end Erdos821.P5Energy

end
end

-- Source module Erdos821.P5Energy.Final
section
/-! Assembly of the local additive-to-Mellin energy bound `Erdos821.P5Core.LocalMellinEnergyTask`. -/

noncomputable section
open scoped BigOperators ContDiff
open MeasureTheory

namespace Erdos821.P5Energy
open Blueprint.Analytic

/-- The additive convolution vanishes off `[Y/2, 5Y/2]`. -/
theorem localConvolution_eq_zero_off {s : Finset ℕ} {a : ℕ → ℂ} {Y H v : ℝ} (hY : 0 < Y)
    (hH : 0 < H) (hHY : H ≤ Y / 10) (hs : ∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hv : v ∉ Set.Icc (Y / 2) (5 * Y / 2)) : localConvolution s a H v = 0 := by
  unfold localConvolution
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hn1, hn2⟩ := hs n hn
  unfold localConvolutionTerm
  rw [localKernel_eq_zero_of_far, Complex.ofReal_zero, mul_zero]
  rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
  rcases hv with hv | hv
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith

theorem norm_sq_le_two (x y : ℂ) : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
  have h : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by ring_nf
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
  have h0 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖y‖ - ‖x - y‖)]

theorem log_range_subset {u : ℝ} (hu : u ∈ Set.uIcc (Real.log (1 / 2)) (Real.log (5 / 2))) :
    |u| ≤ 1 := by
  have hlo : -1 ≤ Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]
    have := Real.log_two_lt_d9
    linarith
  have hhi : Real.log (5 / 2) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have hle : Real.log (1 / 2) ≤ Real.log (5 / 2) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le hle] at hu
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2]

/-- The log-kernel convolution at `v = Y e^u`, as a Mellin transform in log coordinates. -/
theorem localLogConvolution_exp {s : Finset ℕ} {a : ℕ → ℂ} {Y H : ℝ} (hY : 0 < Y) (hH : 0 < H)
    (hns : ∀ n ∈ s, 0 < (n : ℝ)) (u : ℝ) :
    localLogConvolution s a H (Y * Real.exp u) =
      ((H / (2 * Real.pi * (Y * Real.exp u)) : ℝ) : ℂ) *
        ∫ t : ℝ, ampE (H / Y) t u * (phase (-(t * Real.log Y)) * dp s a t) := by
  rw [localLogConvolution_fourier s a H (Y * Real.exp u) hH (by positivity) hns]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have harg : H / (2 * Real.pi * (Y * Real.exp u)) * t = H / Y * t / (2 * Real.pi) * Real.exp (-u) := by
    rw [Real.exp_neg]; field_simp
  have hmel : Blueprint.Analytic.mellin (Y * Real.exp u) (-t) = phase (-(t * u)) * phase (-(t * Real.log Y)) := by
    unfold Blueprint.Analytic.mellin phase
    rw [← Complex.exp_add, Real.log_mul hY.ne' (Real.exp_pos u).ne', Real.log_exp]
    congr 1
    push_cast
    ring
  rw [harg, hmel]
  unfold ampE amp
  ring

theorem continuous_dp (s : Finset ℕ) (a : ℕ → ℂ) : Continuous (dp s a) := by
  unfold dp Blueprint.Analytic.mellin
  fun_prop

theorem logCutoff_hasCompactSupport : HasCompactSupport logCutoff :=
  logCutoffBump.hasCompactSupport

/-- The log-kernel energy on `[Y/2, 5Y/2]` in log coordinates. -/
theorem logKernel_energy_le {s : Finset ℕ} {a : ℕ → ℂ} {Y H : ℝ} (hY : 0 < Y) (hH : 0 < H)
    (hns : ∀ n ∈ s, 0 < (n : ℝ)) :
    ∫ v in (Y / 2)..(5 * Y / 2), ‖localLogConvolution s a H v‖ ^ 2 ≤
      H ^ 2 / (4 * Real.pi ^ 2 * Y) * ∫ u : ℝ, logCutoff u * Real.exp (-u) *
        ‖∫ t : ℝ, ampE (H / Y) t u * (phase (-(t * Real.log Y)) * dp s a t)‖ ^ 2 := by
  set g : ℝ → ℝ := fun v => ‖localLogConvolution s a H v‖ ^ 2 with hg
  set f : ℝ → ℝ := fun u => Y * Real.exp u with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hcov := intervalIntegral.integral_comp_mul_deriv' (a := Real.log (1 / 2))
    (b := Real.log (5 / 2)) (f := f) (f' := f) (g := g)
    (fun x _ => by simpa [hf] using (Real.hasDerivAt_exp x).const_mul Y)
    hfc.continuousOn
    (by
      apply ContinuousOn.pow
      apply ContinuousOn.norm
      apply (localLogConvolution_continuousOn s a H).mono
      rintro _ ⟨x, -, rfl⟩
      exact mul_pos hY (Real.exp_pos x))
  have hfa : f (Real.log (1 / 2)) = Y / 2 := by
    simp only [hf]; rw [Real.exp_log (by norm_num)]; ring
  have hfb : f (Real.log (5 / 2)) = 5 * Y / 2 := by
    simp only [hf]; rw [Real.exp_log (by norm_num)]; ring
  rw [hfa, hfb] at hcov
  rw [← hcov]
  -- the cutoff integrand
  set Φ : ℝ → ℝ := fun u => logCutoff u * (g (f u) * f u) with hΦ
  have hΦcont : Continuous Φ := by
    have hgf : Continuous (fun u => g (f u)) := by
      simp only [hg, hf]
      apply Continuous.pow
      apply Continuous.norm
      apply (localLogConvolution_continuousOn s a H).comp_continuous (by fun_prop)
      intro x; exact mul_pos hY (Real.exp_pos x)
    exact logCutoff_contDiff.continuous.mul (hgf.mul (by simp only [hf]; fun_prop))
  have hΦint : Integrable Φ :=
    hΦcont.integrable_of_hasCompactSupport (logCutoff_hasCompactSupport.mul_right)
  have hle : Real.log (1 / 2) ≤ Real.log (5 / 2) := Real.log_le_log (by norm_num) (by norm_num)
  have heq_on : ∫ x in Real.log (1 / 2)..Real.log (5 / 2), (g ∘ f) x * f x =
      ∫ x in Real.log (1 / 2)..Real.log (5 / 2), Φ x := by
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [Function.comp, hΦ, logCutoff_eq_one u (log_range_subset hu), one_mul]
  rw [heq_on, intervalIntegral.integral_of_le hle]
  have hΦnn : ∀ u, 0 ≤ Φ u := fun u => by
    simp only [hΦ, hg, hf]
    exact mul_nonneg (logCutoff_nonneg u) (mul_nonneg (sq_nonneg _) (by positivity))
  refine (setIntegral_le_integral hΦint (Filter.Eventually.of_forall hΦnn)).trans_eq ?_
  rw [← integral_const_mul]
  congr 1
  funext u
  simp only [hΦ, hg, hf]
  rw [localLogConvolution_exp hY hH hns u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  generalize ‖∫ (t : ℝ), ampE (H / Y) t u * (phase (-(t * Real.log Y)) * dp s a t)‖ = X
  rw [Real.exp_neg]
  field_simp
  ring

/-- The local additive-to-Mellin energy bound with explicit constants. -/
theorem local_mellin_energy (j : ℕ) (hj : 2 ≤ j) : ∃ K : ℝ, 0 < K ∧
    ∀ (Y H : ℝ) (s : Finset ℕ) (a : ℕ → ℂ),
      10 ≤ Y → 1 ≤ H → H ≤ Y / 10 →
      (∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      (∫ θ in (-1 / H)..(1 / H), ‖P5Core.localAdditivePolynomial s a θ‖ ^ 2) ≤
        K / Y * (∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a t‖ ^ 2) +
        K * (H / Y) ^ 2 * sqNorm s a := by
  obtain ⟨C, hC, hW⟩ := weighted_energy_bound j hj
  obtain ⟨L, hL⟩ := localKernel_lipschitz
  refine ⟨2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1, by positivity, ?_⟩
  intro Y H s a hY10 hH1 hHY hs
  have hY : 0 < Y := by linarith
  have hH : 0 < H := by linarith
  have hns : ∀ n ∈ s, 0 < (n : ℝ) := fun n hn => hY.trans_le (hs n hn).1
  have hab : Y / 2 ≤ 5 * Y / 2 := by linarith
  set X := ∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a t‖ ^ 2 with hX
  have hA := localConvolution_energy_bound s a H hH
  have hsupp : ∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2 =
      ∫ v in (Y / 2)..(5 * Y / 2), ‖localConvolution s a H v‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro v hv
    rw [localConvolution_eq_zero_off hY hH hHY hs hv]
    simp
  have hsubset : Set.uIcc (Y / 2) (5 * Y / 2) ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hab]; intro x hx; exact lt_of_lt_of_le (by linarith) hx.1
  have c1 : ContinuousOn (fun v => ‖localConvolution s a H v‖ ^ 2) (Set.uIcc (Y / 2) (5 * Y / 2)) :=
    ((localConvolution_contDiff s a H).continuous.norm.pow 2).continuousOn
  have c2 : ContinuousOn (fun v => ‖localLogConvolution s a H v‖ ^ 2)
      (Set.uIcc (Y / 2) (5 * Y / 2)) :=
    ((localLogConvolution_continuousOn s a H).mono hsubset).norm.pow 2
  have c3 : ContinuousOn
      (fun v => ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2)
      (Set.uIcc (Y / 2) (5 * Y / 2)) :=
    (((localConvolution_contDiff s a H).continuous.continuousOn.sub
      ((localLogConvolution_continuousOn s a H).mono hsubset)).norm).pow 2
  have hsplit : ∫ v in (Y / 2)..(5 * Y / 2), ‖localConvolution s a H v‖ ^ 2 ≤
      2 * (∫ v in (Y / 2)..(5 * Y / 2), ‖localLogConvolution s a H v‖ ^ 2) +
      2 * (∫ v in (Y / 2)..(5 * Y / 2),
        ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (c2.intervalIntegrable.const_mul 2)
        (c3.intervalIntegrable.const_mul 2)]
    exact intervalIntegral.integral_mono_on hab c1.intervalIntegrable
      ((c2.intervalIntegrable.const_mul 2).add (c3.intervalIntegrable.const_mul 2))
      (fun v _ => norm_sq_le_two _ _)
  have hlog := logKernel_energy_le (s := s) (a := a) hY hH hns
  have hJ := hW (H / Y) (div_pos hH hY) (fun t => phase (-(t * Real.log Y)) * dp s a t)
    (∑ n ∈ s, ‖a n‖) ((continuous_phase.comp (by fun_prop)).mul (continuous_dp s a))
    (fun t => by rw [norm_mul, norm_phase, one_mul]; exact norm_dp_le s a t)
  have hωX : ∫ t, omega (H / Y) j t * ‖phase (-(t * Real.log Y)) * dp s a t‖ ^ 2 = X := by
    rw [hX]; congr 1; funext t
    rw [norm_mul, norm_phase, one_mul, omega, zpow_neg, zpow_natCast]
  rw [hωX] at hJ
  have herr := error_energy hL s a hY hH1 hHY hs
  have hX0 : 0 ≤ X := integral_nonneg (fun t => by positivity)
  have hsq0 : 0 ≤ sqNorm s a := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hlogJ : ∫ v in (Y / 2)..(5 * Y / 2), ‖localLogConvolution s a H v‖ ^ 2 ≤
      H ^ 2 / (4 * Real.pi ^ 2 * Y) * (C * X) :=
    hlog.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
  have hconv : ∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2 ≤
      2 * (H ^ 2 / (4 * Real.pi ^ 2 * Y) * (C * X)) +
      2 * (6 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * H ^ 2 * sqNorm s a) := by
    rw [hsupp]
    refine hsplit.trans ?_
    linarith
  have hK1 : 2 * C / Real.pi ^ 2 ≤ 2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1 := by
    have : 0 ≤ 48 * (L : ℝ) ^ 2 := by positivity
    linarith
  have hK2 : 48 * (L : ℝ) ^ 2 ≤ 2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1 := by
    have : 0 ≤ 2 * C / Real.pi ^ 2 := by positivity
    linarith
  calc (∫ θ in (-1 / H)..(1 / H), ‖P5Core.localAdditivePolynomial s a θ‖ ^ 2)
      ≤ 4 / H ^ 2 * ∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2 := hA
    _ ≤ 4 / H ^ 2 * (2 * (H ^ 2 / (4 * Real.pi ^ 2 * Y) * (C * X)) +
        2 * (6 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * H ^ 2 * sqNorm s a)) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = 2 * C / Real.pi ^ 2 / Y * X + 48 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * sqNorm s a := by
        field_simp
        ring
    _ ≤ (2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1) / Y * X +
        (2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1) * (H / Y) ^ 2 * sqNorm s a := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK1 hY.le) hX0
        · apply mul_le_mul_of_nonneg_right _ hsq0
          exact mul_le_mul_of_nonneg_right hK2 (by positivity)

end Erdos821.P5Energy

namespace Erdos821.P5Core

/-- The frozen §4 local Fourier-to-Mellin energy task. -/
theorem LocalMellinEnergyTask_proof : LocalMellinEnergyTask :=
  Erdos821.P5Energy.local_mellin_energy

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.Moments
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

def tupleProduct {s : Finset ℕ} {j : ℕ} (z : Fin j → ↥s) : ℕ :=
  ∏ i, (z i).val

def primePowerCoefficient (s : Finset ℕ) (b : ℕ → ℂ) (j n : ℕ) : ℂ :=
  ∑ z : Fin j → ↥s, if tupleProduct z = n then
    ∏ i, b (z i).val / ((z i).val : ℂ) else 0

theorem tupleProduct_pos {s : Finset ℕ} {j : ℕ} (z : Fin j → ↥s)
    (hprime : ∀ p ∈ s, p.Prime) : 0 < tupleProduct z := by
  exact Finset.prod_pos (fun i _ => (hprime _ (z i).property).pos)

theorem tupleProduct_le {s : Finset ℕ} {j : ℕ} (z : Fin j → ↥s) :
    tupleProduct z ≤ (s.sup id) ^ j := by
  calc
    tupleProduct z ≤ ∏ _i : Fin j, s.sup id :=
      Finset.prod_le_prod (fun i _ => Finset.le_sup (f := id) (z i).property)
    _ = _ := by simp

/-- Expanding the power retains repeated primes and all ordered tuples. -/
theorem prime_polynomial_power (s : Finset ℕ) (b : ℕ → ℂ) (j : ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (t : ℝ) :
    dp (Finset.Icc 1 ((s.sup id) ^ j)) (primePowerCoefficient s b j) t =
      (primePolynomial s b t) ^ j := by
  classical
  let w := fun z : Fin j → ↥s => ∏ i, b (z i).val / ((z i).val : ℂ)
  have hsupport (z : Fin j → ↥s) : tupleProduct z ∈ Finset.Icc 1 ((s.sup id) ^ j) :=
    Finset.mem_Icc.mpr ⟨tupleProduct_pos z hprime, tupleProduct_le z⟩
  have hfiber (n : ℕ) : primePowerCoefficient s b j n * mellin n t =
      ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
        (fun z => tupleProduct z = n), w z * mellin (tupleProduct z) t := by
    rw [primePowerCoefficient, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : tupleProduct z = n
    · simp only [h, ite_true]
      rfl
    · simp only [h, ite_false, zero_mul]
  have hmellin (z : Fin j → ↥s) :
      mellin (tupleProduct z) t = ∏ i, mellin (z i).val t := by
    rw [tupleProduct, Nat.cast_prod]
    exact mellin_prod _ _ t (fun i _ => by exact_mod_cast (hprime _ (z i).property).pos)
  calc
    _ = ∑ n ∈ Finset.Icc 1 ((s.sup id) ^ j),
        ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
          (fun z => tupleProduct z = n), w z * mellin (tupleProduct z) t := by
      unfold dp
      exact Finset.sum_congr rfl (fun n _ => hfiber n)
    _ = ∑ z : Fin j → ↥s, w z * mellin (tupleProduct z) t :=
      Finset.sum_fiberwise_of_maps_to (fun z _ => hsupport z) _
    _ = (∑ p : ↥s, b p.val / (p.val : ℂ) * mellin p.val t) ^ j := by
      simp_rw [hmellin, w, ← Finset.prod_mul_distrib]
      exact (Fintype.sum_pow
        (fun p : ↥s => b p.val / (p.val : ℂ) * mellin p.val t) j).symm
    _ = _ := by
      congr 1
      exact (Finset.sum_subtype s (by simp)
        (fun p => b p / (p : ℂ) * mellin p t)).symm

/-- Unique factorization bounds ordered prime-product fibers, including repeated primes. -/
theorem prime_product_fiber_card (s : Finset ℕ) (j n : ℕ)
    (hprime : ∀ p ∈ s, p.Prime) :
    ((Finset.univ : Finset (Fin j → ↥s)).filter
      (fun z => tupleProduct z = n)).card ≤ Nat.factorial j := by
  classical
  let fiber := (Finset.univ : Finset (Fin j → ↥s)).filter (fun z => tupleProduct z = n)
  by_cases h : fiber.Nonempty
  · obtain ⟨z₀, hz₀⟩ := h
    let listOf := fun z : Fin j → ↥s => List.ofFn (fun i => (z i).val)
    have h₀ : tupleProduct z₀ = n := (Finset.mem_filter.mp hz₀).2
    have hcard : fiber.card ≤ (listOf z₀).permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn listOf
      · intro z hz
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        apply perm_of_prod_eq_prod
        · simpa [listOf, List.prod_ofFn, tupleProduct] using
            ((Finset.mem_filter.mp hz).2.trans h₀.symm)
        · intro p hp
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
          exact (hprime _ (z i).property).prime
        · intro p hp
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
          exact (hprime _ (z₀ i).property).prime
      · intro z _ w _ hzw
        have hv := List.ofFn_injective hzw
        funext i
        exact Subtype.ext (congrFun hv i)
    exact hcard.trans (by simpa only [listOf, List.length_permutations, List.length_ofFn] using
      (listOf z₀).permutations.toFinset_card_le)
  · have : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [fiber, this] using Nat.zero_le (Nat.factorial j)

/-- A finite fiber Cauchy bound, independent of the prime-polynomial application. -/
theorem norm_sum_sq_le_card_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ n ∈ s, f n‖ ^ 2 ≤ (s.card : ℝ) * ∑ n ∈ s, ‖f n‖ ^ 2 := by
  calc
    ‖∑ n ∈ s, f n‖ ^ 2 ≤ (∑ n ∈ s, ‖f n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- The growing-power moment has exactly the factorial cost, for any finite index set. -/
theorem prime_polynomial_moment (s : Finset ℕ) (b : ℕ → ℂ) (j : ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (r : Finset ℕ) :
    (∑ n ∈ r, ‖primePowerCoefficient s b j n‖ ^ 2) ≤
      Nat.factorial j * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ j := by
  classical
  let w := fun z : Fin j → ↥s => ∏ i, b (z i).val / ((z i).val : ℂ)
  have hlocal (n : ℕ) : ‖primePowerCoefficient s b j n‖ ^ 2 ≤
      (Nat.factorial j : ℝ) *
        ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
          (fun z => tupleProduct z = n), ‖w z‖ ^ 2 := by
    rw [primePowerCoefficient, ← Finset.sum_filter]
    calc
      _ ≤ _ := norm_sum_sq_le_card_mul_sum _ w
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast prime_product_fiber_card s j n hprime) (by positivity)
  calc
    _ ≤ (Nat.factorial j : ℝ) *
        ∑ n ∈ r, ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
          (fun z => tupleProduct z = n), ‖w z‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun n _ => hlocal n)
    _ ≤ (Nat.factorial j : ℝ) * ∑ z : Fin j → ↥s, ‖w z‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.sum_fiberwise_eq_sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro z _ _
      positivity
    _ = _ := by
      congr 1
      simp only [w, norm_prod, norm_div, Complex.norm_natCast, ← Finset.prod_pow]
      simp only [div_pow]
      rw [← Fintype.sum_pow (fun p : ↥s => ‖b p.val‖ ^ 2 / (p.val : ℝ) ^ 2) j]
      congr 1
      exact (Finset.sum_subtype s (by simp) (fun p => ‖b p‖ ^ 2 / (p : ℝ) ^ 2)).symm

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.DiscreteMoments
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem nat_mul_log_nonneg (N : ℕ) : 0 ≤ (N : ℝ) * Real.log (2 * N) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))

/-- P1's discrete mean square applies to every prime-polynomial power with the same K. -/
theorem discrete_prime_polynomial_moment
    (hm : Blueprint.MeanSquares := Erdos821.Classical.blueprint_meanSquares) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (j : ℕ)
      (lo hi : ℝ) (E : Finset ℝ),
      (∀ p ∈ s, p.Prime) → lo ≤ hi →
      (∀ t ∈ E, lo ≤ t ∧ t ≤ hi) →
      (∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) →
      (∑ t ∈ E, ‖primePolynomial s b t‖ ^ (2 * j)) ≤
        K * (hi - lo + 1 + ((s.sup id) ^ j : ℕ) *
          Real.log (2 * ((s.sup id) ^ j : ℕ))) *
          Real.log (2 * ((s.sup id) ^ j : ℕ)) ^ 2 *
          Nat.factorial j * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ j := by
  obtain ⟨K, hK, hmean⟩ := hm
  refine ⟨K, hK, ?_⟩
  intro s b j lo hi E hprime hI hE hsep
  have h := (hmean ((s.sup id) ^ j) (primePowerCoefficient s b j) lo hi hI).2 E hE hsep
  have hmoment := prime_polynomial_moment s b j hprime (Finset.Icc 1 ((s.sup id) ^ j))
  have hfactor : 0 ≤ K * (hi - lo + 1 + ((s.sup id) ^ j : ℕ) *
      Real.log (2 * ((s.sup id) ^ j : ℕ))) *
      Real.log (2 * ((s.sup id) ^ j : ℕ)) ^ 2 := by
    apply mul_nonneg
    · apply mul_nonneg hK.le
      have := nat_mul_log_nonneg ((s.sup id) ^ j)
      linarith
    · positivity
  calc
    _ = ∑ t ∈ E, ‖dp (Finset.Icc 1 ((s.sup id) ^ j))
        (primePowerCoefficient s b j) t‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [prime_polynomial_power s b j hprime, norm_pow, ← pow_mul, Nat.mul_comm j 2]
    _ ≤ _ := h
    _ ≤ _ := by
      have hbnd := mul_le_mul_of_nonneg_left hmoment hfactor
      simpa only [sqNorm, mul_assoc] using hbnd

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.CoefficientSquare
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core

/-- The dyadic harmonic coefficient-square mass is O(1/P), with an explicit constant. -/
theorem harmonic_coefficient_square (s : Finset ℕ) (b : ℕ → ℂ) (P : ℝ)
    (hP : 1 ≤ P) (hs : ∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
    (hb : ∀ p ∈ s, ‖b p‖ ≤ 1) :
    (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ≤ 3 / P := by
  have hPpos : 0 < P := by linarith
  have hcard : s.card ≤ ⌊2 * P⌋₊ + 1 := by
    calc
      s.card ≤ (Finset.range (⌊2 * P⌋₊ + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hs p hp).2))
      _ = _ := Finset.card_range _
  have hcardreal : (s.card : ℝ) ≤ 3 * P := by
    have hfloor := Nat.floor_le (show 0 ≤ 2 * P by positivity)
    have hcard' : (s.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  have hlocal (p : ℕ) (hp : p ∈ s) : ‖b p‖ ^ 2 / (p : ℝ) ^ 2 ≤ 1 / P ^ 2 := by
    calc
      _ ≤ 1 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right
        (by simpa using pow_le_pow_left₀ (norm_nonneg (b p)) (hb p hp) 2) (sq_nonneg _)
      _ ≤ _ := one_div_le_one_div_of_le (sq_pos_of_pos hPpos)
        (pow_le_pow_left₀ hPpos.le (hs p hp).1 2)
  calc
    _ ≤ ∑ _p ∈ s, 1 / P ^ 2 := Finset.sum_le_sum hlocal
    _ = (s.card : ℝ) * (1 / P ^ 2) := by simp
    _ ≤ (3 * P) * (1 / P ^ 2) := mul_le_mul_of_nonneg_right hcardreal (by positivity)
    _ = _ := by field_simp

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ExceptionalCount
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- A separated-point estimate loses at most three when sampling closed integer cells. -/
theorem three_class_sum_bound (E : Finset ℤ) (t : ℤ → ℝ) (v : ℝ → ℝ) (M : ℝ)
    (hcell : ∀ k ∈ E, (k : ℝ) ≤ t k ∧ t k ≤ (k : ℝ) + 1)
    (hbound : ∀ J : Finset ℤ, J ⊆ E →
      (∀ k ∈ J, ∀ l ∈ J, k ≠ l → 1 ≤ |t k - t l|) →
      ∑ k ∈ J, v (t k) ≤ M) :
    ∑ k ∈ E, v (t k) ≤ 3 * M := by
  classical
  have hparts : ∑ i ∈ Finset.Ico (0 : ℤ) 3,
      ∑ k ∈ E.filter (fun k => k % 3 = i), v (t k) = ∑ k ∈ E, v (t k) := by
    apply Finset.sum_fiberwise_of_maps_to
    intro k _
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  rw [← hparts]
  calc
    _ ≤ ∑ _i ∈ Finset.Ico (0 : ℤ) 3, M := by
      apply Finset.sum_le_sum
      intro i _
      apply hbound _ (Finset.filter_subset _ _)
      intro k hk l hl hkl
      obtain ⟨hkE, hkmod⟩ := Finset.mem_filter.mp hk
      obtain ⟨hlE, hlmod⟩ := Finset.mem_filter.mp hl
      exact cell_times_separated t k l (hcell k hkE) (hcell l hlE) hkl
        (hkmod.trans hlmod.symm)
    _ = _ := by norm_num

/-- The finite high-moment bound underlying the exceptional-times lemma.
The power m is arbitrary, and the P1 mean-square constant is uniform in m. -/
theorem occupied_moment_bound
    (hm : Blueprint.MeanSquares := Erdos821.Classical.blueprint_meanSquares) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (m : ℕ) (δ Tmax : ℝ),
      (∀ p ∈ s, p.Prime) → 0 ≤ δ → 0 ≤ Tmax →
      ((occupied s b δ Tmax).ncard : ℝ) * δ ^ (2 * m) ≤
        3 * K * (2 * Tmax + 1 + ((s.sup id) ^ m : ℕ) *
          Real.log (2 * ((s.sup id) ^ m : ℕ))) *
          Real.log (2 * ((s.sup id) ^ m : ℕ)) ^ 2 *
          Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m := by
  classical
  obtain ⟨K, hK, hmean⟩ := discrete_prime_polynomial_moment hm
  refine ⟨K, hK, ?_⟩
  intro s b m δ Tmax hprime hδ hT
  let hfinite := occupied_finite s b δ Tmax
  let E := hfinite.toFinset
  obtain ⟨t, ht⟩ := occupied_witnesses s b δ Tmax
  have htE (k : ℤ) (hk : k ∈ E) := ht k (by simpa [E] using hk)
  let M := K * (2 * Tmax + 1 + ((s.sup id) ^ m : ℕ) *
      Real.log (2 * ((s.sup id) ^ m : ℕ))) *
      Real.log (2 * ((s.sup id) ^ m : ℕ)) ^ 2 *
      Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m
  have hsample : ∑ k ∈ E, ‖primePolynomial s b (t k)‖ ^ (2 * m) ≤ 3 * M := by
    apply three_class_sum_bound E t (fun u => ‖primePolynomial s b u‖ ^ (2 * m)) M
      (fun k hk => ⟨(htE k hk).1, (htE k hk).2.1⟩)
    intro J hJE hsep
    have hinj : Set.InjOn t (J : Set ℤ) := by
      intro k hk l hl hkl
      by_contra hne
      have h := hsep k hk l hl hne
      rw [hkl, sub_self, abs_zero] at h
      norm_num at h
    have htime : ∀ u ∈ J.image t, -Tmax ≤ u ∧ u ≤ Tmax := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      exact abs_le.mp (htE k (hJE hk)).2.2.1
    have hsep' : ∀ u ∈ J.image t, ∀ v ∈ J.image t, u ≠ v → 1 ≤ |u - v| := by
      intro u hu v hv hne
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
      exact hsep k hk l hl (fun h => hne (congrArg t h))
    have h := hmean s b m (-Tmax) Tmax (J.image t) hprime (by linarith) htime hsep'
    rw [Finset.sum_image hinj] at h
    simpa only [M, sub_neg_eq_add, ← two_mul] using h
  have hcard : (E.card : ℝ) * δ ^ (2 * m) ≤
      ∑ k ∈ E, ‖primePolynomial s b (t k)‖ ^ (2 * m) := by
    calc
      _ = ∑ _k ∈ E, δ ^ (2 * m) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun k hk =>
        pow_le_pow_left₀ hδ (htE k hk).2.2.2.le _)
  have h := hcard.trans hsample
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  simpa only [E, M, mul_assoc] using h

theorem nat_log_two_nonneg (N : ℕ) : 0 ≤ Real.log (2 * N) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    exact Real.log_nonneg (by linarith)

/-- The quantitative bound before selecting the growing power.
It uses only the prime dyad, bounded coefficients, and polynomial length ≤Y. -/
theorem occupied_count_bound
    (hm : Blueprint.MeanSquares := Erdos821.Classical.blueprint_meanSquares) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (m : ℕ)
      (P δ Tmax Y : ℝ),
      1 ≤ P → 0 < δ → 0 ≤ Tmax → Tmax ≤ Y → 1 ≤ Y →
      (((s.sup id) ^ m : ℕ) : ℝ) ≤ Y →
      (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p ∈ s, ‖b p‖ ≤ 1) →
      ((occupied s b δ Tmax).ncard : ℝ) ≤
        C * Y * (1 + Real.log (2 * Y)) ^ 3 *
          Nat.factorial m * (3 / P) ^ m / δ ^ (2 * m) := by
  classical
  obtain ⟨K, hK, hcount⟩ := occupied_moment_bound hm
  refine ⟨9 * K, by positivity, ?_⟩
  intro s b m P δ Tmax Y hP hδ hT hTY hY hNY hs hb
  let N := (s.sup id) ^ m
  let B := 1 + Real.log (2 * Y)
  have hlogY : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hlogN : 0 ≤ Real.log (2 * N) := nat_log_two_nonneg N
  have hlogNY : Real.log (2 * N) ≤ Real.log (2 * Y) := by
    by_cases hN : N = 0
    · simpa [hN] using hlogY
    · apply Real.log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left hNY (by norm_num)
  have hbase : 2 * Tmax + 1 + N * Real.log (2 * N) ≤ 3 * Y * B := by
    have hprod := mul_le_mul hNY hlogNY hlogN (by linarith : 0 ≤ Y)
    dsimp [B]
    nlinarith
  have hsq : Real.log (2 * N) ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ hlogN (by dsimp [B]; linarith) 2
  have hpoly : (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m ≤ (3 / P) ^ m :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ => by positivity))
      (harmonic_coefficient_square s b P hP (fun p hp => (hs p hp).2) hb) m
  have hscale :
      3 * K * (2 * Tmax + 1 + N * Real.log (2 * N)) * Real.log (2 * N) ^ 2 *
        Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m ≤
      (9 * K) * Y * B ^ 3 * Nat.factorial m * (3 / P) ^ m := by
    calc
      _ ≤ 3 * K * (3 * Y * B) * B ^ 2 *
          Nat.factorial m * (3 / P) ^ m := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hbase (by positivity)
          · exact hsq
          · positivity
          · positivity
        · exact hpoly
        · positivity
        · positivity
      _ = _ := by ring
  apply (le_div_iff₀ (pow_pos hδ (2 * m))).mpr
  exact (hcount s b m δ Tmax (fun p hp => (hs p hp).1) hδ.le hT).trans hscale

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ExceptionalAsymptotics
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Floor choice of the growing moment, with all estimates made explicit. -/
theorem moment_power_choice (L Y P a b : ℝ)
    (hL : 1 ≤ L) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hY : 0 < Y) (hYlo : L / 2 ≤ Real.log Y) (hYhi : Real.log Y ≤ 2 * L)
    (hP : 0 < P) (hPlo : Real.exp (L ^ a) / 2 ≤ P)
    (hPhi : P ≤ Real.exp (L ^ b))
    (hsub : L ^ b + Real.log 2 ≤ L / 2) :
    let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
    1 ≤ m ∧ (2 * P) ^ m ≤ Y ∧
      (m : ℝ) ≤ 2 * L ^ (1 - a) ∧
      Real.log Y - m * Real.log P ≤ Real.log 2 + L ^ b + m * Real.log 2 ∧
      Real.log (m : ℝ) ≤ Real.log 2 + Real.log L := by
  dsimp only
  let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
  have hLpos : 0 < L := by linarith
  have hpowpos : 0 < L ^ a := Real.rpow_pos_of_pos hLpos a
  have hdenlo : L ^ a ≤ Real.log (2 * P) := by
    have h := Real.log_le_log (Real.exp_pos (L ^ a))
      (show Real.exp (L ^ a) ≤ 2 * P by linarith)
    simpa only [Real.log_exp] using h
  have hden : 0 < Real.log (2 * P) := hpowpos.trans_le hdenlo
  have hlogP : Real.log P ≤ L ^ b := by
    simpa only [Real.log_exp] using Real.log_le_log hP hPhi
  have hdenhi : Real.log (2 * P) ≤ Real.log 2 + L ^ b := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hP.ne']
    linarith
  have hlogYpos : 0 < Real.log Y := by linarith
  have hquot : 0 ≤ Real.log Y / Real.log (2 * P) := by positivity
  have hdenY : Real.log (2 * P) ≤ Real.log Y := by linarith
  have hm1 : 1 ≤ m := Nat.le_floor ((le_div_iff₀ hden).mpr
    (by simpa only [Nat.cast_one, one_mul] using hdenY))
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hmle := Nat.floor_le hquot
  have hprod : (m : ℝ) * Real.log (2 * P) ≤ Real.log Y :=
    (le_div_iff₀ hden).mp hmle
  have hpowy : (2 * P) ^ m ≤ Y := by
    apply (Real.log_le_log_iff (pow_pos (by positivity) m) hY).mp
    simpa only [Real.log_pow] using hprod
  have hmLa : (m : ℝ) * L ^ a ≤ 2 * L := by
    have h := mul_le_mul_of_nonneg_left hdenlo hmpos.le
    linarith
  have hdiv : 2 * L / L ^ a = 2 * L ^ (1 - a) := by
    rw [Real.rpow_sub hLpos, Real.rpow_one]
    ring
  have hmlength : (m : ℝ) ≤ 2 * L ^ (1 - a) := by
    rw [← hdiv]
    exact (le_div_iff₀ hpowpos).mpr hmLa
  have hfloorlt : Real.log Y / Real.log (2 * P) < (m : ℝ) + 1 :=
    Nat.lt_floor_add_one (Real.log Y / Real.log (2 * P))
  have hresid : Real.log Y - m * Real.log P ≤ Real.log 2 + L ^ b + m * Real.log 2 := by
    have h : Real.log Y < ((m : ℝ) + 1) * Real.log (2 * P) :=
      (div_lt_iff₀ hden).mp hfloorlt
    conv_rhs at h => arg 2; rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hP.ne']
    nlinarith
  have hmL : (m : ℝ) ≤ 2 * L := by
    have hpow : L ^ (1 - a) ≤ L := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (show 1 - a ≤ 1 by linarith)
    linarith
  have hlogm : Real.log (m : ℝ) ≤ Real.log 2 + Real.log L := by
    have h := Real.log_le_log hmpos hmL
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hLpos.ne'] at h
  exact ⟨hm1, hpowy, hmlength, hresid, hlogm⟩

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MomentNumerics
section
noncomputable section
open Filter

namespace Erdos821.P5Core

/-- The factorial moment bound becomes subpower after the floor choice. -/
theorem moment_numerical_bound (L Y P a b A C : ℝ)
    (hL : Real.exp 1 ≤ L) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hA : 0 < A) (hC : 0 < C) (hY : 0 < Y)
    (hYlo : L / 2 ≤ Real.log Y) (hYhi : Real.log Y ≤ 2 * L)
    (hP : 0 < P) (hPlo : Real.exp (L ^ a) / 2 ≤ P)
    (hPhi : P ≤ Real.exp (L ^ b)) (hsub : L ^ b + Real.log 2 ≤ L / 2) :
    let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
    C * Y * (1 + Real.log (2 * Y)) ^ 3 *
      Nat.factorial m * (3 / P) ^ m / (L ^ (-A)) ^ (2 * m) ≤
      Real.exp ((|Real.log C| + 30 + 4 * A) *
        (L ^ b + L ^ (1 - a) * Real.log L)) := by
  dsimp only
  let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
  let B := 1 + Real.log (2 * Y)
  let R := C * Y * B ^ 3 * Nat.factorial m * (3 / P) ^ m / (L ^ (-A)) ^ (2 * m)
  have hL1 : 1 ≤ L := by
    have h : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    exact h.trans hL
  have hLpos : 0 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  have hlogLpos : 0 ≤ Real.log L := by linarith
  obtain ⟨hm1, _, hmlength, hresid, hlogm⟩ :=
    moment_power_choice L Y P a b hL1 ha hab hb hY hYlo hYhi hP hPlo hPhi hsub
  change 1 ≤ m at hm1
  change (m : ℝ) ≤ 2 * L ^ (1 - a) at hmlength
  change Real.log Y - m * Real.log P ≤ Real.log 2 + L ^ b + m * Real.log 2 at hresid
  change Real.log (m : ℝ) ≤ Real.log 2 + Real.log L at hlogm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hfactpos : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  have hlogYpos : 0 < Real.log Y := by linarith
  have hlog2nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog3le : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hBpos : 0 < B := by
    dsimp [B]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY.ne']
    linarith
  have hBup : B ≤ 4 * L := by
    dsimp [B]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY.ne']
    linarith
  have hlogB : Real.log B ≤ 4 * Real.log L := by
    have h := Real.log_le_log hBpos hBup
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hLpos.ne'] at h
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  have hfact : Real.log (Nat.factorial m : ℝ) ≤ (m : ℝ) * (Real.log 2 + Real.log L) := by
    have hfac : (Nat.factorial m : ℝ) ≤ (m : ℝ) ^ m := by
      exact_mod_cast Nat.factorial_le_pow m
    have h := Real.log_le_log hfactpos hfac
    rw [Real.log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlogm hmpos.le)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hlogR : Real.log R = Real.log C + Real.log Y + 3 * Real.log B +
      Real.log (Nat.factorial m : ℝ) + m * (Real.log 3 - Real.log P) +
      2 * A * m * Real.log L := by
    dsimp [R]
    rw [Real.log_div (by positivity) (by positivity)]
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) hP.ne', Real.log_rpow hLpos]
    push_cast
    ring
  have hsmall : Real.log 3 + 2 * Real.log 2 ≤ 4 * Real.log L := by linarith
  have hsmallm := mul_le_mul_of_nonneg_left hsmall hmpos.le
  have hpre : Real.log R ≤ |Real.log C| + 1 + L ^ b + 12 * Real.log L +
      (5 + 2 * A) * m * Real.log L := by
    rw [hlogR]
    have hCabs := le_abs_self (Real.log C)
    nlinarith only [hresid, hfact, hlogB, hCabs, hsmallm, hlog2le]
  have hunit : 1 ≤ L ^ (1 - a) := Real.one_le_rpow hL1 (by linarith)
  have hunitb : 1 ≤ L ^ b := Real.one_le_rpow hL1 (by linarith)
  have hunitlog := mul_le_mul_of_nonneg_right hunit hlogLpos
  have hmlog := mul_le_mul_of_nonneg_right hmlength hlogLpos
  have hlarge : (5 + 2 * A) * (m : ℝ) * Real.log L ≤
      (10 + 4 * A) * L ^ (1 - a) * Real.log L := by
    have h := mul_le_mul_of_nonneg_left hmlog (show 0 ≤ 5 + 2 * A by linarith)
    convert h using 1 <;> ring
  have hconstant : |Real.log C| + 1 ≤ (|Real.log C| + 1) * L ^ b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hunitb
      (show 0 ≤ |Real.log C| + 1 by positivity)
  have hfinal : Real.log R ≤ (|Real.log C| + 30 + 4 * A) *
      (L ^ b + L ^ (1 - a) * Real.log L) := by
    have hpowb : 0 ≤ L ^ b := Real.rpow_nonneg hLpos.le b
    have hpowlog : 0 ≤ L ^ (1 - a) * Real.log L := by positivity
    have hsecond : 12 * Real.log L + (5 + 2 * A) * (m : ℝ) * Real.log L ≤
        (22 + 4 * A) * (L ^ (1 - a) * Real.log L) := by
      nlinarith only [hunitlog, hlarge]
    have hcomb : Real.log R ≤ (|Real.log C| + 2) * L ^ b +
        (22 + 4 * A) * (L ^ (1 - a) * Real.log L) := by
      nlinarith only [hpre, hsecond, hconstant]
    have hcoefb := mul_le_mul_of_nonneg_right
      (show |Real.log C| + 2 ≤ |Real.log C| + 30 + 4 * A by linarith) hpowb
    have hcoeflog := mul_le_mul_of_nonneg_right
      (show 22 + 4 * A ≤ |Real.log C| + 30 + 4 * A by linarith [abs_nonneg (Real.log C)])
      hpowlog
    nlinarith only [hcomb, hcoefb, hcoeflog]
  have h := Real.exp_le_exp.mpr hfinal
  rw [Real.exp_log hRpos] at h
  exact h

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ExceptionalTheorem
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- The geometric small-prime scales permit the moment choice uniformly. -/
theorem eventual_moment_scales (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ Real.exp 1 ≤ L x ∧
      Real.log 2 ≤ L x ^ a ∧ L x ^ b + Real.log 2 ≤ L x / 2 := by
  have hL := Real.tendsto_log_atTop.eventually_ge_atTop (max 4 (Real.exp 1))
  have hLa := ((tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop).eventually_ge_atTop
    (Real.log 2)
  have hgap := ((tendsto_rpow_atTop (show 0 < 1 - b by linarith)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop (2 : ℝ), hL, hLa, hgap] with x hx hL hLa hgap
  have hL4 : 4 ≤ L x := (le_max_left _ _).trans hL
  have hLexp : Real.exp 1 ≤ L x := (le_max_right _ _).trans hL
  have hLpos : 0 < L x := by linarith
  have hpowpos : 0 < L x ^ b := Real.rpow_pos_of_pos hLpos b
  have hratio : L x ^ (1 - b) = L x / L x ^ b := by
    rw [Real.rpow_sub hLpos, Real.rpow_one]
  change 4 ≤ L x ^ (1 - b) at hgap
  change Real.log 2 ≤ L x ^ a at hLa
  rw [hratio] at hgap
  have hpow : 4 * L x ^ b ≤ L x := (le_div_iff₀ hpowpos).mp hgap
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact ⟨hx, hLexp, hLa, by linarith⟩

end Erdos821.P5Core

namespace Erdos821.Blueprint.Analytic
open Erdos821.P5Core

/-- §4 exceptional unit intervals, proved from the growing prime moment. -/
theorem exceptional_times (a b A : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop, ∀ (Y P Tmax : ℝ)
      (s : Finset ℕ) (coeff : ℕ → ℂ),
      x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ (2 : ℕ) → 0 ≤ Tmax → Tmax ≤ Y →
      Real.exp (L x ^ a) / 2 ≤ P → P ≤ Real.exp (L x ^ b) →
      (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
      (occupied s coeff (L x ^ (-A)) Tmax).Finite ∧
      ((occupied s coeff (L x ^ (-A)) Tmax).ncard : ℝ) ≤
        Real.exp (K * (L x ^ b + L x ^ (1 - a) * Real.log (L x))) := by
  classical
  obtain ⟨C, hC, hcount⟩ := occupied_count_bound Erdos821.Classical.blueprint_meanSquares
  refine ⟨|Real.log C| + 30 + 4 * A, by positivity, ?_⟩
  filter_upwards [eventual_moment_scales a b ha hb] with x hx
  intro Y P Tmax s coeff hYlo hYhi hT hTY hPlo hPhi hs hcoeff
  have hxpos : 0 < x := by linarith [hx.1]
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hYpos : 0 < Y := (Real.rpow_pos_of_pos hxpos (1 / 2 : ℝ)).trans_le hYlo
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hYlo
  have hYloglo : L x / 2 ≤ Real.log Y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos (1 / 2 : ℝ)) hYlo
    rw [Real.log_rpow hxpos] at h
    change Real.log x / 2 ≤ Real.log Y
    linarith
  have hYloghi : Real.log Y ≤ 2 * L x := by
    have h := Real.log_le_log hYpos hYhi
    rw [Real.log_pow] at h
    exact h
  have hP1 : 1 ≤ P := by
    have h := (Real.log_le_iff_le_exp (show (0 : ℝ) < 2 by norm_num)).mp hx.2.2.1
    linarith
  have hPpos : 0 < P := by linarith
  have hL1 : 1 ≤ L x := by
    have h : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    exact h.trans hx.2.1
  have hLpos : 0 < L x := by linarith
  let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
  have hchoice := moment_power_choice (L x) Y P a b hL1 ha hab hb hYpos hYloglo hYloghi
    hPpos hPlo hPhi hx.2.2.2
  have hsup : ((s.sup id : ℕ) : ℝ) ≤ 2 * P := by
    have hsup' : s.sup id ≤ ⌊2 * P⌋₊ :=
      Finset.sup_le (fun p hp => Nat.le_floor (hs p hp).2.2)
    have hsup'' : ((s.sup id : ℕ) : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast hsup'
    exact hsup''.trans (Nat.floor_le (by positivity))
  have hlength : (((s.sup id) ^ m : ℕ) : ℝ) ≤ Y := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hsup m).trans hchoice.2.1
  have hδ : 0 < L x ^ (-A) := Real.rpow_pos_of_pos hLpos (-A)
  refine ⟨occupied_finite _ _ _ _, ?_⟩
  exact (hcount s coeff m P (L x ^ (-A)) Tmax Y hP1 hδ hT hTY hY1 hlength hs hcoeff).trans
    (moment_numerical_bound (L x) Y P a b A C hx.2.1 ha hab hb hA hC hYpos
      hYloglo hYloghi hPpos hPlo hPhi hx.2.2.2)

end Erdos821.Blueprint.Analytic

end
end

-- Source module Erdos821.P5.PartialSummation
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core

/-- Discrete partial summation with a nonnegative decreasing weight. A uniform
bound for prefix sums costs only the first weight, independent of the length. -/
theorem decreasing_weight_sum_bound (n : ℕ) (w : ℕ → ℝ) (f : ℕ → ℂ) (H : ℝ)
    (hH : 0 ≤ H) (hw : ∀ k, 0 ≤ w k) (hmono : Antitone w)
    (hprefix : ∀ k, k ≤ n → ‖∑ i ∈ Finset.range k, f i‖ ≤ H) :
    ‖∑ i ∈ Finset.range n, (w i : ℂ) * f i‖ ≤ H * w 0 := by
  by_cases hn : n = 0
  · subst n
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    exact mul_nonneg hH (hw 0)
  have hparts := Finset.sum_range_by_parts w f n
  simp only [Complex.real_smul] at hparts
  rw [hparts]
  have htel (m : ℕ) : (∑ i ∈ Finset.range m, (w i - w (i + 1))) = w 0 - w m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    _ ≤ ‖(w (n - 1) : ℂ) * ∑ i ∈ Finset.range n, f i‖ +
        ‖∑ i ∈ Finset.range (n - 1), ((w (i + 1) - w i : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (i + 1), f j‖ := norm_sub_le _ _
    _ ≤ w (n - 1) * H + ∑ i ∈ Finset.range (n - 1), (w i - w (i + 1)) * H := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
        exact mul_le_mul_of_nonneg_left (hprefix n le_rfl) (hw _)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        have hwi : w (i + 1) ≤ w i := hmono (Nat.le_succ i)
        have hip : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hwi)]
        have hbound := mul_le_mul_of_nonneg_left (hprefix (i + 1) hip) (sub_nonneg.mpr hwi)
        simpa only [neg_sub] using hbound
    _ = H * w 0 := by rw [← Finset.sum_mul, htel]; ring

/-- The normalized reciprocal weight needed after splitting into character classes. -/
theorem reciprocal_weight_sum_bound (n : ℕ) (a b H : ℝ) (f : ℕ → ℂ)
    (ha : 0 < a) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hprefix : ∀ k, k ≤ n → ‖∑ i ∈ Finset.range k, f i‖ ≤ H) :
    ‖∑ i ∈ Finset.range n, f i / ((a + b * i : ℝ) : ℂ)‖ ≤ H / a := by
  have hw (k : ℕ) : 0 ≤ (a + b * k)⁻¹ := by positivity
  have hm : Antitone (fun k : ℕ => (a + b * k)⁻¹) := by
    intro i j hij
    have hi : 0 < a + b * i := by positivity
    have hle : a + b * i ≤ a + b * j := by gcongr
    exact inv_anti₀ hi hle
  have h := decreasing_weight_sum_bound n (fun k => (a + b * k)⁻¹) f H hH hw hm hprefix
  simpa only [Nat.cast_zero, mul_zero, add_zero, Complex.ofReal_inv, div_eq_mul_inv,
    mul_comm] using h

theorem sum_integer_interval (a b : ℤ) (f : ℤ → ℂ) :
    (∑ y ∈ Finset.Icc a b, f y) =
      ∑ k ∈ Finset.range (b + 1 - a).toNat, f (a + k) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  rfl

/-- Partial summation on the integer intervals used by the log-phase task. -/
theorem integer_reciprocal_weight_sum_bound (a b : ℤ) (A B H : ℝ) (f : ℤ → ℂ)
    (ha : 0 < A + B * a) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hprefix : ∀ c : ℤ, a ≤ c → c ≤ b → ‖∑ y ∈ Finset.Icc a c, f y‖ ≤ H) :
    ‖∑ y ∈ Finset.Icc a b, f y / ((A + B * y : ℝ) : ℂ)‖ ≤
      H / (A + B * a) := by
  let n := (b + 1 - a).toNat
  have hpref (k : ℕ) (hk : k ≤ n) :
      ‖∑ i ∈ Finset.range k, f (a + i)‖ ≤ H := by
    by_cases hk0 : k = 0
    · subst k
      simpa using hH
    have hc₁ : a ≤ a + (k : ℤ) - 1 := by omega
    have hc₂ : a + (k : ℤ) - 1 ≤ b := by dsimp [n] at hk; omega
    have hlen : (a + (k : ℤ) - 1 + 1 - a).toNat = k := by omega
    have h := hprefix (a + k - 1) hc₁ hc₂
    rwa [sum_integer_interval, hlen] at h
  have h := reciprocal_weight_sum_bound n (A + B * a) B H (fun k => f (a + k)) ha hB hH hpref
  rw [sum_integer_interval]
  calc
    _ = ‖∑ k ∈ Finset.range n, f (a + k) / ((A + B * a + B * k : ℝ) : ℂ)‖ := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      congr 2
      push_cast
      ring
    _ ≤ _ := h

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.WeightedLog
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- The log-phase task supplies the normalized cancellation on each character
class. The factor `1/q` is retained for summing the classes later. -/
theorem weighted_log_phase_of_task (hlog : LogPhaseSumTask) (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (N lo hi u : ℝ) (q a : ℕ),
        0 < N → x ^ (τ / 2) ≤ N → N ≤ lo → lo ≤ hi → hi ≤ 2 * N →
        1 ≤ q → a < q → 1 ≤ |u| → |u| ≤ x ^ (2 : ℕ) →
        ‖∑ y ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋,
          mellin (q * (y : ℝ) + a) u / ((q * (y : ℝ) + a : ℝ) : ℂ)‖ ≤
            (K / q) * (|u|⁻¹ + N ^ (-δ)) := by
  obtain ⟨δ, K, hδ, hK, hevent⟩ := hlog Blueprint.DerivativeTests_proof τ hτ
  refine ⟨δ, K, hδ, hK, hevent.mono ?_⟩
  intro x hx N lo hi u q a hNpos hN hloN hlohi hhi hq haq hu hux
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let E := |u|⁻¹ + N ^ (-δ)
  let H := K * N * E
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hden : (q : ℝ) * N ≤ (a : ℝ) + q * (⌈lo⌉ : ℤ) := by
    have hloceil : lo ≤ ((⌈lo⌉ : ℤ) : ℝ) := Int.le_ceil lo
    have ha0 : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
    have hmul := mul_le_mul_of_nonneg_left (hloN.trans hloceil) hqpos.le
    linarith
  have hdenpos : 0 < (a : ℝ) + q * (⌈lo⌉ : ℤ) := (mul_pos hqpos hNpos).trans_le hden
  have hpref (c : ℤ) (hc₁ : ⌈lo⌉ ≤ c) (hc₂ : c ≤ ⌊hi⌋) :
      ‖∑ y ∈ Finset.Icc ⌈lo⌉ c, mellin (q * (y : ℝ) + a) u‖ ≤ H := by
    have hlo_c : lo ≤ (c : ℝ) := Int.ceil_le.mp hc₁
    have hc_hi : (c : ℝ) ≤ hi := Int.le_floor.mp hc₂
    have hc_2N : (c : ℝ) ≤ 2 * N := hc_hi.trans hhi
    simpa only [Int.floor_intCast] using
      hx N lo (c : ℝ) u q a hN hloN hlo_c hc_2N hq haq hu hux
  have hweighted := integer_reciprocal_weight_sum_bound ⌈lo⌉ ⌊hi⌋ (a : ℝ) (q : ℝ) H
    (fun y => mellin (q * (y : ℝ) + a) u) hdenpos hqpos.le hH hpref
  calc
    _ = ‖∑ y ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋,
        mellin (q * (y : ℝ) + a) u / (((a : ℝ) + q * (y : ℝ) : ℝ) : ℂ)‖ := by
      simp only [add_comm]
    _ ≤ H / ((a : ℝ) + q * (⌈lo⌉ : ℤ)) := hweighted
    _ ≤ H / ((q : ℝ) * N) :=
      div_le_div_of_nonneg_left hH (mul_pos hqpos hNpos) hden
    _ = (K / q) * (|u|⁻¹ + N ^ (-δ)) := by
      dsimp [H, E]
      field_simp

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LogBoundary
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- A log-phase progression may begin just below its natural scale. That
piece contains at most one integer, with reciprocal mass at most `1/(q*N)`. -/
theorem weighted_log_phase_extended_of_task (hlog : LogPhaseSumTask) (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (N lo hi u : ℝ) (q a : ℕ),
        0 < N → x ^ (τ / 2) ≤ N → N - 1 ≤ lo → lo ≤ hi → hi ≤ 2 * N →
        1 ≤ q → a < q → (q : ℝ) * N ≤ q * lo + a →
        1 ≤ |u| → |u| ≤ x ^ (2 : ℕ) →
        ‖∑ y ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋,
          mellin (q * (y : ℝ) + a) u / ((q * (y : ℝ) + a : ℝ) : ℂ)‖ ≤
            (K / q) * (|u|⁻¹ + N ^ (-δ)) + ((q : ℝ) * N)⁻¹ := by
  classical
  obtain ⟨δ, K, hδ, hK, hevent⟩ := weighted_log_phase_of_task hlog τ hτ
  refine ⟨δ, K, hδ, hK, hevent.mono ?_⟩
  intro x hx N lo hi u q a hNpos hN hlo hlohi hhi hq haq hbase hu hux
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqN : 0 < (q : ℝ) * N := mul_pos hqpos hNpos
  let s := Finset.Icc ⌈lo⌉ ⌊hi⌋
  let f : ℤ → ℂ := fun y =>
    mellin (q * (y : ℝ) + a) u / ((q * (y : ℝ) + a : ℝ) : ℂ)
  let p : ℤ → Prop := fun y => N ≤ (y : ℝ)
  have hs (y : ℤ) (hy : y ∈ s) : lo ≤ (y : ℝ) ∧ (y : ℝ) ≤ hi := by
    exact ⟨Int.ceil_le.mp (Finset.mem_Icc.mp hy).1, Int.le_floor.mp (Finset.mem_Icc.mp hy).2⟩
  have hhighset : s.filter p = Finset.Icc ⌈max lo N⌉ ⌊hi⌋ := by
    ext y
    simp only [s, p, Finset.mem_filter, Finset.mem_Icc, Int.ceil_le, Int.le_floor, max_le_iff]
    tauto
  have hhigh : ‖∑ y ∈ s.filter p, f y‖ ≤ (K / q) * (|u|⁻¹ + N ^ (-δ)) := by
    rw [hhighset]
    by_cases hvalid : max lo N ≤ hi
    · exact hx N (max lo N) hi u q a hNpos hN (le_max_right _ _) hvalid hhi hq haq hu hux
    · have hempty : Finset.Icc ⌈max lo N⌉ ⌊hi⌋ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hylo := Int.ceil_le.mp (Finset.mem_Icc.mp hy).1
        have hyhi := Int.le_floor.mp (Finset.mem_Icc.mp hy).2
        exact hvalid (hylo.trans hyhi)
      rw [hempty, Finset.sum_empty, norm_zero]
      positivity
  have hlowcard : (s.filter (fun y => ¬p y)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    have hylo := hlo.trans (hs y (Finset.mem_filter.mp hy).1).1
    have hzlo := hlo.trans (hs z (Finset.mem_filter.mp hz).1).1
    have hyhi : (y : ℝ) < N := lt_of_not_ge (Finset.mem_filter.mp hy).2
    have hzhi : (z : ℝ) < N := lt_of_not_ge (Finset.mem_filter.mp hz).2
    have hyz : (y : ℝ) < (z : ℝ) + 1 := by linarith
    have hzy : (z : ℝ) < (y : ℝ) + 1 := by linarith
    have hyz' : y < z + 1 := by exact_mod_cast hyz
    have hzy' : z < y + 1 := by exact_mod_cast hzy
    omega
  have hterm (y : ℤ) (hy : y ∈ s) : ‖f y‖ ≤ ((q : ℝ) * N)⁻¹ := by
    have hden : (q : ℝ) * N ≤ q * (y : ℝ) + a :=
      hbase.trans (by gcongr; exact (hs y hy).1)
    have hdenpos : 0 < (q : ℝ) * y + a := hqN.trans_le hden
    dsimp [f]
    rw [norm_div, norm_mellin, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hdenpos]
    simpa only [one_div] using one_div_le_one_div_of_le hqN hden
  have hlow : ‖∑ y ∈ s.filter (fun y => ¬p y), f y‖ ≤ ((q : ℝ) * N)⁻¹ := by
    calc
      _ ≤ ∑ y ∈ s.filter (fun y => ¬p y), ‖f y‖ := norm_sum_le _ _
      _ ≤ ∑ _y ∈ s.filter (fun y => ¬p y), ((q : ℝ) * N)⁻¹ :=
        Finset.sum_le_sum (fun y hy => hterm y (Finset.mem_filter.mp hy).1)
      _ = ((s.filter (fun y => ¬p y)).card : ℝ) * ((q : ℝ) * N)⁻¹ := by simp
      _ ≤ 1 * ((q : ℝ) * N)⁻¹ := by gcongr; exact_mod_cast hlowcard
      _ = _ := one_mul _
  have hsplit : (∑ y ∈ s, f y) = (∑ y ∈ s.filter p, f y) +
      ∑ y ∈ s.filter (fun y => ¬p y), f y := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases h : N ≤ (y : ℝ) <;> simp [p, h]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hhigh hlow)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LongSieve
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

def roughIndicator (z : ℝ) (n : ℕ) : ℝ := if rough z n then 1 else 0

def divisorPolynomial (lam : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, lam d

def characterMellinTerm {r : ℕ} (χ : DirichletCharacter ℂ r) (u : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod r) * mellin n u / (n : ℂ)

theorem characterMellinTerm_norm_le {r : ℕ} (χ : DirichletCharacter ℂ r)
    (u P : ℝ) (n : ℕ) (hP : 0 < P) (hn : P ≤ (n : ℝ)) :
    ‖characterMellinTerm χ u n‖ ≤ P⁻¹ := by
  have hnpos : 0 < (n : ℝ) := hP.trans_le hn
  rw [characterMellinTerm, norm_div, norm_mul, norm_mellin, mul_one,
    Complex.norm_natCast]
  calc
    ‖χ (n : ZMod r)‖ / (n : ℝ) ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_right (χ.norm_le_one _) hnpos.le
    _ ≤ P⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hP hn

/-- Nonnegative sieve error survives interval restriction and a bounded complex weight. -/
theorem rough_replacement_error (s : Finset ℕ) (z P : ℝ) (lam : ℕ → ℝ)
    (f : ℕ → ℂ) (_hP : 0 < P)
    (hupper : ∀ n ∈ s, roughIndicator z n ≤ divisorPolynomial lam n)
    (hf : ∀ n ∈ s, ‖f n‖ ≤ P⁻¹) :
    ‖(∑ n ∈ s.filter (rough z), f n) -
      ∑ n ∈ s, (divisorPolynomial lam n : ℂ) * f n‖ ≤
      (∑ n ∈ s, (divisorPolynomial lam n - roughIndicator z n)) / P := by
  classical
  have hind : (∑ n ∈ s.filter (rough z), f n) =
      ∑ n ∈ s, (roughIndicator z n : ℂ) * f n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : rough z n <;> simp [roughIndicator, h]
  rw [hind, norm_sub_rev, ← Finset.sum_sub_distrib]
  calc
    _ = ‖∑ n ∈ s, ((divisorPolynomial lam n - roughIndicator z n : ℝ) : ℂ) * f n‖ := by
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      push_cast
      ring
    _ ≤ ∑ n ∈ s, ‖((divisorPolynomial lam n - roughIndicator z n : ℝ) : ℂ) * f n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ s, (divisorPolynomial lam n - roughIndicator z n) * P⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      have he : 0 ≤ divisorPolynomial lam n - roughIndicator z n := sub_nonneg.mpr (hupper n hn)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_left (hf n hn) he
    _ = _ := by rw [← Finset.sum_mul]; simp only [div_eq_mul_inv]

/-- Finite divisor expansion retains the full coefficient support. -/
theorem divisor_polynomial_expand (s : Finset ℕ) (D : ℝ) (lam : ℕ → ℝ)
    (f : ℕ → ℂ) (hs : ∀ n ∈ s, 0 < n)
    (hlam : ∀ d, lam d ≠ 0 → 0 < d ∧ (d : ℝ) ≤ D) :
    (∑ n ∈ s, (divisorPolynomial lam n : ℂ) * f n) =
      ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, (lam d : ℂ) * ∑ n ∈ s.filter (fun n => d ∣ n), f n := by
  classical
  have hexpand (n : ℕ) (hn : n ∈ s) :
      (divisorPolynomial lam n : ℂ) =
        ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, if d ∣ n then (lam d : ℂ) else 0 := by
    rw [divisorPolynomial, Complex.ofReal_sum]
    calc
      _ = ∑ d ∈ n.divisors.filter (fun d => d ∈ Finset.Icc 1 ⌊D⌋₊), (lam d : ℂ) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro d hd hnot
        have hz : lam d = 0 := by
          by_contra hz
          have hmem := Finset.mem_Icc.mpr ⟨(hlam d hz).1, Nat.le_floor (hlam d hz).2⟩
          exact hnot (Finset.mem_filter.mpr ⟨hd, hmem⟩)
        simp [hz]
      _ = ∑ d ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d => d ∣ n), (lam d : ℂ) := by
        apply Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hd, _⟩, hI⟩
          exact ⟨hI, hd⟩
        · rintro ⟨hI, hd⟩
          exact ⟨⟨hd, (hs n hn).ne'⟩, hI⟩
      _ = _ := Finset.sum_filter _ _
  calc
    _ = ∑ n ∈ s, ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
        if d ∣ n then (lam d : ℂ) * f n else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hexpand n hn, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> simp
    _ = ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, ∑ n ∈ s,
        if d ∣ n then (lam d : ℂ) * f n else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]

/-- Cancellation on divisor progressions costs the harmonic coefficient mass. -/
theorem divisor_polynomial_bound (s : Finset ℕ) (D B : ℝ) (lam : ℕ → ℝ)
    (f : ℕ → ℂ) (hs : ∀ n ∈ s, 0 < n)
    (hlam : ∀ d, lam d ≠ 0 → 0 < d ∧ (d : ℝ) ≤ D)
    (hbound : ∀ d ∈ Finset.Icc 1 ⌊D⌋₊,
      ‖∑ n ∈ s.filter (fun n => d ∣ n), f n‖ ≤ B / d) :
    ‖∑ n ∈ s, (divisorPolynomial lam n : ℂ) * f n‖ ≤
      B * ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, |lam d| / d := by
  classical
  rw [divisor_polynomial_expand s D lam f hs hlam]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
        ‖(lam d : ℂ) * ∑ n ∈ s.filter (fun n => d ∣ n), f n‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, |lam d| * (B / d) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbound d hd) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LongProgressions
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem characterMellinTerm_residue_factor (d q a y : ℕ) (χ : DirichletCharacter ℂ q)
    (u : ℝ) (hd : 0 < d) (hv : 0 < q * y + a) :
    characterMellinTerm χ u (d * (q * y + a)) =
      (χ (d : ZMod q) * χ (a : ZMod q) * mellin d u / (d : ℂ)) *
        (mellin (q * y + a) u / ((q * y + a : ℕ) : ℂ)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hvR : 0 < ((q * y + a : ℕ) : ℝ) := by exact_mod_cast hv
  have hchar : χ ((q * y + a : ℕ) : ZMod q) = χ (a : ZMod q) := by
    simp
  unfold characterMellinTerm
  simp only [Nat.cast_mul, map_mul]
  rw [mellin_mul _ _ _ hdR hvR, hchar]
  simp only [div_eq_mul_inv, mul_inv_rev]
  push_cast
  ring

theorem residue_factor_norm_le (d q a : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ) :
    ‖χ (d : ZMod q) * χ (a : ZMod q) * mellin d u / (d : ℂ)‖ ≤ (d : ℝ)⁻¹ := by
  rw [norm_div, norm_mul, norm_mul, norm_mellin, mul_one, Complex.norm_natCast]
  have hprod : ‖χ (d : ZMod q)‖ * ‖χ (a : ZMod q)‖ ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul (χ.norm_le_one _) (χ.norm_le_one _) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  simpa only [one_div] using div_le_div_of_nonneg_right hprod (Nat.cast_nonneg d)

/-- §4 divisor progression cancellation after character-class splitting.
The boundary correction remains `1/N`, with N=P/(d*q), and all constants
are independent of d, q and the chosen character. -/
theorem long_progression_of_log_task (hlog : LogPhaseSumTask) (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (P lo hi u : ℝ) (d q : ℕ) (χ : DirichletCharacter ℂ q),
        1 ≤ d → 1 ≤ q → 1 ≤ P / ((d : ℝ) * q) →
        x ^ (τ / 2) ≤ P / ((d : ℝ) * q) →
        P ≤ lo → lo ≤ hi → hi ≤ 2 * P →
        1 ≤ |u| → |u| ≤ x ^ (2 : ℕ) →
        ‖∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun n => d ∣ n),
          characterMellinTerm χ u n‖ ≤
            (K * (|u|⁻¹ + (P / ((d : ℝ) * q)) ^ (-δ)) +
              (P / ((d : ℝ) * q))⁻¹) / d := by
  classical
  obtain ⟨δ, K, hδ, hK, hevent⟩ := weighted_log_phase_extended_of_task hlog τ hτ
  refine ⟨δ, K, hδ, hK, hevent.mono ?_⟩
  intro x hx P lo hi u d q χ hd hq hN1 hNx hPlo hlohi hhi hu hux
  have hdpos : 0 < d := by omega
  have hqpos : 0 < q := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
  let N := P / ((d : ℝ) * q)
  let E := |u|⁻¹ + N ^ (-δ)
  let R := (K / q) * E + ((q : ℝ) * N)⁻¹
  have hNpos : 0 < N := by dsimp [N]; linarith
  have hPpos : 0 < P := by
    have h := (le_div_iff₀ (mul_pos hdR hqR)).mp hN1
    nlinarith [mul_pos hdR hqR]
  have hlo0 : 0 ≤ lo := (hPpos.trans_le hPlo).le
  have hNrel : (q : ℝ) * N = P / d := by dsimp [N]; field_simp
  have hqlo : (q : ℝ) ≤ lo / d := by
    have h := mul_le_mul_of_nonneg_left hN1 hqR.le
    have hPle : P / (d : ℝ) ≤ lo / d := div_le_div_of_nonneg_right hPlo hdR.le
    dsimp [N] at hNrel
    nlinarith [hNrel]
  have hlohiD : lo / (d : ℝ) ≤ hi / d := div_le_div_of_nonneg_right hlohi hdR.le
  have hsum : (∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun n => d ∣ n),
      characterMellinTerm χ u n) =
      ∑ a ∈ Finset.range q,
        ∑ y ∈ Finset.Icc ⌈(lo / d - a) / (q : ℝ)⌉ ⌊(hi / d - a) / (q : ℝ)⌋,
          characterMellinTerm χ u (d * (q * y.toNat + a)) := by
    rw [sum_interval_multiples lo hi d _ hlo0 hlohi hdpos,
      sum_interval_residues (lo / d) (hi / d) q _ hqpos hqlo hlohiD]
  have hclass (a : ℕ) (ha : a ∈ Finset.range q) :
      ‖∑ y ∈ Finset.Icc ⌈(lo / d - a) / (q : ℝ)⌉ ⌊(hi / d - a) / (q : ℝ)⌋,
        characterMellinTerm χ u (d * (q * y.toNat + a))‖ ≤ (d : ℝ)⁻¹ * R := by
    have haq := Finset.mem_range.mp ha
    have haR : (a : ℝ) < q := by exact_mod_cast haq
    let α := (lo / d - a) / (q : ℝ)
    let β := (hi / d - a) / (q : ℝ)
    have hα : (q : ℝ) * α + a = lo / d := by dsimp [α]; field_simp; ring
    have hβ : (q : ℝ) * β + a = hi / d := by dsimp [β]; field_simp; ring
    have hαlow : N - 1 ≤ α := by
      have h := div_le_div_of_nonneg_right hPlo hdR.le
      nlinarith [hNrel]
    have hαβ : α ≤ β := by dsimp [α, β]; gcongr
    have hβhigh : β ≤ 2 * N := by
      have h := div_le_div_of_nonneg_right hhi hdR.le
      rw [mul_div_assoc] at h
      nlinarith [hNrel]
    have hbase : (q : ℝ) * N ≤ q * α + a := by
      rw [hα, hNrel]
      exact div_le_div_of_nonneg_right hPlo hdR.le
    have hphase : ‖∑ y ∈ Finset.Icc ⌈α⌉ ⌊β⌋,
        mellin (q * (y : ℝ) + a) u / ((q * (y : ℝ) + a : ℝ) : ℂ)‖ ≤ R :=
      hx N α β u q a hNpos hNx hαlow hαβ hβhigh hq haq hbase hu hux
    have hy0 (y : ℤ) (hy : y ∈ Finset.Icc ⌈α⌉ ⌊β⌋) : 0 ≤ y := by
      have hylo := Int.ceil_le.mp (Finset.mem_Icc.mp hy).1
      have hαpos : 0 < α := by
        apply (lt_div_iff₀ hqR).mpr
        nlinarith [hqlo]
      have : 0 ≤ (y : ℝ) := (hαpos.trans_le hylo).le
      exact_mod_cast this
    have hfactor : (∑ y ∈ Finset.Icc ⌈α⌉ ⌊β⌋,
        characterMellinTerm χ u (d * (q * y.toNat + a))) =
        (χ (d : ZMod q) * χ (a : ZMod q) * mellin d u / (d : ℂ)) *
          ∑ y ∈ Finset.Icc ⌈α⌉ ⌊β⌋,
            mellin (q * (y : ℝ) + a) u / ((q * (y : ℝ) + a : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      have hyR : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hy0 y hy)
      have hyC : (y.toNat : ℂ) = (y : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (hy0 y hy)
      have hvpos : 0 < q * y.toNat + a := by
        have hylo := Int.ceil_le.mp (Finset.mem_Icc.mp hy).1
        have hden : 0 < (q : ℝ) * y + a := by nlinarith [hqlo]
        have hvR : 0 < ((q * y.toNat + a : ℕ) : ℝ) := by push_cast; rwa [hyR]
        exact_mod_cast hvR
      rw [characterMellinTerm_residue_factor d q a y.toNat χ u hdpos hvpos]
      congr 1
      push_cast
      rw [hyR, hyC]
    rw [hfactor, norm_mul]
    exact mul_le_mul (residue_factor_norm_le d q a χ u) hphase
      (norm_nonneg _) (inv_nonneg.mpr hdR.le)
  rw [hsum]
  calc
    _ ≤ ∑ a ∈ Finset.range q,
        ‖∑ y ∈ Finset.Icc ⌈(lo / d - a) / (q : ℝ)⌉ ⌊(hi / d - a) / (q : ℝ)⌋,
          characterMellinTerm χ u (d * (q * y.toNat + a))‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.range q, (d : ℝ)⁻¹ * R := Finset.sum_le_sum hclass
    _ = (q : ℝ) * ((d : ℝ)⁻¹ * R) := by simp
    _ = (K * E + N⁻¹) / d := by dsimp [R]; field_simp
    _ = _ := rfl

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LongSieveEstimate
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- §4 sieve replacement and harmonic summation. The polynomial is chosen
before the interval, modulus and frequency. Only the divisor-progression
cancellation bound remains as an explicit input. -/
theorem rough_sieve_cancellation (hsieve : Blueprint.RoughPolynomial) :
    ∃ K : ℝ, 0 < K ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → Even h →
      ∀ z : ℝ, 2 ≤ z → ∃ lam : ℕ → ℝ,
        (∀ d, |lam d| ≤ 1) ∧
        (∀ d, lam d ≠ 0 → Squarefree d ∧ (d : ℝ) ≤ z ^ (4 * h + 2) ∧
          d.primeFactors ⊆ Blueprint.primesUpTo z) ∧
        ∀ (P lo hi u B : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r),
          0 < P → 1 ≤ lo → P ≤ lo → lo ≤ hi → hi ≤ 2 * P → 0 ≤ B →
          (∀ d ∈ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊,
            ‖∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun n => d ∣ n),
              characterMellinTerm χ u n‖ ≤ B / d) →
          ‖∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough z),
            characterMellinTerm χ u n‖ ≤
              K * (Real.exp (-(h : ℝ)) + z ^ (4 * h + 2) / P + B * Real.log (2 * z)) := by
  classical
  obtain ⟨K, hK, h₀, hsieve⟩ := hsieve
  refine ⟨K, hK, h₀, ?_⟩
  intro h hh he z hz
  obtain ⟨lam, hcoeff, hsupport, hupper, hharm, herror⟩ := hsieve h hh he z hz
  refine ⟨lam, hcoeff, hsupport, ?_⟩
  intro P lo hi u B r χ hP hlo hPlo hlohi hhi hB hcancel
  let s := Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊
  let D := z ^ (4 * h + 2)
  let f := characterMellinTerm χ u
  have hnlo (n : ℕ) (hn : n ∈ s) : lo ≤ (n : ℝ) :=
    Nat.le_of_ceil_le (Finset.mem_Icc.mp hn).1
  have hnpos (n : ℕ) (hn : n ∈ s) : 0 < n := by
    have : 0 < (n : ℝ) := hP.trans_le (hPlo.trans (hnlo n hn))
    exact_mod_cast this
  have hsup (n : ℕ) (hn : n ∈ s) :
      roughIndicator z n ≤ divisorPolynomial lam n := hupper n (hnpos n hn)
  have hf (n : ℕ) (hn : n ∈ s) : ‖f n‖ ≤ P⁻¹ :=
    characterMellinTerm_norm_le χ u P n hP (hPlo.trans (hnlo n hn))
  have herr := rough_replacement_error s z P lam f hP hsup hf
  have hmass : (∑ n ∈ s, (divisorPolynomial lam n - roughIndicator z n)) ≤
      K * (P * Real.exp (-(h : ℝ)) + D) := by
    apply (herror lo hi hlo hlohi).trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact add_le_add
      (mul_le_mul_of_nonneg_right (by linarith : hi - lo ≤ P) (Real.exp_pos _).le) le_rfl
  have herr' :
      ‖(∑ n ∈ s.filter (rough z), f n) -
        ∑ n ∈ s, (divisorPolynomial lam n : ℂ) * f n‖ ≤
      K * (Real.exp (-(h : ℝ)) + D / P) := by
    apply herr.trans
    calc
      _ ≤ K * (P * Real.exp (-(h : ℝ)) + D) / P :=
        div_le_div_of_nonneg_right hmass hP.le
      _ = _ := by field_simp
  have hlam : ∀ d, lam d ≠ 0 → 0 < d ∧ (d : ℝ) ≤ D := by
    intro d hd
    exact ⟨Nat.pos_of_ne_zero (hsupport d hd).1.ne_zero, (hsupport d hd).2.1⟩
  have hpoly : ‖∑ n ∈ s, (divisorPolynomial lam n : ℂ) * f n‖ ≤
      B * (K * Real.log (2 * z)) := by
    apply (divisor_polynomial_bound s D B lam f hnpos hlam hcancel).trans
    exact mul_le_mul_of_nonneg_left hharm hB
  calc
    _ ≤ ‖(∑ n ∈ s.filter (rough z), f n) -
        ∑ n ∈ s, (divisorPolynomial lam n : ℂ) * f n‖ +
        ‖∑ n ∈ s, (divisorPolynomial lam n : ℂ) * f n‖ := norm_le_norm_sub_add _ _
    _ ≤ K * (Real.exp (-(h : ℝ)) + D / P) + B * (K * Real.log (2 * z)) :=
      add_le_add herr' hpoly
    _ = _ := by dsimp [D]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LongRoughReduction
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- All finite and oscillatory steps of the long rough-integer estimate.
The explicit scale condition `D*q*X ≤ P` makes every divisor progression
long enough, including the one-integer residue boundary correction. -/
theorem rough_long_reduction (hsieve : Blueprint.RoughPolynomial)
    (hlog : LogPhaseSumTask) (τ : ℝ) (hτ : 0 < τ) :
    ∃ Ks δ K : ℝ, 0 < Ks ∧ 0 < δ ∧ 0 < K ∧
      ∃ h₀ : ℕ, ∀ᶠ x : ℝ in atTop,
        ∀ h : ℕ, h₀ ≤ h → Even h → ∀ z : ℝ, 2 ≤ z →
          ∀ (P lo hi u X : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q),
            1 ≤ P → P ≤ lo → lo ≤ hi → hi ≤ 2 * P →
            1 ≤ q → 1 ≤ X → x ^ (τ / 2) ≤ X →
            z ^ (4 * h + 2) * q * X ≤ P →
            1 ≤ |u| → |u| ≤ x ^ (2 : ℕ) →
            ‖∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough z),
              χ (n : ZMod q) * mellin n u / (n : ℂ)‖ ≤
                Ks * (Real.exp (-(h : ℝ)) + z ^ (4 * h + 2) / P +
                  (K * (|u|⁻¹ + X ^ (-δ)) + X⁻¹) * Real.log (2 * z)) := by
  obtain ⟨Ks, hKs, h₀, hsieve⟩ := rough_sieve_cancellation hsieve
  obtain ⟨δ, K, hδ, hK, hevent⟩ := long_progression_of_log_task hlog τ hτ
  refine ⟨Ks, δ, K, hKs, hδ, hK, h₀, hevent.mono ?_⟩
  intro x hx h hh he z hz P lo hi u X q χ hP1 hPlo hlohi hhi hq hX1 hXx hscale hu hux
  obtain ⟨lam, _hcoeff, _hsupport, hsievebound⟩ := hsieve h hh he z hz
  have hPpos : 0 < P := by linarith
  have hXpos : 0 < X := by linarith
  have hqpos : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
  have hD : 0 ≤ z ^ (4 * h + 2) := by positivity
  let B := K * (|u|⁻¹ + X ^ (-δ)) + X⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply hsievebound P lo hi u B q χ hPpos (by linarith) hPlo hlohi hhi hB
  intro d hd
  have hd1 := (Finset.mem_Icc.mp hd).1
  have hdpos : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hdD : (d : ℝ) ≤ z ^ (4 * h + 2) :=
    (Nat.le_floor_iff hD).mp (Finset.mem_Icc.mp hd).2
  have hmul : (d : ℝ) * q * X ≤ P := by
    apply le_trans _ hscale
    gcongr
  have hXN : X ≤ P / ((d : ℝ) * q) := (le_div_iff₀ (mul_pos hdR hqR)).mpr (by nlinarith [hmul])
  have hNpos : 0 < P / ((d : ℝ) * q) := hXpos.trans_le hXN
  have hpower : (P / ((d : ℝ) * q)) ^ (-δ) ≤ X ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos hXpos hXN (by linarith)
  have hinv : (P / ((d : ℝ) * q))⁻¹ ≤ X⁻¹ := inv_anti₀ hXpos hXN
  have h := hx P lo hi u d q χ hd1 hq (hX1.trans hXN) (hXx.trans hXN)
    hPlo hlohi hhi hu hux
  apply h.trans
  apply div_le_div_of_nonneg_right _ hdR.le
  dsimp [B]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpower) hK.le) hinv

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LongScales
section
noncomputable section
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- The selected depth still gives a subpower sieve level uniformly in the
allowed logarithmic character moduli. -/
theorem eventual_rough_level (h₀ : ℕ) (τ C : ℝ) (hτ : 0 < τ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ L x ∧
      (W x ^ (4 * roughDepth h₀ x + 2)) * L x ^ C ≤ x ^ (τ / 4) := by
  let H : ℝ := 8 * h₀ + 18
  have hH : 0 < H := by dsimp [H]; positivity
  have hp := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop (8 * H / τ)
  have hl := Real.tendsto_log_atTop.eventually
    (eventual_log_le_rpow_mul 1 (τ / (8 * C)) (by norm_num) (by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hp, hl] with x hx hp hl
  have hL1 : 1 ≤ L x := hl.1
  have hLpos : 0 < L x := by linarith
  have hlog : Real.log (L x) ≤ τ / (8 * C) * L x := by simpa only [L, Real.rpow_one] using hl.2
  have hClog : C * Real.log (L x) ≤ (τ / 8) * L x := by
    have h := mul_le_mul_of_nonneg_left hlog hC.le
    have heq : C * (τ / (8 * C) * L x) = (τ / 8) * L x := by field_simp
    rwa [heq] at h
  have hHp : H ≤ (τ / 8) * L x ^ (1 / 4 : ℝ) := by
    change 8 * H / τ ≤ L x ^ (1 / 4 : ℝ) at hp
    have h := (div_le_iff₀ hτ).mp hp
    nlinarith
  have hprod : L x ^ (1 / 4 : ℝ) * L x ^ (3 / 4 : ℝ) = L x := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hsmall : H * L x ^ (3 / 4 : ℝ) ≤ (τ / 8) * L x := by
    have h := mul_le_mul_of_nonneg_right hHp (Real.rpow_nonneg hLpos.le (3 / 4 : ℝ))
    nlinarith [hprod]
  have hlevel := (rough_level_exponent_le h₀ x hL1).trans hsmall
  refine ⟨hx, hL1, ?_⟩
  calc
    _ = Real.exp (Real.sqrt (L x) * ((4 * roughDepth h₀ x + 2 : ℕ) : ℝ) +
        C * Real.log (L x)) := by
      rw [W, ← Real.exp_nat_mul, Real.rpow_def_of_pos hLpos, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((τ / 4) * L x) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.rpow_def_of_pos (by linarith : 0 < x)]; dsimp [L]; congr 1; ring

/-- The sieve error decays faster than every prescribed logarithmic power. -/
theorem eventual_rough_depth_error (h₀ : ℕ) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ L x ∧
      Real.exp (-(roughDepth h₀ x : ℝ)) ≤ L x ^ (-A) := by
  have he := Real.tendsto_log_atTop.eventually
    (eventual_log_le_rpow_mul (1 / 4) (2 / A) (by norm_num) (by positivity))
  filter_upwards [he] with x hx
  change 1 ≤ L x ∧ Real.log (L x) ≤ 2 / A * L x ^ (1 / 4 : ℝ) at hx
  have hLpos : 0 < L x := by linarith [hx.1]
  have h := mul_le_mul_of_nonneg_left hx.2 hA.le
  have heq : A * (2 / A * L x ^ (1 / 4 : ℝ)) = 2 * L x ^ (1 / 4 : ℝ) := by field_simp
  rw [heq] at h
  refine ⟨hx.1, ?_⟩
  rw [Real.rpow_def_of_pos hLpos]
  exact Real.exp_le_exp.mpr (by nlinarith [roughDepth_lower h₀ x])

/-- The eventual geometry and the normalized sieve-level error. -/
theorem eventual_rough_geometry (h₀ : ℕ) (τ C : ℝ) (hτ : 0 < τ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ L x ∧ 2 ≤ W x ∧
      ∀ (P : ℝ) (q : ℕ), x ^ τ / 2 ≤ P → (q : ℝ) ≤ L x ^ C →
        1 ≤ P ∧ 1 ≤ x ^ (τ / 2) ∧
          W x ^ (4 * roughDepth h₀ x + 2) * q * x ^ (τ / 2) ≤ P ∧
          W x ^ (4 * roughDepth h₀ x + 2) / P ≤ 2 * x ^ (-(3 * τ / 4)) := by
  have hp := (tendsto_rpow_atTop (by positivity : 0 < τ / 4)).eventually_ge_atTop (2 : ℝ)
  filter_upwards [eventual_rough_level h₀ τ C hτ hC, hp] with x hx hp
  have hxpos : 0 < x := by linarith [hx.1]
  have hLpos : 0 < L x := by linarith [hx.2.1]
  have hs1 : 1 ≤ Real.sqrt (L x) := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hLpos.le).mpr
    simpa using hx.2.1
  have hW2 : 2 ≤ W x := by
    dsimp [W]
    linarith [Real.add_one_le_exp (Real.sqrt (L x))]
  refine ⟨hx.1, hx.2.1, hW2, ?_⟩
  intro P q hP hq
  let D := W x ^ (4 * roughDepth h₀ x + 2)
  have hDpos : 0 < D := by dsimp [D, W]; positivity
  have hLC1 : 1 ≤ L x ^ C := Real.one_le_rpow hx.2.1 hC.le
  have hDq : D * q ≤ x ^ (τ / 4) :=
    (mul_le_mul_of_nonneg_left hq hDpos.le).trans hx.2.2
  have hD : D ≤ x ^ (τ / 4) := by
    apply le_trans _ hx.2.2
    nlinarith [mul_le_mul_of_nonneg_left hLC1 hDpos.le]
  have hxtau : 2 ≤ x ^ τ := hp.trans (Real.rpow_le_rpow_of_exponent_le hx.1 (by linarith))
  have hP1 : 1 ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  have hX1 : 1 ≤ x ^ (τ / 2) := Real.one_le_rpow hx.1 (by positivity)
  have hsplit : x ^ (3 * τ / 4) * x ^ (τ / 4) = x ^ τ := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have hgeom : D * q * x ^ (τ / 2) ≤ P := by
    calc
      _ ≤ x ^ (τ / 4) * x ^ (τ / 2) :=
        mul_le_mul_of_nonneg_right hDq (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (3 * τ / 4) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ τ / 2 := by
        have h := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hxpos.le (3 * τ / 4))
        rw [hsplit] at h
        linarith
      _ ≤ P := hP
  have hratio : x ^ (-(3 * τ / 4)) = x ^ (τ / 4) / x ^ τ := by
    rw [← Real.rpow_sub hxpos]
    congr 1
    ring
  have herr : D / P ≤ 2 * x ^ (-(3 * τ / 4)) := by
    calc
      _ ≤ x ^ (τ / 4) / P := div_le_div_of_nonneg_right hD hPpos.le
      _ ≤ x ^ (τ / 4) / (x ^ τ / 2) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) (by positivity) hP
      _ = _ := by rw [hratio]; field_simp
  exact ⟨hP1, hX1, hgeom, herr⟩

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LongFrequency
section
noncomputable section

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem log_two_W_le (x : ℝ) (hL : 1 ≤ L x) : Real.log (2 * W x) ≤ 2 * L x := by
  have hW : 0 < W x := Real.exp_pos _
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hW.ne', W, Real.log_exp]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : Real.sqrt (L x) ≤ L x := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> nlinarith
  linarith

/-- A logarithmic frequency remains large after a bounded logarithmic shift. -/
theorem shifted_frequency_bound (l B C t σ : ℝ) (hl : 2 ≤ l)
    (hBC : C + 2 ≤ B) (hB2 : 2 ≤ B) (hσ : |σ| ≤ l ^ C) (ht : l ^ B ≤ |t|) :
    1 ≤ |t + σ| ∧ |t + σ|⁻¹ ≤ 2 * l ^ (-B) := by
  have hl1 : 1 ≤ l := by linarith
  have hlpos : 0 < l := by linarith
  have hLCpos : 0 < l ^ C := Real.rpow_pos_of_pos hlpos C
  have hBCpow := Real.rpow_le_rpow_of_exponent_le hl1 hBC
  rw [Real.rpow_add hlpos C 2, Real.rpow_two] at hBCpow
  have hsquare : 2 ≤ l ^ 2 := by nlinarith
  have hshift : 2 * l ^ C ≤ l ^ B := by
    have h := mul_le_mul_of_nonneg_left hsquare hLCpos.le
    linarith
  have hBpow := Real.rpow_le_rpow_of_exponent_le hl1 hB2
  rw [Real.rpow_two] at hBpow
  have htri : |t| ≤ |t + σ| + |σ| := by simpa using abs_add_le (t + σ) (-σ)
  have hu : l ^ B / 2 ≤ |t + σ| := by linarith
  have hu1 : 1 ≤ |t + σ| := by nlinarith
  refine ⟨hu1, ?_⟩
  calc
    _ ≤ (l ^ B / 2)⁻¹ := inv_anti₀ (by positivity) hu
    _ = _ := by rw [Real.rpow_neg hlpos.le]; simp [div_eq_mul_inv]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LongTheorem
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem long_rough_polynomial_of_inputs (hsieve : Blueprint.RoughPolynomial)
    (hlog : LogPhaseSumTask) (τ η C A : ℝ) (hτ : 0 < τ) (_hη : η < 1 / 4)
    (hC : 0 < C) (hA : 0 < A) :
    ∃ B₀ K : ℝ, 0 < B₀ ∧ 0 < K ∧ ∀ᶠ x in atTop,
      ∀ (P lo hi σ t : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r),
        x ^ τ / 2 ≤ P → P ≤ x ^ η → P ≤ lo → lo ≤ hi → hi ≤ 2 * P →
        1 ≤ r → (r : ℝ) ≤ L x ^ C → |σ| ≤ L x ^ C →
        L x ^ B₀ ≤ |t| → |t + σ| ≤ x ^ (2 : ℕ) →
        ‖∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough (W x)),
          χ (n : ZMod r) * mellin n (t + σ) / (n : ℂ)‖ ≤ K * L x ^ (-A) := by
  obtain ⟨Ks, δ, K, hKs, hδ, hK, h₀, hevent⟩ := rough_long_reduction hsieve hlog τ hτ
  let B₀ := max (A + 2) (C + 2)
  let K₀ := Ks * (6 * K + 5)
  have hB₀ : 0 < B₀ := (by linarith : (0 : ℝ) < A + 2).trans_le (le_max_left _ _)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hBA : A + 2 ≤ B₀ := le_max_left _ _
  have hBC : C + 2 ≤ B₀ := le_max_right _ _
  have hB2 : 2 ≤ B₀ := by linarith
  have hL2 := Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)
  refine ⟨B₀, K₀, hB₀, hK₀, ?_⟩
  filter_upwards [hevent, eventual_rough_geometry h₀ τ C hτ hC,
    eventual_rough_depth_error h₀ A hA,
    eventual_negative_power_le_log_power (3 * τ / 4) A (by positivity),
    eventual_negative_power_le_log_power (τ * δ / 2) (A + 1) (by positivity),
    eventual_negative_power_le_log_power (τ / 2) (A + 1) (by positivity), hL2]
    with x he hgeom hdepth hlevel hdelta hinv hL2
  intro P lo hi σ t r χ hP _hPupper hPlo hlohi hhi hr hrbound hσ ht hux
  have hxpos : 0 < x := by linarith [hgeom.1]
  have hLpos : 0 < L x := by linarith [hgeom.2.1]
  obtain ⟨hP1, hX1, hscale, hDP⟩ := hgeom.2.2.2 P r hP hrbound
  have hfreq := shifted_frequency_bound (L x) B₀ C t σ hL2 hBC hB2 hσ ht
  have hfreq' : |t + σ|⁻¹ ≤ 2 * L x ^ (-(A + 1)) := by
    apply hfreq.2.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hgeom.2.1 (by linarith)) (by norm_num)
  have hXdelta : (x ^ (τ / 2)) ^ (-δ) ≤ L x ^ (-(A + 1)) := by
    rw [← Real.rpow_mul hxpos.le]
    convert hdelta.2.2 using 1 <;> ring
  have hXinv : (x ^ (τ / 2))⁻¹ ≤ L x ^ (-(A + 1)) := by
    rw [← Real.rpow_neg hxpos.le]
    exact hinv.2.2
  have hDP' : W x ^ (4 * roughDepth h₀ x + 2) / P ≤ 2 * L x ^ (-A) :=
    hDP.trans (mul_le_mul_of_nonneg_left hlevel.2.2 (by norm_num))
  have hlog : 0 ≤ Real.log (2 * W x) := Real.log_nonneg (by linarith [hgeom.2.2.1])
  have hsum : K * (|t + σ|⁻¹ + (x ^ (τ / 2)) ^ (-δ)) + (x ^ (τ / 2))⁻¹ ≤
      (3 * K + 1) * L x ^ (-(A + 1)) := by
    have h := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hfreq' hXdelta) hK.le) hXinv
    nlinarith
  have hHL : L x ^ (-(A + 1)) * L x = L x ^ (-A) := by
    calc
      _ = L x ^ (-(A + 1)) * L x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = L x ^ (-(A + 1) + 1) := (Real.rpow_add hLpos _ _).symm
      _ = _ := by congr 1; ring
  have hosc : (K * (|t + σ|⁻¹ + (x ^ (τ / 2)) ^ (-δ)) + (x ^ (τ / 2))⁻¹) *
      Real.log (2 * W x) ≤ (6 * K + 2) * L x ^ (-A) := by
    calc
      _ ≤ ((3 * K + 1) * L x ^ (-(A + 1))) * Real.log (2 * W x) :=
        mul_le_mul_of_nonneg_right hsum hlog
      _ ≤ ((3 * K + 1) * L x ^ (-(A + 1))) * (2 * L x) :=
        mul_le_mul_of_nonneg_left (log_two_W_le x hgeom.2.1) (by positivity)
      _ = (6 * K + 2) * (L x ^ (-(A + 1)) * L x) := by ring
      _ = _ := by rw [hHL]
  have hraw := he (roughDepth h₀ x) (roughDepth_ge h₀ x) (roughDepth_even h₀ x)
    (W x) hgeom.2.2.1 P lo hi (t + σ) (x ^ (τ / 2)) r χ hP1 hPlo hlohi hhi hr
    hX1 le_rfl hscale hfreq.1 hux
  calc
    _ ≤ Ks * (Real.exp (-(roughDepth h₀ x : ℝ)) +
        W x ^ (4 * roughDepth h₀ x + 2) / P +
        (K * (|t + σ|⁻¹ + (x ^ (τ / 2)) ^ (-δ)) + (x ^ (τ / 2))⁻¹) *
          Real.log (2 * W x)) := hraw
    _ ≤ Ks * (L x ^ (-A) + 2 * L x ^ (-A) + (6 * K + 2) * L x ^ (-A)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hdepth.2 hDP') hosc) hKs.le
    _ = K₀ * L x ^ (-A) := by dsimp [K₀]; ring

example (hsieve : Blueprint.RoughPolynomial) (hlog : LogPhaseSumTask) :
    Erdos821.Blueprint.Analytic.long_rough_polynomial_statement := @long_rough_polynomial_of_inputs hsieve hlog

end Erdos821.P5Core

end
end
