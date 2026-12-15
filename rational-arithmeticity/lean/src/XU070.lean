module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import XU012
public import XU019
public import XU024
public import XU028
public import XU067
public import XU069
public import XUCommon

@[expose] public section

-- Source module Erdos821.P5Mellin.DerivativeTransfer
section
open MeasureTheory
open scoped BigOperators ContDiff

namespace Erdos821.P5Mellin

open Erdos821.Blueprint.Analytic

noncomputable section

def coordinateEval : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

def expCompDerivativeConstant (hi : ℝ) (bounds : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition n, bounds c.length * (max 1 hi) ^ n

def piExpCompDerivativeConstant (hi : ℝ) (bounds : ℕ → ℝ) (n : ℕ) : ℝ :=
  expCompDerivativeConstant hi bounds n * ‖coordinateEval‖ ^ n

theorem expCompDerivativeConstant_nonneg (hi : ℝ) (bounds : ℕ → ℝ)
    (hbounds : ∀ j, 0 ≤ bounds j) (n : ℕ) :
    0 ≤ expCompDerivativeConstant hi bounds n := by
  apply Finset.sum_nonneg
  intro c hc
  exact mul_nonneg (hbounds c.length) (pow_nonneg (le_trans (by norm_num) (le_max_left 1 hi)) _)

theorem piExpCompDerivativeConstant_nonneg (hi : ℝ) (bounds : ℕ → ℝ)
    (hbounds : ∀ j, 0 ≤ bounds j) (n : ℕ) :
    0 ≤ piExpCompDerivativeConstant hi bounds n := by
  exact mul_nonneg (expCompDerivativeConstant_nonneg hi bounds hbounds n)
    (pow_nonneg (norm_nonneg coordinateEval) _)

theorem exp_comp_iteratedDeriv_bound (x C lo hi : ℝ) (bounds : ℕ → ℝ)
    (Ψ : ℝ → ℂ) (hC : 0 < C)
    (hbounds : ∀ j, 0 ≤ bounds j)
    (hcut : CutoffBound x C lo hi Ψ bounds) (hL : 1 ≤ L x) :
    ∀ n r, ‖iteratedDeriv n (fun u : ℝ => Ψ (Real.exp u)) r‖ ≤
      expCompDerivativeConstant hi bounds n * L x ^ (C * ((n : ℝ) + 1)) := by
  intro n r
  let H : ℝ := max 1 hi
  have hH1 : 1 ≤ H := le_max_left 1 hi
  have hHhi : hi ≤ H := le_max_right 1 hi
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  have hΨsmooth : ContDiff ℝ ∞ Ψ := hcut.1
  have hExpSmooth : ContDiff ℝ ∞ Real.exp := Real.contDiff_exp
  have hΨtsupport : tsupport Ψ ⊆ Set.Icc lo hi := by
    change closure (Function.support Ψ) ⊆ Set.Icc lo hi
    exact closure_minimal hcut.2.1 isClosed_Icc
  have hformula := iteratedDeriv_scomp_eq_sum_orderedFinpartition
    (g := Ψ) (f := Real.exp) (x := r) (i := n)
    (hΨsmooth.contDiffAt) (hExpSmooth.contDiffAt) (by simp : (n : ℕ∞ω) ≤ ∞)
  change ‖iteratedDeriv n (Ψ ∘ Real.exp) r‖ ≤ _
  rw [hformula]
  calc
    _ ≤ ∑ c : OrderedFinpartition n,
        bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := by
      calc
        _ ≤ ∑ c : OrderedFinpartition n,
            ‖(∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r) •
                iteratedDeriv c.length Ψ (Real.exp r)‖ := norm_sum_le _ _
        _ ≤ ∑ c : OrderedFinpartition n,
            bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro c hc
          have hExpDeriv (k : ℕ) : iteratedDeriv k Real.exp r = Real.exp r := by
            simpa using congrFun (iteratedDeriv_exp_const_mul k 1) r
          have hTermBound :
              ‖(∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r) •
                  iteratedDeriv c.length Ψ (Real.exp r)‖ ≤
                bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := by
            by_cases hzero : iteratedDeriv c.length Ψ (Real.exp r) = 0
            · have hnonneg :
                  0 ≤ bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) :=
                mul_nonneg (mul_nonneg (hbounds c.length)
                  (pow_nonneg (le_trans (by norm_num) hH1) _))
                  (Real.rpow_nonneg hLpos.le _)
              simpa [hzero] using hnonneg
            · have hExpLeH : Real.exp r ≤ H := by
                by_contra hnot
                have hgt : H < Real.exp r := lt_of_not_ge hnot
                have hgtHi : hi < Real.exp r := lt_of_le_of_lt hHhi hgt
                have hfd : iteratedFDeriv ℝ c.length Ψ (Real.exp r) ≠ 0 := by
                  intro hfd
                  apply hzero
                  apply norm_eq_zero.mp
                  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfd]
                  simp
                have hts : Real.exp r ∈ tsupport Ψ :=
                  (support_iteratedFDeriv_subset c.length) (Function.mem_support.mpr hfd)
                have hinterval := hΨtsupport hts
                exact (not_le_of_gt hgtHi) hinterval.2
              have hFactor :
                  ‖∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r‖ ≤ H ^ n := by
                rw [show (∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r) =
                  Real.exp r ^ c.length by simp [hExpDeriv]]
                rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.exp_pos r).le _)]
                calc
                  Real.exp r ^ c.length ≤ H ^ c.length :=
                    pow_le_pow_left₀ (Real.exp_pos r).le hExpLeH _
                  _ ≤ H ^ n := by
                    apply pow_le_pow_right₀ hH1
                    exact OrderedFinpartition.length_le c
              have hLogPow :
                  L x ^ (C * ((c.length : ℝ) + 1)) ≤ L x ^ (C * ((n : ℝ) + 1)) := by
                apply Real.rpow_le_rpow_of_exponent_le hL
                have hlen : (c.length : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast OrderedFinpartition.length_le c
                nlinarith
              have hDerivativeNorm :
                  ‖iteratedDeriv c.length Ψ (Real.exp r)‖ ≤
                    bounds c.length * L x ^ (C * ((c.length : ℝ) + 1)) :=
                hcut.2.2 c.length (Real.exp r)
              calc
                _ = ‖∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r‖ *
                      ‖iteratedDeriv c.length Ψ (Real.exp r)‖ := norm_smul _ _
                _ ≤ H ^ n * (bounds c.length * L x ^ (C * ((c.length : ℝ) + 1))) :=
                  mul_le_mul hFactor hDerivativeNorm (norm_nonneg _)
                    (pow_nonneg (le_trans (by norm_num) hH1) _)
                _ ≤ H ^ n * (bounds c.length * L x ^ (C * ((n : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hLogPow (hbounds c.length))
                    (pow_nonneg (le_trans (by norm_num) hH1) _)
                _ = bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := by ring
          exact hTermBound
    _ = expCompDerivativeConstant hi bounds n * L x ^ (C * ((n : ℝ) + 1)) := by
      simp only [expCompDerivativeConstant, H]
      rw [Finset.sum_mul]

theorem pi_exp_comp_iteratedFDeriv_bound (x C lo hi : ℝ) (bounds : ℕ → ℝ)
    (Ψ : ℝ → ℂ) (hC : 0 < C) (hbounds : ∀ j, 0 ≤ bounds j)
    (hcut : CutoffBound x C lo hi Ψ bounds) (hL : 1 ≤ L x) :
    ∀ j y, ‖iteratedFDeriv ℝ j
        ((Ψ ∘ Real.exp) ∘ coordinateEval) y‖ ≤
      piExpCompDerivativeConstant hi bounds j * L x ^ (C * ((j : ℝ) + 1)) := by
  intro j y
  have hscalar := exp_comp_iteratedDeriv_bound x C lo hi bounds Ψ hC hbounds hcut hL j
    (coordinateEval y)
  have hcomp := coordinateEval.iteratedFDeriv_comp_right
    (hcut.1.comp Real.contDiff_exp) y (i := j) (by simp)
  calc
    _ = ‖(iteratedFDeriv ℝ j (Ψ ∘ Real.exp) (coordinateEval y)).compContinuousLinearMap
          (fun _ : Fin j => coordinateEval)‖ := by rw [hcomp]
    _ ≤ ‖iteratedFDeriv ℝ j (Ψ ∘ Real.exp) (coordinateEval y)‖ *
          ∏ _ : Fin j, ‖coordinateEval‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedDeriv j (Ψ ∘ Real.exp) (coordinateEval y)‖ *
          ‖coordinateEval‖ ^ j := by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    _ ≤ expCompDerivativeConstant hi bounds j * L x ^ (C * ((j : ℝ) + 1)) *
          ‖coordinateEval‖ ^ j :=
        mul_le_mul_of_nonneg_right hscalar (pow_nonneg (norm_nonneg _) _)
    _ = piExpCompDerivativeConstant hi bounds j * L x ^ (C * ((j : ℝ) + 1)) := by
        simp only [piExpCompDerivativeConstant]
        ring

end
end Erdos821.P5Mellin

end

-- Source module Erdos821.P5Mellin.FourierBridge
section
namespace Erdos821.P5Mellin

open Erdos821.Blueprint.Analytic

theorem mellinCharacter_eq_fourier (ξ : Fin 1 → ℝ) (t : ℝ) :
    e (∑ i, ξ i * Real.log t) = mellin t (2 * Real.pi * ξ 0) := by
  rw [Erdos821.Blueprint.Analytic.e, Erdos821.Blueprint.Analytic.mellin]
  congr 1
  simp
  ring

end Erdos821.P5Mellin

end

-- Source module Erdos821.P5Mellin.MellinCutoff
section
open MeasureTheory Filter
open scoped BigOperators ContDiff

namespace Erdos821.P5Mellin

open Erdos821.Blueprint.Analytic

noncomputable section

theorem mellinCutoffTask_proof : Erdos821.P5Core.MellinCutoffTask := by
  intro hFourier C lo hi bounds hC hlo hlohi hbounds
  let R : ℝ := |Real.log lo| + |Real.log hi| + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  let bounds₁ : ℕ → ℝ := fun j => piExpCompDerivativeConstant hi bounds j
  have hbounds₁ : ∀ j, 0 ≤ bounds₁ j := by
    intro j
    exact piExpCompDerivativeConstant_nonneg hi bounds hbounds j
  obtain ⟨Cf, K, hCf, hK, hFourierA⟩ :=
    hFourier 1 C R hC hR bounds₁ hbounds₁
  have hCfpos : 0 < Cf := lt_trans hC hCf
  refine ⟨Cf, K, hCfpos, hK, ?_⟩
  intro A hA
  obtain ⟨KA, hKA, hEvent⟩ := hFourierA A hA
  refine ⟨KA, hKA, ?_⟩
  have hLlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := by
    apply Filter.eventually_atTop.2
    refine ⟨Real.exp 1, ?_⟩
    intro x hx
    change 1 ≤ Real.log x
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 1) hx
  filter_upwards [hEvent, hLlarge] with x hx hL
  intro Ψ hcut
  let F : (Fin 1 → ℝ) → ℂ := (Ψ ∘ Real.exp) ∘ coordinateEval
  have hFsmooth : ContDiff ℝ ∞ F := by
    dsimp [F]
    exact (hcut.1.comp Real.contDiff_exp).comp_continuousLinearMap
      (g := coordinateEval)
  have hFsupport : Function.support F ⊆ Metric.closedBall 0 R := by
    intro y hy
    have hFne : F y ≠ 0 := Function.mem_support.mp hy
    have hΨne : Ψ (Real.exp (y 0)) ≠ 0 := by
      simpa [F, coordinateEval] using hFne
    have hinterval := hcut.2.1 (Function.mem_support.mpr hΨne)
    have hloglo : Real.log lo ≤ y 0 := by
      calc
        Real.log lo ≤ Real.log (Real.exp (y 0)) := Real.log_le_log hlo hinterval.1
        _ = y 0 := Real.log_exp _
    have hloghi : y 0 ≤ Real.log hi := by
      calc
        y 0 = Real.log (Real.exp (y 0)) := (Real.log_exp _).symm
        _ ≤ Real.log hi := Real.log_le_log (Real.exp_pos _) hinterval.2
    have habs : |y 0| ≤ R := by
      apply abs_le.mpr
      constructor <;> dsimp [R] <;>
        nlinarith [neg_abs_le (Real.log lo), le_abs_self (Real.log hi),
          abs_nonneg (Real.log lo), abs_nonneg (Real.log hi)]
    have hyNorm : ‖y‖ ≤ R := by
      apply (pi_norm_le_iff_of_nonneg (x := y) (r := R) hR.le).2
      intro i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst i
      change |y 0| ≤ R
      exact habs
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact hyNorm
  have hFderiv : ∀ j y,
      ‖iteratedFDeriv ℝ j F y‖ ≤ bounds₁ j * L x ^ (C * ((j : ℝ) + 1)) := by
    intro j y
    change ‖iteratedFDeriv ℝ j ((Ψ ∘ Real.exp) ∘ coordinateEval) y‖ ≤ _
    exact pi_exp_comp_iteratedFDeriv_bound x C lo hi bounds Ψ hC hbounds hcut hL j y
  obtain ⟨a, ha, hMass, hRepresentation, hTail⟩ :=
    hx  F hFsmooth hFsupport hFderiv
  refine ⟨a, ha, hMass, ?_, hTail⟩
  intro t ht
  let y : Fin 1 → ℝ := fun _ => Real.log t
  calc
    Ψ t = F y := by
      simp [F, y, coordinateEval, Real.exp_log ht]
    _ = ∫ ξ, a ξ * e (∑ i, ξ i * y i) := hRepresentation y
    _ = ∫ ξ, a ξ * mellin t (2 * Real.pi * ξ 0) := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [show e (∑ i, ξ i * y i) = mellin t (2 * Real.pi * ξ 0) by
        simpa [y] using mellinCharacter_eq_fourier ξ t]

end
end Erdos821.P5Mellin

end

-- Source module Erdos821.P5.MellinCutoffBridge
section
namespace Erdos821.P5Core

/-- The accepted logarithmic cutoff separation, with its frequency
threshold fixed before the requested tail precision. -/
theorem mellinCutoffTask_proof : MellinCutoffTask :=
  P5Mellin.mellinCutoffTask_proof

end Erdos821.P5Core

end

-- Source module Erdos821.P5.MellinPairingAlgebra
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

theorem imaginaryPower_eq_mellin (D : ℕ) (ζ : ℝ) :
    imaginaryPower D ζ = mellin D ζ := by
  unfold imaginaryPower Blueprint.Analytic.mellin
  congr 1
  ring

theorem mellin_div (a b v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    mellin (a / b) v = mellin a v * mellin b (-v) := by
  simp only [Blueprint.Analytic.mellin, Real.log_div ha.ne' hb.ne']
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem physicalPatternBody_frequency {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ v : ℝ)
    (ν : Pattern G J F.ell m) (u : G.Aux J) (n n' : ℤ)
    (a b : G.Labels (J + F.ell)) :
    physicalPatternBody (B.model k (ζ - v)) ν u n n' a b =
      mellin (ν.D a u) (-v) * physicalPatternBody (B.model k ζ) ν u n n' a b := by
  let c : ℂ := (ν.physicalTargetMass * (B.model k ζ).damping n *
    (B.model k ζ).damping n' : ℝ) *
      ν.coefficient (G.restrictBig a) (G.restrictBig b) (fun g => u g.val)
  change (if (G.physical (J + F.ell) n a ∧ G.physical (J + F.ell) n' b) ∧
      ν.compatible a b ∧ ν.ban a b u ∧ n' = n + k * (ν.D a u : ℤ)
    then c * imaginaryPower (ν.D a u) (ζ - v) else 0) =
    mellin (ν.D a u) (-v) *
    (if (G.physical (J + F.ell) n a ∧ G.physical (J + F.ell) n' b) ∧
      ν.compatible a b ∧ ν.ban a b u ∧ n' = n + k * (ν.D a u : ℤ)
    then c * imaginaryPower (ν.D a u) ζ else 0)
  by_cases h : (G.physical (J + F.ell) n a ∧ G.physical (J + F.ell) n' b) ∧
    ν.compatible a b ∧ ν.ban a b u ∧ n' = n + k * (ν.D a u : ℤ)
  · rw [if_pos h, if_pos h, imaginaryPower_eq_mellin, imaginaryPower_eq_mellin,
      sub_eq_add_neg, mellin_add]
    ring
  · simp only [if_neg h, mul_zero]

/-- The source multiplier used on an actual dyad. Conjugation supplies the
positive Mellin frequency and the harmonic factor after division by X. -/
def mellinPairingSource (X Z : ℝ) (f : ℤ → ℂ) (v : ℝ) (n : ℤ) : ℂ :=
  ((X : ℂ) / (n : ℂ)) * mellin ((n : ℝ) / Z) (-v) * f n

theorem mellinPairingSource_norm_le (X Z : ℝ) (f : ℤ → ℂ) (v : ℝ)
    (hX : 0 < X) (n : ℤ) (hn : X ≤ (n : ℝ)) :
    ‖mellinPairingSource X Z f v n‖ ≤ ‖f n‖ := by
  have hnpos : 0 < (n : ℝ) := hX.trans_le hn
  have hc : ‖(X : ℂ) / (n : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos hX hnpos)]
    exact (div_le_one hnpos).mpr hn
  simp only [mellinPairingSource, norm_mul, norm_mellin, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

theorem normalized_mellin_gated_term {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ v X Z : ℝ)
    (ν : Pattern G J F.ell m) (u : G.Aux J) (T : Finset ℤ)
    (f g : ℤ → ℂ) (n : ℤ) (a b : G.Labels (J + F.ell))
    (hX : X ≠ 0) (hZ : 0 < Z) (hn : 0 < (n : ℝ)) :
    (X : ℂ)⁻¹ * gatedPatternTerm (B.model k (ζ - v)) ν u T
      (mellinPairingSource X Z f v) g (fun _ _ => 1) n a b =
    (mellin ((n : ℝ) / (Z * (ν.D a u : ℝ))) v / (n : ℂ)) *
      gatedPatternTerm (B.model k ζ) ν u T f g (fun _ _ => 1) n a b := by
  have hD : 0 < (ν.D a u : ℝ) := by
    rw [pattern_D_split]
    exact_mod_cast Nat.mul_pos (sharedProduct_pos ν a) (freeProduct_pos ν u)
  have hphase : mellin ((n : ℝ) / (Z * (ν.D a u : ℝ))) v =
      mellin ((n : ℝ) / Z) v * mellin (ν.D a u) (-v) := by
    rw [show (n : ℝ) / (Z * (ν.D a u : ℝ)) = ((n : ℝ) / Z) / (ν.D a u : ℝ) by ring,
      mellin_div _ _ _ (div_pos hn hZ) hD]
  have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hstarQuot : star ((X : ℂ) / (n : ℂ)) = (X : ℂ) / (n : ℂ) := by simp
  have ht : patternTarget (B.model k (ζ - v)) ν u n a =
      patternTarget (B.model k ζ) ν u n a := rfl
  simp only [gatedPatternTerm, ht, mellinPairingSource, star_mul,
    star_mellin, neg_neg, hstarQuot, one_mul]
  by_cases hT : patternTarget (B.model k ζ) ν u n a ∈ T
  · rw [if_pos hT, if_pos hT, physicalPatternBody_frequency, hphase]
    field_simp [hXC]
  · simp only [if_neg hT, mul_zero]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MellinPatternIntegral
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

def mellinFrequency (ξ : Fin 1 → ℝ) : ℝ := 2 * Real.pi * ξ 0

def mellinGatedTerm {F : FixedData} {G : Blueprint.Graph.PrimeGroups} {J m : ℕ}
    (B : Family F G J m) (k : ℤ) (ζ X Z : ℝ) (ν : Pattern G J F.ell m)
    (u : G.Aux J) (T : Finset ℤ) (f g : ℤ → ℂ) (v : ℝ)
    (n : ℤ) (a b : G.Labels (J + F.ell)) : ℂ :=
  (X : ℂ)⁻¹ * gatedPatternTerm (B.model k (ζ - v)) ν u T
    (mellinPairingSource X Z f v) g (fun _ _ => 1) n a b

theorem mellin_gated_integrable {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ X Z : ℝ)
    (ν : Pattern G J F.ell m) (u : G.Aux J) (T : Finset ℤ)
    (f g : ℤ → ℂ) (n : ℤ) (a b : G.Labels (J + F.ell))
    (hX : X ≠ 0) (hZ : 0 < Z) (hn : 0 < (n : ℝ))
    (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α) :
    Integrable (fun ξ => α ξ * mellinGatedTerm B k ζ X Z ν u T f g
      (mellinFrequency ξ) n a b) := by
  let y := (n : ℝ) / (Z * (ν.D a u : ℝ))
  have hc : Continuous (fun ξ : Fin 1 → ℝ => mellin y (mellinFrequency ξ)) := by
    exact (continuous_mellin y).comp (by unfold mellinFrequency; fun_prop)
  have hi : Integrable (fun ξ : Fin 1 → ℝ => α ξ * mellin y (mellinFrequency ξ)) :=
    hα.mul_bdd (c := 1) hc.aestronglyMeasurable (by filter_upwards with ξ; simp)
  have heq : (fun ξ => α ξ * mellinGatedTerm B k ζ X Z ν u T f g
      (mellinFrequency ξ) n a b) =
      (fun ξ => (α ξ * mellin y (mellinFrequency ξ)) *
        (gatedPatternTerm (B.model k ζ) ν u T f g (fun _ _ => 1) n a b / (n : ℂ))) := by
    funext ξ
    unfold mellinGatedTerm
    rw [normalized_mellin_gated_term B k ζ _ X Z ν u T f g n a b hX hZ hn]
    dsimp only [y]
    ring
  rw [heq]
  exact hi.mul_const _

/-- Fourier inversion inside one physical pattern, with its full product,
ban, physical lists and signed target gate retained. -/
theorem gated_cutoff_eq_mellin_integral {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ X Z : ℝ)
    (ν : Pattern G J F.ell m) (u : G.Aux J) (T : Finset ℤ)
    (f g : ℤ → ℂ) (n : ℤ) (a b : G.Labels (J + F.ell))
    (hX : X ≠ 0) (hZ : 0 < Z) (hn : 0 < (n : ℝ))
    (Ψ : ℝ → ℂ) (α : (Fin 1 → ℝ) → ℂ)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    gatedPatternTerm (B.model k ζ) ν u T f g (harmonicCutoff Ψ Z) n a b =
      ∫ ξ, α ξ * mellinGatedTerm B k ζ X Z ν u T f g (mellinFrequency ξ) n a b := by
  have hD : 0 < (ν.D a u : ℝ) := by
    rw [pattern_D_split]
    exact_mod_cast Nat.mul_pos (sharedProduct_pos ν a) (freeProduct_pos ν u)
  have hw : gatedPatternTerm (B.model k ζ) ν u T f g (harmonicCutoff Ψ Z) n a b =
      Ψ ((n : ℝ) / (Z * (ν.D a u : ℝ))) *
        (gatedPatternTerm (B.model k ζ) ν u T f g (fun _ _ => 1) n a b / (n : ℂ)) := by
    unfold gatedPatternTerm harmonicCutoff
    ring
  rw [hw, hrep _ (div_pos hn (mul_pos hZ hD)), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold mellinGatedTerm
  rw [normalized_mellin_gated_term B k ζ _ X Z ν u T f g n a b hX hZ hn]
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonMellinAlgebra
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- The source sequence after harmonic normalization and cutoff separation.
The mark function and every argument are independent of the free products. -/
def comparisonMellinSource (G : PrimeGroups) (x Y a v : ℝ) (E : Endpoint)
    (mark : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((Y : ℂ) / (n : ℂ)) * mellin n (-a) * mellin ((n : ℝ) / Y) (-v) *
    endpoint G x E n * star (mark n)

def comparisonMellinTarget (G : PrimeGroups) (x a : ℝ) (E : Endpoint)
    (mark : ℕ → ℂ) (n : ℕ) : ℂ :=
  mellin n a * endpoint G x E n * mark n

/-- A unit-norm test on one free product after separating the cutoff. -/
def comparisonMellinTest (U a₁ a₂ v : ℝ) (D : ℕ) : ℂ :=
  mellin D (-a₁ - a₂) * mellin ((D : ℝ) / U) (-v)

@[simp] theorem comparisonMellinTest_norm (U a₁ a₂ v : ℝ) (D : ℕ) :
    ‖comparisonMellinTest U a₁ a₂ v D‖ = 1 := by
  simp [comparisonMellinTest]

theorem comparisonMellinSource_norm (G : PrimeGroups) (x Y a v : ℝ)
    (E : Endpoint) (mark : ℕ → ℂ) (n : ℕ) :
    ‖comparisonMellinSource G x Y a v E mark n‖ =
      |Y| / n * ‖endpoint G x E n‖ * ‖mark n‖ := by
  simp [comparisonMellinSource, Complex.norm_real]

theorem comparisonMellinTarget_norm (G : PrimeGroups) (x a : ℝ)
    (E : Endpoint) (mark : ℕ → ℂ) (n : ℕ) :
    ‖comparisonMellinTarget G x a E mark n‖ = ‖endpoint G x E n‖ * ‖mark n‖ := by
  simp [comparisonMellinTarget]

/-- The cell scale moves entirely into two separate free-product tests. -/
theorem comparison_cutoff_mellin_split (Z UA UB w DA DB v : ℝ)
    (hZ : 0 < Z) (hUA : 0 < UA) (hUB : 0 < UB)
    (hw : 0 < w) (hDA : 0 < DA) (hDB : 0 < DB) :
    mellin (w / (Z * (DA * DB))) v =
      mellin (w / (Z * (UA * UB))) v *
        mellin (DA / UA) (-v) * mellin (DB / UB) (-v) := by
  have hy : w / (Z * (DA * DB)) =
      (w / (Z * (UA * UB))) / ((DA / UA) * (DB / UB)) := by
    field_simp
  rw [hy, mellin_div _ _ _ (div_pos hw (mul_pos hZ (mul_pos hUA hUB)))
    (mul_pos (div_pos hDA hUA) (div_pos hDB hUB)),
    mellin_mul _ _ _ (div_pos hDA hUA) (div_pos hDB hUB)]
  ring

/-- Exact scalar factorization before Fourier inversion. The source and
target sequences use no free product; the two free tests have norm one. -/
theorem comparison_mellin_scalar_factor (G : PrimeGroups) (x Z UA UB a₁ a₂ v : ℝ)
    (E H : Endpoint) (mark₁ mark₂ : ℕ → ℂ) (w w' DA DB : ℕ)
    (hZ : 0 < Z) (hUA : 0 < UA) (hUB : 0 < UB)
    (hw : 0 < w) (hw' : 0 < w') (hDA : 0 < DA) (hDB : 0 < DB) :
    (mellin ((w : ℝ) / (Z * (DA * DB : ℕ))) v / (w : ℂ)) *
      mellin ((w : ℝ) / (DA * DB : ℕ)) a₁ *
      mellin ((w' : ℝ) / (DA * DB : ℕ)) a₂ *
      star (endpoint G x E w) * endpoint G x H w' * (mark₁ w * mark₂ w') =
    (Z * (UA * UB) : ℂ)⁻¹ * comparisonMellinTest UA a₁ a₂ v DA *
      comparisonMellinTest UB a₁ a₂ v DB *
      star (comparisonMellinSource G x (Z * (UA * UB)) a₁ v E mark₁ w) *
      comparisonMellinTarget G x a₂ H mark₂ w' := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hw'R : (0 : ℝ) < w' := by exact_mod_cast hw'
  have hDAR : (0 : ℝ) < DA := by exact_mod_cast hDA
  have hDBR : (0 : ℝ) < DB := by exact_mod_cast hDB
  have hDC : (0 : ℝ) < (DA : ℝ) * DB := mul_pos hDAR hDBR
  have hY : (Z * (UA * UB) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hZ (mul_pos hUA hUB)).ne'
  have hp (a : ℝ) : mellin ((DA : ℝ) * DB) (-a) =
      mellin DA (-a) * mellin DB (-a) := mellin_mul _ _ _ hDAR hDBR
  have hmerge (D : ℝ) : mellin D (-a₁) * mellin D (-a₂) =
      mellin D (-a₁ - a₂) := by rw [← mellin_add]; congr 1
  push_cast
  rw [comparison_cutoff_mellin_split Z UA UB w DA DB v hZ hUA hUB hwR hDAR hDBR,
    mellin_div _ _ _ hwR hDC, mellin_div _ _ _ hw'R hDC, hp a₁, hp a₂]
  simp only [comparisonMellinTest, comparisonMellinSource, comparisonMellinTarget,
    star_mul, star_div₀, star_mellin, neg_neg, star_star, star_natCast]
  have hstarY : star ((Z * (UA * UB) : ℝ) : ℂ) = ((Z * (UA * UB) : ℝ) : ℂ) := by simp
  rw [hstarY]
  have hcancel : (Z * (UA * UB) : ℂ)⁻¹ * ((Z * (UA * UB) : ℝ) : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hY
  have hm : mellin DA (-a₁) * mellin DA (-a₂) *
      (mellin DB (-a₁) * mellin DB (-a₂)) =
      mellin DA (-a₁ - a₂) * mellin DB (-a₁ - a₂) := by
    rw [hmerge, hmerge]
  calc
    _ = ((Z * (UA * UB) : ℂ)⁻¹ * ((Z * (UA * UB) : ℝ) : ℂ)) *
        (mellin ((w : ℝ) / (Z * (UA * UB))) v *
          mellin ((DA : ℝ) / UA) (-v) * mellin ((DB : ℝ) / UB) (-v) *
          mellin w a₁ * mellin w' a₂ * star (endpoint G x E w) *
          endpoint G x H w' * mark₁ w * mark₂ w' / (w : ℂ) *
          (mellin DA (-a₁) * mellin DA (-a₂) *
            (mellin DB (-a₁) * mellin DB (-a₂)))) := by
            rw [hcancel]
            ring
    _ = _ := by
      rw [hm]
      push_cast
      ring


end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LocalEnergyTask
section
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic

def localAdditivePolynomial (s : Finset ℕ) (a : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ s, a n * e (θ * n)

/-- §4 local Fourier to Mellin energy, source eq. local-mellin-energy.
Proof outline: choose a compact smooth bump K of integral one with
|Fourier(K)|≥1/2 on [-1,1]. Plancherel gives the local additive energy
bounded by H⁻² times the squared convolution norm. Only centers v in a
fixed positive multiple of [Y,2Y] contribute. On that range replace
K((n-v)/H) by K(v*log(n/v)/H). Taylor and Cauchy–Schwarz over O(H) integers
give squared normalized error O((H/Y)²)*sqNorm; never use this kernel near
v=0. Put h=H/Y and v=Y*exp(u). Insert a compact cutoff in u, Fourier-expand
its u-dependent amplitude, and integrate by parts twice in u to obtain
(1+|s|)⁻²*(1+|h*t|)⁻ʲ decay (use a larger decay index first).
Minkowski and Plancherel in u leave H⁻²*Y*h²=Y⁻¹, proving this contract.
No arithmetic or unproved blueprint interface is required. -/
def LocalMellinEnergyTask : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ K : ℝ, 0 < K ∧
    ∀ (Y H : ℝ) (s : Finset ℕ) (a : ℕ → ℂ),
      10 ≤ Y → 1 ≤ H → H ≤ Y / 10 →
      (∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      (∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s a θ‖ ^ 2) ≤
        K / Y * (∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a t‖ ^ 2) +
        K * (H / Y) ^ 2 * sqNorm s a

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MarkedEnergyTask
section
noncomputable section
open scoped BigOperators Classical ContDiff
open Filter MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- An invariant endpoint with arbitrary bounded big-label mark weights,
a smooth size cutoff and a fixed Mellin twist. -/
def markedEnergyCoefficient (P : Geometry) (G : PrimeGroups) (x Y v : ℝ)
    (E : Endpoint) (t : Fin G.size → ℕ) (b : Tuple G t → ℂ)
    (Ψ : ℝ → ℂ) (n : ℕ) : ℂ :=
  Ψ ((n : ℝ) / Y) * mellin n v * endpoint G x E n * weightedMarks G P.q t b n

/-- The actual endpoint major-arc energy, source local-energy-target.
This is independent of comparison free draws and their cell costs.
Remove one designated small mark. Outside square multiples the ordered
list bijection gives the exact removal identity; endpoint_square_sum_multiples
and mark_sup make the square-multiple error negligible by Parseval.
Recombine the group part with the residual factor into w=m*p_s*p*r.
Expand the rational phase over gcd classes and all characters of each
quotient (principal and imprimitive included). Apply the accepted
LocalMellinEnergyTask to positive dyads; separate the size cutoff with
the accepted MellinCutoffTask. Fixed divisor moments bound each collapsed
subproduct. Split times into ordinary/exceptional and low/high ranges:
exceptional_times bounds occupied intervals, sparse_residual bounds the
residual maxima, long_rough_polynomial handles high times, and one final
discrepancy exponent handles the low times. Mean squares bound the tail.
The 0.01 scale slack is fixed and is supplied by the lead's comparison
scale asymptotics. No other unfinished P5 task is needed.
Export precisely this proposition; report a defect rather than changing it. -/
def MarkedEndpointEnergyTask : Prop :=
  ∀ (P : Geometry) (R : ℕ) (C A τ η lo hi : ℝ) (bounds : ℕ → ℝ),
    0 < C → 0 < A → 0 < lo → lo < hi → (∀ j, 0 ≤ bounds j) →
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (E : Endpoint) (Y H v : ℝ)
          (t : Fin G.size → ℕ) (b : Tuple G t → ℂ) (Ψ : ℝ → ℂ)
          (r : ℕ) (u : ℤ),
          Admissible P x G → EndpointBound x C τ η E →
          x ^ (0.99 : ℝ) ≤ Y → Y ≤ x ^ (1.01 : ℝ) →
          Real.exp (L x ^ P.c / 2) ≤ H → H ≤ x ^ (0.01 : ℝ) →
          |v| ≤ L x ^ C →
          (∀ g, t g ≤ R) → (∃ g ∈ G.small, 1 ≤ t g) →
          (∀ z, ‖b z‖ ≤ 1) →
          (∀ z z' : Tuple G t, (∀ g, g ∈ G.big → z g = z' g) → b z = b z') →
          CutoffBound x C lo hi Ψ bounds →
          1 ≤ r → (r : ℝ) ≤ L x ^ C → discrepancy x B E.alpha →
          (∫ β in (-1 / H)..(1 / H),
            ‖localAdditivePolynomial (Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊)
              (markedEnergyCoefficient P G x Y v E t b Ψ) ((u : ℝ) / r + β)‖ ^ 2) ≤
            K * Y * L x ^ (-A)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonSmoothEndpoints
section
noncomputable section
open scoped BigOperators Classical ContDiff

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem star_weightedMarks (G : PrimeGroups) (q : ℝ) (t : Fin G.size → ℕ)
    (b : Tuple G t → ℂ) (n : ℕ) :
    star (weightedMarks G q t b n) = weightedMarks G q t (fun z => star (b z)) n := by
  have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
  have hsum : (∑ z : Tuple G t, star (if admissibleMarks G t n z then b z else 0)) =
      ∑ z : Tuple G t, if admissibleMarks G t n z then star (b z) else 0 := by
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hp : admissibleMarks G t n z <;> simp [hp]
  unfold weightedMarks
  simp only [star_mul, star_sum, hreal]
  rw [hsum]
  ring

def comparisonEnergyMark {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (z : Tuple G ν.t) : ℂ :=
  star (comparisonMarkTest ν block side h j χ ((unsharedTupleEquiv ν).symm z))

theorem comparisonEnergyMark_norm_le {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (z : Tuple G ν.t) :
    ‖comparisonEnergyMark ν block side h j χ z‖ ≤ 1 := by
  simpa only [comparisonEnergyMark, norm_star] using comparisonMarkTest_norm_le ν block side h j χ _

theorem comparisonEnergyMark_big_ext {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (z z' : Tuple G ν.t)
    (hzz : ∀ g, g ∈ G.big → z g = z' g) :
    comparisonEnergyMark ν block side h j χ z = comparisonEnergyMark ν block side h j χ z' := by
  apply congrArg star
  apply comparisonMarkTest_big_ext
  intro g
  funext i
  change z g.val _ = z' g.val _
  have hnot : g.val ∉ G.small := of_decide_eq_true g.property
  rw [hzz g.val (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)]

theorem star_comparisonMarkedEndpoint {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (n : ℕ) :
    star (comparisonMarkedEndpoint ν block side h j χ n) =
      weightedMarks G P.q ν.t (comparisonEnergyMark ν block side h j χ) n := by
  unfold comparisonMarkedEndpoint
  rw [unsharedMarkedFunction_eq_weightedMarks, star_weightedMarks]
  rfl

def comparisonSmoothSource (G : PrimeGroups) (x Y a v lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (E : Endpoint) (mark : ℕ → ℂ) (n : ℕ) : ℂ :=
  (comparisonSourceSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) : ℂ) *
    comparisonMellinSource G x Y a v E mark n

def comparisonSmoothTarget (G : PrimeGroups) (x Y a lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (E : Endpoint) (mark : ℕ → ℂ) (n : ℕ) : ℂ :=
  (comparisonTargetSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) : ℂ) *
    comparisonMellinTarget G x a E mark n

theorem comparisonSmoothSource_eq_markedEnergy {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (x Y a v lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (hY : 0 < Y) (E : Endpoint) (n : ℕ) (hn : 0 < n) :
    comparisonSmoothSource G x Y a v lo hi hlo hhi E
      (comparisonMarkedEndpoint ν block side h j χ) n =
      mellin Y v * markedEnergyCoefficient P G x Y (-a - v) E ν.t
        (comparisonEnergyMark ν block side h j χ) (comparisonHarmonicSizeCutoff lo hi hlo hhi) n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold comparisonSmoothSource comparisonMellinSource markedEnergyCoefficient comparisonHarmonicSizeCutoff
  rw [star_comparisonMarkedEndpoint, mellin_div _ _ _ hnR hY]
  have hphase : mellin n (-a) * mellin n (-v) = mellin n (-a - v) := by
    rw [← mellin_add]
    congr 1
  rw [show -(-v) = v by ring]
  push_cast
  have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hNC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hYC, hNC]
  linear_combination hphase * Blueprint.Analytic.mellin Y v * endpoint G x E n *
    weightedMarks G P.q ν.t (comparisonEnergyMark ν block side h j χ) n *
    (comparisonSourceSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) : ℂ)

theorem comparisonSmoothSource_zero_outside (G : PrimeGroups) (x Y a v lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (hY : 0 < Y) (E : Endpoint) (mark : ℕ → ℂ)
    (n : ℕ) (hn : n ∉ comparisonCommonRoots lo hi Y) :
    comparisonSmoothSource G x Y a v lo hi hlo hhi E mark n = 0 := by
  have hz : comparisonSourceSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) = 0 := by
    by_contra hne
    have hp := comparisonSourceSizeCutoff_support lo hi hlo hhi (Function.mem_support.mpr hne)
    apply hn
    apply Finset.mem_Icc.mpr
    constructor
    · exact Nat.ceil_le.mpr ((le_div_iff₀ hY).mp hp.1)
    · exact Nat.le_floor ((div_le_iff₀ hY).mp hp.2)
  simp [comparisonSmoothSource, hz]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonMellinIntegral
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

def separatedComparisonTerm (G : PrimeGroups) (x Y UA UB a₁ a₂ v : ℝ)
    (E H : Endpoint) (mark₁ mark₂ : ℕ → ℂ) (w w' DA DB : ℕ) : ℂ :=
  (Y : ℂ)⁻¹ * comparisonMellinTest UA a₁ a₂ v DA *
    comparisonMellinTest UB a₁ a₂ v DB *
    star (comparisonMellinSource G x Y a₁ v E mark₁ w) *
    comparisonMellinTarget G x a₂ H mark₂ w'

theorem separatedComparisonTerm_integrable (G : PrimeGroups)
    (x Y UA UB a₁ a₂ : ℝ) (E H : Endpoint) (mark₁ mark₂ : ℕ → ℂ)
    (w w' DA DB : ℕ) (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α) :
    Integrable (fun ξ => α ξ * separatedComparisonTerm G x Y UA UB a₁ a₂
      (mellinFrequency ξ) E H mark₁ mark₂ w w' DA DB) := by
  let F := fun ξ : Fin 1 → ℝ => separatedComparisonTerm G x Y UA UB a₁ a₂
    (mellinFrequency ξ) E H mark₁ mark₂ w w' DA DB
  have hc : Continuous F := by
    unfold F separatedComparisonTerm comparisonMellinTest comparisonMellinSource
      comparisonMellinTarget mellinFrequency Blueprint.Analytic.mellin
    fun_prop
  have hn (ξ : Fin 1 → ℝ) : ‖F ξ‖ = ‖F 0‖ := by
    simp only [F, separatedComparisonTerm, norm_mul, comparisonMellinTest_norm,
      mul_one, norm_star, comparisonMellinSource_norm, comparisonMellinTarget_norm]
  exact hα.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun ξ => (hn ξ).le))

/-- Exact cutoff inversion with independent endpoint sequences. -/
theorem stripped_scalar_eq_separated_integral (G : PrimeGroups)
    (x Z UA UB a₁ a₂ : ℝ) (E H : Endpoint) (mark₁ mark₂ : ℕ → ℂ)
    (w w' DA DB : ℕ) (hZ : 0 < Z) (hUA : 0 < UA) (hUB : 0 < UB)
    (hw : 0 < w) (hw' : 0 < w') (hDA : 0 < DA) (hDB : 0 < DB)
    (Ψ : ℝ → ℂ) (α : (Fin 1 → ℝ) → ℂ)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    strippedLiftScalar G x Z a₁ a₂ E H Ψ w w' (DA * DB) * (mark₁ w * mark₂ w') =
      ∫ ξ, α ξ * separatedComparisonTerm G x (Z * (UA * UB)) UA UB a₁ a₂
        (mellinFrequency ξ) E H mark₁ mark₂ w w' DA DB := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hDR : (0 : ℝ) < (DA * DB : ℕ) := by exact_mod_cast Nat.mul_pos hDA hDB
  let C : ℂ := (w : ℂ)⁻¹ * mellin ((w : ℝ) / (DA * DB : ℕ)) a₁ *
    mellin ((w' : ℝ) / (DA * DB : ℕ)) a₂ * star (endpoint G x E w) *
    endpoint G x H w' * (mark₁ w * mark₂ w')
  have he : strippedLiftScalar G x Z a₁ a₂ E H Ψ w w' (DA * DB) *
      (mark₁ w * mark₂ w') = Ψ ((w : ℝ) / (Z * (DA * DB : ℕ))) * C := by
    unfold strippedLiftScalar harmonicCutoff C
    simp only [Int.cast_natCast]
    ring
  rw [he, hrep _ (div_pos hwR (mul_pos hZ hDR)), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  have hf := comparison_mellin_scalar_factor G x Z UA UB a₁ a₂ (mellinFrequency ξ)
    E H mark₁ mark₂ w w' DA DB hZ hUA hUB hw hw' hDA hDB
  change (α ξ * mellin _ _) * C = α ξ * _
  dsimp only [separatedComparisonTerm]
  dsimp only [C]
  push_cast at hf ⊢
  linear_combination α ξ * hf

def separatedComparisonCellCorrelation {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (j : ℤ × ℤ) (χA χB : CharacterIndex Q)
    (x Y a₁ a₂ v : ℝ) (E H : Endpoint) (k : ℤ)
    (s : FreeDraw ν → Finset ℕ) : ℂ :=
  ∑ u : FreeDraw ν with comparisonCellPair ν block h u = j,
    (freeDrawLaw ν u : ℂ) *
      star (charValue χA (comparisonFreeProduct ν block false u)) *
      star (charValue χB (comparisonFreeProduct ν block true u)) *
      ∑ n ∈ s u, separatedComparisonTerm G x Y
        (comparisonCellScale h j.1) (comparisonCellScale h j.2) a₁ a₂ v E H
        (comparisonMarkedEndpoint ν block true h j.2 χB)
        (comparisonMarkedEndpoint ν block false h j.1 χA) n
        ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
        (comparisonFreeProduct ν block false u) (comparisonFreeProduct ν block true u)

/-- Inversion commutes with the actual finite free laws and root sums.
Support is retained explicitly here; removing its dependence on the free
products requires the subsequent smooth size-cutoff step. -/
theorem comparisonCellCorrelation_eq_separated_integral
    {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (j : ℤ × ℤ) (χA χB : CharacterIndex Q)
    (x Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (s : FreeDraw ν → Finset ℕ) (z : SharedDraw ν) (hZ : 0 < Z)
    (hs : ∀ u, comparisonCellPair ν block h u = j →
      ∀ n, n ∈ s u → 0 < n ∧ 0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ))
    (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    comparisonCellCorrelation ν block h j χA χB x Z a₁ a₂ E H Ψ k s =
      ∫ ξ, α ξ * separatedComparisonCellCorrelation ν block h j χA χB
        x (Z * comparisonJointScale h j) a₁ a₂ (mellinFrequency ξ) E H k s := by
  let Y := Z * comparisonJointScale h j
  let f := fun (u : FreeDraw ν) (n : ℕ) (ξ : Fin 1 → ℝ) =>
    separatedComparisonTerm G x Y (comparisonCellScale h j.1) (comparisonCellScale h j.2)
      a₁ a₂ (mellinFrequency ξ) E H
      (comparisonMarkedEndpoint ν block true h j.2 χB)
      (comparisonMarkedEndpoint ν block false h j.1 χA) n
      ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
      (comparisonFreeProduct ν block false u) (comparisonFreeProduct ν block true u)
  have hi (u : FreeDraw ν) (n : ℕ) : Integrable (fun ξ => α ξ * f u n ξ) :=
    separatedComparisonTerm_integrable G x Y _ _ a₁ a₂ E H _ _ n _ _ _ α hα
  have hterm (u : FreeDraw ν) (hu : comparisonCellPair ν block h u = j) (n : ℕ) (hns : n ∈ s u) :
      strippedLiftScalar G x Z a₁ a₂ E H Ψ n
        ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
        (comparisonMarkedEndpoint ν block true h j.2 χB n *
          comparisonMarkedEndpoint ν block false h j.1 χA
            ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat) =
      ∫ ξ, α ξ * f u n ξ := by
    dsimp only [f, Y, comparisonJointScale]
    rw [freeDrawProduct_eq_comparisonProducts ν block u z]
    apply stripped_scalar_eq_separated_integral G x Z _ _ a₁ a₂ E H _ _ n _ _ _ hZ
      (comparisonCellScale_pos _ _) (comparisonCellScale_pos _ _) (hs u hu n hns).1
      (by have hp := (hs u hu n hns).2; rw [freeDrawProduct_eq_comparisonProducts ν block u z] at hp; omega)
      (comparisonFreeProduct_pos _ _ _ _) (comparisonFreeProduct_pos _ _ _ _) Ψ α hrep
  let c := fun u : FreeDraw ν => (freeDrawLaw ν u : ℂ) *
    star (charValue χA (comparisonFreeProduct ν block false u)) *
    star (charValue χB (comparisonFreeProduct ν block true u))
  have hrow (u : FreeDraw ν) (hu : comparisonCellPair ν block h u = j) :
      (∑ n ∈ s u, strippedLiftScalar G x Z a₁ a₂ E H Ψ n
        ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
        (comparisonMarkedEndpoint ν block true h j.2 χB n *
          comparisonMarkedEndpoint ν block false h j.1 χA
            ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat)) =
      ∫ ξ, ∑ n ∈ s u, α ξ * f u n ξ := by
    rw [integral_finsetSum _ (fun n hn => hi u n)]
    apply Finset.sum_congr rfl
    intro n hn
    exact hterm u hu n hn
  have heq : comparisonCellCorrelation ν block h j χA χB x Z a₁ a₂ E H Ψ k s =
      ∑ u : FreeDraw ν with comparisonCellPair ν block h u = j,
        c u * ∫ ξ, ∑ n ∈ s u, α ξ * f u n ξ := by
    unfold comparisonCellCorrelation
    apply Finset.sum_congr rfl
    intro u hu
    rw [hrow u (Finset.mem_filter.mp hu).2]
  rw [heq]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun u hu =>
    (integrable_finsetSum (s u) (fun n hn => hi u n)).const_mul (c u))]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold separatedComparisonCellCorrelation
  simp only [f, Y, c]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro n hn
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonCutoffSeparation
section
noncomputable section
open scoped BigOperators Classical
open Filter MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The coupled cutoff and its root interval are both separated on the
actual comparison cell. The remaining interval depends only on Y=Z*H'. -/
theorem comparison_cutoff_cell_eq_common_separated_integral
    {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (χA χB : CharacterIndex Q) (z : SharedDraw ν)
    (x Z a₁ a₂ lo hi : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hk : |(k : ℝ)| ≤ lo * Z / 8) (hs : Function.support Ψ ⊆ Set.Icc lo hi)
    (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    comparisonCellCorrelation ν block h j χA χB x Z a₁ a₂ E H Ψ k
      (fun u => cutoffRoots lo hi Z (freeDrawProduct ν u)) =
      ∫ ξ, α ξ * separatedComparisonCellCorrelation ν block h j χA χB
        x (Z * comparisonJointScale h j) a₁ a₂ (mellinFrequency ξ) E H k
        (fun _ => comparisonCommonRoots lo hi (Z * comparisonJointScale h j)) := by
  rw [comparisonCellCorrelation_eq_common_roots ν block h hh hwidth j χA χB z
    x Z a₁ a₂ lo hi E H Ψ k hlo hhi hZ hs]
  apply comparisonCellCorrelation_eq_separated_integral ν block h j χA χB
    x Z a₁ a₂ E H Ψ k _ z hZ _ α hα hrep
  intro u hu n hn
  exact comparison_common_root_positivity ν block h hh hwidth j u z hu
    lo hi Z k hlo hZ hk n hn

/-- The comparison separation has fixed Fourier mass and frequency costs
before the requested tail saving. It uses the proved P1 separation input. -/
theorem comparison_cutoff_separation (hsep : Blueprint.FourierSeparation)
    (C lo hi : ℝ) (bounds : ℕ → ℝ)
    (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi) (hb : ∀ j, 0 ≤ bounds j) :
    ∃ Cf K : ℝ, 0 < Cf ∧ 0 < K ∧
      ∀ A : ℝ, 0 < A → ∃ KA : ℝ, 0 < KA ∧
        ∀ᶠ x : ℝ in atTop, ∀ Ψ : ℝ → ℂ,
          CutoffBound x C lo hi Ψ bounds →
          ∃ α : (Fin 1 → ℝ) → ℂ,
            Integrable α ∧ (∫ ξ, ‖α ξ‖) ≤ L x ^ K ∧
            (∫ ξ in {ξ : Fin 1 → ℝ | L x ^ Cf < ‖ξ‖}, ‖α ξ‖) ≤ KA * L x ^ (-A) ∧
            ∀ (P : Geometry) (G : PrimeGroups) (J m Q : ℕ)
              (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
              (h : ℝ) (j : ℤ × ℤ) (χA χB : CharacterIndex Q) (z : SharedDraw ν)
              (Z a₁ a₂ : ℝ) (E H : Endpoint) (k : ℤ),
              0 < h → Real.exp (2 * h) ≤ 2 → 0 < Z → |(k : ℝ)| ≤ lo * Z / 8 →
              comparisonCellCorrelation ν block h j χA χB x Z a₁ a₂ E H Ψ k
                (fun u => cutoffRoots lo hi Z (freeDrawProduct ν u)) =
                ∫ ξ, α ξ * separatedComparisonCellCorrelation ν block h j χA χB
                  x (Z * comparisonJointScale h j) a₁ a₂ (mellinFrequency ξ) E H k
                  (fun _ => comparisonCommonRoots lo hi (Z * comparisonJointScale h j)) := by
  obtain ⟨Cf, K, hCf, hK, hsepA⟩ := mellinCutoffTask_proof hsep C lo hi bounds hC hlo hhi hb
  refine ⟨Cf, K, hCf, hK, ?_⟩
  intro A hA
  obtain ⟨KA, hKA, hcut⟩ := hsepA A hA
  refine ⟨KA, hKA, ?_⟩
  filter_upwards [hcut] with x hx
  intro Ψ hΨ
  obtain ⟨α, hα, hmass, hrep, htail⟩ := hx Ψ hΨ
  refine ⟨α, hα, hmass, htail, ?_⟩
  intro P G J m Q ν block h j χA χB z Z a₁ a₂ E H k hh hwidth hZ hk
  exact comparison_cutoff_cell_eq_common_separated_integral ν block h hh hwidth
    j χA χB z x Z a₁ a₂ lo hi E H Ψ k hlo hhi hZ hk hΨ.2.1 α hα hrep

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SmoothComparisonIntegral
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

def smoothComparisonTerm (G : PrimeGroups) (x Y UA UB a₁ a₂ v lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (E H : Endpoint)
    (mark₁ mark₂ : ℕ → ℂ) (w w' DA DB : ℕ) : ℂ :=
  (Y : ℂ)⁻¹ * comparisonMellinTest UA a₁ a₂ v DA * comparisonMellinTest UB a₁ a₂ v DB *
    star (comparisonSmoothSource G x Y a₁ v lo hi hlo hhi E mark₁ w) *
    comparisonSmoothTarget G x Y a₂ lo hi hlo hhi H mark₂ w'

theorem smoothComparisonTerm_factor (G : PrimeGroups) (x Y UA UB a₁ a₂ v lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (E H : Endpoint)
    (mark₁ mark₂ : ℕ → ℂ) (w w' DA DB : ℕ) :
    smoothComparisonTerm G x Y UA UB a₁ a₂ v lo hi hlo hhi E H mark₁ mark₂ w w' DA DB =
      ((comparisonSourceSizeCutoff lo hi hlo hhi ((w : ℝ) / Y) : ℂ) *
        (comparisonTargetSizeCutoff lo hi hlo hhi ((w' : ℝ) / Y) : ℂ)) *
      separatedComparisonTerm G x Y UA UB a₁ a₂ v E H mark₁ mark₂ w w' DA DB := by
  unfold smoothComparisonTerm comparisonSmoothSource comparisonSmoothTarget separatedComparisonTerm
  have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
  rw [star_mul, hreal]
  ring

theorem smoothComparisonTerm_integrable (G : PrimeGroups) (x Y UA UB a₁ a₂ lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (E H : Endpoint) (mark₁ mark₂ : ℕ → ℂ)
    (w w' DA DB : ℕ) (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α) :
    Integrable (fun ξ => α ξ * smoothComparisonTerm G x Y UA UB a₁ a₂
      (mellinFrequency ξ) lo hi hlo hhi E H mark₁ mark₂ w w' DA DB) := by
  let c : ℂ := (comparisonSourceSizeCutoff lo hi hlo hhi ((w : ℝ) / Y) : ℂ) *
    (comparisonTargetSizeCutoff lo hi hlo hhi ((w' : ℝ) / Y) : ℂ)
  convert (separatedComparisonTerm_integrable G x Y UA UB a₁ a₂ E H mark₁ mark₂
    w w' DA DB α hα).const_mul c using 1
  funext ξ
  rw [smoothComparisonTerm_factor]
  dsimp only [c]
  ring

def smoothComparisonCellCorrelation {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (j : ℤ × ℤ) (χA χB : CharacterIndex Q)
    (x Y a₁ a₂ v lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi)
    (E H : Endpoint) (k : ℤ) : ℂ :=
  ∑ u : FreeDraw ν with comparisonCellPair ν block h u = j,
    (freeDrawLaw ν u : ℂ) *
      star (charValue χA (comparisonFreeProduct ν block false u)) *
      star (charValue χB (comparisonFreeProduct ν block true u)) *
      ∑ n ∈ comparisonCommonRoots lo hi Y,
        smoothComparisonTerm G x Y (comparisonCellScale h j.1) (comparisonCellScale h j.2)
          a₁ a₂ v lo hi hlo hhi E H
          (comparisonMarkedEndpoint ν block true h j.2 χB)
          (comparisonMarkedEndpoint ν block false h j.1 χA) n
          ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
          (comparisonFreeProduct ν block false u) (comparisonFreeProduct ν block true u)

/-- Fixed source/target smooth cutoffs are inserted before inversion.
They equal one on the original cutoff support, and the smoothed source
vanishes outside the common roots. The endpoint sequences are now the
actual smooth coefficients required by the major-arc energy task. -/
theorem comparisonCellCorrelation_eq_smooth_integral
    {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (χA χB : CharacterIndex Q) (z : SharedDraw ν)
    (x Z a₁ a₂ lo hi : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hk : |(k : ℝ)| ≤ lo * Z / 8) (hs : Function.support Ψ ⊆ Set.Icc lo hi)
    (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    comparisonCellCorrelation ν block h j χA χB x Z a₁ a₂ E H Ψ k
      (fun u => cutoffRoots lo hi Z (freeDrawProduct ν u)) =
      ∫ ξ, α ξ * smoothComparisonCellCorrelation ν block h j χA χB
        x (Z * comparisonJointScale h j) a₁ a₂ (mellinFrequency ξ) lo hi hlo hhi E H k := by
  let Y := Z * comparisonJointScale h j
  have hY : 0 < Y := mul_pos hZ (comparisonJointScale_pos h j)
  let f := fun (u : FreeDraw ν) (n : ℕ) (ξ : Fin 1 → ℝ) =>
    smoothComparisonTerm G x Y (comparisonCellScale h j.1) (comparisonCellScale h j.2)
      a₁ a₂ (mellinFrequency ξ) lo hi hlo hhi E H
      (comparisonMarkedEndpoint ν block true h j.2 χB)
      (comparisonMarkedEndpoint ν block false h j.1 χA) n
      ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
      (comparisonFreeProduct ν block false u) (comparisonFreeProduct ν block true u)
  have hiF (u : FreeDraw ν) (n : ℕ) : Integrable (fun ξ => α ξ * f u n ξ) :=
    smoothComparisonTerm_integrable G x Y _ _ a₁ a₂ lo hi hlo hhi E H _ _ n _ _ _ α hα
  have hterm (u : FreeDraw ν) (hu : comparisonCellPair ν block h u = j)
      (n : ℕ) (hn : n ∈ comparisonCommonRoots lo hi Y) :
      strippedLiftScalar G x Z a₁ a₂ E H Ψ n
        ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
        (comparisonMarkedEndpoint ν block true h j.2 χB n *
          comparisonMarkedEndpoint ν block false h j.1 χA
            ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat) = ∫ ξ, α ξ * f u n ξ := by
    let n' := ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
    let c : ℂ := (comparisonSourceSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) : ℂ) *
      (comparisonTargetSizeCutoff lo hi hlo hhi ((n' : ℝ) / Y) : ℂ)
    have hpos := comparison_common_root_positivity ν block h hh hwidth j u z hu
      lo hi Z k hlo hZ hk n hn
    have hscaled : c * (strippedLiftScalar G x Z a₁ a₂ E H Ψ n n' (freeDrawProduct ν u) *
        (comparisonMarkedEndpoint ν block true h j.2 χB n *
          comparisonMarkedEndpoint ν block false h j.1 χA n')) =
        strippedLiftScalar G x Z a₁ a₂ E H Ψ n n' (freeDrawProduct ν u) *
        (comparisonMarkedEndpoint ν block true h j.2 χB n *
          comparisonMarkedEndpoint ν block false h j.1 χA n') := by
      by_cases hΨ : Ψ ((n : ℝ) / (Z * freeDrawProduct ν u)) = 0
      · simp [strippedLiftScalar, harmonicCutoff, hΨ]
      · have hroot := cutoffRoots_of_nonzero lo hi Z _ n Ψ hZ (freeDrawProduct_pos ν u)
          (hlo.trans hhi) hs hΨ
        have hr := comparison_cutoff_source_target_ranges ν block h hh hwidth j u z hu
          lo hi Z k hlo hhi hZ (by nlinarith [mul_pos hlo hZ]) n hroot
        have hcs := comparisonSourceSizeCutoff_one lo hi hlo hhi ((n : ℝ) / Y)
          ⟨(le_div_iff₀ hY).mpr hr.1, (div_le_iff₀ hY).mpr hr.2.1⟩
        have hct := comparisonTargetSizeCutoff_one lo hi hlo hhi ((n' : ℝ) / Y)
          ⟨(le_div_iff₀ hY).mpr hr.2.2.2.1, (div_le_iff₀ hY).mpr hr.2.2.2.2⟩
        simp only [c, hcs, hct, Complex.ofReal_one, one_mul]
    have hre : strippedLiftScalar G x Z a₁ a₂ E H Ψ n n' (freeDrawProduct ν u) *
        (comparisonMarkedEndpoint ν block true h j.2 χB n *
          comparisonMarkedEndpoint ν block false h j.1 χA n') =
        ∫ ξ, α ξ * separatedComparisonTerm G x Y (comparisonCellScale h j.1)
          (comparisonCellScale h j.2) a₁ a₂ (mellinFrequency ξ) E H
          (comparisonMarkedEndpoint ν block true h j.2 χB)
          (comparisonMarkedEndpoint ν block false h j.1 χA) n n'
          (comparisonFreeProduct ν block false u) (comparisonFreeProduct ν block true u) := by
      rw [freeDrawProduct_eq_comparisonProducts ν block u z]
      apply stripped_scalar_eq_separated_integral G x Z _ _ a₁ a₂ E H _ _ n n' _ _ hZ
        (comparisonCellScale_pos _ _) (comparisonCellScale_pos _ _) hpos.1
        (by dsimp [n']; omega) (comparisonFreeProduct_pos _ _ _ _)
        (comparisonFreeProduct_pos _ _ _ _) Ψ α hrep
    change _ = ∫ ξ, α ξ * f u n ξ
    rw [← hscaled, hre, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp only [f]
    rw [smoothComparisonTerm_factor]
    dsimp only [c, n']
    ring
  rw [comparisonCellCorrelation_eq_common_roots ν block h hh hwidth j χA χB z
    x Z a₁ a₂ lo hi E H Ψ k hlo hhi hZ hs]
  unfold comparisonCellCorrelation
  let c := fun u : FreeDraw ν => (freeDrawLaw ν u : ℂ) *
    star (charValue χA (comparisonFreeProduct ν block false u)) *
    star (charValue χB (comparisonFreeProduct ν block true u))
  have hrow (u : FreeDraw ν) (hu : comparisonCellPair ν block h u = j) :
      (∑ n ∈ comparisonCommonRoots lo hi Y, strippedLiftScalar G x Z a₁ a₂ E H Ψ n
        ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
        (comparisonMarkedEndpoint ν block true h j.2 χB n *
          comparisonMarkedEndpoint ν block false h j.1 χA
            ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat)) =
      ∫ ξ, ∑ n ∈ comparisonCommonRoots lo hi Y, α ξ * f u n ξ := by
    rw [integral_finsetSum _ (fun n hn => hiF u n)]
    apply Finset.sum_congr rfl
    intro n hn
    exact hterm u hu n hn
  have heq : (∑ u : FreeDraw ν with comparisonCellPair ν block h u = j, c u * ∑ n ∈
      comparisonCommonRoots lo hi Y, strippedLiftScalar G x Z a₁ a₂ E H Ψ n
        ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
        (comparisonMarkedEndpoint ν block true h j.2 χB n *
          comparisonMarkedEndpoint ν block false h j.1 χA
            ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat)) =
      ∑ u : FreeDraw ν with comparisonCellPair ν block h u = j,
        c u * ∫ ξ, ∑ n ∈ comparisonCommonRoots lo hi Y, α ξ * f u n ξ := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [hrow u (Finset.mem_filter.mp hu).2]
  change (∑ u : FreeDraw ν with comparisonCellPair ν block h u = j, c u * _) = _
  rw [heq]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun u hu =>
    (integrable_finsetSum _ (fun n hn => hiF u n)).const_mul (c u))]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold smoothComparisonCellCorrelation
  simp only [c, f, Y]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro n hn
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FourierArcTask
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic

def integerAdditivePolynomial (s : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ s, a n * e (θ * n)

/-- Pure finite Fourier identities and the abstract major/minor arc bound.
No arithmetic, P5 energy, free-product law or other unfinished task is an
input. First prove integral_0^1 e(theta*n)=if n=0 then 1 else 0 from
intervalIntegral.integral_exp_mul_complex and exp_int_mul_two_pi_mul_I,
or from AddCircle Fourier orthogonality. Expand the finite sums to prove
the two identities. For the last bound split [0,1] into the finite union
of the arcs and its complement. On the complement use the pointwise
minor bound and integral Cauchy--Schwarz. On the union use norm M<=1,
nonnegative finite-union domination, and Cauchy--Schwarz on each arc;
the restricted G square integral is at most its global B bound.
Arcs crossing 0 or 1 are allowed because only their intersection with
[0,1] is used. Delta=0 and empty finite supports/arc sets are included.
Export exactly this proposition and audit all three components. -/
def FourierArcTask : Prop :=
  (∀ (s t : Finset ℤ) (a b : ℤ → ℂ) (d : ℤ),
    (∑ n ∈ s, ∑ m ∈ t, if m = n + d then star (a n) * b m else 0) =
      ∫ θ in (0 : ℝ)..1,
        star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ *
          e (-θ * d)) ∧
  (∀ (s : Finset ℤ) (a : ℤ → ℂ),
    (∫ θ in (0 : ℝ)..1, ‖integerAdditivePolynomial s a θ‖ ^ 2) =
      ∑ n ∈ s, ‖a n‖ ^ 2) ∧
  (∀ (F G M : ℝ → ℂ) (centers : Finset ℝ) (Δ A B E ε : ℝ),
    Continuous F → Continuous G → Continuous M →
    0 ≤ Δ → 0 ≤ A → 0 ≤ B → 0 ≤ E → 0 ≤ ε →
    (∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 2) ≤ A →
    (∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) ≤ B →
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖M θ‖ ≤ 1) →
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ c ∈ centers, Δ < |θ - c|) → ‖M θ‖ ≤ ε) →
    (∀ c ∈ centers, (∫ θ in (c - Δ)..(c + Δ), ‖F θ‖ ^ 2) ≤ E) →
    ‖∫ θ in (0 : ℝ)..1, star (F θ) * G θ * M θ‖ ≤
      ε * Real.sqrt A * Real.sqrt B +
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.IntegerComparisonSupport
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic

def natIntegerSupport (s : Finset ℕ) : Finset ℤ :=
  s.map (⟨fun n => (n : ℤ), Int.ofNat_injective⟩ : ℕ ↪ ℤ)

def natIntegerCoefficient (a : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then a n.toNat else 0

@[simp] theorem natIntegerCoefficient_nat (a : ℕ → ℂ) (n : ℕ) :
    natIntegerCoefficient a (n : ℤ) = a n := by
  simp [natIntegerCoefficient]

theorem sum_natIntegerSupport (s : Finset ℕ) (f : ℤ → ℂ) :
    (∑ n ∈ natIntegerSupport s, f n) = ∑ n ∈ s, f (n : ℤ) := by
  simp [natIntegerSupport, Finset.sum_map]

theorem integerAdditivePolynomial_nat (s : Finset ℕ) (a : ℕ → ℂ) (θ : ℝ) :
    integerAdditivePolynomial (natIntegerSupport s) (natIntegerCoefficient a) θ =
      localAdditivePolynomial s a θ := by
  simp [integerAdditivePolynomial, natIntegerSupport, Finset.sum_map,
    localAdditivePolynomial]

theorem integerCoefficient_square_sum (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ natIntegerSupport s, ‖natIntegerCoefficient a n‖ ^ 2) = sqNorm s a := by
  simp [natIntegerSupport, Finset.sum_map, sqNorm]

theorem localAdditivePolynomial_continuous (s : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (localAdditivePolynomial s a) := by
  unfold localAdditivePolynomial e
  fun_prop

def comparisonTargetRoots (lo hi Y : ℝ) : Finset ℕ :=
  Finset.Icc ⌈lo / 4 * Y⌉₊ ⌊(2 * hi + 5 * lo / 4) * Y⌋₊

theorem comparisonSmoothTarget_zero_outside (G : PrimeGroups) (x Y a lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (hY : 0 < Y) (E : Endpoint) (mark : ℕ → ℂ)
    (n : ℕ) (hn : n ∉ comparisonTargetRoots lo hi Y) :
    comparisonSmoothTarget G x Y a lo hi hlo hhi E mark n = 0 := by
  have hz : comparisonTargetSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) = 0 := by
    by_contra hne
    have hp := comparisonTargetSizeCutoff_support lo hi hlo hhi
      (Function.mem_support.mpr hne)
    apply hn
    apply Finset.mem_Icc.mpr
    exact ⟨Nat.ceil_le.mpr ((le_div_iff₀ hY).mp hp.1),
      Nat.le_floor ((div_le_iff₀ hY).mp hp.2)⟩
  simp [comparisonSmoothTarget, hz]

/-- The finite integer pairing includes exactly the positive shifted target.
The target coefficient vanishes off its fixed finite support. -/
theorem natural_shift_eq_integer_pairing (s t : Finset ℕ) (a b : ℕ → ℂ) (d : ℤ)
    (hpos : ∀ n ∈ s, 0 ≤ (n : ℤ) + d)
    (hb : ∀ n, n ∉ t → b n = 0) :
    (∑ n ∈ s, star (a n) * b ((n : ℤ) + d).toNat) =
      ∑ n ∈ natIntegerSupport s, ∑ m ∈ natIntegerSupport t,
        if m = n + d then star (natIntegerCoefficient a n) *
          natIntegerCoefficient b m else 0 := by
  rw [sum_natIntegerSupport]
  simp_rw [sum_natIntegerSupport, natIntegerCoefficient_nat]
  apply Finset.sum_congr rfl
  intro n hn
  have hd : (((n : ℤ) + d).toNat : ℤ) = (n : ℤ) + d :=
    Int.toNat_of_nonneg (hpos n hn)
  symm
  rw [Finset.sum_eq_single ((n : ℤ) + d).toNat]
  · simp [hd]
  · intro m hm hmn
    have hne : (m : ℤ) ≠ (n : ℤ) + d := by
      intro heq
      apply hmn
      exact_mod_cast heq.trans hd.symm
    simp [hne]
  · intro hnot
    simp [hd, hb _ hnot]

theorem natural_shift_eq_fourier_integral (hfourier : FourierArcTask)
    (s t : Finset ℕ) (a b : ℕ → ℂ) (d : ℤ)
    (hpos : ∀ n ∈ s, 0 ≤ (n : ℤ) + d)
    (hb : ∀ n, n ∉ t → b n = 0) :
    (∑ n ∈ s, star (a n) * b ((n : ℤ) + d).toNat) =
      ∫ θ in (0 : ℝ)..1,
        star (localAdditivePolynomial s a θ) * localAdditivePolynomial t b θ *
          e (-θ * d) := by
  rw [natural_shift_eq_integer_pairing s t a b d hpos hb, hfourier.1]
  simp_rw [integerAdditivePolynomial_nat]

theorem natural_fourier_parseval (hfourier : FourierArcTask)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (∫ θ in (0 : ℝ)..1, ‖localAdditivePolynomial s a θ‖ ^ 2) = sqNorm s a := by
  have h := hfourier.2.1 (natIntegerSupport s) (natIntegerCoefficient a)
  simp_rw [integerAdditivePolynomial_nat] at h
  exact h.trans (integerCoefficient_square_sum s a)

theorem finite_shift_law_eq_fourier_integral (hfourier : FourierArcTask)
    {ι : Type*} (U : Finset ι) (w : ι → ℂ) (d : ι → ℤ)
    (s t : Finset ℕ) (a b : ℕ → ℂ)
    (hpos : ∀ u ∈ U, ∀ n ∈ s, 0 ≤ (n : ℤ) + d u)
    (hb : ∀ n, n ∉ t → b n = 0) :
    (∑ u ∈ U, w u * ∑ n ∈ s, star (a n) * b ((n : ℤ) + d u).toNat) =
      ∫ θ in (0 : ℝ)..1,
        star (localAdditivePolynomial s a θ) * localAdditivePolynomial t b θ *
          (∑ u ∈ U, w u * e (-θ * d u)) := by
  have hi (u : ι) : IntervalIntegrable
      (fun θ => w u * (star (localAdditivePolynomial s a θ) *
        localAdditivePolynomial t b θ * e (-θ * d u))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (((localAdditivePolynomial_continuous s a).star.mul
      (localAdditivePolynomial_continuous t b)).mul (by unfold e; fun_prop))
  calc
    _ = ∑ u ∈ U, w u * ∫ θ in (0 : ℝ)..1,
        star (localAdditivePolynomial s a θ) * localAdditivePolynomial t b θ *
          e (-θ * d u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [natural_shift_eq_fourier_integral hfourier s t a b (d u) (hpos u hu) hb]
    _ = ∫ θ in (0 : ℝ)..1, ∑ u ∈ U, w u *
        (star (localAdditivePolynomial s a θ) * localAdditivePolynomial t b θ *
          e (-θ * d u)) := by
      simp_rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_finsetSum (fun u hu => hi u)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonEnergyTransport
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem comparisonCommonRoots_pos (lo hi Y : ℝ) (hlo : 0 < lo) (hY : 0 < Y)
    (n : ℕ) (hn : n ∈ comparisonCommonRoots lo hi Y) : 0 < n := by
  have hnlo : lo / 2 * Y ≤ (n : ℝ) :=
    Nat.le_of_ceil_le (Finset.mem_Icc.mp hn).1
  have hp : (0 : ℝ) < n := (by positivity : 0 < lo / 2 * Y).trans_le hnlo
  exact_mod_cast hp

/-- The source Fourier polynomial differs from the exact energy polynomial
by a unit scalar, independent of the additive frequency. -/
theorem comparison_source_polynomial_eq_markedEnergy
    {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (x Y a v lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (hY : 0 < Y) (E : Endpoint) (θ : ℝ) :
    localAdditivePolynomial (comparisonCommonRoots lo hi Y)
      (comparisonSmoothSource G x Y a v lo hi hlo hhi E
        (comparisonMarkedEndpoint ν block side h j χ)) θ =
      mellin Y v * localAdditivePolynomial (comparisonCommonRoots lo hi Y)
        (markedEnergyCoefficient P G x Y (-a - v) E ν.t
          (comparisonEnergyMark ν block side h j χ)
          (comparisonHarmonicSizeCutoff lo hi hlo hhi)) θ := by
  unfold localAdditivePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [comparisonSmoothSource_eq_markedEnergy ν block side h j χ x Y a v lo hi
    hlo hhi hY E n (comparisonCommonRoots_pos lo hi Y hlo hY n hn)]
  ring

theorem comparison_source_polynomial_norm_eq_markedEnergy
    {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (x Y a v lo hi : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (hY : 0 < Y) (E : Endpoint) (θ : ℝ) :
    ‖localAdditivePolynomial (comparisonCommonRoots lo hi Y)
      (comparisonSmoothSource G x Y a v lo hi hlo hhi E
        (comparisonMarkedEndpoint ν block side h j χ)) θ‖ =
      ‖localAdditivePolynomial (comparisonCommonRoots lo hi Y)
        (markedEnergyCoefficient P G x Y (-a - v) E ν.t
          (comparisonEnergyMark ν block side h j χ)
          (comparisonHarmonicSizeCutoff lo hi hlo hhi)) θ‖ := by
  rw [comparison_source_polynomial_eq_markedEnergy ν block side h j χ x Y a v lo hi
    hlo hhi hY E θ, norm_mul, norm_mellin, one_mul]

theorem interval_energy_translate (F : ℝ → ℂ) (c Δ : ℝ) :
    (∫ θ in (c - Δ)..(c + Δ), ‖F θ‖ ^ 2) =
      ∫ β in (-Δ)..Δ, ‖F (c + β)‖ ^ 2 := by
  simpa only [sub_eq_add_neg] using
    (intervalIntegral.integral_comp_add_left (fun θ => ‖F θ‖ ^ 2)
      (a := -Δ) (b := Δ) c).symm

theorem comparison_source_arc_energy_eq_markedEnergy
    {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (x Y a v lo hi c Δ : ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (hY : 0 < Y) (E : Endpoint) :
    (∫ θ in (c - Δ)..(c + Δ),
      ‖localAdditivePolynomial (comparisonCommonRoots lo hi Y)
        (comparisonSmoothSource G x Y a v lo hi hlo hhi E
          (comparisonMarkedEndpoint ν block side h j χ)) θ‖ ^ 2) =
      ∫ β in (-Δ)..Δ,
        ‖localAdditivePolynomial (comparisonCommonRoots lo hi Y)
          (markedEnergyCoefficient P G x Y (-a - v) E ν.t
            (comparisonEnergyMark ν block side h j χ)
            (comparisonHarmonicSizeCutoff lo hi hlo hhi)) (c + β)‖ ^ 2 := by
  simp_rw [comparison_source_polynomial_norm_eq_markedEnergy ν block side h j χ
    x Y a v lo hi hlo hhi hY E]
  exact interval_energy_translate _ c Δ

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonEnergyExponents
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Increasing the fixed logarithmic exponent preserves all endpoint data. -/
theorem comparison_endpoint_bound_enlarge (x C C' τ η : ℝ) (E : Endpoint)
    (hL : 1 ≤ L x) (hC : C ≤ C') (hE : EndpointBound x C τ η E) :
    EndpointBound x C' τ η E := by
  obtain ⟨hτ, hτη, hη, hc, hr, hmod, hσ₀, hσ₁, hlo, hI, hhi⟩ := hE
  have hp := Real.rpow_le_rpow_of_exponent_le hL hC
  exact ⟨hτ, hτη, hη, fun n => ⟨(hc n).1.trans hp, (hc n).2.trans hp⟩,
    hr, hmod.trans hp, hσ₀.trans hp, hσ₁.trans hp, hlo, hI, hhi⟩

theorem comparison_energy_frequency_bound (x C Cv a v : ℝ) (hL : 2 ≤ L x)
    (ha : |a| ≤ L x ^ C) (hv : |v| ≤ L x ^ Cv) :
    |-a - v| ≤ L x ^ (max C Cv + 1) := by
  have hL1 : 1 ≤ L x := by linarith
  have hLp : 0 < L x := by linarith
  have ha' := ha.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left C Cv))
  have hv' := hv.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right C Cv))
  calc
    _ = |a + v| := by rw [show -a - v = -(a + v) by ring, abs_neg]
    _ ≤ |a| + |v| := abs_add_le _ _
    _ ≤ 2 * L x ^ (max C Cv) := by linarith
    _ ≤ L x * L x ^ (max C Cv) :=
      mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hLp.le _)
    _ = _ := by rw [Real.rpow_add hLp, Real.rpow_one]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.RationalArcCenters
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core

/-- Includes centers just outside [0,1], so boundary arcs are retained. -/
def rationalArcCenters (R : ℕ) : Finset ℝ :=
  (Finset.Icc 1 R).biUnion fun r =>
    (Finset.Icc (-(r : ℤ)) (2 * (r : ℤ))).image (fun u : ℤ => (u : ℝ) / r)

theorem rationalArcCenters_mem (R r : ℕ) (u : ℤ) (hr : 1 ≤ r) (hrR : r ≤ R)
    (hu : -(r : ℤ) ≤ u ∧ u ≤ 2 * (r : ℤ)) :
    (u : ℝ) / r ∈ rationalArcCenters R := by
  apply Finset.mem_biUnion.mpr
  exact ⟨r, Finset.mem_Icc.mpr ⟨hr, hrR⟩,
    Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr hu, rfl⟩⟩

theorem rationalArcCenters_card_le (R : ℕ) (hR : 1 ≤ R) :
    (rationalArcCenters R).card ≤ 4 * R ^ 2 := by
  have hc (r : ℕ) (hr : r ∈ Finset.Icc 1 R) :
      ((Finset.Icc (-(r : ℤ)) (2 * (r : ℤ))).image
        (fun u : ℤ => (u : ℝ) / r)).card ≤ 4 * R := by
    apply Finset.card_image_le.trans
    rw [Int.card_Icc]
    have hrR := (Finset.mem_Icc.mp hr).2
    omega
  have hb := Finset.card_biUnion_le_card_mul (Finset.Icc 1 R)
    (fun r => (Finset.Icc (-(r : ℤ)) (2 * (r : ℤ))).image
      (fun u : ℤ => (u : ℝ) / r)) (4 * R) hc
  simpa [rationalArcCenters, Nat.card_Icc, pow_two, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using hb

theorem rationalArcCenters_cover (R r : ℕ) (u : ℤ) (θ Δ : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hΔ : Δ < 1)
    (hr : 1 ≤ r) (hrR : r ≤ R) (hnear : |θ - (u : ℝ) / r| ≤ Δ) :
    (u : ℝ) / r ∈ rationalArcCenters R := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hdist := abs_le.mp hnear
  have hul : -(r : ℝ) ≤ (u : ℝ) := by
    have h := (le_div_iff₀ hrpos).mp (show (-1 : ℝ) ≤ (u : ℝ) / r by
      linarith [hθ.1, hdist.2])
    simpa only [neg_one_mul] using h
  have hur : (u : ℝ) ≤ 2 * (r : ℝ) :=
    (div_le_iff₀ hrpos).mp (by linarith [hθ.2, hdist.1])
  apply rationalArcCenters_mem R r u hr hrR
  exact ⟨by exact_mod_cast hul, by exact_mod_cast hur⟩

theorem rationalArcCenters_card_real_le (Rbound : ℝ) (hRbound : 1 ≤ Rbound) :
    ((rationalArcCenters ⌊Rbound⌋₊).card : ℝ) ≤ 4 * Rbound ^ 2 := by
  have hR : 1 ≤ ⌊Rbound⌋₊ := Nat.le_floor (by simpa using hRbound)
  have hc : ((rationalArcCenters ⌊Rbound⌋₊).card : ℝ) ≤ 4 * (⌊Rbound⌋₊ : ℝ) ^ 2 := by
    exact_mod_cast rationalArcCenters_card_le ⌊Rbound⌋₊ hR
  have hf : (⌊Rbound⌋₊ : ℝ) ≤ Rbound := Nat.floor_le (by linarith : 0 ≤ Rbound)
  have hf0 : (0 : ℝ) ≤ (⌊Rbound⌋₊ : ℝ) := Nat.cast_nonneg _
  exact hc.trans (by nlinarith)

theorem rationalArcCenters_avoid_all (R : ℕ) (θ Δ : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hΔ : Δ < 1)
    (haway : ∀ c ∈ rationalArcCenters R, Δ < |θ - c|) :
    ∀ (r : ℕ) (u : ℤ), 1 ≤ r → r ≤ R → Δ < |θ - (u : ℝ) / r| := by
  intro r u hr hrR
  by_contra hnot
  exact (not_lt_of_ge (le_of_not_gt hnot))
    (haway _ (rationalArcCenters_cover R r u θ Δ hθ hΔ hr hrR (le_of_not_gt hnot)))

theorem rationalArcCenters_avoid_real_bound (Rbound θ Δ : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hΔ : Δ < 1)
    (haway : ∀ c ∈ rationalArcCenters ⌊Rbound⌋₊, Δ < |θ - c|) :
    ∀ (r : ℕ) (u : ℤ), 1 ≤ r → (r : ℝ) ≤ Rbound →
      Δ < |θ - (u : ℝ) / r| := by
  intro r u hr hrR
  exact rationalArcCenters_avoid_all _ θ Δ hθ hΔ haway r u hr (Nat.le_floor hrR)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonCellCounts
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

def comparisonSideCells {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool) (h : ℝ) : Finset ℤ :=
  Finset.univ.image (fun u : FreeDraw ν => cell h (comparisonFreeProduct ν block side u))

theorem comparisonCells_subset_side_product {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (h : ℝ) :
    comparisonCells ν block h ⊆
      (comparisonSideCells ν block false h).product (comparisonSideCells ν block true h) := by
  intro j hj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨u, hu, rfl⟩,
    Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩

theorem comparisonCells_card_le {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (h R : ℝ)
    (hR : 0 ≤ R)
    (hc : ∀ side : Bool, ((comparisonSideCells ν block side h).card : ℝ) ≤ R) :
    ((comparisonCells ν block h).card : ℝ) ≤ R ^ 2 := by
  have hcard := Finset.card_le_card (comparisonCells_subset_side_product ν block h)
  have hcardR : ((comparisonCells ν block h).card : ℝ) ≤
      (comparisonSideCells ν block false h).card * (comparisonSideCells ν block true h).card := by
    simp only [Finset.product_eq_sprod, Finset.card_product] at hcard
    exact_mod_cast hcard
  exact hcardR.trans (by
    rw [pow_two]
    exact mul_le_mul (hc false) (hc true) (Nat.cast_nonneg _) hR)

theorem admissible_comparisonSideCells_count (P : Geometry) (G : PrimeGroups) (x : ℝ)
    {J ell m : ℕ} (ν : Pattern G.graph J ell m) (block : G.graph.BigGroup → Bool)
    (side : Bool) (h : ℝ) (hh : 0 < h) (hL : 1 ≤ L x) (hG : Admissible P x G) :
    ((comparisonSideCells ν block side h).card : ℝ) ≤
      (2 * (m : ℝ) * P.C₀ * T x * L x ^ P.d) / h + 1 := by
  have hT : 0 ≤ T x := Real.log_nonneg hL
  have hC₀ := P.positive.2.1
  apply S34Core.occupied_cell_count (comparisonFreeProduct ν block side) h _ hh
  · positivity
  · exact fun u => admissible_comparisonFreeProduct_log_le P G x ν block side u hL hG

/-- The logarithmic cell count is uniform over all full lift depths J. -/
theorem eventual_comparisonSideCells_count (P : Geometry) (m : ℕ) (hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups) (J ell : ℕ) (ν : Pattern G.graph J ell m)
      (block : G.graph.BigGroup → Bool) (side : Bool),
      Admissible P x G →
      ((comparisonSideCells ν block side (L x ^ (-hexp))).card : ℝ) ≤
        L x ^ (P.d + hexp + 1) := by
  have hC₀ := P.positive.2.1
  have hd : 0 < P.d := by
    have ho := P.ordered
    linarith [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1]
  filter_upwards [S34Core.eventually_log_count_bound (2 * (m : ℝ) * P.C₀) (by positivity),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hcount hL
  change 1 ≤ L x at hL
  have hLpos : 0 < L x := by linarith
  have hpow : 1 ≤ L x ^ (P.d + hexp) := Real.one_le_rpow hL (by linarith)
  intro G J ell ν block side hG
  have hc := admissible_comparisonSideCells_count P G x ν block side
    (L x ^ (-hexp)) (Real.rpow_pos_of_pos hLpos _) hL hG
  apply hc.trans
  calc
    _ = (2 * (m : ℝ) * P.C₀ * T x) * L x ^ (P.d + hexp) + 1 := by
      rw [Real.rpow_neg hLpos.le, div_inv_eq_mul, Real.rpow_add hLpos]
      ring
    _ ≤ (2 * (m : ℝ) * P.C₀ * T x + 1) * L x ^ (P.d + hexp) := by nlinarith
    _ ≤ L x * L x ^ (P.d + hexp) :=
      mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hLpos.le _)
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ (P.d + hexp) := by rw [Real.rpow_one]
        _ = L x ^ (1 + (P.d + hexp)) := (Real.rpow_add hLpos _ _).symm
        _ = _ := by congr 1; ring

theorem eventual_comparisonCells_count (P : Geometry) (m : ℕ) (hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups) (J ell : ℕ) (ν : Pattern G.graph J ell m)
      (block : G.graph.BigGroup → Bool), Admissible P x G →
      ((comparisonCells ν block (L x ^ (-hexp))).card : ℝ) ≤
        L x ^ (2 * (P.d + hexp + 1)) := by
  filter_upwards [eventual_comparisonSideCells_count P m hexp hh,
    Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with x hc hL
  change 0 < L x at hL
  intro G J ell ν block hG
  calc
    _ ≤ (L x ^ (P.d + hexp + 1)) ^ 2 :=
      comparisonCells_card_le ν block _ _ (Real.rpow_nonneg hL.le _)
        (fun side => hc G J ell ν block side hG)
    _ = _ := by rw [pow_two, ← Real.rpow_add hL]; congr 1; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonScaleAsymptotics
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem eventual_comparisonCellSupport (hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : Blueprint.Graph.PrimeGroups) (J ell m : ℕ) (ν : Pattern G J ell m)
        (block : G.BigGroup → Bool) (side : Bool) (u : FreeDraw ν),
        comparisonCellScale (L x ^ (-hexp))
          (cell (L x ^ (-hexp)) (comparisonFreeProduct ν block side u)) ≤
            (comparisonFreeProduct ν block side u : ℝ) ∧
        (comparisonFreeProduct ν block side u : ℝ) ≤ 2 *
          comparisonCellScale (L x ^ (-hexp))
            (cell (L x ^ (-hexp)) (comparisonFreeProduct ν block side u)) := by
  filter_upwards [S34Core.eventually_cell_width hexp hh] with x hx
  intro G J ell m ν block side u
  obtain ⟨hlo, hhi⟩ := comparisonCellScale_bounds _ hx.1 _
    (comparisonFreeProduct_pos ν block side u)
  have he : Real.exp (L x ^ (-hexp)) ≤ 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hx.2
  exact ⟨hlo, hhi.le.trans (mul_le_mul_of_nonneg_right he (comparisonCellScale_pos _ _).le)⟩

/-- Each nonempty free block has a cell scale exceeding every fixed log power. -/
theorem eventual_comparisonCellScale_large (P : Geometry) (A hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups) (J ell m : ℕ)
      (ν : Pattern G.graph J ell m) (block : G.graph.BigGroup → Bool)
      (side : Bool) (u : FreeDraw ν), Admissible P x G →
      (∃ g : G.graph.BigGroup, block g = side ∧ (ν.changed g.val).Nonempty) →
      L x ^ A ≤ comparisonCellScale (L x ^ (-hexp))
        (cell (L x ^ (-hexp)) (comparisonFreeProduct ν block side u)) := by
  have hc : 0 < P.c := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  filter_upwards [S34Core.eventually_cell_width hexp hh,
    S34Core.eventually_power_le_label_scale A P.c (Real.exp (-1)) hc (Real.exp_pos _)]
    with x hwidth hlarge
  intro G J ell m ν block side u hG hne
  have h := admissible_comparisonCellScale_lower P G x ν block side u _ hwidth.1 hG hne
  calc
    _ ≤ Real.exp (-1) * Real.exp (L x ^ P.c) := hlarge
    _ = Real.exp (L x ^ P.c - 1) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (L x ^ P.c - L x ^ (-hexp)) :=
      Real.exp_le_exp.mpr (by linarith [hwidth.2.trans hlog2])
    _ ≤ _ := h

/-- Exact §4 comparison scales, uniformly over every J and occupied cell.
The polynomial-in-log upper exponent depends on m only. -/
theorem eventual_comparisonJointScale_bounds (P : Geometry) (m : ℕ) (hexp γ : ℝ)
    (hh : 0 < hexp) (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ L x ∧
      ∀ (G : PrimeGroups) (J ell : ℕ) (ν : Pattern G.graph J ell m)
        (block : G.graph.BigGroup → Bool) (j : ℤ × ℤ), Admissible P x G →
        (∀ side : Bool, ∃ g : G.graph.BigGroup,
          block g = side ∧ (ν.changed g.val).Nonempty) →
        j ∈ comparisonCells ν block (L x ^ (-hexp)) →
        Real.exp (L x ^ P.c) ≤ comparisonJointScale (L x ^ (-hexp)) j ∧
          comparisonJointScale (L x ^ (-hexp)) j ≤ x ^ γ := by
  let β := 4 * (m : ℝ) * P.C₀
  have hC₀ := P.positive.2.1
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hβ1 : 0 < β + 1 := by linarith
  have hr : 0 < 1 - P.d := by linarith [P.ordered.2.2.2.2]
  have hc : 0 < P.c := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  have hLc := ((tendsto_rpow_atTop hc).comp Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have he := Real.tendsto_log_atTop.eventually
    (eventual_log_le_rpow_mul (1 - P.d) (γ / (β + 1)) hr (div_pos hγ hβ1))
  filter_upwards [he, hLc, S34Core.eventually_cell_width hexp hh,
    eventually_ge_atTop (1 : ℝ)] with x hlog hLc hwidth hx
  change 2 ≤ L x ^ P.c at hLc
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hlog.1
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hβc : β * (γ / (β + 1)) ≤ γ := by
    calc
      _ ≤ (β + 1) * (γ / (β + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hγ hβ1).le
      _ = γ := by field_simp
  have hpow : L x ^ (1 - P.d) * L x ^ P.d = L x := by
    rw [← Real.rpow_add hLpos]
    simp
  have hlinear : β * T x * L x ^ P.d ≤ γ * L x := by
    calc
      _ ≤ β * (γ / (β + 1) * L x ^ (1 - P.d)) * L x ^ P.d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog.2 hβ)
          (Real.rpow_nonneg hLpos.le _)
      _ = (β * (γ / (β + 1))) * (L x ^ (1 - P.d) * L x ^ P.d) := by ring
      _ = (β * (γ / (β + 1))) * L x := by rw [hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hβc hLpos.le
  refine ⟨hx, hlog.1, ?_⟩
  intro G J ell ν block j hG hne hj
  obtain ⟨hlo, hhi⟩ := admissible_comparisonJointScale_bounds P G x ν block _
    hwidth.1 hlog.1 hG hne j hj
  constructor
  · exact (Real.exp_le_exp.mpr (by linarith [hwidth.2.trans hlog2])).trans hlo
  · apply hhi.trans
    rw [Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.mpr
    simpa only [β, L, mul_comm] using hlinear

/-- Multiplying by the allowed Z range gives Y=x^(1+o(1)), uniformly in J. -/
theorem eventual_comparisonY_range (P : Geometry) (m : ℕ) (hexp C γ : ℝ)
    (hh : 0 < hexp) (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (J ell : ℕ) (ν : Pattern G.graph J ell m)
        (block : G.graph.BigGroup → Bool) (j : ℤ × ℤ) (Z : ℝ), Admissible P x G →
        (∀ side : Bool, ∃ g : G.graph.BigGroup,
          block g = side ∧ (ν.changed g.val).Nonempty) →
        j ∈ comparisonCells ν block (L x ^ (-hexp)) →
        x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
        x ^ (1 - γ) ≤ Z * comparisonJointScale (L x ^ (-hexp)) j ∧
          Z * comparisonJointScale (L x ^ (-hexp)) j ≤ x ^ (1 + γ) := by
  filter_upwards [eventual_comparisonJointScale_bounds P m hexp (γ / 2) hh (by positivity),
    eventual_log_power_le_power (γ / 2) C (by positivity),
    eventual_negative_power_le_log_power γ C hγ] with x hscale hlog hneg
  intro G J ell ν block j Z hG hne hj hZlo hZhi
  have hxpos : 0 < x := by linarith [hscale.1]
  have hLpos : 0 < L x := by linarith [hscale.2.1]
  obtain ⟨hHlo, hHhi⟩ := hscale.2.2 G J ell ν block j hG hne hj
  have hH1 : 1 ≤ comparisonJointScale (L x ^ (-hexp)) j :=
    (Real.one_le_exp_iff.mpr (Real.rpow_nonneg hLpos.le _)).trans hHlo
  have hZpos : 0 < Z := (mul_pos hxpos (Real.rpow_pos_of_pos hLpos (-C))).trans_le hZlo
  constructor
  · calc
      _ = x * x ^ (-γ) := by
        rw [show 1 - γ = 1 + (-γ) by ring, Real.rpow_add hxpos, Real.rpow_one]
      _ ≤ x * L x ^ (-C) := mul_le_mul_of_nonneg_left hneg.2.2 hxpos.le
      _ ≤ Z := hZlo
      _ ≤ _ := le_mul_of_one_le_right hZpos.le hH1
  · calc
      _ ≤ (x * L x ^ C) * x ^ (γ / 2) :=
        mul_le_mul hZhi hHhi (comparisonJointScale_pos _ _).le (by positivity)
      _ ≤ (x * x ^ (γ / 2)) * x ^ (γ / 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog.2.2 hxpos.le) (Real.rpow_nonneg hxpos.le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hxpos,
          show γ / 2 + γ / 2 = γ by ring]
        rw [Real.rpow_add hxpos, Real.rpow_one]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonArcScales
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem eventual_log_power_le_half_label_scale (c A : ℝ) (hc : 0 < c) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ L x ∧ L x ^ A ≤ Real.exp (L x ^ c / 2) := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventual_log_le_rpow_mul c (1 / (2 * A)) hc (by positivity))] with x hx
  change 1 ≤ L x ∧ Real.log (L x) ≤ 1 / (2 * A) * L x ^ c at hx
  have hL : 0 < L x := by linarith [hx.1]
  refine ⟨hx.1, ?_⟩
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right hx.2 hA.le
  have he : (1 / (2 * A)) * L x ^ c * A = L x ^ c / 2 := by field_simp
  rwa [he] at hm

/-- The rational arcs have the width and local-energy scale needed by §4.
All bounds are uniform over occupied comparison cells and lift depths. -/
theorem eventual_comparison_arc_scales (P : Geometry) (m : ℕ) (hexp Carc : ℝ)
    (hh : 0 < hexp) (hCarc : 0 < Carc) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ L x ∧
      ∀ (G : PrimeGroups) (J ell : ℕ) (ν : Pattern G.graph J ell m)
        (block : G.graph.BigGroup → Bool) (j : ℤ × ℤ),
        Admissible P x G →
        (∀ side : Bool, ∃ g : G.graph.BigGroup,
          block g = side ∧ (ν.changed g.val).Nonempty) →
        j ∈ comparisonCells ν block (L x ^ (-hexp)) →
        let H' := comparisonJointScale (L x ^ (-hexp)) j
        0 < L x ^ Carc / H' ∧ L x ^ Carc / H' < 1 ∧
          Real.exp (L x ^ P.c / 2) ≤ H' / L x ^ Carc ∧
          H' / L x ^ Carc ≤ x ^ (0.01 : ℝ) ∧
          ((rationalArcCenters ⌊L x ^ Carc⌋₊).card : ℝ) ≤ 4 * L x ^ (2 * Carc) := by
  have hc : 0 < P.c := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  filter_upwards [eventual_comparisonJointScale_bounds P m hexp (0.01 : ℝ) hh (by norm_num),
    eventual_log_power_le_half_label_scale P.c Carc hc hCarc] with x hscale hpow
  have hL : 0 < L x := by linarith [hpow.1]
  have hLp : 0 < L x ^ Carc := Real.rpow_pos_of_pos hL _
  have hLp1 : 1 ≤ L x ^ Carc := Real.one_le_rpow hpow.1 hCarc.le
  refine ⟨hscale.1, hpow.1, ?_⟩
  intro G J ell ν block j hG hne hj
  dsimp only
  let H' := comparisonJointScale (L x ^ (-hexp)) j
  have hHpos : 0 < H' := comparisonJointScale_pos _ _
  obtain ⟨hHlo, hHhi⟩ := hscale.2.2 G J ell ν block j hG hne hj
  have hH : L x ^ Carc < H' := hpow.2.trans_lt
    ((Real.exp_lt_exp.mpr (by linarith [Real.rpow_pos_of_pos hL P.c])).trans_le hHlo)
  refine ⟨div_pos hLp hHpos, (div_lt_one hHpos).mpr hH, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hLp).mpr
    calc
      _ ≤ Real.exp (L x ^ P.c / 2) * Real.exp (L x ^ P.c / 2) :=
        mul_le_mul_of_nonneg_left hpow.2 (Real.exp_pos _).le
      _ = Real.exp (L x ^ P.c) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hHlo
  · exact (div_le_self hHpos.le hLp1).trans hHhi
  · have h := rationalArcCenters_card_real_le (L x ^ Carc) hLp1
    apply h.trans
    rw [pow_two, ← Real.rpow_add hL]
    have he : Carc + Carc = 2 * Carc := by ring
    rw [he]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SmoothComparisonParameters
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem eventual_comparison_double_cell_width (hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x : ℝ in atTop, 0 < L x ^ (-hexp) ∧ Real.exp (2 * L x ^ (-hexp)) ≤ 2 := by
  have ht := (tendsto_rpow_neg_atTop hh).comp Real.tendsto_log_atTop
  have hlim : 0 < Real.log 2 / 2 := by positivity
  filter_upwards [ht.eventually (eventually_lt_nhds hlim),
    Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with x hx hL
  change 0 < L x at hL
  change L x ^ (-hexp) < Real.log 2 / 2 at hx
  refine ⟨Real.rpow_pos_of_pos hL _, ?_⟩
  calc
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

theorem eventual_comparison_shift_margin (C lo : ℝ) (hlo : 0 < lo) :
    ∀ᶠ x : ℝ in atTop, ∀ (Z : ℝ) (k : ℤ),
      x * L x ^ (-C) ≤ Z → |(k : ℝ)| ≤ L x ^ C →
      0 < Z ∧ |(k : ℝ)| ≤ lo * Z / 8 := by
  filter_upwards [eventual_constant_log_power_le_power 1 (2 * C) (8 / lo) (by norm_num)]
    with x hx
  have hL : 0 < L x := by linarith [hx.2.1]
  have hxpos : 0 < x := by linarith [hx.1]
  have hprod : L x ^ (2 * C) * L x ^ (-C) = L x ^ C := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hxbound : (8 / lo) * L x ^ (2 * C) ≤ x := by simpa using hx.2.2
  have hscaled := mul_le_mul_of_nonneg_right hxbound (Real.rpow_nonneg hL.le (-C))
  rw [mul_assoc, hprod] at hscaled
  have hscaled' := mul_le_mul_of_nonneg_left hscaled hlo.le
  have hleft : lo * ((8 / lo) * L x ^ C) = 8 * L x ^ C := by field_simp
  rw [hleft] at hscaled'
  intro Z k hZ hk
  refine ⟨(mul_pos hxpos (Real.rpow_pos_of_pos hL (-C))).trans_le hZ, ?_⟩
  have hZ' := mul_le_mul_of_nonneg_left hZ hlo.le
  nlinarith

theorem comparisonEnergyMark_slot_bound {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (ν : Pattern G.graph J P.ell m) (g : Fin G.size) : ν.t g ≤ P.ell + m := by
  dsimp [Pattern.t]
  exact Nat.add_le_add_left (ν.bound g) P.ell

/-- An actual comparison endpoint always has a designated small mark,
uniformly in the lift depth. Admissibility supplies a nonempty small group. -/
theorem eventual_comparison_small_mark (P : Geometry) :
    ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups) (J m : ℕ)
      (ν : Pattern G.graph J P.ell m),
      Admissible P x G → ∃ g ∈ G.small, 1 ≤ ν.t g := by
  filter_upwards [((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).eventually_gt_atTop (0 : ℝ)]
    with x hx
  change 0 < T x at hx
  intro G J m ν hG
  have hcard : 0 < (G.small.card : ℝ) :=
    (mul_pos P.positive.1 hx).trans_le hG.1.1
  have hcardN : 0 < G.small.card := by exact_mod_cast hcard
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hcardN
  refine ⟨g, hg, ?_⟩
  exact P.marks.trans (Nat.le_add_right _ _)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonMajorArcAdapter
section
noncomputable section
open scoped BigOperators Classical
open Filter MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem rationalArcCenters_witness (R : ℕ) (c : ℝ) (hc : c ∈ rationalArcCenters R) :
    ∃ (r : ℕ) (u : ℤ), 1 ≤ r ∧ r ≤ R ∧ c = (u : ℝ) / r := by
  obtain ⟨r, hr, hc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hc
  exact ⟨r, u, (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2, heq.symm⟩

/-- Applies the marked endpoint task to all actual comparison major arcs.
The exponent controlling the endpoint, frequency and rational denominator
is fixed before the discrepancy exponent and the lift depth. -/
theorem eventual_comparison_major_arc_energy
    (henergy : MarkedEndpointEnergyTask)
    (P : Geometry) (m : ℕ) (C Cv τ η lo hi hexp Carc A : ℝ)
    (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi)
    (hh : 0 < hexp) (hCarc : 0 < Carc) (hA : 0 < A) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (J Q : ℕ) (ν : Pattern G.graph J P.ell m)
          (block : G.graph.BigGroup → Bool) (j : ℤ × ℤ) (χ : CharacterIndex Q)
          (E : Endpoint) (Z a v : ℝ),
          Admissible P x G →
          (∀ side : Bool, ∃ g : G.graph.BigGroup,
            block g = side ∧ (ν.changed g.val).Nonempty) →
          j ∈ comparisonCells ν block (L x ^ (-hexp)) →
          EndpointBound x C τ η E →
          x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
          |a| ≤ L x ^ C → |v| ≤ L x ^ Cv → discrepancy x B E.alpha →
          ∀ c ∈ rationalArcCenters ⌊L x ^ Carc⌋₊,
            let Y := Z * comparisonJointScale (L x ^ (-hexp)) j
            let Δ := L x ^ Carc / comparisonJointScale (L x ^ (-hexp)) j
            (∫ θ in (c - Δ)..(c + Δ),
              ‖localAdditivePolynomial (comparisonCommonRoots lo hi Y)
                (comparisonSmoothSource G x Y a v lo hi hlo hhi E
                  (comparisonMarkedEndpoint ν block true (L x ^ (-hexp)) j.2 χ)) θ‖ ^ 2) ≤
              K * Y * L x ^ (-A) := by
  let Ce := max (max C Cv + 1) Carc
  have hCe : 0 < Ce := (by linarith [le_max_left C Cv] : 0 < max C Cv + 1).trans_le
    (le_max_left _ _)
  have hCCe : C ≤ Ce := (le_max_left C Cv).trans
    ((by linarith : max C Cv ≤ max C Cv + 1).trans (le_max_left _ _))
  obtain ⟨bounds, hb, hcut⟩ := comparisonHarmonicSizeCutoff_bounds lo hi hlo hhi
  obtain ⟨B, K, hB, hK, he⟩ := henergy P (P.ell + m) Ce A τ η (lo / 2)
    (2 * hi + lo) bounds hCe hA (by positivity) (by linarith) hb
  refine ⟨B, K, hB, hK, ?_⟩
  filter_upwards [he, eventual_comparison_arc_scales P m hexp Carc hh hCarc,
    eventual_comparisonY_range P m hexp C (0.01 : ℝ) hh (by norm_num),
    eventual_comparison_small_mark P,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)] with x he hscale hYrange hsmall hL2
  change 2 ≤ L x at hL2
  have hL : 1 ≤ L x := by linarith
  have hLp : 0 < L x := by linarith
  intro G J Q ν block j χ E Z a v hG hne hj hE hZlo hZhi ha hv hdisc c hc
  dsimp only
  let H' := comparisonJointScale (L x ^ (-hexp)) j
  let Y := Z * H'
  let H := H' / L x ^ Carc
  have hZ : 0 < Z := (mul_pos (by linarith [hscale.1] : 0 < x)
    (Real.rpow_pos_of_pos hLp _)).trans_le hZlo
  have hY : 0 < Y := mul_pos hZ (comparisonJointScale_pos _ _)
  have hranges := hYrange G J P.ell ν block j Z hG hne hj hZlo hZhi
  norm_num only at hranges
  have hsc := hscale.2.2 G J P.ell ν block j hG hne hj
  obtain ⟨r, u, hr, hrR, rfl⟩ := rationalArcCenters_witness _ c hc
  have hrRcast : (r : ℝ) ≤ (⌊L x ^ Carc⌋₊ : ℝ) := by exact_mod_cast hrR
  have hrpow : (r : ℝ) ≤ L x ^ Carc := hrRcast.trans
    (Nat.floor_le (Real.rpow_nonneg hLp.le _))
  have hrCe := hrpow.trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _ : Carc ≤ Ce))
  have hvCe := (comparison_energy_frequency_bound x C Cv a v hL2 ha hv).trans
    (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _ : max C Cv + 1 ≤ Ce))
  have he' := he G E Y H (-a - v) ν.t
    (comparisonEnergyMark ν block true (L x ^ (-hexp)) j.2 χ)
    (comparisonHarmonicSizeCutoff lo hi hlo hhi) r u hG
    (comparison_endpoint_bound_enlarge x C Ce τ η E hL hCCe hE)
    (by norm_num only; exact hranges.1) (by norm_num only; exact hranges.2)
    hsc.2.2.1 hsc.2.2.2.1 hvCe
    (comparisonEnergyMark_slot_bound ν) (hsmall G J m ν hG)
    (comparisonEnergyMark_norm_le ν block true _ _ χ)
    (comparisonEnergyMark_big_ext ν block true _ _ χ)
    (hcut x Ce hL hCe.le) hr hrCe hdisc
  rw [comparison_source_arc_energy_eq_markedEnergy ν block true (L x ^ (-hexp))
    j.2 χ x Y a v lo hi ((u : ℝ) / r) (L x ^ Carc / H') hlo hhi hY E]
  simpa only [H, neg_div, one_div_div, comparisonCommonRoots] using he'

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MinorArcTask
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- The minor-arc multiplier estimate after the two free products have
been collapsed to integer weights. The input is only the proved integer
bilinear theorem, not a placeholder value. Use Dirichlet approximation
to k*theta with Q=floor(U*V/L^C'). A denominator <=L^C' contradicts the
arc exclusion after division by k. Otherwise L^C'<r<=U*V/L^C'; the
normalized bilinear square is bounded by a fixed multiple of
L^(2C)*(1/V+1/r+r*log(2r)/(U*V)+log(2r)/U). Superlogarithmic U,V absorb
the first and last terms, and C' gives any saving in the other terms.
The upper product bound controls log(2r) by O(log x). -/
def MinorArcTask : Prop :=
  (Erdos821.Blueprint.Analytic.integer_bilinear_statement) →
  ∀ (C δ A : ℝ), 0 < C → 0 < δ → 0 < A →
    ∃ Carc K : ℝ, 0 < Carc ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (U V θ : ℝ) (k : ℤ) (s t : Finset ℤ) (a b : ℤ → ℂ),
          Real.exp (L x ^ δ) ≤ U → Real.exp (L x ^ δ) ≤ V → U * V ≤ x ^ (2 : ℕ) →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
          (∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) →
          (∀ n ∈ t, V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V) →
          (∑ n ∈ s, ‖a n‖ ^ 2) ≤ L x ^ C / U →
          (∑ n ∈ t, ‖b n‖ ^ 2) ≤ L x ^ C / V →
          (∀ (r : ℕ) (u : ℤ), 1 ≤ r → (r : ℝ) ≤ L x ^ Carc →
            L x ^ Carc / (U * V) < |θ - (u : ℝ) / r|) →
          ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * e (-(k : ℝ) * θ * n * v)‖ ≤ K * L x ^ (-A)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonMinorArcAdapterTask
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The actual free-draw multiplier on one occupied comparison cell.
The two tests depend only on their respective products. -/
def comparisonMultiplier {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool)
    (h : ℝ) (j : ℤ × ℤ) (fA fB : ℕ → ℂ) (k : ℤ) (θ : ℝ) : ℂ :=
  ∑ u : FreeDraw ν with comparisonCellPair ν block h u = j,
    (freeDrawLaw ν u : ℂ) *
      fA (comparisonFreeProduct ν block false u) *
      fB (comparisonFreeProduct ν block true u) *
      e (-(k : ℝ) * θ * comparisonFreeProduct ν block false u *
        comparisonFreeProduct ν block true u)

/-- Adapter from actual free labels to the accepted minor-arc estimate.
Split the free coordinates by block and reindex each side as its selected
tuple. Its slot counts are at most m and vanish on small groups. Use the
proved product-atom and collapse estimates to get square sums L^C/U and
L^C/V, including the two cell indicators and bounded tests. The cell
scales lie in [U,2U] and [V,2V], exceed exp(L^(c/2)), and UV<=x^2.
Apply MinorArcTask after increasing its C to pay the fixed atom exponent.
No endpoint, discrepancy, mark normalization or pattern-count bound enters.
Export precisely this proposition; report a defect rather than changing it. -/
def ComparisonMinorArcAdapterTask : Prop :=
  MinorArcTask →
  ∀ (P : Geometry) (m : ℕ) (C A hexp : ℝ),
    0 < C → 0 < A → 0 < hexp →
    ∃ Carc K : ℝ, 0 < Carc ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (J ell : ℕ) (ν : Pattern G.graph J ell m)
          (block : G.graph.BigGroup → Bool) (j : ℤ × ℤ)
          (fA fB : ℕ → ℂ) (k : ℤ) (θ : ℝ),
          Admissible P x G →
          (∀ side : Bool, ∃ g : G.graph.BigGroup,
            block g = side ∧ (ν.changed g.val).Nonempty) →
          j ∈ comparisonCells ν block (L x ^ (-hexp)) →
          (∀ n, ‖fA n‖ ≤ 1 ∧ ‖fB n‖ ≤ 1) →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
          (∀ (r : ℕ) (u : ℤ), 1 ≤ r → (r : ℝ) ≤ L x ^ Carc →
            L x ^ Carc / comparisonJointScale (L x ^ (-hexp)) j <
              |θ - (u : ℝ) / r|) →
          ‖comparisonMultiplier ν block (L x ^ (-hexp)) j fA fB k θ‖ ≤
            K * L x ^ (-A)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonFourierMultiplier
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem additivePhase_norm (θ : ℝ) : ‖e θ‖ = 1 := by
  simp [e, Complex.norm_exp]

theorem comparisonMultiplier_continuous {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (block : G.BigGroup → Bool)
    (h : ℝ) (j : ℤ × ℤ) (fA fB : ℕ → ℂ) (k : ℤ) :
    Continuous (comparisonMultiplier ν block h j fA fB k) := by
  unfold comparisonMultiplier e
  fun_prop

/-- Every occupied cell is a restriction of one probability law, so its
multiplier has norm at most one at every frequency. -/
theorem comparisonMultiplier_norm_le_one {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (block : G.BigGroup → Bool)
    (h : ℝ) (j : ℤ × ℤ) (fA fB : ℕ → ℂ) (k : ℤ) (θ : ℝ)
    (hV : ∀ g, 0 < G.V g) (hf : ∀ n, ‖fA n‖ ≤ 1 ∧ ‖fB n‖ ≤ 1) :
    ‖comparisonMultiplier ν block h j fA fB k θ‖ ≤ 1 := by
  unfold comparisonMultiplier
  calc
    _ ≤ ∑ u : FreeDraw ν with comparisonCellPair ν block h u = j,
        ‖(freeDrawLaw ν u : ℂ) * fA (comparisonFreeProduct ν block false u) *
          fB (comparisonFreeProduct ν block true u) *
          e (-(k : ℝ) * θ * comparisonFreeProduct ν block false u *
            comparisonFreeProduct ν block true u)‖ := norm_sum_le _ _
    _ ≤ ∑ u : FreeDraw ν with comparisonCellPair ν block h u = j, freeDrawLaw ν u := by
      apply Finset.sum_le_sum
      intro u hu
      rw [norm_mul, norm_mul, norm_mul, additivePhase_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (freeDrawLaw_nonneg ν u (fun g => (hV g).le))]
      calc
        _ ≤ freeDrawLaw ν u * 1 * 1 := by
          have hw := freeDrawLaw_nonneg ν u (fun g => (hV g).le)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hf _).1 hw) (hf _).2
            (norm_nonneg _) (by simpa only [mul_one] using hw)
        _ = _ := by ring
    _ ≤ ∑ u : FreeDraw ν, freeDrawLaw ν u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun u hu hnot => freeDrawLaw_nonneg ν u (fun g => (hV g).le))
    _ = 1 := freeDrawLaw_sum ν (fun g => (hV g).ne')

def comparisonFourierTest {Q : ℕ} (χ : CharacterIndex Q) (U a₁ a₂ v : ℝ)
    (D : ℕ) : ℂ := star (charValue χ D) * comparisonMellinTest U a₁ a₂ v D

theorem comparisonFourierTest_norm_le {Q : ℕ} (χ : CharacterIndex Q)
    (U a₁ a₂ v : ℝ) (D : ℕ) : ‖comparisonFourierTest χ U a₁ a₂ v D‖ ≤ 1 := by
  simpa only [comparisonFourierTest, norm_mul, norm_star,
    comparisonMellinTest_norm, mul_one] using P4Char.norm_part Q χ D

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SmoothComparisonFourier
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- Exact additive Fourier representation at one occupied comparison cell.
The endpoint polynomials are independent of the free draw; all its
dependence is in the actual comparison multiplier. -/
theorem smoothComparisonCellCorrelation_eq_fourier
    (hfourier : FourierArcTask) {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (χA χB : CharacterIndex Q) (z : SharedDraw ν)
    (x Z a₁ a₂ v lo hi : ℝ) (E H : Endpoint) (k : ℤ)
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hk : |(k : ℝ)| ≤ lo * Z / 8) :
    let Y := Z * comparisonJointScale h j
    let a := comparisonSmoothSource G x Y a₁ v lo hi hlo hhi E
      (comparisonMarkedEndpoint ν block true h j.2 χB)
    let b := comparisonSmoothTarget G x Y a₂ lo hi hlo hhi H
      (comparisonMarkedEndpoint ν block false h j.1 χA)
    smoothComparisonCellCorrelation ν block h j χA χB x Y a₁ a₂ v lo hi hlo hhi E H k =
      (Y : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..1,
        star (localAdditivePolynomial (comparisonCommonRoots lo hi Y) a θ) *
          localAdditivePolynomial (comparisonTargetRoots lo hi Y) b θ *
          comparisonMultiplier ν block h j
            (comparisonFourierTest χA (comparisonCellScale h j.1) a₁ a₂ v)
            (comparisonFourierTest χB (comparisonCellScale h j.2) a₁ a₂ v) k θ := by
  dsimp only
  let Y := Z * comparisonJointScale h j
  let a := comparisonSmoothSource G x Y a₁ v lo hi hlo hhi E
    (comparisonMarkedEndpoint ν block true h j.2 χB)
  let b := comparisonSmoothTarget G x Y a₂ lo hi hlo hhi H
    (comparisonMarkedEndpoint ν block false h j.1 χA)
  let U := Finset.univ.filter (fun u : FreeDraw ν => comparisonCellPair ν block h u = j)
  let w := fun u : FreeDraw ν => (freeDrawLaw ν u : ℂ) *
    comparisonFourierTest χA (comparisonCellScale h j.1) a₁ a₂ v
      (comparisonFreeProduct ν block false u) *
    comparisonFourierTest χB (comparisonCellScale h j.2) a₁ a₂ v
      (comparisonFreeProduct ν block true u)
  let d := fun u : FreeDraw ν => k * (freeDrawProduct ν u : ℤ)
  have hY : 0 < Y := mul_pos hZ (comparisonJointScale_pos h j)
  have hpos (u : FreeDraw ν) (hu : u ∈ U) (n : ℕ)
      (hn : n ∈ comparisonCommonRoots lo hi Y) : 0 ≤ (n : ℤ) + d u := by
    exact (comparison_common_root_positivity ν block h hh hwidth j u z
      (Finset.mem_filter.mp hu).2 lo hi Z k hlo hZ hk n hn).2.le
  have hb (n : ℕ) (hn : n ∉ comparisonTargetRoots lo hi Y) : b n = 0 :=
    comparisonSmoothTarget_zero_outside G x Y a₂ lo hi hlo hhi hY H _ n hn
  have hphase (u : FreeDraw ν) (θ : ℝ) :
      e (-θ * (d u : ℝ)) = e (-(k : ℝ) * θ *
        comparisonFreeProduct ν block false u * comparisonFreeProduct ν block true u) := by
    dsimp only [d]
    rw [freeDrawProduct_eq_comparisonProducts ν block u z]
    push_cast
    congr 1
    ring
  have hm (θ : ℝ) : (∑ u ∈ U, w u * e (-θ * (d u : ℝ))) =
      comparisonMultiplier ν block h j
        (comparisonFourierTest χA (comparisonCellScale h j.1) a₁ a₂ v)
        (comparisonFourierTest χB (comparisonCellScale h j.2) a₁ a₂ v) k θ := by
    unfold comparisonMultiplier
    apply Finset.sum_congr rfl
    intro u hu
    rw [hphase]
  have hex : smoothComparisonCellCorrelation ν block h j χA χB x Y a₁ a₂ v lo hi
      hlo hhi E H k = (Y : ℂ)⁻¹ * ∑ u ∈ U, w u *
        ∑ n ∈ comparisonCommonRoots lo hi Y, star (a n) * b ((n : ℤ) + d u).toNat := by
    unfold smoothComparisonCellCorrelation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [smoothComparisonTerm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [w, a, b, d, comparisonFourierTest]
    ring
  change _ = (Y : ℂ)⁻¹ * _
  rw [hex, finite_shift_law_eq_fourier_integral hfourier U w d
    (comparisonCommonRoots lo hi Y) (comparisonTargetRoots lo hi Y) a b hpos hb]
  simp_rw [hm]
  rfl

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonFourierArcBound
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem natural_fourier_arc_bound (hfourier : FourierArcTask)
    (s t : Finset ℕ) (a b : ℕ → ℂ) (M : ℝ → ℂ) (centers : Finset ℝ)
    (Δ A B E ε : ℝ) (hM : Continuous M) (hΔ : 0 ≤ Δ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (ha : sqNorm s a ≤ A) (hb : sqNorm t b ≤ B)
    (hunit : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖M θ‖ ≤ 1)
    (hminor : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ c ∈ centers, Δ < |θ - c|) → ‖M θ‖ ≤ ε)
    (hmajor : ∀ c ∈ centers,
      (∫ θ in (c - Δ)..(c + Δ), ‖localAdditivePolynomial s a θ‖ ^ 2) ≤ E) :
    ‖∫ θ in (0 : ℝ)..1,
      star (localAdditivePolynomial s a θ) * localAdditivePolynomial t b θ * M θ‖ ≤
      ε * Real.sqrt A * Real.sqrt B + (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
  apply hfourier.2.2 (localAdditivePolynomial s a) (localAdditivePolynomial t b)
    M centers Δ A B E ε (localAdditivePolynomial_continuous s a)
    (localAdditivePolynomial_continuous t b) hM hΔ hA hB hE hε
  · rw [natural_fourier_parseval hfourier]
    exact ha
  · rw [natural_fourier_parseval hfourier]
    exact hb
  · exact hunit
  · exact hminor
  · exact hmajor

/-- Applies the finite arc estimate to the actual smoothed cell law.
The only arithmetic estimates still needed are its minor bound, source
arc energy and the two square sums. -/
theorem smoothComparisonCellCorrelation_arc_bound
    (hfourier : FourierArcTask) {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (χA χB : CharacterIndex Q) (z : SharedDraw ν)
    (x Z a₁ a₂ v lo hi : ℝ) (E H : Endpoint) (k : ℤ)
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hk : |(k : ℝ)| ≤ lo * Z / 8) (hG : Admissible P x G)
    (centers : Finset ℝ) (Δ A B Earc ε : ℝ)
    (hΔ : 0 ≤ Δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hEarc : 0 ≤ Earc) (hε : 0 ≤ ε) :
    let Y := Z * comparisonJointScale h j
    let a := comparisonSmoothSource G x Y a₁ v lo hi hlo hhi E
      (comparisonMarkedEndpoint ν block true h j.2 χB)
    let b := comparisonSmoothTarget G x Y a₂ lo hi hlo hhi H
      (comparisonMarkedEndpoint ν block false h j.1 χA)
    let M := comparisonMultiplier ν block h j
      (comparisonFourierTest χA (comparisonCellScale h j.1) a₁ a₂ v)
      (comparisonFourierTest χB (comparisonCellScale h j.2) a₁ a₂ v) k
    sqNorm (comparisonCommonRoots lo hi Y) a ≤ A →
    sqNorm (comparisonTargetRoots lo hi Y) b ≤ B →
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ c ∈ centers, Δ < |θ - c|) → ‖M θ‖ ≤ ε) →
    (∀ c ∈ centers, (∫ θ in (c - Δ)..(c + Δ),
      ‖localAdditivePolynomial (comparisonCommonRoots lo hi Y) a θ‖ ^ 2) ≤ Earc) →
    ‖smoothComparisonCellCorrelation ν block h j χA χB x Y a₁ a₂ v lo hi hlo hhi E H k‖ ≤
      Y⁻¹ * (ε * Real.sqrt A * Real.sqrt B +
        (centers.card : ℝ) * Real.sqrt Earc * Real.sqrt B) := by
  dsimp only
  intro ha hb hminor hmajor
  have hY : 0 < Z * comparisonJointScale h j := mul_pos hZ (comparisonJointScale_pos h j)
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  have hbound := natural_fourier_arc_bound hfourier
    (comparisonCommonRoots lo hi (Z * comparisonJointScale h j))
    (comparisonTargetRoots lo hi (Z * comparisonJointScale h j)) _ _
    (comparisonMultiplier ν block h j
      (comparisonFourierTest χA (comparisonCellScale h j.1) a₁ a₂ v)
      (comparisonFourierTest χB (comparisonCellScale h j.2) a₁ a₂ v) k)
    centers Δ A B Earc ε (comparisonMultiplier_continuous _ _ _ _ _ _ _)
    hΔ hA hB hEarc hε ha hb
    (fun θ hθ => comparisonMultiplier_norm_le_one _ _ _ _ _ _ _ θ hV
      (fun n => ⟨comparisonFourierTest_norm_le _ _ _ _ _ n,
        comparisonFourierTest_norm_le _ _ _ _ _ n⟩)) hminor hmajor
  rw [smoothComparisonCellCorrelation_eq_fourier hfourier ν block h hh hwidth j χA χB z
    x Z a₁ a₂ v lo hi E H k hlo hhi hZ hk]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hY.le)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonArcNumerics
section
noncomputable section

namespace Erdos821.P5Core

theorem comparison_arc_cross_sqrt (Y L D C₂ Carc Ks Ke : ℝ)
    (hY : 0 < Y) (hL : 0 < L) (hKs : 0 ≤ Ks) (hKe : 0 ≤ Ke) :
    Real.sqrt (Ke * Y * L ^ (-(2 * D + 4 * Carc + C₂))) *
      Real.sqrt (Ks * Y * L ^ C₂) =
      Real.sqrt (Ke * Ks) * Y * L ^ (-D - 2 * Carc) := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ Ke * Y * L ^ (-(2 * D + 4 * Carc + C₂)))]
  have he : (Ke * Y * L ^ (-(2 * D + 4 * Carc + C₂))) * (Ks * Y * L ^ C₂) =
      (Ke * Ks) * (Y * L ^ (-D - 2 * Carc)) ^ 2 := by
    calc
      _ = (Ke * Ks) * Y ^ 2 *
          (L ^ (-(2 * D + 4 * Carc + C₂)) * L ^ C₂) := by ring
      _ = (Ke * Ks) * Y ^ 2 * L ^ (-(2 * D + 4 * Carc + C₂) + C₂) := by
        rw [← Real.rpow_add hL]
      _ = _ := by
        rw [show -(2 * D + 4 * Carc + C₂) + C₂ =
          (-D - 2 * Carc) + (-D - 2 * Carc) by ring, Real.rpow_add hL]
        ring
  rw [he, Real.sqrt_mul (mul_nonneg hKe hKs), Real.sqrt_sq (by positivity)]
  ring

/-- The outside 1/Y cancels both square-norm factors. The chosen energy
exponent pays the full 4 L^(2 Carc) arc count. -/
theorem comparison_arc_log_bound (Y L D C₂ Carc Ks Ke Km N : ℝ)
    (hY : 0 < Y) (hL : 0 < L) (hKs : 0 ≤ Ks) (hKe : 0 ≤ Ke)
    (hN : N ≤ 4 * L ^ (2 * Carc)) :
    Y⁻¹ * ((Km * L ^ (-(D + C₂))) * Real.sqrt (Ks * Y * L ^ C₂) *
        Real.sqrt (Ks * Y * L ^ C₂) +
      N * Real.sqrt (Ke * Y * L ^ (-(2 * D + 4 * Carc + C₂))) *
        Real.sqrt (Ks * Y * L ^ C₂)) ≤
      (Km * Ks + 4 * Real.sqrt (Ke * Ks)) * L ^ (-D) := by
  have hminor : (Km * L ^ (-(D + C₂))) * Real.sqrt (Ks * Y * L ^ C₂) *
      Real.sqrt (Ks * Y * L ^ C₂) = Km * Ks * Y * L ^ (-D) := by
    calc
      _ = Km * L ^ (-(D + C₂)) *
          (Real.sqrt (Ks * Y * L ^ C₂) * Real.sqrt (Ks * Y * L ^ C₂)) := by ring
      _ = Km * L ^ (-(D + C₂)) * (Ks * Y * L ^ C₂) := by
        rw [Real.mul_self_sqrt (by positivity : 0 ≤ Ks * Y * L ^ C₂)]
      _ = Km * Ks * Y * (L ^ (-(D + C₂)) * L ^ C₂) := by ring
      _ = _ := by rw [← Real.rpow_add hL, show -(D + C₂) + C₂ = -D by ring]
  have hcross := comparison_arc_cross_sqrt Y L D C₂ Carc Ks Ke hY hL hKs hKe
  calc
    _ ≤ Y⁻¹ * ((Km * L ^ (-(D + C₂))) * Real.sqrt (Ks * Y * L ^ C₂) *
        Real.sqrt (Ks * Y * L ^ C₂) +
      (4 * L ^ (2 * Carc)) * Real.sqrt (Ke * Y * L ^ (-(2 * D + 4 * Carc + C₂))) *
        Real.sqrt (Ks * Y * L ^ C₂)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hY.le)
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [hminor]
      have hmajor : (4 * L ^ (2 * Carc)) *
          Real.sqrt (Ke * Y * L ^ (-(2 * D + 4 * Carc + C₂))) *
          Real.sqrt (Ks * Y * L ^ C₂) =
          4 * Real.sqrt (Ke * Ks) * Y * L ^ (-D) := by
        calc
          _ = (4 * L ^ (2 * Carc)) *
              (Real.sqrt (Ke * Y * L ^ (-(2 * D + 4 * Carc + C₂))) *
                Real.sqrt (Ks * Y * L ^ C₂)) := by ring
          _ = _ := by
            rw [hcross]
            calc
              _ = 4 * Real.sqrt (Ke * Ks) * Y *
                  (L ^ (2 * Carc) * L ^ (-D - 2 * Carc)) := by ring
              _ = _ := by rw [← Real.rpow_add hL, show 2 * Carc + (-D - 2 * Carc) = -D by ring]
      rw [hmajor]
      field_simp [hY.ne']

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SmoothEndpointSquareTask
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The actual smooth comparison endpoints have fixed-power square norms,
uniformly in the lift depth, characters and Mellin frequencies. Use
eventual_comparisonMarkedEndpoint_bound for both marks; their tests have
norm<=1 even when Q is large. The target size cutoff has norm<=1; the
source cutoff forces n/Y>=lo/2, so its harmonic factor Y/n<=2/lo.
Use endpoint_norm_sq_le and groupFreePart_divisors_card_le with D=1,
then sum a fourth divisor moment up to a fixed multiple of Y. On the
stated Y range, log(const*Y)<=O(log x); all constants are absorbed into
K and a fixed nonnegative exponent before J. No other unfinished task
is an input. Empty root intervals are included. Export this type exactly. -/
def SmoothEndpointSquareTask : Prop :=
  ∀ (P : Geometry) (m : ℕ) (C τ η lo hi : ℝ),
    0 < C → 0 < lo → lo < hi →
    ∃ C₂ K : ℝ, 0 ≤ C₂ ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (J Q : ℕ) (ν : Pattern G.graph J P.ell m)
          (block : G.graph.BigGroup → Bool) (h : ℝ) (j : ℤ)
          (χ : CharacterIndex Q) (E : Endpoint) (Y a v : ℝ)
          (hlo : 0 < lo) (hhi : lo < hi),
          Admissible P x G → EndpointBound x C τ η E →
          x ^ (0.99 : ℝ) ≤ Y → Y ≤ x ^ (1.01 : ℝ) →
          sqNorm (comparisonCommonRoots lo hi Y)
              (comparisonSmoothSource G x Y a v lo hi hlo hhi E
                (comparisonMarkedEndpoint ν block true h j χ)) ≤ K * Y * L x ^ C₂ ∧
          sqNorm (Finset.Icc ⌈lo / 4 * Y⌉₊ ⌊(2 * hi + 5 * lo / 4) * Y⌋₊)
              (comparisonSmoothTarget G x Y a lo hi hlo hhi E
                (comparisonMarkedEndpoint ν block false h j χ)) ≤ K * Y * L x ^ C₂

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SmoothCellSquareBound
section
noncomputable section
open scoped BigOperators Classical
open Filter MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem smooth_cell_norm_le_of_square_bounds
    (hfourier : FourierArcTask) {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (χA χB : CharacterIndex Q) (z : SharedDraw ν)
    (x Z a₁ a₂ v lo hi S : ℝ) (E H : Endpoint) (k : ℤ)
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hk : |(k : ℝ)| ≤ lo * Z / 8) (hG : Admissible P x G) (hS : 0 ≤ S) :
    let Y := Z * comparisonJointScale h j
    sqNorm (comparisonCommonRoots lo hi Y)
      (comparisonSmoothSource G x Y a₁ v lo hi hlo hhi E
        (comparisonMarkedEndpoint ν block true h j.2 χB)) ≤ S →
    sqNorm (comparisonTargetRoots lo hi Y)
      (comparisonSmoothTarget G x Y a₂ lo hi hlo hhi H
        (comparisonMarkedEndpoint ν block false h j.1 χA)) ≤ S →
    ‖smoothComparisonCellCorrelation ν block h j χA χB x Y a₁ a₂ v lo hi hlo hhi E H k‖ ≤
      Y⁻¹ * S := by
  dsimp only
  intro ha hb
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  have hm := smoothComparisonCellCorrelation_arc_bound hfourier ν block h hh hwidth
    j χA χB z x Z a₁ a₂ v lo hi E H k hlo hhi hZ hk hG
    ∅ 0 S S 0 1 (by norm_num) hS hS (by norm_num) (by norm_num) ha hb
    (fun θ hθ haway => comparisonMultiplier_norm_le_one _ _ _ _ _ _ _ θ hV
      (fun n => ⟨comparisonFourierTest_norm_le _ _ _ _ _ n,
        comparisonFourierTest_norm_le _ _ _ _ _ n⟩))
    (fun c hc => False.elim (Finset.notMem_empty c hc))
  simpa only [Finset.card_empty, Nat.cast_zero, one_mul, zero_mul, add_zero,
    Real.mul_self_sqrt hS] using hm

/-- All frequencies have a fixed-power cell bound. This is independent of
the requested main-range saving and supplies the Mellin tail majorant. -/
theorem eventual_smooth_cell_all_frequency_bound
    (hfourier : FourierArcTask) (hsquare : SmoothEndpointSquareTask)
    (P : Geometry) (m : ℕ) (C τ η lo hi hexp : ℝ)
    (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi) (hh : 0 < hexp) :
    ∃ C₂ K : ℝ, 0 ≤ C₂ ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (J Q : ℕ) (ν : Pattern G.graph J P.ell m)
          (block : G.graph.BigGroup → Bool) (j : ℤ × ℤ)
          (χA χB : CharacterIndex Q) (z : SharedDraw ν)
          (E H : Endpoint) (Z a₁ a₂ v : ℝ) (k : ℤ),
          Admissible P x G →
          (∀ side : Bool, ∃ g : G.graph.BigGroup,
            block g = side ∧ (ν.changed g.val).Nonempty) →
          j ∈ comparisonCells ν block (L x ^ (-hexp)) →
          EndpointBound x C τ η E → EndpointBound x C τ η H →
          x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C → |(k : ℝ)| ≤ L x ^ C →
          ‖smoothComparisonCellCorrelation ν block (L x ^ (-hexp)) j χA χB
            x (Z * comparisonJointScale (L x ^ (-hexp)) j) a₁ a₂ v lo hi hlo hhi E H k‖ ≤
            K * L x ^ C₂ := by
  obtain ⟨C₂, K, hC₂, hK, hx⟩ := hsquare P m C τ η lo hi hC hlo hhi
  refine ⟨C₂, K, hC₂, hK, ?_⟩
  filter_upwards [hx, eventual_comparisonY_range P m hexp C (0.01 : ℝ) hh (by norm_num),
    eventual_comparison_shift_margin C lo hlo, eventual_comparison_double_cell_width hexp hh,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hx hrange hmargin hwidth hL
  change 1 ≤ L x at hL
  intro G J Q ν block j χA χB z E H Z a₁ a₂ v k hG hne hj hE hH hZlo hZhi hk
  let Y := Z * comparisonJointScale (L x ^ (-hexp)) j
  obtain ⟨hZ, hk8⟩ := hmargin Z k hZlo hk
  have hY : 0 < Y := mul_pos hZ (comparisonJointScale_pos _ _)
  have hYr := hrange G J P.ell ν block j Z hG hne hj hZlo hZhi
  norm_num only at hYr
  have hs := (hx G J Q ν block (L x ^ (-hexp)) j.2 χB E Y a₁ v hlo hhi hG hE
    (by norm_num only; exact hYr.1) (by norm_num only; exact hYr.2)).1
  have ht := (hx G J Q ν block (L x ^ (-hexp)) j.1 χA H Y a₂ v hlo hhi hG hH
    (by norm_num only; exact hYr.1) (by norm_num only; exact hYr.2)).2
  have hm := smooth_cell_norm_le_of_square_bounds hfourier ν block _ hwidth.1 hwidth.2
    j χA χB z x Z a₁ a₂ v lo hi (K * Y * L x ^ C₂) E H k hlo hhi hZ hk8 hG
    (by positivity) hs ht
  apply hm.trans_eq
  change Y⁻¹ * (K * Y * L x ^ C₂) = K * L x ^ C₂
  field_simp [hY.ne']

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonFiniteMinorArcs
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The adapter's avoidance of every rational is supplied by avoiding
the finite boundary-inclusive center set used by the Fourier arc bound. -/
theorem eventual_comparison_finite_minor_arcs
    (hadapter : ComparisonMinorArcAdapterTask) (hminor : MinorArcTask)
    (P : Geometry) (m : ℕ) (C A hexp : ℝ)
    (hC : 0 < C) (hA : 0 < A) (hh : 0 < hexp) :
    ∃ Carc K : ℝ, 0 < Carc ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (J ell Q : ℕ) (ν : Pattern G.graph J ell m)
          (block : G.graph.BigGroup → Bool) (j : ℤ × ℤ)
          (χA χB : CharacterIndex Q) (a₁ a₂ v : ℝ) (k : ℤ) (θ : ℝ),
          Admissible P x G →
          (∀ side : Bool, ∃ g : G.graph.BigGroup,
            block g = side ∧ (ν.changed g.val).Nonempty) →
          j ∈ comparisonCells ν block (L x ^ (-hexp)) →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C → θ ∈ Set.Icc (0 : ℝ) 1 →
          (∀ c ∈ rationalArcCenters ⌊L x ^ Carc⌋₊,
            L x ^ Carc / comparisonJointScale (L x ^ (-hexp)) j < |θ - c|) →
          ‖comparisonMultiplier ν block (L x ^ (-hexp)) j
            (comparisonFourierTest χA (comparisonCellScale (L x ^ (-hexp)) j.1) a₁ a₂ v)
            (comparisonFourierTest χB (comparisonCellScale (L x ^ (-hexp)) j.2) a₁ a₂ v)
            k θ‖ ≤ K * L x ^ (-A) := by
  obtain ⟨Carc, K, hCarc, hK, hx⟩ := hadapter hminor P m C A hexp hC hA hh
  refine ⟨Carc, K, hCarc, hK, ?_⟩
  filter_upwards [hx, eventual_comparison_arc_scales P m hexp Carc hh hCarc]
    with x hx hscale
  intro G J ell Q ν block j χA χB a₁ a₂ v k θ hG hne hj hk hkb hθ haway
  have hwidth := (hscale.2.2 G J ell ν block j hG hne hj).2.1
  apply hx G J ell ν block j _ _ k θ hG hne hj
    (fun n => ⟨comparisonFourierTest_norm_le _ _ _ _ _ n,
      comparisonFourierTest_norm_le _ _ _ _ _ n⟩) hk hkb
  exact rationalArcCenters_avoid_real_bound (L x ^ Carc) θ
    (L x ^ Carc / comparisonJointScale (L x ^ (-hexp)) j) hθ hwidth haway

end Erdos821.P5Core

end
end
