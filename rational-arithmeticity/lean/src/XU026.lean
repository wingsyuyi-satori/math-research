module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.Data.Finset.NatDivisors
public import XU012
public import XU021
public import XU022
public import XU023
public import XU024
public import XU025
public import XUCommon

@[expose] public section

-- Source module Erdos821.P7Free.Proof
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

namespace Erdos821.P7Free
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P7Core

theorem freeWindowKernel_eq_finset_sum (C : CandidateData) (x : ℝ)
    (jstar : ℕ) (s : C.bands.Slot x) (v r : ℕ) :
    freeWindowKernel C x jstar s v r =
      ∑ p ∈ C.bands.slotValues x jstar s,
        (p : ℝ)⁻¹ * ((p : ℝ) * v * r) *
          C.psi (((p : ℝ) * v * r) / x) := by
  unfold freeWindowKernel
  exact (Finset.sum_coe_sort (C.bands.slotValues x jstar s)
    (fun p : ℕ => (p : ℝ)⁻¹ * ((p : ℝ) * v * r) * C.psi (((p : ℝ) * v * r) / x)))

theorem freeWindowKernel_eq_band_sum (C : CandidateData) (δ x : ℝ)
    (hC : C.Geometry δ) (jstar : ℕ) (hj : C.j₀ ≤ jstar)
    (s : C.bands.Slot x) (hs0 : s.1.val = 0) (v r : ℕ) :
    freeWindowKernel C x jstar s v r =
      ∑ p ∈ C.bands.band x 0,
        (p : ℝ)⁻¹ * ((p : ℝ) * v * r) *
          C.psi (((p : ℝ) * v * r) / x) := by
  rw [freeWindowKernel_eq_finset_sum,
    Erdos821.P7Core.zero_slotValues_eq_band C δ hC x jstar hj s hs0]

theorem FreeWindowBoundsTask_proof : Erdos821.P7Core.FreeWindowBoundsTask := by
  intro hPrime hPlace hc δ C hC
  obtain ⟨epsilon, sigma, hepsilon, hepsilon_lt, hsigma, hplacement⟩ :=
    hPlace δ C hC
  obtain ⟨kslot, Mslot, hkslot, hMslot, hfree⟩ :=
    Erdos821.P7Core.free_slot_harmonic_bounds hc C δ hC
  have hCcopy := hC
  rcases hCcopy with ⟨hD, hC1, hC2, hRatio, hsprime, hδsmall, hlastScale,
      hprefix, htail, hq, hell, hga, hgb, hgc, hgd, hmicro, htheta1, htheta2,
      htheta3, htheta4, hcont, hsupp, hpsi0, hpsiPos⟩
  have hc1pos : 0 < C.bands.c₁ := hD.2.1
  have hc12 : C.bands.c₁ < C.bands.c₂ := hD.2.2.1
  have hspos : 0 < C.bands.s' := hD.2.2.2.1
  have hc2pos : 0 < C.bands.c₂ := lt_trans hc1pos hc12
  obtain ⟨a, b, c, ha, hab, hb, hcpos, hpsiPos⟩ := hpsiPos
  have haPos : 0 < a := lt_trans zero_lt_one ha
  have hbPos : 0 < b := lt_trans haPos hab
  obtain ⟨B, hB, hBpsi⟩ :=
    Erdos821.P7Core.cutoff_bound C.psi hcont.continuous hsupp
  obtain ⟨uMin, uMax, huMin, huMax, hUEvent⟩ :=
    hPrime hc (1 : ℝ) 2 (by norm_num) (by norm_num)
  obtain ⟨lMin, lMax, hlMin, hlMax, hLEvent⟩ :=
    hPrime hc a b haPos hab
  obtain ⟨YU, hUEvent⟩ := Filter.eventually_atTop.1 hUEvent
  obtain ⟨YL, hLEvent⟩ := Filter.eventually_atTop.1 hLEvent
  let c1s : ℝ := C.bands.c₁ * C.bands.s'
  let c2s : ℝ := C.bands.c₂ * C.bands.s'
  have hc1s : 0 < c1s := by
    dsimp [c1s]
    exact mul_pos hc1pos hspos
  have hc2s : 0 < c2s := by
    dsimp [c2s]
    exact mul_pos hc2pos hspos
  have hlin : Tendsto (fun x : ℝ => c1s * L x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc1s).2 Erdos821.S56Core.tendsto_L
  have hexplin := Real.tendsto_exp_atTop.comp hlin
  have hExpYU : ∀ᶠ x : ℝ in atTop, 2 * YU ≤ Real.exp (c1s * L x) :=
    hexplin.eventually_ge_atTop (2 * YU)
  have hExpYL : ∀ᶠ x : ℝ in atTop, a * YL ≤ Real.exp (c1s * L x) :=
    hexplin.eventually_ge_atTop (a * YL)
  have hExp2a : ∀ᶠ x : ℝ in atTop, 2 * a ≤ Real.exp (c1s * L x) :=
    hexplin.eventually_ge_atTop (2 * a)
  have hLbig : ∀ᶠ x : ℝ in atTop, 2 * Real.log 2 ≤ c1s * L x :=
    hlin.eventually_ge_atTop (2 * Real.log 2)
  let denConst : ℝ := C.bands.c₂ * C.bands.s'
  have hdenConst : 0 < denConst := by
    dsimp [denConst]
    exact hc2s
  let kmin : ℝ := c * lMin / denConst
  let kmax : ℝ := 4 * B * uMax / c1s
  have hkmin : 0 < kmin := by
    dsimp [kmin]
    exact div_pos (mul_pos hcpos hlMin) hdenConst
  have hkmax : 0 < kmax := by
    dsimp [kmax]
    exact div_pos (by positivity) hc1s
  refine ⟨epsilon, sigma, kmin, kmax, hepsilon, hepsilon_lt, hsigma,
    hkmin, hkmax, ?_⟩
  intro jstar hj
  have hjpos : 0 < jstar := by omega
  have hplacementAt := hplacement a b ha hab hb jstar hj
  filter_upwards [hfree, hplacementAt, hExpYU, hExpYL, hExp2a, hLbig,
      Filter.eventually_gt_atTop (2 : ℝ)] with
      x hfreeX hplacementX hExpYU hExpYL hExp2a hLbig hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := Real.log_pos (by linarith : 1 < x)
  have hscale0 : C.bands.scale x 0 = C.bands.s' * L x := by
    simp [BandData.scale]
  have hscaleLower : C.bands.c₁ * C.bands.scale x 0 = c1s * L x := by
    rw [hscale0]
    dsimp [c1s]
    ring
  have hscaleUpper : C.bands.c₂ * C.bands.scale x 0 = denConst * L x := by
    rw [hscale0]
    dsimp [denConst]
    ring
  intro s hs0 hs2 z r hr
  let V : ℕ := Erdos821.P7Core.restProduct C.bands z
  have hVpos : 0 < V := by
    dsimp [V]
    exact Erdos821.P7Core.restProduct_pos C.bands z
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hVposR : 0 < (V : ℝ) := by exact_mod_cast hVpos
  let d : ℝ := (V : ℝ) * (r : ℝ)
  have hdpos : 0 < d := by
    dsimp [d]
    exact mul_pos hVposR hrpos
  let y : ℝ := x / d
  have hypos : 0 < y := by
    dsimp [y]
    exact div_pos hxpos hdpos
  let kernelTerm : ℕ → ℝ := fun p =>
    (p : ℝ)⁻¹ * ((p : ℝ) * V * r) * C.psi (((p : ℝ) * V * r) / x)
  have hKernelBand : freeWindowKernel C x jstar s V r =
      ∑ p ∈ C.bands.band x 0, kernelTerm p := by
    simpa [kernelTerm] using
      (freeWindowKernel_eq_band_sum C δ x hC jstar hj s hs0 V r)
  have hkernelTermNonneg (p : ℕ) : 0 ≤ kernelTerm p := by
    dsimp [kernelTerm]
    apply mul_nonneg
    · apply mul_nonneg
      · exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · positivity
    · exact hpsi0 _
  constructor
  · by_cases hhas : ∃ p : ℕ, p ∈ C.bands.band x 0 ∧
        C.psi (((p : ℝ) * V * r) / x) ≠ 0
    · rcases hhas with ⟨p, hpBand, hpPsi⟩
      have hWindowBounds (q : ℕ) (hqBand : q ∈ C.bands.band x 0)
          (hqPsi : C.psi (((q : ℝ) * V * r) / x) ≠ 0) :
          y ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * y := by
        have hsupportQ := hsupp hqPsi
        let U : ℝ := (q : ℝ) * V * r
        have hUlo : x ≤ U := by
          have h := (le_div_iff₀ hxpos).mp hsupportQ.1
          simpa [U] using h
        have hUhi : U ≤ 2 * x := by
          have h := (div_le_iff₀ hxpos).mp hsupportQ.2
          simpa [U] using h
        have hUeq : U = (q : ℝ) * d := by
          dsimp [U, d]
          ring
        constructor
        · have hxd : x ≤ (q : ℝ) * d := by simpa [hUeq] using hUlo
          have hdiv : x / d ≤ (q : ℝ) := (div_le_iff₀ hdpos).2 hxd
          simpa [y] using hdiv
        · have hqd : (q : ℝ) * d ≤ 2 * x := by
            calc
              (q : ℝ) * d = U := hUeq.symm
              _ ≤ 2 * x := hUhi
          calc
            (q : ℝ) ≤ (2 * x) / d := (le_div_iff₀ hdpos).2 hqd
            _ = 2 * y := by dsimp [y]; ring
      have hpPrime : p.Prime := (Finset.mem_filter.mp hpBand).2
      have hpBounds := hWindowBounds p hpBand hpPsi
      let WU : Finset ℕ :=
        (Finset.Icc ⌈(1 : ℝ) * y⌉₊ ⌊(2 : ℝ) * y⌋₊).filter Nat.Prime
      have hpWindow : p ∈ WU := by
        dsimp [WU]
        exact prime_mem_window_of_real_bounds p 1 2 y hpPrime
          (by simpa using hpBounds.1) (by simpa using hpBounds.2) (by positivity)
      have hpBandIcc := (Finset.mem_filter.mp hpBand).1
      have hpBandRange := Finset.mem_Icc.mp hpBandIcc
      have hpExpLo : Real.exp (c1s * L x) ≤ (p : ℝ) := by
        have h := Nat.ceil_le.mp hpBandRange.1
        rw [hscaleLower] at h
        exact h
      have hExp2y : Real.exp (c1s * L x) ≤ 2 * y := hpExpLo.trans hpBounds.2
      have hyYU : YU ≤ y := by
        have h := hExpYU.trans hExp2y
        linarith only [h]
      have hlog2y : c1s * L x ≤ Real.log (2 * y) :=
        (Real.le_log_iff_exp_le (mul_pos (by norm_num) hypos)).2 hExp2y
      have hlogMul : Real.log (2 * y) = Real.log 2 + Real.log y :=
        Real.log_mul (by norm_num) hypos.ne'
      rw [hlogMul] at hlog2y
      have hlogyLower : c1s * L x / 2 ≤ Real.log y := by
        linarith only [hLbig, hlog2y]
      have hlogyPos : 0 < Real.log y := by
        have hprod : 0 < c1s * L x := mul_pos hc1s hLpos
        linarith
      have hprimeUpper :
          (∑ q ∈ WU, (q : ℝ)⁻¹) ≤ uMax / Real.log y := by
        simpa [WU] using (hUEvent y hyYU).2
      have hrecipUpper : uMax / Real.log y ≤
          (2 * uMax) / (c1s * L x) := by
        apply (div_le_div_iff₀ hlogyPos (mul_pos hc1s hLpos)).2
        have hscaleLog : c1s * L x ≤ 2 * Real.log y := by
          nlinarith [hlogyLower]
        have hcross := mul_le_mul_of_nonneg_left hscaleLog (le_of_lt huMax)
        nlinarith [hcross]
      have htermUpper (q : ℕ) (hqBand : q ∈ C.bands.band x 0) :
          kernelTerm q ≤ if q ∈ WU then 2 * B * x * (q : ℝ)⁻¹ else 0 := by
        by_cases hqPsi : C.psi (((q : ℝ) * V * r) / x) = 0
        · by_cases hqWin : q ∈ WU
          · simp [kernelTerm, hqPsi, hqWin]
            positivity
          · simp [kernelTerm, hqPsi, hqWin]
        · have hqBounds := hWindowBounds q hqBand hqPsi
          have hqPrime : q.Prime := (Finset.mem_filter.mp hqBand).2
          have hqWindow : q ∈ WU := by
            dsimp [WU]
            exact prime_mem_window_of_real_bounds q 1 2 y hqPrime
              (by simpa using hqBounds.1) (by simpa using hqBounds.2) (by positivity)
          rw [if_pos hqWindow]
          have hsupportQ := hsupp hqPsi
          have hUhi : (q : ℝ) * V * r ≤ 2 * x := by
            have h := (div_le_iff₀ hxpos).mp hsupportQ.2
            simpa [Nat.cast_mul, mul_assoc] using h
          have hpsiNonneg : 0 ≤ C.psi (((q : ℝ) * V * r) / x) := hpsi0 _
          have hpsiBound : C.psi (((q : ℝ) * V * r) / x) ≤ B := hBpsi _
          have hinv : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          have hfirst :
              (q : ℝ)⁻¹ * ((q : ℝ) * V * r) ≤ (q : ℝ)⁻¹ * (2 * x) :=
            mul_le_mul_of_nonneg_left hUhi hinv
          have hprod := mul_le_mul hfirst hpsiBound hpsiNonneg
            (mul_nonneg hinv (mul_nonneg (by norm_num) hxpos.le))
          dsimp [kernelTerm]
          calc
            (q : ℝ)⁻¹ * ((q : ℝ) * V * r) * C.psi (((q : ℝ) * V * r) / x)
                ≤ ((q : ℝ)⁻¹ * (2 * x)) * B := hprod
            _ = 2 * B * x * (q : ℝ)⁻¹ := by ring
      have hsumUpper :
          (∑ q ∈ C.bands.band x 0, kernelTerm q) ≤
            2 * B * x * (∑ q ∈ WU, (q : ℝ)⁻¹) := by
        calc
          _ ≤ ∑ q ∈ C.bands.band x 0,
                if q ∈ WU then 2 * B * x * (q : ℝ)⁻¹ else 0 := by
            apply Finset.sum_le_sum
            intro q hq
            exact htermUpper q hq
          _ = ∑ q ∈ (C.bands.band x 0).filter (fun q => q ∈ WU),
                2 * B * x * (q : ℝ)⁻¹ := by
            rw [← Finset.sum_filter]
          _ ≤ ∑ q ∈ WU, 2 * B * x * (q : ℝ)⁻¹ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              exact (Finset.mem_filter.mp hq).2
            · intro q hq hqnot
              positivity
          _ = 2 * B * x * (∑ q ∈ WU, (q : ℝ)⁻¹) := by
            rw [← Finset.mul_sum]
      have hkernelUpper :
          freeWindowKernel C x jstar s V r ≤ kmax * (x / L x) := by
        calc
          freeWindowKernel C x jstar s V r ≤
              2 * B * x * (∑ q ∈ WU, (q : ℝ)⁻¹) := by
                rw [hKernelBand]
                exact hsumUpper
          _ ≤ 2 * B * x * (uMax / Real.log y) :=
                mul_le_mul_of_nonneg_left hprimeUpper (by positivity)
          _ ≤ 2 * B * x * ((2 * uMax) / (c1s * L x)) :=
                mul_le_mul_of_nonneg_left hrecipUpper (by positivity)
          _ = kmax * (x / L x) := by
                dsimp [kmax]
                field_simp [ne_of_gt hc1s, ne_of_gt hLpos]
                ring
      exact hkernelUpper
    · have hzero : (∑ p ∈ C.bands.band x 0, kernelTerm p) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hpsiZero : C.psi (((p : ℝ) * V * r) / x) = 0 := by
          by_contra hne
          exact hhas ⟨p, hp, hne⟩
        simp [kernelTerm, hpsiZero]
      rw [hKernelBand, hzero]
      positivity
  · intro hprefix hrbound
    have hslotMass := hfreeX jstar hj s hs0
    have hslotPos : 0 < Erdos821.P7Core.slotHarmonic C.bands x jstar s :=
      lt_of_lt_of_le hkslot hslotMass.1
    obtain ⟨vslot⟩ :=
      Erdos821.P7Core.slotValue_nonempty_of_harmonic_pos C.bands x jstar s hslotPos
    let zfull := Erdos821.P7Core.restoreList C.bands s vslot z
    have hprefixFull : Erdos821.P7Core.prefixMidpointEvent C epsilon s zfull := by
      simpa [zfull] using
        (Erdos821.P7Core.prefixMidpointEvent_restoreList C epsilon s vslot z).2 hprefix
    obtain ⟨hplaceLo, hplaceHi⟩ :=
      hplacementX s hs0 hs2 zfull hprefixFull r hr hrbound
    have houtside : Erdos821.P7Core.outsideSlotProduct C.bands zfull s = V := by
      simpa [zfull, V] using
        (Erdos821.P7Core.outsideSlotProduct_restoreList C.bands s vslot z)
    have hdplace : (r : ℝ) * (V : ℝ) = d := by
      dsimp [d]
      ring
    rw [houtside, hdplace] at hplaceLo hplaceHi
    have hplaceLoY :
        Real.exp (C.bands.c₁ * C.bands.scale x 0) ≤ a * y := by
      calc
        Real.exp (C.bands.c₁ * C.bands.scale x 0) ≤ (a * x) / d := hplaceLo
        _ = a * y := by dsimp [y]; field_simp [ne_of_gt hdpos]
    have hplaceHiY :
        b * y ≤ Real.exp (C.bands.c₂ * C.bands.scale x 0) := by
      calc
        b * y = (b * x) / d := by dsimp [y]; field_simp [ne_of_gt hdpos]
        _ ≤ Real.exp (C.bands.c₂ * C.bands.scale x 0) := hplaceHi
    have hplaceLoY' : Real.exp (c1s * L x) ≤ a * y := by
      simpa only [hscaleLower] using hplaceLoY
    have hmulYL : a * YL ≤ a * y := hExpYL.trans hplaceLoY'
    have hyYL : YL ≤ y := by
      have h := (le_div_iff₀ haPos).2 (by simpa [mul_comm] using hmulYL)
      simpa [mul_div_cancel_left₀ y haPos.ne'] using h
    have hmul2 : 2 * a ≤ a * y := hExp2a.trans hplaceLoY'
    have hyTwo : 2 ≤ y := by
      have h := (le_div_iff₀ haPos).2 (by simpa [mul_comm] using hmul2)
      simpa [mul_div_cancel_left₀ y haPos.ne'] using h
    have hlogyPos : 0 < Real.log y :=
      Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hyTwo)
    have hsubsetBand :
        (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime ⊆ C.bands.band x 0 :=
      prime_window_subset_band C.bands x a b y hplaceLoY hplaceHiY (by positivity)
    have hlogBy : Real.log (b * y) ≤ denConst * L x := by
      calc
        Real.log (b * y) ≤ Real.log (Real.exp (C.bands.c₂ * C.bands.scale x 0)) :=
          Real.log_le_log (mul_pos hbPos hypos) hplaceHiY
        _ = denConst * L x := by rw [Real.log_exp, hscaleUpper]
    have hlogMulBy : Real.log (b * y) = Real.log b + Real.log y :=
      Real.log_mul hbPos.ne' hypos.ne'
    rw [hlogMulBy] at hlogBy
    have hbgt1 : 1 < b := lt_trans ha hab
    have hlogbNonneg : 0 ≤ Real.log b := (Real.log_pos hbgt1).le
    have hlogyUpper : Real.log y ≤ denConst * L x :=
      (le_add_of_nonneg_left hlogbNonneg).trans hlogBy
    have hprimeLower :
        lMin / Real.log y ≤
          ∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime,
            (p : ℝ)⁻¹ := by
      exact (hLEvent y hyYL).1
    have hrecipLower : lMin / (denConst * L x) ≤ lMin / Real.log y := by
      apply (div_le_div_iff₀ (mul_pos hdenConst hLpos) hlogyPos).2
      have hcross := mul_le_mul_of_nonneg_left hlogyUpper hlMin.le
      exact hcross
    have htermLower (p : ℕ)
        (hp : p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime) :
        c * x * (p : ℝ)⁻¹ ≤ kernelTerm p := by
      have hpData := Finset.mem_filter.mp hp
      have hpRange := Finset.mem_Icc.mp hpData.1
      have hpLo : a * y ≤ (p : ℝ) := Nat.ceil_le.mp hpRange.1
      have hpHi : (p : ℝ) ≤ b * y :=
        (Nat.le_floor_iff (by positivity : 0 ≤ b * y)).mp hpRange.2
      have hpPrime : p.Prime := hpData.2
      let U : ℝ := (p : ℝ) * V * r
      have hUeq : U = (p : ℝ) * d := by
        dsimp [U, d]
        ring
      have hyD : y * d = x := by
        dsimp [y]
        exact div_mul_cancel₀ x hdpos.ne'
      have hUlo : a * x ≤ U := by
        calc
          a * x = a * (y * d) := by rw [hyD]
          _ = (a * y) * d := by ring
          _ ≤ (p : ℝ) * d := mul_le_mul_of_nonneg_right hpLo hdpos.le
          _ = U := hUeq.symm
      have hUhi : U ≤ b * x := by
        calc
          U = (p : ℝ) * d := hUeq
          _ ≤ (b * y) * d := mul_le_mul_of_nonneg_right hpHi hdpos.le
          _ = b * x := by rw [← hyD]; ring
      have hxLeAx : x ≤ a * x := by
        calc
          x = 1 * x := by ring
          _ ≤ a * x := mul_le_mul_of_nonneg_right (le_of_lt ha) hxpos.le
      have hxLeU : x ≤ U := hxLeAx.trans hUlo
      have hratioLo : a ≤ U / x := (le_div_iff₀ hxpos).2 hUlo
      have hratioHi : U / x ≤ b := (div_le_iff₀ hxpos).2 hUhi
      have hpsiLowerVal : c ≤ C.psi (U / x) :=
        hpsiPos (U / x) (Set.mem_Icc.mpr ⟨hratioLo, hratioHi⟩)
      have hinvPos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hpPrime.pos)
      have hInvU : (p : ℝ)⁻¹ * x ≤ (p : ℝ)⁻¹ * U :=
        mul_le_mul_of_nonneg_left hxLeU hinvPos.le
      have hlow1 : c * x * (p : ℝ)⁻¹ ≤ ((p : ℝ)⁻¹ * U) * c := by
        calc
          c * x * (p : ℝ)⁻¹ = ((p : ℝ)⁻¹ * x) * c := by ring
          _ ≤ ((p : ℝ)⁻¹ * U) * c := mul_le_mul_of_nonneg_right hInvU hcpos.le
      have hlow2 : ((p : ℝ)⁻¹ * U) * c ≤ ((p : ℝ)⁻¹ * U) * C.psi (U / x) :=
        mul_le_mul_of_nonneg_left hpsiLowerVal
          (mul_nonneg hinvPos.le (le_of_lt (lt_of_lt_of_le
            (mul_pos haPos hxpos) hUlo)))
      calc
        c * x * (p : ℝ)⁻¹ ≤ ((p : ℝ)⁻¹ * U) * c := hlow1
        _ ≤ ((p : ℝ)⁻¹ * U) * C.psi (U / x) := hlow2
        _ = kernelTerm p := by
          dsimp [kernelTerm, U]
    have hwindowLowerKernel :
        c * x *
            (∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime,
              (p : ℝ)⁻¹) ≤ freeWindowKernel C x jstar s V r := by
      calc
        _ = ∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime,
              c * x * (p : ℝ)⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ ∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime,
              kernelTerm p := by
              apply Finset.sum_le_sum
              intro p hp
              exact htermLower p hp
        _ ≤ ∑ p ∈ C.bands.band x 0, kernelTerm p :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubsetBand
                (fun p _ _ => hkernelTermNonneg p)
        _ = freeWindowKernel C x jstar s V r := hKernelBand.symm
    have hprimeLowerMul :
        c * x * (lMin / Real.log y) ≤ freeWindowKernel C x jstar s V r := by
      calc
        c * x * (lMin / Real.log y) ≤ c * x *
            (∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime,
              (p : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left hprimeLower
                  (mul_nonneg hcpos.le hxpos.le)
        _ ≤ freeWindowKernel C x jstar s V r := hwindowLowerKernel
    calc
      kmin * (x / L x) = c * x * (lMin / (denConst * L x)) := by
        dsimp [kmin]
        field_simp [ne_of_gt hdenConst, ne_of_gt hLpos]
      _ ≤ c * x * (lMin / Real.log y) :=
        mul_le_mul_of_nonneg_left hrecipLower (mul_nonneg hcpos.le hxpos.le)
      _ ≤ freeWindowKernel C x jstar s V r := hprimeLowerMul

end Erdos821.P7Free

example : Erdos821.P7Core.FreeWindowBoundsTask :=
  @Erdos821.P7Free.FreeWindowBoundsTask_proof

end
end

-- Source module Erdos821.P7.FinalBounds
section
namespace Erdos821.Blueprint

/-- Exact closure of the frozen candidate bounds statement. -/
theorem candidate_bounds_proof : Erdos821.Blueprint.candidate_bounds_statement :=
  Erdos821.P7Core.candidate_bounds_of_final_helpers
    Erdos821.P7Free.FreeWindowBoundsTask_proof

example : Erdos821.Blueprint.candidate_bounds_statement := @candidate_bounds_proof

end Erdos821.Blueprint

end

-- Source module Erdos821.P7TypeI.TypeI
section
/-! Initial P7 Type I lemmas. -/
noncomputable section
open scoped BigOperators
open Filter Erdos821.Blueprint.Analytic

namespace Erdos821.P7B

open Erdos821.Blueprint

def firstSlot (D : BandData) (x : ℝ) (hr₀ : 1 ≤ D.r₀) : D.Slot x :=
  (⟨0, Nat.zero_lt_succ _⟩, ⟨0, by omega⟩)

abbrev RestLists (D : BandData) (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x) :=
  ∀ s : {s : D.Slot x // s ≠ s₀}, D.SlotValue x jstar s.1

def restProduct (D : BandData) (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x)
    (z : RestLists D x jstar s₀) : ℕ :=
  ∏ s, (z s).val

def splitListsEquiv (D : BandData) (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x) :
    D.Lists x jstar ≃ D.SlotValue x jstar s₀ × RestLists D x jstar s₀ :=
  Equiv.piSplitAt s₀ (fun s => D.SlotValue x jstar s)

theorem listProduct_split (D : BandData) (x : ℝ) (jstar : ℕ)
    (s₀ : D.Slot x) (p : D.SlotValue x jstar s₀)
    (z : RestLists D x jstar s₀) :
    D.listProduct ((splitListsEquiv D x jstar s₀).symm (p, z)) =
      p.val * restProduct D x jstar s₀ z := by
  classical
  unfold BandData.listProduct restProduct
  have hrest :
      (∏ s ∈ Finset.univ.erase s₀,
        ((splitListsEquiv D x jstar s₀).symm (p, z) s).val) =
        ∏ s : {s : D.Slot x // s ≠ s₀}, (z s).val := by
    rw [Finset.prod_subtype (p := fun s : D.Slot x => s ≠ s₀)
      (Finset.univ.erase s₀) (by intro s; simp)
      (fun s => ((splitListsEquiv D x jstar s₀).symm (p, z) s).val)]
    refine Fintype.prod_congr _ _ ?_
    intro s
    simp [splitListsEquiv, Equiv.piSplitAt, s.2]
  have hslot : ((splitListsEquiv D x jstar s₀).symm (p, z) s₀).val = p.val := by
    simp [splitListsEquiv, Equiv.piSplitAt]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (D.Slot x))
    (fun s => ((splitListsEquiv D x jstar s₀).symm (p, z) s).val)
    (Finset.mem_univ s₀), hrest, hslot]

def listFiberSigmaEquiv (D : BandData) (x : ℝ) (jstar : ℕ)
    (s₀ : D.Slot x) (v : ℕ) :
    {z : D.Lists x jstar // D.listProduct z = v} ≃
      Σ p : D.SlotValue x jstar s₀,
        {z : RestLists D x jstar s₀ // p.val * restProduct D x jstar s₀ z = v} := by
  classical
  let e := splitListsEquiv D x jstar s₀
  let pairFiber : Type :=
    {q : D.SlotValue x jstar s₀ × RestLists D x jstar s₀ //
      q.1.val * restProduct D x jstar s₀ q.2 = v}
  let eFiber : {z : D.Lists x jstar // D.listProduct z = v} ≃ pairFiber := {
    toFun := fun z => ⟨e z.1, by
      calc
        (e z.1).1.val * restProduct D x jstar s₀ (e z.1).2 =
            D.listProduct (e.symm (e z.1)) := (listProduct_split D x jstar s₀ _ _).symm
        _ = v := by rw [e.symm_apply_apply]; exact z.2⟩
    invFun := fun q => ⟨e.symm q.1, by
      calc
        D.listProduct (e.symm q.1) =
            q.1.1.val * restProduct D x jstar s₀ q.1.2 := listProduct_split D x jstar s₀ _ _
        _ = v := q.2⟩
    left_inv := by
      intro z
      apply Subtype.ext
      exact e.left_inv z.1
    right_inv := by
      intro q
      apply Subtype.ext
      exact e.apply_symm_apply q.1 }
  exact eFiber.trans
    (Equiv.subtypeProdEquivSigmaSubtype
      (fun (p : D.SlotValue x jstar s₀) (z : RestLists D x jstar s₀) =>
        p.val * restProduct D x jstar s₀ z = v))

theorem listFiber_card_eq (D : BandData) (x : ℝ) (jstar : ℕ)
    (s₀ : D.Slot x) (v : ℕ) :
    Fintype.card {z : D.Lists x jstar // D.listProduct z = v} =
      ∑ p : D.SlotValue x jstar s₀,
        Fintype.card {z : RestLists D x jstar s₀ // p.val * restProduct D x jstar s₀ z = v} := by
  classical
  calc
    _ = Fintype.card (Σ p : D.SlotValue x jstar s₀,
          {z : RestLists D x jstar s₀ // p.val * restProduct D x jstar s₀ z = v}) :=
        Fintype.card_congr (listFiberSigmaEquiv D x jstar s₀ v)
    _ = _ := Fintype.card_sigma

theorem aQ_eq_fiber_card (D : BandData) (x : ℝ) (jstar v : ℕ) :
    D.aQ x jstar v =
      ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ *
        (Fintype.card {z : D.Lists x jstar // D.listProduct z = v} : ℝ) := by
  unfold BandData.aQ
  congr 1
  exact_mod_cast (Fintype.card_of_subtype
    (Finset.univ.filter (fun z : D.Lists x jstar => D.listProduct z = v))
    (by intro z; simp)).symm

theorem aQ_eq_slotFiber_sum (D : BandData) (x : ℝ) (jstar v : ℕ)
    (s₀ : D.Slot x) :
    D.aQ x jstar v =
      ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ *
        ∑ p : D.SlotValue x jstar s₀,
          (Fintype.card
            {z : RestLists D x jstar s₀ // p.val * restProduct D x jstar s₀ z = v} : ℝ) := by
  rw [aQ_eq_fiber_card D x jstar v, listFiber_card_eq D x jstar s₀ v]
  simp only [Nat.cast_sum]

theorem candidate_aQ_divisor_bound (C : CandidateData) (δ : ℝ)
    (hC : C.Geometry δ) (jstar : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℕ,
      C.bands.aQ x jstar v ≤ (v.divisors.card : ℝ) :=
  Erdos821.P6Slot.slotMultiplicityTask_proof C.bands hC.1 jstar

theorem candidate_band_weight_divisor_bound (C : CandidateData) (δ : ℝ)
    (hC : C.Geometry δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop,
      ∀ u : ℕ, 0 < u →
        C.bands.weight x jstar u ≤ L x ^ A * (u.divisors.card : ℝ) :=
  Erdos821.S56Core.band_weight_divisor_bound C.bands hC.1

theorem candidate_psi_bounds (C : CandidateData) (δ : ℝ)
    (hC : C.Geometry δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 ≤ C.psi y ∧ C.psi y ≤ M := by
  rcases hC with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hψ, hsupp, hnonneg, _⟩
  have hcont : Continuous C.psi := hψ.continuous
  have hcompact : IsCompact (C.psi '' Set.Icc (1 : ℝ) 2) :=
    isCompact_Icc.image_of_continuousOn hcont.continuousOn
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  have hM0 : 0 ≤ M := by
    have h1 : (1 : ℝ) ∈ Set.Icc 1 2 := by constructor <;> norm_num
    exact (hnonneg 1).trans (hM ⟨1, h1, rfl⟩)
  refine ⟨M, hM0, ?_⟩
  intro y
  have hnonnegY := hnonneg y
  by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
  · exact ⟨hnonnegY, hM ⟨y, hy, rfl⟩⟩
  · have hnotSupport : y ∉ Function.support C.psi := fun hySupport => hy (hsupp hySupport)
    have hzero : C.psi y = 0 := by
      by_contra hyzero
      exact hnotSupport (by simpa [Function.support] using hyzero)
    simpa [hzero] using hM0

theorem candidate_weight_divisor_bound (C : CandidateData) (δ : ℝ)
    (hC : C.Geometry δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop,
      ∀ u : ℕ, 0 < u →
        C.weighted x jstar u ≤ L x ^ K * (u.divisors.card : ℝ) := by
  obtain ⟨A, hA, hBand⟩ := candidate_band_weight_divisor_bound C δ hC
  obtain ⟨M, hM, hψ⟩ := candidate_psi_bounds C δ hC
  refine ⟨A + 1, by linarith, ?_⟩
  intro jstar
  filter_upwards [hBand jstar,
    Erdos821.S56Core.tendsto_L.eventually (eventually_ge_atTop M),
    Erdos821.S56Core.tendsto_L.eventually (eventually_gt_atTop 0)] with x hBand hMx hLpos
  intro u hu
  have hW0 : 0 ≤ C.bands.weight x jstar u :=
    Erdos821.S56Core.band_weight_nonneg C.bands x jstar u
  calc
    C.weighted x jstar u = C.bands.weight x jstar u * C.psi ((u : ℝ) / x) := rfl
    _ ≤ C.bands.weight x jstar u * M :=
      mul_le_mul_of_nonneg_left (hψ ((u : ℝ) / x)).2 hW0
    _ ≤ (L x ^ A * (u.divisors.card : ℝ)) * M :=
      mul_le_mul_of_nonneg_right (hBand u hu) hM
    _ = (L x ^ A * M) * (u.divisors.card : ℝ) := by ring
    _ ≤ (L x ^ A * L x) * (u.divisors.card : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left hMx (Real.rpow_nonneg (le_of_lt hLpos) _)
    _ = L x ^ (A + 1) * (u.divisors.card : ℝ) := by
      rw [Real.rpow_add hLpos A 1, Real.rpow_one]

theorem firstSlot_is_pure (D : BandData) (x : ℝ) (jstar : ℕ)
    (hr₀ : 1 ≤ D.r₀) (hjstar : 0 < jstar) :
    D.slotValues x jstar (firstSlot D x hr₀) = D.band x 0 := by
  have hzero : (0 : ℕ) ≠ jstar := by omega
  simp [BandData.slotValues, firstSlot, hzero]

theorem coprime_of_dvd_two_mul_add_one {d u : ℕ} (h : d ∣ 2 * u + 1) :
    Nat.Coprime u d := by
  apply Nat.coprime_of_dvd'
  intro p hp hpu hpd
  have hpN : p ∣ 2 * u + 1 := dvd_trans hpd h
  have hp2u : p ∣ 2 * u := hpu.mul_left 2
  have hp1 : p ∣ 1 := by
    simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub hpN hp2u
  exact (hp.not_dvd_one hp1).elim

def coprimeMass (C : CandidateData) (x : ℝ) (jstar d : ℕ) : ℝ :=
  ∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => Nat.Coprime u d),
    C.weighted x jstar u

def nonCoprimeMass (C : CandidateData) (x : ℝ) (jstar d : ℕ) : ℝ :=
  ∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => ¬ Nat.Coprime u d),
    C.weighted x jstar u

theorem candidate_mass_coprime_split (C : CandidateData) (x : ℝ)
    (jstar d : ℕ) :
    C.mass x jstar = coprimeMass C x jstar d + nonCoprimeMass C x jstar d := by
  unfold CandidateData.mass coprimeMass nonCoprimeMass
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.Icc 1 ⌊2 * x⌋₊) (fun u : ℕ => Nat.Coprime u d)
    (fun u : ℕ => C.weighted x jstar u)]

theorem candidate_remainder_principal_split (C : CandidateData) (x : ℝ)
    (jstar d : ℕ) :
    C.remainder x jstar d +
        nonCoprimeMass C x jstar d / (Nat.totient d : ℝ) =
      (∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1),
        C.weighted x jstar u) - coprimeMass C x jstar d / (Nat.totient d : ℝ) := by
  unfold CandidateData.remainder
  rw [candidate_mass_coprime_split]
  ring

def squarefreeModuli (y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊y⌋₊).filter Squarefree

def reciprocalTotientSquarefreeSum (y : ℝ) : ℝ :=
  ∑ d ∈ squarefreeModuli y, (d.totient : ℝ)⁻¹

def squarefreeModuliDivisibleBy (y : ℝ) (p : ℕ) : Finset ℕ :=
  (squarefreeModuli y).filter (fun d => p ∣ d)

def badSquarefreeReciprocalTotientSum (y : ℝ) (u : ℕ) : ℝ :=
  ∑ d ∈ squarefreeModuli y,
    if Nat.Coprime u d then 0 else (d.totient : ℝ)⁻¹

theorem reciprocalTotientSquarefreeSum_le_inv_sieveProduct (y : ℝ) :
    reciprocalTotientSquarefreeSum y ≤ (sieveProduct y)⁻¹ := by
  classical
  let D := squarefreeModuli y
  let P := primesUpTo y
  have hFactorSubset (d : ℕ) (hd : d ∈ D) : d.primeFactors ⊆ P := by
    intro p hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdpos : 0 < d := by
      have hdmem := (Finset.mem_filter.mp hd).1
      exact lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hdmem).1
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpLe : p ≤ d := Nat.le_of_dvd hdpos hpd
    have hdLe : d ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp ((Finset.mem_filter.mp hd).1)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPrime.pos, hpLe.trans hdLe⟩, hpPrime⟩
  have hFactorInj : Set.InjOn (fun d : ℕ => d.primeFactors) D := by
    intro d hd e he hde
    have hprodD := Nat.prod_primeFactors_of_squarefree ((Finset.mem_filter.mp hd).2)
    have hprodE := Nat.prod_primeFactors_of_squarefree ((Finset.mem_filter.mp he).2)
    change d.primeFactors = e.primeFactors at hde
    calc
      d = ∏ p ∈ d.primeFactors, p := hprodD.symm
      _ = ∏ p ∈ e.primeFactors, p := by rw [hde]
      _ = e := hprodE
  have hTotientProduct (d : ℕ) (hd : d ∈ D) :
      (d.totient : ℝ)⁻¹ = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1)⁻¹ := by
    have hprod := Nat.prod_primeFactors_of_squarefree ((Finset.mem_filter.mp hd).2)
    have htot := Nat.totient_mul_prod_primeFactors d
    rw [hprod] at htot
    have htot' : d * d.totient = d * ∏ p ∈ d.primeFactors, (p - 1) := by
      simpa only [Nat.mul_comm] using htot
    have htotNat : d.totient = ∏ p ∈ d.primeFactors, (p - 1) :=
      Nat.mul_left_cancel (by
        have hdpos : 0 < d := by
          have hdmem := (Finset.mem_filter.mp hd).1
          exact lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hdmem).1
        exact hdpos) htot'
    have htotReal : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
      calc
        (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) := by
          exact_mod_cast htotNat
        _ = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
          simpa using (Nat.cast_sub hpPrime.one_le :
            ((p - 1 : ℕ) : ℝ) = (p : ℝ) - (1 : ℕ))
    rw [htotReal, Finset.prod_inv_distrib]
  calc
    reciprocalTotientSquarefreeSum y =
        ∑ d ∈ D, ∏ p ∈ d.primeFactors, ((p : ℝ) - 1)⁻¹ := by
          apply Finset.sum_congr rfl
          intro d hd
          exact hTotientProduct d hd
    _ = ∑ s ∈ D.image (fun d : ℕ => d.primeFactors),
          ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
          rw [Finset.sum_image hFactorInj]
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr (by
              intro d hd
              exact Finset.mem_powerset.mpr (hFactorSubset d hd)))
          intro s hs hnot
          apply Finset.prod_nonneg
          intro p hp
          have hpP : p ∈ P := (Finset.mem_powerset.mp hs) hp
          have hpPrime := (Finset.mem_filter.mp hpP).2
          have hpCast : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
          have hden : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
          exact inv_nonneg.mpr hden
    _ = ∏ p ∈ P, (1 + ((p : ℝ) - 1)⁻¹) := by
          exact (Finset.prod_one_add (s := P)
            (f := fun p : ℕ => ((p : ℝ) - 1)⁻¹)).symm
    _ = (sieveProduct y)⁻¹ := by
          rw [Finset.prod_congr rfl]
          · rw [Finset.prod_inv_distrib]
            rfl
          · intro p hp
            have hpPrime := (Finset.mem_filter.mp hp).2
            have hpTwo : 2 ≤ p := hpPrime.two_le
            have hpReal : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
            have hne : (p : ℝ) - 1 ≠ 0 := by linarith
            have hpne : (p : ℝ) ≠ 0 := by positivity
            field_simp
            ring

theorem reciprocalTotientSquarefreeSum_eventually_le_log
    (hc : ClassicalInputs) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop,
      reciprocalTotientSquarefreeSum y ≤ K * Real.log y := by
  let c := Real.exp (-Real.eulerMascheroniConstant) / 2
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hclt : c < Real.exp (-Real.eulerMascheroniConstant) := by
    dsimp [c]
    have he := Real.exp_pos (-Real.eulerMascheroniConstant)
    linarith
  have hMertens := hc.mertens.2.eventually (Ioi_mem_nhds hclt)
  refine ⟨c⁻¹, inv_pos.mpr hcpos, ?_⟩
  filter_upwards [hMertens, eventually_gt_atTop (1 : ℝ)] with y hM hyle
  have hylog : 0 < Real.log y := Real.log_pos hyle
  have hprod : 0 < sieveProduct y := by
    have hmul : 0 < Real.log y * sieveProduct y := lt_trans hcpos hM
    rcases (mul_pos_iff.mp hmul) with ⟨_, hP⟩ | ⟨hneg, _⟩
    · exact hP
    · linarith
  have hinv : (sieveProduct y)⁻¹ ≤ Real.log y / c := by
    apply (le_div_iff₀ hcpos).2
    calc
      (sieveProduct y)⁻¹ * c = c * (sieveProduct y)⁻¹ := by ring
      _ ≤ (Real.log y * sieveProduct y) * (sieveProduct y)⁻¹ :=
        mul_le_mul_of_nonneg_right hM.le (inv_nonneg.mpr hprod.le)
      _ = Real.log y := by field_simp [ne_of_gt hprod]
  calc
    reciprocalTotientSquarefreeSum y ≤ (sieveProduct y)⁻¹ :=
      reciprocalTotientSquarefreeSum_le_inv_sieveProduct y
    _ ≤ Real.log y / c := hinv
    _ = c⁻¹ * Real.log y := by ring

theorem reciprocalTotientSquarefreeDivisibleBy_le
    (y : ℝ) (p : ℕ) (hp : p.Prime) :
    (∑ d ∈ squarefreeModuliDivisibleBy y p, (d.totient : ℝ)⁻¹) ≤
      ((p : ℝ) - 1)⁻¹ * reciprocalTotientSquarefreeSum y := by
  classical
  let D := squarefreeModuli y
  let Dp := squarefreeModuliDivisibleBy y p
  have hquotMem (d : ℕ) (hd : d ∈ Dp) : d / p ∈ D := by
    have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
    have hpd : p ∣ d := (Finset.mem_filter.mp hd).2
    have hdpos : 0 < d := by
      have hdmem := (Finset.mem_filter.mp hdD).1
      exact lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hdmem).1
    have hde : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hepos : 0 < d / p := by
      by_contra h
      cases he : d / p with
      | zero =>
          rw [he] at hde
          simp at hde
          exact hdpos.ne' hde.symm
      | succ n =>
          apply h
          rw [he]
          exact Nat.zero_lt_succ n
    have hdle : d ≤ ⌊y⌋₊ :=
      (Finset.mem_Icc.mp ((Finset.mem_filter.mp hdD).1)).2
    have heSq : Squarefree (d / p) :=
      (Finset.mem_filter.mp hdD).2 |>.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr hepos.ne', (Nat.div_le_self d p).trans hdle⟩, heSq⟩
  have hquotInj : Set.InjOn (fun d : ℕ => d / p) Dp := by
    intro d hd e he hde
    have hpd := (Finset.mem_filter.mp hd).2
    have hpe := (Finset.mem_filter.mp he).2
    change d / p = e / p at hde
    calc
      d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
      _ = p * (e / p) := by rw [hde]
      _ = e := Nat.mul_div_cancel' hpe
  have hterm (d : ℕ) (hd : d ∈ Dp) :
      (d.totient : ℝ)⁻¹ = ((p : ℝ) - 1)⁻¹ * ((d / p).totient : ℝ)⁻¹ := by
    have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
    have hsqD : Squarefree d := (Finset.mem_filter.mp hdD).2
    have hpd : p ∣ d := (Finset.mem_filter.mp hd).2
    have hde : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hpnot : ¬ p ∣ d / p := by
      intro hpe
      have hpp : p * p ∣ d := by
        rw [← hde]
        exact Nat.mul_dvd_mul_left p hpe
      exact (Nat.squarefree_iff_prime_squarefree.mp hsqD p hp) hpp
    have htotNat : d.totient = (p - 1) * (d / p).totient := by
      calc
        d.totient = (p * (d / p)).totient := by rw [hde]
        _ = (p - 1) * (d / p).totient :=
          Nat.totient_mul_of_prime_of_not_dvd hp hpnot
    have htotCast : (d.totient : ℝ) =
        ((p - 1 : ℕ) : ℝ) * ((d / p).totient : ℝ) := by
      exact_mod_cast htotNat
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using (Nat.cast_sub hp.one_le : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - (1 : ℕ))
    rw [hcast] at htotCast
    rw [htotCast, mul_inv]
  have hpFactor : 0 ≤ ((p : ℝ) - 1)⁻¹ := by
    have hpCast : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    exact inv_nonneg.mpr (le_trans (by norm_num) hpCast)
  calc
    (∑ d ∈ Dp, (d.totient : ℝ)⁻¹) =
        ∑ d ∈ Dp, ((p : ℝ) - 1)⁻¹ * ((d / p).totient : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro d hd
          exact hterm d hd
    _ = ((p : ℝ) - 1)⁻¹ * ∑ d ∈ Dp, ((d / p).totient : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
    _ = ((p : ℝ) - 1)⁻¹ *
          ∑ e ∈ Dp.image (fun d : ℕ => d / p), (e.totient : ℝ)⁻¹ := by
          congr 1
          rw [Finset.sum_image hquotInj]
    _ ≤ ((p : ℝ) - 1)⁻¹ * ∑ e ∈ D, (e.totient : ℝ)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hpFactor
          apply Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hquotMem)
          intro e he hnot
          positivity
    _ = ((p : ℝ) - 1)⁻¹ * reciprocalTotientSquarefreeSum y := by
          rfl

theorem badSquarefreeReciprocalTotientSum_le_primeFactors
    (y : ℝ) (u : ℕ) (hu : 0 < u) :
    badSquarefreeReciprocalTotientSum y u ≤
      reciprocalTotientSquarefreeSum y *
        ∑ p ∈ u.primeFactors, ((p : ℝ) - 1)⁻¹ := by
  classical
  let D := squarefreeModuli y
  have hPoint (d : ℕ) (hd : d ∈ D) :
      (if Nat.Coprime u d then 0 else (d.totient : ℝ)⁻¹) ≤
        ∑ p ∈ u.primeFactors, if p ∣ d then (d.totient : ℝ)⁻¹ else 0 := by
    by_cases hcop : Nat.Coprime u d
    · rw [if_pos hcop]
      apply Finset.sum_nonneg
      intro p hp
      split_ifs <;> positivity
    · have hcommon : ∃ p ∈ u.primeFactors, p ∣ d := by
        have hgcd : Nat.gcd u d ≠ 1 := by
          intro h
          exact hcop (Nat.coprime_iff_gcd_eq_one.mpr h)
        obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hgcd
        have hpu : p ∣ u := dvd_trans hpgcd (Nat.gcd_dvd_left u d)
        have hpd : p ∣ d := dvd_trans hpgcd (Nat.gcd_dvd_right u d)
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpu, hu.ne'⟩, hpd⟩
      obtain ⟨p, hpf, hpd⟩ := hcommon
      have hcardpos : 0 < (u.primeFactors.filter (fun q => q ∣ d)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpf, hpd⟩⟩
      have hcardNat : 1 ≤ (u.primeFactors.filter (fun q => q ∣ d)).card :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hcardpos)
      have hcard : (1 : ℝ) ≤
          ((u.primeFactors.filter (fun q => q ∣ d)).card : ℝ) := by
        exact_mod_cast hcardNat
      have hdpos : 0 < d := by
        have hdmem := (Finset.mem_filter.mp hd).1
        exact lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hdmem).1
      have hweight : 0 ≤ (d.totient : ℝ)⁻¹ := by positivity
      have hsumCard :
          (∑ p ∈ u.primeFactors, if p ∣ d then (d.totient : ℝ)⁻¹ else 0) =
            ((u.primeFactors.filter (fun q => q ∣ d)).card : ℝ) *
              (d.totient : ℝ)⁻¹ := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
      rw [if_neg hcop]
      calc
        (d.totient : ℝ)⁻¹ = 1 * (d.totient : ℝ)⁻¹ := by ring
        _ ≤ ((u.primeFactors.filter (fun q => q ∣ d)).card : ℝ) *
              (d.totient : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcard hweight
        _ = ∑ p ∈ u.primeFactors, if p ∣ d then (d.totient : ℝ)⁻¹ else 0 := hsumCard.symm
  calc
    badSquarefreeReciprocalTotientSum y u ≤
        ∑ d ∈ D, ∑ p ∈ u.primeFactors,
          if p ∣ d then (d.totient : ℝ)⁻¹ else 0 := by
          apply Finset.sum_le_sum
          intro d hd
          exact hPoint d hd
    _ = ∑ p ∈ u.primeFactors, ∑ d ∈ D,
          if p ∣ d then (d.totient : ℝ)⁻¹ else 0 := by
          rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ u.primeFactors,
          ((p : ℝ) - 1)⁻¹ * reciprocalTotientSquarefreeSum y := by
          apply Finset.sum_le_sum
          intro p hp
          have hpPrime := Nat.prime_of_mem_primeFactors hp
          have hinner :
              (∑ d ∈ D, if p ∣ d then (d.totient : ℝ)⁻¹ else 0) =
                ∑ d ∈ squarefreeModuliDivisibleBy y p, (d.totient : ℝ)⁻¹ := by
            change (∑ d ∈ squarefreeModuli y,
                if p ∣ d then (d.totient : ℝ)⁻¹ else 0) =
              ∑ d ∈ (squarefreeModuli y).filter (fun d => p ∣ d),
                (d.totient : ℝ)⁻¹
            rw [← Finset.sum_filter]
          rw [hinner]
          exact reciprocalTotientSquarefreeDivisibleBy_le y p hpPrime
    _ = reciprocalTotientSquarefreeSum y *
          ∑ p ∈ u.primeFactors, ((p : ℝ) - 1)⁻¹ := by
          rw [← Finset.sum_mul]
          ring

theorem primeFactors_card_le_natLog (u : ℕ) (hu : 0 < u) :
    u.primeFactors.card ≤ Nat.log 2 u := by
  have hprodLower : 2 ^ u.primeFactors.card ≤ ∏ p ∈ u.primeFactors, p := by
    calc
      2 ^ u.primeFactors.card = ∏ p ∈ u.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ u.primeFactors, p := by
        apply Finset.prod_le_prod
        intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).two_le
  have hprodUpper : (∏ p ∈ u.primeFactors, p) ≤ u :=
    Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u)
  exact Nat.le_log_of_pow_le Nat.one_lt_two (hprodLower.trans hprodUpper)

theorem candidate_primeFactor_reciprocal_sum_small
    (C : CandidateData) (δ : ℝ) (hB : C.Bounds δ) (jstar : ℕ)
    (hjstar : C.j₀ ≤ jstar) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ u : ℕ, C.weighted x jstar u ≠ 0 →
        (∑ p ∈ u.primeFactors, ((p : ℝ) - 1)⁻¹) ≤
          K * (L x ^ (19 : ℕ))⁻¹ := by
  obtain ⟨KB, CA, cmin, cmax, hKB, hcmin, hcmax, hbound⟩ := hB
  have hK : 0 < 8 / Real.log 2 := by positivity
  refine ⟨8 / Real.log 2, hK, ?_⟩
  filter_upwards [hbound jstar hjstar,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Filter.eventually_ge_atTop (2 : ℝ)] with x hxBound hxL hx2
  rcases hxBound with ⟨_, _, _, hweight0, _, hsupp⟩
  have hLpos : 0 < L x := by change 0 < Real.log x; linarith
  have hL20pos : 0 < L x ^ (20 : ℕ) := by positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxpos : 0 < x := by linarith
  intro u huWeight
  obtain ⟨hxu, hu2x, hrough⟩ := hsupp u huWeight
  have huPos : 0 < u := by
    have : x ≤ (u : ℝ) := hxu
    exact_mod_cast (lt_of_lt_of_le hxpos this)
  have huRealPos : 0 < (u : ℝ) := by exact_mod_cast huPos
  have hcardNat : u.primeFactors.card ≤ Nat.log 2 u :=
    primeFactors_card_le_natLog u huPos
  have hpowNat : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 huPos.ne'
  have hpowReal : (2 : ℝ) ^ Nat.log 2 u ≤ (u : ℝ) := by exact_mod_cast hpowNat
  have hlogPow : Real.log ((2 : ℝ) ^ Nat.log 2 u) ≤ Real.log (u : ℝ) :=
    Real.log_le_log (by positivity) hpowReal
  have hlogPowEq : Real.log ((2 : ℝ) ^ Nat.log 2 u) =
      (Nat.log 2 u : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have hcardReal : (u.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (u : ℝ) := by
    calc
      (u.primeFactors.card : ℝ) * Real.log 2 ≤
          (Nat.log 2 u : ℝ) * Real.log 2 := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardNat) hlog2pos.le
      _ = Real.log ((2 : ℝ) ^ Nat.log 2 u) := hlogPowEq.symm
      _ ≤ Real.log (u : ℝ) := hlogPow
  have huLog : Real.log (u : ℝ) ≤ 2 * L x := by
    have huUpper := Real.log_le_log huRealPos hu2x
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxpos.ne'] at huUpper
    have hlogtwo_le : Real.log 2 ≤ L x := by
      have hlogtwo_le_one : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      change Real.log 2 ≤ Real.log x
      exact hlogtwo_le_one.trans (by linarith [hxL])
    change Real.log (u : ℝ) ≤ 2 * Real.log x
    change Real.log (u : ℝ) ≤ Real.log 2 + Real.log x at huUpper
    change Real.log 2 ≤ Real.log x at hlogtwo_le
    linarith
  have hcardBound : (u.primeFactors.card : ℝ) ≤ 2 * L x / Real.log 2 :=
    (le_div_iff₀ hlog2pos).2 (hcardReal.trans huLog)
  have hterm (p : ℕ) (hp : p ∈ u.primeFactors) :
      ((p : ℝ) - 1)⁻¹ ≤ 2 / L x ^ (20 : ℕ) := by
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpLower := (hrough p hpPrime (Nat.dvd_of_mem_primeFactors hp)).1
    have hpCast : L x ^ (20 : ℕ) ≤ (p : ℝ) := by exact_mod_cast hpLower
    have hpow2 : 2 ≤ L x ^ (20 : ℕ) := by
      calc
        (2 : ℝ) ≤ L x := hxL
        _ ≤ L x ^ (20 : ℕ) := by
          have hpow19 : 1 ≤ L x ^ (19 : ℕ) :=
            one_le_pow₀ (show 1 ≤ L x by change 1 ≤ Real.log x; linarith)
          have hmul : L x ≤ L x * L x ^ (19 : ℕ) := by
            simpa using mul_le_mul_of_nonneg_left hpow19 (by linarith : 0 ≤ L x)
          rw [show L x * L x ^ (19 : ℕ) = L x ^ (20 : ℕ) by
            rw [pow_succ]
            ring] at hmul
          exact hmul
    have hpTwo : 2 ≤ (p : ℝ) := hpow2.trans hpCast
    have hpden : L x ^ (20 : ℕ) / 2 ≤ (p : ℝ) - 1 := by
      linarith
    have hdenpos : 0 < (p : ℝ) - 1 := by
      linarith
    have hLdenpos : 0 < L x ^ (20 : ℕ) / 2 := by positivity
    have hinv : ((p : ℝ) - 1)⁻¹ ≤ (L x ^ (20 : ℕ) / 2)⁻¹ :=
      (inv_le_inv₀ hdenpos hLdenpos).2 hpden
    simpa using hinv
  have hsumBound :
      (∑ p ∈ u.primeFactors, ((p : ℝ) - 1)⁻¹) ≤
        (u.primeFactors.card : ℝ) * (2 / L x ^ (20 : ℕ)) := by
    calc
      _ ≤ ∑ p ∈ u.primeFactors, 2 / L x ^ (20 : ℕ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact hterm p hp
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hraw :
      (∑ p ∈ u.primeFactors, ((p : ℝ) - 1)⁻¹) ≤
        (2 * L x / Real.log 2) * (2 / L x ^ (20 : ℕ)) :=
    hsumBound.trans (mul_le_mul_of_nonneg_right hcardBound (by positivity))
  have hresult :
      (2 * L x / Real.log 2) * (2 / L x ^ (20 : ℕ)) ≤
        (8 / Real.log 2) * (L x ^ (19 : ℕ))⁻¹ := by
    have hpow : L x ^ (20 : ℕ) = L x ^ (19 : ℕ) * L x := by
      rw [pow_succ]
    rw [hpow]
    have hpowPos : 0 < L x ^ (19 : ℕ) := pow_pos hLpos _
    have hEq : (2 * L x / Real.log 2) * (2 / (L x ^ (19 : ℕ) * L x)) =
        (4 / Real.log 2) * (L x ^ (19 : ℕ))⁻¹ := by
      field_simp [ne_of_gt hLpos, ne_of_gt hlog2pos, ne_of_gt hpowPos]
      <;> ring
    rw [hEq]
    have hconst : 4 / Real.log 2 ≤ 8 / Real.log 2 := by
      exact div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) hlog2pos.le
    exact mul_le_mul_of_nonneg_right hconst (inv_nonneg.mpr hpowPos.le)
  exact hraw.trans hresult

theorem sum_nonCoprimeMass_div_eq_badSquarefreeSum
    (C : CandidateData) (x y : ℝ) (jstar : ℕ) :
    (∑ d ∈ squarefreeModuli y,
      nonCoprimeMass C x jstar d / (Nat.totient d : ℝ)) =
      ∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊,
        C.weighted x jstar u * badSquarefreeReciprocalTotientSum y u := by
  classical
  unfold nonCoprimeMass badSquarefreeReciprocalTotientSum
  calc
    _ = ∑ d ∈ squarefreeModuli y, ∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊,
        if Nat.Coprime u d then 0 else
          C.weighted x jstar u * (Nat.totient d : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_filter, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u hu
      by_cases hcop : Nat.Coprime u d <;> simp [hcop, div_eq_mul_inv]
    _ = ∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊, ∑ d ∈ squarefreeModuli y,
        if Nat.Coprime u d then 0 else
          C.weighted x jstar u * (Nat.totient d : ℝ)⁻¹ := by
      rw [Finset.sum_comm]
    _ = ∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊,
        C.weighted x jstar u *
          (∑ d ∈ squarefreeModuli y,
            if Nat.Coprime u d then 0 else (Nat.totient d : ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hcop : Nat.Coprime u d <;> simp [hcop]
    _ = _ := rfl

theorem candidate_nonCoprimeMass_squarefree_sum_small
    (hc : ClassicalInputs) (C : CandidateData) (δ : ℝ) (hB : C.Bounds δ)
    (jstar : ℕ) (hjstar : C.j₀ ≤ jstar) (θ : ℝ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      (∑ d ∈ squarefreeModuli (x ^ θ),
        nonCoprimeMass C x jstar d / (Nat.totient d : ℝ)) ≤
          K * C.mass x jstar * (L x ^ (18 : ℕ))⁻¹ := by
  obtain ⟨Kprime, hKprime, hprime⟩ :=
    candidate_primeFactor_reciprocal_sum_small C δ hB jstar hjstar
  obtain ⟨Krec, hKrec, hrec0⟩ := reciprocalTotientSquarefreeSum_eventually_le_log hc
  let hpowTop : Tendsto (fun x : ℝ => x ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_id
  have hrec := hpowTop.eventually hrec0
  obtain ⟨KB, CA, cmin, cmax, hKB, hcmin, hcmax, hbound⟩ := hB
  refine ⟨Krec * Kprime, mul_pos hKrec hKprime, ?_⟩
  filter_upwards [hprime, hrec, hbound jstar hjstar,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (2 : ℝ)] with x hxprime hxrec hxB hxL hx2
  rcases hxB with ⟨_, _, _, hweight0, _, hsupp⟩
  have hLpos : 0 < L x := by change 0 < Real.log x; linarith
  have hxpos : 0 < x := by linarith
  have hlogy : 0 ≤ Real.log (x ^ θ) ∧ Real.log (x ^ θ) ≤ L x := by
    rw [Real.log_rpow hxpos]
    constructor
    · exact mul_nonneg hθ.le hLpos.le
    · exact (mul_le_mul_of_nonneg_right hθ' hLpos.le).trans_eq (by ring)
  have hL18pos : 0 < L x ^ (18 : ℕ) := pow_pos hLpos _
  have hL19pos : 0 < L x ^ (19 : ℕ) := pow_pos hLpos _
  have hpow : L x ^ (19 : ℕ) = L x ^ (18 : ℕ) * L x := by
    rw [pow_succ]
  have hscale :
      Krec * Real.log (x ^ θ) * (Kprime * (L x ^ (19 : ℕ))⁻¹) ≤
        (Krec * Kprime) * (L x ^ (18 : ℕ))⁻¹ := by
    calc
      Krec * Real.log (x ^ θ) * (Kprime * (L x ^ (19 : ℕ))⁻¹) =
          (Krec * Kprime) * (Real.log (x ^ θ) * (L x ^ (19 : ℕ))⁻¹) := by ring
      _ ≤ (Krec * Kprime) * (L x * (L x ^ (19 : ℕ))⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlogy.2 (inv_nonneg.mpr hL19pos.le))
          (mul_nonneg hKrec.le hKprime.le)
      _ = (Krec * Kprime) * (L x ^ (18 : ℕ))⁻¹ := by
        have hcancel : L x * (L x ^ (19 : ℕ))⁻¹ = (L x ^ (18 : ℕ))⁻¹ := by
          rw [hpow]
          field_simp [ne_of_gt hLpos, ne_of_gt hL18pos]
        rw [hcancel]
  have hbadMassIdentity := sum_nonCoprimeMass_div_eq_badSquarefreeSum C x (x ^ θ) jstar
  have hcoeff (u : ℕ) (hnz : C.weighted x jstar u ≠ 0) :
      badSquarefreeReciprocalTotientSum (x ^ θ) u ≤
        (Krec * Kprime) * (L x ^ (18 : ℕ))⁻¹ := by
    have huPos : 0 < u := by
      have hxu := (hsupp u hnz).1
      exact_mod_cast (lt_of_lt_of_le hxpos hxu)
    have hbad := badSquarefreeReciprocalTotientSum_le_primeFactors
      (x ^ θ) u huPos
    have hpBound := hxprime u hnz
    have hpNonneg : 0 ≤ ∑ p ∈ u.primeFactors, ((p : ℝ) - 1)⁻¹ := by
      apply Finset.sum_nonneg
      intro p hp
      have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpTwo : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPrime.one_le
      exact inv_nonneg.mpr (by linarith)
    calc
      badSquarefreeReciprocalTotientSum (x ^ θ) u ≤
          reciprocalTotientSquarefreeSum (x ^ θ) *
            (∑ p ∈ u.primeFactors, ((p : ℝ) - 1)⁻¹) := hbad
      _ ≤ (Krec * Real.log (x ^ θ)) *
            (Kprime * (L x ^ (19 : ℕ))⁻¹) := by
          calc
            _ ≤ (Krec * Real.log (x ^ θ)) *
                (∑ p ∈ u.primeFactors, ((p : ℝ) - 1)⁻¹) :=
                  mul_le_mul_of_nonneg_right hxrec hpNonneg
            _ ≤ _ := mul_le_mul_of_nonneg_left hpBound
                  (mul_nonneg hKrec.le hlogy.1)
      _ ≤ (Krec * Kprime) * (L x ^ (18 : ℕ))⁻¹ := hscale
  have hsumBound :
      (∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊,
        C.weighted x jstar u * badSquarefreeReciprocalTotientSum (x ^ θ) u) ≤
        (Krec * Kprime) * (L x ^ (18 : ℕ))⁻¹ * C.mass x jstar := by
    calc
      _ ≤ ∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          C.weighted x jstar u * ((Krec * Kprime) * (L x ^ (18 : ℕ))⁻¹) := by
            apply Finset.sum_le_sum
            intro u hu
            by_cases hzero : C.weighted x jstar u = 0
            · simp [hzero]
            · exact mul_le_mul_of_nonneg_left (hcoeff u hzero) (hweight0 u)
      _ = _ := by
        rw [← Finset.sum_mul]
        simp [CandidateData.mass, mul_comm, mul_assoc]
  calc
    _ = ∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊,
        C.weighted x jstar u * badSquarefreeReciprocalTotientSum (x ^ θ) u :=
          hbadMassIdentity
    _ ≤ (Krec * Kprime) * (L x ^ (18 : ℕ))⁻¹ * C.mass x jstar := hsumBound
    _ = (Krec * Kprime) * C.mass x jstar * (L x ^ (18 : ℕ))⁻¹ := by ring

theorem candidate_nonCoprimeMass_oddSquarefree_sum_small
    (hc : ClassicalInputs) (C : CandidateData) (δ : ℝ) (hB : C.Bounds δ)
    (jstar : ℕ) (hjstar : C.j₀ ≤ jstar) (θ : ℝ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
        nonCoprimeMass C x jstar d / (Nat.totient d : ℝ)) ≤
          K * C.mass x jstar * (L x ^ (18 : ℕ))⁻¹ := by
  obtain ⟨K, hK, hprincipal⟩ :=
    candidate_nonCoprimeMass_squarefree_sum_small hc C δ hB jstar hjstar θ hθ hθ'
  obtain ⟨KB, CA, cmin, cmax, hKB, hcmin, hcmax, hbound⟩ := hB
  refine ⟨K, hK, ?_⟩
  filter_upwards [hprincipal, hbound jstar hjstar] with x hprincipal hxB
  rcases hxB with ⟨_, _, _, hweight0, _, _⟩
  let S := (Finset.Icc 1 ⌊x ^ θ⌋₊).filter
    (fun d => Odd d ∧ Squarefree d)
  have hsub : S ⊆ squarefreeModuli (x ^ θ) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdmem, _, hsq⟩
    exact Finset.mem_filter.mpr ⟨hdmem, hsq⟩
  have hnonneg (d : ℕ) :
      0 ≤ nonCoprimeMass C x jstar d / (Nat.totient d : ℝ) := by
    apply div_nonneg
    · unfold nonCoprimeMass
      apply Finset.sum_nonneg
      intro u hu
      exact hweight0 u
    · exact Nat.cast_nonneg _
  calc
    (∑ d ∈ S, nonCoprimeMass C x jstar d / (Nat.totient d : ℝ)) ≤
        ∑ d ∈ squarefreeModuli (x ^ θ),
          nonCoprimeMass C x jstar d / (Nat.totient d : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd hnot
      exact hnonneg d
    _ ≤ K * C.mass x jstar * (L x ^ (18 : ℕ))⁻¹ := hprincipal

theorem candidate_remainder_abs_le_nonprincipal_add_correction
    (C : CandidateData) (x : ℝ) (jstar d : ℕ)
    (hd : 0 < d) (hweight0 : ∀ u, 0 ≤ C.weighted x jstar u) :
    |C.remainder x jstar d| ≤
      |(∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1),
          C.weighted x jstar u) -
        coprimeMass C x jstar d / (Nat.totient d : ℝ)| +
      nonCoprimeMass C x jstar d / (Nat.totient d : ℝ) := by
  have hsplit := candidate_remainder_principal_split C x jstar d
  have hphi : 0 < (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hd
  have hnonneg : 0 ≤ nonCoprimeMass C x jstar d := by
    unfold nonCoprimeMass
    apply Finset.sum_nonneg
    intro u hu
    exact hweight0 u
  have hcorrection : 0 ≤ nonCoprimeMass C x jstar d / (Nat.totient d : ℝ) :=
    div_nonneg hnonneg hphi.le
  have hrewrite : C.remainder x jstar d =
      (∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1),
        C.weighted x jstar u) -
        coprimeMass C x jstar d / (Nat.totient d : ℝ) -
        nonCoprimeMass C x jstar d / (Nat.totient d : ℝ) := by
    linarith
  calc
    |C.remainder x jstar d| =
        |((∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1),
            C.weighted x jstar u) -
          coprimeMass C x jstar d / (Nat.totient d : ℝ)) -
          nonCoprimeMass C x jstar d / (Nat.totient d : ℝ)| := by rw [hrewrite]
    _ ≤ |(∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1),
          C.weighted x jstar u) -
        coprimeMass C x jstar d / (Nat.totient d : ℝ)| +
        |nonCoprimeMass C x jstar d / (Nat.totient d : ℝ)| := abs_sub _ _
    _ = _ := by rw [abs_of_nonneg hcorrection]

theorem candidate_remainder_sum_bound_of_nonprincipal
    (hc : ClassicalInputs) (C : CandidateData) (δ : ℝ)
    (hB : C.Bounds δ) (jstar : ℕ) (hjstar : C.j₀ ≤ jstar)
    (θ D : ℝ) (hθ : θ < 1 / 2) (_hD : 0 < D)
    (hNonprincipal : ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
        |(∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1),
            C.weighted x jstar u) -
          coprimeMass C x jstar d / (Nat.totient d : ℝ)|) ≤
        K * (x * L x ^ (-D))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
        |C.remainder x jstar d|) ≤
        K * (x * L x ^ (-D) + C.mass x jstar * L x ^ (-18 : ℝ)) := by
  have hB' := hB
  obtain ⟨KB, CA, cmin, cmax, hKB, hcmin, hcmax, hBounds⟩ := hB'
  obtain ⟨Knp, hKnp, hnp⟩ := hNonprincipal
  by_cases hθpos : 0 < θ
  · have hθle : θ ≤ 1 := by linarith
    obtain ⟨Kp, hKp, hp⟩ :=
      candidate_nonCoprimeMass_oddSquarefree_sum_small hc C δ hB jstar hjstar θ hθpos hθle
    refine ⟨Knp + Kp, add_pos hKnp hKp, ?_⟩
    filter_upwards [hnp, hp, hBounds jstar hjstar,
      eventually_gt_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop 2] with x hnpX hpX hBX hx hlog
    rcases hBX with ⟨_, _, _, hweight0, _, _⟩
    have hxpos : 0 < x := by linarith
    have hLpos : 0 < L x := by
      change 0 < Real.log x
      linarith
    have hmass0 : 0 ≤ C.mass x jstar := by
      unfold CandidateData.mass
      apply Finset.sum_nonneg
      intro u hu
      exact hweight0 u
    have hterm1 : 0 ≤ x * L x ^ (-D) :=
      mul_nonneg hxpos.le (Real.rpow_nonneg hLpos.le _)
    have hterm2 : 0 ≤ C.mass x jstar * L x ^ (-18 : ℝ) :=
      mul_nonneg hmass0 (Real.rpow_nonneg hLpos.le _)
    have hpow : (L x ^ (18 : ℕ) : ℝ)⁻¹ = L x ^ (-18 : ℝ) := by
      rw [Real.rpow_neg hLpos.le]
      exact (congrArg (fun z : ℝ => z⁻¹) (Real.rpow_natCast (L x) 18)).symm
    have hpX' :
        (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
          nonCoprimeMass C x jstar d / (Nat.totient d : ℝ)) ≤
          Kp * C.mass x jstar * L x ^ (-18 : ℝ) := by
      calc
        _ ≤ Kp * C.mass x jstar * (L x ^ (18 : ℕ))⁻¹ := hpX
        _ = Kp * C.mass x jstar * L x ^ (-18 : ℝ) := by rw [hpow]
    have hsum :
        (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
          |C.remainder x jstar d|) ≤
          (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
            |(∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1),
                C.weighted x jstar u) -
              coprimeMass C x jstar d / (Nat.totient d : ℝ)|) +
          (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
            nonCoprimeMass C x jstar d / (Nat.totient d : ℝ)) := by
      calc
        _ ≤ ∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
            (|(∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1),
                C.weighted x jstar u) -
              coprimeMass C x jstar d / (Nat.totient d : ℝ)| +
              nonCoprimeMass C x jstar d / (Nat.totient d : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdpos : 0 < d := by
            have hdi := (Finset.mem_filter.mp hd).1
            exact lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hdi).1
          exact candidate_remainder_abs_le_nonprincipal_add_correction
            C x jstar d hdpos hweight0
        _ = _ := by rw [Finset.sum_add_distrib]
    have hbound :
        (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
          |C.remainder x jstar d|) ≤
          Knp * (x * L x ^ (-D)) +
            Kp * C.mass x jstar * L x ^ (-18 : ℝ) :=
      hsum.trans (add_le_add hnpX hpX')
    refine hbound.trans ?_
    nlinarith [mul_nonneg hKnp.le hterm2, mul_nonneg hKp.le hterm1]
  · have hθnonpos : θ ≤ 0 := le_of_not_gt hθpos
    refine ⟨1, by norm_num, ?_⟩
    filter_upwards [hBounds jstar hjstar, eventually_gt_atTop (2 : ℝ)] with x hBX hx
    rcases hBX with ⟨_, _, _, hweight0, _, _⟩
    have hxpos : 0 < x := by linarith
    have hxone : 1 < x := by linarith
    have hlog : 0 ≤ Real.log x := (Real.log_pos hxone).le
    have hθlog : Real.log x * θ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlog hθnonpos
    have hpow : x ^ θ ≤ 1 := by
      rw [Real.rpow_def_of_pos hxpos]
      exact Real.exp_le_one_iff.mpr hθlog
    let S := (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d)
    have hsumzero : (∑ d ∈ S, |C.remainder x jstar d|) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hdI := (Finset.mem_filter.mp hd).1
      have hdle : d ≤ ⌊x ^ θ⌋₊ := (Finset.mem_Icc.mp hdI).2
      have hdleR : (d : ℝ) ≤ 1 := by
        calc
          (d : ℝ) ≤ (⌊x ^ θ⌋₊ : ℝ) := by exact_mod_cast hdle
          _ ≤ x ^ θ := Nat.floor_le (Real.rpow_nonneg hxpos.le θ)
          _ ≤ 1 := hpow
      have hdge : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hdleNat : d ≤ 1 := by exact_mod_cast hdleR
      have hdEq : d = 1 := by omega
      subst d
      have hrem : C.remainder x jstar 1 = 0 := by
        unfold CandidateData.remainder CandidateData.mass
        have hfilter :
            (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => 1 ∣ 2 * u + 1) =
              Finset.Icc 1 ⌊2 * x⌋₊ := by
          ext u
          simp
        rw [hfilter]
        simp [Nat.totient_one]
      rw [hrem]
      simp
    have hLpos : 0 < L x := by
      change 0 < Real.log x
      exact Real.log_pos hxone
    have hmass0 : 0 ≤ C.mass x jstar := by
      unfold CandidateData.mass
      apply Finset.sum_nonneg
      intro u hu
      exact hweight0 u
    have hterm1 : 0 ≤ x * L x ^ (-D) :=
      mul_nonneg hxpos.le (Real.rpow_nonneg hLpos.le _)
    have hterm2 : 0 ≤ C.mass x jstar * L x ^ (-18 : ℝ) :=
      mul_nonneg hmass0 (Real.rpow_nonneg hLpos.le _)
    rw [hsumzero]
    positivity

theorem candidate_typeI_of_nonprincipal_bounds
    (hc : ClassicalInputs) (C : CandidateData) (δ : ℝ) (hB : C.Bounds δ)
    (hNonprincipal : ∀ θ D : ℝ, θ < 1 / 2 → 0 < D →
      ∀ jstar : ℕ, C.j₀ ≤ jstar → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
        (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
          |(∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1),
              C.weighted x jstar u) -
            coprimeMass C x jstar d / (Nat.totient d : ℝ)|) ≤
          K * (x * L x ^ (-D))) :
    C.TypeI := by
  intro θ D hθ hD jstar hjstar
  exact candidate_remainder_sum_bound_of_nonprincipal hc C δ hB jstar hjstar
    θ D hθ hD (hNonprincipal θ D hθ hD jstar hjstar)

theorem candidate_remainder_one (C : CandidateData) (x : ℝ) (jstar : ℕ) :
    C.remainder x jstar 1 = 0 := by
  unfold CandidateData.remainder CandidateData.mass
  have hfilter :
      (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => 1 ∣ 2 * u + 1) =
        Finset.Icc 1 ⌊2 * x⌋₊ := by
    ext u
    simp
  rw [hfilter]
  simp [Nat.totient_one]

end Erdos821.P7B

end
end

-- Source module Erdos821.P7Char.Task
section
noncomputable section
open scoped BigOperators
open Filter Erdos821.Blueprint.Analytic

namespace Erdos821.P7Char

open Erdos821.Blueprint

/-- The progression sum `∑_{u ≤ 2x, d ∣ 2u+1} w(u)`. -/
def progressionSum (C : CandidateData) (x : ℝ) (jstar d : ℕ) : ℝ :=
  ∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun u => d ∣ 2 * u + 1), C.weighted x jstar u

def NonprincipalTypeITask : Prop :=
  ∀ (_hc : ClassicalInputs) (δ : ℝ) (C : CandidateData), C.Geometry δ → C.Bounds δ →
    ∀ θ D : ℝ, θ < 1 / 2 → 0 < D →
      ∀ jstar : ℕ, C.j₀ ≤ jstar → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
        (∑ d ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun d => Odd d ∧ Squarefree d),
          |progressionSum C x jstar d -
            Erdos821.P7B.coprimeMass C x jstar d / (Nat.totient d : ℝ)|) ≤
          K * (x * L x ^ (-D))

end Erdos821.P7Char

end
end

-- Source module Erdos821.P7Char.Extraction
section
/-! Extraction of one pure slot from the candidate weight:
`weight(u) = ∑_{p ∈ slot, p ∣ u} β(u/p)`, and the resulting bilinear form. -/
noncomputable section
open scoped BigOperators Pointwise
open Filter Erdos821.Blueprint.Analytic

namespace Erdos821.P7Char

open Erdos821.Blueprint Erdos821.P7B

variable (D : BandData)

def normQ (x : ℝ) : ℝ := ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹

theorem normQ_nonneg (x : ℝ) : 0 ≤ normQ D x := by
  unfold normQ; positivity

def restCount (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x) (m : ℕ) : ℝ :=
  normQ D x * (Fintype.card {z : RestLists D x jstar s₀ // restProduct D x jstar s₀ z = m} : ℝ)

/-- Coefficient of the complementary variable after extracting slot `s₀`. -/
def beta (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x) (r : ℕ) : ℝ :=
  restCount D x jstar s₀ (groupFreePart (D.groups x) r) *
    markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) r

theorem restCount_nonneg (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x) (m : ℕ) :
    0 ≤ restCount D x jstar s₀ m :=
  mul_nonneg (normQ_nonneg D x) (Nat.cast_nonneg _)

theorem beta_nonneg (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x) (r : ℕ) :
    0 ≤ beta D x jstar s₀ r :=
  mul_nonneg (restCount_nonneg D x jstar s₀ _)
    (S56Core.markWeight_nonneg _ _ D.geometry.damping.1.le _ r)

theorem aQ_eq_sum_slotValues (x : ℝ) (jstar v : ℕ) (s₀ : D.Slot x) :
    D.aQ x jstar v = ∑ p ∈ D.slotValues x jstar s₀,
      normQ D x * (Fintype.card
        {z : RestLists D x jstar s₀ // p * restProduct D x jstar s₀ z = v} : ℝ) := by
  rw [aQ_eq_slotFiber_sum D x jstar v s₀, Finset.mul_sum]
  exact (Finset.sum_subtype (D.slotValues x jstar s₀) (fun _ => Iff.rfl)
    (fun p => normQ D x * (Fintype.card
      {z : RestLists D x jstar s₀ // p * restProduct D x jstar s₀ z = v} : ℝ))).symm

theorem card_slot_fiber (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x) (p u : ℕ) (hp : p.Prime)
    (hfree : S56Core.GroupFree (D.groups x) p) (hu : 0 < u) :
    Fintype.card {z : RestLists D x jstar s₀ //
        p * restProduct D x jstar s₀ z = groupFreePart (D.groups x) u} =
      if p ∣ u then Fintype.card {z : RestLists D x jstar s₀ //
        restProduct D x jstar s₀ z = groupFreePart (D.groups x) (u / p)} else 0 := by
  split_ifs with hpu
  · have hq : 0 < u / p := Nat.div_pos (Nat.le_of_dvd hu hpu) hp.pos
    have hg : groupFreePart (D.groups x) u = p * groupFreePart (D.groups x) (u / p) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpu]
      exact S56Core.groupFreePart_mul _ p (u / p) hp.pos hq hfree
    rw [hg]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight
      (fun z => ⟨fun h => Nat.eq_of_mul_eq_mul_left hp.pos h, fun h => by rw [h]⟩)
  · rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨z, hz⟩
    exact hpu ((Dvd.intro _ hz).trans (S56Core.groupFreePart_dvd _ u hu))

theorem weight_extract (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x)
    (hB : ∀ p ∈ D.slotValues x jstar s₀, p.Prime ∧ S56Core.GroupFree (D.groups x) p)
    (u : ℕ) (hu : 0 < u) :
    D.weight x jstar u = ∑ p ∈ D.slotValues x jstar s₀,
      if p ∣ u then beta D x jstar s₀ (u / p) else 0 := by
  unfold BandData.weight
  rw [aQ_eq_sum_slotValues D x jstar _ s₀, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  obtain ⟨hpp, hfree⟩ := hB p hp
  rw [card_slot_fiber D x jstar s₀ p u hpp hfree hu]
  split_ifs with hpu
  · unfold beta restCount
    have hm : markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u =
        markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) (u / p) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpu]
      exact S56Core.markWeight_mul _ p (u / p) hfree _ _
    rw [hm]
  · simp

theorem psi_eq_zero_of_gt (psi : ℝ → ℝ) (hψ : Function.support psi ⊆ Set.Icc 1 2)
    (y : ℝ) (hy : 2 < y) : psi y = 0 := by
  by_contra h
  have := (hψ (Function.mem_support.2 h)).2
  linarith

theorem weighted_sum_extract (C : CandidateData) (x : ℝ) (hx : 0 < x) (jstar : ℕ)
    (s₀ : C.bands.Slot x)
    (hB : ∀ p ∈ C.bands.slotValues x jstar s₀,
      p.Prime ∧ S56Core.GroupFree (C.bands.groups x) p)
    (hψ : Function.support C.psi ⊆ Set.Icc 1 2)
    (F : ℕ → ℂ) (N : ℕ → ℕ) (hN : ∀ p ∈ C.bands.slotValues x jstar s₀, ⌊2 * x⌋₊ / p ≤ N p) :
    ∑ u ∈ Finset.Icc 1 ⌊2 * x⌋₊, (C.weighted x jstar u : ℂ) * F u =
      ∑ p ∈ C.bands.slotValues x jstar s₀, ∑ r ∈ Finset.Icc 1 (N p),
        (beta C.bands x jstar s₀ r : ℂ) * (C.psi ((p : ℝ) * r / x) : ℂ) * F (p * r) := by
  set M := ⌊2 * x⌋₊ with hM
  have h1 : ∀ u ∈ Finset.Icc 1 M, (C.weighted x jstar u : ℂ) * F u =
      ∑ p ∈ C.bands.slotValues x jstar s₀,
        if p ∣ u then (beta C.bands x jstar s₀ (u / p) : ℂ) * (C.psi ((u : ℝ) / x) : ℂ) * F u
        else 0 := by
    intro u hu
    have hu0 : 0 < u := (Finset.mem_Icc.1 hu).1
    unfold CandidateData.weighted
    rw [weight_extract C.bands x jstar s₀ hB u hu0, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  obtain ⟨hpp, _⟩ := hB p hp
  rw [← Finset.sum_filter]
  have hbij : ∑ u ∈ (Finset.Icc 1 M).filter (fun u => p ∣ u),
      (beta C.bands x jstar s₀ (u / p) : ℂ) * (C.psi ((u : ℝ) / x) : ℂ) * F u =
      ∑ r ∈ Finset.Icc 1 (M / p),
        (beta C.bands x jstar s₀ r : ℂ) * (C.psi ((p : ℝ) * r / x) : ℂ) * F (p * r) := by
    apply Finset.sum_nbij' (fun u => u / p) (fun r => p * r)
    · intro u hu
      obtain ⟨huI, hpu⟩ := Finset.mem_filter.1 hu
      obtain ⟨hu1, huM⟩ := Finset.mem_Icc.1 huI
      exact Finset.mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hu1 hpu) hpp.pos,
        Nat.div_le_div_right huM⟩
    · intro r hr
      obtain ⟨hr1, hrM⟩ := Finset.mem_Icc.1 hr
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, dvd_mul_right p r⟩
      · exact Nat.mul_pos hpp.pos hr1
      · calc p * r ≤ p * (M / p) := Nat.mul_le_mul_left p hrM
          _ ≤ M := Nat.mul_div_le M p
    · intro u hu
      exact Nat.mul_div_cancel' (Finset.mem_filter.1 hu).2
    · intro r _
      exact Nat.mul_div_cancel_left r hpp.pos
    · intro u hu
      have hpu := (Finset.mem_filter.1 hu).2
      have hu' : p * (u / p) = u := Nat.mul_div_cancel' hpu
      have hcast : ((u : ℕ) : ℝ) = (p : ℝ) * ((u / p : ℕ) : ℝ) := by
        rw [← Nat.cast_mul, hu']
      rw [hu', hcast]
  rw [hbij]
  apply Finset.sum_subset
  · intro r hr
    obtain ⟨hr1, hrM⟩ := Finset.mem_Icc.1 hr
    exact Finset.mem_Icc.2 ⟨hr1, hrM.trans (hN p hp)⟩
  · intro r hr hnot
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.1 hr
    have hgt : M / p < r := by
      by_contra hle
      exact hnot (Finset.mem_Icc.2 ⟨hr1, not_lt.1 hle⟩)
    have hMlt : M < p * r := by
      have := (Nat.div_lt_iff_lt_mul hpp.pos).1 hgt
      linarith [mul_comm r p]
    have h2x : 2 * x < ((p * r : ℕ) : ℝ) := by
      have h2x0 : 0 ≤ 2 * x := by linarith
      exact (Nat.floor_lt h2x0).1 hMlt
    have hz : C.psi ((p : ℝ) * r / x) = 0 := by
      apply psi_eq_zero_of_gt C.psi hψ
      rw [lt_div_iff₀ hx]
      push_cast at h2x
      linarith
    rw [hz]
    simp

/-! ### Coefficient bounds -/

theorem card_divisors_prime_mul_le (p m : ℕ) (hp : p.Prime) :
    ((p * m).divisors.card : ℝ) ≤ 2 * (m.divisors.card : ℝ) := by
  have h := Finset.card_mul_le (s := p.divisors) (t := m.divisors)
  rw [← Nat.divisors_mul, Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne] at h
  exact_mod_cast h

theorem restCount_le_aQ (x : ℝ) (jstar : ℕ) (s₀ : D.Slot x) (p₀ : ℕ)
    (hp₀ : p₀ ∈ D.slotValues x jstar s₀) (hp₀pos : 0 < p₀) (m : ℕ) :
    restCount D x jstar s₀ m ≤ D.aQ x jstar (p₀ * m) := by
  rw [aQ_eq_sum_slotValues D x jstar (p₀ * m) s₀]
  have hterm : restCount D x jstar s₀ m = normQ D x * (Fintype.card
      {z : RestLists D x jstar s₀ // p₀ * restProduct D x jstar s₀ z = p₀ * m} : ℝ) := by
    unfold restCount
    congr 2
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight
      (fun z => ⟨fun h => by rw [h], fun h => Nat.eq_of_mul_eq_mul_left hp₀pos h⟩)
  rw [hterm]
  exact Finset.single_le_sum (f := fun p => normQ D x * (Fintype.card
      {z : RestLists D x jstar s₀ // p * restProduct D x jstar s₀ z = p₀ * m} : ℝ))
    (fun p _ => mul_nonneg (normQ_nonneg D x) (Nat.cast_nonneg _)) hp₀

theorem beta_divisor_bound (hD : D.Valid) :
    ∃ E : ℝ, 0 < E ∧ ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop, ∀ s₀ : D.Slot x,
      ∀ p₀ ∈ D.slotValues x jstar s₀, p₀.Prime → ∀ r : ℕ, 0 < r →
        beta D x jstar s₀ r ≤ 2 * L x ^ E * (r.divisors.card : ℝ) := by
  obtain ⟨E, hE, hmark⟩ := Erdos821.P6Sq.markWeight_log_bound D.geometry
  refine ⟨E, hE, ?_⟩
  intro jstar
  have hslot := Erdos821.P6Slot.slotMultiplicityTask_proof D hD jstar
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, _, _, hevent⟩ := hD
  filter_upwards [hslot, hmark, hevent,
    S56Core.tendsto_L.eventually (eventually_gt_atTop 0)] with x hx hm hvalid hL
  intro s₀ p₀ hp₀ hpp r hr
  have hmw := hm (D.groups x) hvalid.1 r
  have hmw0 := S56Core.markWeight_nonneg (D.groups x) D.geometry.q D.geometry.damping.1.le
    (fun _ => D.geometry.ell) r
  have hrc := restCount_le_aQ D x jstar s₀ p₀ hp₀ hpp.pos (groupFreePart (D.groups x) r)
  have haq := hx (p₀ * groupFreePart (D.groups x) r)
  have hdiv := card_divisors_prime_mul_le p₀ (groupFreePart (D.groups x) r) hpp
  have hgfp : ((groupFreePart (D.groups x) r).divisors.card : ℝ) ≤ r.divisors.card := by
    exact_mod_cast Finset.card_le_card
      (Nat.divisors_subset_of_dvd hr.ne' (S56Core.groupFreePart_dvd (D.groups x) r hr))
  have hrc' : restCount D x jstar s₀ (groupFreePart (D.groups x) r) ≤
      2 * (r.divisors.card : ℝ) := by linarith
  have hLE : 0 ≤ L x ^ E := Real.rpow_nonneg hL.le _
  calc beta D x jstar s₀ r
      = restCount D x jstar s₀ (groupFreePart (D.groups x) r) *
          markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) r := rfl
    _ ≤ (2 * (r.divisors.card : ℝ)) * L x ^ E :=
        mul_le_mul hrc' hmw hmw0 (by positivity)
    _ = 2 * L x ^ E * (r.divisors.card : ℝ) := by ring

/-! ### The first slot -/

theorem band_zero_prime_free (hD : D.Valid) :
    ∀ᶠ x : ℝ in atTop, ∀ p ∈ D.band x 0, p.Prime ∧ S56Core.GroupFree (D.groups x) p := by
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, _, _, hevent⟩ := hD
  filter_upwards [hevent] with x hx
  intro p hp
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2
  refine ⟨hpp, ?_⟩
  intro q hq hqp
  obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.1 hq
  have hqprime := (D.groups x).prime g q hqg
  have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hpp).1 hqp
  subst hqe
  exact Finset.disjoint_left.1 (hx.2.2.2.2 0 (Nat.zero_le _) g) hp hqg

theorem band_zero_bounds (x : ℝ) (p : ℕ) (hp : p ∈ D.band x 0) :
    Real.exp (D.c₁ * D.scale x 0) ≤ p ∧ (p : ℝ) ≤ Real.exp (D.c₂ * D.scale x 0) := by
  have hI := (Finset.mem_filter.1 hp).1
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (Real.exp_pos _).le).1 h2⟩

end Erdos821.P7Char

end
end

-- Source module Erdos821.P7Char.Orthogonality
section
/-! Character orthogonality for `d ∣ 2u+1` and reduction of nonprincipal characters
modulo `d` to primitive characters modulo conductors `f ∣ d`, `f > 1`. -/
noncomputable section
open scoped BigOperators
open Filter Erdos821.Blueprint.Analytic
open scoped Classical

namespace Erdos821.P7Char

open Erdos821.Blueprint

/-- The level of a character index. -/
def fC {Q : ℕ} (χ : CharacterIndex Q) : ℕ := χ.1.val + 1

/-- Odd squarefree moduli up to `X`. -/
def oddSqfreeModuli (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun d => Odd d ∧ Squarefree d)

/-- Twisted sum with coprimality to `h`. -/
def twisted (I : Finset ℕ) (w : ℕ → ℝ) (h : ℕ) {Q : ℕ} (χ : CharacterIndex Q) : ℂ :=
  ∑ u ∈ I.filter (fun u => Nat.Coprime u h), (w u : ℂ) * charValue χ u

theorem dvd_two_mul_add_one_iff (d m' : ℕ) (hd : Odd d) (hdm : d = 2 * m' + 1) (u : ℕ) :
    d ∣ 2 * u + 1 ↔ (u : ZMod d) = (m' : ZMod d) := by
  rw [ZMod.natCast_eq_natCast_iff]
  have hg : Nat.gcd d 2 = 1 := (Nat.coprime_two_left.2 hd).symm
  constructor
  · intro h
    have h1 : 2 * u + 1 ≡ 2 * m' + 1 [MOD d] := by
      rw [← hdm]
      exact (Nat.modEq_zero_iff_dvd.2 h).trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
    have h2 : 2 * u ≡ 2 * m' [MOD d] := Nat.ModEq.add_right_cancel' 1 h1
    exact Nat.ModEq.cancel_left_of_coprime hg h2
  · intro h
    have h1 : 2 * u + 1 ≡ 2 * m' + 1 [MOD d] := (h.mul_left 2).add_right 1
    rw [← hdm] at h1
    exact Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))

theorem progression_orthogonality (d : ℕ) [NeZero d] (hd : Odd d) (I : Finset ℕ) (w : ℕ → ℝ) :
    |(∑ u ∈ I.filter (fun u => d ∣ 2 * u + 1), w u) -
        (∑ u ∈ I.filter (fun u => Nat.Coprime u d), w u) / (d.totient : ℝ)| ≤
      (d.totient : ℝ)⁻¹ *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          ‖∑ u ∈ I, (w u : ℂ) * ψ (u : ZMod d)‖ := by
  have hd0 : d ≠ 0 := NeZero.ne d
  set m' := d / 2 with hm'def
  have hdm : d = 2 * m' + 1 := by
    obtain ⟨k, hk⟩ := hd
    omega
  have hm'cop : Nat.Coprime m' d :=
    Erdos821.P7B.coprime_of_dvd_two_mul_add_one (by rw [← hdm])
  have hm'unit : IsUnit (m' : ZMod d) := (ZMod.isUnit_iff_coprime m' d).2 hm'cop
  have hφpos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hd0)
  have hind : ∀ u : ℕ, (if d ∣ 2 * u + 1 then (1 : ℂ) else 0) =
      (d.totient : ℂ)⁻¹ *
        ∑ ψ : DirichletCharacter ℂ d, ψ (u : ZMod d) * star (ψ (m' : ZMod d)) := by
    intro u
    by_cases hu : IsUnit (u : ZMod d)
    · have hc := Erdos821.S56.character_congruence_proved d u m' hu hm'unit
      rw [inv_mul_eq_div, ← hc]
      exact if_congr (dvd_two_mul_add_one_iff d m' hd hdm u) rfl rfl
    · have h0 : ¬ d ∣ 2 * u + 1 := fun h =>
        hu ((ZMod.isUnit_iff_coprime u d).2 (Erdos821.P7B.coprime_of_dvd_two_mul_add_one h))
      simp [h0, MulChar.map_nonunit _ hu]
  have hprin : ∀ u : ℕ, (w u : ℂ) * (1 : DirichletCharacter ℂ d) (u : ZMod d) =
      if Nat.Coprime u d then (w u : ℂ) else 0 := by
    intro u
    by_cases hu : Nat.Coprime u d
    · rw [if_pos hu, MulChar.one_apply ((ZMod.isUnit_iff_coprime u d).2 hu), mul_one]
    · rw [if_neg hu, MulChar.map_nonunit _ (fun h => hu ((ZMod.isUnit_iff_coprime u d).1 h)),
        mul_zero]
  set S : DirichletCharacter ℂ d → ℂ := fun ψ => ∑ u ∈ I, (w u : ℂ) * ψ (u : ZMod d) with hS
  have hprog : ((∑ u ∈ I.filter (fun u => d ∣ 2 * u + 1), w u : ℝ) : ℂ) =
      (d.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ d, star (ψ (m' : ZMod d)) * S ψ := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    calc
      (∑ u ∈ I, if d ∣ 2 * u + 1 then ((w u : ℝ) : ℂ) else 0) =
          ∑ u ∈ I, (w u : ℂ) * (if d ∣ 2 * u + 1 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        split_ifs <;> simp
      _ = ∑ u ∈ I, (w u : ℂ) * ((d.totient : ℂ)⁻¹ *
            ∑ ψ : DirichletCharacter ℂ d, ψ (u : ZMod d) * star (ψ (m' : ZMod d))) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [hind u]
      _ = (d.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ d, star (ψ (m' : ZMod d)) * S ψ := by
        simp only [hS, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ψ _ => Finset.sum_congr rfl (fun u _ => ?_))
        ring
  have hcop : ((∑ u ∈ I.filter (fun u => Nat.Coprime u d), w u : ℝ) : ℂ) = S 1 := by
    rw [Complex.ofReal_sum, Finset.sum_filter, hS]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [hprin u]
  have hsplit : (∑ ψ : DirichletCharacter ℂ d, star (ψ (m' : ZMod d)) * S ψ) =
      S 1 + ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        star (ψ (m' : ZMod d)) * S ψ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d)),
      MulChar.one_apply hm'unit, star_one, one_mul]
  have hdiff : (((∑ u ∈ I.filter (fun u => d ∣ 2 * u + 1), w u) -
        (∑ u ∈ I.filter (fun u => Nat.Coprime u d), w u) / (d.totient : ℝ) : ℝ) : ℂ) =
      (d.totient : ℂ)⁻¹ * ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        star (ψ (m' : ZMod d)) * S ψ := by
    have hφc : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
    rw [Complex.ofReal_sub, Complex.ofReal_div, hprog, hcop, hsplit, Complex.ofReal_natCast]
    field_simp
    ring
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hdiff
  simp only [Complex.norm_real, Real.norm_eq_abs] at hnorm
  rw [hnorm, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hφpos.le)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => ?_))
  rw [norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one ψ _)

/-! ### Character indices -/

theorem cast_dirichlet_apply {m n : ℕ} (h : m = n) (χ : DirichletCharacter ℂ m) (k : ℕ) :
    (cast (congrArg (DirichletCharacter ℂ) h) χ) (k : ZMod n) = χ (k : ZMod m) := by
  subst h
  rfl

theorem cast_dirichlet_conductor {m n : ℕ} (h : m = n) (χ : DirichletCharacter ℂ m) :
    (cast (congrArg (DirichletCharacter ℂ) h) χ).conductor = χ.conductor := by
  subst h
  rfl

/-- Index of a character of level `m ≤ Q`. -/
def toIdx (Q m : ℕ) (hm1 : 1 ≤ m) (hmQ : m ≤ Q) (χ : DirichletCharacter ℂ m) :
    CharacterIndex Q :=
  ⟨⟨m - 1, by omega⟩, cast (congrArg (DirichletCharacter ℂ) (by omega : m = m - 1 + 1)) χ⟩

theorem toIdx_fC (Q m : ℕ) (hm1 : 1 ≤ m) (hmQ : m ≤ Q) (χ : DirichletCharacter ℂ m) :
    fC (toIdx Q m hm1 hmQ χ) = m := by
  simp only [fC, toIdx]
  omega

theorem toIdx_apply (Q m : ℕ) (hm1 : 1 ≤ m) (hmQ : m ≤ Q) (χ : DirichletCharacter ℂ m)
    (k : ℕ) : charValue (toIdx Q m hm1 hmQ χ) k = χ (k : ZMod m) := by
  simp only [charValue, toIdx]
  exact cast_dirichlet_apply (by omega : m = m - 1 + 1) χ k

theorem toIdx_mem (Q m : ℕ) (hm1 : 1 ≤ m) (hmQ : m ≤ Q) (χ : DirichletCharacter ℂ m)
    (hχ : χ.IsPrimitive) : toIdx Q m hm1 hmQ χ ∈ primitiveCharacters Q := by
  have h : m = m - 1 + 1 := by omega
  have hp : DirichletCharacter.IsPrimitive (cast (congrArg (DirichletCharacter ℂ) h) χ) := by
    unfold DirichletCharacter.IsPrimitive at hχ ⊢
    rw [cast_dirichlet_conductor h, hχ]
    omega
  simp only [primitiveCharacters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hp

/-- Primitive character inducing `ψ`, as an index. -/
def primIdx (Q d : ℕ) [NeZero d] (hdQ : d ≤ Q) (ψ : DirichletCharacter ℂ d) :
    CharacterIndex Q :=
  toIdx Q ψ.conductor (Nat.pos_of_ne_zero ψ.conductor_ne_zero)
    ((Nat.le_of_dvd (NeZero.pos d) ψ.conductor_dvd_level).trans hdQ) ψ.primitiveCharacter

theorem primIdx_fC (Q d : ℕ) [NeZero d] (hdQ : d ≤ Q) (ψ : DirichletCharacter ℂ d) :
    fC (primIdx Q d hdQ ψ) = ψ.conductor := toIdx_fC _ _ _ _ _

theorem primIdx_apply_coprime (Q d : ℕ) [NeZero d] (hdQ : d ≤ Q) (ψ : DirichletCharacter ℂ d)
    (n : ℕ) (hn : Nat.Coprime n d) : charValue (primIdx Q d hdQ ψ) n = ψ (n : ZMod d) := by
  rw [primIdx, toIdx_apply]
  have hInt : ψ.primitiveCharacter (((n : ℤ)) : ZMod ψ.conductor) =
      ψ ((((n : ℤ))) : ZMod d) :=
    ψ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.2 hn)
  simpa only [Int.cast_natCast] using hInt

theorem primIdx_apply_not_coprime (Q d : ℕ) [NeZero d] (hdQ : d ≤ Q)
    (ψ : DirichletCharacter ℂ d) (n : ℕ) (hn : ¬ Nat.Coprime n ψ.conductor) :
    charValue (primIdx Q d hdQ ψ) n = 0 := by
  rw [primIdx, toIdx_apply]
  exact MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime n _).1 h))

theorem primIdx_injective (Q d : ℕ) [NeZero d] (hdQ : d ≤ Q) :
    Function.Injective (primIdx Q d hdQ) := by
  intro ψ₁ ψ₂ h
  apply MulChar.ext
  intro a
  have hcop : Nat.Coprime (a : ZMod d).val d := ZMod.val_coe_unit_coprime a
  have h1 := primIdx_apply_coprime Q d hdQ ψ₁ _ hcop
  have h2 := primIdx_apply_coprime Q d hdQ ψ₂ _ hcop
  rw [ZMod.natCast_zmod_val] at h1 h2
  rw [← h1, ← h2, h]

theorem character_sum_eq_twisted (I : Finset ℕ) (w : ℕ → ℝ) (Q d : ℕ) [NeZero d]
    (hdQ : d ≤ Q) (ψ : DirichletCharacter ℂ d) :
    (∑ u ∈ I, (w u : ℂ) * ψ (u : ZMod d)) =
      twisted I w (d / fC (primIdx Q d hdQ ψ)) (primIdx Q d hdQ ψ) := by
  unfold twisted
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hfd : fC (primIdx Q d hdQ ψ) ∣ d := by
    rw [primIdx_fC]; exact ψ.conductor_dvd_level
  have hdeq : d = fC (primIdx Q d hdQ ψ) * (d / fC (primIdx Q d hdQ ψ)) :=
    (Nat.mul_div_cancel' hfd).symm
  by_cases hu : Nat.Coprime u d
  · have huh : Nat.Coprime u (d / fC (primIdx Q d hdQ ψ)) :=
      Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hfd) hu
    rw [if_pos huh, primIdx_apply_coprime Q d hdQ ψ u hu]
  · rw [MulChar.map_nonunit _ (fun h => hu ((ZMod.isUnit_iff_coprime u d).1 h)), mul_zero]
    split_ifs with huh
    · have hnf : ¬ Nat.Coprime u ψ.conductor := by
        intro hf
        apply hu
        rw [hdeq]
        exact Nat.Coprime.mul_right (by rwa [primIdx_fC]) huh
      rw [primIdx_apply_not_coprime Q d hdQ ψ u hnf, mul_zero]
    · rfl

theorem nonprincipal_le_primitive (I : Finset ℕ) (w : ℕ → ℝ) (Q d : ℕ) [NeZero d]
    (hdQ : d ≤ Q) :
    (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        ‖∑ u ∈ I, (w u : ℂ) * ψ (u : ZMod d)‖) ≤
      ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => 1 < fC χ ∧ fC χ ∣ d),
        ‖twisted I w (d / fC χ) χ‖ := by
  calc
    _ = ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          ‖twisted I w (d / fC (primIdx Q d hdQ ψ)) (primIdx Q d hdQ ψ)‖ := by
        refine Finset.sum_congr rfl (fun ψ _ => ?_)
        rw [character_sum_eq_twisted I w Q d hdQ ψ]
    _ = ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).image
          (primIdx Q d hdQ), ‖twisted I w (d / fC χ) χ‖ := by
        rw [Finset.sum_image (fun a _ b _ hab => primIdx_injective Q d hdQ hab)]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro χ hχ
          obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hχ
          have hψ1 : ψ ≠ 1 := (Finset.mem_erase.1 hψ).1
          have hcond1 : ψ.conductor ≠ 1 := fun h =>
            hψ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h)
          have hcond0 : ψ.conductor ≠ 0 := ψ.conductor_ne_zero
          refine Finset.mem_filter.2 ⟨?_, ?_, ?_⟩
          · exact toIdx_mem _ _ _ _ _ ψ.primitiveCharacter_isPrimitive
          · rw [primIdx_fC]; omega
          · rw [primIdx_fC]; exact ψ.conductor_dvd_level
        · intro _ _ _
          exact norm_nonneg _

/-- Reindexing `d = f h` over moduli divisible by a fixed `f`. -/
theorem multiples_reindex (X : ℝ) (f : ℕ) (hf : 0 < f) (G : ℕ → ℝ) (hG : ∀ h, 0 ≤ G h) :
    (∑ d ∈ (oddSqfreeModuli X).filter (fun d => f ∣ d),
        (d.totient : ℝ)⁻¹ * G (d / f)) ≤
      ∑ h ∈ Erdos821.P7B.squarefreeModuli X,
        ((f.totient : ℝ)⁻¹ * (h.totient : ℝ)⁻¹) * G h := by
  calc
    _ ≤ ∑ d ∈ (oddSqfreeModuli X).filter (fun d => f ∣ d),
          ((f.totient : ℝ)⁻¹ * ((d / f).totient : ℝ)⁻¹) * G (d / f) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hdmem, hfd⟩ := Finset.mem_filter.1 hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.1 (Finset.mem_filter.1 hdmem).1).1
        have hq0 : 0 < d / f := Nat.div_pos (Nat.le_of_dvd hd1 hfd) hf
        have hφf : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.2 hf
        have hφq : (0 : ℝ) < (d / f).totient := by exact_mod_cast Nat.totient_pos.2 hq0
        have hsup : ((f.totient * (d / f).totient : ℕ) : ℝ) ≤ (d.totient : ℝ) := by
          have := Nat.totient_super_multiplicative f (d / f)
          rw [Nat.mul_div_cancel' hfd] at this
          exact_mod_cast this
        apply mul_le_mul_of_nonneg_right _ (hG _)
        rw [← mul_inv]
        apply inv_anti₀ (by positivity)
        simpa using hsup
    _ = ∑ h ∈ ((oddSqfreeModuli X).filter (fun d => f ∣ d)).image (fun d => d / f),
          ((f.totient : ℝ)⁻¹ * (h.totient : ℝ)⁻¹) * G h := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        simp only at hab
        rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', hab]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro h hh
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hh
          obtain ⟨hdmem, hfd⟩ := Finset.mem_filter.1 hd
          obtain ⟨hdIcc, _, hsq⟩ := Finset.mem_filter.1 hdmem
          obtain ⟨hd1, hdX⟩ := Finset.mem_Icc.1 hdIcc
          simp only [Erdos821.P7B.squarefreeModuli, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hd1 hfd) hf, (Nat.div_le_self d f).trans hdX⟩, ?_⟩
          exact hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hfd)
        · intro h _ _
          have : 0 ≤ (f.totient : ℝ)⁻¹ * (h.totient : ℝ)⁻¹ := by positivity
          exact mul_nonneg this (hG h)

/-- Character reduction of the summed nonprincipal Type I differences. -/
theorem typeI_character_reduction (X : ℝ) (I : Finset ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ oddSqfreeModuli X,
        |(∑ u ∈ I.filter (fun u => d ∣ 2 * u + 1), w u) -
          (∑ u ∈ I.filter (fun u => Nat.Coprime u d), w u) / (d.totient : ℝ)|) ≤
      ∑ h ∈ Erdos821.P7B.squarefreeModuli X, (h.totient : ℝ)⁻¹ *
        ∑ χ ∈ (primitiveCharacters ⌊X⌋₊).filter (fun χ => 1 < fC χ),
          (((fC χ).totient : ℝ)⁻¹ * ‖twisted I w h χ‖) := by
  set Q := ⌊X⌋₊
  set P := (primitiveCharacters Q).filter (fun χ => 1 < fC χ)
  have step1 : ∀ d ∈ oddSqfreeModuli X,
      |(∑ u ∈ I.filter (fun u => d ∣ 2 * u + 1), w u) -
          (∑ u ∈ I.filter (fun u => Nat.Coprime u d), w u) / (d.totient : ℝ)| ≤
        ∑ χ ∈ P, if fC χ ∣ d then (d.totient : ℝ)⁻¹ * ‖twisted I w (d / fC χ) χ‖ else 0 := by
    intro d hd
    obtain ⟨hdIcc, hodd, _⟩ := Finset.mem_filter.1 hd
    obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.1 hdIcc
    have : NeZero d := ⟨by omega⟩
    refine (progression_orthogonality d hodd I w).trans ?_
    refine (mul_le_mul_of_nonneg_left (nonprincipal_le_primitive I w Q d hdQ)
      (inv_nonneg.2 (Nat.cast_nonneg _))).trans (le_of_eq ?_)
    rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  calc
    _ ≤ ∑ d ∈ oddSqfreeModuli X, ∑ χ ∈ P,
          if fC χ ∣ d then (d.totient : ℝ)⁻¹ * ‖twisted I w (d / fC χ) χ‖ else 0 :=
        Finset.sum_le_sum step1
    _ = ∑ χ ∈ P, ∑ d ∈ (oddSqfreeModuli X).filter (fun d => fC χ ∣ d),
          (d.totient : ℝ)⁻¹ * ‖twisted I w (d / fC χ) χ‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [Finset.sum_filter]
    _ ≤ ∑ χ ∈ P, ∑ h ∈ Erdos821.P7B.squarefreeModuli X,
          (((fC χ).totient : ℝ)⁻¹ * (h.totient : ℝ)⁻¹) * ‖twisted I w h χ‖ := by
        apply Finset.sum_le_sum
        intro χ _
        exact multiples_reindex X (fC χ) (Nat.succ_pos _) (fun h => ‖twisted I w h χ‖)
          (fun h => norm_nonneg _)
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        ring

end Erdos821.P7Char

end
end

-- Source module Erdos821.P7Char.Bilinear
section
/-! The multiplicative large sieve in the character-index form, the Cauchy–Schwarz
dyadic block estimate, and an integral exchange lemma. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory Erdos821.Blueprint.Analytic
open scoped Classical

namespace Erdos821.P7Char

open Erdos821.Blueprint

/-- Character polynomial `∑_{n ≤ N} a n χ(n)`. -/
def charPoly {Q : ℕ} (N : ℕ) (a : ℕ → ℂ) (χ : CharacterIndex Q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * charValue χ n

/-- The large sieve inequality over primitive character indices of level at most `R`. -/
def LSBound (K : ℝ) : Prop :=
  ∀ (Q R N : ℕ) (a : ℕ → ℂ),
    ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => fC χ ≤ R),
      ((fC χ : ℝ) / (fC χ).totient) * ‖charPoly N a χ‖ ^ 2 ≤
    K * (N + 1 + (R : ℝ) ^ 2 * Real.log (2 * R)) * sqNorm (Finset.Icc 1 N) a

theorem largeSieve_prim (hLS : MultiplicativeLargeSieve) :
    ∃ K : ℝ, 0 < K ∧ LSBound K := by
  obtain ⟨K, hK, hLS⟩ := hLS
  refine ⟨K, hK, ?_⟩
  intro Q R N a
  set g : ℕ → ℝ := fun m => ((m + 1 : ℕ) : ℝ) / Nat.totient (m + 1) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (m + 1))).filter
        DirichletCharacter.IsPrimitive,
      ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod (m + 1))‖ ^ 2 with hg
  have hLHS : (∑ χ ∈ (primitiveCharacters Q).filter (fun χ => fC χ ≤ R),
        ((fC χ : ℝ) / (fC χ).totient) * ‖charPoly N a χ‖ ^ 2) =
      ∑ m ∈ Finset.range (min Q R), g m := by
    rw [primitiveCharacters, Finset.filter_filter, Finset.sum_filter, Fintype.sum_sigma]
    rw [show (∑ m ∈ Finset.range (min Q R), g m) =
        ∑ r : Fin Q, if r.val + 1 ≤ R then g r.val else 0 from ?_]
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr : r.val + 1 ≤ R
      · rw [if_pos hr, hg]
        simp only
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        by_cases hc : c.IsPrimitive
        · simp [hc, hr, fC, charPoly, charValue]
        · simp [hc]
      · rw [if_neg hr]
        refine Finset.sum_eq_zero (fun c _ => ?_)
        simp [fC, hr]
    · rw [Fin.sum_univ_eq_sum_range (fun m => if m + 1 ≤ R then g m else 0) Q,
        ← Finset.sum_filter]
      congr 1
      ext m
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
  rw [hLHS, ← Fin.sum_univ_eq_sum_range g (min Q R)]
  refine le_trans (le_of_eq rfl) ((hLS N (min Q R) a).trans ?_)
  have hsq : 0 ≤ sqNorm (Finset.Icc 1 N) a := Finset.sum_nonneg (fun _ _ => by positivity)
  apply mul_le_mul_of_nonneg_right _ hsq
  apply mul_le_mul_of_nonneg_left _ hK.le
  have hRlog : 0 ≤ (R : ℝ) ^ 2 * Real.log (2 * R) := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · simp [hR]
    · have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hmono : (((min Q R : ℕ) : ℝ)) ^ 2 * Real.log (2 * ((min Q R : ℕ) : ℝ)) ≤
      (R : ℝ) ^ 2 * Real.log (2 * R) := by
    rcases Nat.eq_zero_or_pos (min Q R) with h0 | hpos
    · rw [h0]; simpa using hRlog
    · have hmR : ((min Q R : ℕ) : ℝ) ≤ R := by exact_mod_cast min_le_right Q R
      have h1' : (1 : ℝ) ≤ ((min Q R : ℕ) : ℝ) := by exact_mod_cast hpos
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hmR 2)
        (Real.log_le_log (by positivity) (by linarith)) (Real.log_nonneg (by linarith))
        (by positivity)
  linarith

theorem block_cauchy (K : ℝ) (hLSK : LSBound K) (Q j NA NB : ℕ) (a b : ℕ → ℂ) :
    ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => 2 ^ j ≤ fC χ ∧ fC χ ≤ 2 ^ (j + 1)),
        ((fC χ).totient : ℝ)⁻¹ * (‖charPoly NA a χ‖ * ‖charPoly NB b χ‖) ≤
      (2 / ((2 ^ (j + 1) : ℕ) : ℝ)) *
        (Real.sqrt (K * (NA + 1 + ((2 ^ (j + 1) : ℕ) : ℝ) ^ 2 *
            Real.log (2 * ((2 ^ (j + 1) : ℕ) : ℝ))) * sqNorm (Finset.Icc 1 NA) a) *
          Real.sqrt (K * (NB + 1 + ((2 ^ (j + 1) : ℕ) : ℝ) ^ 2 *
            Real.log (2 * ((2 ^ (j + 1) : ℕ) : ℝ))) * sqNorm (Finset.Icc 1 NB) b)) := by
  set R : ℕ := 2 ^ (j + 1) with hRdef
  have hR : (0 : ℝ) < R := by positivity
  set S := (primitiveCharacters Q).filter (fun χ => 2 ^ j ≤ fC χ ∧ fC χ ≤ 2 ^ (j + 1))
  set T := (primitiveCharacters Q).filter (fun χ => fC χ ≤ R)
  set w : CharacterIndex Q → ℝ := fun χ => (fC χ : ℝ) / (fC χ).totient with hw
  have hw0 : ∀ χ, 0 ≤ w χ := fun χ => by positivity
  have hST : S ⊆ T := by
    intro χ hχ
    obtain ⟨hp, _, h2⟩ := Finset.mem_filter.1 hχ
    exact Finset.mem_filter.2 ⟨hp, h2⟩
  calc
    _ ≤ ∑ χ ∈ S, (2 / (R : ℝ)) * (w χ * (‖charPoly NA a χ‖ * ‖charPoly NB b χ‖)) := by
        apply Finset.sum_le_sum
        intro χ hχ
        obtain ⟨_, h1, _⟩ := Finset.mem_filter.1 hχ
        have hX : 0 ≤ ‖charPoly NA a χ‖ * ‖charPoly NB b χ‖ := by positivity
        have hφ : (0 : ℝ) < (fC χ).totient := by
          exact_mod_cast Nat.totient_pos.2 (Nat.succ_pos _)
        have hf2 : (R : ℝ) ≤ 2 * (fC χ : ℝ) := by
          have : R ≤ 2 * fC χ := by rw [hRdef, pow_succ]; omega
          exact_mod_cast this
        have hle : ((fC χ).totient : ℝ)⁻¹ ≤ (2 / (R : ℝ)) * w χ := by
          rw [hw, show (2 / (R : ℝ)) * ((fC χ : ℝ) / (fC χ).totient) =
            (2 * (fC χ : ℝ) / R) * ((fC χ).totient : ℝ)⁻¹ by ring]
          exact le_mul_of_one_le_left (inv_nonneg.2 hφ.le) (by rw [le_div_iff₀ hR]; linarith)
        calc ((fC χ).totient : ℝ)⁻¹ * (‖charPoly NA a χ‖ * ‖charPoly NB b χ‖)
            ≤ ((2 / (R : ℝ)) * w χ) * (‖charPoly NA a χ‖ * ‖charPoly NB b χ‖) :=
              mul_le_mul_of_nonneg_right hle hX
          _ = _ := by ring
    _ ≤ ∑ χ ∈ T, (2 / (R : ℝ)) * (w χ * (‖charPoly NA a χ‖ * ‖charPoly NB b χ‖)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hST
        intro χ _ _
        have := hw0 χ
        positivity
    _ = (2 / (R : ℝ)) * ∑ χ ∈ T, (Real.sqrt (w χ) * ‖charPoly NA a χ‖) *
          (Real.sqrt (w χ) * ‖charPoly NB b χ‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw0 χ)]
    _ ≤ (2 / (R : ℝ)) * (Real.sqrt (∑ χ ∈ T, (Real.sqrt (w χ) * ‖charPoly NA a χ‖) ^ 2) *
          Real.sqrt (∑ χ ∈ T, (Real.sqrt (w χ) * ‖charPoly NB b χ‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
    _ = (2 / (R : ℝ)) * (Real.sqrt (∑ χ ∈ T, w χ * ‖charPoly NA a χ‖ ^ 2) *
          Real.sqrt (∑ χ ∈ T, w χ * ‖charPoly NB b χ‖ ^ 2)) := by
        simp_rw [mul_pow, Real.sq_sqrt (hw0 _)]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (Real.sqrt_le_sqrt (hLSK Q R NA a)) (Real.sqrt_le_sqrt (hLSK Q R NB b))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem sqrt_ls_product (K α β A B R Λ : ℝ) (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R) (hΛ : 0 ≤ Λ) :
    (2 / R) * (Real.sqrt (K * (A + R ^ 2 * Λ) * α) * Real.sqrt (K * (B + R ^ 2 * Λ) * β)) ≤
      2 * K * Real.sqrt (α * β) *
        (Real.sqrt (A * B) / R + Real.sqrt Λ * (Real.sqrt A + Real.sqrt B) + R * Λ) := by
  have hs := Real.sqrt_nonneg A
  have ht := Real.sqrt_nonneg B
  have hl := Real.sqrt_nonneg Λ
  have hA2 := Real.sq_sqrt hA
  have hB2 := Real.sq_sqrt hB
  have hl2 := Real.sq_sqrt hΛ
  set s := Real.sqrt A
  set t := Real.sqrt B
  set l := Real.sqrt Λ
  have key : (A + R ^ 2 * Λ) * (B + R ^ 2 * Λ) ≤ (s * t + R * l * (s + t) + R ^ 2 * Λ) ^ 2 := by
    rw [← hA2, ← hB2, ← hl2]
    have hR0 := hR.le
    have e : (s * t + R * l * (s + t) + R ^ 2 * l ^ 2) ^ 2 -
        (s ^ 2 + R ^ 2 * l ^ 2) * (t ^ 2 + R ^ 2 * l ^ 2) =
        4 * R ^ 2 * l ^ 2 * s * t + 2 * s * t * R * l * (s + t) + 2 * R ^ 3 * l ^ 3 * (s + t) := by
      ring
    have : 0 ≤ 4 * R ^ 2 * l ^ 2 * s * t + 2 * s * t * R * l * (s + t) +
        2 * R ^ 3 * l ^ 3 * (s + t) := by positivity
    linarith
  have hsq : Real.sqrt ((A + R ^ 2 * Λ) * (B + R ^ 2 * Λ)) ≤
      s * t + R * l * (s + t) + R ^ 2 * Λ := by
    calc _ ≤ Real.sqrt ((s * t + R * l * (s + t) + R ^ 2 * Λ) ^ 2) := Real.sqrt_le_sqrt key
      _ = _ := Real.sqrt_sq (by positivity)
  have hprod : Real.sqrt (K * (A + R ^ 2 * Λ) * α) * Real.sqrt (K * (B + R ^ 2 * Λ) * β) =
      K * Real.sqrt (α * β) * Real.sqrt ((A + R ^ 2 * Λ) * (B + R ^ 2 * Λ)) := by
    rw [← Real.sqrt_mul (by positivity),
      show K * (A + R ^ 2 * Λ) * α * (K * (B + R ^ 2 * Λ) * β) =
        K ^ 2 * (α * β) * ((A + R ^ 2 * Λ) * (B + R ^ 2 * Λ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hK]
  have hst : Real.sqrt (A * B) = s * t := Real.sqrt_mul hA B
  rw [hprod, hst]
  have hKab : 0 ≤ K * Real.sqrt (α * β) := by positivity
  calc 2 / R * (K * Real.sqrt (α * β) * Real.sqrt ((A + R ^ 2 * Λ) * (B + R ^ 2 * Λ)))
      ≤ 2 / R * (K * Real.sqrt (α * β) * (s * t + R * l * (s + t) + R ^ 2 * Λ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hsq hKab
    _ = _ := by
        field_simp

/-! ### Integral exchange -/

theorem sum_norm_integral_le {ι : Type*} (s : Finset ι) (a : ℝ → ℂ) (ha : Integrable a)
    (wt : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ wt i) (g : ι → ℝ → ℂ) (hgc : ∀ i ∈ s, Continuous (g i))
    (M : ℝ) (hgM : ∀ i ∈ s, ∀ t, ‖g i t‖ ≤ M) (B : ℝ)
    (hB : ∀ t, ∑ i ∈ s, wt i * ‖g i t‖ ≤ B) :
    ∑ i ∈ s, wt i * ‖∫ t, a t * g i t‖ ≤ (∫ t, ‖a t‖) * B := by
  have hint : ∀ i ∈ s, Integrable (fun t => ‖a t‖ * ‖g i t‖) := by
    intro i hi
    refine ha.norm.mul_bdd (c := M) (hgc i hi).norm.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_norm]
    exact hgM i hi t
  calc ∑ i ∈ s, wt i * ‖∫ t, a t * g i t‖
      ≤ ∑ i ∈ s, wt i * ∫ t, ‖a t‖ * ‖g i t‖ := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw i hi)
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1
        ext t
        rw [norm_mul]
    _ = ∫ t, ∑ i ∈ s, wt i * (‖a t‖ * ‖g i t‖) := by
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [integral_const_mul]
        · intro i hi
          exact (hint i hi).const_mul _
    _ ≤ ∫ t, ‖a t‖ * B := by
        apply integral_mono
        · exact integrable_finset_sum _ (fun i hi => (hint i hi).const_mul _)
        · exact ha.norm.mul_const B
        · intro t
          simp only
          calc ∑ i ∈ s, wt i * (‖a t‖ * ‖g i t‖) = ‖a t‖ * ∑ i ∈ s, wt i * ‖g i t‖ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                ring
            _ ≤ ‖a t‖ * B := mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
    _ = (∫ t, ‖a t‖) * B := integral_mul_const B _

end Erdos821.P7Char

end
end

-- Source module Erdos821.S56.SlotFrequencies
section
namespace Erdos821.S56
open scoped BigOperators

/-- The triangular dependency of transition phases produces precisely the slot
frequencies in §5; the target contributes only a common scalar phase. -/
theorem slot_frequency_sum (n : ℕ) (target : ℝ) (v s ξ : Fin n → ℝ) (δ : Fin n → Bool) :
    (∑ i, ξ i * (residual target v δ i.val - v i) / s i) =
      target * (∑ i, ξ i / s i) + ∑ t, slotFrequency s ξ δ t * v t := by
  classical
  have hswap :
      (∑ i, (ξ i / s i) * ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i.val),
        if δ t then v t else 0) =
      ∑ t, (if δ t then (1 : ℝ) else 0) * v t *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => t.val < i.val), ξ i / s i := by
    simp only [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : t.val < i.val <;> by_cases hd : δ t = true <;> simp [hi, hd, mul_comm]
  have hfactor : (∑ i, ξ i * (residual target v δ i.val - v i) / s i) =
      ∑ i, (ξ i / s i) * (residual target v δ i.val - v i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfactor]
  simp only [residual, mul_sub, Finset.sum_sub_distrib]
  rw [hswap]
  simp only [slotFrequency, sub_mul, neg_div, neg_mul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp only [mul_assoc, mul_comm, mul_left_comm]
  ring

theorem slot_phase_product (n : ℕ) (target : ℝ) (v s ξ : Fin n → ℝ) (δ : Fin n → Bool) :
    (∏ i, Complex.exp (Complex.I * ((ξ i * (residual target v δ i.val - v i) / s i : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((target * ∑ i, ξ i / s i : ℝ) : ℂ)) *
        ∏ t, Complex.exp (Complex.I * ((slotFrequency s ξ δ t * v t : ℝ) : ℂ)) := by
  have hprod (f : Fin n → ℝ) : (∏ i, Complex.exp (Complex.I * (f i : ℂ))) =
      Complex.exp (Complex.I * ((∑ i, f i : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    simp [Complex.ofReal_sum, Finset.mul_sum]
  rw [hprod, hprod, ← Complex.exp_add, slot_frequency_sum]
  simp only [Complex.ofReal_add, mul_add]


end Erdos821.S56

end

-- Source module Erdos821.S56.BranchFourier
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators ContDiff
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint.Analytic

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  unfold e
  rw [← Complex.exp_sum]
  congr 1
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp]

theorem slot_phase_separation (n : ℕ) (target : ℝ) (v s xi : Fin n → ℝ)
    (delta : Fin n → Bool) :
    (∏ i, e (xi i * (Erdos821.S56.residual target v delta i.val - v i) / s i)) =
      e (target * ∑ i, xi i / s i) *
        ∏ t, e (Erdos821.S56.slotFrequency s xi delta t * v t) := by
  rw [← e_sum, Erdos821.S56.slot_frequency_sum, e_add, e_sum]

def branchFourierCoefficient (n : ℕ) (a : Bool → ℝ → ℂ)
    (delta : Fin n → Bool) (xi : Fin n → ℝ) : ℂ := ∏ i, a (delta i) (xi i)

theorem branch_coefficient_integrable (n : ℕ) (a : Bool → ℝ → ℂ)
    (ha : ∀ b, Integrable (a b)) (delta : Fin n → Bool) :
    Integrable (branchFourierCoefficient n a delta) :=
  Integrable.fintype_prod (fun i => ha (delta i))

theorem branch_coefficient_mass (n : ℕ) (a : Bool → ℝ → ℂ)
    (delta : Fin n → Bool) :
    (∫ xi : Fin n → ℝ, ‖branchFourierCoefficient n a delta xi‖) =
      ∏ i, ∫ xi : ℝ, ‖a (delta i) xi‖ := by
  simp only [branchFourierCoefficient, norm_prod]
  exact integral_fintype_prod_volume_eq_prod (fun (i : Fin n) (xi : ℝ) => ‖a (delta i) xi‖)

/-- Fixed one-variable transition coefficients are tensored, so the number
of slots may grow with x without changing a Fourier-separation constant. -/
theorem branch_fourier_identity (n : ℕ) (R target : ℝ) (v s : Fin n → ℝ)
    (a : Bool → ℝ → ℂ)
    (ha : ∀ b t, (transition R b t : ℂ) = ∫ xi, a b xi * e (xi * t))
    (delta : Fin n → Bool) :
    (clippedBranchMass n target v s R delta : ℂ) =
      ∫ xi : Fin n → ℝ, branchFourierCoefficient n a delta xi *
        e (target * ∑ i, xi i / s i) *
          ∏ t, e (Erdos821.S56.slotFrequency s xi delta t * v t) := by
  simp only [clippedBranchMass, Complex.ofReal_prod]
  simp_rw [ha]
  rw [← integral_fintype_prod_volume_eq_prod]
  apply integral_congr_ae
  filter_upwards with xi
  simp only [Finset.prod_mul_distrib]
  have hsep := slot_phase_separation n target v s xi delta
  simp only [mul_div_assoc] at hsep
  rw [hsep]
  simp only [branchFourierCoefficient, mul_assoc]

theorem transition_fourier_coefficients (R : ℝ) :
    ∃ a : Bool → ℝ → ℂ,
      (∀ b, Integrable (a b)) ∧
      (∀ b n, Integrable (fun xi => ‖xi‖ ^ n * ‖a b xi‖)) ∧
      ∀ b t, (transition R b t : ℂ) = ∫ xi, a b xi * e (xi * t) := by
  have h (b : Bool) : ∃ a : ℝ → ℂ, MeasureTheory.Integrable a ∧
      (∀ n : ℕ, Integrable (fun xi => ‖xi‖ ^ n * ‖a xi‖)) ∧
      ∀ t, (transition R b t : ℂ) = ∫ xi, a xi * e (xi * t) := by
    have hd : ContDiff ℝ ∞ (fun t => (transition R b t : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (transition_smooth R b)
    have hc : HasCompactSupport (fun t => (transition R b t : ℂ)) :=
      (transition_compact R b).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    exact fixed_fourier _ hd hc
  choose a ha hm heq using h
  exact ⟨a, ha, hm, heq⟩

theorem branch_total_mass (n : ℕ) (a : Bool → ℝ → ℂ) :
    (∑ delta : Fin n → Bool, ∫ xi : Fin n → ℝ, ‖branchFourierCoefficient n a delta xi‖) =
      ((∫ xi : ℝ, ‖a false xi‖) + ∫ xi : ℝ, ‖a true xi‖) ^ n := by
  simp_rw [branch_coefficient_mass]
  simpa [add_comm] using
    (Fintype.sum_pow (fun b : Bool => ∫ xi : ℝ, ‖a b xi‖) n).symm


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.FourierCost
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem branch_mass_polylog (D : BandData) (hD : D.Valid) (a : Bool → ℝ → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ,
      (∑ delta : ProcessedIndex D x jstar → Bool,
        ∫ xi : ProcessedIndex D x jstar → ℝ,
          ‖branchFourierCoefficient (pureIndices D x jstar).card a delta xi‖) ≤ L x ^ C := by
  let M : ℝ := max 1 ((∫ xi : ℝ, ‖a false xi‖) + ∫ xi : ℝ, ‖a true xi‖)
  have hM : 1 ≤ M := le_max_left _ _
  have hmass : (∫ xi : ℝ, ‖a false xi‖) + (∫ xi : ℝ, ‖a true xi‖) ≤ M := le_max_right _ _
  have hmass0 : 0 ≤ (∫ xi : ℝ, ‖a false xi‖) + ∫ xi : ℝ, ‖a true xi‖ :=
    add_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (integral_nonneg (fun _ => norm_nonneg _))
  obtain ⟨C, hC, hc⟩ := processed_card_bound D hD
  refine ⟨C * Real.log M + 1, ?_, ?_⟩
  · have hlogM := Real.log_nonneg hM
    positivity
  · filter_upwards [hc, tendsto_L.eventually (eventually_ge_atTop 1)] with x hx hL
    intro jstar
    rw [branch_total_mass]
    calc
      _ ≤ M ^ (pureIndices D x jstar).card := pow_le_pow_left₀ hmass0 hmass _
      _ ≤ L x ^ (C * Real.log M) := polylog_of_loglog_count x C M _
        (zero_lt_one.trans_le hL) hM (hx jstar)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)

/-- A fixed coefficient's moments control the truncation error uniformly
in the argument where the transition is evaluated. -/
theorem fixed_fourier_truncation (f : ℝ → ℂ) (a : ℝ → ℂ) (ha : Integrable a)
    (hrep : ∀ t, f t = ∫ xi, a xi * e (xi * t))
    (n : ℕ) (hm : Integrable (fun xi => ‖xi‖ ^ n * ‖a xi‖))
    (R : ℝ) (hR : 0 < R) (t : ℝ) :
    ‖f t - ∫ xi in {xi : ℝ | ‖xi‖ ≤ R}, a xi * e (xi * t)‖ ≤
      (R ^ n)⁻¹ * ∫ xi, ‖xi‖ ^ n * ‖a xi‖ := by
  have hecont : Continuous (fun xi : ℝ => e (xi * t)) := by unfold e; fun_prop
  have hint : Integrable (fun xi : ℝ => a xi * e (xi * t)) :=
    ha.mono (ha.aestronglyMeasurable.mul hecont.aestronglyMeasurable)
      (Eventually.of_forall (fun xi => by simp only [norm_mul, norm_e, mul_one]; exact le_rfl))
  have hs : MeasurableSet {xi : ℝ | ‖xi‖ ≤ R} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hc : ({xi : ℝ | ‖xi‖ ≤ R} : Set ℝ)ᶜ = {xi : ℝ | R < ‖xi‖} := by ext xi; simp
  rw [hrep t, ← integral_add_compl hs hint]
  simp only [add_sub_cancel_left]
  calc
    _ ≤ ∫ xi in {xi : ℝ | ‖xi‖ ≤ R}ᶜ, ‖a xi * e (xi * t)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ xi in {xi : ℝ | R < ‖xi‖}, ‖a xi‖ := by
      rw [hc]
      apply integral_congr_ae
      filter_upwards with xi
      simp only [norm_mul, norm_e, mul_one]
    _ ≤ _ := fourier_tail_le_moment a ha n hm R hR


theorem fourier_truncated_norm_le_mass (a : ℝ → ℂ) (ha : Integrable a)
    (R t : ℝ) :
    ‖∫ xi in {xi : ℝ | ‖xi‖ ≤ R}, a xi * e (xi * t)‖ ≤ ∫ xi, ‖a xi‖ := by
  calc
    _ ≤ ∫ xi in {xi : ℝ | ‖xi‖ ≤ R}, ‖a xi * e (xi * t)‖ := norm_integral_le_integral_norm _
    _ = ∫ xi in {xi : ℝ | ‖xi‖ ≤ R}, ‖a xi‖ := by
      apply integral_congr_ae
      filter_upwards with xi
      simp only [norm_mul, norm_e, mul_one]
    _ ≤ _ := setIntegral_le_integral ha.norm (Eventually.of_forall (fun _ => norm_nonneg _))

end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.CutoffFourier
section
noncomputable section
open Filter MeasureTheory
open scoped ContDiff

namespace Erdos821.S56Core
open Erdos821.Blueprint.Analytic

def logCutoff (psi : ℝ → ℝ) (t : ℝ) : ℂ := psi (Real.exp t)

theorem log_cutoff_smooth (psi : ℝ → ℝ) (hpsi : ContDiff ℝ ∞ psi) :
    ContDiff ℝ ∞ (logCutoff psi) :=
  Complex.ofRealCLM.contDiff.comp (hpsi.comp Real.contDiff_exp)

theorem log_cutoff_compact (psi : ℝ → ℝ)
    (hsupp : Function.support psi ⊆ Set.Icc 1 2) : HasCompactSupport (logCutoff psi) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro t ht
  have hne : psi (Real.exp t) ≠ 0 := by
    simpa only [Function.mem_support, logCutoff, ne_eq, Complex.ofReal_eq_zero] using ht
  have hb := hsupp hne
  constructor
  · simpa using Real.log_le_log (by norm_num : (0:ℝ) < 1) hb.1
  · simpa using Real.log_le_log (Real.exp_pos t) hb.2

/-- The fixed smooth cutoff contributes one Fourier coefficient, independent
of x, K0 and the growing number of prime slots. -/
theorem cutoff_fourier (psi : ℝ → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hsupp : Function.support psi ⊆ Set.Icc 1 2) :
    ∃ a : ℝ → ℂ, Integrable a ∧
      (∀ n : ℕ, Integrable (fun t => ‖t‖^n * ‖a t‖)) ∧
      ∀ u x : ℝ, 0 < u → 0 < x →
        (psi (u/x) : ℂ) = ∫ t, a t * e (-t*Real.log x) * mellin u (2*Real.pi*t) := by
  obtain ⟨a, ha, hm, hrep⟩ := fixed_fourier (logCutoff psi)
    (log_cutoff_smooth psi hpsi) (log_cutoff_compact psi hsupp)
  refine ⟨a, ha, hm, ?_⟩
  intro u x hu hx
  have hraw := hrep (Real.log (u/x))
  have hux : 0 < u/x := div_pos hu hx
  simp only [logCutoff, Real.exp_log hux] at hraw
  rw [hraw]
  apply integral_congr_ae
  filter_upwards with t
  rw [Real.log_div hu.ne' hx.ne']
  have heq : e (t*(Real.log u-Real.log x)) = e (-t*Real.log x)*mellin u (2*Real.pi*t) := by
    unfold e Erdos821.Blueprint.Analytic.mellin
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq]
  ring


end Erdos821.S56Core

end
end

-- Source module Erdos821.P7Char.FourierRep
section
/-! Fourier (Mellin) separation of the smooth cutoff `ψ(n r / x)`. -/
noncomputable section
open scoped BigOperators ContDiff
open Filter MeasureTheory Erdos821.Blueprint.Analytic
open scoped Classical

namespace Erdos821.P7Char

open Erdos821.Blueprint

/-- Unimodular twist `n^{2π i t}`. -/
def tw (n : ℕ) (t : ℝ) : ℂ := Analytic.mellin n (2 * Real.pi * t)

theorem tw_continuous (n : ℕ) : Continuous (tw n) := by
  unfold tw Analytic.mellin
  apply Complex.continuous_exp.comp
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id))).mul continuous_const

theorem tw_norm (n : ℕ) (t : ℝ) : ‖tw n t‖ = 1 := by
  unfold tw Analytic.mellin
  rw [show Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) * ((Real.log n : ℝ) : ℂ) =
      ((2 * Real.pi * t * Real.log n : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem tw_mul (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (t : ℝ) :
    tw (n * r) t = tw n t * tw r t := by
  unfold tw Analytic.mellin
  rw [← Complex.exp_add]
  congr 1
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

theorem e_continuous_lin (c : ℝ) : Continuous (fun t : ℝ => e (-t * c)) := by
  unfold e
  apply Complex.continuous_exp.comp
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_neg.comp continuous_id).mul continuous_const))).mul continuous_const)

theorem e_norm (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 : ℂ) * (Real.pi : ℂ) * (t : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem integrable_mul_bdd' (a : ℝ → ℂ) (ha : Integrable a) (g : ℝ → ℂ) (hg : Continuous g)
    (M : ℝ) (hM : ∀ t, ‖g t‖ ≤ M) : Integrable (fun t => a t * g t) :=
  ha.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hM)

/-- Fourier representation of the cutoff (as given by `S56Core.cutoff_fourier`). -/
def CutoffRep (φ : ℝ → ℝ) (a : ℝ → ℂ) : Prop :=
  Integrable a ∧ ∀ u x : ℝ, 0 < u → 0 < x →
    (φ (u / x) : ℂ) = ∫ t, a t * e (-t * Real.log x) * Analytic.mellin u (2 * Real.pi * t)

theorem cutoffRep_of (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : Function.support φ ⊆ Set.Icc 1 2) :
    ∃ a : ℝ → ℂ, CutoffRep φ a ∧ ∀ n : ℕ, Integrable (fun t => ‖t‖ ^ n * ‖a t‖) := by
  obtain ⟨a, ha, hm, hrep⟩ := S56Core.cutoff_fourier φ hφ hsupp
  exact ⟨a, ⟨ha, hrep⟩, hm⟩

/-- Bilinear separation: the cutoff on `n r` splits into a product of twisted sums. -/
theorem bilinear_fourier (φ : ℝ → ℝ) (a : ℝ → ℂ) (hrep : CutoffRep φ a) (x : ℝ) (hx : 0 < x)
    (S T : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (hT : ∀ r ∈ T, 0 < r) (α γ : ℕ → ℂ) :
    ∑ n ∈ S, ∑ r ∈ T, α n * γ r * (φ ((n : ℝ) * r / x) : ℂ) =
      ∫ t, a t * (e (-t * Real.log x) *
        ((∑ n ∈ S, α n * tw n t) * (∑ r ∈ T, γ r * tw r t))) := by
  obtain ⟨ha, hrep⟩ := hrep
  have hint : ∀ n r : ℕ, ∀ c : ℂ, Integrable (fun t => a t *
      (c * (e (-t * Real.log x) * (tw n t * tw r t)))) := by
    intro n r c
    refine integrable_mul_bdd' a ha _ ?_ ‖c‖ ?_
    · exact continuous_const.mul ((e_continuous_lin _).mul
        ((tw_continuous n).mul (tw_continuous r)))
    · intro t
      rw [norm_mul, norm_mul, norm_mul, e_norm, tw_norm, tw_norm]
      simp
  have hterm : ∀ n ∈ S, ∀ r ∈ T, α n * γ r * (φ ((n : ℝ) * r / x) : ℂ) =
      ∫ t, a t * ((α n * γ r) * (e (-t * Real.log x) * (tw n t * tw r t))) := by
    intro n hn r hr
    have hu : (0 : ℝ) < (n : ℝ) * r := by
      have := hS n hn; have := hT r hr; positivity
    rw [hrep _ x hu hx, ← integral_const_mul]
    congr 1
    ext t
    have hmul : Analytic.mellin ((n : ℝ) * r) (2 * Real.pi * t) = tw n t * tw r t := by
      rw [← tw_mul n r (hS n hn) (hT r hr) t]
      simp [tw]
    rw [hmul]
    ring
  calc
    _ = ∑ n ∈ S, ∑ r ∈ T,
          ∫ t, a t * ((α n * γ r) * (e (-t * Real.log x) * (tw n t * tw r t))) :=
        Finset.sum_congr rfl (fun n hn => Finset.sum_congr rfl (fun r hr => hterm n hn r hr))
    _ = ∫ t, ∑ n ∈ S, ∑ r ∈ T,
          a t * ((α n * γ r) * (e (-t * Real.log x) * (tw n t * tw r t))) := by
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [integral_finset_sum]
          intro r _
          exact hint n r _
        · intro n _
          exact integrable_finset_sum _ (fun r _ => hint n r _)
    _ = _ := by
        congr 1
        ext t
        rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        ring

/-- Harmonic separation for a fixed complementary variable `r`. -/
theorem harmonic_fourier (ψ : ℝ → ℝ) (a₂ : ℝ → ℂ)
    (hrep : CutoffRep (fun y => y * ψ y) a₂) (x : ℝ) (hx : 0 < x) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (r : ℕ) (hr : 0 < r) (α : ℕ → ℂ) :
    ∑ p ∈ S, α p * (ψ ((p : ℝ) * r / x) : ℂ) =
      ((x / r : ℝ) : ℂ) * ∫ t, a₂ t * ((e (-t * Real.log x) * tw r t) *
        ∑ p ∈ S, α p * tw p t / (p : ℂ)) := by
  obtain ⟨ha, hrep⟩ := hrep
  have hint : ∀ p : ℕ, ∀ c : ℂ, Integrable (fun t => a₂ t *
      (c * ((e (-t * Real.log x) * tw r t) * tw p t))) := by
    intro p c
    refine integrable_mul_bdd' a₂ ha _ ?_ ‖c‖ ?_
    · exact continuous_const.mul (((e_continuous_lin _).mul (tw_continuous r)).mul
        (tw_continuous p))
    · intro t
      rw [norm_mul, norm_mul, norm_mul, e_norm, tw_norm, tw_norm]
      simp
  have hterm : ∀ p ∈ S, α p * (ψ ((p : ℝ) * r / x) : ℂ) =
      ((x / r : ℝ) : ℂ) * ∫ t, a₂ t * ((α p / (p : ℂ)) *
        ((e (-t * Real.log x) * tw r t) * tw p t)) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hS p hp
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hu : (0 : ℝ) < (p : ℝ) * r := by positivity
    have hψ : (ψ ((p : ℝ) * r / x) : ℂ) =
        ((x / ((p : ℝ) * r) : ℝ) : ℂ) * (((p : ℝ) * r / x * ψ ((p : ℝ) * r / x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    rw [hψ, hrep _ x hu hx, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    ext t
    have hmul : Analytic.mellin ((p : ℝ) * r) (2 * Real.pi * t) = tw p t * tw r t := by
      rw [← tw_mul p r (hS p hp) hr t]
      simp [tw]
    rw [hmul]
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast (hS p hp).ne'
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp
    try ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← integral_finset_sum]
  · congr 1
    congr 1
    ext t
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  · intro p _
    exact hint p _

/-- An integral against a Fourier coefficient, with an integrand small on `|t| ≤ T0`. -/
theorem integral_split_bound (a : ℝ → ℂ) (ha : Integrable a) (g : ℝ → ℂ) (hg : Continuous g)
    (T0 ε M : ℝ) (hε : 0 ≤ ε) (hM : ∀ t, ‖g t‖ ≤ M) (hsmall : ∀ t, ‖t‖ ≤ T0 → ‖g t‖ ≤ ε) :
    ‖∫ t, a t * g t‖ ≤ ε * (∫ t, ‖a t‖) + M * ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a t‖ := by
  set Sset : Set ℝ := {t : ℝ | T0 < ‖t‖}
  have hSm : MeasurableSet Sset := measurableSet_lt measurable_const continuous_norm.measurable
  have hM0 : ∀ t, 0 ≤ M := fun t => (norm_nonneg _).trans (hM t)
  have hpt : ∀ t, ‖a t * g t‖ ≤ ε * ‖a t‖ + M * Sset.indicator (fun t => ‖a t‖) t := by
    intro t
    rw [norm_mul]
    by_cases ht : t ∈ Sset
    · rw [Set.indicator_of_mem ht]
      have := hM t
      have := norm_nonneg (a t)
      nlinarith
    · rw [Set.indicator_of_notMem ht]
      have ht' : ‖t‖ ≤ T0 := le_of_not_gt ht
      have := hsmall t ht'
      have := norm_nonneg (a t)
      nlinarith
  have hint1 : Integrable (fun t => ε * ‖a t‖) := ha.norm.const_mul ε
  have hint2 : Integrable (fun t => M * Sset.indicator (fun t => ‖a t‖) t) :=
    (ha.norm.indicator hSm).const_mul M
  calc ‖∫ t, a t * g t‖ ≤ ∫ t, ‖a t * g t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (ε * ‖a t‖ + M * Sset.indicator (fun t => ‖a t‖) t) := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun t => norm_nonneg _)
        · exact hint1.add hint2
        · exact ae_of_all _ hpt
    _ = ε * (∫ t, ‖a t‖) + M * ∫ t in Sset, ‖a t‖ := by
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
          integral_indicator hSm]

end Erdos821.P7Char

end
end
