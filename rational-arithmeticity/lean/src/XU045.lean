module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU044
public import XUCommon

@[expose] public section

-- Source module Erdos821.S10.Tasks
section
/-! Exact remaining contracts for the P10 extraction assembly. -/
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.P10
attribute [local instance] Classical.propDecidable

/-- Actual rough-cofactor mass, summed over the fixed exponent mesh. -/
def unbalancedMeshMass (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b κ : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N,
    ∑ z ∈ ((Finset.Icc 1 ⌊2 * x⌋₊ ×ˢ
        primeExponentBin (densityMeshPoint b κ N i)
          (densityMeshPoint b κ N (i + 1)) x).filter
            (fun z => z.2 ∣ 2 * z.1 + 1)),
      C.weighted x jstar z.1 *
        test (.rough (densityMeshPoint b κ N i)) x ((2 * z.1 + 1) / z.2)

/-- The composites whose least prime factor is above the unbalanced range. -/
def balancedCompositeMass (C : CandidateData) (x : ℝ) (jstar : ℕ) (κ : ℝ) : ℝ :=
  ∑ u ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter
    (fun u => ¬ Nat.Prime (2 * u + 1) ∧
      x ^ (1 / 2 - κ) < (Nat.minFac (2 * u + 1) : ℝ)),
    C.weighted x jstar u

/-- Choose the small presieve exponent before the exceptional slot. -/
def SharpPresieveTask : Prop :=
  ∀ (hc : ClassicalInputs) (hs : SieveInputs) (hp : ProxyInputs)
    (δ : ℝ) (C : CandidateData), C.Geometry δ → C.Bounds δ → C.TypeI →
    ∀ bmax ε : ℝ, 0 < bmax → 0 < ε →
      ∃ b : ℝ, 0 < b ∧ b < bmax ∧
        ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
          (singularSeries * roughDensity b 1 - ε) * C.mass x jstar / Analytic.L x ≤
            candidateSiftedMass C x jstar (x ^ b)

def UnbalancedMeshTask : Prop :=
  ∀ (hc : ClassicalInputs) (hs : SieveInputs) (hII : TypeIIEstimate)
    (hp : ProxyInputs) (δ : ℝ) (C : CandidateData),
    C.Geometry δ → C.Bounds δ → C.TypeI →
    ∀ b κ ε : ℝ, 0 < b → b < κ → 0 < κ → κ < 1 / 50 → 0 < ε →
      ∀ jstar : ℕ, C.j₀ ≤ jstar →
        C.bands.c₂ * C.bands.s' / C.bands.ratio ^ jstar < b / 12 →
        ∃ N : ℕ, 0 < N ∧ ∀ᶠ x : ℝ in atTop,
          unbalancedMeshMass C x jstar b κ N ≤
            singularSeries * (roughDensity b 1 - 1 + ε) *
              C.mass x jstar / Analytic.L x

/-- Cover sifted composites by their least-factor mesh bin or the balanced part. -/
def CompositeCoverageTask : Prop :=
  ∀ (δ : ℝ) (C : CandidateData), C.Bounds δ →
    ∀ b κ : ℝ, 0 < b → b < κ → 0 < κ → κ < 1 / 50 →
      ∀ N : ℕ, 0 < N → ∀ jstar : ℕ, C.j₀ ≤ jstar →
        ∀ᶠ x : ℝ in atTop,
          candidateSiftedMass C x jstar (x ^ b) ≤
            C.primeMass x jstar + unbalancedMeshMass C x jstar b κ N +
              balancedCompositeMass C x jstar κ

/-- The comparison constant precedes κ, the rough slot and proxy precision. -/
def BalancedCompositeTask : Prop :=
  ∀ (hc : ClassicalInputs) (hII : TypeIIEstimate) (hp : ProxyInputs)
    (δ : ℝ) (C : CandidateData), C.Geometry δ → C.Bounds δ →
    BalancedRoughBound C →
      ∃ K : ℝ, 0 < K ∧ ∀ κ bstar : ℝ,
        0 < κ → κ < 1 / 50 → 0 < bstar → bstar < 1 / 10 →
          ∀ jstar : ℕ, C.j₀ ≤ jstar →
            C.bands.c₂ * C.bands.s' / C.bands.ratio ^ jstar < bstar / 4 →
              ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
                balancedCompositeMass C x jstar κ ≤
                  (K * κ + ε) * C.mass x jstar / Analytic.L x

end Erdos821.P7Core

end
end

-- Source module Erdos821.S10.BalancedTasks
section
/-! Independent balanced-composite obligations: arithmetic, dyads, replacements. -/
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.P10
attribute [local instance] Classical.propDecidable

def balancedWindow (x κ : ℝ) : Finset ℕ :=
  Finset.Icc ⌈x ^ (1 / 2 - 2 * κ)⌉₊ ⌊x ^ (1 / 2 + 2 * κ)⌋₊

def balancedPairWindowMass (C : CandidateData) (x : ℝ) (jstar : ℕ) (κ : ℝ)
    (a b : ℕ → ℝ) : ℝ :=
  ∑ m ∈ balancedWindow x κ, ∑ n ∈ balancedWindow x κ,
    if Odd (m * n) ∧ 1 < m * n then
      C.weighted x jstar ((m * n - 1) / 2) * a m * b n else 0

def balancedPrimeWindowMass (C : CandidateData) (x : ℝ) (jstar : ℕ) (κ : ℝ) : ℝ :=
  balancedPairWindowMass C x jstar κ (test .prime x) (test .prime x)

def balancedRoughWindowMass (C : CandidateData) (x : ℝ) (jstar : ℕ) (κ : ℝ) : ℝ :=
  balancedPairWindowMass C x jstar κ
    (fun m => if Analytic.rough (Analytic.W x) m then 1 else 0)
    (fun n => if Analytic.rough (Analytic.W x) n then 1 else 0)

/-- Three large prime factors cannot divide a supported balanced composite. -/
def BalancedFactorCoverageTask : Prop :=
  ∀ (δ : ℝ) (C : CandidateData), C.Bounds δ →
    ∀ κ : ℝ, 0 < κ → κ < 1 / 50 →
      ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
        balancedCompositeMass C x jstar κ ≤ balancedPrimeWindowMass C x jstar κ

/-- Only O(κ log x + 1) supported dyadic pairs meet the balanced window. -/
def BalancedWindowRoughTask : Prop :=
  ∀ (hc : ClassicalInputs) (δ : ℝ) (C : CandidateData),
    C.Geometry δ → C.Bounds δ → BalancedRoughBound C →
      ∃ K : ℝ, 0 < K ∧ ∀ κ : ℝ, 0 < κ → κ < 1 / 50 →
        ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
          balancedRoughWindowMass C x jstar κ ≤
            K * (κ * Analytic.L x + 1) * C.mass x jstar *
              sieveProduct (Analytic.W x) ^ 2

/-- Replace the two prime indicators, with one uniform proxy-density constant. -/
def BalancedWindowPrimeTask : Prop :=
  ∀ (hc : ClassicalInputs) (hII : TypeIIEstimate) (hp : ProxyInputs)
    (δ : ℝ) (C : CandidateData), C.Geometry δ → C.Bounds δ →
      ∃ K : ℝ, 0 < K ∧ ∀ κ bstar : ℝ,
        0 < κ → κ < 1 / 50 → 0 < bstar → bstar < 1 / 10 →
          ∀ jstar : ℕ, C.j₀ ≤ jstar →
            C.bands.c₂ * C.bands.s' / C.bands.ratio ^ jstar < bstar / 4 →
              ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
                balancedPrimeWindowMass C x jstar κ ≤
                  K / (Analytic.L x ^ 2 * sieveProduct (Analytic.W x) ^ 2) *
                    balancedRoughWindowMass C x jstar κ +
                      ε * C.mass x jstar / Analytic.L x

end Erdos821.P7Core

end
end

-- Source module Erdos821.S10.BalancedAssembly
section
noncomputable section
open Filter
namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.P10

/-- Cancel the rough-pair normalization before taking the shrinking-window tail. -/
theorem balanced_window_normalization (Kr Kp κ ε mass L V : ℝ)
    (hL : 0 < L) (hV : 0 < V) :
    Kp / (L ^ 2 * V ^ 2) * (Kr * (κ * L + 1) * mass * V ^ 2) +
        (ε / 2) * mass / L =
      (Kr * Kp * κ + Kr * Kp / L + ε / 2) * mass / L := by
  field_simp [hL.ne', hV.ne']
  <;> ring


/-- The uniform dyadic and proxy constants may be multiplied before choosing κ. -/
theorem balanced_composite_of_window_tasks
    (hFactor : BalancedFactorCoverageTask) (hRough : BalancedWindowRoughTask)
    (hPrime : BalancedWindowPrimeTask) : BalancedCompositeTask := by
  intro hc hII hp δ C hGeometry hBounds hBal
  obtain ⟨Kr, hKr, hRoughBound⟩ := hRough hc δ C hGeometry hBounds hBal
  obtain ⟨Kp, hKp, hPrimeBound⟩ := hPrime hc hII hp δ C hGeometry hBounds
  refine ⟨Kr * Kp, mul_pos hKr hKp, ?_⟩
  intro κ bstar hκ hκsmall hbstar hbstarSmall jstar hjstar hslot ε hε
  have hFactorEvent := hFactor δ C hBounds κ hκ hκsmall jstar hjstar
  have hRoughEvent := hRoughBound κ hκ hκsmall jstar hjstar
  have hPrimeEvent := hPrimeBound κ bstar hκ hκsmall hbstar hbstarSmall
    jstar hjstar hslot (ε / 2) (by positivity)
  have hTail : Tendsto (fun x : ℝ => Kr * Kp / Analytic.L x) atTop (nhds 0) := by
    simpa [Analytic.L] using tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hTailEvent : ∀ᶠ x : ℝ in atTop, Kr * Kp / Analytic.L x < ε / 2 :=
    hTail.eventually (Iio_mem_nhds (by positivity))
  rcases hBounds with ⟨Kcand, CA, cmin, cmax, hKcand, hcmin, hcmax, hBoundsEvent⟩
  filter_upwards [hFactorEvent, hRoughEvent, hPrimeEvent, hTailEvent,
    hBoundsEvent jstar hjstar, eventually_gt_atTop (1 : ℝ)]
    with x hF hR hP hT hData hx
  have hL : 0 < Analytic.L x := Real.log_pos hx
  have hV : 0 < sieveProduct (Analytic.W x) := sieveProduct_pos _
  have hMass : 0 ≤ C.mass x jstar :=
    le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg hL.le _)) hData.1
  have hCoefficient : 0 ≤ Kp / (Analytic.L x ^ 2 * sieveProduct (Analytic.W x) ^ 2) :=
    le_of_lt (by positivity)
  calc
    balancedCompositeMass C x jstar κ ≤ balancedPrimeWindowMass C x jstar κ := hF
    _ ≤ Kp / (Analytic.L x ^ 2 * sieveProduct (Analytic.W x) ^ 2) *
        balancedRoughWindowMass C x jstar κ + (ε / 2) * C.mass x jstar / Analytic.L x := hP
    _ ≤ Kp / (Analytic.L x ^ 2 * sieveProduct (Analytic.W x) ^ 2) *
        (Kr * (κ * Analytic.L x + 1) * C.mass x jstar * sieveProduct (Analytic.W x) ^ 2) +
          (ε / 2) * C.mass x jstar / Analytic.L x :=
      add_le_add (mul_le_mul_of_nonneg_left hR hCoefficient)
        (le_refl ((ε / 2) * C.mass x jstar / Analytic.L x))
    _ = (Kr * Kp * κ + Kr * Kp / Analytic.L x + ε / 2) *
        C.mass x jstar / Analytic.L x := balanced_window_normalization _ _ _ _ _ _ _ hL hV
    _ ≤ (Kr * Kp * κ + ε) * C.mass x jstar / Analytic.L x := by
      apply div_le_div_of_nonneg_right _ hL.le
      apply mul_le_mul_of_nonneg_right _ hMass
      linarith


end Erdos821.P7Core

end
end

-- Source module Erdos821.S10.ConditionalAssembly
section
noncomputable section
open Filter
namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.P10

/-- Exact extraction boundary after supplying the four remaining contracts. -/
theorem prime_extraction_of_tasks
    (hPresieve : SharpPresieveTask) (hMesh : UnbalancedMeshTask)
    (hCoverage : CompositeCoverageTask) (hBalanced : BalancedCompositeTask) :
    Erdos821.Blueprint.prime_extraction_statement := by
  intro hc hs hII hp δ C hGeometry hBounds hTypeI hBal
  have hSeries : 0 < singularSeries := hp.products.1
  obtain ⟨Kbal, hKbal, hBalancedBound⟩ :=
    hBalanced hc hII hp δ C hGeometry hBounds hBal
  obtain ⟨κ, hκ, hκsmall, hκsaving⟩ := choose_kappa singularSeries Kbal hSeries hKbal
  obtain ⟨b, hb, hbκ, hPresieveBound⟩ :=
    hPresieve hc hs hp δ C hGeometry hBounds hTypeI κ (singularSeries / 16)
      hκ (by positivity)
  obtain ⟨jstar, hjstar, hLate⟩ := exists_late_slot C δ b hGeometry hb
  have hslot : C.bands.c₂ * C.bands.s' / C.bands.ratio ^ jstar < b / 12 := by
    rw [hGeometry.2.2.2.1]
    simpa [div_eq_mul_inv, one_div_pow] using hLate
  obtain ⟨N, hN, hMeshBound⟩ :=
    hMesh hc hs hII hp δ C hGeometry hBounds hTypeI b κ (1 / 16)
      hb hbκ hκ hκsmall (by norm_num) jstar hjstar hslot
  have hCoverageBound := hCoverage δ C hBounds b κ hb hbκ hκ hκsmall N hN jstar hjstar
  have hbstar : 0 < b / 3 := by positivity
  have hbstarSmall : b / 3 < 1 / 10 := by linarith
  have hslot' : C.bands.c₂ * C.bands.s' / C.bands.ratio ^ jstar < (b / 3) / 4 := by
    convert hslot using 1 <;> ring
  have hBalancedEvent := hBalancedBound κ (b / 3) hκ hκsmall hbstar hbstarSmall
    jstar hjstar hslot' (singularSeries / 16) (by positivity)
  rcases hBounds with ⟨Kcand, CA, cmin, cmax, hKcand, hcmin, hcmax, hBound⟩
  refine ⟨jstar, hjstar, singularSeries / 2, by positivity, ?_⟩
  filter_upwards [hPresieveBound jstar hjstar, hMeshBound, hCoverageBound,
    hBalancedEvent, hBound jstar hjstar, eventually_gt_atTop (1 : ℝ)]
    with x hP hU hC hB hData hx
  have hL : 0 < Analytic.L x := Real.log_pos hx
  have hMass : 0 ≤ C.mass x jstar :=
    le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg hL.le _)) hData.1
  have hScale : 0 ≤ C.mass x jstar / Analytic.L x := div_nonneg hMass hL.le
  have hκscaled : Kbal * κ * (C.mass x jstar / Analytic.L x) ≤
      singularSeries / 4 * (C.mass x jstar / Analytic.L x) :=
    mul_le_mul_of_nonneg_right hκsaving.le hScale
  have hCombined :
      (singularSeries * roughDensity b 1 - singularSeries / 16) *
        (C.mass x jstar / Analytic.L x) ≤
      C.primeMass x jstar +
        singularSeries * (roughDensity b 1 - 1 + 1 / 16) *
          (C.mass x jstar / Analytic.L x) +
        (Kbal * κ + singularSeries / 16) * (C.mass x jstar / Analytic.L x) := by
    calc
      _ ≤ candidateSiftedMass C x jstar (x ^ b) := by simpa [mul_div_assoc] using hP
      _ ≤ C.primeMass x jstar + unbalancedMeshMass C x jstar b κ N +
          balancedCompositeMass C x jstar κ := hC
      _ ≤ _ := by
        simpa [mul_div_assoc] using add_le_add (add_le_add (le_refl (C.primeMass x jstar)) hU) hB
  have hRemaining : singularSeries / 2 * (C.mass x jstar / Analytic.L x) ≤
      C.primeMass x jstar := by
    nlinarith [mul_nonneg hSeries.le hScale]
  simpa [mul_div_assoc] using hRemaining

example (hPresieve : SharpPresieveTask) (hMesh : UnbalancedMeshTask)
    (hCoverage : CompositeCoverageTask) (hBalanced : BalancedCompositeTask) :
    Erdos821.Blueprint.prime_extraction_statement :=
  prime_extraction_of_tasks hPresieve hMesh hCoverage hBalanced

end Erdos821.P7Core

end
end

-- Source module Erdos821.S10Sharp.Proof
section
/-! Sharp presieve lower bound with the block-sieve witness fixed first. -/
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.S10Sharp
open Erdos821.Blueprint Erdos821.P10 Erdos821.P7Core
attribute [local instance] Classical.propDecidable

/-- The presieve lower bound with the uniform block-sieve witness supplied
explicitly, so its constants can be fixed before the presieve exponent. -/
theorem candidate_presieve_lower_of_witness
    (hc : ClassicalInputs) (hp : ProxyInputs) (C : CandidateData) (δ : ℝ)
    (hBounds : C.Bounds δ) (hTypeI : C.TypeI)
    (jstar : ℕ) (hjstar : C.j₀ ≤ jstar)
    (Kdens Kblock : ℝ) (hKdens : 0 < Kdens) (hKblock : 0 < Kblock)
    (hInterval : ∀ w : ℝ, 1 < w →
      (∑ p ∈ ((primesUpTo (w ^ 2)).filter (fun p : ℕ => w < (p : ℝ))),
        1 / ((p : ℝ) - 1)) ≤ Kdens)
    (h₀ : ℕ) (hBlock : BlockSieveWitness Kdens Kblock h₀)
    (b θ εp εr : ℝ) (hb : 0 < b) (hθ : θ < 1 / 2)
    (hεp : 0 < εp) (hεr : 0 < εr) :
    ∀ h : ℕ, h₀ ≤ h → Even h → b * (4 * (h : ℝ) + 2) < θ →
      ∀ᶠ x : ℝ in atTop,
        ((if Kblock * Real.exp (-(h : ℝ)) ≤ 1 then
            (1 - Kblock * Real.exp (-(h : ℝ))) *
              (Real.exp (-Real.eulerMascheroniConstant) * singularSeries / b - εp)
          else
            (1 - Kblock * Real.exp (-(h : ℝ))) *
              (Real.exp (-Real.eulerMascheroniConstant) * singularSeries / b + εp)) - εr) *
            C.mass x jstar / Analytic.L x ≤ candidateSiftedMass C x jstar (x ^ b) := by
  rcases hBounds with ⟨Kcand, CA, cmin, cmax, hKcand, hcmin, hcmax, hBound⟩
  let D : ℝ := max 1 (CA + 20)
  have hDpos : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hDtail : CA + 18 ≤ D := le_trans (by linarith) (le_max_right _ _)
  obtain ⟨Ktype, hKtype, hTypeIEvent⟩ :=
    hTypeI θ D hθ hDpos jstar hjstar
  have hBoundEvent := hBound jstar hjstar
  have hCutEvent (h : ℕ) (hExp : b * (4 * (h : ℝ) + 2) < θ) :
      ∀ᶠ x : ℝ in atTop, (x ^ b) ^ (4 * h + 2) ≤ x ^ θ :=
    eventually_sieve_level_below_typeI b θ h hExp
  have hYEvent : ∀ᶠ x : ℝ in atTop, 1 < x ^ b :=
    (tendsto_rpow_atTop hb).eventually (eventually_gt_atTop 1)
  have hXEvent : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  have hLogEvent : ∀ᶠ x : ℝ in atTop, 1 ≤ Analytic.L x := by
    simpa [Analytic.L] using (Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)
  have hProductLower := eventually_shiftedSieveProduct_log_lower hc hp b εp hb hεp
  have hProductUpper := eventually_shiftedSieveProduct_log_upper hc hp b εp hb hεp
  have hTailTendsto : Tendsto
      (fun x : ℝ => 2 * Kblock * Ktype * (Analytic.L x) ^ (-17 : ℝ))
      atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℝ => 2 * Kblock * Ktype) atTop
        (nhds (2 * Kblock * Ktype)) := tendsto_const_nhds
    have hlogpow :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 17)).comp Real.tendsto_log_atTop
    simpa [Analytic.L, mul_assoc] using hconst.mul hlogpow
  have hTailEvent : ∀ᶠ x : ℝ in atTop,
      2 * Kblock * Ktype * (Analytic.L x) ^ (-17 : ℝ) < εr :=
    hTailTendsto.eventually (Iio_mem_nhds hεr)
  intro h hh heven hExp
  have hCutoff := hCutEvent h hExp
  filter_upwards [hBoundEvent, hTypeIEvent, hCutoff, hYEvent, hXEvent, hLogEvent,
    hProductLower, hProductUpper, hTailEvent] with x hData hTypeRem hCut hyx hx hL
      hPlo hPhi hTail
  rcases hData with ⟨hMassLower, hHQLower, hHQUpper, hWeights, hWeightUpper, hSupport⟩
  have hx0 : 0 ≤ x := le_of_lt (lt_trans zero_lt_one hx)
  have hLpos : 0 < Analytic.L x := lt_of_lt_of_le zero_lt_one hL
  have hLnonneg : 0 ≤ Analytic.L x := le_of_lt hLpos
  have hMass0 : 0 ≤ C.mass x jstar := by
    apply le_trans ?_ hMassLower
    exact mul_nonneg hx0 (Real.rpow_nonneg hLnonneg _)
  have hDens := candidateSieve_densityBounds_fromInterval C x jstar (x ^ b)
    Kdens hInterval hWeights hMass0 hyx
  let S := candidateSieveData C x jstar (x ^ b) hWeights hMass0
  have hApprox := (hBlock ℕ S (x ^ b) hDens).2 h hh heven |>.1
  have hlow := (abs_le.mp hApprox).1
  have hXeq : S.X = C.mass x jstar := rfl
  have hPeq : S.product = shiftedSieveProduct (x ^ b) :=
    candidateSieve_product C x jstar (x ^ b) hWeights hMass0
  have hSeq : S.sifted = candidateSiftedMass C x jstar (x ^ b) :=
    candidateSieve_sifted_eq C x jstar (x ^ b) hWeights hMass0
  have hBlockLower : candidateSiftedMass C x jstar (x ^ b) ≥
      C.mass x jstar * shiftedSieveProduct (x ^ b) -
        (Kblock * Real.exp (-(h : ℝ))) * C.mass x jstar * shiftedSieveProduct (x ^ b) -
        Kblock * S.remainderSum ((x ^ b) ^ (4 * h + 2)) := by
    have hlow' := hlow
    rw [hSeq, hXeq, hPeq] at hlow'
    linarith [hlow']
  have hRemS := candidateSieve_remainderSum_le_typeI C x jstar (x ^ b)
    ((x ^ b) ^ (4 * h + 2)) θ hWeights hMass0 hCut
  have hRemType : S.remainderSum ((x ^ b) ^ (4 * h + 2)) ≤
      Ktype * (x * (Analytic.L x) ^ (-D) + C.mass x jstar * (Analytic.L x) ^ (-18 : ℝ)) := by
    dsimp [S]
    exact le_trans hRemS hTypeRem
  have hMassTail := x_log_power_tail_le_mass_log18 x (Analytic.L x) CA D
    (C.mass x jstar) hx0 hL hDtail hMassLower
  have hSumTail : x * (Analytic.L x) ^ (-D) +
      C.mass x jstar * (Analytic.L x) ^ (-18 : ℝ) ≤
        2 * C.mass x jstar * (Analytic.L x) ^ (-18 : ℝ) := by
    linarith [hMassTail]
  have hTypeRem' := mul_le_mul_of_nonneg_left hSumTail hKtype.le
  have hRemBlock : Kblock * S.remainderSum ((x ^ b) ^ (4 * h + 2)) ≤
      εr * C.mass x jstar / Analytic.L x := by
    have hpowRel : (Analytic.L x) ^ (-18 : ℝ) * Analytic.L x =
        (Analytic.L x) ^ (-17 : ℝ) := by
      calc
        (Analytic.L x) ^ (-18 : ℝ) * Analytic.L x =
            (Analytic.L x) ^ (-18 : ℝ) * (Analytic.L x) ^ (1 : ℝ) := by simp
        _ = (Analytic.L x) ^ ((-18 : ℝ) + 1) :=
          (Real.rpow_add hLpos (-18 : ℝ) 1).symm
        _ = (Analytic.L x) ^ (-17 : ℝ) := by congr 1 <;> ring
    have hpowInv : (Analytic.L x) ^ (-18 : ℝ) =
        (Analytic.L x) ^ (-17 : ℝ) * (Analytic.L x)⁻¹ := by
      calc
        _ = ((Analytic.L x) ^ (-18 : ℝ) * Analytic.L x) * (Analytic.L x)⁻¹ := by
          field_simp [ne_of_gt hLpos]
        _ = (Analytic.L x) ^ (-17 : ℝ) * (Analytic.L x)⁻¹ := by rw [hpowRel]
    have hcoeffEq :
        2 * Kblock * Ktype * (Analytic.L x) ^ (-18 : ℝ) * C.mass x jstar =
          (2 * Kblock * Ktype * (Analytic.L x) ^ (-17 : ℝ)) *
            (C.mass x jstar / Analytic.L x) := by
      rw [hpowInv]
      field_simp [ne_of_gt hLpos]
    calc
      Kblock * S.remainderSum ((x ^ b) ^ (4 * h + 2)) ≤
          Kblock * (Ktype * (x * (Analytic.L x) ^ (-D) +
            C.mass x jstar * (Analytic.L x) ^ (-18 : ℝ))) :=
        mul_le_mul_of_nonneg_left hRemType hKblock.le
      _ ≤ Kblock * (Ktype * (2 * C.mass x jstar * (Analytic.L x) ^ (-18 : ℝ))) :=
        mul_le_mul_of_nonneg_left hTypeRem' hKblock.le
      _ = 2 * Kblock * Ktype * (Analytic.L x) ^ (-18 : ℝ) * C.mass x jstar := by ring
      _ = (2 * Kblock * Ktype * (Analytic.L x) ^ (-17 : ℝ)) *
            (C.mass x jstar / Analytic.L x) := hcoeffEq
      _ ≤ εr * (C.mass x jstar / Analytic.L x) :=
        mul_le_mul_of_nonneg_right hTail.le (div_nonneg hMass0 hLpos.le)
      _ = εr * C.mass x jstar / Analytic.L x := by ring
  exact sieve_lower_from_product_bounds (C.mass x jstar) (shiftedSieveProduct (x ^ b))
    (Analytic.L x) (Real.exp (-Real.eulerMascheroniConstant) * singularSeries)
    b εp (Kblock * Real.exp (-(h : ℝ)))
    (Kblock * S.remainderSum ((x ^ b) ^ (4 * h + 2))) εr
    (candidateSiftedMass C x jstar (x ^ b))
    hMass0 hLpos hPlo hPhi hBlockLower hRemBlock

end Erdos821.S10Sharp

end
end

-- Source module Erdos821.S10Sharp.TaskProof
section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.S10Sharp
open Erdos821.Blueprint Erdos821.P10 Erdos821.P7Core
attribute [local instance] Classical.propDecidable

/-- Choose the presieve exponent before the late slot. -/
theorem SharpPresieveTask_proof : SharpPresieveTask := by
  intro hc hs hp δ C hGeometry hBounds hTypeI bmax ε hbmax hε
  obtain ⟨Kdens, hKdens, hInterval⟩ := shifted_prime_density_interval_bound_all hc
  obtain ⟨Kblock, hKblock, h₀, hBlock⟩ :=
    hs.block (1 / 2) Kdens (by norm_num) hKdens
  have hBounds' := hBounds
  obtain ⟨Kcand, CA, cmin, cmax, hKcand, hcmin, hcmax, hBound⟩ := hBounds
  have hSing : 0 < singularSeries := hp.products.1
  have hMain : 0 < Real.exp (-Real.eulerMascheroniConstant) * singularSeries :=
    mul_pos (Real.exp_pos _) hSing
  let A : ℝ := Real.exp (-Real.eulerMascheroniConstant) * singularSeries
  have hA : 0 < A := hMain
  let η : ℝ := min (1 / 2) (ε / (16 * (A + 1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hηhalf : η ≤ 1 / 2 := min_le_left _ _
  have hηcap : η ≤ ε / (16 * (A + 1)) := min_le_right _ _
  let θ : ℝ := min (1 / 4) bmax
  have hθ : 0 < θ := lt_min (by norm_num) hbmax
  have hθhalf : θ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨b, c, K, b₀, hdepth, hb, hbb₀, hcpos, hKpos, hb₀pos,
      hh₀, heven, hCut, hSieveError, hDensityError, hRough⟩ :=
    choose_presieve_parameters hp θ Kblock h₀ η η
      hθ hKblock hη hη
  have hb_lt_θ : b < θ := by
    have hdepth_nonneg : 0 ≤ (hdepth : ℝ) := Nat.cast_nonneg _
    have hfactor : (1 : ℝ) < 4 * (hdepth : ℝ) + 2 := by nlinarith
    have hmulPos : 0 < b * (4 * (hdepth : ℝ) + 2 - 1) :=
      mul_pos hb (by linarith)
    have hmul : b < b * (4 * (hdepth : ℝ) + 2) := by nlinarith [hmulPos]
    exact lt_trans hmul hCut
  have hb_lt_one : b < 1 := by
    have hθle : θ ≤ 1 / 4 := min_le_left _ _
    exact lt_of_lt_of_le hb_lt_θ (le_trans hθle (by norm_num))
  have hb_bmax : b < bmax := lt_of_lt_of_le hb_lt_θ (min_le_right _ _)
  refine ⟨b, hb, hb_bmax, ?_⟩
  intro jstar hjstar
  have hSieveLower := candidate_presieve_lower_of_witness hc hp C δ
    hBounds' hTypeI jstar hjstar Kdens Kblock hKdens hKblock
    hInterval h₀ hBlock b θ (ε / 4) (ε / 4) hb hθhalf
    (by positivity) (by positivity)
  have hSieveEvent := hSieveLower hdepth hh₀ heven hCut
  let q : ℝ := Kblock * Real.exp (-(hdepth : ℝ))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqSmall : q / b < η := by simpa [q] using hSieveError
  have hqLe : q ≤ b * η := by
    have hq' := (div_lt_iff₀ hb).mp hqSmall
    nlinarith [hq']
  have hbEta : b * η ≤ η := by
    calc
      b * η ≤ 1 * η := mul_le_mul_of_nonneg_right (le_of_lt hb_lt_one) hη.le
      _ = η := by ring
  have hqLtOne : q < 1 := by
    calc
      q ≤ b * η := hqLe
      _ ≤ η := hbEta
      _ ≤ 1 / 2 := hηhalf
      _ < 1 := by norm_num
  have hfactorNonneg : 0 ≤ 1 - q := by linarith
  have hfactorLe : 1 - q ≤ 1 := by linarith [hq0]
  have hqMain : q * (A / b) ≤ A * η := by
    calc
      q * (A / b) ≤ (b * η) * (A / b) :=
        mul_le_mul_of_nonneg_right hqLe (div_nonneg hA.le hb.le)
      _ = A * η := by
        field_simp [ne_of_gt hb]
        <;> ring
  have hfactorErr : (1 - q) * (ε / 4) ≤ ε / 4 := by
    calc
      (1 - q) * (ε / 4) ≤ 1 * (ε / 4) :=
        mul_le_mul_of_nonneg_right hfactorLe (by positivity)
      _ = ε / 4 := by ring
  have hCoeffBlock :
      A / b - A * η - ε / 2 ≤ (1 - q) * (A / b - ε / 4) - ε / 4 := by
    nlinarith [hqMain, hfactorErr]
  have hAη : A * η ≤ ε / 16 := by
    have hm := mul_le_mul_of_nonneg_left hηcap hA.le
    have hratio : A / (A + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < A + 1)).2
      nlinarith
    calc
      A * η ≤ A * (ε / (16 * (A + 1))) := hm
      _ = (ε / 16) * (A / (A + 1)) := by
        field_simp [ne_of_gt (by positivity : 0 < A + 1)]
        <;> ring
      _ ≤ (ε / 16) * 1 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ε / 16 := by ring
  have hRoughScaled :
      singularSeries * roughDensity b 1 ≤ A / b + A * η := by
    calc
      singularSeries * roughDensity b 1 ≤
          singularSeries * (Real.exp (-Real.eulerMascheroniConstant) / b +
            Real.exp (-Real.eulerMascheroniConstant) * η) :=
        mul_le_mul_of_nonneg_left hRough hSing.le
      _ = A / b + A * η := by dsimp [A]; ring
  have hCoeff : singularSeries * roughDensity b 1 - ε ≤
      (1 - q) * (A / b - ε / 4) - ε / 4 := by
    have hErr : 2 * (A * η) + ε / 2 ≤ ε := by nlinarith [hAη]
    linarith [hRoughScaled, hCoeffBlock]
  have hMassEvent : ∀ᶠ x : ℝ in atTop, 0 ≤ C.mass x jstar := by
    have hB := hBound jstar hjstar
    filter_upwards [hB, eventually_ge_atTop (1 : ℝ)] with x hx h1
    rcases hx with ⟨hMassLower, _, _, _, _, _⟩
    have hx0 : 0 ≤ x := le_trans (by norm_num) h1
    have hLnonneg : 0 ≤ Analytic.L x := by
      simpa [Analytic.L] using Real.log_nonneg h1
    exact le_trans (mul_nonneg hx0 (Real.rpow_nonneg hLnonneg _)) hMassLower
  have hLogEvent : ∀ᶠ x : ℝ in atTop, 1 ≤ Analytic.L x := by
    simpa [Analytic.L] using (Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hMassEvent, hLogEvent, hSieveEvent] with x hMass hLog hSift
  have hLpos : 0 < Analytic.L x := lt_of_lt_of_le zero_lt_one hLog
  have hRatio : 0 ≤ C.mass x jstar / Analytic.L x := div_nonneg hMass hLpos.le
  have hq' : Kblock * Real.exp (-(hdepth : ℝ)) ≤ 1 := by
    simpa [q] using hqLtOne.le
  have hSift' :
      ((1 - q) * (A / b - ε / 4) - ε / 4) * C.mass x jstar /
        Analytic.L x ≤ candidateSiftedMass C x jstar (x ^ b) := by
    simpa [q, A, hq'] using hSift
  calc
    (singularSeries * roughDensity b 1 - ε) * C.mass x jstar / Analytic.L x =
        (singularSeries * roughDensity b 1 - ε) *
          (C.mass x jstar / Analytic.L x) := by ring
    _ ≤ ((1 - q) * (A / b - ε / 4) - ε / 4) *
          (C.mass x jstar / Analytic.L x) :=
      mul_le_mul_of_nonneg_right hCoeff hRatio
    _ = ((1 - q) * (A / b - ε / 4) - ε / 4) * C.mass x jstar /
          Analytic.L x := by ring
    _ ≤ candidateSiftedMass C x jstar (x ^ b) := hSift'

end Erdos821.S10Sharp

end
end

-- Source module Erdos821.S10Bfac.Proof
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.S10Bfac

open Erdos821.Blueprint Erdos821.P10 Erdos821.P7Core
attribute [local instance] Classical.propDecidable

theorem balanced_factorization_of_support
    {x κ : ℝ} (hx : 1 < x) (hκ : 0 < κ) (hκ' : κ < 1 / 50)
    (hbigκ : 5 ≤ x ^ κ)
    (hbig3 : 5 ≤ x ^ (3 * (1 / 2 - κ) - 1))
    {u : ℕ} (hu : x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x)
    (hcomp : ¬ Nat.Prime (2 * u + 1))
    (hmin : x ^ (1 / 2 - κ) < (Nat.minFac (2 * u + 1) : ℝ)) :
    Nat.Prime (Nat.minFac (2 * u + 1)) ∧
      Nat.Prime ((2 * u + 1) / (Nat.minFac (2 * u + 1))) ∧
      Nat.minFac (2 * u + 1) * ((2 * u + 1) / (Nat.minFac (2 * u + 1))) =
        2 * u + 1 ∧
      x ^ (1 / 2 - 2 * κ) ≤ (Nat.minFac (2 * u + 1) : ℝ) ∧
      (Nat.minFac (2 * u + 1) : ℝ) ≤ x ^ (1 / 2 + 2 * κ) ∧
      x ^ (1 / 2 - 2 * κ) ≤ (((2 * u + 1) / Nat.minFac (2 * u + 1) : ℕ) : ℝ) ∧
      (((2 * u + 1) / Nat.minFac (2 * u + 1) : ℕ) : ℝ) ≤ x ^ (1 / 2 + 2 * κ) := by
  let N : ℕ := 2 * u + 1
  let p : ℕ := N.minFac
  let q : ℕ := N / p
  let α : ℝ := 1 / 2 - κ
  let β : ℝ := 1 / 2 + 2 * κ
  have hxpos : 0 < x := by linarith
  have hxone : 1 ≤ x := by linarith
  have huTwo : 2 ≤ u := by
    have huOneReal : (1 : ℝ) < (u : ℝ) := lt_of_lt_of_le hx hu.1
    have huOneNat : 1 < u := by exact_mod_cast huOneReal
    omega
  have hNpos : 0 < N := by dsimp [N]; omega
  have hNge : 2 ≤ N := by dsimp [N]; omega
  have hpPrime : Nat.Prime p := by
    apply Nat.minFac_prime
    dsimp [p, N]
    omega
  have hpDvd : p ∣ N := by
    dsimp [p]
    exact Nat.minFac_dvd N
  have hqMul : q * p = N := by
    dsimp [q]
    exact Nat.div_mul_cancel hpDvd
  have hpqMul : p * q = N := by
    calc
      p * q = q * p := Nat.mul_comm _ _
      _ = N := hqMul
  have hpLower : x ^ α < (p : ℝ) := by
    simpa [α, p, N] using hmin
  have hqPos : 0 < q := by
    have hpLeN : p ≤ N := Nat.le_of_dvd hNpos hpDvd
    exact Nat.div_pos hpLeN hpPrime.pos
  have hqGe : 2 ≤ q := by
    by_contra h
    have hqLe : q ≤ 1 := by omega
    have hqeq : q = 1 := by omega
    have hpEqN : p = N := by simpa [hqeq] using hqMul
    have hpN : Nat.Prime N := by rw [← hpEqN]; exact hpPrime
    exact hcomp hpN
  have hqDivN : q ∣ N := by
    exact ⟨p, hqMul.symm⟩
  have hqPrime : Nat.Prime q := by
    by_contra hqNotPrime
    obtain ⟨r, hrPrime, hrDvdQ, hrLtQ⟩ :=
      Erdos821.P10.composite_has_proper_prime_factor hqGe hqNotPrime
    let s : ℕ := q / r
    have hsMul : s * r = q := by
      dsimp [s]
      exact Nat.div_mul_cancel hrDvdQ
    have hsPos : 0 < s := by
      dsimp [s]
      exact Nat.div_pos (Nat.le_of_dvd hqPos hrDvdQ) hrPrime.pos
    have hsNeOne : s ≠ 1 := by
      intro hs
      have hqEqR : q = r := by
        have h := hsMul
        rw [hs] at h
        simpa [Nat.mul_comm] using h.symm
      omega
    have hsGe : 2 ≤ s := by omega
    have hsDvdQ : s ∣ q := ⟨r, hsMul.symm⟩
    have hsDvdN : s ∣ N := dvd_trans hsDvdQ hqDivN
    have hrDvdN : r ∣ N := dvd_trans hrDvdQ hqDivN
    have hsMinPrime : Nat.Prime s.minFac := Nat.minFac_prime (by omega)
    have hsMinDvdN : s.minFac ∣ N := dvd_trans (Nat.minFac_dvd s) hsDvdN
    have hMinLeR : p ≤ r := by
      exact Nat.minFac_le_of_dvd hrPrime.two_le hrDvdN
    have hMinLeSMin : p ≤ s.minFac := by
      exact Nat.minFac_le_of_dvd hsMinPrime.two_le hsMinDvdN
    have hSMinLe : s.minFac ≤ s := Nat.minFac_le hsPos
    have hMinLeS : p ≤ s := hMinLeSMin.trans hSMinLe
    have hrLower : x ^ α < (r : ℝ) :=
      lt_of_lt_of_le hpLower (Nat.cast_le.mpr hMinLeR)
    have hsLower : x ^ α < (s : ℝ) :=
      lt_of_lt_of_le hpLower (Nat.cast_le.mpr hMinLeS)
    have hαpos : 0 < x ^ α := Real.rpow_pos_of_pos hxpos α
    have hpPos : 0 < (p : ℝ) := by exact_mod_cast hpPrime.pos
    have hrPos : 0 < (r : ℝ) := by exact_mod_cast hrPrime.pos
    have hpr : (x ^ α) * (x ^ α) < (p : ℝ) * (r : ℝ) := by
      calc
        (x ^ α) * (x ^ α) < (p : ℝ) * (x ^ α) :=
          mul_lt_mul_of_pos_right hpLower hαpos
        _ < (p : ℝ) * (r : ℝ) :=
          mul_lt_mul_of_pos_left hrLower hpPos
    have hprs : ((x ^ α) * (x ^ α)) * (x ^ α) <
        ((p : ℝ) * (r : ℝ)) * (s : ℝ) := by
      calc
        ((x ^ α) * (x ^ α)) * (x ^ α) < ((p : ℝ) * (r : ℝ)) * (x ^ α) :=
          mul_lt_mul_of_pos_right hpr hαpos
        _ < ((p : ℝ) * (r : ℝ)) * (s : ℝ) :=
          mul_lt_mul_of_pos_left hsLower (mul_pos hpPos hrPos)
    have hpow3 : (x ^ α) * (x ^ α) * (x ^ α) = x ^ (3 * α) := by
      calc
        (x ^ α) * (x ^ α) * (x ^ α) = x ^ (α + α) * (x ^ α) := by
          rw [← Real.rpow_add hxpos]
        _ = x ^ ((α + α) + α) := by
          rw [← Real.rpow_add hxpos]
        _ = x ^ (3 * α) := by congr 1 <;> ring
    have hfactor : p * r * s = N := by
      calc
        p * r * s = p * (s * r) := by ring
        _ = p * q := by rw [hsMul]
        _ = N := hpqMul
    have hfactorR : (p : ℝ) * (r : ℝ) * (s : ℝ) = (N : ℝ) := by
      exact_mod_cast hfactor
    have hlowerN : x ^ (3 * α) < (N : ℝ) := by
      calc
        x ^ (3 * α) = (x ^ α) * (x ^ α) * (x ^ α) := hpow3.symm
        _ < (p : ℝ) * (r : ℝ) * (s : ℝ) := hprs
        _ = (N : ℝ) := hfactorR
    have hNupper : (N : ℝ) ≤ 5 * x := by
      dsimp [N]
      push_cast
      nlinarith [hu.2, hxone]
    have hlarge3 : 5 * x ≤ x ^ (3 * α) := by
      have heq : 3 * α - 1 + 1 = 3 * α := by ring
      have hmul : x ^ (3 * α - 1) * x = x ^ (3 * α) := by
        calc
          x ^ (3 * α - 1) * x = x ^ (3 * α - 1) * x ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = x ^ (3 * α - 1 + 1) := by rw [← Real.rpow_add hxpos]
          _ = x ^ (3 * α) := by rw [heq]
      calc
        5 * x ≤ x ^ (3 * α - 1) * x :=
          mul_le_mul_of_nonneg_right (by simpa [α] using hbig3)
            (le_trans (by norm_num : (0 : ℝ) ≤ 1) hxone)
        _ = x ^ (3 * α) := hmul
    have hcontr : x ^ (3 * α) < x ^ (3 * α) := by
      calc
        x ^ (3 * α) < (N : ℝ) := hlowerN
        _ ≤ 5 * x := hNupper
        _ ≤ x ^ (3 * α) := hlarge3
    exact (lt_irrefl _ hcontr)
  have hqLower : x ^ α < (q : ℝ) := by
    have hMinLeQ : p ≤ q := Nat.minFac_le_of_dvd hqPrime.two_le hqDivN
    exact lt_of_lt_of_le hpLower (Nat.cast_le.mpr hMinLeQ)
  have hNupper : (N : ℝ) ≤ 5 * x := by
    dsimp [N]
    push_cast
    nlinarith [hu.2, hxone]
  have hfactorR : (p : ℝ) * (q : ℝ) = (N : ℝ) := by exact_mod_cast hpqMul
  have hαpos : 0 < x ^ α := Real.rpow_pos_of_pos hxpos α
  have hTargetUpper : 5 * x ≤ x ^ β * x ^ α := by
    calc
      5 * x ≤ x ^ κ * x := mul_le_mul_of_nonneg_right hbigκ
        (le_trans (by norm_num : (0 : ℝ) ≤ 1) hxone)
      _ = x ^ β * x ^ α := by
        symm
        calc
          x ^ β * x ^ α = x ^ (β + α) := by rw [← Real.rpow_add hxpos]
          _ = x ^ (κ + 1) := by congr 1 <;> dsimp [α, β] <;> ring
          _ = x ^ κ * x ^ (1 : ℝ) := by rw [← Real.rpow_add hxpos]
          _ = x ^ κ * x := by rw [Real.rpow_one]
  have hpUpper : (p : ℝ) ≤ x ^ β := by
    have hmulLower : (p : ℝ) * x ^ α ≤ (p : ℝ) * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hqLower.le (by positivity)
    have hmulUpper : (p : ℝ) * x ^ α ≤ x ^ β * x ^ α := by
      calc
        (p : ℝ) * x ^ α ≤ (p : ℝ) * (q : ℝ) := hmulLower
        _ = (N : ℝ) := hfactorR
        _ ≤ 5 * x := hNupper
        _ ≤ x ^ β * x ^ α := hTargetUpper
    by_contra hnot
    have hlt : x ^ β < (p : ℝ) := lt_of_not_ge hnot
    have hmul : x ^ β * x ^ α < (p : ℝ) * x ^ α :=
      mul_lt_mul_of_pos_right hlt hαpos
    linarith
  have hqUpper : (q : ℝ) ≤ x ^ β := by
    have hmulLower : (q : ℝ) * x ^ α ≤ (q : ℝ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hpLower.le (by positivity)
    have hmulUpper : (q : ℝ) * x ^ α ≤ x ^ β * x ^ α := by
      calc
        (q : ℝ) * x ^ α ≤ (q : ℝ) * (p : ℝ) := hmulLower
        _ = (N : ℝ) := by rw [mul_comm]; exact hfactorR
        _ ≤ 5 * x := hNupper
        _ ≤ x ^ β * x ^ α := hTargetUpper
    by_contra hnot
    have hlt : x ^ β < (q : ℝ) := lt_of_not_ge hnot
    have hmul : x ^ β * x ^ α < (q : ℝ) * x ^ α :=
      mul_lt_mul_of_pos_right hlt hαpos
    linarith
  have hwindowLower : x ^ (1 / 2 - 2 * κ) ≤ x ^ α :=
    Real.rpow_le_rpow_of_exponent_le hxone (by dsimp [α]; linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p, N] using hpPrime
  · simpa [q, p, N] using hqPrime
  · simpa [q, p, N] using hpqMul
  · simpa [p, N, α] using hwindowLower.trans hpLower.le
  · simpa [p, N, β] using hpUpper
  · simpa [q, p, N, α] using hwindowLower.trans hqLower.le
  · simpa [q, p, N, β] using hqUpper

theorem eventually_balanced_factor_thresholds {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ < 1 / 50) :
    ∀ᶠ x : ℝ in atTop,
      1 < x ∧ 5 ≤ x ^ κ ∧ 5 ≤ x ^ (3 * (1 / 2 - κ) - 1) := by
  have he : 0 < 3 * (1 / 2 - κ) - 1 := by nlinarith
  have hkTop : Tendsto (fun x : ℝ => x ^ κ) atTop atTop := tendsto_rpow_atTop hκ
  have heTop : Tendsto (fun x : ℝ => x ^ (3 * (1 / 2 - κ) - 1)) atTop atTop :=
    tendsto_rpow_atTop he
  filter_upwards
    [eventually_gt_atTop (1 : ℝ), hkTop.eventually (eventually_ge_atTop (5 : ℝ)),
      heTop.eventually (eventually_ge_atTop (5 : ℝ))]
    with x hx hk h3
  exact ⟨hx, hk, h3⟩

def balancedPrimePairTerm (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (z : ℕ × ℕ) : ℝ :=
  if Odd (z.1 * z.2) ∧ 1 < z.1 * z.2 then
    C.weighted x jstar ((z.1 * z.2 - 1) / 2) *
      test .prime x z.1 * test .prime x z.2
  else 0

theorem balanced_prime_window_mass_eq_pair_sum
    (C : CandidateData) (x : ℝ) (jstar : ℕ) (κ : ℝ) :
    balancedPrimeWindowMass C x jstar κ =
      ∑ z ∈ balancedWindow x κ ×ˢ balancedWindow x κ,
        balancedPrimePairTerm C x jstar z := by
  classical
  unfold balancedPrimeWindowMass balancedPairWindowMass
  change (∑ m ∈ balancedWindow x κ, ∑ n ∈ balancedWindow x κ,
      balancedPrimePairTerm C x jstar (m, n)) = _
  exact (Finset.sum_product (balancedWindow x κ) (balancedWindow x κ)
    (balancedPrimePairTerm C x jstar)).symm

theorem BalancedFactorCoverageTask_proof : BalancedFactorCoverageTask := by
  intro δ C hBounds κ hκ hκ' jstar hj
  rcases hBounds with ⟨K, CA, cmin, cmax, hK, hcmin, hcmax, hbounded⟩
  have hboundEvent := hbounded jstar hj
  have hthresholdEvent := eventually_balanced_factor_thresholds hκ hκ'
  filter_upwards [hboundEvent, hthresholdEvent] with x hxBound hxThreshold
  rcases hxThreshold with ⟨hx, hbigκ, hbig3⟩
  rcases hxBound with ⟨_, _, _, hweightNonneg, _, hweightSupport⟩
  have hSupport : ∀ u, C.weighted x jstar u ≠ 0 →
      x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x := by
    intro u hu
    exact ⟨(hweightSupport u hu).1, (hweightSupport u hu).2.1⟩
  let U : Finset ℕ := (Finset.Icc 1 ⌊2 * x⌋₊).filter
    (fun u => ¬ Nat.Prime (2 * u + 1) ∧
      x ^ (1 / 2 - κ) < (Nat.minFac (2 * u + 1) : ℝ))
  let S : Finset ℕ := U.filter (fun u => C.weighted x jstar u ≠ 0)
  let W : Finset ℕ := balancedWindow x κ
  let R : Finset (ℕ × ℕ) := W ×ˢ W
  let φ : ℕ → ℕ × ℕ := fun u =>
    (Nat.minFac (2 * u + 1), (2 * u + 1) / Nat.minFac (2 * u + 1))
  let g : ℕ × ℕ → ℝ := balancedPrimePairTerm C x jstar
  have hCover : ∀ u ∈ S,
      Nat.Prime (φ u).1 ∧ Nat.Prime (φ u).2 ∧
        (φ u).1 * (φ u).2 = 2 * u + 1 ∧
        (φ u).1 ∈ W ∧ (φ u).2 ∈ W := by
    intro u huS
    rcases Finset.mem_filter.mp huS with ⟨huU, hweightNe⟩
    rcases Finset.mem_filter.mp huU with ⟨_, hpred⟩
    rcases hpred with ⟨hcomp, hmin⟩
    have huSupport := hSupport u hweightNe
    rcases balanced_factorization_of_support hx hκ hκ' hbigκ hbig3
        huSupport hcomp hmin with
      ⟨hp, hq, hmul, hpLo, hpHi, hqLo, hqHi⟩
    have hpWindow : Nat.minFac (2 * u + 1) ∈ W := by
      change Nat.minFac (2 * u + 1) ∈ balancedWindow x κ
      rw [balancedWindow, Finset.mem_Icc]
      exact ⟨Nat.ceil_le.mpr hpLo,
        (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ x ^ (1 / 2 + 2 * κ))).mpr hpHi⟩
    have hqWindow :
        (2 * u + 1) / Nat.minFac (2 * u + 1) ∈ W := by
      change (2 * u + 1) / Nat.minFac (2 * u + 1) ∈ balancedWindow x κ
      rw [balancedWindow, Finset.mem_Icc]
      exact ⟨Nat.ceil_le.mpr hqLo,
        (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ x ^ (1 / 2 + 2 * κ))).mpr hqHi⟩
    exact ⟨hp, hq, hmul, hpWindow, hqWindow⟩
  have hSource : balancedCompositeMass C x jstar κ =
      ∑ u ∈ S, C.weighted x jstar u := by
    unfold balancedCompositeMass
    change (∑ u ∈ U, C.weighted x jstar u) = _
    symm
    change (∑ u ∈ U.filter (fun u => C.weighted x jstar u ≠ 0),
      C.weighted x jstar u) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hzero : C.weighted x jstar u = 0 <;> simp [hzero]
  have hpairNonneg : ∀ z ∈ R, 0 ≤ g z := by
    intro z hz
    by_cases hcond : Odd (z.1 * z.2) ∧ 1 < z.1 * z.2
    · have hw := hweightNonneg ((z.1 * z.2 - 1) / 2)
      have htest₁ : 0 ≤ test .prime x z.1 := by
        by_cases hprime : Nat.Prime z.1 <;> simp [test, hprime]
      have htest₂ : 0 ≤ test .prime x z.2 := by
        by_cases hprime : Nat.Prime z.2 <;> simp [test, hprime]
      dsimp [g, balancedPrimePairTerm]
      rw [if_pos hcond]
      exact mul_nonneg (mul_nonneg hw htest₁) htest₂
    · dsimp [g, balancedPrimePairTerm]
      simp [hcond]
  have hTerm : ∀ u ∈ S, C.weighted x jstar u = g (φ u) := by
    intro u huS
    rcases hCover u huS with ⟨hp, hq, hmul, _, _⟩
    have huU : u ∈ U := (Finset.mem_filter.mp huS).1
    have huIcc : u ∈ Finset.Icc 1 ⌊2 * x⌋₊ :=
      (Finset.mem_filter.mp huU).1
    have huOne : 1 ≤ u := (Finset.mem_Icc.mp huIcc).1
    have hodd : Odd ((φ u).1 * (φ u).2) := ⟨u, hmul⟩
    have hgt : 1 < (φ u).1 * (φ u).2 := by rw [hmul]; omega
    have hshift : ((φ u).1 * (φ u).2 - 1) / 2 = u := by
      rw [hmul]
      omega
    dsimp [g, balancedPrimePairTerm]
    rw [if_pos ⟨hodd, hgt⟩, hshift]
    simp [test, hp, hq]
  have hinj : Set.InjOn φ (↑S) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁S : u₁ ∈ S := by simpa using hu₁
    have hu₂S : u₂ ∈ S := by simpa using hu₂
    have hprod₁ := (hCover u₁ hu₁S).2.2.1
    have hprod₂ := (hCover u₂ hu₂S).2.2.1
    have hprodEq : (φ u₁).1 * (φ u₁).2 = (φ u₂).1 * (φ u₂).2 :=
      congrArg (fun z : ℕ × ℕ => z.1 * z.2) heq
    rw [hprod₁, hprod₂] at hprodEq
    omega
  have himage : Finset.image φ S ⊆ R := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨u, huS, rfl⟩
    rcases hCover u huS with ⟨_, _, _, hpWindow, hqWindow⟩
    exact Finset.mem_product.mpr ⟨hpWindow, hqWindow⟩
  have hsumLe :
      (∑ u ∈ S, C.weighted x jstar u) ≤ ∑ z ∈ R, g z := by
    apply Finset.sum_le_sum_of_injOn φ hinj himage
    · intro u huS
      rw [hTerm u huS]
    · intro z hz _
      exact hpairNonneg z hz
  have hpairMass := balanced_prime_window_mass_eq_pair_sum C x jstar κ
  calc
    balancedCompositeMass C x jstar κ =
        ∑ u ∈ S, C.weighted x jstar u := hSource
    _ ≤ ∑ z ∈ R, g z := hsumLe
    _ = balancedPrimeWindowMass C x jstar κ := by
      simpa [R, W, g] using hpairMass.symm

end Erdos821.S10Bfac

end
end

-- Source module Erdos821.S10Cover.CompositeCoverage
section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.S10Cover
open Erdos821.Blueprint Erdos821.P10 Erdos821.P7Core
attribute [local instance] Classical.propDecidable

def candidateRange (x : ℝ) : Finset ℕ := Finset.Icc 1 ⌊2 * x⌋₊

def meshSlice (x b κ : ℝ) (N i : ℕ) : Finset (ℕ × ℕ) :=
  ((candidateRange x ×ˢ
      primeExponentBin (densityMeshPoint b κ N i)
        (densityMeshPoint b κ N (i + 1)) x).filter
        (fun z => z.2 ∣ 2 * z.1 + 1))

noncomputable def meshIndexSet (x b κ : ℝ) (N : ℕ) : Finset (Σ i : ℕ, ℕ × ℕ) :=
  (Finset.range N).sigma (fun i => meshSlice x b κ N i)

noncomputable def meshPointWeight (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b κ : ℝ) (N : ℕ) (z : Σ i : ℕ, ℕ × ℕ) : ℝ :=
  C.weighted x jstar z.2.1 *
    test (.rough (densityMeshPoint b κ N z.1)) x
      ((2 * z.2.1 + 1) / z.2.2)

def meshContribution (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b κ : ℝ) (N u : ℕ) : ℝ :=
  ∑ z ∈ meshIndexSet x b κ N,
    if z.2.1 = u then meshPointWeight C x jstar b κ N z else 0

theorem unbalancedMeshMass_eq_sigma (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b κ : ℝ) (N : ℕ) :
    unbalancedMeshMass C x jstar b κ N =
      ∑ z ∈ meshIndexSet x b κ N, meshPointWeight C x jstar b κ N z := by
  simp [unbalancedMeshMass, meshIndexSet, meshSlice, candidateRange,
    meshPointWeight, Finset.sum_sigma']

theorem sum_meshContribution_eq (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b κ : ℝ) (N : ℕ) :
    (∑ u ∈ candidateRange x, meshContribution C x jstar b κ N u) =
      unbalancedMeshMass C x jstar b κ N := by
  rw [unbalancedMeshMass_eq_sigma]
  unfold meshContribution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have hzSigma := Finset.mem_sigma.mp hz
  have hzu : z.2.1 ∈ candidateRange x := by
    rcases hzSigma with ⟨hi, hslice⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hslice).1).1
  simp [hzu]

lemma primeExponentBin_mem_of_bounds {x γ γ' : ℝ} {p : ℕ}
    (hx : 3 ≤ x) (hγ' : γ' ≤ 1) (hp : Nat.Prime p)
    (hlo : x ^ γ < (p : ℝ)) (hhi : (p : ℝ) ≤ x ^ γ') :
    p ∈ primeExponentBin γ γ' x := by
  have hxpos : 0 < x := by linarith
  have hcut := Classical.choose_spec (exists_logarithmic_dyadic_cutoff x hx)
  have hpow : x ^ γ' ≤ x := by
    have hpow' : x ^ γ' ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (x := x) (y := γ') (z := 1)
        (by linarith : (1 : ℝ) ≤ x) hγ'
    simpa using hpow'
  have hpCut : (p : ℝ) < ((2 ^ Classical.choose
      (exists_logarithmic_dyadic_cutoff x hx) : ℕ) : ℝ) := by
    have hxle : x ≤ 5 * x := by nlinarith
    linarith
  have hpCutNat : p < 2 ^ Classical.choose
      (exists_logarithmic_dyadic_cutoff x hx) := by exact_mod_cast hpCut
  simp only [primeExponentBin, dif_pos hx, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨hp.one_le, hpCutNat⟩, hp, hlo, hhi⟩

lemma exists_densityMeshBin {x b κ : ℝ} {N p : ℕ}
    (hx : 3 ≤ x) (hb : 0 < b) (hκ : 0 < κ) (hκsmall : κ < 1 / 50)
    (hbκ : b < κ) (hN : 0 < N) (hp : Nat.Prime p)
    (hpLower : x ^ b < (p : ℝ))
    (hpUpper : (p : ℝ) ≤ x ^ ((1 / 2 : ℝ) - κ)) :
    ∃ i ∈ Finset.range N,
      p ∈ primeExponentBin (densityMeshPoint b κ N i)
        (densityMeshPoint b κ N (i + 1)) x := by
  have hxpos : 0 < x := by linarith
  have hxone : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hxone
  have htop : 0 < (1 / 2 : ℝ) - κ := by linarith
  have hwidth : 0 < (1 / 2 : ℝ) - κ - b := by linarith
  have hpPos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogLo := Real.log_lt_log (Real.rpow_pos_of_pos hxpos b) hpLower
  have hlogHi := Real.log_le_log hpPos hpUpper
  rw [Real.log_rpow hxpos b] at hlogLo
  rw [Real.log_rpow hxpos ((1 / 2 : ℝ) - κ)] at hlogHi
  have hαlo : b < Real.log (p : ℝ) / Real.log x :=
    (lt_div_iff₀ hlogx).2 (by simpa [mul_comm] using hlogLo)
  have hαhi : Real.log (p : ℝ) / Real.log x ≤ (1 / 2 : ℝ) - κ :=
    (div_le_iff₀ hlogx).2 (by simpa [mul_comm] using hlogHi)
  let step := ((1 / 2 : ℝ) - κ - b) / (N : ℝ)
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hstep : 0 < step := div_pos hwidth hNreal
  let t := (Real.log (p : ℝ) / Real.log x - b) / step
  have htpos : 0 < t := by
    dsimp [t]
    exact div_pos (sub_pos.mpr hαlo) hstep
  have hwidthEq : (N : ℝ) * step = (1 / 2 : ℝ) - κ - b := by
    dsimp [step]
    field_simp
  have htle : t ≤ N := by
    apply (div_le_iff₀ hstep).2
    dsimp [t] at *
    rw [hwidthEq]
    linarith
  let i : ℕ := ⌈t⌉₊ - 1
  have hceilpos : 1 ≤ ⌈t⌉₊ := Nat.one_le_ceil_iff.mpr htpos
  have hceille : ⌈t⌉₊ ≤ N := Nat.ceil_le.mpr htle
  have hiadd : i + 1 = ⌈t⌉₊ := by
    dsimp [i]
    omega
  have hirange : i < N := by
    omega
  have hitlo : (i : ℝ) < t := by
    have hceillt : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (le_of_lt htpos)
    rw [← hiadd] at hceillt
    exact (add_lt_add_iff_right (1 : ℝ)).mp (by
      simpa [Nat.cast_add] using hceillt)
  have hithi : t ≤ (i + 1 : ℝ) := by
    have hceil : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have hcast : (⌈t⌉₊ : ℝ) = (i : ℝ) + 1 := by
      rw [← hiadd]
      simp
    rw [hcast] at hceil
    exact hceil
  have hmeshLo : densityMeshPoint b κ N i < Real.log (p : ℝ) / Real.log x := by
    change (i : ℝ) < (Real.log (p : ℝ) / Real.log x - b) / step at hitlo
    have hmul := (lt_div_iff₀ hstep).1 hitlo
    have hpoint : (densityMeshPoint b κ N i) = b + step * (i : ℝ) := by
      dsimp [densityMeshPoint, step]
      field_simp
      <;> ring
    rw [hpoint]
    linarith
  have hmeshHi : Real.log (p : ℝ) / Real.log x ≤
      densityMeshPoint b κ N (i + 1) := by
    change (Real.log (p : ℝ) / Real.log x - b) / step ≤
      (i : ℝ) + 1 at hithi
    have hmul := (div_le_iff₀ hstep).1 hithi
    have hmul' : Real.log (p : ℝ) / Real.log x - b ≤
        ((i + 1 : ℕ) : ℝ) * step := by
      simpa [Nat.cast_add] using hmul
    have hpoint : densityMeshPoint b κ N (i + 1) =
        b + step * ((i + 1 : ℕ) : ℝ) := by
      dsimp [densityMeshPoint, step]
      field_simp
      <;> ring
    calc
      Real.log (p : ℝ) / Real.log x =
          b + (Real.log (p : ℝ) / Real.log x - b) := by ring
      _ ≤ b + ((i + 1 : ℕ) : ℝ) * step := by
        have hsum := add_le_add_left hmul' b
        nlinarith
      _ = densityMeshPoint b κ N (i + 1) := by rw [hpoint]; ring
  have hprimeLower : x ^ densityMeshPoint b κ N i < (p : ℝ) := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hxpos _ ) hpPos,
      Real.log_rpow hxpos]
    exact (lt_div_iff₀ hlogx).1 hmeshLo
  have hprimeUpper : (p : ℝ) ≤ x ^ densityMeshPoint b κ N (i + 1) := by
    rw [← Real.log_le_log_iff hpPos (Real.rpow_pos_of_pos hxpos _),
      Real.log_rpow hxpos]
    exact (div_le_iff₀ hlogx).1 hmeshHi
  refine ⟨i, Finset.mem_range.mpr hirange, ?_⟩
  have hγ'le : densityMeshPoint b κ N (i + 1) ≤ 1 := by
    have hiLe : i + 1 ≤ N := by omega
    have hiLeR : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiLe
    have hfrac : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hNreal]
      nlinarith [hiLeR]
    have hcoef : 0 ≤ (1 / 2 : ℝ) - κ - b := by linarith
    have hmul := mul_le_mul_of_nonneg_left hfrac hcoef
    dsimp [densityMeshPoint]
    calc
      b + ((1 / 2 : ℝ) - κ - b) * (((i + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
          b + ((1 / 2 : ℝ) - κ - b) := by nlinarith
      _ = (1 / 2 : ℝ) - κ := by ring
      _ ≤ 1 := by linarith
  exact primeExponentBin_mem_of_bounds hx hγ'le hp hprimeLower hprimeUpper

def siftedContribution (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b : ℝ) (u : ℕ) : ℝ :=
  if ∀ p ∈ (primesUpTo (x ^ b)).erase 2, ¬ p ∣ 2 * u + 1 then
    C.weighted x jstar u else 0

def primeContribution (C : CandidateData) (x : ℝ) (jstar u : ℕ) : ℝ :=
  if Nat.Prime (2 * u + 1) then C.weighted x jstar u else 0

def balancedContribution (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (κ : ℝ) (u : ℕ) : ℝ :=
  if ¬ Nat.Prime (2 * u + 1) ∧
      x ^ ((1 / 2 : ℝ) - κ) < (Nat.minFac (2 * u + 1) : ℝ) then
    C.weighted x jstar u else 0

lemma meshPointWeight_nonneg (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b κ : ℝ) (N : ℕ) (hweight : ∀ u, 0 ≤ C.weighted x jstar u)
    (z : Σ i : ℕ, ℕ × ℕ) : 0 ≤ meshPointWeight C x jstar b κ N z := by
  unfold meshPointWeight
  apply mul_nonneg (hweight z.2.1)
  by_cases hrough : Analytic.rough
      (x ^ densityMeshPoint b κ N z.1) ((2 * z.2.1 + 1) / z.2.2)
  · simp [test, hrough]
  · simp [test, hrough]

lemma meshContribution_nonneg (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b κ : ℝ) (N u : ℕ) (hweight : ∀ u, 0 ≤ C.weighted x jstar u) :
    0 ≤ meshContribution C x jstar b κ N u := by
  unfold meshContribution
  apply Finset.sum_nonneg
  intro z hz
  split_ifs
  · exact meshPointWeight_nonneg C x jstar b κ N hweight z
  · norm_num

lemma primeContribution_nonneg (C : CandidateData) (x : ℝ) (jstar u : ℕ)
    (hweight : ∀ u, 0 ≤ C.weighted x jstar u) :
    0 ≤ primeContribution C x jstar u := by
  unfold primeContribution
  split_ifs
  · exact hweight u
  · norm_num

lemma balancedContribution_nonneg (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (κ : ℝ) (u : ℕ) (hweight : ∀ u, 0 ≤ C.weighted x jstar u) :
    0 ≤ balancedContribution C x jstar κ u := by
  unfold balancedContribution
  split_ifs
  · exact hweight u
  · norm_num

lemma sum_primeContribution_eq (C : CandidateData) (x : ℝ) (jstar : ℕ) :
    (∑ u ∈ candidateRange x, primeContribution C x jstar u) =
      C.primeMass x jstar := by
  simp [primeContribution, CandidateData.primeMass, candidateRange,
    Finset.sum_filter]

lemma sum_balancedContribution_eq (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (κ : ℝ) :
    (∑ u ∈ candidateRange x, balancedContribution C x jstar κ u) =
      balancedCompositeMass C x jstar κ := by
  simp [balancedContribution, balancedCompositeMass, candidateRange,
    Finset.sum_filter]

lemma primeExponentBin_power_bounds {x γ γ' : ℝ} {p : ℕ}
    (hx : 3 ≤ x) (hp : p ∈ primeExponentBin γ γ' x) :
    x ^ γ < (p : ℝ) ∧ (p : ℝ) ≤ x ^ γ' := by
  simp [primeExponentBin, hx] at hp
  exact hp.2.2

lemma siftedContribution_le (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b κ : ℝ) (N : ℕ) (u : ℕ)
    (hb : 0 < b) (hκ : 0 < κ) (hκsmall : κ < 1 / 50) (hbκ : b < κ)
    (hN : 0 < N) (hx : 3 ≤ x) (hu : u ∈ candidateRange x)
    (hweight : ∀ u, 0 ≤ C.weighted x jstar u) :
    siftedContribution C x jstar b u ≤
      primeContribution C x jstar u + meshContribution C x jstar b κ N u +
        balancedContribution C x jstar κ u := by
  have hmeshNonneg := meshContribution_nonneg C x jstar b κ N u hweight
  have hprimeNonneg := primeContribution_nonneg C x jstar u hweight
  have hbalancedNonneg := balancedContribution_nonneg C x jstar κ u hweight
  by_cases hsurv : ∀ p ∈ (primesUpTo (x ^ b)).erase 2, ¬ p ∣ 2 * u + 1
  · by_cases hprime : Nat.Prime (2 * u + 1)
    · have hsift : siftedContribution C x jstar b u = C.weighted x jstar u := by
        unfold siftedContribution
        rw [if_pos hsurv]
      have hprimeEq : primeContribution C x jstar u = C.weighted x jstar u := by
        simp [primeContribution, hprime]
      rw [hsift, hprimeEq]
      linarith
    · let p : ℕ := Nat.minFac (2 * u + 1)
      have huIcc : u ∈ Finset.Icc 1 ⌊2 * x⌋₊ := by
        simpa [candidateRange] using hu
      have huLower : 1 ≤ u := (Finset.mem_Icc.mp huIcc).1
      have hNtwo : 2 ≤ 2 * u + 1 := by omega
      have hp : Nat.Prime p := by
        dsimp [p]
        exact Nat.minFac_prime (by omega)
      have hpdiv : p ∣ 2 * u + 1 := by
        dsimp [p]
        exact Nat.minFac_dvd _
      have hY : 1 ≤ x ^ b := by
        have hY' : 1 < x ^ b := Real.one_lt_rpow (by linarith) hb
        linarith
      have hpLower : x ^ b < (p : ℝ) := by
        exact survivor_prime_factor_gt (x ^ b) u p hY hp hpdiv hsurv
      have hprimeEq : primeContribution C x jstar u = 0 := by
        unfold primeContribution
        rw [if_neg hprime]
      have hsift : siftedContribution C x jstar b u = C.weighted x jstar u := by
        unfold siftedContribution
        rw [if_pos hsurv]
      by_cases hlow : (Nat.minFac (2 * u + 1) : ℝ) ≤
          x ^ ((1 / 2 : ℝ) - κ)
      · obtain ⟨i, hi, hbin⟩ := exists_densityMeshBin hx hb hκ hκsmall hbκ hN hp
          hpLower (by simpa [p] using hlow)
        have hbinPower := primeExponentBin_power_bounds hx hbin
        have hrough : Analytic.rough
            (x ^ densityMeshPoint b κ N i) ((2 * u + 1) / p) := by
          have hrough' := minFac_cofactor_rough
            (N := 2 * u + 1) hNtwo (by simpa [p] using hbinPower.1)
          simpa [p] using hrough'
        have htest : test (.rough (densityMeshPoint b κ N i)) x
            ((2 * u + 1) / p) = 1 := by
          simp [test, hrough]
        have hpair : (u, p) ∈ meshSlice x b κ N i := by
          apply Finset.mem_filter.mpr
          constructor
          · exact Finset.mem_product.mpr ⟨hu, hbin⟩
          · exact hpdiv
        have hq : (⟨i, (u, p)⟩ : Σ i : ℕ, ℕ × ℕ) ∈ meshIndexSet x b κ N :=
          Finset.mem_sigma.mpr ⟨hi, hpair⟩
        have hqU : (⟨i, (u, p)⟩ : Σ i : ℕ, ℕ × ℕ).2.1 = u := rfl
        have hqWeight : meshPointWeight C x jstar b κ N
            (⟨i, (u, p)⟩ : Σ i : ℕ, ℕ × ℕ) = C.weighted x jstar u := by
          simp [meshPointWeight, htest]
        have htermsNonneg : ∀ z ∈ meshIndexSet x b κ N,
            0 ≤ if z.2.1 = u then meshPointWeight C x jstar b κ N z else 0 := by
          intro z hz
          split_ifs
          · exact meshPointWeight_nonneg C x jstar b κ N hweight z
          · norm_num
        have hsingle := Finset.single_le_sum htermsNonneg hq
        have hmeshCover : C.weighted x jstar u ≤
            meshContribution C x jstar b κ N u := by
          simpa [meshContribution, hqU, hqWeight] using hsingle
        have hbalEq : balancedContribution C x jstar κ u = 0 := by
          have hfalse : ¬ (¬ Nat.Prime (2 * u + 1) ∧
              x ^ ((1 / 2 : ℝ) - κ) <
                (Nat.minFac (2 * u + 1) : ℝ)) := by
            intro hh
            exact (not_lt_of_ge hlow) hh.2
          unfold balancedContribution
          rw [if_neg hfalse]
        rw [hsift, hprimeEq, hbalEq]
        linarith [hmeshCover]
      · have hlow' : x ^ ((1 / 2 : ℝ) - κ) <
          (Nat.minFac (2 * u + 1) : ℝ) := lt_of_not_ge hlow
        have hbalEq : balancedContribution C x jstar κ u = C.weighted x jstar u := by
          unfold balancedContribution
          rw [if_pos ⟨hprime, hlow'⟩]
        rw [hsift, hprimeEq, hbalEq]
        linarith
  · have hsift : siftedContribution C x jstar b u = 0 := by
      unfold siftedContribution
      rw [if_neg hsurv]
    rw [hsift]
    linarith

lemma sum_siftedContribution_le (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (b κ : ℝ) (N : ℕ) (hb : 0 < b) (hκ : 0 < κ)
    (hκsmall : κ < 1 / 50) (hbκ : b < κ) (hN : 0 < N)
    (hx : 3 ≤ x) (hweight : ∀ u, 0 ≤ C.weighted x jstar u) :
    candidateSiftedMass C x jstar (x ^ b) ≤
      C.primeMass x jstar + unbalancedMeshMass C x jstar b κ N +
        balancedCompositeMass C x jstar κ := by
  have hsum := Finset.sum_le_sum (s := candidateRange x)
    (fun u hu => siftedContribution_le C x jstar b κ N u hb hκ hκsmall
      hbκ hN hx hu hweight)
  change (∑ u ∈ candidateRange x, siftedContribution C x jstar b u) ≤ _ at hsum
  calc
    candidateSiftedMass C x jstar (x ^ b) =
        ∑ u ∈ candidateRange x, siftedContribution C x jstar b u := by
          simp [candidateSiftedMass, candidateRange, siftedContribution]
    _ ≤ ∑ u ∈ candidateRange x,
        (primeContribution C x jstar u + meshContribution C x jstar b κ N u +
          balancedContribution C x jstar κ u) := hsum
    _ = C.primeMass x jstar + unbalancedMeshMass C x jstar b κ N +
        balancedCompositeMass C x jstar κ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            sum_primeContribution_eq, sum_meshContribution_eq,
            sum_balancedContribution_eq]

 theorem CompositeCoverageTask_proof :
    CompositeCoverageTask := by
  intro δ C hBounds b κ hb hbκ hκ hκsmall N hN jstar hj
  rcases hBounds with ⟨K, CA, cmin, cmax, hK, hcmin, hcmax, hmass⟩
  filter_upwards [hmass jstar hj, Filter.eventually_ge_atTop (3 : ℝ)]
    with x hmassx hx
  rcases hmassx with ⟨_, _, _, hweight, _, _⟩
  exact sum_siftedContribution_le C x jstar b κ N hb hκ hκsmall hbκ hN hx hweight


end Erdos821.S10Cover

end
end

-- Source module Erdos821.S10Brough.BalancedWindowRough
section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.S10Brough

open Erdos821.Blueprint Erdos821.P10 Erdos821.P7Core Erdos821.Blueprint.Analytic
attribute [local instance] Classical.propDecidable

/-- The two logarithmic product indices differ by an absolute constant. -/
theorem natLog_five_floor_gap (x : ℝ) (hx : 5 ≤ x) :
    Nat.log 2 ⌊5 * x⌋₊ ≤ Nat.log 2 ⌊x⌋₊ + 4 := by
  have hxpos : 0 < x := by linarith
  have hfloorxpos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfloor5pos : 0 < ⌊5 * x⌋₊ := Nat.floor_pos.mpr (by nlinarith [hx])
  have hxlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfloorlower : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    nlinarith
  have hfloor5le : (⌊5 * x⌋₊ : ℝ) ≤ 5 * x := Nat.floor_le (by positivity)
  have hratio : ⌊5 * x⌋₊ ≤ 16 * ⌊x⌋₊ := by
    have hcast : (⌊5 * x⌋₊ : ℝ) ≤ 16 * (⌊x⌋₊ : ℝ) := by nlinarith
    exact_mod_cast hcast
  have hpow : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hpow' : ⌊5 * x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 5) := by
    calc
      ⌊5 * x⌋₊ ≤ 16 * ⌊x⌋₊ := hratio
      _ < 16 * 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) :=
        Nat.mul_lt_mul_of_pos_left hpow (by norm_num)
      _ = 2 ^ (Nat.log 2 ⌊x⌋₊ + 5) := by ring
  have hlog := Nat.log_lt_of_lt_pow hfloor5pos.ne' hpow'
  omega


/-- The balanced interval meets at most `O(κ log x + 1)` natural dyadic blocks. -/
theorem balanced_dyadic_index_count (x κ : ℝ) (hx : 1 < x)
    (hκ : 0 < κ) (hκ' : κ < 1 / 50)
    (hgap : 2 * x ^ (1 / 2 - 2 * κ) ≤ x ^ (1 / 2 + 2 * κ)) :
    ((Finset.Icc (Nat.log 2 ⌈x ^ (1 / 2 - 2 * κ)⌉₊)
        (Nat.log 2 ⌊x ^ (1 / 2 + 2 * κ)⌋₊)).card : ℝ) ≤
      8 * (κ * Analytic.L x + 1) := by
  let a : ℝ := 1 / 2 - 2 * κ
  let b : ℝ := 1 / 2 + 2 * κ
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hb : 0 < b := by dsimp [b]; nlinarith
  have hxa : 1 < x ^ a := Real.one_lt_rpow hx ha
  have hxb : 1 < x ^ b := Real.one_lt_rpow hx hb
  have hceilpos : 0 < ⌈x ^ a⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hfloorpos : 0 < ⌊x ^ b⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hceil_le_xb : (⌈x ^ a⌉₊ : ℝ) ≤ x ^ b := by
    calc
      (⌈x ^ a⌉₊ : ℝ) ≤ x ^ a + 1 :=
        (Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : 0 ≤ x) a)).le
      _ ≤ 2 * x ^ a := by nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < x) a]
      _ ≤ x ^ b := by simpa [a, b] using hgap
  have hceil_le_floor : ⌈x ^ a⌉₊ ≤ ⌊x ^ b⌋₊ :=
    (Nat.le_floor_iff (Real.rpow_nonneg (by linarith : 0 ≤ x) b)).2 hceil_le_xb
  let klo := Nat.log 2 ⌈x ^ a⌉₊
  let khi := Nat.log 2 ⌊x ^ b⌋₊
  have hkl : klo ≤ khi := Nat.log_mono_right hceil_le_floor
  have hlog2 : 1 / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogklo : a * Real.log x < (klo : ℝ) * Real.log 2 + Real.log 2 := by
    have hpowNat : ⌈x ^ a⌉₊ < 2 ^ (klo + 1) := by
      dsimp [klo]
      exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hpowReal : (⌈x ^ a⌉₊ : ℝ) < (2 : ℝ) ^ (klo + 1) := by
      exact_mod_cast hpowNat
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith : 0 < x) a)
      (lt_of_le_of_lt (Nat.le_ceil _) hpowReal)
    rw [Real.log_rpow (by linarith : 0 < x), Real.log_pow] at hlog
    have hcast : ((klo + 1 : ℕ) : ℝ) = (klo : ℝ) + 1 := by norm_num
    rw [hcast] at hlog
    calc
      a * Real.log x < ((klo : ℝ) + 1) * Real.log 2 := hlog
      _ = (klo : ℝ) * Real.log 2 + Real.log 2 := by ring
  have hlogkhi : (khi : ℝ) * Real.log 2 ≤ b * Real.log x := by
    have hpowNat : 2 ^ khi ≤ ⌊x ^ b⌋₊ := Nat.pow_log_le_self 2 hfloorpos.ne'
    have hpowReal : (2 : ℝ) ^ khi ≤ x ^ b := by
      calc
        (2 : ℝ) ^ khi = ((2 ^ khi : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ⌊x ^ b⌋₊ := by exact_mod_cast hpowNat
        _ ≤ x ^ b := Nat.floor_le (Real.rpow_nonneg (by linarith : 0 ≤ x) b)
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ khi) hpowReal
    rw [Real.log_pow, Real.log_rpow (by linarith : 0 < x)] at hlog
    simpa [b] using hlog
  have hcard :
      ((Finset.Icc klo khi).card : ℝ) = ((khi - klo : ℕ) : ℝ) + 1 := by
    rw [Nat.card_Icc]
    exact_mod_cast (show khi + 1 - klo = (khi - klo) + 1 by omega)
  have hdiff :
      (((khi - klo : ℕ) : ℝ) + 1) * Real.log 2 <
        4 * κ * Real.log x + 2 * Real.log 2 := by
    have hcast : ((khi - klo : ℕ) : ℝ) = (khi : ℝ) - (klo : ℝ) := by
      exact Nat.cast_sub hkl
    rw [hcast]
    dsimp [a, b] at hlogklo hlogkhi
    nlinarith [hlogklo, hlogkhi]
  have hratioA :
      ((Finset.Icc klo khi).card : ℝ) ≤
        (4 * κ * Real.log x + 2 * Real.log 2) / Real.log 2 := by
    rw [hcard]
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    nlinarith [hdiff]
  have hratio :
      ((Finset.Icc klo khi).card : ℝ) ≤ (4 / Real.log 2) * (κ * Real.log x) + 2 := by
    calc
      ((Finset.Icc klo khi).card : ℝ) ≤
          (4 * κ * Real.log x + 2 * Real.log 2) / Real.log 2 := hratioA
      _ = (4 / Real.log 2) * (κ * Real.log x) + 2 := by
        field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hcoef : 4 / Real.log 2 ≤ 8 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    nlinarith
  have hLnonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hκL : 0 ≤ κ * Real.log x := mul_nonneg hκ.le hLnonneg
  calc
    ((Finset.Icc klo khi).card : ℝ) ≤ (4 / Real.log 2) * (κ * Real.log x) + 2 := hratio
    _ ≤ 8 * (κ * Real.log x) + 8 := by nlinarith
    _ = 8 * (κ * Analytic.L x + 1) := by simp [Analytic.L]; ring

def roughPairCore (C : CandidateData) (x : ℝ) (jstar m n : ℕ) : ℝ :=
  if Odd (m * n) ∧ 1 < m * n then
    C.weighted x jstar ((m * n - 1) / 2) else 0

def roughWindowPairTerm (C : CandidateData) (x : ℝ) (jstar m n : ℕ) : ℝ :=
  if Odd (m * n) ∧ 1 < m * n then
    C.weighted x jstar ((m * n - 1) / 2) *
      (if rough (Analytic.W x) m then 1 else 0) *
        (if rough (Analytic.W x) n then 1 else 0)
  else 0

theorem balancedRoughWindowMass_eq_sum (C : CandidateData) (x : ℝ)
    (jstar : ℕ) (κ : ℝ) :
    balancedRoughWindowMass C x jstar κ =
      ∑ z ∈ balancedWindow x κ ×ˢ balancedWindow x κ,
        roughWindowPairTerm C x jstar z.1 z.2 := by
  unfold balancedRoughWindowMass balancedPairWindowMass roughWindowPairTerm
  rw [← Finset.sum_product']

theorem balancedRoughWindowMass_eq_nonzero_sum (C : CandidateData) (x : ℝ)
    (jstar : ℕ) (κ : ℝ) :
    balancedRoughWindowMass C x jstar κ =
      ∑ z ∈ (balancedWindow x κ ×ˢ balancedWindow x κ).filter
          (fun z => roughWindowPairTerm C x jstar z.1 z.2 ≠ 0),
        roughWindowPairTerm C x jstar z.1 z.2 := by
  rw [balancedRoughWindowMass_eq_sum]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hnot
  by_contra hne
  exact hnot (Finset.mem_filter.mpr ⟨hz, hne⟩)

theorem roughWindowPairTerm_ne_zero_data (C : CandidateData) (x : ℝ)
    (jstar : ℕ) (m n : ℕ)
    (hterm : roughWindowPairTerm C x jstar m n ≠ 0) :
    Odd (m * n) ∧ 1 < m * n ∧
      rough (Analytic.W x) m ∧ rough (Analytic.W x) n ∧
      C.weighted x jstar ((m * n - 1) / 2) ≠ 0 := by
  unfold roughWindowPairTerm at hterm
  by_cases hcond : Odd (m * n) ∧ 1 < m * n
  · simp only [if_pos hcond] at hterm
    rcases hcond with ⟨hodd, hgt⟩
    have hmrough : rough (Analytic.W x) m := by
      by_contra hm
      simp [hm] at hterm
    have hnrough : rough (Analytic.W x) n := by
      by_contra hn
      simp [hn] at hterm
    have hweight : C.weighted x jstar ((m * n - 1) / 2) ≠ 0 := by
      intro hw
      simp [hw, hmrough, hnrough] at hterm
    exact ⟨hodd, hgt, hmrough, hnrough, hweight⟩
  · simp [hcond] at hterm

theorem balancedRoughSum_eq_pair (C : CandidateData) (x M N : ℝ)
    (jstar : ℕ) :
    balancedRoughSum C x M N jstar =
      ∑ z ∈ ((Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊).filter (rough (Analytic.W x)) ×ˢ
          (Finset.Ico ⌈N⌉₊ ⌈2 * N⌉₊).filter (rough (Analytic.W x))),
        roughPairCore C x jstar z.1 z.2 := by
  unfold balancedRoughSum roughPairCore
  rw [← Finset.sum_product']

theorem supported_pair_index_sum_bounds (C : CandidateData) (x : ℝ)
    (jstar m n k l : ℕ) (hx : 5 ≤ x)
    (hodd : Odd (m * n))
    (hweight : C.weighted x jstar ((m * n - 1) / 2) ≠ 0)
    (hsupport : ∀ u, C.weighted x jstar u ≠ 0 →
      x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x)
    (hmBlock : m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    (hnBlock : n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1))) :
    Nat.log 2 ⌊x⌋₊ ≤ k + l ∧ k + l ≤ Nat.log 2 ⌊5 * x⌋₊ := by
  have hfloorxpos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfloor5pos : 0 < ⌊5 * x⌋₊ := Nat.floor_pos.mpr (by nlinarith [hx])
  have hmul : m * n = 2 * ((m * n - 1) / 2) + 1 := by
    rcases hodd with ⟨q, hq⟩
    rw [hq]
    omega
  have hmulReal : (m * n : ℕ) = 2 * (((m * n - 1) / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hmul
  have hmulReal' : (m : ℝ) * (n : ℝ) =
      2 * (((m * n - 1) / 2 : ℕ) : ℝ) + 1 := by
    simpa only [Nat.cast_mul] using hmulReal
  have huSupport := hsupport ((m * n - 1) / 2) hweight
  have hprodLo : 2 * x ≤ (m * n : ℝ) := by nlinarith [huSupport.1, hmulReal']
  have hprodHi : (m * n : ℝ) ≤ 5 * x := by
    have hfour : (m * n : ℝ) ≤ 4 * x + 1 := by nlinarith [huSupport.2, hmulReal']
    nlinarith [hfour, hx]
  rcases Finset.mem_Ico.mp hmBlock with ⟨hmlo, hmhi⟩
  rcases Finset.mem_Ico.mp hnBlock with ⟨hnlo, hnhi⟩
  have hpowLo : 2 ^ (k + l) ≤ m * n := by
    rw [pow_add]
    exact Nat.mul_le_mul hmlo hnlo
  have hmpos : 0 < m := by
    have hpowpos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
    omega
  have hnpos : 0 < n := by
    have hpowpos : 0 < 2 ^ l := Nat.pow_pos (by norm_num)
    omega
  have hpowHi : m * n < 2 ^ (k + l + 2) := by
    calc
      m * n < 2 ^ (k + 1) * n := Nat.mul_lt_mul_of_pos_right hmhi hnpos
      _ ≤ 2 ^ (k + 1) * 2 ^ (l + 1) := Nat.mul_le_mul_left _ hnhi.le
      _ = 2 ^ (k + l + 2) := by
        rw [← pow_add]
        congr 1
        omega
  have hpowLoReal : ((2 ^ (k + l) : ℕ) : ℝ) ≤ (m * n : ℝ) := by
    exact_mod_cast hpowLo
  have hpowLoFloor : 2 ^ (k + l) ≤ ⌊5 * x⌋₊ :=
    (Nat.le_floor_iff (by positivity : 0 ≤ 5 * x)).2 (hpowLoReal.trans hprodHi)
  have hsumHi : k + l ≤ Nat.log 2 ⌊5 * x⌋₊ :=
    Nat.le_log_of_pow_le (by norm_num) hpowLoFloor
  have hpowHiReal : (m * n : ℝ) < ((2 ^ (k + l + 2) : ℕ) : ℝ) := by
    exact_mod_cast hpowHi
  have hpowHiFactor :
      ((2 ^ (k + l + 2) : ℕ) : ℝ) = 2 * ((2 ^ (k + l + 1) : ℕ) : ℝ) := by
    have hnat : 2 ^ (k + l + 2) = 2 * 2 ^ (k + l + 1) := by
      rw [show k + l + 2 = (k + l + 1) + 1 by omega, pow_succ]
      simp [Nat.mul_comm]
    exact_mod_cast hnat
  have hxPow : x < ((2 ^ (k + l + 1) : ℕ) : ℝ) := by
    rw [hpowHiFactor] at hpowHiReal
    nlinarith [hprodLo]
  have hfloorxltReal : (⌊x⌋₊ : ℝ) < ((2 ^ (k + l + 1) : ℕ) : ℝ) :=
    lt_of_le_of_lt (Nat.floor_le (by linarith)) hxPow
  have hfloorxlt : ⌊x⌋₊ < 2 ^ (k + l + 1) := by exact_mod_cast hfloorxltReal
  have hsumLo : Nat.log 2 ⌊x⌋₊ < k + l + 1 :=
    Nat.log_lt_of_lt_pow hfloorxpos.ne' hfloorxlt
  omega

theorem balanced_dyadic_base_range (x κ : ℝ) (k : ℕ)
    (hx : 1 < x) (hκ : 0 < κ) (hκ' : κ < 1 / 50)
    (hmargin : 2 * x ^ (0.46 : ℝ) ≤ x ^ (1 / 2 - 2 * κ))
    (hk : k ∈ Finset.Icc
      (Nat.log 2 ⌈x ^ (1 / 2 - 2 * κ)⌉₊)
      (Nat.log 2 ⌊x ^ (1 / 2 + 2 * κ)⌋₊)) :
    x ^ (0.46 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ x ^ (0.54 : ℝ) := by
  let a : ℝ := 1 / 2 - 2 * κ
  let b : ℝ := 1 / 2 + 2 * κ
  rcases Finset.mem_Icc.mp hk with ⟨hklo, hkhi⟩
  have hceilPos : 0 < ⌈x ^ a⌉₊ :=
    Nat.ceil_pos.mpr (by
      have ha : 0 < a := by dsimp [a]; nlinarith [hκ']
      exact lt_trans (by norm_num) (Real.one_lt_rpow hx ha))
  have hfloorPos : 0 < ⌊x ^ b⌋₊ :=
    Nat.floor_pos.mpr (by
      have hb : 0 < b := by dsimp [b]; nlinarith [hκ]
      exact (Real.one_lt_rpow hx hb).le)
  have hloNat : 2 ^ (Nat.log 2 ⌈x ^ a⌉₊) ≤ 2 ^ k :=
    pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) hklo
  have hceilLt : ⌈x ^ a⌉₊ < 2 ^ (Nat.log 2 ⌈x ^ a⌉₊ + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hpowSucc :
      ((2 ^ (Nat.log 2 ⌈x ^ a⌉₊ + 1) : ℕ) : ℝ) =
        2 * ((2 ^ Nat.log 2 ⌈x ^ a⌉₊ : ℕ) : ℝ) := by
    have hnat : 2 ^ (Nat.log 2 ⌈x ^ a⌉₊ + 1) =
        2 * 2 ^ Nat.log 2 ⌈x ^ a⌉₊ := by
      rw [pow_succ]
      simp [Nat.mul_comm]
    exact_mod_cast hnat
  have hceilLtReal : (⌈x ^ a⌉₊ : ℝ) <
      2 * ((2 ^ Nat.log 2 ⌈x ^ a⌉₊ : ℕ) : ℝ) := by
    have hcast : (⌈x ^ a⌉₊ : ℝ) <
        ((2 ^ (Nat.log 2 ⌈x ^ a⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hceilLt
    rw [hpowSucc] at hcast
    exact hcast
  have hpowlo : x ^ a < 2 * ((2 ^ k : ℕ) : ℝ) := by
    have hceilLower : x ^ a ≤ (⌈x ^ a⌉₊ : ℝ) := Nat.le_ceil _
    have hpowcast : ((2 ^ Nat.log 2 ⌈x ^ a⌉₊ : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hloNat
    calc
      x ^ a ≤ (⌈x ^ a⌉₊ : ℝ) := hceilLower
      _ < 2 * ((2 ^ Nat.log 2 ⌈x ^ a⌉₊ : ℕ) : ℝ) := hceilLtReal
      _ ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by gcongr
  have hlo : x ^ (0.46 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    nlinarith [hmargin, hpowlo, Real.rpow_pos_of_pos (by linarith : 0 < x) (0.46 : ℝ)]
  have hpowNatHi : 2 ^ k ≤ ⌊x ^ b⌋₊ := by
    exact (pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) hkhi).trans
      (Nat.pow_log_le_self 2 hfloorPos.ne')
  have hpowRealHi : ((2 ^ k : ℕ) : ℝ) ≤ x ^ b := by
    have hcast : ((2 ^ k : ℕ) : ℝ) ≤ (⌊x ^ b⌋₊ : ℝ) := by exact_mod_cast hpowNatHi
    exact hcast.trans (Nat.floor_le (Real.rpow_nonneg (by linarith : 0 ≤ x) b))
  have hb54 : b ≤ (0.54 : ℝ) := by dsimp [b]; nlinarith [hκ']
  have hhi : ((2 ^ k : ℕ) : ℝ) ≤ x ^ (0.54 : ℝ) :=
    hpowRealHi.trans (Real.rpow_le_rpow_of_exponent_le hx.le hb54)
  exact ⟨hlo, hhi⟩

def balancedDyadicActivePairs (klo khi slo shi : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc klo khi ×ˢ Finset.Icc klo khi).filter
    (fun p => p.1 + p.2 ∈ Finset.Icc slo shi)

theorem balancedDyadicActivePairs_card_le (klo khi slo shi : ℕ)
    (hwidth : shi ≤ slo + 4) :
    ((balancedDyadicActivePairs klo khi slo shi).card : ℝ) ≤
      5 * (Finset.Icc klo khi).card := by
  classical
  let I := Finset.Icc klo khi
  let A := I ×ˢ Finset.Icc 0 4
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, slo + p.2 - p.1)
  have hsub : balancedDyadicActivePairs klo khi slo shi ⊆ A.image φ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp', hpSum⟩
    rcases Finset.mem_product.mp hp' with ⟨hpk, hpl⟩
    rcases Finset.mem_Icc.mp hpSum with ⟨hslo, hshi⟩
    let d := p.1 + p.2 - slo
    have hdhi : d ≤ 4 := by dsimp [d]; omega
    have hmap : φ (p.1, d) = p := by
      apply Prod.ext
      · rfl
      · dsimp [φ, d]
        omega
    apply Finset.mem_image.mpr
    refine ⟨(p.1, d), Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hdhi⟩⟩, hmap⟩
    simpa [I] using hpk
  have hcard : (balancedDyadicActivePairs klo khi slo shi).card ≤ I.card * 5 := by
    calc
      (balancedDyadicActivePairs klo khi slo shi).card ≤ (A.image φ).card := Finset.card_le_card hsub
      _ ≤ A.card := Finset.card_image_le
      _ = I.card * 5 := by simp [A]
  have hcardReal :
      ((balancedDyadicActivePairs klo khi slo shi).card : ℝ) ≤ (I.card : ℝ) * 5 := by
    exact_mod_cast hcard
  change ((balancedDyadicActivePairs klo khi slo shi).card : ℝ) ≤ 5 * (I.card : ℝ)
  nlinarith [hcardReal]

theorem BalancedWindowRoughTask_proof : BalancedWindowRoughTask := by
  intro hc δ C hGeometry hBounds hRough
  obtain ⟨Kp, hKp, hP9⟩ := hRough
  obtain ⟨Kc, CA, cmin, cmax, hKc, hcmin, hcmax, hBoundsEventual⟩ := hBounds
  refine ⟨40 * Kp, by positivity, ?_⟩
  intro κ hκ hκ' jstar hjstar
  have hP9Eventual := hP9 jstar hjstar
  have hBoundsEventual' := hBoundsEventual jstar hjstar
  have hgapEventual : ∀ᶠ x : ℝ in atTop,
      2 * x ^ (1 / 2 - 2 * κ) ≤ x ^ (1 / 2 + 2 * κ) := by
    have hpow := (tendsto_rpow_atTop (show 0 < 4 * κ by positivity)).eventually
      (eventually_ge_atTop (2 : ℝ))
    filter_upwards [hpow, eventually_gt_atTop (1 : ℝ)] with x hpow hx
    have hxpos : 0 < x := by linarith
    have heq : x ^ (1 / 2 + 2 * κ) =
        x ^ (1 / 2 - 2 * κ) * x ^ (4 * κ) := by
      rw [show 1 / 2 + 2 * κ = (1 / 2 - 2 * κ) + 4 * κ by ring,
        Real.rpow_add hxpos]
    calc
      2 * x ^ (1 / 2 - 2 * κ) = x ^ (1 / 2 - 2 * κ) * 2 := by ring
      _ ≤ x ^ (1 / 2 - 2 * κ) * x ^ (4 * κ) :=
        mul_le_mul_of_nonneg_left hpow
          (Real.rpow_nonneg hxpos.le (1 / 2 - 2 * κ))
      _ = x ^ (1 / 2 + 2 * κ) := heq.symm
  have hmarginEventual : ∀ᶠ x : ℝ in atTop,
      2 * x ^ (0.46 : ℝ) ≤ x ^ (1 / 2 - 2 * κ) := by
    have hdelta : 0 < (1 / 2 - 2 * κ) - (0.46 : ℝ) := by
      norm_num
      nlinarith [hκ']
    have hpow := (tendsto_rpow_atTop hdelta).eventually
      (eventually_ge_atTop (2 : ℝ))
    filter_upwards [hpow, eventually_gt_atTop (1 : ℝ)] with x hpow hx
    have hxpos : 0 < x := by linarith
    have heq : x ^ (1 / 2 - 2 * κ) =
        x ^ (0.46 : ℝ) * x ^ ((1 / 2 - 2 * κ) - (0.46 : ℝ)) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    calc
      2 * x ^ (0.46 : ℝ) = x ^ (0.46 : ℝ) * 2 := by ring
      _ ≤ x ^ (0.46 : ℝ) * x ^ ((1 / 2 - 2 * κ) - (0.46 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow
          (Real.rpow_nonneg hxpos.le (0.46 : ℝ))
      _ = x ^ (1 / 2 - 2 * κ) := heq.symm
  filter_upwards [hP9Eventual, hBoundsEventual', hgapEventual,
    hmarginEventual, eventually_ge_atTop (5 : ℝ)] with x hP9x hBoundsx hgapx hmarginx hx5
  rcases hBoundsx with ⟨_, _, _, hWeightNonneg, _, hSupport⟩
  have hSupport' : ∀ u, C.weighted x jstar u ≠ 0 →
      x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x := by
    intro u hu
    rcases hSupport u hu with ⟨hlo, hhi, _⟩
    exact ⟨hlo, hhi⟩
  have hmassNonneg : 0 ≤ C.mass x jstar := by
    unfold CandidateData.mass
    apply Finset.sum_nonneg
    intro u hu
    exact hWeightNonneg u
  have hboxNonneg : 0 ≤ Kp * C.mass x jstar * sieveProduct (Analytic.W x) ^ 2 := by
    positivity
  let klo := Nat.log 2 ⌈x ^ (1 / 2 - 2 * κ)⌉₊
  let khi := Nat.log 2 ⌊x ^ (1 / 2 + 2 * κ)⌋₊
  let slo := Nat.log 2 ⌊x⌋₊
  let shi := Nat.log 2 ⌊5 * x⌋₊
  let I := Finset.Icc klo khi
  let T := balancedDyadicActivePairs klo khi slo shi
  let S := (balancedWindow x κ ×ˢ balancedWindow x κ).filter
    (fun z => roughWindowPairTerm C x jstar z.1 z.2 ≠ 0)
  let g : ℕ × ℕ → ℕ × ℕ := fun z => (Nat.log 2 z.1, Nat.log 2 z.2)
  have hx1 : 1 < x := by linarith
  have hIcount : (I.card : ℝ) ≤ 8 * (κ * Analytic.L x + 1) := by
    dsimp [I, klo, khi]
    exact balanced_dyadic_index_count x κ hx1 hκ hκ' hgapx
  have hsumWidth : shi ≤ slo + 4 := by
    dsimp [shi, slo]
    exact natLog_five_floor_gap x hx5
  have hTcardSmall : (T.card : ℝ) ≤ 5 * (I.card : ℝ) := by
    simpa [T, I] using balancedDyadicActivePairs_card_le klo khi slo shi hsumWidth
  have hTcount : (T.card : ℝ) ≤ 40 * (κ * Analytic.L x + 1) := by
    nlinarith [hTcardSmall, hIcount]
  have hmap : ∀ z ∈ S, g z ∈ T := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzWindow, hterm⟩
    rcases Finset.mem_product.mp hzWindow with ⟨hmWindow, hnWindow⟩
    change z.1 ∈ Finset.Icc _ _ at hmWindow
    change z.2 ∈ Finset.Icc _ _ at hnWindow
    rcases Finset.mem_Icc.mp hmWindow with ⟨hmlo, hmhi⟩
    rcases Finset.mem_Icc.mp hnWindow with ⟨hnlo, hnhi⟩
    rcases roughWindowPairTerm_ne_zero_data C x jstar z.1 z.2 hterm with
      ⟨hodd, _, _, _, hweight⟩
    have hmIndexLo : klo ≤ Nat.log 2 z.1 := by
      dsimp [klo]
      exact Nat.log_mono_right hmlo
    have hmIndexHi : Nat.log 2 z.1 ≤ khi := by
      dsimp [khi]
      exact Nat.log_mono_right hmhi
    have hnIndexLo : klo ≤ Nat.log 2 z.2 := by
      dsimp [klo]
      exact Nat.log_mono_right hnlo
    have hnIndexHi : Nat.log 2 z.2 ≤ khi := by
      dsimp [khi]
      exact Nat.log_mono_right hnhi
    have hodd' : Odd (z.1 * z.2) := hodd
    have hprodpos : 0 < z.1 * z.2 := by
      rcases hodd with ⟨q, hq⟩
      rw [hq]
      omega
    have hmpos : 0 < z.1 := by
      by_contra hm
      have hm0 : z.1 = 0 := by omega
      simp [hm0] at hprodpos
    have hnpos : 0 < z.2 := by
      by_contra hn
      have hn0 : z.2 = 0 := by omega
      simp [hn0] at hprodpos
    have hsum := supported_pair_index_sum_bounds C x jstar z.1 z.2
      (Nat.log 2 z.1) (Nat.log 2 z.2) hx5 hodd' hweight hSupport'
      (mem_nat_dyadicBlock z.1 hmpos) (mem_nat_dyadicBlock z.2 hnpos)
    have hkl : g z ∈ Finset.Icc klo khi ×ˢ Finset.Icc klo khi := by
      dsimp [g]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hmIndexLo, hmIndexHi⟩,
          Finset.mem_Icc.mpr ⟨hnIndexLo, hnIndexHi⟩⟩
    have hsumMem :
        (Nat.log 2 z.1 + Nat.log 2 z.2) ∈ Finset.Icc slo shi := by
      dsimp [slo, shi]
      exact Finset.mem_Icc.mpr hsum
    apply Finset.mem_filter.mpr
    refine ⟨?_, hsumMem⟩
    simpa [T, balancedDyadicActivePairs, g] using hkl
  have hFiberBound : ∀ p ∈ T,
      (∑ z ∈ S.filter (fun z => g z = p), roughWindowPairTerm C x jstar z.1 z.2) ≤
        Kp * C.mass x jstar * sieveProduct (Analytic.W x) ^ 2 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpbox, _⟩
    rcases Finset.mem_product.mp hpbox with ⟨hpk, hpl⟩
    have hMRange := balanced_dyadic_base_range x κ p.1 hx1 hκ hκ' hmarginx hpk
    have hNRange := balanced_dyadic_base_range x κ p.2 hx1 hκ hκ' hmarginx hpl
    let M : ℝ := ((2 ^ p.1 : ℕ) : ℝ)
    let N : ℝ := ((2 ^ p.2 : ℕ) : ℝ)
    have hBoxP9 := hP9x M N hMRange.1 hMRange.2 hNRange.1 hNRange.2
    let F := S.filter (fun z => g z = p)
    let B :=
      (Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊).filter (rough (Analytic.W x)) ×ˢ
        (Finset.Ico ⌈N⌉₊ ⌈2 * N⌉₊).filter (rough (Analytic.W x))
    have hFsub : F ⊆ B := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, hzg⟩
      rcases Finset.mem_filter.mp hzS with ⟨hzWindow, hterm⟩
      rcases roughWindowPairTerm_ne_zero_data C x jstar z.1 z.2 hterm with
        ⟨hodd, _, hrm, hrn, _⟩
      change (Nat.log 2 z.1, Nat.log 2 z.2) = p at hzg
      have hmk : Nat.log 2 z.1 = p.1 := by
        simpa using congrArg (fun q : ℕ × ℕ => q.1) hzg
      have hnk : Nat.log 2 z.2 = p.2 := by
        simpa using congrArg (fun q : ℕ × ℕ => q.2) hzg
      have hprodpos : 0 < z.1 * z.2 := by
        rcases hodd with ⟨q, hq⟩
        rw [hq]
        omega
      have hmpos : 0 < z.1 := by
        by_contra hm
        have hm0 : z.1 = 0 := by omega
        simp [hm0] at hprodpos
      have hnpos : 0 < z.2 := by
        by_contra hn
        have hn0 : z.2 = 0 := by omega
        simp [hn0] at hprodpos
      have hmBlock : z.1 ∈ Finset.Ico (2 ^ p.1) (2 ^ (p.1 + 1)) :=
        (mem_nat_dyadicBlock_iff z.1 p.1 hmpos).2 hmk
      have hnBlock : z.2 ∈ Finset.Ico (2 ^ p.2) (2 ^ (p.2 + 1)) :=
        (mem_nat_dyadicBlock_iff z.2 p.2 hnpos).2 hnk
      have hMBlock : Finset.Ico ⌈M⌉₊ ⌈2 * M⌉₊ =
          Finset.Ico (2 ^ p.1) (2 ^ (p.1 + 1)) := by
        dsimp [M]
        have htop : 2 * ((2 ^ p.1 : ℕ) : ℝ) = ((2 ^ (p.1 + 1) : ℕ) : ℝ) := by
          norm_cast
          rw [pow_succ]
          simp [Nat.mul_comm]
        rw [Nat.ceil_natCast, htop, Nat.ceil_natCast]
      have hNBlock : Finset.Ico ⌈N⌉₊ ⌈2 * N⌉₊ =
          Finset.Ico (2 ^ p.2) (2 ^ (p.2 + 1)) := by
        dsimp [N]
        have htop : 2 * ((2 ^ p.2 : ℕ) : ℝ) = ((2 ^ (p.2 + 1) : ℕ) : ℝ) := by
          norm_cast
          rw [pow_succ]
          simp [Nat.mul_comm]
        rw [Nat.ceil_natCast, htop, Nat.ceil_natCast]
      refine Finset.mem_product.mpr ?_
      exact ⟨Finset.mem_filter.mpr ⟨by simpa [hMBlock] using hmBlock, hrm⟩,
        Finset.mem_filter.mpr ⟨by simpa [hNBlock] using hnBlock, hrn⟩⟩
    have hFiberEq :
        (∑ z ∈ F, roughWindowPairTerm C x jstar z.1 z.2) =
          ∑ z ∈ F, roughPairCore C x jstar z.1 z.2 := by
      apply Finset.sum_congr rfl
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, _⟩
      rcases Finset.mem_filter.mp hzS with ⟨_, hterm⟩
      rcases roughWindowPairTerm_ne_zero_data C x jstar z.1 z.2 hterm with
        ⟨hodd, hgt, hrm, hrn, _⟩
      simp [roughWindowPairTerm, roughPairCore, hodd, hgt, hrm, hrn]
    have hFiberLeBox :
        (∑ z ∈ F, roughPairCore C x jstar z.1 z.2) ≤
          ∑ z ∈ B, roughPairCore C x jstar z.1 z.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hFsub
      intro z hzB hzF
      unfold roughPairCore
      split_ifs with h
      · exact hWeightNonneg _
      · exact le_rfl
    calc
      (∑ z ∈ S.filter (fun z => g z = p), roughWindowPairTerm C x jstar z.1 z.2) =
          ∑ z ∈ F, roughWindowPairTerm C x jstar z.1 z.2 := by rfl
      _ = ∑ z ∈ F, roughPairCore C x jstar z.1 z.2 := hFiberEq
      _ ≤ ∑ z ∈ B, roughPairCore C x jstar z.1 z.2 := hFiberLeBox
      _ = balancedRoughSum C x M N jstar :=
        (balancedRoughSum_eq_pair C x M N jstar).symm
      _ ≤ Kp * C.mass x jstar * sieveProduct (Analytic.W x) ^ 2 := hBoxP9
  have hReindex :
      (∑ z ∈ S, roughWindowPairTerm C x jstar z.1 z.2) =
        ∑ p ∈ T, ∑ z ∈ S.filter (fun z => g z = p),
          roughWindowPairTerm C x jstar z.1 z.2 :=
    (Finset.sum_fiberwise_of_maps_to (g := g) (t := T) hmap
      (fun z => roughWindowPairTerm C x jstar z.1 z.2)).symm
  have hMassEq : balancedRoughWindowMass C x jstar κ =
      ∑ z ∈ S, roughWindowPairTerm C x jstar z.1 z.2 := by
    simpa [S] using balancedRoughWindowMass_eq_nonzero_sum C x jstar κ
  calc
    balancedRoughWindowMass C x jstar κ =
        ∑ z ∈ S, roughWindowPairTerm C x jstar z.1 z.2 := hMassEq
    _ = ∑ p ∈ T, ∑ z ∈ S.filter (fun z => g z = p),
          roughWindowPairTerm C x jstar z.1 z.2 := hReindex
    _ ≤ ∑ p ∈ T, Kp * C.mass x jstar * sieveProduct (Analytic.W x) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact hFiberBound p hp
    _ = (T.card : ℝ) * (Kp * C.mass x jstar * sieveProduct (Analytic.W x) ^ 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 40 * (κ * Analytic.L x + 1) *
          (Kp * C.mass x jstar * sieveProduct (Analytic.W x) ^ 2) :=
        mul_le_mul_of_nonneg_right hTcount hboxNonneg
    _ = (40 * Kp) * (κ * Analytic.L x + 1) * C.mass x jstar *
          sieveProduct (Analytic.W x) ^ 2 := by ring

end Erdos821.S10Brough

end
end

-- Source module Erdos821.S10Prime.Basic
section
/-! Finite-sum bookkeeping for the balanced prime-to-proxy replacements. -/
noncomputable section
open scoped BigOperators ContDiff
open Filter
namespace Erdos821.S10Prime
open Erdos821.Blueprint Erdos821.P10 Erdos821.P7Core
attribute [local instance] Classical.propDecidable

/-- The candidate weight attached to an ordered factor pair. -/
def pairKernel (C : CandidateData) (x : ℝ) (jstar m n : ℕ) : ℝ :=
  if Odd (m * n) ∧ 1 < m * n then C.weighted x jstar ((m * n - 1) / 2) else 0

theorem pairKernel_comm (C : CandidateData) (x : ℝ) (jstar m n : ℕ) :
    pairKernel C x jstar m n = pairKernel C x jstar n m := by
  simp [pairKernel, Nat.mul_comm]

theorem pairKernel_nonneg (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (hw : ∀ u : ℕ, 0 ≤ C.weighted x jstar u) (m n : ℕ) :
    0 ≤ pairKernel C x jstar m n := by
  unfold pairKernel
  split_ifs
  · exact hw _
  · exact le_rfl

/-- A nonzero pair kernel comes from a supported shifted integer. -/
theorem pairKernel_ne_zero {C : CandidateData} {x : ℝ} {jstar m n : ℕ}
    (h : pairKernel C x jstar m n ≠ 0) :
    ∃ u : ℕ, m * n = 2 * u + 1 ∧ C.weighted x jstar u ≠ 0 := by
  unfold pairKernel at h
  by_cases hc : Odd (m * n) ∧ 1 < m * n
  · rw [if_pos hc] at h
    obtain ⟨k, hk⟩ := hc.1
    refine ⟨k, hk, ?_⟩
    have hu : (m * n - 1) / 2 = k := by rw [hk]; omega
    rwa [hu] at h
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- Cut a coefficient to a closed real interval. -/
def cut (lo hi : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi then a n else 0

theorem cut_ne_zero {lo hi : ℝ} {a : ℕ → ℝ} {n : ℕ} (h : cut lo hi a n ≠ 0) :
    lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi := by
  unfold cut at h
  by_contra hn
  rw [if_neg hn] at h
  exact h rfl

theorem cut_sub (lo hi : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    cut lo hi (fun k => a k - b k) n = cut lo hi a n - cut lo hi b n := by
  unfold cut
  split_ifs <;> simp

/-- The pair sum over the full natural range `[1, 2^K)`. -/
def fullPair (C : CandidateData) (x : ℝ) (jstar K : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 (2 ^ K), ∑ n ∈ Finset.Ico 1 (2 ^ K),
    pairKernel C x jstar m n * a m * b n

/-- A natural dyadic box of the pair sum. -/
def pairBox (C : CandidateData) (x : ℝ) (jstar : ℕ) (a b : ℕ → ℝ) (U V : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico U (2 * U), ∑ n ∈ Finset.Ico V (2 * V),
    pairKernel C x jstar m n * a m * b n

/-- A window sum is a cut sum over any natural range `[1, 2^K)` containing it. -/
theorem sum_window_eq (lo hi : ℝ) (K : ℕ) (hlo : 1 ≤ lo) (hhi0 : 0 ≤ hi)
    (hhi : hi < ((2 ^ K : ℕ) : ℝ)) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊, f m =
      ∑ m ∈ Finset.Ico 1 (2 ^ K), cut lo hi f m := by
  unfold cut
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have hlo' : lo ≤ (m : ℝ) := Nat.ceil_le.1 h1
    have hhi' : (m : ℝ) ≤ hi := (Nat.le_floor_iff hhi0).1 h2
    refine ⟨⟨?_, ?_⟩, hlo', hhi'⟩
    · have : (1 : ℝ) ≤ (m : ℝ) := le_trans hlo hlo'
      exact_mod_cast this
    · have : (m : ℝ) < ((2 ^ K : ℕ) : ℝ) := lt_of_le_of_lt hhi' hhi
      exact_mod_cast this
  · rintro ⟨_, hlo', hhi'⟩
    exact ⟨Nat.ceil_le.2 hlo', (Nat.le_floor_iff hhi0).2 hhi'⟩

/-- A double window sum is the full-range pair sum of cut coefficients. -/
theorem windowPair_eq_fullPair (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (lo hi : ℝ) (a b : ℕ → ℝ) (K : ℕ)
    (hlo : 1 ≤ lo) (hhi0 : 0 ≤ hi) (hhi : hi < ((2 ^ K : ℕ) : ℝ)) :
    (∑ m ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊, ∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
      if Odd (m * n) ∧ 1 < m * n then
        C.weighted x jstar ((m * n - 1) / 2) * a m * b n else 0) =
      fullPair C x jstar K (cut lo hi a) (cut lo hi b) := by
  have hterm : ∀ m n : ℕ,
      (if Odd (m * n) ∧ 1 < m * n then
        C.weighted x jstar ((m * n - 1) / 2) * a m * b n else 0) =
        pairKernel C x jstar m n * a m * b n := by
    intro m n
    unfold pairKernel
    split_ifs <;> simp
  simp_rw [hterm]
  have hinner : ∀ m : ℕ,
      (∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊, pairKernel C x jstar m n * a m * b n) =
        ∑ n ∈ Finset.Ico 1 (2 ^ K),
          cut lo hi (fun n => pairKernel C x jstar m n * a m * b n) n :=
    fun m => sum_window_eq lo hi K hlo hhi0 hhi _
  simp_rw [hinner]
  rw [sum_window_eq lo hi K hlo hhi0 hhi]
  unfold fullPair
  apply Finset.sum_congr rfl
  intro m _
  unfold cut
  by_cases hm : lo ≤ (m : ℝ) ∧ (m : ℝ) ≤ hi
  · simp only [if_pos hm]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  · simp only [if_neg hm]
    simp

/-- The frozen balanced pair mass is the full-range pair sum of cut coefficients. -/
theorem balancedPairWindowMass_eq_fullPair (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (κ : ℝ) (a b : ℕ → ℝ) (K : ℕ)
    (hlo : 1 ≤ x ^ (1 / 2 - 2 * κ)) (hhi0 : 0 ≤ x ^ (1 / 2 + 2 * κ))
    (hhi : x ^ (1 / 2 + 2 * κ) < ((2 ^ K : ℕ) : ℝ)) :
    balancedPairWindowMass C x jstar κ a b =
      fullPair C x jstar K (cut (x ^ (1 / 2 - 2 * κ)) (x ^ (1 / 2 + 2 * κ)) a)
        (cut (x ^ (1 / 2 - 2 * κ)) (x ^ (1 / 2 + 2 * κ)) b) := by
  unfold balancedPairWindowMass balancedWindow
  exact windowPair_eq_fullPair C x jstar _ _ a b K hlo hhi0 hhi

/-- The three-term prime-to-proxy decomposition of a product of prime tests. -/
theorem fullPair_decompose (C : CandidateData) (x : ℝ) (jstar K : ℕ)
    (P p d : ℕ → ℝ) (hd : ∀ n, d n = P n - p n) :
    fullPair C x jstar K P P =
      fullPair C x jstar K d P + fullPair C x jstar K p d + fullPair C x jstar K p p := by
  unfold fullPair
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [hd m, hd n]
  ring

/-- Exchanging the factor roles leaves the pair sum unchanged. -/
theorem fullPair_swap (C : CandidateData) (x : ℝ) (jstar K : ℕ) (a b : ℕ → ℝ) :
    fullPair C x jstar K a b = fullPair C x jstar K b a := by
  unfold fullPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  rw [pairKernel_comm]
  ring

/-- A pointwise majorant of nonnegative coefficients bounds the pair sum. -/
theorem fullPair_le_of_majorant (C : CandidateData) (x : ℝ) (jstar K : ℕ)
    (hw : ∀ u : ℕ, 0 ≤ C.weighted x jstar u) (a r : ℕ → ℝ) (c : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ c * r n) :
    fullPair C x jstar K a a ≤ c ^ 2 * fullPair C x jstar K r r := by
  unfold fullPair
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hk := pairKernel_nonneg C x jstar hw m n
  have hmn : a m * a n ≤ (c * r m) * (c * r n) :=
    mul_le_mul (ha m).2 (ha n).2 (ha n).1 (le_trans (ha m).1 (ha m).2)
  have := mul_le_mul_of_nonneg_left hmn hk
  calc pairKernel C x jstar m n * a m * a n
      = pairKernel C x jstar m n * (a m * a n) := by ring
    _ ≤ pairKernel C x jstar m n * ((c * r m) * (c * r n)) := this
    _ = c ^ 2 * (pairKernel C x jstar m n * r m * r n) := by ring

/-- Reindex the full-range pair sum by natural dyadic boxes. -/
theorem fullPair_eq_boxes (C : CandidateData) (x : ℝ) (jstar K : ℕ) (a b : ℕ → ℝ) :
    fullPair C x jstar K a b =
      ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        pairBox C x jstar a b (2 ^ k) (2 ^ l) := by
  unfold fullPair
  rw [sum_nat_pair_dyadic_boxes K (fun m n => pairKernel C x jstar m n * a m * b n)]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  unfold pairBox
  have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hl : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
  rw [hk, hl]

/-- The complex Type II form with real coefficients is the real dyadic box. -/
theorem typeIISum_eq_pairBox (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (a b : ℕ → ℝ) (U V : ℕ) :
    typeIISum C.bands x jstar (U : ℝ) (V : ℝ) C.psi
      (fun n => (a n : ℂ)) (fun n => (b n : ℂ)) =
        ((pairBox C x jstar a b U V : ℝ) : ℂ) := by
  have hceilU : ⌈2 * (U : ℝ)⌉₊ = 2 * U := by
    calc
      ⌈2 * (U : ℝ)⌉₊ = ⌈((2 * U : ℕ) : ℝ)⌉₊ := by congr 1; push_cast; ring
      _ = 2 * U := Nat.ceil_natCast _
  have hceilV : ⌈2 * (V : ℝ)⌉₊ = 2 * V := by
    calc
      ⌈2 * (V : ℝ)⌉₊ = ⌈((2 * V : ℕ) : ℝ)⌉₊ := by congr 1; push_cast; ring
      _ = 2 * V := Nat.ceil_natCast _
  unfold typeIISum pairBox
  rw [Nat.ceil_natCast, Nat.ceil_natCast, hceilU, hceilV]
  push_cast
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  unfold pairKernel CandidateData.weighted
  split_ifs <;> push_cast <;> simp

/-- A nonzero dyadic box contains a supported pair with nonzero coefficients. -/
theorem pairBox_ne_zero {C : CandidateData} {x : ℝ} {jstar : ℕ} {a b : ℕ → ℝ}
    {U V : ℕ} (h : pairBox C x jstar a b U V ≠ 0) :
    ∃ m ∈ Finset.Ico U (2 * U), ∃ n ∈ Finset.Ico V (2 * V),
      pairKernel C x jstar m n ≠ 0 ∧ a m ≠ 0 ∧ b n ≠ 0 := by
  by_contra hnone
  push Not at hnone
  apply h
  unfold pairBox
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  by_cases hk : pairKernel C x jstar m n = 0
  · simp [hk]
  · by_cases ha : a m = 0
    · simp [ha]
    · simp [hnone m hm n hn hk ha]

/-- Factor and product ranges of a supported balanced pair in a dyadic box. -/
theorem box_ranges (x bstar lo hi : ℝ) (m n u U V : ℕ) (hx : 1 ≤ x)
    (hlo : 2 * x ^ bstar ≤ lo) (hhi : hi ≤ x ^ (1 - bstar))
    (hm : lo ≤ (m : ℝ) ∧ (m : ℝ) ≤ hi) (hn : lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi)
    (hmU : m ∈ Finset.Ico U (2 * U)) (hnV : n ∈ Finset.Ico V (2 * V))
    (hprod : m * n = 2 * u + 1) (hu : x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x) :
    x / 8 ≤ (U : ℝ) * (V : ℝ) ∧ (U : ℝ) * (V : ℝ) ≤ 8 * x ∧
      x ^ bstar ≤ (U : ℝ) ∧ (U : ℝ) ≤ x ^ (1 - bstar) ∧
      x ^ bstar ≤ (V : ℝ) ∧ (V : ℝ) ≤ x ^ (1 - bstar) := by
  have hprodR : (m : ℝ) * (n : ℝ) = 2 * (u : ℝ) + 1 := by exact_mod_cast hprod
  rcases Finset.mem_Ico.mp hmU with ⟨hUm, hmU2⟩
  rcases Finset.mem_Ico.mp hnV with ⟨hVn, hnV2⟩
  have hUm' : (U : ℝ) ≤ (m : ℝ) := by exact_mod_cast hUm
  have hVn' : (V : ℝ) ≤ (n : ℝ) := by exact_mod_cast hVn
  have hmU2' : (m : ℝ) < 2 * (U : ℝ) := by exact_mod_cast hmU2
  have hnV2' : (n : ℝ) < 2 * (V : ℝ) := by exact_mod_cast hnV2
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hpow0 : 0 ≤ x ^ bstar := Real.rpow_nonneg (by linarith) _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (m : ℝ) * (n : ℝ) ≤ (2 * (U : ℝ)) * (2 * (V : ℝ)) :=
      mul_le_mul hmU2'.le hnV2'.le hn0 (by linarith)
    nlinarith
  · have h1 : (U : ℝ) * (V : ℝ) ≤ (m : ℝ) * (n : ℝ) := mul_le_mul hUm' hVn' hV0 hm0
    nlinarith
  · linarith
  · linarith
  · linarith
  · linarith

end Erdos821.S10Prime

end
end

-- Source module Erdos821.S10Prime.Proof
section
/-! Two Type II prime-to-proxy replacements in the balanced window (paper §6,
balanced composites). The first prime indicator is replaced using Type II with
the proxy discrepancy; the second is replaced by Type II with the factor roles
exchanged, the remaining coefficient being a proxy bounded by one. The product
of the two proxies is bounded by the uniform density constant of
`ProxyDensities`, which is fixed before κ. -/
noncomputable section
open scoped BigOperators ContDiff
open Filter
namespace Erdos821.S10Prime
open Erdos821.Blueprint Erdos821.P10 Erdos821.P7Core
attribute [local instance] Classical.propDecidable

theorem proxyConstant_prime_nonneg (x S : ℝ) (m : ℕ) :
    0 ≤ proxyConstant .prime x S m := by
  unfold proxyConstant
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro n _
    by_cases hn : n.Prime <;> simp [test, hn]
  · exact Nat.cast_nonneg _

/-- One dyadic box of a prime-minus-proxy error term, at a fixed large `x`. -/
theorem error_box_bound (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (κ S B Kt Dsave bstar lo hi : ℝ)
    (hx : 1 ≤ x) (hL : 1 ≤ Analytic.L x) (hKt : 0 < Kt)
    (hSupport : ∀ u : ℕ, C.weighted x jstar u ≠ 0 → x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x)
    (hlohi : lo ≤ hi) (hlo : 2 * x ^ bstar ≤ lo) (hhi : hi ≤ x ^ (1 - bstar))
    (hlo4 : x ^ ((1 : ℝ) / 4) ≤ lo) (hhi4 : hi ≤ x ^ (1 - (1 : ℝ) / 4))
    (hW : Analytic.W x < lo)
    (hTypeII : ∀ (U V : ℝ) (a b : ℕ → ℂ),
      x / 8 ≤ U * V → U * V ≤ 8 * x →
      x ^ bstar ≤ U → U ≤ x ^ (1 - bstar) →
      x ^ bstar ≤ V → V ≤ x ^ (1 - bstar) →
      (∀ n, ‖a n‖ ≤ Analytic.L x ^ (1 : ℝ) ∧ ‖b n‖ ≤ Analytic.L x ^ (1 : ℝ)) →
      (∀ n, a n ≠ 0 → Analytic.rough (Analytic.W x) n) →
      Analytic.discrepancy x B (restricted U a) →
      ‖typeIISum C.bands x jstar U V C.psi a b‖ ≤ Kt * x * Analytic.L x ^ (-Dsave))
    (hProxy : ∀ (I : FactorTest) (lo hi : ℝ), TestAllowed 1 κ I →
      x ^ ((1 : ℝ) / 4) ≤ lo → lo ≤ hi → hi ≤ x ^ (1 - (1 : ℝ) / 4) →
      Analytic.discrepancy x B (proxyDifference I x S lo hi) ∧
      (∀ n : ℕ, lo ≤ (n : ℝ) → (n : ℝ) ≤ hi →
        0 < proxyDenominator x S n ∧ 0 ≤ proxy I x S n ∧ proxy I x S n ≤ 1))
    (b : ℕ → ℝ) (hb1 : ∀ n, |b n| ≤ 1)
    (hbsupp : ∀ n, b n ≠ 0 → lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi) (U V : ℕ) :
    |pairBox C x jstar (cut lo hi (fun n => test .prime x n - proxy .prime x S n)) b U V| ≤
      Kt * x * Analytic.L x ^ (-Dsave) := by
  set d := cut lo hi (fun n => test .prime x n - proxy .prime x S n) with hd
  have hE0 : 0 ≤ Kt * x * Analytic.L x ^ (-Dsave) :=
    mul_nonneg (mul_nonneg hKt.le (by linarith)) (Real.rpow_nonneg (by linarith) _)
  by_cases hz : pairBox C x jstar d b U V = 0
  · rw [hz, abs_zero]
    exact hE0
  obtain ⟨m, hm, n, hn, hk, ha, hb⟩ := pairBox_ne_zero hz
  have hmw := cut_ne_zero ha
  have hnw := hbsupp n hb
  obtain ⟨u, hprod, hwu⟩ := pairKernel_ne_zero hk
  have hsu := hSupport u hwu
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    box_ranges x bstar lo hi m n u U V hx hlo hhi hmw hnw hm hn hprod hsu
  have hPw := (hProxy .prime lo hi trivial hlo4 hlohi hhi4).2
  have hd1 : ∀ k, |d k| ≤ 1 := by
    intro k
    simp only [hd, cut]
    split_ifs with hk'
    · obtain ⟨_, hp0, hp1⟩ := hPw k hk'.1 hk'.2
      have ht : 0 ≤ test .prime x k ∧ test .prime x k ≤ 1 := by
        by_cases hpk : k.Prime <;> simp [test, hpk]
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · simp
  have hdrough : ∀ k, ((d k : ℝ) : ℂ) ≠ 0 → Analytic.rough (Analytic.W x) k := by
    intro k hk'
    have hk'' : d k ≠ 0 := by exact_mod_cast hk'
    have hkw := cut_ne_zero hk''
    simp only [hd, cut, if_pos hkw] at hk''
    by_cases hpk : k.Prime
    · refine ⟨hpk.pos, ?_⟩
      intro q hq hqk
      have hqk' : q = k := (Nat.prime_dvd_prime_iff_eq hq hpk).1 hqk
      rw [hqk']
      linarith [hkw.1]
    · have htest : test .prime x k = 0 := by simp [test, hpk]
      rw [htest] at hk''
      unfold proxy at hk''
      by_contra hr
      rw [if_neg hr] at hk''
      exact hk'' (by ring)
  rcases Finset.mem_Ico.mp hm with ⟨hUm, hm2U⟩
  have hU1 : 1 ≤ U := by omega
  set lo' := max (U : ℝ) lo with hlo'
  set hi' := min ((2 * U - 1 : ℕ) : ℝ) hi with hhi'
  have hcastlt : ∀ k : ℕ, (k : ℝ) < 2 * (U : ℝ) ↔ (k : ℝ) ≤ ((2 * U - 1 : ℕ) : ℝ) := by
    intro k
    constructor
    · intro hlt
      have : k < 2 * U := by exact_mod_cast hlt
      have : k ≤ 2 * U - 1 := by omega
      exact_mod_cast this
    · intro hle
      have : k ≤ 2 * U - 1 := by exact_mod_cast hle
      have : k < 2 * U := by omega
      exact_mod_cast this
  have hrestr : restricted (U : ℝ) (fun k => ((d k : ℝ) : ℂ)) =
      proxyDifference .prime x S lo' hi' := by
    funext k
    simp only [restricted, proxyDifference, hd, cut]
    by_cases hc : lo' ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi'
    · have hc1 := max_le_iff.mp hc.1
      have hc2 := le_min_iff.mp hc.2
      have hk1 : (U : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) < 2 * (U : ℝ) :=
        ⟨hc1.1, (hcastlt k).2 hc2.1⟩
      have hk2 : lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi := ⟨hc1.2, hc2.2⟩
      rw [if_pos hk1, if_pos hk2, if_pos hc]
    · rw [if_neg hc]
      by_cases hk1 : (U : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) < 2 * (U : ℝ)
      · have hk2 : ¬ (lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi) := by
          intro hk2
          exact hc ⟨max_le hk1.1 hk2.1, le_min ((hcastlt k).1 hk1.2) hk2.2⟩
        rw [if_pos hk1, if_neg hk2]
        simp
      · rw [if_neg hk1]
  have hmle : (m : ℝ) ≤ ((2 * U - 1 : ℕ) : ℝ) :=
    (hcastlt m).1 (by exact_mod_cast hm2U)
  have hlo'hi' : lo' ≤ hi' :=
    le_trans (max_le (by exact_mod_cast hUm) hmw.1) (le_min hmle hmw.2)
  have hdisc := (hProxy .prime lo' hi' trivial (le_trans hlo4 (le_max_right _ _))
    hlo'hi' (le_trans (min_le_right _ _) hhi4)).1
  have hcoeff : ∀ k, ‖((d k : ℝ) : ℂ)‖ ≤ Analytic.L x ^ (1 : ℝ) ∧
      ‖((b k : ℝ) : ℂ)‖ ≤ Analytic.L x ^ (1 : ℝ) := by
    intro k
    rw [Real.rpow_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact ⟨(hd1 k).trans hL, (hb1 k).trans hL⟩
  have hT := hTypeII (U : ℝ) (V : ℝ) (fun k => ((d k : ℝ) : ℂ)) (fun k => ((b k : ℝ) : ℂ))
    h1 h2 h3 h4 h5 h6 hcoeff hdrough (by rw [hrestr]; exact hdisc)
  rw [typeIISum_eq_pairBox, Complex.norm_real, Real.norm_eq_abs] at hT
  exact hT

/-- Summing the box bound over the `K²` natural dyadic boxes. -/
theorem fullPair_abs_le_boxes (C : CandidateData) (x : ℝ) (jstar K : ℕ)
    (a b : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hbox : ∀ U V : ℕ, |pairBox C x jstar a b U V| ≤ E) :
    |fullPair C x jstar K a b| ≤ (K : ℝ) * ((K : ℝ) * E) := by
  rw [fullPair_eq_boxes]
  have h := abs_sum_le_card_mul_bound (Finset.range K)
    (fun k => ∑ l ∈ Finset.range K, pairBox C x jstar a b (2 ^ k) (2 ^ l))
    ((K : ℝ) * E) (mul_nonneg (Nat.cast_nonneg _) hE) (by
      intro k _
      have h' := abs_sum_le_card_mul_bound (Finset.range K)
        (fun l => pairBox C x jstar a b (2 ^ k) (2 ^ l)) E hE
        (fun l _ => hbox _ _)
      simpa using h')
  simpa using h

/-- Absorb the `2K²` Type II boxes into `ε·mass/L`. -/
theorem absorb_boxes (K : ℕ) (L x Kt CA Dsave ε mass : ℝ) (hL1 : 1 ≤ L) (hx : 0 < x)
    (hKt : 0 < Kt) (hε : 0 < ε) (hLbig : 72 * Kt / ε ≤ L)
    (hKL : (K : ℝ) ≤ (3 / Real.log 2) * L + 1) (hD : CA + 4 ≤ Dsave)
    (hmass : x * L ^ (-CA) ≤ mass) :
    (K : ℝ) * ((K : ℝ) * (Kt * x * L ^ (-Dsave))) +
        (K : ℝ) * ((K : ℝ) * (Kt * x * L ^ (-Dsave))) ≤ ε * mass / L := by
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := hLpos.ne'
  have hlog2 : (3 : ℝ) / Real.log 2 ≤ 5 := by
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith [Real.log_two_gt_d9]
  have hK6 : (K : ℝ) ≤ 6 * L := by
    have := mul_le_mul_of_nonneg_right hlog2 hLpos.le
    linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set E := Kt * x * L ^ (-Dsave) with hE
  have hE0 : 0 ≤ E := mul_nonneg (mul_nonneg hKt.le hx.le) (Real.rpow_nonneg hLpos.le _)
  have hKK : (K : ℝ) * (K : ℝ) ≤ 36 * L ^ 2 := by
    have := mul_le_mul hK6 hK6 hK0 (by linarith)
    nlinarith
  have step1 : (K : ℝ) * ((K : ℝ) * E) + (K : ℝ) * ((K : ℝ) * E) ≤ 72 * (L ^ 2 * E) := by
    have := mul_le_mul_of_nonneg_right hKK hE0
    nlinarith
  have hrp : L ^ (-Dsave) ≤ L ^ (-CA) * (L ^ (4 : ℕ))⁻¹ := by
    have h4 : L ^ (-CA - 4) = L ^ (-CA) * (L ^ (4 : ℕ))⁻¹ := by
      rw [Real.rpow_sub hLpos, div_eq_mul_inv,
        show L ^ (4 : ℝ) = L ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast L 4]
    rw [← h4]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hA0 : 0 ≤ x * L ^ (-CA) := mul_nonneg hx.le (Real.rpow_nonneg hLpos.le _)
  have step2 : L ^ 2 * E ≤ Kt * mass / L ^ 2 := by
    have h1 : L ^ 2 * E ≤ L ^ 2 * (Kt * x * (L ^ (-CA) * (L ^ (4 : ℕ))⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hrp (mul_nonneg hKt.le hx.le)
    have h2 : L ^ 2 * (Kt * x * (L ^ (-CA) * (L ^ (4 : ℕ))⁻¹)) =
        Kt * (x * L ^ (-CA)) / L ^ 2 := by
      have hL2 : L ^ 2 * (L ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hLne)
      have hL4 : (L ^ (4 : ℕ))⁻¹ = (L ^ 2)⁻¹ * (L ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
      rw [hL4, div_eq_mul_inv]
      linear_combination (Kt * x * L ^ (-CA) * (L ^ 2)⁻¹) * hL2
    have h3 : Kt * (x * L ^ (-CA)) / L ^ 2 ≤ Kt * mass / L ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hmass hKt.le
    linarith
  have hmass0 : 0 ≤ mass := le_trans hA0 hmass
  have step3 : 72 * (Kt * mass / L ^ 2) ≤ ε * mass / L := by
    have hKtL : 72 * Kt ≤ ε * L := by
      rw [div_le_iff₀ hε] at hLbig
      linarith
    have : 72 * (Kt * mass / L ^ 2) = (72 * Kt) * mass / L / L := by
      ring
    rw [this]
    have h' : (72 * Kt) * mass / L ≤ (ε * L) * mass / L := by
      apply div_le_div_of_nonneg_right _ hLpos.le
      exact mul_le_mul_of_nonneg_right hKtL hmass0
    have h'' : (ε * L) * mass / L = ε * mass := by
      rw [mul_comm ε L, mul_assoc, mul_div_cancel_left₀ _ hLne]
    calc (72 * Kt) * mass / L / L ≤ (ε * L) * mass / L / L :=
          div_le_div_of_nonneg_right h' hLpos.le
      _ = ε * mass / L := by rw [h'']
  linarith

theorem BalancedWindowPrimeTask_proof : BalancedWindowPrimeTask := by
  intro hc hII hp δ C hGeom hBounds
  obtain ⟨Kd, hKd, hdens⟩ := hp.densities.1
  refine ⟨Kd ^ 2, by positivity, ?_⟩
  intro κ bstar hκ hκ' hbstar hbstar' jstar hj hslot ε hε
  obtain ⟨hValid, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPsi, hSupp, -, -⟩ :=
    hGeom
  obtain ⟨Kc, CA, cmin, cmax, -, -, -, hB⟩ := hBounds
  set Dsave : ℝ := max CA 0 + 4 with hDsave
  have hDsave0 : 0 < Dsave := by have := le_max_right CA 0; linarith
  have hDCA : CA + 4 ≤ Dsave := by have := le_max_left CA 0; linarith
  obtain ⟨B, Kt, hB0, hKt, hTII⟩ :=
    hII C.bands hValid Dsave bstar 1 hDsave0 hbstar one_pos jstar hslot C.psi hPsi hSupp
  set S : ℝ := 2 * B + 4 with hS
  have hPD := hp.discrepancy 1 κ B one_pos hκ hκ' hB0 S (by linarith)
  have hD := hdens κ S hκ hκ' (by linarith)
  have hLev : ∀ᶠ x : ℝ in atTop, max 1 (72 * Kt / ε) ≤ Analytic.L x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have hWev := eventually_W_le_rpow (1 / 4 : ℝ) (by norm_num)
  have hgap : 0 < 1 / 2 - 2 * κ - bstar := by linarith
  have hSlack : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (1 / 2 - 2 * κ - bstar) :=
    (tendsto_rpow_atTop hgap).eventually_ge_atTop 2
  filter_upwards [hTII, hPD, hD, hB jstar hj, eventually_ge_atTop (3 : ℝ), hLev, hWev,
    hSlack] with x hTx hPx hDx hBx hx3 hLx hWx hSlx
  obtain ⟨hmass, -, -, hw0, -, hsupp⟩ := hBx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hL1 : 1 ≤ Analytic.L x := le_trans (le_max_left _ _) hLx
  set lo := x ^ (1 / 2 - 2 * κ) with hlo_def
  set hi := x ^ (1 / 2 + 2 * κ) with hhi_def
  have hlo1 : 1 ≤ lo := Real.one_le_rpow hx1 (by linarith)
  have hlohi : lo ≤ hi := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hlo2 : 2 * x ^ bstar ≤ lo := by
    have hsplit : lo = x ^ bstar * x ^ (1 / 2 - 2 * κ - bstar) := by
      rw [hlo_def, ← Real.rpow_add hxpos]
      congr 1
      ring
    rw [hsplit]
    have := Real.rpow_nonneg hxpos.le bstar
    nlinarith
  have hhi1 : hi ≤ x ^ (1 - bstar) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hlo4 : x ^ ((1 : ℝ) / 4) ≤ lo := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hhi4 : hi ≤ x ^ (1 - (1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hWlo : Analytic.W x < lo :=
    lt_of_le_of_lt hWx (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith))
  obtain ⟨K, hK5, hKL⟩ := exists_logarithmic_dyadic_cutoff x hx3
  have hhix : hi ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show 1 / 2 + 2 * κ ≤ (1 : ℝ) by linarith)
    rwa [Real.rpow_one] at h
  have hhiK : hi < ((2 ^ K : ℕ) : ℝ) := by linarith
  have hhi0 : 0 ≤ hi := by linarith
  set P := cut lo hi (test .prime x) with hP
  set p := cut lo hi (proxy .prime x S) with hp_def
  set d := cut lo hi (fun n => test .prime x n - proxy .prime x S n) with hd
  set R := cut lo hi (fun m => if Analytic.rough (Analytic.W x) m then (1 : ℝ) else 0) with hR
  have hprime : balancedPrimeWindowMass C x jstar κ = fullPair C x jstar K P P :=
    balancedPairWindowMass_eq_fullPair C x jstar κ _ _ K hlo1 hhi0 hhiK
  have hrough : balancedRoughWindowMass C x jstar κ = fullPair C x jstar K R R :=
    balancedPairWindowMass_eq_fullPair C x jstar κ _ _ K hlo1 hhi0 hhiK
  have hdec := fullPair_decompose C x jstar K P p d
    (fun n => cut_sub lo hi (test .prime x) (proxy .prime x S) n)
  have hPw := (hPx .prime lo hi trivial hlo4 hlohi hhi4).2
  have hSupport : ∀ u : ℕ, C.weighted x jstar u ≠ 0 → x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x :=
    fun u hu => ⟨(hsupp u hu).1, (hsupp u hu).2.1⟩
  have hE0 : 0 ≤ Kt * x * Analytic.L x ^ (-Dsave) :=
    mul_nonneg (mul_nonneg hKt.le hxpos.le) (Real.rpow_nonneg (by linarith) _)
  have hbox := error_box_bound C x jstar κ S B Kt Dsave bstar lo hi hx1 hL1 hKt hSupport
    hlohi hlo2 hhi1 hlo4 hhi4 hWlo hTx hPx
  have hP1 : ∀ n, |P n| ≤ 1 := by
    intro n
    simp only [hP, cut]
    split_ifs
    · by_cases hpn : n.Prime <;> simp [test, hpn]
    · simp
  have hp1 : ∀ n, |p n| ≤ 1 := by
    intro n
    simp only [hp_def, cut]
    split_ifs with hn
    · obtain ⟨_, h0, h1⟩ := hPw n hn.1 hn.2
      rw [abs_le]
      constructor <;> linarith
    · simp
  have hE1 : |fullPair C x jstar K d P| ≤ (K : ℝ) * ((K : ℝ) * (Kt * x * Analytic.L x ^ (-Dsave))) :=
    fullPair_abs_le_boxes C x jstar K d P _ hE0 (hbox P hP1 (fun n h => cut_ne_zero h))
  have hE2 : |fullPair C x jstar K p d| ≤ (K : ℝ) * ((K : ℝ) * (Kt * x * Analytic.L x ^ (-Dsave))) := by
    rw [fullPair_swap]
    exact fullPair_abs_le_boxes C x jstar K d p _ hE0 (hbox p hp1 (fun n h => cut_ne_zero h))
  set c := Kd / (Analytic.L x * sieveProduct (Analytic.W x)) with hc_def
  have hmaj : ∀ n, 0 ≤ p n ∧ p n ≤ c * R n := by
    intro n
    simp only [hp_def, hR, cut]
    by_cases hw : lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi
    · simp only [if_pos hw]
      unfold proxy
      by_cases hr : Analytic.rough (Analytic.W x) n
      · simp only [if_pos hr, mul_one]
        exact ⟨proxyConstant_prime_nonneg x S n, hDx n hw.1 hw.2⟩
      · simp [hr]
    · simp [hw]
  have hM := fullPair_le_of_majorant C x jstar K hw0 p R c hmaj
  have hc2 : c ^ 2 = Kd ^ 2 / (Analytic.L x ^ 2 * sieveProduct (Analytic.W x) ^ 2) := by
    rw [hc_def, div_pow, mul_pow]
  have habs := absorb_boxes K (Analytic.L x) x Kt CA Dsave ε (C.mass x jstar) hL1 hxpos hKt hε
    (le_trans (le_max_right _ _) hLx) hKL hDCA hmass
  rw [hprime, hrough, hdec, ← hc2]
  have h1 := abs_le.mp hE1
  have h2 := abs_le.mp hE2
  linarith

end Erdos821.S10Prime

namespace Erdos821.P7Core

/-- Export of the balanced prime-replacement task in the task's namespace. -/
theorem BalancedWindowPrimeTask_proof : BalancedWindowPrimeTask :=
  Erdos821.S10Prime.BalancedWindowPrimeTask_proof

end Erdos821.P7Core

end
end
