module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import XU012
public import XU045
public import XUCommon

@[expose] public section

-- Source module Erdos821.P10.UnbalancedMesh
section
/-! Finite exponent-mesh aggregation for the unbalanced P10 contribution. -/

noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P10
open Erdos821.Blueprint Erdos821.P7Core
attribute [local instance] Classical.propDecidable

theorem densityMeshPoint_bounds (b κ : ℝ) (N i : ℕ)
    (hb : 0 < b) (hκ : 0 < κ) (hκsmall : κ < 1 / 50)
    (hbκ : b < κ) (hN : 0 < N) (hi : i ≤ N) :
    b ≤ densityMeshPoint b κ N i ∧
      densityMeshPoint b κ N i ≤ (1 / 2 : ℝ) - κ := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hiR : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
  have hratio0 : 0 ≤ (i : ℝ) / (N : ℝ) :=
    div_nonneg (by positivity) hNR.le
  have hratio1 : (i : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hNR]
    simpa using hiR
  have hcoef : 0 ≤ (1 / 2 : ℝ) - κ - b := by
    nlinarith [hκsmall, hbκ]
  constructor
  · dsimp [densityMeshPoint]
    nlinarith [mul_nonneg hcoef hratio0]
  · dsimp [densityMeshPoint]
    have hmul := mul_le_mul_of_nonneg_left hratio1 hcoef
    nlinarith

theorem densityMeshPoint_strict_mono (b κ : ℝ) (N i : ℕ)
    (hb : 0 < b) (hκ : 0 < κ) (hκsmall : κ < 1 / 50)
    (hbκ : b < κ) (hN : 0 < N) :
    densityMeshPoint b κ N i < densityMeshPoint b κ N (i + 1) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcoef : 0 < (1 / 2 : ℝ) - κ - b := by
    nlinarith [hκsmall, hbκ]
  have hstep :
      densityMeshPoint b κ N (i + 1) - densityMeshPoint b κ N i =
        ((1 / 2 : ℝ) - κ - b) / (N : ℝ) := by
    dsimp [densityMeshPoint]
    push_cast
    ring
  have hpositive : 0 < ((1 / 2 : ℝ) - κ - b) / (N : ℝ) :=
    div_pos hcoef hNR
  linarith

theorem one_le_roughDensity_one (b : ℝ) (hb : 0 < b) :
    1 ≤ roughDensity b 1 := by
  have hterm (l : ℕ) : 0 ≤ densityTerm b 1 l := by
    unfold densityTerm
    apply MeasureTheory.integral_nonneg
    intro t
    change 0 ≤ if (∀ i, b ≤ t i) ∧ (∑ i, t i) ≤ 1 - b then
      (1 - ∑ i, t i)⁻¹ * ∏ i, (t i)⁻¹ else 0
    by_cases hdom : (∀ i, b ≤ t i) ∧ (∑ i, t i) ≤ 1 - b
    · have hden : 0 < 1 - ∑ i, t i := by linarith [hdom.2]
      have ht : ∀ i, 0 < t i := fun i => lt_of_lt_of_le hb (hdom.1 i)
      simp [hdom]
      have hprod : 0 < ∏ i, t i := by
        apply Finset.prod_pos
        intro i hi
        exact ht i
      positivity
    · simp [hdom]
  have hsum : 0 ≤
      ∑ l ∈ Finset.Icc 2 ⌊(1 : ℝ) / b⌋₊,
        densityTerm b 1 l / (l.factorial : ℝ) := by
    apply Finset.sum_nonneg
    intro l hl
    exact div_nonneg (hterm l) (by positivity)
  unfold roughDensity
  simp only [inv_one]
  linarith

set_option maxHeartbeats 5000000 in
theorem UnbalancedMeshTask_proof : UnbalancedMeshTask := by
  intro hc hs hII hp δ C hGeometry hBounds hTypeI
  intro b κ ε hb hbκ hκ hκsmall hε jstar hjstar hslot
  classical
  rcases hGeometry with
    ⟨hValid, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hPsi, hPsiSupport, _, _⟩
  have hBoundsFull : C.Bounds δ := hBounds
  rcases hBounds with ⟨Kcand, CA, cmin, cmax, hKcand, hcmin, hcmax, hBound⟩
  have hSingular : 0 < singularSeries := hp.products.1
  let R : ℝ := roughDensity b 1 - 1
  have hR : 0 ≤ R := by
    dsimp [R]
    have h := one_le_roughDensity_one b hb
    linarith
  let meshErr : ℝ := ε / 8
  have hMeshErr : 0 < meshErr := by dsimp [meshErr]; positivity
  let top : ℝ := (1 / 2 : ℝ) - κ
  have htopPos : 0 < top := by
    dsimp [top]
    linarith [hκsmall]
  have hbtop : b < top := by
    dsimp [top]
    nlinarith [hκsmall, hbκ]
  let logRange : ℝ := Real.log (top / b)
  have hlogRange : 0 < logRange := by
    dsimp [logRange]
    apply Real.log_pos
    exact (one_lt_div hb).2 hbtop
  let etaDensity : ℝ := meshErr / (2 * (logRange + 1))
  have hEtaDensity : 0 < etaDensity := by
    dsimp [etaDensity]
    positivity
  obtain ⟨N, hN, hDensitySupNonneg, hMeshRaw⟩ :=
    density_mesh_integral_bound hp b κ meshErr hb hκ hκsmall hbκ hMeshErr
  have hMesh :
      (∑ i ∈ Finset.range N,
        (densityMeshSup b κ N i + etaDensity) *
          Real.log (densityMeshPoint b κ N (i + 1) /
            densityMeshPoint b κ N i)) ≤ R + meshErr := by
    simpa [R, etaDensity, logRange, top, meshErr] using hMeshRaw
  let densityMass : ℝ :=
    ∑ i ∈ Finset.range N, (densityMeshSup b κ N i + etaDensity)
  have hDensityMassNonneg : 0 ≤ densityMass := by
    dsimp [densityMass]
    apply Finset.sum_nonneg
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hDi := hDensitySupNonneg i hi'
    linarith
  let etaRecip : ℝ := meshErr / (densityMass + 1)
  have hEtaRecip : 0 < etaRecip := by
    dsimp [etaRecip]
    positivity
  have hEtaRecipMass : etaRecip * densityMass ≤ meshErr := by
    have hden : 0 < densityMass + 1 := by linarith
    have hfrac : densityMass / (densityMass + 1) ≤ 1 :=
      (div_le_one hden).2 (by linarith)
    calc
      etaRecip * densityMass =
          meshErr * (densityMass / (densityMass + 1)) := by
            dsimp [etaRecip]
            field_simp [ne_of_gt hden]
            <;> ring
      _ ≤ meshErr * 1 :=
        mul_le_mul_of_nonneg_left hfrac hMeshErr.le
      _ = meshErr := by ring
  let T : ℝ :=
    ∑ i ∈ Finset.range N,
      (densityMeshSup b κ N i + etaDensity) *
        (Real.log (densityMeshPoint b κ N (i + 1) /
          densityMeshPoint b κ N i) + etaRecip)
  have hTnonneg : 0 ≤ T := by
    dsimp [T]
    apply Finset.sum_nonneg
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hDi := hDensitySupNonneg i hi'
    have hleft := densityMeshPoint_bounds b κ N i hb hκ hκsmall hbκ hN
      (Nat.le_of_lt hi')
    have hright := densityMeshPoint_bounds b κ N (i + 1) hb hκ hκsmall
      hbκ hN (by omega)
    have hstrict := densityMeshPoint_strict_mono b κ N i hb hκ hκsmall
      hbκ hN
    have hleftPos : 0 < densityMeshPoint b κ N i :=
      lt_of_lt_of_le hb hleft.1
    have hlog : 0 < Real.log
        (densityMeshPoint b κ N (i + 1) / densityMeshPoint b κ N i) := by
      apply Real.log_pos
      exact (one_lt_div hleftPos).2 hstrict
    have hA : 0 ≤ densityMeshSup b κ N i + etaDensity := by linarith
    have hB : 0 ≤ Real.log
        (densityMeshPoint b κ N (i + 1) / densityMeshPoint b κ N i) +
          etaRecip := by linarith
    exact mul_nonneg hA hB
  have hTeq :
      T =
        (∑ i ∈ Finset.range N,
          (densityMeshSup b κ N i + etaDensity) *
            Real.log (densityMeshPoint b κ N (i + 1) /
              densityMeshPoint b κ N i)) + etaRecip * densityMass := by
    dsimp [T, densityMass]
    calc
      _ = ∑ i ∈ Finset.range N,
            ((densityMeshSup b κ N i + etaDensity) *
                Real.log (densityMeshPoint b κ N (i + 1) /
                  densityMeshPoint b κ N i) +
              (densityMeshSup b κ N i + etaDensity) * etaRecip) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
      _ = _ := by
        rw [Finset.sum_add_distrib]
        rw [← Finset.sum_mul]
        ring
  have hTbound : T ≤ R + 2 * meshErr := by
    rw [hTeq]
    linarith [hMesh, hEtaRecipMass]
  have hTdenom : T ≤ R + 2 * meshErr + 1 := by linarith
  have hSieveErrDenom : 0 < R + 3 * meshErr + 1 := by
    linarith [hR, hMeshErr]
  let etaRatio : ℝ :=
    singularSeries * meshErr / (R + 2 * meshErr + 1)
  have hEtaRatio : 0 < etaRatio := by
    dsimp [etaRatio]
    positivity
  have hEtaRatioT : etaRatio * T ≤ singularSeries * meshErr := by
    have hden : 0 < R + 2 * meshErr + 1 := by
      linarith [hR, hMeshErr]
    have hfrac : T / (R + 2 * meshErr + 1) ≤ 1 :=
      (div_le_one hden).2 hTdenom
    calc
      etaRatio * T =
          singularSeries * meshErr *
            (T / (R + 2 * meshErr + 1)) := by
              dsimp [etaRatio]
              field_simp [ne_of_gt hden]
              <;> ring
      _ ≤ singularSeries * meshErr * 1 :=
        mul_le_mul_of_nonneg_left hfrac
          (mul_nonneg hSingular.le hMeshErr.le)
      _ = singularSeries * meshErr := by ring
  have hBaseCoeff :
      (singularSeries + etaRatio) * T ≤
        singularSeries * (R + 3 * meshErr) := by
    calc
      (singularSeries + etaRatio) * T =
          singularSeries * T + etaRatio * T := by ring
      _ ≤ singularSeries * (R + 2 * meshErr) +
          singularSeries * meshErr := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hTbound hSingular.le)
              hEtaRatioT
      _ = singularSeries * (R + 3 * meshErr) := by ring
  let bstar : ℝ := b / 3
  have hbstar : 0 < bstar := by dsimp [bstar]; positivity
  have hbstarSmall : bstar < 1 / 2 := by
    dsimp [bstar]
    nlinarith [hbκ, hκsmall]
  have hbstarEq : b = 3 * bstar := by dsimp [bstar]; ring
  have hslot' :
      C.bands.c₂ * C.bands.s' / C.bands.ratio ^ jstar < bstar / 4 := by
    calc
      C.bands.c₂ * C.bands.s' / C.bands.ratio ^ jstar < b / 12 := hslot
      _ = bstar / 4 := by dsimp [bstar]; ring
  let etaBin : ℝ := singularSeries * meshErr / (N : ℝ)
  have hEtaBin : 0 < etaBin := by
    dsimp [etaBin]
    exact div_pos (mul_pos hSingular hMeshErr) (by exact_mod_cast hN)
  let theta : ℝ := (1 / 2 : ℝ) - κ / 2
  have htheta : theta < 1 / 2 := by dsimp [theta]; linarith
  let gamma (i : ℕ) : ℝ := densityMeshPoint b κ N i
  let gammaNext (i : ℕ) : ℝ := densityMeshPoint b κ N (i + 1)
  have hBinParams (i : ℕ) (hi : i < N) :
      ∃ B KII : ℝ, 0 < B ∧ 0 < KII ∧
        ∀ S : ℝ, 2 * B + 3 < S →
          ∃ Kblock : ℝ, 0 < Kblock ∧ ∃ h₀ : ℕ,
            ∀ h : ℕ, h₀ ≤ h → Even h →
              ∀ᶠ x : ℝ in atTop,
                (∑ z ∈ ((Finset.Icc 1 ⌊2 * x⌋₊ ×ˢ
                    primeExponentBin (gamma i) (gammaNext i) x).filter
                      (fun z => z.2 ∣ 2 * z.1 + 1)),
                  C.weighted x jstar z.1 *
                    test (.rough (gamma i)) x
                      ((2 * z.1 + 1) / z.2)) ≤
                  (1 + Kblock * Real.exp (-(h : ℝ))) *
                      C.mass x jstar / Analytic.L x *
                        (roughBinDensitySup (gamma i) (gammaNext i) +
                          etaDensity) *
                        (singularSeries + etaRatio) *
                          (Real.log (gammaNext i / gamma i) + etaRecip) +
                    etaBin * C.mass x jstar / Analytic.L x := by
    have hleft := densityMeshPoint_bounds b κ N i hb hκ hκsmall hbκ hN
      (Nat.le_of_lt hi)
    have hright := densityMeshPoint_bounds b κ N (i + 1) hb hκ hκsmall
      hbκ hN (by omega)
    have hgamma : b ≤ gamma i := by simpa [gamma] using hleft.1
    have hgammapos : 0 < gamma i := lt_of_lt_of_le hb hgamma
    have hgammaprimeTop : gammaNext i ≤ (1 / 2 : ℝ) - κ := by
      simpa [gammaNext] using hright.2
    have hgammaStrict : gamma i < gammaNext i := by
      simpa [gamma, gammaNext] using
        densityMeshPoint_strict_mono b κ N i hb hκ hκsmall hbκ hN
    have hgammaTheta : gammaNext i < theta := by
      dsimp [theta]
      linarith [hgammaprimeTop, hκ]
    obtain ⟨B, KII, hB, hKII, hBin⟩ :=
      eventually_actual_prime_bin_density_bound_absorbed hc hs hII hp C δ
        hBoundsFull hTypeI hValid hPsi hPsiSupport jstar hjstar
        bstar b κ (gamma i) (gammaNext i) theta etaDensity etaRatio
        etaRecip etaBin hbstar hbstarSmall hbstarEq hslot'
        hb hκ hκsmall hgamma hgammaStrict hgammaprimeTop hgammaTheta
        htheta hEtaDensity hEtaRatio hEtaRecip hEtaBin
    refine ⟨B, KII, hB, hKII, ?_⟩
    intro S hS
    obtain ⟨Kblock, hKblock, h₀, hDepth⟩ := hBin S hS
    refine ⟨Kblock, hKblock, h₀, ?_⟩
    intro h hh heven
    filter_upwards [hDepth h hh heven] with x hx
    simpa [gamma, gammaNext, densityMeshSup, roughBinDensitySup] using hx
  classical
  choose B_i KII_i hB_i hKII_i hBinS using hBinParams
  let Bval (i : ℕ) : ℝ := if hi : i < N then B_i i hi else 0
  have hBvalEq (i : ℕ) (hi : i < N) : Bval i = B_i i hi := by
    simp [Bval, hi]
  have hBvalPos (i : ℕ) (hi : i < N) : 0 < Bval i := by
    rw [hBvalEq i hi]
    exact hB_i i hi
  let Bsum : ℝ := ∑ i ∈ Finset.range N, Bval i
  have hBval_le (i : ℕ) (hi : i < N) : Bval i ≤ Bsum := by
    dsimp [Bsum]
    apply Finset.single_le_sum
    · intro j hj
      exact (hBvalPos j (Finset.mem_range.mp hj)).le
    · exact Finset.mem_range.mpr hi
  have hBsum : 0 < Bsum := by
    have h0 : 0 < Bval 0 := hBvalPos 0 hN
    have h0le : Bval 0 ≤ Bsum := hBval_le 0 hN
    linarith
  let S : ℝ := 2 * Bsum + 4
  have hS_i (i : ℕ) (hi : i < N) : 2 * B_i i hi + 3 < S := by
    dsimp [S]
    have hBi : B_i i hi ≤ Bsum := by
      rw [← hBvalEq i hi]
      exact hBval_le i hi
    linarith
  have hPerBinDepth (i : ℕ) (hi : i < N) :
      ∃ Kblock : ℝ, 0 < Kblock ∧ ∃ h₀ : ℕ,
        ∀ h : ℕ, h₀ ≤ h → Even h →
          ∀ᶠ x : ℝ in atTop,
            (∑ z ∈ ((Finset.Icc 1 ⌊2 * x⌋₊ ×ˢ
                primeExponentBin (gamma i) (gammaNext i) x).filter
                  (fun z => z.2 ∣ 2 * z.1 + 1)),
              C.weighted x jstar z.1 *
                test (.rough (gamma i)) x ((2 * z.1 + 1) / z.2)) ≤
              (1 + Kblock * Real.exp (-(h : ℝ))) *
                  C.mass x jstar / Analytic.L x *
                    (densityMeshSup b κ N i + etaDensity) *
                    (singularSeries + etaRatio) *
                      (Real.log (gammaNext i / gamma i) + etaRecip) +
                etaBin * C.mass x jstar / Analytic.L x := by
    rcases hBinS i hi S (hS_i i hi) with ⟨Kblock, hKblock, h₀, hdepth⟩
    refine ⟨Kblock, hKblock, h₀, ?_⟩
    intro h hh heven
    filter_upwards [hdepth h hh heven] with x hx
    simpa [gamma, gammaNext, densityMeshSup, roughBinDensitySup] using hx
  choose Kblock_i hBlockData using hPerBinDepth
  have hKblock_i (i : ℕ) (hi : i < N) : 0 < Kblock_i i hi :=
    (hBlockData i hi).1
  have hH0exists (i : ℕ) (hi : i < N) :
      ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → Even h →
        ∀ᶠ x : ℝ in atTop,
          (∑ z ∈ ((Finset.Icc 1 ⌊2 * x⌋₊ ×ˢ
              primeExponentBin (gamma i) (gammaNext i) x).filter
                (fun z => z.2 ∣ 2 * z.1 + 1)),
            C.weighted x jstar z.1 *
              test (.rough (gamma i)) x ((2 * z.1 + 1) / z.2)) ≤
            (1 + Kblock_i i hi * Real.exp (-(h : ℝ))) *
                C.mass x jstar / Analytic.L x *
                  (densityMeshSup b κ N i + etaDensity) *
                  (singularSeries + etaRatio) *
                    (Real.log (gammaNext i / gamma i) + etaRecip) +
              etaBin * C.mass x jstar / Analytic.L x :=
    (hBlockData i hi).2
  choose h₀_i hDepth_i using hH0exists
  let Kval (i : ℕ) : ℝ := if hi : i < N then Kblock_i i hi else 0
  have hKvalEq (i : ℕ) (hi : i < N) : Kval i = Kblock_i i hi := by
    simp [Kval, hi]
  have hKvalPos (i : ℕ) (hi : i < N) : 0 < Kval i := by
    rw [hKvalEq i hi]
    exact hKblock_i i hi
  let Ksum : ℝ := ∑ i ∈ Finset.range N, Kval i
  have hKsumPos : 0 < Ksum := by
    have h0 : 0 < Kval 0 := hKvalPos 0 hN
    have h0le : Kval 0 ≤ Ksum := by
      dsimp [Ksum]
      apply Finset.single_le_sum
      · intro j hj
        exact (hKvalPos j (Finset.mem_range.mp hj)).le
      · exact Finset.mem_range.mpr hN
    linarith
  have hKi_le (i : ℕ) (hi : i < N) : Kval i ≤ Ksum := by
    dsimp [Ksum]
    apply Finset.single_le_sum
    · intro j hj
      exact (hKvalPos j (Finset.mem_range.mp hj)).le
    · exact Finset.mem_range.mpr hi
  let h₀val (i : ℕ) : ℕ := if hi : i < N then h₀_i i hi else 0
  have hh₀valEq (i : ℕ) (hi : i < N) : h₀val i = h₀_i i hi := by
    simp [h₀val, hi]
  let h₀sum : ℕ := ∑ i ∈ Finset.range N, h₀val i
  have hH0_le (i : ℕ) (hi : i < N) : h₀_i i hi ≤ h₀sum := by
    dsimp [h₀sum]
    rw [← hh₀valEq i hi]
    apply Finset.single_le_sum
    · intro j hj
      exact Nat.zero_le _
    · exact Finset.mem_range.mpr hi
  let expErr : ℝ := meshErr / (R + 3 * meshErr + 1)
  have hExpErr : 0 < expErr := by
    dsimp [expErr]
    positivity
  have hNatExp :
      Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ))) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      tendsto_natCast_atTop_atTop
    convert h using 1
    funext n
    simp [pow_one]
  have hSmallExp : ∀ᶠ n : ℕ in atTop,
      Ksum * ((n : ℝ) * Real.exp (-(n : ℝ))) < expErr := by
    have hscaled : Tendsto
        (fun n : ℕ => Ksum * ((n : ℝ) * Real.exp (-(n : ℝ))))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hNatExp
    exact hscaled.eventually (Iio_mem_nhds hExpErr)
  have hLarge : ∀ᶠ n : ℕ in atTop, max h₀sum 1 ≤ n :=
    eventually_ge_atTop (max h₀sum 1)
  obtain ⟨n, hnSmall, hnLarge⟩ := (hSmallExp.and hLarge).exists
  have hnOne : 1 ≤ n := le_trans (le_max_right h₀sum 1) hnLarge
  have h0leN : h₀sum ≤ n := le_trans (le_max_left h₀sum 1) hnLarge
  let depth : ℕ := 2 * n
  have h0depth : h₀sum ≤ depth := by dsimp [depth]; omega
  have hEvenDepth : Even depth := by
    refine ⟨n, ?_⟩
    dsimp [depth]
    omega
  have hnCast : 1 ≤ (n : ℝ) := by exact_mod_cast hnOne
  have hdepthCast : (depth : ℝ) = 2 * (n : ℝ) := by
    dsimp [depth]
    push_cast
    ring
  have hExpDepth : Real.exp (-(depth : ℝ)) ≤
      (n : ℝ) * Real.exp (-(n : ℝ)) := by
    rw [hdepthCast]
    calc
      Real.exp (-(2 * (n : ℝ))) ≤ Real.exp (-(n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ (n : ℝ) * Real.exp (-(n : ℝ)) :=
        (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hnCast (Real.exp_pos _).le)
  have hKExp : Ksum * Real.exp (-(depth : ℝ)) ≤ expErr := by
    apply le_of_lt
    calc
      Ksum * Real.exp (-(depth : ℝ)) ≤
          Ksum * ((n : ℝ) * Real.exp (-(n : ℝ))) :=
            mul_le_mul_of_nonneg_left hExpDepth hKsumPos.le
      _ < expErr := hnSmall
  have hKExpR :
      Ksum * Real.exp (-(depth : ℝ)) * (R + 3 * meshErr) ≤ meshErr := by
    have hden : 0 < R + 3 * meshErr + 1 := hSieveErrDenom
    have hRpart : R + 3 * meshErr ≤ R + 3 * meshErr + 1 := by linarith
    calc
      Ksum * Real.exp (-(depth : ℝ)) * (R + 3 * meshErr) ≤
          Ksum * Real.exp (-(depth : ℝ)) *
            (R + 3 * meshErr + 1) :=
              mul_le_mul_of_nonneg_left hRpart
                (mul_nonneg hKsumPos.le (Real.exp_pos _).le)
      _ ≤ (meshErr / (R + 3 * meshErr + 1)) *
            (R + 3 * meshErr + 1) :=
              mul_le_mul_of_nonneg_right hKExp
                (le_of_lt hden)
      _ = meshErr := by field_simp [ne_of_gt hden]
  have hExpCoeff :
      (1 + Ksum * Real.exp (-(depth : ℝ))) *
          (singularSeries + etaRatio) * T ≤
        singularSeries * (R + 4 * meshErr) := by
    have hExtra :
        Ksum * Real.exp (-(depth : ℝ)) *
            ((singularSeries + etaRatio) * T) ≤
          singularSeries * meshErr := by
      calc
        _ ≤ Ksum * Real.exp (-(depth : ℝ)) *
              (singularSeries * (R + 3 * meshErr)) :=
                mul_le_mul_of_nonneg_left hBaseCoeff
                  (mul_nonneg hKsumPos.le (Real.exp_pos _).le)
        _ = singularSeries *
              (Ksum * Real.exp (-(depth : ℝ)) *
                (R + 3 * meshErr)) := by ring
        _ ≤ singularSeries * meshErr :=
              mul_le_mul_of_nonneg_left hKExpR hSingular.le
    calc
      _ = (singularSeries + etaRatio) * T +
            Ksum * Real.exp (-(depth : ℝ)) *
              ((singularSeries + etaRatio) * T) := by ring
      _ ≤ singularSeries * (R + 3 * meshErr) +
            singularSeries * meshErr := add_le_add hBaseCoeff hExtra
      _ = singularSeries * (R + 4 * meshErr) := by ring
  have hMassNonneg :
      ∀ᶠ x : ℝ in atTop, 0 ≤ C.mass x jstar / Analytic.L x := by
    have hX : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
    filter_upwards [hBound jstar hjstar, hX] with x hData hx
    rcases hData with ⟨hMassLower, _, _, _, _, _⟩
    have hx0 : 0 ≤ x := by linarith
    have hLpos : 0 < Analytic.L x := by
      dsimp [Analytic.L]
      exact Real.log_pos hx
    have hMass : 0 ≤ C.mass x jstar := by
      have hlower : 0 ≤ x * Analytic.L x ^ (-CA) :=
        mul_nonneg hx0 (Real.rpow_nonneg hLpos.le _)
      exact le_trans hlower hMassLower
    exact div_nonneg hMass hLpos.le
  let binMass (i : ℕ) (x : ℝ) : ℝ :=
    ∑ z ∈ ((Finset.Icc 1 ⌊2 * x⌋₊ ×ˢ
        primeExponentBin (gamma i) (gammaNext i) x).filter
          (fun z => z.2 ∣ 2 * z.1 + 1)),
      C.weighted x jstar z.1 *
        test (.rough (gamma i)) x ((2 * z.1 + 1) / z.2)
  have hBinEvents : ∀ᶠ x : ℝ in atTop, ∀ i : Fin N,
      binMass i.val x ≤
        (1 + Kval i.val * Real.exp (-(depth : ℝ))) *
            C.mass x jstar / Analytic.L x *
              (densityMeshSup b κ N i.val + etaDensity) *
              (singularSeries + etaRatio) *
                (Real.log (gammaNext i.val / gamma i.val) + etaRecip) +
                etaBin * C.mass x jstar / Analytic.L x := by
    apply eventually_all.2
    intro i
    have hi : i.val < N := i.isLt
    have hDepthBound : h₀_i i.val hi ≤ depth :=
      (hH0_le i.val hi).trans h0depth
    have hDepth := hDepth_i i.val hi depth hDepthBound hEvenDepth
    filter_upwards [hDepth] with x hx
    simpa [binMass, gamma, gammaNext, densityMeshSup, roughBinDensitySup,
      Kval, hi] using hx
  have hBinSumEvent : ∀ᶠ x : ℝ in atTop,
      unbalancedMeshMass C x jstar b κ N ≤
        singularSeries * (R + ε) * C.mass x jstar / Analytic.L x := by
    filter_upwards [hBinEvents, hMassNonneg] with x hBins hM
    let M : ℝ := C.mass x jstar / Analytic.L x
    have hMainSum :
        (∑ i ∈ Finset.range N,
          (1 + Kval i * Real.exp (-(depth : ℝ))) * M *
            (densityMeshSup b κ N i + etaDensity) *
            (singularSeries + etaRatio) *
            (Real.log (gammaNext i / gamma i) + etaRecip)) ≤
          M * (singularSeries * (R + 4 * meshErr)) := by
      have hqNonneg (i : ℕ) (_hi : i < N) :
          0 ≤ (densityMeshSup b κ N i + etaDensity) *
            (Real.log (gammaNext i / gamma i) + etaRecip) := by
        have hleft := densityMeshPoint_bounds b κ N i hb hκ hκsmall hbκ hN
          (Nat.le_of_lt _hi)
        have hstrict := densityMeshPoint_strict_mono b κ N i hb hκ hκsmall
          hbκ hN
        have hlog : 0 < Real.log (gammaNext i / gamma i) := by
          apply Real.log_pos
          apply (one_lt_div (lt_of_lt_of_le hb hleft.1)).2
          simpa [gamma, gammaNext] using hstrict
        have hDi := hDensitySupNonneg i _hi
        have hA : 0 ≤ densityMeshSup b κ N i + etaDensity := by linarith
        have hB : 0 ≤ Real.log (gammaNext i / gamma i) + etaRecip := by
          linarith
        exact mul_nonneg hA hB
      have hWeighted :
          (∑ i ∈ Finset.range N,
            (1 + Kval i * Real.exp (-(depth : ℝ))) *
              ((densityMeshSup b κ N i + etaDensity) *
                (Real.log (gammaNext i / gamma i) + etaRecip))) ≤
            (1 + Ksum * Real.exp (-(depth : ℝ))) * T := by
        calc
          _ ≤ ∑ i ∈ Finset.range N,
                (1 + Ksum * Real.exp (-(depth : ℝ))) *
                  ((densityMeshSup b κ N i + etaDensity) *
                    (Real.log (gammaNext i / gamma i) + etaRecip)) := by
                    apply Finset.sum_le_sum
                    intro i hi
                    have hi' : i < N := Finset.mem_range.mp hi
                    have hK := hKi_le i hi'
                    have hcoef :
                        1 + Kval i * Real.exp (-(depth : ℝ)) ≤
                          1 + Ksum * Real.exp (-(depth : ℝ)) := by
                      nlinarith [mul_le_mul_of_nonneg_right hK
                        (Real.exp_pos (-(depth : ℝ))).le]
                    exact mul_le_mul_of_nonneg_right hcoef
                      (hqNonneg i hi')
          _ = _ := by
            rw [Finset.mul_sum]
      have hSumEq :
          (∑ i ∈ Finset.range N,
            (1 + Kval i * Real.exp (-(depth : ℝ))) * M *
              (densityMeshSup b κ N i + etaDensity) *
              (singularSeries + etaRatio) *
              (Real.log (gammaNext i / gamma i) + etaRecip)) =
            M * (singularSeries + etaRatio) *
              (∑ i ∈ Finset.range N,
                (1 + Kval i * Real.exp (-(depth : ℝ))) *
                  ((densityMeshSup b κ N i + etaDensity) *
                    (Real.log (gammaNext i / gamma i) + etaRecip))) := by
        calc
          _ = ∑ i ∈ Finset.range N,
                M * (singularSeries + etaRatio) *
                  ((1 + Kval i * Real.exp (-(depth : ℝ))) *
                    ((densityMeshSup b κ N i + etaDensity) *
                      (Real.log (gammaNext i / gamma i) + etaRecip))) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
          _ = _ := by rw [Finset.mul_sum]
      calc
        _ = M * (singularSeries + etaRatio) *
              (∑ i ∈ Finset.range N,
                (1 + Kval i * Real.exp (-(depth : ℝ))) *
                  ((densityMeshSup b κ N i + etaDensity) *
                    (Real.log (gammaNext i / gamma i) + etaRecip))) := hSumEq
        _ ≤ M * (singularSeries + etaRatio) *
              ((1 + Ksum * Real.exp (-(depth : ℝ))) * T) := by
                apply mul_le_mul_of_nonneg_left hWeighted
                positivity
        _ = M * ((1 + Ksum * Real.exp (-(depth : ℝ))) *
              (singularSeries + etaRatio) * T) := by ring
        _ ≤ _ := by
              exact mul_le_mul_of_nonneg_left hExpCoeff hM
    have hErrorSum :
        (∑ i ∈ Finset.range N, etaBin * M) =
          M * (singularSeries * meshErr) := by
      have hNcast : (N : ℝ) ≠ 0 := by positivity
      calc
        _ = (etaBin * M) *
              (∑ i ∈ Finset.range N, (1 : ℝ)) := by
                rw [Finset.mul_sum]
                simp
        _ = (etaBin * M) * (N : ℝ) := by simp [Finset.card_range]
        _ = M * (singularSeries * meshErr) := by
              dsimp [etaBin]
              field_simp [hNcast]
              <;> ring
    have hsumBins :
        unbalancedMeshMass C x jstar b κ N ≤
          M * (singularSeries * (R + 4 * meshErr)) +
            M * (singularSeries * meshErr) := by
      change (∑ i ∈ Finset.range N, binMass i x) ≤ _
      calc
        _ ≤ ∑ i ∈ Finset.range N,
              ((1 + Kval i * Real.exp (-(depth : ℝ))) * M *
                  (densityMeshSup b κ N i + etaDensity) *
                  (singularSeries + etaRatio) *
                  (Real.log (gammaNext i / gamma i) + etaRecip) +
                etaBin * M) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  have hi' : i < N := Finset.mem_range.mp hi
                  have h := hBins ⟨i, hi'⟩
                  convert h using 1 <;> ring
        _ ≤ _ := by
              rw [Finset.sum_add_distrib]
              rw [show (∑ i ∈ Finset.range N,
                  (1 + Kval i * Real.exp (-(depth : ℝ))) * M *
                    (densityMeshSup b κ N i + etaDensity) *
                    (singularSeries + etaRatio) *
                    (Real.log (gammaNext i / gamma i) + etaRecip)) +
                ∑ i ∈ Finset.range N, etaBin * M =
                  (∑ i ∈ Finset.range N,
                    (1 + Kval i * Real.exp (-(depth : ℝ))) * M *
                      (densityMeshSup b κ N i + etaDensity) *
                      (singularSeries + etaRatio) *
                      (Real.log (gammaNext i / gamma i) + etaRecip)) +
                    (∑ i ∈ Finset.range N, etaBin * M) from rfl]
              exact add_le_add hMainSum hErrorSum.le
    have hCoeff :
        singularSeries * (R + 4 * meshErr) +
            singularSeries * meshErr =
          singularSeries * (R + 5 * meshErr) := by ring
    have hLast : R + 5 * meshErr ≤ R + ε := by
      dsimp [meshErr]
      linarith [hε]
    calc
      unbalancedMeshMass C x jstar b κ N ≤
          M * (singularSeries * (R + 4 * meshErr)) +
            M * (singularSeries * meshErr) := hsumBins
      _ = M * (singularSeries * (R + 5 * meshErr)) := by
        calc
          _ = M * (singularSeries * (R + 4 * meshErr) +
                singularSeries * meshErr) := by ring
          _ = _ := by rw [hCoeff]
      _ ≤ M * (singularSeries * (R + ε)) := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact mul_le_mul_of_nonneg_left hLast hSingular.le
      _ = singularSeries * (R + ε) * C.mass x jstar / Analytic.L x := by
        dsimp [M]
        ring
  refine ⟨N, hN, ?_⟩
  filter_upwards [hBinSumEvent] with x hx
  simpa [R] using hx


end Erdos821.P10

namespace Erdos821.P7Core

/-- Finite mesh and per-bin error absorption for the unbalanced mass. -/
theorem UnbalancedMeshTask_proof : UnbalancedMeshTask :=
  Erdos821.P10.UnbalancedMeshTask_proof

example : UnbalancedMeshTask := UnbalancedMeshTask_proof


end Erdos821.P7Core

end
end

-- Source module Erdos821.S10.Extraction
section
noncomputable section
namespace Erdos821.P7Core
open Erdos821.Blueprint

/-- All but the unbalanced mesh task are supplied by concrete proofs. -/
theorem prime_extraction_of_remaining_tasks
    (hMesh : UnbalancedMeshTask) : Erdos821.Blueprint.prime_extraction_statement :=
  prime_extraction_of_tasks S10Sharp.SharpPresieveTask_proof hMesh
    S10Cover.CompositeCoverageTask_proof
    (balanced_composite_of_window_tasks S10Bfac.BalancedFactorCoverageTask_proof
      S10Brough.BalancedWindowRoughTask_proof BalancedWindowPrimeTask_proof)

example (hMesh : UnbalancedMeshTask) : Erdos821.Blueprint.prime_extraction_statement :=
  prime_extraction_of_remaining_tasks hMesh

end Erdos821.P7Core

namespace Erdos821.Blueprint

/-- Prime extraction with all six helper tasks supplied by concrete proofs. -/
theorem prime_extraction_proof : Erdos821.Blueprint.prime_extraction_statement :=
  P7Core.prime_extraction_of_remaining_tasks P7Core.UnbalancedMeshTask_proof

example : Erdos821.Blueprint.prime_extraction_statement := @prime_extraction_proof

end Erdos821.Blueprint

end
end

-- Source module Erdos821.S2.MemoryGhost
section
/-! The literal finite-choice ghost kernel on multiset memory states. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

/-- Particle indices retain their multiplicity when numerical particles coincide. -/
def memoryEntry {g : P.Group} (z : P.Memory g) (i : Fin z.card) : P.Particle g :=
  z.toList.get ⟨i.val, by simpa using i.isLt⟩

def zeroMemoryIndices {g : P.Group} (z : P.Memory g) : Finset (Fin z.card) :=
  Finset.univ.filter (fun i => (memoryEntry z i).2 = 0)

def deleteMemoryIndices {g : P.Group} (z : P.Memory g) (A : Finset (Fin z.card)) : P.Memory g :=
  ((Finset.univ \ A).toList.map (memoryEntry z) : List (P.Particle g))

def zeroBirthBatch {g : P.Group} {b : ℕ} (p : Fin b → P.Prime g) : P.Memory g :=
  (List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g)) : List (P.Particle g))

/-- A matrix entry only needs batches no longer than its target memory. -/
abbrev GhostChoice {M : ℕ} (s t : P.MemoryState M) :=
  ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)) ×
    ((b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1)) ×
      ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val))

def ghostChoiceValid {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : Prop :=
  ∀ g : P.BigGroup,
    c.1 g ⊆ zeroMemoryIndices (s.2.2 g) ∧
    deleteMemoryIndices (s.2.2 g) (c.1 g) + zeroBirthBatch (c.2.2 g) = t.2.2 g

/-- The source paper's coefficient, with all divisions performed in ℝ. -/
def ghostChoiceWeight (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : ℝ :=
  ∏ g : P.BigGroup,
    (-eta F n i / rho) ^ (c.1 g).card *
    (visitQ F.q n i / rho ^ (2 : ℕ)) ^
      ((zeroMemoryIndices (s.2.2 g)).card - (c.1 g).card) *
    ((c.2.1 g).val.factorial : ℝ)⁻¹ *
    (-eta F n i * P.V g.val / rho) ^ (c.2.1 g).val *
    ∏ h : Fin (c.2.1 g).val, tiltedMu F P n g.val (c.2.2 g h)

/-- Local multipliers are inserted before any signed choices are combined. -/
def memoryGhostKernel (F : FixedData) (J n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then (ghostChoiceWeight F n rho i c : ℂ) * phi s t c else 0
  else 0

def absoluteMemoryGhostKernel (F : FixedData) (J n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| else 0
  else 0

def ghostBirthCount {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : ℕ :=
  ∑ g : P.BigGroup, (c.2.1 g).val

/-- A scale d multiplies each original ghost birth by d; d=2 is used for tails. -/
def absoluteScaledMemoryGhostKernel (F : FixedData) (J n : ℕ) (rho d : ℝ)
    (i : Fin (n + 1)) (s t : P.MemoryState (J + F.ell)) : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0
  else 0

/-- The factorial adjoint swaps birth and termination normalizations. -/
def ghostReversalFactor (d : ℝ) {M : ℕ} (s t : P.MemoryState M) : ℝ :=
  ∏ g : P.BigGroup, (d * P.V g.val) ^
    (((s.2.2 g).card : ℤ) - ((t.2.2 g).card : ℤ))

/-- Modulus-one birth phases or performed-address indicators are dominated
by the absolute choices, including on numerical memory diagonals. -/
theorem memoryGhostKernel_norm_le (F : FixedData) (J n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) (s t : P.MemoryState (J + F.ell)) :
    ‖memoryGhostKernel F J n rho i phi s t‖ ≤ absoluteMemoryGhostKernel F J n rho i s t := by
  by_cases h : s.1 = t.1 ∧ s.2.1 = t.2.1
  · simp only [memoryGhostKernel, absoluteMemoryGhostKernel, if_pos h]
    calc
      _ ≤ ∑ c : GhostChoice s t,
          ‖if ghostChoiceValid c then (ghostChoiceWeight F n rho i c : ℂ) * phi s t c else 0‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : ghostChoiceValid c
        · simp only [if_pos hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (hphi s t c) (abs_nonneg (ghostChoiceWeight F n rho i c))
        · simp only [if_neg hc, norm_zero, le_refl]
  · simp only [memoryGhostKernel, absoluteMemoryGhostKernel, if_neg h, norm_zero, le_refl]


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.MemoryEdge
section
/-! The literal edge choices for active lists and pending memory. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

inductive TransferMode where
  | all
  | clean
  | dirty
  deriving DecidableEq

def translateParticle (delta : ℤ) {g : P.Group} (z : P.Particle g) : P.Particle g :=
  ⟨z.1, z.2 + (delta : ZMod z.1.val)⟩

def translateMemory (delta : ℤ) {g : P.Group} (z : P.Memory g) : P.Memory g :=
  z.map (translateParticle delta)

def translateSmallResidues (delta : ℤ) (y : P.SmallResidues) : P.SmallResidues :=
  fun g p => y g p + (delta : ZMod p.val)

def permuteActive {M : ℕ} (π : P.Permutations M) (s : P.MemoryState M) : P.MemoryState M :=
  (s.1, P.act π s.2.1, s.2.2)

abbrev TransferChoice {M : ℕ} (s : P.MemoryState M) :=
  ((g : P.BigGroup) → Finset (Fin M)) ×
    ((A : (g : P.BigGroup) → Finset (Fin M)) ×
      ((g : P.BigGroup) → (i : {i : Fin M // i ∈ A g}) → Fin (s.2.2 g).card))

/-- Both endpoint permutations, pattern/free labels and canonical transfer choices. -/
abbrev EdgeChoice (A : Model F P J m) (s : P.MemoryState (J + F.ell)) :=
  P.Permutations (J + F.ell) × P.Permutations (J + F.ell) ×
    Fin A.patternCount × P.Aux J × TransferChoice s

def transferModeAccept {M : ℕ} {s : P.MemoryState M} (mode : TransferMode)
    (c : TransferChoice s) : Prop :=
  match mode with
  | .all => True
  | .clean => ∀ g, c.1 g = ∅ ∧ c.2.1 g = ∅
  | .dirty => ∃ g, c.1 g ≠ ∅ ∨ c.2.1 g ≠ ∅

def storedMemory {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) : P.Memory g :=
  (B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g)) : List (P.Particle g))

def retrievedIndices {M : ℕ} {s : P.MemoryState M} (c : TransferChoice s) (g : P.BigGroup) :
    Finset (Fin (s.2.2 g).card) := Finset.univ.image (c.2.2 g)

def edgeForward {n : ℕ} (i : Fin n) : Bool := i.val % 2 == 0

def edgeDelta (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (a : P.Labels (J + F.ell)) (u : P.Aux J) : ℤ :=
  if forward then A.k * (ν.D a u : ℤ) else -(A.k * (ν.D a u : ℤ))

def smallOmega (y : P.SmallResidues) : ℕ :=
  ∑ g : P.SmallGroup, (Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card

def smallDamping (F : FixedData) (J : ℕ) (y : P.SmallResidues) : ℝ :=
  F.q ^ (((smallOmega y : ℝ) - (J + F.ell) * Fintype.card P.SmallGroup) / 2)

def smallTargetFactor (F : FixedData) : ℝ :=
  ∏ g : P.SmallGroup, (P.V g.val) ^ (-(F.ell : ℤ))

def freshBigFactor (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (prom : P.BigGroup → Finset (Fin (J + F.ell)))
    (a : P.Labels (J + F.ell)) : ℝ :=
  ∏ g : P.BigGroup, ∏ i : Fin (J + F.ell),
    if ν.shared g.val i ∨ i ∈ prom g then 1 else tiltedMu F P n g.val (a g.val i)

/-- Retrievals refer only to old source indices; stores cannot be promoted here. -/
def rawEdgeValid (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s) : Prop :=
  let delta := edgeDelta A ν forward s.2.1 u
  P.smallPhysical s.1 s.2.1 ∧ P.smallPhysical t.1 t.2.1 ∧
  ν.compatible s.2.1 t.2.1 ∧ ν.ban s.2.1 t.2.1 u ∧
  t.1 = translateSmallResidues delta s.1 ∧
  ∀ g : P.BigGroup,
    (∀ i ∈ c.1 g, ¬ ν.shared g.val i ∧ ¬ (s.2.1 g.val i).val ∣ ν.D s.2.1 u) ∧
    (∀ i ∈ c.2.1 g, ¬ ν.shared g.val i) ∧
    Function.Injective (c.2.2 g) ∧
    (∀ i : {i : Fin (J + F.ell) // i ∈ c.2.1 g},
      let z := memoryEntry (s.2.2 g) (c.2.2 g i)
      z.1 = t.2.1 g.val i.val ∧ z.2 + (delta : ZMod z.1.val) = 0 ∧
      ¬ z.1.val ∣ ν.D s.2.1 u) ∧
    t.2.2 g = translateMemory delta
      (deleteMemoryIndices (s.2.2 g) (retrievedIndices c g) + storedMemory (s.2.1 g.val) (c.1 g))

/-- Small endpoints stay physical; big endpoints use fresh/promoted birth weights. -/
def rawEdgeWeight (A : Model F P J m) (n : ℕ) (rho : ℝ)
    (ν : Pattern P J F.ell m) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s) : ℝ :=
  ν.auxMass u * freshBigFactor F n ν c.2.1 t.2.1 *
    (∏ g : P.BigGroup, (P.V g.val) ^ (-((c.2.1 g).card : ℤ))) *
    smallTargetFactor (P := P) F * smallDamping F J s.1 * smallDamping F J t.1 *
    rho ^ ((∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card) +
      (∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card))

def edgeChoiceCoefficient (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) : ℂ :=
  let ss := permuteActive c.1 s
  let tt := permuteActive c.2.1 t
  let ν := A.pattern c.2.2.1
  let u := c.2.2.2.1
  let transfers := c.2.2.2.2
  let forward := edgeForward i
  let D := ν.D ss.2.1 u
  let z := ν.coefficient (P.restrictBig ss.2.1) (P.restrictBig tt.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig tt.2.1) (P.restrictBig ss.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta)
  (rawEdgeWeight A n rho ν u ss tt transfers : ℂ) * (if forward then z else zr) *
    phase (theta * (edgeDelta A ν forward ss.2.1 u : ℝ))

def edgeChoiceValid (A : Model F P J m) (mode : TransferMode) {n : ℕ} (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) : Prop :=
  rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 ∧
  transferModeAccept mode c.2.2.2.2

def edgeSymmetryFactor (P : PrimeGroups) (M : ℕ) : ℝ :=
  ((Fintype.card (P.Permutations M) : ℝ) ^ (2 : ℕ))⁻¹

def memoryEdgeKernel (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (mode : TransferMode)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  (edgeSymmetryFactor P (J + F.ell) : ℂ) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0

def absoluteMemoryEdgeKernel (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (mode : TransferMode) (s t : P.MemoryState (J + F.ell)) : ℝ :=
  edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0

theorem edgeSymmetryFactor_nonneg (P : PrimeGroups) (M : ℕ) :
    0 ≤ edgeSymmetryFactor P M := by
  unfold edgeSymmetryFactor
  positivity

theorem translateMemory_card (delta : ℤ) {g : P.Group} (z : P.Memory g) :
    (translateMemory delta z).card = z.card := Multiset.card_map _ _

theorem deleteMemoryIndices_card {g : P.Group} (z : P.Memory g)
    (B : Finset (Fin z.card)) :
    (deleteMemoryIndices z B).card = z.card - B.card := by
  simp [deleteMemoryIndices, Finset.card_sdiff_of_subset (Finset.subset_univ B)]

theorem storedMemory_card {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) : (storedMemory a B).card = B.card := by
  simp [storedMemory]

theorem retrievedIndices_card {M : ℕ} {s : P.MemoryState M}
    (c : TransferChoice s) (g : P.BigGroup) (hc : Function.Injective (c.2.2 g)) :
    (retrievedIndices c g).card = (c.2.1 g).card := by
  simp [retrievedIndices, Finset.card_image_of_injective _ hc]

theorem rawEdgeValid_memory_card (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (u : P.Aux J) (s t : P.MemoryState (J + F.ell))
    (c : TransferChoice s) (hc : rawEdgeValid A ν forward u s t c) (g : P.BigGroup) :
    (t.2.2 g).card = (s.2.2 g).card - (c.2.1 g).card + (c.1 g).card := by
  obtain ⟨_, _, _, _, _, hg⟩ := hc
  obtain ⟨_, _, hi, _, ht⟩ := hg g
  rw [ht, translateMemory_card, Multiset.card_add, deleteMemoryIndices_card,
    storedMemory_card, retrievedIndices_card c g hi]

theorem transferModeAccept_dirty_iff {M : ℕ} {s : P.MemoryState M}
    (c : TransferChoice s) :
    transferModeAccept .dirty c ↔ ¬ transferModeAccept .clean c := by
  change (∃ g, c.1 g ≠ ∅ ∨ c.2.1 g ≠ ∅) ↔ ¬ (∀ g, c.1 g = ∅ ∧ c.2.1 g = ∅)
  simp only [not_forall, not_and_or]

/-- Every individual multiplier is dominated before the edge choices are summed. -/
theorem memoryEdgeKernel_norm_le (A : Model F P J m) (n : ℕ) (rho theta : ℝ)
    (i : Fin n) (mode : TransferMode)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) (s t : P.MemoryState (J + F.ell)) :
    ‖memoryEdgeKernel A n rho theta i mode phi s t‖ ≤
      absoluteMemoryEdgeKernel A n rho theta i mode s t := by
  simp only [memoryEdgeKernel, absoluteMemoryEdgeKernel, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell))]
  apply mul_le_mul_of_nonneg_left _ (edgeSymmetryFactor_nonneg P (J + F.ell))
  calc
    _ ≤ ∑ c : EdgeChoice A s,
        ‖if edgeChoiceValid A mode i s t c then
          edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : edgeChoiceValid A mode i s t c
      · simp only [if_pos hc, norm_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hphi s t c)
          (norm_nonneg (edgeChoiceCoefficient A n rho theta i s t c))
      · simp only [if_neg hc, norm_zero, le_refl]

theorem memoryEdgeKernel_all (A : Model F P J m) (n : ℕ) (rho theta : ℝ)
    (i : Fin n)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (s t : P.MemoryState (J + F.ell)) :
    memoryEdgeKernel A n rho theta i .all phi s t =
      memoryEdgeKernel A n rho theta i .clean phi s t +
        memoryEdgeKernel A n rho theta i .dirty phi s t := by
  simp only [memoryEdgeKernel, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  simp only [edgeChoiceValid, transferModeAccept, and_true]
  by_cases hv : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2
  · have hd := transferModeAccept_dirty_iff c.2.2.2.2
    change (∃ g, c.2.2.2.2.1 g ≠ ∅ ∨ c.2.2.2.2.2.1 g ≠ ∅) ↔
      ¬ (∀ g, c.2.2.2.2.1 g = ∅ ∧ c.2.2.2.2.2.1 g = ∅) at hd
    by_cases hclean : ∀ g, c.2.2.2.2.1 g = ∅ ∧ c.2.2.2.2.2.1 g = ∅
    · have hdirty := hd.not.mpr (not_not.mpr hclean)
      simp only [hv, ite_true, true_and, if_pos hclean, if_neg hdirty, add_zero]
    · have hdirty := hd.mpr hclean
      simp only [hv, ite_true, true_and, if_neg hclean, if_pos hdirty, zero_add]
  · simp [hv]


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.MemoryHistory
section
/-! Expanded histories record births before global distinctness is imposed. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- At each visit, before/after refer to the ghost operation.
Edges go from `after i.castSucc` to `before i.succ`. -/
structure MemoryHistory (A : Model F P J m) (n : ℕ) where
  before : Fin (n + 1) → P.MemoryState (J + F.ell)
  after : Fin (n + 1) → P.MemoryState (J + F.ell)
  ghost : (i : Fin (n + 1)) → GhostChoice (before i) (after i)
  edge : (i : Fin n) → EdgeChoice A (after i.castSucc)

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def Valid : Prop :=
  (∀ g, (H.before 0).2.2 g = 0) ∧
  (∀ g, (H.after (Fin.last n)).2.2 g = 0) ∧
  (∀ i, (H.before i).1 = (H.after i).1 ∧
    (H.before i).2.1 = (H.after i).2.1 ∧ ghostChoiceValid (H.ghost i)) ∧
  (∀ i, edgeChoiceValid A .all i (H.after i.castSucc) (H.before i.succ) (H.edge i))

def Truncated (B : ℕ) : Prop :=
  ∀ i, P.memorySize (H.before i) ≤ B ∧ P.memorySize (H.after i) ≤ B

def initialBirthValues : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ i : Fin (J + F.ell), {((H.before 0).2.1 g.val i).val}

def ghostBirthValues (i : Fin (n + 1)) : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h : Fin ((H.ghost i).2.1 g).val, {((H.ghost i).2.2 g h).val}

def freshTargetSlots (i : Fin n) (g : P.BigGroup) : Finset (Fin (J + F.ell)) :=
  Finset.univ.filter (fun h => ¬ (A.pattern (H.edge i).2.2.1).shared g.val h ∧
    h ∉ (H.edge i).2.2.2.2.2.1 g)

def freshBirthValues (i : Fin n) : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h ∈ H.freshTargetSlots i g,
    {((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).val}

/-- Initial slots, fresh target slots and ghost batches; auxiliary draws are absent. -/
def birthValues : Multiset ℕ :=
  H.initialBirthValues + ∑ i, H.ghostBirthValues i + ∑ i, H.freshBirthValues i

def DistinctBirths : Prop := H.birthValues.Nodup

def totalGhostBirths : ℕ := ∑ i, ghostBirthCount (H.ghost i)

def Weight (rho theta : ℝ) : ℂ :=
  (P.memoryMass F J n (H.before 0) : ℂ) *
    (∏ i : Fin (n + 1), (ghostChoiceWeight F n rho i (H.ghost i) : ℂ)) *
    (∏ i : Fin n, (edgeSymmetryFactor P (J + F.ell) : ℂ) *
      edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i))

end MemoryHistory

/-- This is a sum over individual histories, with global birth distinctness
inside the expansion. Summability must be proved before tsum manipulations. -/
def distinctMemoryExpression (A : Model F P J m) (n : ℕ) (rho theta : ℝ) : ℂ :=
  ∑' H : MemoryHistory A n, if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0

/-- Fixed potential addresses after memory truncation. -/
abbrev BirthAddress (P : PrimeGroups) (M n B : ℕ) :=
  (P.BigGroup × Fin M) ⊕ ((Fin n × P.BigGroup × Fin M) ⊕
    (Fin (n + 1) × P.BigGroup × Fin B))

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def addressPerformed (B : ℕ) : BirthAddress P (J + F.ell) n B → Prop
  | .inl _ => True
  | .inr (.inl (i, g, h)) => h ∈ H.freshTargetSlots i g
  | .inr (.inr (i, g, h)) => h.val < ((H.ghost i).2.1 g).val

def addressValue (B : ℕ) : BirthAddress P (J + F.ell) n B → ℕ
  | .inl (g, h) => ((H.before 0).2.1 g.val h).val
  | .inr (.inl (i, g, h)) =>
      ((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).val
  | .inr (.inr (i, g, h)) =>
      if hh : h.val < ((H.ghost i).2.1 g).val then ((H.ghost i).2.2 g ⟨h.val, hh⟩).val else 0

end MemoryHistory

theorem birthAddress_card (P : PrimeGroups) (M n B : ℕ) :
    Fintype.card (BirthAddress P M n B) =
      M * Fintype.card P.BigGroup * (n + 1) +
        (n + 1) * Fintype.card P.BigGroup * B := by
  simp only [BirthAddress, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.HistorySizes
section
/-! Cardinal accounting for old indices, stores and original ghost births. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem zeroBirthBatch_card {g : P.Group} {b : ℕ} (p : Fin b → P.Prime g) :
    (zeroBirthBatch p).card = b := by
  simp [zeroBirthBatch]

theorem ghostChoiceValid_memory_card {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (g : P.BigGroup) :
    (t.2.2 g).card = (s.2.2 g).card - (c.1 g).card + (c.2.1 g).val := by
  have he := congrArg Multiset.card (hc g).2
  simp only [Multiset.card_add, deleteMemoryIndices_card, zeroBirthBatch_card] at he
  exact he.symm

theorem ghostChoiceValid_size_le {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) :
    P.memorySize t ≤ P.memorySize s + ghostBirthCount c := by
  simp only [PrimeGroups.memorySize, ghostBirthCount, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have he := ghostChoiceValid_memory_card c hc g
  omega

theorem edgeChoiceValid_size_le (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (hc : edgeChoiceValid A .all i s t c) :
    P.memorySize t ≤ P.memorySize s + (J + F.ell) * Fintype.card P.BigGroup := by
  have hg := rawEdgeValid_memory_card A (A.pattern c.2.2.1) (edgeForward i)
    c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 hc.1
  simp only [PrimeGroups.memorySize]
  calc
    _ ≤ ∑ g : P.BigGroup, ((s.2.2 g).card + (J + F.ell)) := by
      apply Finset.sum_le_sum
      intro g _
      have he := hg g
      simp only [permuteActive] at he
      have hstore := Finset.card_le_univ (c.2.2.2.2.1 g)
      simp only [Fintype.card_fin] at hstore
      omega
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

/-- A generic finite recurrence accounts for each ghost increment exactly once. -/
theorem finite_growth_bound (n C : ℕ) (before after births : Fin (n + 1) → ℕ)
    (hzero : before 0 = 0)
    (hghost : ∀ i, after i ≤ before i + births i)
    (hedge : ∀ i : Fin n, before i.succ ≤ after i.castSucc + C) :
    ∀ i, before i ≤ (∑ j : Fin (n + 1), if j.val < i.val then births j else 0) + i.val * C ∧
      after i ≤ (∑ j : Fin (n + 1), if j.val ≤ i.val then births j else 0) + i.val * C := by
  have prefix_step (i : Fin (n + 1)) :
      (∑ j : Fin (n + 1), if j.val ≤ i.val then births j else 0) =
        (∑ j : Fin (n + 1), if j.val < i.val then births j else 0) + births i := by
    calc
      _ = ∑ j : Fin (n + 1), ((if j.val < i.val then births j else 0) +
          (if j = i then births i else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j; simp
        · have hv : j.val ≠ i.val := fun hv => h (Fin.ext hv)
          by_cases hl : j.val < i.val
          · simp [hl, h, Nat.le_of_lt hl]
          · have hle : ¬ j.val ≤ i.val := by omega
            simp [hl, h, hle]
      _ = _ := by simp [Finset.sum_add_distrib]
  intro i
  induction i using Fin.induction with
  | zero =>
      constructor
      · simp [hzero]
      · simpa [prefix_step, hzero] using hghost 0
  | succ i ih =>
      have hp : (∑ j : Fin (n + 1), if j.val < i.succ.val then births j else 0) =
          ∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then births j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
      have hb : before i.succ ≤
          (∑ j : Fin (n + 1), if j.val < i.succ.val then births j else 0) + i.succ.val * C := by
        calc
          _ ≤ after i.castSucc + C := hedge i
          _ ≤ ((∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then births j else 0) +
              i.castSucc.val * C) + C := Nat.add_le_add_right ih.2 C
          _ = _ := by
            rw [hp]
            simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_mul, Nat.one_mul]
            omega
      exact ⟨hb, by rw [prefix_step]; have hg := hghost i.succ; omega⟩

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

/-- Even the coarser bound M stores per edge is enough for the memory tail:
M is fixed before x tends to infinity. -/
theorem size_le_births_stores (hH : H.Valid) (i : Fin (n + 1)) :
    P.memorySize (H.before i) ≤ H.totalGhostBirths + i.val * ((J + F.ell) * Fintype.card P.BigGroup) ∧
    P.memorySize (H.after i) ≤ H.totalGhostBirths + i.val * ((J + F.ell) * Fintype.card P.BigGroup) := by
  have hz : P.memorySize (H.before 0) = 0 := by
    simp [PrimeGroups.memorySize, hH.1]
  have hg (i : Fin (n + 1)) := ghostChoiceValid_size_le (H.ghost i) (hH.2.2.1 i).2.2
  have he (i : Fin n) := edgeChoiceValid_size_le A i (H.after i.castSucc)
    (H.before i.succ) (H.edge i) (hH.2.2.2 i)
  have hr := finite_growth_bound n ((J + F.ell) * Fintype.card P.BigGroup)
    (fun i => P.memorySize (H.before i)) (fun i => P.memorySize (H.after i))
    (fun i => ghostBirthCount (H.ghost i)) hz hg he i
  constructor
  · apply hr.1.trans
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> omega
  · apply hr.2.trans
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> omega

theorem ghostBatch_le (B : ℕ) (hH : H.Truncated B) (i : Fin (n + 1)) (g : P.BigGroup) :
    ((H.ghost i).2.1 g).val ≤ B := by
  have hb := ((H.ghost i).2.1 g).isLt
  have hg : ((H.after i).2.2 g).card ≤ P.memorySize (H.after i) := by
    unfold PrimeGroups.memorySize
    exact Finset.single_le_sum (f := fun h : P.BigGroup => ((H.after i).2.2 h).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  have hsize := (hH i).2
  omega

/-- Every path omitted by a cutoff needs a corresponding number of original
 ghost births, beyond the fixed total capacity of stores. -/
theorem tail_requires_births (B : ℕ) (hH : H.Valid) (htail : ¬ H.Truncated B) :
    B < H.totalGhostBirths + n * ((J + F.ell) * Fintype.card P.BigGroup) := by
  by_contra h
  apply htail
  intro i
  have hi : i.val ≤ n := by omega
  have hc := Nat.mul_le_mul_right ((J + F.ell) * Fintype.card P.BigGroup) hi
  have hg := H.size_le_births_stores hH i
  constructor <;> omega

end MemoryHistory


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.MemoryIndices
section
/-! Index multiplicities and zero counts used for local damping cancellation. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

theorem memoryEntry_enumeration {g : P.Group} (z : P.Memory g) :
    (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) = z := by
  let v : List.Vector (P.Particle g) z.card := ⟨z.toList, Multiset.length_toList z⟩
  have he : memoryEntry z = v.get := by funext i; rfl
  have hl : List.ofFn (memoryEntry z) = z.toList := by
    rw [he, ← List.Vector.toList_ofFn, List.Vector.ofFn_get]
    rfl
  rw [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map, hl, Multiset.coe_toList]

theorem deleteMemoryIndices_eq_map {g : P.Group} (z : P.Memory g)
    (B : Finset (Fin z.card)) :
    deleteMemoryIndices z B = (Finset.univ \ B).val.map (memoryEntry z) := by
  simp only [deleteMemoryIndices, ← Multiset.map_coe, Finset.coe_toList]

theorem zeroMemoryIndices_card {g : P.Group} (z : P.Memory g) :
    (zeroMemoryIndices z).card = (z.filter (fun u => u.2 = 0)).card := by
  calc
    _ = (((Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z)).filter
        (fun u => u.2 = 0)).card := by
      simp only [Multiset.filter_map, Multiset.card_map]
      rfl
    _ = _ := by rw [memoryEntry_enumeration]

theorem zeroMemoryIndices_delete_card {g : P.Group} (z : P.Memory g)
    (B : Finset (Fin z.card)) (hB : B ⊆ zeroMemoryIndices z) :
    (zeroMemoryIndices (deleteMemoryIndices z B)).card =
      (zeroMemoryIndices z).card - B.card := by
  rw [zeroMemoryIndices_card, deleteMemoryIndices_eq_map,
    Multiset.filter_map, Multiset.card_map]
  have he : (Finset.univ \ B).filter (fun i => (memoryEntry z i).2 = 0) =
      zeroMemoryIndices z \ B := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, zeroMemoryIndices]
    tauto
  change ((Finset.univ \ B).filter (fun i => (memoryEntry z i).2 = 0)).card = _
  rw [he, Finset.card_sdiff_of_subset hB]

theorem zeroMemoryIndices_add_card {g : P.Group} (z w : P.Memory g) :
    (zeroMemoryIndices (z + w)).card = (zeroMemoryIndices z).card + (zeroMemoryIndices w).card := by
  simp only [zeroMemoryIndices_card, Multiset.filter_add, Multiset.card_add]

theorem zeroMemoryIndices_birth_card {g : P.Group} {b : ℕ} (p : Fin b → P.Prime g) :
    (zeroMemoryIndices (zeroBirthBatch p)).card = b := by
  rw [zeroMemoryIndices_card]
  have he : (zeroBirthBatch p).filter (fun u => u.2 = 0) = zeroBirthBatch p := by
    apply Multiset.filter_eq_self.mpr
    intro u hu
    unfold zeroBirthBatch at hu
    simp only [Multiset.mem_coe, List.mem_ofFn] at hu
    obtain ⟨i, rfl⟩ := hu
    rfl
  rw [he, zeroBirthBatch_card]

theorem ghostChoiceValid_zero_card {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (g : P.BigGroup) :
    (zeroMemoryIndices (t.2.2 g)).card =
      (zeroMemoryIndices (s.2.2 g)).card - (c.1 g).card + (c.2.1 g).val := by
  have he := congrArg (fun z => (zeroMemoryIndices z).card) (hc g).2
  simpa only [zeroMemoryIndices_add_card,
    zeroMemoryIndices_delete_card _ _ (hc g).1, zeroMemoryIndices_birth_card] using he.symm

/-- Local rho factors cancel exactly, including old zero multiplicities. -/
theorem local_rho_cancellation (rho q eta V : ℝ) (hρ : rho ≠ 0)
    (Z t b : ℕ) (ht : t ≤ Z) :
    rho ^ Z * (-eta / rho) ^ t * (q / rho ^ (2 : ℕ)) ^ (Z - t) *
      (-eta * V / rho) ^ b * rho ^ (Z - t + b) =
      (-eta) ^ t * q ^ (Z - t) * (-eta * V) ^ b := by
  have hZ : Z = (Z - t) + t := (Nat.sub_add_cancel ht).symm
  rw [show rho ^ Z = rho ^ (Z - t) * rho ^ t by rw [← pow_add, ← hZ]]
  simp only [div_pow, pow_mul, pow_add]
  field_simp [hρ]
  ring

/-- The incoming and outgoing edge damping cancels the ghost normalization. -/
theorem ghostChoiceWeight_rho_cancel (F : FixedData) (n : ℕ) (rho : ℝ) (hρ : rho ≠ 0)
    (i : Fin (n + 1)) {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
    (hc : ghostChoiceValid c) :
    rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card) *
      ghostChoiceWeight F n rho i c *
      rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card) =
        ghostChoiceWeight F n 1 i c := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [ghostChoiceWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  have hn := congrArg (fun Z => rho ^ Z) (ghostChoiceValid_zero_card c hc g)
  have ht : (c.1 g).card ≤ (zeroMemoryIndices (s.2.2 g)).card := Finset.card_le_card (hc g).1
  simp only [div_one, one_pow]
  calc
    _ = (rho ^ (zeroMemoryIndices (s.2.2 g)).card * (-eta F n i / rho) ^ (c.1 g).card *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices (s.2.2 g)).card - (c.1 g).card) *
        (-eta F n i * P.V g.val / rho) ^ (c.2.1 g).val *
        rho ^ ((zeroMemoryIndices (t.2.2 g)).card)) *
        (((c.2.1 g).val.factorial : ℝ)⁻¹ *
          ∏ h : Fin (c.2.1 g).val, tiltedMu F P n g.val (c.2.2 g h)) := by ring
    _ = _ := by
      rw [hn, local_rho_cancellation rho (visitQ F.q n i) (eta F n i) (P.V g.val) hρ _ _ _ ht]
      ring


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.HistoryResourceTasks
section
/-! Index-level conservation needed to reconstruct original prime lifespans. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

def activePrimes {M : ℕ} (a : P.Labels M) (g : P.Group) : Multiset (P.Prime g) :=
  ∑ i : Fin M, {a g i}

def pendingPrimes {g : P.Group} (z : P.Memory g) : Multiset (P.Prime g) := z.map (fun u => u.1)

def slotPrimes {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g) (slots : Finset (Fin M)) : Multiset (P.Prime g) :=
  ∑ i ∈ slots, {a i}

def unsharedDroppedSlots {J ell m : ℕ} (ν : Pattern P J ell m) (g : P.Group)
    (stores : Finset (Fin (J + ell))) : Finset (Fin (J + ell)) :=
  Finset.univ.filter (fun i => ¬ ν.shared g i ∧ i ∉ stores)

/-- Retrievals cancel once against the old pending indices. Stores cancel once
against unshared source slots. The equality keeps all numerical multiplicities. -/
def EdgeLiveConservationTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (A : Model F P J m)
    (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s),
    rawEdgeValid A ν forward u s t c → ∀ g : P.BigGroup,
      activePrimes t.2.1 g.val + pendingPrimes (t.2.2 g) +
        slotPrimes (s.2.1 g.val) (unsharedDroppedSlots ν g.val (c.1 g)) =
      activePrimes s.2.1 g.val + pendingPrimes (s.2.2 g) +
        slotPrimes (t.2.1 g.val) (unsharedDroppedSlots ν g.val (c.2.1 g))

end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.Definitions
section
/-! Finite data for §2 of Weighted dilation graphs. No placeholder proofs. -/

noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

/-- §1 logarithmic scales. -/
def L (x : ℝ) : ℝ := Real.log x
def T (x : ℝ) : ℝ := Real.log (L x)
def W (x : ℝ) : ℝ := Real.exp (Real.sqrt (L x))
def phase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
def imaginaryPower (n : ℕ) (ζ : ℝ) : ℂ := Complex.exp (ζ * Real.log n * Complex.I)

structure FixedData where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  c₀ : ℝ
  C₀ : ℝ
  vMin : ℝ
  vMax : ℝ
  q : ℝ
  ell : ℕ
  a_pos : 0 < a
  ab : a < b
  bc : b < c
  cd : c < d
  d_lt : d < (47 : ℝ) / 100
  c₀_pos : 0 < c₀
  C₀_pos : 0 < C₀
  vMin_pos : 0 < vMin
  vMax_pos : 0 < vMax
  q_pos : 0 < q
  q_lt : q < 1

/-- def:prime-groups. Small and big groups are separated by a Boolean flag. -/
structure PrimeGroups where
  count : ℕ
  primes : Fin count → Finset ℕ
  big : Fin count → Bool
  prime : ∀ g p, p ∈ primes g → Nat.Prime p
  disjoint : ∀ g h, g ≠ h → Disjoint (primes g) (primes h)

namespace PrimeGroups
variable (P : PrimeGroups)
abbrev Group := Fin P.count
abbrev Prime (g : P.Group) := {p : ℕ // p ∈ P.primes g}
def smallGroups : Finset P.Group := Finset.univ.filter (fun g => P.big g = false)
def bigGroups : Finset P.Group := Finset.univ.filter (fun g => P.big g = true)
def allPrimes : Finset ℕ := Finset.univ.biUnion P.primes
def V (g : P.Group) : ℝ := ∑ p ∈ P.primes g, (p : ℝ)⁻¹
def mu (g : P.Group) (p : P.Prime g) : ℝ := (P.V g * p.val)⁻¹
def omegaGroup (g : P.Group) (n : ℤ) : ℕ := (P.primes g |>.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
def omega (n : ℤ) : ℕ := ∑ g, P.omegaGroup g n

def Admissible (F : FixedData) (x : ℝ) : Prop :=
  F.c₀ * T x ≤ (P.smallGroups.card : ℝ) ∧
  (P.smallGroups.card : ℝ) ≤ F.C₀ * T x ∧
  F.c₀ * T x ≤ (P.bigGroups.card : ℝ) ∧
  (P.bigGroups.card : ℝ) ≤ F.C₀ * T x ∧
  (∀ g, F.vMin ≤ P.V g ∧ P.V g ≤ F.vMax) ∧
  (∀ g p, p ∈ P.primes g →
    if P.big g then Real.exp ((L x) ^ F.c) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((L x) ^ F.d)
    else Real.exp ((L x) ^ F.a) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((L x) ^ F.b))

abbrev Labels (M : ℕ) := (g : P.Group) → Fin M → P.Prime g
abbrev BigGroup := {g : P.Group // P.big g = true}
abbrev BigLabels (M : ℕ) := (g : P.BigGroup) → Fin M → P.Prime g.val
abbrev Aux (J : ℕ) := (g : P.Group) → Fin J → P.Prime g
abbrev BigAux (J : ℕ) := (g : P.BigGroup) → Fin J → P.Prime g.val
abbrev Permutations (M : ℕ) := P.Group → Equiv.Perm (Fin M)
abbrev BigPermutations (M : ℕ) := P.BigGroup → Equiv.Perm (Fin M)

def restrictBig {M : ℕ} (a : P.Labels M) : P.BigLabels M := fun g => a g.val

def physical (M : ℕ) (n : ℤ) (a : P.Labels M) : Prop :=
  ∀ g, Function.Injective (a g) ∧ ∀ i, ((a g i).val : ℤ) ∣ n

def markMass (M : ℕ) : ℝ := ∏ g, (P.V g) ^ (-(M : ℤ))
def idealMass {M : ℕ} (a : P.BigLabels M) : ℝ := ∏ g, ∏ i, P.mu g.val (a g i)

def act {M : ℕ} (π : P.Permutations M) (a : P.Labels M) : P.Labels M :=
  fun g i => a g (π g i)
def actBig {M : ℕ} (π : P.BigPermutations M) (a : P.BigLabels M) : P.BigLabels M :=
  fun g i => a g (π g i)
end PrimeGroups

/-- Patterns and coefficients; K has only big-label arguments. -/
structure Pattern (P : PrimeGroups) (J ell m : ℕ) where
  changed : P.Group → Finset (Fin J)
  small : ∀ g, P.big g = false → changed g = ∅
  bound : ∀ g, (changed g).card ≤ m
  coefficient : P.BigLabels (J + ell) → P.BigLabels (J + ell) → P.BigAux J → ℂ
  coefficient_aux_ext : ∀ a b u v,
    (∀ g i, i ∈ changed g.val → u g i = v g i) → coefficient a b u = coefficient a b v

namespace Pattern
variable {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
def slot (_ν : Pattern P J ell m) (i : Fin J) : Fin (J + ell) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right J ell)⟩
def shared (g : P.Group) (i : Fin (J + ell)) : Prop :=
  ∃ j : Fin J, ν.slot j = i ∧ j ∉ ν.changed g
def t (g : P.Group) : ℕ := ell + (ν.changed g).card

def D (a : P.Labels (J + ell)) (u : P.Aux J) : ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val

def DBig (a : P.BigLabels (J + ell)) (u : P.BigAux J) : ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g.val then (u g i).val else (a g (ν.slot i)).val

def compatible (a b : P.Labels (J + ell)) : Prop :=
  ∀ g i, ν.shared g i → a g i = b g i

def matchesBig (a b : P.BigLabels (J + ell)) : Prop :=
  ∀ g i, ν.shared g.val i → a g i = b g i

def ban (a b : P.Labels (J + ell)) (u : P.Aux J) : Prop :=
  ∀ g i, i ∈ ν.changed g → ∀ j, u g i ≠ a g j ∧ u g i ≠ b g j

def auxMass (_ν : Pattern P J ell m) (u : P.Aux J) : ℝ := ∏ g, ∏ i, P.mu g (u g i)
def bigAuxMass (_ν : Pattern P J ell m) (u : P.BigAux J) : ℝ := ∏ g, ∏ i, P.mu g.val (u g i)
def freshMass (b : P.BigLabels (J + ell)) : ℝ :=
  ∏ g, ∏ i, if ν.shared g.val i then 1 else P.mu g.val (b g i)
def physicalTargetMass : ℝ := ∏ g, (P.V g) ^ (-(ν.t g : ℤ))
end Pattern

/-- Finite family; supremum is a finite maximum including zero. -/
structure Model (F : FixedData) (P : PrimeGroups) (J m : ℕ) where
  patternCount : ℕ
  pattern : Fin patternCount → Pattern P J F.ell m
  k : ℤ
  zeta : ℝ

namespace Model
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)
abbrev Labels (_A : Model F P J m) := P.Labels (J + F.ell)
abbrev BigLabels (_A : Model F P J m) := P.BigLabels (J + F.ell)
abbrev State := ℤ × A.Labels

/-- def:ideal-operator, before both symmetrizing projections. -/
def idealRaw (θ : ℝ) (a b : A.BigLabels) : ℂ :=
  ∑ v, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b then
      ((A.pattern v).bigAuxMass u * (A.pattern v).freshMass b : ℝ) *
      (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
      phase (θ * (A.pattern v).DBig a u)
    else 0

def idealKernel (θ : ℝ) (a b : A.BigLabels) : ℂ :=
  ((Fintype.card (P.BigPermutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.BigPermutations (J + F.ell), ∑ τ : P.BigPermutations (J + F.ell),
      A.idealRaw θ (P.actBig π a) (P.actBig τ b)

def damping (_A : Model F P J m) (n : ℤ) : ℝ := F.q ^ (((P.omega n : ℝ) - (J + F.ell) * P.count) / 2)

/-- def:physical-operator. Unused auxiliary coordinates integrate to one. -/
def physicalRaw (absolute : Bool) (z z' : A.State) : ℂ :=
  if P.physical (J + F.ell) z.1 z.2 ∧ P.physical (J + F.ell) z'.1 z'.2 then
    ∑ v, ∑ u : P.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
        let c := (A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
          (fun g => u g.val) * imaginaryPower ((A.pattern v).D z.2 u) A.zeta
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping z.1 * A.damping z'.1 : ℝ) * (if absolute then (‖c‖ : ℂ) else c)
      else 0
  else 0

def physicalKernel (absolute : Bool) (z z' : A.State) : ℂ :=
  ((Fintype.card (P.Permutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      A.physicalRaw absolute (z.1, P.act π z.2) (z'.1, P.act τ z'.2)

def stateMass (z : A.State) : ℝ :=
  if P.physical (J + F.ell) z.1 z.2 then P.markMass (J + F.ell) else 0

-- The maximum does not require a nonempty label space when evaluated via `sSup`.
def patternMass : ℝ := ∑ v, sSup (Set.range (fun (z : A.BigLabels × A.BigLabels × P.BigAux J) =>
  ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
end Model

/-- Finite integer dyad: integer n satisfies X ≤ n < 2X exactly. -/
def dyad (X : ℝ) : Finset ℤ := Finset.Ico ⌈X⌉ ⌈2 * X⌉
def R (x : ℝ) : ℕ := ⌈(L x) ^ ((52 : ℝ) / 100)⌉₊
def N (x : ℝ) : ℕ := 2 * R x

def kernelComp {α : Type*} (K H : α → α → ℂ) (a b : α) : ℂ := ∑' z, K a z * H z b

def kernelPower {α : Type*} (K : α → α → ℂ) : ℕ → α → α → ℂ
  | 0, a, b => if a = b then 1 else 0
  | n + 1, a, b => kernelComp K (kernelPower K n) a b

namespace Model
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)
def adjointKernel (a b : A.State) : ℂ := star (A.physicalKernel false b a)
def rootMoment (r : ℕ) (n : ℤ) : ℝ :=
  (∑ a : A.Labels, ∑ b : A.Labels, (A.stateMass (n, a) : ℂ) *
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) r (n, a) (n, b)).re

def averageMoment (x X : ℝ) : ℝ :=
  ((dyad X).card : ℝ)⁻¹ * ∑ n ∈ dyad X, A.rootMoment (R x) n

/-- Finite-support functions suffice since I contains finitely many mark lists. -/
def pair (s t : Finset A.State) (f g : A.State → ℂ) : ℂ :=
  ∑ a ∈ s, ∑ b ∈ t, (A.stateMass a : ℂ) * star (f a) * A.physicalKernel false a b * g b

def normSq (s : Finset A.State) (f : A.State → ℂ) : ℝ :=
  ∑ z ∈ s, A.stateMass z * ‖f z‖ ^ 2
end Model

namespace PrimeGroups
variable (P : PrimeGroups)
abbrev GroupPrime := {p : ℕ // p ∈ P.allPrimes}
abbrev Residues := (p : P.GroupPrime) → Fin p.val

def pathFactor (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ) : ℝ :=
  ∏ p ∈ P.allPrimes, ∏ i : Fin (n + 1),
    if p ∈ active i then (if (p : ℤ) ∣ z + h i then 1 else 0)
    else if (p : ℤ) ∣ z + h i then q i else 1

def residuePathFactor (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (y : P.Residues) : ℝ :=
  ∏ p : P.GroupPrime, ∏ i : Fin (n + 1),
    if p.val ∈ active i then (if (p.val : ℤ) ∣ (y p).val + h i then 1 else 0)
    else if (p.val : ℤ) ∣ (y p).val + h i then q i else 1

def residueExpectation (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) : ℝ :=
  (Fintype.card P.Residues : ℝ)⁻¹ * ∑ y : P.Residues, P.residuePathFactor n q h active y
end PrimeGroups

def visitQ (q : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 ∨ i.val = n then Real.sqrt q else q

/-- Dual finite-support formulation of the L² norm, valid also for countable states.
K already includes target integration. Positive masses are the inner-product measure. -/
def NormBound {α : Type*} (mass : α → ℝ) (K : α → α → ℂ) (C : ℝ) : Prop :=
  ∀ (s t : Finset α) (f g : α → ℂ),
    ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
      C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)

/-- eq:lifespan-baseline and its tilted label weights. -/
def eta (F : FixedData) (n : ℕ) (i : Fin (n + 1)) : ℝ := 1 - visitQ F.q n i
def baselinePrime (F : FixedData) (n p : ℕ) : ℝ :=
  1 - (p : ℝ)⁻¹ * ∑ i : Fin (n + 1), eta F n i

def tiltedMu (F : FixedData) (P : PrimeGroups) (n : ℕ) (g : P.Group) (p : P.Prime g) : ℝ :=
  (P.V g * p.val * baselinePrime F n p.val)⁻¹

def bigBaseline (F : FixedData) (P : PrimeGroups) (n : ℕ) : ℝ :=
  ∏ g ∈ P.bigGroups, ∏ p ∈ P.primes g, baselinePrime F n p

def omissionNumber (F : FixedData) (P : PrimeGroups) (J : ℕ) : ℕ :=
  Nat.choose (J + F.ell) F.ell ^ P.smallGroups.card

def memoryCutoff (x : ℝ) : ℕ := ⌈(L x) ^ (2 : ℕ)⌉₊

namespace PrimeGroups
variable (P : PrimeGroups)
abbrev SmallGroup := {g : P.Group // P.big g = false}
instance primeNeZero (g : P.Group) (p : P.Prime g) : NeZero p.val :=
  ⟨(P.prime g p.val p.property).ne_zero⟩
abbrev SmallResidues := (g : P.SmallGroup) → (p : P.Prime g.val) → ZMod p.val
abbrev Particle (g : P.Group) := (p : P.Prime g) × ZMod p.val
abbrev Memory (g : P.Group) := Multiset (P.Particle g)
abbrev MemoryState (M : ℕ) := P.SmallResidues × P.Labels M × ((g : P.BigGroup) → P.Memory g.val)

def smallPhysical {M : ℕ} (y : P.SmallResidues) (a : P.Labels M) : Prop :=
  ∀ g : P.SmallGroup, Function.Injective (a g.val) ∧ ∀ i, y g (a g.val i) = 0

def memorySize {M : ℕ} (z : P.MemoryState M) : ℕ := ∑ g, (z.2.2 g).card
def memoryWeight {M : ℕ} (v : ℝ) (z : P.MemoryState M) : ℝ := v ^ P.memorySize z

def emptyBoundary {M : ℕ} (z : P.MemoryState M) : ℂ :=
  if ∀ g, z.2.2 g = 0 then 1 else 0

/-- Pushforward of λ^j/j! from ordered particles to their multiset.
The denominator keeps the index multiplicities of coincident particles. -/
def groupMemoryMass (F : FixedData) (n : ℕ) (g : P.Group) (z : P.Memory g) : ℝ :=
  (z.map (fun u => tiltedMu F P n g u.1)).prod /
    ∏ u ∈ z.toFinset, ((z.count u).factorial : ℝ)

def memoryMass (F : FixedData) (J n : ℕ) (z : P.MemoryState (J + F.ell)) : ℝ :=
  if P.smallPhysical z.1 z.2.1 then
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
      (∏ g : P.BigGroup, ∏ i, tiltedMu F P n g.val (z.2.1 g.val i)) *
      ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (z.2.2 g)
  else 0
end PrimeGroups

/-- Absolute row and column certificates require convergence of their sums. -/
def WeightedBounds {α : Type*} (mass w : α → ℝ) (K : α → α → ℂ) (C : ℝ) : Prop :=
  (∀ a, Summable (fun b => ‖K a b‖ * w b) ∧
    ∑' b, ‖K a b‖ * w b ≤ C * w a) ∧
  (∀ b, Summable (fun a => mass a * ‖K a b‖ * w a) ∧
    ∑' a, mass a * ‖K a b‖ * w a ≤ C * mass b * w b)

def projectKernel {α : Type*} (keep : α → Prop) (K : α → α → ℂ) (a b : α) : ℂ :=
  if keep a ∧ keep b then K a b else 0

/-- Birth collections are disjoint nonsingleton blocks of potential addresses. -/
def BirthCollection {a : ℕ} (π : Finset (Finset (Fin a))) : Prop :=
  (∀ B ∈ π, 2 ≤ B.card) ∧ (π : Set (Finset (Fin a))).Pairwise Disjoint

/-- Equality rank adds |B|-1 separately for each block. -/
def birthRank {a : ℕ} (π : Finset (Finset (Fin a))) : ℕ := ∑ B ∈ π, (B.card - 1)

def birthMobius {a : ℕ} (π : Finset (Finset (Fin a))) : ℤ :=
  ∏ B ∈ π, (-1 : ℤ) ^ (B.card - 1) * (Nat.factorial (B.card - 1) : ℤ)

def birthEvent {a : ℕ} (performed : Finset (Fin a)) (value : Fin a → ℕ)
    (π : Finset (Finset (Fin a))) : Prop :=
  ∀ B ∈ π, B ⊆ performed ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j


end Erdos821.S2

end
end

-- Source module Erdos821.S2.CycleBlocks
section
/-! Cycle supports as disjoint blocks of birth addresses. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2

def cycleBirthBlocks {a : ℕ} (σ : Equiv.Perm (Fin a)) : Finset (Finset (Fin a)) :=
  σ.cycleFactorsFinset.image Equiv.Perm.support

theorem cycleBirthBlocks_collection {a : ℕ} (σ : Equiv.Perm (Fin a)) :
    BirthCollection (cycleBirthBlocks σ) := by
  classical
  constructor
  · intro B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  · intro B hB C hC hBC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hC
    have hcd : c ≠ d := fun h => hBC (congrArg Equiv.Perm.support h)
    exact (σ.cycleFactorsFinset_pairwise_disjoint hc hd hcd).disjoint_support

theorem cycleBirthBlocks_union {a : ℕ} (σ : Equiv.Perm (Fin a)) :
    (cycleBirthBlocks σ).biUnion id = σ.support := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨B, hB, hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset).mpr ⟨c, hc, hi⟩
  · intro hi
    obtain ⟨c, hc, hi⟩ := (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset).mp hi
    exact Finset.mem_biUnion.mpr ⟨c.support, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hi⟩

/-- A block event records exactly the supported, value-preserving cycles. -/
theorem cycleBirthBlocks_event {a : ℕ} (σ : Equiv.Perm (Fin a))
    (performed : Finset (Fin a)) (value : Fin a → ℕ) :
    birthEvent performed value (cycleBirthBlocks σ) ↔
      σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i := by
  classical
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨c, hc, hi⟩ :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
      exact (h c.support (Finset.mem_image.mpr ⟨c, hc, rfl⟩)).1 hi
    · intro i
      by_cases hi : σ i = i
      · rw [hi]
      · obtain ⟨c, hc, hic⟩ :=
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
            (Equiv.Perm.mem_support.mpr hi)
        have hci := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hic
        rw [← hci]
        exact (h c.support (Finset.mem_image.mpr ⟨c, hc, rfl⟩)).2
          (c i) (Equiv.Perm.apply_mem_support.mpr hic) i hic
  · rintro ⟨hs, hv⟩ B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    constructor
    · exact (Equiv.Perm.mem_cycleFactorsFinset_support_le hc).trans hs
    · intro i hi j hj
      have hcv : ∀ x, value (c x) = value x := by
        intro x
        by_cases hx : x ∈ c.support
        · rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]
          exact hv x
        · rw [Equiv.Perm.notMem_support.mp hx]
      have hp : ∀ n : ℕ, ∀ x, value ((c ^ n) x) = value x := by
        intro n
        induction n with
        | zero => intro x; rfl
        | succ n ih =>
          intro x
          rw [pow_succ, Equiv.Perm.mul_apply, ih, hcv]
      obtain ⟨n, hn⟩ :=
        ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.sameCycle
          (Equiv.Perm.mem_support.mp hi) (Equiv.Perm.mem_support.mp hj)).exists_nat_pow_eq
      rw [← hn]
      exact (hp n i).symm

/-- Every equality of rank r involves at most 2r addresses. -/
theorem birth_support_le {a : ℕ} (π : Finset (Finset (Fin a))) (hπ : BirthCollection π) :
    (π.biUnion id).card ≤ 2 * birthRank π := by
  classical
  calc
    (π.biUnion id).card ≤ ∑ B ∈ π, B.card := Finset.card_biUnion_le
    _ ≤ ∑ B ∈ π, 2 * (B.card - 1) := by
      apply Finset.sum_le_sum
      intro B hB
      have hB' := hπ.1 B hB
      omega
    _ = 2 * birthRank π := by
      unfold birthRank
      exact (Finset.mul_sum π (fun B => B.card - 1) 2).symm


end Erdos821.S2

end
end

-- Source module Erdos821.S2.CycleCounts
section
/-! Counting cycles on a prescribed support by fixing their first address. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

variable {α : Type*} [Fintype α] [DecidableEq α]

def cyclesOn (B : Finset α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter (fun c => c.IsCycle ∧ c.support = B)

def tailOrders (B : Finset α) (x : α) : Finset (List α) :=
  (B.erase x).toList.permutations.toFinset

lemma tailOrders_properties (B : Finset α) (x : α) (hx : x ∈ B)
    (l : List α) (hl : l ∈ tailOrders B x) :
    l.Nodup ∧ x ∉ l ∧ l.toFinset = B.erase x ∧ l.length = B.card - 1 := by
  have hp := List.mem_permutations.mp (List.mem_toFinset.mp hl)
  have hn : l.Nodup := hp.nodup_iff.mpr (B.erase x).nodup_toList
  have hs : l.toFinset = B.erase x := by
    ext y
    simpa only [List.mem_toFinset, Finset.mem_toList] using
      (hp.mem_iff : y ∈ l ↔ y ∈ (B.erase x).toList)
  refine ⟨hn, ?_, hs, ?_⟩
  · intro hxl
    have hxm : x ∈ l.toFinset := List.mem_toFinset.mpr hxl
    rw [hs] at hxm
    exact Finset.notMem_erase x B hxm
  · rw [hp.length_eq, Finset.length_toList, Finset.card_erase_of_mem hx]

lemma anchoredCycle_properties (B : Finset α) (x : α) (hx : x ∈ B)
    (hB : 2 ≤ B.card) (l : List α) (hl : l ∈ tailOrders B x) :
    (x :: l).Nodup ∧ 2 ≤ (x :: l).length ∧
      (x :: l).formPerm.IsCycle ∧ (x :: l).formPerm.support = B ∧
      (x :: l).formPerm.toList x = x :: l := by
  obtain ⟨hn, hxl, hs, hlen⟩ := tailOrders_properties B x hx l hl
  have hn' : (x :: l).Nodup := List.nodup_cons.mpr ⟨hxl, hn⟩
  have hlen' : 2 ≤ (x :: l).length := by simp only [List.length_cons, hlen]; omega
  have hs' : (x :: l).toFinset = B := by
    simp only [List.toFinset_cons, hs, Finset.insert_erase hx]
  refine ⟨hn', hlen', List.isCycle_formPerm hn' hlen', ?_, ?_⟩
  · rw [List.support_formPerm_of_nodup _ hn', hs']
    intro y hy
    have := congrArg List.length hy
    simp only [List.length_cons, List.length_nil] at this
    omega
  · simpa using Equiv.Perm.toList_formPerm_nontrivial (x :: l) hlen' hn'

lemma anchoredCycle_image (B : Finset α) (x : α) (hx : x ∈ B)
    (hB : 2 ≤ B.card) :
    (tailOrders B x).image (fun l => (x :: l).formPerm) = cyclesOn B := by
  ext c
  constructor
  · intro hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
    have hp := anchoredCycle_properties B x hx hB l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1, hp.2.2.2.1⟩
  · intro hc
    obtain ⟨_, hcyc, hs⟩ := Finset.mem_filter.mp hc
    have hx' : x ∈ c.support := by simpa only [hs] using hx
    have hlist : (c.toList x).toFinset = B := by
      rw [← hs]
      ext y
      simp only [List.mem_toFinset, Equiv.Perm.mem_toList_iff]
      constructor
      · rintro ⟨hxy, _⟩
        exact hxy.mem_support_iff.mp hx'
      · intro hy
        exact ⟨hcyc.sameCycle (Equiv.Perm.mem_support.mp hx')
          (Equiv.Perm.mem_support.mp hy), hx'⟩
    cases heq : c.toList x with
    | nil =>
      have := Equiv.Perm.toList_eq_nil_iff.mp heq
      exact False.elim (this hx')
    | cons y l =>
      have hy : y = x := by
        simpa only [heq, List.getElem_cons_zero] using c.toList_getElem_zero x hx'
      subst y
      have hnodup : (x :: l).Nodup := by simpa only [heq] using c.nodup_toList x
      have hn : l.Nodup := (List.nodup_cons.mp hnodup).2
      have hxl : x ∉ l := (List.nodup_cons.mp hnodup).1
      have hs' : insert x l.toFinset = B := by
        simpa only [heq, List.toFinset_cons] using hlist
      have htail : l.toFinset = B.erase x := by
        rw [← hs']
        simp only [Finset.erase_insert_eq_erase]
        exact (Finset.erase_eq_of_notMem (by simpa using hxl)).symm
      have hl : l ∈ tailOrders B x := by
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        apply List.perm_of_nodup_nodup_toFinset_eq hn (B.erase x).nodup_toList
        simpa only [Finset.toList_toFinset] using htail
      have hcform : (x :: l).formPerm = c := by
        rw [← heq, Equiv.Perm.formPerm_toList, hcyc.cycleOf_eq (Equiv.Perm.mem_support.mp hx')]
      exact Finset.mem_image.mpr ⟨l, hl, hcform⟩

lemma anchoredCycle_injective (B : Finset α) (x : α) (hx : x ∈ B)
    (hB : 2 ≤ B.card) :
    Set.InjOn (fun l : List α => (x :: l).formPerm) (tailOrders B x) := by
  intro l hl l' hl' h
  have h1 := (anchoredCycle_properties B x hx hB l hl).2.2.2.2
  have h2 := (anchoredCycle_properties B x hx hB l' hl').2.2.2.2
  have he := congrArg (fun c : Equiv.Perm α => c.toList x) h
  rw [h1, h2] at he
  exact List.cons.inj he |>.2

/-- There are (|B|-1)! cycles with prescribed support B. -/
theorem cyclesOn_card (B : Finset α) (hB : 2 ≤ B.card) :
    (cyclesOn B).card = (B.card - 1).factorial := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  rw [← anchoredCycle_image B x hx hB,
    Finset.card_image_of_injOn (anchoredCycle_injective B x hx hB)]
  unfold tailOrders
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (B.erase x).nodup_toList),
    List.length_permutations, Finset.length_toList, Finset.card_erase_of_mem hx]


end Erdos821.S2

end
end

-- Source module Erdos821.S2.CycleSigns
section
/-! Equality rank and the signs of cycle decompositions. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2

/-- Rank plus the number of nonsingleton blocks is the number of addresses used. -/
theorem birthRank_add_card {a : ℕ} (π : Finset (Finset (Fin a)))
    (hπ : BirthCollection π) :
    birthRank π + π.card = (π.biUnion id).card := by
  classical
  have he : (∑ B ∈ π, B.card) = birthRank π + π.card := by
    calc
      (∑ B ∈ π, B.card) = ∑ B ∈ π, (B.card - 1 + 1) := by
        apply Finset.sum_congr rfl
        intro B hB
        have := hπ.1 B hB
        omega
      _ = birthRank π + π.card := by
        simp [birthRank, Finset.sum_add_distrib]
  exact he.symm.trans (Finset.card_biUnion hπ.2).symm

theorem cycleFactors_support_injective {a : ℕ} (σ : Equiv.Perm (Fin a)) :
    Set.InjOn (fun c : Equiv.Perm (Fin a) => c.support)
      (σ.cycleFactorsFinset : Set (Equiv.Perm (Fin a))) := by
  classical
  intro c hc d hd hsd
  by_contra hcd
  have hdis := (σ.cycleFactorsFinset_pairwise_disjoint hc hd hcd).disjoint_support
  have hempty : c.support = ∅ := by
    have hdis' : Disjoint c.support c.support := by simpa only [← hsd] using hdis
    exact disjoint_self.mp hdis'
  have hcard := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  simp [hempty] at hcard

theorem cycleBirthBlocks_card {a : ℕ} (σ : Equiv.Perm (Fin a)) :
    (cycleBirthBlocks σ).card = σ.cycleFactorsFinset.card := by
  classical
  exact Finset.card_image_of_injOn (cycleFactors_support_injective σ)

theorem cycleBirthBlocks_rank_add_card {a : ℕ} (σ : Equiv.Perm (Fin a)) :
    birthRank (cycleBirthBlocks σ) + σ.cycleFactorsFinset.card = σ.support.card := by
  simpa only [cycleBirthBlocks_card, cycleBirthBlocks_union] using
    birthRank_add_card (cycleBirthBlocks σ) (cycleBirthBlocks_collection σ)

/-- The sign of a permutation is (-1) to its equality rank. -/
theorem cycleBirthBlocks_sign {a : ℕ} (σ : Equiv.Perm (Fin a)) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ birthRank (cycleBirthBlocks σ) := by
  classical
  have hs : (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ (σ.support.card + σ.cycleFactorsFinset.card) := by
    have hp := congrArg (fun u : ℤˣ => (u : ℤ)) (Equiv.Perm.sign_of_cycleType σ)
    rw [Equiv.Perm.sum_cycleType] at hp
    simpa [Equiv.Perm.cycleType] using hp
  have he : σ.support.card + σ.cycleFactorsFinset.card =
      birthRank (cycleBirthBlocks σ) + 2 * σ.cycleFactorsFinset.card := by
    have := cycleBirthBlocks_rank_add_card σ
    omega
  rw [hs, he, pow_add, pow_mul]
  simp


end Erdos821.S2

end
end

-- Source module Erdos821.S2.CycleFibers
section
/-! The factorial fibers of the cycle-support map. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

abbrev CycleChoices {a : ℕ} (π : Finset (Finset (Fin a))) :=
  (B : π) → {c : Equiv.Perm (Fin a) // c ∈ cyclesOn B.val}

lemma cycleChoice_spec {a : ℕ} {π : Finset (Finset (Fin a))}
    (τ : CycleChoices π) (B : π) : (τ B).val.IsCycle ∧ (τ B).val.support = B.val :=
  (Finset.mem_filter.mp (τ B).property).2

def cycleSelection {a : ℕ} {π : Finset (Finset (Fin a))} (τ : CycleChoices π) :
    Finset (Equiv.Perm (Fin a)) := Finset.univ.image (fun B : π => (τ B).val)

lemma cycleSelection_disjoint {a : ℕ} {π : Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (τ : CycleChoices π) :
    (cycleSelection τ : Set (Equiv.Perm (Fin a))).Pairwise Equiv.Perm.Disjoint := by
  intro c hc d hd hcd
  obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hd
  have hBC : B.val ≠ C.val := by
    intro h
    exact hcd (congrArg (fun B : π => (τ B).val) (Subtype.ext h))
  apply Equiv.Perm.disjoint_iff_disjoint_support.mpr
  rw [(cycleChoice_spec τ B).2, (cycleChoice_spec τ C).2]
  exact hπ.2 B.property C.property hBC

def cycleProduct {a : ℕ} {π : Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (τ : CycleChoices π) : Equiv.Perm (Fin a) :=
  (cycleSelection τ).noncommProd id ((cycleSelection_disjoint hπ τ).mono' fun _ _ h => h.commute)

lemma cycleProduct_factors {a : ℕ} {π : Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (τ : CycleChoices π) :
    (cycleProduct hπ τ).cycleFactorsFinset = cycleSelection τ := by
  apply Equiv.Perm.cycleFactorsFinset_eq_finset.mpr
  constructor
  · intro c hc
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
    exact (cycleChoice_spec τ B).1
  · exact ⟨cycleSelection_disjoint hπ τ, rfl⟩

lemma cycleProduct_blocks {a : ℕ} {π : Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (τ : CycleChoices π) :
    cycleBirthBlocks (cycleProduct hπ τ) = π := by
  unfold cycleBirthBlocks
  rw [cycleProduct_factors]
  ext B
  constructor
  · intro hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hc
    simpa only [(cycleChoice_spec τ C).2] using C.property
  · intro hB
    let C : π := ⟨B, hB⟩
    exact Finset.mem_image.mpr ⟨(τ C).val,
      Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩, (cycleChoice_spec τ C).2⟩

lemma cycleProduct_injective {a : ℕ} {π : Finset (Finset (Fin a))}
    (hπ : BirthCollection π) : Function.Injective (cycleProduct hπ) := by
  intro τ τ' h
  have hsets : cycleSelection τ = cycleSelection τ' := by
    rw [← cycleProduct_factors hπ τ, ← cycleProduct_factors hπ τ', h]
  funext B
  apply Subtype.ext
  have hc : (τ B).val ∈ cycleSelection τ' := by
    rw [← hsets]
    exact Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩
  obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hc
  have hCB : C = B := by
    apply Subtype.ext
    have hs := congrArg Equiv.Perm.support hC
    simpa only [(cycleChoice_spec τ' C).2, (cycleChoice_spec τ B).2] using hs
  subst C
  exact hC.symm

lemma exists_cycleChoices {a : ℕ} {π : Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (σ : Equiv.Perm (Fin a))
    (hσ : cycleBirthBlocks σ = π) : ∃ τ : CycleChoices π, cycleProduct hπ τ = σ := by
  have hex : ∀ B : π, ∃ c : Equiv.Perm (Fin a),
      c ∈ σ.cycleFactorsFinset ∧ c.support = B.val := by
    intro B
    have hB : B.val ∈ cycleBirthBlocks σ := by rw [hσ]; exact B.property
    exact Finset.mem_image.mp hB
  choose c hc hs using hex
  let τ : CycleChoices π := fun B => ⟨c B, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hc B)).1, hs B⟩⟩
  have hsel : cycleSelection τ = σ.cycleFactorsFinset := by
    ext d
    constructor
    · intro hd
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hd
      exact hc B
    · intro hd
      let B : π := ⟨d.support, by rw [← hσ]; exact Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
      have he : c B = d := cycleFactors_support_injective σ (hc B) hd (hs B)
      exact Finset.mem_image.mpr ⟨B, Finset.mem_univ _, he⟩
  refine ⟨τ, ?_⟩
  apply Equiv.Perm.cycleFactorsFinset_injective
  exact (cycleProduct_factors hπ τ).trans hsel

def permutationsWithBlocks {a : ℕ} (π : Finset (Finset (Fin a))) :
    Finset (Equiv.Perm (Fin a)) := Finset.univ.filter (fun σ => cycleBirthBlocks σ = π)

/-- The fiber over a block collection has exactly the product of cycle factorials. -/
theorem permutationsWithBlocks_card {a : ℕ} (π : Finset (Finset (Fin a)))
    (hπ : BirthCollection π) :
    (permutationsWithBlocks π).card = ∏ B ∈ π, (B.card - 1).factorial := by
  have himage : Finset.univ.image (cycleProduct hπ) = permutationsWithBlocks π := by
    ext σ
    constructor
    · intro h
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycleProduct_blocks hπ τ⟩
    · intro h
      obtain ⟨_, hσ⟩ := Finset.mem_filter.mp h
      obtain ⟨τ, rfl⟩ := exists_cycleChoices hπ σ hσ
      exact Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩
  rw [← himage, Finset.card_image_of_injOn (cycleProduct_injective hπ).injOn, Finset.card_univ]
  calc
    Fintype.card (CycleChoices π) = ∏ B : π, (cyclesOn B.val).card := by
      simp only [CycleChoices, Fintype.card_pi, Fintype.card_coe]
    _ = ∏ B : π, (B.val.card - 1).factorial := by
      apply Finset.prod_congr rfl
      intro B _
      exact cyclesOn_card B.val (hπ.1 B.val B.property)
    _ = ∏ B ∈ π, (B.card - 1).factorial := by
      exact Finset.prod_coe_sort π (fun B => (B.card - 1).factorial)


end Erdos821.S2

end
end

-- Source module Erdos821.S2.Births
section
/-! Equality-rank combinatorics for the distinct-birth expansion. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2

/-- The sign sum of permutations preserving numerical values is their
injectivity indicator. This is the cancellation step behind the block expansion. -/
theorem value_preserving_sign_sum {α : Type*} [Fintype α] [DecidableEq α]
    (value : α → ℕ) :
    (if Function.Injective value then (1 : ℤ) else 0) =
      ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℤ) *
        ∏ i, (if value (σ i) = value i then (1 : ℤ) else 0) := by
  classical
  let M : Matrix α α ℤ := fun i j => if value i = value j then 1 else 0
  have hdet : (if Function.Injective value then (1 : ℤ) else 0) = M.det := by
    by_cases hv : Function.Injective value
    · have hM : M = 1 := by
        ext i j
        simp only [M, Matrix.one_apply, hv.eq_iff]
      simp [hv, hM]
    · obtain ⟨i, j, hij, hvij⟩ := Function.not_injective_iff.mp hv
      have hr : M i = M j := by
        funext k
        simp [M, hij]
      simp only [hv, ↓reduceIte]
      exact (Matrix.det_zero_of_row_eq hvij hr).symm
  exact hdet.trans (by simpa only [M, Int.cast_id] using Matrix.det_apply' M)


end Erdos821.S2

end
end

-- Source module Erdos821.S2.PerformedSigns
section
/-! Distinctness on performed addresses as a signed permutation sum. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

/-- A permutation supported on performed addresses and preserving their values
has total sign sum one precisely when those values are distinct. -/
theorem performed_value_preserving_sign_sum {α : Type*} [Fintype α] [DecidableEq α]
    (performed : Finset α) (value : α → ℕ) :
    (if Set.InjOn value performed then (1 : ℤ) else 0) =
      ∑ σ : Equiv.Perm α,
        if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
          then (Equiv.Perm.sign σ : ℤ) else 0 := by
  classical
  let M : Matrix α α ℤ := fun r c =>
    if c ∈ performed then (if r ∈ performed ∧ value r = value c then 1 else 0)
    else if r = c then 1 else 0
  have hdet : (if Set.InjOn value performed then (1 : ℤ) else 0) = M.det := by
    by_cases hv : Set.InjOn value performed
    · have hM : M = 1 := by
        ext r c
        by_cases hc : c ∈ performed
        · have he : (r ∈ performed ∧ value r = value c) ↔ r = c := by
            constructor
            · rintro ⟨hr, he⟩
              exact hv hr hc he
            · rintro rfl
              exact ⟨hc, rfl⟩
          simp only [M, if_pos hc, he, Matrix.one_apply]
        · simp only [M, if_neg hc, Matrix.one_apply]
      simp [hv, hM]
    · change ¬ (∀ r ∈ performed, ∀ c ∈ performed, value r = value c → r = c) at hv
      push Not at hv
      obtain ⟨r, hr, c, hc, he, hrc⟩ := hv
      have hrows : M r = M c := by
        funext k
        by_cases hk : k ∈ performed
        · simp [M, hk, hr, hc, he]
        · have hrk : r ≠ k := by rintro rfl; exact hk hr
          have hck : c ≠ k := by rintro rfl; exact hk hc
          simp [M, hk, hrk, hck]
      simp only [show ¬ Set.InjOn value performed from by
        intro h; exact hrc (h hr hc he), ↓reduceIte]
      exact (Matrix.det_zero_of_row_eq hrc hrows).symm
  let cond (σ : Equiv.Perm α) (i : α) : Prop :=
    if i ∈ performed then σ i ∈ performed ∧ value (σ i) = value i else σ i = i
  have hcond (σ : Equiv.Perm α) : (∀ i, cond σ i) ↔
      σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i := by
    constructor
    · intro h
      constructor
      · intro i hi
        by_contra hn
        have hfix : σ i = i := by simpa only [cond, if_neg hn] using h i
        exact Equiv.Perm.mem_support.mp hi hfix
      · intro i
        by_cases hi : i ∈ performed
        · exact (show σ i ∈ performed ∧ value (σ i) = value i from by
            simpa only [cond, if_pos hi] using h i).2
        · have hfix : σ i = i := by simpa only [cond, if_neg hi] using h i
          rw [hfix]
    · rintro ⟨hs, hv⟩ i
      by_cases hi : i ∈ performed
      · have ho : σ i ∈ performed := by
          by_cases hfix : σ i = i
          · simpa only [hfix] using hi
          · exact hs (Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.mem_support.mpr hfix))
        exact (show cond σ i from by simpa only [cond, if_pos hi] using And.intro ho (hv i))
      · have hfix : σ i = i := Equiv.Perm.notMem_support.mp (fun h => hi (hs h))
        simpa only [cond, if_neg hi] using hfix
  have hentry (σ : Equiv.Perm α) (i : α) :
      M (σ i) i = if cond σ i then (1 : ℤ) else 0 := by
    by_cases hi : i ∈ performed <;> simp only [M, cond, hi, ↓reduceIte]
  have hprod (σ : Equiv.Perm α) :
      (∏ i, M (σ i) i) =
        if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i then (1 : ℤ) else 0 := by
    by_cases he : σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
    · have hc := (hcond σ).mpr he
      rw [if_pos he]
      apply Finset.prod_eq_one
      intro i _
      rw [hentry]
      exact if_pos (hc i)
    · have hc : ¬ ∀ i, cond σ i := fun h => he ((hcond σ).mp h)
      obtain ⟨i, hi⟩ := not_forall.mp hc
      rw [if_neg he]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hentry]
      exact if_neg hi

  calc
    _ = M.det := hdet
    _ = _ := by
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      rw [hprod]
      split_ifs <;> simp


end Erdos821.S2

end
end

-- Source module Erdos821.S2.BirthExpansion
section
/-! The exact distinct-birth inclusion-exclusion expansion by equality rank. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

lemma birthMobius_eq_sign_mul_factorials {a : ℕ} (π : Finset (Finset (Fin a))) :
    birthMobius π = (-1 : ℤ) ^ birthRank π *
      ∏ B ∈ π, ((B.card - 1).factorial : ℤ) := by
  simp only [birthMobius, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, birthRank]

lemma permutationsWithBlocks_sign_sum {a : ℕ} (π : Finset (Finset (Fin a)))
    (hπ : BirthCollection π) :
    (∑ σ ∈ permutationsWithBlocks π, (Equiv.Perm.sign σ : ℤ)) = birthMobius π := by
  have hs (σ : Equiv.Perm (Fin a)) (hσ : σ ∈ permutationsWithBlocks π) :
      (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ birthRank π := by
    rw [cycleBirthBlocks_sign, (Finset.mem_filter.mp hσ).2]
  calc
    _ = ∑ σ ∈ permutationsWithBlocks π, (-1 : ℤ) ^ birthRank π :=
      Finset.sum_congr rfl hs
    _ = (permutationsWithBlocks π).card * (-1 : ℤ) ^ birthRank π := by simp
    _ = birthMobius π := by
      rw [permutationsWithBlocks_card π hπ, birthMobius_eq_sign_mul_factorials]
      simp only [Nat.cast_prod]
      exact mul_comm _ _

/-- Distinctness is an exact sum over disjoint nonsingleton blocks.
Unperformed addresses contribute no block conditions. -/
theorem distinct_birth_expansion (a : ℕ) (performed : Finset (Fin a)) (value : Fin a → ℕ) :
    (if Set.InjOn value performed then (1 : ℤ) else 0) =
      ∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        if birthEvent performed value π then birthMobius π else 0 := by
  let C : Finset (Finset (Finset (Fin a))) :=
    Finset.univ.powerset.powerset.filter BirthCollection
  let term (σ : Equiv.Perm (Fin a)) : ℤ :=
    if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
      then (Equiv.Perm.sign σ : ℤ) else 0
  have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin a))), cycleBirthBlocks σ ∈ C := by
    intro σ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, cycleBirthBlocks_collection σ⟩
    intro B _
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hterm (π : Finset (Finset (Fin a))) (σ : Equiv.Perm (Fin a))
      (hσ : σ ∈ permutationsWithBlocks π) :
      term σ = if birthEvent performed value π then (Equiv.Perm.sign σ : ℤ) else 0 := by
    have he := cycleBirthBlocks_event σ performed value
    rw [(Finset.mem_filter.mp hσ).2] at he
    simp only [term, ← he]
  have hfiber (π : Finset (Finset (Fin a))) (hπ : π ∈ C) :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin a) => cycleBirthBlocks σ = π), term σ) =
        if birthEvent performed value π then birthMobius π else 0 := by
    change (∑ σ ∈ permutationsWithBlocks π, term σ) = _
    have hp : BirthCollection π := (Finset.mem_filter.mp hπ).2
    calc
      _ = ∑ σ ∈ permutationsWithBlocks π,
          if birthEvent performed value π then (Equiv.Perm.sign σ : ℤ) else 0 :=
        Finset.sum_congr rfl (hterm π)
      _ = _ := by
        by_cases he : birthEvent performed value π
        · simp only [if_pos he]
          exact permutationsWithBlocks_sign_sum π hp
        · simp only [if_neg he, Finset.sum_const_zero]
  calc
    _ = ∑ σ : Equiv.Perm (Fin a), term σ := by
      refine (performed_value_preserving_sign_sum performed value).trans ?_
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
      · simp only [term, if_pos h]
      · simp only [term, if_neg h]
    _ = ∑ π ∈ C,
        ∑ σ ∈ Finset.univ.filter (fun σ => cycleBirthBlocks σ = π), term σ :=
      (Finset.sum_fiberwise_of_maps_to hmap term).symm
    _ = _ := Finset.sum_congr rfl hfiber


end Erdos821.S2

end
end

-- Source module Erdos821.S2.RankEncoding
section
/-! A rank-r permutation is encoded by r pairs of transposed addresses. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

lemma adjacent_swaps_product {α : Type*} [DecidableEq α] (l : List α) :
    ((l.zip l.tail).map (fun p => Equiv.swap p.1 p.2)).prod = l.formPerm := by
  have hz (l₁ l₂ : List α) :
      ((l₁.zip l₂).map (fun p => Equiv.swap p.1 p.2)) = List.zipWith Equiv.swap l₁ l₂ := by
    induction l₁ generalizing l₂ with
    | nil => simp
    | cons x xs ih =>
      cases l₂ with
      | nil => simp
      | cons y ys => simp [ih]
  exact congrArg List.prod (hz l l.tail)

lemma adjacent_pairs_length {α : Type*} (l : List α) :
    (l.zip l.tail).length = l.length - 1 := by
  simp only [List.length_zip, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)]

lemma cycleRank_sum {a : ℕ} (σ : Equiv.Perm (Fin a)) :
    birthRank (cycleBirthBlocks σ) =
      ∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1) := by
  unfold birthRank cycleBirthBlocks
  rw [Finset.sum_image (cycleFactors_support_injective σ)]

lemma cycleRank_mul_disjoint {a : ℕ} {σ τ : Equiv.Perm (Fin a)}
    (h : σ.Disjoint τ) :
    birthRank (cycleBirthBlocks (σ * τ)) =
      birthRank (cycleBirthBlocks σ) + birthRank (cycleBirthBlocks τ) := by
  rw [cycleRank_sum, h.cycleFactorsFinset_mul_eq_union,
    Finset.sum_union h.disjoint_cycleFactorsFinset, ← cycleRank_sum, ← cycleRank_sum]

/-- A cycle contributes one swap pair for every address except its anchor. -/
theorem exists_rank_swap_pairs {a : ℕ} (σ : Equiv.Perm (Fin a)) :
    ∃ l : List (Fin a × Fin a),
      l.length = birthRank (cycleBirthBlocks σ) ∧
      (l.map (fun p => Equiv.swap p.1 p.2)).prod = σ := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
    refine ⟨[], ?_, rfl⟩
    simp [birthRank, cycleBirthBlocks]
  | base_cycles σ hσ =>
    have hcy := hσ
    obtain ⟨x, hx, _⟩ := hσ
    refine ⟨(σ.toList x).zip (σ.toList x).tail, ?_, ?_⟩
    · rw [adjacent_pairs_length, Equiv.Perm.length_toList, hcy.cycleOf_eq hx]
      simp [birthRank, cycleBirthBlocks, hcy.cycleFactorsFinset_eq_singleton]
    · rw [adjacent_swaps_product, Equiv.Perm.formPerm_toList, hcy.cycleOf_eq hx]
  | induction_disjoint σ τ hd _ ihσ ihτ =>
    obtain ⟨l, hl, hp⟩ := ihσ
    obtain ⟨l', hl', hp'⟩ := ihτ
    refine ⟨l ++ l', ?_, ?_⟩
    · simp only [List.length_append, hl, hl', cycleRank_mul_disjoint hd]
    · rw [List.map_append, List.prod_append, hp, hp']

def rankPermutations (a r : ℕ) : Finset (Equiv.Perm (Fin a)) :=
  Finset.univ.filter (fun σ => birthRank (cycleBirthBlocks σ) = r)

def rankSwapList {a r : ℕ} (σ : rankPermutations a r) : List (Fin a × Fin a) :=
  Classical.choose (exists_rank_swap_pairs σ.val)

lemma rankSwapList_properties {a r : ℕ} (σ : rankPermutations a r) :
    (rankSwapList σ).length = r ∧
      ((rankSwapList σ).map (fun p => Equiv.swap p.1 p.2)).prod = σ.val := by
  have hp := Classical.choose_spec (exists_rank_swap_pairs σ.val)
  exact ⟨hp.1.trans (Finset.mem_filter.mp σ.property).2, hp.2⟩

def swapPairCode {a r : ℕ} (σ : rankPermutations a r) : Fin r → Fin a × Fin a :=
  fun i => (rankSwapList σ).get ⟨i.val, by rw [(rankSwapList_properties σ).1]; exact i.isLt⟩

theorem swapPairCode_injective {a r : ℕ} :
    Function.Injective (@swapPairCode a r) := by
  intro σ τ h
  have hl : rankSwapList σ = rankSwapList τ := by
    apply List.ext_getElem
    · rw [(rankSwapList_properties σ).1, (rankSwapList_properties τ).1]
    · intro i hi hi'
      have hir : i < r := by rw [← (rankSwapList_properties σ).1]; exact hi
      have he := congrArg (fun f : Fin r → Fin a × Fin a => f ⟨i, hir⟩) h
      simpa only [swapPairCode, List.get_eq_getElem] using he
  apply Subtype.ext
  calc
    σ.val = ((rankSwapList σ).map (fun p => Equiv.swap p.1 p.2)).prod :=
      (rankSwapList_properties σ).2.symm
    _ = ((rankSwapList τ).map (fun p => Equiv.swap p.1 p.2)).prod := by rw [hl]
    _ = τ.val := (rankSwapList_properties τ).2

/-- At most a^(2r) permutations have equality rank r. -/
theorem rankPermutations_card_le (a r : ℕ) :
    (rankPermutations a r).card ≤ a ^ (2 * r) := by
  calc
    (rankPermutations a r).card = Fintype.card (rankPermutations a r) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin r → Fin a × Fin a) := Fintype.card_le_of_injective _ swapPairCode_injective
    _ = a ^ (2 * r) := by
      rw [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin]
      rw [← pow_two, ← pow_mul]


end Erdos821.S2

end
end

-- Source module Erdos821.S2.RankCount
section
/-! The total absolute Möbius coefficient at equality rank r. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

lemma birthMobius_natAbs_eq_card {a : ℕ} (π : Finset (Finset (Fin a)))
    (hπ : BirthCollection π) : (birthMobius π).natAbs = (permutationsWithBlocks π).card := by
  rw [birthMobius_eq_sign_mul_factorials, ← Nat.cast_prod]
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast]
  exact (permutationsWithBlocks_card π hπ).symm

/-- Absolute rank-r coefficients count rank-r permutations. -/
theorem rank_coefficient_eq_card (a r : ℕ) :
    (∑ π ∈ Finset.univ.powerset.powerset.filter
      (fun π : Finset (Finset (Fin a)) => BirthCollection π ∧ birthRank π = r),
        (birthMobius π).natAbs) = (rankPermutations a r).card := by
  let C : Finset (Finset (Finset (Fin a))) := Finset.univ.powerset.powerset.filter
    (fun π => BirthCollection π ∧ birthRank π = r)
  have hmap : (rankPermutations a r : Set (Equiv.Perm (Fin a))).MapsTo cycleBirthBlocks C := by
    intro σ hσ
    have hr := (Finset.mem_filter.mp hσ).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, cycleBirthBlocks_collection σ, hr⟩
    intro B _
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hfiber (π : Finset (Finset (Fin a))) (hπ : π ∈ C) :
      (rankPermutations a r).filter (fun σ => cycleBirthBlocks σ = π) = permutationsWithBlocks π := by
    have hr : birthRank π = r := (Finset.mem_filter.mp hπ).2.2
    ext σ
    simp only [rankPermutations, permutationsWithBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨by rw [h, hr], h⟩
  calc
    _ = ∑ π ∈ C, (permutationsWithBlocks π).card := by
      apply Finset.sum_congr rfl
      intro π hπ
      exact birthMobius_natAbs_eq_card π (Finset.mem_filter.mp hπ).2.1
    _ = ∑ π ∈ C, ((rankPermutations a r).filter (fun σ => cycleBirthBlocks σ = π)).card :=
      Finset.sum_congr rfl (fun π hπ => congrArg Finset.card (hfiber π hπ).symm)
    _ = _ := (Finset.card_eq_sum_card_fiberwise hmap).symm

/-- eq:rank-coefficient-count, including rank zero and empty address sets. -/
theorem rank_coefficient_count (a r : ℕ) :
    (∑ π ∈ Finset.univ.powerset.powerset.filter
      (fun π : Finset (Finset (Fin a)) => BirthCollection π ∧ birthRank π = r),
        (birthMobius π).natAbs) ≤ a ^ (2 * r) := by
  rw [rank_coefficient_eq_card]
  exact rankPermutations_card_le a r


end Erdos821.S2

end
end

-- Source module Erdos821.S2.BlueprintBirths
section
/-! Exact P3 blueprint exports for the equality-rank combinatorics. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint.Graph

theorem distinct_birth_expansion_proof : Erdos821.Blueprint.Graph.distinct_birth_expansion_statement := by
  intro a performed value
  let U : Finset (Finset (Finset (Fin a))) := Finset.univ.powerset.powerset
  have hfilter : U.filter Erdos821.S2.BirthCollection = U.filter BirthCollection := by
    ext π
    simp only [Finset.mem_filter, BirthCollection, Erdos821.S2.BirthCollection]
  calc
    _ = ∑ π ∈ U.filter Erdos821.S2.BirthCollection,
        if Erdos821.S2.birthEvent performed value π then Erdos821.S2.birthMobius π else 0 :=
      Erdos821.S2.distinct_birth_expansion a performed value
    _ = _ := by
      apply Finset.sum_congr hfilter
      intro π _
      have he : Erdos821.S2.birthEvent performed value π ↔ birthEvent performed value π := Iff.rfl
      by_cases hp : birthEvent performed value π
      · simp only [if_pos hp, if_pos (he.mpr hp), birthMobius, Erdos821.S2.birthMobius]
      · simp only [if_neg hp, if_neg (fun hs => hp (he.mp hs))]

example : Erdos821.Blueprint.Graph.distinct_birth_expansion_statement := @distinct_birth_expansion_proof

theorem birth_support_le_proof : type_of% @birth_support_le := by
  intro a π hπ
  have hp : Erdos821.S2.BirthCollection π := by
    simpa only [BirthCollection, Erdos821.S2.BirthCollection] using hπ
  simpa only [birthRank, Erdos821.S2.birthRank] using Erdos821.S2.birth_support_le π hp

example : type_of% @birth_support_le := @birth_support_le_proof

theorem rank_coefficient_count_proof : Erdos821.Blueprint.Graph.rank_coefficient_count_statement := by
  intro a r
  let U : Finset (Finset (Finset (Fin a))) := Finset.univ.powerset.powerset
  have hfilter :
      U.filter (fun π => BirthCollection π ∧ birthRank π = r) =
      U.filter (fun π => Erdos821.S2.BirthCollection π ∧ Erdos821.S2.birthRank π = r) := by
    ext π
    constructor
    · intro hp
      obtain ⟨hU, hc, hr⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      exact ⟨hU, hc, hr⟩
    · intro hp
      obtain ⟨hU, hc, hr⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      exact ⟨hU, hc, hr⟩
  rw [hfilter]
  simpa only [birthMobius, Erdos821.S2.birthMobius] using Erdos821.S2.rank_coefficient_count a r

example : Erdos821.Blueprint.Graph.rank_coefficient_count_statement := @rank_coefficient_count_proof

end Erdos821.Blueprint.Graph

end
end

-- Source module Erdos821.S2.HistoryBirths
section
/-! Global distinctness is exactly injectivity on the performed addresses. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem sum_fin_dite {M : Type*} [AddCommMonoid M] (b B : ℕ) (hb : b ≤ B) (f : Fin b → M) :
    (∑ h : Fin B, if hh : h.val < b then f ⟨h.val, hh⟩ else 0) = ∑ h : Fin b, f h := by
  induction B, hb using Nat.le_induction with
  | base =>
      apply Finset.sum_congr rfl
      intro h _
      simp
  | succ B hb ih =>
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.val_castSucc, Fin.val_last, dif_neg (Nat.not_lt.mpr hb), add_zero] using ih

theorem sum_singletons_eq_map {α β : Type*} (s : Finset α) (f : α → β) :
    (∑ a ∈ s, ({f a} : Multiset β)) = s.val.map f := by
  simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using Multiset.sum_map_singleton (s.val.map f)

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem birthValues_eq_addresses (B : ℕ) (hH : H.Truncated B) :
    H.birthValues = ∑ a : BirthAddress P (J + F.ell) n B,
      if H.addressPerformed B a then ({H.addressValue B a} : Multiset ℕ) else 0 := by
  simp only [BirthAddress, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hin (g : P.BigGroup) (h : Fin (J + F.ell)) :
      (if H.addressPerformed B (.inl (g, h)) then
        ({H.addressValue B (.inl (g, h))} : Multiset ℕ) else 0) =
      {((H.before 0).2.1 g.val h).val} := by
    rw [ite_eq_left (show H.addressPerformed B (.inl (g, h)) from True.intro)]
    rfl
  have hf (i : Fin n) (g : P.BigGroup) (h : Fin (J + F.ell)) :
      (if H.addressPerformed B (.inr (.inl (i, g, h))) then
        ({H.addressValue B (.inr (.inl (i, g, h)))} : Multiset ℕ) else 0) =
      if h ∈ H.freshTargetSlots i g then
        {((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).val} else 0 := by
    by_cases hh : h ∈ H.freshTargetSlots i g
    · rw [ite_eq_left (show H.addressPerformed B (.inr (.inl (i, g, h))) from hh), ite_eq_left hh]
      rfl
    · rw [ite_eq_right (show ¬ H.addressPerformed B (.inr (.inl (i, g, h))) from hh), ite_eq_right hh]
  have hg (i : Fin (n + 1)) (g : P.BigGroup) (h : Fin B) :
      (if H.addressPerformed B (.inr (.inr (i, g, h))) then
        ({H.addressValue B (.inr (.inr (i, g, h)))} : Multiset ℕ) else 0) =
      if hh : h.val < ((H.ghost i).2.1 g).val then
        {((H.ghost i).2.2 g ⟨h.val, hh⟩).val} else 0 := by
    by_cases hh : h.val < ((H.ghost i).2.1 g).val
    · rw [ite_eq_left (show H.addressPerformed B (.inr (.inr (i, g, h))) from hh), dite_eq_left hh]
      simp only [addressValue, dite_eq_left hh]
    · rw [ite_eq_right (show ¬ H.addressPerformed B (.inr (.inr (i, g, h))) from hh), dite_eq_right hh]
  have hb (i : Fin (n + 1)) (g : P.BigGroup) :
      (∑ h : Fin B, if hh : h.val < ((H.ghost i).2.1 g).val then
        ({((H.ghost i).2.2 g ⟨h.val, hh⟩).val} : Multiset ℕ) else 0) =
      ∑ h : Fin ((H.ghost i).2.1 g).val, ({((H.ghost i).2.2 g h).val} : Multiset ℕ) :=
    sum_fin_dite ((H.ghost i).2.1 g).val B (H.ghostBatch_le B hH i g)
      (fun h => ({((H.ghost i).2.2 g h).val} : Multiset ℕ))
  simp_rw [hin, hf, hg]
  simp_rw [hb, Finset.sum_ite_mem_eq]
  simp only [birthValues, initialBirthValues, ghostBirthValues, freshBirthValues]
  ac_rfl

theorem birthValues_eq_map (B : ℕ) (hH : H.Truncated B) :
    H.birthValues = (Finset.univ.filter (H.addressPerformed B)).val.map (H.addressValue B) := by
  rw [H.birthValues_eq_addresses B hH, ← Finset.sum_filter, sum_singletons_eq_map]

theorem distinctBirths_iff_addresses (B : ℕ) (hH : H.Truncated B) :
    H.DistinctBirths ↔ Set.InjOn (H.addressValue B)
      (Finset.univ.filter (H.addressPerformed B)) := by
  rw [DistinctBirths, H.birthValues_eq_map B hH]
  exact Multiset.nodup_map_iff_inj_on (Finset.univ.filter (H.addressPerformed B)).nodup

def performedFin (B : ℕ) : Finset (Fin (Fintype.card (BirthAddress P (J + F.ell) n B))) :=
  Finset.univ.filter (fun i => H.addressPerformed B ((Fintype.equivFin _).symm i))

def valueFin (B : ℕ) : Fin (Fintype.card (BirthAddress P (J + F.ell) n B)) → ℕ :=
  fun i => H.addressValue B ((Fintype.equivFin _).symm i)

theorem distinctBirths_iff_fin (B : ℕ) (hH : H.Truncated B) :
    H.DistinctBirths ↔ Set.InjOn (H.valueFin B) (H.performedFin B) := by
  rw [H.distinctBirths_iff_addresses B hH]
  constructor
  · intro hd x hx y hy he
    apply (Fintype.equivFin (BirthAddress P (J + F.ell) n B)).symm.injective
    apply hd
    · simpa [performedFin] using hx
    · simpa [performedFin] using hy
    · exact he
  · intro hd x hx y hy he
    apply (Fintype.equivFin (BirthAddress P (J + F.ell) n B)).injective
    apply hd
    · simpa [performedFin] using hx
    · simpa [performedFin] using hy
    · simpa [valueFin] using he

/-- The generic equality-rank formula applies to the actual global birth rule. -/
theorem distinct_birth_expansion_history (B : ℕ) (hH : H.Truncated B) :
    (if H.DistinctBirths then (1 : ℤ) else 0) =
      ∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        if birthEvent (H.performedFin B) (H.valueFin B) π then birthMobius π else 0 := by
  have he := distinct_birth_expansion_proof _ (H.performedFin B) (H.valueFin B)
  by_cases hd : H.DistinctBirths
  · have hf := (H.distinctBirths_iff_fin B hH).mp hd
    simpa only [ite_eq_left hd, ite_eq_left hf] using he
  · have hf : ¬ Set.InjOn (H.valueFin B) (H.performedFin B) :=
      fun hf => hd ((H.distinctBirths_iff_fin B hH).mpr hf)
    simpa only [ite_eq_right hd, ite_eq_right hf] using he

end MemoryHistory


end Erdos821.S2Core

end
end
