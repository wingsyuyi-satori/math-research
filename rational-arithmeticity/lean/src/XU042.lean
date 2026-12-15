module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU023
public import XU040
public import XU041
public import XUCommon

@[expose] public section

-- Source module Erdos821.S9.BudgetSummation
section
noncomputable section
open scoped BigOperators
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core

theorem assignmentSiftedSum_le_budget
    (C : CandidateData) (x M N A K : ℝ) (jstar : ℕ)
    (hx : 1 ≤ x) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ 5 * x)
    (hK : 0 ≤ K) (hHP : 0 ≤ C.bands.harmonicP x)
    (hmass : ∀ g, 0 < mass (C.bands.groups x) g)
    (hsize : ∀ (m : MicroAssignments C x jstar)
      (marks : GlobalMarkChoices (C.bands.groups x)),
      (assignmentModulus C x jstar m marks : ℝ) ≤ x ^ (1 / 20 : ℝ))
    (hbudget : ∀ (m : MicroAssignments C x jstar)
      (marks : GlobalMarkChoices (C.bands.groups x)),
      assignmentPrimeLower C x jstar m marks →
      assignmentSiftedAverage C x M N jstar m marks ≤
        K * (((((⌈2 * M⌉₊ - ⌈M⌉₊ : ℕ) : ℝ) *
              ((⌈2 * N⌉₊ - ⌈N⌉₊ : ℕ) : ℝ)) /
              (assignmentModulus C x jstar m marks : ℝ)) *
              sieveProduct (W x) ^ 2 * sieveProduct (x ^ C.theta) * C.bands.harmonicP x +
          ((assignmentModulus C x jstar m marks : ℝ) * x ^ (0.1 : ℝ) +
            x ^ (0.59 : ℝ)) * L x ^ A)) :
    assignmentSiftedSum C x M N jstar ≤
      20 * K *
        (x * sieveProduct (W x) ^ 2 * sieveProduct (x ^ C.theta) * C.bands.harmonicP x +
          x ^ (0.64 : ℝ) * L x ^ A) * microHarmonicMass C x jstar := by
  classical
  let H : ℝ := x ^ (1 / 20 : ℝ)
  let area : ℝ := ((⌈2 * M⌉₊ - ⌈M⌉₊ : ℕ) : ℝ) *
    ((⌈2 * N⌉₊ - ⌈N⌉₊ : ℕ) : ℝ)
  let V : ℝ := sieveProduct (W x) ^ 2 * sieveProduct (x ^ C.theta) * C.bands.harmonicP x
  let a : ℝ := K * area * V
  let b : ℝ := K * x ^ (0.1 : ℝ) * L x ^ A
  let c : ℝ := K * x ^ (0.59 : ℝ) * L x ^ A
  let counts := fun (m : MicroAssignments C x jstar)
    (marks : GlobalMarkChoices (C.bands.groups x)) =>
      if assignmentPrimeLower C x jstar m marks then
        assignmentSiftedAverage C x M N jstar m marks else 0
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hL : 0 ≤ L x := Real.log_nonneg hx
  have hV : 0 ≤ V := mul_nonneg
    (mul_nonneg (sq_nonneg _) (sieveProduct_pos _).le) hHP
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hK (by dsimp [area]; positivity)) hV
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcounts m marks : counts m marks ≤
      a / (assignmentModulus C x jstar m marks : ℝ) +
        b * (assignmentModulus C x jstar m marks : ℝ) + c := by
    dsimp [counts]
    by_cases hp : assignmentPrimeLower C x jstar m marks
    · rw [if_pos hp]
      have h := hbudget m marks hp
      convert h using 1 <;> dsimp [a, b, c, V, area] <;> ring
    · rw [if_neg hp]
      exact add_nonneg (add_nonneg (div_nonneg ha (Nat.cast_nonneg _))
        (mul_nonneg hb (Nat.cast_nonneg _))) hc
  have hsum := assignment_sieve_sum_bound C x H a b c jstar
    (by dsimp [H]; positivity) hb hc hmass hsize counts hcounts
  have hsum' : assignmentSiftedSum C x M N jstar ≤
      (a + b * H ^ 2 + c * H) * microHarmonicMass C x jstar := by
    simpa only [assignmentSiftedSum, counts, mul_ite, mul_zero] using hsum
  have hH2 : H ^ 2 = x ^ (0.1 : ℝ) := by
    dsimp [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    norm_num
  have hpow1 : x ^ (0.1 : ℝ) * H ^ 2 ≤ x ^ (0.64 : ℝ) := by
    rw [hH2, ← Real.rpow_add hxpos]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
  have hpow2 : x ^ (0.59 : ℝ) * H = x ^ (0.64 : ℝ) := by
    dsimp [H]
    rw [← Real.rpow_add hxpos]
    norm_num
  have harea : area ≤ 20 * x := dyadic_area_le x M N hx hM hN hMN
  have hmain : a ≤ 20 * K * (x * V) := by
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_right harea (mul_nonneg hK hV)]
  have herr1 : b * H ^ 2 ≤ K * (x ^ (0.64 : ℝ) * L x ^ A) := by
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_right hpow1
      (mul_nonneg hK (Real.rpow_nonneg hL A))]
  have herr2 : c * H = K * (x ^ (0.64 : ℝ) * L x ^ A) := by
    dsimp [c]
    calc
      _ = K * (x ^ (0.59 : ℝ) * H) * L x ^ A := by ring
      _ = _ := by rw [hpow2]; ring
  have hscalar : a + b * H ^ 2 + c * H ≤
      20 * K * (x * V + x ^ (0.64 : ℝ) * L x ^ A) := by
    rw [herr2]
    have hE : 0 ≤ K * (x ^ (0.64 : ℝ) * L x ^ A) := by positivity
    nlinarith [hmain, herr1]
  have hmicro : 0 ≤ microHarmonicMass C x jstar := by
    unfold microHarmonicMass listNormalizer
    positivity
  simpa only [V, mul_assoc] using
    hsum'.trans (mul_le_mul_of_nonneg_right hscalar hmicro)

end Erdos821.S56Core

end
end

-- Source module Erdos821.S9.GeometryBounds
section
noncomputable section
open Filter
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core

theorem geometry_assignment_bounds_eventually
    (C : CandidateData) (δ : ℝ) (hC : C.Geometry δ) :
    ∀ᶠ x : ℝ in atTop,
      (∀ g, 0 < mass (C.bands.groups x) g) ∧
      ∀ (jstar : ℕ) (m : MicroAssignments C x jstar)
        (marks : GlobalMarkChoices (C.bands.groups x)),
        (assignmentModulus C x jstar m marks : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
  rcases hC.1 with ⟨_, _, _, _, _, _, _, _, cmin, cmax, _, _, hvalid⟩
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hpow : Tendsto (fun x : ℝ => L x ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hL
  filter_upwards [hvalid, eventually_gt_atTop (1 : ℝ),
    hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hpow.eventually (eventually_ge_atTop (2000 * C.bands.geometry.C₀))]
    with x hv hx hxL hxpow
  refine ⟨?_, ?_⟩
  · intro g
    exact C.bands.geometry.positive.2.2.1.trans_le (hv.1.2.2.1 g).1
  · intro jstar m marks
    exact assignmentModulus_le_x_one_twentieth C δ x jstar hC hv.1 hx hxL hxpow m marks

end Erdos821.S56Core

end
end

-- Source module Erdos821.S9.NormalizationTask
section
noncomputable section
open Filter
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- Convert the aggregated sieve main term and power-saving error to the
frozen candidate mass. The comparison constant precedes jstar. -/
def BalancedNormalizationTask : Prop :=
  ∀ (hc : ClassicalInputs) (δ : ℝ) (C : CandidateData),
    C.Geometry δ → C.Bounds δ → ∀ A K : ℝ, 0 < K →
    ∃ K' : ℝ, 0 < K' ∧ ∀ jstar : ℕ, C.j₀ ≤ jstar →
      ∀ᶠ x : ℝ in atTop,
        K * (x * sieveProduct (W x) ^ 2 * sieveProduct (x ^ C.theta) *
                C.bands.harmonicQ x jstar * C.bands.harmonicP x +
            x ^ (0.64 : ℝ) * L x ^ A * C.bands.harmonicQ x jstar) ≤
          K' * C.mass x jstar * sieveProduct (W x) ^ 2

end Erdos821.S56Core

end
end

-- Source module Erdos821.S9.ConditionalAssembly
section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core

theorem balanced_rough_bound_of_tasks
    (hdiv : DivisorCompensationTask) (hmask : MaskHarmonicPTask)
    (hbudget : PairSieveBudgetTask) (hbridge : AssignmentSiftedBridgeTask)
    (hnormalize : BalancedNormalizationTask)
    (hc : ClassicalInputs) (hs : SieveInputs) (δ : ℝ) (C : CandidateData)
    (hC : C.Geometry δ) (hb : C.Bounds δ) : BalancedRoughBound C := by
  obtain ⟨A, K, hK, hBudget⟩ := hbudget hc hs hdiv hmask δ C hC
  obtain ⟨B, hB, hBridge⟩ := hbridge δ C hC hb
  let CQ : ℝ := ((Fintype.card (MacroSlotIndex C)).factorial : ℝ) *
    (12 : ℝ) ^ (C.micro * C.bands.r₀)
  have hCQ : 0 < CQ := by dsimp [CQ]; positivity
  let Kpre : ℝ := B * (20 * K) * CQ
  have hKpre : 0 < Kpre := by dsimp [Kpre]; positivity
  obtain ⟨Kfinal, hKfinal, hNormalize⟩ := hnormalize hc δ C hC hb A Kpre hKpre
  refine ⟨Kfinal, hKfinal, ?_⟩
  intro jstar hj
  have hmicro : C.micro ≤ jstar := by
    have hmicro0 : C.micro ≤ C.j₀ := by
      rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
      exact hm
    exact hmicro0.trans hj
  obtain ⟨Kc, CA, cmin, cmax, _, _, _, hBounds⟩ := hb
  filter_upwards [hBudget, geometry_assignment_bounds_eventually C δ hC,
    Erdos821.P7Core.geometry_harmonicP_ge_one C δ hC, hBounds jstar hj,
    hBridge jstar hj, microHarmonicMass_le_harmonicQ_eventually hc C δ hC jstar hmicro,
    hNormalize jstar hj, eventually_ge_atTop (1 : ℝ)]
    with x hBudgetX hAssign hHP hBoundsX hBridgeX hQ hNormalizeX hx
  intro M N hMlo hMhi hNlo hNhi
  have hM : 1 ≤ M := (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 0.46)).trans hMlo
  have hN : 1 ≤ N := (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 0.46)).trans hNlo
  by_cases hMN : M * N ≤ 5 * x
  · have hBudgetAssignments (m : MicroAssignments C x jstar)
        (marks : GlobalMarkChoices (C.bands.groups x))
        (hp : assignmentPrimeLower C x jstar m marks) :
        assignmentSiftedAverage C x M N jstar m marks ≤
          K * (((((⌈2 * M⌉₊ - ⌈M⌉₊ : ℕ) : ℝ) *
                ((⌈2 * N⌉₊ - ⌈N⌉₊ : ℕ) : ℝ)) /
                (assignmentModulus C x jstar m marks : ℝ)) *
              sieveProduct (W x) ^ 2 * sieveProduct (x ^ C.theta) * C.bands.harmonicP x +
            ((assignmentModulus C x jstar m marks : ℝ) * x ^ (0.1 : ℝ) +
              x ^ (0.59 : ℝ)) * L x ^ A) := by
      exact hBudgetX M N (assignmentModulus C x jstar m marks)
        (assignmentMaskPrimes C x marks) (assignmentModulus_pos C x jstar m marks)
        (by linarith) (by linarith) hMhi hNhi (hAssign.2 jstar m marks)
        hp Finset.sdiff_subset
    have hSum := assignmentSiftedSum_le_budget C x M N A K jstar hx hM hN hMN
      hK.le (zero_le_one.trans hHP) hAssign.1 (hAssign.2 jstar) hBudgetAssignments
    let V : ℝ := sieveProduct (W x) ^ 2 * sieveProduct (x ^ C.theta) * C.bands.harmonicP x
    have hfactor : 0 ≤ 20 * K * (x * V + x ^ (0.64 : ℝ) * L x ^ A) := by
      have hL : 0 ≤ L x := Real.log_nonneg hx
      have hV : 0 ≤ V := mul_nonneg
        (mul_nonneg (sq_nonneg _) (sieveProduct_pos _).le) (zero_le_one.trans hHP)
      positivity
    calc
      balancedRoughSum C x M N jstar ≤ B * assignmentSiftedSum C x M N jstar :=
        hBridgeX M N
      _ ≤ B * (20 * K * (x * V + x ^ (0.64 : ℝ) * L x ^ A) *
          microHarmonicMass C x jstar) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        simpa only [V, mul_assoc] using hSum
      _ ≤ B * (20 * K * (x * V + x ^ (0.64 : ℝ) * L x ^ A) *
          (CQ * C.bands.harmonicQ x jstar)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hfactor) hB.le
      _ = Kpre *
          (x * sieveProduct (W x) ^ 2 * sieveProduct (x ^ C.theta) *
              C.bands.harmonicQ x jstar * C.bands.harmonicP x +
            x ^ (0.64 : ℝ) * L x ^ A * C.bands.harmonicQ x jstar) := by
        dsimp [Kpre, V]
        ring
      _ ≤ Kfinal * C.mass x jstar * sieveProduct (W x) ^ 2 := hNormalizeX
  · have hzero := balancedRoughSum_eq_zero_of_large_box C x M N jstar hx
      (by linarith) (by linarith) (lt_of_not_ge hMN)
      (fun u hu => (hBoundsX.2.2.2.2.2 u hu).2.1)
    rw [hzero]
    have hmass0 : 0 ≤ C.mass x jstar :=
      (mul_nonneg (zero_le_one.trans hx)
        (Real.rpow_nonneg (Real.log_nonneg hx) (-CA))).trans hBoundsX.1
    positivity

end Erdos821.S56Core

end
end

-- Source module Erdos821.S9Div.DivisorCompensation
section
noncomputable section

open scoped BigOperators
open Filter

namespace Erdos821.S9Div

lemma pairDComp_le_one_add_sixteen_div (p D : ℕ) (hp : 2 ≤ p) (hpd : p ∣ D) :
    Erdos821.P9Core.pairDComp p D ≤ 1 + 16 / (p : ℝ) := by
  have hpR : 0 < (p : ℝ) := by positivity
  have hpR2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hpRm1 : 0 < (p : ℝ) - 1 := by linarith
  have hbase : 0 < 1 - 1 / (p : ℝ) := by
    have hfrac : 1 / (p : ℝ) < 1 := (div_lt_one hpR).2 (by linarith)
    linarith
  have hratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by
    rw [div_le_iff₀ hpRm1]
    field_simp [ne_of_gt hpR]
    nlinarith
  have hratio3 : ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 ≤
      (1 + 2 / (p : ℝ)) ^ 3 := by
    exact pow_le_pow_left₀ (by positivity) hratio 3
  have hcube : (1 + 2 / (p : ℝ)) ^ 3 ≤ 1 + 16 / (p : ℝ) := by
    have hp2sq : 0 < (p : ℝ) ^ 2 := by positivity
    have hp2cube : 0 < (p : ℝ) ^ 3 := by positivity
    field_simp [ne_of_gt hpR]
    nlinarith [sq_nonneg ((p : ℝ) - 2)]
  have hidentity : ((1 - 1 / (p : ℝ)) ^ 3)⁻¹ =
      ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := by
    field_simp [ne_of_gt hpR, ne_of_gt hpRm1, ne_of_gt hbase]
    <;> ring
  rw [Erdos821.P9Core.pairDComp, if_pos hpd, hidentity]
  exact hratio3.trans hcube

lemma divisorCompensation_product_bound (x : ℝ) (D : ℕ) (z : ℝ)
    (hx : 0 < x) (hL : 2 ≤ Erdos821.Blueprint.Analytic.L x) (hD : 0 < D)
    (hDsmall : (D : ℝ) ≤ x ^ (1 / 20 : ℝ))
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ D →
      Erdos821.Blueprint.Analytic.L x ^ (20 : ℕ) ≤ (p : ℝ)) :
    (∏ p ∈ Erdos821.Blueprint.primesUpTo z, Erdos821.P9Core.pairDComp p D) ≤
      Real.exp (16 / Real.log 2) := by
  classical
  let Y : ℝ := Erdos821.Blueprint.Analytic.L x ^ (20 : ℕ)
  let c : ℝ := Real.log 2
  let S : Finset ℕ := (Erdos821.Blueprint.primesUpTo z).filter (fun p => p ∣ D)
  let F : ℕ → ℝ := fun p => ((1 - 1 / (p : ℝ)) ^ 3)⁻¹
  have hc : 0 < c := by
    dsimp [c]
    exact Real.log_pos (by norm_num)
  have hLpos : 0 < Erdos821.Blueprint.Analytic.L x := by linarith
  have hLone : 1 ≤ Erdos821.Blueprint.Analytic.L x := by linarith
  have hpow19 : 1 ≤ Erdos821.Blueprint.Analytic.L x ^ (19 : ℕ) := by
    calc
      1 = (1 : ℝ) ^ (19 : ℕ) := by norm_num
      _ ≤ Erdos821.Blueprint.Analytic.L x ^ (19 : ℕ) := by gcongr
  have hLY : Erdos821.Blueprint.Analytic.L x ≤ Y := by
    dsimp [Y]
    calc
      Erdos821.Blueprint.Analytic.L x = 1 * Erdos821.Blueprint.Analytic.L x := by ring
      _ ≤ Erdos821.Blueprint.Analytic.L x ^ (19 : ℕ) * Erdos821.Blueprint.Analytic.L x :=
        mul_le_mul_of_nonneg_right hpow19 hLpos.le
      _ = Erdos821.Blueprint.Analytic.L x ^ (20 : ℕ) := by ring
  have hY2 : 2 ≤ Y := hL.trans hLY
  have hYpos : 0 < Y := by linarith
  have hSsubset : S ⊆ D.primeFactors := by
    intro p hpS
    have hpQ : p ∈ Erdos821.Blueprint.primesUpTo z := (Finset.mem_filter.mp hpS).1
    have hpD : p ∣ D := (Finset.mem_filter.mp hpS).2
    have hpPrime : p.Prime := by
      change p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime at hpQ
      exact (Finset.mem_filter.mp hpQ).2
    exact (Nat.mem_primeFactors_of_ne_zero hD.ne').2 ⟨hpPrime, hpD⟩
  have hfactor_eq :
      (∏ p ∈ Erdos821.Blueprint.primesUpTo z, Erdos821.P9Core.pairDComp p D) =
        ∏ p ∈ S, F p := by
    dsimp [S, F, Erdos821.P9Core.pairDComp]
    rw [← Finset.prod_filter]
  have hFnonneg : ∀ p ∈ S, 0 ≤ F p := by
    intro p hpS
    have hpPrime : p.Prime := by
      have hpQ : p ∈ Erdos821.Blueprint.primesUpTo z := (Finset.mem_filter.mp hpS).1
      change p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime at hpQ
      exact (Finset.mem_filter.mp hpQ).2
    have hpR2 : 2 ≤ (p : ℝ) := by exact_mod_cast hpPrime.two_le
    have hpR : 0 < (p : ℝ) := by positivity
    have hbase : 0 < 1 - 1 / (p : ℝ) := by
      have hfrac : 1 / (p : ℝ) < 1 := (div_lt_one hpR).2 (by linarith)
      linarith
    dsimp [F]
    positivity
  have hFle : ∀ p ∈ S, F p ≤ 1 + 16 / (p : ℝ) := by
    intro p hpS
    have hpD : p ∣ D := (Finset.mem_filter.mp hpS).2
    have hpQ : p ∈ Erdos821.Blueprint.primesUpTo z := (Finset.mem_filter.mp hpS).1
    have hpPrime : p.Prime := by
      change p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime at hpQ
      exact (Finset.mem_filter.mp hpQ).2
    have hp2 : 2 ≤ p := hpPrime.two_le
    simpa [F, Erdos821.P9Core.pairDComp, hpD] using
      pairDComp_le_one_add_sixteen_div p D hp2 hpD
  have hlocalProd : (∏ p ∈ S, F p) ≤ ∏ p ∈ S, (1 + 16 / (p : ℝ)) :=
    Finset.prod_le_prod₀ hFnonneg hFle
  have hrecip : ∀ p ∈ S, 1 / (p : ℝ) ≤
      Real.log (p : ℝ) / (c * Y) := by
    intro p hpS
    have hpQ : p ∈ Erdos821.Blueprint.primesUpTo z := (Finset.mem_filter.mp hpS).1
    have hpD : p ∣ D := (Finset.mem_filter.mp hpS).2
    have hpPrime : p.Prime := by
      change p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime at hpQ
      exact (Finset.mem_filter.mp hpQ).2
    have hpY : Y ≤ (p : ℝ) := hlarge p hpPrime hpD
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := hY2.trans hpY
    have hlog2 : c ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) hp2
    have hlogp : 0 ≤ Real.log (p : ℝ) := le_trans hc.le hlog2
    have hpR : 0 < (p : ℝ) := by positivity
    have hden : 0 < c * Y := mul_pos hc hYpos
    have hcross : c * Y ≤ Real.log (p : ℝ) * (p : ℝ) :=
      mul_le_mul hlog2 hpY hYpos.le hlogp
    rw [div_le_div_iff₀ hpR hden]
    nlinarith [hcross]
  have hprodNatDvd : (∏ p ∈ S, p) ∣ D :=
    dvd_trans (Finset.prod_dvd_prod_of_subset S D.primeFactors id hSsubset)
      (Nat.prod_primeFactors_dvd D)
  have hprodNatPos : 0 < ∏ p ∈ S, p := by
    apply Finset.prod_pos
    intro p hpS
    have hpPrime := (Nat.mem_primeFactors_of_ne_zero hD.ne').1 (hSsubset hpS) |>.1
    exact hpPrime.pos
  have hprodNatLe : (∏ p ∈ S, p) ≤ D := Nat.le_of_dvd hD hprodNatDvd
  have hcastProd : (∏ p ∈ S, (p : ℝ)) = ((∏ p ∈ S, p : ℕ) : ℝ) := by
    simp [Nat.cast_prod]
  have hlogProd : Real.log (∏ p ∈ S, (p : ℝ)) =
      ∑ p ∈ S, Real.log (p : ℝ) := by
    apply Real.log_prod
    intro p hpS
    have hpPrime := (Nat.mem_primeFactors_of_ne_zero hD.ne').1 (hSsubset hpS) |>.1
    exact_mod_cast hpPrime.ne_zero
  have hlogNatProd : (∑ p ∈ S, Real.log (p : ℝ)) =
      Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    calc
      (∑ p ∈ S, Real.log (p : ℝ)) = Real.log (∏ p ∈ S, (p : ℝ)) := hlogProd.symm
      _ = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by rw [hcastProd]
  have hlogD : Real.log (D : ℝ) ≤ Erdos821.Blueprint.Analytic.L x / 20 := by
    calc
      Real.log (D : ℝ) ≤ Real.log (x ^ (1 / 20 : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr hD) hDsmall
      _ = Erdos821.Blueprint.Analytic.L x / 20 := by
        rw [Real.rpow_def_of_pos hx, Real.log_exp]
        simp [Erdos821.Blueprint.Analytic.L, div_eq_mul_inv, mul_comm]
  have hlogProdLe : Real.log (∏ p ∈ S, (p : ℝ)) ≤
      Erdos821.Blueprint.Analytic.L x / 20 := by
    rw [hcastProd]
    calc
      Real.log ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hprodNatPos) (by exact_mod_cast hprodNatLe)
      _ ≤ Erdos821.Blueprint.Analytic.L x / 20 := hlogD
  have hsumLog : (∑ p ∈ S, Real.log (p : ℝ)) ≤
      Erdos821.Blueprint.Analytic.L x / 20 := by
    rw [← hlogProd]
    exact hlogProdLe
  have hsumComp : (∑ p ∈ S, 16 / (p : ℝ)) ≤
      (16 / (c * Y)) * (Erdos821.Blueprint.Analytic.L x / 20) := by
    calc
      (∑ p ∈ S, 16 / (p : ℝ)) ≤
          ∑ p ∈ S, (16 / (c * Y)) * Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hpS
        calc
          16 / (p : ℝ) = 16 * (1 / (p : ℝ)) := by ring
          _ ≤ 16 * (Real.log (p : ℝ) / (c * Y)) :=
            mul_le_mul_of_nonneg_left (hrecip p hpS) (by norm_num)
          _ = (16 / (c * Y)) * Real.log (p : ℝ) := by ring
      _ = (16 / (c * Y)) * ∑ p ∈ S, Real.log (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (16 / (c * Y)) * (Erdos821.Blueprint.Analytic.L x / 20) :=
        mul_le_mul_of_nonneg_left hsumLog (by positivity)
  have hLdiv : Erdos821.Blueprint.Analytic.L x / (20 * Y) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    nlinarith [hLY]
  have hsumComp' : (∑ p ∈ S, 16 / (p : ℝ)) ≤ 16 / c := by
    calc
      (∑ p ∈ S, 16 / (p : ℝ)) ≤
          (16 / (c * Y)) * (Erdos821.Blueprint.Analytic.L x / 20) := hsumComp
      _ = (16 / c) * (Erdos821.Blueprint.Analytic.L x / (20 * Y)) := by
        field_simp [ne_of_gt hc, ne_of_gt hYpos]
        <;> ring
      _ ≤ (16 / c) * 1 := mul_le_mul_of_nonneg_left hLdiv (by positivity)
      _ = 16 / c := by ring
  have hsmallProd : (∏ p ∈ S, (1 + 16 / (p : ℝ))) ≤
      Real.exp (∑ p ∈ S, 16 / (p : ℝ)) :=
    Real.prod_one_add_le_exp_sum S (fun p => by positivity)
  rw [hfactor_eq]
  calc
    (∏ p ∈ S, F p) ≤ ∏ p ∈ S, (1 + 16 / (p : ℝ)) := hlocalProd
    _ ≤ Real.exp (∑ p ∈ S, 16 / (p : ℝ)) := hsmallProd
    _ ≤ Real.exp (16 / c) := Real.exp_le_exp.mpr hsumComp'

theorem divisorCompensationTask_proof : Erdos821.S56Core.DivisorCompensationTask := by
  let c : ℝ := Real.log 2
  let K : ℝ := Real.exp (16 / c)
  have hc : 0 < c := by
    dsimp [c]
    exact Real.log_pos (by norm_num)
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K, hK, ?_⟩
  have hlogEventually : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have hxEventually : ∀ᶠ x : ℝ in atTop, 0 < x :=
    eventually_gt_atTop 0
  filter_upwards [hlogEventually, hxEventually] with x hlog hx
  intro D z hD hDsmall hlarge
  have hL : 2 ≤ Erdos821.Blueprint.Analytic.L x := by
    simpa [Erdos821.Blueprint.Analytic.L] using hlog
  simpa [K, c] using
    divisorCompensation_product_bound x D z hx hL hD hDsmall hlarge

example : Erdos821.S56Core.DivisorCompensationTask :=
  @divisorCompensationTask_proof


end Erdos821.S9Div

end
end

-- Source module Erdos821.S9Mask.Harmonic
section
/-! Weighted Euler products and the multi-group marked harmonic sum `harmonicP`. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S9Mask
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- Harmonic weight with a prime-dependent damping, once per distinct prime. -/
def wHarm (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (∏ p ∈ n.primeFactors, w p) / (n : ℝ)

theorem wHarm_nonneg (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (n : ℕ) : 0 ≤ wHarm w n := by
  unfold wHarm
  split
  · exact le_rfl
  · exact div_nonneg (Finset.prod_nonneg fun p _ => hw p) (Nat.cast_nonneg _)

theorem wHarm_one (w : ℕ → ℝ) : wHarm w 1 = 1 := by simp [wHarm]

theorem wHarm_mul (w : ℕ → ℝ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    wHarm w (m * n) = wHarm w m * wHarm w n := by
  by_cases hm : m = 0
  · simp [hm, wHarm]
  by_cases hn : n = 0
  · simp [hn, wHarm]
  simp only [wHarm, hm, hn, mul_ne_zero hm hn, ite_false,
    hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors, Nat.cast_mul]
  ring

theorem wHarm_prime_succ (w : ℕ → ℝ) (p a : ℕ) (hp : p.Prime) :
    wHarm w (p ^ (a + 1)) = w p / (p : ℝ) ^ (a + 1) := by
  simp [wHarm, hp.ne_zero, Nat.primeFactors_prime_pow (by omega : a + 1 ≠ 0) hp]

theorem wHarm_prime_hasSum (w : ℕ → ℝ) (p : ℕ) (hp : p.Prime) :
    HasSum (fun a : ℕ => wHarm w (p ^ a)) (1 + w p / ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hr0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hr1 : 1 / (p : ℝ) < 1 := (div_lt_one (by positivity)).mpr hp1
  have hf : 1 - 1 / (p : ℝ) ≠ 0 := by linarith
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  have hgeo := hasSum_geometric_of_lt_one hr0 hr1
  have htail : HasSum (fun a : ℕ => wHarm w (p ^ (a + 1))) (w p / ((p : ℝ) - 1)) := by
    convert hgeo.mul_left (w p / (p : ℝ)) using 1
    · ext a
      rw [wHarm_prime_succ w p a hp]
      simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
      ring
    · field_simp [hp0, hf, hpm]
  have hall : HasSum (fun a : ℕ => wHarm w (p ^ a))
      (wHarm w (p ^ 0) + w p / ((p : ℝ) - 1)) :=
    HasSum.zero_add (f := fun a : ℕ => wHarm w (p ^ a)) htail
  simpa [wHarm_one] using hall

/-- Finite Euler product for a nonnegative prime-dependent damping. -/
theorem wHarm_euler_hasSum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    HasSum (fun n : Nat.factoredNumbers P => wHarm w n)
      (∏ p ∈ P, (1 + w p / ((p : ℝ) - 1))) := by
  have hnorm : ∀ {p : ℕ}, p.Prime → Summable (fun a : ℕ => ‖wHarm w (p ^ a)‖) := by
    intro p hp
    apply (wHarm_prime_hasSum w p hp).summable.congr
    intro a
    simp only [Real.norm_eq_abs, abs_of_nonneg (wHarm_nonneg w hw (p ^ a))]
  have hseries := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (wHarm_one w) (wHarm_mul w) hnorm P).2
  rw [Finset.filter_true_of_mem hP] at hseries
  convert hseries using 1
  apply Finset.prod_congr rfl
  intro p hp
  exact (wHarm_prime_hasSum w p (hP p hp)).tsum_eq.symm

/-- The same Euler product, as a sum over all natural numbers. -/
theorem wHarm_euler_hasSum_nat (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    HasSum (fun n : ℕ => if 0 < n ∧ n.primeFactors ⊆ P then wHarm w n else 0)
      (∏ p ∈ P, (1 + w p / ((p : ℝ) - 1))) := by
  classical
  have hsub := wHarm_euler_hasSum P hP w hw
  have hind := (hasSum_subtype_iff_indicator (s := Nat.factoredNumbers P)
    (f := wHarm w)).mp hsub
  apply hind.congr_fun
  intro n
  simp [Set.indicator, Nat.mem_factoredNumbers_iff_primeFactors_subset, Nat.pos_iff_ne_zero]

/-- Product over a set of primes of `q^|A| / ∏ A` times the reweighted Euler product. -/
theorem marked_value_eq (P A : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hA : A ⊆ P)
    (q : ℝ) (hq : 0 ≤ q) :
    q ^ A.card / ((∏ p ∈ A, p : ℕ) : ℝ) *
        ∏ p ∈ P, (1 + (if p ∈ A then 1 else q) / ((p : ℝ) - 1)) =
      (∏ p ∈ P, (1 + q / ((p : ℝ) - 1))) * ∏ p ∈ A, q / ((p : ℝ) - 1 + q) := by
  classical
  rw [← Finset.prod_sdiff hA, ← Finset.prod_sdiff hA (f := fun p : ℕ => 1 + q / ((p : ℝ) - 1))]
  have hout : (∏ p ∈ P \ A, (1 + (if p ∈ A then 1 else q) / ((p : ℝ) - 1))) =
      ∏ p ∈ P \ A, (1 + q / ((p : ℝ) - 1)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [(Finset.mem_sdiff.mp hp).2]
  have hconst : q ^ A.card / ((∏ p ∈ A, p : ℕ) : ℝ) = ∏ p ∈ A, q / (p : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  have hin : (∏ p ∈ A, q / (p : ℝ)) *
      (∏ p ∈ A, (1 + (if p ∈ A then 1 else q) / ((p : ℝ) - 1))) =
      (∏ p ∈ A, (1 + q / ((p : ℝ) - 1))) * ∏ p ∈ A, q / ((p : ℝ) - 1 + q) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p (hA hp)).one_lt
    have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
    have hpq : (p : ℝ) - 1 + q ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    simp only [hp, ite_true]
    field_simp
    ring
  rw [hout, hconst]
  calc
    (∏ p ∈ A, q / (p : ℝ)) *
        ((∏ p ∈ P \ A, (1 + q / ((p : ℝ) - 1))) *
          ∏ p ∈ A, (1 + (if p ∈ A then 1 else q) / ((p : ℝ) - 1))) =
      (∏ p ∈ P \ A, (1 + q / ((p : ℝ) - 1))) *
        ((∏ p ∈ A, q / (p : ℝ)) *
          ∏ p ∈ A, (1 + (if p ∈ A then 1 else q) / ((p : ℝ) - 1))) := by ring
    _ = _ := by rw [hin]; ring

/-- Sum of the damped harmonic weight over the multiples of a set of marked primes. -/
theorem marked_hasSum (P A : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hA : A ⊆ P)
    (q : ℝ) (hq : 0 ≤ q) :
    HasSum (fun n : ℕ =>
        if 0 < n ∧ n.primeFactors ⊆ P ∧ (∀ p ∈ A, p ∣ n) then wHarm (fun _ => q) n else 0)
      ((∏ p ∈ P, (1 + q / ((p : ℝ) - 1))) * ∏ p ∈ A, q / ((p : ℝ) - 1 + q)) := by
  classical
  set M : ℕ := ∏ p ∈ A, p with hMdef
  have hAprime : ∀ p ∈ A, p.Prime := fun p hp => hP p (hA hp)
  have hM0 : 0 < M := Finset.prod_pos fun p hp => (hAprime p hp).pos
  have hMpf : M.primeFactors = A := Nat.primeFactors_prod hAprime
  have hdivM (n : ℕ) : (∀ p ∈ A, p ∣ n) ↔ M ∣ n := by
    constructor
    · intro h
      exact Finset.prod_primes_dvd n (fun p hp => (hAprime p hp).prime) h
    · intro h p hp
      exact dvd_trans (Finset.dvd_prod_of_mem _ hp) h
  let w : ℕ → ℝ := fun p => if p ∈ A then 1 else q
  have hw : ∀ p, 0 ≤ w p := by
    intro p
    dsimp [w]
    split
    · exact zero_le_one
    · exact hq
  have hbase := (wHarm_euler_hasSum_nat P hP w hw).mul_left (q ^ A.card / (M : ℝ))
  rw [marked_value_eq P A hP hA q hq] at hbase
  let f : ℕ → ℝ := fun n =>
    if 0 < n ∧ n.primeFactors ⊆ P ∧ (∀ p ∈ A, p ∣ n) then wHarm (fun _ => q) n else 0
  have hinj : Function.Injective (fun m : ℕ => M * m) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left hM0 h
  have hrange : ∀ n, n ∉ Set.range (fun m : ℕ => M * m) → f n = 0 := by
    intro n hn
    dsimp [f]
    rw [ite_eq_right_iff]
    rintro ⟨_, _, hdiv⟩
    exfalso
    obtain ⟨m, hm⟩ := (hdivM n).mp hdiv
    exact hn ⟨m, hm.symm⟩
  rw [← hinj.hasSum_iff hrange]
  convert hbase using 1
  ext m
  dsimp [f, Function.comp]
  by_cases hm : m = 0
  · simp [hm]
  have hMm0 : M * m ≠ 0 := mul_ne_zero hM0.ne' hm
  have hpfMm : (M * m).primeFactors = A ∪ m.primeFactors := by
    rw [Nat.primeFactors_mul hM0.ne' hm, hMpf]
  have hsubiff : (M * m).primeFactors ⊆ P ↔ m.primeFactors ⊆ P := by
    rw [hpfMm, Finset.union_subset_iff]
    exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
  have hdivMm : ∀ p ∈ A, p ∣ M * m := (hdivM (M * m)).mpr (dvd_mul_right M m)
  have hpos : 0 < M * m := Nat.pos_of_ne_zero hMm0
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  by_cases hsub : m.primeFactors ⊆ P
  · rw [if_pos ⟨hpos, hsubiff.mpr hsub, hdivMm⟩, if_pos ⟨hmpos, hsub⟩]
    simp only [wHarm, hMm0, hm, ite_false, hpfMm, Finset.prod_const, Nat.cast_mul]
    have hcard : (A ∪ m.primeFactors).card = A.card + (m.primeFactors \ A).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    have hw' : (∏ p ∈ m.primeFactors, w p) = q ^ (m.primeFactors \ A).card := by
      dsimp [w]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 2
      ext p
      simp [Finset.mem_sdiff]
    rw [hw', hcard, pow_add]
    have hM0' : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
    have hm0' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
  · rw [if_neg (fun h => hsub (hsubiff.mp h.2.1)), if_neg (fun h => hsub h.2), mul_zero]

end Erdos821.S9Mask

end
end

-- Source module Erdos821.S9Mask.HarmonicP
section
/-! The literal `harmonicP` sum factors over groups and dominates the full Euler product. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S9Mask
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- All group primes. -/
def gps (G : PrimeGroups) : Finset ℕ := Finset.univ.biUnion G.primes

theorem gps_prime (G : PrimeGroups) : ∀ p ∈ gps G, p.Prime := by
  intro p hp
  obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.mp hp
  exact G.prime g p hg

theorem groupFreePart_eq_one_iff (G : PrimeGroups) (r : ℕ) (hr : 0 < r) :
    groupFreePart G r = 1 ↔ r.primeFactors ⊆ gps G := by
  unfold groupFreePart
  constructor
  · intro h p hp
    by_contra hnot
    have hmem : p ∈ r.primeFactors \ Finset.univ.biUnion G.primes :=
      Finset.mem_sdiff.mpr ⟨hp, hnot⟩
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hexp : 0 < r.factorization p :=
      hpprime.factorization_pos_of_dvd hr.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hdvd : p ∣ ∏ p ∈ r.primeFactors \ Finset.univ.biUnion G.primes,
        p ^ r.factorization p :=
      dvd_trans (dvd_pow_self p (Nat.ne_of_gt hexp)) (Finset.dvd_prod_of_mem _ hmem)
    rw [h] at hdvd
    exact hpprime.one_lt.ne' (Nat.dvd_one.mp hdvd)
  · intro h
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (show r.primeFactors ⊆ Finset.univ.biUnion G.primes from h),
      Finset.prod_empty]

theorem omega_eq_card_primeFactors (G : PrimeGroups) (r : ℕ) (hr : 0 < r)
    (hsub : r.primeFactors ⊆ gps G) : omega G r = r.primeFactors.card := by
  classical
  let family := fun g : Fin G.size => (G.primes g).filter fun p => p ∣ r
  have hdisj : (↑(Finset.univ : Finset (Fin G.size)) : Set (Fin G.size)).PairwiseDisjoint
      family := by
    intro g _ h _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact (Finset.disjoint_left.mp (G.disjoint g h hne))
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
  have hunion : (Finset.univ : Finset (Fin G.size)).biUnion family = r.primeFactors := by
    ext p
    simp only [family, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨g, hg, hdiv⟩
      exact Nat.mem_primeFactors.mpr ⟨G.prime g p hg, hdiv, hr.ne'⟩
    · intro hp
      obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.mp (hsub hp)
      exact ⟨g, hg, Nat.dvd_of_mem_primeFactors hp⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hunion] at hcard
  rw [hcard]
  rfl

theorem injective_of_mem_piFinset (G : PrimeGroups) (c : Fin G.size → ℕ)
    (hc : c ∈ Fintype.piFinset G.primes) : Function.Injective c := by
  intro g h heq
  by_contra hne
  have hg := Fintype.mem_piFinset.mp hc g
  have hh := Fintype.mem_piFinset.mp hc h
  rw [heq] at hg
  exact Finset.disjoint_left.mp (G.disjoint g h hne) hg hh

/-- Exact value of the literal multi-group harmonic sum with one mark per group. -/
theorem harmonic_mark_hasSum (G : PrimeGroups) (q : ℝ) (hq : 0 < q) :
    HasSum (fun r : ℕ => if 0 < r ∧ groupFreePart G r = 1 then
        markWeight G q (fun _ => 1) r / r else 0)
      ((∏ p ∈ gps G, (1 + q / ((p : ℝ) - 1))) *
        (∏ g, ∑ p ∈ G.primes g, q / ((p : ℝ) - 1 + q)) /
          (q ^ G.size * ∏ g, mass G g)) := by
  classical
  set E : ℝ := ∏ p ∈ gps G, (1 + q / ((p : ℝ) - 1)) with hE
  set K : ℝ := q ^ G.size * ∏ g, mass G g with hK
  let F : (Fin G.size → ℕ) → ℕ → ℝ := fun c r =>
    if 0 < r ∧ r.primeFactors ⊆ gps G ∧ (∀ p ∈ Finset.univ.image c, p ∣ r) then
      wHarm (fun _ => q) r else 0
  have hc : ∀ c ∈ Fintype.piFinset G.primes,
      HasSum (F c) (E * ∏ g, q / (((c g : ℕ) : ℝ) - 1 + q)) := by
    intro c hcmem
    have hA : Finset.univ.image c ⊆ gps G := by
      intro p hp
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Fintype.mem_piFinset.mp hcmem g⟩
    have h := marked_hasSum (gps G) (Finset.univ.image c) (gps_prime G) hA q hq.le
    rw [Finset.prod_image (fun g _ h _ hgh => injective_of_mem_piFinset G c hcmem hgh)] at h
    convert h using 1
    funext n
    dsimp only [F]
    split_ifs <;> rfl
  have hsum := (hasSum_sum hc).div_const K
  rw [← Finset.mul_sum,
    ← Finset.prod_univ_sum (t := G.primes) (f := fun _ p => q / ((p : ℝ) - 1 + q))] at hsum
  refine hsum.congr_fun ?_
  intro r
  by_cases hr : r = 0
  · simp [F, hr]
  have hr0 : 0 < r := Nat.pos_of_ne_zero hr
  by_cases hsub : r.primeFactors ⊆ gps G
  · have hgf : groupFreePart G r = 1 := (groupFreePart_eq_one_iff G r hr0).mpr hsub
    rw [if_pos ⟨hr0, hgf⟩]
    have hF : ∀ c, F c r = wHarm (fun _ => q) r * ∏ g, (if c g ∣ r then (1 : ℝ) else 0) := by
      intro c
      simp only [F]
      by_cases hall : ∀ g, c g ∣ r
      · have : ∀ p ∈ Finset.univ.image c, p ∣ r := by
          intro p hp
          obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hp
          exact hall g
        rw [if_pos ⟨hr0, hsub, this⟩, Finset.prod_eq_one (fun g _ => if_pos (hall g)), mul_one]
      · push Not at hall
        obtain ⟨g, hg⟩ := hall
        have : ¬ ∀ p ∈ Finset.univ.image c, p ∣ r := fun h =>
          hg (h _ (Finset.mem_image_of_mem c (Finset.mem_univ g)))
        rw [if_neg (fun h => this h.2.2), Finset.prod_eq_zero (Finset.mem_univ g) (if_neg hg), mul_zero]
    simp only [hF]
    rw [← Finset.mul_sum, ← Finset.prod_univ_sum (t := G.primes)
      (f := fun _ p => if p ∣ r then (1 : ℝ) else 0)]
    have hω : ∀ g, (∑ p ∈ G.primes g, if p ∣ r then (1 : ℝ) else 0) =
        (omegaGroup G g r : ℝ) := by
      intro g
      rw [Finset.sum_boole]
      rfl
    simp only [hω]
    unfold markWeight
    rw [omega_eq_card_primeFactors G r hr0 hsub]
    simp only [Nat.descFactorial_one, pow_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [zpow_sub₀ hq.ne', zpow_natCast]
    simp only [wHarm, hr, ite_false, Finset.prod_const, div_eq_mul_inv,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib, hK]
    simp only [Nat.cast_one, mul_one, zpow_natCast]
    ring
  · have hgf : groupFreePart G r ≠ 1 := fun h => hsub ((groupFreePart_eq_one_iff G r hr0).mp h)
    rw [if_neg (fun h => hgf h.2)]
    have hF : ∀ c, F c r = 0 := by
      intro c
      simp only [F]
      rw [if_neg (fun h => hsub h.2.1)]
    simp [hF]

end Erdos821.S9Mask

namespace Erdos821.S9Mask
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem euler_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (q : ℝ) (hq : 0 ≤ q) :
    0 ≤ ∏ p ∈ P, (1 + q / ((p : ℝ) - 1)) := by
  apply Finset.prod_nonneg
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).one_lt
  exact add_nonneg zero_le_one (div_nonneg hq (by linarith))

/-- With positive group masses, the full group Euler product is at most `harmonicP`. -/
theorem euler_le_harmonicP (D : BandData) (x : ℝ) (hell : D.geometry.ell = 1)
    (hmass : ∀ g, 0 < mass (D.groups x) g) :
    (∏ p ∈ gps (D.groups x), (1 + D.geometry.q / ((p : ℝ) - 1))) ≤ D.harmonicP x := by
  set G := D.groups x with hG
  set q := D.geometry.q with hqdef
  have hq0 : 0 < q := D.geometry.damping.1
  have hq1 : q < 1 := D.geometry.damping.2
  have hsum := harmonic_mark_hasSum G q hq0
  have hP : D.harmonicP x = ∑' r : ℕ, if 0 < r ∧ groupFreePart G r = 1 then
      markWeight G q (fun _ => 1) r / r else 0 := by
    unfold BandData.harmonicP
    rw [hell]
  rw [hP, hsum.tsum_eq]
  set E := ∏ p ∈ gps G, (1 + q / ((p : ℝ) - 1))
  have hE : 0 ≤ E := euler_nonneg _ (gps_prime G) q hq0.le
  have hK : 0 < q ^ G.size * ∏ g, mass G g :=
    mul_pos (pow_pos hq0 _) (Finset.prod_pos fun g _ => hmass g)
  rw [le_div_iff₀ hK]
  apply mul_le_mul_of_nonneg_left _ hE
  have hKprod : q ^ G.size * ∏ g, mass G g = ∏ g, q * mass G g := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hKprod]
  calc
    (∏ g, q * mass G g) ≤ ∏ g, ∑ p ∈ G.primes g, q / ((p : ℝ) - 1 + q) := by
      apply Finset.prod_le_prod₀
      · intro g _
        exact (mul_pos hq0 (hmass g)).le
      · intro g _
        unfold mass
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (G.prime g p hp).one_lt
        rw [← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_left hq0.le (by linarith) (by linarith)

end Erdos821.S9Mask

end
end

-- Source module Erdos821.S9Mask.MaskHarmonicP
section
/-! Proof of the frozen `MaskHarmonicPTask`: the Boolean mask average of the allowed-prime
compensation is at most the literal `harmonicP`. -/

noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.S9Mask
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core Erdos821.S56Core

theorem one_le_inv_one_sub (p : ℕ) (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
    linarith
  rw [one_le_inv₀ hpos]
  have : 0 ≤ 1 / (p : ℝ) := by positivity
  linarith

/-- Pointwise: the allowed-prime compensation below `z` is at most the full product over
the allowed primes. -/
theorem allowed_comp_le (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (D : ℕ) (z : ℝ)
    (allow : PermissionIndex R → Bool) :
    (∏ p ∈ primesUpTo z, pairAComp p D (permissionAllowed R allow)) ≤
      ∏ p : PermissionIndex R, (if allow p then (1 - 1 / ((p : ℕ) : ℝ))⁻¹ else 1) := by
  classical
  set A := permissionAllowed R allow with hAdef
  have hAR : A ⊆ R := by
    intro p hp
    obtain ⟨p', -, rfl⟩ := Finset.mem_image.mp hp
    exact p'.2
  have hprimeUp : ∀ p ∈ primesUpTo z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  calc
    (∏ p ∈ primesUpTo z, pairAComp p D A) ≤
        ∏ p ∈ primesUpTo z, (if p ∈ A then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        unfold pairAComp
        split
        · exact le_trans zero_le_one (one_le_inv_one_sub p (hprimeUp p hp))
        · exact zero_le_one
      · intro p hp
        unfold pairAComp
        by_cases hpA : p ∈ A
        · by_cases hpD : p ∣ D
          · have h1 := one_le_inv_one_sub p (hprimeUp p hp)
            simp only [hpA, hpD, not_true_eq_false, and_false, ite_false, ite_true]
            exact h1
          · simp [hpA, hpD]
        · simp [hpA]
    _ = ∏ p ∈ primesUpTo z ∩ A, (1 - 1 / (p : ℝ))⁻¹ := Finset.prod_ite_mem _ _ _
    _ ≤ ∏ p ∈ A, (1 - 1 / (p : ℝ))⁻¹ := by
      apply Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
      · intro p hp
        exact le_trans zero_le_one
          (one_le_inv_one_sub p (hR p (hAR (Finset.mem_inter.mp hp).2)))
      · intro p hp _
        exact one_le_inv_one_sub p (hR p (hAR hp))
    _ = ∏ p ∈ R.attach.filter (fun p => allow p = true), (1 - 1 / ((p : ℕ) : ℝ))⁻¹ := by
      rw [hAdef, permissionAllowed, Finset.prod_image]
      intro a _ b _ h
      exact Subtype.ext h
    _ = ∏ p : PermissionIndex R, (if allow p then (1 - 1 / ((p : ℕ) : ℝ))⁻¹ else 1) := by
      rw [Finset.prod_filter, Finset.univ_eq_attach]

/-- Averaging the Boolean masks gives the permission Euler product over `R`. -/
theorem mask_average_le (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (D : ℕ) (z : ℝ) :
    (∑ allow : PermissionIndex R → Bool,
      permissionMaskProbability R q allow *
        ∏ p ∈ primesUpTo z, pairAComp p D (permissionAllowed R allow)) ≤
      ∏ p ∈ R, (1 + q / ((p : ℝ) - 1)) := by
  classical
  calc
    _ ≤ ∑ allow : PermissionIndex R → Bool,
          permissionMaskProbability R q allow *
            ∏ p : PermissionIndex R, (if allow p then (1 - 1 / ((p : ℕ) : ℝ))⁻¹ else 1) := by
      apply Finset.sum_le_sum
      intro allow _
      apply mul_le_mul_of_nonneg_left (allowed_comp_le R hR D z allow)
      unfold permissionMaskProbability
      apply Finset.prod_nonneg
      intro p _
      split
      · exact hq0
      · linarith
    _ = ∏ p : PermissionIndex R, ∑ b : Bool,
          (if b then q else 1 - q) * (if b then (1 - 1 / ((p : ℕ) : ℝ))⁻¹ else 1) := by
      unfold permissionMaskProbability
      rw [Fintype.prod_sum (κ := fun _ : PermissionIndex R => Bool)
        (f := fun p b => (if b then q else 1 - q) *
          (if b then (1 - 1 / ((p : ℕ) : ℝ))⁻¹ else 1))]
      apply Finset.sum_congr rfl
      intro allow _
      rw [← Finset.prod_mul_distrib]
    _ = ∏ p : PermissionIndex R, (1 + q / (((p : ℕ) : ℝ) - 1)) := by
      apply Finset.prod_congr rfl
      intro p _
      have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast (hR p p.2).one_lt
      have hpm : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
      have hsub : 1 - 1 / ((p : ℕ) : ℝ) = (((p : ℕ) : ℝ) - 1) / ((p : ℕ) : ℝ) := by
        field_simp
      simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true, mul_one]
      rw [hsub, inv_div]
      field_simp
      ring
    _ = ∏ p ∈ R, (1 + q / ((p : ℝ) - 1)) :=
      Finset.prod_coe_sort R (fun p => 1 + q / ((p : ℝ) - 1))

theorem MaskHarmonicPTask_proof : Erdos821.S56Core.MaskHarmonicPTask := by
  intro δ C hC
  obtain ⟨hValid, -, -, -, -, -, -, -, -, -, hell, -⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, -, cmin, cmax, -, -, hv⟩ := hValid
  filter_upwards [hv] with x hx
  intro R D z hR
  set G := C.bands.groups x with hG
  set q := C.bands.geometry.q with hqdef
  have hq0 : 0 < q := C.bands.geometry.damping.1
  have hq1 : q < 1 := C.bands.geometry.damping.2
  have hmass : ∀ g, 0 < mass G g := fun g =>
    lt_of_lt_of_le C.bands.geometry.positive.2.2.1 (hx.1.2.2.1 g).1
  have hgps : groupPrimeSet G = gps G := rfl
  rw [hgps] at hR
  have hRprime : ∀ p ∈ R, p.Prime := fun p hp => gps_prime G p (hR hp)
  calc
    _ ≤ ∏ p ∈ R, (1 + q / ((p : ℝ) - 1)) :=
      mask_average_le R hRprime q hq0.le hq1.le D z
    _ ≤ ∏ p ∈ gps G, (1 + q / ((p : ℝ) - 1)) := by
      apply Finset.prod_le_prod_of_subset_of_one_le₀ hR
      · intro p hp
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (hRprime p hp).one_lt
        exact add_nonneg zero_le_one (div_nonneg hq0.le (by linarith))
      · intro p hp _
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (gps_prime G p hp).one_lt
        have : 0 ≤ q / ((p : ℝ) - 1) := div_nonneg hq0.le (by linarith)
        linarith
    _ ≤ C.bands.harmonicP x := euler_le_harmonicP C.bands x hell hmass

end Erdos821.S9Mask

/-- Exported proof of the frozen task, in the task's namespace. -/
theorem Erdos821.S56Core.MaskHarmonicPTask_proof : Erdos821.S56Core.MaskHarmonicPTask :=
  Erdos821.S9Mask.MaskHarmonicPTask_proof

example : Erdos821.S56Core.MaskHarmonicPTask := Erdos821.S56Core.MaskHarmonicPTask_proof

end
end

-- Source module Erdos821.S9Norm.Normalization
section
noncomputable section
open Filter
namespace Erdos821.S9Norm
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

private theorem mertens_sieveProduct_bounds (hc : ClassicalInputs) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ y : ℝ in atTop, c / 2 < Real.log y * sieveProduct y) ∧
      (∀ᶠ y : ℝ in atTop, Real.log y * sieveProduct y < 3 * c / 2) := by
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hcpos : 0 < c := Real.exp_pos _
  have hlow : ∀ᶠ y : ℝ in atTop, c / 2 < Real.log y * sieveProduct y :=
    hc.mertens.2.eventually
      (eventually_gt_nhds (by dsimp [c]; linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]))
  have hhigh : ∀ᶠ y : ℝ in atTop, Real.log y * sieveProduct y < 3 * c / 2 :=
    hc.mertens.2.eventually
      (eventually_lt_nhds (by dsimp [c]; linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]))
  exact ⟨c, hcpos, hlow, hhigh⟩

private theorem main_constant_identity (K cZ cmin ell : ℝ)
    (hell : ell ≠ 0) (hcmin : cmin ≠ 0) :
    K * (cZ / ell) = (K * cZ / cmin) * cmin / ell := by
  field_simp [hell, hcmin]
  <;> ring

private theorem main_factor_identity (Kmain cmin x ell q p w : ℝ)
    (hell : ell ≠ 0) :
    (Kmain * cmin / ell) * (x * w ^ 2 * q * p) =
      Kmain * ((cmin * (x / ell) * q * p) * w ^ 2) := by
  field_simp [hell]
  <;> ring

private theorem base_factor_identity (cmin cW x ell q : ℝ)
    (hell : ell ≠ 0) :
    cmin * cW * (x / ell ^ 2) * q = (cmin * (x / ell) * q) * (cW / ell) := by
  field_simp [hell]
  <;> ring

private theorem error_factor_identity (K cmin cW x ell q : ℝ)
    (hell : ell ≠ 0) (hcmin : cmin ≠ 0) (hcW : cW ≠ 0) :
    K * ((x / ell ^ 2) * q) =
      (K / (cmin * cW)) * (cmin * cW * (x / ell ^ 2) * q) := by
  field_simp [hell, hcmin, hcW]
  <;> ring

private theorem log_power_error_scale (x l A : ℝ) (hx : 0 < x) (hl : 0 < l)
    (hsmall : l ^ (A + 2) / x ^ (9 / 25 : ℝ) < 1) :
    x ^ (0.64 : ℝ) * l ^ A ≤ x / l ^ (2 : ℝ) := by
  have hpow : l ^ (A + 2) < x ^ (9 / 25 : ℝ) := by
    simpa only [one_mul] using
      (div_lt_iff₀ (Real.rpow_pos_of_pos hx (9 / 25 : ℝ))).1 hsmall
  have hlogid : l ^ A * l ^ (2 : ℝ) = l ^ (A + 2) := by
    rw [← Real.rpow_add hl]
  have hpowProd : x ^ (16 / 25 : ℝ) * x ^ (9 / 25 : ℝ) = x := by
    calc
      _ = x ^ ((16 / 25 : ℝ) + (9 / 25 : ℝ)) :=
        (Real.rpow_add hx _ _).symm
      _ = x := by norm_num
  have hmul : x ^ (16 / 25 : ℝ) * l ^ A * l ^ (2 : ℝ) ≤ x := by
    calc
      _ = x ^ (16 / 25 : ℝ) * (l ^ A * l ^ (2 : ℝ)) := by ring
      _ = x ^ (16 / 25 : ℝ) * l ^ (A + 2) := by rw [hlogid]
      _ ≤ x ^ (16 / 25 : ℝ) * x ^ (9 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow.le (Real.rpow_nonneg hx.le _)
      _ = x := hpowProd
  have hxpow : x ^ (0.64 : ℝ) = x ^ (16 / 25 : ℝ) := by
    congr 1
    norm_num
  have hmul' : x ^ (0.64 : ℝ) * l ^ A * l ^ (2 : ℝ) ≤ x := by
    simpa only [hxpow] using hmul
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hl (2 : ℝ))).2 hmul'

set_option maxHeartbeats 1000000 in
theorem BalancedNormalizationTask_proof : Erdos821.S56Core.BalancedNormalizationTask := by
  intro hc δ C hC hBounds A K hK
  obtain ⟨c, hcpos, hMlower, hMupper⟩ := mertens_sieveProduct_bounds hc
  obtain ⟨_, CA, cmin, cmax, hKbounds, hcmin, hcmax, hbounds⟩ := hBounds
  have hHPall := Erdos821.P7Core.geometry_harmonicP_ge_one C δ hC
  rcases hC with
    ⟨hBand, _, hC₂, _, _, _, _, _, _, _, _, _, _, _, _, _, hθlower, _, _, _, _, _, _, _⟩
  rcases hBand with ⟨_, _, _, hs', _⟩
  have hC₂pos : 0 < C.bands.c₂ := by rw [hC₂]; norm_num
  have hθ : 0 < C.theta := by
    have hleft : 0 < C.bands.c₂ * C.bands.s' / 2 ^ C.micro := by positivity
    exact hleft.trans hθlower
  have hcZ : 0 < (3 * c / 2) / C.theta := div_pos (by positivity) hθ
  let cZ : ℝ := (3 * c / 2) / C.theta
  let cW : ℝ := (c / 2) ^ 2
  let Kmain : ℝ := K * cZ / cmin
  let Kerr : ℝ := K / (cmin * cW)
  let K' : ℝ := Kmain + Kerr
  have hcW : 0 < cW := by dsimp [cW]; positivity
  have hKmain : 0 < Kmain := by dsimp [Kmain]; positivity
  have hKerr : 0 < Kerr := by dsimp [Kerr]; positivity
  have hK' : 0 < K' := by dsimp [K']; positivity
  have hL : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have hz : Tendsto (fun x : ℝ => x ^ C.theta) atTop atTop := tendsto_rpow_atTop hθ
  have hW : Tendsto (fun x : ℝ => Erdos821.Blueprint.Analytic.W x) atTop atTop := by
    change Tendsto (fun x : ℝ => Real.exp (Real.sqrt (Real.log x))) atTop atTop
    exact Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp hL)
  have hMz : ∀ᶠ x : ℝ in atTop,
      Real.log (x ^ C.theta) * sieveProduct (x ^ C.theta) < 3 * c / 2 :=
    hz.eventually hMupper
  have hMw : ∀ᶠ x : ℝ in atTop,
      c / 2 < Real.log (Erdos821.Blueprint.Analytic.W x) * sieveProduct (Erdos821.Blueprint.Analytic.W x) :=
    hW.eventually hMlower
  have hlogAbsorb : Tendsto
      (fun x : ℝ => Erdos821.Blueprint.Analytic.L x ^ (A + 2) / x ^ (9 / 25 : ℝ)) atTop (nhds 0) := by
    simpa [L] using
      (isLittleO_log_rpow_rpow_atTop (A + 2) (by norm_num : (0 : ℝ) < 9 / 25)).tendsto_div_nhds_zero
  have hlogAbsorb' : ∀ᶠ x : ℝ in atTop,
      Erdos821.Blueprint.Analytic.L x ^ (A + 2) / x ^ (9 / 25 : ℝ) < 1 :=
    hlogAbsorb.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  refine ⟨K', hK', ?_⟩
  intro j hj
  have hmassEvent := hbounds j hj
  filter_upwards [hMz, hMw, hHPall, hmassEvent, hlogAbsorb',
    eventually_gt_atTop (1 : ℝ), hL.eventually (eventually_ge_atTop (1 : ℝ))]
    with x hMzx hMwx hHP hmx hlogsmall hx hLx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Erdos821.Blueprint.Analytic.L x := by
    change 0 < Real.log x
    exact lt_of_lt_of_le (by norm_num) hLx
  have hthetaLog : Real.log (x ^ C.theta) = C.theta * Erdos821.Blueprint.Analytic.L x := by
    rw [Real.log_rpow hxpos]
    rfl
  have hMzx' : C.theta * Erdos821.Blueprint.Analytic.L x * sieveProduct (x ^ C.theta) < 3 * c / 2 := by
    simpa only [hthetaLog] using hMzx
  have hdenZ : 0 < C.theta * Erdos821.Blueprint.Analytic.L x := mul_pos hθ hLpos
  have hVz' : sieveProduct (x ^ C.theta) < (3 * c / 2) / (C.theta * Erdos821.Blueprint.Analytic.L x) :=
    (lt_div_iff₀ hdenZ).2 (by nlinarith only [hMzx'])
  have hVz : sieveProduct (x ^ C.theta) ≤ cZ / Erdos821.Blueprint.Analytic.L x := by
    have hid : (3 * c / 2) / (C.theta * Erdos821.Blueprint.Analytic.L x) = cZ / Erdos821.Blueprint.Analytic.L x := by
      dsimp [cZ]
      field_simp [ne_of_gt hθ, ne_of_gt hLpos]
      <;> ring
    rw [hid] at hVz'
    exact hVz'.le
  have hsqrtPos : 0 < Real.sqrt (Erdos821.Blueprint.Analytic.L x) := Real.sqrt_pos.2 hLpos
  have hWlog : Real.log (Erdos821.Blueprint.Analytic.W x) = Real.sqrt (Erdos821.Blueprint.Analytic.L x) := by
    simp [W]
  have hMwx' : c / 2 < Real.sqrt (Erdos821.Blueprint.Analytic.L x) * sieveProduct (Erdos821.Blueprint.Analytic.W x) := by
    simpa only [hWlog] using hMwx
  have hrootVpos : 0 < Real.sqrt (Erdos821.Blueprint.Analytic.L x) * sieveProduct (Erdos821.Blueprint.Analytic.W x) := by
    linarith [hcpos]
  have hhalfSq : cW < Erdos821.Blueprint.Analytic.L x * sieveProduct (Erdos821.Blueprint.Analytic.W x) ^ 2 := by
    change (c / 2) ^ 2 < Erdos821.Blueprint.Analytic.L x *
      sieveProduct (Erdos821.Blueprint.Analytic.W x) ^ 2
    have hhalf : 0 < c / 2 := by positivity
    have hleft : (c / 2) * (c / 2) < (c / 2) *
        (Real.sqrt (Erdos821.Blueprint.Analytic.L x) * sieveProduct (Erdos821.Blueprint.Analytic.W x)) :=
      mul_lt_mul_of_pos_left hMwx' hhalf
    have hright : (c / 2) * (Real.sqrt (Erdos821.Blueprint.Analytic.L x) * sieveProduct (Erdos821.Blueprint.Analytic.W x)) <
        (Real.sqrt (Erdos821.Blueprint.Analytic.L x) * sieveProduct (Erdos821.Blueprint.Analytic.W x)) *
          (Real.sqrt (Erdos821.Blueprint.Analytic.L x) * sieveProduct (Erdos821.Blueprint.Analytic.W x)) :=
      mul_lt_mul_of_pos_right hMwx' hrootVpos
    have hsq : (c / 2) ^ 2 <
        (Real.sqrt (Erdos821.Blueprint.Analytic.L x) * sieveProduct (Erdos821.Blueprint.Analytic.W x)) ^ 2 := by
      nlinarith only [hleft, hright]
    have hsq' : (Real.sqrt (Erdos821.Blueprint.Analytic.L x) * sieveProduct (Erdos821.Blueprint.Analytic.W x)) ^ 2 =
        Erdos821.Blueprint.Analytic.L x * sieveProduct (Erdos821.Blueprint.Analytic.W x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLpos.le]
    calc
      (c / 2) ^ 2 <
          (Real.sqrt (Erdos821.Blueprint.Analytic.L x) *
            sieveProduct (Erdos821.Blueprint.Analytic.W x)) ^ 2 := hsq
      _ = Erdos821.Blueprint.Analytic.L x *
          sieveProduct (Erdos821.Blueprint.Analytic.W x) ^ 2 := hsq'
  have hVw : cW / Erdos821.Blueprint.Analytic.L x ≤ sieveProduct (Erdos821.Blueprint.Analytic.W x) ^ 2 :=
    (div_le_iff₀ hLpos).2 (by simpa [mul_comm] using hhalfSq.le)
  rcases hmx with ⟨hmassBase, hmassLower, hmassUpper, _⟩
  let qx : ℝ := C.bands.harmonicQ x j
  let px : ℝ := C.bands.harmonicP x
  let massx : ℝ := C.mass x j
  let wx : ℝ := sieveProduct (Erdos821.Blueprint.Analytic.W x)
  let zx : ℝ := sieveProduct (x ^ C.theta)
  have hpx : 1 ≤ px := by simpa [px] using hHP
  have hmasspos : 0 < massx := by
    have hbasepos : 0 < x * Erdos821.Blueprint.Analytic.L x ^ (-CA) :=
      mul_pos hxpos (Real.rpow_pos_of_pos hLpos _)
    exact hbasepos.trans_le (by simpa [massx] using hmassBase)
  have hmassUpper' : massx ≤ (cmax * (x / Erdos821.Blueprint.Analytic.L x)) * (qx * px) := by
    simpa [massx, qx, px, mul_assoc] using hmassUpper
  have hcoeffpos : 0 < cmax * (x / Erdos821.Blueprint.Analytic.L x) :=
    mul_pos hcmax (div_pos hxpos hLpos)
  have hqpxpos : 0 < qx * px := by
    have hprod : 0 < (cmax * (x / Erdos821.Blueprint.Analytic.L x)) * (qx * px) := by
      have := lt_of_lt_of_le hmasspos hmassUpper'
      nlinarith
    have hdiv := div_pos hprod hcoeffpos
    have hid : ((cmax * (x / Erdos821.Blueprint.Analytic.L x)) * (qx * px)) / (cmax * (x / Erdos821.Blueprint.Analytic.L x)) = qx * px := by
      field_simp [ne_of_gt hcoeffpos]
    rw [hid] at hdiv
    exact hdiv
  have hqxpos : 0 < qx := by
    by_contra hnot
    have hqxle : qx ≤ 0 := le_of_not_gt hnot
    have hpx0 : 0 ≤ px := le_trans (by norm_num) hpx
    have hprodle : qx * px ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hqxle hpx0
    linarith
  have hqxnonneg : 0 ≤ qx := hqxpos.le
  have hmassLower' : cmin * (x / Erdos821.Blueprint.Analytic.L x) * qx * px ≤ massx := by
    simpa [massx, qx, px] using hmassLower
  have hmassV : (cmin * (x / Erdos821.Blueprint.Analytic.L x) * qx * px) * wx ^ 2 ≤
      massx * wx ^ 2 :=
    mul_le_mul_of_nonneg_right hmassLower' (sq_nonneg wx)
  have hmainCoeff : 0 ≤ x * wx ^ 2 * qx * px :=
    mul_nonneg (mul_nonneg (mul_nonneg hxpos.le (sq_nonneg wx)) hqxpos.le)
      (le_trans (by norm_num) hpx)
  have hKz : K * zx ≤ Kmain * cmin / Erdos821.Blueprint.Analytic.L x := by
    calc
      K * zx ≤ K * (cZ / Erdos821.Blueprint.Analytic.L x) := mul_le_mul_of_nonneg_left (by simpa [zx] using hVz) hK.le
      _ = Kmain * cmin / Erdos821.Blueprint.Analytic.L x := by
        simpa [Kmain] using main_constant_identity K cZ cmin
          (Erdos821.Blueprint.Analytic.L x) hLpos.ne' hcmin.ne'
  have hmain : K * (x * wx ^ 2 * zx * qx * px) ≤
      Kmain * (massx * wx ^ 2) := by
    calc
      _ = (K * zx) * (x * wx ^ 2 * qx * px) := by ring
      _ ≤ (Kmain * cmin / Erdos821.Blueprint.Analytic.L x) * (x * wx ^ 2 * qx * px) :=
        mul_le_mul_of_nonneg_right hKz hmainCoeff
      _ = Kmain * ((cmin * (x / Erdos821.Blueprint.Analytic.L x) * qx * px) * wx ^ 2) := by
        exact main_factor_identity Kmain cmin x (Erdos821.Blueprint.Analytic.L x)
          qx px wx hLpos.ne'
      _ ≤ Kmain * (massx * wx ^ 2) :=
        mul_le_mul_of_nonneg_left hmassV hKmain.le
  have hcoeff0 : 0 ≤ cmin * (x / Erdos821.Blueprint.Analytic.L x) * qx :=
    mul_nonneg (mul_nonneg hcmin.le (div_nonneg hxpos.le hLpos.le)) hqxpos.le
  have hmassNoP : cmin * (x / Erdos821.Blueprint.Analytic.L x) * qx ≤ massx := by
    calc
      _ = cmin * (x / Erdos821.Blueprint.Analytic.L x) * qx * 1 := by ring
      _ ≤ cmin * (x / Erdos821.Blueprint.Analytic.L x) * qx * px :=
        mul_le_mul_of_nonneg_left hpx hcoeff0
      _ ≤ massx := hmassLower'
  have hbase : cmin * cW * (x / Erdos821.Blueprint.Analytic.L x ^ (2 : ℝ)) * qx ≤ massx * wx ^ 2 := by
    calc
      _ = (cmin * (x / Erdos821.Blueprint.Analytic.L x) * qx) * (cW / Erdos821.Blueprint.Analytic.L x) := by
        have hLsq : Erdos821.Blueprint.Analytic.L x ^ (2 : ℝ) =
            (Erdos821.Blueprint.Analytic.L x) ^ 2 :=
          Real.rpow_natCast (Erdos821.Blueprint.Analytic.L x) 2
        rw [hLsq]
        exact base_factor_identity cmin cW x (Erdos821.Blueprint.Analytic.L x)
          qx hLpos.ne'
      _ ≤ (cmin * (x / Erdos821.Blueprint.Analytic.L x) * qx) * wx ^ 2 :=
        mul_le_mul_of_nonneg_left hVw hcoeff0
      _ ≤ massx * wx ^ 2 :=
        mul_le_mul_of_nonneg_right hmassNoP (sq_nonneg wx)
  have hErrScale : x ^ (0.64 : ℝ) * Erdos821.Blueprint.Analytic.L x ^ A ≤ x / Erdos821.Blueprint.Analytic.L x ^ (2 : ℝ) := by
    exact log_power_error_scale x (Erdos821.Blueprint.Analytic.L x) A
      hxpos hLpos hlogsmall
  have herror : K * (x ^ (0.64 : ℝ) * Erdos821.Blueprint.Analytic.L x ^ A * qx) ≤
      Kerr * (massx * wx ^ 2) := by
    calc
      _ ≤ K * ((x / Erdos821.Blueprint.Analytic.L x ^ (2 : ℝ)) * qx) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_right hErrScale hqxnonneg
        · exact hK.le
      _ = Kerr * (cmin * cW * (x / Erdos821.Blueprint.Analytic.L x ^ (2 : ℝ)) * qx) := by
        have hLsq : Erdos821.Blueprint.Analytic.L x ^ (2 : ℝ) =
            (Erdos821.Blueprint.Analytic.L x) ^ 2 :=
          Real.rpow_natCast (Erdos821.Blueprint.Analytic.L x) 2
        rw [hLsq]
        simpa only [Kerr] using error_factor_identity K cmin cW x
          (Erdos821.Blueprint.Analytic.L x) qx hLpos.ne' hcmin.ne' hcW.ne'
      _ ≤ Kerr * (massx * wx ^ 2) :=
        mul_le_mul_of_nonneg_left hbase hKerr.le
  have hsum : K *
      (x * wx ^ 2 * zx * qx * px + x ^ (0.64 : ℝ) * Erdos821.Blueprint.Analytic.L x ^ A * qx) ≤
      K' * (massx * wx ^ 2) := by
    calc
      _ = K * (x * wx ^ 2 * zx * qx * px) +
          K * (x ^ (0.64 : ℝ) * Erdos821.Blueprint.Analytic.L x ^ A * qx) := by
        rw [mul_add]
      _ ≤ Kmain * (massx * wx ^ 2) + Kerr * (massx * wx ^ 2) :=
        add_le_add hmain herror
      _ = K' * (massx * wx ^ 2) := by
        have hcoeff : Kmain + Kerr = K' := by rfl
        calc
          _ = (Kmain + Kerr) * (massx * wx ^ 2) :=
            (add_mul Kmain Kerr (massx * wx ^ 2)).symm
          _ = K' * (massx * wx ^ 2) :=
            congrArg (fun a : ℝ => a * (massx * wx ^ 2)) hcoeff
  change K *
      (x * sieveProduct (Erdos821.Blueprint.Analytic.W x) ^ 2 *
        sieveProduct (x ^ C.theta) * C.bands.harmonicQ x j * C.bands.harmonicP x +
        x ^ (0.64 : ℝ) * Erdos821.Blueprint.Analytic.L x ^ A *
          C.bands.harmonicQ x j) ≤
    K' * C.mass x j * sieveProduct (Erdos821.Blueprint.Analytic.W x) ^ 2
  calc
    _ ≤ K' * (C.mass x j * sieveProduct (Erdos821.Blueprint.Analytic.W x) ^ 2) := hsum
    _ = K' * C.mass x j * sieveProduct (Erdos821.Blueprint.Analytic.W x) ^ 2 :=
      (mul_assoc _ _ _).symm

end Erdos821.S9Norm

end
end

-- Source module Erdos821.P9.StrongRemainder
section
open scoped BigOperators

namespace Erdos821.P9Core

noncomputable section
attribute [local instance] Classical.propDecidable

open Erdos821.Blueprint

private theorem pairBadCount_le_three_mul (p : ℕ) (belowW banned : Bool) :
    pairBadCount p belowW banned ≤ 3 * p := by
  cases belowW <;> cases banned <;> simp [pairBadCount] <;> omega

theorem pairBadCount_product_le_d_three_pow_omega (d : ℕ) (W : ℝ)
    (P A : Finset ℕ) (hsq : Squarefree d)
    (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p) :
    (∏ p : d.primeFactors,
      pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
        (decide (p.val ∉ P ∨ p.val ∉ A))) ≤
      d * 3 ^ d.primeFactors.card := by
  classical
  let Q := d.primeFactors
  have hprod :
      (∏ p ∈ Q, pairBadCount p (decide ((p : ℝ) ≤ W))
        (decide (p ∉ P ∨ p ∉ A))) ≤ ∏ p ∈ Q, 3 * p := by
    apply Finset.prod_le_prod
    intro p hp
    exact pairBadCount_le_three_mul p _ _
  have hcoe :
      (∏ p : d.primeFactors,
        pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A))) =
      ∏ p ∈ Q, pairBadCount p (decide ((p : ℝ) ≤ W))
        (decide (p ∉ P ∨ p ∉ A)) := by
    exact Finset.prod_coe_sort Q
      (fun p : ℕ => pairBadCount p (decide ((p : ℝ) ≤ W))
        (decide (p ∉ P ∨ p ∉ A)))
  rw [hcoe]
  calc
    (∏ p ∈ Q, pairBadCount p (decide ((p : ℝ) ≤ W))
        (decide (p ∉ P ∨ p ∉ A))) ≤ ∏ p ∈ Q, 3 * p := hprod
    _ = (∏ p ∈ Q, (3 : ℕ)) * (∏ p ∈ Q, p) := by rw [Finset.prod_mul_distrib]
    _ = d * 3 ^ d.primeFactors.card := by
      simp [Q, Nat.prod_primeFactors_of_squarefree hsq, Nat.mul_comm]

theorem three_pow_primeFactors_le_divisor_card_sq (n : ℕ) (hn : n ≠ 0) :
    3 ^ n.primeFactors.card ≤ n.divisors.card ^ 2 := by
  classical
  let Q := n.primeFactors
  have hfactor : ∀ p ∈ Q, 2 ≤ n.factorization p + 1 := by
    intro p hp
    have hpd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p := hprime.factorization_pos_of_dvd hn hpd
    omega
  have hprod :
      2 ^ Q.card ≤ ∏ p ∈ Q, (n.factorization p + 1) := by
    calc
      2 ^ Q.card = ∏ p ∈ Q, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ Q, (n.factorization p + 1) := by
        apply Finset.prod_le_prod
        intro p hp
        exact hfactor p hp
  have hcard : n.divisors.card = ∏ p ∈ Q, (n.factorization p + 1) := by
    exact Nat.card_divisors hn
  have htwo : 2 ^ Q.card ≤ n.divisors.card := by
    rw [hcard]
    exact hprod
  have hsq : (2 ^ Q.card) * (2 ^ Q.card) ≤ n.divisors.card * n.divisors.card :=
    Nat.mul_le_mul htwo htwo
  have hfour : (4 : ℕ) ^ Q.card = (2 ^ Q.card) * (2 ^ Q.card) := by
    calc
      (4 : ℕ) ^ Q.card = (2 * 2) ^ Q.card := by norm_num
      _ = 2 ^ Q.card * 2 ^ Q.card := by rw [mul_pow]
  calc
    3 ^ Q.card ≤ 4 ^ Q.card :=
      pow_le_pow_left' (show (3 : ℕ) ≤ 4 by omega) Q.card
    _ = (2 ^ Q.card) * (2 ^ Q.card) := hfour
    _ ≤ n.divisors.card * n.divisors.card := hsq
    _ = n.divisors.card ^ 2 := by ring

/-- A sharper remainder estimate retains the local factor `3^ω(d)`. -/
theorem pairSieveData_remainder_bound_strong
    (a b c e D d : ℕ) (W : ℝ) (P A Q : Finset ℕ)
    (hab : a ≤ b) (hce : c ≤ e) (hD : 0 < D) (hd : 0 < d)
    (hcop : Nat.Coprime D d) (hsq : Squarefree d)
    (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p)
    (hQprime : ∀ p ∈ Q, p.Prime) :
    |(pairSieveData a b c e D W P A Q hD hQprime).remainder d| ≤
      4 * (D : ℝ) * d * 3 ^ d.primeFactors.card +
        2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * 3 ^ d.primeFactors.card := by
  classical
  let S := pairSieveData a b c e D W P A Q hD hQprime
  let r := D * d
  let width : ℝ := ((b - a : ℕ) : ℝ) * (e - c : ℕ)
  letI : NeZero D := ⟨Nat.ne_of_gt hD⟩
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  letI : NeZero r := ⟨Nat.ne_of_gt (Nat.mul_pos hD hd)⟩
  letI : ∀ p : d.primeFactors, NeZero p.val := fun p =>
    ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let R : Finset (ZMod r × ZMod r) := Finset.univ.filter fun v =>
    pairBaseReduction D d v.1 * pairBaseReduction D d v.2 = 1 ∧
      ∀ p : d.primeFactors,
        pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A))
          (pairPrimeReduction D d p v.1, pairPrimeReduction D d p v.2)
  have hX : S.X = (Nat.totient D : ℝ) * width / (D : ℝ) ^ 2 := by
    simp [S, pairSieveData, width]
    <;> ring
  have hlocalDensity (p : d.primeFactors) :
      S.density p.val =
        (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ) / (p.val : ℝ) ^ 2 := by
    change pairDensity p.val (decide ((p.val : ℝ) ≤ W))
      (decide (p.val ∉ P ∨ p.val ∉ A)) = _
    rw [pairDensity, ← pairBadCount_cast_eq_pairNu p.val (hd3 p.val p.property)]
  have hG : S.g d =
      (∏ p ∈ d.primeFactors,
        (pairBadCount p (decide ((p : ℝ) ≤ W))
          (decide (p ∉ P ∨ p ∉ A)) : ℝ)) / (d : ℝ) ^ 2 := by
    change (∏ p ∈ d.primeFactors, S.density p) = _
    calc
      _ = ∏ p ∈ d.primeFactors,
          (pairBadCount p (decide ((p : ℝ) ≤ W))
            (decide (p ∉ P ∨ p ∉ A)) : ℝ) / (p : ℝ) ^ 2 := by
        apply Finset.prod_congr rfl
        intro p hp
        exact hlocalDensity ⟨p, hp⟩
      _ = (∏ p ∈ d.primeFactors,
            (pairBadCount p (decide ((p : ℝ) ≤ W))
              (decide (p ∉ P ∨ p ∉ A)) : ℝ)) / (d : ℝ) ^ 2 := by
        rw [Finset.prod_div_distrib]
        have hpProd : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.prod_primeFactors_of_squarefree hsq
        rw [Finset.prod_pow, hpProd]
  have hcountSubtype :
      (∏ p : d.primeFactors,
        (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)) =
      ∏ p ∈ d.primeFactors,
        (pairBadCount p (decide ((p : ℝ) ≤ W))
          (decide (p ∉ P ∨ p ∉ A)) : ℝ) := by
    exact Finset.prod_coe_sort (d.primeFactors : Finset ℕ)
      (fun p : ℕ => (pairBadCount p (decide ((p : ℝ) ≤ W))
        (decide (p ∉ P ∨ p ∉ A)) : ℝ))
  have hcenter : S.X * S.g d =
      (Nat.totient D : ℝ) *
        (∏ p : d.primeFactors,
          (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)) *
        width / (r : ℝ) ^ 2 := by
    rw [hX, hG, ← hcountSubtype]
    dsimp [width, r]
    rw [Nat.cast_mul]
    have hDc : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
    have hdc : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    field_simp [hDc, hdc]
    <;> ring
  have hfilter0 := pairSieveData_local_filter_eq_crtRoots
    a b c e D d W P A Q hD hQprime
  have hfilterS :
      (S.objects.filter fun z => ∀ p ∈ d.primeFactors, S.bad p z) =
        (Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
          (fun z => pairResidue r z ∈ R) := by
    simpa [S, r, R] using hfilter0
  have hrem : S.remainder d =
      ((Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
        (fun z => pairResidue r z ∈ R)).card - S.X * S.g d := by
    have hw : ∀ z ∈ S.objects, S.weight z = 1 := by intro z hz; rfl
    rw [sieveRemainder_eq_filtered_card S d hw, hfilterS]
  have hrootCard : R.card = Nat.totient D *
      ∏ p : d.primeFactors,
        pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) := by
    simpa [R, Fintype.card_subtype] using
      pair_crt_divisibility_root_count D d W P A hcop
        (Nat.ne_of_gt hD) (Nat.ne_of_gt hd) hsq hd3
  have hrootLe : R.card ≤ D * d * 3 ^ d.primeFactors.card := by
    rw [hrootCard]
    calc
      Nat.totient D *
          (∏ p : d.primeFactors,
            pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
              (decide (p.val ∉ P ∨ p.val ∉ A))) ≤
          D * (d * 3 ^ d.primeFactors.card) :=
        Nat.mul_le_mul (Nat.totient_le D)
          (pairBadCount_product_le_d_three_pow_omega d W P A hsq hd3)
      _ = D * d * 3 ^ d.primeFactors.card := by ring
  have hrootCardReal : (R.card : ℝ) =
      (Nat.totient D : ℝ) *
        (∏ p : d.primeFactors,
          (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)) := by
    exact_mod_cast hrootCard
  have hgrid := pair_grid_count_area_error a b c e r hab hce
    (Nat.mul_pos hD hd) R
  have hgridMain :
      (R.card : ℝ) * ((b - a : ℕ) : ℝ) * (e - c : ℕ) / (r : ℝ) ^ 2 =
        S.X * S.g d := by
    calc
      _ = (Nat.totient D : ℝ) *
          (∏ p : d.primeFactors,
            (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
              (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)) *
          width / (r : ℝ) ^ 2 := by rw [hrootCardReal]; ring
      _ = S.X * S.g d := hcenter.symm
  have hgrid' :
      |(((Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
          fun z => pairResidue r z ∈ R).card : ℝ) - S.X * S.g d| ≤
        (D : ℝ) * d * 3 ^ d.primeFactors.card *
          (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) := by
    rw [← hgridMain]
    calc
      _ ≤ (R.card : ℝ) *
          (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) := hgrid
      _ ≤ ((D : ℝ) * d * 3 ^ d.primeFactors.card) *
          (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hrootLe
  rw [hrem]
  calc
    |(((Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
        fun z => pairResidue r z ∈ R).card : ℝ) - S.X * S.g d| ≤
      (D : ℝ) * d * 3 ^ d.primeFactors.card *
        (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) := hgrid'
    _ = 4 * (D : ℝ) * d * 3 ^ d.primeFactors.card +
        2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
          3 ^ d.primeFactors.card := by
      dsimp [r]
      rw [Nat.cast_mul]
      have hDc : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
      have hdc : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
      field_simp [hDc, hdc]
      <;> ring

theorem pairSieveData_remainderSum_bound_divisors
    (hc : ClassicalInputs) (a b c e D : ℕ) (level : ℝ)
    (W : ℝ) (P A Q : Finset ℕ)
    (hab : a ≤ b) (hce : c ≤ e) (hD : 0 < D)
    (hlevel : 1 ≤ level)
    (hQprime : ∀ p ∈ Q, p.Prime)
    (hQlarge : ∀ p ∈ Q, 3 ≤ p) (hQnotD : ∀ p ∈ Q, ¬p∣D) :
    ∃ Cτ Kτ : ℝ, 0 < Kτ ∧
      let S := pairSieveData a b c e D W P A Q hD hQprime
      S.remainderSum level ≤
        (4 * (D : ℝ) * (⌊level⌋₊ : ℝ) ^ 2 +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * (⌊level⌋₊ : ℝ)) *
          Kτ * (Real.log (2 * (⌊level⌋₊ : ℝ))) ^ Cτ := by
  classical
  let S := pairSieveData a b c e D W P A Q hD hQprime
  let N := ⌊level⌋₊
  obtain ⟨Cτ, Kτ, hKτ, hMoment⟩ := hc.divisors 2
  have hN : 1 ≤ N := by
    dsimp [N]
    exact (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ level)).2
      (by exact_mod_cast hlevel)
  have hmomentN := (hMoment (N : ℝ) (by exact_mod_cast hN)).2
  have hmomentBound :
      (∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) ^ 2) ≤
        Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ := by
    simpa [Nat.floor_natCast] using hmomentN
  have hsubset : S.products level ⊆ Finset.Icc 1 N := by
    exact Finset.filter_subset _ _
  have hpoint : ∀ d ∈ S.products level,
      |S.remainder d| ≤
        4 * (D : ℝ) * d * 3 ^ d.primeFactors.card +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * 3 ^ d.primeFactors.card := by
    intro d hdS
    have hmem := Finset.mem_filter.mp hdS
    have hd1 := (Finset.mem_Icc.mp hmem.1).1
    have hdpos : 0 < d := by omega
    rcases hmem.2 with ⟨hsq, hdPrimes⟩
    have hcop : Nat.Coprime D d := by
      by_contra hnotcop
      obtain ⟨p, hp, hpD, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotcop
      have hpFactor : p ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd, Nat.ne_of_gt hdpos⟩
      exact hQnotD p (hdPrimes hpFactor) hpD
    have hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p := by
      intro p hp
      exact hQlarge p (hdPrimes hp)
    exact pairSieveData_remainder_bound_strong a b c e D d W P A Q
      hab hce hD hdpos hcop hsq hd3 hQprime
  have hpowBound : ∀ d ∈ Finset.Icc 1 N,
      (3 : ℝ) ^ d.primeFactors.card ≤ (d.divisors.card : ℝ) ^ 2 := by
    intro d hd
    have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hnat := three_pow_primeFactors_le_divisor_card_sq d (Nat.ne_of_gt hdpos)
    exact_mod_cast hnat
  have hsumPow :
      (∑ d ∈ S.products level, (3 : ℝ) ^ d.primeFactors.card) ≤
        Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ := by
    calc
      (∑ d ∈ S.products level, (3 : ℝ) ^ d.primeFactors.card) ≤
          ∑ d ∈ S.products level, (d.divisors.card : ℝ) ^ 2 :=
        Finset.sum_le_sum (by
          intro d hd
          exact hpowBound d (hsubset hd))
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
          intro d hd hnot
          positivity)
      _ ≤ Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ := hmomentBound
  have hsumD :
      (∑ d ∈ S.products level,
        (d : ℝ) * (3 : ℝ) ^ d.primeFactors.card) ≤
        (N : ℝ) * (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ) := by
    calc
      _ ≤ ∑ d ∈ S.products level,
          (N : ℝ) * (3 : ℝ) ^ d.primeFactors.card := by
        apply Finset.sum_le_sum
        intro d hd
        have hdle : d ≤ N := (Finset.mem_Icc.mp (hsubset hd)).2
        have hcast : (d : ℝ) ≤ N := by exact_mod_cast hdle
        exact mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = (N : ℝ) * ∑ d ∈ S.products level,
          (3 : ℝ) ^ d.primeFactors.card := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumPow (by positivity)
  have hsumErrors :
      (∑ d ∈ S.products level, |S.remainder d|) ≤
        4 * (D : ℝ) *
            ((N : ℝ) * (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ)) +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
            (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ) := by
    calc
      _ ≤ ∑ d ∈ S.products level,
          (4 * (D : ℝ) * d * 3 ^ d.primeFactors.card +
            2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
              3 ^ d.primeFactors.card) := Finset.sum_le_sum hpoint
      _ = 4 * (D : ℝ) *
            (∑ d ∈ S.products level, (d : ℝ) * 3 ^ d.primeFactors.card) +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
            (∑ d ∈ S.products level, 3 ^ d.primeFactors.card) := by
        calc
          _ = ∑ d ∈ S.products level,
                (4 * (D : ℝ) * ((d : ℝ) * 3 ^ d.primeFactors.card) +
                  2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
                    3 ^ d.primeFactors.card) := by
            apply Finset.sum_congr rfl
            intro d hd
            ring
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hsumD (by positivity)
        · exact mul_le_mul_of_nonneg_left hsumPow (by positivity)
  refine ⟨Cτ, Kτ, hKτ, ?_⟩
  change (∑ d ∈ S.products level, |S.remainder d|) ≤ _
  calc
    (∑ d ∈ S.products level, |S.remainder d|) ≤
        4 * (D : ℝ) * ((N : ℝ) *
            (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ)) +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
            (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ) := hsumErrors
    _ = (4 * (D : ℝ) * (N : ℝ) ^ 2 +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * (N : ℝ)) *
          Kτ * (Real.log (2 * (N : ℝ))) ^ Cτ := by ring


end

end Erdos821.P9Core

end

-- Source module Erdos821.S9Budget.Proof
section
set_option maxHeartbeats 0

noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.S9Budget

open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core
attribute [local instance] Classical.propDecidable

theorem sqrt_le_mul_of_ge (a y : ℝ) (ha : 0 < a)
    (hy : (1 / a) ^ 2 ≤ y) (hy0 : 0 < y) :
    Real.sqrt y ≤ a * y := by
  have hrecip : 0 < 1 / a := by positivity
  have hroot : 1 / a ≤ Real.sqrt y := by
    rw [← Real.sqrt_sq hrecip.le]
    exact Real.sqrt_le_sqrt hy
  have hmul : 1 ≤ a * Real.sqrt y := by
    have h := mul_le_mul_of_nonneg_left hroot ha.le
    have hcan : a * (1 / a) = 1 := by field_simp [ha.ne']
    rw [hcan] at h
    linarith
  have hsq : y = Real.sqrt y * Real.sqrt y :=
    (Real.mul_self_sqrt hy0.le).symm
  calc
    Real.sqrt y = 1 * Real.sqrt y := by ring
    _ ≤ (a * Real.sqrt y) * Real.sqrt y :=
      mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
    _ = a * (Real.sqrt y * Real.sqrt y) := by ring
    _ = a * y := congrArg (fun t : ℝ => a * t) hsq.symm

theorem pairSieveData_densityBounds_explicit
    (a b c e D : ℕ) (W z : ℝ) (P A Q : Finset ℕ)
    (hD : 0 < D) (hW2 : 2 ≤ W) (hWz : W ≤ z) (hz : 1 < z)
    (hQsubset : Q ⊆ primesUpTo z)
    (hQprime : ∀ p ∈ Q, p.Prime) (hQlarge : ∀ p ∈ Q, 3 ≤ p)
    (hQnotD : ∀ p ∈ Q, ¬ p ∣ D)
    (hPsubset : P ⊆ primesUpTo W) (hAsubset : A ⊆ P)
    (Kₘ : ℝ)
    (hM : ∀ y : ℝ, 2 ≤ y →
      |(∑ p ∈ primesUpTo y, (p : ℝ)⁻¹) - Real.log (Real.log y)| ≤ Kₘ) :
    (pairSieveData a b c e D W P A Q hD hQprime).densityBounds z (2 / 9)
      (3 * (Real.log 2 + 2 * Kₘ) + 1) := by
  classical
  have hKₘ0 : 0 ≤ Kₘ := by
    have htwo := hM 2 (by norm_num)
    exact le_trans (abs_nonneg _) htwo
  let C₀ : ℝ := 3 * (Real.log 2 + 2 * Kₘ) + 1
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  let S := pairSieveData a b c e D W P A Q hD hQprime
  have hInterval (w : ℝ) (hw : 1 < w) :
      (∑ p ∈ Q.filter fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w ^ (2 : ℕ),
        S.density p) ≤ C₀ := by
    let I := Q.filter fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w ^ (2 : ℕ)
    have hlocal (p : ℕ) (hp : p ∈ I) : S.density p ≤ 3 / (p : ℝ) := by
      have hpQ := (Finset.mem_filter.mp hp).1
      have hpP := hQprime p hpQ
      have hp3 := hQlarge p hpQ
      simpa [S, pairSieveData] using (pair_density_bound p hpP hp3
        (decide ((p : ℝ) ≤ W)) (decide (p ∉ P ∨ p ∉ A))).2.1
    have hIle : (∑ p ∈ I, S.density p) ≤ 3 * (∑ p ∈ I, (p : ℝ)⁻¹) := by
      calc
        _ ≤ ∑ p ∈ I, 3 / (p : ℝ) := Finset.sum_le_sum (by
          intro p hp
          exact hlocal p hp)
        _ = 3 * (∑ p ∈ I, (p : ℝ)⁻¹) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.mul_sum]
    by_cases hw2 : 2 ≤ w
    · let Qlo := primesUpTo w
      let Qhi := primesUpTo (w ^ 2)
      have hWw2 : w ≤ w ^ 2 := by nlinarith
      have hQlo : Qlo ⊆ Qhi := by
        apply primesUpTo_mono hWw2 (by linarith) (by positivity)
      have hIsub : I ⊆ Qhi \ Qlo := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpQ, ⟨hwp, hpw2⟩⟩
        have hpPrime := hQprime p hpQ
        have hpHi : p ∈ Qhi :=
          (mem_primesUpTo_iff (w ^ 2) (by positivity) p).2 ⟨hpPrime, hpw2⟩
        have hpNotLo : p ∉ Qlo := by
          intro hpLo
          exact (not_lt_of_ge
            ((mem_primesUpTo_iff w (by linarith) p).1 hpLo).2) hwp
        exact Finset.mem_sdiff.mpr ⟨hpHi, hpNotLo⟩
      have hrecipDiff :
          (∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹) =
            (∑ p ∈ Qhi, (p : ℝ)⁻¹) - ∑ p ∈ Qlo, (p : ℝ)⁻¹ := by
        have hsum :
            (∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹) +
                ∑ p ∈ Qlo, (p : ℝ)⁻¹ =
              ∑ p ∈ Qhi, (p : ℝ)⁻¹ := Finset.sum_sdiff hQlo
        linarith
      have hhighBound :
          (∑ p ∈ Qhi, (p : ℝ)⁻¹) - Real.log (Real.log (w ^ 2)) ≤ Kₘ :=
        (abs_le.mp (hM (w ^ 2) (by nlinarith))).2
      have hlowBound : Real.log (Real.log w) -
          (∑ p ∈ Qlo, (p : ℝ)⁻¹) ≤ Kₘ := by
        have h := (abs_le.mp (hM w (by linarith))).1
        linarith
      have hlogRatio :
          Real.log (Real.log (w ^ 2)) - Real.log (Real.log w) = Real.log 2 := by
        have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
        rw [Real.log_pow]
        norm_num1
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hlogw)]
        ring
      have hrecipI : (∑ p ∈ I, (p : ℝ)⁻¹) ≤ Real.log 2 + 2 * Kₘ := by
        calc
          (∑ p ∈ I, (p : ℝ)⁻¹) ≤ ∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hIsub (by
              intro p hp hnot
              exact inv_nonneg.mpr (Nat.cast_nonneg p))
          _ = (∑ p ∈ Qhi, (p : ℝ)⁻¹) - ∑ p ∈ Qlo, (p : ℝ)⁻¹ := hrecipDiff
          _ ≤ Real.log (Real.log (w ^ 2)) - Real.log (Real.log w) + 2 * Kₘ := by
            linarith [hhighBound, hlowBound]
          _ = Real.log 2 + 2 * Kₘ := by rw [hlogRatio]
      have hILeC : (∑ p ∈ I, S.density p) ≤ C₀ := by
        calc
          _ ≤ 3 * (∑ p ∈ I, (p : ℝ)⁻¹) := hIle
          _ ≤ 3 * (Real.log 2 + 2 * Kₘ) := by nlinarith
          _ ≤ C₀ := by dsimp [C₀]; linarith
      simpa [I] using hILeC
    · have hwLt : w < 2 := lt_of_not_ge hw2
      have hwSq : w ^ 2 < 4 := by nlinarith
      have hIone : I ⊆ {3} := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpQ, ⟨hwp, hpw2⟩⟩
        have hpNat := hQlarge p hpQ
        have hpLt : (p : ℝ) < 4 := lt_of_le_of_lt hpw2 hwSq
        have hpNatLt : p < 4 := by exact_mod_cast hpLt
        have hpeq : p = 3 := by omega
        simp [hpeq]
      have hIleOne : (∑ p ∈ I, S.density p) ≤ 1 := by
        calc
          _ ≤ ∑ p ∈ I, 1 := Finset.sum_le_sum (by
            intro p hp
            have hpQ := (Finset.mem_filter.mp hp).1
            have h := (pair_density_bound p (hQprime p hpQ) (hQlarge p hpQ)
              (decide ((p : ℝ) ≤ W)) (decide (p ∉ P ∨ p ∉ A))).2.2
            simpa [S, pairSieveData] using
              (h.trans (by norm_num : (7 / 9 : ℝ) ≤ 1)))
          _ ≤ ∑ p ∈ ({3} : Finset ℕ), (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hIone (by
              intro p hp hnot
              norm_num)
          _ = 1 := by simp
      have hILeC : (∑ p ∈ I, S.density p) ≤ C₀ := by
        calc
          _ ≤ 1 := hIleOne
          _ ≤ C₀ := by dsimp [C₀]; linarith [hKₘ0, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      simpa [I] using hILeC
  have hW0 : 0 ≤ W := by linarith
  have hz0 : 0 ≤ z := le_trans hW0 hWz
  refine ⟨hz, by norm_num, ?_, ?_⟩
  · intro p hp
    have hpPrime := hQprime p hp
    have hpz := (mem_primesUpTo_iff z hz0 p).1 (hQsubset hp)
    have hlocal := pair_density_bound p hpPrime (hQlarge p hp)
      (decide ((p : ℝ) ≤ W)) (decide (p ∉ P ∨ p ∉ A))
    constructor
    · exact hpz.2
    constructor
    · exact hlocal.1
    · have hDensity : S.density p ≤ 7 / 9 := by
        simpa [S, pairSieveData] using hlocal.2.2
      calc
        S.density p ≤ 7 / 9 := hDensity
        _ ≤ 1 - 2 / 9 := by norm_num
  · intro w hw
    simpa [S, pairSieveData] using hInterval w hw

theorem pairSieveData_remainderSum_bound_uniform (hc : ClassicalInputs) :
    ∃ Cτ Kτ : ℝ, 0 < Kτ ∧
      ∀ (a b c e D : ℕ) (level : ℝ) (W : ℝ) (P A Q : Finset ℕ)
        (hab : a ≤ b) (hce : c ≤ e) (hD : 0 < D) (hlevel : 1 ≤ level)
        (hQprime : ∀ p ∈ Q, p.Prime) (hQlarge : ∀ p ∈ Q, 3 ≤ p)
        (hQnotD : ∀ p ∈ Q, ¬ p ∣ D),
        let S := pairSieveData a b c e D W P A Q hD hQprime
        S.remainderSum level ≤
          (4 * (D : ℝ) * (⌊level⌋₊ : ℝ) ^ 2 +
            2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * (⌊level⌋₊ : ℝ)) *
            Kτ * (Real.log (2 * (⌊level⌋₊ : ℝ))) ^ Cτ := by
  classical
  obtain ⟨Cτ, Kτ, hKτ, hMoment⟩ := hc.divisors 2
  refine ⟨Cτ, Kτ, hKτ, ?_⟩
  intro a b c e D level W P A Q hab hce hD hlevel hQprime hQlarge hQnotD
  let S := pairSieveData a b c e D W P A Q hD hQprime
  let N := ⌊level⌋₊
  have hN : 1 ≤ N := by
    dsimp [N]
    exact (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ level)).2
      (by exact_mod_cast hlevel)
  have hmomentN := (hMoment (N : ℝ) (by exact_mod_cast hN)).2
  have hmomentBound :
      (∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) ^ 2) ≤
        Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ := by
    simpa [Nat.floor_natCast] using hmomentN
  have hsubset : S.products level ⊆ Finset.Icc 1 N := by
    exact Finset.filter_subset _ _
  have hpoint : ∀ d ∈ S.products level,
      |S.remainder d| ≤
        4 * (D : ℝ) * d * 3 ^ d.primeFactors.card +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * 3 ^ d.primeFactors.card := by
    intro d hdS
    have hmem := Finset.mem_filter.mp hdS
    have hd1 := (Finset.mem_Icc.mp hmem.1).1
    have hdpos : 0 < d := by omega
    rcases hmem.2 with ⟨hsq, hdPrimes⟩
    have hcop : Nat.Coprime D d := by
      by_contra hnotcop
      obtain ⟨p, hp, hpD, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotcop
      have hpFactor : p ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd, Nat.ne_of_gt hdpos⟩
      exact hQnotD p (hdPrimes hpFactor) hpD
    have hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p := by
      intro p hp
      exact hQlarge p (hdPrimes hp)
    exact pairSieveData_remainder_bound_strong a b c e D d W P A Q
      hab hce hD hdpos hcop hsq hd3 hQprime
  have hpowBound : ∀ d ∈ Finset.Icc 1 N,
      (3 : ℝ) ^ d.primeFactors.card ≤ (d.divisors.card : ℝ) ^ 2 := by
    intro d hd
    have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hnat := three_pow_primeFactors_le_divisor_card_sq d (Nat.ne_of_gt hdpos)
    exact_mod_cast hnat
  have hsumPow :
      (∑ d ∈ S.products level, (3 : ℝ) ^ d.primeFactors.card) ≤
        Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ := by
    calc
      (∑ d ∈ S.products level, (3 : ℝ) ^ d.primeFactors.card) ≤
          ∑ d ∈ S.products level, (d.divisors.card : ℝ) ^ 2 :=
        Finset.sum_le_sum (by
          intro d hd
          exact hpowBound d (hsubset hd))
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
          intro d hd hnot
          positivity)
      _ ≤ Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ := hmomentBound
  have hsumD :
      (∑ d ∈ S.products level,
        (d : ℝ) * (3 : ℝ) ^ d.primeFactors.card) ≤
        (N : ℝ) * (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ) := by
    calc
      _ ≤ ∑ d ∈ S.products level,
          (N : ℝ) * (3 : ℝ) ^ d.primeFactors.card := by
        apply Finset.sum_le_sum
        intro d hd
        have hdle : d ≤ N := (Finset.mem_Icc.mp (hsubset hd)).2
        have hcast : (d : ℝ) ≤ N := by exact_mod_cast hdle
        exact mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = (N : ℝ) * ∑ d ∈ S.products level,
          (3 : ℝ) ^ d.primeFactors.card := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumPow (by positivity)
  have hsumErrors :
      (∑ d ∈ S.products level, |S.remainder d|) ≤
        4 * (D : ℝ) *
            ((N : ℝ) * (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ)) +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
            (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ) := by
    calc
      _ ≤ ∑ d ∈ S.products level,
          (4 * (D : ℝ) * d * 3 ^ d.primeFactors.card +
            2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
              3 ^ d.primeFactors.card) := Finset.sum_le_sum hpoint
      _ = 4 * (D : ℝ) *
            (∑ d ∈ S.products level, (d : ℝ) * 3 ^ d.primeFactors.card) +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
            (∑ d ∈ S.products level, 3 ^ d.primeFactors.card) := by
        calc
          _ = ∑ d ∈ S.products level,
                (4 * (D : ℝ) * ((d : ℝ) * 3 ^ d.primeFactors.card) +
                  2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
                    3 ^ d.primeFactors.card) := by
            apply Finset.sum_congr rfl
            intro d hd
            ring
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hsumD (by positivity)
        · exact mul_le_mul_of_nonneg_left hsumPow (by positivity)
  change (∑ d ∈ S.products level, |S.remainder d|) ≤ _
  calc
    (∑ d ∈ S.products level, |S.remainder d|) ≤
        4 * (D : ℝ) * ((N : ℝ) *
            (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ)) +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) *
            (Kτ * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ Cτ) := hsumErrors
    _ = (4 * (D : ℝ) * (N : ℝ) ^ 2 +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * (N : ℝ)) *
          Kτ * (Real.log (2 * (N : ℝ))) ^ Cτ := by ring

def logMomentFactor (A : ℝ) : ℝ :=
  max 1 (max ((Real.log 2) ^ A) (3 ^ max A 0))

theorem logMoment_majorant (x Y A : ℝ) (hx : 4 ≤ x) (hL : 3 ≤ L x)
    (hY : 1 ≤ Y) (hYx : Y ≤ x ^ 2) :
    Real.log (2 * Y) ^ A ≤ logMomentFactor A * L x ^ max A 0 := by
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hargpos : 0 < 2 * Y := by positivity
  have hargupper : 2 * Y ≤ 2 * x ^ 2 := by nlinarith
  have hzupper : Real.log (2 * Y) ≤ 3 * L x := by
    change Real.log (2 * Y) ≤ 3 * Real.log x
    have hu := Real.log_le_log hargpos hargupper
    have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero _ hxpos.ne'
    rw [Real.log_mul (by norm_num) hx2ne, Real.log_pow] at hu
    norm_num1 at hu
    have hLlog : 3 ≤ Real.log x := by simpa [L] using hL
    nlinarith [hlog2le]
  have harglower : 2 ≤ 2 * Y := by nlinarith
  have hzlower : Real.log 2 ≤ Real.log (2 * Y) :=
    Real.log_le_log (by norm_num) harglower
  have hzpos : 0 < Real.log (2 * Y) := hlog2pos.trans_le hzlower
  by_cases hA : 0 ≤ A
  · have hD : max A 0 = A := max_eq_left hA
    have hpow := Real.rpow_le_rpow (x := Real.log (2 * Y))
      (y := 3 * L x) (z := A) (le_of_lt hzpos) hzupper hA
    have hmul : (3 * L x) ^ A = 3 ^ A * L x ^ A :=
      Real.mul_rpow (by norm_num) (le_of_lt hLpos)
    have hK : 3 ^ A ≤ logMomentFactor A := by
      dsimp [logMomentFactor]
      rw [hD]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    calc
      Real.log (2 * Y) ^ A ≤ (3 * L x) ^ A := hpow
      _ = 3 ^ A * L x ^ A := hmul
      _ ≤ logMomentFactor A * L x ^ max A 0 := by
        rw [hD]
        exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (le_of_lt hLpos) A)
  · have hAneg : A < 0 := lt_of_not_ge hA
    have hD : max A 0 = 0 := max_eq_right (le_of_lt hAneg)
    have hinv : (Real.log (2 * Y))⁻¹ ≤ (Real.log 2)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hlog2pos hzlower
    have hpow := Real.rpow_le_rpow (x := (Real.log (2 * Y))⁻¹)
      (y := (Real.log 2)⁻¹) (z := -A) (by positivity) hinv (by linarith)
    have hident (z : ℝ) : z ^ A = z⁻¹ ^ (-A) := by
      calc
        z ^ A = z ^ (-(-A)) := by congr 1 <;> ring
        _ = z⁻¹ ^ (-A) := Real.rpow_neg_eq_inv_rpow z (-A)
    have hK : (Real.log 2) ^ A ≤ logMomentFactor A := by
      dsimp [logMomentFactor]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    calc
      Real.log (2 * Y) ^ A = (Real.log (2 * Y))⁻¹ ^ (-A) := hident _
      _ ≤ (Real.log 2)⁻¹ ^ (-A) := hpow
      _ = (Real.log 2) ^ A := by rw [← hident]
      _ ≤ logMomentFactor A := hK
      _ = logMomentFactor A * L x ^ max A 0 := by simp [hD]

theorem dyadic_nat_width_le (M : ℝ) (hM : 0 ≤ M) :
    ((⌈2 * M⌉₊ - ⌈M⌉₊ : ℕ) : ℝ) ≤ M + 1 := by
  have hceil : ⌈M⌉₊ ≤ ⌈2 * M⌉₊ := Nat.ceil_mono (by linarith)
  rw [Nat.cast_sub hceil]
  have hlo := Nat.le_ceil M
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 2 * M by linarith)
  linarith

theorem sieveProduct_pos (y : ℝ) : 0 < sieveProduct y := by
  unfold sieveProduct
  apply Finset.prod_pos
  intro p hp
  have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
  have hpCast : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.one_lt
  have hpPos : 0 < (p : ℝ) := Nat.cast_pos.mpr hpPrime.pos
  have hfrac : 1 / (p : ℝ) < 1 := (div_lt_one hpPos).2 hpCast
  have hbase : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr hfrac
  simpa [one_div] using hbase

theorem pairAComp_nonneg_of_prime (p D : ℕ) (A : Finset ℕ)
    (hp : p.Prime) : 0 ≤ pairAComp p D A := by
  by_cases h : p ∈ A ∧ ¬ p ∣ D
  · rw [pairAComp, if_pos h]
    have hpCast : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpPos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hfrac : 1 / (p : ℝ) < 1 := (div_lt_one hpPos).2 hpCast
    have hbase : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr hfrac
    exact inv_nonneg.mpr (by simpa [one_div] using hbase.le)
  · simp [pairAComp, h]

theorem permissionMaskProbability_nonneg (P : Finset ℕ)
    (allow : PermissionIndex P → Bool) :
    0 ≤ permissionMaskProbability P (1 / 2) allow := by
  unfold permissionMaskProbability
  apply Finset.prod_nonneg
  intro p hp
  cases hv : allow p <;> norm_num [hv]

theorem permissionAllowed_subset (R : Finset ℕ) (allow : PermissionIndex R → Bool) :
    S56Core.permissionAllowed R allow ⊆ R := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
  exact q.property

theorem groupPrimeSet_subset_primeUpTo_W
    (C : CandidateData) (x : ℝ)
    (hb : C.bands.geometry.b = 1 / 5)
    (hd : C.bands.geometry.d = 2 / 5)
    (hAd : Admissible C.bands.geometry x (C.bands.groups x))
    (hL : 1 ≤ L x) :
    groupPrimeSet (C.bands.groups x) ⊆ primesUpTo (W x) := by
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨g, hg⟩
  have hbound := hAd.2.2.2.1 g p hg.2
  have hpUpper : (p : ℝ) ≤ Real.exp (L x ^ (2 / 5 : ℝ)) := by
    by_cases hsmall : g ∈ (C.bands.groups x).small
    · simp only [if_pos hsmall] at hbound
      have hu := hbound.2
      have hsmallExp : L x ^ (1 / 5 : ℝ) ≤ L x ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      have hu' : (p : ℝ) ≤ Real.exp (L x ^ (1 / 5 : ℝ)) := by
        simpa [hb] using hu
      exact hu'.trans (Real.exp_le_exp.mpr hsmallExp)
    · simp only [if_neg hsmall] at hbound
      simpa [hd] using hbound.2
  have hpow : L x ^ (2 / 5 : ℝ) ≤ Real.sqrt (L x) := by
    calc
      L x ^ (2 / 5 : ℝ) ≤ L x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = Real.sqrt (L x) := (Real.sqrt_eq_rpow _).symm
  have hprimebound : (p : ℝ) ≤ W x := by
    change (p : ℝ) ≤ Real.exp (Real.sqrt (L x))
    exact hpUpper.trans (Real.exp_le_exp.mpr hpow)
  have hW0 : 0 ≤ W x := by
    change 0 ≤ Real.exp (Real.sqrt (L x))
    exact (Real.exp_pos _).le
  exact (mem_primesUpTo_iff (W x) hW0 p).2
    ⟨(C.bands.groups x).prime g p hg.2, hprimebound⟩

theorem totient_box_density_bound (D : ℕ) (u v : ℝ) (hD : 0 < D)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((Nat.totient D : ℝ) * u * v) / (D : ℝ) ^ 2 ≤ (u * v) / (D : ℝ) := by
  have hDreal : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have htot : (Nat.totient D : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.totient_le D
  have hratio : (Nat.totient D : ℝ) / (D : ℝ) ≤ 1 :=
    (div_le_iff₀ hDreal).2 (by linarith)
  have harea : 0 ≤ u * v := mul_nonneg hu hv
  calc
    ((Nat.totient D : ℝ) * u * v) / (D : ℝ) ^ 2 =
        ((Nat.totient D : ℝ) / (D : ℝ)) * ((u * v) / (D : ℝ)) := by
      field_simp [ne_of_gt hDreal]
      <;> ring
    _ ≤ 1 * ((u * v) / (D : ℝ)) :=
      mul_le_mul_of_nonneg_right hratio (div_nonneg harea hDreal.le)
    _ = (u * v) / (D : ℝ) := by ring

theorem pairSieveBudgetTask_proof : S56Core.PairSieveBudgetTask := by
  intro hc hs hDivTask hMaskTask δ C hC
  have hCOriginal := hC
  rcases hC with
    ⟨hBandValid, hC1eq, hC2eq, hRatioEq, hSEq, hDelta, hScale, hPrefix,
      hGap, hQeq, hEllEq, hGeomA, hGeomB, hGeomC, hGeomD, hMicro,
      hThetaLower, hThetaUpper, hTheta10, hThetaExtra, hPsiSmooth,
      hPsiSupport, hPsiNonneg, hPsiInterval⟩
  rcases hBandValid with
    ⟨hR0, hBandC1Pos, hBandC1C2, hBandSPos, hBandRatio, hBandSmall,
      hBandGap, hBandLast, hBandTail⟩
  rcases hBandTail with ⟨cmin, cmax, hcmin, hcmax, hBandEvents⟩
  have hAdmissibleEventually :
      ∀ᶠ x : ℝ in atTop, Admissible C.bands.geometry x (C.bands.groups x) := by
    filter_upwards [hBandEvents] with x hx
    exact hx.1
  have hThetaPos : 0 < C.theta := by
    have hc2pos : 0 < C.bands.c₂ := hBandC1Pos.trans hBandC1C2
    have hleft : 0 < C.bands.c₂ * C.bands.s' / (2 : ℝ) ^ C.micro := by
      positivity
    linarith
  have htheta10' : 10 * C.theta ≤ (1 / 20 : ℝ) := by
    exact hTheta10
  rcases hc.mertens.1 with ⟨Kₘ, hMertens⟩
  have hKₘ0 : 0 ≤ Kₘ := by
    have htwo := hMertens 2 (by norm_num)
    exact le_trans (abs_nonneg _) htwo
  let C₀ : ℝ := 3 * (Real.log 2 + 2 * Kₘ) + 1
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  rcases hs.block (2 / 9) C₀ (by norm_num) hC₀ with
    ⟨Kblock, hKblock, hblock0, hblock⟩
  obtain ⟨Cτ, Kτ, hKτ, hRemainder⟩ :=
    pairSieveData_remainderSum_bound_uniform hc
  rcases hDivTask with ⟨Kdiv, hKdiv, hDivEventually⟩
  have hMaskEventually := hMaskTask δ C hCOriginal
  have hLtop : Tendsto (fun x : ℝ => L x) atTop atTop := by
    simpa [L] using Real.tendsto_log_atTop
  have hLargeEventually : ∀ᶠ x : ℝ in atTop,
      4 ≤ x ∧ 3 ≤ L x ∧ (1 / C.theta) ^ 2 ≤ L x := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      hLtop.eventually_ge_atTop 3,
      hLtop.eventually_ge_atTop ((1 / C.theta) ^ 2)] with x hx4 hxL hxTheta
    exact ⟨hx4, hxL, hxTheta⟩
  let Aerr : ℝ := max Cτ 0
  let logFactor : ℝ := logMomentFactor Cτ
  have hlogFactorPos : 0 < logFactor := by
    dsimp [logFactor, logMomentFactor]
    positivity
  let Kmain : ℝ := Kblock * (8 * Real.exp 2) * Kdiv
  let Kerror : ℝ := Kblock * (8 * Kτ * logFactor)
  let Ktotal : ℝ := Kmain + Kerror
  have hKmain : 0 < Kmain := by dsimp [Kmain]; positivity
  have hKerror : 0 < Kerror := by dsimp [Kerror]; positivity
  have hKtotal : 0 < Ktotal := by dsimp [Ktotal]; positivity
  refine ⟨Aerr, Ktotal, hKtotal, ?_⟩
  filter_upwards [hLargeEventually, hDivEventually, hMaskEventually,
      hAdmissibleEventually] with x hx hDivX hMaskX hAd
  rcases hx with ⟨hx4, hL3, hLTheta⟩
  intro M N D R hD hM0 hN0 hMx hNx hDsize hDprime hR
  have hxpos : 0 < x := by linarith
  have hxone : 1 ≤ x := by linarith
  have hxgtone : 1 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hLone : 1 ≤ L x := by linarith
  have hsqrtScale : Real.sqrt (L x) ≤ C.theta * L x :=
    sqrt_le_mul_of_ge C.theta (L x) hThetaPos hLTheta hLpos
  let z : ℝ := x ^ C.theta
  have hz : 1 < z := by
    dsimp [z]
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hxgtone hThetaPos
    simpa using hpow
  have hz0 : 0 ≤ z := le_trans (by norm_num : (0 : ℝ) ≤ 1) hz.le
  have hW2 : 2 ≤ W x := by
    have hroot : 1 ≤ Real.sqrt (L x) := by
      calc
        1 = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (L x) := Real.sqrt_le_sqrt (by linarith)
    have hexp : 2 ≤ Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      linarith
    change 2 ≤ Real.exp (Real.sqrt (L x))
    exact hexp.trans (Real.exp_le_exp.mpr hroot)
  have hWz : W x ≤ z := by
    change Real.exp (Real.sqrt (L x)) ≤ x ^ C.theta
    rw [Real.rpow_def_of_pos hxpos]
    exact Real.exp_le_exp.mpr (by simpa [L, mul_comm] using hsqrtScale)
  have hlevel : 1 ≤ z ^ (10 : ℕ) := by
    dsimp [z]
    exact one_le_pow₀ hz.le
  have hlevelPow : z ^ (10 : ℕ) ≤ x ^ (1 / 20 : ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hxone (by nlinarith [hTheta10])
  have hLxBound : 3 ≤ L x := hL3
  let level : ℝ := z ^ (10 : ℕ)
  let nlevel : ℕ := ⌊level⌋₊
  have hnlevelGe : 1 ≤ nlevel := by
    dsimp [nlevel, level]
    exact (Nat.le_floor_iff (by positivity)).2 (by exact_mod_cast hlevel)
  have hnlevelCast : (nlevel : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
    dsimp [nlevel, level]
    exact (Nat.floor_le (by positivity)).trans hlevelPow
  have hnlevelSquare : (nlevel : ℝ) ^ 2 ≤ x ^ (1 / 10 : ℝ) := by
    have hpowSquare : (x ^ (1 / 20 : ℝ)) ^ 2 = x ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      congr 1 <;> norm_num
    calc
      (nlevel : ℝ) ^ 2 = (nlevel : ℝ) * nlevel := by ring
      _ ≤ (x ^ (1 / 20 : ℝ)) * x ^ (1 / 20 : ℝ) :=
        mul_le_mul hnlevelCast hnlevelCast (by positivity) (by positivity)
      _ = x ^ (1 / 10 : ℝ) := by rw [← hpowSquare]; ring
  have hxPowOne : x ^ (1 / 20 : ℝ) ≤ x := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hxone
      (by norm_num : (1 / 20 : ℝ) ≤ 1)
    simpa using hpow
  have hnlevelX2Nat : (nlevel : ℝ) ≤ x ^ (2 : ℕ) := by
    calc
      (nlevel : ℝ) ≤ x ^ (1 / 20 : ℝ) := hnlevelCast
      _ ≤ x := hxPowOne
      _ ≤ x ^ (2 : ℕ) := by nlinarith [hxone]
  have hlogRem := logMoment_majorant x (nlevel : ℝ) Cτ hx4 hLxBound
    (by exact_mod_cast hnlevelGe) hnlevelX2Nat
  have hx054 : 1 ≤ x ^ (0.54 : ℝ) := by
    calc
      1 = x ^ (0 : ℝ) := by simp
      _ ≤ x ^ (0.54 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxone (by norm_num)
  let wm : ℝ := ((⌈2 * M⌉₊ - ⌈M⌉₊ : ℕ) : ℝ)
  let wn : ℝ := ((⌈2 * N⌉₊ - ⌈N⌉₊ : ℕ) : ℝ)
  have hceilM : ⌈M⌉₊ ≤ ⌈2 * M⌉₊ := Nat.ceil_mono (by linarith)
  have hceilN : ⌈N⌉₊ ≤ ⌈2 * N⌉₊ := Nat.ceil_mono (by linarith)
  have hwm0 : 0 ≤ wm := by
    dsimp [wm]
    exact Nat.cast_nonneg _
  have hwn0 : 0 ≤ wn := by
    dsimp [wn]
    exact Nat.cast_nonneg _
  have hwmBound : wm ≤ M + 1 := by
    simpa [wm] using dyadic_nat_width_le M hM0
  have hwnBound : wn ≤ N + 1 := by
    simpa [wn] using dyadic_nat_width_le N hN0
  have hwidthSum : wm + wn ≤ 4 * x ^ (0.54 : ℝ) := by
    linarith [hwmBound, hwnBound, hMx, hNx, hx054]
  let area : ℝ := wm * wn
  have harea0 : 0 ≤ area := by dsimp [area]; positivity
  let Xlo : ℝ := area / (D : ℝ)
  have hwidthSquare : 4 * (D : ℝ) * (nlevel : ℝ) ^ 2 ≤
      4 * (D : ℝ) * x ^ (1 / 10 : ℝ) := by
    exact mul_le_mul_of_nonneg_left hnlevelSquare (by positivity)
  have hwidthRemainder :
      2 * (wm + wn) * (nlevel : ℝ) ≤ 8 * x ^ (0.59 : ℝ) := by
    have hprodBound : x ^ (0.54 : ℝ) * x ^ (1 / 20 : ℝ) ≤
        x ^ (0.59 : ℝ) := by
      have heq : x ^ (0.54 : ℝ) * x ^ (1 / 20 : ℝ) = x ^ (0.59 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        congr 1 <;> norm_num
      exact le_of_eq heq
    have hmul := mul_le_mul hwidthSum hnlevelCast (by positivity)
      (by positivity : 0 ≤ 4 * x ^ (0.54 : ℝ))
    calc
      2 * (wm + wn) * (nlevel : ℝ) ≤
          8 * (x ^ (0.54 : ℝ) * x ^ (1 / 20 : ℝ)) := by nlinarith
      _ ≤ 8 * x ^ (0.59 : ℝ) := mul_le_mul_of_nonneg_left hprodBound (by norm_num)
  have herrorCore :
      (4 * (D : ℝ) * (nlevel : ℝ) ^ 2 +
        2 * (wm + wn) * (nlevel : ℝ)) ≤
      8 * ((D : ℝ) * x ^ (0.1 : ℝ) + x ^ (0.59 : ℝ)) := by
    have hDreal : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
    have hxPowEq : x ^ (1 / 10 : ℝ) = x ^ (0.1 : ℝ) := by congr 1 <;> norm_num
    rw [hxPowEq] at hwidthSquare
    calc
      _ ≤ 4 * (D : ℝ) * x ^ (0.1 : ℝ) + 8 * x ^ (0.59 : ℝ) :=
        add_le_add hwidthSquare hwidthRemainder
      _ ≤ 8 * ((D : ℝ) * x ^ (0.1 : ℝ) + x ^ (0.59 : ℝ)) := by nlinarith
  have herrorBound :
      (4 * (D : ℝ) * (nlevel : ℝ) ^ 2 +
        2 * (wm + wn) * (nlevel : ℝ)) * Kτ *
          (Real.log (2 * (nlevel : ℝ))) ^ Cτ ≤
        8 * Kτ * logFactor *
          (((D : ℝ) * x ^ (0.1 : ℝ) + x ^ (0.59 : ℝ)) *
            L x ^ Aerr) := by
    have hlogBase : 0 < Real.log (2 * (nlevel : ℝ)) := by
      apply Real.log_pos
      have hnNat : 1 < 2 * nlevel := by omega
      exact_mod_cast hnNat
    have hlogPow0 : 0 ≤ (Real.log (2 * (nlevel : ℝ))) ^ Cτ :=
      Real.rpow_nonneg hlogBase.le Cτ
    have hlogCompare :
        (Real.log (2 * (nlevel : ℝ))) ^ Cτ ≤ logFactor * L x ^ Aerr := by
      dsimp [logFactor, Aerr]
      exact hlogRem
    calc
      _ ≤ (8 * ((D : ℝ) * x ^ (0.1 : ℝ) + x ^ (0.59 : ℝ)) * Kτ) *
            (Real.log (2 * (nlevel : ℝ))) ^ Cτ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right herrorCore (le_of_lt hKτ)) hlogPow0
      _ = (8 * ((D : ℝ) * x ^ (0.1 : ℝ) + x ^ (0.59 : ℝ)) * Kτ) *
            (Real.log (2 * (nlevel : ℝ))) ^ Cτ := by ring
      _ ≤ (8 * ((D : ℝ) * x ^ (0.1 : ℝ) + x ^ (0.59 : ℝ)) * Kτ) *
            (logFactor * L x ^ Aerr) :=
        mul_le_mul_of_nonneg_left hlogCompare (by positivity)
      _ = 8 * Kτ * logFactor *
            (((D : ℝ) * x ^ (0.1 : ℝ) + x ^ (0.59 : ℝ)) *
              L x ^ Aerr) := by ring
  have hLpow0 : 0 ≤ L x ^ Aerr := Real.rpow_nonneg hLpos.le _
  let errorTerm : ℝ :=
    ((D : ℝ) * x ^ (0.1 : ℝ) + x ^ (0.59 : ℝ)) * L x ^ Aerr
  have herrorTerm0 : 0 ≤ errorTerm := by
    dsimp [errorTerm]
    positivity
  have hRemUniform (allow : PermissionIndex R → Bool) :
      (S56Core.pairBudgetData C x M N D R hD allow).remainderSum level ≤
        8 * Kτ * logFactor * errorTerm := by
    have hceilMle : ⌈M⌉₊ ≤ ⌈2 * M⌉₊ := hceilM
    have hceilNle : ⌈N⌉₊ ≤ ⌈2 * N⌉₊ := hceilN
    have hQprimeLocal : ∀ p ∈ S56Core.pairBudgetPrimes C x D, p.Prime := by
      intro p hp
      exact (mem_primesUpTo_iff z hz0 p).1
        (Finset.mem_filter.mp hp).1 |>.1
    have hQlargeLocal : ∀ p ∈ S56Core.pairBudgetPrimes C x D, 3 ≤ p := by
      intro p hp
      exact (Finset.mem_filter.mp hp).2.1
    have hQnotDLocal : ∀ p ∈ S56Core.pairBudgetPrimes C x D, ¬ p ∣ D := by
      intro p hp
      exact (Finset.mem_filter.mp hp).2.2
    have hrem' := hRemainder (⌈M⌉₊) (⌈2 * M⌉₊) (⌈N⌉₊) (⌈2 * N⌉₊)
      D level (W x) (groupPrimeSet (C.bands.groups x))
      (S56Core.permissionAllowed R allow) (S56Core.pairBudgetPrimes C x D)
      hceilMle hceilNle hD hlevel hQprimeLocal hQlargeLocal hQnotDLocal
    have hremCast :
      (S56Core.pairBudgetData C x M N D R hD allow).remainderSum level ≤
        (4 * (D : ℝ) * (nlevel : ℝ) ^ 2 +
          2 * (wm + wn) * (nlevel : ℝ)) * Kτ *
            (Real.log (2 * (nlevel : ℝ))) ^ Cτ := by
      simpa [level, nlevel, wm, wn, S56Core.pairBudgetData,
        S56Core.pairBudgetPrimes] using hrem'
    calc
      _ ≤ (4 * (D : ℝ) * (nlevel : ℝ) ^ 2 +
          2 * (wm + wn) * (nlevel : ℝ)) * Kτ *
            (Real.log (2 * (nlevel : ℝ))) ^ Cτ := hremCast
      _ ≤ 8 * Kτ * logFactor * errorTerm := by
        simpa [errorTerm] using herrorBound
  let P : Finset ℕ := groupPrimeSet (C.bands.groups x)
  let Q : Finset ℕ := S56Core.pairBudgetPrimes C x D
  have hPsubset : P ⊆ primesUpTo (W x) := by
    exact groupPrimeSet_subset_primeUpTo_W C x hGeomB hGeomD hAd hLone
  have hRsubset : R ⊆ P := by simpa [P] using hR
  have hQsubset : Q ⊆ primesUpTo z := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hQprime : ∀ p ∈ Q, p.Prime := by
    intro p hp
    exact (mem_primesUpTo_iff z hz0 p).1
      (Finset.mem_filter.mp hp).1 |>.1
  have hQlarge : ∀ p ∈ Q, 3 ≤ p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hQnotD : ∀ p ∈ Q, ¬ p ∣ D := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  have hQcomplete : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z → ¬ p ∣ D → p ∈ Q := by
    intro p hp hp3 hpz hpD
    have hmem : p ∈ S56Core.pairBudgetPrimes C x D := by
      unfold S56Core.pairBudgetPrimes
      exact Finset.mem_filter.mpr
        ⟨(mem_primesUpTo_iff z hz0 p).2 ⟨hp, hpz⟩, hp3, hpD⟩
    simpa [Q] using hmem
  let F : ℝ := 8 * Real.exp 2 * sieveProduct (W x) ^ 2 * sieveProduct z
  let B : ℝ := F * Kdiv
  have hSievePosW : 0 < sieveProduct (W x) := sieveProduct_pos _
  have hSievePosZ : 0 < sieveProduct z := sieveProduct_pos _
  have hXlo0 : 0 ≤ Xlo := by
    dsimp [Xlo]
    exact div_nonneg harea0 (by positivity)
  have hFpos : 0 < F := by
    dsimp [F]
    positivity
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hTotientBound :
      ((Nat.totient D : ℝ) * wm * wn) / (D : ℝ) ^ 2 ≤ Xlo := by
    simpa [Xlo, area] using totient_box_density_bound D wm wn hD hwm0 hwn0
  have hDivComp :
      (∏ p ∈ primesUpTo z, pairDComp p D) ≤ Kdiv :=
    hDivX D z hD hDsize hDprime
  have hprobNonneg : ∀ allow : PermissionIndex R → Bool,
      0 ≤ permissionMaskProbability R C.bands.geometry.q allow := by
    intro allow
    rw [hQeq]
    exact permissionMaskProbability_nonneg R allow
  have hprobSum :
      (∑ allow : PermissionIndex R → Bool,
        permissionMaskProbability R C.bands.geometry.q allow) = 1 :=
    permissionMaskProbability_sum_eq_one R C.bands.geometry.q
  let prob := fun allow : PermissionIndex R → Bool =>
    permissionMaskProbability R C.bands.geometry.q allow
  let comp := fun allow : PermissionIndex R → Bool =>
    ∏ p ∈ primesUpTo z,
      pairAComp p D (S56Core.permissionAllowed R allow)
  have hcompNonneg : ∀ allow : PermissionIndex R → Bool, 0 ≤ comp allow := by
    intro allow
    dsimp [comp]
    apply Finset.prod_nonneg
    intro p hp
    exact pairAComp_nonneg_of_prime p D (S56Core.permissionAllowed R allow)
      ((mem_primesUpTo_iff z hz0 p).1 hp |>.1)
  have hcompAverageNonneg :
      0 ≤ ∑ allow : PermissionIndex R → Bool, prob allow * comp allow := by
    apply Finset.sum_nonneg
    intro allow ha
    exact mul_nonneg (hprobNonneg allow) (hcompNonneg allow)
  have hcompBound :
      (∑ allow : PermissionIndex R → Bool, prob allow * comp allow) ≤
        C.bands.harmonicP x := by
    simpa [prob, comp] using hMaskX R D z hRsubset
  have hHPnonneg : 0 ≤ C.bands.harmonicP x :=
    hcompAverageNonneg.trans hcompBound
  have hBnonneg : 0 ≤ B := le_of_lt hBpos
  let err : ℝ := 8 * Kτ * logFactor * errorTerm
  have herr0 : 0 ≤ err := by
    dsimp [err]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKτ.le)
      hlogFactorPos.le) herrorTerm0
  have hcount : ∀ allow : PermissionIndex R → Bool,
      (S56Core.pairBudgetData C x M N D R hD allow).sifted ≤
        Kblock * Xlo * B * comp allow + Kblock * err := by
    intro allow
    let Aset := S56Core.permissionAllowed R allow
    let S := S56Core.pairBudgetData C x M N D R hD allow
    have hAset : Aset ⊆ P := by
      change S56Core.permissionAllowed R allow ⊆ P
      exact (permissionAllowed_subset R allow).trans hR
    have hdensity := pairSieveData_densityBounds_explicit
      ⌈M⌉₊ ⌈2 * M⌉₊ ⌈N⌉₊ ⌈2 * N⌉₊ D (W x) z P Aset Q
      hD hW2 hWz hz hQsubset hQprime hQlarge hQnotD hPsubset hAset
      Kₘ hMertens
    have hdensityS : S.densityBounds z (2 / 9) C₀ := by
      simpa [S, Aset, P, Q, S56Core.pairBudgetData,
        S56Core.pairBudgetPrimes] using hdensity
    have hblockS := (hblock (ℕ × ℕ) S z hdensityS).1
    have hproductEq := pairSieveData_product_eq_pairFiniteProduct
      ⌈M⌉₊ ⌈2 * M⌉₊ ⌈N⌉₊ ⌈2 * N⌉₊ D (W x) z P Aset Q
      hD hz0 hQsubset hQcomplete hQprime hQlarge hQnotD
    have hproductBound := pair_sieve_product_bound (W x) z D P Aset
      hW2 hWz hPsubset hAset
    have hprodS : S.product ≤ B * comp allow := by
      have hDcomp := hDivComp
      have hAcomp0 : 0 ≤ comp allow := hcompNonneg allow
      calc
        S.product = pairFiniteProduct (primesUpTo z) (W x) D P Aset := by
          simpa [S, Aset, P, Q, S56Core.pairBudgetData,
            S56Core.pairBudgetPrimes] using hproductEq
        _ ≤ F * (∏ p ∈ primesUpTo z, pairDComp p D) * comp allow := by
          simpa [F, comp, Aset, S56Core.permissionAllowed] using hproductBound
        _ ≤ F * Kdiv * comp allow :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hDcomp (le_of_lt hFpos)) hAcomp0
        _ = B * comp allow := by simp [B]
    have hprodNonneg : 0 ≤ S.product := by
      unfold Erdos821.Blueprint.SieveData.product
      apply Finset.prod_nonneg
      intro p hp
      have hlocal := hdensityS.2.2.1 p hp
      linarith
    have hSX : S.X = ((Nat.totient D : ℝ) * wm * wn) / (D : ℝ) ^ 2 := by
      simp [S, Aset, P, Q, wm, wn, S56Core.pairBudgetData,
        S56Core.pairBudgetPrimes, Erdos821.P9Core.pairSieveData]
    have hremS : S.remainderSum level ≤ err := by
      simpa [S, Aset, P, Q, err, errorTerm, wm, wn,
        S56Core.pairBudgetData, S56Core.pairBudgetPrimes] using hRemUniform allow
    calc
      _ ≤ Kblock * S.X * S.product + Kblock * S.remainderSum level := hblockS
      _ = Kblock * (((Nat.totient D : ℝ) * wm * wn) / (D : ℝ) ^ 2) *
            S.product + Kblock * S.remainderSum level := by rw [hSX]
      _ ≤ Kblock * Xlo * S.product + Kblock * err := by
        apply add_le_add
        · have hXle := hTotientBound
          calc
            Kblock * (((Nat.totient D : ℝ) * wm * wn) / (D : ℝ) ^ 2) * S.product =
                (Kblock * (((Nat.totient D : ℝ) * wm * wn) / (D : ℝ) ^ 2)) * S.product := by ring
            _ ≤ (Kblock * Xlo) * S.product :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hXle (le_of_lt hKblock)) hprodNonneg
            _ = Kblock * Xlo * S.product := by ring
        · exact mul_le_mul_of_nonneg_left hremS (le_of_lt hKblock)
      _ ≤ Kblock * Xlo * (B * comp allow) + Kblock * err := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hprodS
            (mul_nonneg (le_of_lt hKblock) hXlo0)
        · exact le_rfl
      _ = Kblock * Xlo * B * comp allow + Kblock * err := by ring
  have havg := S56Core.mask_sieve_average_bound
    prob (fun allow : PermissionIndex R → Bool =>
      (S56Core.pairBudgetData C x M N D R hD allow).sifted)
    comp Kblock Xlo B err (C.bands.harmonicP x)
    hprobNonneg hprobSum (le_of_lt hKblock) hXlo0 hBnonneg hcompBound hcount
  let mainTerm : ℝ := Xlo * sieveProduct (W x) ^ 2 * sieveProduct z *
    C.bands.harmonicP x
  have hmainTerm0 : 0 ≤ mainTerm := by
    dsimp [mainTerm, Xlo]
    positivity
  have herrTerm0 : 0 ≤ errorTerm := herrorTerm0
  have hMainIdentity : Kblock * Xlo * B * C.bands.harmonicP x = Kmain * mainTerm := by
    simp [Kmain, mainTerm, B, F]
    ring
  have hErrIdentity : Kblock * err = Kerror * errorTerm := by
    simp [Kerror, err, logFactor]
    ring
  calc
    (∑ allow : PermissionIndex R → Bool,
      permissionMaskProbability R C.bands.geometry.q allow *
        (S56Core.pairBudgetData C x M N D R hD allow).sifted) ≤
      Kblock * Xlo * B * C.bands.harmonicP x + Kblock * err := by
        simpa [prob] using havg
    _ = Kmain * mainTerm + Kerror * errorTerm := by rw [hMainIdentity, hErrIdentity]
    _ ≤ Ktotal * (mainTerm + errorTerm) := by
      have hcross : 0 ≤ Kmain * errorTerm + Kerror * mainTerm :=
        add_nonneg (mul_nonneg (le_of_lt hKmain) herrTerm0)
          (mul_nonneg (le_of_lt hKerror) hmainTerm0)
      dsimp [Ktotal]
      nlinarith

example : S56Core.PairSieveBudgetTask :=
  @Erdos821.S9Budget.pairSieveBudgetTask_proof


end Erdos821.S9Budget

end
end

-- Source module Erdos821.P9.GlobalAssignmentMajorant
section
open scoped BigOperators

namespace Erdos821.P9Core

noncomputable section
attribute [local instance] Classical.propDecidable

open Erdos821.Blueprint
open Erdos821.Blueprint.Analytic

/-- The existing pointwise assignment majorant with group marks indexed
independently of the target integer. -/
theorem bandWeight_le_global_assignment_mask
    (C : CandidateData) (δ x : ℝ) (jstar u : ℕ)
    (hC : C.Geometry δ) (hx : 1 < x)
    (hbound : C.micro ≤ C.bands.last x + 1) (hj : C.micro ≤ jstar)
    (hu : u ≠ 0) (hell : C.bands.geometry.ell = 1)
    (hq : 0 < C.bands.geometry.q)
    (hmass : ∀ g, 0 < mass (C.bands.groups x) g) :
    C.bands.weight x jstar u ≤
      ∑ m ∈ (Finset.univ.filter fun m : MicroAssignments C x jstar =>
          microAssignmentProduct C x jstar m ∣
            groupFreePart (C.bands.groups x) u ∧
          microCapturesSmallFreePrimes C x jstar u m),
        ∑ marks ∈ globalMarkDivisors (C.bands.groups x) u,
          (listNormalizer C.bands x *
            (Fintype.card (MacroSlotIndex C)).factorial) *
            markBaseCoefficient (C.bands.groups x) u *
            permissionEventSum
              (groupPrimeSet (C.bands.groups x) \ globalMarkImage (C.bands.groups x) marks)
              C.bands.geometry.q u := by
  classical
  let G := C.bands.groups x
  let K := listNormalizer C.bands x * (Fintype.card (MacroSlotIndex C)).factorial
  let goodAssignments := Finset.univ.filter fun m : MicroAssignments C x jstar =>
    microAssignmentProduct C x jstar m ∣ groupFreePart G u ∧
      microCapturesSmallFreePrimes C x jstar u m
  let f : MarkChoices G u → ℝ := fun marks =>
    K * markBaseCoefficient G u *
      permissionEventSum (groupPrimeSet G \ markImage G u marks)
        C.bands.geometry.q u
  let fGlobal : GlobalMarkChoices G → ℝ := fun marks =>
    K * markBaseCoefficient G u *
      permissionEventSum (groupPrimeSet G \ globalMarkImage G marks)
        C.bands.geometry.q u
  have hinner :
      (∑ marks : MarkChoices G u, f marks) =
        ∑ marks ∈ globalMarkDivisors G u, fGlobal marks := by
    calc
      (∑ marks : MarkChoices G u, f marks) =
          ∑ marks : {m : GlobalMarkChoices G // globalMarksDivide G m u},
            f ((markChoicesEquivGlobal G u).invFun marks) :=
        sum_markChoices_eq_sum_globalMarkDivisors G u f
      _ = ∑ marks : {m : GlobalMarkChoices G // globalMarksDivide G m u},
            fGlobal marks.val := by
        apply Finset.sum_congr rfl
        intro marks hm
        simp only [f, fGlobal]
        rw [markImage_eq_globalMarkImage]
      _ = ∑ marks ∈ globalMarkDivisors G u, fGlobal marks :=
        sum_globalMarkDivisors_eq_filter G u fGlobal
  have hbase := bandWeight_le_captured_assignment_mask C δ x jstar u
    hC hx hbound hj hu hell hq hmass
  calc
    C.bands.weight x jstar u ≤
        ∑ m ∈ goodAssignments, ∑ marks : MarkChoices G u, f marks := by
      simpa [G, K, goodAssignments, f] using hbase
    _ = ∑ m ∈ goodAssignments,
          ∑ marks ∈ globalMarkDivisors G u, fGlobal marks := by
      apply Finset.sum_congr rfl
      intro m hm
      exact hinner
    _ = _ := by
      simpa [G, K, goodAssignments, fGlobal]


end

end Erdos821.P9Core

end

-- Source module Erdos821.P9.AssignmentMask
section
open scoped BigOperators

namespace Erdos821.P9Core

noncomputable section
attribute [local instance] Classical.propDecidable

open Erdos821.Blueprint
open Erdos821.Blueprint.Analytic

abbrev GlobalMarkMasks (G : PrimeGroups) :=
  Σ marks : GlobalMarkChoices G,
    PermissionIndex (groupPrimeSet G \ globalMarkImage G marks) → Bool

abbrev GlobalAssignmentMasks (C : CandidateData) (x : ℝ) (jstar : ℕ) :=
  MicroAssignments C x jstar × GlobalMarkMasks (C.bands.groups x)

def globalAssignmentMaskGood
    (C : CandidateData) (x : ℝ) (jstar u : ℕ)
    (a : GlobalAssignmentMasks C x jstar) : Prop :=
  (microAssignmentProduct C x jstar a.1 ∣
      groupFreePart (C.bands.groups x) u ∧
    microCapturesSmallFreePrimes C x jstar u a.1) ∧
  globalMarksDivide (C.bands.groups x) a.2.1 u

def globalAssignmentMaskTerm
    (C : CandidateData) (x : ℝ) (jstar u : ℕ)
    (a : GlobalAssignmentMasks C x jstar) : ℝ :=
  if globalAssignmentMaskGood C x jstar u a then
    (listNormalizer C.bands x *
      (Fintype.card (MacroSlotIndex C)).factorial) *
      markBaseCoefficient (C.bands.groups x) u *
      permissionEventTerm
        (groupPrimeSet (C.bands.groups x) \
          globalMarkImage (C.bands.groups x) a.2.1)
        C.bands.geometry.q u a.2.2
  else 0

theorem globalAssignmentMaskTerm_eq_probability_indicator
    (C : CandidateData) (x : ℝ) (jstar u : ℕ)
    (a : GlobalAssignmentMasks C x jstar) :
    globalAssignmentMaskTerm C x jstar u a =
      if globalAssignmentMaskGood C x jstar u a ∧
          permissionMaskGood
            (groupPrimeSet (C.bands.groups x) \
              globalMarkImage (C.bands.groups x) a.2.1)
            u a.2.2 then
        (listNormalizer C.bands x *
          (Fintype.card (MacroSlotIndex C)).factorial) *
          markBaseCoefficient (C.bands.groups x) u *
          permissionMaskProbability
            (groupPrimeSet (C.bands.groups x) \
              globalMarkImage (C.bands.groups x) a.2.1)
            C.bands.geometry.q a.2.2
      else 0 := by
  unfold globalAssignmentMaskTerm
  by_cases hgood : globalAssignmentMaskGood C x jstar u a
  · simp [hgood, permissionEventTerm_eq_probability_indicator]
  · simp [hgood]

theorem bandWeight_le_global_assignment_mask_sum
    (C : CandidateData) (δ x : ℝ) (jstar u : ℕ)
    (hC : C.Geometry δ) (hx : 1 < x)
    (hbound : C.micro ≤ C.bands.last x + 1) (hj : C.micro ≤ jstar)
    (hu : u ≠ 0) (hell : C.bands.geometry.ell = 1)
    (hq : 0 < C.bands.geometry.q)
    (hmass : ∀ g, 0 < mass (C.bands.groups x) g) :
    C.bands.weight x jstar u ≤
      ∑ a : GlobalAssignmentMasks C x jstar,
        globalAssignmentMaskTerm C x jstar u a := by
  classical
  let G := C.bands.groups x
  let K := listNormalizer C.bands x * (Fintype.card (MacroSlotIndex C)).factorial
  let microGood := fun m : MicroAssignments C x jstar =>
    microAssignmentProduct C x jstar m ∣ groupFreePart G u ∧
      microCapturesSmallFreePrimes C x jstar u m
  let fGlobal := fun (m : MicroAssignments C x jstar)
      (marks : GlobalMarkChoices G)
      (allow : PermissionIndex (groupPrimeSet G \ globalMarkImage G marks) → Bool) =>
    K * markBaseCoefficient G u *
      permissionEventTerm (groupPrimeSet G \ globalMarkImage G marks)
        C.bands.geometry.q u allow
  let goodMicro := Finset.univ.filter microGood
  have hbase := bandWeight_le_global_assignment_mask C δ x jstar u
    hC hx hbound hj hu hell hq hmass
  have hmarkConvert (m : MicroAssignments C x jstar) :
      (∑ marks ∈ globalMarkDivisors G u,
        K * markBaseCoefficient G u *
          permissionEventSum (groupPrimeSet G \ globalMarkImage G marks)
            C.bands.geometry.q u) =
      ∑ z : GlobalMarkMasks G,
        if globalMarksDivide G z.1 u then fGlobal m z.1 z.2 else 0 := by
    calc
      _ = ∑ marks : GlobalMarkChoices G,
            if globalMarksDivide G marks u then
              ∑ allow : PermissionIndex (groupPrimeSet G \ globalMarkImage G marks) → Bool,
                K * markBaseCoefficient G u *
                  permissionEventTerm (groupPrimeSet G \ globalMarkImage G marks)
                    C.bands.geometry.q u allow
            else 0 := by
        simp [globalMarkDivisors, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro marks hm
        by_cases hdiv : globalMarksDivide G marks u
        · simp only [hdiv, ↓reduceIte, permissionEventSum]
          rw [Finset.mul_sum]
        · simp [hdiv]
      _ = ∑ z : GlobalMarkMasks G,
            if globalMarksDivide G z.1 u then fGlobal m z.1 z.2 else 0 := by
        calc
          _ = ∑ marks : GlobalMarkChoices G,
                ∑ allow : PermissionIndex (groupPrimeSet G \ globalMarkImage G marks) → Bool,
                  if globalMarksDivide G marks u then
                    fGlobal m marks allow else 0 := by
            apply Finset.sum_congr rfl
            intro marks hm
            by_cases hdiv : globalMarksDivide G marks u
            · simp only [hdiv, ↓reduceIte]
              change
                (∑ allow : PermissionIndex (groupPrimeSet G \ globalMarkImage G marks) → Bool,
                  K * markBaseCoefficient G u *
                    permissionEventTerm (groupPrimeSet G \ globalMarkImage G marks)
                      C.bands.geometry.q u allow) =
                ∑ allow : PermissionIndex (groupPrimeSet G \ globalMarkImage G marks) → Bool,
                  K * markBaseCoefficient G u *
                    permissionEventTerm (groupPrimeSet G \ globalMarkImage G marks)
                      C.bands.geometry.q u allow
              rfl
            · simp [hdiv]
          _ = _ := by rw [Fintype.sum_sigma]
  have hconvert :
      (∑ m ∈ goodMicro,
        ∑ marks ∈ globalMarkDivisors G u,
          K * markBaseCoefficient G u *
            permissionEventSum (groupPrimeSet G \ globalMarkImage G marks)
              C.bands.geometry.q u) =
      ∑ m : MicroAssignments C x jstar,
        ∑ z : GlobalMarkMasks G,
          if microGood m ∧ globalMarksDivide G z.1 u then
            fGlobal m z.1 z.2 else 0 := by
    calc
      _ = ∑ m ∈ goodMicro,
            ∑ z : GlobalMarkMasks G,
              if globalMarksDivide G z.1 u then fGlobal m z.1 z.2 else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        exact hmarkConvert m
      _ = ∑ m : MicroAssignments C x jstar,
            if microGood m then
              ∑ z : GlobalMarkMasks G,
                if globalMarksDivide G z.1 u then fGlobal m z.1 z.2 else 0
            else 0 := by
        simp [goodMicro, Finset.sum_filter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m hm
        by_cases hmg : microGood m
        · simp [hmg]
        · simp [hmg]
  calc
    C.bands.weight x jstar u ≤
        ∑ m ∈ goodMicro,
          ∑ marks ∈ globalMarkDivisors G u,
            K * markBaseCoefficient G u *
              permissionEventSum (groupPrimeSet G \ globalMarkImage G marks)
                C.bands.geometry.q u := by
      simpa [G, K, goodMicro, microGood] using hbase
    _ = ∑ m : MicroAssignments C x jstar,
          ∑ z : GlobalMarkMasks G,
            if microGood m ∧ globalMarksDivide G z.1 u then
              fGlobal m z.1 z.2 else 0 := hconvert
    _ = ∑ a : GlobalAssignmentMasks C x jstar,
          globalAssignmentMaskTerm C x jstar u a := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro z hz
      simp [globalAssignmentMaskTerm, globalAssignmentMaskGood,
        microGood, fGlobal, G, K, and_assoc]


end

end Erdos821.P9Core

end
