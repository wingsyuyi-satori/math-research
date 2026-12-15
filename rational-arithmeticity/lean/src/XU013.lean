module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import XU001
public import XU010
public import XU011
public import XU012
public import XUCommon
public import XUPNT

@[expose] public section

-- Source module Erdos821.P1.PrimeProgressions
section
open scoped BigOperators
open Filter MeasureTheory

namespace Erdos821.P1

private lemma continuousOn_invLogDerivative :
    ContinuousOn (fun x : ℝ => -1 / (x * Real.log x ^ 2)) {0, 1, -1}ᶜ := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := simp_all)

private theorem integral_log_inv_local (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (Real.log t)⁻¹ =
      ((Real.log b)⁻¹ * b) - ((Real.log a)⁻¹ * a) +
        ∫ t in a..b, ((Real.log t) ^ 2)⁻¹ := by
  rcases le_iff_lt_or_eq.mp hab with hlt | rfl
  · have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x : ℝ => (Real.log x)⁻¹)
      (u' := fun x : ℝ => -1 / (x * (Real.log x) ^ 2))
      (v := fun x : ℝ => x) (v' := fun _ => (1 : ℝ)) (a := a) (b := b)
      (fun x hx => by
        rw [Set.uIcc_eq_union, Set.Icc_eq_empty (not_le_of_gt hlt), Set.union_empty] at hx
        obtain ⟨hx1, _⟩ := hx
        rw [show (-1 / (x * Real.log x ^ 2)) = (-1 / Real.log x ^ 2) * x⁻¹ by
          rw [mul_comm x]
          field_simp]
        apply HasDerivAt.comp
          (h := fun z : ℝ => Real.log z) (h₂ := fun z : ℝ => z⁻¹) (x := x)
        · simpa using! HasDerivAt.inv (c := fun z : ℝ => z) (c' := (1 : ℝ))
            (x := Real.log x) (hasDerivAt_id' (Real.log x))
            (by
              simp only [ne_eq, Real.log_eq_zero, not_or]
              refine ⟨?_, ?_, ?_⟩ <;> linarith)
        · apply Real.hasDerivAt_log
          linarith)
      (fun x _ => hasDerivAt_id' x)
      (by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
        apply ContinuousOn.integrableOn_Icc
        refine continuousOn_invLogDerivative.mono fun x hx => ?_
        simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hx ⊢
        refine ⟨?_, ?_, ?_⟩ <;> linarith)
      (by
        constructor <;> apply MeasureTheory.integrable_const)
    simp only [mul_one] at hparts
    rw [hparts]
    simp_rw [neg_div, neg_mul]
    rw [sub_eq_add_neg]
    congr 1
    rw [intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_of_le hlt.le,
      ← MeasureTheory.integral_neg]
    simp_rw [neg_neg]
    refine integral_congr_ae ?_
    rw [ae_restrict_eq, eventuallyEq_inf_principal_iff]
    · refine .of_forall fun x hx => ?_
      simp only [Set.mem_Ioc, one_div, mul_inv_rev, mul_assoc] at hx ⊢
      rw [inv_mul_cancel₀, mul_one]
      linarith
    · exact measurableSet_Ioc
  · simp only [intervalIntegral.integral_same, sub_self, add_zero]

noncomputable def primeCountAP (r a : ℕ) (x : ℝ) : ℝ :=
  ((Erdos821.Blueprint.primesUpTo x).filter (fun p => p % r = a % r)).card

noncomputable def primeThetaAP (r a : ℕ) (x : ℝ) : ℝ :=
  OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.theta ⌊x⌋₊ r (a % r)

private noncomputable def primeThetaCoefficient (r a n : ℕ) : ℝ :=
  if n.Prime ∧ n % r = a % r then Real.log n else 0

private theorem primeThetaAP_cumulative (r a : ℕ) (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primeThetaCoefficient r a n) = primeThetaAP r a x := by
  classical
  have hzero : primeThetaCoefficient r a 0 = 0 := by
    simp [primeThetaCoefficient, Nat.not_prime_zero]
  unfold primeThetaAP OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  rw [show Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega]
  rw [Finset.sum_insert (by simp)]
  rw [hzero, zero_add, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · by_cases hres : n % r = a % r <;>
      simp [primeThetaCoefficient, hp, hres, OAI.LargePrimeGaps.theta]
  · simp [primeThetaCoefficient, hp, OAI.LargePrimeGaps.theta]

private theorem primeCountAP_eq_theta_formula (r a : ℕ) (hr : 1 ≤ r)
    {x : ℝ} (hx : 2 ≤ x) :
    primeCountAP r a x = primeThetaAP r a x / Real.log x +
      ∫ t in 2..x, primeThetaAP r a t / (t * Real.log t ^ 2) := by
  classical
  let c : ℕ → ℝ := primeThetaCoefficient r a
  have hc0 : c 0 = 0 := by simp [c, primeThetaCoefficient, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, primeThetaCoefficient, Nat.not_prime_one]
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x,
      DifferentiableAt ℝ (fun u : ℝ => (Real.log u)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [ht.1]
    fun_prop (disch := simp [ht0, hlog])
  have hint : IntegrableOn
      (deriv (fun u : ℝ => (Real.log u)⁻¹)) (Set.Icc (2 : ℝ) x) := by
    refine ContinuousOn.integrableOn_Icc fun t ht => ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [ht.1]
    have hderiv : (fun u : ℝ => deriv (fun v : ℝ => (Real.log v)⁻¹) u) =
        (fun u => -(u * Real.log u ^ 2)⁻¹) := by
      funext u
      rw [Real.deriv_inv_log_apply]
      field_simp
    change ContinuousWithinAt (fun u : ℝ => deriv (fun v : ℝ => (Real.log v)⁻¹) u)
      (Set.Icc (2 : ℝ) x) t
    rw [hderiv]
    fun_prop (disch := simp [ht0, hlog])
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hdiff hint
  have htheta (t : ℝ) :
      (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) = primeThetaAP r a t := by
    simpa only [c] using primeThetaAP_cumulative r a t
  have hcount :
      (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log n)⁻¹ * c n) = primeCountAP r a x := by
    have hset :
        (Finset.Icc 0 ⌊x⌋₊).filter (fun n => n.Prime ∧ n % r = a % r) =
          (Erdos821.Blueprint.primesUpTo x).filter (fun n => n % r = a % r) := by
      ext n
      simp only [Finset.mem_filter, Erdos821.Blueprint.primesUpTo,
        Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn0, hnx⟩, ⟨hnprime, hres⟩⟩
        exact ⟨⟨⟨(Nat.Prime.one_lt hnprime).le, hnx⟩, hnprime⟩, hres⟩
      · rintro ⟨⟨⟨hn1, hnx⟩, hnprime⟩, hres⟩
        exact ⟨⟨Nat.zero_le _, hnx⟩, ⟨hnprime, hres⟩⟩
    calc
      _ = ∑ n ∈ (Finset.Icc 0 ⌊x⌋₊).filter
          (fun n => n.Prime ∧ n % r = a % r), (1 : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hcond : n.Prime ∧ n % r = a % r
        · have hn0 : n ≠ 0 := by
            intro he
            subst n
            exact hcond.1.ne_zero rfl
          have hlog : Real.log n ≠ 0 := by
            apply Real.log_ne_zero_of_pos_of_ne_one
            · exact_mod_cast hcond.1.pos
            · exact_mod_cast hcond.1.ne_one
          simp [c, primeThetaCoefficient, hcond, hlog]
        · simp [c, primeThetaCoefficient, hcond]
      _ = ((Finset.Icc 0 ⌊x⌋₊).filter
          (fun n => n.Prime ∧ n % r = a % r)).card := by simp
      _ = primeCountAP r a x := by rw [hset, primeCountAP]
  have hinterm (t : ℝ) (ht : t ∈ Set.uIcc (2 : ℝ) x) :
      deriv (fun u : ℝ => (Real.log u)⁻¹) t *
          (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) =
        -(primeThetaAP r a t / (t * Real.log t ^ 2)) := by
    have ht' : t ∈ Set.Icc (2 : ℝ) x := by simpa [Set.uIcc_of_le hx] using ht
    have ht1 : 1 < t := by linarith [ht'.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    rw [htheta, Real.deriv_inv_log_apply]
    field_simp
  have hint_eq :
      (∫ t in 2..x, deriv (fun u : ℝ => (Real.log u)⁻¹) t *
        (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n)) =
      -∫ t in 2..x, primeThetaAP r a t / (t * Real.log t ^ 2) := by
    rw [intervalIntegral.integral_congr (fun t ht => hinterm t ht)]
    rw [intervalIntegral.integral_neg]
  rw [← intervalIntegral.integral_of_le hx] at habel
  rw [hcount, htheta] at habel
  rw [hint_eq] at habel
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using habel

private theorem primeThetaAP_le (r a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    primeThetaAP r a x ≤ x * Real.log x := by
  have hfloorReal : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfloorPosNat : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ x)
  have hfloorPos : 0 < (⌊x⌋₊ : ℝ) := by
    exact_mod_cast hfloorPosNat
  have hfloorOne : 1 ≤ ⌊x⌋₊ := by omega
  have hlogFloor : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hfloorOne)
  have hlogMono : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hfloorPos hfloorReal
  have hres : primeThetaAP r a x ≤ (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by
    change OAI.LargePrimeGaps.residueSlice OAI.LargePrimeGaps.theta 0 ⌊x⌋₊ r (a % r) ≤ _
    simpa only [Nat.cast_zero, Nat.sub_zero] using
      OAI.LargePrimeGaps.residueSlice_theta_le
        (L := 0) (U := ⌊x⌋₊) (bound := ⌊x⌋₊) le_rfl hfloorOne r (a % r)
  calc
    _ ≤ (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) := hres
    _ ≤ x * Real.log x := mul_le_mul hfloorReal hlogMono hlogFloor (by positivity)

private theorem primeThetaAP_nonneg (r a : ℕ) (x : ℝ) :
    0 ≤ primeThetaAP r a x := by
  unfold primeThetaAP OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  exact Finset.sum_nonneg fun n hn => OAI.LargePrimeGaps.theta_nonneg n

private theorem primeThetaAP_integrableOn (r a : ℕ) {u v : ℝ}
    (hu : 2 ≤ u) (huv : u ≤ v) :
    IntegrableOn (fun t : ℝ => primeThetaAP r a t / (t * Real.log t ^ 2))
      (Set.Icc u v) := by
  let c : ℕ → ℝ := primeThetaCoefficient r a
  let g : ℝ → ℝ := fun t => (t * Real.log t ^ 2)⁻¹
  have hgcont : ContinuousOn g (Set.Icc u v) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [hu.trans ht.1]
    have ht1 : 1 < t := by linarith [hu.trans ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero _ hlog)
    apply ContinuousAt.continuousWithinAt
    dsimp [g]
    fun_prop (disch := simp [hden])
  have hgint : IntegrableOn g (Set.Icc u v) := hgcont.integrableOn_Icc
  have hsumInt := integrableOn_mul_sum_Icc (m := 0) (c := c)
    (by linarith : 0 ≤ u) hgint
  apply IntegrableOn.congr_fun hsumInt
  · intro t ht
    change g t * (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, primeThetaCoefficient r a n) = _
    rw [primeThetaAP_cumulative]
    dsimp [g]
    ring
  · exact measurableSet_Icc

private theorem primeThetaAP_errorKernel_integrable (r a : ℕ) {u v : ℝ}
    (hu : 2 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable
      (fun t : ℝ => (primeThetaAP r a t - t / (r.totient : ℝ)) /
        (t * Real.log t ^ 2)) volume u v := by
  have hTheta : IntervalIntegrable
      (fun t : ℝ => primeThetaAP r a t / (t * Real.log t ^ 2)) volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
      (primeThetaAP_integrableOn r a hu huv)
  have hmainCont : ContinuousOn
      (fun t : ℝ => (t / (r.totient : ℝ)) / (t * Real.log t ^ 2)) (Set.Icc u v) := by
    intro t ht
    have ht1 : 1 < t := by linarith [hu.trans ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := simp [ht0, hlog])
  have hmain : IntervalIntegrable
      (fun t : ℝ => (t / (r.totient : ℝ)) / (t * Real.log t ^ 2)) volume u v :=
    hmainCont.intervalIntegrable_of_Icc huv
  convert hTheta.sub hmain using 1
  ext t
  ring

private theorem endpointError_le_sum (t : ℝ) (r Q : ℕ)
    (hr : 1 ≤ r) (hQ : r ≤ Q) :
    (OAI.LargePrimeGaps.endpointError t r : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 Q, (OAI.LargePrimeGaps.endpointError t q : ℝ) := by
  exact Finset.single_le_sum (f := fun q =>
    (OAI.LargePrimeGaps.endpointError t q : ℝ))
    (fun q hq => NNReal.coe_nonneg _) (Finset.mem_Icc.mpr ⟨hr, hQ⟩)

private theorem primeThetaAP_error_of_endpoint (D M : ℝ) {t : ℝ}
    (ht : 2 ≤ t) (r a : ℕ) (hr : 1 ≤ r) (ha : Nat.Coprime a r)
    (hEP : (OAI.LargePrimeGaps.endpointError t r : ℝ) ≤
      M * t * (Real.log t) ^ (-D)) :
    |primeThetaAP r a t - t / (r.totient : ℝ)| ≤
      M * t * (Real.log t) ^ (-D) + 1 + 2 * Real.sqrt t * Real.log t := by
  have hq : 0 < r := by omega
  let c := a % r
  have hc : c < r := Nat.mod_lt _ hq
  have hcop : Nat.Coprime c r := by
    change Nat.gcd (a % r) r = 1
    rw [← Nat.gcd_rec r a, Nat.gcd_comm]
    exact ha
  have hclass :
      |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r c -
        t / (r.totient : ℝ)| ≤ (OAI.LargePrimeGaps.endpointError t r : ℝ) := by
    have hsup := Finset.le_sup (f := fun d => if Nat.Coprime d r then
        NNReal.mk (|OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r d -
          t / (r.totient : ℝ)|) (abs_nonneg _) else 0)
      (Finset.mem_range.mpr hc)
    have hcast := NNReal.coe_le_coe.mpr hsup
    simpa only [ite_eq_left hcop, NNReal.coe_mk, OAI.LargePrimeGaps.endpointError] using hcast
  have hU : 1 ≤ ⌊t⌋₊ := by
    have hpos : 0 < ⌊t⌋₊ := Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ t)
    omega
  have hremove := OAI.LargePrimeGaps.residueSlice_primepower_error hU 0 r c
  have hremove' :
      |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r c -
        primeThetaAP r a t| ≤ 2 * Real.sqrt (⌊t⌋₊ : ℝ) * Real.log (⌊t⌋₊ : ℝ) := by
    simpa [OAI.LargePrimeGaps.residuePrefix, OAI.LargePrimeGaps.residueSlice,
      primeThetaAP, c] using hremove
  have hfloorReal : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hlogFloor : 0 ≤ Real.log (⌊t⌋₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hU)
  have hlogT : 0 ≤ Real.log t := Real.log_nonneg (by linarith : (1 : ℝ) ≤ t)
  have hfloorPosNat : 0 < ⌊t⌋₊ := by omega
  have hfloorPosReal : 0 < (⌊t⌋₊ : ℝ) := by exact_mod_cast hfloorPosNat
  have hlogMono : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
    Real.log_le_log hfloorPosReal hfloorReal
  have htail : 2 * Real.sqrt (⌊t⌋₊ : ℝ) * Real.log (⌊t⌋₊ : ℝ) ≤
      2 * Real.sqrt t * Real.log t := by
    gcongr
  rw [abs_sub_comm] at hremove'
  have hremoveBound := hremove'.trans htail
  calc
    _ ≤ |primeThetaAP r a t -
          OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r c| +
        |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r c -
          t / (r.totient : ℝ)| := abs_sub_le _ _ _
    _ ≤ 2 * Real.sqrt t * Real.log t + M * t * (Real.log t) ^ (-D) := by
      exact add_le_add hremoveBound (hclass.trans hEP)
    _ ≤ M * t * (Real.log t) ^ (-D) + 1 + 2 * Real.sqrt t * Real.log t := by linarith

private theorem primePowerTail_small (D : ℝ) (hD : 0 < D) :
    ∀ᶠ t : ℝ in atTop,
      1 + 2 * Real.sqrt t * Real.log t ≤ 3 * t * (Real.log t) ^ (-D) := by
  have hlogpow := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (D + 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hlogpow, eventually_ge_atTop (Real.exp 1)] with t hlogpow ht
  have ht1 : (1 : ℝ) ≤ t := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans ht
  have hlog1 : (1 : ℝ) ≤ Real.log t := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 1) ht
  have hlogpos : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hlog1
  have hpow : (Real.log t) ^ (D + 1) ≤ Real.sqrt t := by
    simpa only [Real.sqrt_eq_rpow] using hlogpow
  have hlogD : (Real.log t) ^ D ≤ t := by
    calc
      _ ≤ (Real.log t) ^ (D + 1) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      _ ≤ Real.sqrt t := hpow
      _ ≤ t := Real.sqrt_le_self_iff.mpr (Or.inr ht1)
  have hden : 0 < (Real.log t) ^ D := Real.rpow_pos_of_pos hlogpos _
  have hone : (1 : ℝ) ≤ t / (Real.log t) ^ D :=
    (le_div_iff₀ hden).2 (by simpa using hlogD)
  have hpowmul : (Real.log t) ^ D * Real.log t = (Real.log t) ^ (D + 1) := by
    calc
      (Real.log t) ^ D * Real.log t = (Real.log t) ^ D * (Real.log t) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (Real.log t) ^ (D + 1) := by rw [← Real.rpow_add hlogpos]
  have hcross : Real.sqrt t * Real.log t * (Real.log t) ^ D ≤ t := by
    calc
      _ = Real.sqrt t * ((Real.log t) ^ D * Real.log t) := by ring
      _ = Real.sqrt t * (Real.log t) ^ (D + 1) := by rw [hpowmul]
      _ ≤ Real.sqrt t * Real.sqrt t :=
        mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
      _ = t := by simpa only [pow_two] using Real.sq_sqrt (by linarith : (0 : ℝ) ≤ t)
  have hroot : Real.sqrt t * Real.log t ≤ t / (Real.log t) ^ D := by
    apply (le_div_iff₀ hden).2
    simpa [mul_assoc] using hcross
  have hsmall : 1 + 2 * Real.sqrt t * Real.log t ≤ 3 * (t / (Real.log t) ^ D) := by
    nlinarith [hone, hroot]
  calc
    _ ≤ 3 * (t / (Real.log t) ^ D) := hsmall
    _ = 3 * t * (Real.log t) ^ (-D) := by
      rw [Real.rpow_neg hlogpos.le]
      ring

private theorem primeThetaAP_error_of_BV_bound (D b M : ℝ) {t : ℝ}
    (ht : 2 ≤ t) (r a : ℕ) (hr : 1 ≤ r) (ha : Nat.Coprime a r)
    (hcut : (r : ℝ) ≤ t ^ (1 / 2 : ℝ) * (Real.log t) ^ (-b))
    (hBV : (∑ q ∈ Finset.Icc 1
        ⌊t ^ (1 / 2 : ℝ) * (Real.log t) ^ (-b)⌋₊,
        (OAI.LargePrimeGaps.endpointError t q : ℝ)) ≤ M * t * (Real.log t) ^ (-D))
    (htail : 1 + 2 * Real.sqrt t * Real.log t ≤ 3 * t * (Real.log t) ^ (-D)) :
    |primeThetaAP r a t - t / (r.totient : ℝ)| ≤
      (M + 3) * t * (Real.log t) ^ (-D) := by
  have htpos : 0 < t := by linarith
  have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
  have hz : 0 ≤ t ^ (1 / 2 : ℝ) * (Real.log t) ^ (-b) :=
    mul_nonneg (Real.rpow_nonneg htpos.le _) (Real.rpow_nonneg hlogpos.le _)
  have hqNat : r ≤ ⌊t ^ (1 / 2 : ℝ) * (Real.log t) ^ (-b)⌋₊ := by
    apply (Nat.le_floor_iff hz).2
    exact_mod_cast hcut
  have hEP := (endpointError_le_sum t r _ hr hqNat).trans hBV
  have hraw := primeThetaAP_error_of_endpoint D M ht r a hr ha hEP
  calc
    _ ≤ M * t * (Real.log t) ^ (-D) + 1 + 2 * Real.sqrt t * Real.log t := hraw
    _ ≤ M * t * (Real.log t) ^ (-D) + 3 * t * (Real.log t) ^ (-D) := by
      nlinarith [htail]
    _ = (M + 3) * t * (Real.log t) ^ (-D) := by ring

private theorem exists_primeThetaAP_profile (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∃ b Kθ Y₀ : ℝ, 0 < b ∧ 0 < Kθ ∧ Real.exp 4 ≤ Y₀ ∧
      ∀ y : ℝ, Y₀ ≤ y → ∀ r a : ℕ, 1 ≤ r →
        (r : ℝ) ≤ (Real.log y) ^ C → Nat.Coprime a r →
          ∀ t ∈ Set.Icc (Real.sqrt y) y,
            |primeThetaAP r a t - t / (r.totient : ℝ)| ≤
              Kθ * t * (Real.log t) ^ (-(A + 4)) := by
  let D := A + 4
  have hD : 0 < D := by dsimp [D]; linarith
  obtain ⟨b, hb, M, hM, x₀, hx₀, hBV⟩ :=
    OAI.LargePrimeGaps.bombieriVinogradov D hD
  have hlogPow := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow
    (C + 1 + b) (s := (1 / 2 : ℝ)) (by norm_num)
  have hgood : ∀ᶠ t : ℝ in atTop,
      x₀ ≤ t ∧ 2 ≤ t ∧ 2 ^ C ≤ Real.log t ∧
        (Real.log t) ^ (C + 1 + b) ≤ Real.sqrt t ∧
        1 + 2 * Real.sqrt t * Real.log t ≤ 3 * t * (Real.log t) ^ (-D) := by
    filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop (2 : ℝ),
      eventually_ge_atTop (Real.exp (2 ^ C)), hlogPow, primePowerTail_small D hD]
      with t htx₀ ht2 hexp hpow htail
    have h2C : 2 ^ C ≤ Real.log t := by
      rw [← Real.log_exp (2 ^ C)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    have hpow' : (Real.log t) ^ (C + 1 + b) ≤ Real.sqrt t := by
      simpa only [Real.sqrt_eq_rpow] using hpow
    exact ⟨htx₀, ht2, h2C, hpow', htail⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp hgood
  let T₀ := max T 2
  let Y₀ := max (Real.exp 4) (T₀ ^ 2)
  have hY₀ : Real.exp 4 ≤ Y₀ := by dsimp [Y₀]; exact le_max_left _ _
  refine ⟨b, M + 3, Y₀, hb, by positivity, hY₀, ?_⟩
  intro y hy r a hr hmod ha t ht
  have hy' : max (Real.exp 4) (T₀ ^ 2) ≤ y := by simpa [Y₀] using hy
  have hT₀sq : T₀ ^ 2 ≤ y := (le_max_right _ _).trans hy'
  have hT₀nonneg : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) (le_trans (le_max_left _ _) hy')
  have hT₀sqrt : T₀ ≤ Real.sqrt y :=
    (Real.le_sqrt hT₀nonneg hypos.le).2 hT₀sq
  have hTlower : T ≤ Real.sqrt y := (le_max_left T 2).trans hT₀sqrt
  have hy4 : 4 ≤ y := by
    have h := Real.add_one_le_exp (4 : ℝ)
    nlinarith [le_trans (le_max_left (Real.exp 4) (T₀ ^ 2)) hy']
  have hsqrtY2 : (2 : ℝ) ≤ Real.sqrt y := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith
  have hgoodT := hT t (le_trans hTlower ht.1)
  rcases hgoodT with ⟨htx₀, ht2, h2pow, hlogpow, htail⟩
  have hlogY : 4 ≤ Real.log y := by
    rw [← Real.log_exp (4 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 4) (le_trans (le_max_left _ _) hy')
  have hlogT : 0 < Real.log t := Real.log_pos (by linarith [ht.1, hsqrtY2])
  have hlogTnonneg : 0 ≤ Real.log t := hlogT.le
  have hlogYnonneg : 0 ≤ Real.log y := by linarith
  have hlogYle : Real.log y ≤ 2 * Real.log t := by
    have hsqrtSq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ y)
    have hsq : y ≤ t ^ 2 := by
      calc
        y = Real.sqrt y * Real.sqrt y := by
          calc
            y = (Real.sqrt y) ^ 2 := hsqrtSq.symm
            _ = Real.sqrt y * Real.sqrt y := by ring
        _ ≤ t * t := mul_le_mul ht.1 ht.1 (Real.sqrt_nonneg y) (by linarith [ht.1])
        _ = t ^ 2 := by ring
    calc
      Real.log y ≤ Real.log (t ^ 2) := Real.log_le_log hypos hsq
      _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have hmodLog : (r : ℝ) ≤ (Real.log t) ^ (C + 1) := by
    calc
      (r : ℝ) ≤ (Real.log y) ^ C := hmod
      _ ≤ (2 * Real.log t) ^ C := Real.rpow_le_rpow hlogYnonneg hlogYle hC.le
      _ = 2 ^ C * (Real.log t) ^ C := by
        rw [Real.mul_rpow (by norm_num) hlogTnonneg]
      _ ≤ Real.log t * (Real.log t) ^ C :=
        mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hlogTnonneg _)
      _ = (Real.log t) ^ (C + 1) := by
        calc
          _ = (Real.log t) ^ (1 : ℝ) * (Real.log t) ^ C := by rw [Real.rpow_one]
          _ = (Real.log t) ^ (1 + C) := by rw [← Real.rpow_add hlogT]
          _ = (Real.log t) ^ (C + 1) := by congr 1 <;> ring
  have hlogB : 0 < (Real.log t) ^ b := Real.rpow_pos_of_pos hlogT _
  have hcross : (Real.log t) ^ (C + 1) * (Real.log t) ^ b =
      (Real.log t) ^ (C + 1 + b) := by rw [← Real.rpow_add hlogT]
  have hcut : (r : ℝ) ≤ Real.sqrt t * (Real.log t) ^ (-b) := by
    calc
      (r : ℝ) ≤ (Real.log t) ^ (C + 1) := hmodLog
      _ ≤ Real.sqrt t / (Real.log t) ^ b := (le_div_iff₀ hlogB).2 (by rw [hcross]; exact hlogpow)
      _ = Real.sqrt t * (Real.log t) ^ (-b) := by
        rw [Real.rpow_neg hlogT.le, div_eq_mul_inv]
  have hcut' : (r : ℝ) ≤ t ^ (1 / 2 : ℝ) * (Real.log t) ^ (-b) := by
    simpa only [Real.sqrt_eq_rpow] using hcut
  have hBvt := hBV t htx₀
  have hprofile := primeThetaAP_error_of_BV_bound D b M ht2 r a hr ha hcut' hBvt htail
  simpa [D] using hprofile

private theorem primeCountAP_error_identity (r a : ℕ) (hr : 1 ≤ r)
    {y : ℝ} (hy : 2 ≤ y) :
    primeCountAP r a y - Erdos821.Blueprint.li y / (r.totient : ℝ) =
      (primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y +
        (∫ t in 2..y,
          (primeThetaAP r a t - t / (r.totient : ℝ)) / (t * Real.log t ^ 2)) +
          2 / ((r.totient : ℝ) * Real.log 2) := by
  have hφ : 0 < (r.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < r)
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hthetaInt : IntervalIntegrable
      (fun t : ℝ => primeThetaAP r a t / (t * Real.log t ^ 2)) volume 2 y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr
      (primeThetaAP_integrableOn r a (by norm_num) hy)
  have hmainCont : ContinuousOn
      (fun t : ℝ => (t / (r.totient : ℝ)) / (t * Real.log t ^ 2)) (Set.Icc 2 y) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := simp [ht0, hlog])
  have hmainInt : IntervalIntegrable
      (fun t : ℝ => (t / (r.totient : ℝ)) / (t * Real.log t ^ 2)) volume 2 y :=
    hmainCont.intervalIntegrable_of_Icc hy
  have hErrIntegral :
      (∫ t in 2..y, primeThetaAP r a t / (t * Real.log t ^ 2)) -
        (∫ t in 2..y, (t / (r.totient : ℝ)) / (t * Real.log t ^ 2)) =
      ∫ t in 2..y,
        (primeThetaAP r a t - t / (r.totient : ℝ)) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_sub hthetaInt hmainInt]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  have hmainIntegral :
      (∫ t in 2..y, (t / (r.totient : ℝ)) / (t * Real.log t ^ 2)) =
        (r.totient : ℝ)⁻¹ * (∫ t in 2..y, ((Real.log t) ^ 2)⁻¹) := by
    calc
      _ = ∫ t in 2..y, (r.totient : ℝ)⁻¹ * ((Real.log t) ^ 2)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht1 : 1 < t := by
          have ht' : t ∈ Set.Icc (2 : ℝ) y := by simpa [Set.uIcc_of_le hy] using ht
          linarith [ht'.1]
        have ht0 : t ≠ 0 := by linarith
        have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
        field_simp
      _ = (r.totient : ℝ)⁻¹ * (∫ t in 2..y, ((Real.log t) ^ 2)⁻¹) := by
        rw [intervalIntegral.integral_const_mul]
  have hli : Erdos821.Blueprint.li y =
      (Real.log y)⁻¹ * y - (Real.log 2)⁻¹ * 2 +
        ∫ t in 2..y, ((Real.log t) ^ 2)⁻¹ := by
    simpa only [Erdos821.Blueprint.li] using
      integral_log_inv_local 2 y (by norm_num) hy
  have hIntSplit :
      (∫ t in 2..y, primeThetaAP r a t / (t * Real.log t ^ 2)) =
        (r.totient : ℝ)⁻¹ * (∫ t in 2..y, ((Real.log t) ^ 2)⁻¹) +
          (∫ t in 2..y,
            (primeThetaAP r a t - t / (r.totient : ℝ)) / (t * Real.log t ^ 2)) := by
    linarith [hErrIntegral, hmainIntegral]
  rw [primeCountAP_eq_theta_formula r a hr hy, hIntSplit, hli]
  field_simp [hlogy.ne', hlog2.ne', hφ.ne']
  ring

private theorem primeCountAP_error_from_thetaProfile (r a : ℕ) (hr : 1 ≤ r)
    (A D Kθ : ℝ) (hA : 0 < A) (hD : A ≤ D) (hDpos : 0 < D)
    (hKθ : 0 ≤ Kθ) {y : ℝ} (hy : Real.exp 4 ≤ y)
    (hyAbsorb : (Real.log y) ^ A ≤ Real.sqrt y)
    (hθ : ∀ t ∈ Set.Icc (Real.sqrt y) y,
      |primeThetaAP r a t - t / (r.totient : ℝ)| ≤ Kθ * t * (Real.log t) ^ (-D)) :
    |primeCountAP r a y - Erdos821.Blueprint.li y / (r.totient : ℝ)| ≤
      (Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹ +
        2 / ((r.totient : ℝ) * Real.log 2)) * y * (Real.log y) ^ (-A) := by
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) hy
  have hy4 : 4 ≤ y := by
    have h := Real.add_one_le_exp (4 : ℝ)
    nlinarith
  have hlogy : 4 ≤ Real.log y := by
    rw [← Real.log_exp (4 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 4) hy
  have hlogypos : 0 < Real.log y := by linarith
  have hlogyone : 1 ≤ Real.log y := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    norm_num at h ⊢
    exact h
  have hsqrtY2 : (2 : ℝ) ≤ Real.sqrt y := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith
  have hsqrtYle : Real.sqrt y ≤ y :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hφNat : 1 ≤ r.totient := by
    have hrpos : 0 < r := by omega
    have hpos := Nat.totient_pos.mpr hrpos
    omega
  have hφ : 0 < (r.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < r by omega)
  have hφone : (1 : ℝ) ≤ r.totient := by exact_mod_cast hφNat
  let Efun (t : ℝ) :=
    (primeThetaAP r a t - t / (r.totient : ℝ)) / (t * Real.log t ^ 2)
  have hlowInt : IntervalIntegrable Efun volume 2 (Real.sqrt y) :=
    primeThetaAP_errorKernel_integrable r a (by norm_num) hsqrtY2
  have hhighInt : IntervalIntegrable Efun volume (Real.sqrt y) y :=
    primeThetaAP_errorKernel_integrable r a hsqrtY2 hsqrtYle
  let lowK : ℝ := (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹
  have hlowK : 0 < lowK := by dsimp [lowK]; positivity
  have hlowBound : |∫ t in 2..Real.sqrt y, Efun t| ≤ lowK * Real.sqrt y := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 2) (b := Real.sqrt y) (C := lowK) (f := Efun) (by
        intro t ht
        have htI : t ∈ Set.Icc (2 : ℝ) (Real.sqrt y) := by
          have ht' : t ∈ Set.Ioc (2 : ℝ) (Real.sqrt y) := by
            rw [Set.uIoc_of_le hsqrtY2] at ht
            exact ht
          exact ⟨ht'.1.le, ht'.2⟩
        have htpos : 0 < t := by linarith [htI.1]
        have hlog2le : Real.log 2 ≤ Real.log t :=
          Real.log_le_log (by norm_num) htI.1
        have hlogtpos : 0 < Real.log t := Real.log_pos (by linarith [htI.1])
        have hlogt2 : 0 < Real.log t ^ 2 := sq_pos_of_pos hlogtpos
        have hthetaPos := primeThetaAP_nonneg r a t
        have hthetaLe := primeThetaAP_le r a htI.1
        have hmainPos : 0 ≤ t / (r.totient : ℝ) := div_nonneg htpos.le (Nat.cast_nonneg _)
        have hmainLe : t / (r.totient : ℝ) ≤ t := div_le_self htpos.le hφone
        have hErr : |primeThetaAP r a t - t / (r.totient : ℝ)| ≤ t * Real.log t + t := by
          calc
            _ ≤ |primeThetaAP r a t| + |t / (r.totient : ℝ)| := abs_sub _ _
            _ = primeThetaAP r a t + t / (r.totient : ℝ) := by
              rw [abs_of_nonneg hthetaPos, abs_of_nonneg hmainPos]
            _ ≤ _ := add_le_add hthetaLe hmainLe
        have hden : 0 < t * Real.log t ^ 2 := mul_pos htpos hlogt2
        have hInv1 : (Real.log t)⁻¹ ≤ (Real.log 2)⁻¹ := by
          simpa only [one_div] using one_div_le_one_div_of_le hlog2pos hlog2le
        have hlogsq : Real.log 2 ^ 2 ≤ Real.log t ^ 2 := by nlinarith [hlog2le]
        have hInv2 : (Real.log t ^ 2)⁻¹ ≤ (Real.log 2 ^ 2)⁻¹ := by
          simpa only [one_div] using
            one_div_le_one_div_of_le (sq_pos_of_pos hlog2pos) hlogsq
        change |(primeThetaAP r a t - t / (r.totient : ℝ)) /
          (t * Real.log t ^ 2)| ≤ lowK
        rw [abs_div, abs_of_pos hden]
        calc
          _ ≤ (t * Real.log t + t) / (t * Real.log t ^ 2) :=
            div_le_div_of_nonneg_right hErr hden.le
          _ = (Real.log t)⁻¹ + (Real.log t ^ 2)⁻¹ := by
            field_simp [htpos.ne', hlogtpos.ne']
          _ ≤ lowK := add_le_add hInv1 hInv2)
    rw [intervalIntegral.integral_of_le hsqrtY2, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hsqrtY2)] at h
    have hset := h.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (by norm_num : (0 : ℝ) ≤ 2)) hlowK.le)
    rw [intervalIntegral.integral_of_le hsqrtY2]
    exact hset
  have hloghalf : 0 < Real.log y / 2 := by positivity
  have hpowScale : (Real.log y / 2) ^ (-D) = 2 ^ D * (Real.log y) ^ (-D) := by
    rw [Real.div_rpow hlogypos.le (by norm_num) (-D),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hlogDA : (Real.log y) ^ (-D) ≤ (Real.log y) ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hlogyone (by linarith)
  have hhighConst : 0 ≤ Kθ * 2 ^ D * (Real.log y) ^ (-A) := by positivity
  have hhighBound :
      |∫ t in Real.sqrt y..y, Efun t| ≤ Kθ * 2 ^ D * y * (Real.log y) ^ (-A) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := Real.sqrt y) (b := y) (C := Kθ * 2 ^ D * (Real.log y) ^ (-A))
      (f := Efun) (by
        intro t ht
        have htI : t ∈ Set.Icc (Real.sqrt y) y := by
          have ht' : t ∈ Set.Ioc (Real.sqrt y) y := by
            rw [Set.uIoc_of_le hsqrtYle] at ht
            exact ht
          exact ⟨ht'.1.le, ht'.2⟩
        have htpos : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.2 hypos) htI.1
        have hlogLower : Real.log y / 2 ≤ Real.log t := by
          have hsq : y ≤ t ^ 2 := by
            calc
              y = Real.sqrt y * Real.sqrt y := by
                calc
                  y = (Real.sqrt y) ^ 2 := by rw [Real.sq_sqrt hypos.le]
                  _ = Real.sqrt y * Real.sqrt y := by ring
              _ ≤ t * t := mul_le_mul htI.1 htI.1 (Real.sqrt_nonneg y) (by linarith [htI.1])
              _ = t ^ 2 := by ring
          have hlogle : Real.log y ≤ 2 * Real.log t := by
            calc
              Real.log y ≤ Real.log (t ^ 2) := Real.log_le_log hypos hsq
              _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
          linarith
        have hlogT : 1 ≤ Real.log t := by
          have hlog2 : 1 ≤ Real.log y := by linarith [hlogy]
          linarith [hlogLower]
        have hlogTpos : 0 < Real.log t := by linarith
        have hden : 0 < t * Real.log t ^ 2 := mul_pos htpos (sq_pos_of_pos hlogTpos)
        have hθerr := hθ t htI
        have hnum : 0 ≤ Kθ * t * (Real.log t) ^ (-D) :=
          mul_nonneg (mul_nonneg hKθ htpos.le) (Real.rpow_nonneg hlogTpos.le _)
        have hdenle : t ≤ t * Real.log t ^ 2 := by nlinarith [sq_nonneg (Real.log t - 1)]
        have hkernel : |Efun t| ≤ Kθ * (Real.log t) ^ (-D) := by
          dsimp [Efun]
          rw [abs_div, abs_of_pos hden]
          calc
            _ ≤ (Kθ * t * (Real.log t) ^ (-D)) / (t * Real.log t ^ 2) :=
              div_le_div_of_nonneg_right hθerr hden.le
            _ ≤ (Kθ * t * (Real.log t) ^ (-D)) / t :=
              div_le_div_of_nonneg_left hnum htpos hdenle
            _ = Kθ * (Real.log t) ^ (-D) := by field_simp [htpos.ne']
        have hpow : (Real.log t) ^ (-D) ≤ 2 ^ D * (Real.log y) ^ (-A) := by
          calc
            _ ≤ (Real.log y / 2) ^ (-D) :=
              Real.rpow_le_rpow_of_nonpos hloghalf hlogLower (by linarith)
            _ = 2 ^ D * (Real.log y) ^ (-D) := hpowScale
            _ ≤ 2 ^ D * (Real.log y) ^ (-A) :=
              mul_le_mul_of_nonneg_left hlogDA (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        have hkernel' := hkernel.trans (mul_le_mul_of_nonneg_left hpow hKθ)
        simpa [mul_assoc] using hkernel')
    rw [intervalIntegral.integral_of_le hsqrtYle, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hsqrtYle)] at h
    have hInterval : |∫ t in Real.sqrt y..y, Efun t| ≤
        (Kθ * 2 ^ D * (Real.log y) ^ (-A)) * (y - Real.sqrt y) := by
      rw [intervalIntegral.integral_of_le hsqrtYle]
      exact h
    calc
      _ ≤ (Kθ * 2 ^ D * (Real.log y) ^ (-A)) * (y - Real.sqrt y) := hInterval
      _ ≤ (Kθ * 2 ^ D * (Real.log y) ^ (-A)) * y :=
        mul_le_mul_of_nonneg_left (by linarith) hhighConst
      _ = Kθ * 2 ^ D * y * (Real.log y) ^ (-A) := by ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hlowInt hhighInt
  have hErrInt : ∫ t in 2..y, Efun t =
      (∫ t in 2..Real.sqrt y, Efun t) + (∫ t in Real.sqrt y..y, Efun t) := hsplit.symm
  have hErrAbs : |∫ t in 2..y, Efun t| ≤ lowK * Real.sqrt y +
      Kθ * 2 ^ D * y * (Real.log y) ^ (-A) := by
    rw [hErrInt]
    have hnorm := norm_add_le (∫ t in 2..Real.sqrt y, Efun t)
      (∫ t in Real.sqrt y..y, Efun t)
    have hlowNorm : ‖∫ t in 2..Real.sqrt y, Efun t‖ ≤ lowK * Real.sqrt y := by
      simpa only [Real.norm_eq_abs] using hlowBound
    have hhighNorm : ‖∫ t in Real.sqrt y..y, Efun t‖ ≤
        Kθ * 2 ^ D * y * (Real.log y) ^ (-A) := by
      simpa only [Real.norm_eq_abs] using hhighBound
    have hsum := hnorm.trans (add_le_add hlowNorm hhighNorm)
    simpa only [Real.norm_eq_abs] using hsum
  have hθy := hθ y ⟨hsqrtYle, le_rfl⟩
  have hendpoint :
      |(primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y| ≤
        Kθ * y * (Real.log y) ^ (-A) := by
    rw [abs_div, abs_of_pos hlogypos]
    calc
      _ ≤ (Kθ * y * (Real.log y) ^ (-D)) / Real.log y :=
        div_le_div_of_nonneg_right hθy hlogypos.le
      _ ≤ Kθ * y * (Real.log y) ^ (-D) := div_le_self (by positivity) hlogyone
      _ ≤ Kθ * y * (Real.log y) ^ (-A) :=
        mul_le_mul_of_nonneg_left hlogDA (by positivity)
  have hmainIdent : primeCountAP r a y - Erdos821.Blueprint.li y / (r.totient : ℝ) =
      (primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y +
        (∫ t in 2..y, Efun t) + 2 / ((r.totient : ℝ) * Real.log 2) :=
    primeCountAP_error_identity r a hr (by linarith [hy4])
  have hconst : 0 ≤ 2 / ((r.totient : ℝ) * Real.log 2) := by positivity
  have hlogPowPos : 0 < (Real.log y) ^ A := Real.rpow_pos_of_pos hlogypos _
  have hsqrtAbsorb : Real.sqrt y ≤ y * (Real.log y) ^ (-A) := by
    have hcross : Real.sqrt y * (Real.log y) ^ A ≤ y := by
      calc
        _ ≤ Real.sqrt y * Real.sqrt y :=
          mul_le_mul_of_nonneg_left hyAbsorb (Real.sqrt_nonneg y)
        _ = y := by
          calc
            _ = (Real.sqrt y) ^ 2 := by ring
            _ = y := Real.sq_sqrt hypos.le
    calc
      Real.sqrt y ≤ y / (Real.log y) ^ A := (le_div_iff₀ hlogPowPos).2 hcross
      _ = y * (Real.log y) ^ (-A) := by rw [Real.rpow_neg hlogypos.le]; ring
  have hconstAbsorb : 1 ≤ y * (Real.log y) ^ (-A) := by
    have hlogPowLeY : (Real.log y) ^ A ≤ y := by
      calc
        _ ≤ Real.sqrt y := hyAbsorb
        _ ≤ y := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith [hy4]))
    calc
      1 ≤ y / (Real.log y) ^ A :=
        (le_div_iff₀ hlogPowPos).2 (by simpa using hlogPowLeY)
      _ = y * (Real.log y) ^ (-A) := by rw [Real.rpow_neg hlogypos.le]; ring
  have hfinalCoeff :
      Kθ * y * (Real.log y) ^ (-A) + lowK * Real.sqrt y +
        Kθ * 2 ^ D * y * (Real.log y) ^ (-A) +
        2 / ((r.totient : ℝ) * Real.log 2) ≤
      (Kθ + Kθ * 2 ^ D + lowK + 2 / ((r.totient : ℝ) * Real.log 2)) *
        y * (Real.log y) ^ (-A) := by
    have hlowAbsorb := mul_le_mul_of_nonneg_left hsqrtAbsorb hlowK.le
    have hconstBound := mul_le_mul_of_nonneg_left hconstAbsorb hconst
    nlinarith [hlowAbsorb, hconstBound]
  calc
    _ = |(primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y +
        (∫ t in 2..y, Efun t) + 2 / ((r.totient : ℝ) * Real.log 2)| := by rw [hmainIdent]
    _ ≤ |(primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y| +
        |∫ t in 2..y, Efun t| + 2 / ((r.totient : ℝ) * Real.log 2) := by
      have h1 := norm_add_le ((primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y)
        (∫ t in 2..y, Efun t)
      have h2 := norm_add_le
        ((primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y + ∫ t in 2..y, Efun t)
        (2 / ((r.totient : ℝ) * Real.log 2))
      simp only [Real.norm_eq_abs, abs_of_nonneg hconst] at h1 h2
      linarith
    _ ≤ _ := by
      calc
        _ ≤ Kθ * y * (Real.log y) ^ (-A) + lowK * Real.sqrt y +
            Kθ * 2 ^ D * y * (Real.log y) ^ (-A) +
            2 / ((r.totient : ℝ) * Real.log 2) := by
          linarith [hendpoint, hErrAbs]
    _ ≤ _ := by
      have hcoef : Kθ + Kθ * 2 ^ D + lowK +
          2 / ((r.totient : ℝ) * Real.log 2) =
        Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ +
          (Real.log 2 ^ 2)⁻¹ + 2 / ((r.totient : ℝ) * Real.log 2) := by
        simp [lowK]
        ring
      calc
        _ ≤ (Kθ + Kθ * 2 ^ D + lowK +
            2 / ((r.totient : ℝ) * Real.log 2)) * y * (Real.log y) ^ (-A) := hfinalCoeff
        _ = _ := by rw [hcoef]

theorem prime_progressions_proof : Erdos821.Blueprint.PrimeProgressions := by
  intro A C hA hC
  obtain ⟨b, Kθ, Y₀, hb, hKθ, hY₀, hprofile⟩ :=
    exists_primeThetaAP_profile A C hA hC
  let D : ℝ := A + 4
  have hDpos : 0 < D := by dsimp [D]; linarith
  have hD : A ≤ D := by dsimp [D]; linarith
  have hAbsorb : ∀ᶠ y : ℝ in atTop,
      (Real.log y) ^ A ≤ Real.sqrt y := by
    simpa only [Real.sqrt_eq_rpow] using
      OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A (s := (1 / 2 : ℝ))
        (by norm_num)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hAbsorb
  let K : ℝ := Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹ +
    2 / Real.log 2
  have hK : 0 < K := by
    dsimp [K]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (max Y₀ Y₁)] with y hy
  have hy₀ : Y₀ ≤ y := (le_max_left _ _).trans hy
  have hy₁ : Y₁ ≤ y := (le_max_right _ _).trans hy
  have hyExp : Real.exp 4 ≤ y := hY₀.trans hy₀
  have hAbs : (Real.log y) ^ A ≤ Real.sqrt y := hY₁ y hy₁
  intro r a hr hmod ha
  have hφNat : 1 ≤ r.totient := by
    have hpos : 0 < r.totient := Nat.totient_pos.mpr (by omega)
    omega
  have hφone : (1 : ℝ) ≤ r.totient := by exact_mod_cast hφNat
  have hmain := primeCountAP_error_from_thetaProfile r a hr A D Kθ hA hD hDpos
    hKθ.le (y := y) hyExp hAbs (hprofile y hy₀ r a hr hmod ha)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconst : 2 / ((r.totient : ℝ) * Real.log 2) ≤ 2 / Real.log 2 := by
    calc
      _ = (2 / Real.log 2) / (r.totient : ℝ) := by field_simp
      _ ≤ 2 / Real.log 2 := div_le_self (by positivity) hφone
  have hcoef :
      Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹ +
        2 / ((r.totient : ℝ) * Real.log 2) ≤ K := by
    dsimp [K]
    linarith [hconst]
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) hyExp
  have hlogypos : 0 < Real.log y :=
    Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hyExp)
  have hscale : 0 ≤ y * (Real.log y) ^ (-A) :=
    mul_nonneg hypos.le (Real.rpow_nonneg hlogypos.le _)
  calc
    _ ≤ (Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹ +
          2 / ((r.totient : ℝ) * Real.log 2)) * y * (Real.log y) ^ (-A) := hmain
    _ = (Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹ +
          2 / ((r.totient : ℝ) * Real.log 2)) *
          (y * (Real.log y) ^ (-A)) := by ring
    _ ≤ K * (y * (Real.log y) ^ (-A)) :=
      mul_le_mul_of_nonneg_right hcoef hscale
    _ = K * y * (Real.log y) ^ (-A) := by ring

example : Erdos821.Blueprint.PrimeProgressions := prime_progressions_proof


end Erdos821.P1

end

-- Source module Erdos821.P1.Mertens
section
open Filter Asymptotics

namespace Erdos821.P1

private noncomputable def primeRecipSum (y : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊y⌋₊ with p.Prime, (1 : ℝ) / (p : ℝ)

private noncomputable def primeProd (y : ℝ) : ℝ :=
  ∏ p ∈ Finset.Ioc 0 ⌊y⌋₊ with p.Prime, (1 - (1 : ℝ) / (p : ℝ))

private theorem primesUpTo_eq (y : ℝ) :
    Erdos821.Blueprint.primesUpTo y = (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
  ext p
  simp only [Erdos821.Blueprint.primesUpTo, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hp, hpy⟩, hprime⟩
    exact ⟨⟨by omega, hpy⟩, hprime⟩
  · rintro ⟨⟨hp, hpy⟩, hprime⟩
    exact ⟨⟨by omega, hpy⟩, hprime⟩

private theorem primeRecipSum_eq (y : ℝ) :
    (∑ p ∈ Erdos821.Blueprint.primesUpTo y, (p : ℝ)⁻¹) = primeRecipSum y := by
  rw [primeRecipSum, ← primesUpTo_eq]
  simp [one_div]

private theorem sieveProduct_eq (y : ℝ) :
    Erdos821.Blueprint.sieveProduct y = primeProd y := by
  rw [Erdos821.Blueprint.sieveProduct, primeProd, primesUpTo_eq]
  simp [one_div]

theorem mertens_proof : Erdos821.Blueprint.MertensEstimates := by
  constructor
  · obtain ⟨K, hK⟩ := Erdos970.Mertens.sum_prime_div_eq_log_log
    refine ⟨K, fun y hy => ?_⟩
    rw [primeRecipSum_eq]
    exact hK y hy
  · have hthird : (fun y : ℝ => primeProd y) ~[atTop]
        (fun y => Real.exp (-Real.eulerMascheroniConstant) / Real.log y) := by
      simpa only [primeProd] using Erdos970.Mertens.E₃.bound''
    have hthird' : (fun y : ℝ => Erdos821.Blueprint.sieveProduct y) ~[atTop]
        (fun y => Real.exp (-Real.eulerMascheroniConstant) / Real.log y) := by
      exact hthird.congr_left (Filter.Eventually.of_forall fun y => (sieveProduct_eq y).symm)
    have hlog : (fun y : ℝ => Real.log y) ~[atTop] fun y => Real.log y := IsEquivalent.refl
    have hmul : (fun y : ℝ => Real.log y * Erdos821.Blueprint.sieveProduct y) ~[atTop]
        (fun y => Real.log y * (Real.exp (-Real.eulerMascheroniConstant) / Real.log y)) :=
      hlog.mul hthird'
    have hcancel : (fun y : ℝ => Real.log y *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log y)) =ᶠ[atTop]
        (fun _ => Real.exp (-Real.eulerMascheroniConstant)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      have hlog : Real.log y ≠ 0 := (Real.log_pos hy).ne'
      calc
        Real.log y * (Real.exp (-Real.eulerMascheroniConstant) / Real.log y) =
            Real.exp (-Real.eulerMascheroniConstant) * (Real.log y / Real.log y) := by ring
        _ = Real.exp (-Real.eulerMascheroniConstant) := by rw [div_self hlog, mul_one]
    have hlim : Tendsto (fun y : ℝ => Real.log y *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log y)) atTop
        (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
      exact (tendsto_congr' hcancel).2 tendsto_const_nhds
    exact hmul.symm.tendsto_nhds hlim

example : Erdos821.Blueprint.MertensEstimates := mertens_proof


end Erdos821.P1

end

-- Source module Erdos821.P1.LargeSieve
section
open scoped BigOperators

namespace Erdos821.P1

private theorem sum_Icc_eq_fin {α : Type} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ i : Fin N, f (i.val + 1) := by
  classical
  let i (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : Fin N :=
    ⟨n - 1, by
      have hn' := Finset.mem_Icc.mp hn
      omega⟩
  refine Finset.sum_bij i ?_ ?_ ?_ ?_
  · intro n hn
    simp
  · intro n hn m hm hij
    have hval := congrArg Fin.val hij
    have hn' := Finset.mem_Icc.mp hn
    have hm' := Finset.mem_Icc.mp hm
    dsimp [i] at hval
    omega
  · intro b hb
    refine ⟨b.val + 1, Finset.mem_Icc.mpr ⟨by omega, by have := b.isLt; omega⟩, ?_⟩
    apply Fin.ext
    simp [i]
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    simp [i, Nat.sub_add_cancel hn'.1]

private noncomputable def sieveK : ℝ := 3 + (Real.log 2)⁻¹

private theorem harmonic_log_bound (R : ℕ) :
    (harmonic (R ^ 2) : ℝ) ≤ sieveK * Real.log (2 * (R : ℝ)) := by
  by_cases hR : R = 0
  · simp [hR, sieveK]
  have hRpos : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hRone : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : (0 : ℝ) < Real.log (2 * (R : ℝ)) :=
    Real.log_pos (by nlinarith)
  have hlog2_le : Real.log 2 ≤ Real.log (2 * (R : ℝ)) := by
    apply Real.log_le_log (by norm_num) (by nlinarith)
  have hlogR_le : Real.log (R : ℝ) ≤ Real.log (2 * (R : ℝ)) := by
    exact Real.log_le_log hRpos (by nlinarith)
  have hharm := harmonic_le_one_add_log (R ^ 2)
  have hpow : Real.log ((R ^ 2 : ℕ) : ℝ) = 2 * Real.log (R : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hpow] at hharm
  have hone : (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (2 * (R : ℝ)) := by
    calc
      (1 : ℝ) ≤ Real.log (2 * (R : ℝ)) / Real.log 2 :=
        (le_div_iff₀ hlog2).2 (by simpa using hlog2_le)
      _ = (Real.log 2)⁻¹ * Real.log (2 * (R : ℝ)) := by ring
  have hsmall : 1 + 2 * Real.log (R : ℝ) ≤
      ((Real.log 2)⁻¹ + 2) * Real.log (2 * (R : ℝ)) := by
    nlinarith [hlogR_le]
  have hK : (Real.log 2)⁻¹ + 2 ≤ sieveK := by
    dsimp [sieveK]
    nlinarith
  calc
    (harmonic (R ^ 2) : ℝ) ≤ 1 + 2 * Real.log (R : ℝ) := hharm
    _ ≤ ((Real.log 2)⁻¹ + 2) * Real.log (2 * (R : ℝ)) := hsmall
    _ ≤ sieveK * Real.log (2 * (R : ℝ)) :=
      mul_le_mul_of_nonneg_right hK hlogx.le

theorem multiplicative_large_sieve_proof :
    Erdos821.Blueprint.MultiplicativeLargeSieve := by
  classical
  refine ⟨sieveK, ?_, ?_⟩
  · have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hinv : (0 : ℝ) < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
    dsimp [sieveK]
    positivity
  · intro N R a
    let b : Fin (N + 1) → ℂ := fun i => if 0 < i.val then a i.val else 0
    have hchar (q : ℕ) (χ : DirichletCharacter ℂ q) :
        (∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)) =
          OAI.LargePrimeGaps.sequenceCharacterSum b χ := by
      have hseq : OAI.LargePrimeGaps.sequenceCharacterSum b χ =
          ∑ i : Fin N, a (i.val + 1) * χ ((i.val + 1 : ℕ) : ZMod q) := by
        unfold OAI.LargePrimeGaps.sequenceCharacterSum
        rw [Fin.sum_univ_succ]
        simp [b, Fin.val_succ]
      rw [sum_Icc_eq_fin N (fun n => a n * χ (n : ZMod q)), hseq.symm]
    have hnorm : (∑ i : Fin (N + 1), ‖b i‖ ^ 2) =
        Erdos821.Blueprint.Analytic.sqNorm (Finset.Icc 1 N) a := by
      calc
        _ = ‖b 0‖ ^ 2 + ∑ i : Fin N, ‖b i.succ‖ ^ 2 := Fin.sum_univ_succ _
        _ = ∑ i : Fin N, ‖a (i.val + 1)‖ ^ 2 := by simp [b, Fin.val_succ]
        _ = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
          (sum_Icc_eq_fin N (fun n => ‖a n‖ ^ 2)).symm
        _ = Erdos821.Blueprint.Analytic.sqNorm (Finset.Icc 1 N) a := rfl
    have hleft :
        (∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) / Nat.totient (r.val + 1) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (r.val + 1))).filter
            DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod (r.val + 1))‖ ^ 2) =
        ∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) / Nat.totient (r.val + 1) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (r.val + 1))).filter
            DirichletCharacter.IsPrimitive,
            ‖OAI.LargePrimeGaps.sequenceCharacterSum b χ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro r hr
      apply congrArg (fun t : ℝ =>
        ((r.val + 1 : ℕ) : ℝ) / Nat.totient (r.val + 1) * t)
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [hchar]
    have hOAI := OAI.LargePrimeGaps.multiplicative_large_sieve R (N + 1) b
    have hS : 0 ≤ ∑ i : Fin (N + 1), ‖b i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg ‖b i‖
    have hR2 : (0 : ℝ) ≤ (R : ℝ) ^ 2 := sq_nonneg _
    have hH := harmonic_log_bound R
    have hRterm : (R : ℝ) ^ 2 * (harmonic (R ^ 2) : ℝ) ≤
        sieveK * ((R : ℝ) ^ 2 * Real.log (2 * (R : ℝ))) := by
      calc
        _ ≤ (R : ℝ) ^ 2 * (sieveK * Real.log (2 * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hH hR2
        _ = _ := by ring
    have hcoef : ((N + 1 : ℕ) : ℝ) + (R : ℝ) ^ 2 * (harmonic (R ^ 2) : ℝ) ≤
        sieveK * ((N : ℝ) + 1 + (R : ℝ) ^ 2 * Real.log (2 * (R : ℝ))) := by
      have hk1 : (1 : ℝ) ≤ sieveK := by
        have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hinv : (0 : ℝ) < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
        dsimp [sieveK]
        nlinarith
      have hbase : (N : ℝ) + 1 ≤ sieveK * ((N : ℝ) + 1) := by
        nlinarith
      have hterm := add_le_add hbase hRterm
      calc
        ((N + 1 : ℕ) : ℝ) + (R : ℝ) ^ 2 * (harmonic (R ^ 2) : ℝ) ≤
            sieveK * ((N : ℝ) + 1) + sieveK * ((R : ℝ) ^ 2 * Real.log (2 * (R : ℝ))) := by
          simpa only [Nat.cast_add, Nat.cast_one] using hterm
        _ = sieveK * ((N : ℝ) + 1 + (R : ℝ) ^ 2 * Real.log (2 * (R : ℝ))) := by ring
    have hmain := hOAI.trans (mul_le_mul_of_nonneg_right hcoef hS)
    rw [hleft]
    calc
      _ ≤ (sieveK * ((N : ℝ) + 1 + (R : ℝ) ^ 2 * Real.log (2 * (R : ℝ)))) *
          (∑ i : Fin (N + 1), ‖b i‖ ^ 2) := hmain
      _ = sieveK * ((N : ℝ) + 1 + (R : ℝ) ^ 2 * Real.log (2 * (R : ℝ))) *
          Erdos821.Blueprint.Analytic.sqNorm (Finset.Icc 1 N) a := by rw [hnorm]

example : Erdos821.Blueprint.MultiplicativeLargeSieve := multiplicative_large_sieve_proof


end Erdos821.P1

end

-- Source module Erdos821.Classical.DirichletMean
section
/-! Dirichlet-polynomial mean squares from §1 of the source paper. -/

open scoped BigOperators
open MeasureTheory

namespace Erdos821.Classical

noncomputable section

/-- Mellin phase used in the analytic blueprint. -/
def mellin (n : ℕ) (t : ℝ) : ℂ := Complex.exp (Complex.I * t * Real.log n)

/-- A finite Dirichlet polynomial. -/
def dp (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, c n * mellin n t

/-- The coefficient square norm on a finite support. -/
def sqNorm (s : Finset ℕ) (c : ℕ → ℂ) : ℝ := ∑ n ∈ s, ‖c n‖ ^ 2

/-- Copy of the architect's `MeanSquares` contract, bridged below. -/
def MeanSquares : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (Y : ℕ) (a : ℕ → ℂ) (lo hi : ℝ), lo ≤ hi →
    (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      K * (hi - lo + Y * Real.log (2 * Y)) * sqNorm (Finset.Icc 1 Y) a ∧
    ∀ E : Finset ℝ, (∀ t ∈ E, lo ≤ t ∧ t ≤ hi) →
      (∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) →
      (∑ t ∈ E, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
        K * (hi - lo + 1 + Y * Real.log (2 * Y)) * Real.log (2 * Y) ^ 2 *
          sqNorm (Finset.Icc 1 Y) a

lemma ioc_zero_eq_icc_one (Y : ℕ) : Finset.Ioc 0 Y = Finset.Icc 1 Y := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

lemma mellin_add (n : ℕ) (x y : ℝ) :
    mellin n (x + y) = mellin n x * mellin n y := by
  unfold mellin
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma mellin_norm (n : ℕ) (x : ℝ) : ‖mellin n x‖ = 1 := by
  have he : mellin n x = Complex.exp ((x * Real.log n : ℝ) * Complex.I) := by
    unfold mellin
    congr 1
    push_cast
    ring
  rw [he]
  exact Complex.norm_exp_ofReal_mul_I _

lemma sqNorm_mellin_mul (s : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) :
    sqNorm s (fun n => a n * mellin n x) = sqNorm s a := by
  unfold sqNorm
  apply Finset.sum_congr rfl
  intro n hn
  rw [norm_mul, mellin_norm, mul_one]

lemma dp_shift (s : Finset ℕ) (a : ℕ → ℂ) (x y : ℝ) :
    dp s a (x + y) = dp s (fun n => a n * mellin n x) y := by
  unfold dp
  apply Finset.sum_congr rfl
  intro n hn
  rw [mellin_add]
  ring

lemma intervalIntegral_symmetric_reflect (T : ℝ) (f : ℝ → ℝ) :
    (∫ t : ℝ in -T..T, f (-t)) = (∫ t : ℝ in -T..T, f t) := by
  simpa using intervalIntegral.integral_comp_neg (f := f) (a := -T) (b := T)

lemma mrt_negative_phase_eq_dp (n : ℕ) (t : ℝ) :
    Complex.exp (((-Real.log (n : ℝ) * t : ℝ) * Complex.I)) = mellin n (-t) := by
  unfold mellin
  congr 1
  push_cast
  ring

lemma mrtExponentialPolynomial_eq_dp (Y : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    OAI.TwoPointCorrelations.mrtExponentialPolynomial (Finset.Ioc 0 Y) a
        (fun n => -Real.log (n : ℝ)) t = dp (Finset.Icc 1 Y) a (-t) := by
  unfold OAI.TwoPointCorrelations.mrtExponentialPolynomial dp
  rw [← ioc_zero_eq_icc_one Y]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mrt_negative_phase_eq_dp]

lemma symmetric_mean_square (Y : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + Y) * sqNorm (Finset.Icc 1 Y) a := by
  have hm := OAI.TwoPointCorrelations.mrt_dirichlet_mean_square Y a hT
  have hreflect :
      (∫ t : ℝ in -T..T,
          ‖OAI.TwoPointCorrelations.mrtExponentialPolynomial
            (Finset.Ioc 0 Y) a (fun n => -Real.log (n : ℝ)) t‖ ^ 2) =
        (∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) := by
    calc
      _ = ∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) a (-t)‖ ^ 2 := by
        congr 1
        funext t
        rw [mrtExponentialPolynomial_eq_dp]
      _ = _ := intervalIntegral_symmetric_reflect T
        (fun t => ‖dp (Finset.Icc 1 Y) a t‖ ^ 2)
  rw [hreflect] at hm
  simpa only [sqNorm, ioc_zero_eq_icc_one] using hm





lemma mellin_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => mellin n t)
      (Complex.I * Real.log n * mellin n x) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).const_mul
    (Complex.I * (Real.log n : ℂ))).cexp
  convert h using 1
  · ext t
    simp [mellin]
    ring
  · simp [mellin]
    ring

lemma dp_hasDerivAt (s : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (fun t => dp s a t)
      (dp s (fun n => a n * (Complex.I * Real.log n)) x) x := by
  change HasDerivAt (fun t => ∑ n ∈ s, a n * mellin n t)
    (∑ n ∈ s, (a n * (Complex.I * Real.log n)) * mellin n x) x
  simpa only [mul_assoc] using
    HasDerivAt.fun_sum (fun n (_ : n ∈ s) => (mellin_hasDerivAt n x).const_mul (a n))

lemma dp_derivative_continuous (s : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (fun t => dp s (fun n => a n * (Complex.I * Real.log n)) t) := by
  unfold dp mellin
  fun_prop

lemma half_lt_log_two_mul_nat {Y : ℕ} (hY : Y ≠ 0) :
    (1 / 2 : ℝ) < Real.log (2 * Y) := by
  have hYone : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY)
  have htwo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply htwo.trans_le
  apply Real.log_le_log (by norm_num)
  nlinarith

/-- Translation of a symmetric mean-square estimate to an arbitrary
interval; the coefficient phases introduced by translation preserve `sqNorm`. -/
lemma continuous_of_symmetric_mean (Y : ℕ) (a : ℕ → ℂ) (lo hi : ℝ)
    (hlohi : lo ≤ hi)
    (hsym : ∀ (b : ℕ → ℂ) (T : ℝ), 0 < T →
      (∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) b t‖ ^ 2) ≤
        8 * Real.exp 1 * (T + Y) * sqNorm (Finset.Icc 1 Y) b) :
    (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      16 * Real.exp 1 * (hi - lo + Y * Real.log (2 * Y)) *
        sqNorm (Finset.Icc 1 Y) a := by
  by_cases hY : Y = 0
  · simp [hY, dp, sqNorm]
  by_cases hI : lo = hi
  · subst hi
    have hlog : 0 ≤ Real.log (2 * Y) := by
      linarith [half_lt_log_two_mul_nat hY]
    have hS : 0 ≤ sqNorm (Finset.Icc 1 Y) a :=
      Finset.sum_nonneg fun n hn => sq_nonneg _
    simp only [intervalIntegral.integral_same, sub_self, zero_add]
    positivity
  have hlt : lo < hi := by
    by_contra h
    have h' : hi ≤ lo := le_of_not_gt h
    exact hI (le_antisymm hlohi h')
  let T : ℝ := (hi - lo) / 2
  let mid : ℝ := (lo + hi) / 2
  let s := Finset.Icc 1 Y
  let b : ℕ → ℂ := fun n => a n * mellin n mid
  have hT : 0 < T := by dsimp [T]; linarith
  have hleft : mid - T = lo := by dsimp [mid, T]; ring
  have hright : mid + T = hi := by dsimp [mid, T]; ring
  have hdp : ∀ x, dp s a (x + mid) = dp s b x := by
    intro x
    simpa [b, add_comm] using dp_shift s a mid x
  have htranslate :
      (∫ t : ℝ in lo..hi, ‖dp s a t‖ ^ 2) =
        (∫ x : ℝ in -T..T, ‖dp s b x‖ ^ 2) := by
    calc
      _ = ∫ x : ℝ in (-T) + mid..T + mid, ‖dp s a x‖ ^ 2 := by
        simp only [show -T + mid = lo by linarith, show T + mid = hi by linarith]
      _ = ∫ x : ℝ in -T..T, ‖dp s a (x + mid)‖ ^ 2 :=
        (intervalIntegral.integral_comp_add_right (fun x => ‖dp s a x‖ ^ 2) mid).symm
      _ = ∫ x : ℝ in -T..T, ‖dp s b x‖ ^ 2 := by
        congr 1
        funext x
        rw [hdp]
  have hcoeff : sqNorm s b = sqNorm s a := by
    simpa [b] using (sqNorm_mellin_mul s a mid)
  have hS : 0 ≤ sqNorm s a := Finset.sum_nonneg fun n hn => sq_nonneg _
  have hLhalf := half_lt_log_two_mul_nat hY
  have hYbound : (Y : ℝ) ≤ 2 * (Y : ℝ) * Real.log (2 * Y) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg Y)
      (sub_nonneg.mpr (show (1 : ℝ) ≤ 2 * Real.log (2 * Y) by linarith))]
  have htime : T + Y ≤ 2 * (hi - lo + Y * Real.log (2 * Y)) := by
    dsimp [T]
    nlinarith [hYbound, sub_nonneg.mpr hlohi]
  have hm := hsym b T hT
  rw [hcoeff] at hm
  have hscale : 8 * Real.exp 1 * (T + Y) * sqNorm s a ≤
      16 * Real.exp 1 * (hi - lo + Y * Real.log (2 * Y)) * sqNorm s a := by
    calc
      _ ≤ 8 * Real.exp 1 * (2 * (hi - lo + Y * Real.log (2 * Y))) *
            sqNorm s a := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left htime (by positivity)
        · exact hS
      _ = _ := by ring
  rw [htranslate]
  exact hm.trans hscale

lemma dp_derivative_sqNorm_le (Y : ℕ) (a : ℕ → ℂ) :
    sqNorm (Finset.Icc 1 Y) (fun n => a n * (Complex.I * Real.log n)) ≤
      Real.log (2 * Y) ^ 2 * sqNorm (Finset.Icc 1 Y) a := by
  by_cases hY : Y = 0
  · simp [hY, sqNorm]
  have hYpos : 0 < (Y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hY
  have hYone : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY)
  have hL : 0 < Real.log (2 * (Y : ℝ)) :=
    Real.log_pos (by nlinarith)
  simp only [sqNorm]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'.1
  have hnY : (n : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hn'.2
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * (Y : ℝ)) := by
    calc
      Real.log (n : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by positivity) hnY
      _ ≤ Real.log (2 * (Y : ℝ)) :=
        Real.log_le_log hYpos (by nlinarith)
  have hlogabs : |Real.log (n : ℝ)| ≤ Real.log (2 * (Y : ℝ)) := by
    rw [abs_of_nonneg hlog0]
    exact hlogn
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hlogabs 2
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hpow (sq_nonneg ‖a n‖)

/-- The one-dimensional Sobolev inequality on a unit interval. -/
lemma local_sampling (F G : ℝ → ℂ) (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : Continuous G) (t : ℝ) :
    ‖F t‖ ^ 2 ≤ ∫ x in t..t + 1, 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr
    (fun x => (hF x).continuousAt)
  let U : ℝ → ℝ := fun x => ‖F x‖ ^ 2
  let B : ℝ → ℝ := fun x => ‖F x‖ ^ 2 + ‖G x‖ ^ 2
  have huc : Continuous U := hc.norm.pow 2
  have hbc : Continuous B := (hc.norm.pow 2).add (hG.norm.pow 2)
  have hb0 : ∀ x, 0 ≤ B x := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hud : ∀ x, DifferentiableAt ℝ U x := fun x => (hF x).norm_sq.differentiableAt
  have hbd : ∀ x, ‖deriv U x‖ ≤ B x := by
    intro x
    dsimp only [U]
    rw [(hF x).norm_sq.deriv, norm_mul]
    have hi := norm_inner_le_norm (𝕜 := ℝ) (F x) (G x)
    norm_num only [Real.norm_ofNat]
    dsimp only [B]
    nlinarith [sq_nonneg (‖F x‖ - ‖G x‖)]
  have hp (x : ℝ) (hx : x ∈ Set.Icc t (t + 1)) :
      U t ≤ U x + ∫ z in t..t + 1, B z := by
    have hd := norm_sub_le_integral_of_norm_deriv_le_of_le hx.1 huc.continuousOn
      (fun z hz => (hud z).differentiableWithinAt)
      (Filter.Eventually.of_forall (fun z _ => hbd z)) (hbc.intervalIntegrable t x)
    have hm := intervalIntegral.integral_mono_interval («μ» := volume) (le_refl t) hx.1 hx.2
      (Filter.Eventually.of_forall hb0) (hbc.intervalIntegrable t (t + 1))
    rw [Real.norm_eq_abs] at hd
    have ha := neg_le_abs (U x - U t)
    linarith
  have hh := intervalIntegral.integral_mono_on («μ» := volume) (by linarith : t ≤ t + 1)
    intervalIntegrable_const
    (huc.intervalIntegrable t (t + 1) |>.add intervalIntegrable_const) hp
  rw [intervalIntegral.integral_add (huc.intervalIntegrable t (t + 1))
    intervalIntegrable_const] at hh
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
  have he : ∫ x in t..t + 1, 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 =
      (∫ x in t..t + 1, U x) + (∫ x in t..t + 1, B x) := by
    rw [← intervalIntegral.integral_add (huc.intervalIntegrable t (t + 1))
      (hbc.intervalIntegrable t (t + 1))]
    congr 1
    ext x
    dsimp [U, B]
    ring
  rw [he]
  dsimp only [U] at hh
  convert hh using 1 <;> ring

/-- Sampling at points separated by one is bounded by the energy on their
unit intervals; those intervals have disjoint interiors. -/
lemma spaced_sampling (F G : ℝ → ℂ) (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : Continuous G) (E : Finset ℝ) {lo hi : ℝ}
    (hE : ∀ t ∈ E, t ∈ Set.Icc lo hi)
    (hsep : ∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) :
    ∑ t ∈ E, ‖F t‖ ^ 2 ≤
      ∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 := by
  classical
  let Q : ℝ → ℝ := fun x => 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2
  have hfc : Continuous F := continuous_iff_continuousAt.mpr
    (fun x => (hF x).continuousAt)
  have hqc : Continuous Q := by dsimp [Q]; fun_prop
  have hqd : Set.Pairwise (↑E) (fun t u : ℝ =>
      Disjoint (Set.Ioc t (t + 1)) (Set.Ioc u (u + 1))) := by
    intro t ht u hu htu
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hb := hsep t ht u hu htu
    have hlt : |t - u| < 1 := abs_lt.mpr
      ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
    linarith
  have hsub : (⋃ t ∈ E, Set.Ioc t (t + 1)) ⊆ Set.Icc lo (hi + 1) := by
    intro x hx
    obtain ⟨t, htE, htx⟩ := Set.mem_iUnion₂.mp hx
    have ht := hE t htE
    exact ⟨by linarith [htx.1, htx.2, ht.1], by linarith [htx.1, htx.2, ht.2]⟩
  calc
    _ ≤ ∑ t ∈ E, ∫ x in Set.Ioc t (t + 1), Q x := by
      apply Finset.sum_le_sum
      intro t ht
      simpa only [intervalIntegral.integral_of_le (by linarith : t ≤ t + 1)] using
        local_sampling F G hF hG t
    _ = ∫ x in ⋃ t ∈ E, Set.Ioc t (t + 1), Q x := by
      exact (integral_biUnion_finset E (fun _ _ => measurableSet_Ioc) hqd
        (fun t _ => hqc.integrableOn_Ioc)).symm
    _ ≤ _ := setIntegral_mono_set hqc.integrableOn_Icc
      (Filter.Eventually.of_forall (fun x => by dsimp [Q]; positivity))
      hsub.eventuallyLE

/-- The discrete estimate follows from the continuous bound on the interval
extended by one unit, together with the derivative energy bound. -/
lemma discrete_of_interval_mean (C : ℝ) (hC : 0 < C) (Y : ℕ) (a : ℕ → ℂ)
    (hmean : ∀ (b : ℕ → ℂ) (lo hi : ℝ), lo ≤ hi →
      (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) b t‖ ^ 2) ≤
        C * (hi - lo + Y * Real.log (2 * Y)) * sqNorm (Finset.Icc 1 Y) b)
    (lo hi : ℝ) (hlohi : lo ≤ hi) (E : Finset ℝ)
    (hE : ∀ t ∈ E, lo ≤ t ∧ t ≤ hi)
    (hsep : ∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) :
    (∑ t ∈ E, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      9 * C * (hi - lo + 1 + Y * Real.log (2 * Y)) * Real.log (2 * Y) ^ 2 *
        sqNorm (Finset.Icc 1 Y) a := by
  by_cases hY : Y = 0
  · simp [hY, dp, sqNorm]
  have hYone : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY)
  have hLhalf : (1 / 2 : ℝ) < Real.log (2 * (Y : ℝ)) := by
    have htwo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    apply htwo.trans_le
    apply Real.log_le_log (by norm_num)
    nlinarith
  let s := Finset.Icc 1 Y
  let b : ℕ → ℂ := fun n => a n * (Complex.I * Real.log n)
  let F : ℝ → ℂ := fun t => dp s a t
  let G : ℝ → ℂ := fun t => dp s b t
  let M : ℝ := hi - lo + 1 + Y * Real.log (2 * Y)
  let L : ℝ := Real.log (2 * (Y : ℝ))
  have hM : 0 ≤ M := by
    dsimp [M]
    have hlog : 0 ≤ Real.log (2 * (Y : ℝ)) := by linarith
    positivity
  have hS : 0 ≤ sqNorm s a := Finset.sum_nonneg fun n hn => sq_nonneg _
  have hS' : 0 ≤ sqNorm s b := Finset.sum_nonneg fun n hn => sq_nonneg _
  have hFderiv : ∀ x, HasDerivAt F (G x) x := by
    intro x
    exact dp_hasDerivAt s a x
  have hGcont : Continuous G := by
    exact dp_derivative_continuous s a
  have hsample :
      (∑ t ∈ E, ‖F t‖ ^ 2) ≤
        ∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 :=
    spaced_sampling F G hFderiv hGcont E
      (fun t ht => Set.mem_Icc.mpr (hE t ht)) hsep
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr
    (fun x => (hFderiv x).continuousAt)
  have hFc : Continuous (fun x => ‖F x‖ ^ 2) := hFcont.norm.pow 2
  have hGc : Continuous (fun x => ‖G x‖ ^ 2) := hGcont.norm.pow 2
  have hFi : IntegrableOn (fun x => 2 * ‖F x‖ ^ 2) (Set.Icc lo (hi + 1)) :=
    hFc.integrableOn_Icc.const_mul 2
  have hGi : IntegrableOn (fun x => ‖G x‖ ^ 2) (Set.Icc lo (hi + 1)) :=
    hGc.integrableOn_Icc
  have hFset :
      (∫ x in Set.Icc lo (hi + 1), ‖F x‖ ^ 2) =
        (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) := by
    calc
      _ = ∫ x in Set.Ioc lo (hi + 1), ‖F x‖ ^ 2 :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2 :=
        (intervalIntegral.integral_of_le (by linarith : lo ≤ hi + 1)).symm
  have hGset :
      (∫ x in Set.Icc lo (hi + 1), ‖G x‖ ^ 2) =
        (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) := by
    calc
      _ = ∫ x in Set.Ioc lo (hi + 1), ‖G x‖ ^ 2 :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2 :=
        (intervalIntegral.integral_of_le (by linarith : lo ≤ hi + 1)).symm
  have henergy :
      (∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2) =
        2 * (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) +
          (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) := by
    calc
      _ = 2 * (∫ x in Set.Icc lo (hi + 1), ‖F x‖ ^ 2) +
            (∫ x in Set.Icc lo (hi + 1), ‖G x‖ ^ 2) := by
        rw [MeasureTheory.integral_add hFi hGi, MeasureTheory.integral_const_mul]
      _ = _ := by rw [hFset, hGset]
  have hlen : (hi + 1 - lo) + Y * Real.log (2 * Y) = M := by
    dsimp [M]
    ring
  have hmeanF := hmean a lo (hi + 1) (by linarith)
  have hmeanG := hmean b lo (hi + 1) (by linarith)
  rw [hlen] at hmeanF hmeanG
  have hFbound :
      (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) ≤ C * M * sqNorm s a := by
    simpa [F, s] using hmeanF
  have hGbound :
      (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) ≤ C * M * sqNorm s b := by
    simpa [G, s, b] using hmeanG
  have hderivNorm : sqNorm s b ≤ L ^ 2 * sqNorm s a := by
    simpa [s, b, L] using dp_derivative_sqNorm_le Y a
  have hGbound' :
      (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) ≤ C * M * L ^ 2 * sqNorm s a := by
    calc
      _ ≤ C * M * sqNorm s b := hGbound
      _ ≤ C * M * (L ^ 2 * sqNorm s a) :=
        mul_le_mul_of_nonneg_left hderivNorm (mul_nonneg hC.le hM)
      _ = _ := by ring
  have hcombined :
      2 * (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) +
          (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) ≤
        C * M * (2 + L ^ 2) * sqNorm s a := by
    calc
      _ ≤ 2 * (C * M * sqNorm s a) + C * M * L ^ 2 * sqNorm s a :=
        add_le_add (mul_le_mul_of_nonneg_left hFbound (by norm_num)) hGbound'
      _ = _ := by ring
  have hLsq : (1 / 2 : ℝ) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hLhalf.le 2
  have hfactor : 2 + L ^ 2 ≤ 9 * L ^ 2 := by nlinarith [hLsq]
  have hscale : C * M * (2 + L ^ 2) * sqNorm s a ≤
      9 * C * M * L ^ 2 * sqNorm s a := by
    calc
      _ ≤ (C * M * (9 * L ^ 2)) * sqNorm s a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfactor (mul_nonneg hC.le hM)) hS
      _ = _ := by ring
  calc
    (∑ t ∈ E, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) = ∑ t ∈ E, ‖F t‖ ^ 2 := by
      simp [F, s]
    _ ≤ ∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 := hsample
    _ = 2 * (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) +
          (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) := henergy
    _ ≤ C * M * (2 + L ^ 2) * sqNorm s a := hcombined
    _ ≤ 9 * C * M * L ^ 2 * sqNorm s a := hscale
    _ = 9 * C * (hi - lo + 1 + Y * Real.log (2 * Y)) *
          Real.log (2 * Y) ^ 2 * sqNorm (Finset.Icc 1 Y) a := by
      simp [M, L, s]


lemma continuous_mean_square_bound (Y : ℕ) (a : ℕ → ℂ) (lo hi : ℝ)
    (hlohi : lo ≤ hi) :
    (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      16 * Real.exp 1 * (hi - lo + Y * Real.log (2 * Y)) *
        sqNorm (Finset.Icc 1 Y) a :=
  continuous_of_symmetric_mean Y a lo hi hlohi
    (fun b T hT => symmetric_mean_square Y b hT)

/-- The uniform continuous and separated-point Dirichlet-polynomial mean
square estimates from Lemma 1.4 of the paper. -/
theorem meanSquares : MeanSquares := by
  let C : ℝ := 16 * Real.exp 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨9 * C, by positivity, ?_⟩
  intro Y a lo hi hlohi
  constructor
  · have hcont := continuous_mean_square_bound Y a lo hi hlohi
    have hlog : 0 ≤ Real.log (2 * Y) := by
      by_cases hY : Y = 0
      · simp [hY]
      · linarith [half_lt_log_two_mul_nat hY]
    have hS : 0 ≤ sqNorm (Finset.Icc 1 Y) a :=
      Finset.sum_nonneg fun n hn => sq_nonneg _
    have hFactor : C ≤ 9 * C := by nlinarith
    have hscale : C * (hi - lo + Y * Real.log (2 * Y)) *
          sqNorm (Finset.Icc 1 Y) a ≤
        9 * C * (hi - lo + Y * Real.log (2 * Y)) *
          sqNorm (Finset.Icc 1 Y) a := by
      have hCX : C * (hi - lo + Y * Real.log (2 * Y)) ≤
          9 * C * (hi - lo + Y * Real.log (2 * Y)) :=
        mul_le_mul_of_nonneg_right hFactor (by positivity)
      exact mul_le_mul_of_nonneg_right hCX hS
    exact hcont.trans hscale
  · intro E hE hsep
    exact discrete_of_interval_mean C hC Y a
      (fun b left right hleft => continuous_mean_square_bound Y b left right hleft)
      lo hi hlohi E hE hsep

theorem blueprint_meanSquares : Erdos821.Blueprint.MeanSquares := by exact meanSquares

end

end Erdos821.Classical

end

-- Source module Erdos821.Classical.FourierSeparation
section
open MeasureTheory Filter
open scoped FourierTransform SchwartzMap ContDiff

namespace Erdos821.Classical

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The logarithmic parameter used in the analytic blueprint. -/
def L (x : ℝ) : ℝ := Real.log x

/-- The additive character used in the analytic blueprint. -/
def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

/-- Fourier separation contract copied from the architect's blueprint. -/
def FourierSeparation : Prop :=
  ∀ b : ℕ, ∀ C R : ℝ, 0 < C → 0 < R → ∀ bounds : ℕ → ℝ,
    (∀ j, 0 ≤ bounds j) → ∃ C' K : ℝ, C < C' ∧ 0 < K ∧
      ∀ A : ℝ, 0 < A → ∃ KA : ℝ, 0 < KA ∧
      ∀ᶠ x : ℝ in atTop, ∀ F : (Fin b → ℝ) → ℂ,
        ContDiff ℝ ∞ F → Function.support F ⊆ Metric.closedBall 0 R →
        (∀ j y, ‖iteratedFDeriv ℝ j F y‖ ≤ bounds j * L x ^ (C * (j + 1))) →
        ∃ a : (Fin b → ℝ) → ℂ,
          Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ L x ^ K ∧
          (∀ y, F y = ∫ ξ, a ξ * e (∑ i, ξ i * y i)) ∧
          (∫ ξ in {ξ : Fin b → ℝ | L x ^ C' < ‖ξ‖}, ‖a ξ‖) ≤ KA * L x ^ (-A)

private lemma fourier_weighted_pointwise {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (φ : 𝓢(V, ℂ)) (m : ℕ) (ξ : V) :
    ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ ≤
      (2 : ℝ) ^ m *
        ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
          ∫ v : V, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (φ : V → ℂ) v‖ := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (φ.smooth ⊤)
    (fun k j _ _ => φ.integrable_pow_mul_iteratedFDeriv volume k j)
    (k := 0) (n := m) (by simp) (by simp) ξ
  simpa [norm_iteratedFDeriv_zero, ← SchwartzMap.fourier_coe] using h

private lemma integral_derivative_on_ball_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (φ : 𝓢(V, ℂ)) (S B : ℝ) (j : ℕ)
    (hSupport : tsupport (φ : V → ℂ) ⊆ Metric.closedBall 0 S)
    (_hB : 0 ≤ B)
    (hDeriv : ∀ v, ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ ≤ B) :
    (∫ v : V, ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖) ≤
      (volume (Metric.closedBall (0 : V) S)).toReal * B := by
  have hi : Integrable (fun v : V => ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖) := by
    simpa using φ.integrable_pow_mul_iteratedFDeriv volume 0 j
  have he : (∫ v in Metric.closedBall (0 : V) S,
      ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖) =
      ∫ v : V, ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    have hv' : v ∉ Function.support (iteratedFDeriv ℝ j (φ : V → ℂ)) := by
      intro h
      exact hv (hSupport ((support_iteratedFDeriv_subset j) h))
    simpa only [Function.mem_support, not_not, norm_eq_zero] using hv'
  rw [← he]
  calc
    _ ≤ ∫ _v in Metric.closedBall (0 : V) S, B :=
      integral_mono hi.integrableOn
        (integrableOn_const measure_closedBall_lt_top.ne) hDeriv
    _ = (volume (Metric.closedBall (0 : V) S)).toReal * B := by
      simp [measureReal_def]

private lemma fourier_weighted_pointwise_of_deriv
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (φ : 𝓢(V, ℂ)) (S : ℝ) (hSupport : tsupport (φ : V → ℂ) ⊆ Metric.closedBall 0 S)
    (D : ℕ → ℝ) (hDnonneg : ∀ j, 0 ≤ D j)
    (hD : ∀ j v, ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ ≤ D j) (m : ℕ) :
    ∀ ξ : V, ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ ≤
      (2 : ℝ) ^ m * (m + 1 : ℝ) *
        (volume (Metric.closedBall (0 : V) S)).toReal *
          ∑ j ∈ Finset.range (m + 1), D j := by
  intro ξ
  have hpoint := fourier_weighted_pointwise φ m ξ
  have hDsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (m + 1), D j := by
    apply Finset.sum_nonneg
    intro j hj
    exact hDnonneg j
  have hsum :
      (∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
        ∫ v : V, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (φ : V → ℂ) v‖) ≤
      (m + 1 : ℝ) * (volume (Metric.closedBall (0 : V) S)).toReal *
        ∑ j ∈ Finset.range (m + 1), D j := by
    calc
      _ ≤ ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
          (volume (Metric.closedBall (0 : V) S)).toReal * D p.2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_product.mp hp
        have hp₁ : p.1 = 0 := by
          have h := Finset.mem_range.mp hp'.1
          omega
        have hp₂ : p.2 ∈ Finset.range (m + 1) := hp'.2
        rw [hp₁]
        simp only [pow_zero, one_mul]
        exact integral_derivative_on_ball_le φ S (D p.2) p.2 hSupport
          (hDnonneg p.2) (hD p.2)
      _ ≤ ∑ _p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
          (volume (Metric.closedBall (0 : V) S)).toReal *
            (∑ j ∈ Finset.range (m + 1), D j) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_product.mp hp
        have hp₂ : p.2 ∈ Finset.range (m + 1) := hp'.2
        have hsingle : D p.2 ≤ ∑ j ∈ Finset.range (m + 1), D j :=
          Finset.single_le_sum (fun j hj => hDnonneg j) hp₂
        gcongr
      _ = (m + 1 : ℝ) * (volume (Metric.closedBall (0 : V) S)).toReal *
          ∑ j ∈ Finset.range (m + 1), D j := by
        simp [mul_assoc]
  calc
    _ ≤ (2 : ℝ) ^ m *
        (∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
          ∫ v : V, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (φ : V → ℂ) v‖) := hpoint
    _ ≤ (2 : ℝ) ^ m * ((m + 1 : ℝ) *
        (volume (Metric.closedBall (0 : V) S)).toReal *
        ∑ j ∈ Finset.range (m + 1), D j) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

private lemma fourier_moment_integral_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (φ : 𝓢(V, ℂ)) (q m : ℕ) (hq : Module.finrank ℝ V < q)
    (B₀ Bmq : ℝ)
    (h₀ : ∀ ξ : V, ‖𝓕 φ ξ‖ ≤ B₀)
    (hmq : ∀ ξ : V, ‖ξ‖ ^ (m + q) * ‖𝓕 φ ξ‖ ≤ Bmq) :
    (∫ ξ : V, ‖ξ‖ ^ m * ‖𝓕 φ ξ‖) ≤
      (2 : ℝ) ^ q * (B₀ + Bmq) *
        ∫ ξ : V, (1 + ‖ξ‖) ^ (-(q : ℝ)) := by
  have hweight : Integrable (fun ξ : V => (1 + ‖ξ‖) ^ (-(q : ℝ))) := by
    apply integrable_one_add_norm
    exact_mod_cast hq
  have hfourier : Integrable (fun ξ : V => ‖ξ‖ ^ m * ‖𝓕 φ ξ‖) := by
    simpa only [SchwartzMap.fourier_coe] using (𝓕 φ).integrable_pow_mul volume m
  calc
    _ ≤ ∫ ξ : V, (2 : ℝ) ^ q * (B₀ + Bmq) * (1 + ‖ξ‖) ^ (-(q : ℝ)) := by
      apply integral_mono hfourier (hweight.const_mul ((2 : ℝ) ^ q * (B₀ + Bmq)))
      intro ξ
      exact pow_mul_le_of_le_of_pow_mul_le (norm_nonneg ξ) (norm_nonneg _)
        (h₀ ξ) (hmq ξ)
    _ = (2 : ℝ) ^ q * (B₀ + Bmq) *
        ∫ ξ : V, (1 + ‖ξ‖) ^ (-(q : ℝ)) := by
      rw [integral_const_mul]

private lemma coordinate_norm_le_euclidean (b : ℕ) (ξ : Fin b → ℝ) :
    ‖ξ‖ ≤ ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin b))‖ := by
  change ((Finset.univ.sup (fun i : Fin b => ‖ξ i‖₊) : NNReal) : ℝ) ≤
    ((‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin b))‖₊ : NNReal) : ℝ)
  rw [NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i hi
  exact_mod_cast PiLp.norm_apply_le (WithLp.toLp 2 ξ) i

private lemma inner_toLp_coord (b : ℕ) (ξ y : Fin b → ℝ) :
    inner ℝ (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin b)) (WithLp.toLp 2 y) =
      ∑ i, ξ i * y i := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, mul_comm]

private lemma tail_integral_le_moment
    {P V : Type*} [NormedAddCommGroup P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup V]
    {μ : Measure P} {a : P → ℂ} {toV : P → V} (ha : Integrable a μ)
    (m : ℕ) (T : ℝ) (hT : 0 < T)
    (hcoord : ∀ ξ, ‖ξ‖ ≤ ‖toV ξ‖)
    (hmom : Integrable (fun ξ => ‖toV ξ‖ ^ m * ‖a ξ‖) μ) :
    (∫ ξ in {ξ : P | T < ‖ξ‖}, ‖a ξ‖ ∂μ) ≤
      (T ^ m)⁻¹ * ∫ ξ, ‖toV ξ‖ ^ m * ‖a ξ‖ ∂μ := by
  let s : Set P := {ξ : P | T < ‖ξ‖}
  have hs : MeasurableSet s := by
    exact measurableSet_lt measurable_const (continuous_norm.measurable)
  have hInv : 0 ≤ (T ^ m)⁻¹ := (inv_nonneg.mpr (pow_nonneg hT.le _))
  have hpoint :
      (fun ξ => ‖a ξ‖) ≤ᵐ[μ.restrict s]
        fun ξ => (T ^ m)⁻¹ * (‖toV ξ‖ ^ m * ‖a ξ‖) := by
    filter_upwards [ae_restrict_mem hs] with ξ hξ
    have hnorm : T ≤ ‖toV ξ‖ := (hξ.trans_le (hcoord ξ)).le
    have hp : T ^ m ≤ ‖toV ξ‖ ^ m := pow_le_pow_left₀ hT.le hnorm m
    have hm : (T ^ m) * ‖a ξ‖ ≤ ‖toV ξ‖ ^ m * ‖a ξ‖ :=
      mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    have hm' : ‖a ξ‖ * T ^ m ≤ ‖toV ξ‖ ^ m * ‖a ξ‖ := by
      simpa [mul_comm] using hm
    have hd : ‖a ξ‖ ≤ (‖toV ξ‖ ^ m * ‖a ξ‖) / (T ^ m) :=
      (le_div_iff₀ (pow_pos hT m)).2 hm'
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hd
  calc
    _ ≤ ∫ ξ in s, (T ^ m)⁻¹ * (‖toV ξ‖ ^ m * ‖a ξ‖) ∂μ := by
      simpa only [s] using
        integral_mono_ae ha.norm.restrict (hmom.const_mul (T ^ m)⁻¹).restrict hpoint
    _ ≤ ∫ ξ, (T ^ m)⁻¹ * (‖toV ξ‖ ^ m * ‖a ξ‖) ∂μ := by
      refine setIntegral_le_integral (s := s) (hmom.const_mul (T ^ m)⁻¹) ?_
      filter_upwards with ξ
      exact mul_nonneg hInv (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    _ = (T ^ m)⁻¹ * ∫ ξ, ‖toV ξ‖ ^ m * ‖a ξ‖ ∂μ := by
      rw [integral_const_mul]

theorem lem_fourier_separation : FourierSeparation := by
  intro b C R hC hR bounds hBounds
  let V := EuclideanSpace ℝ (Fin b)
  let c : V ≃L[ℝ] (Fin b → ℝ) := EuclideanSpace.equiv (Fin b) ℝ
  let cNorm : ℝ := ‖(c : V →L[ℝ] (Fin b → ℝ))‖
  let S : ℝ := R * (‖(c.symm : (Fin b → ℝ) →L[ℝ] V)‖ + 1)
  let q : ℕ := b + 1
  let vol : ℝ := (volume (Metric.closedBall (0 : V) S)).toReal
  let W : ℝ := ∫ ξ : V, (1 + ‖ξ‖) ^ (-(q : ℝ))
  let H (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1), bounds j * cNorm ^ j
  let B (n : ℕ) : ℝ := (2 : ℝ) ^ n * (n + 1 : ℝ) * vol * H n
  let M (n : ℕ) : ℝ := (2 : ℝ) ^ q * W * (B 0 + B (n + q))
  let K : ℝ := C * ((q : ℝ) + 1) + 1
  have hqfin : Module.finrank ℝ V < q := by
    simp [V, q]
  have hWint : Integrable (fun ξ : V => (1 + ‖ξ‖) ^ (-(q : ℝ))) := by
    apply integrable_one_add_norm
    exact_mod_cast hqfin
  have hWnonneg : 0 ≤ W := by
    exact integral_nonneg (fun ξ => by positivity)
  have hvol : 0 ≤ vol := by
    exact ENNReal.toReal_nonneg
  have hS : 0 < S := by
    dsimp [S]
    positivity
  have hHnonneg (n : ℕ) : 0 ≤ H n := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hBounds j) (pow_nonneg (norm_nonneg _) _)
  have hBnonneg (n : ℕ) : 0 ≤ B n := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hvol)
      (hHnonneg n)
  have hMnonneg (n : ℕ) : 0 ≤ M n := by
    dsimp [M]
    exact mul_nonneg (mul_nonneg (by positivity) hWnonneg)
      (add_nonneg (hBnonneg 0) (hBnonneg (n + q)))
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hlarge : ∀ᶠ x : ℝ in atTop, max (M 0 + 1) 1 ≤ L x := by
    apply Filter.eventually_atTop.2
    refine ⟨Real.exp (max (M 0 + 1) 1), ?_⟩
    intro x hx
    dsimp [L]
    calc
      max (M 0 + 1) 1 = Real.log (Real.exp (max (M 0 + 1) 1)) := by rw [Real.log_exp]
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx
  refine ⟨C + 1, K, by linarith, hK, ?_⟩
  intro A hA
  have hdelta : 0 < (C + 1) - C := by norm_num
  obtain ⟨m, hmratio⟩ := exists_nat_gt ((A + C * ((q : ℝ) + 1)) / ((C + 1) - C))
  have hmprod : A + C * ((q : ℝ) + 1) < (m : ℝ) * ((C + 1) - C) := by
    exact (div_lt_iff₀ hdelta).mp hmratio
  have hmcast : ((m + q + 1 : ℕ) : ℝ) = (m : ℝ) + (q : ℝ) + 1 := by norm_cast
  have hExp : C * ((m + q + 1 : ℕ) : ℝ) - (C + 1) * (m : ℝ) ≤ -A := by
    rw [hmcast]
    have heq : C * ((m : ℝ) + (q : ℝ) + 1) - (C + 1) * (m : ℝ) =
        C * ((q : ℝ) + 1) - ((C + 1) - C) * (m : ℝ) := by ring
    rw [heq]
    nlinarith
  let KA : ℝ := M m + 1
  have hKA : 0 < KA := by
    dsimp [KA]
    linarith [hMnonneg m]
  refine ⟨KA, hKA, ?_⟩
  filter_upwards [hlarge] with x hxlarge
  have hL : 1 ≤ L x := le_trans (le_max_right (M 0 + 1) 1) hxlarge
  have hMassThreshold : M 0 + 1 ≤ L x := le_trans (le_max_left (M 0 + 1) 1) hxlarge
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  intro F hF hFSupp hFDeriv
  let G : V → ℂ := fun v => F (c v)
  have hGcont : ContDiff ℝ ∞ G := by
    simpa [G, Function.comp_def] using
      hF.comp_continuousLinearMap (g := (c : V →L[ℝ] (Fin b → ℝ)))
  have hGsup : Function.support G ⊆ Metric.closedBall (0 : V) S := by
    intro v hv
    have hFne : F (c v) ≠ 0 := by
      change G v ≠ 0 at hv
      simpa [G] using hv
    have hFmem : c v ∈ Function.support F := by
      simpa only [Function.mem_support] using hFne
    have hFball := hFSupp hFmem
    have hFnorm : ‖c v‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hFball
    have hvnorm : ‖v‖ ≤ ‖(c.symm : (Fin b → ℝ) →L[ℝ] V)‖ * ‖c v‖ := by
      calc
        ‖v‖ = ‖c.symm (c v)‖ := by rw [c.symm_apply_apply]
        _ ≤ ‖(c.symm : (Fin b → ℝ) →L[ℝ] V)‖ * ‖c v‖ :=
          (c.symm : (Fin b → ℝ) →L[ℝ] V).le_opNorm (c v)
    have hbound : ‖v‖ ≤ ‖(c.symm : (Fin b → ℝ) →L[ℝ] V)‖ * R :=
      le_trans hvnorm (mul_le_mul_of_nonneg_left hFnorm (norm_nonneg _))
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    dsimp [S]
    nlinarith [norm_nonneg (c.symm : (Fin b → ℝ) →L[ℝ] V), hR]
  have hGcompact : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) S) hGsup
  have hGts : tsupport G ⊆ Metric.closedBall (0 : V) S := by
    change closure (Function.support G) ⊆ Metric.closedBall (0 : V) S
    exact closure_minimal hGsup Metric.isClosed_closedBall
  let φ : 𝓢(V, ℂ) := hGcompact.toSchwartzMap (hGcont.of_le (by simp))
  let φhat : 𝓢(V, ℂ) := 𝓕 φ
  have hφts : tsupport (φ : V → ℂ) ⊆ Metric.closedBall (0 : V) S := by
    change tsupport G ⊆ Metric.closedBall (0 : V) S
    exact hGts
  let D (j : ℕ) : ℝ := bounds j * (L x) ^ (C * ((j : ℝ) + 1)) * cNorm ^ j
  have hDnonneg (j : ℕ) : 0 ≤ D j := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg (hBounds j) (Real.rpow_nonneg (le_trans zero_le_one hL) _))
      (pow_nonneg (norm_nonneg _) _)
  have hDφ (j : ℕ) (v : V) :
      ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ ≤ D j := by
    have hcomp : iteratedFDeriv ℝ j G v =
        (iteratedFDeriv ℝ j F (c v)).compContinuousLinearMap
          (fun _ : Fin j => (c : V →L[ℝ] (Fin b → ℝ))) := by
      simpa [G, Function.comp_def, ContinuousLinearEquiv.coe_coe] using
        (c : V →L[ℝ] (Fin b → ℝ)).iteratedFDeriv_comp_right
          (n := ∞) hF v (by simp)
    calc
      ‖iteratedFDeriv ℝ j (φ : V → ℂ) v‖ =
          ‖(iteratedFDeriv ℝ j F (c v)).compContinuousLinearMap
            (fun _ : Fin j => (c : V →L[ℝ] (Fin b → ℝ)))‖ := by
              change ‖iteratedFDeriv ℝ j G v‖ = _
              rw [hcomp]
      _ ≤ ‖iteratedFDeriv ℝ j F (c v)‖ *
          ∏ _ : Fin j, ‖(c : V →L[ℝ] (Fin b → ℝ))‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ j F (c v)‖ * cNorm ^ j := by simp [cNorm]
      _ ≤ (bounds j * (L x) ^ (C * ((j : ℝ) + 1))) * cNorm ^ j :=
        mul_le_mul_of_nonneg_right (hFDeriv j (c v)) (pow_nonneg (norm_nonneg _) _)
      _ = D j := rfl
  have hsumD (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), D j) ≤ H n * (L x) ^ (C * ((n : ℝ) + 1)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1),
          (bounds j * cNorm ^ j) * (L x) ^ (C * ((n : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjle : j ≤ n := by
          have hh := Finset.mem_range.mp hj
          omega
        have hexp : C * ((j : ℝ) + 1) ≤ C * ((n : ℝ) + 1) := by
          gcongr
        have hpow := Real.rpow_le_rpow_of_exponent_le hL hexp
        calc
          D j = (bounds j * cNorm ^ j) * (L x) ^ (C * ((j : ℝ) + 1)) := by
            dsimp [D]
            ring
          _ ≤ (bounds j * cNorm ^ j) * (L x) ^ (C * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (hBounds j) (pow_nonneg (norm_nonneg _) _))
      _ = H n * (L x) ^ (C * ((n : ℝ) + 1)) := by
        dsimp [H]
        rw [Finset.sum_mul]
  have hpoint (n : ℕ) (ξ : V) :
      ‖ξ‖ ^ n * ‖𝓕 φ ξ‖ ≤ B n * (L x) ^ (C * ((n : ℝ) + 1)) := by
    have hbase := fourier_weighted_pointwise_of_deriv φ S hφts D hDnonneg hDφ n ξ
    calc
      _ ≤ (2 : ℝ) ^ n * (n + 1 : ℝ) * vol *
          ∑ j ∈ Finset.range (n + 1), D j := hbase
      _ ≤ (2 : ℝ) ^ n * (n + 1 : ℝ) * vol *
          (H n * (L x) ^ (C * ((n : ℝ) + 1))) := by
        exact mul_le_mul_of_nonneg_left (hsumD n)
          (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hvol)
      _ = B n * (L x) ^ (C * ((n : ℝ) + 1)) := by
        dsimp [B]
        ring
  have hmoment (n : ℕ) :
      (∫ ξ : V, ‖ξ‖ ^ n * ‖𝓕 φ ξ‖) ≤
        M n * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
    have h0 (ξ : V) : ‖𝓕 φ ξ‖ ≤ B 0 * (L x) ^ C := by
      have hh := hpoint 0 ξ
      simpa using hh
    have hmq (ξ : V) :
        ‖ξ‖ ^ (n + q) * ‖𝓕 φ ξ‖ ≤
          B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
      simpa [Nat.cast_add] using hpoint (n + q) ξ
    have hbase := fourier_moment_integral_bound φ q n hqfin
      (B 0 * (L x) ^ C)
      (B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1))) h0 hmq
    have hexp : C ≤ C * ((n + q : ℝ) + 1) := by
      have hnq : 0 ≤ (n + q : ℝ) := by positivity
      have hone : (1 : ℝ) ≤ (n + q : ℝ) + 1 := by linarith
      nlinarith [hC, hone]
    have hpow : (L x) ^ C ≤ (L x) ^ (C * ((n + q : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hL hexp
    have hsum :
        B 0 * (L x) ^ C + B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1)) ≤
          (B 0 + B (n + q)) * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
      calc
        _ ≤ B 0 * (L x) ^ (C * ((n + q : ℝ) + 1)) +
            B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
          exact add_le_add_left (mul_le_mul_of_nonneg_left hpow (hBnonneg 0)) _
        _ = _ := by ring
    calc
      _ ≤ (2 : ℝ) ^ q *
          (B 0 * (L x) ^ C +
            B (n + q) * (L x) ^ (C * ((n + q : ℝ) + 1))) * W := by
        simpa [W] using hbase
      _ ≤ (2 : ℝ) ^ q *
          ((B 0 + B (n + q)) * (L x) ^ (C * ((n + q : ℝ) + 1))) * W := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum (by positivity)) hWnonneg
      _ = M n * (L x) ^ (C * ((n + q : ℝ) + 1)) := by
        dsimp [M]
        ring
  let toV : (Fin b → ℝ) → V := fun ξ => WithLp.toLp 2 ξ
  have hmp : MeasurePreserving toV volume (volume : Measure V) := by
    simpa [toV, V] using (PiLp.volume_preserving_toLp (Fin b))
  have hme : MeasurableEmbedding toV := by
    change MeasurableEmbedding
      (WithLp.toLp 2 : (Fin b → ℝ) → WithLp 2 (Fin b → ℝ))
    exact (MeasurableEquiv.toLp 2 (Fin b → ℝ)).measurableEmbedding
  have hmassEuclid :
      (∫ ξ : V, ‖φhat ξ‖) ≤ M 0 * (L x) ^ (C * ((q : ℝ) + 1)) := by
    have hh := hmoment 0
    simpa [φhat] using hh
  let a : (Fin b → ℝ) → ℂ := fun ξ => φhat (toV ξ)
  have ha : Integrable a volume := by
    change Integrable (fun ξ => φhat (toV ξ)) volume
    have hFT : Integrable (φhat : V → ℂ) volume := φhat.integrable
    exact hmp.integrable_comp_of_integrable hFT
  have hmassEq :
      (∫ ξ : Fin b → ℝ, ‖a ξ‖) = ∫ ξ : V, ‖φhat ξ‖ := by
    calc
      _ = ∫ ξ : Fin b → ℝ, (fun v : V => ‖φhat v‖) (toV ξ) := by
        apply integral_congr_ae
        filter_upwards with ξ
        simp [a]
      _ = _ := hmp.integral_comp hme (fun v : V => ‖φhat v‖)
  have hmass : (∫ ξ : Fin b → ℝ, ‖a ξ‖) ≤ (L x) ^ K := by
    rw [hmassEq]
    have hMle : M 0 ≤ L x := by linarith [hMassThreshold]
    calc
      _ ≤ M 0 * (L x) ^ (C * ((q : ℝ) + 1)) := hmassEuclid
      _ ≤ (L x) * (L x) ^ (C * ((q : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hMle
          (Real.rpow_nonneg (le_trans zero_le_one hL) _)
      _ = (L x) ^ K := by
        dsimp [K]
        calc
          _ = (L x) ^ (C * ((q : ℝ) + 1)) * (L x) := by ring
          _ = (L x) ^ (C * ((q : ℝ) + 1) + 1) := by
            calc
              _ = (L x) ^ (C * ((q : ℝ) + 1)) * (L x) ^ (1 : ℝ) := by simp
              _ = _ := (Real.rpow_add hLpos (C * ((q : ℝ) + 1)) 1).symm
  have hmomRawInt (n : ℕ) :
      Integrable (fun ξ : Fin b → ℝ => ‖toV ξ‖ ^ n * ‖a ξ‖) volume := by
    change Integrable
      (fun ξ => ‖toV ξ‖ ^ n * ‖φhat (toV ξ)‖) volume
    exact hmp.integrable_comp_of_integrable (φhat.integrable_pow_mul volume n)
  have hmomEq (n : ℕ) :
      (∫ ξ : Fin b → ℝ, ‖toV ξ‖ ^ n * ‖a ξ‖) =
        ∫ ξ : V, ‖ξ‖ ^ n * ‖φhat ξ‖ := by
    calc
      _ = ∫ ξ : Fin b → ℝ,
          (fun v : V => ‖v‖ ^ n * ‖φhat v‖) (toV ξ) := by
        apply integral_congr_ae
        filter_upwards with ξ
        simp [a]
      _ = _ := hmp.integral_comp hme
        (fun ξ : V => ‖ξ‖ ^ n * ‖φhat ξ‖)
  have htail :
      (∫ ξ in {ξ : Fin b → ℝ | (L x) ^ (C + 1) < ‖ξ‖}, ‖a ξ‖) ≤
        (((L x) ^ (C + 1)) ^ m)⁻¹ * (M m *
          (L x) ^ (C * ((m + q : ℝ) + 1))) := by
    have htail0 := tail_integral_le_moment ha m ((L x) ^ (C + 1))
      (Real.rpow_pos_of_pos hLpos _) (by
        intro ξ
        simpa [toV] using coordinate_norm_le_euclidean b ξ)
      (hmomRawInt m)
    rw [hmomEq m] at htail0
    calc
      _ ≤ (((L x) ^ (C + 1)) ^ m)⁻¹ *
          ∫ ξ : V, ‖ξ‖ ^ m * ‖𝓕 φ ξ‖ := htail0
      _ ≤ (((L x) ^ (C + 1)) ^ m)⁻¹ *
          (M m * (L x) ^ (C * ((m + q : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (by simpa [φhat] using hmoment m)
          (inv_nonneg.mpr (pow_nonneg
            (Real.rpow_nonneg (le_trans zero_le_one hL) _) _))
  have hcutPow : ((L x) ^ (C + 1)) ^ m = (L x) ^ ((C + 1) * (m : ℝ)) := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (le_trans zero_le_one hL) (C + 1) (m : ℝ)]
  have hcutInv : (((L x) ^ (C + 1)) ^ m)⁻¹ =
      (L x) ^ (-((C + 1) * (m : ℝ))) := by
    rw [hcutPow, ← Real.rpow_neg (le_trans zero_le_one hL)]
  have hExp' : C * ((m + q : ℝ) + 1) - (C + 1) * (m : ℝ) ≤ -A := by
    have hcast : (m + q : ℝ) + 1 = ((m + q + 1 : ℕ) : ℝ) := by norm_cast
    rw [hcast]
    exact hExp
  have htailFinal :
      (∫ ξ in {ξ : Fin b → ℝ | (L x) ^ (C + 1) < ‖ξ‖}, ‖a ξ‖) ≤
        KA * (L x) ^ (-A) := by
    calc
      _ ≤ M m * (L x) ^ (C * ((m + q : ℝ) + 1) - (C + 1) * (m : ℝ)) := by
        calc
          _ ≤ (((L x) ^ (C + 1)) ^ m)⁻¹ *
              (M m * (L x) ^ (C * ((m + q : ℝ) + 1))) := htail
          _ = M m * (L x) ^ (C * ((m + q : ℝ) + 1) - (C + 1) * (m : ℝ)) := by
            rw [hcutInv]
            calc
              _ = M m * ((L x) ^ (-((C + 1) * (m : ℝ))) *
                  (L x) ^ (C * ((m + q : ℝ) + 1))) := by ring
              _ = M m * (L x) ^ (-((C + 1) * (m : ℝ)) +
                  C * ((m + q : ℝ) + 1)) := by
                rw [← Real.rpow_add hLpos]
              _ = _ := by
                congr 2
                ring
      _ ≤ KA * (L x) ^ (-A) := by
        calc
          _ ≤ KA * (L x) ^ (C * ((m + q : ℝ) + 1) - (C + 1) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp [KA]; linarith)
              (Real.rpow_nonneg (le_trans zero_le_one hL) _)
          _ ≤ KA * (L x) ^ (-A) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExp') hKA.le
  refine ⟨a, ha, hmass, ?_, htailFinal⟩
  intro y
  have hinv : (𝓕⁻ (𝓕 φ : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) = φ :=
    FourierTransform.fourierInv_fourier_eq φ
  have hEval := congrArg (fun f : 𝓢(V, ℂ) => f (toV y)) hinv
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul] at hEval
  have hIntegral :
      (∫ ξ : Fin b → ℝ, a ξ * e (∑ i, ξ i * y i)) =
        ∫ v : V, (𝓕 φ v) * Complex.exp
          (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I) := by
    calc
      _ = ∫ ξ : Fin b → ℝ,
          (fun v : V => (𝓕 φ v) * Complex.exp
            (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I)) (toV ξ) := by
        apply integral_congr_ae
        filter_upwards with ξ
        have hinner : inner ℝ (toV ξ) (toV y) = ∑ i, ξ i * y i := by
          simpa [toV] using inner_toLp_coord b ξ y
        simp [a, φhat, e, hinner, mul_comm]
      _ = _ := hmp.integral_comp hme
        (fun v : V => φhat v * Complex.exp
          (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I))
  calc
    F y = (φ : V → ℂ) (toV y) := by
      change F y = G (toV y)
      change F y = F (c (toV y))
      have hctoy : c (toV y) = y := by
        change WithLp.ofLp (WithLp.toLp 2 y) = y
        rfl
      rw [hctoy]
    _ = ∫ v : V, (𝓕 φ v) * Complex.exp
          (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I) := by
      calc
        _ = ∫ v : V, Complex.exp
              (↑(2 * Real.pi * inner ℝ v (toV y)) * Complex.I) * (𝓕 φ v) := hEval.symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with v
          ring
    _ = ∫ ξ : Fin b → ℝ, a ξ * e (∑ i, ξ i * y i) := hIntegral.symm

theorem blueprint_lem_fourier_separation : Erdos821.Blueprint.FourierSeparation := by
  exact lem_fourier_separation

end

end Erdos821.Classical

end

-- Source module Erdos821.Classical.DerivativeTests
section
/-!
# Elementary derivative tests for exponential sums

This file copies the architect's interface while its Blueprint module is being
merged.  The estimates below use the corresponding discrete proofs in OAI and
translate their natural-indexed sums to the integer interval in the contract.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.Classical.Deriv

/-- The additive character `e(t) = exp(2πit)`. -/
def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

/-- The two classical derivative tests, with constants uniform in the interval. -/
def DerivativeTests : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ (lo hi lam : ℝ) (j : ℤ) (f : ℝ → ℝ),
    lo ≤ hi → 0 < lam → lam ≤ 1 / 2 → DifferentiableOn ℝ f (Set.Icc lo hi) →
    (MonotoneOn (deriv f) (Set.Icc lo hi) ∨ AntitoneOn (deriv f) (Set.Icc lo hi)) →
    (∀ y ∈ Set.Icc lo hi, j + lam ≤ deriv f y ∧ deriv f y ≤ j + 1 - lam) →
    ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, e (f n)‖ ≤ K / lam) ∧
  (∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ (lo hi lam : ℝ) (f : ℝ → ℝ),
    lo ≤ hi → 0 < lam → ContDiffOn ℝ 2 f (Set.Icc lo hi) →
    (∀ y ∈ Set.Icc lo hi, lam ≤ |iteratedDeriv 2 f y| ∧
      |iteratedDeriv 2 f y| ≤ C * lam) →
    ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, e (f n)‖ ≤
      K * ((hi - lo + 1) * Real.sqrt lam + (Real.sqrt lam)⁻¹))

private lemma e_eq_phase (t : ℝ) :
    e t = OAI.Problem337.ExponentialSum.phase t := by
  unfold e OAI.Problem337.ExponentialSum.phase
  congr 1
  push_cast
  ring

private lemma slope_on_unit_interval (f : ℝ → ℝ) (lo hi x : ℝ)
    (hf : DifferentiableOn ℝ f (Set.Icc lo hi)) (hlo : lo ≤ x) (hhi : x + 1 ≤ hi) :
    ∃ c ∈ Set.Ioo x (x + 1), deriv f c = f (x + 1) - f x := by
  have hsub : Set.Icc x (x + 1) ⊆ Set.Icc lo hi := by
    intro y hy
    exact ⟨hlo.trans hy.1, hy.2.trans hhi⟩
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope f (by linarith)
    (hf.continuousOn.mono hsub) (hf.mono (Set.Ioo_subset_Icc_self.trans hsub))
  refine ⟨c, hc, ?_⟩
  rw [hderiv]
  have hx : (x + 1) - x = (1 : ℝ) := by ring
  rw [hx, div_one]

private lemma expSum_int_Icc_eq_range (a b : ℤ) (N : ℕ)
    (hN : (b + 1 - a).toNat = N) (z : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc a b, z n) =
      ∑ i ∈ Finset.range N, z (a + (i : ℤ)) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map, hN]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply]

private lemma sqrt_plus_inv_sqrt_ge_two {lam : ℝ} (hlam : 0 < lam) :
    2 ≤ Real.sqrt lam + 1 / Real.sqrt lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hprod : Real.sqrt lam * (1 / Real.sqrt lam) = 1 := by field_simp
  have hsq : 0 ≤ (Real.sqrt lam - 1) ^ 2 := sq_nonneg _
  nlinarith

theorem kusmin_landau_part :
    (∃ K : ℝ, 0 < K ∧ ∀ (lo hi lam : ℝ) (j : ℤ) (f : ℝ → ℝ),
      lo ≤ hi → 0 < lam → lam ≤ 1 / 2 → DifferentiableOn ℝ f (Set.Icc lo hi) →
      (MonotoneOn (deriv f) (Set.Icc lo hi) ∨ AntitoneOn (deriv f) (Set.Icc lo hi)) →
      (∀ y ∈ Set.Icc lo hi, j + lam ≤ deriv f y ∧ deriv f y ≤ j + 1 - lam) →
      ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, e (f n)‖ ≤ K / lam) := by
    refine ⟨3, by norm_num, ?_⟩
    intro lo hi lam j f hlohi hlam hlam2 hdiff hmono hrange
    let a : ℤ := ⌈lo⌉
    let b : ℤ := ⌊hi⌋
    change ‖∑ n ∈ Finset.Icc a b, e (f n)‖ ≤ 3 / lam
    by_cases hab : a ≤ b
    · by_cases hgap : 1 ≤ b - a
      · let N : ℕ := (b - a - 1).toNat
        have hNcast : (N : ℤ) = b - a - 1 := by
          dsimp [N]
          exact Int.toNat_of_nonneg (by omega)
        have hlen : (b + 1 - a).toNat = N + 2 := by
          have hcast : (((b + 1 - a).toNat : ℕ) : ℤ) = (N + 2 : ℕ) := by
            rw [Int.toNat_of_nonneg (by omega : 0 ≤ b + 1 - a), Nat.cast_add,
              Nat.cast_ofNat, hNcast]
            omega
          exact_mod_cast hcast
        have hloA : lo ≤ (a : ℝ) := by
          dsimp [a]
          exact Int.le_ceil lo
        have hbHi : (b : ℝ) ≤ hi := by
          dsimp [b]
          exact Int.floor_le hi
        let g : ℕ → ℝ := fun i => f ((a : ℝ) + i)
        have hunitBounds (i : ℕ) (hiN : i ≤ N) :
            lo ≤ (a : ℝ) + i ∧ (a : ℝ) + i + 1 ≤ hi := by
          have hik : (a : ℤ) + (i : ℤ) + 1 ≤ b := by
            have hiInt : (i : ℤ) ≤ N := by exact_mod_cast hiN
            omega
          have hikR : (((a : ℤ) + (i : ℤ) + 1 : ℤ) : ℝ) ≤ (b : ℝ) := by
            exact_mod_cast hik
          push_cast at hikR
          constructor
          · have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
            linarith
          · exact hikR.trans hbHi
        have hstep (i : ℕ) (hiN : i ≤ N) :
            ∃ c ∈ Set.Ioo ((a : ℝ) + i) ((a : ℝ) + i + 1),
              deriv f c = g (i + 1) - g i := by
          rcases hunitBounds i hiN with ⟨hleft, hright⟩
          obtain ⟨c, hc, hder⟩ := slope_on_unit_interval f lo hi
            ((a : ℝ) + i) hdiff hleft hright
          refine ⟨c, hc, ?_⟩
          have hg : g (i + 1) - g i =
              f ((a : ℝ) + i + 1) - f ((a : ℝ) + i) := by
            dsimp [g]
            congr 1
            simp only [Nat.cast_add, Nat.cast_one, add_assoc]
          rw [hg]
          exact hder
        have hstepI (i : ℕ) (hiN : i ≤ N) :
            ∃ c ∈ Set.Ioo ((a : ℝ) + i) ((a : ℝ) + i + 1),
              deriv f c = g (i + 1) - g i ∧ c ∈ Set.Icc lo hi := by
          obtain ⟨c, hc, hder⟩ := hstep i hiN
          rcases hunitBounds i hiN with ⟨hleft, hright⟩
          refine ⟨c, hc, hder, ?_⟩
          exact ⟨hleft.trans hc.1.le, hc.2.le.trans hright⟩
        have hloStep : ∀ i ≤ N, (j : ℝ) + lam ≤ g (i + 1) - g i := by
          intro i hiN
          obtain ⟨c, hc, hder, hcI⟩ := hstepI i hiN
          have hh := (hrange c hcI).1
          rw [← hder]
          exact hh
        have hhiStep : ∀ i ≤ N, g (i + 1) - g i ≤ (j : ℝ) + 1 - lam := by
          intro i hiN
          obtain ⟨c, hc, hder, hcI⟩ := hstepI i hiN
          have hh := (hrange c hcI).2
          rw [← hder]
          exact hh
        have hmonoStep :
            MonotoneOn (fun i => g (i + 1) - g i) (Set.Iic N) ∨
              AntitoneOn (fun i => g (i + 1) - g i) (Set.Iic N) := by
          rcases hmono with hm | ha
          · left
            intro i hi j hj hij
            have hiN : i ≤ N := Set.mem_Iic.mp hi
            have hjN : j ≤ N := Set.mem_Iic.mp hj
            by_cases heq : i = j
            · subst j
              exact le_rfl
            · have hij' : i < j := lt_of_le_of_ne hij heq
              obtain ⟨ci, hci, hciEq, hciI⟩ := hstepI i hiN
              obtain ⟨cj, hcj, hcjEq, hcjI⟩ := hstepI j hjN
              have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by
                have hNat : i + 1 ≤ j := Nat.succ_le_iff.mpr hij'
                exact_mod_cast hNat
              have hcij : ci ≤ cj := by
                have hleft : ci < (a : ℝ) + i + 1 := hci.2
                have hright : (a : ℝ) + j < cj := hcj.1
                linarith
              change g (i + 1) - g i ≤ g (j + 1) - g j
              rw [← hciEq, ← hcjEq]
              exact hm hciI hcjI hcij
          · right
            intro i hi j hj hij
            have hiN : i ≤ N := Set.mem_Iic.mp hi
            have hjN : j ≤ N := Set.mem_Iic.mp hj
            by_cases heq : i = j
            · subst j
              exact le_rfl
            · have hij' : i < j := lt_of_le_of_ne hij heq
              obtain ⟨ci, hci, hciEq, hciI⟩ := hstepI i hiN
              obtain ⟨cj, hcj, hcjEq, hcjI⟩ := hstepI j hjN
              have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by
                have hNat : i + 1 ≤ j := Nat.succ_le_iff.mpr hij'
                exact_mod_cast hNat
              have hcij : ci ≤ cj := by
                have hleft : ci < (a : ℝ) + i + 1 := hci.2
                have hright : (a : ℝ) + j < cj := hcj.1
                linarith
              change g (j + 1) - g j ≤ g (i + 1) - g i
              rw [← hciEq, ← hcjEq]
              exact ha hciI hcjI hcij
        have hKL := OAI.Problem337.ExponentialSum.first_derivative_sum_bound_either_succ
          g N lam j hlam hloStep hhiStep hmonoStep
        have hgcast (i : ℕ) : g i = f (((a + (i : ℤ) : ℤ) : ℝ)) := by
          dsimp [g]
          congr 1
          simp only [Int.cast_add, Int.cast_natCast]
        have hsum :
            (∑ n ∈ Finset.Icc a b, e (f n)) =
              (∑ i ∈ Finset.range (N + 1), OAI.Problem337.ExponentialSum.phase (g i)) +
                OAI.Problem337.ExponentialSum.phase (g (N + 1)) := by
          rw [expSum_int_Icc_eq_range a b (N + 2) hlen (fun n => e (f n)),
            show N + 2 = (N + 1) + 1 by omega, Finset.sum_range_succ]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro i hi
            rw [e_eq_phase, ← hgcast]
          · rw [e_eq_phase, ← hgcast]
        have hinv : 1 ≤ 1 / lam := by
          apply (le_div_iff₀ hlam).2
          linarith
        rw [hsum]
        calc
          _ ≤ ‖∑ i ∈ Finset.range (N + 1),
                OAI.Problem337.ExponentialSum.phase (g i)‖ +
                ‖OAI.Problem337.ExponentialSum.phase (g (N + 1))‖ := norm_add_le _ _
          _ ≤ 2 / lam + 1 := by
            exact add_le_add hKL (by simp [OAI.Problem337.ExponentialSum.phase_norm])
          _ ≤ 3 / lam := by
            calc
              2 / lam + 1 ≤ 2 / lam + 1 / lam := add_le_add le_rfl hinv
              _ = 3 / lam := by ring
      · have heq : a = b := by omega
        have heq' : ⌈lo⌉ = ⌊hi⌋ := by simpa [a, b] using heq
        have hs : Finset.Icc ⌈lo⌉ ⌊hi⌋ = {⌈lo⌉} := by
          rw [heq']
          exact Finset.Icc_self _
        rw [hs, Finset.sum_singleton]
        have hnorm : ‖e (f (⌈lo⌉ : ℝ))‖ = 1 := by
          rw [e_eq_phase]
          exact OAI.Problem337.ExponentialSum.phase_norm _
        rw [hnorm]
        have hinv : 1 ≤ 1 / lam := by
          apply (le_div_iff₀ hlam).2
          linarith
        calc
          1 ≤ 1 / lam := hinv
          _ ≤ 3 / lam := by
            apply div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 3)
            positivity
    · have he : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
      rw [he, Finset.sum_empty, norm_zero]
      positivity

private lemma contDiffAt_deriv_interior {lo hi : ℝ} {f : ℝ → ℝ} {y : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc lo hi)) (hy : y ∈ Set.Ioo lo hi) :
    ContDiffAt ℝ 1 (deriv f) y := by
  have hyInt : y ∈ interior (Set.Icc lo hi) := by
    simpa [interior_Icc] using hy
  have hyNhds : Set.Icc lo hi ∈ nhds y :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hyInt) interior_subset
  exact (hf.contDiffAt hyNhds).derivWithin (by norm_num)

private lemma hasDerivAt_interior {lo hi : ℝ} {f : ℝ → ℝ} {y : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc lo hi)) (hy : y ∈ Set.Ioo lo hi) :
    HasDerivAt f (deriv f y) y := by
  have hyInt : y ∈ interior (Set.Icc lo hi) := by
    simpa [interior_Icc] using hy
  have hyNhds : Set.Icc lo hi ∈ nhds y :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hyInt) interior_subset
  exact (hf.contDiffAt hyNhds).differentiableAt (by norm_num) |>.hasDerivAt

private lemma hasDerivAt_deriv_interior {lo hi : ℝ} {f : ℝ → ℝ} {y : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc lo hi)) (hy : y ∈ Set.Ioo lo hi) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := by
  have hh :=
    ((contDiffAt_deriv_interior hf hy).differentiableAt (by norm_num)).hasDerivAt
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using hh

private lemma second_difference_eq_iteratedDeriv {lo hi : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc lo hi)) {x : ℝ}
    (hlo : lo ≤ x) (hhi : x + 2 ≤ hi) :
    ∃ d ∈ Set.Ioo x (x + 2),
      f (x + 2) - 2 * f (x + 1) + f x = iteratedDeriv 2 f d := by
  let g : ℝ → ℝ := fun y => f (y + 1) - f y
  have hmap0 : Set.Icc x (x + 1) ⊆ Set.Icc lo hi := by
    intro y hy
    have hyUpper : y ≤ x + 2 := by linarith [hy.2]
    exact ⟨hlo.trans hy.1, hyUpper.trans hhi⟩
  have hmap1 : ∀ y ∈ Set.Icc x (x + 1), y + 1 ∈ Set.Icc lo hi := by
    intro y hy
    exact ⟨by linarith [hlo, hy.1], by linarith [hy.2, hhi]⟩
  have hfc : ContinuousOn f (Set.Icc lo hi) := hf.continuousOn
  have hgcont : ContinuousOn g (Set.Icc x (x + 1)) := by
    dsimp [g]
    exact (hfc.comp (continuousOn_id.add continuousOn_const) hmap1).sub
      (hfc.mono hmap0)
  have hgd (y : ℝ) (hy : y ∈ Set.Ioo x (x + 1)) :
      HasDerivAt g (deriv f (y + 1) - deriv f y) y := by
    have hy0 : y ∈ Set.Ioo lo hi :=
      ⟨lt_of_le_of_lt hlo hy.1, lt_of_lt_of_le hy.2 (by linarith [hhi])⟩
    have hy1 : y + 1 ∈ Set.Ioo lo hi :=
      ⟨by linarith [hlo, hy.1], lt_of_lt_of_le (by linarith [hy.2]) hhi⟩
    have ht := (hasDerivAt_interior hf hy1).comp_add_const y 1
    simpa [g] using ht.fun_sub (hasDerivAt_interior hf hy0)
  have hgdiff : DifferentiableOn ℝ g (Set.Ioo x (x + 1)) := by
    intro y hy
    exact (hgd y hy).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hcg⟩ := exists_deriv_eq_slope g (by linarith : x < x + 1)
    hgcont hgdiff
  have hc0 : c ∈ Set.Ioo lo hi :=
    ⟨lt_of_le_of_lt hlo hc.1, lt_of_lt_of_le hc.2 (by linarith [hhi])⟩
  have hc1 : c + 1 ∈ Set.Ioo lo hi :=
    ⟨by linarith [hlo, hc.1], lt_of_lt_of_le (by linarith [hc.2]) hhi⟩
  have hgc : deriv g c = deriv f (c + 1) - deriv f c := hgd c hc |>.deriv
  have hfirst : f (x + 2) - 2 * f (x + 1) + f x = deriv g c := by
    have htmp := hcg
    rw [show (x + 1) - x = 1 by ring, div_one] at htmp
    simp only [g, show x + 1 + 1 = x + 2 by ring] at htmp
    calc
      _ = (f (x + 2) - f (x + 1)) - (f (x + 1) - f x) := by ring
      _ = deriv g c := htmp.symm
  have hmapDeriv : Set.Icc c (c + 1) ⊆ Set.Ioo lo hi := by
    intro y hy
    refine ⟨lt_of_le_of_lt hlo (lt_of_lt_of_le hc.1 hy.1), ?_⟩
    have hcEnd : c + 1 < hi := lt_of_lt_of_le (by linarith [hc.2]) hhi
    exact lt_of_le_of_lt hy.2 hcEnd
  have hderivcont : ContinuousOn (deriv f) (Set.Icc c (c + 1)) := by
    intro y hy
    exact (contDiffAt_deriv_interior hf (hmapDeriv hy)).continuousAt.continuousWithinAt
  have hderivdiff : DifferentiableOn ℝ (deriv f) (Set.Ioo c (c + 1)) := by
    intro y hy
    have hyGlobal := hmapDeriv ⟨hy.1.le, hy.2.le⟩
    exact (hasDerivAt_deriv_interior hf hyGlobal).differentiableAt.differentiableWithinAt
  obtain ⟨d, hd, hdd⟩ := exists_deriv_eq_slope (deriv f) (by linarith : c < c + 1)
    hderivcont hderivdiff
  have hdd' : deriv (deriv f) d = deriv f (c + 1) - deriv f c := by
    rw [show (c + 1) - c = 1 by ring, div_one] at hdd
    exact hdd
  have hdGlobal := hmapDeriv ⟨hd.1.le, hd.2.le⟩
  have hderiv2 := (hasDerivAt_deriv_interior hf hdGlobal).deriv
  refine ⟨d, ⟨lt_trans hc.1 hd.1, lt_trans hd.2 (by linarith [hc.2])⟩, ?_⟩
  calc
    f (x + 2) - 2 * f (x + 1) + f x = deriv g c := hfirst
    _ = deriv f (c + 1) - deriv f c := hgc
    _ = deriv (deriv f) d := hdd'.symm
    _ = iteratedDeriv 2 f d := hderiv2

private lemma second_difference_bounds_of_contDiff {lo hi : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc lo hi)) {x L U : ℝ}
    (hlo : lo ≤ x) (hhi : x + 2 ≤ hi)
    (hbound : ∀ y ∈ Set.Ioo lo hi, L ≤ iteratedDeriv 2 f y ∧
      iteratedDeriv 2 f y ≤ U) :
    L ≤ f (x + 2) - 2 * f (x + 1) + f x ∧
      f (x + 2) - 2 * f (x + 1) + f x ≤ U := by
  obtain ⟨d, hd, heq⟩ := second_difference_eq_iteratedDeriv hf hlo hhi
  rw [heq]
  exact hbound d ⟨lt_of_le_of_lt hlo hd.1, lt_of_lt_of_le hd.2 hhi⟩

private lemma discrete_second_derivative_bound_of_contDiff {lo hi x lam A : ℝ}
    {f : ℝ → ℝ} (N : ℕ) (hf : ContDiffOn ℝ 2 f (Set.Icc lo hi))
    (hlo : lo ≤ x) (hhi : x + N ≤ hi) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (hA : 0 ≤ A)
    (hbound : ∀ y ∈ Set.Ioo lo hi,
      lam ≤ iteratedDeriv 2 f y ∧ iteratedDeriv 2 f y ≤ A * lam) :
    ‖∑ j ∈ Finset.range N,
      OAI.Problem337.ExponentialSum.phase (f (x + (j : ℝ)))‖ ≤
        6 * A * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
  let g : ℕ → ℝ := fun j => f (x + (j : ℝ))
  let d : ℕ → ℝ := fun j => g (j + 1) - g j
  have hstep (n j : ℕ) (hj : j < N) (hnj : n ∈ Finset.Ico 0 j) :
      lam ≤ d (n + 1) - d n ∧ d (n + 1) - d n ≤ A * lam := by
    have hn2 : n + 2 ≤ N := by
      have hnj' := Finset.mem_Ico.mp hnj
      omega
    have hn2R : (n : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hn2
    have hleft : lo ≤ x + (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hright : x + (n : ℝ) + 2 ≤ hi := by linarith
    have hlocal : lam ≤ f (x + (n : ℝ) + 2) - 2 * f (x + (n : ℝ) + 1) +
          f (x + (n : ℝ)) ∧
        f (x + (n : ℝ) + 2) - 2 * f (x + (n : ℝ) + 1) +
          f (x + (n : ℝ)) ≤ A * lam :=
      second_difference_bounds_of_contDiff (L := lam) (U := A * lam) hf hleft hright hbound
    have hrewrite : d (n + 1) - d n =
        f (x + (n : ℝ) + 2) - 2 * f (x + (n : ℝ) + 1) + f (x + (n : ℝ)) := by
      dsimp [d, g]
      push_cast
      ring
    rw [hrewrite]
    exact hlocal
  have hsepBoth : ∀ i < N, ∀ j < N, i ≤ j →
      lam * ((j : ℝ) - i) ≤ d j - d i ∧
      d j - d i ≤ A * lam * ((j : ℝ) - i) := by
    intro i hi j hj hij
    exact OAI.Problem337.discrete_increment_bounds d i j lam (A * lam) hij
      (by
        intro n hn
        have h := hstep n j hj (by
          have hn' := Finset.mem_Ico.mp hn
          exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, hn'.2⟩)
        simpa only [mul_assoc] using h)
  have hsep : ∀ i < N, ∀ j < N, i ≤ j →
      lam * ((j : ℝ) - i) ≤ d j - d i := by
    intro i hi j hj hij
    exact (hsepBoth i hi j hj hij).1
  have hmono : MonotoneOn d (Set.Iio N) := by
    intro i hi j hj hij
    by_cases heq : i = j
    · subst j
      exact le_rfl
    · have hij' : i < j := lt_of_le_of_ne hij heq
      have h := hsep i (Set.mem_Iio.mp hi) j (Set.mem_Iio.mp hj) (le_of_lt hij')
      have hijR : (i : ℝ) < j := by exact_mod_cast hij'
      have hdist : 0 < (j : ℝ) - i := by linarith
      have hpos := mul_pos hlam hdist
      change d i ≤ d j
      linarith
  have hrange : ∀ j < N, d 0 ≤ d j ∧ d j ≤ d 0 + A * lam * N := by
    intro j hj
    have h := hsepBoth 0 (by omega) j hj (Nat.zero_le j)
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.le
    have hAL : 0 ≤ A * lam := mul_nonneg hA hlam.le
    have hupper := mul_le_mul_of_nonneg_left hjN hAL
    have hlow : lam * (j : ℝ) ≤ d j - d 0 := by
      simpa only [Nat.cast_zero, sub_zero] using h.1
    have hup : d j - d 0 ≤ A * lam * (j : ℝ) := by
      simpa only [Nat.cast_zero, sub_zero] using h.2
    have hnonneg : 0 ≤ lam * (j : ℝ) := mul_nonneg hlam.le (Nat.cast_nonneg j)
    constructor
    · linarith
    · calc
        d j ≤ d 0 + A * lam * (j : ℝ) := by linarith
        _ ≤ d 0 + A * lam * N := by linarith [hupper]
  simpa only [g, d] using
    (OAI.Problem337.ExponentialSum.discrete_second_derivative_sqrt_bound
      g N lam A (d 0) hlam hlam1 hA hmono hsep hrange)

theorem second_derivative_part :
    (∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧
      ∀ (lo hi lam : ℝ) (f : ℝ → ℝ),
        lo ≤ hi → 0 < lam → ContDiffOn ℝ 2 f (Set.Icc lo hi) →
        (∀ y ∈ Set.Icc lo hi, lam ≤ |iteratedDeriv 2 f y| ∧
          |iteratedDeriv 2 f y| ≤ C * lam) →
        ‖∑ n ∈ Finset.Icc ⌈lo⌉ ⌊hi⌋, e (f n)‖ ≤
          K * ((hi - lo + 1) * Real.sqrt lam + (Real.sqrt lam)⁻¹)) := by
  intro C hC
  refine ⟨6 * C + 16, by positivity, ?_⟩
  intro lo hi lam f hlohi hlam hf hbound
  let a : ℤ := ⌈lo⌉
  let b : ℤ := ⌊hi⌋
  change ‖∑ n ∈ Finset.Icc a b, e (f n)‖ ≤
    (6 * C + 16) * ((hi - lo + 1) * Real.sqrt lam + (Real.sqrt lam)⁻¹)
  by_cases hab : a ≤ b
  ·
    let N : ℕ := (b - a).toNat
    have hNInt : (N : ℤ) = b - a := by
      dsimp [N]
      exact Int.toNat_of_nonneg (by omega)
    have hNReal : (N : ℝ) = (b : ℝ) - (a : ℝ) := by
      exact_mod_cast hNInt
    have hlen : (b + 1 - a).toNat = N + 1 := by
      have hcast : (((b + 1 - a).toNat : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ b + 1 - a), Nat.cast_add,
          Nat.cast_one, hNInt]
        omega
      exact_mod_cast hcast
    let g : ℕ → ℝ := fun i => f ((a : ℝ) + (i : ℝ))
    have hgcast (i : ℕ) : g i = f (((a + (i : ℤ) : ℤ) : ℝ)) := by
      dsimp [g]
      congr 1
      simp only [Int.cast_add, Int.cast_natCast]
    have hsum :
        (∑ n ∈ Finset.Icc a b, e (f n)) =
          ∑ i ∈ Finset.range (N + 1),
            OAI.Problem337.ExponentialSum.phase (g i) := by
      rw [expSum_int_Icc_eq_range a b (N + 1) hlen (fun n => e (f n))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [e_eq_phase, ← hgcast]
    have ha : lo ≤ (a : ℝ) := by
      dsimp [a]
      exact Int.le_ceil lo
    have hb : (b : ℝ) ≤ hi := by
      dsimp [b]
      exact Int.floor_le hi
    have hNle : (N : ℝ) ≤ hi - lo := by
      rw [hNReal]
      linarith
    have hH : 0 ≤ hi - lo := sub_nonneg.mpr hlohi
    have hK : 1 ≤ 6 * C + 16 := by linarith
    have hroot : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hInvNonneg : 0 ≤ (Real.sqrt lam)⁻¹ := by positivity
    let X : ℝ := (hi - lo + 1) * Real.sqrt lam
    let Y : ℝ := (Real.sqrt lam)⁻¹
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hYnonneg : 0 ≤ Y := hInvNonneg
    by_cases hlam1 : lam ≤ 1
    · have hsle : Real.sqrt lam ≤ 1 := by
        nlinarith [Real.sq_sqrt hlam.le]
      have hInvOne : 1 ≤ 1 / Real.sqrt lam := by
        apply (le_div_iff₀ hroot).2
        simpa using hsle
      by_cases hNzero : N = 0
      · have hsingle :
            ‖∑ n ∈ Finset.Icc a b, e (f n)‖ = 1 := by
          rw [hsum]
          simp [hNzero, OAI.Problem337.ExponentialSum.phase_norm]
        have hYle : Y ≤ (6 * C + 16) * Y := by
          have hh := mul_le_mul_of_nonneg_right hK hInvNonneg
          simpa using hh
        have hYTarget : (6 * C + 16) * Y ≤
            (6 * C + 16) * (X + Y) := by
          apply mul_le_mul_of_nonneg_left
          · dsimp [X]
            linarith
          · positivity
        rw [hsingle]
        exact le_trans (le_trans (by simpa [Y] using hInvOne) hYle) hYTarget
      · have hNpos : 0 < N := Nat.pos_of_ne_zero hNzero
        have habReal : (a : ℝ) < b := by
          have : 0 < (N : ℝ) := by exact_mod_cast hNpos
          rw [hNReal] at this
          linarith
        have hlohi : lo < hi := by linarith
        have hsecond : ∀ y ∈ Set.Ioo lo hi,
            HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := by
          intro y hy
          exact hasDerivAt_deriv_interior hf hy
        have hboundOpen : ∀ y ∈ Set.Ioo lo hi,
            lam ≤ |iteratedDeriv 2 f y| ∧
              |iteratedDeriv 2 f y| ≤ C * lam := by
          intro y hy
          exact hbound y ⟨hy.1.le, hy.2.le⟩
        rcases OAI.Problem337.second_derivative_signed_bounds
            (deriv f) (iteratedDeriv 2 f) (Set.Ioo lo hi)
            (convex_Ioo lo hi) lam (C * lam) hlam hsecond hboundOpen with
          hpos | hneg
        · have hCurv : ∀ y ∈ Set.Ioo lo hi,
              lam ≤ iteratedDeriv 2 f y ∧ iteratedDeriv 2 f y ≤ C * lam := hpos
          have hright : (a : ℝ) + N ≤ hi := by
            rw [hNReal]
            linarith
          have hinner := discrete_second_derivative_bound_of_contDiff
            (lo := lo) (hi := hi) (x := (a : ℝ)) (lam := lam) (A := C)
            N hf ha hright hlam hlam1 (by linarith) hCurv
          have hfull :
              ‖∑ i ∈ Finset.range (N + 1),
                  OAI.Problem337.ExponentialSum.phase (g i)‖ ≤
                6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 10 := by
            rw [Finset.sum_range_succ]
            calc
              _ ≤ ‖∑ i ∈ Finset.range N,
                    OAI.Problem337.ExponentialSum.phase (g i)‖ +
                  ‖OAI.Problem337.ExponentialSum.phase (g N)‖ := norm_add_le _ _
              _ ≤ (6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 9) + 1 :=
                add_le_add hinner (by simp [OAI.Problem337.ExponentialSum.phase_norm])
              _ = 6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 10 := by ring
          have hterm : 6 * C * N * Real.sqrt lam ≤ 6 * C * X := by
            have hNplus : (N : ℝ) ≤ hi - lo + 1 := by linarith
            have hmul := mul_le_mul_of_nonneg_right hNplus (Real.sqrt_nonneg lam)
            dsimp [X]
            nlinarith [mul_nonneg (by linarith : 0 ≤ 6 * C)
              (mul_nonneg (Real.sqrt_nonneg lam) (by linarith : 0 ≤ hi - lo + 1))]
          have hrest : 6 / Real.sqrt lam + 10 ≤ 16 * Y := by
            have hInvOneY : 1 ≤ Y := by simpa [Y] using hInvOne
            have hsix : 6 / Real.sqrt lam = 6 * Y := by
              rw [div_eq_mul_inv]
            nlinarith [hInvOneY, hsix]
          have hcoeffX : 6 * C ≤ 6 * C + 16 := by linarith
          have hcoeffY : 16 ≤ 6 * C + 16 := by linarith
          have hcompare : 6 * C * X + 16 * Y ≤
              (6 * C + 16) * (X + Y) := by
            calc
              _ ≤ (6 * C + 16) * X + (6 * C + 16) * Y := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_right hcoeffX hXnonneg)
                  (mul_le_mul_of_nonneg_right hcoeffY hYnonneg)
              _ = (6 * C + 16) * (X + Y) := by ring
          rw [hsum]
          exact (hfull.trans (by nlinarith [hterm, hrest])).trans hcompare
        · let fneg : ℝ → ℝ := fun y => -f y
          have hfneg : ContDiffOn ℝ 2 fneg (Set.Icc lo hi) := by
            simpa [fneg] using hf.neg
          have hiterNeg (y : ℝ) : iteratedDeriv 2 fneg y = -iteratedDeriv 2 f y := by
            simp [fneg, iteratedDeriv_succ]
          have hCurv : ∀ y ∈ Set.Ioo lo hi,
              lam ≤ iteratedDeriv 2 fneg y ∧ iteratedDeriv 2 fneg y ≤ C * lam := by
            intro y hy
            have hh := hneg y hy
            rw [hiterNeg]
            constructor <;> nlinarith [hh.1, hh.2]
          have hright : (a : ℝ) + N ≤ hi := by
            rw [hNReal]
            linarith
          have hinnerNeg := discrete_second_derivative_bound_of_contDiff
            (lo := lo) (hi := hi) (x := (a : ℝ)) (lam := lam) (A := C)
            N hfneg ha hright hlam hlam1 (by linarith) hCurv
          have hinner :
              ‖∑ i ∈ Finset.range N,
                  OAI.Problem337.ExponentialSum.phase (g i)‖ ≤
                6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
            simpa only [fneg, OAI.Problem337.ExponentialSum.phase_neg,
              ← map_sum, Complex.norm_conj] using hinnerNeg
          have hfull :
              ‖∑ i ∈ Finset.range (N + 1),
                  OAI.Problem337.ExponentialSum.phase (g i)‖ ≤
                6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 10 := by
            rw [Finset.sum_range_succ]
            calc
              _ ≤ ‖∑ i ∈ Finset.range N,
                    OAI.Problem337.ExponentialSum.phase (g i)‖ +
                  ‖OAI.Problem337.ExponentialSum.phase (g N)‖ := norm_add_le _ _
              _ ≤ (6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 9) + 1 :=
                add_le_add hinner (by simp [OAI.Problem337.ExponentialSum.phase_norm])
              _ = 6 * C * N * Real.sqrt lam + 6 / Real.sqrt lam + 10 := by ring
          have hterm : 6 * C * N * Real.sqrt lam ≤ 6 * C * X := by
            have hNplus : (N : ℝ) ≤ hi - lo + 1 := by linarith
            have hmul := mul_le_mul_of_nonneg_right hNplus (Real.sqrt_nonneg lam)
            dsimp [X]
            nlinarith [mul_nonneg (by linarith : 0 ≤ 6 * C)
              (mul_nonneg (Real.sqrt_nonneg lam) (by linarith : 0 ≤ hi - lo + 1))]
          have hrest : 6 / Real.sqrt lam + 10 ≤ 16 * Y := by
            have hInvOneY : 1 ≤ Y := by simpa [Y] using hInvOne
            have hsix : 6 / Real.sqrt lam = 6 * Y := by
              rw [div_eq_mul_inv]
            nlinarith [hInvOneY, hsix]
          have hcoeffX : 6 * C ≤ 6 * C + 16 := by linarith
          have hcoeffY : 16 ≤ 6 * C + 16 := by linarith
          have hcompare : 6 * C * X + 16 * Y ≤
              (6 * C + 16) * (X + Y) := by
            calc
              _ ≤ (6 * C + 16) * X + (6 * C + 16) * Y := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_right hcoeffX hXnonneg)
                  (mul_le_mul_of_nonneg_right hcoeffY hYnonneg)
              _ = (6 * C + 16) * (X + Y) := by ring
          rw [hsum]
          exact (hfull.trans (by nlinarith [hterm, hrest])).trans hcompare
    · have hlarge : 1 < lam := lt_of_not_ge hlam1
      have hsge : 1 ≤ Real.sqrt lam := by
        nlinarith [Real.sq_sqrt hlam.le]
      have htrivial :
          ‖∑ n ∈ Finset.Icc a b, e (f n)‖ ≤ (N : ℝ) + 1 := by
        rw [hsum]
        calc
          _ ≤ ∑ i ∈ Finset.range (N + 1),
              ‖OAI.Problem337.ExponentialSum.phase (g i)‖ := norm_sum_le _ _
          _ = (N : ℝ) + 1 := by
            simp [OAI.Problem337.ExponentialSum.phase_norm]
      have hNplus : (N : ℝ) + 1 ≤ hi - lo + 1 := by linarith
      have hXlower : (hi - lo + 1) ≤ X := by
        dsimp [X]
        have hbase : 0 ≤ hi - lo + 1 := by linarith
        calc
          _ = (hi - lo + 1) * 1 := by ring
          _ ≤ (hi - lo + 1) * Real.sqrt lam :=
            mul_le_mul_of_nonneg_left hsge hbase
      have hbase : 0 ≤ hi - lo + 1 := by linarith
      have htarget : X ≤ (6 * C + 16) * (X + Y) := by
        have hXY : X ≤ X + Y := by linarith [hYnonneg]
        have hmul := mul_le_mul_of_nonneg_left hXY (by positivity : 0 ≤ 6 * C + 16)
        nlinarith [mul_nonneg (sub_nonneg.mpr hK) hXnonneg]
      exact htrivial.trans (hNplus.trans (hXlower.trans htarget))
  · have he : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he, Finset.sum_empty, norm_zero]
    positivity


end Erdos821.Classical.Deriv

namespace Erdos821.Blueprint

theorem DerivativeTests_proof : DerivativeTests := by
  exact ⟨Erdos821.Classical.Deriv.kusmin_landau_part,
    Erdos821.Classical.Deriv.second_derivative_part⟩

example : type_of% @DerivativeTests_proof = DerivativeTests := rfl

end Erdos821.Blueprint


end

end
