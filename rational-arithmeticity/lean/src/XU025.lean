module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU010
public import XU012
public import XU020
public import XU021
public import XU022
public import XU023
public import XU024
public import XUCommon
public import XUPNT

@[expose] public section

-- Source module Erdos821.P7Win.Proof
section
set_option maxHeartbeats 1000000

noncomputable section
open Filter MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Win
open Erdos821.Blueprint

/-- PNT with A=3, C=1, r=1: prime count tracks `li`. -/
theorem prime_count_li_accuracy (hC : ClassicalInputs) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop,
      |((primesUpTo y).card : ℝ) - li y| ≤ K * y * Real.log y ^ (-3 : ℝ) := by
  obtain ⟨K, hK, hP⟩ := hC.progressions 3 1 (by norm_num) (by norm_num)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hP, Filter.eventually_gt_atTop (Real.exp 1)] with y hy hlarge
  have hc : Nat.Coprime 0 1 := by norm_num
  have hlog : 1 ≤ Real.log y := by
    have : Real.exp 1 ≤ y := hlarge.le
    have hpos : 0 < (Real.exp 1 : ℝ) := Real.exp_pos 1
    have := Real.log_le_log hpos this
    rwa [Real.log_exp] at this
  have hpow : (1 : ℝ) ≤ Real.log y ^ (1 : ℝ) := by
    simpa using hlog
  have h := hy 1 0 (by norm_num) (by simpa using hpow) hc
  simpa [primesUpTo, Nat.mod_one, Nat.totient_one] using h

theorem prime_interval_card_add (Y Z : ℝ) (hYZ : ⌊Y⌋₊ ≤ ⌊Z⌋₊) :
    ((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card + (primesUpTo Y).card =
      (primesUpTo Z).card := by
  unfold primesUpTo
  have hsplit : Finset.Icc 1 ⌊Z⌋₊ =
      Finset.Icc 1 ⌊Y⌋₊ ∪ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdis : Disjoint
      ((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime) := by
    apply Finset.disjoint_left.mpr
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
    omega
  have hcard := congrArg (fun s : Finset ℕ => (s.filter Nat.Prime).card) hsplit
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdis] at hcard
  omega

theorem li_interval_sub (Y Z : ℝ) (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    li Z - li Y = ∫ t : ℝ in Y..Z, (Real.log t)⁻¹ := by
  have hlogcont : ContinuousOn Real.log (Set.Icc (2 : ℝ) Z) :=
    Real.continuousOn_log.mono (by
      intro t ht
      exact ne_of_gt (show 0 < t by linarith [ht.1]))
  have hinvcont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc (2 : ℝ) Z) :=
    hlogcont.inv₀ (by
      intro t ht
      exact ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hinvcontY : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc (2 : ℝ) Y) :=
    hinvcont.mono (Set.Icc_subset_Icc le_rfl hYZ)
  have h2Z : (2 : ℝ) ≤ Z := hY.trans hYZ
  unfold li
  exact intervalIntegral.integral_interval_sub_left
    (hinvcont.intervalIntegrable_of_Icc h2Z)
    (hinvcontY.intervalIntegrable_of_Icc hY)

theorem li_interval_upper (Y Z : ℝ) (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    li Z - li Y ≤ (Z - Y) / Real.log Y := by
  have h2Z : (2 : ℝ) ≤ Z := hY.trans hYZ
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc (2 : ℝ) Z) := by
    apply (Real.continuousOn_log.mono (by
      intro t ht
      exact ne_of_gt (show 0 < t by linarith [ht.1]))).inv₀
    intro t ht
    exact ne_of_gt (Real.log_pos (by linarith [ht.1]))
  have hf : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume Y Z :=
    (hcont.mono (Set.Icc_subset_Icc hY le_rfl)).intervalIntegrable_of_Icc hYZ
  have hg : IntervalIntegrable (fun _ : ℝ => (Real.log Y)⁻¹) volume Y Z := by
    exact continuousOn_const.intervalIntegrable_of_Icc hYZ
  have hmono : (∫ t : ℝ in Y..Z, (Real.log t)⁻¹) ≤
      ∫ t : ℝ in Y..Z, (Real.log Y)⁻¹ := by
    apply intervalIntegral.integral_mono_on hYZ hf hg
    intro t ht
    simpa [one_div] using
      (one_div_le_one_div_of_le (Real.log_pos (by linarith [hY]))
        (Real.log_le_log (by linarith [hY]) ht.1))
  calc
    li Z - li Y = ∫ t : ℝ in Y..Z, (Real.log t)⁻¹ := li_interval_sub Y Z hY hYZ
    _ ≤ ∫ t : ℝ in Y..Z, (Real.log Y)⁻¹ := hmono
    _ = (Z - Y) / Real.log Y := by simp [smul_eq_mul, div_eq_mul_inv]

theorem li_interval_lower (Y Z : ℝ) (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    (Z - Y) / Real.log Z ≤ li Z - li Y := by
  have h2Z : (2 : ℝ) ≤ Z := hY.trans hYZ
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc (2 : ℝ) Z) := by
    apply (Real.continuousOn_log.mono (by
      intro t ht
      exact ne_of_gt (show 0 < t by linarith [ht.1]))).inv₀
    intro t ht
    exact ne_of_gt (Real.log_pos (by linarith [ht.1]))
  have hf : IntervalIntegrable (fun _ : ℝ => (Real.log Z)⁻¹) volume Y Z := by
    exact continuousOn_const.intervalIntegrable_of_Icc hYZ
  have hg : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume Y Z :=
    (hcont.mono (Set.Icc_subset_Icc hY le_rfl)).intervalIntegrable_of_Icc hYZ
  have hmono :
      ∫ t : ℝ in Y..Z, (Real.log Z)⁻¹ ≤
        ∫ t : ℝ in Y..Z, (Real.log t)⁻¹ := by
    apply intervalIntegral.integral_mono_on hYZ hf hg
    intro t ht
    have htpos : 1 < t := by linarith [hY, ht.1]
    have htpos' : 0 < t := by linarith
    have hlogtpos : 0 < Real.log t := Real.log_pos htpos
    have hlogtZ : Real.log t ≤ Real.log Z := Real.log_le_log htpos' ht.2
    simpa [one_div] using one_div_le_one_div_of_le hlogtpos hlogtZ
  calc
    (Z - Y) / Real.log Z = ∫ t : ℝ in Y..Z, (Real.log Z)⁻¹ := by
      simp [smul_eq_mul, div_eq_mul_inv]
    _ ≤ ∫ t : ℝ in Y..Z, (Real.log t)⁻¹ := hmono
    _ = li Z - li Y := (li_interval_sub Y Z hY hYZ).symm

/-- Rewrite `log ^ (-3:ℝ)` as an inverse cube. -/
theorem rpow_neg_three_eq (t : ℝ) (ht : 0 < Real.log t) :
    Real.log t ^ (-3 : ℝ) = ((Real.log t ^ 3)⁻¹) := by
  have hle : 0 ≤ Real.log t := ht.le
  have h3 : (-3 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
  rw [h3, Real.rpow_neg hle, Real.rpow_natCast]

theorem rpow_neg_three_pos (t : ℝ) (ht : 0 < Real.log t) :
    0 < Real.log t ^ (-3 : ℝ) := by
  exact Real.rpow_pos_of_pos ht _

/-- The closed ceil/floor window contains the half-open floor window. -/
theorem ioc_subset_icc_window (Y Z : ℝ) :
    Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊ ⊆ Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊ := by
  intro n hn
  simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
  obtain ⟨hlo, hhi⟩ := hn
  have hYlt : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hfloor_lt : ⌊Y⌋₊ + 1 ≤ n := Nat.succ_le_of_lt hlo
  have hfloor_real : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfloor_lt
  simp only [Nat.cast_add, Nat.cast_one] at hfloor_real
  have hYn : Y ≤ (n : ℝ) := le_trans hYlt.le hfloor_real
  have hceil : ⌈Y⌉₊ ≤ n := Nat.ceil_le.mpr hYn
  exact ⟨hceil, hhi⟩

theorem filtered_ioc_subset_icc (Y Z : ℝ) :
    (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime ⊆
      (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime :=
  Finset.filter_subset_filter _ (ioc_subset_icc_window Y Z)

/-- Primes in the closed window are bounded above by `Z` once floors cooperate. -/
theorem prime_mem_upper_of_mem_icc (Z : ℝ) (hZ : 0 ≤ Z) (n : ℕ)
    (hn : n ∈ (Finset.Icc ⌈Z⌉₊ ⌊Z⌋₊).filter Nat.Prime) :
    (n : ℝ) ≤ Z := by
  have hmem := (Finset.mem_filter.mp hn).1
  simp only [Finset.mem_Icc] at hmem
  have hle : (n : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hmem.2
  exact hle.trans (Nat.floor_le hZ)

theorem prime_le_of_mem_window (Y Z : ℝ) (hZ : 0 ≤ Z) (n : ℕ)
    (hn : n ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime) :
    (n : ℝ) ≤ Z := by
  have hmem := (Finset.mem_filter.mp hn).1
  simp only [Finset.mem_Icc] at hmem
  have hle : (n : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hmem.2
  exact hle.trans (Nat.floor_le hZ)

theorem prime_ge_of_mem_window (Y Z : ℝ) (n : ℕ)
    (hn : n ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime) :
    Y ≤ (n : ℝ) := by
  have hmem := (Finset.mem_filter.mp hn).1
  simp only [Finset.mem_Icc] at hmem
  have hle : (⌈Y⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmem.1
  exact (Nat.le_ceil Y).trans hle

theorem prime_pos_of_mem (n : ℕ) (hn : n.Prime) : (0 : ℝ) < (n : ℝ) := by
  have h2 : 2 ≤ n := hn.two_le
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  linarith

/-- Lower reciprocal sum via the uniform upper bound `p ≤ Z`. -/
theorem window_sum_ge_card_div (Y Z : ℝ) (hZ : 0 < Z) :
    (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) / Z ≤
      ∑ p ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
  have hsub := filtered_ioc_subset_icc Y Z
  have hnn : ∀ p ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime, (0 : ℝ) ≤ (p : ℝ)⁻¹ := by
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    exact inv_nonneg.mpr (prime_pos_of_mem p hprime).le
  have hmono : ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      ∑ p ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
  have hlower : (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) / Z ≤
      ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
    have hcard := Finset.card_nsmul_le_sum
      (s := (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime)
      (f := fun p : ℕ => (p : ℝ)⁻¹) (n := Z⁻¹)
      (h := by
        intro p hp
        have hprime := (Finset.mem_filter.mp hp).2
        have hmem := (Finset.mem_filter.mp hp).1
        simp only [Finset.mem_Ioc] at hmem
        have hle : (p : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hmem.2
        have hpZ : (p : ℝ) ≤ Z := hle.trans (Nat.floor_le hZ.le)
        have hppos := prime_pos_of_mem p hprime
        exact (inv_le_inv₀ hZ hppos).mpr hpZ)
    simpa [nsmul_eq_mul, div_eq_mul_inv, mul_comm] using hcard
  exact hlower.trans hmono

/-- Upper reciprocal sum via the uniform lower bound `Y ≤ p`. -/
theorem window_sum_le_card_div (Y Z : ℝ) (hY : 0 < Y) :
    ∑ p ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      (((Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) / Y := by
  have hcard := Finset.sum_le_card_nsmul
    (s := (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime)
    (f := fun p : ℕ => (p : ℝ)⁻¹) (n := Y⁻¹)
    (h := by
      intro p hp
      have hprime := (Finset.mem_filter.mp hp).2
      have hpY := prime_ge_of_mem_window Y Z p hp
      have hppos := prime_pos_of_mem p hprime
      exact (inv_le_inv₀ hppos hY).mpr hpY)
  simpa [nsmul_eq_mul, div_eq_mul_inv, mul_comm] using hcard

/-- Closed-window count is bounded by the total prime count up to `Z`. -/
theorem icc_card_le_primesUpTo (Y Z : ℝ) (hY1 : 1 ≤ ⌈Y⌉₊) :
    ((Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime).card ≤ (primesUpTo Z).card := by
  unfold primesUpTo
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro n hn
  simp only [Finset.mem_Icc] at hn ⊢
  exact ⟨hY1.trans hn.1, hn.2⟩

theorem interval_card_eq (Y Z : ℝ) (hYZ : Y ≤ Z) :
    (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) =
      ((primesUpTo Z).card : ℝ) - ((primesUpTo Y).card : ℝ) := by
  have h := prime_interval_card_add Y Z (Nat.floor_mono hYZ)
  have hcast : ((((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℕ) : ℝ) +
      (((primesUpTo Y).card : ℕ) : ℝ) = (((primesUpTo Z).card : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

theorem interval_card_lower (Y Z eY eZ : ℝ)
    (hYZ : Y ≤ Z)
    (hYerr : |(((primesUpTo Y).card : ℝ) - li Y)| ≤ eY)
    (hZerr : |(((primesUpTo Z).card : ℝ) - li Z)| ≤ eZ) :
    li Z - li Y - eZ - eY ≤
      (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) := by
  have heq := interval_card_eq Y Z hYZ
  have hY := (abs_le.mp hYerr).2
  have hZ := (abs_le.mp hZerr).1
  linarith

theorem interval_card_upper (Y Z eY eZ : ℝ)
    (hYZ : Y ≤ Z)
    (hYerr : |(((primesUpTo Y).card : ℝ) - li Y)| ≤ eY)
    (hZerr : |(((primesUpTo Z).card : ℝ) - li Z)| ≤ eZ) :
    (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) ≤
      li Z - li Y + eZ + eY := by
  have heq := interval_card_eq Y Z hYZ
  have hY := (abs_le.mp hYerr).1
  have hZ := (abs_le.mp hZerr).2
  linarith

/-- `0.5 ≤ log 2`, from `exp(0.5) < 2`. -/
theorem half_le_log_two : (0.5 : ℝ) ≤ Real.log 2 := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp_half_sq : (Real.exp 0.5) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hexp_half_lt : Real.exp 0.5 < 2 := by
    have h1 : (Real.exp 0.5) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [hexp_half_sq]
      norm_num
      linarith [hexp1]
    have hnn1 : (0 : ℝ) ≤ Real.exp 0.5 := (Real.exp_pos _).le
    have hnn2 : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
    exact (sq_lt_sq₀ hnn1 hnn2).mp h1
  have hle : Real.exp 0.5 ≤ 2 := hexp_half_lt.le
  have h := Real.log_le_log (Real.exp_pos _) hle
  rwa [Real.log_exp] at h

/-- Upper bound `li Z ≤ 3 * Z / log Z` from a sqrt split. -/
theorem li_upper_three (Z : ℝ)
    (hZ2 : 2 ≤ Z)
    (hS2 : 2 ≤ Real.sqrt Z)
    (hSZ : Real.sqrt Z ≤ Z)
    (hlog2 : 2 ≤ Real.log Z)
    (hsq : (Real.log Z) ^ 2 ≤ Real.sqrt Z) :
    li Z ≤ 3 * Z / Real.log Z := by
  have hZpos : 0 < Z := by linarith
  have hSpos : 0 < Real.sqrt Z := by linarith [Real.sqrt_nonneg Z]
  have hlogpos : 0 < Real.log Z := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf := half_le_log_two
  have hSlogpos : 0 < Real.log (Real.sqrt Z) := by
    rw [Real.log_sqrt hZpos.le]
    linarith
  set S := Real.sqrt Z with hS
  have h2S : (2 : ℝ) ≤ S := hS2
  have hSZ' : S ≤ Z := hSZ
  have h2Z : (2 : ℝ) ≤ Z := hZ2
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc (2 : ℝ) Z) := by
    apply (Real.continuousOn_log.mono (by
      intro t ht
      exact ne_of_gt (show 0 < t by linarith [ht.1]))).inv₀
    intro t ht
    exact ne_of_gt (Real.log_pos (by linarith [ht.1]))
  have hInt2S : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume 2 S :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl hSZ')).intervalIntegrable_of_Icc h2S
  have hIntSZ : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume S Z :=
    (hcont.mono (Set.Icc_subset_Icc h2S le_rfl)).intervalIntegrable_of_Icc hSZ'
  have hsplit : (∫ t : ℝ in (2 : ℝ)..Z, (Real.log t)⁻¹) =
      (∫ t : ℝ in (2 : ℝ)..S, (Real.log t)⁻¹) +
        (∫ t : ℝ in S..Z, (Real.log t)⁻¹) := by
    exact (intervalIntegral.integral_add_adjacent_intervals hInt2S hIntSZ).symm
  have hli : li Z = ∫ t : ℝ in (2 : ℝ)..Z, (Real.log t)⁻¹ := rfl
  -- First block: `1/log t ≤ 1/log 2`.
  have hfirst : (∫ t : ℝ in (2 : ℝ)..S, (Real.log t)⁻¹) ≤ S / Real.log 2 := by
    have hf : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume 2 S := hInt2S
    have hg : IntervalIntegrable (fun _ : ℝ => (Real.log 2)⁻¹) volume 2 S :=
      continuousOn_const.intervalIntegrable_of_Icc h2S
    have hmono : (∫ t : ℝ in (2 : ℝ)..S, (Real.log t)⁻¹) ≤
        ∫ t : ℝ in (2 : ℝ)..S, (Real.log 2)⁻¹ := by
      apply intervalIntegral.integral_mono_on h2S hf hg
      intro t ht
      have ht2 : 2 ≤ t := ht.1
      have hlogt : Real.log 2 ≤ Real.log t :=
        Real.log_le_log (by norm_num) ht2
      simpa [one_div] using one_div_le_one_div_of_le hlog2pos hlogt
    calc
      (∫ t : ℝ in (2 : ℝ)..S, (Real.log t)⁻¹) ≤
          ∫ t : ℝ in (2 : ℝ)..S, (Real.log 2)⁻¹ := hmono
      _ = (S - 2) / Real.log 2 := by
        simp [smul_eq_mul, div_eq_mul_inv]
      _ ≤ S / Real.log 2 := by
        apply (div_le_div_iff_of_pos_right hlog2pos).mpr
        linarith
  -- Second block: `1/log t ≤ 1/log S`.
  have hsecond : (∫ t : ℝ in S..Z, (Real.log t)⁻¹) ≤ (Z - S) / Real.log S := by
    have hf : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume S Z := hIntSZ
    have hg : IntervalIntegrable (fun _ : ℝ => (Real.log S)⁻¹) volume S Z :=
      continuousOn_const.intervalIntegrable_of_Icc hSZ'
    have hmono : (∫ t : ℝ in S..Z, (Real.log t)⁻¹) ≤
        ∫ t : ℝ in S..Z, (Real.log S)⁻¹ := by
      apply intervalIntegral.integral_mono_on hSZ' hf hg
      intro t ht
      have hlogt : Real.log S ≤ Real.log t :=
        Real.log_le_log hSpos ht.1
      simpa [one_div] using one_div_le_one_div_of_le hSlogpos hlogt
    calc
      (∫ t : ℝ in S..Z, (Real.log t)⁻¹) ≤
          ∫ t : ℝ in S..Z, (Real.log S)⁻¹ := hmono
      _ = (Z - S) / Real.log S := by
        simp [smul_eq_mul, div_eq_mul_inv]
  have hlogS : Real.log S = Real.log Z / 2 := Real.log_sqrt hZpos.le
  have hsecond' : (∫ t : ℝ in S..Z, (Real.log t)⁻¹) ≤ 2 * Z / Real.log Z := by
    have h1 : (Z - S) / Real.log S = 2 * (Z - S) / Real.log Z := by
      rw [hlogS]
      field_simp
    have h2 : 2 * (Z - S) / Real.log Z ≤ 2 * Z / Real.log Z := by
      apply div_le_div_of_nonneg_right _ hlogpos.le
      linarith
    exact hsecond.trans (by rw [h1]; exact h2)
  have hfirst' : (∫ t : ℝ in (2 : ℝ)..S, (Real.log t)⁻¹) ≤ Z / Real.log Z := by
    -- `S / log 2 ≤ 2 * S ≤ Z / log Z`.
    have hSlog2 : S / Real.log 2 ≤ 2 * S := by
      have h1 : (1 : ℝ) / Real.log 2 ≤ 2 := by
        calc (1 : ℝ) / Real.log 2 ≤ (1 : ℝ) / 0.5 :=
              one_div_le_one_div_of_le (by norm_num) hhalf
          _ = 2 := by norm_num
      have hinv : (Real.log 2)⁻¹ ≤ 2 := by
        rw [inv_eq_one_div]
        exact h1
      calc
        S / Real.log 2 = S * (Real.log 2)⁻¹ := by ring
        _ ≤ S * 2 := mul_le_mul_of_nonneg_left hinv hSpos.le
        _ = 2 * S := by ring
    have h2S_le : 2 * S ≤ Z / Real.log Z := by
      -- `2 * log Z ≤ S` from `(log Z)^2 ≤ S` and `2 ≤ log Z`.
      have h2log : 2 * Real.log Z ≤ S := by
        have hsq' : Real.log Z * Real.log Z ≤ S := by
          simpa [pow_two] using hsq
        have hle : 2 * Real.log Z ≤ Real.log Z * Real.log Z := by
          have := mul_le_mul_of_nonneg_right hlog2 hlogpos.le
          simpa [mul_comm] using this
        linarith
      have hSpos' : 0 < S := hSpos
      have hZZ : S * S = Z := Real.mul_self_sqrt hZpos.le
      rw [le_div_iff₀ hlogpos]
      nlinarith [h2log, hSpos', hZZ]
    exact hfirst.trans (hSlog2.trans h2S_le)
  calc
    li Z = (∫ t : ℝ in (2 : ℝ)..S, (Real.log t)⁻¹) +
        (∫ t : ℝ in S..Z, (Real.log t)⁻¹) := by rw [hli, hsplit]
    _ ≤ Z / Real.log Z + 2 * Z / Real.log Z := add_le_add hfirst' hsecond'
    _ = 3 * Z / Real.log Z := by ring

/-- `sqrt y ≤ a * y` once `y ≥ (1/a)^2`. -/
theorem sqrt_le_mul_of_ge (a y : ℝ) (ha : 0 < a)
    (hy : (1 / a) ^ 2 ≤ y) (hy0 : 0 < y) :
    Real.sqrt y ≤ a * y := by
  have ha2 : (0 : ℝ) < 1 / a := by positivity
  have h_sqrt_ge : 1 / a ≤ Real.sqrt y := by
    have h_eq : (1 / a) = Real.sqrt ((1 / a) ^ 2) :=
      (Real.sqrt_sq ha2.le).symm
    rw [h_eq]
    exact Real.sqrt_le_sqrt hy
  have h1_le : (1 : ℝ) ≤ a * Real.sqrt y := by
    have hmul := mul_le_mul_of_nonneg_left h_sqrt_ge ha.le
    have hcancel : a * (1 / a) = 1 := mul_one_div_cancel ha.ne'
    linarith [hmul, hcancel]
  have h_eq_y : y = Real.sqrt y * Real.sqrt y :=
    (Real.mul_self_sqrt hy0.le).symm
  calc Real.sqrt y = 1 * Real.sqrt y := by ring
    _ ≤ (a * Real.sqrt y) * Real.sqrt y :=
      mul_le_mul_of_nonneg_right h1_le (Real.sqrt_nonneg _)
    _ = a * y := by
      conv_rhs => rw [h_eq_y]
      ring

/-- `a * y ≤ y^2` once `a ≤ y` and `0 ≤ y`. -/
theorem mul_le_sq_of_ge (a y : ℝ) (hay : a ≤ y) (hy0 : 0 ≤ y) :
    a * y ≤ y ^ 2 := by
  calc a * y ≤ y * y := mul_le_mul_of_nonneg_right hay hy0
    _ = y ^ 2 := by ring

/-- Log sandwich from sqrt/square bounds. -/
theorem log_sandwich_of_bounds (a y : ℝ) (haypos : 0 < a * y) (hy1 : 1 ≤ y)
    (hsqrt : Real.sqrt y ≤ a * y) (hsq : a * y ≤ y ^ 2) :
    Real.log y / 2 ≤ Real.log (a * y) ∧ Real.log (a * y) ≤ 2 * Real.log y := by
  have hypos : 0 < y := by linarith
  have hlog_sqrt_le : Real.log (Real.sqrt y) ≤ Real.log (a * y) :=
    Real.log_le_log (Real.sqrt_pos.mpr hypos) hsqrt
  have hlog_sqrt_eq : Real.log (Real.sqrt y) = Real.log y / 2 :=
    Real.log_sqrt hypos.le
  have hlower : Real.log y / 2 ≤ Real.log (a * y) :=
    hlog_sqrt_eq ▸ hlog_sqrt_le
  have hupper : Real.log (a * y) ≤ 2 * Real.log y := by
    have hle : Real.log (a * y) ≤ Real.log (y ^ 2) :=
      Real.log_le_log haypos hsq
    rw [Real.log_pow] at hle
    simpa using hle
  exact ⟨hlower, hupper⟩

/-- First error `K*Z/logZ^3 ≤ (Z-Y)/(4*logZ)` from `logZ^2 ≥ 4*K*b/d`. -/
theorem error_Z_le (K b d y logZ : ℝ) (_hK : 0 < K) (_hb : 0 < b) (hd : 0 < d)
    (hy : 0 < y) (hlog : 0 < logZ) (hlog2 : 4 * K * b / d ≤ logZ ^ 2) :
    K * (b * y) / (logZ ^ 3) ≤ (d * y) / (4 * logZ) := by
  have hlog3 : (0 : ℝ) < logZ ^ 3 := pow_pos hlog 3
  have h4log : (0 : ℝ) < 4 * logZ := by positivity
  rw [div_le_div_iff₀ hlog3 h4log]
  have hpow : logZ ^ 3 = logZ ^ 2 * logZ := by ring
  rw [hpow]
  have hdpos : (0 : ℝ) < d := hd
  have hylog : (0 : ℝ) ≤ y * logZ := (mul_nonneg hy.le hlog.le)
  have hmain : 4 * K * b ≤ d * logZ ^ 2 := by
    rw [div_le_iff₀ hd] at hlog2
    linarith [hlog2]
  nlinarith [hmain, hylog, hlog.le, hy.le, mul_nonneg hy.le hlog.le,
    mul_le_mul_of_nonneg_left hmain hylog]

theorem error_Y_le (K a d y logY logZ : ℝ) (hK : 0 < K) (ha : 0 < a)
    (hd : 0 < d) (hy : 0 < y) (hlogY : 0 < logY) (hlogZ : 0 < logZ)
    (hle : logZ ≤ 4 * logY) (hlog2 : 16 * K * a / d ≤ logY ^ 2) :
    K * (a * y) / (logY ^ 3) ≤ (d * y) / (4 * logZ) := by
  have hlog3Y : (0 : ℝ) < logY ^ 3 := pow_pos hlogY _
  have h4logZ : (0 : ℝ) < 4 * logZ := by positivity
  rw [div_le_div_iff₀ hlog3Y h4logZ]
  have hpowY : logY ^ 3 = logY ^ 2 * logY := by ring
  rw [hpowY]
  have hmain : 16 * K * a ≤ d * logY ^ 2 := by
    rw [div_le_iff₀ hd] at hlog2
    linarith [hlog2]
  -- `4*K*a*logZ ≤ d*logY^2*logY /... `; use `logZ ≤ 4*logY`.
  have hypos : (0 : ℝ) ≤ y := hy.le
  have hlogYpos : (0 : ℝ) ≤ logY := hlogY.le
  nlinarith [hmain, hle, hypos, hlogYpos, hlogZ.le,
    mul_nonneg hypos hlogYpos, sq_nonneg logY, sq_nonneg logZ,
    mul_le_mul_of_nonneg_left hle (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * K * a) hypos)]

end Erdos821.P7Win

namespace Erdos821.P7Core
open Erdos821.Blueprint

theorem PrimeWindowHarmonicTask_proof : PrimeWindowHarmonicTask := by
  intro hC a b ha hab
  have hb : 0 < b := lt_trans ha hab
  have hd_pos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨K, hK, hP⟩ := Erdos821.P7Win.prime_count_li_accuracy hC
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hP
  obtain ⟨T₁, hT₁⟩ :=
    Filter.eventually_atTop.mp
      (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 : ℝ)
        (show (0 : ℝ) < 1 / 2 by norm_num))
  -- Constants.
  set d : ℝ := b - a with hd
  have hd0 : 0 < d := hd_pos
  set cmin : ℝ := d / (4 * b) with hcmin
  set cmax : ℝ := 8 * b / a with hcmax
  have hcmin_pos : 0 < cmin := by
    dsimp [cmin]
    positivity
  have hcmax_pos : 0 < cmax := by
    dsimp [cmax]
    positivity
  set B1 : ℝ := 4 * K * b / d with hB1
  set B2 : ℝ := 16 * K * a / d with hB2
  set B3 : ℝ := K with hB3
  have hB1_pos : 0 < B1 := by dsimp [B1]; positivity
  have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
  have hB3_pos : 0 < B3 := by dsimp [B3]; exact hK
  set L : ℝ := 2 * Real.sqrt B1 + 2 * Real.sqrt B2 + 2 * Real.sqrt B3 + 4 with hL
  have hL4 : 4 ≤ L := by
    dsimp [L]
    have h1 : (0 : ℝ) ≤ 2 * Real.sqrt B1 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * Real.sqrt B2 := by positivity
    have h3 : (0 : ℝ) ≤ 2 * Real.sqrt B3 := by positivity
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hLB1 : 2 * Real.sqrt B1 ≤ L := by
    dsimp [L]
    have h2 : (0 : ℝ) ≤ 2 * Real.sqrt B2 := by positivity
    have h3 : (0 : ℝ) ≤ 2 * Real.sqrt B3 := by positivity
    linarith
  have hLB2 : 2 * Real.sqrt B2 ≤ L := by
    dsimp [L]
    have h1 : (0 : ℝ) ≤ 2 * Real.sqrt B1 := by positivity
    have h3 : (0 : ℝ) ≤ 2 * Real.sqrt B3 := by positivity
    linarith
  have hLB3 : 2 * Real.sqrt B3 ≤ L := by
    dsimp [L]
    have h1 : (0 : ℝ) ≤ 2 * Real.sqrt B1 := by positivity
    have h2 : (0 : ℝ) ≤ 2 * Real.sqrt B2 := by positivity
    linarith
  refine ⟨cmin, cmax, hcmin_pos, hcmax_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Y₀ / a),
    Filter.eventually_ge_atTop (Y₀ / b),
    Filter.eventually_ge_atTop (2 / a),
    Filter.eventually_ge_atTop (2 / b),
    Filter.eventually_ge_atTop (T₁ / a),
    Filter.eventually_ge_atTop (T₁ / b),
    Filter.eventually_ge_atTop ((1 / a) ^ 2),
    Filter.eventually_ge_atTop ((1 / b) ^ 2),
    Filter.eventually_ge_atTop a,
    Filter.eventually_ge_atTop b,
    Filter.eventually_ge_atTop (Real.exp L)] with y hyY0a hyY0b hy2a hy2b hyT1a hyT1b
      hySqA hySqB hya hyb hyExp
  -- Basic positivity.
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos L) hyExp
  have hY : 0 < a * y := mul_pos ha hypos
  have hZ : 0 < b * y := mul_pos hb hypos
  have h1y : 1 ≤ y := le_trans (Real.one_le_exp hL0) hyExp
  set Y : ℝ := a * y with hYdef
  set Z : ℝ := b * y with hZdef
  have hYZ : Y ≤ Z := by
    dsimp [Y, Z]
    exact mul_le_mul_of_nonneg_right hab.le hypos.le
  have hY0Y : Y₀ ≤ Y := by
    have h : Y₀ / a ≤ y := hyY0a
    have h' : Y₀ ≤ y * a := (div_le_iff₀ ha).mp h
    simpa [mul_comm, hYdef] using h'
  have hY0Z : Y₀ ≤ Z := by
    have h : Y₀ / b ≤ y := hyY0b
    have h' : Y₀ ≤ y * b := (div_le_iff₀ hb).mp h
    simpa [mul_comm, hZdef] using h'
  have h2Y : 2 ≤ Y := by
    have h : 2 / a ≤ y := hy2a
    have h' : 2 ≤ y * a := (div_le_iff₀ ha).mp h
    simpa [mul_comm, hYdef] using h'
  have h2Z : 2 ≤ Z := by
    have h : 2 / b ≤ y := hy2b
    have h' : 2 ≤ y * b := (div_le_iff₀ hb).mp h
    simpa [mul_comm, hZdef] using h'
  have hT1Y : T₁ ≤ Y := by
    have h : T₁ / a ≤ y := hyT1a
    have h' : T₁ ≤ y * a := (div_le_iff₀ ha).mp h
    simpa [mul_comm, hYdef] using h'
  have hT1Z : T₁ ≤ Z := by
    have h : T₁ / b ≤ y := hyT1b
    have h' : T₁ ≤ y * b := (div_le_iff₀ hb).mp h
    simpa [mul_comm, hZdef] using h'
  have hLogY : L ≤ Real.log y := (Real.le_log_iff_exp_le hypos).mpr hyExp
  have hLpos : 0 < L := by linarith only [hL4]
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hLpos hLogY
  have hlogy1 : 1 ≤ Real.log y :=
    le_trans (by linarith only [hL4] : (1 : ℝ) ≤ L) hLogY
  -- Sqrt/square bounds and log sandwich.
  have hsqrtA : Real.sqrt y ≤ a * y :=
    Erdos821.P7Win.sqrt_le_mul_of_ge a y ha hySqA hypos
  have hsqrtB : Real.sqrt y ≤ b * y :=
    Erdos821.P7Win.sqrt_le_mul_of_ge b y hb hySqB hypos
  have hsqA : a * y ≤ y ^ 2 :=
    Erdos821.P7Win.mul_le_sq_of_ge a y hya hypos.le
  have hsqB : b * y ≤ y ^ 2 :=
    Erdos821.P7Win.mul_le_sq_of_ge b y hyb hypos.le
  obtain ⟨hlogY_lo, hlogY_hi⟩ :=
    Erdos821.P7Win.log_sandwich_of_bounds a y hY h1y hsqrtA hsqA
  obtain ⟨hlogZ_lo, hlogZ_hi⟩ :=
    Erdos821.P7Win.log_sandwich_of_bounds b y hZ h1y hsqrtB hsqB
  have hlogY_pos : 0 < Real.log Y :=
    lt_of_lt_of_le (div_pos hlogy_pos (by norm_num)) hlogY_lo
  have hlogZ_pos : 0 < Real.log Z :=
    lt_of_lt_of_le (div_pos hlogy_pos (by norm_num)) hlogZ_lo
  have hlogY2 : 2 ≤ Real.log Y :=
    le_trans (by linarith only [hL4] : (2 : ℝ) ≤ L / 2)
      (le_trans (by linarith only [hLogY] : L / 2 ≤ Real.log y / 2) hlogY_lo)
  have hlogZ2 : 2 ≤ Real.log Z :=
    le_trans (by linarith only [hL4] : (2 : ℝ) ≤ L / 2)
      (le_trans (by linarith only [hLogY] : L / 2 ≤ Real.log y / 2) hlogZ_lo)
  have hlogZ_le_4Y : Real.log Z ≤ 4 * Real.log Y := by
    have h1 : Real.log y ≤ 2 * Real.log Y := by linarith only [hlogY_lo]
    linarith only [hlogZ_hi, h1]
  -- `log^2 ≥ B` from `log y ≥ L`.
  have hlogY_ge_sqrtB2 : Real.sqrt B2 ≤ Real.log Y := by
    have h1 : Real.sqrt B2 ≤ L / 2 := by linarith only [hLB2]
    have h2 : L / 2 ≤ Real.log Y := by
      have h3 : L / 2 ≤ Real.log y / 2 := by linarith only [hLogY]
      linarith only [h3, hlogY_lo]
    linarith only [h1, h2]
  have hlogZ_ge_sqrtB1 : Real.sqrt B1 ≤ Real.log Z := by
    have h1 : Real.sqrt B1 ≤ L / 2 := by linarith only [hLB1]
    have h2 : L / 2 ≤ Real.log Z := by
      have h3 : L / 2 ≤ Real.log y / 2 := by linarith only [hLogY]
      linarith only [h3, hlogZ_lo]
    linarith only [h1, h2]
  have hlogZ_ge_sqrtB3 : Real.sqrt B3 ≤ Real.log Z := by
    have h1 : Real.sqrt B3 ≤ L / 2 := by linarith only [hLB3]
    have h2 : L / 2 ≤ Real.log Z := by
      have h3 : L / 2 ≤ Real.log y / 2 := by linarith only [hLogY]
      linarith only [h3, hlogZ_lo]
    linarith only [h1, h2]
  have hlogY2_B2 : B2 ≤ Real.log Y ^ 2 := by
    have hle : Real.sqrt B2 ^ 2 ≤ Real.log Y ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hlogY_ge_sqrtB2 2
    rwa [Real.sq_sqrt hB2_pos.le] at hle
  have hlogZ2_B1 : B1 ≤ Real.log Z ^ 2 := by
    have hle : Real.sqrt B1 ^ 2 ≤ Real.log Z ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hlogZ_ge_sqrtB1 2
    rwa [Real.sq_sqrt hB1_pos.le] at hle
  have hlogZ2_B3 : B3 ≤ Real.log Z ^ 2 := by
    have hle : Real.sqrt B3 ^ 2 ≤ Real.log Z ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hlogZ_ge_sqrtB3 2
    rwa [Real.sq_sqrt hB3_pos.le] at hle
  have hB1_eq : 4 * K * b / d ≤ Real.log Z ^ 2 := by simpa [hB1] using hlogZ2_B1
  have hB2_eq : 16 * K * a / d ≤ Real.log Y ^ 2 := by simpa [hB2] using hlogY2_B2
  have hB3_eq : K ≤ Real.log Z ^ 2 := by simpa [hB3] using hlogZ2_B3
  -- OAI square-root bound for `li` upper.
  have hOAI_Z : (Real.log Z) ^ 2 ≤ Real.sqrt Z := by
    have h := hT₁ Z hT1Z
    have hconv1 : (Real.log Z) ^ (2 : ℝ) = (Real.log Z) ^ 2 := by
      have : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
    have hconv2 : Z ^ ((1 : ℝ) / 2) = Real.sqrt Z := (Real.sqrt_eq_rpow Z).symm
    have h' : (Real.log Z) ^ (2 : ℝ) ≤ Z ^ ((1 : ℝ) / 2) := by
      simpa using h
    rwa [hconv1, hconv2] at h'
  have hOAI_Y : (Real.log Y) ^ 2 ≤ Real.sqrt Y := by
    have h := hT₁ Y hT1Y
    have hconv1 : (Real.log Y) ^ (2 : ℝ) = (Real.log Y) ^ 2 := by
      have : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
    have hconv2 : Y ^ ((1 : ℝ) / 2) = Real.sqrt Y := (Real.sqrt_eq_rpow Y).symm
    have h' : (Real.log Y) ^ (2 : ℝ) ≤ Y ^ ((1 : ℝ) / 2) := by
      simpa using h
    rwa [hconv1, hconv2] at h'
  have hsqrtZ2 : 2 ≤ Real.sqrt Z := by
    have h4 : (4 : ℝ) ≤ Real.log Z ^ 2 := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ Real.log Z ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hlogZ2 2
    linarith only [hOAI_Z, h4]
  have hsqrtZZ : Real.sqrt Z ≤ Z := by
    have h1Z : (1 : ℝ) ≤ Z := by linarith only [h2Z]
    have hZZ : Z ≤ Z ^ 2 := by
      calc Z = Z * 1 := by ring
        _ ≤ Z * Z := mul_le_mul_of_nonneg_left h1Z (by linarith only [h2Z])
        _ = Z ^ 2 := by ring
    have h0Z : (0 : ℝ) ≤ Z := by linarith only [h2Z]
    have := (Real.sqrt_le_left h0Z).mpr hZZ
    simpa using this
  have hliZ : Erdos821.Blueprint.li Z ≤ 3 * Z / Real.log Z :=
    Erdos821.P7Win.li_upper_three Z h2Z hsqrtZ2 hsqrtZZ hlogZ2 hOAI_Z
  -- PNT errors.
  have herrY := hY₀ Y hY0Y
  have herrZ := hY₀ Z hY0Z
  have heY_eq : K * Y * Real.log Y ^ (-3 : ℝ) = K * Y / (Real.log Y ^ 3) := by
    rw [Erdos821.P7Win.rpow_neg_three_eq Y hlogY_pos]
    ring
  have heZ_eq : K * Z * Real.log Z ^ (-3 : ℝ) = K * Z / (Real.log Z ^ 3) := by
    rw [Erdos821.P7Win.rpow_neg_three_eq Z hlogZ_pos]
    ring
  rw [heY_eq] at herrY
  rw [heZ_eq] at herrZ
  have hZY : Y ≤ Z := hYZ
  have hli_lower := Erdos821.P7Win.li_interval_lower Y Z h2Y hZY
  have hcard_lower := Erdos821.P7Win.interval_card_lower Y Z
    (K * Y / (Real.log Y ^ 3)) (K * Z / (Real.log Z ^ 3)) hZY herrY herrZ
  -- Main term and quarter errors.
  have hZY_lt : Y < Z := by
    dsimp [Y, Z]
    exact mul_lt_mul_of_pos_right hab hypos
  have hMpos : 0 < (Z - Y) / Real.log Z :=
    div_pos (sub_pos.mpr hZY_lt) hlogZ_pos
  have heZ_le : K * Z / (Real.log Z ^ 3) ≤ (Z - Y) / (4 * Real.log Z) := by
    have hZZ' : Z = b * y := rfl
    have hZY' : Z - Y = d * y := by dsimp [Y, Z, d]; ring
    rw [hZZ', hZY']
    exact Erdos821.P7Win.error_Z_le K b d y (Real.log Z) hK hb hd0 hypos
      hlogZ_pos hB1_eq
  have heY_le : K * Y / (Real.log Y ^ 3) ≤ (Z - Y) / (4 * Real.log Z) := by
    have hYY' : Y = a * y := rfl
    have hZY' : Z - Y = d * y := by dsimp [Y, Z, d]; ring
    rw [hYY', hZY']
    exact Erdos821.P7Win.error_Y_le K a d y (Real.log Y) (Real.log Z) hK ha hd0
      hypos hlogY_pos hlogZ_pos hlogZ_le_4Y hB2_eq
  have hcard_half : (Z - Y) / (2 * Real.log Z) ≤
      (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) := by
    have h1 : (Z - Y) / Real.log Z - K * Z / (Real.log Z ^ 3) -
        K * Y / (Real.log Y ^ 3) ≤
        (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) := by
      linarith only [hcard_lower, hli_lower]
    have h2 : (Z - Y) / (2 * Real.log Z) =
        (Z - Y) / Real.log Z - (Z - Y) / (4 * Real.log Z) -
          (Z - Y) / (4 * Real.log Z) := by
      ring
    linarith only [h1, heZ_le, heY_le, h2]
  -- Lower reciprocal mass.
  have hsum_ge := Erdos821.P7Win.window_sum_ge_card_div Y Z hZ
  have hcard_div : (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) / Z ≤
      ∑ p ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := hsum_ge
  have hlower_main : d / (2 * b * Real.log Z) ≤
      ∑ p ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
    have h1 : (Z - Y) / (2 * Real.log Z) / Z = d / (2 * b * Real.log Z) := by
      dsimp [Y, Z, d]
      field_simp [hypos.ne', hb.ne', hlogZ_pos.ne']
    have h2 : (Z - Y) / (2 * Real.log Z) / Z ≤
        ∑ p ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
      calc (Z - Y) / (2 * Real.log Z) / Z ≤
          (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) / Z :=
            div_le_div_of_nonneg_right hcard_half hZ.le
        _ ≤ _ := hcard_div
    rwa [h1] at h2
  have hlogZ_le_2y : Real.log Z ≤ 2 * Real.log y := hlogZ_hi
  have hlower : cmin / Real.log y ≤
      ∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
    have h1 : cmin / Real.log y = d / (4 * b * Real.log y) := by dsimp [cmin]; ring
    have h2 : d / (4 * b * Real.log y) ≤ d / (2 * b * Real.log Z) := by
      have hpos : (0 : ℝ) < d / (2 * b) := by positivity
      have hinv : (1 : ℝ) / (2 * Real.log y) ≤ (1 : ℝ) / Real.log Z :=
        one_div_le_one_div_of_le hlogZ_pos hlogZ_hi
      calc d / (4 * b * Real.log y) = (d / (2 * b)) * ((1 : ℝ) / (2 * Real.log y)) := by
            ring
        _ ≤ (d / (2 * b)) * ((1 : ℝ) / Real.log Z) :=
          mul_le_mul_of_nonneg_left hinv hpos.le
        _ = d / (2 * b * Real.log Z) := by ring
    have h3 : d / (2 * b * Real.log Z) ≤
        ∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
      simpa [Y, Z] using hlower_main
    linarith only [h1, h2, h3]
  -- Upper reciprocal mass via total count.
  have hY1 : 1 ≤ ⌈Y⌉₊ := by
    have h1Y : (1 : ℝ) ≤ Y := by linarith only [h2Y]
    have hle : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := le_trans h1Y (Nat.le_ceil Y)
    have hcast : ((1 : ℕ) : ℝ) ≤ (⌈Y⌉₊ : ℝ) := by simpa using hle
    exact_mod_cast hcast
  have hcard_up := Erdos821.P7Win.icc_card_le_primesUpTo Y Z hY1
  have hsum_le := Erdos821.P7Win.window_sum_le_card_div Y Z (by dsimp [Y]; exact hY)
  have hpiZ_le : ((primesUpTo Z).card : ℝ) ≤ 4 * Z / Real.log Z := by
    have hle : ((primesUpTo Z).card : ℝ) - li Z ≤ K * Z / (Real.log Z ^ 3) :=
      (abs_le.mp herrZ).2
    have heZ_le_up : K * Z / (Real.log Z ^ 3) ≤ Z / Real.log Z := by
      have hlog2 : K ≤ Real.log Z ^ 2 := by simpa [hB3] using hB3_eq
      have hlog3 : (0 : ℝ) < Real.log Z ^ 3 := pow_pos hlogZ_pos 3
      have h1log : (0 : ℝ) < Real.log Z := hlogZ_pos
      have h1 : K / (Real.log Z ^ 3) ≤ 1 / Real.log Z := by
        rw [div_le_div_iff₀ hlog3 h1log]
        have hpow : Real.log Z ^ 3 = Real.log Z ^ 2 * Real.log Z := by ring
        rw [hpow]
        have hle' : K * Real.log Z ≤ Real.log Z ^ 2 * Real.log Z :=
          mul_le_mul_of_nonneg_right hlog2 h1log.le
        simpa using hle'
      calc K * Z / (Real.log Z ^ 3) = Z * (K / (Real.log Z ^ 3)) := by ring
        _ ≤ Z * (1 / Real.log Z) :=
          mul_le_mul_of_nonneg_left h1 hZ.le
        _ = Z / Real.log Z := by ring
    have hle2 : ((primesUpTo Z).card : ℝ) - li Z ≤ Z / Real.log Z :=
      le_trans hle heZ_le_up
    calc ((primesUpTo Z).card : ℝ)
        = li Z + (((primesUpTo Z).card : ℝ) - li Z) := by ring
      _ ≤ 3 * Z / Real.log Z + Z / Real.log Z := add_le_add hliZ hle2
      _ = 4 * Z / Real.log Z := by ring
  have hupper_main : ∑ p ∈ (Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      4 * b / (a * Real.log Z) := by
    have h1 : (((Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) / Y ≤
        4 * b / (a * Real.log Z) := by
      have hcard : (((Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) ≤
          4 * Z / Real.log Z := le_trans (by exact_mod_cast hcard_up) hpiZ_le
      have hYeq : Y = a * y := rfl
      have hZeq : Z = b * y := rfl
      have hYpos : 0 < Y := by rw [hYeq]; exact hY
      have hle : (((Finset.Icc ⌈Y⌉₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) / Y ≤
          (4 * Z / Real.log Z) / Y :=
        (div_le_div_iff_of_pos_right hYpos).mpr hcard
      have heq : (4 * Z / Real.log Z) / Y = 4 * b / (a * Real.log Z) := by
        rw [hYeq, hZeq]
        field_simp [hypos.ne', ha.ne', hb.ne', hlogZ_pos.ne']
      rwa [heq] at hle
    exact le_trans hsum_le h1
  have hupper : ∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      cmax / Real.log y := by
    have h1 : (4 * b / (a * Real.log Z)) ≤ cmax / Real.log y := by
      dsimp [cmax]
      have hpos : (0 : ℝ) < 4 * b / a := by positivity
      have hinv : (1 : ℝ) / Real.log Z ≤ 2 / Real.log y := by
        have hle : Real.log y / 2 ≤ Real.log Z := hlogZ_lo
        have hpos2 : (0 : ℝ) < Real.log y / 2 := div_pos hlogy_pos (by norm_num)
        have h1 : (1 : ℝ) / Real.log Z ≤ (1 : ℝ) / (Real.log y / 2) :=
          one_div_le_one_div_of_le hpos2 hle
        have heq : (1 : ℝ) / (Real.log y / 2) = 2 / Real.log y := by ring
        rwa [heq] at h1
      calc 4 * b / (a * Real.log Z) = (4 * b / a) * ((1 : ℝ) / Real.log Z) := by
            ring
        _ ≤ (4 * b / a) * (2 / Real.log y) :=
          mul_le_mul_of_nonneg_left hinv hpos.le
        _ = 8 * b / a / Real.log y := by ring
    have h2 : ∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ≤
        4 * b / (a * Real.log Z) := by simpa [Y, Z] using hupper_main
    linarith only [h1, h2]
  exact ⟨hlower, hupper⟩

example : PrimeWindowHarmonicTask = PrimeWindowHarmonicTask := rfl

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.ConditionalBounds
section
noncomputable section
open Filter

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem polynomial_lower_of_comparison (x ell Q P m c CQ : ℝ)
    (hx : 0 < x) (hell : 0 < ell) (hc : 0 < c)
    (hconstant : 1 / ell ≤ c) (hQ : ell ^ (-CQ) ≤ Q) (hP : 1 ≤ P)
    (hm : c * (x / ell) * Q * P ≤ m) :
    x * ell ^ (-(CQ + 2)) ≤ m := by
  have hX : 0 ≤ x / ell := by positivity
  have hQ0 : 0 ≤ Q := (Real.rpow_pos_of_pos hell _).le.trans hQ
  have heq : x * ell ^ (-(CQ + 2)) = (1 / ell) * (x / ell) * ell ^ (-CQ) := by
    rw [show -(CQ + 2) = -CQ + (-1) + (-1) by ring,
      Real.rpow_add hell, Real.rpow_add hell, Real.rpow_neg_one]
    ring
  rw [heq]
  calc
    _ ≤ c * (x / ell) * ell ^ (-CQ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconstant hX) (by positivity)
    _ ≤ c * (x / ell) * Q :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = (c * (x / ell) * Q) * 1 := by ring
    _ ≤ c * (x / ell) * Q * P :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ m := hm

theorem candidateMassTask_of_helpers
    (hwindow : FreeWindowBoundsTask) (hprime : PrimeWindowHarmonicTask)
    (hplace : CandidatePlacementTask) (hprefix : PrefixHarmonicTask)
    (hqlower : HarmonicQLowerTask) : CandidateMassTask := by
  intro hc δ C hC
  obtain ⟨cmin, cmax, hmin, hmax, hcomp⟩ :=
    candidate_mass_comparison_of_tasks hwindow hprime hplace hprefix hc δ C hC
  obtain ⟨CQ, _, hQ⟩ := hqlower hc C.bands hC.1
  refine ⟨CQ + 2, cmin, cmax, hmin, hmax, ?_⟩
  intro jstar hj
  filter_upwards [hcomp jstar hj, hQ jstar, geometry_harmonicP_ge_one C δ hC,
    eventually_gt_atTop 0,
    Erdos821.S56Core.tendsto_L.eventually (eventually_ge_atTop (max 1 (1 / cmin)))]
    with x hm hQx hPx hx hL
  have hLpos : 0 < L x := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hcL : 1 / L x ≤ cmin := by
    apply (div_le_iff₀ hLpos).mpr
    have h := (div_le_iff₀ hmin).mp ((le_max_right _ _).trans hL)
    simpa only [mul_comm] using h
  exact ⟨polynomial_lower_of_comparison x (L x) (C.bands.harmonicQ x jstar)
    (C.bands.harmonicP x) (C.mass x jstar) cmin CQ hx hLpos hmin hcL hQx hPx hm.1,
    hm.1, hm.2⟩

theorem candidate_bounds_of_helpers
    (hwindow : FreeWindowBoundsTask) (hprime : PrimeWindowHarmonicTask)
    (hplace : CandidatePlacementTask) (hprefix : PrefixHarmonicTask)
    (hqlower : HarmonicQLowerTask) :
    Erdos821.Blueprint.candidate_bounds_statement :=
  candidate_bounds_of_massTask
    (candidateMassTask_of_helpers hwindow hprime hplace hprefix hqlower)

example (hwindow : FreeWindowBoundsTask) (hprime : PrimeWindowHarmonicTask)
    (hplace : CandidatePlacementTask) (hprefix : PrefixHarmonicTask)
    (hqlower : HarmonicQLowerTask) : Erdos821.Blueprint.candidate_bounds_statement :=
  candidate_bounds_of_helpers hwindow hprime hplace hprefix hqlower

theorem candidate_bounds_of_pending_helpers
    (hwindow : FreeWindowBoundsTask) (hplace : CandidatePlacementTask)
    (hprefix : PrefixHarmonicTask) (hqlower : HarmonicQLowerTask) :
    Erdos821.Blueprint.candidate_bounds_statement :=
  candidate_bounds_of_helpers hwindow PrimeWindowHarmonicTask_proof hplace hprefix hqlower

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7Prefix.PrefixHarmonicTask
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Prefix
open Erdos821.Blueprint Erdos821.Blueprint.Analytic
open Erdos821.P7Core
open Erdos970.Mertens

def primeInterval (a b y : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp (a * y)⌋₊ ⌊Real.exp (b * y)⌋₊).filter Nat.Prime

theorem primeInterval_sum_eq (a b y : ℝ) (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    (∑ p ∈ primeInterval a b y, (p : ℝ)⁻¹) =
      Real.log (b / a) + E₂p (Real.exp (b * y)) - E₂p (Real.exp (a * y)) := by
  let lo := Real.exp (a * y)
  let hi := Real.exp (b * y)
  have hlohi : lo ≤ hi := Real.exp_le_exp.mpr (by nlinarith)
  have hfl : ⌊lo⌋₊ ≤ ⌊hi⌋₊ := Nat.floor_le_floor hlohi
  have hsplit : (∑ p ∈ primeInterval a b y, (p : ℝ)⁻¹) =
      (∑ p ∈ Finset.Ioc 0 ⌊hi⌋₊ with p.Prime, (1 : ℝ) / p) -
        ∑ p ∈ Finset.Ioc 0 ⌊lo⌋₊ with p.Prime, (1 : ℝ) / p := by
    rw [primeInterval, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
    simp_rw [one_div]
    ring
  have hlogs : Real.log (Real.log hi) - Real.log (Real.log lo) = Real.log (b / a) := by
    simp only [hi, lo, Real.log_exp]
    rw [← Real.log_div (mul_pos (lt_trans ha hab) hy).ne'
      (mul_pos ha hy).ne']
    congr 1
    field_simp
  rw [hsplit, sum_prime_div_eq, sum_prime_div_eq]
  calc
    _ = (Real.log (Real.log hi) - Real.log (Real.log lo)) +
        E₂p hi - E₂p lo := by ring
    _ = _ := by rw [hlogs]

theorem primeInterval_mass_eventually_lower (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ y : ℝ in atTop,
      Real.log (b / a) / 2 ≤ ∑ p ∈ primeInterval a b y, (p : ℝ)⁻¹ := by
  have hb : 0 < b := lt_trans ha hab
  have hratio : 1 < b / a := (lt_div_iff₀ ha).2 (by nlinarith)
  have hlog : 0 < Real.log (b / a) := Real.log_pos hratio
  have hE : Tendsto E₂p atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp E₂p.bound'
  have hEa : Tendsto (fun y : ℝ => E₂p (Real.exp (a * y))) atTop (nhds 0) := by
    apply hE.comp
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  have hEb : Tendsto (fun y : ℝ => E₂p (Real.exp (b * y))) atTop (nhds 0) := by
    apply hE.comp
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)
  have hea : ∀ᶠ y : ℝ in atTop, |E₂p (Real.exp (a * y))| < Real.log (b / a) / 4 := by
    have h := (Metric.tendsto_nhds.mp hEa) (Real.log (b / a) / 4) (by positivity)
    simpa only [Real.dist_eq, sub_zero] using h
  have heb : ∀ᶠ y : ℝ in atTop, |E₂p (Real.exp (b * y))| < Real.log (b / a) / 4 := by
    have h := (Metric.tendsto_nhds.mp hEb) (Real.log (b / a) / 4) (by positivity)
    simpa only [Real.dist_eq, sub_zero] using h
  filter_upwards [hea, heb, eventually_gt_atTop (0 : ℝ)] with y hya hyb hy
  rw [primeInterval_sum_eq a b y ha hab hy]
  rw [abs_lt] at hya hyb
  linarith

theorem filtered_tuple_harmonic_factorization (D : BandData) (x : ℝ) (jstar : ℕ)
    (P : D.Slot x → ℕ → Prop) :
    (∑ z : D.Lists x jstar,
      if ∀ t, P t ((z t).val) then (D.listProduct z : ℝ)⁻¹ else 0) =
      ∏ t : D.Slot x,
        ∑ v ∈ D.slotValues x jstar t,
          if P t v then (v : ℝ)⁻¹ else 0 := by
  classical
  calc
    _ = ∑ z : D.Lists x jstar,
        ∏ t : D.Slot x, (if P t ((z t).val) then ((z t).val : ℝ)⁻¹ else 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hgood : ∀ t, P t ((z t).val)
      · have hinv : (D.listProduct z : ℝ)⁻¹ =
            ∏ t : D.Slot x, ((z t).val : ℝ)⁻¹ := by
          simp only [BandData.listProduct, Nat.cast_prod, Finset.prod_inv_distrib]
        have hprod :
            (∏ t : D.Slot x,
              (if P t ((z t).val) then ((z t).val : ℝ)⁻¹ else 0)) =
              ∏ t : D.Slot x, ((z t).val : ℝ)⁻¹ := by
          apply Finset.prod_congr rfl
          intro t ht
          simp [hgood t]
        simp only [if_pos hgood]
        rw [hinv, hprod]
      · obtain ⟨t, ht⟩ := not_forall.mp hgood
        have hzero :
            (∏ t' : D.Slot x,
              (if P t' ((z t').val) then ((z t').val : ℝ)⁻¹ else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
        simp only [if_neg hgood]
        rw [hzero]
    _ = ∏ t : D.Slot x,
        ∑ v : D.SlotValue x jstar t,
          if P t v.val then (v.val : ℝ)⁻¹ else 0 :=
      (Fintype.prod_sum
        (fun t (v : D.SlotValue x jstar t) =>
          if P t v.val then (v.val : ℝ)⁻¹ else 0)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro t ht
      exact Finset.sum_coe_sort (D.slotValues x jstar t)
        (fun v : ℕ => if P t v then (v : ℝ)⁻¹ else 0)

def prefixSlotCondition (C : CandidateData) (epsilon : ℝ)
    {x : ℝ} (s t : C.bands.Slot x) (p : ℕ) : Prop :=
  t = s ∨ C.prefixLen < t.1.val ∨
    |Real.log p - (C.bands.c₁ + C.bands.c₂) / 2 * C.bands.scale x t.1.val| ≤
      epsilon * C.bands.scale x t.1.val

def restrictedPrefixSlot (C : CandidateData) {x : ℝ}
    (s t : C.bands.Slot x) : Prop :=
  t ≠ s ∧ t.1.val ≤ C.prefixLen

theorem prefixMidpointEvent_iff (C : CandidateData) (epsilon : ℝ)
    {x : ℝ} {jstar : ℕ} (s : C.bands.Slot x) (z : C.bands.Lists x jstar) :
    prefixMidpointEvent C epsilon s z ↔
      ∀ t, prefixSlotCondition C epsilon s t ((z t).val) := by
  constructor
  · intro he t
    by_cases hts : t = s
    · simp [prefixSlotCondition, hts]
    by_cases hpre : C.prefixLen < t.1.val
    · simp [prefixSlotCondition, hts, hpre]
    · have hle : t.1.val ≤ C.prefixLen := Nat.le_of_not_gt hpre
      have hv := he t hts hle
      simp [prefixSlotCondition, hts, hpre, hv]
  · intro hp t hts hle
    have hv := hp t
    simpa [prefixSlotCondition, hts, not_lt_of_ge hle] using hv

theorem restrictedPrefixSlot_card_le (C : CandidateData) (x : ℝ)
    (s : C.bands.Slot x) :
    (Finset.univ.filter (restrictedPrefixSlot C s)).card ≤
      (C.prefixLen + 1) * C.bands.r₀ := by
  classical
  let P : C.bands.Slot x → Prop := fun t => t.1.val ≤ C.prefixLen
  let e : {t : C.bands.Slot x // P t} ↪ Fin (C.prefixLen + 1) × Fin C.bands.r₀ :=
    ⟨fun t => (⟨t.val.1.val, Nat.lt_succ_of_le t.property⟩, t.val.2), by
      intro a b h
      have h₁ : a.val.1.val = b.val.1.val := by
        have hh := congrArg
          (fun q : Fin (C.prefixLen + 1) × Fin C.bands.r₀ => q.1.val) h
        simpa using hh
      have h₂ : a.val.2 = b.val.2 := by
        have hh := congrArg
          (fun q : Fin (C.prefixLen + 1) × Fin C.bands.r₀ => q.2) h
        simpa using hh
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        exact h₁
      · exact h₂⟩
  have hcardP : (Finset.univ.filter P).card ≤
      (C.prefixLen + 1) * C.bands.r₀ := by
    have hcard := Fintype.card_le_of_injective e e.injective
    have heq : Fintype.card {t : C.bands.Slot x // P t} =
        (Finset.univ.filter P).card := by
      apply Fintype.card_of_subtype (Finset.univ.filter P)
      intro t
      simp [P]
    rw [heq] at hcard
    simpa [Fintype.card_prod] using hcard
  have hsub : Finset.univ.filter (restrictedPrefixSlot C s) ⊆ Finset.univ.filter P := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.2
  exact (Finset.card_le_card hsub).trans hcardP

theorem PrefixHarmonicTask_proof : Erdos821.P7Core.PrefixHarmonicTask := by
  intro hc δ C hC epsilon hepsilon hepsilonBand
  rcases hC with ⟨hD, hc₁, hc₂, hratio, hs', hδ, hscaleEventually,
    hprefix, hrest⟩
  let D := C.bands
  let mid : ℝ := (D.c₁ + D.c₂) / 2
  let a : ℝ := mid - epsilon
  let b : ℝ := mid + epsilon
  have hwidth : 0 < D.c₂ - D.c₁ := sub_pos.mpr hD.2.2.1
  have hc₁a : D.c₁ < a := by
    dsimp [a, mid]
    linarith
  have hb₂ : b < D.c₂ := by
    dsimp [b, mid]
    linarith
  have ha : 0 < a := (hD.2.1.trans hc₁a)
  have hab : a < b := by
    dsimp [a, b]
    linarith
  have hmpos : 0 < Real.log (b / a) / 2 := by
    have hratio' : 1 < b / a := (lt_div_iff₀ ha).2 (by linarith)
    exact half_pos (Real.log_pos hratio')
  let m : ℝ := Real.log (b / a) / 2
  have hmEvent : ∀ᶠ y : ℝ in atTop,
      m ≤ ∑ p ∈ primeInterval a b y, (p : ℝ)⁻¹ := by
    simpa [m] using primeInterval_mass_eventually_lower a b ha hab
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hmEvent
  obtain ⟨M, hM, hband⟩ :=
    Erdos821.S56Core.band_harmonic_uniform hc D hD
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let rho : ℝ := D.s' / (2 : ℝ) ^ C.prefixLen
  have hrho : 0 < rho := div_pos hD.2.2.2.1 (by positivity)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hYx : ∀ᶠ x : ℝ in atTop, Y ≤ rho * L x :=
    (hL.const_mul_atTop hrho).eventually_ge_atTop Y
  have hLpos : ∀ᶠ x : ℝ in atTop, 0 < L x :=
    hL.eventually_gt_atTop 0
  have hprefixScale : ∀ᶠ x : ℝ in atTop,
      ∀ i ≤ C.prefixLen, Y ≤ D.scale x i := by
    filter_upwards [hYx, hLpos] with x hYx hLx i hi
    have hpow : (2 : ℝ) ^ i ≤ 2 ^ C.prefixLen :=
      pow_le_pow_right₀ (by norm_num) hi
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg (le_of_lt hD.2.2.2.1) hLx.le) (by positivity : 0 < (2 : ℝ) ^ i) hpow
    have hscaleEq : D.scale x i = D.s' * L x / (2 : ℝ) ^ i := by
      change C.bands.s' * L x / C.bands.ratio ^ i =
        C.bands.s' * L x / (2 : ℝ) ^ i
      rw [hratio]
    calc
      Y ≤ rho * L x := hYx
      _ = D.s' * L x / (2 : ℝ) ^ C.prefixLen := by dsimp [rho]; ring
      _ ≤ D.s' * L x / (2 : ℝ) ^ i := hdiv
      _ = D.scale x i := hscaleEq.symm
  let alpha : ℝ := min 1 (m / M)
  have halphaPos : 0 < alpha := lt_min (by norm_num) (div_pos hmpos hMpos)
  have halpha1 : alpha ≤ 1 := min_le_left _ _
  have halphaM : alpha ≤ m / M := min_le_right _ _
  let N : ℕ := (C.prefixLen + 1) * D.r₀
  let c : ℝ := alpha ^ N
  have hcpos : 0 < c := pow_pos halphaPos _
  refine ⟨c, hcpos, ?_⟩
  intro jstar hjstar
  filter_upwards [hprefixScale, hband, hLpos] with x hxScale hxband hxL
  intro s hs₁ hs₂
  let R : D.Slot x → Prop := restrictedPrefixSlot C s
  let A : D.Slot x → ℝ := fun t =>
    Erdos821.S56Core.reciprocalMass (D.slotValues x jstar t)
  let B : D.Slot x → ℝ := fun t =>
    ∑ v ∈ D.slotValues x jstar t,
      if prefixSlotCondition C epsilon s t v then (v : ℝ)⁻¹ else 0
  have hA_nonneg (t : D.Slot x) : 0 ≤ A t := by
    unfold A Erdos821.S56Core.reciprocalMass
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hrestrictedMass (t : D.Slot x) (ht : R t) : m ≤ B t := by
    change t ≠ s ∧ t.1.val ≤ C.prefixLen at ht
    rcases ht with ⟨hts, htindex⟩
    have hindex_lt : t.1.val < jstar := by omega
    have hindex_ne : t.1.val ≠ jstar := by omega
    have hslotValues : D.slotValues x jstar t = D.band x t.1.val := by
      simp [BandData.slotValues, hindex_ne]
    let y : ℝ := D.scale x t.1.val
    have hypos : 0 < y := by
      dsimp [y]
      exact Erdos821.S56Core.scale_pos D hD x hxL (t.1.val)
    have hylarge : Y ≤ y := by
      exact hxScale t.1.val htindex
    have hIoc : ∀ p, p ∈ primeInterval a b y →
        prefixSlotCondition C epsilon s t p ∧ p ∈ D.slotValues x jstar t := by
      intro p hp
      change p ∈ (Finset.Ioc ⌊Real.exp (a * y)⌋₊ ⌊Real.exp (b * y)⌋₊).filter
        Nat.Prime at hp
      simp only [Finset.mem_filter, Finset.mem_Ioc,
        Nat.floor_lt (Real.exp_pos _).le,
        Nat.le_floor_iff (Real.exp_pos _).le] at hp
      obtain ⟨hinterval, hprime⟩ := hp
      obtain ⟨hplower, hpupper⟩ := hinterval
      have hpPos : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos hprime)
      have hloglower : a * y < Real.log (p : ℝ) :=
        by simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hplower
      have hlogupper : Real.log (p : ℝ) ≤ b * y :=
        by simpa only [Real.log_exp] using Real.log_le_log hpPos hpupper
      have haExpand : a * y = mid * y - epsilon * y := by
        dsimp [a, mid]
        ring
      have hbExpand : b * y = mid * y + epsilon * y := by
        dsimp [b, mid]
        ring
      have hmidpoint :
          |Real.log (p : ℝ) - mid * y| ≤ epsilon * y := by
        apply abs_le.mpr
        constructor <;> linarith
      have hcondition : prefixSlotCondition C epsilon s t p := by
        right
        right
        simpa [y] using hmidpoint
      have hbandLower : Real.exp (D.c₁ * y) ≤ (p : ℝ) := by
        have hle := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hc₁a.le hypos.le)
        exact hle.trans hplower.le
      have hbandUpper : (p : ℝ) ≤ Real.exp (D.c₂ * y) := by
        exact hpupper.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hb₂.le hypos.le))
      have hpband : p ∈ D.band x t.1.val := by
        change p ∈ (Finset.Icc ⌈Real.exp (D.c₁ * y)⌉₊
          ⌊Real.exp (D.c₂ * y)⌋₊).filter Nat.Prime
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.ceil_le.mpr hbandLower,
          (Nat.le_floor_iff (Real.exp_pos _).le).mpr hbandUpper⟩, hprime⟩
      have hpSlot : p ∈ D.slotValues x jstar t := by
        rw [hslotValues]
        exact hpband
      exact ⟨hcondition, hpSlot⟩
    have hsumEq :
        (∑ p ∈ primeInterval a b y, (p : ℝ)⁻¹) =
          ∑ p ∈ primeInterval a b y,
            if prefixSlotCondition C epsilon s t p then (p : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [(hIoc p hp).1]
    have hsumle :
        (∑ p ∈ primeInterval a b y,
          if prefixSlotCondition C epsilon s t p then (p : ℝ)⁻¹ else 0) ≤ B t := by
      unfold B
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (s := primeInterval a b y) (t := D.slotValues x jstar t)
        (fun p hp => (hIoc p hp).2)
      intro p hp hpn
      by_cases hcond : prefixSlotCondition C epsilon s t p
      · simp [hcond]
      · simp [hcond]
    exact (hY y hylarge).trans (by simpa [hsumEq] using hsumle)
  have hA_upper (t : D.Slot x) (ht : R t) : A t ≤ M := by
    change t ≠ s ∧ t.1.val ≤ C.prefixLen at ht
    have hindex_ne : t.1.val ≠ jstar := by omega
    have hslotValues : D.slotValues x jstar t = D.band x t.1.val := by
      simp [BandData.slotValues, hindex_ne]
    have hj : t.1.val ≤ D.last x := Nat.le_of_lt_succ t.1.isLt
    simpa [A, hslotValues] using hxband t.1.val hj
  have hB_eq_A (t : D.Slot x) (ht : ¬ R t) : B t = A t := by
    change ¬(t ≠ s ∧ t.1.val ≤ C.prefixLen) at ht
    have hout : t = s ∨ C.prefixLen < t.1.val := by
      rcases not_and_or.mp ht with heq | hgt
      · left
        by_contra hne
        exact heq hne
      · exact Or.inr (lt_of_not_ge hgt)
    have hcond (v : ℕ) : prefixSlotCondition C epsilon s t v := by
      rcases hout with heq | hgt
      · exact Or.inl heq
      · exact Or.inr (Or.inl hgt)
    unfold A B Erdos821.S56Core.reciprocalMass
    simp [hcond]
  have hfactor (t : D.Slot x) :
      (if R t then alpha else 1) * A t ≤ B t := by
    by_cases ht : R t
    · have hupper := hA_upper t ht
      have hlower := hrestrictedMass t ht
      calc
        (if R t then alpha else 1) * A t = alpha * A t := by simp [ht]
        _ ≤ alpha * M := mul_le_mul_of_nonneg_left hupper halphaPos.le
        _ ≤ m := (le_div_iff₀ hMpos).mp halphaM
        _ ≤ B t := hlower
    · simpa [ht, hB_eq_A t ht]
  have hprodLower :
      c * (∏ t : D.Slot x, A t) ≤ ∏ t : D.Slot x, B t := by
    have hcard := restrictedPrefixSlot_card_le C x s
    have hpow : alpha ^ N ≤ alpha ^ (Finset.univ.filter R).card :=
      pow_le_pow_of_le_one halphaPos.le halpha1 (by simpa [N, R] using hcard)
    have heqProd :
        (∏ t : D.Slot x, (if R t then alpha else 1) * A t) =
          alpha ^ (Finset.univ.filter R).card * ∏ t : D.Slot x, A t := by
      rw [Finset.prod_mul_distrib]
      rw [Finset.prod_ite (s := Finset.univ) (p := R)
        (fun _ : D.Slot x => alpha) (fun _ => (1 : ℝ))]
      simp only [Finset.prod_const, Finset.card_univ, one_pow, mul_one]
    calc
      c * (∏ t : D.Slot x, A t) = alpha ^ N * ∏ t : D.Slot x, A t := rfl
      _ ≤ alpha ^ (Finset.univ.filter R).card * ∏ t : D.Slot x, A t :=
        mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg (fun t _ => hA_nonneg t))
      _ = ∏ t : D.Slot x, (if R t then alpha else 1) * A t := heqProd.symm
      _ ≤ ∏ t : D.Slot x, B t := by
        apply Finset.prod_le_prod₀
        · intro t ht
          by_cases hRt : R t
          · simpa [hRt] using mul_nonneg halphaPos.le (hA_nonneg t)
          · simpa [hRt] using hA_nonneg t
        · intro t ht
          exact hfactor t
  have hfull :
      (∑ z : D.Lists x jstar, (D.listProduct z : ℝ)⁻¹) =
        ∏ t : D.Slot x, A t := by
    rw [Erdos821.S56Core.tuple_harmonic_factorization]
    rfl
  have hevent :
      (∑ z : D.Lists x jstar,
        if prefixMidpointEvent C epsilon s z then (D.listProduct z : ℝ)⁻¹ else 0) =
        ∏ t : D.Slot x, B t := by
    calc
      _ = ∑ z : D.Lists x jstar,
          if (∀ t, prefixSlotCondition C epsilon s t ((z t).val)) then
            (D.listProduct z : ℝ)⁻¹ else 0 := by
        apply Finset.sum_congr rfl
        intro z hz
        by_cases he : prefixMidpointEvent C epsilon s z
        · have hall := (prefixMidpointEvent_iff C epsilon s z).mp he
          simp [he, hall]
        · have hnot : ¬ ∀ t, prefixSlotCondition C epsilon s t ((z t).val) := by
            intro hall
            exact he ((prefixMidpointEvent_iff C epsilon s z).mpr hall)
          by_cases hall : ∀ t, prefixSlotCondition C epsilon s t ((z t).val)
          · exact (hnot hall).elim
          · have hzero :
                (if prefixMidpointEvent C epsilon s z then
                  (D.listProduct z : ℝ)⁻¹ else 0) = 0 := by simp [he]
            rw [hzero]
            by_cases hall' : ∀ t, prefixSlotCondition C epsilon s t ((z t).val)
            · exact (hnot hall').elim
            · rw [if_neg hall']
      _ = ∏ t : D.Slot x,
          ∑ v ∈ D.slotValues x jstar t,
            if prefixSlotCondition C epsilon s t v then (v : ℝ)⁻¹ else 0 :=
        filtered_tuple_harmonic_factorization D x jstar (prefixSlotCondition C epsilon s)
      _ = ∏ t : D.Slot x, B t := rfl
  calc
    c * (∑ z : D.Lists x jstar, (D.listProduct z : ℝ)⁻¹) =
        c * ∏ t : D.Slot x, A t := by rw [hfull]
    _ ≤ ∏ t : D.Slot x, B t := hprodLower
    _ = ∑ z : D.Lists x jstar,
        if prefixMidpointEvent C epsilon s z then (D.listProduct z : ℝ)⁻¹ else 0 :=
      hevent.symm

end Erdos821.P7Prefix

end

end

-- Source module Erdos821.P7HQ.HarmonicQLower
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Hq
open Erdos821.Blueprint Erdos821.Blueprint.Analytic
open Erdos970.Mertens

/-- A fixed logarithmic interval has positive reciprocal prime mass, by the
sharp Mertens error. The interval uses open lower endpoints of floors so it
embeds in the literal ceiling/floor band without an endpoint convention. -/
theorem interval_reciprocal_mass_lower (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ Y : ℝ, ∀ y : ℝ, 0 < y → Y ≤ Real.exp (a * y) →
      Real.log (b / a) / 2 ≤
        ∑ p ∈ Finset.Ioc ⌊Real.exp (a * y)⌋₊ ⌊Real.exp (b * y)⌋₊ with p.Prime,
          (1 : ℝ) / p := by
  have hb : 0 < b := lt_trans ha hab
  have hratio : 1 < b / a := (one_lt_div ha).2 hab
  have hlog : 0 < Real.log (b / a) := Real.log_pos hratio
  have hE : Tendsto E₂p atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp E₂p.bound'
  have hev : ∀ᶠ z in atTop, |E₂p z| < Real.log (b / a) / 4 := by
    have h := (Metric.tendsto_nhds.mp hE) (Real.log (b / a) / 4) (by positivity)
    simpa [Real.dist_eq] using h
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hev
  refine ⟨Y, fun y hy hYlo => ?_⟩
  let lo : ℝ := Real.exp (a * y)
  let hi : ℝ := Real.exp (b * y)
  have hlo_pos : 0 < lo := Real.exp_pos _
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hfloor : ⌊lo⌋₊ ≤ ⌊hi⌋₊ := Nat.floor_le_floor hlohi
  have hsplit :
      (∑ p ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊ with p.Prime, (1 : ℝ) / p) =
        (∑ p ∈ Finset.Ioc 0 ⌊hi⌋₊ with p.Prime, (1 : ℝ) / p) -
          ∑ p ∈ Finset.Ioc 0 ⌊lo⌋₊ with p.Prime, (1 : ℝ) / p := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfloor]
    ring
  have hlogs : Real.log (Real.log hi) - Real.log (Real.log lo) = Real.log (b / a) := by
    dsimp [hi, lo]
    rw [Real.log_exp, Real.log_exp]
    rw [← Real.log_div (mul_ne_zero hb.ne' hy.ne') (mul_ne_zero ha.ne' hy.ne')]
    congr 1
    field_simp
  have helo := hY lo (by simpa [lo] using hYlo)
  have hehi := hY hi (hYlo.trans (by simpa [lo, hi] using hlohi))
  rw [abs_lt] at helo hehi
  rw [hsplit, sum_prime_div_eq, sum_prime_div_eq]
  have hcancel :
      (Real.log (Real.log hi) + M + E₂p hi) -
        (Real.log (Real.log lo) + M + E₂p lo) =
          Real.log (b / a) + E₂p hi - E₂p lo := by
    rw [← hlogs]
    ring
  rw [hcancel]
  nlinarith [helo.1, helo.2, hehi.1, hehi.2]

/-- When a band is at least 6/5 wide, the dyadic group from P7Band embeds
inside the literal prime band. -/
theorem canonical_grp_subset_band (D : BandData) (x : ℝ) (j : ℕ)
    (hc₁ : 0 < D.c₁) (hc₂ : 0 < D.c₂) (hscale : 0 < D.scale x j)
    (hwide : (6 / 5 : ℝ) ≤ D.c₂ / D.c₁) :
    P7Band.grp ((2 / 3 : ℝ) * D.c₁ * D.scale x j) ⊆ D.band x j := by
  let b : ℝ := (2 / 3 : ℝ) * D.c₁ * D.scale x j
  have hb : 0 < b := by dsimp [b]; positivity
  have hlo : (3 / 2 : ℝ) * b = D.c₁ * D.scale x j := by
    dsimp [b]
    ring
  have hlo' : (3 / 2 : ℝ) * ((2 / 3 : ℝ) * D.c₁ * D.scale x j) =
      D.c₁ * D.scale x j := by ring
  have hhi : (9 / 5 : ℝ) * b ≤ D.c₂ * D.scale x j := by
    calc
      (9 / 5 : ℝ) * b = (6 / 5 : ℝ) * (D.c₁ * D.scale x j) := by
        dsimp [b]
        ring
      _ ≤ (D.c₂ / D.c₁) * (D.c₁ * D.scale x j) :=
        mul_le_mul_of_nonneg_right hwide (mul_nonneg hc₁.le hscale.le)
      _ = D.c₂ * D.scale x j := by field_simp [hc₁.ne']
  intro p hp
  obtain ⟨hpprime, hplower, hpupper⟩ := P7Band.mem_grp.mp hp
  have hpLower : Real.exp (D.c₁ * D.scale x j) < (p : ℝ) := by
    simpa only [hlo'] using hplower
  have hpceil : ⌈Real.exp (D.c₁ * D.scale x j)⌉₊ ≤ p := Nat.ceil_le.mpr hpLower.le
  have hpupper' : (p : ℝ) ≤ Real.exp (D.c₂ * D.scale x j) := by
    exact hpupper.trans (Real.exp_le_exp.mpr hhi)
  have hpfloor : p ≤ ⌊Real.exp (D.c₂ * D.scale x j)⌋₊ :=
    (Nat.le_floor_iff (Real.exp_pos _).le).2 hpupper'
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hpceil, hpfloor⟩, hpprime⟩

/-- Every pure band has a common positive reciprocal mass once the terminal
scale tends to infinity. The constant depends only on the fixed band data. -/
theorem eventually_pure_band_mass_lower (D : BandData) (hD : D.Valid) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ ∀ᶠ x : ℝ in atTop,
      ∀ j ≤ D.last x, k ≤ ∑ p ∈ D.band x j, (1 : ℝ) / p := by
  have hvalid := hD
  obtain ⟨hr₀, hc₁, hc₁₂, hs', hratio, hsmall, hroom, hlast,
    cmin, cmax, hcmin, hcmax, hevent⟩ := hD
  have hc₂ : 0 < D.c₂ := hc₁.trans hc₁₂
  have ⟨Y, hY⟩ := interval_reciprocal_mass_lower D.c₁ D.c₂ hc₁ hc₁₂
  obtain ⟨Yg, hG⟩ := P7Band.grp_mass_eventually
  let k : ℝ := min (min (Real.log (D.c₂ / D.c₁) / 2)
    (Real.log (6 / 5) / 2)) (1 / 2)
  have hratio' : 1 < D.c₂ / D.c₁ := (one_lt_div hc₁).2 hc₁₂
  have hklog : 0 < Real.log (D.c₂ / D.c₁) / 2 := by
    apply div_pos (Real.log_pos hratio')
    norm_num
  have hkdyad : 0 < Real.log (6 / 5) / 2 := by
    apply div_pos (Real.log_pos (by norm_num))
    norm_num
  have hk : 0 < k := by
    dsimp [k]
    exact lt_min (lt_min hklog hkdyad) (by norm_num)
  have hkhalf : k ≤ 1 / 2 := by dsimp [k]; exact min_le_right _ _
  have hkinterval : k ≤ Real.log (D.c₂ / D.c₁) / 2 := by
    dsimp [k]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hkgroup : k ≤ Real.log (6 / 5) / 2 := by
    dsimp [k]
    exact (min_le_left _ _).trans (min_le_right _ _)
  let Y₁ : ℝ := max 1 (max Y Yg)
  let A : ℝ := max 1 (Real.log Y₁ / (D.c₁ * cmin))
  have hA : 0 ≤ A := le_trans (by norm_num) (le_max_left _ _)
  have hlargeT : ∀ᶠ x : ℝ in atTop, A ≤ T x :=
    Erdos821.S56Core.tendsto_T.eventually (eventually_ge_atTop A)
  have hlargeL : ∀ᶠ x : ℝ in atTop, 0 < L x :=
    Erdos821.S56Core.tendsto_L.eventually (eventually_gt_atTop 0)
  refine ⟨k, hk, hkhalf, ?_⟩
  filter_upwards [hevent, hlargeT, hlargeL] with x hx hT hL
  intro j hj
  have hscale : cmin * T x ≤ D.scale x j := by
    exact hx.2.1.trans (Erdos821.S56Core.scale_antitone D hvalid x hL j (D.last x) hj)
  have hlogY : Real.log Y₁ ≤ D.c₁ * D.scale x j := by
    have hT' : Real.log Y₁ / (D.c₁ * cmin) ≤ T x :=
      (le_max_right _ _).trans hT
    have hY' : Real.log Y₁ ≤ (D.c₁ * cmin) * T x := by
      calc
        Real.log Y₁ ≤ T x * (D.c₁ * cmin) :=
          (div_le_iff₀ (mul_pos hc₁ hcmin)).mp hT'
        _ = (D.c₁ * cmin) * T x := by ring
    have hsc := mul_le_mul_of_nonneg_left hscale hc₁.le
    nlinarith
  have hY₁le : Y₁ ≤ Real.exp (D.c₁ * D.scale x j) := by
    have hypos : 0 < Y₁ := by dsimp [Y₁]; positivity
    have h := Real.exp_le_exp.mpr hlogY
    rw [Real.exp_log hypos] at h
    exact h
  have hYexp : Y ≤ Real.exp (D.c₁ * D.scale x j) :=
    (le_max_left Y Yg).trans ((le_max_right 1 (max Y Yg)).trans hY₁le)
  have hYgexp : Yg ≤ Real.exp (D.c₁ * D.scale x j) :=
    (le_max_right Y Yg).trans ((le_max_right 1 (max Y Yg)).trans hY₁le)
  have hscalePos : 0 < D.scale x j :=
    Erdos821.S56Core.scale_pos D hvalid x hL j
  let lo : ℝ := Real.exp (D.c₁ * D.scale x j)
  let hi : ℝ := Real.exp (D.c₂ * D.scale x j)
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsubset :
      (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime ⊆ D.band x j := by
    intro p hp
    obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpl, hpu⟩ := Finset.mem_Ioc.mp hpI
    have hpabove : lo ≤ (p : ℝ) := by
      have hnextNat : ⌊lo⌋₊ + 1 ≤ p := by omega
      have hnext : (⌊lo⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hnextNat
      exact (Nat.lt_floor_add_one lo).le.trans hnext
    have hpceil : ⌈lo⌉₊ ≤ p := Nat.ceil_le.mpr hpabove
    change p ∈ (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x j)⌉₊
      ⌊Real.exp (D.c₂ * D.scale x j)⌋₊).filter Nat.Prime
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by simpa [lo] using hpceil,
      by simpa [hi] using hpu⟩, hpprime⟩
  have hinterval := hY (D.scale x j) hscalePos hYexp
  have hmass := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun p _ _ => show 0 ≤ (1 : ℝ) / (p : ℝ) by positivity)
  have hband := hinterval.trans hmass
  by_cases hwide : (6 / 5 : ℝ) ≤ D.c₂ / D.c₁
  · let b : ℝ := (2 / 3 : ℝ) * D.c₁ * D.scale x j
    have hb : 0 < b := by dsimp [b]; positivity
    have harg : (3 / 2 : ℝ) * b = D.c₁ * D.scale x j := by
      dsimp [b]
      ring
    have hgroup := hG b hb (by rw [harg]; exact hYgexp)
    have hsubgroup := canonical_grp_subset_band D x j hc₁ hc₂ hscalePos hwide
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubgroup
      (fun p _ _ => show 0 ≤ (1 : ℝ) / (p : ℝ) by positivity)
    exact hkgroup.trans (hgroup.1.trans hsum)
  · exact hkinterval.trans hband

/-- The square root of a logarithm is eventually below any fixed positive
multiple of that logarithm. -/
theorem eventually_sqrt_log_lt_linear (a : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt (L x) < a * L x := by
  have hlarge : ∀ᶠ x : ℝ in atTop,
      max 1 ((2 / a + 2) ^ 2) ≤ L x :=
    Erdos821.S56Core.tendsto_L.eventually
      (eventually_ge_atTop (max 1 ((2 / a + 2) ^ 2)))
  filter_upwards [hlarge] with x hL
  have hL1 : 1 ≤ L x := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L x := by linarith
  have hcoef : 0 ≤ 2 / a + 2 := by positivity
  have hsqrt : 2 / a + 2 ≤ Real.sqrt (L x) :=
    (Real.le_sqrt hcoef hL0).mpr ((le_max_right _ _).trans hL)
  have hdiv : 2 / a ≤ Real.sqrt (L x) := by linarith
  have hmul : 2 ≤ Real.sqrt (L x) * a := (div_le_iff₀ ha).mp hdiv
  have hmain : 2 * Real.sqrt (L x) ≤ a * L x := by
    calc
      2 * Real.sqrt (L x) ≤ (Real.sqrt (L x) * a) * Real.sqrt (L x) :=
        mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
      _ = a * (Real.sqrt (L x) * Real.sqrt (L x)) := by ring
      _ = a * L x := by rw [Real.mul_self_sqrt hL0]
  have hsqrtpos : 0 < Real.sqrt (L x) := Real.sqrt_pos.mpr (by linarith)
  exact lt_of_lt_of_le (by linarith) hmain

/-- For a fixed slot index, all primes in its band eventually exceed the
roughness threshold, so they remain available in the exceptional slot. -/
theorem eventually_band_primes_rough (D : BandData) (hD : D.Valid)
    (jstar : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ p ∈ D.band x jstar, rough (W x) p := by
  obtain ⟨_, hc₁, hc₁₂, hs', hratio, _, _, _, _, _, _, _, _⟩ := hD
  let a : ℝ := D.c₁ * D.s' / D.ratio ^ jstar
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (mul_pos hc₁ hs') (pow_pos (lt_trans zero_lt_one hratio) _)
  have hW : ∀ᶠ x : ℝ in atTop, W x < Real.exp (a * L x) := by
    filter_upwards [eventually_sqrt_log_lt_linear a ha] with x hx
    change Real.exp (Real.sqrt (L x)) < Real.exp (a * L x)
    exact Real.exp_lt_exp.mpr hx
  filter_upwards [hW] with x hxW
  intro p hp
  obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hplo, _⟩ := Finset.mem_Icc.mp hpI
  have harg : a * L x = D.c₁ * D.scale x jstar := by
    dsimp [a, BandData.scale]
    ring
  have hplower : Real.exp (D.c₁ * D.scale x jstar) ≤ (p : ℝ) :=
    Nat.ceil_le.mp hplo
  have hrough : W x < (p : ℝ) := by
    calc
      W x < Real.exp (a * L x) := hxW
      _ = Real.exp (D.c₁ * D.scale x jstar) := by rw [harg]
      _ ≤ (p : ℝ) := hplower
  refine ⟨hpprime.pos, ?_⟩
  intro q hq hdiv
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hpprime).mp hdiv
  simpa [hqp] using hrough

/-- Positive reciprocal mass in every slot survives the one roughness
restriction, for each fixed exceptional index. -/
theorem harmonicQ_slot_product_lower (D : BandData) (hD : D.Valid)
    (k : ℝ) (hk : 0 < k)
    (hband : ∀ᶠ x : ℝ in atTop, ∀ j ≤ D.last x,
      k ≤ ∑ p ∈ D.band x j, (1 : ℝ) / p)
    (jstar : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (k ^ D.r₀ / (D.r₀.factorial : ℝ)) ^ (D.last x + 1) ≤
        D.harmonicQ x jstar := by
  have hrough := eventually_band_primes_rough D hD jstar
  filter_upwards [hband, hrough] with x hmass hrough
  let ms : D.Slot x → ℝ := fun s =>
    ∑ p ∈ D.slotValues x jstar s, (p : ℝ)⁻¹
  have hslot : ∀ s : D.Slot x, k ≤ ms s := by
    intro s
    have hj : s.1.val ≤ D.last x := by omega
    have hbandMass := hmass s.1.val hj
    by_cases he : s.1.val = jstar ∧ s.2.val = 0
    · have hsub : D.band x s.1.val ⊆ D.slotValues x jstar s := by
        intro p hp
        have hpI := (Finset.mem_filter.mp hp).1
        have hpR : rough (W x) p := hrough p (he.1 ▸ hp)
        have hpTarget := Finset.mem_filter.mpr ⟨hpI, hpR⟩
        simpa [BandData.slotValues, BandData.band, he] using hpTarget
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => show 0 ≤ (p : ℝ)⁻¹ by positivity)
      have hbandMass' : k ≤ ∑ p ∈ D.band x s.1.val, (p : ℝ)⁻¹ := by
        simpa only [one_div] using hbandMass
      have hsum' : ∑ p ∈ D.band x s.1.val, (p : ℝ)⁻¹ ≤ ms s := by
        simpa [ms] using hsum
      exact hbandMass'.trans hsum'
    · simpa only [ms, BandData.slotValues, if_neg he, one_div] using hbandMass
  have hprod : k ^ Fintype.card (D.Slot x) ≤ ∏ s, ms s := by
    calc
      k ^ Fintype.card (D.Slot x) = ∏ s : D.Slot x, k := by simp
      _ ≤ ∏ s : D.Slot x, ms s :=
        Finset.prod_le_prod₀ (fun s _ => hk.le) (fun s _ => hslot s)
  let n : ℕ := D.last x + 1
  have hcard : Fintype.card (D.Slot x) = n * D.r₀ := by
    simp [BandData.Slot, n]
  have hpowEq : (k ^ D.r₀) ^ n = k ^ Fintype.card (D.Slot x) := by
    rw [hcard, Nat.mul_comm, ← pow_mul]
  have hprod' : (k ^ D.r₀) ^ n ≤ ∏ s, ms s := by
    rw [hpowEq]
    exact hprod
  have hfactpos : 0 < (D.r₀.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos D.r₀
  let base : ℝ := k ^ D.r₀ / (D.r₀.factorial : ℝ)
  have hnorm :
      ((D.r₀.factorial : ℝ) ^ n)⁻¹ * (k ^ D.r₀) ^ n ≤ D.harmonicQ x jstar := by
    calc
      _ ≤ ((D.r₀.factorial : ℝ) ^ n)⁻¹ * ∏ s, ms s :=
        mul_le_mul_of_nonneg_left hprod' (inv_nonneg.mpr (pow_pos hfactpos _).le)
      _ = D.harmonicQ x jstar := by rfl
  have hbaseEq : base ^ n =
      ((D.r₀.factorial : ℝ) ^ n)⁻¹ * (k ^ D.r₀) ^ n := by
    dsimp [base]
    rw [div_pow]
    ring
  have hbaseQ : base ^ n ≤ D.harmonicQ x jstar := by
    rw [hbaseEq]
    exact hnorm
  exact hbaseQ

theorem harmonicQLowerTask_proof : Erdos821.P7Core.HarmonicQLowerTask := by
  intro hc D hD
  obtain ⟨k, hk, hkhalf, hband⟩ := eventually_pure_band_mass_lower D hD
  obtain ⟨Cb, hCb, hcount⟩ := Erdos821.S56Core.band_count_bound D hD
  let base : ℝ := k ^ D.r₀ / (D.r₀.factorial : ℝ)
  let M : ℝ := base⁻¹
  let C : ℝ := Cb * Real.log M
  have hfactpos : 0 < (D.r₀.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos D.r₀
  have hbasepos : 0 < base := div_pos (pow_pos hk _) hfactpos
  have hfact1 : 1 ≤ (D.r₀.factorial : ℝ) := by
    have hnat : 1 ≤ D.r₀.factorial := by
      have := Nat.factorial_pos D.r₀
      omega
    exact_mod_cast hnat
  have hkpow : k ^ D.r₀ ≤ 1 / 2 := by
    have hr₀ : D.r₀ ≠ 0 := by have := hD.1; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr₀
    rw [hm, pow_succ]
    calc
      k ^ m * k ≤ 1 * k :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hk.le (by linarith)) hk.le
      _ = k := one_mul _
      _ ≤ 1 / 2 := hkhalf
  have hbasele : base ≤ 1 / 2 := by
    dsimp [base]
    exact (div_le_self (pow_nonneg hk.le _) hfact1).trans hkpow
  have hbase_lt : base < 1 := hbasele.trans_lt (by norm_num)
  have hM : 1 ≤ M := by
    dsimp [M]
    rw [one_le_inv_iff₀]
    exact ⟨hbasepos, hbasele.trans (by norm_num)⟩
  have hMgt : 1 < M := by
    dsimp [M]
    exact (one_lt_inv₀ hbasepos).2 hbase_lt
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hCb (Real.log_pos hMgt)
  refine ⟨C, hC, ?_⟩
  intro jstar
  have hbaseQ := harmonicQ_slot_product_lower D hD k hk hband jstar
  filter_upwards [hbaseQ, hcount,
      Erdos821.S56Core.tendsto_L.eventually (eventually_gt_atTop 0)]
      with x hbaseQ hnum hL
  let n : ℕ := D.last x + 1
  have hpoly := Erdos821.S56Core.polylog_of_loglog_count x Cb M n hL hM
    (by simpa [n] using hnum)
  have hMpow : 0 < M ^ n := pow_pos (by positivity) _
  have hLpow : 0 < L x ^ C := Real.rpow_pos_of_pos hL C
  have hinv := (inv_le_inv₀ hLpow hMpow).mpr hpoly
  have hlogpow : L x ^ (-C) ≤ (M ^ n)⁻¹ := by
    rw [Real.rpow_neg hL.le]
    exact hinv
  have hbaseM : (M ^ n)⁻¹ = base ^ n := by
    simp [M, inv_pow]
  rw [hbaseM] at hlogpow
  exact hlogpow.trans hbaseQ

example : Erdos821.P7Core.HarmonicQLowerTask := harmonicQLowerTask_proof

end Erdos821.P7Hq

end
end

-- Source module Erdos821.S56.SplittingScale
section
noncomputable section
open Filter
open scoped Topology

namespace Erdos821.S56Core
open Erdos821.Blueprint.Analytic

theorem loglog_le_small_log (b K0 : ℝ) (hb : 0 < b) (hK0 : 0 ≤ K0) :
    ∀ᶠ x : ℝ in atTop, K0 * T x ≤ (b / 2) * L x := by
  have hc : 0 < b / (2 * (K0 + 1)) := by positivity
  have hevent := tendsto_L.eventually (Real.isLittleO_log_id_atTop.def hc)
  filter_upwards [hevent, tendsto_L.eventually (eventually_ge_atTop 1)] with x hx hL
  have hT : 0 ≤ T x := Real.log_nonneg hL
  change ‖T x‖ ≤ b / (2 * (K0 + 1)) * ‖L x‖ at hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hL), abs_of_nonneg hT] at hx
  have hbound : T x ≤ b / (2 * (K0 + 1)) * L x := hx
  have hfactor : K0 * (b / (2 * (K0 + 1))) ≤ b / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (K0 + 1))).mpr
    nlinarith
  exact (mul_le_mul_of_nonneg_left hbound hK0).trans
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hfactor (zero_le_one.trans hL))

/-- E=U L^(-K₀) stays at least one uniformly in the balanced U range. -/
theorem eventually_splitting_scale (b K0 : ℝ) (hb : 0 < b) (hK0 : 0 ≤ K0) :
    ∀ᶠ x : ℝ in atTop, ∀ U : ℝ, x ^ b ≤ U →
      1 ≤ U * L x ^ (-K0) := by
  filter_upwards [loglog_le_small_log b K0 hb hK0, eventually_gt_atTop 1] with x hx hx1
  intro U hU
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hL : 0 < L x := Real.log_pos hx1
  have hUpos : 0 < U := (Real.rpow_pos_of_pos hxpos b).trans_le hU
  have hlogU := Real.log_le_log (Real.rpow_pos_of_pos hxpos b) hU
  rw [Real.log_rpow hxpos] at hlogU
  have hEpos : 0 < U * L x ^ (-K0) := mul_pos hUpos (Real.rpow_pos_of_pos hL _)
  have hlogE : 0 ≤ Real.log (U * L x ^ (-K0)) := by
    rw [Real.log_mul hUpos.ne' (Real.rpow_pos_of_pos hL _).ne', Real.log_rpow hL]
    change K0 * Real.log (L x) ≤ b / 2 * Real.log x at hx
    have hlogx : 0 < Real.log x := hL
    nlinarith [mul_pos hb hlogx]
  exact (Real.log_nonneg_iff hEpos).mp hlogE


end Erdos821.S56Core

end
end

-- Source module Erdos821.P7Place.CandidatePlacement
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Place
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

lemma scale_succ (D : BandData) (x : ℝ) (n : ℕ) (hratio : D.ratio = 2) :
    D.scale x (n + 1) = D.scale x n / 2 := by
  simp [BandData.scale, hratio, pow_succ]
  ring

lemma sum_scale_range (D : BandData) (x : ℝ) (n : ℕ) (hratio : D.ratio = 2) :
    (∑ k ∈ Finset.range (n + 1), D.scale x k) = 2 * D.scale x 0 - D.scale x n := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [ih, scale_succ D x n hratio]
      ring

lemma sum_scale_Icc (D : BandData) (x : ℝ) (n : ℕ) (hratio : D.ratio = 2) :
    (∑ k ∈ Finset.Icc 0 n, D.scale x k) = 2 * D.scale x 0 - D.scale x n := by
  have hset : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext k
    simp
  rw [hset]
  exact sum_scale_range D x n hratio

lemma slot_scale_tail_sum (D : BandData) (x : ℝ) (j : ℕ) (hc₂ : D.c₂ ≠ 0) :
    (∑ s ∈ Finset.univ.filter (fun s : D.Slot x => j ≤ s.1.val),
      D.scale x s.1.val) =
        (D.r₀ : ℝ) * ∑ k ∈ Finset.Icc j (D.last x), D.scale x k := by
  have h := Erdos821.S56Core.all_slot_scale_sum D x j
  have hfactor : D.c₂ *
      (∑ s ∈ Finset.univ.filter (fun s : D.Slot x => j ≤ s.1.val),
        D.scale x s.1.val) =
      ∑ s ∈ Finset.univ.filter (fun s : D.Slot x => j ≤ s.1.val),
        D.c₂ * D.scale x s.1.val := by
    rw [Finset.mul_sum]
  calc
    _ = (D.c₂)⁻¹ *
        (∑ s ∈ Finset.univ.filter (fun s : D.Slot x => j ≤ s.1.val),
          D.c₂ * D.scale x s.1.val) := by
      rw [← hfactor]
      simp [hc₂]
    _ = (D.c₂)⁻¹ * ((D.r₀ : ℝ) * D.c₂ *
        ∑ k ∈ Finset.Icc j (D.last x), D.scale x k) := by rw [h]
    _ = _ := by field_simp [hc₂]

lemma full_midpoint_sum (D : BandData) (hD : D.Valid) (x : ℝ)
    (hratio : D.ratio = 2)
    (hs' : D.s' = 1 / ((D.r₀ : ℝ) * (D.c₁ + D.c₂))) :
    (∑ s : D.Slot x, (D.c₁ + D.c₂) / 2 * D.scale x s.1.val) =
      L x - (D.r₀ : ℝ) * ((D.c₁ + D.c₂) / 2) * D.scale x (D.last x) := by
  let m : ℝ := (D.c₁ + D.c₂) / 2
  have hr₀ : (0 : ℝ) < (D.r₀ : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp hD.1)
  have hc₁ : 0 < D.c₁ := hD.2.1
  have hc₂pos : 0 < D.c₂ := hc₁.trans hD.2.2.1
  have hc₂ : D.c₂ ≠ 0 := hc₂pos.ne'
  have hcsum : 0 < D.c₁ + D.c₂ := by linarith
  have hden : (D.r₀ : ℝ) * (D.c₁ + D.c₂) ≠ 0 :=
    (mul_pos hr₀ hcsum).ne'
  have hcoef : (D.r₀ : ℝ) * m * D.s' = 1 / 2 := by
    dsimp [m]
    rw [hs']
    field_simp [hden]
  have hfilter :
      Finset.univ.filter (fun s : D.Slot x => 0 ≤ s.1.val) = Finset.univ := by
    ext s
    simp
  have hslot := slot_scale_tail_sum D x 0 hc₂
  rw [hfilter] at hslot
  have hslot' :
      (∑ s : D.Slot x, D.scale x s.1.val) =
        (D.r₀ : ℝ) * ∑ k ∈ Finset.Icc 0 (D.last x), D.scale x k := by
    simpa using hslot
  have hscale0 : D.scale x 0 = D.s' * L x := by
    simp [BandData.scale]
  calc
    _ = m * (∑ s : D.Slot x, D.scale x s.1.val) := by
      dsimp [m]
      rw [Finset.mul_sum]
    _ = m * ((D.r₀ : ℝ) *
        ∑ k ∈ Finset.Icc 0 (D.last x), D.scale x k) := by rw [hslot']
    _ = m * ((D.r₀ : ℝ) *
        (2 * D.scale x 0 - D.scale x (D.last x))) := by
      rw [sum_scale_Icc D x (D.last x) hratio]
    _ = 2 * ((D.r₀ : ℝ) * m * D.s') * L x -
        (D.r₀ : ℝ) * m * D.scale x (D.last x) := by
      rw [hscale0]
      ring
    _ = L x - (D.r₀ : ℝ) * m * D.scale x (D.last x) := by
      rw [hcoef]
      ring

lemma all_slot_scale_sum_le (D : BandData) (hD : D.Valid) (x : ℝ)
    (hL : 0 < L x) (hratio : D.ratio = 2) :
    (∑ s : D.Slot x, D.scale x s.1.val) ≤
      2 * (D.r₀ : ℝ) * D.scale x 0 := by
  have hc₁ : 0 < D.c₁ := hD.2.1
  have hc₂ : 0 < D.c₂ := hc₁.trans hD.2.2.1
  have hfilter :
      Finset.univ.filter (fun s : D.Slot x => 0 ≤ s.1.val) = Finset.univ := by
    ext s
    simp
  have hsum := slot_scale_tail_sum D x 0 hc₂.ne'
  rw [hfilter] at hsum
  have hsum' :
      (∑ s : D.Slot x, D.scale x s.1.val) =
        (D.r₀ : ℝ) * ∑ k ∈ Finset.Icc 0 (D.last x), D.scale x k := by
    simpa using hsum
  have hlast := Erdos821.S56Core.scale_pos D hD x hL (D.last x)
  have hr₀ : (0 : ℝ) ≤ (D.r₀ : ℝ) := by exact_mod_cast Nat.zero_le D.r₀
  calc
    _ = (D.r₀ : ℝ) * (2 * D.scale x 0 - D.scale x (D.last x)) := by
      rw [hsum', sum_scale_Icc D x (D.last x) hratio]
    _ ≤ (D.r₀ : ℝ) * (2 * D.scale x 0) :=
      mul_le_mul_of_nonneg_left (by linarith [hlast.le]) hr₀
    _ = 2 * (D.r₀ : ℝ) * D.scale x 0 := by ring

lemma tail_slot_scale_sum_le (D : BandData) (hD : D.Valid) (x : ℝ)
    (hL : 0 < L x) (j : ℕ) (hratio : D.ratio = 2) :
    (∑ s ∈ Finset.univ.filter (fun s : D.Slot x => j < s.1.val),
      D.scale x s.1.val) ≤ (D.r₀ : ℝ) * D.scale x j := by
  have hc₁ : 0 < D.c₁ := hD.2.1
  have hc₂ : 0 < D.c₂ := hc₁.trans hD.2.2.1
  have hset :
      Finset.univ.filter (fun s : D.Slot x => j < s.1.val) =
        Finset.univ.filter (fun s : D.Slot x => j + 1 ≤ s.1.val) := by
    ext s
    simp
  rw [hset, slot_scale_tail_sum D x (j + 1) hc₂.ne']
  have hr₀ : (0 : ℝ) ≤ (D.r₀ : ℝ) := by exact_mod_cast Nat.zero_le D.r₀
  calc
    _ ≤ (D.r₀ : ℝ) *
        (D.scale x (j + 1) / (1 - D.ratio⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ hr₀
      exact Erdos821.S56Core.scale_tail_bound D hD x hL (j + 1) (D.last x)
    _ = (D.r₀ : ℝ) * D.scale x j := by
      rw [scale_succ D x j hratio, hratio]
      rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      field_simp

lemma tail_deviation_budget (D : BandData) (hD : D.Valid) (x : ℝ)
    (hL : 0 < L x) (j : ℕ) (hratio : D.ratio = 2)
    (hgeom : 2 * (D.r₀ : ℝ) * D.c₂ * D.s' / 2 ^ (j + 1) <
      (D.c₂ - D.c₁) * D.s' / 24) :
    D.c₂ * (∑ s ∈ Finset.univ.filter (fun s : D.Slot x => j < s.1.val),
      D.scale x s.1.val) <
        (D.c₂ - D.c₁) / 24 * D.scale x 0 := by
  have hc₁ : 0 < D.c₁ := hD.2.1
  have hc₂ : 0 < D.c₂ := hc₁.trans hD.2.2.1
  have hs' : 0 < D.s' := hD.2.2.2.1
  have hgeom' : (D.r₀ : ℝ) * D.c₂ * D.s' / 2 ^ j <
      (D.c₂ - D.c₁) * D.s' / 24 := by
    calc
      _ = 2 * (D.r₀ : ℝ) * D.c₂ * D.s' / 2 ^ (j + 1) := by
        rw [pow_succ]
        ring
      _ < _ := hgeom
  have hgeomL := mul_lt_mul_of_pos_right hgeom' hL
  have hscale0 : D.scale x 0 = D.s' * L x := by simp [BandData.scale]
  calc
    _ ≤ D.c₂ * ((D.r₀ : ℝ) * D.scale x j) :=
      mul_le_mul_of_nonneg_left
        (tail_slot_scale_sum_le D hD x hL j hratio) hc₂.le
    _ = ((D.r₀ : ℝ) * D.c₂ * D.s' / 2 ^ j) * L x := by
      simp [BandData.scale, hratio]
      ring
    _ < ((D.c₂ - D.c₁) * D.s' / 24) * L x := hgeomL
    _ = (D.c₂ - D.c₁) / 24 * D.scale x 0 := by
      rw [hscale0]
      ring

lemma terminal_midpoint_remainder_small (D : BandData) (hD : D.Valid) :
    ∀ᶠ x : ℝ in atTop,
      (D.r₀ : ℝ) * ((D.c₁ + D.c₂) / 2) * D.scale x (D.last x) ≤
        (D.c₂ - D.c₁) * D.s' / 16 * L x := by
  obtain ⟨hr₀N, hc₁, hc₁₂, hs', _, _, _, _, cmin, cmax,
    _, hcmax, hdata⟩ := hD
  have hr₀ : (0 : ℝ) < (D.r₀ : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp hr₀N)
  have hc₂ : 0 < D.c₂ := hc₁.trans hc₁₂
  have hm : 0 < (D.c₁ + D.c₂) / 2 := by positivity
  have hbudget : 0 < (D.c₂ - D.c₁) * D.s' / 8 := by
    exact div_pos (mul_pos (sub_pos.mpr hc₁₂) hs') (by norm_num)
  let K : ℝ := (D.r₀ : ℝ) * ((D.c₁ + D.c₂) / 2) * cmax
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsmall := Erdos821.S56Core.loglog_le_small_log
    ((D.c₂ - D.c₁) * D.s' / 8) K hbudget hK
  filter_upwards [hdata, hsmall] with x hx hsmallx
  have hlast : D.scale x (D.last x) ≤ cmax * T x := hx.2.2.1
  have hcoeff : 0 ≤ (D.r₀ : ℝ) * ((D.c₁ + D.c₂) / 2) := by positivity
  calc
    _ ≤ ((D.r₀ : ℝ) * ((D.c₁ + D.c₂) / 2)) * (cmax * T x) :=
      mul_le_mul_of_nonneg_left hlast hcoeff
    _ = K * T x := by dsimp [K]; ring
    _ ≤ (D.c₂ - D.c₁) * D.s' / 16 * L x := by
      calc
        _ ≤ (((D.c₂ - D.c₁) * D.s' / 8) / 2) * L x := hsmallx
        _ = _ := by ring

lemma outside_log_deviation_bound (D : BandData) (hD : D.Valid)
    {x : ℝ} {jstar : ℕ} (hL : 0 < L x) (hratio : D.ratio = 2)
    (P : ℕ) (z : D.Lists x jstar) (s : D.Slot x) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (hgeom : 2 * (D.r₀ : ℝ) * D.c₂ * D.s' / 2 ^ (P + 1) <
      (D.c₂ - D.c₁) * D.s' / 24)
    (hprefix : ∀ t : D.Slot x, t ≠ s → t.1.val ≤ P →
      |Real.log (z t).val - (D.c₁ + D.c₂) / 2 * D.scale x t.1.val| ≤
        epsilon * D.scale x t.1.val) :
    |(Finset.univ.erase s).sum (fun t : D.Slot x =>
        Real.log (z t).val - (D.c₁ + D.c₂) / 2 * D.scale x t.1.val)| ≤
      2 * (D.r₀ : ℝ) * epsilon * D.scale x 0 +
        (D.c₂ - D.c₁) / 24 * D.scale x 0 := by
  let m : ℝ := (D.c₁ + D.c₂) / 2
  let U : Finset (D.Slot x) := Finset.univ.erase s
  let V : Finset (D.Slot x) := U.filter (fun t => P < t.1.val)
  let err : D.Slot x → ℝ := fun t =>
    Real.log (z t).val - m * D.scale x t.1.val
  have hc₁ : 0 < D.c₁ := hD.2.1
  have hc₁₂ : D.c₁ < D.c₂ := hD.2.2.1
  have hc₂ : 0 < D.c₂ := hc₁.trans hD.2.2.1
  have hpoint : ∀ t ∈ U,
      |err t| ≤ epsilon * D.scale x t.1.val +
        if P < t.1.val then D.c₂ * D.scale x t.1.val else 0 := by
    intro t ht
    have hne : t ≠ s := by simpa [U] using ht
    by_cases htail : P < t.1.val
    · have hscl := Erdos821.S56Core.scale_pos D hD x hL t.1.val
      have hlogs := Erdos821.S56Core.slot_log_bounds D z t
      have hmidle : m * D.scale x t.1.val ≤ D.c₂ * D.scale x t.1.val := by
        dsimp [m]
        apply mul_le_mul_of_nonneg_right _ hscl.le
        linarith
      have hlognonneg : 0 ≤ Real.log (z t).val :=
        (mul_nonneg hc₁.le hscl.le).trans hlogs.1
      have hmidnonneg : 0 ≤ m * D.scale x t.1.val := by
        dsimp [m]
        positivity
      have habs : |Real.log (z t).val - m * D.scale x t.1.val| ≤
          D.c₂ * D.scale x t.1.val := by
        rw [abs_le]
        constructor <;> nlinarith [hlogs.2, hmidle, hlognonneg, hmidnonneg]
      change |Real.log (z t).val - m * D.scale x t.1.val| ≤ _
      simp [htail]
      nlinarith [habs, mul_nonneg hc₂.le hscl.le]
    · have hband : t.1.val ≤ P := Nat.le_of_not_gt htail
      have he := hprefix t hne hband
      change |Real.log (z t).val - m * D.scale x t.1.val| ≤ _
      simpa [m, htail] using he
  have hsumPoint :
      (∑ t ∈ U, |err t|) ≤
        epsilon * (∑ t ∈ U, D.scale x t.1.val) +
          D.c₂ * (∑ t ∈ V, D.scale x t.1.val) := by
    have hfactorPrefix :
        (∑ t ∈ U, epsilon * D.scale x t.1.val) =
          epsilon * (∑ t ∈ U, D.scale x t.1.val) := by
      rw [← Finset.mul_sum]
    have hfactorTail :
        (∑ t ∈ U, if P < t.1.val then D.c₂ * D.scale x t.1.val else 0) =
          D.c₂ * (∑ t ∈ V, D.scale x t.1.val) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ U,
          (epsilon * D.scale x t.1.val +
            if P < t.1.val then D.c₂ * D.scale x t.1.val else 0) := by
        apply Finset.sum_le_sum
        intro t ht
        exact hpoint t ht
      _ = (∑ t ∈ U, epsilon * D.scale x t.1.val) +
          (∑ t ∈ U, if P < t.1.val then D.c₂ * D.scale x t.1.val else 0) := by
        rw [Finset.sum_add_distrib]
      _ = _ := by rw [hfactorPrefix, hfactorTail]
  have hUsubset : U ⊆ Finset.univ := by simp [U]
  have hUscale : (∑ t ∈ U, D.scale x t.1.val) ≤
      2 * (D.r₀ : ℝ) * D.scale x 0 := by
    calc
      _ ≤ ∑ t : D.Slot x, D.scale x t.1.val :=
        Finset.sum_le_sum_of_subset_of_nonneg hUsubset
          (fun t _ _ => (Erdos821.S56Core.scale_pos D hD x hL t.1.val).le)
      _ ≤ 2 * (D.r₀ : ℝ) * D.scale x 0 :=
        all_slot_scale_sum_le D hD x hL hratio
  have hVsubset : V ⊆ Finset.univ.filter (fun t : D.Slot x => P < t.1.val) := by
    intro t ht
    have ht' : t ∈ U ∧ P < t.1.val := by simpa [V] using ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.2⟩
  have hVscale : (∑ t ∈ V, D.scale x t.1.val) ≤
      ∑ t ∈ Finset.univ.filter (fun t : D.Slot x => P < t.1.val),
        D.scale x t.1.val :=
    Finset.sum_le_sum_of_subset_of_nonneg hVsubset
      (fun t _ _ => (Erdos821.S56Core.scale_pos D hD x hL t.1.val).le)
  have htail := tail_deviation_budget D hD x hL P hratio hgeom
  have htailV : D.c₂ * (∑ t ∈ V, D.scale x t.1.val) ≤
      (D.c₂ - D.c₁) / 24 * D.scale x 0 :=
    (mul_le_mul_of_nonneg_left hVscale hc₂.le).trans htail.le
  calc
    _ ≤ epsilon * (∑ t ∈ U, D.scale x t.1.val) +
        D.c₂ * (∑ t ∈ V, D.scale x t.1.val) := by
      exact le_trans (Finset.abs_sum_le_sum_abs _ _) hsumPoint
    _ ≤ 2 * (D.r₀ : ℝ) * epsilon * D.scale x 0 +
        (D.c₂ - D.c₁) / 24 * D.scale x 0 := by
      have heps := mul_le_mul_of_nonneg_left hUscale hepsilon
      nlinarith

lemma log_outside_slot_product (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (s : D.Slot x) :
    Real.log (Erdos821.P7Core.outsideSlotProduct D z s : ℝ) =
      (Finset.univ.erase s).sum (fun t : D.Slot x => Real.log (z t).val) := by
  simp only [Erdos821.P7Core.outsideSlotProduct, Nat.cast_prod]
  apply Real.log_prod
  intro t ht
  have hp : (0 : ℝ) < (z t).val := by
    exact_mod_cast Erdos821.S56Core.slot_value_pos D z t
  exact hp.ne'

theorem CandidatePlacementTask_proof :
    Erdos821.P7Core.CandidatePlacementTask := by
  intro δ C hC
  let D : BandData := C.bands
  let gap : ℝ := D.c₂ - D.c₁
  let epsilon : ℝ := gap / (64 * (D.r₀ : ℝ))
  let sigma : ℝ := gap * D.s' / 64
  rcases hC with ⟨hDorig, _, _, hratio, hsprime, _, _, _, hgeom, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hD : D.Valid := by simpa [D] using hDorig
  have hratioD : D.ratio = 2 := by simpa [D] using hratio
  have hsprimeD : D.s' = 1 / ((D.r₀ : ℝ) * (D.c₁ + D.c₂)) := by
    simpa [D] using hsprime
  have hgeomD : 2 * (D.r₀ : ℝ) * D.c₂ * D.s' / 2 ^ (C.prefixLen + 1) <
      (D.c₂ - D.c₁) * D.s' / 24 := by
    simpa [D] using hgeom
  have hgap : 0 < gap := by
    dsimp [gap]
    exact sub_pos.mpr hD.2.2.1
  have hs' : 0 < D.s' := hD.2.2.2.1
  have hr₀ : 0 < (D.r₀ : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp hD.1)
  have hr₀ge : (1 : ℝ) ≤ (D.r₀ : ℝ) := by exact_mod_cast hD.1
  have hden : 4 < 64 * (D.r₀ : ℝ) := by nlinarith
  have hepsilonPos : 0 < epsilon := by
    dsimp [epsilon]
    exact div_pos hgap (by positivity)
  have hepsilonLt : epsilon < gap / 4 := by
    dsimp [epsilon]
    exact (div_lt_div_iff₀ (by positivity) (by norm_num)).2
      (mul_lt_mul_of_pos_left hden hgap)
  have hsigmaPos : 0 < sigma := by
    dsimp [sigma]
    exact div_pos (mul_pos hgap hs') (by norm_num)
  have hlog2event : ∀ᶠ x : ℝ in atTop,
      Real.log 2 ≤ gap * D.s' / 8 * L x := by
    have hlarge := Erdos821.S56Core.tendsto_L.eventually_ge_atTop
      (8 * Real.log 2 / (gap * D.s'))
    filter_upwards [hlarge] with x hx
    have hscale : (gap * D.s' / 8) * (8 * Real.log 2 / (gap * D.s')) =
        Real.log 2 := by
      have hnz : gap * D.s' ≠ 0 := (mul_pos hgap hs').ne'
      field_simp [hnz]
    calc
      _ = (gap * D.s' / 8) * (8 * Real.log 2 / (gap * D.s')) := hscale.symm
      _ ≤ (gap * D.s' / 8) * L x :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = gap * D.s' / 8 * L x := by ring
  have hterminal := terminal_midpoint_remainder_small D hD
  refine ⟨epsilon, sigma, hepsilonPos, ?_, hsigmaPos, ?_⟩
  · simpa [gap, D] using hepsilonLt
  · intro a b ha hab hb jstar hj
    filter_upwards [hterminal, hlog2event, Filter.eventually_gt_atTop (1 : ℝ)]
      with x hterminalx hlog2x hxlarge
    intro s hsSlot0 hsSlotK z hEvent r hr hrx
    have hxpos : 0 < x := by linarith
    have hL : 0 < L x := by
      change 0 < Real.log x
      exact Real.log_pos hxlarge
    let m : ℝ := (D.c₁ + D.c₂) / 2
    let S₀ : ℝ := D.scale x 0
    let miss : ℝ := (D.r₀ : ℝ) * m * D.scale x (D.last x)
    let B : ℝ := gap * S₀ / 32 + gap / 24 * S₀
    let U : Finset (D.Slot x) := Finset.univ.erase s
    let E : ℝ := U.sum (fun t : D.Slot x =>
      Real.log (z t).val - m * D.scale x t.1.val)
    have hS₀ : S₀ = D.s' * L x := by
      simp [S₀, BandData.scale]
    have hS₀pos : 0 < S₀ := by
      simpa [S₀] using Erdos821.S56Core.scale_pos D hD x hL 0
    have hmiss : miss ≤ gap * S₀ / 16 := by
      calc
        _ ≤ gap * D.s' / 16 * L x := by
          simpa [miss, m, gap] using hterminalx
        _ = gap * S₀ / 16 := by rw [hS₀]; ring
    have hmissNonneg : 0 ≤ miss := by
      have hc₁ : 0 < D.c₁ := hD.2.1
      have hc₂ : 0 < D.c₂ := hc₁.trans hD.2.2.1
      have hmpos : 0 < m := by dsimp [m]; positivity
      have hlastpos := Erdos821.S56Core.scale_pos D hD x hL (D.last x)
      change 0 ≤ (D.r₀ : ℝ) * m * D.scale x (D.last x)
      exact mul_nonneg (mul_nonneg hr₀.le hmpos.le) hlastpos.le
    have hdev₀ := outside_log_deviation_bound D hD hL hratioD C.prefixLen z s
      epsilon hepsilonPos.le hgeomD (by
        intro t ht hband
        exact hEvent t ht hband)
    have hepsilonErr : 2 * (D.r₀ : ℝ) * epsilon * S₀ = gap * S₀ / 32 := by
      dsimp [epsilon]
      field_simp [hr₀.ne']; ring
    have hdev : |E| ≤ B := by
      calc
        _ ≤ 2 * (D.r₀ : ℝ) * epsilon * S₀ + gap / 24 * S₀ := by
          simpa only [E, U, m, S₀] using hdev₀
        _ = B := by
          dsimp [B]
          rw [hepsilonErr]
    have hcenterFull := full_midpoint_sum D hD x hratioD hsprimeD
    have hcenterTotal :
        (∑ t : D.Slot x, m * D.scale x t.1.val) = L x - miss := by
      simpa [m, miss] using hcenterFull
    have hErase :
        (∑ t ∈ U, m * D.scale x t.1.val) + m * S₀ =
          ∑ t : D.Slot x, m * D.scale x t.1.val := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (D.Slot x))
        (fun t => m * D.scale x t.1.val) (Finset.mem_univ s)
      have h' :
          (∑ t ∈ U, m * D.scale x t.1.val) +
              m * D.scale x s.1.val =
            ∑ t : D.Slot x, m * D.scale x t.1.val := by
        simp [U]
      simpa [hsSlot0] using h'
    have hcenterErase :
        (∑ t ∈ U, m * D.scale x t.1.val) = L x - miss - m * S₀ := by
      rw [hcenterTotal] at hErase
      linarith
    have hlogSum :
        (∑ t ∈ U, Real.log (z t).val) =
          (∑ t ∈ U, m * D.scale x t.1.val) + E := by
      dsimp [E]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      dsimp [m]
      ring
    have hlogProduct :
        Real.log (Erdos821.P7Core.outsideSlotProduct D z s : ℝ) =
          L x - miss - m * S₀ + E := by
      calc
        _ = (Finset.univ.erase s).sum (fun t : D.Slot x => Real.log (z t).val) :=
          log_outside_slot_product D z s
        _ = ∑ t ∈ U, Real.log (z t).val := by rfl
        _ = L x - miss - m * S₀ + E := by rw [hlogSum, hcenterErase]
    have hEupper : E ≤ B := (abs_le.mp hdev).2
    have hElower : -B ≤ E := (abs_le.mp hdev).1
    have hlow : m * S₀ - B ≤
        L x - Real.log (Erdos821.P7Core.outsideSlotProduct D z s : ℝ) := by
      rw [hlogProduct]
      linarith [hmissNonneg, hEupper]
    have hhigh :
        L x - Real.log (Erdos821.P7Core.outsideSlotProduct D z s : ℝ) ≤
          m * S₀ + miss + B := by
      rw [hlogProduct]
      linarith [hElower]
    have hprodNat : 0 < Erdos821.P7Core.outsideSlotProduct D z s := by
      unfold Erdos821.P7Core.outsideSlotProduct
      apply Finset.prod_pos
      intro t ht
      exact Erdos821.S56Core.slot_value_pos D z t
    have hprodpos :
        0 < (Erdos821.P7Core.outsideSlotProduct D z s : ℝ) := by
      exact_mod_cast hprodNat
    have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
    have hrone : (1 : ℝ) ≤ (r : ℝ) := by
      have hn : 1 ≤ r := by omega
      exact_mod_cast hn
    have hlogrNonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hrone
    have hlogpow : Real.log (x ^ sigma) = sigma * L x := by
      rw [Real.log_rpow hxpos]
      rfl
    have hlogr : Real.log (r : ℝ) ≤ sigma * L x := by
      calc
        _ ≤ Real.log (x ^ sigma) := Real.log_le_log hrpos hrx
        _ = sigma * L x := hlogpow
    have hbpos : 0 < b := lt_trans zero_lt_one (ha.trans hab)
    have hlogbNonneg : 0 ≤ Real.log b := Real.log_nonneg (le_of_lt (ha.trans hab))
    have hlog2S₀ : Real.log 2 ≤ gap * S₀ / 8 := by
      calc
        _ ≤ gap * D.s' / 8 * L x := hlog2x
        _ = gap * S₀ / 8 := by rw [hS₀]; ring
    have hlogb : Real.log b ≤ gap * S₀ / 8 :=
      (Real.log_le_log hbpos hb.le).trans hlog2S₀
    have hsigL : sigma * L x = gap * S₀ / 64 := by
      rw [hS₀]
      dsimp [sigma, gap]
      ring
    have hcostCoefficient :
        (1 : ℝ) / 16 + 1 / 8 + 1 / 32 + 1 / 24 + 1 / 64 < 1 / 2 := by
      norm_num
    have hcostScale :
        gap * S₀ / 16 + gap * S₀ / 8 + gap * S₀ / 32 +
          gap * S₀ / 24 + gap * S₀ / 64 < gap * S₀ / 2 := by
      calc
        _ = gap * S₀ *
            ((1 : ℝ) / 16 + 1 / 8 + 1 / 32 + 1 / 24 + 1 / 64) := by ring
        _ < gap * S₀ * (1 / 2) :=
          mul_lt_mul_of_pos_left hcostCoefficient (mul_pos hgap hS₀pos)
        _ = gap * S₀ / 2 := by ring
    have hmissLog : miss + Real.log b ≤ gap * S₀ / 16 + gap * S₀ / 8 :=
      add_le_add hmiss hlogb
    have hmargin : miss + B + sigma * L x + Real.log b < gap / 2 * S₀ := by
      rw [hsigL]
      dsimp [B]
      calc
        _ = (miss + Real.log b) + gap * S₀ / 32 +
            gap * S₀ / 24 + gap * S₀ / 64 := by ring
        _ ≤ gap * S₀ / 16 + gap * S₀ / 8 + gap * S₀ / 32 +
            gap * S₀ / 24 + gap * S₀ / 64 := by
          calc
            _ = (miss + Real.log b) +
                (gap * S₀ / 32 + gap * S₀ / 24 + gap * S₀ / 64) := by ring
            _ ≤ (gap * S₀ / 16 + gap * S₀ / 8) +
                (gap * S₀ / 32 + gap * S₀ / 24 + gap * S₀ / 64) :=
              add_le_add_left hmissLog _
            _ = _ := by ring
        _ < gap * S₀ / 2 := hcostScale
        _ = gap / 2 * S₀ := by ring
    have hlowmargin : B + sigma * L x < gap / 2 * S₀ := by
      have hnonneg : 0 ≤ miss + Real.log b := add_nonneg hmissNonneg hlogbNonneg
      have hle : B + sigma * L x ≤ miss + B + sigma * L x + Real.log b := by
        have h := add_le_add_left hnonneg (B + sigma * L x)
        simpa [add_assoc, add_comm, add_left_comm] using h
      exact hle.trans_lt hmargin
    have hhighmargin : miss + B + Real.log b ≤ gap / 2 * S₀ := by
      have hsigNonneg : 0 ≤ sigma * L x := mul_nonneg hsigmaPos.le hL.le
      have hle : miss + B + Real.log b ≤
          miss + B + Real.log b + sigma * L x := by
        have h := add_le_add_left hsigNonneg (miss + B + Real.log b)
        simpa [add_assoc, add_comm, add_left_comm] using h
      have hmarginLe : miss + B + Real.log b + sigma * L x ≤ gap / 2 * S₀ := by
        simpa [add_assoc, add_comm, add_left_comm] using hmargin.le
      exact hle.trans hmarginLe
    have hmidlow : m * S₀ - D.c₁ * S₀ = gap / 2 * S₀ := by
      dsimp [m, gap]
      ring
    have hmidhigh : D.c₂ * S₀ - m * S₀ = gap / 2 * S₀ := by
      dsimp [m, gap]
      ring
    have hlogRatio (c : ℝ) (hc : 0 < c) :
        Real.log (c * x / ((r : ℝ) *
          (Erdos821.P7Core.outsideSlotProduct D z s : ℝ))) =
          Real.log c + L x - Real.log (r : ℝ) -
            Real.log (Erdos821.P7Core.outsideSlotProduct D z s : ℝ) := by
      have hnum : 0 < c * x := mul_pos hc hxpos
      have hden : 0 < (r : ℝ) *
          (Erdos821.P7Core.outsideSlotProduct D z s : ℝ) := mul_pos hrpos hprodpos
      rw [Real.log_div hnum.ne' hden.ne']
      rw [Real.log_mul hc.ne' hxpos.ne', Real.log_mul hrpos.ne' hprodpos.ne']
      simp only [L]
      ring
    have hlogA :
        Real.log (a * x / ((r : ℝ) *
          (Erdos821.P7Core.outsideSlotProduct D z s : ℝ))) =
          Real.log a + L x - Real.log (r : ℝ) -
            Real.log (Erdos821.P7Core.outsideSlotProduct D z s : ℝ) :=
      hlogRatio a (lt_trans zero_lt_one ha)
    have hlogB :
        Real.log (b * x / ((r : ℝ) *
          (Erdos821.P7Core.outsideSlotProduct D z s : ℝ))) =
          Real.log b + L x - Real.log (r : ℝ) -
            Real.log (Erdos821.P7Core.outsideSlotProduct D z s : ℝ) :=
      hlogRatio b hbpos
    have hlogLower : D.c₁ * S₀ ≤
        Real.log (a * x / ((r : ℝ) *
          (Erdos821.P7Core.outsideSlotProduct D z s : ℝ))) := by
      rw [hlogA]
      have haLog : 0 ≤ Real.log a := Real.log_nonneg (le_of_lt ha)
      have hroom : D.c₁ * S₀ ≤ m * S₀ - B - sigma * L x := by
        linarith only [hlowmargin, hmidlow]
      linarith only [hlow, hlogr, haLog, hroom]
    have hlogUpper :
        Real.log (b * x / ((r : ℝ) *
          (Erdos821.P7Core.outsideSlotProduct D z s : ℝ))) ≤ D.c₂ * S₀ := by
      rw [hlogB]
      have hle : Real.log b + (m * S₀ + miss + B) ≤ D.c₂ * S₀ := by
        linarith only [hhighmargin, hmidhigh]
      linarith only [hhigh, hlogrNonneg, hle]
    have hratioAPos : 0 < a * x / ((r : ℝ) *
        (Erdos821.P7Core.outsideSlotProduct D z s : ℝ)) :=
      div_pos (mul_pos (lt_trans zero_lt_one ha) hxpos) (mul_pos hrpos hprodpos)
    have hratioBPos : 0 < b * x / ((r : ℝ) *
        (Erdos821.P7Core.outsideSlotProduct D z s : ℝ)) :=
      div_pos (mul_pos hbpos hxpos) (mul_pos hrpos hprodpos)
    have hleft : Real.exp (D.c₁ * S₀) ≤
        a * x / ((r : ℝ) * Erdos821.P7Core.outsideSlotProduct D z s) := by
      calc
        _ ≤ Real.exp (Real.log (a * x / ((r : ℝ) *
            (Erdos821.P7Core.outsideSlotProduct D z s : ℝ)))) :=
          Real.exp_le_exp.mpr hlogLower
        _ = _ := Real.exp_log hratioAPos
    have hright :
        b * x / ((r : ℝ) * Erdos821.P7Core.outsideSlotProduct D z s) ≤
          Real.exp (D.c₂ * S₀) := by
      calc
        _ = Real.exp (Real.log (b * x / ((r : ℝ) *
            (Erdos821.P7Core.outsideSlotProduct D z s : ℝ)))) :=
          (Real.exp_log hratioBPos).symm
        _ ≤ _ := Real.exp_le_exp.mpr hlogUpper
    exact ⟨hleft, hright⟩

end Erdos821.P7Place

end
end

-- Source module Erdos821.P7.Bounds
section
noncomputable section

namespace Erdos821.P7Core

/-- The prefix, Q lower and placement inputs are proved. The final local
free-window estimate remains an explicit input. -/
theorem candidate_bounds_of_final_helpers
    (hwindow : FreeWindowBoundsTask) :
    Erdos821.Blueprint.candidate_bounds_statement :=
  candidate_bounds_of_pending_helpers hwindow
    Erdos821.P7Place.CandidatePlacementTask_proof
    Erdos821.P7Prefix.PrefixHarmonicTask_proof
    Erdos821.P7Hq.harmonicQLowerTask_proof

example (hwindow : FreeWindowBoundsTask) :
    Erdos821.Blueprint.candidate_bounds_statement :=
  candidate_bounds_of_final_helpers hwindow

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7Free.Window
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Free
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P7Core

theorem prime_window_subset_band (D : BandData) (x a b y : ℝ)
    (hlo : Real.exp (D.c₁ * D.scale x 0) ≤ a * y)
    (hhi : b * y ≤ Real.exp (D.c₂ * D.scale x 0))
    (hby : 0 ≤ b * y) :
    (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime ⊆ D.band x 0 := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hrange := Finset.mem_Icc.mp hp'.1
  have hpLo : a * y ≤ (p : ℝ) := Nat.ceil_le.mp hrange.1
  have hpHi : (p : ℝ) ≤ b * y := (Nat.le_floor_iff hby).mp hrange.2
  have hpPrime : p.Prime := hp'.2
  unfold BandData.band
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_Icc.mpr
    constructor
    · exact Nat.ceil_le.mpr (hlo.trans hpLo)
    · exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr (hpHi.trans hhi)
  · exact hpPrime

theorem prime_mem_window_of_real_bounds (p : ℕ) (a b y : ℝ)
    (hp : p.Prime) (hlo : a * y ≤ (p : ℝ))
    (hhi : (p : ℝ) ≤ b * y) (hby : 0 ≤ b * y) :
    p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime := by
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_Icc.mpr
    exact ⟨Nat.ceil_le.mpr hlo, (Nat.le_floor_iff hby).mpr hhi⟩
  · exact hp

end Erdos821.P7Free

end
end
