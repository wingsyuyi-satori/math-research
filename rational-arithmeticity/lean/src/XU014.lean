module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU003
public import XU010
public import XU012
public import XU013
public import XUCommon

@[expose] public section

-- Source module Erdos821.Classical.DivisorMoments
section
open scoped BigOperators

namespace Erdos821.Classical

/-- The divisor count is submultiplicative. -/
theorem divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  let S := a.primeFactors ∪ b.primeFactors
  have hS : (a * b).primeFactors = S := by
    simp [S, Nat.primeFactors_mul ha hb]
  rw [Nat.card_divisors (mul_ne_zero ha hb), Nat.card_divisors ha,
    Nat.card_divisors hb, hS]
  have hA : ∏ p ∈ S, (a.factorization p + 1) =
      ∏ p ∈ a.primeFactors, (a.factorization p + 1) := by
    symm
    apply Finset.prod_subset (Finset.subset_union_left)
    intro p hp hpA
    have hpz : a.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hpA
    simp [hpz]
  have hB : ∏ p ∈ S, (b.factorization p + 1) =
      ∏ p ∈ b.primeFactors, (b.factorization p + 1) := by
    symm
    apply Finset.prod_subset (Finset.subset_union_right)
    intro p hp hpB
    have hpz : b.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hpB
    simp [hpz]
  have hprod : ∀ p ∈ S,
      a.factorization p + b.factorization p + 1 ≤
        (a.factorization p + 1) * (b.factorization p + 1) := by
    intro p hp
    nlinarith [Nat.zero_le (a.factorization p * b.factorization p)]
  calc
    _ = ∏ p ∈ S, (a.factorization p + b.factorization p + 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_mul ha hb]
      rfl
    _ ≤ ∏ p ∈ S, ((a.factorization p + 1) * (b.factorization p + 1)) := by
      apply Finset.prod_le_prod
      intro p hp
      exact hprod p hp
    _ = _ := by rw [Finset.prod_mul_distrib, hA, hB]


/-- The generalized divisor function of order `2^k` majorizes the `k`-th
power of the ordinary divisor count. -/
theorem divisorMultiplicity_pow_lower (k n : ℕ) (hn : 0 < n) :
    n.divisors.card ^ k ≤ OAI.LargePrimeGaps.divisorMultiplicity (2 ^ k) n := by
  induction k generalizing n with
  | zero =>
      simp [OAI.LargePrimeGaps.divisorMultiplicity, hn.ne']
  | succ k ih =>
      let q := 2 ^ k
      have hpow : 2 ^ (k + 1) = q + q := by
        dsimp [q]
        rw [pow_succ, Nat.mul_two]
      rw [hpow]
      have hrep (m : ℕ) :
          OAI.LargePrimeGaps.divisorMultiplicity (q + q) m =
            ∑ d ∈ m.divisors,
              OAI.LargePrimeGaps.divisorMultiplicity q d *
                OAI.LargePrimeGaps.divisorMultiplicity q (m / d) := by
        rw [OAI.LargePrimeGaps.divisorMultiplicity, pow_add,
          ArithmeticFunction.mul_apply]
        rw [Nat.sum_divisorsAntidiagonal
          (fun a b => (ArithmeticFunction.zeta ^ q) a * (ArithmeticFunction.zeta ^ q) b)]
        rfl
      calc
        n.divisors.card ^ (k + 1) = n.divisors.card ^ k * n.divisors.card := by
          rw [pow_succ]
        _ = ∑ d ∈ n.divisors, n.divisors.card ^ k := by simp [mul_comm]
        _ ≤ ∑ d ∈ n.divisors,
            OAI.LargePrimeGaps.divisorMultiplicity q d *
              OAI.LargePrimeGaps.divisorMultiplicity q (n / d) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hdp : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
          have hqp : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdp
          have hfac : d * (n / d) = n := Nat.mul_div_cancel' hdvd
          have hcount : n.divisors.card ≤ d.divisors.card * (n / d).divisors.card := by
            calc
              n.divisors.card = (d * (n / d)).divisors.card := by rw [hfac]
              _ ≤ d.divisors.card * (n / d).divisors.card := divisors_card_mul_le d (n / d)
          calc
            n.divisors.card ^ k ≤
                (d.divisors.card * (n / d).divisors.card) ^ k :=
              Nat.pow_le_pow_left hcount k
            _ = d.divisors.card ^ k * (n / d).divisors.card ^ k := by rw [Nat.mul_pow]
            _ ≤ OAI.LargePrimeGaps.divisorMultiplicity q d *
                OAI.LargePrimeGaps.divisorMultiplicity q (n / d) :=
              Nat.mul_le_mul (ih d hdp) (ih (n / d) hqp)
        _ = OAI.LargePrimeGaps.divisorMultiplicity (q + q) n := (hrep n).symm


/-- The fixed divisor moments have logarithmic reciprocal and counting bounds. -/
def DivisorMoments : Prop :=
  ∀ k : ℕ, ∃ C K : ℝ, 0 < K ∧ ∀ Y : ℝ, 1 ≤ Y →
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ k / n) ≤
      K * Real.log (2 * Y) ^ C ∧
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ k) ≤
      K * Y * Real.log (2 * Y) ^ C

theorem divisorMoments : DivisorMoments := by
  intro k
  let D : ℕ := 2 ^ k
  let c : ℝ := 1 + (Real.log 2)⁻¹
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨(D : ℝ), c ^ D, by positivity, ?_⟩
  intro Y hY
  let N : ℕ := ⌊Y⌋₊
  have hN : 1 ≤ N :=
    (Nat.le_floor_iff (le_trans (by norm_num) hY)).2 (by exact_mod_cast hY)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le (le_trans (by norm_num) hY)
  have hN2Y : (N : ℝ) ≤ 2 * Y := by nlinarith [hNY, hY]
  have hlogY : Real.log (N : ℝ) ≤ Real.log (2 * Y) :=
    Real.log_le_log hNpos (by nlinarith [hN2Y])
  have hlog2Y : Real.log 2 ≤ Real.log (2 * Y) :=
    Real.log_le_log (by norm_num) (by nlinarith [hY])
  have hlogpos : 0 < Real.log (2 * Y) :=
    Real.log_pos (by nlinarith [hY])
  have hharm : (harmonic N : ℝ) ≤ c * Real.log (2 * Y) := by
    calc
      (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
      _ ≤ 1 + Real.log (2 * Y) := by simpa [add_comm] using add_le_add_left hlogY 1
      _ ≤ c * Real.log (2 * Y) := by
        have hprod : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * Y) := by
          calc
            1 = (Real.log 2)⁻¹ * Real.log 2 := by field_simp [hlog2.ne']
            _ ≤ (Real.log 2)⁻¹ * Real.log (2 * Y) :=
              mul_le_mul_of_nonneg_left hlog2Y (inv_nonneg.mpr hlog2.le)
        dsimp [c]
        nlinarith [hprod]
  have hrec :
      (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n) ≤
        (harmonic N : ℝ) ^ D := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
          (OAI.LargePrimeGaps.divisorMultiplicity D n : ℝ) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnp : 0 < n := by
          have hn' := Finset.mem_Icc.mp hn
          omega
        have hmaj : (n.divisors.card : ℝ) ^ k ≤
            (OAI.LargePrimeGaps.divisorMultiplicity D n : ℝ) := by
          exact_mod_cast divisorMultiplicity_pow_lower k n hnp
        exact div_le_div_of_nonneg_right hmaj (by positivity)
      _ ≤ (harmonic N : ℝ) ^ D :=
        OAI.LargePrimeGaps.sum_divisorMultiplicity_reciprocal_le D N
  have hrecBound :
      (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n) ≤
        c ^ D * Real.log (2 * Y) ^ (D : ℝ) := by
    calc
      _ ≤ (harmonic N : ℝ) ^ D := hrec
      _ ≤ (c * Real.log (2 * Y)) ^ D := by
        have hHnonneg : (0 : ℝ) ≤ (harmonic N : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          apply Finset.sum_nonneg
          intro i hi
          positivity
        exact pow_le_pow_left₀ hHnonneg hharm D
      _ = c ^ D * Real.log (2 * Y) ^ D := by rw [mul_pow]
      _ = c ^ D * Real.log (2 * Y) ^ (D : ℝ) := by simp [Real.rpow_natCast]
  have hunweighted :
      (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k) ≤
        Y * (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N, Y * ((n.divisors.card : ℝ) ^ k / n) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnI := Finset.mem_Icc.mp hn
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnY : (n : ℝ) ≤ Y := by
          exact (Nat.cast_le.mpr hnI.2).trans hNY
        have hfactor :
            (n.divisors.card : ℝ) ^ k =
              ((n.divisors.card : ℝ) ^ k / n) * (n : ℝ) := by
          field_simp [hnpos.ne']
        calc
          (n.divisors.card : ℝ) ^ k =
              ((n.divisors.card : ℝ) ^ k / n) * (n : ℝ) := hfactor
          _ ≤ ((n.divisors.card : ℝ) ^ k / n) * Y :=
            mul_le_mul_of_nonneg_left hnY
              (div_nonneg (by positivity) hnpos.le)
          _ = Y * ((n.divisors.card : ℝ) ^ k / n) := by ring
      _ = Y * (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n) := by
        rw [Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · simpa only [N] using hrecBound
  · calc
      _ ≤ Y * (c ^ D * Real.log (2 * Y) ^ (D : ℝ)) := by
        exact hunweighted.trans (mul_le_mul_of_nonneg_left hrecBound (by positivity))
      _ = c ^ D * Y * Real.log (2 * Y) ^ (D : ℝ) := by ring


/-- The order-`m` generalized divisor function is at most `τ(n)^(m-1)`. -/
theorem divisorMultiplicity_order_le (m n : ℕ) (hn : 0 < n) :
    OAI.LargePrimeGaps.divisorMultiplicity (m + 1) n ≤ n.divisors.card ^ m := by
  induction m generalizing n with
  | zero =>
      simp [OAI.LargePrimeGaps.divisorMultiplicity, hn.ne']
  | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by omega,
        OAI.LargePrimeGaps.divisorMultiplicity_succ]
      calc
        (∑ d ∈ n.divisors,
            OAI.LargePrimeGaps.divisorMultiplicity (m + 1) d) ≤
            ∑ d ∈ n.divisors, n.divisors.card ^ m := by
          apply Finset.sum_le_sum
          intro d hd
          have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hdp : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
          have hsub : d.divisors ⊆ n.divisors := by
            intro e he
            exact Nat.mem_divisors.mpr
              ⟨(Nat.mem_divisors.mp he).1.trans hdvd, hn.ne'⟩
          have hcard : d.divisors.card ≤ n.divisors.card := Finset.card_le_card hsub
          exact (ih d hdp).trans (Nat.pow_le_pow_left hcard m)
        _ = n.divisors.card ^ m * n.divisors.card := by simp [mul_comm]
        _ = n.divisors.card ^ (m + 1) := by rw [pow_succ]


/-- Iterated Dirichlet convolution of a nonempty list of sequences. -/
noncomputable def dirichletConvList : List (ℕ → ℂ) → ℕ → ℂ
  | [], _ => 0
  | [f], n => f n
  | f :: g :: fs, n =>
      ∑ d ∈ n.divisors, f d * dirichletConvList (g :: fs) (n / d)

/-- A convolution coefficient is bounded by the factorization count times
one coefficient bound for each input sequence. -/
theorem dirichletConvList_norm_le (R : ℝ) (hR : 0 ≤ R) :
    ∀ fs : List (ℕ → ℂ), fs ≠ [] →
      (∀ f ∈ fs, ∀ n, 0 < n → ‖f n‖ ≤ R) →
      ∀ n, 0 < n →
        ‖dirichletConvList fs n‖ ≤
          R ^ fs.length * (n.divisors.card : ℝ) ^ fs.length := by
  intro fs
  induction fs with
  | nil =>
      simp
  | cons f tail ih =>
      intro hne hb n hn
      cases tail with
      | nil =>
          have hcard : 1 ≤ n.divisors.card := by
            have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
            have hp := Finset.card_pos.mpr ⟨1, h1⟩
            omega
          have hbase : ‖f n‖ ≤ R * (n.divisors.card : ℝ) := by
            calc
              ‖f n‖ ≤ R := hb f (by simp) n hn
              _ = R * 1 := by ring
              _ ≤ R * (n.divisors.card : ℝ) := by
                have hcardR : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast hcard
                exact mul_le_mul_of_nonneg_left hcardR hR
          simpa [dirichletConvList] using hbase
      | cons g rest =>
          have hbTail : ∀ a ∈ g :: rest, ∀ m, 0 < m → ‖a m‖ ≤ R := by
            intro a ha m hm
            have hmem : a ∈ f :: g :: rest := by
              simpa only [List.mem_cons] using (Or.inr ha : a = f ∨ a ∈ g :: rest)
            exact hb a hmem m hm
          have hneTail : g :: rest ≠ [] := by simp
          let ℓ : ℕ := (g :: rest).length
          have hlen : (f :: g :: rest).length = ℓ + 1 := by
            simp [ℓ]
          rw [dirichletConvList]
          rw [hlen]
          calc
            ‖∑ d ∈ n.divisors, f d * dirichletConvList (g :: rest) (n / d)‖ ≤
                ∑ d ∈ n.divisors,
                  ‖f d * dirichletConvList (g :: rest) (n / d)‖ := norm_sum_le _ _
            _ ≤ ∑ d ∈ n.divisors,
                  R * (R ^ ℓ * (n.divisors.card : ℝ) ^ ℓ) := by
              apply Finset.sum_le_sum
              intro d hd
              have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
              have hdp : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
              have hqp : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdp
              have hqdiv : n / d ∣ n := Nat.div_dvd_of_dvd hdvd
              have hsub : (n / d).divisors ⊆ n.divisors := by
                intro e he
                exact Nat.mem_divisors.mpr
                  ⟨(Nat.mem_divisors.mp he).1.trans hqdiv, hn.ne'⟩
              have hcard : (n / d).divisors.card ≤ n.divisors.card :=
                Finset.card_le_card hsub
              have hconv := ih hneTail hbTail (n / d) hqp
              calc
                ‖f d * dirichletConvList (g :: rest) (n / d)‖ =
                    ‖f d‖ * ‖dirichletConvList (g :: rest) (n / d)‖ := norm_mul _ _
                _ ≤ R * (R ^ ℓ * ((n / d).divisors.card : ℝ) ^ ℓ) :=
                  mul_le_mul (hb f (by simp) d hdp) hconv
                    (norm_nonneg _) hR
                _ ≤ R * (R ^ ℓ * (n.divisors.card : ℝ) ^ ℓ) := by
                  gcongr
            _ = (n.divisors.card : ℝ) *
                  (R * (R ^ ℓ * (n.divisors.card : ℝ) ^ ℓ)) := by simp
            _ = R ^ (ℓ + 1) * (n.divisors.card : ℝ) ^ (ℓ + 1) := by
              rw [pow_succ, pow_succ]
              ring


/-- The squared coefficients of a fixed iterated convolution have a
logarithmic-power bound on each dyadic interval. -/
theorem dirichletConvList_square_sum_dyad (R : ℝ) (hR : 0 ≤ R)
    (fs : List (ℕ → ℂ)) (hfs : fs ≠ [])
    (hb : ∀ f ∈ fs, ∀ n, 0 < n → ‖f n‖ ≤ R)
    (U : ℕ) (hU : 1 ≤ U) :
    ∃ C K : ℝ, 0 < K ∧
      (∑ n ∈ Finset.Icc U (2 * U),
        ‖dirichletConvList fs n‖ ^ 2) ≤
        R ^ (2 * fs.length) * K * (2 * (U : ℝ)) *
          Real.log (2 * (2 * (U : ℝ))) ^ C := by
  let k : ℕ := 2 * fs.length
  obtain ⟨C, K, hK, hm⟩ := divisorMoments k
  let Y : ℝ := 2 * (U : ℝ)
  have hY : 1 ≤ Y := by
    dsimp [Y]
    exact_mod_cast (show 1 ≤ 2 * U by omega)
  have hfloor : ⌊Y⌋₊ = 2 * U := by
    dsimp [Y]
    rw [show (2 : ℝ) * (U : ℝ) = ((2 * U : ℕ) : ℝ) by norm_num]
    exact Nat.floor_natCast _
  have hm' :
      (∑ n ∈ Finset.Icc 1 (2 * U), (n.divisors.card : ℝ) ^ k) ≤
        K * (2 * (U : ℝ)) * Real.log (2 * (2 * (U : ℝ))) ^ C := by
    simpa [Y, hfloor] using (hm Y hY).2
  have hsub : Finset.Icc U (2 * U) ⊆ Finset.Icc 1 (2 * U) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hnU, hn2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hn2⟩
  have htausum :
      (∑ n ∈ Finset.Icc U (2 * U), (n.divisors.card : ℝ) ^ k) ≤
        (∑ n ∈ Finset.Icc 1 (2 * U), (n.divisors.card : ℝ) ^ k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn hnot
    positivity
  have hterms (n : ℕ) (hn : n ∈ Finset.Icc U (2 * U)) :
      ‖dirichletConvList fs n‖ ^ 2 ≤
        R ^ (2 * fs.length) * (n.divisors.card : ℝ) ^ k := by
    have hnpos : 0 < n := by
      have h := (Finset.mem_Icc.mp hn).1
      omega
    have hcoeff := dirichletConvList_norm_le R hR fs hfs hb n hnpos
    have hcoeff_nonneg :
        0 ≤ R ^ fs.length * (n.divisors.card : ℝ) ^ fs.length := by
      positivity
    calc
      ‖dirichletConvList fs n‖ ^ 2 ≤
          (R ^ fs.length * (n.divisors.card : ℝ) ^ fs.length) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hcoeff_nonneg).2 hcoeff
      _ = R ^ (2 * fs.length) * (n.divisors.card : ℝ) ^ k := by
        calc
          _ = R ^ (fs.length * 2) *
              (n.divisors.card : ℝ) ^ (fs.length * 2) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
          _ = R ^ (2 * fs.length) * (n.divisors.card : ℝ) ^ k := by
            simp [k, Nat.mul_comm]
  refine ⟨C, K, hK, ?_⟩
  calc
    (∑ n ∈ Finset.Icc U (2 * U),
        ‖dirichletConvList fs n‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc U (2 * U),
          R ^ (2 * fs.length) * (n.divisors.card : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro n hn
      exact hterms n hn
    _ = R ^ (2 * fs.length) *
        (∑ n ∈ Finset.Icc U (2 * U), (n.divisors.card : ℝ) ^ k) := by
      rw [← Finset.mul_sum]
    _ ≤ R ^ (2 * fs.length) *
        (∑ n ∈ Finset.Icc 1 (2 * U), (n.divisors.card : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left htausum (by positivity)
    _ ≤ R ^ (2 * fs.length) *
        (K * (2 * (U : ℝ)) * Real.log (2 * (2 * (U : ℝ))) ^ C) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = R ^ (2 * fs.length) * K * (2 * (U : ℝ)) *
        Real.log (2 * (2 * (U : ℝ))) ^ C := by ring

end Erdos821.Classical







namespace Erdos821.DivisorHarmonic

open Erdos821.Classical

/-- If each convolution factor is bounded by `R/n`, its coefficient at `n`
is bounded by the divisor majorant with the same reciprocal index. -/
theorem dirichletConvList_norm_le_recip (R : ℝ) (hR : 0 ≤ R)
    (fs : List (ℕ → ℂ)) (hfs : fs ≠ [])
    (hb : ∀ f ∈ fs, ∀ n, 0 < n → ‖f n‖ ≤ R / (n : ℝ))
    (n : ℕ) (hn : 0 < n) :
    ‖dirichletConvList fs n‖ ≤
      R ^ fs.length * (n.divisors.card : ℝ) ^ fs.length / n := by
  have hmul (fs : List (ℕ → ℂ)) (n : ℕ) :
      dirichletConvList (fs.map (fun f m => (m : ℂ) * f m)) n =
        (n : ℂ) * dirichletConvList fs n := by
    induction fs generalizing n with
    | nil => simp [dirichletConvList]
    | cons f tail ih =>
        cases tail with
        | nil => simp [dirichletConvList]
        | cons g rest =>
            change (∑ d ∈ n.divisors,
                ((d : ℂ) * f d) *
                  dirichletConvList ((g :: rest).map (fun a m => (m : ℂ) * a m)) (n / d)) =
              (n : ℂ) *
                (∑ d ∈ n.divisors,
                  f d * dirichletConvList (g :: rest) (n / d))
            calc
              (∑ d ∈ n.divisors,
                  ((d : ℂ) * f d) *
                    dirichletConvList ((g :: rest).map (fun a m => (m : ℂ) * a m)) (n / d)) =
                  ∑ d ∈ n.divisors,
                    ((d : ℂ) * f d) * (((n / d : ℕ) : ℂ) * dirichletConvList (g :: rest) (n / d)) := by
                      apply Finset.sum_congr rfl
                      intro d hd
                      rw [ih]
              _ = ∑ d ∈ n.divisors,
                  (n : ℂ) * (f d * dirichletConvList (g :: rest) (n / d)) := by
                      apply Finset.sum_congr rfl
                      intro d hd
                      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
                      have hfac : (d : ℂ) * ((n / d : ℕ) : ℂ) = (n : ℂ) := by
                        exact_mod_cast Nat.mul_div_cancel' hdvd
                      rw [← hfac]
                      ring
              _ = (n : ℂ) *
                  (∑ d ∈ n.divisors,
                    f d * dirichletConvList (g :: rest) (n / d)) := by
                      rw [Finset.mul_sum]
  let w : (ℕ → ℂ) → ℕ → ℂ := fun f m => (m : ℂ) * f m
  have hmapne : fs.map w ≠ [] := by simpa using hfs
  have hwb : ∀ g ∈ fs.map w, ∀ m, 0 < m → ‖g m‖ ≤ R := by
    intro g hg m hm
    rcases List.mem_map.mp hg with ⟨f, hf, hfg⟩
    subst g
    dsimp [w]
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    calc
      ‖(m : ℂ) * f m‖ = (m : ℝ) * ‖f m‖ := by simp
      _ ≤ (m : ℝ) * (R / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (hb f hf m hm) hmR.le
      _ = R := by field_simp
  have hconv := dirichletConvList_norm_le R hR (fs.map w) hmapne hwb n hn
  have hscaled :
      (n : ℝ) * ‖dirichletConvList fs n‖ ≤
        R ^ fs.length * (n.divisors.card : ℝ) ^ fs.length := by
    calc
      (n : ℝ) * ‖dirichletConvList fs n‖ =
          ‖(n : ℂ) * dirichletConvList fs n‖ := by simp
      _ = ‖dirichletConvList (fs.map w) n‖ := by
        rw [hmul]
      _ ≤ R ^ (fs.map w).length * (n.divisors.card : ℝ) ^ (fs.map w).length := hconv
      _ = R ^ fs.length * (n.divisors.card : ℝ) ^ fs.length := by simp
  apply (le_div_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn)).2
  nlinarith [hscaled]

/-- The squared coefficients of a reciprocal-index convolution have a
logarithmic-power bound divided by the dyadic scale. -/
theorem dirichletConvList_recip_square_sum_dyad (R : ℝ) (hR : 0 ≤ R)
    (fs : List (ℕ → ℂ)) (hfs : fs ≠ [])
    (hb : ∀ f ∈ fs, ∀ n, 0 < n → ‖f n‖ ≤ R / (n : ℝ))
    (U : ℕ) (hU : 1 ≤ U) :
    ∃ C K : ℝ, 0 < K ∧
      (∑ n ∈ Finset.Icc U (2 * U),
        ‖dirichletConvList fs n‖ ^ 2) ≤
        R ^ (2 * fs.length) * K *
          Real.log (2 * (2 * (U : ℝ))) ^ C / U := by
  let k : ℕ := 2 * fs.length
  obtain ⟨C, K, hK, hm⟩ := divisorMoments k
  let Y : ℝ := 2 * (U : ℝ)
  have hY : 1 ≤ Y := by
    dsimp [Y]
    exact_mod_cast (show 1 ≤ 2 * U by omega)
  have hfloor : ⌊Y⌋₊ = 2 * U := by
    dsimp [Y]
    rw [show (2 : ℝ) * (U : ℝ) = ((2 * U : ℕ) : ℝ) by norm_num]
    exact Nat.floor_natCast _
  have hm' :
      (∑ n ∈ Finset.Icc 1 (2 * U), (n.divisors.card : ℝ) ^ k / n) ≤
        K * Real.log (2 * (2 * (U : ℝ))) ^ C := by
    simpa [Y, hfloor] using (hm Y hY).1
  have hsub : Finset.Icc U (2 * U) ⊆ Finset.Icc 1 (2 * U) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hnU, hn2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hn2⟩
  have hrecSum :
      (∑ n ∈ Finset.Icc U (2 * U), (n.divisors.card : ℝ) ^ k / n) ≤
        (∑ n ∈ Finset.Icc 1 (2 * U), (n.divisors.card : ℝ) ^ k / n) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn hnot
    positivity
  have hterms (n : ℕ) (hnmem : n ∈ Finset.Icc U (2 * U)) :
      ‖dirichletConvList fs n‖ ^ 2 ≤
        (R ^ (2 * fs.length) / (U : ℝ)) *
          ((n.divisors.card : ℝ) ^ k / n) := by
    have hnU : U ≤ n := (Finset.mem_Icc.mp hnmem).1
    have hnpos : 0 < n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have hnUreal : (U : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnU
    have hden : (n : ℝ) * U ≤ (n : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) * U) :=
      one_div_le_one_div_of_le (mul_pos hnR hUR) hden
    have hfrac :
        (n.divisors.card : ℝ) ^ k / (n : ℝ) ^ 2 ≤
          (n.divisors.card : ℝ) ^ k / (n : ℝ) / U := by
      calc
        _ = (n.divisors.card : ℝ) ^ k * (1 / (n : ℝ) ^ 2) := by ring
        _ ≤ (n.divisors.card : ℝ) ^ k * (1 / ((n : ℝ) * U)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (n.divisors.card : ℝ) ^ k / (n : ℝ) / U := by
          field_simp [hnR.ne', hUR.ne']
    have hcoef := dirichletConvList_norm_le_recip R hR fs hfs hb n hnpos
    calc
      ‖dirichletConvList fs n‖ ^ 2 ≤
          (R ^ fs.length * (n.divisors.card : ℝ) ^ fs.length / n) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hcoef
      _ = R ^ (2 * fs.length) *
          ((n.divisors.card : ℝ) ^ k / (n : ℝ) ^ 2) := by
        calc
          _ = (R ^ fs.length * (n.divisors.card : ℝ) ^ fs.length) ^ 2 /
                (n : ℝ) ^ 2 := by rw [div_pow]
          _ = R ^ (fs.length * 2) *
                (n.divisors.card : ℝ) ^ (fs.length * 2) / (n : ℝ) ^ 2 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
          _ = R ^ (2 * fs.length) *
                ((n.divisors.card : ℝ) ^ k / (n : ℝ) ^ 2) := by
              simp [k, Nat.mul_comm]
              ring
      _ ≤ R ^ (2 * fs.length) *
          ((n.divisors.card : ℝ) ^ k / (n : ℝ) / U) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (R ^ (2 * fs.length) / (U : ℝ)) *
          ((n.divisors.card : ℝ) ^ k / n) := by ring
  have hQ : 0 ≤ R ^ (2 * fs.length) / (U : ℝ) := by positivity
  refine ⟨C, K, hK, ?_⟩
  calc
    (∑ n ∈ Finset.Icc U (2 * U),
        ‖dirichletConvList fs n‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc U (2 * U),
          (R ^ (2 * fs.length) / (U : ℝ)) *
            ((n.divisors.card : ℝ) ^ k / n) := by
      apply Finset.sum_le_sum
      intro n hn
      exact hterms n hn
    _ = (R ^ (2 * fs.length) / (U : ℝ)) *
        (∑ n ∈ Finset.Icc U (2 * U),
          (n.divisors.card : ℝ) ^ k / n) := by
      rw [← Finset.mul_sum]
    _ ≤ (R ^ (2 * fs.length) / (U : ℝ)) *
        (∑ n ∈ Finset.Icc 1 (2 * U),
          (n.divisors.card : ℝ) ^ k / n) :=
      mul_le_mul_of_nonneg_left hrecSum hQ
    _ ≤ (R ^ (2 * fs.length) / (U : ℝ)) *
        (K * Real.log (2 * (2 * (U : ℝ))) ^ C) :=
      mul_le_mul_of_nonneg_left hm' hQ
    _ = R ^ (2 * fs.length) * K *
        Real.log (2 * (2 * (U : ℝ))) ^ C / U := by ring

end Erdos821.DivisorHarmonic



theorem Erdos821.Blueprint.DivisorMoments_proof :
    Erdos821.Blueprint.DivisorMoments := Erdos821.Classical.divisorMoments

example : type_of% @Erdos821.Blueprint.DivisorMoments_proof =
    Erdos821.Blueprint.DivisorMoments := rfl

end

-- Source module Erdos821.Classical.HarmonicCharacters
section
open scoped BigOperators
open Filter MeasureTheory

namespace Erdos821.DivisorHarmonic

open OAI.LargePrimeGaps

/-- Siegel--Walfisz for a nonprincipal character at an arbitrary level,
with the explicit cost of removing primes dividing the level. -/
theorem primeCharacterError_nonprincipal_bound (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      0 < q → 2 ≤ y → 1 ≤ Real.log y →
      (Real.log y) ^ (2 * A + 2) ≤ y →
      (q : ℝ) ≤ (Real.log y) ^ B → χ ≠ 1 →
      ‖primeCharacterError y χ‖ ≤
        M * y * (Real.log y) ^ (-A) +
          (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log q := by
  obtain ⟨M, hM, hbound⟩ := primeCharacterError_log_bound A B hA hB
  refine ⟨M, hM, ?_⟩
  intro y q χ hq hy hlog hpower hqlog hχ
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hcond : (χ.conductor : ℝ) ≤ (Real.log y) ^ B := by
    calc
      (χ.conductor : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd hq χ.conductor_dvd_level
      _ ≤ (Real.log y) ^ B := hqlog
  letI : NeZero χ.conductor :=
    ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq)⟩
  have hprim : χ.primitiveCharacter ≠ 1 := by
    intro h
    exact hχ ((primitiveCharacter_eq_one_iff hq χ).mp h)
  have hmain := hbound χ.conductor χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive y hy hlog hpower hcond
  calc
    ‖primeCharacterError y χ‖ ≤
        ‖primeCharacterError y χ.primitiveCharacter‖ +
          (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log q :=
      primeCharacterError_le_primitive y hq χ
    _ ≤ M * y * (Real.log y) ^ (-A) +
          (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log q := by
      exact add_le_add hmain le_rfl

/-- The character sum weighted by the Chebyshev theta coefficients. -/
noncomputable def thetaCharacterPrefix {q : ℕ}
    (y : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, χ (n : ZMod q) * (theta n : ℂ)

/-- Replacing von Mangoldt weights by prime logarithmic weights costs at most
the elementary prime-power error. -/
theorem thetaCharacterPrefix_norm_le {q : ℕ} (y : ℝ)
    (χ : DirichletCharacter ℂ q) (hy : 1 ≤ y) (hχ : χ ≠ 1) :
    ‖thetaCharacterPrefix y χ‖ ≤
      ‖primeCharacterError y χ‖ + 2 * Real.sqrt y * Real.log y := by
  let X : ℕ := ⌊y⌋₊
  have hX : 1 ≤ X := by
    apply (Nat.le_floor_iff (show 0 ≤ y by linarith)).2
    exact_mod_cast hy
  have hXreal : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXle : (X : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hsum :
      primeCharacterPrefix y χ - thetaCharacterPrefix y χ =
        ∑ n ∈ Finset.Ioc 0 X,
          χ (n : ZMod q) *
            ((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ) := by
    simp only [primeCharacterPrefix, thetaCharacterPrefix, X]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    push_cast
    rw [← mul_sub]
  have hdiff :
      ‖primeCharacterPrefix y χ - thetaCharacterPrefix y χ‖ ≤
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    rw [hsum]
    calc
      ‖∑ n ∈ Finset.Ioc 0 X,
          χ (n : ZMod q) *
            ((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ)‖ ≤
          ∑ n ∈ Finset.Ioc 0 X,
            ‖χ (n : ZMod q) *
              ((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc 0 X,
            (ArithmeticFunction.vonMangoldt n - theta n : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnonneg :
              0 ≤ ArithmeticFunction.vonMangoldt n - theta n :=
            sub_nonneg.mpr (theta_le_vonMangoldt n)
          calc
            ‖χ (n : ZMod q) *
                ((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ)‖ =
                ‖χ (n : ZMod q)‖ *
                  ‖((ArithmeticFunction.vonMangoldt n - theta n : ℝ) : ℂ)‖ :=
                    norm_mul _ _
            _ = ‖χ (n : ZMod q)‖ *
                  (ArithmeticFunction.vonMangoldt n - theta n : ℝ) := by
                    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
            _ ≤ 1 * (ArithmeticFunction.vonMangoldt n - theta n : ℝ) :=
              mul_le_mul_of_nonneg_right (χ.norm_le_one _) hnonneg
            _ = ArithmeticFunction.vonMangoldt n - theta n := by ring
      _ = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) :=
        sum_vonMangoldt_sub_theta X
      _ ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
        Chebyshev.psi_sub_theta_le hXreal
  have hlogXnonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXreal
  have hlogXle : Real.log (X : ℝ) ≤ Real.log y :=
    Real.log_le_log (by linarith) hXle
  have hsqrtXle : Real.sqrt (X : ℝ) ≤ Real.sqrt y := Real.sqrt_le_sqrt hXle
  have hmain :
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤
        2 * Real.sqrt y * Real.log y := by
    have hprod := mul_le_mul hsqrtXle hlogXle hlogXnonneg (Real.sqrt_nonneg y)
    calc
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) =
          2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by ring
      _ ≤ 2 * (Real.sqrt y * Real.log y) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 2 * Real.sqrt y * Real.log y := by ring
  have herr : ‖primeCharacterError y χ‖ = ‖primeCharacterPrefix y χ‖ := by
    simp [primeCharacterError, hχ]
  calc
    ‖thetaCharacterPrefix y χ‖ =
        ‖primeCharacterPrefix y χ -
          (primeCharacterPrefix y χ - thetaCharacterPrefix y χ)‖ := by
            congr 1
            ring
    _ ≤ ‖primeCharacterPrefix y χ‖ +
          ‖primeCharacterPrefix y χ - thetaCharacterPrefix y χ‖ := norm_sub_le _ _
    _ ≤ ‖primeCharacterError y χ‖ + 2 * Real.sqrt y * Real.log y := by
      rw [herr]
      exact add_le_add (le_rfl) (hdiff.trans hmain)

/-- Uniform power saving for the theta-character prefix of nonprincipal characters. -/
theorem thetaCharacterPrefix_log_bound (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop,
      ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
        0 < q → (q : ℝ) ≤ (Real.log y) ^ B → χ ≠ 1 →
        ‖thetaCharacterPrefix y χ‖ ≤ K * y * (Real.log y) ^ (-A) := by
  let c₀ : ℝ := (Real.log 2)⁻¹
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    positivity
  obtain ⟨M, hM, hSW⟩ :=
    primeCharacterError_nonprincipal_bound (A + 1) B (by linarith) hB
  have hlogEvent : ∀ᶠ y : ℝ in atTop, 2 ≤ Real.log y := by
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with y hy
    calc
      2 = Real.log (Real.exp 2) := by simp
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos _) hy
  have hSWPowerEvent : ∀ᶠ y : ℝ in atTop,
      (Real.log y) ^ (2 * (A + 1) + 2) ≤ y := by
    simpa only [Real.rpow_one] using
      (eventually_log_rpow_le_rpow (2 * (A + 1) + 2) (by norm_num : (0 : ℝ) < 1))
  have hConductorPowerEvent : ∀ᶠ y : ℝ in atTop,
      (Real.log y) ^ (A + B + 3) ≤ Real.sqrt y := by
    filter_upwards [eventually_log_rpow_le_rpow (A + B + 3)
      (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))] with y hy
    simpa only [Real.sqrt_eq_rpow] using hy
  have hPrimePowerEvent : ∀ᶠ y : ℝ in atTop,
      (Real.log y) ^ (A + 2) ≤ Real.sqrt y := by
    filter_upwards [eventually_log_rpow_le_rpow (A + 2)
      (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))] with y hy
    simpa only [Real.sqrt_eq_rpow] using hy
  have hLargeEvent : ∀ᶠ y : ℝ in atTop, c₀ ^ 2 ≤ y :=
    eventually_ge_atTop (c₀ ^ 2)
  have hEvents : ∀ᶠ y : ℝ in atTop,
      2 ≤ Real.log y ∧
      (Real.log y) ^ (2 * (A + 1) + 2) ≤ y ∧
      (Real.log y) ^ (A + B + 3) ≤ Real.sqrt y ∧
      (Real.log y) ^ (A + 2) ≤ Real.sqrt y ∧ c₀ ^ 2 ≤ y := by
    filter_upwards [hlogEvent, hSWPowerEvent, hConductorPowerEvent,
      hPrimePowerEvent, hLargeEvent] with y hlog hSWp hCp hPp hlarge
    exact ⟨hlog, hSWp, hCp, hPp, hlarge⟩
  refine ⟨M + 2, by linarith, ?_⟩
  filter_upwards [hEvents] with y hY
  rcases hY with ⟨hLtwo, hSWpower, hCpower, hPpower, hlarge⟩
  intro q χ hq hqlog hχ
  let L : ℝ := Real.log y
  have hLtwo' : 2 ≤ L := by simpa [L] using hLtwo
  have hLpos : 0 < L := by linarith
  have hLone : 1 ≤ L := by linarith
  have hypos : 0 < y := by
    have hc₀sq : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
    exact lt_of_lt_of_le hc₀sq hlarge
  have hSWpower' : L ^ (2 * (A + 1) + 2) ≤ y := by
    simpa [L] using hSWpower
  have hYexp : Real.exp L = y := by
    dsimp [L]
    exact Real.exp_log hypos
  have hYtwo : 2 ≤ y := by
    calc
      2 ≤ Real.exp 2 := by
        have h := Real.add_one_le_exp 2
        linarith
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = y := hYexp
  have hlog1 : 1 ≤ Real.log y := by simpa [L] using hLone
  have herror := hSW y q χ hq hYtwo hlog1 hSWpower' hqlog hχ
  have htheta := thetaCharacterPrefix_norm_le y χ (by linarith) hχ
  have hXone : 1 ≤ ⌊y⌋₊ := by
    apply (Nat.le_floor_iff (show 0 ≤ y by linarith)).2
    exact_mod_cast (show (1 : ℝ) ≤ y by linarith)
  have hXne : ⌊y⌋₊ ≠ 0 := by omega
  have hXle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hNatPow : 2 ^ Nat.log 2 ⌊y⌋₊ ≤ ⌊y⌋₊ :=
    Nat.pow_log_le_self 2 hXne
  have hNatPowReal : (2 : ℝ) ^ Nat.log 2 ⌊y⌋₊ ≤ (⌊y⌋₊ : ℝ) := by
    exact_mod_cast hNatPow
  have hNatLogMul :
      (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log 2 ≤ L := by
    calc
      _ = Real.log ((2 : ℝ) ^ Nat.log 2 ⌊y⌋₊) := by
        rw [Real.log_pow]
      _ ≤ Real.log y :=
        Real.log_le_log (by positivity) (hNatPowReal.trans hXle)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNatLog :
      (Nat.log 2 ⌊y⌋₊ : ℝ) ≤ L / Real.log 2 := by
    apply (le_div_iff₀ hlog2pos).2
    simpa [mul_comm] using hNatLogMul
  have hqone : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hq)
  have hqreal : 1 ≤ (q : ℝ) := by exact_mod_cast hqone
  have hlogqnonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqreal
  have hlogqle : Real.log (q : ℝ) ≤ (q : ℝ) := Real.log_le_self (by positivity)
  have hmulRpow (u v : ℝ) : L ^ u * L ^ v = L ^ (u + v) := by
    rw [← Real.rpow_add hLpos]
  have hLmul (u : ℝ) : L ^ u * L = L ^ (u + 1) := by
    calc
      L ^ u * L = L ^ u * L ^ 1 := by rw [Real.rpow_one]
      _ = L ^ (u + 1) := hmulRpow u 1
  have hconductor :
      (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log (q : ℝ) ≤ c₀ * L ^ (B + 1) := by
    calc
      _ ≤ (L / Real.log 2) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right hNatLog hlogqnonneg
      _ ≤ (L / Real.log 2) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogqle (by positivity)
      _ ≤ (L / Real.log 2) * L ^ B :=
        mul_le_mul_of_nonneg_left hqlog (by positivity)
      _ = c₀ * L ^ (B + 1) := by
        dsimp [c₀]
        calc
          _ = (Real.log 2)⁻¹ * (L ^ B * L) := by ring
          _ = (Real.log 2)⁻¹ * L ^ (B + 1) := by rw [hLmul B]
  have hconductorAbs :
      (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log (q : ℝ) ≤ y / L ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)).2
    calc
      _ * L ^ A ≤ c₀ * L ^ (B + 1) * L ^ A :=
        mul_le_mul_of_nonneg_right hconductor (by positivity)
      _ = c₀ * L ^ (A + B + 1) := by
        calc
          _ = c₀ * (L ^ (B + 1) * L ^ A) := by ring
          _ = c₀ * L ^ (A + B + 1) := by
            rw [hmulRpow (B + 1) A]
            congr 1
            simp [add_comm, add_assoc]
      _ ≤ c₀ * L ^ (A + B + 3) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hLone (by linarith)) hc₀.le
      _ ≤ c₀ * Real.sqrt y := mul_le_mul_of_nonneg_left hCpower hc₀.le
      _ ≤ y := by
        have hsqrtSq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by linarith)
        have hsqrtSq' : Real.sqrt y * Real.sqrt y = y := by
          simpa only [pow_two] using hsqrtSq
        have hc₀sqrt : c₀ ≤ Real.sqrt y := by
          nlinarith [hsqrtSq', hlarge, sq_nonneg (c₀ - Real.sqrt y),
            Real.sqrt_nonneg y, hc₀.le]
        calc
          c₀ * Real.sqrt y ≤ Real.sqrt y * Real.sqrt y :=
            mul_le_mul_of_nonneg_right hc₀sqrt (Real.sqrt_nonneg y)
          _ = y := hsqrtSq'
  have hprimePower :
      2 * Real.sqrt y * L ≤ y / L ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)).2
    have hLprod : L * L ^ A = L ^ (A + 1) := by
      calc
        _ = L ^ 1 * L ^ A := by rw [Real.rpow_one]
        _ = L ^ (1 + A) := hmulRpow 1 A
        _ = L ^ (A + 1) := by congr 1; ring
    have hstep : 2 * L ^ (A + 1) ≤ L ^ (A + 2) := by
      calc
        _ = L ^ (A + 1) * 2 := by ring
        _ ≤ L ^ (A + 1) * L :=
          mul_le_mul_of_nonneg_left hLtwo' (Real.rpow_nonneg (le_of_lt hLpos) _)
        _ = L ^ (A + 2) := by
          calc
            _ = L ^ (A + 1 + 1) := hLmul (A + 1)
            _ = L ^ (A + 2) := by congr 1; ring
    calc
      _ = Real.sqrt y * (2 * (L * L ^ A)) := by ring
      _ = Real.sqrt y * (2 * L ^ (A + 1)) := by rw [hLprod]
      _ ≤ Real.sqrt y * L ^ (A + 2) :=
        mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg y)
      _ ≤ Real.sqrt y * Real.sqrt y :=
        mul_le_mul_of_nonneg_left hPpower (Real.sqrt_nonneg y)
      _ = y := by
        simpa only [pow_two] using (Real.sq_sqrt (by linarith : 0 ≤ y))
  have hmainSW :
      M * y * L ^ (-(A + 1)) ≤ M * (y / L ^ A) := by
    calc
      _ ≤ M * y * L ^ (-A) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hLone (by linarith))
          (mul_nonneg hM.le hypos.le)
      _ = M * (y / L ^ A) := by
        rw [Real.rpow_neg hLpos.le]
        ring
  calc
    ‖thetaCharacterPrefix y χ‖ ≤
        ‖primeCharacterError y χ‖ + 2 * Real.sqrt y * L := by
      simpa [L] using htheta
    _ ≤ (M * y * L ^ (-(A + 1)) +
          (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log (q : ℝ)) +
          2 * Real.sqrt y * L := add_le_add herror le_rfl
    _ ≤ M * (y / L ^ A) + (y / L ^ A) + (y / L ^ A) := by
      exact add_le_add (add_le_add hmainSW hconductorAbs) hprimePower
    _ = (M + 2) * y * L ^ (-A) := by
      rw [Real.rpow_neg hLpos.le]
      ring

/-- The Mellin weight dual to the theta coefficients. -/
noncomputable def thetaMellinWeight (t y : ℝ) : ℂ :=
  Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ * (Real.log y : ℂ)⁻¹

/-- The derivative of the Mellin-over-prime weight has the usual `(|t|+2)/(y² log y)` bound. -/
theorem thetaMellinWeight_deriv_norm_le (t y : ℝ) (hy : 0 < y)
    (hlog : 1 ≤ Real.log y) :
    ‖deriv (thetaMellinWeight t) y‖ ≤ (|t| + 2) / (y ^ 2 * Real.log y) := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hlogpos : 0 < Real.log y := lt_of_lt_of_le (by norm_num) hlog
  have hlogC : (Real.log y : ℂ) ≠ 0 := by exact_mod_cast hlogpos.ne'
  have hm : HasDerivAt (fun z : ℝ => Erdos821.Blueprint.Analytic.mellin z t)
      ((Complex.I * (t : ℂ) * (y : ℂ)⁻¹) *
        Erdos821.Blueprint.Analytic.mellin y t) y := by
    have hlog' := HasDerivAt.ofReal_comp (Real.hasDerivAt_log hy.ne')
    convert (hlog'.const_mul (Complex.I * (t : ℂ))).cexp using 1 <;>
      simp [Erdos821.Blueprint.Analytic.mellin] <;> ring
  have hid : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y :=
    HasDerivAt.ofReal_comp (hasDerivAt_id y)
  have hyInv := hid.inv hyC
  have hlogInv :=
    (HasDerivAt.ofReal_comp (Real.hasDerivAt_log hy.ne')).inv hlogC
  have hweight := (hm.mul hyInv).mul hlogInv
  change ‖deriv ((fun z : ℝ => Erdos821.Blueprint.Analytic.mellin z t) *
    (fun z : ℝ => (z : ℂ))⁻¹ *
    (fun z : ℝ => (Real.log z : ℂ))⁻¹) y‖ ≤ _
  rw [hweight.deriv]
  change ‖((Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
      Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ +
      Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)) *
      (Real.log y : ℂ)⁻¹ +
      Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
        (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2))‖ ≤ _
  have hmnorm : ‖Erdos821.Blueprint.Analytic.mellin y t‖ = 1 := by
    simp [Erdos821.Blueprint.Analytic.mellin, Complex.norm_exp, Complex.mul_re]
  have hInorm : ‖Complex.I‖ = 1 := by simp
  have hynorm : ‖(y : ℂ)‖ = y := by simp [abs_of_pos hy]
  have hlognorm : ‖(Real.log y : ℂ)‖ = Real.log y := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogpos]
  have hterm₁ :
      ‖Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
        Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹‖ = |t| / y ^ 2 := by
    simp [norm_inv, hmnorm, hInorm, hynorm, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hterm₂ :
      ‖Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)‖ = 1 / y ^ 2 := by
    simp [norm_div, hmnorm, hynorm, Complex.norm_real, Real.norm_eq_abs]
  have hterm₃ :
      ‖Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
        (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2)‖ =
        1 / (y ^ 2 * (Real.log y) ^ 2) := by
    simp [norm_mul, norm_div, norm_inv, hmnorm, hynorm, hlognorm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, abs_of_pos hlogpos]
    ring
  calc
    _ ≤ ‖Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
          Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ +
          Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)‖ *
        ‖((Real.log y : ℂ)⁻¹)‖ +
        ‖Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
          (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2)‖ := by
      calc
        _ ≤ ‖(Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
              Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ +
              Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)) *
              (Real.log y : ℂ)⁻¹‖ +
            ‖Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
              (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2)‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul]
    _ ≤ (|t| / y ^ 2 + 1 / y ^ 2) * (1 / Real.log y) +
          1 / (y ^ 2 * (Real.log y) ^ 2) := by
      have hab := norm_add_le
        (Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
          Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹)
        (Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2))
      calc
        _ ≤ (‖Complex.I * (t : ℂ) * (y : ℂ)⁻¹ *
              Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹‖ +
              ‖Erdos821.Blueprint.Analytic.mellin y t * (-1 / (y : ℂ) ^ 2)‖) *
              ‖(Real.log y : ℂ)⁻¹‖ +
            ‖Erdos821.Blueprint.Analytic.mellin y t * (y : ℂ)⁻¹ *
              (-((y⁻¹ : ℝ) : ℂ) / (Real.log y : ℂ) ^ 2)‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) le_rfl
        _ = _ := by
          rw [hterm₁, hterm₂, hterm₃, norm_inv, hlognorm]
          simp [one_div]
    _ ≤ (|t| + 2) / (y ^ 2 * Real.log y) := by
      have hinv : 1 / Real.log y ≤ 1 := by
        apply (div_le_iff₀ hlogpos).2
        linarith
      have hden : 0 < y ^ 2 * Real.log y := by positivity
      have hEq : (|t| / y ^ 2 + 1 / y ^ 2) * (1 / Real.log y) +
          1 / (y ^ 2 * (Real.log y) ^ 2) =
          (|t| + 1 + 1 / Real.log y) / (y ^ 2 * Real.log y) := by
        field_simp
      rw [hEq]
      apply (div_le_div_iff₀ hden hden).2
      nlinarith [abs_nonneg t]





end Erdos821.DivisorHarmonic

namespace Erdos821.Blueprint

open Analytic
open OAI.LargePrimeGaps

set_option maxHeartbeats 1000000 in
/-- The harmonic character estimate follows from the theta-character prefix bound by Abel
summation with the Mellin-over-prime weight. -/
theorem HarmonicCharacters_proof : HarmonicCharacters := by
  intro c C B A hc hC hB hA
  let E : ℝ := A + B + 2
  let D : ℝ := 2 * E / c
  let β : ℝ := 2 * B / c
  have hE : 0 < E := by dsimp [E]; linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨M, hM, hThetaEventually⟩ :=
    Erdos821.DivisorHarmonic.thetaCharacterPrefix_log_bound D β hD hβ
  obtain ⟨Yθ, hThetaFrom⟩ := Filter.eventually_atTop.1 hThetaEventually
  let Ybig : ℝ := max 1 Yθ
  have hLogLim : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hULim : Tendsto (fun x : ℝ => (Real.log x) ^ (c / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < c / 2)).comp hLogLim
  have hXEvents : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ 1 ≤ Real.log x ∧ 3 ≤ (Real.log x) ^ (c / 2) ∧
        Real.log Ybig ≤ (Real.log x) ^ (c / 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hLogLim.eventually_ge_atTop 1, hULim.eventually_ge_atTop 3,
      hULim.eventually_ge_atTop (Real.log Ybig)] with x hx hL hU hY
    exact ⟨hx, hL, hU, hY⟩
  refine ⟨(2 + 6 * C) * M, by positivity, ?_⟩
  filter_upwards [hXEvents] with x hx
  rcases hx with ⟨hx2, hLone, hu3, hYbigLog⟩
  let L : ℝ := Real.log x
  let u : ℝ := L ^ (c / 2)
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hLone' : 1 ≤ L := by simpa [L] using hLone
  have hu3' : 3 ≤ u := by simpa [L, u] using hu3
  have hYbigLog' : Real.log Ybig ≤ u := by simpa [L, u] using hYbigLog
  have hU_sq : u ^ 2 = L ^ c := by
    dsimp [u]
    rw [pow_two, ← Real.rpow_add hLpos]
    congr 1
    ring
  have hExp2u : 2 ≤ Real.exp (2 * u) := by
    have h := Real.add_one_le_exp (2 * u)
    linarith [hu3']
  have hExpU : 2 * Real.exp u ≤ Real.exp (L ^ c) := by
    calc
      2 * Real.exp u ≤ Real.exp u * Real.exp (2 * u) := by
        nlinarith [Real.exp_pos u, hExp2u]
      _ = Real.exp (u + 2 * u) := by rw [← Real.exp_add]
      _ ≤ Real.exp (u ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hu3']
      _ = Real.exp (L ^ c) := by rw [hU_sq]
  have hLpow : 1 ≤ L ^ c := by
    calc
      1 = (1 : ℝ) ^ c := by simp
      _ ≤ L ^ c := Real.rpow_le_rpow (by norm_num) hLone' (by linarith)
  have hExpLtwo : 2 ≤ Real.exp (L ^ c) := by
    have h := Real.add_one_le_exp (L ^ c)
    linarith [hLpow]
  intro lo hi t r χ hlo hlohi hhi hr hrLog hχ ht
  let a : ℕ := ⌈lo⌉₊
  let n : ℕ := a - 1
  let m : ℕ := ⌊hi⌋₊
  have hloPos : 0 < lo := by
    have hlo' : Real.exp (L ^ c) ≤ lo := by simpa [L, Analytic.L] using hlo
    exact (Real.exp_pos _).trans_le hlo'
  have haPos : 1 ≤ a := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro ha0
    have hloNonpos : lo ≤ 0 := (Nat.ceil_eq_zero.mp (by simpa [a] using ha0))
    linarith
  have hna : n + 1 = a := by
    dsimp [n]
    exact Nat.sub_add_cancel haPos
  have haLeLo : lo ≤ (a : ℝ) := by
    dsimp [a]
    exact_mod_cast Nat.le_ceil lo
  have hnCast : (n : ℝ) = (a : ℝ) - 1 := by
    dsimp [n]
    rw [Nat.cast_sub (by omega : 1 ≤ a)]
    simp
  have hloLarge : 2 ≤ lo := by
    calc
      2 ≤ Real.exp (L ^ c) := hExpLtwo
      _ ≤ lo := hlo
  have hloExp : Real.exp (L ^ c) ≤ lo := by simpa [L, Analytic.L] using hlo
  have hnLeLo : lo - 1 ≤ (n : ℝ) := by
    rw [hnCast]
    linarith
  have hnHalf : lo / 2 ≤ (n : ℝ) := by
    have : lo / 2 ≤ lo - 1 := by linarith
    exact this.trans hnLeLo
  have hnExp : Real.exp u ≤ (n : ℝ) := by
    have huExp : Real.exp u ≤ Real.exp (L ^ c) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      nlinarith [hExpU]
    calc
      Real.exp u ≤ Real.exp (L ^ c) / 2 := huExp
      _ ≤ lo / 2 := by exact div_le_div_of_nonneg_right hloExp (by norm_num)
      _ ≤ (n : ℝ) := hnHalf
  have hYθLe : Yθ ≤ Real.exp u := by
    have hYexp : Ybig ≤ Real.exp u := by
      calc
        Ybig = Real.exp (Real.log Ybig) := by
          rw [Real.exp_log]
          dsimp [Ybig]
          positivity
        _ ≤ Real.exp u := Real.exp_le_exp.mpr hYbigLog'
    exact le_trans (le_max_right 1 Yθ) hYexp
  have hnYθ : Yθ ≤ (n : ℝ) := hYθLe.trans hnExp
  have hnOne : 1 ≤ (n : ℝ) := by
    have h : 1 < Real.exp u := by
      have := Real.add_one_le_exp u
      have huPos : 0 < u := by linarith
      linarith
    linarith
  have hnNatOne : 1 ≤ n := by exact_mod_cast hnOne
  have hnm : n ≤ m := by
    have hhiFloor : hi ≤ ((m + 1 : ℕ) : ℝ) := by
      dsimp [m]
      exact_mod_cast (Nat.lt_floor_add_one hi).le
    have haUpper : a ≤ m + 1 := by
      dsimp [a]
      apply Nat.ceil_le.mpr
      exact hlohi.trans hhiFloor
    dsimp [n]
    omega
  have hnmReal : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hmOne : 1 ≤ (m : ℝ) := by exact hnOne.trans hnmReal
  have hmPos : 0 < (m : ℝ) := by linarith
  have hmLeHi : (m : ℝ) ≤ hi := by
    dsimp [m]
    exact Nat.floor_le (by linarith [hloPos, hlohi])
  have hLogN : u ≤ Real.log (n : ℝ) := by
    calc
      u = Real.log (Real.exp u) := by rw [Real.log_exp]
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hnExp
  have hBetaPow : u ^ β = L ^ B := by
    dsimp [β]
    rw [← Real.rpow_mul hLpos.le (c / 2) (2 * B / c)]
    congr 1
    field_simp
  have hDPow : u ^ (-D) = L ^ (-E) := by
    dsimp [D]
    rw [← Real.rpow_mul hLpos.le (c / 2) (- (2 * E / c))]
    congr 1
    field_simp
  have hLocalTheta (y : ℝ) (hny : (n : ℝ) ≤ y) :
      ‖Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ‖ ≤
        M * y * L ^ (-E) := by
    have hyPos : 0 < y := by linarith [hnOne]
    have hLogLower : u ≤ Real.log y := by
      calc
        u ≤ Real.log (n : ℝ) := hLogN
        _ ≤ Real.log y := Real.log_le_log (by linarith [hnOne]) hny
    have hqβ : (r : ℝ) ≤ (Real.log y) ^ β := by
      calc
        (r : ℝ) ≤ L ^ B := hrLog
        _ = u ^ β := hBetaPow.symm
        _ ≤ (Real.log y) ^ β :=
          Real.rpow_le_rpow (by positivity) hLogLower hβ.le
    have hTheta := hThetaFrom y (hnYθ.trans hny) r χ (by omega) hqβ hχ
    have hPower : (Real.log y) ^ (-D) ≤ L ^ (-E) := by
      calc
        (Real.log y) ^ (-D) ≤ u ^ (-D) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [hLogN]) hLogLower (by linarith [hD])
        _ = L ^ (-E) := hDPow
    exact hTheta.trans <| mul_le_mul_of_nonneg_left hPower
      (mul_nonneg hM.le hyPos.le)
  let coeff : ℕ → ℂ := fun k =>
    if n < k then χ (k : ZMod r) * (theta k : ℂ) else 0
  let partialTheta : ℝ → ℂ := fun y =>
    ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, coeff k
  have hPrefix (y : ℝ) (hny : (n : ℝ) ≤ y) :
      partialTheta y = Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ -
        Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ := by
    have hfloor : n ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith [hny])).2 hny
    have hfiltered :
        (Finset.Icc 0 ⌊y⌋₊).filter (fun k => n < k) = Finset.Ioc n ⌊y⌋₊ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hlocal :
        (∑ k ∈ Finset.Icc 0 ⌊y⌋₊, coeff k) =
          ∑ k ∈ Finset.Ioc n ⌊y⌋₊, χ (k : ZMod r) * (theta k : ℂ) := by
      change (∑ k ∈ Finset.Icc 0 ⌊y⌋₊,
        if n < k then χ (k : ZMod r) * (theta k : ℂ) else 0) = _
      rw [← hfiltered]
      simp only [Finset.sum_filter]
    have hsplit :
        (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, χ (k : ZMod r) * (theta k : ℂ)) =
          (∑ k ∈ Finset.Ioc 0 n, χ (k : ZMod r) * (theta k : ℂ)) +
            ∑ k ∈ Finset.Ioc n ⌊y⌋₊, χ (k : ZMod r) * (theta k : ℂ) := by
      rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le n) hfloor]
      exact Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_rfl : n ≤ n))
    have hTn : Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ =
        ∑ k ∈ Finset.Ioc 0 n, χ (k : ZMod r) * (theta k : ℂ) := by
      simp [Erdos821.DivisorHarmonic.thetaCharacterPrefix]
    calc
      partialTheta y = ∑ k ∈ Finset.Ioc n ⌊y⌋₊,
          χ (k : ZMod r) * (theta k : ℂ) := hlocal
      _ = (∑ k ∈ Finset.Ioc 0 ⌊y⌋₊,
            χ (k : ZMod r) * (theta k : ℂ)) -
          ∑ k ∈ Finset.Ioc 0 n, χ (k : ZMod r) * (theta k : ℂ) := by
            rw [hsplit]
            abel
      _ = Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ -
            Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ := by
              rw [Erdos821.DivisorHarmonic.thetaCharacterPrefix, hTn]
  have hPrefixNorm (y : ℝ) (hny : (n : ℝ) ≤ y) :
      ‖partialTheta y‖ ≤ 2 * M * y * L ^ (-E) := by
    rw [hPrefix y hny]
    have hyBound := hLocalTheta y hny
    have hnBound := hLocalTheta (n : ℝ) le_rfl
    calc
      ‖Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ -
          Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ‖ ≤
          ‖Erdos821.DivisorHarmonic.thetaCharacterPrefix y χ‖ +
            ‖Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ‖ := norm_sub_le _ _
      _ ≤ M * y * L ^ (-E) + M * (n : ℝ) * L ^ (-E) := add_le_add hyBound hnBound
      _ ≤ 2 * M * y * L ^ (-E) := by
        have hMR : 0 ≤ M * L ^ (-E) :=
          mul_nonneg hM.le (Real.rpow_nonneg hLpos.le _)
        calc
          _ = M * L ^ (-E) * (y + (n : ℝ)) := by ring
          _ ≤ M * L ^ (-E) * (y + y) :=
            mul_le_mul_of_nonneg_left (by linarith [hny]) hMR
          _ = 2 * M * y * L ^ (-E) := by ring
  have haEq : a = n + 1 := hna.symm
  have hPrimeInterval :
      (Finset.Icc a m).filter Nat.Prime = (Finset.Ioc n m).filter Nat.Prime := by
    have haSucc : a = Nat.succ n := by omega
    rw [haSucc]
    have hIcc : Finset.Icc (Nat.succ n) m = Finset.Ioc n m := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hIcc]
  let weight : ℝ → ℂ := Erdos821.DivisorHarmonic.thetaMellinWeight t
  have hWeightedEq :
      (∑ p ∈ (Finset.Icc a m).filter Nat.Prime,
          χ (p : ZMod r) * mellin (p : ℝ) t / (p : ℂ)) =
        ∑ k ∈ Finset.Ioc n m, weight (k : ℝ) * coeff k := by
    rw [hPrimeInterval, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    have hnk : n < k := (Finset.mem_Ioc.mp hk).1
    by_cases hprime : Nat.Prime k
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hprime.pos
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hprime.ne_zero
      have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
      have hlogne : (Real.log (k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogpos.ne'
      simp only [weight, coeff, if_pos hnk,
        Erdos821.DivisorHarmonic.thetaMellinWeight,
        OAI.LargePrimeGaps.theta, if_pos hprime]
      field_simp [hkC, hlogne]
      have hkCast : ((k : ℝ) : ℂ) = (k : ℂ) := by norm_cast
      rw [hkCast]
    · simp only [coeff, if_pos hnk, OAI.LargePrimeGaps.theta, if_neg hprime]
      simp [Nat.cast_zero]
  let s : Set ℝ := Set.Ioi 1
  have hlogRealCD : ContDiffOn ℝ 2 Real.log s := by
    apply (Real.contDiffOn_log (n := 2)).mono
    intro y hy
    change y ≠ 0
    have hy1 : 1 < y := Set.mem_Ioi.mp hy
    linarith
  have hlogComplexCD : ContDiffOn ℝ 2 (fun y : ℝ => (Real.log y : ℂ)) s := by
    change ContDiffOn ℝ 2 (Complex.ofRealCLM ∘ Real.log) s
    exact hlogRealCD.continuousLinearMap_comp Complex.ofRealCLM
  have hinnerCD : ContDiffOn ℝ 2
      (fun y : ℝ => Complex.I * (t : ℂ) * (Real.log y : ℂ)) s := by
    have h := ContDiffOn.const_smul (Complex.I * (t : ℂ)) hlogComplexCD
    simpa only [smul_eq_mul] using h
  have hmellinCD : ContDiffOn ℝ 2 (fun y : ℝ => mellin y t) s := by
    change ContDiffOn ℝ 2
      (fun y : ℝ => Complex.exp (Complex.I * (t : ℂ) * (Real.log y : ℂ))) s
    exact Complex.contDiff_exp.comp_contDiffOn hinnerCD
  have hyComplexCD : ContDiffOn ℝ 2 (fun y : ℝ => (y : ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffOn
  have hyInvCD : ContDiffOn ℝ 2 (fun y : ℝ => (y : ℂ)⁻¹) s :=
    hyComplexCD.inv (by
      intro y hy
      exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hy))))
  have hlogInvCD : ContDiffOn ℝ 2 (fun y : ℝ => (Real.log y : ℂ)⁻¹) s :=
    hlogComplexCD.inv (by
      intro y hy
      exact_mod_cast (Real.log_pos (Set.mem_Ioi.mp hy)).ne')
  have hweightCD : ContDiffOn ℝ 2 weight s := by
    change ContDiffOn ℝ 2
      (fun y : ℝ => mellin y t * (y : ℂ)⁻¹ * (Real.log y : ℂ)⁻¹) s
    exact (hmellinCD.mul hyInvCD).mul hlogInvCD
  have hwDiff : ∀ y ∈ Set.Icc (n : ℝ) (m : ℝ),
      DifferentiableAt ℝ weight y := by
    intro y hy
    have hygt1 : y ∈ s := by
      have hnexp1 : 1 < (n : ℝ) := by linarith [hnExp, Real.add_one_le_exp u]
      exact Set.mem_Ioi.mpr (lt_of_lt_of_le hnexp1 hy.1)
    exact (hweightCD.differentiableOn (by norm_num) y hygt1).differentiableAt
      (isOpen_Ioi.mem_nhds hygt1)
  have hderivCont : ContinuousOn (deriv weight) s :=
    (hweightCD.deriv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)).continuousOn
  have hIccSub : Set.Icc (n : ℝ) (m : ℝ) ⊆ Set.Ioi 1 := by
    intro y hy
    have hnexp1 : 1 < (n : ℝ) := by linarith [hnExp, Real.add_one_le_exp u]
    exact lt_of_lt_of_le hnexp1 hy.1
  have hderivIntegrable : IntegrableOn (deriv weight) (Set.Icc (n : ℝ) (m : ℝ)) :=
    (hderivCont.mono hIccSub).integrableOn_Icc
  have hProdIntegrable : IntegrableOn
      (fun y : ℝ => deriv weight y * partialTheta y) (Set.Icc (n : ℝ) (m : ℝ)) := by
    simpa only [partialTheta] using
      (integrableOn_mul_sum_Icc coeff (by positivity : (0 : ℝ) ≤ (n : ℝ)) hderivIntegrable)
  have hNormIntegrable : IntegrableOn
      (fun y : ℝ => ‖deriv weight y * partialTheta y‖) (Set.Icc (n : ℝ) (m : ℝ)) :=
    hProdIntegrable.norm
  let R : ℝ := 2 * M * (|t| + 2) * L ^ (-E)
  have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
  have hInvLog (y : ℝ) (hy : (n : ℝ) ≤ y) :
      1 ≤ Real.log y := by
    have hly : u ≤ Real.log y := by
      calc
        u ≤ Real.log (n : ℝ) := hLogN
        _ ≤ Real.log y := Real.log_le_log (by linarith [hnOne]) hy
    linarith [hu3']
  have hIntPointwise (y : ℝ) (hy : y ∈ Set.Icc (n : ℝ) (m : ℝ)) :
      ‖deriv weight y * partialTheta y‖ ≤ R * y⁻¹ := by
    have hypos : 0 < y := by linarith [hnOne, hy.1]
    have hlogy := hInvLog y hy.1
    have hderiv := Erdos821.DivisorHarmonic.thetaMellinWeight_deriv_norm_le t y hypos hlogy
    have hpartialTheta := hPrefixNorm y hy.1
    have hdenCompare : (|t| + 2) / (y ^ 2 * Real.log y) ≤ (|t| + 2) / y ^ 2 := by
      have hden₁ : 0 < y ^ 2 * Real.log y := by positivity
      have hden₂ : 0 < y ^ 2 := by positivity
      have hdenOrder : y ^ 2 ≤ y ^ 2 * Real.log y := by
        calc
          y ^ 2 = y ^ 2 * 1 := by ring
          _ ≤ y ^ 2 * Real.log y :=
            mul_le_mul_of_nonneg_left hlogy (sq_nonneg y)
      apply (div_le_div_iff₀ hden₁ hden₂).2
      exact mul_le_mul_of_nonneg_left hdenOrder (by positivity)
    calc
      ‖deriv weight y * partialTheta y‖ = ‖deriv weight y‖ * ‖partialTheta y‖ := norm_mul _ _
      _ ≤ ((|t| + 2) / (y ^ 2 * Real.log y)) *
            (2 * M * y * L ^ (-E)) :=
          mul_le_mul hderiv hpartialTheta (norm_nonneg _) (by positivity)
      _ ≤ ((|t| + 2) / y ^ 2) * (2 * M * y * L ^ (-E)) :=
          mul_le_mul_of_nonneg_right hdenCompare (by positivity)
      _ = R * y⁻¹ := by
        dsimp [R]
        field_simp
  have hRIntContinuous : ContinuousOn (fun y : ℝ => R * y⁻¹)
      (Set.Icc (n : ℝ) (m : ℝ)) := by
    intro y hy
    have hypos : y ≠ 0 := by linarith [hnOne, hy.1]
    fun_prop (disch := assumption)
  have hRIntIntegrable :
      IntegrableOn (fun y : ℝ => R * y⁻¹) (Set.Icc (n : ℝ) (m : ℝ)) := by
    exact hRIntContinuous.integrableOn_Icc (μ := volume)
  have hIntLe :
      (∫ y in (n : ℝ)..(m : ℝ), ‖deriv weight y * partialTheta y‖) ≤
        ∫ y in (n : ℝ)..(m : ℝ), R * y⁻¹ :=
    intervalIntegral.integral_mono_on hnmReal
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hnmReal).2 hNormIntegrable)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hnmReal).2 hRIntIntegrable)
      hIntPointwise
  have hLogRatio : Real.log ((m : ℝ) / (n : ℝ)) ≤ C * L := by
    have hnCastPos : 0 < (n : ℝ) := by linarith [hnOne]
    have hnCastOne : 1 ≤ (n : ℝ) := hnOne
    have hmNonneg : 0 ≤ (m : ℝ) := by linarith [hmOne]
    have hratio : (m : ℝ) / (n : ℝ) ≤ (m : ℝ) := by
      apply (div_le_iff₀ hnCastPos).2
      nlinarith [mul_le_mul_of_nonneg_left hnCastOne hmNonneg]
    have hratioPos : 0 < (m : ℝ) / (n : ℝ) := by positivity
    have hhiPos : 0 < hi := by linarith [hmPos, hmLeHi]
    calc
      Real.log ((m : ℝ) / (n : ℝ)) ≤ Real.log (m : ℝ) :=
        Real.log_le_log hratioPos hratio
      _ ≤ Real.log hi := Real.log_le_log hmPos hmLeHi
      _ ≤ C * L := by
        calc
          Real.log hi ≤ Real.log (x ^ C) := Real.log_le_log hhiPos hhi
          _ = C * L := by simp [L, Analytic.L, Real.log_rpow hxpos]
  have hIntNorm :
      ‖∫ y in (n : ℝ)..(m : ℝ), deriv weight y * partialTheta y‖ ≤ R * (C * L) := by
    calc
      _ ≤ ∫ y in (n : ℝ)..(m : ℝ), ‖deriv weight y * partialTheta y‖ :=
        intervalIntegral.norm_integral_le_integral_norm hnmReal
      _ ≤ ∫ y in (n : ℝ)..(m : ℝ), R * y⁻¹ := hIntLe
      _ = R * Real.log ((m : ℝ) / (n : ℝ)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_inv_of_pos (by linarith [hnOne]) hmPos]
      _ ≤ R * (C * L) := mul_le_mul_of_nonneg_left hLogRatio hRnonneg
  have hPlo : partialTheta (n : ℝ) = 0 := by
    rw [hPrefix (n : ℝ) le_rfl]
    simp
  have hPhi : partialTheta (m : ℝ) =
      Erdos821.DivisorHarmonic.thetaCharacterPrefix (m : ℝ) χ -
        Erdos821.DivisorHarmonic.thetaCharacterPrefix (n : ℝ) χ :=
    hPrefix (m : ℝ) (by exact_mod_cast hnm)
  have hPhiNorm : ‖partialTheta (m : ℝ)‖ ≤ 2 * M * (m : ℝ) * L ^ (-E) :=
    hPrefixNorm (m : ℝ) (by exact_mod_cast hnm)
  have hWeightNorm : ‖weight (m : ℝ)‖ ≤ 1 / (m : ℝ) := by
    have hmLog : 1 ≤ Real.log (m : ℝ) := hInvLog (m : ℝ) (by exact_mod_cast hnm)
    have hmLogPos : 0 < Real.log (m : ℝ) := by linarith
    have hmellin : ‖mellin (m : ℝ) t‖ = 1 := by
      have harg :
          Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ) =
            Complex.I * (t : ℂ) * Complex.log (m : ℂ) := by
        exact congrArg (fun z : ℂ => Complex.I * (t : ℂ) * z)
          (Complex.ofReal_log (by positivity : 0 ≤ (m : ℝ)))
      have hRe : (Complex.I * (t : ℂ) * Complex.log (m : ℂ)).re = 0 := by
        rw [Complex.mul_re]
        simp [Complex.mul_re, Complex.mul_im, Complex.log_im, Complex.natCast_arg]
      calc
        ‖mellin (m : ℝ) t‖ =
            Real.exp ((Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)).re) := by
              rw [Erdos821.Blueprint.Analytic.mellin, Complex.norm_exp]
        _ = Real.exp ((Complex.I * (t : ℂ) * Complex.log (m : ℂ)).re) := by rw [harg]
        _ = 1 := by rw [hRe]; simp
    have hmCast : ‖(m : ℂ)‖ = (m : ℝ) := by simp [abs_of_pos hmPos]
    have hlogCast : ‖(Real.log (m : ℝ) : ℂ)‖ = Real.log (m : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmLogPos]
    have hlogInv : 1 / Real.log (m : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hmLogPos).2
      linarith
    calc
      ‖weight (m : ℝ)‖ =
          (1 / (m : ℝ)) * (1 / Real.log (m : ℝ)) := by
            change ‖mellin (m : ℝ) t * (m : ℂ)⁻¹ *
              (Real.log (m : ℝ) : ℂ)⁻¹‖ = _
            rw [norm_mul, norm_mul, hmellin, norm_inv, hmCast, norm_inv, hlogCast]
            simp [one_div]
      _ ≤ (1 / (m : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hlogInv (by positivity)
      _ = 1 / (m : ℝ) := by ring
  have hAbel :=
    sum_mul_eq_sub_sub_integral_mul' (c := coeff) hnm hwDiff hderivIntegrable
  have hsumM :
      (∑ k ∈ Finset.Icc 0 m, coeff k) = partialTheta (m : ℝ) := by
    simp [partialTheta]
  have hsumN :
      (∑ k ∈ Finset.Icc 0 n, coeff k) = partialTheta (n : ℝ) := by
    simp [partialTheta]
  have hSetIntegralNorm :
      ‖∫ y in Set.Ioc (n : ℝ) (m : ℝ), deriv weight y * partialTheta y‖ ≤
        R * (C * L) := by
    rw [← intervalIntegral.integral_of_le hnmReal]
    exact hIntNorm
  have hAbelBound :
      ‖∑ k ∈ Finset.Ioc n m, weight (k : ℝ) * coeff k‖ ≤
        (2 + 6 * C) * M * L ^ (-A) := by
    rw [hAbel, hsumM, hsumN, hPlo]
    simp only [mul_zero, sub_zero]
    calc
      ‖weight (m : ℝ) * partialTheta (m : ℝ) -
          ∫ y in Set.Ioc (n : ℝ) (m : ℝ), deriv weight y * partialTheta y‖ ≤
          ‖weight (m : ℝ) * partialTheta (m : ℝ)‖ +
            ‖∫ y in Set.Ioc (n : ℝ) (m : ℝ), deriv weight y * partialTheta y‖ := norm_sub_le _ _
      _ ≤ (2 * M * L ^ (-E)) + R * (C * L) := by
        have hend : ‖weight (m : ℝ) * partialTheta (m : ℝ)‖ ≤ 2 * M * L ^ (-E) := by
          have hmne : (m : ℝ) ≠ 0 := hmPos.ne'
          calc
            _ = ‖weight (m : ℝ)‖ * ‖partialTheta (m : ℝ)‖ := norm_mul _ _
            _ ≤ (1 / (m : ℝ)) * (2 * M * (m : ℝ) * L ^ (-E)) :=
              mul_le_mul hWeightNorm hPhiNorm (norm_nonneg _) (by positivity)
            _ = 2 * M * L ^ (-E) * ((m : ℝ)⁻¹ * (m : ℝ)) := by ring
            _ = 2 * M * L ^ (-E) := by rw [inv_mul_cancel₀ hmne, mul_one]
        exact add_le_add hend hSetIntegralNorm
      _ ≤ (2 + 6 * C) * M * L ^ (-A) := by
        dsimp [R]
        have hLB : 1 ≤ L ^ B := by
          calc
            1 = L ^ (0 : ℝ) := by simp
            _ ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hLone' (by linarith)
        have htAbs : |t| + 2 ≤ 3 * L ^ B := by
          have ht' : |t| ≤ L ^ B := ht
          linarith
        have hExpE : B + 1 - E = -A - 1 := by dsimp [E]; ring
        have hExpEndpoint : -E ≤ -A := by dsimp [E]; linarith
        have hExpInt : B + 1 - E ≤ -A := by rw [hExpE]; linarith
        have hEndpoint : 2 * M * L ^ (-E) ≤ 2 * M * L ^ (-A) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hLone' hExpEndpoint) (by positivity)
        have hIntegral :
            (2 * M * (|t| + 2) * L ^ (-E)) * (C * L) ≤
              6 * M * C * L ^ (B + 1 - E) := by
          calc
            _ ≤ (2 * M * (3 * L ^ B) * L ^ (-E)) * (C * L) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left htAbs (by positivity))
                  (Real.rpow_nonneg hLpos.le _)) (by positivity)
            _ = 6 * M * C * L ^ (B + 1 - E) := by
              have hpow : L ^ B * L ^ (-E) * L = L ^ (B + 1 - E) := by
                have hLpowOne : L ^ (1 : ℝ) = L := Real.rpow_one L
                calc
                  _ = L ^ B * (L ^ (-E) * L ^ (1 : ℝ)) := by
                    conv_rhs => rw [hLpowOne]
                    ring
                  _ = L ^ B * L ^ (-E + 1) := by rw [← Real.rpow_add hLpos]
                  _ = L ^ (B + (-E + 1)) := by rw [← Real.rpow_add hLpos]
                  _ = L ^ (B + 1 - E) := by congr 1 <;> ring
              calc
                _ = 6 * M * C * (L ^ B * L ^ (-E) * L) := by ring
                _ = 6 * M * C * L ^ (B + 1 - E) := by rw [hpow]
        calc
          2 * M * L ^ (-E) + (2 * M * (|t| + 2) * L ^ (-E)) * (C * L) ≤
              2 * M * L ^ (-A) + 6 * M * C * L ^ (B + 1 - E) :=
                add_le_add hEndpoint hIntegral
          _ ≤ 2 * M * L ^ (-A) + 6 * M * C * L ^ (-A) := by
                exact add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hLone' hExpInt) (by positivity))
          _ = (2 + 6 * C) * M * L ^ (-A) := by ring
  rw [hWeightedEq]
  exact hAbelBound

example : type_of% @HarmonicCharacters_proof = HarmonicCharacters := rfl


end Erdos821.Blueprint

end

-- Source module Erdos821.P1.ClassicalInputs
section
namespace Erdos821.P1

theorem classical_inputs_of_harmonic
    (harmonic : Erdos821.Blueprint.HarmonicCharacters) :
    Erdos821.Blueprint.ClassicalInputs := by
  exact ⟨prime_progressions_proof, mertens_proof, harmonic,
    Erdos821.Blueprint.DivisorMoments_proof,
    Erdos821.Classical.blueprint_meanSquares,
    multiplicative_large_sieve_proof,
    Erdos821.Blueprint.DerivativeTests_proof,
    Erdos821.Classical.blueprint_lem_fourier_separation⟩

theorem classical_inputs_proof : Erdos821.Blueprint.ClassicalInputs :=
  classical_inputs_of_harmonic Erdos821.Blueprint.HarmonicCharacters_proof



end Erdos821.P1

/-- §1 classical inputs, assembled from the eight proved fields. -/
theorem Erdos821.Blueprint.classical_inputs : Erdos821.Blueprint.ClassicalInputs :=
  Erdos821.P1.classical_inputs_proof

end

-- Source module Erdos821.Blueprint.Assembly
section
/-! All ten package interfaces meet here. Both assembly proofs have no placeholder. -/
namespace Erdos821.Blueprint

/-- Proof functions expose the dependency order without using placeholder proofs. -/
structure PackageInterfaces : Prop where
  classical : ClassicalInputs
  sieve : ClassicalInputs → SieveInputs
  transference : ClassicalInputs → TransferenceInputs
  ideal : ClassicalInputs → IdealInputs
  shift : ClassicalInputs → SieveInputs → TransferenceInputs → IdealInputs → ShiftEstimate
  typeII : ClassicalInputs → ShiftEstimate → TypeIIEstimate
  proxies : ClassicalInputs → SieveInputs → ProxyInputs
  candidateGeometry : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ C : CandidateData, C.Geometry δ
  candidateBounds : ∀ (δ : ℝ) (C : CandidateData), C.Geometry δ → C.Bounds δ
  candidateTypeI : ∀ (δ : ℝ) (C : CandidateData), C.Geometry δ → C.Bounds δ → C.TypeI
  balanced : ∀ (δ : ℝ) (C : CandidateData),
    C.Geometry δ → C.Bounds δ → BalancedRoughBound C
  extraction : ClassicalInputs → SieveInputs → TypeIIEstimate → ProxyInputs →
    ∀ (δ : ℝ) (C : CandidateData), C.Geometry δ → C.Bounds δ → C.TypeI →
      BalancedRoughBound C → PrimeExtraction C
  count : ∀ (δ : ℝ), 0 < δ → ∀ C : CandidateData, C.Bounds δ → PrimeExtraction C →
    ∀ σ : ℝ, 0 < σ → ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (1 - σ) ≤ ((Erdos821.smoothShiftedPrimes δ x).card : ℝ)

/-- The dependency assembly itself can be audited without sorry-backed interfaces. -/
theorem supply_of_package_interfaces (h : PackageInterfaces) : Erdos821.SmoothShiftedPrimeSupply := by
  have hc := h.classical
  have hs := h.sieve hc
  have ht := h.transference hc
  have hi := h.ideal hc
  have hshift := h.shift hc hs ht hi
  have hii := h.typeII hc hshift
  have hp := h.proxies hc hs
  intro δ hδ hδ'
  obtain ⟨C, hC⟩ := h.candidateGeometry δ hδ hδ'
  have hb := h.candidateBounds δ C hC
  have htypeI := h.candidateTypeI δ C hC hb
  have hbal := h.balanced δ C hC hb
  have hextract := h.extraction hc hs hii hp δ C hC hb htypeI hbal
  exact h.count δ hδ C hb hextract

end Erdos821.Blueprint
namespace Erdos821
open Blueprint

end Erdos821

end

-- Source module Erdos821.P8.DensityTasks
section
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

/-- Task: moving-boundary dominated convergence, including integer thresholds. -/
def DensityContinuityTask : Prop :=
  ContinuousOn (fun v : ℝ × ℝ => roughDensity v.1 v.2)
    {v | 0 < v.1 ∧ v.1 < v.2}

/-- Task: simplex partition by the minimum coordinate, with null ties. -/
def DensityIntegralTask : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 / 2 →
    (∫ a : ℝ in b..(1 / 2 : ℝ), roughDensity a (1 - a) / a) =
      roughDensity b 1 - 1

/-- Task: uniform prime-list counting limit on a compact parameter region.
The full real-endpoint cell convention is (Y, exp(delta) Y]. -/
def RoughCellDensityTask : Prop :=
  ClassicalInputs → ∀ b wMax gap S : ℝ,
    0 < b → 0 < wMax → 0 < gap → 0 < S →
    ∀ eps : ℝ, 0 < eps → ∀ᶠ x : ℝ in atTop, ∀ gamma w : ℝ,
      b ≤ gamma → gamma + gap ≤ w → w ≤ wMax →
      (((Finset.Ioc ⌊x ^ w⌋₊ ⌊Real.exp (L x ^ (-S)) * x ^ w⌋₊).filter
        (rough (x ^ gamma))).card : ℝ) ≤
        (roughDensity gamma w + eps) * L x ^ (-S) * x ^ w / L x

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.Continuity
section
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

private def piSumCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, ContinuousLinearMap.proj i

private lemma measure_pi_sum_level_zero (n : ℕ) (hn : 0 < n) (c : ℝ) :
    volume {t : Fin n → ℝ | ∑ i, t i = c} = 0 := by
  let i : Fin n := ⟨0, hn⟩
  let v : Fin n → ℝ := Pi.single i c
  let A : AffineSubspace ℝ (Fin n → ℝ) := AffineSubspace.mk' v (piSumCLM n).toLinearMap.ker
  have hsumv : piSumCLM n v = c := by
    simp [piSumCLM, v]
  have hsumv' : (piSumCLM n).toLinearMap v = c := hsumv
  have hset : (A : Set (Fin n → ℝ)) = {t | ∑ j, t j = c} := by
    ext t
    change (piSumCLM n).toLinearMap (t - v) = 0 ↔ ∑ j, t j = c
    rw [map_sub, hsumv', sub_eq_zero]
    simp [piSumCLM]
  have hnot : (Pi.single i (c + 1) : Fin n → ℝ) ∉ A := by
    change (Pi.single i (c + 1) : Fin n → ℝ) ∉ (A : Set (Fin n → ℝ))
    rw [hset]
    simp [i]
  have hne : A ≠ ⊤ := by
    intro htop
    exact hnot (htop ▸ Set.mem_univ _)
  rw [← hset]
  exact Measure.addHaar_affineSubspace volume A hne

private lemma measure_pi_coordinate_level_zero (n : ℕ) (i : Fin n) (c : ℝ) :
    volume {t : Fin n → ℝ | t i = c} = 0 := by
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i c

private def densityIntegrand (gamma w : ℝ) (l : ℕ) (t : Fin (l - 1) → ℝ) : ℝ :=
  if (∀ i, gamma ≤ t i) ∧ (∑ i, t i) ≤ w - gamma then
    (w - ∑ i, t i)⁻¹ * ∏ i, (t i)⁻¹
  else 0

private lemma densityIntegrand_measurable (gamma w : ℝ) (l : ℕ) :
    Measurable (densityIntegrand gamma w l) := by
  unfold densityIntegrand
  have hcond : MeasurableSet {t : Fin (l - 1) → ℝ |
      (∀ i, gamma ≤ t i) ∧ (∑ i, t i) ≤ w - gamma} := by
    measurability
  exact Measurable.ite hcond (by fun_prop) measurable_const

private lemma densityBoundary_ae (gamma w : ℝ) (l : ℕ) (hl : 2 ≤ l) :
    ∀ᵐ t : Fin (l - 1) → ℝ, (∀ i, t i ≠ gamma) ∧ (∑ i, t i) ≠ w - gamma := by
  have hn : 0 < l - 1 := by omega
  have hcoord : ∀ i : Fin (l - 1), ∀ᵐ t : Fin (l - 1) → ℝ, t i ≠ gamma := by
    intro i
    rw [ae_iff]
    simpa [not_ne_iff] using measure_pi_coordinate_level_zero (l - 1) i gamma
  have hsum : ∀ᵐ t : Fin (l - 1) → ℝ, (∑ i, t i) ≠ w - gamma := by
    rw [ae_iff]
    simpa [not_ne_iff] using measure_pi_sum_level_zero (l - 1) hn (w - gamma)
  filter_upwards [ae_all_iff.2 hcoord, hsum] with t ht hs
  exact ⟨ht, hs⟩

private lemma densityIntegrand_tendsto {gamma w : ℝ} {l : ℕ} {p : ℕ → ℝ × ℝ}
    {t : Fin (l - 1) → ℝ}
    (hgamma_pos : 0 < gamma)
    (hgamma : Tendsto (fun n => (p n).1) atTop (nhds gamma))
    (hw : Tendsto (fun n => (p n).2) atTop (nhds w))
    (hcoord : ∀ i, t i ≠ gamma) (hsum : (∑ i, t i) ≠ w - gamma) :
    Tendsto (fun n => densityIntegrand (p n).1 (p n).2 l t) atTop
      (nhds (densityIntegrand gamma w l t)) := by
  let P : ℕ → Prop := fun n =>
    (∀ i, (p n).1 ≤ t i) ∧ (∑ i, t i) ≤ (p n).2 - (p n).1
  let P₀ : Prop := (∀ i, gamma ≤ t i) ∧ (∑ i, t i) ≤ w - gamma
  have hright : Tendsto (fun n => (p n).2 - (p n).1) atTop (nhds (w - gamma)) :=
    hw.sub hgamma
  have hcoord_stable : ∀ i, ∀ᶠ n in atTop, ((p n).1 ≤ t i) ↔ (gamma ≤ t i) := by
    intro i
    rcases lt_or_gt_of_ne (Ne.symm (hcoord i)) with hlt | hgt
    · filter_upwards [hgamma.eventually (Iio_mem_nhds hlt)] with n hn
      exact iff_of_true hn.le hlt.le
    · filter_upwards [hgamma.eventually (Ioi_mem_nhds hgt)] with n hn
      exact iff_of_false (not_le_of_gt hn) (not_le_of_gt hgt)
  have hcoords_stable : ∀ᶠ n in atTop, (∀ i, (p n).1 ≤ t i) ↔ (∀ i, gamma ≤ t i) := by
    filter_upwards [eventually_all.2 hcoord_stable] with n hn
    constructor
    · intro h i
      exact (hn i).mp (h i)
    · intro h i
      exact (hn i).mpr (h i)
  have hsum_stable : ∀ᶠ n in atTop,
      ((∑ i, t i) ≤ (p n).2 - (p n).1) ↔ ((∑ i, t i) ≤ w - gamma) := by
    rcases lt_or_gt_of_ne hsum with hlt | hgt
    · filter_upwards [hright.eventually (Ioi_mem_nhds hlt)] with n hn
      exact iff_of_true hn.le hlt.le
    · filter_upwards [hright.eventually (Iio_mem_nhds hgt)] with n hn
      exact iff_of_false (not_le_of_gt hn) (not_le_of_gt hgt)
  have hP_stable : ∀ᶠ n in atTop, P n ↔ P₀ := by
    filter_upwards [hcoords_stable, hsum_stable] with n hc hs
    change ((∀ i, (p n).1 ≤ t i) ∧ (∑ i, t i) ≤ (p n).2 - (p n).1) ↔
      ((∀ i, gamma ≤ t i) ∧ (∑ i, t i) ≤ w - gamma)
    exact and_congr hc hs
  by_cases hP₀ : P₀
  · have hP : ∀ᶠ n in atTop, P n := hP_stable.mono fun n hn => hn.mpr hP₀
    have hden : 0 < w - ∑ i, t i := by
      linarith [hP₀.2, hgamma_pos]
    have hden_tendsto : Tendsto (fun n => (p n).2 - ∑ i, t i) atTop
        (nhds (w - ∑ i, t i)) := by
      simpa using hw.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∑ i, t i) atTop
        (nhds (∑ i, t i)))
    have hinv := hden_tendsto.inv₀ (ne_of_gt hden)
    have hformula : Tendsto
        (fun n => ((p n).2 - ∑ i, t i)⁻¹ * ∏ i, (t i)⁻¹) atTop
        (nhds ((w - ∑ i, t i)⁻¹ * ∏ i, (t i)⁻¹)) := by
      simpa using hinv.mul (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ∏ i, (t i)⁻¹) atTop (nhds (∏ i, (t i)⁻¹)))
    have heq : (fun n => densityIntegrand (p n).1 (p n).2 l t) =ᶠ[atTop]
        fun n => ((p n).2 - ∑ i, t i)⁻¹ * ∏ i, (t i)⁻¹ := by
      filter_upwards [hP] with n hn
      simp [densityIntegrand, P, hn]
    have htarget : densityIntegrand gamma w l t =
        (w - ∑ i, t i)⁻¹ * ∏ i, (t i)⁻¹ := by
      simp [densityIntegrand, P₀, hP₀]
    rw [htarget]
    exact hformula.congr' heq.symm
  · have hnotP : ∀ᶠ n in atTop, ¬ P n :=
      hP_stable.mono fun n hn h => hP₀ (hn.mp h)
    have heq : (fun n => densityIntegrand (p n).1 (p n).2 l t) =ᶠ[atTop]
        fun _ => (0 : ℝ) := by
      filter_upwards [hnotP] with n hn
      simp [densityIntegrand, P, hn]
    have htarget : densityIntegrand gamma w l t = 0 := by
      simp [densityIntegrand, P₀, hP₀]
    rw [htarget]
    exact tendsto_const_nhds.congr' heq.symm

private lemma densityIntegrand_support_ball {gamma w : ℝ} {l : ℕ}
    {gamma' w' : ℝ} {t : Fin (l - 1) → ℝ}
    (hgamma : 0 < gamma) (hgamma' : gamma / 2 < gamma') (hw' : w' < w + 1)
    (hdom : (∀ i, gamma' ≤ t i) ∧ (∑ i, t i) ≤ w' - gamma') :
    t ∈ Metric.closedBall (0 : Fin (l - 1) → ℝ) (w + 1) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hgamma'_pos : 0 < gamma' := by linarith
  have hsum_nonneg : 0 ≤ ∑ j, t j :=
    Finset.sum_nonneg fun j hj => (le_of_lt hgamma'_pos).trans (hdom.1 j)
  have hw'_pos : 0 < w' := by linarith [hdom.2]
  apply (pi_norm_le_iff_of_nonneg (by linarith)).2
  intro i
  have hti_pos : 0 < t i := lt_of_lt_of_le hgamma'_pos (hdom.1 i)
  have hsum_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin (l - 1))), 0 ≤ t j :=
    fun j _ => (le_of_lt hgamma'_pos).trans (hdom.1 j)
  have hti_sum : t i ≤ ∑ j, t j :=
    Finset.single_le_sum hsum_nonneg (Finset.mem_univ i)
  have hti_le : t i ≤ w + 1 := by linarith [hdom.2, hti_sum]
  rw [Real.norm_eq_abs, abs_of_nonneg hti_pos.le]
  exact hti_le

private lemma densityIntegrand_norm_bound {gamma : ℝ} {l : ℕ}
    {gamma' w' : ℝ} {t : Fin (l - 1) → ℝ} (hl : 2 ≤ l)
    (hgamma : 0 < gamma) (hgamma' : gamma / 2 < gamma')
    (hdom : (∀ i, gamma' ≤ t i) ∧ (∑ i, t i) ≤ w' - gamma') :
    ‖densityIntegrand gamma' w' l t‖ ≤ (gamma / 2)⁻¹ ^ l := by
  have hbase : 0 < gamma / 2 := by linarith
  have hbase_inv : (gamma / 2)⁻¹ = 2 / gamma := by
    field_simp [ne_of_gt hgamma]
  have hden : gamma / 2 ≤ w' - ∑ i, t i := by linarith [hdom.2]
  have hden_pos : 0 < w' - ∑ i, t i := hbase.trans_le hden
  have hden_inv : (w' - ∑ i, t i)⁻¹ ≤ 2 / gamma := by
    simpa [hbase_inv] using (one_div_le_one_div_of_le hbase hden)
  have hti_pos : ∀ i, 0 < t i := fun i => (by linarith [hgamma', hdom.1 i])
  have hti_inv : ∀ i, 0 ≤ (t i)⁻¹ ∧ (t i)⁻¹ ≤ 2 / gamma := by
    intro i
    constructor
    · exact inv_nonneg.mpr (le_of_lt (hti_pos i))
    · have hi : gamma / 2 ≤ t i := by linarith [hgamma', hdom.1 i]
      simpa [hbase_inv] using (one_div_le_one_div_of_le hbase hi)
  have hprod : (∏ i, (t i)⁻¹) ≤ (2 / gamma) ^ (l - 1) := by
    calc
      (∏ i, (t i)⁻¹) ≤ ∏ _i : Fin (l - 1), (2 / gamma) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact (hti_inv i).1
        · intro i hi
          exact (hti_inv i).2
      _ = (2 / gamma) ^ (l - 1) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_nonneg : 0 ≤ ∏ i, (t i)⁻¹ :=
    Finset.prod_nonneg fun i hi => (hti_inv i).1
  have hkernel_nonneg : 0 ≤ (w' - ∑ i, t i)⁻¹ * ∏ i, (t i)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hden_pos.le) hprod_nonneg
  rw [densityIntegrand, if_pos hdom, Real.norm_eq_abs, abs_of_nonneg hkernel_nonneg]
  calc
    (w' - ∑ i, t i)⁻¹ * ∏ i, (t i)⁻¹ ≤
    (2 / gamma) * (2 / gamma) ^ (l - 1) :=
      mul_le_mul hden_inv hprod hprod_nonneg (by positivity)
    _ = (2 / gamma) ^ l := by
      rw [show l = (l - 1) + 1 by omega, pow_succ']
      rw [show l - 1 + 1 - 1 = l - 1 by omega]
    _ = (gamma / 2)⁻¹ ^ l := by rw [hbase_inv]

private lemma densityTerm_tendsto {gamma w : ℝ} {l : ℕ} {p : ℕ → ℝ × ℝ}
    (hgamma_pos : 0 < gamma) (hl : 2 ≤ l)
    (hp : Tendsto p atTop (nhds (gamma, w))) :
    Tendsto (fun n => densityTerm (p n).1 (p n).2 l) atTop (nhds (densityTerm gamma w l)) := by
  have hgamma : Tendsto (fun n => (p n).1) atTop (nhds gamma) := by
    change Tendsto (Prod.fst ∘ p) atTop (nhds gamma)
    exact (continuous_fst.tendsto (gamma, w)).comp hp
  have hw : Tendsto (fun n => (p n).2) atTop (nhds w) := by
    change Tendsto (Prod.snd ∘ p) atTop (nhds w)
    exact (continuous_snd.tendsto (gamma, w)).comp hp
  let K : Set (Fin (l - 1) → ℝ) := Metric.closedBall 0 (w + 1)
  let C : ℝ := (2 / gamma) ^ l
  let bound : (Fin (l - 1) → ℝ) → ℝ := K.indicator (fun _ => C)
  have hbound_int : Integrable bound volume := by
    have hK : volume K ≠ ⊤ := (isCompact_closedBall (0 : Fin (l - 1) → ℝ) (w + 1)).measure_ne_top
    exact (integrableOn_const (μ := volume) (s := K) (C := C) hK).integrable_indicator
      (Metric.isClosed_closedBall.measurableSet)
  have hgamma_event : ∀ᶠ n in atTop, gamma / 2 < (p n).1 :=
    hgamma.eventually (Ioi_mem_nhds (by linarith))
  have hw_event : ∀ᶠ n in atTop, (p n).2 < w + 1 :=
    hw.eventually (Iio_mem_nhds (by linarith))
  have hparameter_event : ∀ᶠ n in atTop,
      gamma / 2 < (p n).1 ∧ (p n).2 < w + 1 := hgamma_event.and hw_event
  have hmeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (fun t : Fin (l - 1) → ℝ => densityIntegrand (p n).1 (p n).2 l t) volume :=
    Filter.Eventually.of_forall fun n => (densityIntegrand_measurable _ _ _).aestronglyMeasurable
  have hbound : ∀ᶠ n in atTop, ∀ᵐ t : Fin (l - 1) → ℝ, ‖densityIntegrand (p n).1 (p n).2 l t‖ ≤ bound t := by
    filter_upwards [hparameter_event] with n hn
    apply ae_of_all
    intro t
    by_cases hdom : (∀ i, (p n).1 ≤ t i) ∧ (∑ i, t i) ≤ (p n).2 - (p n).1
    · have htK : t ∈ K := densityIntegrand_support_ball hgamma_pos hn.1 hn.2 hdom
      simpa [bound, K, C, htK] using
        densityIntegrand_norm_bound hl hgamma_pos hn.1 hdom
    · by_cases htK : t ∈ K
      · simp [densityIntegrand, bound, K, C, hdom, htK]
        positivity
      · simp [densityIntegrand, bound, K, C, hdom, htK]
  have hlim : ∀ᵐ t : Fin (l - 1) → ℝ, Tendsto
      (fun n => densityIntegrand (p n).1 (p n).2 l t) atTop (nhds (densityIntegrand gamma w l t)) := by
    filter_upwards [densityBoundary_ae gamma w l hl] with t ht
    exact densityIntegrand_tendsto hgamma_pos hgamma hw ht.1 ht.2
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) bound hmeas hbound hbound_int hlim
  simpa [densityTerm, densityIntegrand] using hDCT

private lemma densityTerm_zero_of_lt {gamma w : ℝ} {l : ℕ}
    (hgamma : 0 < gamma) (hl : 2 ≤ l) (hsize : w < (l : ℝ) * gamma) :
    densityTerm gamma w l = 0 := by
  have hzero : ∀ t : Fin (l - 1) → ℝ, densityIntegrand gamma w l t = 0 := by
    intro t
    by_cases hdom : (∀ i, gamma ≤ t i) ∧ (∑ i, t i) ≤ w - gamma
    · have hcastNat : l - 1 + 1 = l := Nat.sub_add_cancel (by omega : 1 ≤ l)
      have hcast : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by exact_mod_cast hcastNat
      have hlow : (l - 1 : ℝ) * gamma ≤ ∑ i, t i := by
        calc
          (l - 1 : ℝ) * gamma = ((l - 1 : ℕ) : ℝ) * gamma := by
            congr 1
            linarith [hcast]
          _ = ∑ _i : Fin (l - 1), gamma := by simp
          _ ≤ ∑ i, t i := Finset.sum_le_sum fun i hi => hdom.1 i
      have hcontra : (l : ℝ) * gamma ≤ w := by nlinarith [hdom.2, hlow, hcast]
      exact (False.elim ((not_lt_of_ge hcontra) hsize))
    · simp [densityIntegrand, hdom]
  change (∫ t : Fin (l - 1) → ℝ, densityIntegrand gamma w l t) = 0
  rw [show (fun t : Fin (l - 1) → ℝ => densityIntegrand gamma w l t) = fun _ => 0 from
    funext hzero]
  simp

/-- Any larger finite cutoff gives the same density; excess simplex terms vanish. -/
lemma roughDensity_eq_cutoff (gamma w : ℝ) (hgamma : 0 < gamma)
    (N : ℕ) (hcut : ⌊w / gamma⌋₊ ≤ N) :
    roughDensity gamma w = w⁻¹ +
      ∑ l ∈ Finset.Icc 2 N, densityTerm gamma w l / (l.factorial : ℝ) := by
  unfold roughDensity
  apply congrArg (fun x : ℝ => w⁻¹ + x)
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hcut)
  intro l hl hnot
  have hlower : 2 ≤ l := (Finset.mem_Icc.mp hl).1
  have hfloor_lt : ⌊w / gamma⌋₊ < l := by
    by_contra h
    have hmem : l ∈ Finset.Icc 2 ⌊w / gamma⌋₊ := Finset.mem_Icc.mpr ⟨hlower, le_of_not_gt h⟩
    exact hnot hmem
  have hratio : w / gamma < l := Nat.lt_of_floor_lt hfloor_lt
  have hsize : w < (l : ℝ) * gamma := (div_lt_iff₀ hgamma).mp hratio
  simp [densityTerm_zero_of_lt hgamma hlower hsize]

private lemma roughDensity_tendsto {gamma w : ℝ} {p : ℕ → ℝ × ℝ}
    (hgamma : 0 < gamma) (hw : gamma < w)
    (hseq : ∀ n, 0 < (p n).1 ∧ (p n).1 < (p n).2)
    (hp : Tendsto p atTop (nhds (gamma, w))) :
    Tendsto (fun n => roughDensity (p n).1 (p n).2) atTop
      (nhds (roughDensity gamma w)) := by
  have hgamma_tendsto : Tendsto (fun n => (p n).1) atTop (nhds gamma) := by
    change Tendsto (Prod.fst ∘ p) atTop (nhds gamma)
    exact (continuous_fst.tendsto (gamma, w)).comp hp
  have hw_tendsto : Tendsto (fun n => (p n).2) atTop (nhds w) := by
    change Tendsto (Prod.snd ∘ p) atTop (nhds w)
    exact (continuous_snd.tendsto (gamma, w)).comp hp
  have hratio_tendsto : Tendsto (fun n => (p n).2 / (p n).1) atTop (nhds (w / gamma)) :=
    hw_tendsto.div hgamma_tendsto (ne_of_gt hgamma)
  obtain ⟨N, hN⟩ := exists_nat_gt (w / gamma)
  let M : ℕ := max 2 N
  have hM2 : 2 ≤ M := by simp [M]
  have hMreal : w / gamma < (M : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast (Nat.le_max_right 2 N))
  have hratio_event : ∀ᶠ n in atTop, (p n).2 / (p n).1 < M :=
    hratio_tendsto.eventually (Iio_mem_nhds hMreal)
  have hsum_tendsto : Tendsto
      (fun n => ∑ l ∈ Finset.Icc 2 M,
        densityTerm (p n).1 (p n).2 l / (l.factorial : ℝ)) atTop
      (nhds (∑ l ∈ Finset.Icc 2 M, densityTerm gamma w l / (l.factorial : ℝ))) := by
    apply tendsto_finsetSum
    intro l hl
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    simpa [div_eq_mul_inv] using
      (densityTerm_tendsto hgamma hl2 hp).mul_const ((l.factorial : ℝ)⁻¹)
  have hwinv : Tendsto (fun n => ((p n).2)⁻¹) atTop (nhds (w⁻¹)) :=
    hw_tendsto.inv₀ (ne_of_gt (lt_trans hgamma hw))
  have hfinite : Tendsto
      (fun n => ((p n).2)⁻¹ + ∑ l ∈ Finset.Icc 2 M,
        densityTerm (p n).1 (p n).2 l / (l.factorial : ℝ)) atTop
      (nhds (w⁻¹ + ∑ l ∈ Finset.Icc 2 M,
        densityTerm gamma w l / (l.factorial : ℝ))) := hwinv.add hsum_tendsto
  have hevent_eq : (fun n => ((p n).2)⁻¹ + ∑ l ∈ Finset.Icc 2 M,
      densityTerm (p n).1 (p n).2 l / (l.factorial : ℝ)) =ᶠ[atTop]
      fun n => roughDensity (p n).1 (p n).2 := by
    filter_upwards [hratio_event] with n hn
    have hrpos : 0 < (p n).2 / (p n).1 :=
      div_pos (lt_trans (hseq n).1 (hseq n).2) (hseq n).1
    have hfloor : ⌊(p n).2 / (p n).1⌋₊ < M :=
      (Nat.floor_lt hrpos.le).2 hn
    exact (roughDensity_eq_cutoff (p n).1 (p n).2 (hseq n).1 M hfloor.le).symm
  have htarget_floor : ⌊w / gamma⌋₊ ≤ M := by
    have hrpos : 0 < w / gamma := div_pos (lt_trans hgamma hw) hgamma
    exact ((Nat.floor_lt hrpos.le).2 hMreal).le
  have htarget_eq := roughDensity_eq_cutoff gamma w hgamma M htarget_floor
  rw [htarget_eq]
  exact hfinite.congr' hevent_eq

theorem densityContinuityTask_proof : DensityContinuityTask := by
  rw [DensityContinuityTask, continuousOn_iff_continuous_domRestrict]
  apply (continuous_iff_seqContinuous).2
  intro p q hp
  change Tendsto (fun n => roughDensity (p n).val.1 (p n).val.2) atTop
    (nhds (roughDensity q.val.1 q.val.2))
  have hpval : Tendsto (fun n => (p n).val) atTop (nhds q.val) :=
    (continuous_subtype_val.tendsto q).comp hp
  exact roughDensity_tendsto q.property.1 q.property.2
    (fun n => (p n).property) hpval

example : DensityContinuityTask := densityContinuityTask_proof



end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.DensityBounds
section
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

lemma densityTerm_nonneg {gamma w : ℝ} (hgamma : 0 ≤ gamma) (l : ℕ) :
    0 ≤ densityTerm gamma w l := by
  unfold densityTerm
  apply integral_nonneg
  intro t
  dsimp only
  split_ifs with ht
  · exact mul_nonneg (inv_nonneg.mpr (by linarith [ht.2]))
      (Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (hgamma.trans (ht.1 i))))
  · exact le_rfl

lemma roughDensity_ge_inv {gamma w : ℝ} (hgamma : 0 ≤ gamma) :
    w⁻¹ ≤ roughDensity gamma w := by
  have hsum : 0 ≤ ∑ l ∈ Finset.Icc 2 ⌊w / gamma⌋₊,
      densityTerm gamma w l / (l.factorial : ℝ) :=
    Finset.sum_nonneg (fun l _ => div_nonneg (densityTerm_nonneg hgamma l) (Nat.cast_nonneg _))
  unfold roughDensity
  linarith

lemma roughDensity_pos {gamma w : ℝ} (hgamma : 0 < gamma) (hw : gamma < w) :
    0 < roughDensity gamma w :=
  (inv_pos.mpr (hgamma.trans hw)).trans_le (roughDensity_ge_inv hgamma.le)

lemma roughDensity_continuousOn {gamma lo hi : ℝ} (hgamma : 0 < gamma) (hlo : gamma < lo) :
    ContinuousOn (roughDensity gamma) (Set.Icc lo hi) := by
  have hc : ContinuousOn (fun v : ℝ × ℝ => roughDensity v.1 v.2)
      {v | 0 < v.1 ∧ v.1 < v.2} := densityContinuityTask_proof
  exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun w hw => ⟨hgamma, hlo.trans_le hw.1⟩)

lemma densityComplement_continuousOn {gamma gamma' : ℝ}
    (hgamma : 0 < gamma) (hgap : gamma + gamma' < 1) :
    ContinuousOn (fun a : ℝ => roughDensity gamma (1 - a)) (Set.Icc gamma gamma') := by
  apply (roughDensity_continuousOn (hi := 1 - gamma) hgamma
    (show gamma < 1 - gamma' by linarith)).comp
      (continuous_const.sub continuous_id).continuousOn
  intro a ha
  change 1 - gamma' ≤ 1 - a ∧ 1 - a ≤ 1 - gamma
  exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

lemma densityComplement_bddAbove {gamma gamma' : ℝ}
    (hgamma : 0 < gamma) (hgap : gamma + gamma' < 1) :
    BddAbove ((fun a : ℝ => roughDensity gamma (1 - a)) '' Set.Icc gamma gamma') :=
  isCompact_Icc.bddAbove_image (densityComplement_continuousOn hgamma hgap)

lemma densityComplement_sup_pos {gamma gamma' : ℝ}
    (hgamma : 0 < gamma) (horder : gamma ≤ gamma') (hgap : gamma + gamma' < 1) :
    0 < sSup ((fun a : ℝ => roughDensity gamma (1 - a)) '' Set.Icc gamma gamma') := by
  have hvalue := le_csSup (densityComplement_bddAbove hgamma hgap)
    (Set.mem_image_of_mem (fun a : ℝ => roughDensity gamma (1 - a))
      (show gamma ∈ Set.Icc gamma gamma' from ⟨le_rfl, horder⟩))
  exact (roughDensity_pos hgamma (by linarith : gamma < 1 - gamma)).trans_le hvalue

/-- Compact continuity controls densities near the full complement interval. -/
theorem roughDensity_le_complement_sup_of_near {gamma gamma' eps : ℝ}
    (hgamma : 0 < gamma) (hgap : gamma + gamma' < 1) (heps : 0 < eps) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ a w : ℝ, a ∈ Set.Icc gamma gamma' →
      |w - (1 - a)| < rho →
      roughDensity gamma w ≤
        sSup ((fun a : ℝ => roughDensity gamma (1 - a)) '' Set.Icc gamma gamma') + eps := by
  let d : ℝ := (1 - gamma - gamma') / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let K : Set ℝ := Set.Icc (1 - gamma' - d) (1 - gamma + d)
  have hlo : gamma < 1 - gamma' - d := by dsimp [d]; linarith
  have hc : ContinuousOn (roughDensity gamma) K := roughDensity_continuousOn hgamma hlo
  have hu : UniformContinuousOn (roughDensity gamma) K :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc
  obtain ⟨rho, hrho, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu eps heps
  refine ⟨min d rho, lt_min hd hrho, ?_⟩
  intro a w ha hnear
  have hnearD := abs_lt.mp (hnear.trans_le (min_le_left d rho))
  have hnearRho := hnear.trans_le (min_le_right d rho)
  have hw : w ∈ K := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hbase : 1 - a ∈ K := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hdiff := hmod w hw (1 - a) hbase (by simpa only [Real.dist_eq] using hnearRho)
  have hdiff' : |roughDensity gamma w - roughDensity gamma (1 - a)| < eps := by
    simpa only [Real.dist_eq] using hdiff
  have hsup := le_csSup (densityComplement_bddAbove hgamma hgap)
    (Set.mem_image_of_mem (fun a : ℝ => roughDensity gamma (1 - a)) ha)
  linarith [(abs_lt.mp hdiff').2]

/-- A uniform O(1/log x) exponent perturbation is absorbed by any fixed density tolerance. -/
theorem eventually_density_complement_upper (gamma gamma' C eps : ℝ)
    (hgamma : 0 < gamma) (hgap : gamma + gamma' < 1) (heps : 0 < eps) :
    ∀ᶠ x : ℝ in atTop, ∀ a w : ℝ, a ∈ Set.Icc gamma gamma' →
      |w - (1 - a)| ≤ C / L x →
      roughDensity gamma w ≤
        sSup ((fun a : ℝ => roughDensity gamma (1 - a)) '' Set.Icc gamma gamma') + eps := by
  obtain ⟨rho, hrho, hnear⟩ := roughDensity_le_complement_sup_of_near hgamma hgap heps
  have ht : Tendsto (fun x : ℝ => C / L x) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, L, Pi.inv_apply] using
      Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul C
  filter_upwards [ht.eventually (eventually_lt_nhds hrho)] with x hx
  intro a w ha hw
  exact hnear a w ha (hw.trans_lt hx)

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.DensityPerturbation
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P8Core
open Blueprint Filter

/-- The contribution of integers with at least two prime factors. -/
def densityRemainder (gamma w : ℝ) : ℝ := roughDensity gamma w - w⁻¹

lemma densityRemainder_nonneg {gamma w : ℝ} (hgamma : 0 ≤ gamma) :
    0 ≤ densityRemainder gamma w :=
  sub_nonneg.mpr (roughDensity_ge_inv hgamma)

/-- Every finite composite simplex sum is bounded by the full composite density. -/
lemma densityTerm_sum_le_remainder {gamma w : ℝ} (hgamma : 0 < gamma) (K : ℕ) :
    (∑ l ∈ Finset.Icc 2 K, densityTerm gamma w l / (l.factorial : ℝ)) ≤
      densityRemainder gamma w := by
  have hcut := roughDensity_eq_cutoff gamma w hgamma
    (max K ⌊w / gamma⌋₊) (Nat.le_max_right _ _)
  rw [densityRemainder, hcut, add_sub_cancel_left]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.le_max_left _ _))
    (fun l _ _ => div_nonneg (densityTerm_nonneg hgamma.le l) (Nat.cast_nonneg _))

lemma roughDensity_continuousAt {gamma w : ℝ} (hgamma : 0 < gamma)
    (hgw : gamma < w) :
    ContinuousAt (fun v : ℝ × ℝ => roughDensity v.1 v.2) (gamma, w) := by
  have hopen : IsOpen {v : ℝ × ℝ | 0 < v.1 ∧ v.1 < v.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_snd)
  exact densityContinuityTask_proof.continuousAt (hopen.mem_nhds ⟨hgamma, hgw⟩)

lemma densityRemainder_continuousAt {gamma w : ℝ} (hgamma : 0 < gamma)
    (hgw : gamma < w) :
    ContinuousAt (fun v : ℝ × ℝ => densityRemainder v.1 v.2) (gamma, w) :=
  (roughDensity_continuousAt hgamma hgw).sub
    (continuous_snd.continuousAt.inv₀ (ne_of_gt (hgamma.trans hgw)))

private def densityCompactRegion (b wMax gap : ℝ) : Set (ℝ × ℝ) :=
  (Set.Icc b wMax ×ˢ Set.Icc b wMax) ∩ {v | v.1 + gap ≤ v.2}

private lemma densityCompactRegion_compact (b wMax gap : ℝ) :
    IsCompact (densityCompactRegion b wMax gap) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add_const gap) continuous_snd)

private lemma mem_densityCompactRegion {b wMax gap gamma w : ℝ}
    (hgap : 0 < gap) (hbg : b ≤ gamma) (hgw : gamma + gap ≤ w) (hww : w ≤ wMax) :
    (gamma, w) ∈ densityCompactRegion b wMax gap := by
  exact ⟨⟨⟨hbg, by linarith⟩, ⟨by linarith, hww⟩⟩, hgw⟩

private lemma densityRemainder_region_continuous {b wMax gap : ℝ}
    (hb : 0 < b) (hgap : 0 < gap) :
    ContinuousOn (fun v : ℝ × ℝ => densityRemainder v.1 v.2)
      (densityCompactRegion b wMax gap) := by
  intro v hv
  have hsep : v.1 + gap ≤ v.2 := hv.2
  exact (densityRemainder_continuousAt (hb.trans_le hv.1.1.1)
    (by linarith : v.1 < v.2)).continuousWithinAt

/-- A single modulus controls both parameters, uniformly on every compact admissible region.
The perturbed point may lie outside the original region. -/
theorem densityRemainder_uniform_perturbation {b wMax gap eps : ℝ}
    (hb : 0 < b) (hgap : 0 < gap) (heps : 0 < eps) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ gamma w gamma' w' : ℝ,
      b ≤ gamma → gamma + gap ≤ w → w ≤ wMax →
      |gamma' - gamma| < rho → |w' - w| < rho →
      |densityRemainder gamma' w' - densityRemainder gamma w| < eps := by
  let K := densityCompactRegion b wMax gap
  let F : (ℝ × ℝ) → ℝ := fun v => densityRemainder v.1 v.2
  have hK : IsCompact K := densityCompactRegion_compact b wMax gap
  have hF : ∀ v ∈ K, ContinuousAt F v := by
    intro v hv
    have hsep : v.1 + gap ≤ v.2 := hv.2
    exact densityRemainder_continuousAt (hb.trans_le hv.1.1.1)
      (by linarith : v.1 < v.2)
  have hu := hK.uniformContinuousAt_of_continuousAt F hF
    (Metric.dist_mem_uniformity heps)
  obtain ⟨rho, hrho, hmod⟩ := Metric.mem_uniformity_dist.mp hu
  refine ⟨rho, hrho, ?_⟩
  intro gamma w gamma' w' hbg hgw hww hg hw
  have hp : (gamma, w) ∈ K := mem_densityCompactRegion hgap hbg hgw hww
  have hdist : dist (gamma, w) (gamma', w') < rho := by
    simpa only [Prod.dist_eq, Real.dist_eq, abs_sub_comm, max_lt_iff] using And.intro hg hw
  have h := hmod hdist hp
  change dist (densityRemainder gamma w) (densityRemainder gamma' w') < eps at h
  simpa only [Real.dist_eq, abs_sub_comm] using h

/-- Small multiplicative losses and parameter inflations are absorbed uniformly.
This is the final continuity step in a finite-box upper approximation. -/
theorem densityRemainder_weighted_perturbation {b wMax gap eps : ℝ}
    (hb : 0 < b) (hgap : 0 < gap) (heps : 0 < eps) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ gamma w gamma' w' a : ℝ,
      b ≤ gamma → gamma + gap ≤ w → w ≤ wMax →
      |gamma' - gamma| < rho → |w' - w| < rho → 0 ≤ a → a < rho →
      (1 + a) * densityRemainder gamma' w' ≤ densityRemainder gamma w + eps := by
  let K := densityCompactRegion b wMax gap
  have hK := densityCompactRegion_compact b wMax gap
  obtain ⟨M, hM⟩ := hK.bddAbove_image (densityRemainder_region_continuous hb hgap)
  let H : ℝ := max 0 M + eps + 1
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨delta, hdelta, hmod⟩ := densityRemainder_uniform_perturbation
    (wMax := wMax) hb hgap (show 0 < eps / 2 by positivity)
  refine ⟨min delta (eps / (2 * H)), lt_min hdelta (by positivity), ?_⟩
  intro gamma w gamma' w' a hbg hgw hww hg hw ha harho
  have hnear := hmod gamma w gamma' w' hbg hgw hww
    (hg.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
  have hupper : densityRemainder gamma' w' < densityRemainder gamma w + eps / 2 :=
    by linarith [(abs_lt.mp hnear).2]
  have hbase : densityRemainder gamma w ≤ M :=
    hM (Set.mem_image_of_mem _ (mem_densityCompactRegion hgap hbg hgw hww))
  have hpert : densityRemainder gamma' w' ≤ H := by
    dsimp [H]
    linarith [le_max_right (0 : ℝ) M]
  have haH : a * H < eps / 2 := by
    have hsmall : a < eps / (2 * H) := harho.trans_le (min_le_right _ _)
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * H)).mp hsmall
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hpert ha
  nlinarith

/-- Uniform absorption of inflated finite simplex sums and their multiplicative box losses. -/
theorem densityTerm_sum_weighted_perturbation {b wMax gap eps : ℝ}
    (hb : 0 < b) (hgap : 0 < gap) (heps : 0 < eps) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ gamma w gamma' w' a : ℝ, ∀ K : ℕ,
      b ≤ gamma → gamma + gap ≤ w → w ≤ wMax →
      |gamma' - gamma| < rho → |w' - w| < rho → 0 ≤ a → a < rho →
      (1 + a) * (∑ l ∈ Finset.Icc 2 K,
        densityTerm gamma' w' l / (l.factorial : ℝ)) ≤
        roughDensity gamma w - w⁻¹ + eps := by
  obtain ⟨rho, hrho, hmod⟩ := densityRemainder_weighted_perturbation
    (wMax := wMax) hb hgap heps
  refine ⟨min rho (b / 2), lt_min hrho (by positivity), ?_⟩
  intro gamma w gamma' w' a K hbg hgw hww hg hw ha harho
  have hgamma' : 0 < gamma' := by
    have hdiff := (abs_lt.mp (hg.trans_le (min_le_right rho (b / 2)))).1
    linarith
  calc
    _ ≤ (1 + a) * densityRemainder gamma' w' :=
      mul_le_mul_of_nonneg_left (densityTerm_sum_le_remainder hgamma' K) (by linarith)
    _ ≤ densityRemainder gamma w + eps := hmod gamma w gamma' w' a hbg hgw hww
      (hg.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) ha
      (harho.trans_le (min_le_left _ _))

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.GridAbsorption
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P8Core
open Blueprint

/-- On the compact parameter region, its outer cutoff includes every nonzero term. -/
theorem densityRemainder_eq_sum_on_region {b wMax gamma w : ℝ} {K : ℕ}
    (hb : 0 < b) (hbg : b ≤ gamma) (hgw : gamma ≤ w) (hww : w ≤ wMax)
    (hK : ⌊wMax / b⌋₊ ≤ K) :
    densityRemainder gamma w =
      ∑ l ∈ Finset.Icc 2 K, densityTerm gamma w l / (l.factorial : ℝ) := by
  have hgamma : 0 < gamma := hb.trans_le hbg
  have hmax : 0 ≤ wMax := (hgamma.le.trans hgw).trans hww
  have hratio : w / gamma ≤ wMax / b := by
    calc
      w / gamma ≤ wMax / gamma := div_le_div_of_nonneg_right hww hgamma.le
      _ ≤ wMax / b := div_le_div_of_nonneg_left hmax hb hbg
  have hfloor : ⌊w / gamma⌋₊ ≤ K := (Nat.floor_mono hratio).trans hK
  rw [densityRemainder, roughDensity_eq_cutoff gamma w hgamma K hfloor,
    add_sub_cancel_left]

/-- The finite target in the grid task absorbs parameter and multiplicative losses. -/
theorem densityTerm_sum_weighted_perturbation_on_region {b wMax gap eps : ℝ}
    (hb : 0 < b) (hgap : 0 < gap) (heps : 0 < eps) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ gamma w gamma' w' a : ℝ, ∀ K : ℕ,
      b ≤ gamma → gamma + gap ≤ w → w ≤ wMax → ⌊wMax / b⌋₊ ≤ K →
      |gamma' - gamma| < rho → |w' - w| < rho → 0 ≤ a → a < rho →
      (1 + a) * (∑ l ∈ Finset.Icc 2 K,
        densityTerm gamma' w' l / (l.factorial : ℝ)) ≤
        (∑ l ∈ Finset.Icc 2 K, densityTerm gamma w l / (l.factorial : ℝ)) + eps := by
  obtain ⟨rho, hrho, hmod⟩ := densityTerm_sum_weighted_perturbation
    (wMax := wMax) hb hgap heps
  refine ⟨rho, hrho, ?_⟩
  intro gamma w gamma' w' a K hbg hgw hww hK hg hw ha harho
  have h := hmod gamma w gamma' w' a K hbg hgw hww hg hw ha harho
  change _ ≤ densityRemainder gamma w + eps at h
  rw [densityRemainder_eq_sum_on_region hb hbg (by linarith) hww hK] at h
  exact h

/-- One uniform radius also absorbs the additive errors from a finite grid. -/
theorem densityTerm_sum_grid_errors {b wMax gap eps : ℝ}
    (hb : 0 < b) (hgap : 0 < gap) (heps : 0 < eps) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ gamma w gamma' w' a E : ℝ, ∀ K : ℕ,
      b ≤ gamma → gamma + gap ≤ w → w ≤ wMax → ⌊wMax / b⌋₊ ≤ K →
      |gamma' - gamma| < rho → |w' - w| < rho → 0 ≤ a → a < rho → E < rho →
      (1 + a) * (∑ l ∈ Finset.Icc 2 K,
        densityTerm gamma' w' l / (l.factorial : ℝ)) + E ≤
        (∑ l ∈ Finset.Icc 2 K, densityTerm gamma w l / (l.factorial : ℝ)) + eps := by
  obtain ⟨rho, hrho, hmod⟩ := densityTerm_sum_weighted_perturbation_on_region
    (wMax := wMax) hb hgap (show 0 < eps / 2 by positivity)
  refine ⟨min rho (eps / 2), lt_min hrho (by positivity), ?_⟩
  intro gamma w gamma' w' a E K hbg hgw hww hK hg hw ha harho hE
  have h := hmod gamma w gamma' w' a K hbg hgw hww hK
    (hg.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) ha
    (harho.trans_le (min_le_left _ _))
  have hE' : E < eps / 2 := hE.trans_le (min_le_right _ _)
  linarith

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.SimplexInflation
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P8Core

/-- Enlarging a positive denominator incurs a controlled multiplicative kernel loss. -/
theorem inverse_kernel_inflation {b u v D eta V : ℝ}
    (hb : 0 < b) (hu : b / 2 ≤ u) (huv : u ≤ v)
    (hD : v - u ≤ D) (hV : v ≤ V) (heta : 0 ≤ eta) :
    u⁻¹ + eta ≤ (1 + 2 * D / b + eta * V) * v⁻¹ := by
  have hu0 : 0 < u := (by positivity : 0 < b / 2).trans_le hu
  have hv0 : 0 < v := hu0.trans_le huv
  have hdelta : 0 ≤ v - u := sub_nonneg.mpr huv
  have hInv : u⁻¹ ≤ 2 / b := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < b / 2) hu
    simpa only [one_div, inv_div] using h
  have hprod : u⁻¹ * (v - u) ≤ (2 / b) * D :=
    mul_le_mul hInv hD hdelta (by positivity)
  have hetaV := mul_le_mul_of_nonneg_left hV heta
  have hcancel : u⁻¹ * u = 1 := inv_mul_cancel₀ (ne_of_gt hu0)
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hv0).2
  have hEq : 2 * D / b = (2 / b) * D := by ring
  rw [hEq]
  nlinarith

/-- Rounding down an active exponent tuple puts its whole box in an inflated simplex. -/
theorem rounded_box_inside_inflated_simplex {α : Type*} [Fintype α]
    {gamma w d h : ℝ} {K : ℕ} (a e : α → ℝ)
    (hh : 0 ≤ h) (hk : Fintype.card α ≤ K)
    (hae : ∀ i, a i ≤ e i) (hea : ∀ i, e i ≤ a i + h)
    (hgamma : ∀ i, gamma ≤ e i) (hsum : (∑ i, e i) ≤ w + d - gamma) :
    (∀ i, gamma - h ≤ a i) ∧
      (∑ i, (a i + h)) ≤ w + d + ((K : ℝ) + 1) * h - (gamma - h) := by
  constructor
  · intro i
    linarith [hea i, hgamma i]
  · have hs : (∑ i, a i) ≤ ∑ i, e i := Finset.sum_le_sum fun i _ => hae i
    have hk' : (Fintype.card α : ℝ) ≤ K := by exact_mod_cast hk
    have hkh := mul_le_mul_of_nonneg_right hk' hh
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    nlinarith

/-- The last-prime kernel is bounded uniformly by the relaxed lower-corner kernel. -/
theorem rounded_box_kernel_inflation {α : Type*} [Fintype α]
    {b gamma w d h eta : ℝ} {K : ℕ} (a e : α → ℝ)
    (hb : 0 < b) (hbg : b ≤ gamma) (hd : 0 ≤ d) (hdb : d ≤ b / 2)
    (hh : 0 ≤ h) (hhb : h ≤ b / 2) (heta : 0 ≤ eta)
    (hk : Fintype.card α ≤ K) (hae : ∀ i, a i ≤ e i)
    (hea : ∀ i, e i ≤ a i + h) (hgamma : ∀ i, gamma ≤ e i)
    (hsum : (∑ i, e i) ≤ w + d - gamma) :
    (w - ∑ i, e i)⁻¹ + eta ≤
      (1 + 2 * (d + (2 * (K : ℝ) + 1) * h) / b +
        eta * (w + d + ((K : ℝ) + 1) * h)) *
      (w + d + ((K : ℝ) + 1) * h - ∑ i, a i)⁻¹ := by
  have hsumLE : (∑ i, a i) ≤ ∑ i, e i := Finset.sum_le_sum fun i _ => hae i
  have hsumUpper : (∑ i, e i) ≤ (∑ i, a i) + (Fintype.card α : ℝ) * h := by
    calc
      (∑ i, e i) ≤ ∑ i, (a i + h) := Finset.sum_le_sum fun i _ => hea i
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
  have hk' : (Fintype.card α : ℝ) ≤ K := by exact_mod_cast hk
  have hkh := mul_le_mul_of_nonneg_right hk' hh
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i
    linarith [hgamma i, hea i]
  have hsum0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
  apply inverse_kernel_inflation hb
  · linarith
  · have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith
  · linarith
  · linarith
  · exact heta

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.ProxyTasks
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

/-- Absolute-error residue-class sieve estimate, valid even on tiny subintervals.
Taking r = 1 also supplies the ordinary full-cell denominator estimate. -/
def RoughResidueIntervalTask : Prop :=
  ClassicalInputs → SieveInputs → ∀ b C B A eta : ℝ,
    0 < b → 0 < C → 0 < B → 0 < A → 0 < eta →
    ∀ᶠ x : ℝ in atTop, ∀ lo hi : ℝ, ∀ r a : ℕ,
      x ^ b ≤ lo → lo ≤ hi → hi ≤ x ^ C →
      1 ≤ r → (r : ℝ) ≤ L x ^ B → Nat.Coprime a r →
      |(((Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter
          (fun n => rough (W x) n ∧ n % r = a % r)).card : ℝ) -
        (hi - lo) * sieveProduct (W x) / (Nat.totient r : ℝ)| ≤
        (hi - lo) * sieveProduct (W x) / (Nat.totient r : ℝ) * L x ^ (-A) + x ^ eta

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.TailRestrictionTask
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core

/-- A tail with an available final factor in a bounded interval uses only bounded labels.
This exact identity permits arbitrary positive label sets in the finite-grid argument. -/
def TailRestrictionTask : Prop :=
  ∀ I P : Finset ℕ, ∀ M k : ℕ,
    (∀ p ∈ P, 1 ≤ p) → (∀ n ∈ I, n ≤ M) → ∀ F : ℕ → ℝ,
    let Q := P.filter (fun p => p ≤ M)
    (∑ f : Fin k → {p : ℕ // p ∈ P},
      if (∃ q ∈ P, q * (∏ i, (f i).val) ∈ I)
      then F (∏ i, (f i).val) else 0) =
    (∑ f : Fin k → {p : ℕ // p ∈ Q},
      if (∃ q ∈ Q, q * (∏ i, (f i).val) ∈ I)
      then F (∏ i, (f i).val) else 0)

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8Tail.TailRestriction
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Tail

/-- Auxiliary identity with the filtered set unfolded (definitionally the task). -/
theorem tailRestrictionAux (I P : Finset ℕ) (M k : ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hI : ∀ n ∈ I, n ≤ M) (F : ℕ → ℝ) :
    (∑ f : Fin k → {p : ℕ // p ∈ P},
      if (∃ q ∈ P, q * (∏ i, (f i).val) ∈ I)
      then F (∏ i, (f i).val) else 0) =
    (∑ f : Fin k → {p : ℕ // p ∈ P.filter (fun p => p ≤ M)},
      if (∃ q ∈ P.filter (fun p => p ≤ M), q * (∏ i, (f i).val) ∈ I)
      then F (∏ i, (f i).val) else 0) := by
  classical
  -- Name the filtered set.
  set Q : Finset ℕ := P.filter (fun p => p ≤ M) with hQdef
  have hQP : ∀ x : ℕ, x ∈ Q → x ∈ P := fun x hx => (Finset.mem_filter.mp hx).1
  -- Inclusion of subtypes and its lift to tuples.
  let ι : {p : ℕ // p ∈ Q} → {p : ℕ // p ∈ P} :=
    fun x => ⟨x.val, hQP _ x.property⟩
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have h1 : (ι a).val = (ι b).val := congrArg Subtype.val hab
    have hval : a.val = b.val := h1
    exact Subtype.ext hval
  let E : (Fin k → {p : ℕ // p ∈ Q}) → (Fin k → {p : ℕ // p ∈ P}) :=
    fun g i => ι (g i)
  have hE_val : ∀ (g : Fin k → {p : ℕ // p ∈ Q}) (i : Fin k),
      ((E g) i).val = (g i).val := fun g i => rfl
  have hE_inj : Function.Injective E := by
    intro g₁ g₂ h
    funext i
    have hval : ((E g₁) i).val = ((E g₂) i).val :=
      congrArg Subtype.val (congrFun h i)
    have hval' : (g₁ i).val = (g₂ i).val := hval
    exact Subtype.ext hval'
  -- Every label is at least 1, so every product is at least 1.
  have hvalP : ∀ (f : Fin k → {p : ℕ // p ∈ P}) (i : Fin k), 1 ≤ (f i).val :=
    fun f i => hP _ (f i).property
  have hvalQ : ∀ (g : Fin k → {p : ℕ // p ∈ Q}) (i : Fin k), 1 ≤ (g i).val :=
    fun g i => hP _ (hQP _ (g i).property)
  have hprodP : ∀ f : Fin k → {p : ℕ // p ∈ P}, 1 ≤ ∏ i, (f i).val := by
    intro f
    have h := Finset.one_le_prod (s := (Finset.univ : Finset (Fin k)))
      (f := fun i => (f i).val) (fun i _ => hvalP f i)
    simpa using h
  have hprodQ : ∀ g : Fin k → {p : ℕ // p ∈ Q}, 1 ≤ ∏ i, (g i).val := by
    intro g
    have h := Finset.one_le_prod (s := (Finset.univ : Finset (Fin k)))
      (f := fun i => (g i).val) (fun i _ => hvalQ g i)
    simpa using h
  -- Every factor is bounded by the product.
  have hfactorP : ∀ (f : Fin k → {p : ℕ // p ∈ P}) (j : Fin k),
      (f j).val ≤ ∏ i, (f i).val := by
    intro f j
    have h := Finset.single_le_prod (s := (Finset.univ : Finset (Fin k)))
      (f := fun i => (f i).val) (fun i _ => hvalP f i) (Finset.mem_univ j)
    simpa using h
  -- Products are preserved by the embedding.
  have hprod_eq : ∀ g : Fin k → {p : ℕ // p ∈ Q},
      ∏ i, ((E g) i).val = ∏ i, (g i).val := by
    intro g
    apply Finset.prod_congr rfl
    intro i _
    rfl
  -- An active witness forces both the witness and every factor below M.
  have hbound_of_active : ∀ (f : Fin k → {p : ℕ // p ∈ P}) (q : ℕ),
      q ∈ P → q * ∏ i, (f i).val ∈ I → q ≤ M ∧ ∀ i, (f i).val ≤ M := by
    intro f q hqP hmem
    have hq1 : 1 ≤ q := hP q hqP
    have hprod1 : 1 ≤ ∏ i, (f i).val := hprodP f
    have hleM : q * ∏ i, (f i).val ≤ M := hI _ hmem
    have hqM : q ≤ M := by
      have h1 : q * 1 ≤ q * ∏ i, (f i).val :=
        mul_le_mul_of_nonneg_left hprod1 (Nat.zero_le q)
      simpa using le_trans h1 hleM
    have hprodM : ∏ i, (f i).val ≤ M := by
      have h1 : 1 * ∏ i, (f i).val ≤ q * ∏ i, (f i).val :=
        mul_le_mul_of_nonneg_right hq1 (Nat.zero_le _)
      simpa using le_trans h1 hleM
    exact ⟨hqM, fun i => le_trans (hfactorP f i) hprodM⟩
  -- The gating condition is the same on either side for embedded tuples.
  have hActive_iff : ∀ g : Fin k → {p : ℕ // p ∈ Q},
      (∃ q ∈ P, q * ∏ i, ((E g) i).val ∈ I) ↔
      (∃ q ∈ Q, q * ∏ i, (g i).val ∈ I) := by
    intro g
    rw [hprod_eq g]
    constructor
    · rintro ⟨q, hqP, hmem⟩
      have hq1 : 1 ≤ q := hP q hqP
      have hprod1 : 1 ≤ ∏ i, (g i).val := hprodQ g
      have hleM : q * ∏ i, (g i).val ≤ M := hI _ hmem
      have hqM : q ≤ M := by
        have h1 : q * 1 ≤ q * ∏ i, (g i).val :=
          mul_le_mul_of_nonneg_left hprod1 (Nat.zero_le q)
        simpa using le_trans h1 hleM
      exact ⟨q, Finset.mem_filter.mpr ⟨hqP, hqM⟩, hmem⟩
    · rintro ⟨q, hqQ, hmem⟩
      exact ⟨q, hQP _ hqQ, hmem⟩
  -- Terms outside the embedded image vanish.
  have hterm_zero_outside :
      ∀ f ∈ (Finset.univ : Finset (Fin k → {p : ℕ // p ∈ P})) \
        Finset.univ.image E,
      (if (∃ q ∈ P, q * (∏ i, (f i).val) ∈ I)
        then F (∏ i, (f i).val) else 0) = 0 := by
    intro f hf
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hf
    -- hf : f ∉ image E
    rw [if_neg]
    rintro ⟨q, hqP, hmem⟩
    apply hf
    obtain ⟨hqM, hfacM⟩ := hbound_of_active f q hqP hmem
    have hmemQ : ∀ i : Fin k, (f i).val ∈ Q := by
      intro i
      rw [hQdef]
      exact Finset.mem_filter.mpr ⟨(f i).property, hfacM i⟩
    refine Finset.mem_image.mpr ⟨fun i => ⟨(f i).val, hmemQ i⟩, Finset.mem_univ _, ?_⟩
    funext i
    apply Subtype.ext
    rfl
  -- Rewrite the left sum as a sum over the image, then reindex.
  have hLHS_eq_image :
      (∑ f : Fin k → {p : ℕ // p ∈ P},
        (if (∃ q ∈ P, q * (∏ i, (f i).val) ∈ I)
          then F (∏ i, (f i).val) else 0)) =
      ∑ f ∈ Finset.univ.image E,
        (if (∃ q ∈ P, q * (∏ i, (f i).val) ∈ I)
          then F (∏ i, (f i).val) else 0) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro f _ hfN
    have hfmem : f ∈ (Finset.univ : Finset (Fin k → {p : ℕ // p ∈ P})) \
        Finset.univ.image E :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hfN⟩
    exact hterm_zero_outside f hfmem
  have hInjOn : Set.InjOn E ↑(Finset.univ : Finset (Fin k → {p : ℕ // p ∈ Q})) := by
    rw [Finset.coe_univ]
    exact Set.injOn_univ.mpr hE_inj
  have himage_eq :
      (∑ f ∈ Finset.univ.image E,
        (if (∃ q ∈ P, q * (∏ i, (f i).val) ∈ I)
          then F (∏ i, (f i).val) else 0)) =
      (∑ g : Fin k → {p : ℕ // p ∈ Q},
        (if (∃ q ∈ P, q * (∏ i, ((E g) i).val) ∈ I)
          then F (∏ i, ((E g) i).val) else 0)) := by
    rw [Finset.sum_image hInjOn]
  have hpoint : ∀ g : Fin k → {p : ℕ // p ∈ Q},
      (if (∃ q ∈ P, q * (∏ i, ((E g) i).val) ∈ I)
        then F (∏ i, ((E g) i).val) else 0) =
      (if (∃ q ∈ Q, q * (∏ i, (g i).val) ∈ I)
        then F (∏ i, (g i).val) else 0) := by
    intro g
    rw [hprod_eq g]
    by_cases h : (∃ q ∈ Q, q * ∏ i, (g i).val ∈ I)
    · have hP' : (∃ q ∈ P, q * ∏ i, (g i).val ∈ I) := by
        obtain ⟨q, hqQ, hmem⟩ := h
        exact ⟨q, hQP _ hqQ, hmem⟩
      rw [if_pos hP', if_pos h]
    · have hP' : ¬ (∃ q ∈ P, q * ∏ i, (g i).val ∈ I) := by
        rintro ⟨q, hqP, hmem⟩
        apply h
        have hq1 : 1 ≤ q := hP q hqP
        have hprod1 : 1 ≤ ∏ i, (g i).val := hprodQ g
        have hleM : q * ∏ i, (g i).val ≤ M := hI _ hmem
        have hqM : q ≤ M := by
          have h1 : q * 1 ≤ q * ∏ i, (g i).val :=
            mul_le_mul_of_nonneg_left hprod1 (Nat.zero_le q)
          simpa using le_trans h1 hleM
        exact ⟨q, Finset.mem_filter.mpr ⟨hqP, hqM⟩, hmem⟩
      rw [if_neg hP', if_neg h]
  calc
    (∑ f : Fin k → {p : ℕ // p ∈ P},
      if (∃ q ∈ P, q * (∏ i, (f i).val) ∈ I)
      then F (∏ i, (f i).val) else 0)
        = ∑ f ∈ Finset.univ.image E,
          (if (∃ q ∈ P, q * (∏ i, (f i).val) ∈ I)
            then F (∏ i, (f i).val) else 0) := hLHS_eq_image
    _ = (∑ g : Fin k → {p : ℕ // p ∈ Q},
          (if (∃ q ∈ P, q * (∏ i, ((E g) i).val) ∈ I)
            then F (∏ i, ((E g) i).val) else 0)) := himage_eq
    _ = (∑ g : Fin k → {p : ℕ // p ∈ Q},
          (if (∃ q ∈ Q, q * (∏ i, (g i).val) ∈ I)
            then F (∏ i, (g i).val) else 0)) :=
        Finset.sum_congr rfl (fun g _ => hpoint g)

end Erdos821.P8Tail

namespace Erdos821.P8Core

/-- Proof of the tail restriction identity: active labels are all `≤ M`. -/
theorem TailRestrictionTask_proof : TailRestrictionTask := by
  intro I P M k hP hI F
  exact Erdos821.P8Tail.tailRestrictionAux I P M k hP hI F

-- The proof has exactly the stated type.
example : TailRestrictionTask := TailRestrictionTask_proof

end Erdos821.P8Core

end
end
