module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU021
public import XU022
public import XU023
public import XU024
public import XU025
public import XU026
public import XU034
public import XUCommon

@[expose] public section

-- Source module Erdos821.P2Rough.RoughPolynomial
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P2Rough

open Finset

theorem mem_primesUpTo_iff {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p.Prime) :
    p ∈ Erdos821.Blueprint.primesUpTo z ↔ (p : ℝ) ≤ z := by
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hI, _⟩
    rcases Finset.mem_Icc.mp hI with ⟨_, hfloor⟩
    exact le_trans (Nat.cast_le.mpr hfloor) (Nat.floor_le hz)
  · intro hpz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hpz⟩, hp⟩

def intervalSieveData (lo hi z : ℝ) : Erdos821.Blueprint.SieveData ℕ where
  objects := Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊
  weight := fun _ => 1
  primes := Erdos821.Blueprint.primesUpTo z
  bad := fun p n => p ∣ n
  X := ((Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).card : ℝ)
  density := fun p => 1 / (p : ℝ)
  nonneg := by intros; norm_num
  prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  X_nonneg := by positivity

def primeRecipSum (y : ℝ) : ℝ :=
  ∑ p ∈ Erdos821.Blueprint.primesUpTo y, (p : ℝ)⁻¹

theorem intervalSieveData_densityBounds (hc : Erdos821.Blueprint.ClassicalInputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ lo hi z : ℝ, 2 ≤ z →
      (intervalSieveData lo hi z).densityBounds z (1 / 2) C := by
  obtain ⟨M, hM⟩ := hc.mertens.1
  have hMnn : 0 ≤ M := by
    have h := hM 2 (by norm_num)
    have hnonneg : 0 ≤ |(∑ p ∈ Erdos821.Blueprint.primesUpTo (2 : ℝ),
        (p : ℝ)⁻¹) - Real.log (Real.log 2)| := abs_nonneg _
    linarith
  let C : ℝ := 2 * M + Real.log 2 + 2
  have hCpos : 0 < C := by
    dsimp [C]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro lo hi z hz
  refine ⟨by linarith, by norm_num, ?_, ?_⟩
  · intro p hp
    have hp' := (intervalSieveData lo hi z).prime p hp
    have hpz := (mem_primesUpTo_iff (by linarith : (0 : ℝ) ≤ z) hp').mp hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
    refine ⟨hpz, ?_, ?_⟩
    · exact one_div_nonneg.mpr (by positivity)
    · have hrecip : 1 / (p : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hp2
      dsimp [intervalSieveData]
      linarith
  · intro w hw
    let A := (intervalSieveData lo hi z).primes.filter
      (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w ^ (2 : ℕ))
    by_cases hw2 : 2 ≤ w
    · have hwpos : 0 < w := lt_of_lt_of_le (by norm_num) hw2
      have hw2sq : 2 ≤ w ^ (2 : ℕ) := by nlinarith
      let Qlo := Erdos821.Blueprint.primesUpTo w
      let Qhi := Erdos821.Blueprint.primesUpTo (w ^ (2 : ℕ))
      have hQsubset : Qlo ⊆ Qhi := by
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        apply (mem_primesUpTo_iff (by linarith) hp').2
        have hpw := (mem_primesUpTo_iff (by linarith) hp').mp hp
        nlinarith [hw2, hpw]
      have hAsub : A ⊆ Qhi \ Qlo := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hband⟩
        rcases Finset.mem_filter.mp hpS with ⟨hpI, hprime⟩
        have hpQhi : p ∈ Qhi := by
          apply (mem_primesUpTo_iff (by positivity) hprime).2
          exact hband.2
        have hpQlo : p ∉ Qlo := by
          intro hpL
          have hpw := (mem_primesUpTo_iff (by linarith) hprime).mp hpL
          linarith [hband.1]
        exact Finset.mem_sdiff.mpr ⟨hpQhi, hpQlo⟩
      have hdisj : Disjoint Qlo (Qhi \ Qlo) := by
        rw [Finset.disjoint_left]
        intro p hpL hpD
        exact (Finset.mem_sdiff.mp hpD).2 hpL
      have hunion : Qlo ∪ (Qhi \ Qlo) = Qhi := by
        ext p
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hpL | ⟨hpH, _⟩)
          · exact hQsubset hpL
          · exact hpH
        · intro hpH
          by_cases hpL : p ∈ Qlo
          · exact Or.inl hpL
          · exact Or.inr ⟨hpH, hpL⟩
      have hsumDiff :
          (∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹) = primeRecipSum (w ^ (2 : ℕ)) - primeRecipSum w := by
        have hsplit : primeRecipSum (w ^ (2 : ℕ)) =
            primeRecipSum w + ∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹ := by
          calc primeRecipSum (w ^ (2 : ℕ))
              = ∑ p ∈ Qlo ∪ (Qhi \ Qlo), (p : ℝ)⁻¹ := by
                  unfold primeRecipSum
                  rw [hunion]
            _ = primeRecipSum w + ∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹ := by
                  unfold primeRecipSum
                  rw [Finset.sum_union hdisj]
        linarith [hsplit]
      have hsumSub : (∑ p ∈ A, (p : ℝ)⁻¹) ≤
          ∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hAsub
        intro p hpQ hnotA
        positivity
      have hMhi := hM (w ^ (2 : ℕ)) hw2sq
      have hMlo := hM w hw2
      have hlogid :
          Real.log (Real.log (w ^ (2 : ℕ))) - Real.log (Real.log w) = Real.log 2 := by
        have hlogw : 0 < Real.log w := Real.log_pos hw
        rw [Real.log_pow w 2]
        rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hlogw)]
        ring
      have hupper : primeRecipSum (w ^ (2 : ℕ)) - Real.log (Real.log (w ^ (2 : ℕ))) ≤ M := by
        simpa [primeRecipSum] using (abs_le.mp hMhi).2
      have hlowerRaw : -M ≤ primeRecipSum w - Real.log (Real.log w) := by
        simpa [primeRecipSum] using (abs_le.mp hMlo).1
      have hlower : Real.log (Real.log w) - primeRecipSum w ≤ M := by
        linarith [hlowerRaw]
      have hbound : primeRecipSum (w ^ (2 : ℕ)) - primeRecipSum w ≤
          Real.log 2 + 2 * M := by
        linarith [hlogid]
      have hCval : C = 2 * M + Real.log 2 + 2 := rfl
      simpa [A, intervalSieveData, one_div] using
        le_trans hsumSub (by linarith [hbound, hCval])
    · have hwsmall : w ^ (2 : ℕ) < 4 := by nlinarith [hw, hw2]
      have hAsub : A ⊆ Finset.Icc 2 3 := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hband⟩
        have hprime : p.Prime := (Finset.mem_filter.mp hpS).2
        have hp2 : 2 ≤ p := hprime.two_le
        have hp4 : p < 4 := by
          exact_mod_cast lt_of_le_of_lt hband.2 hwsmall
        exact Finset.mem_Icc.mpr ⟨hp2, by omega⟩
      have hsumSub : (∑ p ∈ A, 1 / (p : ℝ)) ≤
          ∑ p ∈ (Finset.Icc 2 3 : Finset ℕ), 1 / (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hAsub
        intro p hpQ hnotA
        positivity
      have hsumCap : (∑ p ∈ (Finset.Icc 2 3 : Finset ℕ), 1 / (p : ℝ)) ≤ 2 := by
        calc ∑ p ∈ (Finset.Icc 2 3 : Finset ℕ), 1 / (p : ℝ)
            ≤ ∑ _p ∈ (Finset.Icc 2 3 : Finset ℕ), (1 / 2 : ℝ) := by
              apply Finset.sum_le_sum
              intro p hp
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Finset.mem_Icc.mp hp).1
              exact one_div_le_one_div_of_le (by norm_num) hp2
          _ = 1 := by norm_num
          _ ≤ 2 := by norm_num
      have hCval : C = 2 * M + Real.log 2 + 2 := rfl
      have hsumCap' :
          (∑ p ∈ (Finset.Icc 2 3 : Finset ℕ), (p : ℝ)⁻¹) ≤ 2 := by
        simpa [one_div] using hsumCap
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hCtwo : 2 ≤ C := by rw [hCval]; linarith
      have hsmallBound : (∑ p ∈ A, 1 / (p : ℝ)) ≤ C := by
        calc ∑ p ∈ A, 1 / (p : ℝ)
            ≤ ∑ p ∈ (Finset.Icc 2 3 : Finset ℕ), (p : ℝ)⁻¹ := by
              simpa [one_div] using hsumSub
          _ ≤ 2 := hsumCap'
          _ ≤ C := hCtwo
      simpa [A, intervalSieveData, one_div] using hsmallBound

theorem primeProductHarmonicBound (hc : Erdos821.Blueprint.ClassicalInputs) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 2 ≤ z →
      (∏ p ∈ Erdos821.Blueprint.primesUpTo z, (1 + 1 / (p : ℝ))) ≤
        K * Real.log (2 * z) := by
  obtain ⟨M, hM⟩ := hc.mertens.1
  refine ⟨Real.exp M, Real.exp_pos M, ?_⟩
  intro z hz
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hsum : primeRecipSum z ≤ Real.log (Real.log z) + M := by
    have h := (abs_le.mp (hM z hz)).2
    unfold primeRecipSum
    linarith
  have hprod := Erdos821.Prelim.Mertens.one_add_product_le_exp
    (Erdos821.Blueprint.primesUpTo z)
  have hprod' :
      (∏ p ∈ Erdos821.Blueprint.primesUpTo z, (1 + 1 / (p : ℝ))) ≤
        Real.exp (primeRecipSum z) := by
    simpa [primeRecipSum, one_div] using hprod
  have hexp : Real.exp (primeRecipSum z) ≤
      Real.exp (Real.log (Real.log z) + M) := Real.exp_le_exp.mpr hsum
  have hexpEq : Real.exp (Real.log (Real.log z) + M) = Real.exp M * Real.log z := by
    rw [Real.exp_add, Real.exp_log hlogz]
    ring
  have hlogle : Real.log z ≤ Real.log (2 * z) := by
    apply Real.log_le_log (by positivity)
    nlinarith
  calc ∏ p ∈ Erdos821.Blueprint.primesUpTo z, (1 + 1 / (p : ℝ))
      ≤ Real.exp (primeRecipSum z) := hprod'
    _ ≤ Real.exp (Real.log (Real.log z) + M) := hexp
    _ = Real.exp M * Real.log z := hexpEq
    _ ≤ Real.exp M * Real.log (2 * z) :=
      mul_le_mul_of_nonneg_left hlogle (Real.exp_pos M).le

noncomputable def roughBlockCount (z : ℝ) (hz : 1 < z) : ℕ :=
  Nat.find (Erdos821.PrelimLemmas.exists_Zscale_lt_two hz)

theorem roughBlockCount_spec {z : ℝ} (hz : 1 < z) :
    Erdos821.PrelimLemmas.Zscale z (roughBlockCount z hz) < 2 :=
  Nat.find_spec (Erdos821.PrelimLemmas.exists_Zscale_lt_two hz)

noncomputable def roughBlock (z : ℝ) (j : ℕ) : Finset ℕ :=
  Erdos821.PrelimLemmas.Block ℕ (intervalSieveData 1 1 z) z j

noncomputable def roughBlockIndex (z : ℝ) (hz : 1 < z) : Finset ℕ :=
  Finset.range (roughBlockCount z hz)

noncomputable def roughSupport (z : ℝ) (hz : 1 < z) (h : ℕ) : Finset (Finset ℕ) :=
  Prelim.BlockSieve.SieveSupport
    ((roughBlockIndex z hz).biUnion (fun j => roughBlock z j))
    (roughBlockIndex z hz) (fun j => roughBlock z j) (fun j => (j + 1) * h)

noncomputable def roughUDivisorSet (z : ℝ) (hz : 1 < z) (h : ℕ) : Finset ℕ :=
  (roughSupport z hz h).image (fun s => ∏ p ∈ s, p)

noncomputable def roughLambda (z : ℝ) (hz : 1 < z) (h : ℕ) (d : ℕ) : ℝ :=
  if d ∈ roughUDivisorSet z hz h then (-1 : ℝ) ^ d.primeFactors.card else 0

theorem roughBlock_prime (z : ℝ) (j p : ℕ) (hp : p ∈ roughBlock z j) : p.Prime := by
  rcases Finset.mem_filter.mp hp with ⟨hpz, _⟩
  exact (Finset.mem_filter.mp hpz).2

theorem roughSupport_prime {z : ℝ} {hz : 1 < z} {h : ℕ} {s : Finset ℕ}
    (hs : s ∈ roughSupport z hz h) {p : ℕ} (hp : p ∈ s) : p.Prime := by
  have hs' := (Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp hs |>.1 hp
  rw [Finset.mem_biUnion] at hs'
  obtain ⟨j, -, hpj⟩ := hs'
  exact roughBlock_prime z j p hpj

theorem roughSupport_product_injective {z : ℝ} {hz : 1 < z} {h : ℕ}
    {s t : Finset ℕ} (hs : s ∈ roughSupport z hz h)
    (ht : t ∈ roughSupport z hz h)
    (heq : (∏ p ∈ s, p) = (∏ p ∈ t, p)) : s = t := by
  have hpfS := Erdos821.PrelimLemmas.primeFactors_prod_eq s
    (fun p hp => roughSupport_prime hs hp)
  have hpfT := Erdos821.PrelimLemmas.primeFactors_prod_eq t
    (fun p hp => roughSupport_prime ht hp)
  calc s = (∏ p ∈ s, p).primeFactors := hpfS.symm
    _ = (∏ p ∈ t, p).primeFactors := congrArg Nat.primeFactors heq
    _ = t := hpfT

theorem roughLambda_abs_le (z : ℝ) (hz : 1 < z) (h d : ℕ) :
    |roughLambda z hz h d| ≤ 1 := by
  by_cases hd : d ∈ roughUDivisorSet z hz h
  · simp [roughLambda, hd]
  · simp [roughLambda, hd]

theorem roughSupport_subset_primes {z : ℝ} {hz : 1 < z} {h : ℕ}
    {s : Finset ℕ} (hs : s ∈ roughSupport z hz h) :
    s ⊆ Erdos821.Blueprint.primesUpTo z := by
  have hsP := (Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp hs |>.1
  intro p hp
  have hpin := hsP hp
  rw [Finset.mem_biUnion] at hpin
  obtain ⟨j, -, hpj⟩ := hpin
  exact Erdos821.PrelimLemmas.Block_subset ℕ (intervalSieveData 1 1 z) z j hpj

theorem roughUDivisorSet_support {z : ℝ} {hz : 1 < z} {h d : ℕ}
    (hd : d ∈ roughUDivisorSet z hz h) :
    Squarefree d ∧ (d : ℝ) ≤ z ^ (4 * h + 2) ∧
      d.primeFactors ⊆ Erdos821.Blueprint.primesUpTo z := by
  rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
  have hprime : ∀ p ∈ s, p.Prime := fun p hp => roughSupport_prime hs hp
  have hsq : Squarefree (∏ p ∈ s, p) :=
    Erdos821.PrelimLemmas.prod_primes_squarefree s hprime
  have hpf : (∏ p ∈ s, p).primeFactors = s :=
    Erdos821.PrelimLemmas.primeFactors_prod_eq s hprime
  have hslevel : s ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range (roughBlockCount z hz)).biUnion
        (fun j => Erdos821.PrelimLemmas.Block ℕ
          (intervalSieveData 1 1 z) z j))
      (Finset.range (roughBlockCount z hz))
      (fun j => Erdos821.PrelimLemmas.Block ℕ (intervalSieveData 1 1 z) z j)
      (fun j => (j + 1) * h) := by
    simpa [roughSupport, roughBlockIndex, roughBlock] using hs
  have hlevel := Erdos821.PrelimLemmas.support_level_le ℕ
    (intervalSieveData 1 1 z) z hz h (roughBlockCount z hz) s hslevel
  have hcast : ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := Nat.cast_prod _ _
  have hsubset := roughSupport_subset_primes hs
  refine ⟨hsq, ?_, ?_⟩
  · rw [hcast]
    exact hlevel
  · rw [hpf]
    exact hsubset

theorem roughLambda_support {z : ℝ} {hz : 1 < z} {h d : ℕ}
    (hd : roughLambda z hz h d ≠ 0) :
    Squarefree d ∧ (d : ℝ) ≤ z ^ (4 * h + 2) ∧
      d.primeFactors ⊆ Erdos821.Blueprint.primesUpTo z := by
  have hmem : d ∈ roughUDivisorSet z hz h := by
    by_contra hnot
    have hzero : roughLambda z hz h d = 0 := by simp [roughLambda, hnot]
    exact hd hzero
  exact roughUDivisorSet_support hmem

theorem primeProduct_dvd_iff {s : Finset ℕ} {n : ℕ}
    (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  constructor
  · intro hd p hp
    exact dvd_trans (Finset.dvd_prod_of_mem _ hp) hd
  · intro hall
    induction s using Finset.induction with
    | empty => simp
    | @insert p s hps ih =>
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq =>
        hs q (Finset.mem_insert_of_mem hq)
      have hsDvd : (∏ q ∈ s, q) ∣ n :=
        ih hs' (fun q hq => hall q (Finset.mem_insert_of_mem hq))
      have hpDvd : p ∣ n := hall p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        rw [hp.coprime_iff_not_dvd]
        exact Erdos821.PrelimLemmas.prime_not_dvd_prod hp hs' hps
      have hmul : p * (∏ q ∈ s, q) ∣ n :=
        hcop.mul_dvd_of_dvd_of_dvd hpDvd hsDvd
      simpa [Finset.prod_insert hps] using hmul

theorem roughSupport_eq_interval (lo hi z : ℝ) (hz : 1 < z) (h : ℕ) :
    roughSupport z hz h =
      Prelim.BlockSieve.SieveSupport
        ((roughBlockIndex z hz).biUnion
          (fun j => Erdos821.PrelimLemmas.Block ℕ (intervalSieveData lo hi z) z j))
        (roughBlockIndex z hz)
        (fun j => Erdos821.PrelimLemmas.Block ℕ (intervalSieveData lo hi z) z j)
        (fun j => (j + 1) * h) := by
  ext s
  simp [roughSupport, roughBlock, roughBlockIndex,
    Erdos821.PrelimLemmas.Block, intervalSieveData]

theorem roughSupport_bad_iff_dvd (lo hi z : ℝ) (hz : 1 < z) (h n : ℕ)
    {s : Finset ℕ} (hs : s ∈ roughSupport z hz h) :
    s ⊆ Erdos821.PrelimLemmas.badFinset ℕ (intervalSieveData lo hi z) n ↔
      (∏ p ∈ s, p) ∣ n := by
  let S := intervalSieveData lo hi z
  have hsP : s ⊆ S.primes := by
    simpa [S, intervalSieveData] using roughSupport_subset_primes hs
  have hprime : ∀ p ∈ s, p.Prime := fun p hp => roughSupport_prime hs hp
  have hprod := primeProduct_dvd_iff (s := s) (n := n) hprime
  constructor
  · intro hbad
    apply hprod.mpr
    intro p hp
    exact (Erdos821.PrelimLemmas.mem_badFinset ℕ S n p).mp (hbad hp) |>.2
  · intro hdvd p hp
    apply (Erdos821.PrelimLemmas.mem_badFinset ℕ S n p).mpr
    exact ⟨hsP hp, (hprod.mp hdvd) p hp⟩

theorem roughLambda_divisor_sum_eq_Uval (lo hi z : ℝ) (hz : 1 < z)
    (η C : ℝ) (hdb : (intervalSieveData lo hi z).densityBounds z η C)
    (h n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, roughLambda z hz h d) =
      Prelim.BlockSieve.Uval (roughBlockIndex z hz)
        (fun j => Erdos821.PrelimLemmas.Block ℕ (intervalSieveData lo hi z) z j)
        (fun j => (j + 1) * h)
        (Erdos821.PrelimLemmas.badFinset ℕ (intervalSieveData lo hi z) n) := by
  let S := intervalSieveData lo hi z
  let supp := roughSupport z hz h
  let productIndex : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
  let Uset := roughUDivisorSet z hz h
  let bad := Erdos821.PrelimLemmas.badFinset ℕ S n
  have hInj : Set.InjOn productIndex (↑supp : Set (Finset ℕ)) := by
    intro s hs t ht heq
    exact roughSupport_product_injective (Finset.mem_coe.mp hs)
      (Finset.mem_coe.mp ht) heq
  have hInjFilter : Set.InjOn productIndex
      (↑(supp.filter (fun s => productIndex s ∈ n.divisors)) : Set (Finset ℕ)) := by
    intro s hs t ht heq
    exact roughSupport_product_injective
      (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1 heq
  have hfilterImage : (supp.filter (fun s => productIndex s ∈ n.divisors)).image
        productIndex = Uset.filter (fun d => d ∈ n.divisors) := by
    change (supp.filter (fun s => productIndex s ∈ n.divisors)).image productIndex =
      (supp.image productIndex).filter (fun d => d ∈ n.divisors)
    ext d
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨s, ⟨hs, hdiv⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, hdiv⟩
    · rintro ⟨⟨s, hs, rfl⟩, hdiv⟩
      exact ⟨s, ⟨hs, hdiv⟩, rfl⟩
  have hsumFilter : (∑ d ∈ n.divisors, roughLambda z hz h d) =
      ∑ d ∈ n.divisors.filter (fun d => d ∈ Uset),
        (-1 : ℝ) ^ d.primeFactors.card := by
    calc
      (∑ d ∈ n.divisors, roughLambda z hz h d) =
          ∑ d ∈ n.divisors, (if d ∈ Uset then (-1 : ℝ) ^ d.primeFactors.card else 0) := by
            apply Finset.sum_congr rfl
            intro d _
            rfl
      _ = ∑ d ∈ n.divisors.filter (fun d => d ∈ Uset),
          (-1 : ℝ) ^ d.primeFactors.card := by
            symm
            rw [Finset.sum_filter]
  have hinter : n.divisors.filter (fun d => d ∈ Uset) =
      Uset.filter (fun d => d ∈ n.divisors) := by
    ext d
    simp only [Finset.mem_filter]
    tauto
  have hsumReindex :
      (∑ d ∈ Uset.filter (fun d => d ∈ n.divisors),
        (-1 : ℝ) ^ d.primeFactors.card) =
      ∑ s ∈ supp.filter (fun s => productIndex s ∈ n.divisors),
        (-1 : ℝ) ^ s.card := by
    calc
      (∑ d ∈ Uset.filter (fun d => d ∈ n.divisors),
          (-1 : ℝ) ^ d.primeFactors.card)
        = ∑ d ∈ (supp.filter (fun s => productIndex s ∈ n.divisors)).image
            productIndex, (-1 : ℝ) ^ d.primeFactors.card := by rw [hfilterImage]
      _ = ∑ s ∈ supp.filter (fun s => productIndex s ∈ n.divisors),
          (-1 : ℝ) ^ s.card := by
            rw [Finset.sum_image hInjFilter]
            apply Finset.sum_congr rfl
            intro s hs
            have hs' := (Finset.mem_filter.mp hs).1
            have hpf := Erdos821.PrelimLemmas.primeFactors_prod_eq s
              (fun p hp => roughSupport_prime hs' hp)
            simp only [productIndex]
            rw [hpf]
  have hfilterBad : supp.filter (fun s => productIndex s ∈ n.divisors) =
      supp.filter (fun s => s ⊆ bad) := by
    ext s
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hs, hdiv⟩
      have hdvd : productIndex s ∣ n := (Nat.mem_divisors.mp hdiv).1
      exact ⟨hs, (roughSupport_bad_iff_dvd lo hi z hz h n hs).2 hdvd⟩
    · rintro ⟨hs, hsub⟩
      have hdvd := (roughSupport_bad_iff_dvd lo hi z hz h n hs).1 hsub
      exact ⟨hs, Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩⟩
  have hU := Erdos821.PrelimLemmas.Uval_eq_support_sum ℕ S z hz
    (roughBlockCount z hz) (roughBlockCount_spec hz) η C hdb h n
  have hSupport := roughSupport_eq_interval lo hi z hz h
  calc
    (∑ d ∈ n.divisors, roughLambda z hz h d)
        = ∑ s ∈ supp.filter (fun s => s ⊆ bad), (-1 : ℝ) ^ s.card := by
          rw [hsumFilter, hinter, hsumReindex, hfilterBad]
    _ = Prelim.BlockSieve.Uval (roughBlockIndex z hz)
        (fun j => Erdos821.PrelimLemmas.Block ℕ S z j)
        (fun j => (j + 1) * h) bad := by
          change (∑ s ∈ (roughSupport z hz h).filter (fun s => s ⊆ bad),
            (-1 : ℝ) ^ s.card) = _
          rw [hSupport]
          exact hU.symm

theorem reciprocal_powerset_expansion (P : Finset ℕ) :
    (∑ s ∈ P.powerset, ∏ p ∈ s, (1 : ℝ) / (p : ℝ)) =
      ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.sum_powerset_insert hp]
    have hinsert :
        (∑ s ∈ P.powerset, ∏ q ∈ insert p s, (1 : ℝ) / (q : ℝ)) =
          (1 / (p : ℝ)) * ∑ s ∈ P.powerset,
            ∏ q ∈ s, (1 : ℝ) / (q : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hps : p ∉ s := fun hp' => hp ((Finset.mem_powerset.mp hs) hp')
      rw [Finset.prod_insert hps]
    rw [hinsert, ih, Finset.prod_insert hp]
    ring

theorem roughLambda_reciprocal_sum_le (z : ℝ) (hz : 1 < z) (h : ℕ) :
    (∑ d ∈ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊,
      |roughLambda z hz h d| / (d : ℝ)) ≤
      ∏ p ∈ Erdos821.Blueprint.primesUpTo z, (1 + 1 / (p : ℝ)) := by
  let supp := roughSupport z hz h
  let Uset := roughUDivisorSet z hz h
  let productIndex : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
  have hInj : Set.InjOn productIndex (↑supp : Set (Finset ℕ)) := by
    intro s hs t ht heq
    exact roughSupport_product_injective (Finset.mem_coe.mp hs)
      (Finset.mem_coe.mp ht) heq
  have hUsub : Uset ⊆ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊ := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
    have hprime : ∀ p ∈ s, p.Prime := fun p hp => roughSupport_prime hs hp
    have hlevel : (∏ p ∈ s, (p : ℝ)) ≤ z ^ (4 * h + 2) := by
      have hslevel : s ∈ Prelim.BlockSieve.SieveSupport
          ((Finset.range (roughBlockCount z hz)).biUnion
            (fun j => Erdos821.PrelimLemmas.Block ℕ
              (intervalSieveData 1 1 z) z j))
          (Finset.range (roughBlockCount z hz))
          (fun j => Erdos821.PrelimLemmas.Block ℕ (intervalSieveData 1 1 z) z j)
          (fun j => (j + 1) * h) := by
        simpa [roughSupport, roughBlockIndex, roughBlock] using hs
      exact Erdos821.PrelimLemmas.support_level_le ℕ (intervalSieveData 1 1 z)
        z hz h (roughBlockCount z hz) s hslevel
    have hdcast : ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := Nat.cast_prod _ _
    have hfloor : ∏ p ∈ s, p ≤ ⌊z ^ (4 * h + 2)⌋₊ :=
      Nat.le_floor (hdcast ▸ hlevel)
    have hone : 1 ≤ ∏ p ∈ s, p := by
      apply Finset.one_le_prod
      intro p hp
      exact hprime p hp |>.one_le
    exact Finset.mem_Icc.mpr ⟨hone, hfloor⟩
  have hsumEq :
      (∑ d ∈ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊,
        |roughLambda z hz h d| / (d : ℝ)) =
        ∑ d ∈ Uset, 1 / (d : ℝ) := by
    calc
      _ = ∑ d ∈ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊,
          (if d ∈ Uset then 1 / (d : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro d hd
            by_cases hmem : d ∈ Uset
            · simp [roughLambda, Uset, hmem, one_div]
            · simp [roughLambda, Uset, hmem, one_div]
      _ = ∑ d ∈ (Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊).filter (· ∈ Uset),
          1 / (d : ℝ) := by
            symm
            rw [Finset.sum_filter]
      _ = ∑ d ∈ Uset.filter (· ∈ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊),
          1 / (d : ℝ) := by
            have hcomm : (Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊).filter (· ∈ Uset) =
                Uset.filter (· ∈ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊) := by
              ext d
              simp [and_comm]
            rw [hcomm]
      _ = ∑ d ∈ Uset, 1 / (d : ℝ) := by
            rw [Finset.filter_eq_self.mpr hUsub]
  have hsumImage :
      (∑ d ∈ Uset, 1 / (d : ℝ)) =
        ∑ s ∈ supp, ∏ p ∈ s, 1 / (p : ℝ) := by
    change (∑ d ∈ supp.image productIndex, 1 / (d : ℝ)) = _
    rw [Finset.sum_image hInj]
    apply Finset.sum_congr rfl
    intro s hs
    have hcast : ((productIndex s : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := Nat.cast_prod _ _
    rw [hcast]
    simp only [one_div]
    exact (Finset.prod_inv_distrib (s := s) (fun p : ℕ => (p : ℝ))).symm
  have hsubset : supp ⊆ (Erdos821.Blueprint.primesUpTo z).powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (roughSupport_subset_primes hs)
  have hsumLe :
      (∑ s ∈ supp, ∏ p ∈ s, 1 / (p : ℝ)) ≤
        ∑ s ∈ (Erdos821.Blueprint.primesUpTo z).powerset,
          ∏ p ∈ s, 1 / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro s hs _
    positivity
  calc
    (∑ d ∈ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊,
        |roughLambda z hz h d| / (d : ℝ))
        = ∑ d ∈ Uset, 1 / (d : ℝ) := hsumEq
    _ = ∑ s ∈ supp, ∏ p ∈ s, 1 / (p : ℝ) := hsumImage
    _ ≤ ∑ s ∈ (Erdos821.Blueprint.primesUpTo z).powerset,
        ∏ p ∈ s, 1 / (p : ℝ) := hsumLe
    _ = ∏ p ∈ Erdos821.Blueprint.primesUpTo z, (1 + 1 / (p : ℝ)) :=
        reciprocal_powerset_expansion _

theorem rough_iff_badFinset_empty (z : ℝ) (hz : 2 ≤ z) (n : ℕ) (hn : 0 < n) :
    Erdos821.Blueprint.Analytic.rough z n ↔
      Erdos821.PrelimLemmas.badFinset ℕ (intervalSieveData 1 1 z) n = ∅ := by
  let S := intervalSieveData 1 1 z
  have hNoBad : Erdos821.Blueprint.Analytic.rough z n ↔
      ∀ p ∈ S.primes, ¬ p ∣ n := by
    constructor
    · rintro ⟨_, hrough⟩ p hp hdiv
      have hpPrime := S.prime p hp
      have hpz : (p : ℝ) ≤ z := by
        simpa [S, intervalSieveData] using
          (mem_primesUpTo_iff (by linarith [hz]) hpPrime).mp hp
      exact (not_lt_of_ge hpz) (hrough p hpPrime hdiv)
    · intro h
      refine ⟨hn, ?_⟩
      intro p hp hdiv
      by_contra hpnot
      have hpz : (p : ℝ) ≤ z := le_of_not_gt hpnot
      have hpMem : p ∈ S.primes := by
        simpa [S, intervalSieveData] using
          (mem_primesUpTo_iff (by linarith [hz]) hp).2 hpz
      exact h p hpMem hdiv
  have hEmpty :
      (Erdos821.PrelimLemmas.badFinset ℕ S n = ∅) ↔ ∀ p ∈ S.primes, ¬ p ∣ n := by
    unfold Erdos821.PrelimLemmas.badFinset
    constructor
    · intro hempty p hp hdiv
      have hmem : p ∈ S.primes.filter (fun q => S.bad q n) :=
        Finset.mem_filter.mpr ⟨hp, hdiv⟩
      simpa [hempty] using hmem
    · intro h
      rw [Finset.filter_eq_empty_iff]
      exact h
  exact hNoBad.trans hEmpty.symm

theorem roughLambda_pointwise (hc : Erdos821.Blueprint.ClassicalInputs)
    (z : ℝ) (hz : 2 ≤ z) (h : ℕ) (he : Even h) (n : ℕ) (hn : 0 < n) :
    (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0) ≤
      ∑ d ∈ n.divisors, roughLambda z (by linarith [hz]) h d := by
  obtain ⟨C, hC, hdbAll⟩ := intervalSieveData_densityBounds hc
  let S := intervalSieveData 1 1 z
  have hz1 : 1 < z := by linarith
  have hdb : S.densityBounds z (1 / 2) C := by
    exact hdbAll 1 1 z hz
  let J := roughBlockIndex z hz1
  let bad := Erdos821.PrelimLemmas.badFinset ℕ S n
  have hcov := Erdos821.PrelimLemmas.badFinset_covered ℕ S z hz1 (roughBlockCount z hz1)
    (roughBlockCount_spec hz1) (1 / 2) C hdb n
  have heJ : ∀ j ∈ J, Even ((j + 1) * h) := fun j _ => he.mul_left (j + 1)
  have hU := Prelim.BlockSieve.Uval_ge_avoid J
    (fun j => Erdos821.PrelimLemmas.Block ℕ S z j)
    (fun j => (j + 1) * h) bad hcov heJ
  have hInd : (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0) =
      (if bad = ∅ then (1 : ℝ) else 0) := by
    by_cases hr : Erdos821.Blueprint.Analytic.rough z n
    · have hb := (rough_iff_badFinset_empty z hz n hn).mp hr
      simp [hr, bad, S, hb]
    · have hb : bad ≠ ∅ := by
        intro hempty
        exact hr ((rough_iff_badFinset_empty z hz n hn).mpr (by simpa [bad, S] using hempty))
      simp [hr, bad, hb]
  have hDiv := roughLambda_divisor_sum_eq_Uval 1 1 z hz1 (1 / 2) C hdb h n hn
  calc
    (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0)
        = (if bad = ∅ then (1 : ℝ) else 0) := hInd
    _ ≤ Prelim.BlockSieve.Uval J (fun j => Erdos821.PrelimLemmas.Block ℕ S z j)
        (fun j => (j + 1) * h) bad := hU
    _ = ∑ d ∈ n.divisors, roughLambda z hz1 h d := hDiv.symm

theorem interval_multiples_count_bound (a b d : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hd : 0 < d) :
    |(((Finset.Icc a b).filter (fun n => d ∣ n)).card : ℝ) -
      ((Finset.Icc a b).card : ℝ) / (d : ℝ)| ≤ 1 := by
  let F := (Finset.Icc a b).filter (fun n => d ∣ n)
  let G := (Finset.Ioc 0 b).filter (fun n => d ∣ n)
  let H := (Finset.Ioc 0 (a - 1)).filter (fun n => d ∣ n)
  have hset : F = G \ H := by
    ext n
    simp only [F, G, H, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc, Finset.mem_sdiff]
    omega
  have hHG : H ⊆ G := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIoc, hdiv⟩
    rcases Finset.mem_Ioc.mp hnIoc with ⟨hnpos, hna⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ioc.mpr ⟨hnpos, le_trans hna (le_trans (Nat.sub_le _ _) hab)⟩, hdiv⟩
  have hcountNat : F.card = b / d - (a - 1) / d := by
    rw [hset, Finset.card_sdiff_of_subset hHG]
    simp [G, H, Nat.Ioc_filter_dvd_card_eq_div]
  have hcardNat : (Finset.Icc a b).card = b - (a - 1) := by
    rw [Nat.card_Icc]
    omega
  have hquot : (a - 1) / d ≤ b / d := Nat.div_le_div_right (by omega)
  have hcountR : (F.card : ℝ) = ((b / d : ℕ) : ℝ) - (((a - 1) / d : ℕ) : ℝ) := by
    rw [hcountNat, Nat.cast_sub hquot]
  have hcardR : ((Finset.Icc a b).card : ℝ) = (b : ℝ) - ((a - 1 : ℕ) : ℝ) := by
    rw [hcardNat, Nat.cast_sub (by omega)]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hmodB : b % d < d := Nat.mod_lt _ hd
  have hmodA : (a - 1) % d < d := Nat.mod_lt _ hd
  have hdecompB : (b : ℝ) = ((b / d : ℕ) : ℝ) * (d : ℝ) + ((b % d : ℕ) : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div b d)
    push_cast at h
    nlinarith [h]
  have hdecompA : ((a - 1 : ℕ) : ℝ) = (((a - 1) / d : ℕ) : ℝ) * (d : ℝ) +
      (((a - 1) % d : ℕ) : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div (a - 1) d)
    push_cast at h
    nlinarith [h]
  have hdecomp : (b : ℝ) - ((a - 1 : ℕ) : ℝ) =
      (((b / d : ℕ) : ℝ) - (((a - 1) / d : ℕ) : ℝ)) * (d : ℝ) +
        (((b % d : ℕ) : ℝ) - (((a - 1) % d : ℕ) : ℝ)) := by
    rw [hdecompB, hdecompA]
    ring
  have herror : (F.card : ℝ) - ((Finset.Icc a b).card : ℝ) / (d : ℝ) =
      ((((a - 1) % d : ℕ) : ℝ) - ((b % d : ℕ) : ℝ)) / (d : ℝ) := by
    rw [hcountR, hcardR, hdecomp]
    field_simp [ne_of_gt hdR]
    ring
  have hmodBcast : ((b % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmodB
  have hmodAcast : (((a - 1) % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmodA
  have hmodBnonneg : 0 ≤ ((b % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmodAnonneg : 0 ≤ (((a - 1) % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrem : |(((a - 1) % d : ℕ) : ℝ) - ((b % d : ℕ) : ℝ)| ≤ (d : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [hmodBcast, hmodAcast, hmodBnonneg, hmodAnonneg, hdR]
  calc
    |(F.card : ℝ) - ((Finset.Icc a b).card : ℝ) / (d : ℝ)|
        = |(((a - 1) % d : ℕ) : ℝ) - ((b % d : ℕ) : ℝ)| / (d : ℝ) := by
          rw [herror, abs_div, abs_of_pos hdR]
    _ ≤ (d : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right hrem hdR.le
    _ = 1 := div_self hdR.ne'

theorem sum_Uval_le_main_add_remainder (α : Type)
    (S : Erdos821.Blueprint.SieveData α) (z : ℝ) (hz : 1 < z)
    (Jmax : ℕ) (hJ : Erdos821.PrelimLemmas.Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C) (h : ℕ) :
    (∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Uval
      (Finset.range Jmax) (fun j => Erdos821.PrelimLemmas.Block α S z j)
      (fun j => (j + 1) * h) (Erdos821.PrelimLemmas.badFinset α S a)) ≤
      S.X * (∏ j ∈ Finset.range Jmax,
        Erdos821.PrelimLemmas.blockExpS (Erdos821.PrelimLemmas.Block α S z j)
          S.density ((j + 1) * h)) + S.remainderSum (z ^ (4 * h + 2 : ℕ)) := by
  let J := Finset.range Jmax
  let B := fun j => Erdos821.PrelimLemmas.Block α S z j
  let e := fun j => (j + 1) * h
  let P := J.biUnion B
  let supp := Prelim.BlockSieve.SieveSupport P J B e
  have hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    exact Erdos821.PrelimLemmas.Block_disjoint α S z hz hne
  have hdouble := Erdos821.PrelimLemmas.sum_Uval_eq_double α S z hz Jmax hJ η C hdb h
  have hmain : (∑ s ∈ supp, (-1 : ℝ) ^ s.card * S.g (∏ p ∈ s, p)) =
      ∏ j ∈ J, Erdos821.PrelimLemmas.blockExpS (B j) S.density (e j) := by
    have hweight := Erdos821.PrelimLemmas.support_weighted_sum_eq J B e S.density hdisj
    have hg : ∀ s ∈ supp, S.g (∏ p ∈ s, p) = ∏ p ∈ s, S.density p := by
      intro s hs
      exact Erdos821.PrelimLemmas.g_prod_eq α S z Jmax h s hs
    calc
      (∑ s ∈ supp, (-1 : ℝ) ^ s.card * S.g (∏ p ∈ s, p))
          = ∑ s ∈ supp, (-1 : ℝ) ^ s.card * ∏ p ∈ s, S.density p := by
              apply Finset.sum_congr rfl
              intro s hs
              rw [hg s hs]
      _ = ∏ j ∈ J, Erdos821.PrelimLemmas.blockExpS (B j) S.density (e j) := hweight
  have hcombine :
      (∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Uval J B e
        (Erdos821.PrelimLemmas.badFinset α S a)) =
        S.X * (∏ j ∈ J, Erdos821.PrelimLemmas.blockExpS (B j) S.density (e j)) +
          ∑ s ∈ supp, (-1 : ℝ) ^ s.card * S.remainder (∏ p ∈ s, p) := by
    rw [hdouble]
    calc
      (∑ s ∈ supp, ∑ a ∈ S.objects,
          if s ⊆ Erdos821.PrelimLemmas.badFinset α S a then
            S.weight a * (-1 : ℝ) ^ s.card else 0)
          = ∑ s ∈ supp, (-1 : ℝ) ^ s.card *
              (S.X * S.g (∏ p ∈ s, p) + S.remainder (∏ p ∈ s, p)) := by
                apply Finset.sum_congr rfl
                intro s hs
                exact Erdos821.PrelimLemmas.inner_sum_eq α S z Jmax h s hs
      _ = (∑ s ∈ supp,
            (S.X * ((-1 : ℝ) ^ s.card * S.g (∏ p ∈ s, p)) +
              (-1 : ℝ) ^ s.card * S.remainder (∏ p ∈ s, p))) := by
                apply Finset.sum_congr rfl
                intro s hs
                ring
      _ = S.X * (∑ s ∈ supp, (-1 : ℝ) ^ s.card * S.g (∏ p ∈ s, p)) +
            ∑ s ∈ supp, (-1 : ℝ) ^ s.card * S.remainder (∏ p ∈ s, p) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = S.X * (∏ j ∈ J, Erdos821.PrelimLemmas.blockExpS (B j) S.density (e j)) +
            ∑ s ∈ supp, (-1 : ℝ) ^ s.card * S.remainder (∏ p ∈ s, p) := by rw [hmain]
  have hterm : ∀ s ∈ supp,
      (-1 : ℝ) ^ s.card * S.remainder (∏ p ∈ s, p) ≤ |S.remainder (∏ p ∈ s, p)| := by
    intro s hs
    rcases neg_one_pow_eq_or (R := ℝ) s.card with hsign | hsign
    · rw [hsign, one_mul]
      exact le_abs_self _
    · rw [hsign, neg_one_mul]
      exact neg_le_abs _
  have hsumAbs : (∑ s ∈ supp,
      (-1 : ℝ) ^ s.card * S.remainder (∏ p ∈ s, p)) ≤
      ∑ s ∈ supp, |S.remainder (∏ p ∈ s, p)| := by
    apply Finset.sum_le_sum
    intro s hs
    exact hterm s hs
  have hInj := Erdos821.PrelimLemmas.support_prod_injOn α S z Jmax h
  have hImageEq : (∑ s ∈ supp, |S.remainder (∏ p ∈ s, p)|) =
      ∑ d ∈ supp.image (fun s : Finset ℕ => ∏ p ∈ s, p), |S.remainder d| := by
    rw [Finset.sum_image]
    intro s hs t ht heq
    exact hInj (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr ht) heq
  have hsub := Erdos821.PrelimLemmas.support_image_subset α S z hz Jmax h
    (z ^ (4 * h + 2 : ℕ)) rfl
  have hImageLe : (∑ d ∈ supp.image (fun s : Finset ℕ => ∏ p ∈ s, p),
      |S.remainder d|) ≤ S.remainderSum (z ^ (4 * h + 2 : ℕ)) := by
    unfold Erdos821.Blueprint.SieveData.remainderSum
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d hd hnot
    exact abs_nonneg _
  have hrem : (∑ s ∈ supp,
      (-1 : ℝ) ^ s.card * S.remainder (∏ p ∈ s, p)) ≤
      S.remainderSum (z ^ (4 * h + 2 : ℕ)) := by
    calc
      (∑ s ∈ supp, (-1 : ℝ) ^ s.card * S.remainder (∏ p ∈ s, p))
          ≤ ∑ s ∈ supp, |S.remainder (∏ p ∈ s, p)| := hsumAbs
      _ = ∑ d ∈ supp.image (fun s : Finset ℕ => ∏ p ∈ s, p), |S.remainder d| := hImageEq
      _ ≤ S.remainderSum (z ^ (4 * h + 2 : ℕ)) := hImageLe
  rw [hcombine]
  linarith [hrem]

theorem intervalSieveData_remainder_abs_le (lo hi z D : ℝ)
    (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) {d : ℕ}
    (hd : d ∈ (intervalSieveData lo hi z).products D) :
    |(intervalSieveData lo hi z).remainder d| ≤ 1 := by
  let S := intervalSieveData lo hi z
  have hdm : d ∈ S.products D := by simpa [S] using hd
  have hdm' : d ∈ Finset.Icc 1 ⌊D⌋₊ ∧ Squarefree d ∧ d.primeFactors ⊆ S.primes := by
    simpa [S, intervalSieveData, Erdos821.Blueprint.SieveData.products] using hdm
  obtain ⟨hdIcc, hsq, hfactor⟩ := hdm'
  have hdpos : 0 < d := by
    have hd1 := (Finset.mem_Icc.mp hdIcc).1
    omega
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => S.prime p (hfactor hp)
  have hpf : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  let a := ⌈lo⌉₊
  let b := ⌊hi⌋₊
  have ha : 1 ≤ a := by
    have hcast : lo ≤ (a : ℝ) := Nat.le_ceil lo
    exact_mod_cast (le_trans hlo hcast)
  by_cases hab : a ≤ b
  · have hmon : ∀ n, S.monomial d n = (if d ∣ n then (1 : ℝ) else 0) := by
      intro n
      have hiff : (∀ p ∈ d.primeFactors, p ∣ n) ↔ d ∣ n := by
        have hprod := primeProduct_dvd_iff (s := d.primeFactors) (n := n) hprime
        rw [hpf] at hprod
        exact hprod.symm
      have hAllIff : (∀ p ∈ d.primeFactors, S.bad p n) ↔ d ∣ n := by
        simpa [intervalSieveData, S] using hiff
      unfold Erdos821.Blueprint.SieveData.monomial
      by_cases hdvd : d ∣ n
      · have hall := hAllIff.mpr hdvd
        rw [if_pos hall, if_pos hdvd]
      · have hnot : ¬ (∀ p ∈ d.primeFactors, S.bad p n) := by
          intro hall
          exact hdvd (hAllIff.mp hall)
        rw [if_neg hnot, if_neg hdvd]
    have hcount :
        (∑ n ∈ S.objects, S.weight n * S.monomial d n) =
          ((Finset.Icc a b).filter (fun n => d ∣ n)).card := by
      calc
        (∑ n ∈ S.objects, S.weight n * S.monomial d n)
            = ∑ n ∈ Finset.Icc a b, if d ∣ n then (1 : ℝ) else 0 := by
                apply Finset.sum_congr rfl
                intro n hn
                change 1 * S.monomial d n = _
                rw [hmon n]
                simp
        _ = ((Finset.Icc a b).filter (fun n => d ∣ n)).card := by
              rw [← Finset.sum_filter]
              simp
    have hcastProd : ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) =
        ∏ p ∈ d.primeFactors, (p : ℝ) := Nat.cast_prod _ _
    have hgd : S.g d = 1 / (d : ℝ) := by
      change (∏ p ∈ d.primeFactors, 1 / (p : ℝ)) = 1 / (d : ℝ)
      calc
        ∏ p ∈ d.primeFactors, 1 / (p : ℝ)
            = (∏ p ∈ d.primeFactors, (p : ℝ))⁻¹ := by
                simp only [one_div]
                exact Finset.prod_inv_distrib (s := d.primeFactors) (fun p : ℕ => (p : ℝ))
        _ = (d : ℝ)⁻¹ := by rw [← hcastProd, hpf]
        _ = 1 / (d : ℝ) := by rw [one_div]
    have hX : S.X = ((Finset.Icc a b).card : ℝ) := rfl
    have hcountErr := interval_multiples_count_bound a b d ha hab hdpos
    unfold Erdos821.Blueprint.SieveData.remainder
    rw [hcount, hX, hgd]
    have hdiv : ((Finset.Icc a b).card : ℝ) * (1 / (d : ℝ)) =
        ((Finset.Icc a b).card : ℝ) / (d : ℝ) := by ring
    rw [hdiv]
    exact hcountErr
  · have hEmpty : Finset.Icc a b = ∅ := by
      exact Finset.Icc_eq_empty hab
    have hObjects : S.objects = ∅ := by
      change Finset.Icc a b = ∅
      exact hEmpty
    have hX : S.X = 0 := by
      change ((Finset.Icc a b).card : ℝ) = 0
      rw [hEmpty]
      simp
    unfold Erdos821.Blueprint.SieveData.remainder
    rw [hObjects, hX]
    change |(0 : ℝ) - 0 * S.g d| ≤ 1
    norm_num

theorem intervalSieveData_remainderSum_le (lo hi z D : ℝ)
    (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) (hD : 1 ≤ D) :
    (intervalSieveData lo hi z).remainderSum D ≤ D := by
  let S := intervalSieveData lo hi z
  have hterm : ∀ d ∈ S.products D, |S.remainder d| ≤ 1 := by
    intro d hd
    exact intervalSieveData_remainder_abs_le lo hi z D hlo hlohi hd
  have hcard : (S.products D).card ≤ ⌊D⌋₊ := by
    calc
      (S.products D).card ≤ (Finset.Icc 1 ⌊D⌋₊).card :=
        Finset.card_mono (Finset.filter_subset _ _)
      _ = ⌊D⌋₊ := by rw [Nat.card_Icc]; omega
  unfold Erdos821.Blueprint.SieveData.remainderSum
  calc
    (∑ d ∈ S.products D, |S.remainder d|)
        ≤ ∑ _d ∈ S.products D, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro d hd
            exact hterm d hd
    _ = (S.products D).card := by simp
    _ ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ D := Nat.floor_le (by linarith)

theorem intervalSieveData_X_le_span_add_one (lo hi z : ℝ)
    (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) :
    (intervalSieveData lo hi z).X ≤ hi - lo + 1 := by
  let a := ⌈lo⌉₊
  let b := ⌊hi⌋₊
  have hceilLe : a ≤ b + 1 := by
    calc
      a ≤ ⌈hi⌉₊ := Nat.ceil_le_ceil hlohi
      _ ≤ b + 1 := Nat.ceil_le_floor_add_one hi
  have hcard : (Finset.Icc a b).card = b + 1 - a := Nat.card_Icc a b
  have hX : (intervalSieveData lo hi z).X = (b : ℝ) + 1 - (a : ℝ) := by
    change ((Finset.Icc a b).card : ℝ) = _
    rw [hcard, Nat.cast_sub hceilLe]
    push_cast
    ring
  have hceil : lo ≤ (a : ℝ) := Nat.le_ceil lo
  have hfloor : (b : ℝ) ≤ hi := Nat.floor_le (by linarith)
  rw [hX]
  nlinarith

theorem roughLambda_interval_overcount_bound
    (hc : Erdos821.Blueprint.ClassicalInputs) :
    ∃ K : ℝ, 0 < K ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → Even h →
      ∀ z : ℝ, ∀ hz : 2 ≤ z, ∀ hz1 : 1 < z, ∀ lo hi : ℝ, 1 ≤ lo → lo ≤ hi →
        (∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
          ((∑ d ∈ n.divisors, roughLambda z hz1 h d) -
            (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0))) ≤
          K * ((hi - lo) * Real.exp (-((h : ℝ))) + z ^ (4 * h + 2 : ℕ)) := by
  obtain ⟨C, hC, hdbAll⟩ := intervalSieveData_densityBounds hc
  obtain ⟨h₀N, h₀, hh₀, hcorrBound⟩ :=
    Erdos821.PrelimLemmas.exists_corr_error_bound (1 / 2) C (by norm_num) hC.le
  refine ⟨h₀ + 2, ?_⟩
  constructor
  · linarith
  · refine ⟨h₀N, ?_⟩
    intro h hh he z hz hz1 lo hi hlo hlohi
    let S := intervalSieveData lo hi z
    let N := roughBlockCount z hz1
    let J := Finset.range N
    let B := fun j => Erdos821.PrelimLemmas.Block ℕ S z j
    let e := fun j => (j + 1) * h
    let D : ℝ := z ^ (4 * h + 2 : ℕ)
    have hJ : Erdos821.PrelimLemmas.Zscale z N < 2 := roughBlockCount_spec hz1
    have hdb : S.densityBounds z (1 / 2) C := hdbAll lo hi z hz
    have hD1 : 1 ≤ D := by
      dsimp [D]
      exact one_le_pow₀ (by linarith [hz])
    have hRsum := intervalSieveData_remainderSum_le lo hi z D hlo hlohi hD1
    have hXle := intervalSieveData_X_le_span_add_one lo hi z hlo hlohi
    have hsumB : ∀ j ∈ J, ∑ p ∈ B j, S.density p ≤ C := by
      intro j hj
      exact Erdos821.PrelimLemmas.Block_mass_le ℕ S z (1 / 2) C hdb j
    have hgB : ∀ j ∈ J, ∀ p ∈ B j,
        0 ≤ S.density p ∧ S.density p ≤ 1 - (1 / 2 : ℝ) := by
      intro j hj p hp
      have hpS := Erdos821.PrelimLemmas.Block_subset ℕ S z j hp
      rcases hdb.2.2.1 p hpS with ⟨_, hnonneg, hupper⟩
      exact ⟨hnonneg, hupper⟩
    have hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
      intro j₁ hj₁ j₂ hj₂ hne
      exact Erdos821.PrelimLemmas.Block_disjoint ℕ S z hz1 hne
    have hcorr := hcorrBound h N hh he B S.density hgB hsumB
    have hAj0 : ∀ j ∈ J,
        0 ≤ Erdos821.PrelimLemmas.blockExpA (B j) S.density := by
      intro j hj
      unfold Erdos821.PrelimLemmas.blockExpA
      apply Finset.prod_nonneg
      intro p hp
      have hpS := Erdos821.PrelimLemmas.Block_subset ℕ S z j hp
      have hden := hdb.2.2.1 p hpS
      linarith [hden.2.1, hden.2.2]
    have hAj1 : ∀ j ∈ J,
        Erdos821.PrelimLemmas.blockExpA (B j) S.density ≤ 1 := by
      intro j hj
      unfold Erdos821.PrelimLemmas.blockExpA
      apply Finset.prod_le_one₀
      · intro p hp
        have hpS := Erdos821.PrelimLemmas.Block_subset ℕ S z j hp
        have hden := hdb.2.2.1 p hpS
        linarith [hden.2.1, hden.2.2]
      · intro p hp
        have hpS := Erdos821.PrelimLemmas.Block_subset ℕ S z j hp
        exact sub_le_self _ (hdb.2.2.1 p hpS).2.1
    have hAprod : (∏ j ∈ J, Erdos821.PrelimLemmas.blockExpA (B j) S.density) ≤ 1 := by
      apply Finset.prod_le_one₀
      · exact hAj0
      · exact hAj1
    have hexpNonneg : 0 ≤ Real.exp (-((h : ℝ))) := (Real.exp_pos _).le
    have hCorrSimple : Erdos821.PrelimLemmas.corrExp N B S.density h ≤
        h₀ * Real.exp (-((h : ℝ))) := by
      calc Erdos821.PrelimLemmas.corrExp N B S.density h
          ≤ h₀ * Real.exp (-((h : ℝ))) *
              ∏ j ∈ J, Erdos821.PrelimLemmas.blockExpA (B j) S.density := hcorr
        _ = (h₀ * Real.exp (-((h : ℝ)))) *
              (∏ j ∈ J, Erdos821.PrelimLemmas.blockExpA (B j) S.density) := by rfl
        _ ≤ (h₀ * Real.exp (-((h : ℝ)))) * 1 :=
            mul_le_mul_of_nonneg_left hAprod (mul_nonneg hh₀.le hexpNonneg)
        _ = h₀ * Real.exp (-((h : ℝ))) := by ring
    have hUupper := sum_Uval_le_main_add_remainder ℕ S z hz1 N hJ
      (1 / 2) C hdb h
    have hLower := Erdos821.PrelimLemmas.sifted_ge_main_sub_remainder ℕ S z hz1 N hJ
      (1 / 2) C hdb h he
    have hVexp := Erdos821.PrelimLemmas.weighted_V_eq_corrExp N h B S.density hdisj he
    rw [hVexp] at hLower
    have hroughSifted :
        (∑ n ∈ S.objects,
          (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0)) = S.sifted := by
      unfold Erdos821.Blueprint.SieveData.sifted
      apply Finset.sum_congr rfl
      intro n hn
      have hnIcc : n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ := by
        simpa [S, intervalSieveData] using hn
      have hnpos : 0 < n := by
        have ha : 1 ≤ ⌈lo⌉₊ := by
          have hc : lo ≤ (⌈lo⌉₊ : ℝ) := Nat.le_ceil lo
          exact_mod_cast (le_trans hlo hc)
        have hnlo := (Finset.mem_Icc.mp hnIcc).1
        omega
      have hroughBad : Erdos821.Blueprint.Analytic.rough z n ↔
          ∀ p ∈ S.primes, ¬ S.bad p n := by
        have hroughEmpty := rough_iff_badFinset_empty z hz n hnpos
        have hbadEq : Erdos821.PrelimLemmas.badFinset ℕ S n =
            Erdos821.PrelimLemmas.badFinset ℕ (intervalSieveData 1 1 z) n := by
          ext p
          simp [Erdos821.PrelimLemmas.badFinset, S, intervalSieveData]
        have hroughEmptyS : Erdos821.Blueprint.Analytic.rough z n ↔
            Erdos821.PrelimLemmas.badFinset ℕ S n = ∅ := by
          simpa [hbadEq.symm] using hroughEmpty
        have hfilter : (Erdos821.PrelimLemmas.badFinset ℕ S n = ∅) ↔
            ∀ p ∈ S.primes, ¬ S.bad p n := by
          unfold Erdos821.PrelimLemmas.badFinset
          rw [Finset.filter_eq_empty_iff]
        exact hroughEmptyS.trans hfilter
      by_cases hr : Erdos821.Blueprint.Analytic.rough z n
      · have hno := hroughBad.mp hr
        change (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0) =
          (if ∀ p ∈ S.primes, ¬ S.bad p n then S.weight n else 0)
        rw [if_pos hr, if_pos hno]
        simp [S, intervalSieveData]
      · have hno : ¬ ∀ p ∈ S.primes, ¬ S.bad p n := fun hno => hr (hroughBad.mpr hno)
        change (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0) =
          (if ∀ p ∈ S.primes, ¬ S.bad p n then S.weight n else 0)
        rw [if_neg hr, if_neg hno]
    have hLambdaTotal :
        (∑ n ∈ S.objects, ∑ d ∈ n.divisors, roughLambda z hz1 h d) =
          ∑ n ∈ S.objects, S.weight n * Prelim.BlockSieve.Uval J B e
            (Erdos821.PrelimLemmas.badFinset ℕ S n) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnIcc : n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ := by
        simpa [S, intervalSieveData] using hn
      have ha : 1 ≤ ⌈lo⌉₊ := by
        have hc : lo ≤ (⌈lo⌉₊ : ℝ) := Nat.le_ceil lo
        exact_mod_cast (le_trans hlo hc)
      have hnpos : 0 < n := by
        have hnle := (Finset.mem_Icc.mp hnIcc).1
        omega
      simpa [S, intervalSieveData, J, N, B, e, roughBlockIndex] using
        (roughLambda_divisor_sum_eq_Uval lo hi z hz1 (1 / 2) C hdb h n hnpos)
    have hOverEq :
        (∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
          ((∑ d ∈ n.divisors, roughLambda z hz1 h d) -
            (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0))) =
          (∑ n ∈ S.objects, S.weight n * Prelim.BlockSieve.Uval J B e
            (Erdos821.PrelimLemmas.badFinset ℕ S n)) - S.sifted := by
      change (∑ n ∈ S.objects,
        ((∑ d ∈ n.divisors, roughLambda z hz1 h d) -
          (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0))) = _
      rw [Finset.sum_sub_distrib, hLambdaTotal, hroughSifted]
    have hDiff :
        (∑ n ∈ S.objects, S.weight n * Prelim.BlockSieve.Uval J B e
          (Erdos821.PrelimLemmas.badFinset ℕ S n)) - S.sifted ≤
            S.X * Erdos821.PrelimLemmas.corrExp N B S.density h +
              2 * S.remainderSum D := by
      nlinarith [hUupper, hLower]
    have hDrem := intervalSieveData_remainderSum_le lo hi z D hlo hlohi hD1
    have hXle := intervalSieveData_X_le_span_add_one lo hi z hlo hlohi
    have hexpLeOne : Real.exp (-((h : ℝ))) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      linarith
    have hXnonneg : 0 ≤ S.X := S.X_nonneg
    have hAfterCorr :
        S.X * Erdos821.PrelimLemmas.corrExp N B S.density h + 2 * S.remainderSum D ≤
          (hi - lo) * Real.exp (-((h : ℝ))) * h₀ + (h₀ + 2) * D := by
      calc
        _ ≤ S.X * (h₀ * Real.exp (-((h : ℝ)))) + 2 * D := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left hCorrSimple hXnonneg)
                (mul_le_mul_of_nonneg_left hDrem (by norm_num))
        _ ≤ (hi - lo + 1) * (h₀ * Real.exp (-((h : ℝ)))) + 2 * D := by
              exact add_le_add
                (mul_le_mul_of_nonneg_right hXle (mul_nonneg hh₀.le hexpNonneg))
                le_rfl
        _ = (hi - lo) * Real.exp (-((h : ℝ))) * h₀ +
              h₀ * Real.exp (-((h : ℝ))) + 2 * D := by ring
        _ ≤ (hi - lo) * Real.exp (-((h : ℝ))) * h₀ + h₀ * D + 2 * D := by
              have hexpD : Real.exp (-((h : ℝ))) ≤ D := le_trans hexpLeOne hD1
              have hmul := mul_le_mul_of_nonneg_left hexpD hh₀.le
              nlinarith
        _ = (hi - lo) * Real.exp (-((h : ℝ))) * h₀ + (h₀ + 2) * D := by ring
    have hlength_nonneg : 0 ≤ hi - lo := sub_nonneg.mpr hlohi
    calc
      (∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
          ((∑ d ∈ n.divisors, roughLambda z hz1 h d) -
            (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0)))
          = (∑ n ∈ S.objects, S.weight n * Prelim.BlockSieve.Uval J B e
              (Erdos821.PrelimLemmas.badFinset ℕ S n)) - S.sifted := hOverEq
      _ ≤ S.X * Erdos821.PrelimLemmas.corrExp N B S.density h +
            2 * S.remainderSum D := hDiff
      _ ≤ (hi - lo) * Real.exp (-((h : ℝ))) * h₀ + (h₀ + 2) * D := hAfterCorr
      _ ≤ (h₀ + 2) * ((hi - lo) * Real.exp (-((h : ℝ)) ) + D) := by
            nlinarith [hlength_nonneg, hexpNonneg]

end Erdos821.P2Rough

namespace Erdos821.Blueprint

open Erdos821.P2Rough

theorem roughPolynomial_proof (hc : ClassicalInputs) : RoughPolynomial := by
  obtain ⟨Kharm, hKharm, hprimeProduct⟩ := primeProductHarmonicBound hc
  obtain ⟨Kover, hKover, h₀, hover⟩ := roughLambda_interval_overcount_bound hc
  let K : ℝ := Kharm + Kover + 1
  have hK : 0 < K := by
    dsimp [K]
    linarith
  refine ⟨K, hK, h₀, ?_⟩
  intro h hh he z hz
  have hz1 : 1 < z := by linarith
  refine ⟨fun d => roughLambda z hz1 h d, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    exact roughLambda_abs_le z hz1 h d
  · intro d hd
    exact roughLambda_support (z := z) (hz := hz1) (h := h) hd
  · intro n hn
    exact roughLambda_pointwise hc z hz h he n hn
  · have hrecip := roughLambda_reciprocal_sum_le z hz1 h
    have hprod := hprimeProduct z hz
    have hlog : 0 ≤ Real.log (2 * z) := by
      apply le_of_lt
      apply Real.log_pos
      nlinarith
    calc
      (∑ d ∈ Finset.Icc 1 ⌊z ^ (4 * h + 2)⌋₊,
        |roughLambda z hz1 h d| / d)
          ≤ ∏ p ∈ Erdos821.Blueprint.primesUpTo z, (1 + 1 / (p : ℝ)) := hrecip
      _ ≤ Kharm * Real.log (2 * z) := hprod
      _ ≤ K * Real.log (2 * z) := by
          apply mul_le_mul_of_nonneg_right _ hlog
          dsimp [K]
          linarith
  · intro lo hi hlo hlohi
    have hbound := hover h hh he z hz hz1 lo hi hlo hlohi
    have hfactor : 0 ≤ (hi - lo) * Real.exp (-((h : ℝ))) + z ^ (4 * h + 2 : ℕ) := by
      positivity
    calc
      (∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
        ((∑ d ∈ n.divisors, roughLambda z hz1 h d) -
          (if Erdos821.Blueprint.Analytic.rough z n then (1 : ℝ) else 0)))
          ≤ (Kover) * ((hi - lo) * Real.exp (-((h : ℝ))) + z ^ (4 * h + 2 : ℕ)) := hbound
      _ ≤ K * ((hi - lo) * Real.exp (-((h : ℝ))) + z ^ (4 * h + 2 : ℕ)) := by
          apply mul_le_mul_of_nonneg_right _ hfactor
          dsimp [K]
          linarith

example (hc : ClassicalInputs) : RoughPolynomial := roughPolynomial_proof hc


end Erdos821.Blueprint

end
end

-- Source module Erdos821.Prelim.SieveInputsProof
section
namespace Erdos821.Blueprint

/-- P2 boundary, assembled from the block and rough-polynomial certificates. -/
theorem sieve_inputs_proof (hc : ClassicalInputs) : SieveInputs :=
  ⟨PrelimLemmas.blockSieve_proof, roughPolynomial_proof hc⟩

example : Erdos821.Blueprint.sieve_inputs_statement := @sieve_inputs_proof

end Erdos821.Blueprint

end

-- Source module Erdos821.S56.FrequencyBound
section
noncomputable section
open Filter
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem slot_frequency_bound (n : ℕ) (s xi : Fin n → ℝ) (delta : Fin n → Bool)
    (A smin : ℝ) (hA : 0 ≤ A) (hsmin : 0 < smin)
    (hs : ∀ i, smin ≤ s i) (hxi : ∀ i, |xi i| ≤ A) (t : Fin n) :
    |Erdos821.S56.slotFrequency s xi delta t| ≤ ((n : ℝ) + 1) * (A / smin) := by
  classical
  have hratio (i : Fin n) : |xi i / s i| ≤ A / smin := by
    have hsi : 0 < s i := hsmin.trans_le (hs i)
    rw [abs_div, abs_of_pos hsi]
    exact (div_le_div_of_nonneg_right (hxi i) hsi.le).trans
      (div_le_div_of_nonneg_left hA hsmin (hs i))
  have hAn : 0 ≤ A / smin := div_nonneg hA hsmin.le
  let q := Finset.univ.filter (fun i : Fin n => t.val < i.val)
  have hsum : |∑ i ∈ q, xi i / s i| ≤ (n : ℝ) * (A / smin) := by
    have hcard : (q.card : ℝ) ≤ n := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp : (Finset.univ : Finset (Fin n)).card ≤ n))
    calc
      _ ≤ ∑ i ∈ q, |xi i / s i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ q, A / smin := Finset.sum_le_sum (fun i _ => hratio i)
      _ = q.card * (A / smin) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hAn
  by_cases hd : delta t = true
  · simp only [Erdos821.S56.slotFrequency, hd, ↓reduceIte, one_mul]
    calc
      _ ≤ |-xi t / s t| + |∑ i ∈ q, xi i / s i| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (-xi t / s t) (∑ i ∈ q, xi i / s i)
      _ ≤ A / smin + (n : ℝ) * (A / smin) := by
        exact add_le_add (by simpa only [neg_div, abs_neg] using hratio t) hsum
      _ = _ := by ring
  · simp only [Erdos821.S56.slotFrequency, hd, Bool.false_eq_true, ↓reduceIte,
      zero_mul, sub_zero, neg_div, abs_neg]
    exact (hratio t).trans (by
      have hn := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hAn
      nlinarith)

theorem eventually_processed_count_le_L (D : BandData) (hD : D.Valid) :
    ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ, ((pureIndices D x jstar).card : ℝ) ≤ L x := by
  obtain ⟨C, hC, hc⟩ := processed_card_bound D hD
  filter_upwards [hc, loglog_le_small_log 2 C (by norm_num) hC.le] with x hx hT
  intro jstar
  exact (hx jstar).trans (by simpa using hT)

/-- A fixed polynomial frequency bound suffices for the endpoint interface.
It is weaker than the paper's O(L/T), and avoids any new dependence on K₀. -/
theorem slot_frequencies_polylog (D : BandData) (hD : D.Valid) :
    ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ, ∀ xi : ProcessedIndex D x jstar → ℝ,
      (∀ i, |xi i| ≤ L x) → ∀ delta : ProcessedIndex D x jstar → Bool,
        ∀ t, |2 * Real.pi * Erdos821.S56.slotFrequency (processedScale D x jstar) xi delta t| ≤
          L x ^ (4 : ℕ) := by
  have hdata := hD
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, hcmin, hcmax, hevent⟩ := hdata
  have hlarge := tendsto_L.eventually (eventually_ge_atTop (max (max 1 (2 / cmin)) (2 * Real.pi)))
  filter_upwards [hevent, eventually_processed_count_le_L D hD, hlarge,
    tendsto_T.eventually (eventually_ge_atTop 1)] with x hx hn hL hT1
  have hL1 : 1 ≤ L x := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLp : 0 < L x := zero_lt_one.trans_le hL1
  intro jstar xi hxi delta t
  have hs (i : ProcessedIndex D x jstar) : cmin ≤ processedScale D x jstar i := by
    have hscale := scale_antitone D hD x hLp (processedSlot D x jstar i).1.val (D.last x)
      (Nat.le_of_lt_succ (processedSlot D x jstar i).1.isLt)
    have hterm := hx.2.1
    dsimp [processedScale]
    nlinarith
  have hb := slot_frequency_bound _ (processedScale D x jstar) xi delta (L x) cmin hLp.le hcmin hs hxi t
  have hcount := hn jstar
  have hminL : 2 / cmin ≤ L x := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hpiL : 2 * Real.pi ≤ L x := (le_max_right _ _).trans hL
  have hcube : |Erdos821.S56.slotFrequency (processedScale D x jstar) xi delta t| ≤ L x ^ 3 := by
    have hnum : (2 : ℝ) ≤ cmin * L x := by
      simpa only [mul_comm] using (div_le_iff₀ hcmin).mp hminL
    have hden : ((pureIndices D x jstar).card : ℝ) + 1 ≤ 2 * L x := by linarith
    apply hb.trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hcmin).mpr
    have hnum3 := mul_le_mul_of_nonneg_right hnum (sq_nonneg (L x))
    have hden2 := mul_le_mul_of_nonneg_right hden hLp.le
    nlinarith
  rw [abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
  exact (mul_le_mul_of_nonneg_left hcube (by positivity)).trans (by
    have h := mul_le_mul_of_nonneg_right hpiL (pow_nonneg hLp.le 3)
    simpa [pow_succ, mul_comm] using h)


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.BranchTruncation
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def truncatedTransition (a : Bool → ℝ → ℂ) (b : Bool) (R t : ℝ) : ℂ :=
  ∫ xi in {xi : ℝ | ‖xi‖ ≤ R}, a b xi * e (xi*t)

def truncatedBranch (n : ℕ) (a : Bool → ℝ → ℂ) (R target : ℝ)
    (v s : Fin n → ℝ) (delta : Fin n → Bool) : ℂ :=
  ∏ i, truncatedTransition a (delta i) R
    ((Erdos821.S56.residual target v delta i.val-v i)/s i)

theorem truncated_branch_error (n k : ℕ) (radius R target M Mk : ℝ)
    (v s : Fin n → ℝ) (a : Bool → ℝ → ℂ)
    (ha : ∀ b, Integrable (a b))
    (hrep : ∀ b t, (transition radius b t : ℂ) = ∫ xi, a b xi*e (xi*t))
    (hm : ∀ b, Integrable (fun xi => ‖xi‖^k*‖a b xi‖))
    (hM : 1 ≤ M) (hMk : 0 ≤ Mk) (hR : 0 < R)
    (hmass : ∀ b, (∫ xi, ‖a b xi‖) ≤ M)
    (hmoment : ∀ b, (∫ xi, ‖xi‖^k*‖a b xi‖) ≤ Mk) :
    (∑ delta : Fin n → Bool,
      ‖(clippedBranchMass n target v s radius delta : ℂ)-truncatedBranch n a R target v s delta‖) ≤
      (n:ℝ)*(R^k)⁻¹*Mk*(2*M)^n := by
  have herror (delta : Fin n → Bool) :
      ‖(clippedBranchMass n target v s radius delta : ℂ)-truncatedBranch n a R target v s delta‖ ≤
        (n:ℝ)*((R^k)⁻¹*Mk)*M^n := by
    simp only [clippedBranchMass, Complex.ofReal_prod, truncatedBranch]
    apply (product_error_bound Finset.univ _ _ M ((R^k)⁻¹*Mk) hM (by positivity) ?_ ?_ ?_).trans_eq
      (by simp)
    · intro i _
      obtain ⟨h0, h1⟩ := transition_bounds radius
        ((Erdos821.S56.residual target v delta i.val-v i)/s i) (delta i)
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] using h1.trans hM
    · intro i _
      exact (fourier_truncated_norm_le_mass (a (delta i)) (ha _) R _).trans (hmass _)
    · intro i _
      exact (fixed_fourier_truncation (fun t => (transition radius (delta i) t : ℂ))
        (a (delta i)) (ha _) (hrep _) k (hm _) R hR _).trans
          (mul_le_mul_of_nonneg_left (hmoment _) (by positivity))
  calc
    _ ≤ ∑ _delta : Fin n → Bool, (n:ℝ)*((R^k)⁻¹*Mk)*M^n :=
      Finset.sum_le_sum (fun delta _ => herror delta)
    _ = _ := by simp [Fintype.card_fun, mul_pow]; ring

/-- The tensor cutoff error is smaller than every fixed log power, summed
over all allocation patterns before Cauchy and uniformly in all arguments. -/
theorem branch_truncation_polylog (D : BandData) (hD : D.Valid) (radius : ℝ)
    (a : Bool → ℝ → ℂ) (ha : ∀ b, Integrable (a b))
    (hrep : ∀ b t, (transition radius b t : ℂ) = ∫ xi, a b xi*e (xi*t))
    (hm : ∀ b k, Integrable (fun xi => ‖xi‖^k*‖a b xi‖))
    (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ,
      ∀ target : ℝ, ∀ v s : ProcessedIndex D x jstar → ℝ,
        (∑ delta : ProcessedIndex D x jstar → Bool,
          ‖(clippedBranchMass (pureIndices D x jstar).card target v s radius delta : ℂ)-
            truncatedBranch (pureIndices D x jstar).card a (L x) target v s delta‖) ≤ K*L x^(-A) := by
  let M := max 1 (max (∫ xi, ‖a false xi‖) (∫ xi, ‖a true xi‖))
  have hM : 1 ≤ M := le_max_left _ _
  have hmass : ∀ b, (∫ xi, ‖a b xi‖) ≤ M := by
    intro b
    cases b
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cc, hCc, hc⟩ := processed_card_bound D hD
  let Q := Cc*Real.log (2*M)
  obtain ⟨k, hk⟩ := exists_nat_gt (A+Q+1)
  let Mk := max (∫ xi, ‖xi‖^k*‖a false xi‖) (∫ xi, ‖xi‖^k*‖a true xi‖)+1
  have hMk : 0 < Mk := by
    have hh : 0 ≤ ∫ xi, ‖xi‖^k*‖a false xi‖ := integral_nonneg (fun _ => by positivity)
    exact add_pos_of_nonneg_of_pos (hh.trans (le_max_left _ _)) zero_lt_one
  have hmoment : ∀ b, (∫ xi, ‖xi‖^k*‖a b xi‖) ≤ Mk := by
    intro b
    cases b
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨Mk, hMk, ?_⟩
  filter_upwards [hc, eventually_processed_count_le_L D hD,
    tendsto_L.eventually (eventually_ge_atTop 1)] with x hc hn hL
  intro jstar target v s
  have hLp : 0 < L x := zero_lt_one.trans_le hL
  have hMp : 0 ≤ M := zero_le_one.trans hM
  have hpow := polylog_of_loglog_count x Cc (2*M) (pureIndices D x jstar).card
    hLp (by linarith) (hc jstar)
  have hp0 : 0 ≤ (L x^k)⁻¹*Mk := by positivity
  have hfirst := mul_le_mul_of_nonneg_right (hn jstar) hp0
  have hboth := mul_le_mul hfirst hpow (pow_nonneg (by linarith : 0 ≤ 2*M) _) (by positivity)
  have hid : L x*((L x^k)⁻¹*Mk)*L x^Q = Mk*L x^(1-(k:ℝ)+Q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hLp.le]
    rw [show 1-(k:ℝ)+Q = -(k:ℝ)+1+Q by ring,
      Real.rpow_add hLp, Real.rpow_add hLp, Real.rpow_one]
    ring
  have hfinal := Real.rpow_le_rpow_of_exponent_le hL (by linarith : 1-(k:ℝ)+Q ≤ -A)
  calc
    _ ≤ (pureIndices D x jstar).card*(L x^k)⁻¹*Mk*(2*M)^(pureIndices D x jstar).card :=
      truncated_branch_error _ k radius (L x) target M Mk v s a ha hrep
        (fun b => hm b k) hM hMk.le hLp hmass hmoment
    _ ≤ L x*((L x^k)⁻¹*Mk)*L x^Q := by simpa only [mul_assoc, Q] using hboth
    _ = Mk*L x^(1-(k:ℝ)+Q) := hid
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinal hMk.le


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.DiagonalFibers
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core

/-- Summing allowable e uses at most tau(u) divisors; no size of E enters. -/
theorem diagonal_fiber_bound (u : ℕ) (hu : 0 < u) (s : Finset ℕ)
    (ah : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hh : ∀ h : ℕ, 0 < h → ‖ah h‖ ≤ M * (h.divisors.card : ℝ)) :
    (∑ e ∈ s, if 0 < e ∧ 2 * e ∣ u then ‖ah (u / (2 * e))‖ ^ 2 else 0) ≤
      M ^ 2 * (u.divisors.card : ℝ) ^ 3 := by
  have hstep (e : ℕ) :
      (if 0 < e ∧ 2 * e ∣ u then ‖ah (u / (2 * e))‖ ^ 2 else 0) ≤
        if e ∈ u.divisors then M ^ 2 * (u.divisors.card : ℝ) ^ 2 else 0 := by
    by_cases he : 0 < e ∧ 2 * e ∣ u
    · have hmem : e ∈ u.divisors := Nat.mem_divisors.mpr
        ⟨(dvd_mul_left e 2).trans he.2, hu.ne'⟩
      have hq : 0 < u / (2 * e) := Nat.div_pos (Nat.le_of_dvd hu he.2) (by omega)
      have hdiv : u / (2 * e) ∣ u := Nat.div_dvd_of_dvd he.2
      have hcard : ((u / (2 * e)).divisors.card : ℝ) ≤ u.divisors.card := by
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hu.ne' hdiv)
      rw [ite_eq_left he, ite_eq_left hmem]
      have hn := (hh _ hq).trans (mul_le_mul_of_nonneg_left hcard hM)
      calc
        _ ≤ (M * (u.divisors.card : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = _ := by ring
    · rw [ite_eq_right he]
      split_ifs <;> positivity
  calc
    _ ≤ ∑ e ∈ s, if e ∈ u.divisors then M ^ 2 * (u.divisors.card : ℝ) ^ 2 else 0 :=
      Finset.sum_le_sum (fun e _ => hstep e)
    _ = ((s.filter (fun e => e ∈ u.divisors)).card : ℝ) *
        (M ^ 2 * (u.divisors.card : ℝ) ^ 2) := by rw [← Finset.sum_filter]; simp
    _ ≤ (u.divisors.card : ℝ) * (M ^ 2 * (u.divisors.card : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card
        (show s.filter (fun e => e ∈ u.divisors) ⊆ u.divisors from
          fun e he => (Finset.mem_filter.mp he).2)
    _ = _ := by ring

/-- Collecting (m,n) by their product costs exactly its divisor multiplicity. -/
theorem sum_products_le_divisor_sum (s t : Finset ℕ) (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ v, 0 ≤ f v)
    (hsize : ∀ m ∈ s, ∀ n ∈ t, 0 < m * n ∧ m * n ≤ N) :
    (∑ m ∈ s, ∑ n ∈ t, f (m * n)) ≤
      ∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) * f v := by
  let q := s ×ˢ t
  have hmap : ∀ p ∈ q, p.1 * p.2 ∈ Finset.Icc 1 N := by
    intro p hp
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp
    obtain ⟨hpos, hhi⟩ := hsize p.1 hm p.2 hn
    exact Finset.mem_Icc.mpr ⟨hpos, hhi⟩
  have heq := Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
    hmap (fun p => f (p.1 * p.2))
  have hprod : (∑ m ∈ s, ∑ n ∈ t, f (m * n)) = ∑ p ∈ q, f (p.1 * p.2) := by
    simp only [q, Finset.sum_product]
  rw [hprod]
  change (∑ p ∈ q, f (p.1 * p.2)) ≤ _
  rw [← heq]
  apply Finset.sum_le_sum
  intro v hv
  have hvpos : 0 < v := (Finset.mem_Icc.mp hv).1
  have hsub : q.filter (fun p : ℕ × ℕ => p.1 * p.2 = v) ⊆ v.divisorsAntidiagonal := by
    intro p hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hp).2, hvpos.ne'⟩
  have hc : ((q.filter (fun p : ℕ × ℕ => p.1 * p.2 = v)).card : ℝ) ≤ v.divisors.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_divisors_antidiagonal v)
  calc
    _ = ∑ _p ∈ q.filter (fun p : ℕ × ℕ => p.1 * p.2 = v), f v := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ = ((q.filter (fun p : ℕ × ℕ => p.1 * p.2 = v)).card : ℝ) * f v := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (hf v)


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.DiagonalMoments
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem shifted_divisor_moment_le (N k : ℕ) (hk : 0 < k) :
    (∑ v ∈ Finset.Icc 1 N, (((v - 1).divisors.card : ℝ) ^ k)) ≤
      ∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) ^ k := by
  let s := (Finset.Icc 1 N).filter (fun v => 1 < v)
  have heq : (∑ v ∈ Finset.Icc 1 N, (((v - 1).divisors.card : ℝ) ^ k)) =
      ∑ v ∈ s, (((v - 1).divisors.card : ℝ) ^ k) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : 1 < v
    · rw [ite_eq_left h]
    · have hv1 : v = 1 := by obtain ⟨hvlo, hvhi⟩ := Finset.mem_Icc.mp hv; omega
      subst v
      simp [hk.ne']
  have hinj : Set.InjOn (fun v : ℕ => v - 1) s := by
    intro v hv w hw h
    have hv1 := (Finset.mem_filter.mp hv).2
    have hw1 := (Finset.mem_filter.mp hw).2
    dsimp only at h
    omega
  have hsub : s.image (fun v => v - 1) ⊆ Finset.Icc 1 N := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hvN, hv1⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvlo, hvhi⟩ := Finset.mem_Icc.mp hvN
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [heq]
  calc
    _ = ∑ w ∈ s.image (fun v => v - 1), (w.divisors.card : ℝ) ^ k := by
      rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => by positivity)

theorem divisor_product_moment_le (N : ℕ) :
    (∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) * ((v - 1).divisors.card : ℝ) ^ 3) ≤
      (∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) ^ 2) +
        ∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) ^ 6 := by
  calc
    _ ≤ ∑ v ∈ Finset.Icc 1 N,
        ((v.divisors.card : ℝ) ^ 2 + ((v - 1).divisors.card : ℝ) ^ 6) := by
      apply Finset.sum_le_sum
      intro v _
      nlinarith [sq_nonneg ((v.divisors.card : ℝ) - ((v - 1).divisors.card : ℝ) ^ 3),
        sq_nonneg (v.divisors.card : ℝ), sq_nonneg (((v - 1).divisors.card : ℝ) ^ 3)]
    _ = (∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) ^ 2) +
        ∑ v ∈ Finset.Icc 1 N, ((v - 1).divisors.card : ℝ) ^ 6 := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (shifted_divisor_moment_le N 6 (by norm_num))

/-- The ordinary divisor moments give the diagonal's shifted product bound.
Its exponent is fixed before E and the splitting precision K₀. -/
theorem divisor_shifted_polylog (hc : ClassicalInputs) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      (∑ v ∈ Finset.Icc 1 ⌊64 * x⌋₊,
        (v.divisors.card : ℝ) * ((v - 1).divisors.card : ℝ) ^ 3) ≤ K * x * L x ^ C := by
  obtain ⟨A2, K2, hK2, hm2⟩ := hc.divisors 2
  obtain ⟨A6, K6, hK6, hm6⟩ := hc.divisors 6
  let M2 := Erdos821.P6Sq.momentLogFactor A2
  let M6 := Erdos821.P6Sq.momentLogFactor A6
  let C := max (max A2 0) (max A6 0) + 1
  let K := 64 * (K2 * M2 + K6 * M6)
  have hM2 : 0 < M2 := by dsimp [M2, Erdos821.P6Sq.momentLogFactor]; positivity
  have hM6 : 0 < M6 := by dsimp [M6, Erdos821.P6Sq.momentLogFactor]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨C, K, hC, hK, ?_⟩
  filter_upwards [eventually_ge_atTop 64, tendsto_L.eventually (eventually_ge_atTop 3)] with x hx hL
  have hxpos : 0 < x := by linarith
  have hY : 1 ≤ 64 * x := by linarith
  have hYx : 64 * x ≤ x ^ (2 : ℕ) := by nlinarith
  have hl2 := Erdos821.P6Sq.logMoment_majorant x (64 * x) A2 (by linarith) hL hY hYx
  have hl6 := Erdos821.P6Sq.logMoment_majorant x (64 * x) A6 (by linarith) hL hY hYx
  have hC2 : max A2 0 ≤ C := by dsimp [C]; linarith [le_max_left (max A2 0) (max A6 0)]
  have hC6 : max A6 0 ≤ C := by dsimp [C]; linarith [le_max_right (max A2 0) (max A6 0)]
  have hp2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L x) hC2
  have hp6 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L x) hC6
  have h2 : (∑ v ∈ Finset.Icc 1 ⌊64 * x⌋₊, (v.divisors.card : ℝ) ^ 2) ≤
      K2 * (64 * x) * (M2 * L x ^ C) :=
    (hm2 _ hY).2.trans (mul_le_mul_of_nonneg_left
      (hl2.trans (mul_le_mul_of_nonneg_left hp2 hM2.le)) (by positivity))
  have h6 : (∑ v ∈ Finset.Icc 1 ⌊64 * x⌋₊, (v.divisors.card : ℝ) ^ 6) ≤
      K6 * (64 * x) * (M6 * L x ^ C) :=
    (hm6 _ hY).2.trans (mul_le_mul_of_nonneg_left
      (hl6.trans (mul_le_mul_of_nonneg_left hp6 hM6.le)) (by positivity))
  calc
    _ ≤ _ := divisor_product_moment_le _
    _ ≤ K2 * (64 * x) * (M2 * L x ^ C) + K6 * (64 * x) * (M6 * L x ^ C) := add_le_add h2 h6
    _ = _ := by dsimp [K]; ring


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.AbsoluteMass
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def divisorPairMass (U V : ℝ) : ℝ :=
  ∑ m ∈ dyad U, ∑ n ∈ dyad V,
    if Odd (m*n) ∧ 1 < m*n then (((m*n-1)/2).divisors.card : ℝ) else 0

/-- The absolute mass needed for Fourier errors costs only ordinary divisor
moments. The odd-product gate ensures that every shifted argument is positive. -/
theorem divisor_pair_mass_bound (x U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U*V ≤ 8*x) :
    divisorPairMass U V ≤ ∑ v ∈ Finset.Icc 1 ⌊64*x⌋₊,
      (v.divisors.card : ℝ)*((v-1).divisors.card : ℝ)^3 := by
  have hpoint (m n : ℕ) :
      (if Odd (m*n) ∧ 1 < m*n then (((m*n-1)/2).divisors.card : ℝ) else 0) ≤
        ((m*n-1).divisors.card : ℝ)^3 := by
    split_ifs with h
    · have hv : 0 < m*n-1 := by omega
      obtain ⟨k, hk⟩ := h.1
      have h2 : 2 ∣ m*n-1 := ⟨k, by omega⟩
      have hd := Nat.div_dvd_of_dvd h2
      have hcard : (((m*n-1)/2).divisors.card : ℝ) ≤ (m*n-1).divisors.card := by
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hv.ne' hd)
      have hnonempty := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hv.ne'⟩
      have hc1 : (1:ℝ) ≤ (m*n-1).divisors.card := by exact_mod_cast hnonempty
      apply hcard.trans
      nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg ((m*n-1).divisors.card : ℝ)),
        mul_nonneg (by linarith : (0:ℝ) ≤ (m*n-1).divisors.card) (sub_nonneg.mpr hc1)]
    · positivity
  have hsize : ∀ m ∈ dyad U, ∀ n ∈ dyad V, 0 < m*n ∧ m*n ≤ ⌊64*x⌋₊ := by
    intro m hm n hn
    have hmlo := Nat.ceil_le.mp (Finset.mem_Ico.mp hm).1
    have hnlo := Nat.ceil_le.mp (Finset.mem_Ico.mp hn).1
    have hmhi := Nat.lt_ceil.mp (Finset.mem_Ico.mp hm).2
    have hnhi := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
    have hmpos : 0 < m := by exact_mod_cast (zero_lt_one.trans_le (hU.trans hmlo))
    have hnpos : 0 < n := by exact_mod_cast (zero_lt_one.trans_le (hV.trans hnlo))
    refine ⟨mul_pos hmpos hnpos, Nat.le_floor ?_⟩
    push_cast
    have hp := mul_le_mul hmhi.le hnhi.le (Nat.cast_nonneg n : (0:ℝ) ≤ n) (by linarith : 0 ≤ 2*U)
    nlinarith
  calc
    _ ≤ ∑ m ∈ dyad U, ∑ n ∈ dyad V, ((m*n-1).divisors.card : ℝ)^3 :=
      Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => hpoint m n))
    _ ≤ _ := sum_products_le_divisor_sum (dyad U) (dyad V) ⌊64*x⌋₊
      (fun v => ((v-1).divisors.card : ℝ)^3) (fun _ => by positivity) hsize

theorem divisor_pair_mass_polylog (hc : ClassicalInputs) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ U V : ℝ,
      1 ≤ U → 1 ≤ V → U*V ≤ 8*x → divisorPairMass U V ≤ K*x*L x^C := by
  obtain ⟨C, K, hC, hK, hm⟩ := divisor_shifted_polylog hc
  refine ⟨C, K, hC, hK, ?_⟩
  filter_upwards [hm] with x hx
  intro U V hU hV hUV
  exact (divisor_pair_mass_bound x U V hU hV hUV).trans hx

def weightedPairMass (D : BandData) (x : ℝ) (jstar : ℕ) (U V : ℝ) : ℝ :=
  ∑ m ∈ dyad U, ∑ n ∈ dyad V,
    if Odd (m*n) ∧ 1 < m*n then D.weight x jstar ((m*n-1)/2) else 0

/-- Summing an absolute pre-Cauchy Fourier error costs a fixed log power,
uniformly in U,V. The exceptional band is fixed before the eventual x bound. -/
theorem weighted_pair_mass_polylog (hc : ClassicalInputs) (D : BandData) (hD : D.Valid) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop, ∀ U V : ℝ,
      1 ≤ U → 1 ≤ V → U*V ≤ 8*x → weightedPairMass D x jstar U V ≤ K*x*L x^C := by
  obtain ⟨Cw, hCw, hw⟩ := band_weight_divisor_bound D hD
  obtain ⟨Cp, K, hCp, hK, hp⟩ := divisor_pair_mass_polylog hc
  refine ⟨Cw+Cp, K, by positivity, hK, ?_⟩
  intro jstar
  filter_upwards [hw jstar, hp, tendsto_L.eventually (eventually_gt_atTop 0)] with x hw hp hL
  intro U V hU hV hUV
  have hraw : weightedPairMass D x jstar U V ≤ L x^Cw*divisorPairMass U V := by
    simp only [weightedPairMass, divisorPairMass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    apply Finset.sum_le_sum
    intro n _
    split_ifs with h
    · have hu : 0 < (m*n-1)/2 := by
        obtain ⟨k, hk⟩ := h.1
        omega
      exact hw _ hu
    · simp
  calc
    _ ≤ _ := hraw
    _ ≤ L x^Cw*(K*x*L x^Cp) :=
      mul_le_mul_of_nonneg_left (hp U V hU hV hUV) (by positivity)
    _ = _ := by rw [Real.rpow_add hL]; ring


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.BilinearError
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def weightedBilinear (D : BandData) (x : ℝ) (jstar : ℕ) (U V : ℝ)
    (F a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ dyad U, ∑ n ∈ dyad V,
    if Odd (m*n) ∧ 1 < m*n then
      (D.weight x jstar ((m*n-1)/2) : ℂ)*F ((m*n-1)/2)*a m*b n else 0

theorem typeII_as_weighted_bilinear (D : BandData) (x : ℝ) (jstar : ℕ) (U V : ℝ)
    (psi : ℝ → ℝ) (a b : ℕ → ℂ) :
    typeIISum D x jstar U V psi a b =
      weightedBilinear D x jstar U V (fun u => (psi ((u:ℝ)/x) : ℂ)) a b := by
  simp only [typeIISum, weightedBilinear, dyad, Complex.ofReal_mul]

/-- Pointwise Fourier errors are summed before Cauchy. The total loss is
exactly the absolute weighted pair mass times the two coefficient bounds. -/
theorem weighted_bilinear_stability (D : BandData) (x : ℝ) (jstar : ℕ) (U V eps M : ℝ)
    (F H a b : ℕ → ℂ) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hFH : ∀ u, ‖F u-H u‖ ≤ eps) (ha : ∀ m, ‖a m‖ ≤ M) (hb : ∀ n, ‖b n‖ ≤ M) :
    ‖weightedBilinear D x jstar U V F a b - weightedBilinear D x jstar U V H a b‖ ≤
      eps*M^2*weightedPairMass D x jstar U V := by
  have heq : weightedBilinear D x jstar U V F a b - weightedBilinear D x jstar U V H a b =
      ∑ m ∈ dyad U, ∑ n ∈ dyad V,
        if Odd (m*n) ∧ 1 < m*n then
          (D.weight x jstar ((m*n-1)/2) : ℂ)*(F ((m*n-1)/2)-H ((m*n-1)/2))*a m*b n else 0 := by
    simp only [weightedBilinear, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> ring
  rw [heq]
  calc
    _ ≤ ∑ m ∈ dyad U, ∑ n ∈ dyad V,
        ‖if Odd (m*n) ∧ 1 < m*n then
          (D.weight x jstar ((m*n-1)/2) : ℂ)*(F ((m*n-1)/2)-H ((m*n-1)/2))*a m*b n else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ m ∈ dyad U, ∑ n ∈ dyad V,
        eps*M^2*(if Odd (m*n) ∧ 1 < m*n then D.weight x jstar ((m*n-1)/2) else 0) := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro n _
      split_ifs
      · have hw := band_weight_nonneg D x jstar ((m*n-1)/2)
        have h1 := mul_le_mul (hFH ((m*n-1)/2)) (ha m) (norm_nonneg _) heps
        have h2 := mul_le_mul h1 (hb n) (norm_nonneg _) (mul_nonneg heps hM)
        have h3 := mul_le_mul_of_nonneg_left h2 hw
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
          pow_two, mul_assoc, mul_comm, mul_left_comm] using h3
      · simp
    _ = _ := by simp only [weightedPairMass, Finset.mul_sum]


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.PreCauchyTask
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators ContDiff
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def branchFrequency (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : ProcessedIndex D x jstar → Bool) (xi : ProcessedIndex D x jstar → ℝ)
    (i : ProcessedIndex D x jstar) : ℝ :=
  2*Real.pi*Erdos821.S56.slotFrequency (processedScale D x jstar) xi delta i

def branchSeparatedValue (D : BandData) (x : ℝ) (jstar : ℕ) (Cs K0 U V : ℝ)
    (alpha beta : ℕ → ℂ) (delta : ProcessedIndex D x jstar → Bool)
    (xi : ProcessedIndex D x jstar → ℝ) (t : ℝ) : ℂ :=
  let E := U*L x^(-K0)
  let nu := branchFrequency D x jstar delta xi
  e (Real.log E*∑ i, xi i/processedScale D x jstar i)*e (-t*Real.log x)*
    separatedSum (E*L x^(-Cs)) E U V
      (fun v => ((((D.r₀.factorial:ℝ)^(D.last x+1))⁻¹:ℝ):ℂ)*
        Erdos821.Blueprint.Analytic.mellin v (2*Real.pi*t)*
          processedCoefficient D x jstar delta true nu v)
      (hCoefficient D.geometry (D.groups x) x
        (Real.exp (D.c₁*D.scale x jstar)) (Real.exp (D.c₂*D.scale x jstar))
        (2*Real.pi*t) 0 (processedCoefficient D x jstar delta false nu)) alpha beta

def preCauchyExpansion (D : BandData) (x : ℝ) (jstar : ℕ) (Cs K0 U V : ℝ)
    (a : Bool → ℝ → ℂ) (f : ℝ → ℂ) (alpha beta : ℕ → ℂ) : ℂ :=
  ∑ delta : ProcessedIndex D x jstar → Bool,
    ∫ xi in {xi : ProcessedIndex D x jstar → ℝ | ∀ i, ‖xi i‖ ≤ L x},
      branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
        ∫ t in {t : ℝ | ‖t‖ ≤ L x}, f t*branchSeparatedValue D x jstar Cs K0 U V alpha beta delta xi t

/-- Exact finite slot splitting and fixed Fourier inversion reconstruct the
original bilinear sum with arbitrarily small aggregate error. This task is
independent of ShiftEstimate, discrepancy and the post-Cauchy estimate.
Cs is chosen before b, jstar, A and K0. All original factorials are retained. -/
def PreCauchyApproximationTask : Prop :=
  SlotCoefficientSplitTask → ClassicalInputs →
  ∀ D : BandData, D.Valid → ∀ psi : ℝ → ℝ,
    ContDiff ℝ ∞ psi → Function.support psi ⊆ Set.Icc 1 2 →
    ∀ (a : Bool → ℝ → ℂ) (f : ℝ → ℂ),
      (∀ b, Integrable (a b)) →
      (∀ b k, Integrable (fun xi => ‖xi‖^k*‖a b xi‖)) →
      (∀ b z, (transition (argumentRadius D) b z : ℂ) = ∫ xi, a b xi*e (xi*z)) →
      Integrable f → (∀ k, Integrable (fun t => ‖t‖^k*‖f t‖)) →
      (∀ z, (psi (Real.exp z) : ℂ) = ∫ t, f t*e (t*z)) →
      ∃ Cs : ℝ, 0 < Cs ∧ ∀ b C0 : ℝ, 0 < b → 0 < C0 → ∀ jstar : ℕ,
        D.c₂*D.s'/D.ratio^jstar < b/4 → ∀ A K0 : ℝ, 0 < A → 0 < K0 →
          ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ U V : ℝ, ∀ alpha beta : ℕ → ℂ,
            x/8 ≤ U*V → U*V ≤ 8*x →
            x^b ≤ U → U ≤ x^(1-b) → x^b ≤ V → V ≤ x^(1-b) →
            (∀ n, ‖alpha n‖ ≤ L x^C0 ∧ ‖beta n‖ ≤ L x^C0) →
            (∀ n, alpha n ≠ 0 → rough (W x) n) →
            ‖typeIISum D x jstar U V psi alpha beta -
              preCauchyExpansion D x jstar Cs K0 U V a f alpha beta‖ ≤ K*x*L x^(-A)

end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.ElementaryLeaves
section
namespace Erdos821.S56
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem aQ_nonneg_proved (G : Geometry) (x : ℝ) (n : ℕ) : 0 ≤ aQ G x n := by
  unfold aQ
  positivity

/-- The diagonal divisor sum requires only divisor-set monotonicity. -/
theorem divisor_diagonal_proved (u : ℕ) (hu : 0 < u) :
    ∑ e ∈ u.divisors, τ (u / e) ^ (2 : ℕ) ≤ τ u ^ (3 : ℕ) := by
  calc
    _ ≤ ∑ _e ∈ u.divisors, τ u ^ (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro e he
      have hdvd : u / e ∣ u := Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1
      have hcard := Finset.card_le_card (Nat.divisors_subset_of_dvd hu.ne' hdvd)
      have hτ : τ (u / e) ≤ τ u := by unfold τ; exact_mod_cast hcard
      exact pow_le_pow_left₀ (by unfold τ; positivity) hτ 2
    _ = _ := by simp [τ]; ring

theorem weighted_cauchy_proved {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ (2 : ℕ) ≤
      (∑ i ∈ s, ‖a i‖ ^ (2 : ℕ)) * ∑ i ∈ s, ‖b i‖ ^ (2 : ℕ) := by
  have hn : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun i => a i * b i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖))

theorem determinant_pullback_proved (m m' n e h k : ℝ) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hk : k ≠ 0) (h₁ : m * n = 2 * e * h + 1) (hinc : m' - m = 2 * e * k) :
    e = (m' - m) / (2 * k) ∧ n = (m' - m) * (m' * h) / (k * m * m') + 1 / m := by
  constructor
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hk)).mpr
    nlinarith
  · symm
    calc
      _ = (m' - m) * h / (k * m) + 1 / m := by field_simp [hm, hm', hk] <;> ring
      _ = (2 * e * h + 1) / m := by rw [hinc]; field_simp [hm, hk] <;> ring
      _ = n := by apply (div_eq_iff hm).mpr; nlinarith

theorem harmonic_normalization_proved (s : Finset ℕ) (Z : ℝ) (hZ : Z ≠ 0)
    (hs : ∀ z ∈ s, z ≠ 0) (ψ : ℝ → ℂ) (f : ℕ → ℂ) :
    (∑ z ∈ s, ψ ((z : ℝ) / Z) * f z) =
      (Z : ℂ) * ∑ z ∈ s, (((z : ℝ) / Z : ℝ) : ℂ) * ψ ((z : ℝ) / Z) / (z : ℂ) * f z := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hs z hz
  have hZ' : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ
  push_cast
  field_simp [hz', hZ']

theorem mass_to_card_proved {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ)
    (hM : 0 < M) (hf : ∀ i ∈ s, f i ≤ M) : (∑ i ∈ s, f i) / M ≤ s.card := by
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hf
    _ = _ := by simp

theorem proxy_cell_bounds_proved (x S : ℝ) (I : ℕ → Prop) (i : ℤ)
    (hsub : ∀ m ∈ logCell x S i, I m → Rough (W x) m)
    (hpos : 0 < ((logCell x S i).filter (Rough (W x))).card) :
    0 ≤ cellCoefficient x S I i ∧ cellCoefficient x S I i ≤ 1 ∧
    (∑ m ∈ logCell x S i, indicator I m) =
      cellCoefficient x S I i * (((logCell x S i).filter (Rough (W x))).card : ℝ) := by
  classical
  have hden : (0 : ℝ) < ((logCell x S i).filter (Rough (W x))).card := by exact_mod_cast hpos
  have hcard : ((logCell x S i).filter I).card ≤ ((logCell x S i).filter (Rough (W x))).card := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hmem, hI⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hmem, hsub m hmem hI⟩
  refine ⟨by unfold cellCoefficient; positivity, ?_, ?_⟩
  · apply (div_le_one hden).mpr
    exact_mod_cast hcard
  · rw [cellCoefficient, div_mul_cancel₀ _ hden.ne']
    simp [indicator]


end Erdos821.S56

end

-- Source module Erdos821.S56.Cauchy
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def innerSum (U : ℝ) (ah alpha : ℕ → ℂ) (e n : ℕ) : ℂ :=
  ∑ m ∈ dyad U,
    if 0 < e ∧ 1 < m * n ∧ 2 * e ∣ m * n - 1 then
      alpha m * ah ((m * n - 1) / (2 * e)) else 0

/-- The outside Cauchy factor counts (e,n), rather than (m,n). -/
theorem separated_cauchy (emin E U V M : ℝ) (ae ah alpha beta : ℕ → ℂ)
    (hM : 0 ≤ M) (hae : ∀ e, ‖ae e‖ ≤ M) (hbeta : ∀ n, ‖beta n‖ ≤ M) :
    ‖separatedSum emin E U V ae ah alpha beta‖ ^ 2 ≤
      ((Finset.Icc ⌈emin⌉₊ ⌊E⌋₊).card : ℝ) * (dyad V).card * M ^ 4 *
        ∑ e ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊, ∑ n ∈ dyad V,
          ‖innerSum U ah alpha e n‖ ^ 2 := by
  let s := (Finset.Icc ⌈emin⌉₊ ⌊E⌋₊) ×ˢ dyad V
  have hc := Erdos821.S56.weighted_cauchy_proved s
    (fun p => ae p.1 * beta p.2) (fun p => innerSum U ah alpha p.1 p.2)
  have hcoeff : (∑ p ∈ s, ‖ae p.1 * beta p.2‖ ^ 2) ≤
      ((Finset.Icc ⌈emin⌉₊ ⌊E⌋₊).card : ℝ) * (dyad V).card * M ^ 4 := by
    calc
      _ ≤ ∑ _p ∈ s, M ^ 4 := by
        apply Finset.sum_le_sum
        intro p _
        rw [norm_mul]
        have hprod : ‖ae p.1‖ * ‖beta p.2‖ ≤ M * M :=
          mul_le_mul (hae p.1) (hbeta p.2) (norm_nonneg _) hM
        calc
          _ ≤ (M * M) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
          _ = M ^ 4 := by ring
      _ = _ := by simp [s, mul_assoc]
  have hnonneg : 0 ≤ ∑ p ∈ s, ‖innerSum U ah alpha p.1 p.2‖ ^ 2 := by positivity
  have hbound := hc.trans (mul_le_mul_of_nonneg_right hcoeff hnonneg)
  simpa only [s, Finset.sum_product, separatedSum, innerSum, mul_assoc] using hbound

/-- Exact finite square expansion: the diagonal is nonnegative and the
off-diagonal retains its complex signed coefficients. -/
theorem square_sum_diagonal {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 =
      (∑ i ∈ s, ‖f i‖ ^ 2) +
        (∑ i ∈ s, ∑ j ∈ s, if i ≠ j then f i * star (f j) else 0).re := by
  have hsplit : (∑ i ∈ s, ∑ j ∈ s, f i * star (f j)) =
      (∑ i ∈ s, f i * star (f i)) +
        ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then f i * star (f j) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hdiag : (∑ j ∈ s, if i = j then f i * star (f j) else 0) =
        f i * star (f i) := by simp [hi]
    rw [← hdiag, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hsq : ((∑ i ∈ s, f i) * star (∑ i ∈ s, f i)).re =
      ‖∑ i ∈ s, f i‖ ^ 2 := by
    simpa only [Complex.star_def, ← Complex.ofReal_pow, Complex.ofReal_re] using
      congrArg Complex.re (Complex.mul_conj' (∑ i ∈ s, f i))
  rw [← hsq, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [hsplit]
  simp [Complex.mul_conj', ← Complex.ofReal_pow]


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.Diagonal
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def diagonalSum (E U V : ℝ) (etae etan : ℝ → ℝ) (ah alpha : ℕ → ℂ) : ℝ :=
  ∑ e ∈ Finset.Icc 1 ⌊2 * E⌋₊, ∑ n ∈ Finset.Icc 1 ⌊4 * V⌋₊,
    etae (e / E) * etan (n / V) *
      ∑ m ∈ dyad U, if 1 < m * n ∧ 2 * e ∣ m * n - 1 then
        ‖alpha m * ah ((m * n - 1) / (2 * e))‖ ^ 2 else 0

theorem diagonal_sum_bound (x E U V M : ℝ) (etae etan : ℝ → ℝ)
    (ah alpha : ℕ → ℂ) (hU : 1 ≤ U) (hV : 1 ≤ V) (hUV : U * V ≤ 8 * x)
    (hM : 0 ≤ M) (he : ∀ y, 0 ≤ etae y ∧ etae y ≤ 1)
    (hn : ∀ y, 0 ≤ etan y ∧ etan y ≤ 1)
    (halpha : ∀ m, ‖alpha m‖ ≤ M)
    (hah : ∀ h : ℕ, 0 < h → ‖ah h‖ ≤ M * (h.divisors.card : ℝ)) :
    diagonalSum E U V etae etan ah alpha ≤ M ^ 4 *
      ∑ v ∈ Finset.Icc 1 ⌊64 * x⌋₊,
        (v.divisors.card : ℝ) * ((v - 1).divisors.card : ℝ) ^ 3 := by
  let se := Finset.Icc 1 ⌊2 * E⌋₊
  let sn := Finset.Icc 1 ⌊4 * V⌋₊
  let sm := dyad U
  let term : ℕ → ℕ → ℕ → ℝ := fun e n m =>
    if 1 < m * n ∧ 2 * e ∣ m * n - 1 then
      ‖alpha m * ah ((m * n - 1) / (2 * e))‖ ^ 2 else 0
  have hterm (e n m : ℕ) : 0 ≤ term e n m := by dsimp [term]; split_ifs <;> positivity
  have hdrop : diagonalSum E U V etae etan ah alpha ≤ ∑ e ∈ se, ∑ n ∈ sn, ∑ m ∈ sm, term e n m := by
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro n _
    have hw : etae (e / E) * etan (n / V) ≤ 1 := by
      have h := mul_le_mul (he ((e : ℝ) / E)).2 (hn ((n : ℝ) / V)).2
        (hn ((n : ℝ) / V)).1 (by norm_num : (0 : ℝ) ≤ 1)
      simpa only [one_mul] using h
    have hs0 : 0 ≤ ∑ m ∈ sm, term e n m := Finset.sum_nonneg (fun m _ => hterm e n m)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hs0
  have hreorder : (∑ e ∈ se, ∑ n ∈ sn, ∑ m ∈ sm, term e n m) =
      ∑ m ∈ sm, ∑ n ∈ sn, ∑ e ∈ se, term e n m := by
    calc
      _ = ∑ n ∈ sn, ∑ e ∈ se, ∑ m ∈ sm, term e n m := Finset.sum_comm
      _ = ∑ n ∈ sn, ∑ m ∈ sm, ∑ e ∈ se, term e n m :=
        Finset.sum_congr rfl (fun n _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hfiber (m n : ℕ) : (∑ e ∈ se, term e n m) ≤
      M ^ 4 * ((m * n - 1).divisors.card : ℝ) ^ 3 := by
    by_cases hmn : 1 < m * n
    · have hu : 0 < m * n - 1 := by omega
      have hsep : (∑ e ∈ se, term e n m) = ‖alpha m‖ ^ 2 *
          ∑ e ∈ se, if 0 < e ∧ 2 * e ∣ m * n - 1 then
            ‖ah ((m * n - 1) / (2 * e))‖ ^ 2 else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        have hepos : 0 < e := (Finset.mem_Icc.mp he).1
        by_cases hd : 2 * e ∣ m * n - 1 <;> simp [term, hmn, hd, hepos, norm_mul, mul_pow]
      rw [hsep]
      have ha2 := pow_le_pow_left₀ (norm_nonneg (alpha m)) (halpha m) 2
      have hdiv := diagonal_fiber_bound _ hu se ah M hM hah
      have hs0 : 0 ≤ ∑ e ∈ se, if 0 < e ∧ 2 * e ∣ m * n - 1 then
          ‖ah ((m * n - 1) / (2 * e))‖ ^ 2 else 0 := by
        apply Finset.sum_nonneg
        intro e _
        split_ifs <;> positivity
      have h := mul_le_mul ha2 hdiv hs0 (pow_nonneg hM 2)
      convert h using 1 <;> ring
    · have hz : (∑ e ∈ se, term e n m) = 0 := by simp [term, hmn]
      rw [hz]
      positivity
  have hsize : ∀ m ∈ sm, ∀ n ∈ sn, 0 < m * n ∧ m * n ≤ ⌊64 * x⌋₊ := by
    intro m hm n hn
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp hm
    have hmL : U ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
    have hmH : (m : ℝ) < 2 * U := Nat.lt_ceil.mp hmhi
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
    have hnH : (n : ℝ) ≤ 4 * V := (Nat.le_floor_iff (by linarith : 0 ≤ 4 * V)).mp hnhi
    have hmpos : 0 < m := by exact_mod_cast (zero_lt_one.trans_le (hU.trans hmL))
    refine ⟨mul_pos hmpos hnlo, ?_⟩
    apply Nat.le_floor
    push_cast
    have hprod := mul_le_mul hmH.le hnH (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (by linarith : 0 ≤ 2 * U)
    nlinarith
  have hprod := sum_products_le_divisor_sum sm sn ⌊64 * x⌋₊
    (fun v => ((v - 1).divisors.card : ℝ) ^ 3) (fun v => by positivity) hsize
  calc
    _ ≤ _ := hdrop
    _ = _ := hreorder
    _ ≤ ∑ m ∈ sm, ∑ n ∈ sn, M ^ 4 * ((m * n - 1).divisors.card : ℝ) ^ 3 :=
      Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => hfiber m n))
    _ = M ^ 4 * ∑ m ∈ sm, ∑ n ∈ sn, ((m * n - 1).divisors.card : ℝ) ^ 3 := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (pow_nonneg hM 4)


/-- All diagonal logarithmic costs are fixed before choosing K₀. -/
theorem diagonal_polylog (hc : ClassicalInputs) (C : ℝ) (hC : 0 ≤ C) :
    ∃ C' K : ℝ, 0 < C' ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (E U V : ℝ) (etae etan : ℝ → ℝ) (ah alpha : ℕ → ℂ),
        1 ≤ U → 1 ≤ V → U * V ≤ 8 * x →
        (∀ y, 0 ≤ etae y ∧ etae y ≤ 1) → (∀ y, 0 ≤ etan y ∧ etan y ≤ 1) →
        (∀ m, ‖alpha m‖ ≤ L x ^ C) →
        (∀ h : ℕ, 0 < h → ‖ah h‖ ≤ L x ^ C * (h.divisors.card : ℝ)) →
        diagonalSum E U V etae etan ah alpha ≤ K * x * L x ^ C' := by
  obtain ⟨Cd, K, hCd, hK, hdiag⟩ := divisor_shifted_polylog hc
  refine ⟨4 * C + Cd, K, by positivity, hK, ?_⟩
  filter_upwards [hdiag, tendsto_L.eventually (eventually_gt_atTop 0)] with x hx hL
  intro E U V etae etan ah alpha hU hV hUV he hn halpha hah
  have hbound := diagonal_sum_bound x E U V (L x ^ C) etae etan ah alpha hU hV hUV
    (Real.rpow_nonneg hL.le _) he hn halpha hah
  have hp : (L x ^ C) ^ (4 : ℕ) = L x ^ (4 * C) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    ring
  calc
    _ ≤ _ := hbound
    _ ≤ (L x ^ C) ^ (4 : ℕ) * (K * x * L x ^ Cd) :=
      mul_le_mul_of_nonneg_left hx (pow_nonneg (Real.rpow_nonneg hL.le _) _)
    _ = K * x * L x ^ (4 * C + Cd) := by
      rw [hp, Real.rpow_add hL]
      ring


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.CauchyDiagonal
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem inner_square_expansion (U : ℝ) (ah alpha : ℕ → ℂ) (e n : ℕ) (he : 0 < e) :
    ‖innerSum U ah alpha e n‖ ^ 2 =
      (∑ m ∈ dyad U, if 1 < m * n ∧ 2 * e ∣ m * n - 1 then
        ‖alpha m * ah ((m * n - 1) / (2 * e))‖ ^ 2 else 0) +
      (∑ m ∈ dyad U, ∑ m' ∈ dyad U,
        if m ≠ m' ∧ 1 < m * n ∧ 1 < m' * n ∧
            2 * e ∣ m * n - 1 ∧ 2 * e ∣ m' * n - 1 then
          alpha m * ah ((m * n - 1) / (2 * e)) *
            star (alpha m' * ah ((m' * n - 1) / (2 * e))) else 0).re := by
  let f : ℕ → ℂ := fun m => if 1 < m * n ∧ 2 * e ∣ m * n - 1 then
    alpha m * ah ((m * n - 1) / (2 * e)) else 0
  have hinner : innerSum U ah alpha e n = ∑ m ∈ dyad U, f m := by
    apply Finset.sum_congr rfl
    intro m _
    simp only [f, he, true_and]
  have hdiag : (∑ m ∈ dyad U, ‖f m‖ ^ 2) =
      ∑ m ∈ dyad U, if 1 < m * n ∧ 2 * e ∣ m * n - 1 then
        ‖alpha m * ah ((m * n - 1) / (2 * e))‖ ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : 1 < m * n ∧ 2 * e ∣ m * n - 1 <;> simp [f, hm]
  rw [hinner]
  have hsq := square_sum_diagonal (dyad U) f
  rw [hdiag] at hsq
  apply hsq.trans
  apply congrArg (fun w : ℂ =>
    (∑ m ∈ dyad U, if 1 < m * n ∧ 2 * e ∣ m * n - 1 then
      ‖alpha m * ah ((m * n - 1) / (2 * e))‖ ^ 2 else 0) + w.re)
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro m' _
  by_cases hne : m ≠ m' <;> by_cases hm : 1 < m * n <;> by_cases hm' : 1 < m' * n <;>
    by_cases hd : 2 * e ∣ m * n - 1 <;> by_cases hd' : 2 * e ∣ m' * n - 1 <;>
      simp [f, hne, hm, hm', hd, hd']

def smoothedSquare (E U V : ℝ) (etae etan : ℝ → ℝ) (ah alpha : ℕ → ℂ) : ℝ :=
  ∑ e ∈ Finset.Icc 1 ⌊2 * E⌋₊, ∑ n ∈ Finset.Icc 1 ⌊4 * V⌋₊,
    etae (e / E) * etan (n / V) * ‖innerSum U ah alpha e n‖ ^ 2

/-- The exact square has the literal diagonal plus the real part of the
signed off-diagonal correlation; no absolute value is inserted in this identity. -/
theorem smoothed_square_eq (E U V : ℝ) (etae etan : ℝ → ℝ) (ah alpha : ℕ → ℂ) :
    smoothedSquare E U V etae etan ah alpha =
      diagonalSum E U V etae etan ah alpha + (offDiagonalSum E U V etae etan ah alpha).re := by
  have hre : (offDiagonalSum E U V etae etan ah alpha).re =
      ∑ e ∈ Finset.Icc 1 ⌊2 * E⌋₊, ∑ n ∈ Finset.Icc 1 ⌊4 * V⌋₊,
        etae (e / E) * etan (n / V) *
          (∑ m ∈ dyad U, ∑ m' ∈ dyad U,
            if m ≠ m' ∧ 1 < m * n ∧ 1 < m' * n ∧
                2 * e ∣ m * n - 1 ∧ 2 * e ∣ m' * n - 1 then
              alpha m * ah ((m * n - 1) / (2 * e)) *
                star (alpha m' * ah ((m' * n - 1) / (2 * e))) else 0).re := by
    simp [offDiagonalSum, Complex.mul_re]
  rw [hre]
  unfold smoothedSquare diagonalSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [inner_square_expansion U ah alpha e n (Finset.mem_Icc.mp he).1, mul_add]


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.SmoothedCauchy
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core

/-- Cauchy in (e,n), with a smooth enlargement and outside factor 2EV. -/
theorem smoothed_cauchy (emin E U V M : ℝ) (ae ah alpha beta : ℕ → ℂ)
    (etae etan : ℝ → ℝ) (hemin : 1 ≤ emin) (hE : 0 < E) (hV : 1 ≤ V)
    (hM : 0 ≤ M) (hae : ∀ e, ‖ae e‖ ≤ M) (hbeta : ∀ n, ‖beta n‖ ≤ M)
    (hetae : ∀ y, 0 ≤ etae y) (hetan : ∀ y, 0 ≤ etan y)
    (hecover : ∀ e ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊, 1 ≤ etae (e / E))
    (hncover : ∀ n ∈ dyad V, 1 ≤ etan (n / V)) :
    ‖separatedSum emin E U V ae ah alpha beta‖ ^ 2 ≤
      2 * E * V * M ^ 4 * smoothedSquare E U V etae etan ah alpha := by
  let se := Finset.Icc ⌈emin⌉₊ ⌊E⌋₊
  let sn := dyad V
  let be := Finset.Icc 1 ⌊2 * E⌋₊
  let bn := Finset.Icc 1 ⌊4 * V⌋₊
  have hepos (e : ℕ) (he : e ∈ se) : 1 ≤ e := by
    have h := Nat.ceil_le.mp (Finset.mem_Icc.mp he).1
    exact_mod_cast hemin.trans h
  have hnlo (n : ℕ) (hn : n ∈ sn) : 1 ≤ n := by
    have h := Nat.ceil_le.mp (Finset.mem_Ico.mp hn).1
    exact_mod_cast hV.trans h
  have hnhi (n : ℕ) (hn : n ∈ sn) : (n : ℝ) < 2 * V :=
    Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
  have hse : se ⊆ be := by
    intro e he
    refine Finset.mem_Icc.mpr ⟨hepos e he, ?_⟩
    exact (Finset.mem_Icc.mp he).2.trans (Nat.floor_mono (by linarith : E ≤ 2 * E))
  have hsn : sn ⊆ bn := by
    intro n hn
    refine Finset.mem_Icc.mpr ⟨hnlo n hn, Nat.le_floor ?_⟩
    exact (hnhi n hn).le.trans (by linarith)
  have hcarde : (se.card : ℝ) ≤ E := by
    have hs : se ⊆ Finset.Icc 1 ⌊E⌋₊ := by
      intro e he
      exact Finset.mem_Icc.mpr ⟨hepos e he, (Finset.mem_Icc.mp he).2⟩
    have hc : se.card ≤ ⌊E⌋₊ := by simpa using Finset.card_le_card hs
    exact (by exact_mod_cast hc : (se.card : ℝ) ≤ ⌊E⌋₊).trans (Nat.floor_le hE.le)
  have hcardn : (sn.card : ℝ) ≤ 2 * V := by
    have hs : sn ⊆ Finset.Icc 1 ⌊2 * V⌋₊ := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨hnlo n hn, Nat.le_floor (hnhi n hn).le⟩
    have hc : sn.card ≤ ⌊2 * V⌋₊ := by simpa using Finset.card_le_card hs
    exact (by exact_mod_cast hc : (sn.card : ℝ) ≤ ⌊2 * V⌋₊).trans (Nat.floor_le (by linarith))
  have hcoeff : (se.card : ℝ) * sn.card * M ^ 4 ≤ 2 * E * V * M ^ 4 := by
    have h := mul_le_mul hcarde hcardn (Nat.cast_nonneg sn.card : (0 : ℝ) ≤ sn.card) hE.le
    have h' := mul_le_mul_of_nonneg_right h (pow_nonneg hM 4)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h'
  let f : ℕ → ℕ → ℝ := fun e n => etae (e / E) * etan (n / V) * ‖innerSum U ah alpha e n‖ ^ 2
  have hf (e n : ℕ) : 0 ≤ f e n :=
    mul_nonneg (mul_nonneg (hetae _) (hetan _)) (sq_nonneg _)
  have hsecond : (∑ e ∈ se, ∑ n ∈ sn, ‖innerSum U ah alpha e n‖ ^ 2) ≤
      smoothedSquare E U V etae etan ah alpha := by
    calc
      _ ≤ ∑ e ∈ se, ∑ n ∈ sn, f e n := by
        apply Finset.sum_le_sum
        intro e he
        apply Finset.sum_le_sum
        intro n hn
        have hw := mul_le_mul (hecover e he) (hncover n hn) (by norm_num : (0 : ℝ) ≤ 1) (hetae _)
        have h := mul_le_mul_of_nonneg_right hw (sq_nonneg (‖innerSum U ah alpha e n‖))
        simpa only [one_mul] using h
      _ ≤ ∑ e ∈ be, ∑ n ∈ sn, f e n :=
        Finset.sum_le_sum_of_subset_of_nonneg hse (fun e _ _ => Finset.sum_nonneg (fun n _ => hf e n))
      _ ≤ ∑ e ∈ be, ∑ n ∈ bn, f e n := Finset.sum_le_sum (fun e _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hsn (fun n _ _ => hf e n))
      _ = _ := rfl
  have hsum0 : 0 ≤ ∑ e ∈ se, ∑ n ∈ sn, ‖innerSum U ah alpha e n‖ ^ 2 := by positivity
  have hfac0 : 0 ≤ 2 * E * V * M ^ 4 := by positivity
  exact (separated_cauchy emin E U V M ae ah alpha beta hM hae hbeta).trans
    ((mul_le_mul_of_nonneg_right hcoeff hsum0).trans
      (mul_le_mul_of_nonneg_left hsecond hfac0))


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.MajorantsTask
section
noncomputable section
open Filter
open scoped ContDiff

namespace Erdos821.S56Core
open Erdos821.Blueprint.Analytic

/-- The §5 Cauchy majorants. Only the lower e edge moves, by L^(-Cs),
so every derivative costs a fixed power of L per order. Cs and all these
costs are fixed before K₀. A scaled smoothTransition construction suffices. -/
def DyadicMajorantsTask : Prop :=
  ∀ Cs : ℝ, 0 < Cs → ∃ C : ℝ, 0 < C ∧ ∃ bounds : ℕ → ℝ,
    (∀ j, 0 ≤ bounds j) ∧ ∀ᶠ x : ℝ in atTop,
      ∃ etae etan : ℝ → ℝ,
        ContDiff ℝ ∞ etae ∧ ContDiff ℝ ∞ etan ∧
        Function.support etae ⊆ Set.Icc (L x ^ (-Cs) / 2) 2 ∧
        Function.support etan ⊆ Set.Icc (1 / 2) 4 ∧
        (∀ y, 0 ≤ etae y ∧ etae y ≤ 1 ∧ 0 ≤ etan y ∧ etan y ≤ 1) ∧
        (∀ y ∈ Set.Icc (L x ^ (-Cs)) 1, etae y = 1) ∧
        (∀ y ∈ Set.Icc 1 2, etan y = 1) ∧
        ∀ j y, ‖iteratedDeriv j etae y‖ ≤ bounds j * L x ^ (C * (j + 1)) ∧
          ‖iteratedDeriv j etan y‖ ≤ bounds j * L x ^ (C * (j + 1))

end Erdos821.S56Core

end
end
