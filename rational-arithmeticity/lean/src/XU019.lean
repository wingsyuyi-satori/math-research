module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.Data.Nat.MaxPrimeFac
public import XU012
public import XUCommon

@[expose] public section

-- Source module Erdos821.P8Res.RoughResidueInterval
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Res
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

lemma floorDiff_error (u v : ℚ) (huv : u ≤ v) :
    |((Int.floor v - Int.floor u : ℤ) : ℝ) - (v - u : ℚ)| ≤ 2 := by
  have hlu : (Int.floor u : ℝ) ≤ u := by exact_mod_cast (Int.floor_le u)
  have huv' : (Int.floor v : ℝ) ≤ v := by exact_mod_cast (Int.floor_le v)
  have huup : u < (Int.floor u : ℝ) + 1 := by exact_mod_cast (Int.lt_floor_add_one u)
  have hvup : v < (Int.floor v : ℝ) + 1 := by exact_mod_cast (Int.lt_floor_add_one v)
  have hfl : Int.floor u ≤ Int.floor v := Int.floor_mono huv
  have hcast : ((v - u : ℚ) : ℝ) = (v : ℝ) - u := by norm_num
  have hupper : ((Int.floor v : ℝ) - Int.floor u) - (v - u) ≤ 2 := by
    linarith
  have hlower : -2 ≤ ((Int.floor v : ℝ) - Int.floor u) - (v - u) := by
    linarith
  rw [abs_le]
  rw [Int.cast_sub, hcast]
  exact ⟨hlower, hupper⟩

lemma apResidueCount_error (u v m c : ℕ) (hm : 0 < m) (huv : u ≤ v) :
    |(((Finset.Ioc u v).filter (fun n => n % m = c % m)).card : ℝ) -
      ((v : ℝ) - u) / m| ≤ 2 := by
  let q₁ : ℚ := ((v : ℚ) - c) / m
  let q₀ : ℚ := ((u : ℚ) - c) / m
  have hq : q₀ ≤ q₁ := by
    dsimp [q₀, q₁]
    have hm' : (0 : ℚ) < m := by positivity
    have hcast : (u : ℚ) ≤ v := by exact_mod_cast huv
    exact (div_le_div_iff_of_pos_right hm').2 (by linarith)
  have hfloor := floorDiff_error q₀ q₁ hq
  have hcard := Nat.Ioc_filter_modEq_card (a := u) (b := v) (r := m) hm c
  have hformula :
      (((Finset.Ioc u v).filter (fun n => n % m = c % m)).card : ℝ) =
        ((Int.floor q₁ - Int.floor q₀ : ℤ) : ℝ) := by
    have hcard' :
        (((Finset.Ioc u v).filter (fun n => n % m = c % m)).card : ℤ) =
          max (Int.floor q₁ - Int.floor q₀) 0 := by
      change (((Finset.Ioc u v).filter (fun n => Nat.ModEq m n c)).card : ℤ) = _
      simpa [q₁, q₀] using hcard
    have hmono : Int.floor q₀ ≤ Int.floor q₁ := Int.floor_mono hq
    have hmax : max (Int.floor q₁ - Int.floor q₀) 0 =
        Int.floor q₁ - Int.floor q₀ := max_eq_left (sub_nonneg.mpr hmono)
    have hc' := congrArg (fun z : ℤ => (z : ℝ)) hcard'
    have hc'' :
        (((Finset.Ioc u v).filter (fun n => n % m = c % m)).card : ℝ) =
          (max (Int.floor q₁ - Int.floor q₀) 0 : ℤ) := by
      simpa only [Int.cast_natCast] using hc'
    rw [hmax] at hc''
    exact hc''
  have hwidth : (q₁ - q₀ : ℚ) = ((v : ℚ) - u) / m := by
    dsimp [q₁, q₀]
    field_simp
    ring
  have hwidthR : ((q₁ - q₀ : ℚ) : ℝ) = ((v : ℝ) - u) / m := by
    calc
      ((q₁ - q₀ : ℚ) : ℝ) = (((v : ℚ) - u) / m) := by exact_mod_cast hwidth
      _ = ((v : ℝ) - u) / m := by norm_num
  rw [hformula, ← hwidthR]
  exact hfloor

lemma apDivResidueCount_error (u v r a d : ℕ) (hr : 0 < r) (hd : 0 < d)
    (hcop : Nat.Coprime r d) (huv : u ≤ v) :
    |(((Finset.Ioc u v).filter (fun n => n % r = a % r ∧ d ∣ n)).card : ℝ) -
      ((v : ℝ) - u) / (r * d)| ≤ 2 := by
  let crt := Nat.chineseRemainder hcop a 0
  let c : ℕ := crt.val
  have hc : c ≡ a [MOD r] ∧ c ≡ 0 [MOD d] := by
    exact crt.property
  have hiff (n : ℕ) :
      (n % r = a % r ∧ d ∣ n) ↔ n % (r * d) = c % (r * d) := by
    constructor
    · rintro ⟨hmod, hdvd⟩
      have hmod' : n ≡ a [MOD r] := hmod
      have hdvd' : n ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdvd
      simpa [Nat.ModEq] using Nat.chineseRemainder_modEq_unique hcop hmod' hdvd'
    · intro hmod'
      have hmod : n ≡ c [MOD r * d] := hmod'
      have hrd : r ∣ r * d := ⟨d, by ring⟩
      have hdd : d ∣ r * d := ⟨r, by ring⟩
      have hm₁ := (Nat.ModEq.of_dvd hrd hmod).trans hc.1
      have hm₂ := (Nat.ModEq.of_dvd hdd hmod).trans hc.2
      exact ⟨hm₁, Nat.modEq_zero_iff_dvd.mp hm₂⟩
  have hfilter :
      (Finset.Ioc u v).filter (fun n => n % r = a % r ∧ d ∣ n) =
        (Finset.Ioc u v).filter (fun n => n % (r * d) = c % (r * d)) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hn, hp⟩ => ⟨hn, (hiff n).mp hp⟩,
      fun ⟨hn, hp⟩ => ⟨hn, (hiff n).mpr hp⟩⟩
  rw [hfilter]
  simpa only [Nat.cast_mul] using apResidueCount_error u v (r * d) c (by positivity) huv

lemma squarefree_factors_div_iff {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hsq : Squarefree d) :
    (∀ p ∈ d.primeFactors, p ∣ n) ↔ d ∣ n := by
  constructor
  · intro hall
    apply (Nat.factorization_le_iff_dvd hd.ne' hn.ne').1
    intro p
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ d
      · have hpD : p ∈ d.primeFactors := Nat.Prime.mem_primeFactors hp hpd hd.ne'
        rw [Nat.factorization_eq_one_of_squarefree hsq hp hpd]
        exact (hp.dvd_iff_one_le_factorization hn.ne').1 (hall p hpD)
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime d hp]
      exact Nat.zero_le _
  · intro hdiv p hp
    exact (Nat.dvd_of_mem_primeFactors hp).trans hdiv

lemma mem_primesUpTo {p : ℕ} {z : ℝ} :
    p ∈ primesUpTo z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  unfold primesUpTo
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp₁, hpz⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp hpz⟩
  · rintro ⟨hp, hpz⟩
    exact ⟨⟨by have := hp.two_le; omega,
      (Nat.le_floor_iff' hp.ne_zero).mpr hpz⟩, hp⟩

def apSievePrimes (z : ℝ) (r : ℕ) : Finset ℕ :=
  (primesUpTo z).filter (fun p => ¬ p ∣ r)

def apSieveData (z X lo hi : ℝ) (r a : ℕ) (_hX : 0 ≤ X) : SieveData ℕ where
  objects := (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun n => n % r = a % r)
  weight := fun _ => 1
  primes := apSievePrimes z r
  bad := fun p n => p ∣ n
  X := X
  density := fun p => (p : ℝ)⁻¹
  nonneg := by intro n hn; norm_num
  prime := by
    intro p hp
    exact (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1
  X_nonneg := _hX

lemma apSieve_prime_not_dvd {z : ℝ} {r p : ℕ} (hp : p ∈ apSievePrimes z r) :
    p.Prime ∧ (p : ℝ) ≤ z ∧ ¬ p ∣ r := by
  rcases Finset.mem_filter.mp hp with ⟨hpz, hnr⟩
  exact ⟨(mem_primesUpTo.mp hpz).1, (mem_primesUpTo.mp hpz).2, hnr⟩

lemma apSieve_factor_coprime {z : ℝ} {r d : ℕ} (hd : 0 < d)
    (hsub : d.primeFactors ⊆ apSievePrimes z r) : Nat.Coprime r d := by
  by_contra hcop
  rw [Nat.Prime.not_coprime_iff_dvd] at hcop
  rcases hcop with ⟨p, hp, hpr, hpd⟩
  have hpf : p ∈ d.primeFactors := hp.mem_primeFactors hpd hd.ne'
  exact (apSieve_prime_not_dvd (hsub hpf)).2.2 hpr

lemma apSieve_remainder_error (z lo hi : ℝ) (r a : ℕ)
    (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) (hr : 1 ≤ r)
    (D : ℝ) {d : ℕ}
    (hdmem : d ∈ (apSieveData z ((hi - lo) / r) lo hi r a
      (div_nonneg (sub_nonneg.mpr hlohi) (by positivity))).products D) :
    |(apSieveData z ((hi - lo) / r) lo hi r a
      (div_nonneg (sub_nonneg.mpr hlohi) (by positivity))).remainder d| ≤ 4 := by
  let X : ℝ := (hi - lo) / r
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let S : SieveData ℕ := apSieveData z X lo hi r a hX
  have hdinfo : Squarefree d ∧ d.primeFactors ⊆ apSievePrimes z r := by
    simpa [S, X, SieveData.products, apSieveData] using
      (Finset.mem_filter.mp hdmem).2
  have hdbound : 1 ≤ d := by
    have hmem := (Finset.mem_filter.mp hdmem).1
    exact (Finset.mem_Icc.mp hmem).1
  have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hdbound
  have hcoprd : Nat.Coprime r d := apSieve_factor_coprime hdpos hdinfo.2
  have hlo' : ((1 : ℕ) : ℝ) ≤ lo := by simpa using hlo
  have hflo : (1 : ℕ) ≤ ⌊lo⌋₊ :=
    (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr hlo'
  have hnpos {n : ℕ} (hn : n ∈ S.objects) : 0 < n := by
    rcases Finset.mem_filter.mp hn with ⟨hnI, _⟩
    have hlt := (Finset.mem_Ioc.mp hnI).1
    omega
  have hsum :
      (∑ n ∈ S.objects, S.weight n * S.monomial d n) =
        ((S.objects.filter (fun n => d ∣ n)).card : ℝ) := by
    calc
      (∑ n ∈ S.objects, S.weight n * S.monomial d n) =
          ∑ n ∈ S.objects, if d ∣ n then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        have hdiv := squarefree_factors_div_iff hdpos (hnpos hn) hdinfo.1
        simp only [S, SieveData.monomial, SieveData.weight, apSieveData,
          SieveData.bad, one_mul]
        simpa only [hdiv]
      _ = ((S.objects.filter (fun n => d ∣ n)).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
  have hprod : S.g d = (d : ℝ)⁻¹ := by
    calc
      S.g d = ∏ p ∈ d.primeFactors, (p : ℝ)⁻¹ := by
        simp [S, SieveData.g, apSieveData]
      _ = (∏ p ∈ d.primeFactors, (p : ℝ))⁻¹ := by
        rw [Finset.prod_inv_distrib]
      _ = (d : ℝ)⁻¹ := by
        have hpd : (∏ p ∈ d.primeFactors, p : ℕ) = d :=
          Nat.prod_primeFactors_of_squarefree hdinfo.1
        have hpdR : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
          simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℝ)) hpd
        exact congrArg (fun t : ℝ => t⁻¹) hpdR
  have hfilter :
      S.objects.filter (fun n => d ∣ n) =
        (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter
          (fun n => n % r = a % r ∧ d ∣ n) := by
    ext n
    simp [S, SieveData.objects, apSieveData]
    tauto
  have hcount := apDivResidueCount_error ⌊lo⌋₊ ⌊hi⌋₊ r a d
    (by omega) hdpos hcoprd (Nat.floor_mono hlohi)
  have hfloor :
      |((⌊hi⌋₊ : ℝ) - ⌊lo⌋₊) - (hi - lo)| ≤ 2 := by
    have hfl₁ : (⌊lo⌋₊ : ℝ) ≤ lo := Nat.floor_le (by linarith)
    have hfl₂ : (⌊hi⌋₊ : ℝ) ≤ hi := Nat.floor_le (by linarith)
    have hfu₁ : lo < (⌊lo⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one lo
    have hfu₂ : hi < (⌊hi⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one hi
    rw [abs_le]
    constructor <;> linarith
  have hden : (1 : ℝ) ≤ (r : ℝ) * d := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hdbound
    nlinarith
  have hscaled :
      |(((⌊hi⌋₊ : ℝ) - ⌊lo⌋₊) / ((r : ℝ) * d)) -
        (hi - lo) / ((r : ℝ) * d)| ≤ 2 := by
    rw [← sub_div, abs_div]
    calc
      |(⌊hi⌋₊ : ℝ) - ⌊lo⌋₊ - (hi - lo)| / |(r : ℝ) * d| ≤
          2 / |(r : ℝ) * d| := div_le_div_of_nonneg_right hfloor (abs_nonneg _)
      _ ≤ 2 := by
        have hdenabs : (1 : ℝ) ≤ |(r : ℝ) * d| := by
          rw [abs_of_pos (by positivity)]
          exact hden
        apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hdenabs)).2
        nlinarith
  have hmain : X * (d : ℝ)⁻¹ = (hi - lo) / ((r : ℝ) * d) := by
    dsimp [X]
    field_simp
  have hrem : S.remainder d =
      (((S.objects.filter (fun n => d ∣ n)).card : ℝ) -
        (hi - lo) / ((r : ℝ) * d)) := by
    unfold SieveData.remainder
    rw [hsum, hprod]
    simp only [S, apSieveData]
    rw [hmain]
  have hcount' :
      |(((S.objects.filter (fun n => d ∣ n)).card : ℝ) -
        ((⌊hi⌋₊ : ℝ) - ⌊lo⌋₊) / ((r : ℝ) * d))| ≤ 2 := by
    rw [hfilter]
    simpa only [Nat.cast_mul] using hcount
  rw [hrem]
  calc
    |((S.objects.filter (fun n => d ∣ n)).card : ℝ) -
        (hi - lo) / ((r : ℝ) * d)| =
      |((((S.objects.filter (fun n => d ∣ n)).card : ℝ) -
        ((⌊hi⌋₊ : ℝ) - ⌊lo⌋₊) / ((r : ℝ) * d)) +
        (((⌊hi⌋₊ : ℝ) - ⌊lo⌋₊) / ((r : ℝ) * d) -
          (hi - lo) / ((r : ℝ) * d)))| := by ring_nf
    _ ≤ |((S.objects.filter (fun n => d ∣ n)).card : ℝ) -
          ((⌊hi⌋₊ : ℝ) - ⌊lo⌋₊) / ((r : ℝ) * d)| +
        |((⌊hi⌋₊ : ℝ) - ⌊lo⌋₊) / ((r : ℝ) * d) -
          (hi - lo) / ((r : ℝ) * d)| := abs_add_le _ _
    _ ≤ 4 := by linarith [hcount', hscaled]

def reciprocalPrimeSum (y : ℝ) : ℝ :=
  Finset.sum (primesUpTo y) (fun p : ℕ => (p : ℝ)⁻¹)

lemma reciprocalPrimeSum_shell (w : ℝ) (hw : 1 < w) :
    Finset.sum ((primesUpTo (w ^ 2)).filter (fun p : ℕ => w < (p : ℝ)))
      (fun p : ℕ => (p : ℝ)⁻¹) = reciprocalPrimeSum (w ^ 2) - reciprocalPrimeSum w := by
  have hw2 : w ≤ w ^ 2 := by nlinarith [sq_nonneg (w - 1)]
  let P : Finset ℕ := primesUpTo (w ^ 2)
  let Q : Finset ℕ := primesUpTo w
  have hsub : Q ⊆ P := by
    intro p hp
    apply mem_primesUpTo.mpr
    rcases mem_primesUpTo.mp hp with ⟨hpp, hpw⟩
    exact ⟨hpp, hpw.trans hw2⟩
  have hsmall : P.filter (fun p : ℕ => (p : ℝ) ≤ w) = Q := by
    ext p
    simp only [Finset.mem_filter]
    change (p ∈ primesUpTo (w ^ 2) ∧ (p : ℝ) ≤ w) ↔ p ∈ primesUpTo w
    rw [mem_primesUpTo, mem_primesUpTo]
    constructor
    · rintro ⟨⟨hpp, _⟩, hpw⟩
      exact ⟨hpp, hpw⟩
    · rintro ⟨hpp, hpw⟩
      exact ⟨⟨hpp, hpw.trans hw2⟩, hpw⟩
  have hlarge : P.filter (fun p : ℕ => w < (p : ℝ)) =
      P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ w) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => lt_iff_not_ge
  let f : ℕ → ℝ := fun p => (p : ℝ)⁻¹
  have hsplit' :
      Finset.sum Q f + Finset.sum (P.filter (fun p : ℕ => w < (p : ℝ))) f =
        Finset.sum P f := by
    rw [← hsmall, hlarge]
    exact Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ w) f
  have hrec :
      reciprocalPrimeSum (w ^ 2) - reciprocalPrimeSum w =
        Finset.sum (P.filter (fun p : ℕ => w < (p : ℝ))) f := by
    dsimp [reciprocalPrimeSum, P, Q, f]
    linarith [hsplit']
  exact hrec.symm

lemma apSieve_density_bounds (K : ℝ)
    (hM : ∀ y : ℝ, 2 ≤ y →
      |reciprocalPrimeSum y - Real.log (Real.log y)| ≤ K)
    (hK : 0 ≤ K) (z X lo hi : ℝ) (r a : ℕ)
    (hX : 0 ≤ X) (hz : 1 < z) :
    0 < 2 * K + 10 ∧
      (apSieveData z X lo hi r a hX).densityBounds z (1 / 2) (2 * K + 10) := by
  let C : ℝ := 2 * K + 10
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨hC, hz, by norm_num, ?_, ?_⟩
  · intro p hp
    rcases apSieve_prime_not_dvd hp with ⟨hpp, hpz, _⟩
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      have hinv := (inv_le_inv₀ hppos (by norm_num : (0 : ℝ) < 2)).2 hp2
      norm_num at hinv
      nlinarith
    have hnonneg : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hppos.le
    have hupper : (p : ℝ)⁻¹ ≤ 1 - 1 / 2 := by norm_num; linarith
    exact ⟨hpz, hnonneg, hupper⟩
  · intro w hw
    let shellS : Finset ℕ := (apSievePrimes z r).filter
      (fun p => w < (p : ℝ) ∧ (p : ℝ) ≤ w ^ 2)
    change Finset.sum shellS (fun p : ℕ => (p : ℝ)⁻¹) ≤ C
    let smallPrimes : Finset ℕ := Finset.Icc 1 3
    have hsubset (hsmall : w < 2) : shellS ⊆ smallPrimes := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, ⟨_, hpw2⟩⟩
      rcases apSieve_prime_not_dvd hpS with ⟨hpp, _, _⟩
      have hp2 : 2 ≤ p := hpp.two_le
      have hp1 : 1 ≤ p := by omega
      have hp3r : (p : ℝ) < 4 := by nlinarith
      have hp3nat : p < 4 := by exact_mod_cast hp3r
      have hp3 : p ≤ 3 := by omega
      exact Finset.mem_Icc.mpr ⟨hp1, hp3⟩
    by_cases hsmall : w < 2
    · have hsum₁ :
          Finset.sum shellS (fun p : ℕ => (p : ℝ)⁻¹) ≤
            Finset.sum smallPrimes (fun p : ℕ => (p : ℝ)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsubset hsmall)
          (by intro p hp hpn; positivity)
      have hsum₂ :
          Finset.sum smallPrimes (fun p : ℕ => (p : ℝ)⁻¹) ≤
            Finset.sum smallPrimes (fun _ : ℕ => (1 : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        have hpPos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp1)
        have hp1r : (1 : ℝ) ≤ p := by exact_mod_cast hp1
        rw [inv_le_one₀ hpPos]
        exact hp1r
      have hcard : Finset.sum smallPrimes (fun _ : ℕ => (1 : ℝ)) = 3 := by
        simp [smallPrimes]
      -- The small-w case is bounded directly by the three possible integers.
      have hsimp :
          Finset.sum shellS (fun p : ℕ => (p : ℝ)⁻¹) ≤ 3 :=
        hsum₁.trans (hsum₂.trans_eq hcard)
      have hC3 : (3 : ℝ) ≤ C := by dsimp [C]; linarith
      exact le_trans hsimp hC3
    · have hw2 : 2 ≤ w := le_of_not_gt hsmall
      have hsumS :
          Finset.sum shellS (fun p : ℕ => (p : ℝ)⁻¹) ≤
            Finset.sum ((primesUpTo (w ^ 2)).filter (fun p : ℕ => w < (p : ℝ)))
              (fun p : ℕ => (p : ℝ)⁻¹) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, ⟨hpw, hpw2⟩⟩
          rcases apSieve_prime_not_dvd hpS with ⟨hpp, _, _⟩
          exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpp, hpw2⟩, hpw⟩
        · intro p hp hpn
          positivity
      rw [reciprocalPrimeSum_shell w hw] at hsumS
      have hmw := hM w hw2
      have hmw2 := hM (w ^ 2) (by nlinarith [hw2])
      rw [abs_le] at hmw hmw2
      have hlog : Real.log (Real.log (w ^ 2)) - Real.log (Real.log w) = Real.log 2 := by
        have hwlog : Real.log (w ^ 2) = 2 * Real.log w := by
          rw [Real.log_pow]
          norm_num
        rw [hwlog, Real.log_mul (by norm_num) (ne_of_gt (Real.log_pos hw))]
        ring
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at h
        exact h
      unfold reciprocalPrimeSum at hsumS hmw hmw2
      have hshell :
          (∑ p ∈ shellS, (p : ℝ)⁻¹) ≤ 2 * K + 1 := by
        linarith [hsumS, hmw.1, hmw2.2, hlog, hlog2]
      dsimp [C]
      linarith [hshell]

lemma apSieve_rough_iff {z : ℝ} {r a n : ℕ} (hn : 0 < n)
    (hcop : Nat.Coprime a r) (hres : n % r = a % r)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ r → (p : ℝ) ≤ z) :
    rough z n ↔ ∀ p ∈ apSievePrimes z r, ¬ p ∣ n := by
  have hcopnr : Nat.Coprime n r := by
    have hmodcop : (n % r).Coprime r := by
      rw [hres]
      exact (ZMod.coprime_mod_iff_coprime a r).2 hcop
    exact (ZMod.coprime_mod_iff_coprime n r).1 hmodcop
  constructor
  · intro hrough p hp hpn
    rcases apSieve_prime_not_dvd hp with ⟨hpp, hpz, _⟩
    have hlarge := hrough.2 p hpp hpn
    exact (not_le_of_gt hlarge) hpz
  · intro hrough
    refine ⟨hn, ?_⟩
    intro p hpp hpn
    by_contra hpnot
    have hpz : (p : ℝ) ≤ z := le_of_not_gt hpnot
    by_cases hprdiv : p ∣ r
    · have hdivgcd : p ∣ Nat.gcd n r := Nat.dvd_gcd hpn hprdiv
      rw [Nat.coprime_iff_gcd_eq_one.mp hcopnr] at hdivgcd
      have hple : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdivgcd
      have hp2 : 2 ≤ p := hpp.two_le
      omega
    · have hmem : p ∈ apSievePrimes z r := by
        apply Finset.mem_filter.mpr
        exact ⟨mem_primesUpTo.mpr ⟨hpp, hpz⟩, hprdiv⟩
      exact (hrough p hmem) hpn

lemma apSieve_sifted_count (z lo hi : ℝ) (r a : ℕ)
    (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) (hr : 0 < r)
    (hcop : Nat.Coprime a r)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ r → (p : ℝ) ≤ z) :
    (apSieveData z ((hi - lo) / r) lo hi r a
      (div_nonneg (sub_nonneg.mpr hlohi) (by positivity))).sifted =
      ((Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter
        (fun n => rough z n ∧ n % r = a % r)).card := by
  let X : ℝ := (hi - lo) / r
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let S : SieveData ℕ := apSieveData z X lo hi r a hX
  have hrough {n : ℕ} (hn : n ∈ S.objects) :
      (∀ p ∈ S.primes, ¬ S.bad p n) ↔ rough z n := by
    rcases Finset.mem_filter.mp hn with ⟨_, hres⟩
    exact (apSieve_rough_iff (by
      have hloN : (1 : ℕ) ≤ ⌊lo⌋₊ :=
        (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr (by simpa using hlo)
      have : ⌊lo⌋₊ < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      omega) hcop hres hpr).symm
  have hsum :
      S.sifted =
        ((S.objects.filter (fun n => rough z n)).card : ℝ) := by
    unfold SieveData.sifted
    calc
      (∑ n ∈ S.objects, if ∀ p ∈ S.primes, ¬ S.bad p n then S.weight n else 0) =
          ∑ n ∈ S.objects, if rough z n then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        have hiff := hrough hn
        have hiff' :
            (∀ p ∈ apSievePrimes z r, ¬ p ∣ n) ↔ rough z n := by
          simpa [S, apSieveData, SieveData.bad] using hiff
        simpa [S, SieveData.weight, apSieveData, SieveData.bad, hiff']
      _ = ((S.objects.filter (fun n => rough z n)).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
  have hfilter :
      S.objects.filter (fun n => rough z n) =
        (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter
          (fun n => rough z n ∧ n % r = a % r) := by
    ext n
    simp [S, SieveData.objects, apSieveData, and_comm]
    tauto
  rw [show (apSieveData z ((hi - lo) / r) lo hi r a
      (div_nonneg (sub_nonneg.mpr hlohi) (by positivity))).sifted = S.sifted by rfl]
  rw [hsum, hfilter]

lemma apSieve_product_totient (z : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ r → (p : ℝ) ≤ z) :
    Finset.prod (apSievePrimes z r) (fun p : ℕ => 1 - (p : ℝ)⁻¹) =
      sieveProduct z * (r : ℝ) / (Nat.totient r : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  let E : ℝ := Finset.prod r.primeFactors (fun p : ℕ => 1 - (p : ℝ)⁻¹)
  let Q : ℝ := Finset.prod (apSievePrimes z r) (fun p : ℕ => 1 - (p : ℝ)⁻¹)
  have hcommon : (primesUpTo z).filter (fun p => p ∣ r) = r.primeFactors := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hpz, hprdiv⟩
      exact Nat.Prime.mem_primeFactors (mem_primesUpTo.mp hpz).1 hprdiv hr0
    · intro hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hprdiv, _⟩
      exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpp, hpr p hpp hprdiv⟩, hprdiv⟩
  have hsplit :
      Finset.prod ((primesUpTo z).filter (fun p : ℕ => p ∣ r))
          (fun p : ℕ => 1 - (p : ℝ)⁻¹) *
        Finset.prod ((primesUpTo z).filter (fun p : ℕ => ¬ p ∣ r))
          (fun p : ℕ => 1 - (p : ℝ)⁻¹) = sieveProduct z := by
    simpa [sieveProduct] using
      (Finset.prod_filter_mul_prod_filter_not (primesUpTo z)
        (fun p : ℕ => p ∣ r) (fun p : ℕ => 1 - (p : ℝ)⁻¹))
  have hdecomp : E * Q = sieveProduct z := by
    simpa [E, Q, apSievePrimes, hcommon] using hsplit
  have hphiQ := Nat.totient_eq_mul_prod_factors r
  have hphiCast := congrArg (Rat.castHom ℝ) hphiQ
  have hphi : (Nat.totient r : ℝ) = (r : ℝ) * E := by
    simpa [E, Rat.cast_prod] using hphiCast
  have hEpos : 0 < E := by
    apply Finset.prod_pos
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have h := (inv_le_inv₀ hppos (by norm_num : (0 : ℝ) < 2)).2 hp2
      norm_num at h
      exact h
    linarith
  have hEr : E ≠ 0 := ne_of_gt hEpos
  have hrr : (r : ℝ) ≠ 0 := by positivity
  have hsolve : Q = E⁻¹ * sieveProduct z := by
    calc
      Q = (E * Q) / E := by field_simp [hEr]
      _ = sieveProduct z / E := by rw [hdecomp]
      _ = E⁻¹ * sieveProduct z := by ring
  calc
    Finset.prod (apSievePrimes z r) (fun p : ℕ => 1 - (p : ℝ)⁻¹) = Q := rfl
    _ = E⁻¹ * sieveProduct z := hsolve
    _ = sieveProduct z * (r : ℝ) / (Nat.totient r : ℝ) := by
      rw [hphi]
      field_simp [hrr, hEr]

lemma apSieve_remainderSum_bound (z lo hi : ℝ) (r a : ℕ)
    (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) (hr : 1 ≤ r) (D : ℝ) (hD : 1 ≤ D) :
    (apSieveData z ((hi - lo) / r) lo hi r a
      (div_nonneg (sub_nonneg.mpr hlohi) (by positivity))).remainderSum D ≤ 4 * (D + 1) := by
  let X : ℝ := (hi - lo) / r
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let S : SieveData ℕ := apSieveData z X lo hi r a hX
  have hcard : (S.products D).card ≤ ⌊D⌋₊ + 1 := by
    have hsub : S.products D ⊆ Finset.Icc 0 ⌊D⌋₊ := by
      intro d hd
      have hd' := (Finset.mem_filter.mp hd).1
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hd').2⟩
    calc
      (S.products D).card ≤ (Finset.Icc 0 ⌊D⌋₊).card := Finset.card_le_card hsub
      _ = ⌊D⌋₊ + 1 := by simp
  have hcardReal : ((S.products D).card : ℝ) ≤ D + 1 := by
    have hcast : ((S.products D).card : ℝ) ≤ (⌊D⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    have hfloor : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le (by linarith)
    linarith
  have hsum :
      (∑ d ∈ S.products D, |S.remainder d|) ≤
        ∑ _d ∈ S.products D, (4 : ℝ) := by
    apply Finset.sum_le_sum
    intro d hd
    exact apSieve_remainder_error z lo hi r a hlo hlohi hr D hd
  have hsum' : S.remainderSum D ≤ 4 * (S.products D).card := by
    unfold SieveData.remainderSum
    calc
      (∑ d ∈ S.products D, |S.remainder d|) ≤
          ∑ _d ∈ S.products D, (4 : ℝ) := hsum
      _ = 4 * (S.products D).card := by simp [mul_comm]
  have hmain : S.remainderSum D ≤ 4 * (D + 1) := by
    calc
      S.remainderSum D ≤ 4 * (S.products D).card := hsum'
      _ ≤ 4 * (D + 1) := by nlinarith [hcardReal]
  simpa [S, X, SieveData.remainderSum, apSieveData] using hmain

lemma log_div_sqrt_tendsto_zero :
    Tendsto (fun t : ℝ => Real.log t / Real.sqrt t) atTop (nhds 0) := by
  have hsmall : (fun t : ℝ => Real.log (Real.sqrt t)) =o[atTop]
      (fun t : ℝ => Real.sqrt t) :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_sqrt_atTop
  have hquot := hsmall.tendsto_div_nhds_zero
  have hmul : Tendsto (fun t : ℝ => 2 * (Real.log (Real.sqrt t) / Real.sqrt t))
      atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hquot
  have heq : (fun t : ℝ => Real.log t / Real.sqrt t) =ᶠ[atTop]
      fun t => 2 * (Real.log (Real.sqrt t) / Real.sqrt t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_sqrt ht.le]
    ring
  exact hmul.congr' heq.symm

lemma eventually_rpow_lt_exp_sqrt (B : ℝ) (hB : 0 < B) :
    ∀ᶠ t : ℝ in atTop, 1 < t ∧ t ^ B < Real.exp (Real.sqrt t) := by
  have hratio := log_div_sqrt_tendsto_zero
  have heps : ∀ᶠ t : ℝ in atTop, Real.log t / Real.sqrt t < 1 / (B + 1) :=
    hratio.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [eventually_gt_atTop (1 : ℝ), heps] with t ht hratio'
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 (by linarith)
  have hratioInv : Real.log t / Real.sqrt t < (B + 1)⁻¹ := by
    simpa [one_div] using hratio'
  have hfrac : B * (Real.log t / Real.sqrt t) < 1 := by
    calc
      B * (Real.log t / Real.sqrt t) < B * (B + 1)⁻¹ :=
        mul_lt_mul_of_pos_left hratioInv hB
      _ < 1 := (div_lt_one₀ (by linarith)).2 (by nlinarith)
  have hlog : B * Real.log t < Real.sqrt t := by
    have hfrac' : (B * Real.log t) / Real.sqrt t < 1 := by
      convert hfrac using 1 <;> ring
    simpa using (div_lt_iff₀ hsqrt).mp hfrac'
  have hpow : t ^ B = Real.exp (Real.log t * B) :=
    Real.rpow_def_of_pos (by linarith) B
  refine ⟨ht, ?_⟩
  rw [hpow]
  exact Real.exp_lt_exp.mpr (by nlinarith)

lemma sieveProduct_pos (z : ℝ) : 0 < sieveProduct z := by
  unfold sieveProduct
  apply Finset.prod_pos
  intro p hp
  have hpp : p.Prime := (mem_primesUpTo.mp hp).1
  have hp2 : 2 ≤ p := hpp.two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hpPos : (0 : ℝ) < p := by linarith
  have hinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ hpPos).2 hp1
  linarith

theorem RoughResidueIntervalTask_proof : RoughResidueIntervalTask := by
  intro hc hs b C B A eta hb hC hB hA heta
  obtain ⟨Km, hMraw⟩ := hc.mertens.1
  have hKm : 0 ≤ Km := by
    have hM2 := hMraw 2 (by norm_num)
    exact le_trans (abs_nonneg _) hM2
  have hM : ∀ y : ℝ, 2 ≤ y →
      |reciprocalPrimeSum y - Real.log (Real.log y)| ≤ Km := by
    simpa [reciprocalPrimeSum] using hMraw
  let Cs : ℝ := 2 * Km + 10
  have hCs : 0 < Cs := by dsimp [Cs]; linarith
  obtain ⟨K, hK, h₀, hBlock⟩ := hs.block (1 / 2) Cs (by norm_num) hCs
  let c : ℝ := A + |Real.log K| + 1
  have hcpos : 0 < c := by dsimp [c]; positivity
  let H : ℝ → ℕ := fun t => 2 * Nat.ceil (c * Real.log t)
  have hH₀ : ∀ᶠ t : ℝ in atTop, h₀ ≤ H t := by
    have hlogLarge : ∀ᶠ t : ℝ in atTop, (h₀ : ℝ) / c ≤ Real.log t :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((h₀ : ℝ) / c))
    filter_upwards [hlogLarge] with t ht
    have hceil : c * Real.log t ≤ (Nat.ceil (c * Real.log t) : ℝ) := Nat.le_ceil _
    have hHcast : (H t : ℝ) = 2 * (Nat.ceil (c * Real.log t) : ℝ) := by simp [H]
    have hreal : (h₀ : ℝ) ≤ (H t : ℝ) := by
      rw [hHcast]
      have hmul : (h₀ : ℝ) ≤ c * Real.log t := by
        have hmul' := (div_le_iff₀ hcpos).mp ht
        nlinarith
      have hnonneg : 0 ≤ (Nat.ceil (c * Real.log t) : ℝ) := Nat.cast_nonneg _
      have hsmall : (h₀ : ℝ) ≤ (Nat.ceil (c * Real.log t) : ℝ) := hmul.trans hceil
      nlinarith [hsmall, hnonneg]
    exact_mod_cast hreal
  have hlogratio := log_div_sqrt_tendsto_zero
  have hinvsqrt : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hratioLimit :
      Tendsto (fun t : ℝ => 8 * c * (Real.log t / Real.sqrt t) +
        10 * (Real.sqrt t)⁻¹) atTop (nhds 0) := by
    have h₁ : Tendsto (fun t : ℝ => 8 * c * (Real.log t / Real.sqrt t))
        atTop (nhds 0) := by simpa using (tendsto_const_nhds.mul hlogratio)
    have h₂ : Tendsto (fun t : ℝ => 10 * (Real.sqrt t)⁻¹)
        atTop (nhds 0) := by simpa using (tendsto_const_nhds.mul hinvsqrt)
    simpa using h₁.add h₂
  have hratioSmall : ∀ᶠ t : ℝ in atTop,
      8 * c * (Real.log t / Real.sqrt t) + 10 * (Real.sqrt t)⁻¹ < eta / 2 :=
    hratioLimit.eventually (Iio_mem_nhds (by positivity))
  have hLevelBound : ∀ᶠ t : ℝ in atTop,
      ((4 * H t + 2 : ℕ) : ℝ) * Real.sqrt t ≤ eta / 2 * t := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hratioSmall] with t ht hratio
    have htpos : 0 < t := by linarith
    have hspos : 0 < Real.sqrt t := Real.sqrt_pos.2 htpos
    have hsq : Real.sqrt t * Real.sqrt t = t := by
      simpa [pow_two] using Real.sq_sqrt (by linarith : 0 ≤ t)
    have hceil0 : 0 ≤ c * Real.log t :=
      mul_nonneg hcpos.le (Real.log_pos ht).le
    have hceilUpper : (Nat.ceil (c * Real.log t) : ℝ) ≤ c * Real.log t + 1 :=
      (Nat.ceil_lt_add_one hceil0).le
    have hHcast : (H t : ℝ) = 2 * (Nat.ceil (c * Real.log t) : ℝ) := by simp [H]
    have hlevelCast : ((4 * H t + 2 : ℕ) : ℝ) = 4 * (H t : ℝ) + 2 := by
      norm_num [Nat.cast_add, Nat.cast_mul]
    have hlevelNat : ((4 * H t + 2 : ℕ) : ℝ) ≤ 8 * c * Real.log t + 10 := by
      rw [hlevelCast, hHcast]
      nlinarith
    have hscaleEq : (8 * c * Real.log t + 10) * Real.sqrt t =
        t * (8 * c * (Real.log t / Real.sqrt t) + 10 * (Real.sqrt t)⁻¹) := by
      have htne : t ≠ 0 := ne_of_gt htpos
      have hsne : Real.sqrt t ≠ 0 := hspos.ne'
      field_simp [htne, hsne]
      nlinarith [hsq]
    calc
      ((4 * H t + 2 : ℕ) : ℝ) * Real.sqrt t ≤
          (8 * c * Real.log t + 10) * Real.sqrt t :=
        mul_le_mul_of_nonneg_right hlevelNat (Real.sqrt_nonneg _)
      _ = t * (8 * c * (Real.log t / Real.sqrt t) + 10 * (Real.sqrt t)⁻¹) := hscaleEq
      _ ≤ t * (eta / 2) := mul_le_mul_of_nonneg_left hratio.le (by linarith)
      _ = eta / 2 * t := by ring
  have hlinear : Tendsto (fun t : ℝ => (eta / 2) * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity : 0 < eta / 2)).2 tendsto_id
  have hconstExp : ∀ᶠ t : ℝ in atTop, 8 * K ≤ Real.exp (eta / 2 * t) :=
    (Real.tendsto_exp_atTop.comp hlinear).eventually (eventually_ge_atTop (8 * K))
  have hpowBound : ∀ᶠ t : ℝ in atTop, t ^ B < Real.exp (Real.sqrt t) := by
    filter_upwards [eventually_rpow_lt_exp_sqrt B hB] with t ht
    exact ht.2
  have hbase : ∀ᶠ t : ℝ in atTop, Real.exp 1 ≤ t :=
    eventually_ge_atTop (Real.exp 1)
  let GoodT : ℝ → Prop := fun t => Real.exp 1 ≤ t ∧ h₀ ≤ H t ∧
        ((4 * H t + 2 : ℕ) : ℝ) * Real.sqrt t ≤ eta / 2 * t ∧
        8 * K ≤ Real.exp (eta / 2 * t) ∧ t ^ B < Real.exp (Real.sqrt t)
  have hgoodT : ∀ᶠ t : ℝ in atTop, GoodT t := by
    filter_upwards [hbase, hH₀, hLevelBound, hconstExp, hpowBound]
      with t h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  have hgoodX : ∀ᶠ x : ℝ in atTop, GoodT (Real.log x) :=
    Real.tendsto_log_atTop.eventually hgoodT
  filter_upwards [eventually_gt_atTop (1 : ℝ), hgoodX] with x hx hgood
  let t : ℝ := Real.log x
  let h : ℕ := H t
  let z : ℝ := Real.exp (Real.sqrt t)
  have htbase : Real.exp 1 ≤ t := by simpa [t] using hgood.1
  have htpos : 0 < t := by have := Real.exp_pos 1; linarith
  have ht1 : 1 < t := by have := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1); linarith
  have hhle : h₀ ≤ h := by simpa [h, t] using hgood.2.1
  have hlevel : ((4 * h + 2 : ℕ) : ℝ) * Real.sqrt t ≤ eta / 2 * t := by
    simpa [h, t] using hgood.2.2.1
  have hconst : 8 * K ≤ Real.exp (eta / 2 * t) := by simpa [t] using hgood.2.2.2.1
  have hmod : t ^ B < z := by simpa [z, t] using hgood.2.2.2.2
  have hz : 1 < z := by dsimp [z]; exact Real.one_lt_exp_iff.mpr (Real.sqrt_pos.2 htpos)
  have hEven : Even h := by
    refine ⟨Nat.ceil (c * Real.log t), ?_⟩
    simp [h, H, two_mul]
  have hcoeff : K * Real.exp (-(h : ℝ)) ≤ t ^ (-A) := by
    have htlog : 1 ≤ Real.log t := by
      have hh := Real.log_le_log (Real.exp_pos 1) htbase
      simpa using hh
    have hceil : c * Real.log t ≤ (Nat.ceil (c * Real.log t) : ℝ) := Nat.le_ceil _
    have hHcast : (h : ℝ) = 2 * (Nat.ceil (c * Real.log t) : ℝ) := by simp [h, H]
    have hlogK : Real.log K ≤ |Real.log K| := le_abs_self _
    have hcoeffLog : Real.log K - (h : ℝ) ≤ -A * Real.log t := by
      rw [hHcast]
      dsimp [c] at hceil ⊢
      have hAlog : 0 ≤ A * Real.log t := mul_nonneg hA.le (by linarith)
      have hAbLog : 0 ≤ |Real.log K| * (Real.log t - 1) :=
        mul_nonneg (abs_nonneg _) (sub_nonneg.mpr htlog)
      nlinarith [hceil, hlogK, hAlog, hAbLog]
    have hKexp : K = Real.exp (Real.log K) := (Real.exp_log hK).symm
    have hprodExp : K * Real.exp (-(h : ℝ)) =
        Real.exp (Real.log K - (h : ℝ)) := by
      calc
        K * Real.exp (-(h : ℝ)) = Real.exp (Real.log K) * Real.exp (-(h : ℝ)) :=
          congrArg (fun y : ℝ => y * Real.exp (-(h : ℝ))) hKexp
        _ = Real.exp (Real.log K + -(h : ℝ)) := by rw [← Real.exp_add]
        _ = _ := by congr 1 <;> ring
    have hpow : t ^ (-A) = Real.exp (-A * Real.log t) := by
      rw [Real.rpow_def_of_pos htpos (-A)]
      congr 1 <;> ring
    rw [hprodExp, hpow]
    exact Real.exp_le_exp.mpr hcoeffLog
  have hD : 1 ≤ z ^ (4 * h + 2) := by
    apply one_le_pow₀
    exact le_of_lt hz
  have hDexp : z ^ (4 * h + 2) ≤ Real.exp (eta / 2 * t) := by
    have hpow : z ^ (4 * h + 2) =
        Real.exp (Real.sqrt t * ((4 * h + 2 : ℕ) : ℝ)) := by
      dsimp [z]
      rw [← Real.rpow_natCast, ← Real.exp_mul]
    rw [hpow]
    exact Real.exp_le_exp.mpr (by nlinarith [hlevel])
  have hDrem : 4 * K * (z ^ (4 * h + 2) + 1) ≤ x ^ eta := by
    have hDge : 1 ≤ z ^ (4 * h + 2) := hD
    have hDplus : z ^ (4 * h + 2) + 1 ≤ 2 * z ^ (4 * h + 2) := by linarith
    have hfirst : 4 * K * (z ^ (4 * h + 2) + 1) ≤
        8 * K * z ^ (4 * h + 2) := by
      calc
        4 * K * (z ^ (4 * h + 2) + 1) ≤
            4 * K * (2 * z ^ (4 * h + 2)) :=
          mul_le_mul_of_nonneg_left hDplus (by positivity : 0 ≤ 4 * K)
        _ = 8 * K * z ^ (4 * h + 2) := by ring
    have hsecond : 8 * K * z ^ (4 * h + 2) ≤
        Real.exp (eta / 2 * t) * Real.exp (eta / 2 * t) := by
      calc
        8 * K * z ^ (4 * h + 2) ≤ Real.exp (eta / 2 * t) * z ^ (4 * h + 2) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
        _ ≤ Real.exp (eta / 2 * t) * Real.exp (eta / 2 * t) :=
          mul_le_mul_of_nonneg_left hDexp (by positivity)
    have hexp : Real.exp (eta / 2 * t) * Real.exp (eta / 2 * t) =
        Real.exp (eta * t) := by rw [← Real.exp_add]; congr 1 <;> ring
    have hxpow : x ^ eta = Real.exp (eta * t) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < x) eta]
      congr 1 <;> ring
    rw [hxpow, ← hexp]
    exact hfirst.trans hsecond
  intro lo hi r a hlo horder hhi hrNat hrBound hcop
  have hxpow : 1 < x ^ b := Real.one_lt_rpow hx hb
  have hlo1 : 1 ≤ lo := (le_of_lt hxpow).trans hlo
  have hrpos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hrNat
  have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hrNat
  have hrBoundT : (r : ℝ) ≤ t ^ B := by simpa [t, Analytic.L] using hrBound
  have hrLtZ : (r : ℝ) < z := lt_of_le_of_lt hrBoundT hmod
  have hprimeR : ∀ p : ℕ, p.Prime → p ∣ r → (p : ℝ) ≤ z := by
    intro p hp hpd
    have hr0 : r ≠ 0 := by omega
    have hpNat : p ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hpd
    have hpR : (p : ℝ) ≤ r := by exact_mod_cast hpNat
    exact hpR.trans hrLtZ.le
  let X : ℝ := (hi - lo) / r
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let S : SieveData ℕ := apSieveData z X lo hi r a hX
  have hDen : S.densityBounds z (1 / 2) Cs := by
    have h := (apSieve_density_bounds Km hM hKm z X lo hi r a hX hz).2
    simpa [S, X, Cs, apSieveData] using h
  have hcount : S.sifted =
      ((Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter
        (fun n => rough z n ∧ n % r = a % r)).card := by
    simpa [S, X, apSieveData] using
      apSieve_sifted_count z lo hi r a hlo1 horder hrpos hcop hprimeR
  have hprod : S.product = sieveProduct z * (r : ℝ) / (Nat.totient r : ℝ) := by
    simpa [S, SieveData.product, apSieveData] using
      apSieve_product_totient z r hrNat hprimeR
  have hrCastPos : 0 < (r : ℝ) := by exact_mod_cast hrpos
  have hphiPos : 0 < (Nat.totient r : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hrpos)
  let M : ℝ := (hi - lo) * sieveProduct z / (Nat.totient r : ℝ)
  have hmain : S.X * S.product = M := by
    rw [show S.X = X by rfl, hprod]
    dsimp [M, X]
    field_simp [hrCastPos.ne', hphiPos.ne']
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr horder) (sieveProduct_pos z).le) hphiPos.le
  let D : ℝ := z ^ (4 * h + 2)
  have hD : 1 ≤ D := by simpa [D] using (show 1 ≤ z ^ (4 * h + 2) from one_le_pow₀ hz.le)
  have hrem : S.remainderSum D ≤ 4 * (D + 1) := by
    simpa [S, X, D, apSieveData] using
      apSieve_remainderSum_bound z lo hi r a hlo1 horder hrNat D hD
  have hblockData := hBlock ℕ S z hDen
  have hblockPair := (hblockData.2 h hhle hEven).1
  have hcountErr :
      |(((Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter
          (fun n => rough z n ∧ n % r = a % r)).card : ℝ) - M| ≤
        K * Real.exp (-(h : ℝ)) * M + K * S.remainderSum D := by
    calc
      |(((Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter
          (fun n => rough z n ∧ n % r = a % r)).card : ℝ) - M| =
          |S.sifted - S.X * S.product| := by rw [← hcount, ← hmain]
      _ ≤ K * Real.exp (-(h : ℝ)) * S.X * S.product + K * S.remainderSum D := hblockPair
      _ = K * Real.exp (-(h : ℝ)) * M + K * S.remainderSum D := by
        rw [← hmain]
        ring
  have hcoeffTerm : K * Real.exp (-(h : ℝ)) * M ≤ M * t ^ (-A) := by
    calc
      K * Real.exp (-(h : ℝ)) * M = (K * Real.exp (-(h : ℝ))) * M := by ring
      _ ≤ t ^ (-A) * M := mul_le_mul_of_nonneg_right hcoeff hMnonneg
      _ = M * t ^ (-A) := by ring
  have hremTerm : K * S.remainderSum D ≤ x ^ eta := by
    calc
      K * S.remainderSum D ≤ K * (4 * (D + 1)) :=
        mul_le_mul_of_nonneg_left hrem hK.le
      _ = 4 * K * (D + 1) := by ring
      _ ≤ x ^ eta := hDrem
  have hfinal :
      |(((Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter
          (fun n => rough z n ∧ n % r = a % r)).card : ℝ) - M| ≤
        M * t ^ (-A) + x ^ eta := by
    calc
      _ ≤ K * Real.exp (-(h : ℝ)) * M + K * S.remainderSum D := hcountErr
      _ ≤ M * t ^ (-A) + x ^ eta := add_le_add hcoeffTerm hremTerm
  exact hfinal

end Erdos821.P8Res

end
end

-- Source module Erdos821.P5.Basic
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

@[simp] theorem norm_mellin (n t : ℝ) : ‖mellin n t‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]

@[simp] theorem mellin_one (t : ℝ) : mellin 1 t = 1 := by
  simp [Blueprint.Analytic.mellin]

theorem mellin_mul (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    mellin (a * b) t = mellin a t * mellin b t := by
  simp [Blueprint.Analytic.mellin, Real.log_mul ha.ne' hb.ne', mul_add, Complex.exp_add]

theorem mellin_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : mellin (∏ i ∈ s, f i) t = ∏ i ∈ s, mellin (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      mellin_mul _ _ _ (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_pos (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem continuous_mellin (n : ℝ) : Continuous (mellin n) := by
  unfold Blueprint.Analytic.mellin
  fun_prop

theorem continuous_dp (s : Finset ℕ) (c : ℕ → ℂ) : Continuous (dp s c) := by
  unfold dp
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_mellin n))

end Erdos821.P5Core

end
end

-- Source module Erdos821.P8.ProxyCells
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

def logIndex (delta : ℝ) (n : ℕ) : ℤ := ⌈Real.log n / delta⌉ - 1

def logCellAt (delta : ℝ) (j : ℤ) : Finset ℕ :=
  Finset.Ioc ⌊Real.exp ((j : ℝ) * delta)⌋₊
    ⌊Real.exp (((j : ℝ) + 1) * delta)⌋₊

lemma logCell_eq_index (x S : ℝ) (n : ℕ) :
    logCell x S n = logCellAt (L x ^ (-S)) (logIndex (L x ^ (-S)) n) := rfl

lemma cell_width_pos {x : ℝ} (hx : 1 < x) (S : ℝ) : 0 < L x ^ (-S) :=
  Real.rpow_pos_of_pos (Real.log_pos hx) _

lemma mem_logCellAt_iff (delta : ℝ) (j : ℤ) (n : ℕ) :
    n ∈ logCellAt delta j ↔ 0 < n ∧ (j : ℝ) * delta < Real.log n ∧
      Real.log n ≤ ((j : ℝ) + 1) * delta := by
  unfold logCellAt
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    refine ⟨hn, ?_, ?_⟩
    · exact (Real.lt_log_iff_exp_lt hnr).mpr
        ((Nat.floor_lt' (ne_of_gt hn)).mp hlo)
    · exact (Real.log_le_iff_le_exp hnr).mpr
        ((Nat.le_floor_iff' (ne_of_gt hn)).mp hhi)
  · rintro ⟨hn, hlo, hhi⟩
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    exact ⟨(Nat.floor_lt' (ne_of_gt hn)).mpr ((Real.lt_log_iff_exp_lt hnr).mp hlo),
      (Nat.le_floor_iff' (ne_of_gt hn)).mpr ((Real.log_le_iff_le_exp hnr).mp hhi)⟩

lemma logIndex_eq_of_mem {delta : ℝ} (hdelta : 0 < delta) {j : ℤ} {n : ℕ}
    (hn : n ∈ logCellAt delta j) : logIndex delta n = j := by
  rcases (mem_logCellAt_iff delta j n).mp hn with ⟨_, hlo, hhi⟩
  have hceil : ⌈Real.log n / delta⌉ = j + 1 := by
    apply Int.ceil_eq_iff.mpr
    simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right]
    exact ⟨(lt_div_iff₀ hdelta).mpr hlo, (div_le_iff₀ hdelta).mpr hhi⟩
  unfold logIndex
  rw [hceil]
  omega

lemma mem_assigned_logCell {delta : ℝ} (hdelta : 0 < delta) {n : ℕ}
    (hn : 0 < n) : n ∈ logCellAt delta (logIndex delta n) := by
  rw [mem_logCellAt_iff]
  have hb := Int.ceil_eq_iff.mp (rfl : ⌈Real.log n / delta⌉ = ⌈Real.log n / delta⌉)
  refine ⟨hn, ?_, ?_⟩
  · simpa only [logIndex, Int.cast_sub, Int.cast_one] using (lt_div_iff₀ hdelta).mp hb.1
  · simpa only [logIndex, Int.cast_sub, Int.cast_one, sub_add_cancel] using
      (div_le_iff₀ hdelta).mp hb.2

lemma mem_logCell_self {x : ℝ} (hx : 1 < x) (S : ℝ) {n : ℕ} (hn : 0 < n) :
    n ∈ logCell x S n := by
  rw [logCell_eq_index]
  exact mem_assigned_logCell (cell_width_pos hx S) hn

lemma logCell_eq_of_mem {x : ℝ} (hx : 1 < x) (S : ℝ) {m n : ℕ}
    (hm : m ∈ logCell x S n) : logCell x S m = logCell x S n := by
  rw [logCell_eq_index] at hm
  have hi := logIndex_eq_of_mem (cell_width_pos hx S) hm
  simp only [logCell_eq_index, hi]

lemma abs_log_sub_le_width {x : ℝ} (hx : 1 < x) (S : ℝ) {m n : ℕ}
    (hn : 0 < n) (hm : m ∈ logCell x S n) :
    |Real.log m - Real.log n| ≤ L x ^ (-S) := by
  rw [logCell_eq_index] at hm
  have hn' := mem_assigned_logCell (cell_width_pos hx S) hn
  rcases (mem_logCellAt_iff _ _ m).mp hm with ⟨_, hmlo, hmhi⟩
  rcases (mem_logCellAt_iff _ _ n).mp hn' with ⟨_, hnlo, hnhi⟩
  simp only [add_mul, one_mul] at hmhi hnhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma proxyConstant_eq_of_mem (I : FactorTest) {x : ℝ} (hx : 1 < x) (S : ℝ)
    {m n : ℕ} (hm : m ∈ logCell x S n) :
    proxyConstant I x S m = proxyConstant I x S n := by
  simp only [proxyConstant, proxyDenominator, logCell_eq_of_mem hx S hm]

lemma logCell_eq_or_disjoint {x : ℝ} (hx : 1 < x) (S : ℝ) (m n : ℕ) :
    logCell x S m = logCell x S n ∨ Disjoint (logCell x S m) (logCell x S n) := by
  by_cases heq : logCell x S m = logCell x S n
  · exact Or.inl heq
  · right
    apply Finset.disjoint_left.mpr
    intro k hkm hkn
    exact heq ((logCell_eq_of_mem hx S hkm).symm.trans (logCell_eq_of_mem hx S hkn))

lemma proxyDenominator_pos_iff (x S : ℝ) (n : ℕ) :
    0 < proxyDenominator x S n ↔ ∃ m ∈ logCell x S n, rough (W x) m := by
  simp only [proxyDenominator, Finset.card_pos, Finset.filter_nonempty_iff]

lemma test_nonneg (I : FactorTest) (x : ℝ) (n : ℕ) : 0 ≤ test I x n := by
  cases I with
  | prime => simp only [test]; split_ifs <;> norm_num
  | rough gamma => simp only [test]; split_ifs <;> norm_num

lemma test_le_one (I : FactorTest) (x : ℝ) (n : ℕ) : test I x n ≤ 1 := by
  cases I with
  | prime => simp only [test]; split_ifs <;> norm_num
  | rough gamma => simp only [test]; split_ifs <;> norm_num

lemma proxyConstant_nonneg (I : FactorTest) (x S : ℝ) (n : ℕ) :
    0 ≤ proxyConstant I x S n := by
  unfold proxyConstant
  exact div_nonneg (Finset.sum_nonneg (fun m _ => test_nonneg I x m)) (by positivity)

lemma proxy_nonneg (I : FactorTest) (x S : ℝ) (n : ℕ) : 0 ≤ proxy I x S n := by
  unfold proxy
  split_ifs
  · exact proxyConstant_nonneg I x S n
  · exact le_rfl

lemma test_sum_le_denominator (I : FactorTest) (x S : ℝ) (n : ℕ)
    (hsubset : ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m) :
    (∑ m ∈ logCell x S n, test I x m) ≤ (proxyDenominator x S n : ℝ) := by
  calc
    (∑ m ∈ logCell x S n, test I x m) ≤
        ∑ m ∈ logCell x S n, (if rough (W x) m then 1 else 0 : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hr : rough (W x) m
      · simpa only [hr, ite_true] using test_le_one I x m
      · have hz : test I x m = 0 := by
          by_contra h
          exact hr (hsubset m hm h)
        simp only [hr, ite_false, hz, le_refl]
    _ = (proxyDenominator x S n : ℝ) := by
      rw [← Finset.sum_filter]
      simp [proxyDenominator]

lemma proxyConstant_le_one (I : FactorTest) (x S : ℝ) (n : ℕ)
    (hden : 0 < proxyDenominator x S n)
    (hsubset : ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m) :
    proxyConstant I x S n ≤ 1 := by
  unfold proxyConstant
  apply (div_le_one (by exact_mod_cast hden)).mpr
  exact test_sum_le_denominator I x S n hsubset

lemma proxy_le_one (I : FactorTest) (x S : ℝ) (n : ℕ)
    (hden : 0 < proxyDenominator x S n)
    (hsubset : ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m) :
    proxy I x S n ≤ 1 := by
  unfold proxy
  split_ifs
  · exact proxyConstant_le_one I x S n hden hsubset
  · norm_num

/-- Full-cell matching is exact before any interval truncation. -/
theorem proxy_full_cell_sum (I : FactorTest) {x : ℝ} (hx : 1 < x) (S : ℝ) (n : ℕ)
    (hden : 0 < proxyDenominator x S n) :
    (∑ m ∈ logCell x S n, proxy I x S m) = ∑ m ∈ logCell x S n, test I x m := by
  have hdenr : (proxyDenominator x S n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hden)
  calc
    (∑ m ∈ logCell x S n, proxy I x S m) =
        ∑ m ∈ logCell x S n, if rough (W x) m then proxyConstant I x S n else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [proxy, proxyConstant_eq_of_mem I hx S hm]
    _ = (proxyDenominator x S n : ℝ) * proxyConstant I x S n := by
      rw [← Finset.sum_filter]
      simp [proxyDenominator, nsmul_eq_mul]
    _ = ∑ m ∈ logCell x S n, test I x m := by
      unfold proxyConstant
      field_simp

theorem proxy_full_cell_difference (I : FactorTest) {x : ℝ} (hx : 1 < x) (S : ℝ) (n : ℕ)
    (hden : 0 < proxyDenominator x S n) :
    (∑ m ∈ logCell x S n, (test I x m - proxy I x S m)) = 0 := by
  rw [Finset.sum_sub_distrib, proxy_full_cell_sum I hx S n hden, sub_self]

theorem proxy_full_cell_complex_difference (I : FactorTest) {x : ℝ} (hx : 1 < x)
    (S : ℝ) (n : ℕ) (hden : 0 < proxyDenominator x S n) :
    (∑ m ∈ logCell x S n, ((test I x m - proxy I x S m : ℝ) : ℂ)) = 0 := by
  exact_mod_cast proxy_full_cell_difference I hx S n hden

theorem proxyDifference_norm_le_one (I : FactorTest) (x S lo hi : ℝ) (n : ℕ)
    (hden : 0 < proxyDenominator x S n)
    (hsubset : ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m) :
    ‖proxyDifference I x S lo hi n‖ ≤ 1 := by
  have htn := test_nonneg I x n
  have htu := test_le_one I x n
  have hpn := proxy_nonneg I x S n
  have hpu := proxy_le_one I x S n hden hsubset
  have hd : |test I x n - proxy I x S n| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  unfold proxyDifference
  split_ifs
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hd
  · simp

theorem proxyDifference_norm_le_one_on_range (I : FactorTest) (x S lo hi : ℝ) (n : ℕ)
    (hcell : lo ≤ (n : ℝ) → (n : ℝ) ≤ hi →
      0 < proxyDenominator x S n ∧
        ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m) :
    ‖proxyDifference I x S lo hi n‖ ≤ 1 := by
  by_cases hn : lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi
  · rcases hcell hn.1 hn.2 with ⟨hden, hsubset⟩
    exact proxyDifference_norm_le_one I x S lo hi n hden hsubset
  · simp [proxyDifference, hn]

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.ProxySupport
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

lemma sqrt_lt_linear_sub_one {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z)
    (hlarge : (2 / a + 2) ^ 2 ≤ z) : Real.sqrt z < a * z - 1 := by
  have hk : 0 ≤ 2 / a + 2 := by positivity
  have hs : 2 / a + 2 ≤ Real.sqrt z := (Real.le_sqrt hk hz).mpr hlarge
  have hdiv : 2 / a ≤ Real.sqrt z := by linarith
  have hmul : 2 ≤ Real.sqrt z * a := (div_le_iff₀ ha).mp hdiv
  have hmain : 2 * Real.sqrt z ≤ a * z := calc
    2 * Real.sqrt z ≤ (Real.sqrt z * a) * Real.sqrt z :=
      mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg z)
    _ = a * (Real.sqrt z * Real.sqrt z) := by ring
    _ = a * z := by rw [Real.mul_self_sqrt hz]
  have hdiv0 : 0 ≤ 2 / a := by positivity
  linarith

lemma eventually_sqrt_log_lt_linear (a : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ 1 ≤ L x ∧ Real.sqrt (L x) < a * L x - 1 := by
  have hlog : ∀ᶠ x : ℝ in atTop, max 1 ((2 / a + 2) ^ 2) ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlog] with x hx hL
  have hL1 : 1 ≤ L x := (le_max_left _ _).trans hL
  exact ⟨hx, hL1, sqrt_lt_linear_sub_one ha (by linarith)
    ((le_max_right _ _).trans hL)⟩

theorem eventually_W_lt_rpow (a : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, W x < x ^ a := by
  filter_upwards [eventually_sqrt_log_lt_linear a ha] with x hx
  rw [W, Real.rpow_def_of_pos (by linarith [hx.1]), Real.exp_lt_exp]
  have hlin : Real.sqrt (L x) < a * L x := by linarith [hx.2.2]
  simpa only [L, mul_comm] using hlin

theorem eventually_W_le_rpow_exponent_ge (a : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, ∀ gamma : ℝ, a ≤ gamma → W x ≤ x ^ gamma := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_W_lt_rpow a ha] with x hx hW
  intro gamma hgamma
  exact hW.le.trans (Real.rpow_le_rpow_of_exponent_le hx.le hgamma)

theorem eventually_cell_members_gt_W (a S : ℝ) (ha : 0 < a) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, x ^ a ≤ (n : ℝ) →
      ∀ m ∈ logCell x S n, W x < (m : ℝ) := by
  filter_upwards [eventually_sqrt_log_lt_linear a ha] with x hx
  intro n hsize m hm
  have hx0 : 0 < x := by linarith [hx.1]
  have hnr : 0 < (n : ℝ) := (Real.rpow_pos_of_pos hx0 a).trans_le hsize
  have hn : 0 < n := by exact_mod_cast hnr
  have hmr : 0 < (m : ℝ) := by
    rw [logCell_eq_index] at hm
    exact_mod_cast ((mem_logCellAt_iff _ _ m).mp hm).1
  have hwidth : L x ^ (-S) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx.2.1 (by linarith)
  have hlogn : a * L x ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le hnr).mpr
    simpa only [L, Real.rpow_def_of_pos hx0, mul_comm] using hsize
  have hclose := (abs_le.mp (abs_log_sub_le_width hx.1 S hn hm)).1
  have hlogm : Real.sqrt (L x) < Real.log m := by linarith [hx.2.2]
  exact (Real.lt_log_iff_exp_lt hmr).mp hlogm

lemma rough_of_prime_of_lt {y : ℝ} {n : ℕ} (hn : n.Prime) (hy : y < (n : ℝ)) :
    rough y n := by
  refine ⟨hn.pos, ?_⟩
  intro p hp hpn
  have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp hn).mp hpn
  simpa only [heq] using hy

lemma rough_mono_cutoff {y z : ℝ} {n : ℕ} (hyz : y ≤ z) (hn : rough z n) :
    rough y n := by
  exact ⟨hn.1, fun p hp hpn => hyz.trans_lt (hn.2 p hp hpn)⟩

/-- The support inclusion is uniform in every allowed exponent bin. -/
theorem eventually_test_supported_on_cells (b kappa S : ℝ) (hb : 0 < b) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (n : ℕ), TestAllowed b kappa I →
      x ^ (b / 4) ≤ (n : ℝ) →
      ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m := by
  filter_upwards [eventually_cell_members_gt_W (b / 4) S (by linarith) hS,
    eventually_W_le_rpow_exponent_ge b hb] with x hcell hpow
  intro I n hallowed hn m hm htest
  cases I with
  | prime =>
      have hp : m.Prime := by
        by_contra hp
        simp only [test, hp, ite_false, ne_eq, not_true_eq_false] at htest
      exact rough_of_prime_of_lt hp (hcell n hn m hm)
  | rough gamma =>
      change b ≤ gamma ∧ gamma ≤ 1 / 2 - kappa at hallowed
      have hr : rough (x ^ gamma) m := by
        by_contra hr
        simp only [test, hr, ite_false, ne_eq, not_true_eq_false] at htest
      exact rough_mono_cutoff (hpow gamma hallowed.1) hr

theorem eventually_proxy_bounds_given_denominator (b kappa S : ℝ)
    (hb : 0 < b) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (n : ℕ), TestAllowed b kappa I →
      x ^ (b / 4) ≤ (n : ℝ) → 0 < proxyDenominator x S n →
      0 ≤ proxyConstant I x S n ∧ proxyConstant I x S n ≤ 1 ∧
        0 ≤ proxy I x S n ∧ proxy I x S n ≤ 1 := by
  filter_upwards [eventually_test_supported_on_cells b kappa S hb hS] with x hs
  intro I n hallowed hn hden
  have hsupport := hs I n hallowed hn
  exact ⟨proxyConstant_nonneg I x S n, proxyConstant_le_one I x S n hden hsupport,
    proxy_nonneg I x S n, proxy_le_one I x S n hden hsupport⟩

/-- The uniform coefficient bound requires denominator positivity only inside the range. -/
theorem eventually_proxy_difference_bound (b kappa S : ℝ) (hb : 0 < b) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (lo hi : ℝ), TestAllowed b kappa I →
      x ^ (b / 4) ≤ lo →
      (∀ n : ℕ, lo ≤ (n : ℝ) → (n : ℝ) ≤ hi → 0 < proxyDenominator x S n) →
      ∀ n : ℕ, ‖proxyDifference I x S lo hi n‖ ≤ 1 := by
  filter_upwards [eventually_test_supported_on_cells b kappa S hb hS] with x hs
  intro I lo hi hallowed hlo hden n
  apply proxyDifference_norm_le_one_on_range
  intro hnlo hnhi
  exact ⟨hden n hnlo hnhi, hs I n hallowed (hlo.trans hnlo)⟩

theorem eventually_log_power_lt_W (B : ℝ) (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop, L x ^ B < W x := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).bound
    (show 0 < (2 * B)⁻¹ by positivity)
  have hbase : ∀ᶠ z : ℝ in atTop, 1 ≤ z ∧ B * Real.log z < Real.sqrt z := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with z hz hbnd
    have hz0 : 0 < z := by linarith
    have hbnd' : Real.log z ≤ (2 * B)⁻¹ * z ^ (1 / 2 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hz),
        abs_of_nonneg (Real.rpow_nonneg hz0.le _)] using hbnd
    have hB0 : B ≠ 0 := ne_of_gt hB
    have hscaled : B * Real.log z ≤ (1 / 2 : ℝ) * Real.sqrt z := calc
      B * Real.log z ≤ B * ((2 * B)⁻¹ * z ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hbnd' hB.le
      _ = (1 / 2 : ℝ) * Real.sqrt z := by
        rw [Real.sqrt_eq_rpow]
        field_simp
    exact ⟨hz, by have := Real.sqrt_pos.mpr hz0; linarith⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hbase] with x hx
  have hL0 : 0 < L x := zero_lt_one.trans_le hx.1
  rw [Real.rpow_def_of_pos hL0, W, Real.exp_lt_exp]
  simpa only [L, mul_comm] using hx.2

lemma rough_coprime_small_modulus {y : ℝ} {n r : ℕ}
    (hr : 0 < r) (hsmall : (r : ℝ) ≤ y) (hn : rough y n) : Nat.Coprime n r := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpr
  have hle : (p : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd hr hpr
  exact (not_lt_of_ge (hle.trans hsmall)) (hn.2 p hp hpn)

lemma principal_character_eq_one_of_rough {x : ℝ} {n r : ℕ}
    (hr : 0 < r) (hsmall : (r : ℝ) ≤ W x) (hn : rough (W x) n) :
    (1 : DirichletCharacter ℂ r) (n : ZMod r) = 1 :=
  MulChar.one_apply ((ZMod.isUnit_iff_coprime n r).mpr
    (rough_coprime_small_modulus hr hsmall hn))

theorem eventually_proxy_difference_rough_support (b kappa S : ℝ)
    (hb : 0 < b) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (lo hi : ℝ), TestAllowed b kappa I →
      x ^ (b / 4) ≤ lo → ∀ n : ℕ,
        proxyDifference I x S lo hi n ≠ 0 → rough (W x) n := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_test_supported_on_cells b kappa S hb hS] with x hx hs
  intro I lo hi hallowed hlo n hne
  have hnrange : lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi := by
    by_contra h
    simp only [proxyDifference, h, ite_false, ne_eq, not_true_eq_false] at hne
  have hsize : x ^ (b / 4) ≤ (n : ℝ) := hlo.trans hnrange.1
  have hn0 : 0 < n := by
    exact_mod_cast (Real.rpow_pos_of_pos (by linarith : 0 < x) (b / 4)).trans_le hsize
  by_contra hr
  have ht0 : test I x n = 0 := by
    by_contra ht
    exact hr (hs I n hallowed hsize n (mem_logCell_self hx S hn0) ht)
  have hp0 : proxy I x S n = 0 := by simp only [proxy, hr, ite_false]
  simp [proxyDifference, hnrange, ht0, hp0] at hne

theorem eventually_principal_character_difference (b kappa B S : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (lo hi : ℝ) (r : ℕ),
      TestAllowed b kappa I → x ^ (b / 4) ≤ lo → 0 < r → (r : ℝ) ≤ L x ^ B →
      ∀ n : ℕ, (1 : DirichletCharacter ℂ r) (n : ZMod r) *
        proxyDifference I x S lo hi n = proxyDifference I x S lo hi n := by
  filter_upwards [eventually_log_power_lt_W B hB,
    eventually_proxy_difference_rough_support b kappa S hb hS] with x hmod hs
  intro I lo hi r hallowed hlo hr hsmall n
  by_cases hz : proxyDifference I x S lo hi n = 0
  · simp only [hz, mul_zero]
  · rw [principal_character_eq_one_of_rough hr (hsmall.trans hmod.le)
      (hs I lo hi hallowed hlo n hz), one_mul]

theorem eventually_principal_cell_cancellation (b kappa B S : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (n r : ℕ), TestAllowed b kappa I →
      x ^ (b / 4) ≤ (n : ℝ) → 0 < r → (r : ℝ) ≤ L x ^ B →
      0 < proxyDenominator x S n →
      (∑ m ∈ logCell x S n, (1 : DirichletCharacter ℂ r) (m : ZMod r) *
        ((test I x m - proxy I x S m : ℝ) : ℂ)) = 0 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_log_power_lt_W B hB,
    eventually_test_supported_on_cells b kappa S hb hS] with x hx hmod hs
  intro I n r hallowed hn hr hsmall hden
  have heq : (∑ m ∈ logCell x S n, (1 : DirichletCharacter ℂ r) (m : ZMod r) *
      ((test I x m - proxy I x S m : ℝ) : ℂ)) =
      ∑ m ∈ logCell x S n, ((test I x m - proxy I x S m : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hrough : rough (W x) m
    · rw [principal_character_eq_one_of_rough hr (hsmall.trans hmod.le) hrough, one_mul]
    · have ht0 : test I x m = 0 := by
        by_contra ht
        exact hrough (hs I n hallowed hn m hm ht)
      simp only [proxy, hrough, ite_false, ht0, sub_self, Complex.ofReal_zero, mul_zero]
  rw [heq]
  exact proxy_full_cell_complex_difference I hx S n hden

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.MellinVariation
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

def mellinWeight (y u : ℝ) : ℂ := mellin y u / (y : ℂ)

lemma mellinWeight_eq_exp {y : ℝ} (hy : 0 < y) (u : ℝ) :
    mellinWeight y u = Complex.exp ((Complex.I * (u : ℂ) - 1) * (Real.log y : ℂ)) := by
  unfold mellinWeight Blueprint.Analytic.mellin
  have hexp : Complex.exp (Real.log y : ℂ) = (y : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hy]
  rw [div_eq_mul_inv, ← hexp, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

lemma norm_mellinWeight {y : ℝ} (hy : 0 < y) (u : ℝ) :
    ‖mellinWeight y u‖ = y⁻¹ := by
  unfold mellinWeight
  rw [norm_div]
  have hm : ‖mellin y u‖ = 1 := by
    simp [Blueprint.Analytic.mellin, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [hm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, one_div]

lemma mellinWeight_mul_exp_log_sub {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (u : ℝ) :
    mellinWeight y u = mellinWeight z u *
      Complex.exp ((Complex.I * (u : ℂ) - 1) * ((Real.log y - Real.log z : ℝ) : ℂ)) := by
  rw [mellinWeight_eq_exp hy, mellinWeight_eq_exp hz, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_mellin_slope (u : ℝ) : ‖Complex.I * (u : ℂ) - 1‖ ≤ 1 + |u| := by
  calc
    ‖Complex.I * (u : ℂ) - 1‖ ≤ ‖Complex.I * (u : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + |u| := by simp [Complex.norm_real, Real.norm_eq_abs, add_comm]

theorem mellinWeight_variation {y z delta : ℝ} (hy : 0 < y) (hz : 0 < z) (u : ℝ)
    (hclose : |Real.log y - Real.log z| ≤ delta)
    (hsmall : (1 + |u|) * delta ≤ 1) :
    ‖mellinWeight y u - mellinWeight z u‖ ≤ 2 * (1 + |u|) * delta / z := by
  let v : ℂ := (Complex.I * (u : ℂ) - 1) * ((Real.log y - Real.log z : ℝ) : ℂ)
  have harg : ‖v‖ ≤ (1 + |u|) * delta := by
    dsimp only [v]
    rw [norm_mul]
    apply mul_le_mul (norm_mellin_slope u)
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using hclose
    · exact norm_nonneg _
    · positivity
  have he : ‖Complex.exp v - 1‖ ≤ 2 * ((1 + |u|) * delta) :=
    (Complex.norm_exp_sub_one_le (harg.trans hsmall)).trans
      (mul_le_mul_of_nonneg_left harg (by norm_num))
  have hfactor : mellinWeight y u - mellinWeight z u =
      mellinWeight z u * (Complex.exp v - 1) := by
    rw [mellinWeight_mul_exp_log_sub hy hz]
    dsimp only [v]
    ring
  rw [hfactor, norm_mul, norm_mellinWeight hz]
  calc
    z⁻¹ * ‖Complex.exp v - 1‖ ≤ z⁻¹ * (2 * ((1 + |u|) * delta)) :=
      mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hz.le)
    _ = 2 * (1 + |u|) * delta / z := by rw [div_eq_mul_inv]; ring

theorem eventually_mellin_small_argument (B S : ℝ) (hB : 0 < B) (hBS : B < S) :
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, |u| ≤ L x ^ B → (1 + |u|) * L x ^ (-S) ≤ 1 := by
  have ht : Tendsto (fun x : ℝ => L x ^ (-(S - B))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < S - B)).comp Real.tendsto_log_atTop
  have hsmall : ∀ᶠ x : ℝ in atTop, L x ^ (B - S) ≤ (1 / 2 : ℝ) := by
    filter_upwards [ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx
    simpa only [neg_sub] using hx.le
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hsmall, hL] with x hx hLx
  intro u hu
  have hL0 : 0 < L x := zero_lt_one.trans_le hLx
  have hpow1 : 1 ≤ L x ^ B := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hLx hB.le
  have hcoef : 1 + |u| ≤ 2 * L x ^ B := by linarith
  calc
    (1 + |u|) * L x ^ (-S) ≤ (2 * L x ^ B) * L x ^ (-S) :=
      mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL0.le _)
    _ = 2 * L x ^ (B - S) := by
      simp only [mul_assoc, ← Real.rpow_add hL0, sub_eq_add_neg]
    _ ≤ 1 := by linarith

theorem mellin_cell_variation {x : ℝ} (hx : 1 < x) (S u : ℝ) {m n : ℕ}
    (hn : 0 < n) (hm : m ∈ logCell x S n) (hsmall : (1 + |u|) * L x ^ (-S) ≤ 1) :
    ‖mellinWeight m u - mellinWeight n u‖ ≤ 2 * (1 + |u|) * L x ^ (-S) / (m : ℝ) := by
  have hm0 : 0 < m := by
    rw [logCell_eq_index] at hm
    exact ((mem_logCellAt_iff _ _ m).mp hm).1
  have hclose : |Real.log (n : ℝ) - Real.log (m : ℝ)| ≤ L x ^ (-S) := by
    simpa only [abs_sub_comm] using abs_log_sub_le_width hx S hn hm
  rw [norm_sub_rev]
  exact mellinWeight_variation (by exact_mod_cast hn) (by exact_mod_cast hm0) u hclose hsmall

lemma norm_weighted_sum_zero_sum (s : Finset ℕ) (c w : ℕ → ℂ) (z : ℂ) (M : ℕ → ℝ)
    (hzero : (∑ n ∈ s, c n) = 0) (hc : ∀ n ∈ s, ‖c n‖ ≤ 1)
    (hw : ∀ n ∈ s, ‖w n - z‖ ≤ M n) :
    ‖∑ n ∈ s, c n * w n‖ ≤ ∑ n ∈ s, M n := by
  have heq : (∑ n ∈ s, c n * w n) = ∑ n ∈ s, c n * (w n - z) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]
  rw [heq]
  calc
    ‖∑ n ∈ s, c n * (w n - z)‖ ≤ ∑ n ∈ s, ‖c n * (w n - z)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, M n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (hc n hn) (hw n hn) (norm_nonneg _) (by norm_num)

lemma norm_cell_difference_le_one (I : FactorTest) {x : ℝ} (hx : 1 < x) (S : ℝ) (n : ℕ)
    (hden : 0 < proxyDenominator x S n)
    (hsubset : ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m)
    {m : ℕ} (hm : m ∈ logCell x S n) :
    ‖((test I x m - proxy I x S m : ℝ) : ℂ)‖ ≤ 1 := by
  have hc := proxyConstant_le_one I x S n hden hsubset
  have hp1 : proxy I x S m ≤ 1 := by
    unfold proxy
    split_ifs
    · rw [proxyConstant_eq_of_mem I hx S hm]
      exact hc
    · norm_num
  have hp0 := proxy_nonneg I x S m
  have ht0 := test_nonneg I x m
  have ht1 := test_le_one I x m
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The weighted error is controlled by the cell's actual harmonic mass. -/
theorem norm_proxy_full_cell_mellin_le (I : FactorTest) {x : ℝ} (hx : 1 < x)
    (S u : ℝ) (n : ℕ) (hn : 0 < n) (hden : 0 < proxyDenominator x S n)
    (hsubset : ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m)
    (hsmall : (1 + |u|) * L x ^ (-S) ≤ 1) :
    ‖∑ m ∈ logCell x S n, ((test I x m - proxy I x S m : ℝ) : ℂ) *
      mellin m u / (m : ℂ)‖ ≤
      2 * (1 + |u|) * L x ^ (-S) * (∑ m ∈ logCell x S n, (m : ℝ)⁻¹) := by
  have hbound := norm_weighted_sum_zero_sum (logCell x S n)
    (fun m => ((test I x m - proxy I x S m : ℝ) : ℂ)) (fun m => mellinWeight m u)
    (mellinWeight n u) (fun m => 2 * (1 + |u|) * L x ^ (-S) / (m : ℝ))
    (proxy_full_cell_complex_difference I hx S n hden)
    (fun m hm => norm_cell_difference_le_one I hx S n hden hsubset hm)
    (fun m hm => mellin_cell_variation hx S u hn hm hsmall)
  calc
    ‖∑ m ∈ logCell x S n, ((test I x m - proxy I x S m : ℝ) : ℂ) *
        mellin m u / (m : ℂ)‖ ≤
        ∑ m ∈ logCell x S n, 2 * (1 + |u|) * L x ^ (-S) / (m : ℝ) := by
      simpa only [mellinWeight, mul_div_assoc, Complex.ofReal_natCast] using hbound
    _ = 2 * (1 + |u|) * L x ^ (-S) *
        (∑ m ∈ logCell x S n, (m : ℝ)⁻¹) := by
      simp only [div_eq_mul_inv, Finset.mul_sum]

/-- A truncated cell has a direct harmonic-mass bound without count cancellation. -/
theorem norm_proxy_subcell_mellin_le (I : FactorTest) {x : ℝ} (hx : 1 < x)
    (S u : ℝ) (n : ℕ) (hden : 0 < proxyDenominator x S n)
    (hsubset : ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m)
    (s : Finset ℕ) (hs : s ⊆ logCell x S n) :
    ‖∑ m ∈ s, ((test I x m - proxy I x S m : ℝ) : ℂ) *
      mellin m u / (m : ℂ)‖ ≤ ∑ m ∈ s, (m : ℝ)⁻¹ := by
  calc
    ‖∑ m ∈ s, ((test I x m - proxy I x S m : ℝ) : ℂ) * mellin m u / (m : ℂ)‖ ≤
        ∑ m ∈ s, ‖((test I x m - proxy I x S m : ℝ) : ℂ) * mellin m u / (m : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m ∈ s, (m : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      have hmcell := hs hm
      have hm0 : 0 < m := by
        rw [logCell_eq_index] at hmcell
        exact ((mem_logCellAt_iff _ _ m).mp hmcell).1
      have hw : ‖mellin m u / (m : ℂ)‖ = (m : ℝ)⁻¹ := by
        simpa only [mellinWeight, Complex.ofReal_natCast] using
          norm_mellinWeight (by exact_mod_cast hm0 : 0 < (m : ℝ)) u
      rw [mul_div_assoc, norm_mul, hw]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (norm_cell_difference_le_one I hx S n hden hsubset (hs hm)) (by positivity)

theorem eventually_principal_cell_mellin_bound (b kappa B S : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hBS : B < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (n r : ℕ) (u : ℝ), TestAllowed b kappa I →
      x ^ (b / 4) ≤ (n : ℝ) → 0 < r → (r : ℝ) ≤ L x ^ B → |u| ≤ L x ^ B →
      0 < proxyDenominator x S n →
      ‖∑ m ∈ logCell x S n, ((test I x m - proxy I x S m : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ r) (m : ZMod r) * mellin m u / (m : ℂ)‖ ≤
        2 * (1 + |u|) * L x ^ (-S) * (∑ m ∈ logCell x S n, (m : ℝ)⁻¹) := by
  have hS : 0 < S := hB.trans hBS
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_log_power_lt_W B hB,
    eventually_test_supported_on_cells b kappa S hb hS,
    eventually_mellin_small_argument B S hB hBS] with x hx hmod hs harg
  intro I n r u hallowed hn hr hsmall hu hden
  have hn0 : 0 < n := by
    exact_mod_cast (Real.rpow_pos_of_pos (by linarith : 0 < x) (b / 4)).trans_le hn
  have hsubset := hs I n hallowed hn
  have heq : (∑ m ∈ logCell x S n, ((test I x m - proxy I x S m : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ r) (m : ZMod r) * mellin m u / (m : ℂ)) =
      ∑ m ∈ logCell x S n, ((test I x m - proxy I x S m : ℝ) : ℂ) *
        mellin m u / (m : ℂ) := by
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hrough : rough (W x) m
    · rw [principal_character_eq_one_of_rough hr (hsmall.trans hmod.le) hrough, mul_one]
    · have ht0 : test I x m = 0 := by
        by_contra ht
        exact hrough (hsubset m hm ht)
      simp [proxy, hrough, ht0]
  rw [heq]
  exact norm_proxy_full_cell_mellin_le I hx S u n hn0 hden hsubset (harg u hu)

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8Np.ActualTestNonprincipal
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Np
open Blueprint Blueprint.Analytic

/-- The actual-test branch of proxy discrepancy. Enumerate rough integers by
nondecreasing prime lists and use Siegel--Walfisz on the last prime interval,
then partial summation for the Mellin weight. This statement includes all
characters modulo a logarithmically bounded modulus, including imprimitive
ones, and the saving exponent A is independent of the twist/modulus bound B. -/
def ActualTestNonprincipalTask : Prop :=
  ClassicalInputs → ∀ b kappa B A : ℝ,
    0 < b → 0 < kappa → kappa < 1 / 50 → 0 < B → 0 < A →
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (lo hi u : ℝ) (r : ℕ)
      (chi : DirichletCharacter ℂ r),
      TestAllowed b kappa I → x ^ (b / 4) ≤ lo → lo ≤ hi → hi ≤ x ^ (2 : ℕ) →
      1 ≤ r → (r : ℝ) ≤ L x ^ B → chi ≠ 1 → |u| ≤ L x ^ B →
      ‖∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
        (test I x n : ℂ) * chi (n : ZMod r) * mellin n u / (n : ℂ)‖ ≤ L x ^ (-A)

private noncomputable def characterWeight {r : ℕ} (chi : DirichletCharacter ℂ r)
    (u : ℝ) (n : ℕ) : ℂ :=
  chi (n : ZMod r) * mellin n u / (n : ℂ)

private def lastPrimeLower (y lo : ℝ) (m : ℕ) : ℕ :=
  max (⌊y⌋₊ + 1) (max ⌈lo / (m : ℝ)⌉₊ (Nat.maxPrimeFac m))

private def lastPrimeUpper (hi : ℝ) (m : ℕ) : ℕ := ⌊hi / (m : ℝ)⌋₊

private def lastPrimeSet (y lo hi : ℝ) (m : ℕ) : Finset ℕ :=
  if rough y m then
    (Finset.Icc (lastPrimeLower y lo m) (lastPrimeUpper hi m)).filter Nat.Prime
  else ∅

private lemma characterWeight_mul {r : ℕ} (chi : DirichletCharacter ℂ r)
    (u : ℝ) (m q : ℕ) (hm : 0 < m) (hq : 0 < q) :
    characterWeight chi u (m * q) = characterWeight chi u m * characterWeight chi u q := by
  unfold characterWeight
  simp only [map_mul, Nat.cast_mul,
    Erdos821.P5Core.mellin_mul (m : ℝ) (q : ℝ) u (by exact_mod_cast hm) (by exact_mod_cast hq)]
  ring

private lemma mem_nat_interval {lo hi : ℝ} (hhi : 0 ≤ hi) (n : ℕ) :
    n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ ↔ lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi := by
  simp only [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hhi]

/-- Split each rough integer at its greatest prime factor.  The q-fiber is an
interval of primes; in particular, the condition `q ≥ maxPrimeFac m` handles
repeated largest factors without a squarefree assumption. -/
private theorem rough_characterWeight_reindex {y lo hi u : ℝ} {r : ℕ}
    (chi : DirichletCharacter ℂ r) (hy : 0 ≤ y) (hlo : 1 < lo) (hhi : lo ≤ hi) :
    (∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough y), characterWeight chi u n) =
      ∑ m ∈ Finset.Icc 1 ⌊hi⌋₊,
        characterWeight chi u m * ∑ q ∈ lastPrimeSet y lo hi m, characterWeight chi u q := by
  classical
  let S := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough y)
  let M := Finset.Icc 1 ⌊hi⌋₊
  let Q := lastPrimeSet y lo hi
  let T := M.biUnion fun m => (Q m).image fun q => (m, q)
  have hhi0 : 0 ≤ hi := le_trans (by linarith) hhi
  let hmapData : ∀ n, n ∈ S → Σ m : ℕ, {q : ℕ // q ∈ Q m} := fun n hn => by
    let q := Nat.maxPrimeFac n
    let m := n / q
    have hnI : n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ := (Finset.mem_filter.mp hn).1
    have hnR : rough y n := (Finset.mem_filter.mp hn).2
    have hnr : (1 : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le hlo ((mem_nat_interval hhi0 n).mp hnI).1
    have hn1 : 1 < n := by exact_mod_cast hnr
    have hqP : q.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
    have hqd : q ∣ n := Nat.maxPrimeFac_dvd
    have hqle : q ≤ n := Nat.le_of_dvd (by omega) hqd
    have hmpos : 0 < m := Nat.div_pos hqle hqP.pos
    have hmprod : m * q = n := Nat.div_mul_cancel hqd
    have hmrough : rough y m := by
      refine ⟨hmpos, ?_⟩
      intro p hp hpm
      have hmn : m ∣ n := by
        rw [← hmprod]
        exact dvd_mul_of_dvd_left (dvd_refl m) q
      exact hnR.2 p hp (dvd_trans hpm hmn)
    have hqgt : y < (q : ℝ) := hnR.2 q hqP hqd
    have hqcut : ⌊y⌋₊ + 1 ≤ q := by
      by_contra h
      have hqfloor : q ≤ ⌊y⌋₊ := by omega
      have hqleR : (q : ℝ) ≤ y := (show (q : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hqfloor).trans (Nat.floor_le hy)
      exact (not_lt_of_ge hqleR) hqgt
    have hmax : Nat.maxPrimeFac m ≤ q := by
      have heq : q = max (Nat.maxPrimeFac m) q := by
        calc
          q = Nat.maxPrimeFac n := rfl
          _ = Nat.maxPrimeFac (m * q) := by rw [hmprod]
          _ = max (Nat.maxPrimeFac m) (Nat.maxPrimeFac q) :=
            Nat.maxPrimeFac_mul (by omega) hqP.ne_zero
          _ = max (Nat.maxPrimeFac m) q := by rw [hqP.maxPrimeFac_eq_self]
      exact max_eq_right_iff.mp heq.symm
    have hdivlo : lo / (m : ℝ) ≤ (q : ℝ) := by
      apply (div_le_iff₀ (by exact_mod_cast hmpos)).2
      have hncast : (n : ℝ) = (m : ℝ) * (q : ℝ) := by
        exact_mod_cast hmprod.symm
      simpa [hncast, mul_comm] using (mem_nat_interval hhi0 n |>.mp hnI).1
    have hqlo : ⌈lo / (m : ℝ)⌉₊ ≤ q := Nat.ceil_le.mpr hdivlo
    have hdivhi : (q : ℝ) ≤ hi / (m : ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast hmpos)).2
      have hncast : (n : ℝ) = (m : ℝ) * (q : ℝ) := by
        exact_mod_cast hmprod.symm
      simpa [hncast, mul_comm] using (mem_nat_interval hhi0 n |>.mp hnI).2
    have hqhi : q ≤ ⌊hi / (m : ℝ)⌋₊ := Nat.le_floor hdivhi
    have hqmem : q ∈ Q m := by
      change q ∈ if rough y m then
        (Finset.Icc (lastPrimeLower y lo m) (lastPrimeUpper hi m)).filter Nat.Prime else ∅
      rw [if_pos hmrough]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨
          max_le hqcut (max_le hqlo hmax), hqhi⟩, hqP⟩
    exact ⟨m, ⟨q, hqmem⟩⟩
  let hmap : ∀ n, n ∈ S → ℕ × ℕ := fun n _ =>
    (n / Nat.maxPrimeFac n, Nat.maxPrimeFac n)
  have hmap_mem (n : ℕ) (hn : n ∈ S) : hmap n hn ∈ T := by
    let q := Nat.maxPrimeFac n
    let m := n / q
    have hnI := (Finset.mem_filter.mp hn).1
    have hnr : 1 < n := by
      have hreal := (mem_nat_interval hhi0 n).mp hnI
      exact_mod_cast (lt_of_lt_of_le hlo hreal.1)
    have hqP := Nat.prime_maxPrimeFac_of_one_lt hnr
    have hqd : Nat.maxPrimeFac n ∣ n := Nat.maxPrimeFac_dvd
    have hqle : Nat.maxPrimeFac n ≤ n := Nat.le_of_dvd (by omega) hqd
    have hmpos : 0 < n / Nat.maxPrimeFac n := Nat.div_pos hqle hqP.pos
    have hmprod : (n / Nat.maxPrimeFac n) * Nat.maxPrimeFac n = n := Nat.div_mul_cancel hqd
    have hmle : m ≤ n := by
      calc
        m ≤ m * q := Nat.le_mul_of_pos_right _ hqP.pos
        _ = n := hmprod
    have hreal := (mem_nat_interval hhi0 n).mp hnI
    have hmleR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmle
    have hmhiR : (m : ℝ) ≤ hi := hmleR.trans hreal.2
    have hmhi : m ≤ ⌊hi⌋₊ := Nat.le_floor hmhiR
    have hmM : m ∈ M := Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hmpos.ne', hmhi⟩
    have hqmem : q ∈ Q m := (hmapData n hn).2.property
    change (m, q) ∈ T
    exact Finset.mem_biUnion.mpr ⟨m, hmM, Finset.mem_image.mpr ⟨q, hqmem, rfl⟩⟩
  have hmap_inj : ∀ n₁ hn₁ n₂ hn₂, hmap n₁ hn₁ = hmap n₂ hn₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hprod₁ : (n₁ / Nat.maxPrimeFac n₁) * Nat.maxPrimeFac n₁ = n₁ := by
      exact Nat.div_mul_cancel Nat.maxPrimeFac_dvd
    have hprod₂ : (n₂ / Nat.maxPrimeFac n₂) * Nat.maxPrimeFac n₂ = n₂ := by
      exact Nat.div_mul_cancel Nat.maxPrimeFac_dvd
    have hm : n₁ / Nat.maxPrimeFac n₁ = n₂ / Nat.maxPrimeFac n₂ := by
      simpa [hmap] using congrArg Prod.fst heq
    have hqval : Nat.maxPrimeFac n₁ = Nat.maxPrimeFac n₂ := by
      simpa [hmap] using congrArg Prod.snd heq
    rw [← hprod₁, ← hprod₂, hm, hqval]
  have hmap_surj (z : ℕ × ℕ) (hz : z ∈ T) :
      ∃ n hn, hmap n hn = z := by
    rcases z with ⟨m, q⟩
    simp only [T, Finset.mem_biUnion] at hz
    rcases hz with ⟨m', hmM, hz⟩
    rcases Finset.mem_image.mp hz with ⟨q', hqmem, hmq⟩
    have hmEq : m' = m := congrArg Prod.fst hmq
    have hqEq : q' = q := congrArg Prod.snd hmq
    subst m'
    subst q'
    have hmR : rough y m := by
      by_contra h
      simp [Q, lastPrimeSet, h] at hqmem
    have hqmem' : q ∈ (Finset.Icc (lastPrimeLower y lo m) (lastPrimeUpper hi m)).filter Nat.Prime := by
      simpa [Q, lastPrimeSet, hmR] using hqmem
    have hI := (Finset.mem_filter.mp hqmem').1
    have hIcc : max (⌊y⌋₊ + 1) (max ⌈lo / (m : ℝ)⌉₊ (Nat.maxPrimeFac m)) ≤ q ∧
        q ≤ ⌊hi / (m : ℝ)⌋₊ := by
      simpa [lastPrimeLower, lastPrimeUpper] using Finset.mem_Icc.mp hI
    have hLow : max (⌊y⌋₊ + 1) (max ⌈lo / (m : ℝ)⌉₊ (Nat.maxPrimeFac m)) ≤ q := hIcc.1
    have hUp : q ≤ ⌊hi / (m : ℝ)⌋₊ := hIcc.2
    have hqP : q.Prime := (Finset.mem_filter.mp hqmem').2
    have hmpos : 0 < m := hmR.1
    have hqlo : ⌊y⌋₊ + 1 ≤ q := by
      exact le_trans (Nat.le_max_left _ _) hLow
    have hqgt : y < (q : ℝ) := by
      calc y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
        _ = (⌊y⌋₊ + 1 : ℕ) := by norm_cast
        _ ≤ (q : ℝ) := by exact_mod_cast hqlo
    have hnrough : rough y (m * q) := by
      refine ⟨Nat.mul_pos hmpos hqP.pos, ?_⟩
      intro p hp hpd
      rcases (Nat.Prime.dvd_mul hp).mp hpd with hpm | hpq
      · exact hmR.2 p hp hpm
      · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp hpq
        simpa [heq] using hqgt
    have hqmax : Nat.maxPrimeFac (m * q) = q := by
      have hmax : Nat.maxPrimeFac m ≤ q := by
        calc
          Nat.maxPrimeFac m ≤ max ⌈lo / (m : ℝ)⌉₊ (Nat.maxPrimeFac m) := Nat.le_max_right _ _
          _ ≤ max (⌊y⌋₊ + 1) (max ⌈lo / (m : ℝ)⌉₊ (Nat.maxPrimeFac m)) := Nat.le_max_right _ _
          _ ≤ q := hLow
      simp [Nat.maxPrimeFac_mul hmpos.ne' hqP.ne_zero, hqP.maxPrimeFac_eq_self, hmax]
    have hloq : ⌈lo / (m : ℝ)⌉₊ ≤ q := by
      calc
        ⌈lo / (m : ℝ)⌉₊ ≤ max ⌈lo / (m : ℝ)⌉₊ (Nat.maxPrimeFac m) := Nat.le_max_left _ _
        _ ≤ max (⌊y⌋₊ + 1) (max ⌈lo / (m : ℝ)⌉₊ (Nat.maxPrimeFac m)) := Nat.le_max_right _ _
        _ ≤ q := hLow
    have hhiq : q ≤ ⌊hi / (m : ℝ)⌋₊ := by
      exact hUp
    have hqloR : lo / (m : ℝ) ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hloq)
    have hqhiR : (q : ℝ) ≤ hi / (m : ℝ) := by
      have hqfloor : (q : ℝ) ≤ (⌊hi / (m : ℝ)⌋₊ : ℝ) := by exact_mod_cast hhiq
      exact hqfloor.trans (Nat.floor_le (show (0 : ℝ) ≤ hi / (m : ℝ) by positivity))
    have hnlo : lo ≤ ((m * q : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, mul_comm] using (div_le_iff₀ (by exact_mod_cast hmpos)).mp hqloR
    have hnhi : ((m * q : ℕ) : ℝ) ≤ hi := by
      simpa [Nat.cast_mul, mul_comm] using (le_div_iff₀ (by exact_mod_cast hmpos)).mp hqhiR
    have hnI : m * q ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ := (mem_nat_interval hhi0 _).mpr ⟨hnlo, hnhi⟩
    have hnS : m * q ∈ S := Finset.mem_filter.mpr ⟨hnI, hnrough⟩
    refine ⟨m * q, hnS, ?_⟩
    change ((m * q) / Nat.maxPrimeFac (m * q), Nat.maxPrimeFac (m * q)) = (m, q)
    rw [hqmax]
    apply Prod.ext
    · simpa [Nat.mul_comm] using Nat.mul_div_right m hqP.pos
    · rfl
  calc
    _ = ∑ z ∈ T, characterWeight chi u z.1 * characterWeight chi u z.2 := by
      apply Finset.sum_bij (fun n hn => hmap n hn)
      · exact hmap_mem
      · exact hmap_inj
      · exact hmap_surj
      · intro n hn
        let q := Nat.maxPrimeFac n
        let m := n / q
        have hnR : rough y n := (Finset.mem_filter.mp hn).2
        have hnr : 1 < n := by
          have hnI := (Finset.mem_filter.mp hn).1
          exact_mod_cast (lt_of_lt_of_le hlo ((mem_nat_interval hhi0 n).mp hnI).1)
        have hqP : q.Prime := Nat.prime_maxPrimeFac_of_one_lt hnr
        have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) Nat.maxPrimeFac_dvd) hqP.pos
        have hqpos : 0 < q := hqP.pos
        have hprod : m * q = n := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
        change characterWeight chi u n = characterWeight chi u m * characterWeight chi u q
        rw [← hprod, characterWeight_mul chi u m q hmpos hqpos]
    _ = ∑ m ∈ M, characterWeight chi u m * ∑ q ∈ Q m, characterWeight chi u q := by
      have hdisj : Set.PairwiseDisjoint (↑M) (fun m => (Q m).image fun q => (m, q)) := by
        intro m hm n hn hmn
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        obtain ⟨q₁, hq₁, hz₁⟩ := Finset.mem_image.mp hz
        obtain ⟨q₂, hq₂, hz₂⟩ := Finset.mem_image.mp hz'
        apply hmn
        exact congrArg Prod.fst (hz₁.trans hz₂.symm)
      rw [Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro m hm
      have hinj : Set.InjOn (fun q : ℕ => (m, q)) (Q m) := by
        intro q₁ hq₁ q₂ hq₂ heq
        exact congrArg Prod.snd heq
      rw [Finset.sum_image hinj]
      simp only [Prod.fst, Prod.snd]
      rw [← Finset.mul_sum]

private lemma norm_characterWeight_le {r : ℕ} (chi : DirichletCharacter ℂ r)
    (u : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖characterWeight chi u n‖ ≤ (n : ℝ)⁻¹ := by
  have hweight : characterWeight chi u n =
      chi (n : ZMod r) * (mellin n u / (n : ℂ)) := by
    simp only [characterWeight]
    rw [mul_div_assoc]
  rw [hweight, norm_mul]
  have hmellin : ‖mellin n u / (n : ℂ)‖ = (n : ℝ)⁻¹ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hm := Erdos821.P8Core.norm_mellinWeight hnR u
    unfold Erdos821.P8Core.mellinWeight at hm
    have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
    rw [hcast] at hm
    exact hm
  rw [hmellin]
  calc
    ‖chi (n : ZMod r)‖ * (n : ℝ)⁻¹ ≤ 1 * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (chi.norm_le_one _) (by positivity)
    _ = _ := by ring

private lemma reciprocal_sum_floor_le (y : ℝ) (hy : 1 ≤ y) :
    (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ)⁻¹) ≤ 1 + Real.log y := by
  simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log y hy

private lemma eventually_log_absorb (A K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, K * L x ^ (-(A + 2)) * (1 + 2 * L x) ≤ L x ^ (-A) := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max (1 : ℝ) (3 * K)))] with x hx
  have hL : 1 ≤ L x := le_trans (le_max_left _ _) hx
  have hKx : 3 * K ≤ L x := le_trans (le_max_right _ _) hx
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  have hfac : 1 + 2 * L x ≤ 3 * L x := by linarith
  have hcoeff : 0 ≤ K * L x ^ (-(A + 2)) := by positivity
  calc
    K * L x ^ (-(A + 2)) * (1 + 2 * L x) ≤
        K * L x ^ (-(A + 2)) * (3 * L x) :=
          mul_le_mul_of_nonneg_left hfac hcoeff
    _ = 3 * K * (L x ^ (-(A + 2)) * L x) := by ring
    _ = 3 * K * L x ^ (-(A + 1)) := by
      congr 1
      calc
        L x ^ (-(A + 2)) * L x = L x ^ (-(A + 2)) * L x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L x ^ (-(A + 2) + 1) := by rw [← Real.rpow_add hLpos]
        _ = L x ^ (-(A + 1)) := by congr 1 <;> ring
    _ ≤ L x * L x ^ (-(A + 1)) :=
      mul_le_mul_of_nonneg_right hKx (Real.rpow_nonneg (by linarith [hL]) _)
    _ = L x ^ (-A) := by
      calc
        L x * L x ^ (-(A + 1)) = L x ^ (1 : ℝ) * L x ^ (-(A + 1)) := by rw [Real.rpow_one]
        _ = L x ^ (1 + (-(A + 1))) := by rw [← Real.rpow_add hLpos]
        _ = L x ^ (-A) := by rw [show 1 + (-(A + 1)) = -A by ring]

theorem ActualTestNonprincipalTask_proof : ActualTestNonprincipalTask := by
  intro hc b kappa B A hb hkappa hklt hB hA
  have hE : 0 < A + 2 := by linarith
  obtain ⟨K, hK, hharm⟩ := hc.harmonic (1 / 2) 2 B (A + 2)
    (by norm_num) (by norm_num) hB hE
  have hWprime := Erdos821.P8Core.eventually_W_le_rpow_exponent_ge (b / 4) (by positivity)
  have hWrough := Erdos821.P8Core.eventually_W_le_rpow_exponent_ge b hb
  filter_upwards [hharm, hWprime, hWrough, eventually_gt_atTop (1 : ℝ),
    eventually_log_absorb A K hK] with x hharmx hWprimeX hWroughX hx hAbsorb
  intro I lo hi u r chi hallowed hlo horder hhi hr hmod hchi hu
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := Real.log_pos hx
  have hWeq : Real.exp (L x ^ (1 / 2 : ℝ)) = W x := by
    simp [W, Real.sqrt_eq_rpow]
  have hrecip :
      (∑ m ∈ Finset.Icc 1 ⌊hi⌋₊, (m : ℝ)⁻¹) ≤ 1 + 2 * L x := by
    have hhi1 : 1 ≤ hi := by
      have hexp : 1 < x ^ (b / 4) := Real.one_lt_rpow hx (by positivity)
      exact le_trans hexp.le (hlo.trans horder)
    calc
      _ ≤ 1 + Real.log hi := reciprocal_sum_floor_le hi hhi1
      _ ≤ 1 + Real.log (x ^ (2 : ℕ)) := by gcongr
      _ = 1 + 2 * L x := by simp only [L, Real.log_pow, Nat.cast_ofNat]
  cases I with
  | prime =>
      have hWlo : Real.exp (L x ^ (1 / 2 : ℝ)) ≤ lo := by
        calc
          Real.exp (L x ^ (1 / 2 : ℝ)) = W x := hWeq
          _ ≤ x ^ (b / 4) := hWprimeX (b / 4) le_rfl
          _ ≤ lo := hlo
      have hprimeSum :
          (∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
            (test .prime x n : ℂ) * chi (n : ZMod r) * mellin n u / (n : ℂ)) =
          ∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime, characterWeight chi u n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hp : n.Prime <;> simp [test, characterWeight, hp]
      rw [hprimeSum]
      have hhi' : hi ≤ x ^ (2 : ℝ) := by
        change hi ≤ x ^ ((2 : ℕ) : ℝ)
        rw [Real.rpow_natCast]
        exact hhi
      have hbound := hharmx lo hi u r chi hWlo horder hhi' hr hmod hchi hu
      have hbound' : ‖∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime,
          characterWeight chi u n‖ ≤ K * L x ^ (-(A + 2)) := by
        simpa [characterWeight] using hbound
      have htrivial : K * L x ^ (-(A + 2)) ≤
          K * L x ^ (-(A + 2)) * (1 + 2 * L x) := by
        calc
          K * L x ^ (-(A + 2)) = K * L x ^ (-(A + 2)) * 1 := by ring
          _ ≤ K * L x ^ (-(A + 2)) * (1 + 2 * L x) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.log_pos hx]) (by positivity)
      exact hbound'.trans (htrivial.trans hAbsorb)
  | rough gamma =>
      change b ≤ gamma ∧ gamma ≤ 1 / 2 - kappa at hallowed
      have hyW : W x ≤ x ^ gamma := hWroughX gamma hallowed.1
      let y := x ^ gamma
      have hlo1 : 1 < lo := (Real.one_lt_rpow hx (by positivity)).trans_le hlo
      have hroughSum :
          (∑ n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊,
            (test (.rough gamma) x n : ℂ) * chi (n : ZMod r) * mellin n u / (n : ℂ)) =
          ∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (rough y), characterWeight chi u n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hrn : rough y n <;> simp [test, y, characterWeight, hrn]
      rw [hroughSum, rough_characterWeight_reindex chi (by positivity) hlo1 horder]
      have hinner (m : ℕ) (hm : m ∈ Finset.Icc 1 ⌊hi⌋₊) :
          ‖∑ q ∈ lastPrimeSet y lo hi m, characterWeight chi u q‖ ≤
            K * L x ^ (-(A + 2)) := by
        by_cases hmR : rough y m
        · have hQ : lastPrimeSet y lo hi m =
              (Finset.Icc (lastPrimeLower y lo m) (lastPrimeUpper hi m)).filter Nat.Prime := by
            simp [lastPrimeSet, hmR]
          rw [hQ]
          by_cases hle : lastPrimeLower y lo m ≤ lastPrimeUpper hi m
          · have hcut : y < (lastPrimeLower y lo m : ℝ) := by
              have hfloorlt : y < ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by
                simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one y
              have hfloorle : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤
                  (lastPrimeLower y lo m : ℝ) := by
                exact_mod_cast (Nat.le_max_left (⌊y⌋₊ + 1)
                  (max ⌈lo / (m : ℝ)⌉₊ (Nat.maxPrimeFac m)))
              exact hfloorlt.trans_le hfloorle
            have hWcut : W x ≤ (lastPrimeLower y lo m : ℝ) :=
              hyW.trans (hcut.le)
            have hlow : Real.exp (L x ^ (1 / 2 : ℝ)) ≤ (lastPrimeLower y lo m : ℝ) := by
              rw [hWeq]
              exact hWcut
            have hmone : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmreal : 1 ≤ (m : ℝ) := by exact_mod_cast hmone
            have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hmreal
            have hdivle : hi / (m : ℝ) ≤ hi := by
              apply (div_le_iff₀ hmpos).2
              calc
                hi = hi * 1 := by ring
                _ ≤ hi * (m : ℝ) := mul_le_mul_of_nonneg_left hmreal (by linarith [horder, hlo])
            have hhi0 : 0 ≤ hi := by linarith [horder, hlo1]
            have hdivnonneg : 0 ≤ hi / (m : ℝ) := div_nonneg hhi0 hmpos.le
            have hupper : (lastPrimeUpper hi m : ℝ) ≤ x ^ (2 : ℕ) := by
              calc
                (lastPrimeUpper hi m : ℝ) ≤ hi / (m : ℝ) :=
                  Nat.floor_le hdivnonneg
                _ ≤ hi := hdivle
                _ ≤ x ^ (2 : ℕ) := hhi
            have hupper' : (lastPrimeUpper hi m : ℝ) ≤ x ^ (2 : ℝ) := by
              change (lastPrimeUpper hi m : ℝ) ≤ x ^ ((2 : ℕ) : ℝ)
              rw [Real.rpow_natCast]
              exact hupper
            have horder' : (lastPrimeLower y lo m : ℝ) ≤
                (lastPrimeUpper hi m : ℝ) := by exact_mod_cast hle
            have hbound := hharmx (lastPrimeLower y lo m : ℝ)
              (lastPrimeUpper hi m : ℝ) u r chi hlow horder' hupper' hr hmod hchi hu
            simpa [characterWeight, Nat.ceil_natCast, Nat.floor_natCast] using hbound
          · have hzero : (∑ q ∈ (Finset.Icc (lastPrimeLower y lo m)
                (lastPrimeUpper hi m)).filter Nat.Prime, characterWeight chi u q) = 0 := by
              apply Finset.sum_eq_zero
              intro q hq
              have hqI : q ∈ Finset.Icc (lastPrimeLower y lo m) (lastPrimeUpper hi m) :=
                (Finset.mem_filter.mp hq).1
              exact (hle ((Finset.mem_Icc.mp hqI).1.trans (Finset.mem_Icc.mp hqI).2)).elim
            rw [hzero]
            simp
            exact mul_nonneg hK.le (Real.rpow_nonneg hLpos.le _)
        · simp [lastPrimeSet, hmR]
          exact mul_nonneg hK.le (Real.rpow_nonneg hLpos.le _)
      calc
        ‖∑ m ∈ Finset.Icc 1 ⌊hi⌋₊,
            characterWeight chi u m * ∑ q ∈ lastPrimeSet y lo hi m,
              characterWeight chi u q‖ ≤
            ∑ m ∈ Finset.Icc 1 ⌊hi⌋₊,
              ‖characterWeight chi u m * ∑ q ∈ lastPrimeSet y lo hi m,
                characterWeight chi u q‖ := norm_sum_le _ _
        _ = ∑ m ∈ Finset.Icc 1 ⌊hi⌋₊,
              ‖characterWeight chi u m‖ *
                ‖∑ q ∈ lastPrimeSet y lo hi m, characterWeight chi u q‖ := by simp [norm_mul]
        _ ≤ ∑ m ∈ Finset.Icc 1 ⌊hi⌋₊,
              (m : ℝ)⁻¹ * (K * L x ^ (-(A + 2))) := by
          apply Finset.sum_le_sum
          intro m hm
          have hmpos : 0 < m := by
            have hmone := (Finset.mem_Icc.mp hm).1
            omega
          exact mul_le_mul (norm_characterWeight_le chi u hmpos) (hinner m hm)
            (norm_nonneg _) (by positivity)
        _ = K * L x ^ (-(A + 2)) *
              ∑ m ∈ Finset.Icc 1 ⌊hi⌋₊, (m : ℝ)⁻¹ := by
          rw [← Finset.sum_mul]
          ring
        _ ≤ K * L x ^ (-(A + 2)) * (1 + 2 * L x) :=
          mul_le_mul_of_nonneg_left hrecip (by positivity)
        _ ≤ L x ^ (-A) := hAbsorb


end Erdos821.P8Np

end
end

-- Source module Erdos821.P8.CellIntervals
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

lemma logIndex_mono {delta : ℝ} (hdelta : 0 < delta) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) : logIndex delta m ≤ logIndex delta n := by
  unfold logIndex
  apply sub_le_sub_right
  apply Int.ceil_mono
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)) hdelta.le

lemma exp_sub_one_le_two_mul {delta : ℝ} (hdelta : 0 ≤ delta) (hle : delta ≤ 1) :
    Real.exp delta - 1 ≤ 2 * delta := by
  have harg : ‖(delta : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdelta] using hle
  have he := Complex.norm_exp_sub_one_le harg
  have hnonneg : 0 ≤ Real.exp delta - 1 := sub_nonneg.mpr (Real.one_le_exp hdelta)
  simpa only [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg hdelta] using he

lemma logCellAt_card_le (delta : ℝ) (j : ℤ) (hdelta : 0 ≤ delta) :
    ((logCellAt delta j).card : ℝ) ≤
      Real.exp ((j : ℝ) * delta) * (Real.exp delta - 1) + 1 := by
  let Y := Real.exp ((j : ℝ) * delta)
  let Z := Real.exp (((j : ℝ) + 1) * delta)
  have hYZ : Y ≤ Z := by dsimp [Y, Z]; apply Real.exp_le_exp.mpr; nlinarith
  have hfloor : ⌊Y⌋₊ ≤ ⌊Z⌋₊ := Nat.floor_mono hYZ
  have hY := Nat.lt_floor_add_one Y
  have hZ := Nat.floor_le (Real.exp_pos (((j : ℝ) + 1) * delta)).le
  have heq : Z = Y * Real.exp delta := by
    dsimp [Y, Z]
    rw [add_mul, one_mul, Real.exp_add]
  change ((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).card : ℝ) ≤ _
  rw [Nat.card_Ioc, Nat.cast_sub hfloor]
  change (⌊Z⌋₊ : ℝ) - (⌊Y⌋₊ : ℝ) ≤ Y * (Real.exp delta - 1) + 1
  nlinarith

lemma logCellAt_harmonic_mass_le {delta : ℝ} (hdelta : 0 < delta) (j : ℤ) :
    (∑ m ∈ logCellAt delta j, (m : ℝ)⁻¹) ≤
      Real.exp delta - 1 + (Real.exp ((j : ℝ) * delta))⁻¹ := by
  let Y := Real.exp ((j : ℝ) * delta)
  have hY : 0 < Y := Real.exp_pos _
  calc
    (∑ m ∈ logCellAt delta j, (m : ℝ)⁻¹) ≤
        ∑ _m ∈ logCellAt delta j, Y⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      rcases (mem_logCellAt_iff delta j m).mp hm with ⟨hm0, hmlo, _⟩
      have hYm : Y < (m : ℝ) :=
        (Real.lt_log_iff_exp_lt (by exact_mod_cast hm0)).mp hmlo
      exact inv_anti₀ hY hYm.le
    _ = ((logCellAt delta j).card : ℝ) * Y⁻¹ := by simp
    _ ≤ (Y * (Real.exp delta - 1) + 1) * Y⁻¹ :=
      mul_le_mul_of_nonneg_right (logCellAt_card_le delta j hdelta.le) (by positivity)
    _ = Real.exp delta - 1 + Y⁻¹ := by field_simp

lemma logCellAt_lower_inv_le {delta : ℝ} (j : ℤ) {n : ℕ}
    (hn : n ∈ logCellAt delta j) :
    (Real.exp ((j : ℝ) * delta))⁻¹ ≤ Real.exp delta / (n : ℝ) := by
  rcases (mem_logCellAt_iff delta j n).mp hn with ⟨hn0, _, hnhi⟩
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hnexp := (Real.log_le_iff_le_exp hnpos).mp hnhi
  have heq : Real.exp (((j : ℝ) + 1) * delta) =
      Real.exp ((j : ℝ) * delta) * Real.exp delta := by
    rw [add_mul, one_mul, Real.exp_add]
  rw [heq] at hnexp
  apply (le_div_iff₀ hnpos).mpr
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr hnexp

/-- An endpoint cell contributes its logarithmic width and one integer-count error. -/
theorem logCellAt_harmonic_mass_endpoint {delta : ℝ} (hdelta : 0 < delta)
    (hle : delta ≤ 1) (j : ℤ) {n : ℕ} (hn : n ∈ logCellAt delta j) :
    (∑ m ∈ logCellAt delta j, (m : ℝ)⁻¹) ≤ 2 * delta + Real.exp 1 / (n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by
    exact_mod_cast ((mem_logCellAt_iff delta j n).mp hn).1
  calc
    (∑ m ∈ logCellAt delta j, (m : ℝ)⁻¹) ≤
        Real.exp delta - 1 + (Real.exp ((j : ℝ) * delta))⁻¹ :=
      logCellAt_harmonic_mass_le hdelta j
    _ ≤ 2 * delta + Real.exp delta / (n : ℝ) :=
      add_le_add (exp_sub_one_le_two_mul hdelta.le hle) (logCellAt_lower_inv_le j hn)
    _ ≤ 2 * delta + Real.exp 1 / (n : ℝ) := by
      gcongr

theorem logCell_harmonic_mass_endpoint {x : ℝ} (hx : 1 < x) (S : ℝ)
    (hle : L x ^ (-S) ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ logCell x S n, (m : ℝ)⁻¹) ≤
      2 * L x ^ (-S) + Real.exp 1 / (n : ℝ) := by
  rw [logCell_eq_index]
  exact logCellAt_harmonic_mass_endpoint (cell_width_pos hx S) hle _
    (mem_assigned_logCell (cell_width_pos hx S) hn)

lemma logCellAt_subset_Icc_of_interior {delta : ℝ} (hdelta : 0 < delta)
    {a b : ℕ} (_ha : 0 < a) {j : ℤ}
    (hleft : logIndex delta a < j) (hright : j < logIndex delta b) :
    logCellAt delta j ⊆ Finset.Icc a b := by
  intro m hm
  have hm0 := ((mem_logCellAt_iff delta j m).mp hm).1
  have hmj := logIndex_eq_of_mem hdelta hm
  rw [Finset.mem_Icc]
  constructor
  · by_contra h
    have hma : m ≤ a := (Nat.lt_of_not_ge h).le
    have := logIndex_mono hdelta hm0 hma
    omega
  · by_contra h
    have hbm : b ≤ m := (Nat.lt_of_not_ge h).le
    have hb0 : 0 < b := by
      by_contra hb
      have hbz : b = 0 := by omega
      have hba : logIndex delta b ≤ logIndex delta a := by
        simp only [hbz, logIndex, Nat.cast_zero, Real.log_zero, zero_div]
        apply sub_le_sub_right
        exact Int.ceil_mono (div_nonneg (Real.log_natCast_nonneg a) hdelta.le)
      omega
    have := logIndex_mono hdelta hb0 hbm
    omega

lemma interval_logIndex_fiber_subset {delta : ℝ} (hdelta : 0 < delta)
    {a b : ℕ} (ha : 0 < a) (j : ℤ) :
    ((Finset.Icc a b).filter (fun m => logIndex delta m = j)) ⊆ logCellAt delta j := by
  intro m hm
  rcases Finset.mem_filter.mp hm with ⟨hm, hmj⟩
  have hm0 : 0 < m := ha.trans_le (Finset.mem_Icc.mp hm).1
  simpa only [hmj] using mem_assigned_logCell hdelta hm0

lemma interval_logIndex_fiber_eq_of_interior {delta : ℝ} (hdelta : 0 < delta)
    {a b : ℕ} (ha : 0 < a) {j : ℤ}
    (hleft : logIndex delta a < j) (hright : j < logIndex delta b) :
    ((Finset.Icc a b).filter (fun m => logIndex delta m = j)) = logCellAt delta j := by
  apply Finset.Subset.antisymm (interval_logIndex_fiber_subset hdelta ha j)
  intro m hm
  exact Finset.mem_filter.mpr ⟨logCellAt_subset_Icc_of_interior hdelta ha hleft hright hm,
    logIndex_eq_of_mem hdelta hm⟩

lemma interval_sum_by_logIndex {M : Type*} [AddCommMonoid M]
    (delta : ℝ) (a b : ℕ) (f : ℕ → M) :
    (∑ j ∈ (Finset.Icc a b).image (logIndex delta),
      ∑ m ∈ (Finset.Icc a b).filter (fun m => logIndex delta m = j), f m) =
      ∑ m ∈ Finset.Icc a b, f m :=
  Finset.sum_fiberwise_of_maps_to (fun _m hm => Finset.mem_image_of_mem _ hm) f

lemma harmonic_mass_nonneg (s : Finset ℕ) : 0 ≤ ∑ m ∈ s, (m : ℝ)⁻¹ :=
  Finset.sum_nonneg (fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m))

/-- Grouping an interval by logarithmic index leaves at most two partial cells. -/
theorem norm_interval_sum_le_full_cells_and_endpoints {delta M : ℝ}
    (hdelta : 0 < delta) (hM : 0 ≤ M) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (c : ℕ → ℂ)
    (hpoint : ∀ m ∈ Finset.Icc a b, ‖c m‖ ≤ (m : ℝ)⁻¹)
    (hfull : ∀ j : ℤ, logIndex delta a < j → j < logIndex delta b →
      ‖∑ m ∈ logCellAt delta j, c m‖ ≤ M * (∑ m ∈ logCellAt delta j, (m : ℝ)⁻¹)) :
    ‖∑ m ∈ Finset.Icc a b, c m‖ ≤ M * (∑ m ∈ Finset.Icc a b, (m : ℝ)⁻¹) +
      (∑ m ∈ logCellAt delta (logIndex delta a), (m : ℝ)⁻¹) +
      (∑ m ∈ logCellAt delta (logIndex delta b), (m : ℝ)⁻¹) := by
  let s := Finset.Icc a b
  let t := s.image (logIndex delta)
  let fiber := fun j => s.filter (fun m => logIndex delta m = j)
  let H := fun j => ∑ m ∈ logCellAt delta j, (m : ℝ)⁻¹
  let E := fun j => (if j = logIndex delta a then H (logIndex delta a) else 0) +
    (if j = logIndex delta b then H (logIndex delta b) else 0)
  have hA : logIndex delta a ∈ t :=
    Finset.mem_image_of_mem _ (Finset.left_mem_Icc.mpr hab)
  have hB : logIndex delta b ∈ t :=
    Finset.mem_image_of_mem _ (Finset.right_mem_Icc.mpr hab)
  have hbound : ∀ j ∈ t, ‖∑ m ∈ fiber j, c m‖ ≤
      M * (∑ m ∈ fiber j, (m : ℝ)⁻¹) + E j := by
    intro j hj
    have hs := interval_logIndex_fiber_subset (b := b) hdelta ha j
    have hmass : (∑ m ∈ fiber j, (m : ℝ)⁻¹) ≤ H j :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => by positivity)
    have hnorm : ‖∑ m ∈ fiber j, c m‖ ≤ ∑ m ∈ fiber j, (m : ℝ)⁻¹ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun m hm => hpoint m (Finset.mem_filter.mp hm).1)
    have hMmass : 0 ≤ M * (∑ m ∈ fiber j, (m : ℝ)⁻¹) :=
      mul_nonneg hM (harmonic_mass_nonneg _)
    by_cases hja : j = logIndex delta a
    · have hE : H j ≤ E j := by
        dsimp only [E]
        rw [if_pos hja, hja]
        exact le_add_of_nonneg_right (by split_ifs <;> first | exact harmonic_mass_nonneg _ | positivity)
      exact (hnorm.trans hmass).trans (hE.trans (le_add_of_nonneg_left hMmass))
    by_cases hjb : j = logIndex delta b
    · have hE : H j ≤ E j := by
        dsimp only [E]
        rw [if_pos hjb, hjb]
        exact le_add_of_nonneg_left (by split_ifs <;> first | exact harmonic_mass_nonneg _ | positivity)
      exact (hnorm.trans hmass).trans (hE.trans (le_add_of_nonneg_left hMmass))
    · rcases Finset.mem_image.mp hj with ⟨n, hn, hnj⟩
      have hnab := Finset.mem_Icc.mp hn
      have hn0 := ha.trans_le hnab.1
      have hleft : logIndex delta a < j := by
        have := logIndex_mono hdelta ha hnab.1
        omega
      have hright : j < logIndex delta b := by
        have := logIndex_mono hdelta hn0 hnab.2
        omega
      have hf : fiber j = logCellAt delta j :=
        interval_logIndex_fiber_eq_of_interior hdelta ha hleft hright
      simpa only [hf, E, hja, hjb, ite_false, add_zero] using hfull j hleft hright
  calc
    ‖∑ m ∈ Finset.Icc a b, c m‖ = ‖∑ j ∈ t, ∑ m ∈ fiber j, c m‖ := by
      rw [interval_sum_by_logIndex]
    _ ≤ ∑ j ∈ t, ‖∑ m ∈ fiber j, c m‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ t, (M * (∑ m ∈ fiber j, (m : ℝ)⁻¹) + E j) :=
      Finset.sum_le_sum hbound
    _ = M * (∑ m ∈ Finset.Icc a b, (m : ℝ)⁻¹) + H (logIndex delta a) +
        H (logIndex delta b) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      change M * (∑ j ∈ t, ∑ m ∈ fiber j, (m : ℝ)⁻¹) + _ = _
      rw [interval_sum_by_logIndex]
      simp only [E, Finset.sum_add_distrib, Finset.sum_ite_eq', hA, hB, ite_true]
      ring

theorem norm_interval_sum_le_with_endpoint_mass {delta M : ℝ}
    (hdelta : 0 < delta) (hle : delta ≤ 1) (hM : 0 ≤ M)
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (c : ℕ → ℂ)
    (hpoint : ∀ m ∈ Finset.Icc a b, ‖c m‖ ≤ (m : ℝ)⁻¹)
    (hfull : ∀ j : ℤ, logIndex delta a < j → j < logIndex delta b →
      ‖∑ m ∈ logCellAt delta j, c m‖ ≤ M * (∑ m ∈ logCellAt delta j, (m : ℝ)⁻¹)) :
    ‖∑ m ∈ Finset.Icc a b, c m‖ ≤ M * (∑ m ∈ Finset.Icc a b, (m : ℝ)⁻¹) +
      4 * delta + 2 * Real.exp 1 / (a : ℝ) := by
  have hb : 0 < b := ha.trans_le hab
  have hA := logCellAt_harmonic_mass_endpoint hdelta hle _ (mem_assigned_logCell hdelta ha)
  have hB := logCellAt_harmonic_mass_endpoint hdelta hle _ (mem_assigned_logCell hdelta hb)
  have hdiv : Real.exp 1 / (b : ℝ) ≤ Real.exp 1 / (a : ℝ) := by
    gcongr
  have hsum := norm_interval_sum_le_full_cells_and_endpoints hdelta hM ha hab c hpoint hfull
  simp only [mul_div_assoc]
  linarith

theorem norm_proxy_interval_mellin_le (I : FactorTest) {x : ℝ} (hx : 1 < x)
    (S u : ℝ) (hle : L x ^ (-S) ≤ 1)
    (hsmall : (1 + |u|) * L x ^ (-S) ≤ 1)
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hden : ∀ n ∈ Finset.Icc a b, 0 < proxyDenominator x S n)
    (hsubset : ∀ n ∈ Finset.Icc a b, ∀ m ∈ logCell x S n,
      test I x m ≠ 0 → rough (W x) m) :
    ‖∑ m ∈ Finset.Icc a b, ((test I x m - proxy I x S m : ℝ) : ℂ) *
      mellin m u / (m : ℂ)‖ ≤
      2 * (1 + |u|) * L x ^ (-S) * (∑ m ∈ Finset.Icc a b, (m : ℝ)⁻¹) +
      4 * L x ^ (-S) + 2 * Real.exp 1 / (a : ℝ) := by
  apply norm_interval_sum_le_with_endpoint_mass (M := 2 * (1 + |u|) * L x ^ (-S))
    (cell_width_pos hx S) hle
    (mul_nonneg (by positivity) (cell_width_pos hx S).le) ha hab
  · intro m hm
    have hm0 := ha.trans_le (Finset.mem_Icc.mp hm).1
    have hc := norm_cell_difference_le_one I hx S m (hden m hm) (hsubset m hm)
      (mem_logCell_self hx S hm0)
    have hw : ‖mellin m u / (m : ℂ)‖ = (m : ℝ)⁻¹ := by
      simpa only [mellinWeight, Complex.ofReal_natCast] using
        norm_mellinWeight (by exact_mod_cast hm0 : 0 < (m : ℝ)) u
    rw [mul_div_assoc, norm_mul, hw]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (by positivity)
  · intro j hleft hright
    by_cases hne : (logCellAt (L x ^ (-S)) j).Nonempty
    · rcases hne with ⟨n, hn⟩
      have hnab := logCellAt_subset_Icc_of_interior (cell_width_pos hx S) ha hleft hright hn
      have hn0 := ha.trans_le (Finset.mem_Icc.mp hnab).1
      have heq : logCell x S n = logCellAt (L x ^ (-S)) j := by
        rw [logCell_eq_index, logIndex_eq_of_mem (cell_width_pos hx S) hn]
      simpa only [heq] using norm_proxy_full_cell_mellin_le I hx S u n hn0
        (hden n hnab) (hsubset n hnab) hsmall
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero,
        mul_zero, le_refl]

lemma interval_harmonic_mass_le_log {a b : ℕ} (ha : 0 < a) :
    (∑ m ∈ Finset.Icc a b, (m : ℝ)⁻¹) ≤ 1 + Real.log b := by
  have hs : Finset.Icc a b ⊆ Finset.Icc 1 b := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨ham, hmb⟩
    exact Finset.mem_Icc.mpr ⟨(by omega), hmb⟩
  calc
    (∑ m ∈ Finset.Icc a b, (m : ℝ)⁻¹) ≤ ∑ m ∈ Finset.Icc 1 b, (m : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => by positivity)
    _ = (harmonic b : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log b := harmonic_le_one_add_log b

lemma interval_harmonic_mass_le_probe {x : ℝ} (hx : 1 < x) {a b : ℕ}
    (ha : 0 < a) (hb : (b : ℝ) ≤ x ^ (2 : ℕ)) :
    (∑ m ∈ Finset.Icc a b, (m : ℝ)⁻¹) ≤ 1 + 2 * L x := by
  by_cases hb0 : b = 0
  · simp only [hb0, Finset.Icc_eq_empty_of_lt (by omega : 0 < a), Finset.sum_empty]
    have : 0 < L x := Real.log_pos hx
    positivity
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hb0)
  apply (interval_harmonic_mass_le_log ha).trans
  have hlog := Real.log_le_log hbpos hb
  simpa only [Real.log_pow, Nat.cast_ofNat, L] using add_le_add_right hlog 1

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.PrincipalDiscrepancy
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

lemma interval_restrict_sum {M : Type*} [AddCommMonoid M] (a b : ℕ)
    (lo hi : ℝ) (hhi : 0 ≤ hi) (f : ℕ → M) :
    (∑ n ∈ Finset.Icc a b, if lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi then f n else 0) =
      ∑ n ∈ Finset.Icc (max a ⌈lo⌉₊) (min b ⌊hi⌋₊), f n := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff,
    Nat.ceil_le, Nat.le_floor_iff hhi]
  tauto

lemma proxy_probe_sum_eq (I : FactorTest) (x S lo hi probeLo probeHi u : ℝ)
    (hhi : 0 ≤ hi) :
    (∑ n ∈ Finset.Icc ⌈probeLo⌉₊ ⌊probeHi⌋₊,
      proxyDifference I x S lo hi n * mellin n u / (n : ℂ)) =
    ∑ n ∈ Finset.Icc (max ⌈probeLo⌉₊ ⌈lo⌉₊) (min ⌊probeHi⌋₊ ⌊hi⌋₊),
      ((test I x n - proxy I x S n : ℝ) : ℂ) * mellin n u / (n : ℂ) := by
  calc
    _ = ∑ n ∈ Finset.Icc ⌈probeLo⌉₊ ⌊probeHi⌋₊,
        if lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi then
          ((test I x n - proxy I x S n : ℝ) : ℂ) * mellin n u / (n : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      simp only [proxyDifference]
      split_ifs <;> simp
    _ = _ := interval_restrict_sum _ _ lo hi hhi _

lemma tendsto_log_rpow_div_rpow (B a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => L x ^ B / x ^ a) atTop (nhds 0) :=
  (isLittleO_log_rpow_rpow_atTop B ha).tendsto_div_nhds_zero

theorem eventually_principal_error_bound (b B S : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hS : 2 * B + 3 < S) :
    ∀ᶠ x : ℝ in atTop,
      2 * (1 + L x ^ B) * L x ^ (-S) * (1 + 2 * L x) +
        4 * L x ^ (-S) + 2 * Real.exp 1 / x ^ (b / 4) ≤ L x ^ (-B) := by
  have hpow : Tendsto (fun x : ℝ => L x ^ (2 * B + 1 - S)) atTop (nhds 0) := by
    have hneg : 0 < -(2 * B + 1 - S) := by linarith
    simpa only [neg_neg, Function.comp_def, L] using
      (tendsto_rpow_neg_atTop hneg).comp Real.tendsto_log_atTop
  have hsmall : ∀ᶠ x : ℝ in atTop,
      L x ^ (2 * B + 1 - S) ≤ (1 / 32 : ℝ) :=
    (hpow.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 32))).mono
      (fun _ h => h.le)
  have htail : ∀ᶠ x : ℝ in atTop,
      L x ^ B / x ^ (b / 4) ≤ 1 / (4 * Real.exp 1) :=
    ((tendsto_log_rpow_div_rpow B (b / 4) (by linarith)).eventually
      (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (4 * Real.exp 1)))).mono
        (fun _ h => h.le)
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL, hsmall, htail] with x hx hLx hs ht
  have hLpos : 0 < L x := zero_lt_one.trans_le hLx
  have hxpos : 0 < x := by linarith
  have hLB : 1 ≤ L x ^ B := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hLx hB.le
  have hmain :
      2 * (1 + L x ^ B) * L x ^ (-S) * (1 + 2 * L x) + 4 * L x ^ (-S) ≤
        16 * L x ^ (B + 1 - S) := by
    have hwidth : L x ^ (-S) ≤ L x ^ (B + 1 - S) :=
      Real.rpow_le_rpow_of_exponent_le hLx (by linarith)
    have hfirst : 2 * (1 + L x ^ B) * L x ^ (-S) * (1 + 2 * L x) ≤
        12 * L x ^ (B + 1 - S) := by
      calc
        _ ≤ 2 * (2 * L x ^ B) * L x ^ (-S) * (3 * L x) := by
          gcongr <;> linarith
        _ = 12 * L x ^ (B + 1 - S) := by
          rw [show B + 1 - S = B + (-S) + 1 by ring,
            Real.rpow_add hLpos, Real.rpow_one, Real.rpow_add hLpos]
          ring
    linarith
  have hmain_half : 16 * L x ^ (B + 1 - S) ≤ L x ^ (-B) / 2 := by
    have hfactor : L x ^ (B + 1 - S) =
        L x ^ (2 * B + 1 - S) * L x ^ (-B) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring
    rw [hfactor]
    nlinarith [mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hLpos.le (-B))]
  have htail_half : 2 * Real.exp 1 / x ^ (b / 4) ≤ L x ^ (-B) / 2 := by
    have hxpow : 0 < x ^ (b / 4) := Real.rpow_pos_of_pos hxpos _
    have hLpow : 0 < L x ^ B := Real.rpow_pos_of_pos hLpos _
    rw [Real.rpow_neg hLpos.le, inv_eq_one_div, div_div]
    have htailmul : 4 * Real.exp 1 * L x ^ B ≤ x ^ (b / 4) := by
      have := (div_le_div_iff₀ hxpow (by positivity : 0 < 4 * Real.exp 1)).mp ht
      nlinarith
    apply (div_le_div_iff₀ hxpow (by positivity : 0 < L x ^ B * 2)).mpr
    nlinarith
  linarith

/-- Every principal-character probe has the desired saving, conditional on positive cell counts. -/
theorem eventually_principal_discrepancy_given_denominator (b kappa B S : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hS : 2 * B + 3 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (lo hi : ℝ),
      TestAllowed b kappa I → x ^ (b / 4) ≤ lo → lo ≤ hi →
      (∀ n : ℕ, lo ≤ (n : ℝ) → (n : ℝ) ≤ hi → 0 < proxyDenominator x S n) →
      ∀ (probeLo probeHi u : ℝ) (r : ℕ),
        1 ≤ probeLo → probeLo ≤ probeHi → probeHi ≤ x ^ (2 : ℕ) →
        1 ≤ r → (r : ℝ) ≤ L x ^ B → |u| ≤ L x ^ B →
        ‖∑ n ∈ Finset.Icc ⌈probeLo⌉₊ ⌊probeHi⌋₊,
          proxyDifference I x S lo hi n * (1 : DirichletCharacter ℂ r) (n : ZMod r) *
            mellin n u / (n : ℂ)‖ ≤ L x ^ (-B) := by
  have hSpos : 0 < S := by linarith
  have hBS : B < S := by linarith
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL,
    eventually_test_supported_on_cells b kappa S hb hSpos,
    eventually_principal_character_difference b kappa B S hb hB hSpos,
    eventually_mellin_small_argument B S hB hBS,
    eventually_principal_error_bound b B S hb hB hS] with x hx hLx hs hchar harg herr
  intro I lo hi hallowed hlo horder hden probeLo probeHi u r hpLo hpOrder hpHi hr hrB hu
  have hLpos : 0 < L x := zero_lt_one.trans_le hLx
  have hwidth : L x ^ (-S) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hLx (by linarith : -S ≤ 0)
  have hxpow : 0 < x ^ (b / 4) := Real.rpow_pos_of_pos (by linarith) _
  have hlo0 : 0 < lo := hxpow.trans_le hlo
  have hhi0 : 0 ≤ hi := (hlo0.trans_le horder).le
  have heq : ∀ n : ℕ,
      proxyDifference I x S lo hi n * (1 : DirichletCharacter ℂ r) (n : ZMod r) =
        proxyDifference I x S lo hi n := by
    intro n
    rw [mul_comm]
    exact hchar I lo hi r hallowed hlo (by omega) hrB n
  simp_rw [heq]
  rw [proxy_probe_sum_eq I x S lo hi probeLo probeHi u hhi0]
  let a := max ⌈probeLo⌉₊ ⌈lo⌉₊
  let z := min ⌊probeHi⌋₊ ⌊hi⌋₊
  change ‖∑ n ∈ Finset.Icc a z,
    ((test I x n - proxy I x S n : ℝ) : ℂ) * mellin n u / (n : ℂ)‖ ≤ L x ^ (-B)
  by_cases haz : a ≤ z
  · have ha : 0 < a := by
      have := Nat.one_le_ceil_iff.mpr hlo0
      have : ⌈lo⌉₊ ≤ a := le_max_right _ _
      omega
    have han : lo ≤ (a : ℝ) :=
      (Nat.le_ceil lo).trans (by exact_mod_cast (le_max_right ⌈probeLo⌉₊ ⌈lo⌉₊))
    have hzn : (z : ℝ) ≤ hi := by
      have hzceil : z ≤ ⌊hi⌋₊ := min_le_right _ _
      exact (Nat.le_floor_iff hhi0).mp hzceil
    have hprobe0 : 0 ≤ probeHi := by linarith
    have hzprobe : (z : ℝ) ≤ x ^ (2 : ℕ) := by
      have hzfloor : z ≤ ⌊probeHi⌋₊ := min_le_left _ _
      exact ((Nat.le_floor_iff hprobe0).mp hzfloor).trans hpHi
    have hrange : ∀ n ∈ Finset.Icc a z, lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨han', hnz⟩
      exact ⟨han.trans (by exact_mod_cast han'),
        (show (n : ℝ) ≤ (z : ℝ) by exact_mod_cast hnz).trans hzn⟩
    have hinterval := norm_proxy_interval_mellin_le I hx S u hwidth (harg u hu) ha haz
      (fun n hn => hden n (hrange n hn).1 (hrange n hn).2)
      (fun n hn => hs I n hallowed (hlo.trans (hrange n hn).1))
    have hmass := interval_harmonic_mass_le_probe hx ha hzprobe
    have hend : 2 * Real.exp 1 / (a : ℝ) ≤ 2 * Real.exp 1 / x ^ (b / 4) := by
      apply div_le_div_of_nonneg_left (by positivity) hxpow (hlo.trans han)
    have hcoeff : 2 * (1 + |u|) * L x ^ (-S) ≤
        2 * (1 + L x ^ B) * L x ^ (-S) := by
      gcongr
    have hmass0 := harmonic_mass_nonneg (Finset.Icc a z)
    have hcoeff0 : 0 ≤ 2 * (1 + L x ^ B) * L x ^ (-S) := by
      exact mul_nonneg (by positivity) (cell_width_pos hx S).le
    have hmain := mul_le_mul hcoeff hmass hmass0 hcoeff0
    exact (hinterval.trans (by linarith)).trans herr
  · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge haz), Finset.sum_empty, norm_zero]
    exact Real.rpow_nonneg hLpos.le _

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.SieveProducts
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint

def eulerDeficit (p : {p : ℕ // p.Prime}) : ℝ :=
  if p.val = 2 then 0 else (((p.val : ℝ) - 1)⁻¹) ^ 2

def eulerFactor (p : {p : ℕ // p.Prime}) : ℝ := 1 - eulerDeficit p

def primeCutoff (y : ℝ) : Finset {p : ℕ // p.Prime} :=
  (primesUpTo y).subtype Nat.Prime

lemma eulerDeficit_nonneg (p : {p : ℕ // p.Prime}) : 0 ≤ eulerDeficit p := by
  unfold eulerDeficit
  split_ifs <;> positivity

lemma eulerFactor_pos (p : {p : ℕ // p.Prime}) : 0 < eulerFactor p := by
  unfold eulerFactor eulerDeficit
  split_ifs with hp
  · norm_num
  · have hp3 : 3 ≤ p.val := by have := p.property.two_le; omega
    have hp3r : (3 : ℝ) ≤ p.val := by exact_mod_cast hp3
    have hp1 : 1 < (p.val : ℝ) - 1 := by linarith
    have hi0 : 0 < ((p.val : ℝ) - 1)⁻¹ := inv_pos.mpr (by linarith)
    have hi1 : ((p.val : ℝ) - 1)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hp1
    nlinarith

lemma summable_eulerDeficit : Summable eulerDeficit := by
  have hinj : Function.Injective (fun p : {p : ℕ // p.Prime} => p.val - 1) := by
    intro p q hpq
    apply Subtype.ext
    change p.val - 1 = q.val - 1 at hpq
    have := p.property.two_le
    have := q.property.two_le
    omega
  have hs : Summable (fun p : {p : ℕ // p.Prime} => (((p.val - 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (show 1 < (2 : ℕ) by decide)).comp_injective hinj
  have heq (p : {p : ℕ // p.Prime}) : (((p.val - 1 : ℕ) : ℝ) ^ 2)⁻¹ =
      (((p.val : ℝ) - 1)⁻¹) ^ 2 := by
    rw [Nat.cast_sub (by have := p.property.two_le; omega), Nat.cast_one, inv_pow]
  refine Summable.of_nonneg_of_le eulerDeficit_nonneg ?_ hs
  · intro p
    rw [heq]
    unfold eulerDeficit
    split_ifs
    · positivity
    · exact le_rfl

lemma summable_log_eulerFactor : Summable (fun p => Real.log (eulerFactor p)) := by
  simpa [eulerFactor, sub_eq_add_neg] using
    Real.summable_log_one_add_of_summable summable_eulerDeficit.neg

lemma hasProd_eulerFactor :
    HasProd eulerFactor (Real.exp (∑' p, Real.log (eulerFactor p))) :=
  Real.hasProd_of_hasSum_log eulerFactor_pos summable_log_eulerFactor.hasSum

lemma singularSeries_eq_exp :
    singularSeries = 2 * Real.exp (∑' p, Real.log (eulerFactor p)) := by
  unfold singularSeries
  change 2 * (∏' p : {p : ℕ // p.Prime}, if p.val = 2 then 1 else
    1 - (((p.val : ℝ) - 1)⁻¹) ^ 2) = _
  have heq : (fun p : {p : ℕ // p.Prime} => if p.val = 2 then (1 : ℝ) else
      1 - (((p.val : ℝ) - 1)⁻¹) ^ 2) = eulerFactor := by
    funext p
    unfold eulerFactor eulerDeficit
    split_ifs <;> simp
  rw [heq, hasProd_eulerFactor.tprod_eq]

lemma singularSeries_pos : 0 < singularSeries := by
  rw [singularSeries_eq_exp]
  positivity

lemma mem_primesUpTo {p : ℕ} {y : ℝ} :
    p ∈ primesUpTo y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  unfold primesUpTo
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp1, hpy⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp hpy⟩
  · rintro ⟨hp, hpy⟩
    exact ⟨⟨by have := hp.two_le; omega, (Nat.le_floor_iff' hp.ne_zero).mpr hpy⟩, hp⟩

lemma primeCutoff_tendsto : Tendsto primeCutoff atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro a b hab p hp
    rw [primeCutoff, Finset.mem_subtype, mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, hp.2.trans hab⟩
  · intro p
    exact ⟨(p.val : ℝ), by simp [primeCutoff, Finset.mem_subtype, mem_primesUpTo, p.property]⟩

lemma finite_factor_ratio {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (1 - ((p : ℝ) - 1)⁻¹) / (1 - (p : ℝ)⁻¹) =
      1 - (((p : ℝ) - 1)⁻¹) ^ 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hd : 1 - (p : ℝ)⁻¹ ≠ 0 := by
    have hlt : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr
      (by linarith)
    linarith
  field_simp
  <;> ring

lemma sieveProduct_pos (y : ℝ) : 0 < sieveProduct y := by
  apply Finset.prod_pos
  intro p hp
  have hp2 := (mem_primesUpTo.mp hp).1.two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlt : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
  linarith

lemma sieveProduct_ratio (y : ℝ) (hy : 2 ≤ y) :
    shiftedSieveProduct y / sieveProduct y =
      2 * ∏ p ∈ primeCutoff y, eulerFactor p := by
  have htwo : 2 ∈ primesUpTo y := mem_primesUpTo.mpr ⟨Nat.prime_two, by exact_mod_cast hy⟩
  have hprod : sieveProduct y = (1 - (2 : ℝ)⁻¹) *
      ∏ p ∈ (primesUpTo y).erase 2, (1 - (p : ℝ)⁻¹) := by
    exact (Finset.mul_prod_erase (primesUpTo y) (fun p => 1 - (p : ℝ)⁻¹) htwo).symm
  have hn (p : ℕ) (hp : p ∈ (primesUpTo y).erase 2) : 1 - (p : ℝ)⁻¹ ≠ 0 := by
    have hp' := (mem_primesUpTo.mp (Finset.mem_of_mem_erase hp)).1
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hp'.two_le; omega)
    have hi : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
    linarith
  have hnonzero : (∏ p ∈ (primesUpTo y).erase 2, (1 - (p : ℝ)⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hn
  have heq : (∏ p ∈ (primesUpTo y).erase 2,
      (1 - ((p : ℝ) - 1)⁻¹) / (1 - (p : ℝ)⁻¹)) =
      ∏ p ∈ primeCutoff y, eulerFactor p := by
    unfold primeCutoff
    rw [show eulerFactor = (fun p : {p : ℕ // p.Prime} =>
      if p.val = 2 then (1 : ℝ) else 1 - (((p.val : ℝ) - 1)⁻¹) ^ 2) by
        funext p; unfold eulerFactor eulerDeficit; split_ifs <;> simp]
    rw [Finset.prod_subtype_of_mem (fun p : ℕ =>
      if p = 2 then (1 : ℝ) else 1 - (((p : ℝ) - 1)⁻¹) ^ 2)
      (fun p hp => (mem_primesUpTo.mp hp).1)]
    rw [← Finset.prod_erase_mul (primesUpTo y) _ htwo]
    simp only [ite_true, mul_one]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    simp only [hp2, ite_false]
    exact finite_factor_ratio (mem_primesUpTo.mp (Finset.mem_of_mem_erase hp)).1 hp2
  rw [shiftedSieveProduct, hprod, ← heq, Finset.prod_div_distrib]
  norm_num
  field_simp

theorem sieveProducts_proof : SieveProducts := by
  refine ⟨singularSeries_pos, ?_⟩
  have ht : Tendsto (fun y => ∏ p ∈ primeCutoff y, eulerFactor p) atTop
      (nhds (Real.exp (∑' p, Real.log (eulerFactor p)))) :=
    hasProd_eulerFactor.comp primeCutoff_tendsto
  rw [singularSeries_eq_exp]
  apply (tendsto_const_nhds.mul ht).congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
  exact (sieveProduct_ratio y hy).symm

example : SieveProducts := sieveProducts_proof

end Erdos821.P8Core

end
end
