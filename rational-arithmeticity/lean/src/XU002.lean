module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import XUCommon

@[expose] public section

-- Source module OAI.NumberTheory.PrimeGaps.Indices
section
namespace OAI

namespace LargePrimeGaps

noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

noncomputable def largeGapIndices (C : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n =>
    C * Real.log (prime n : ℝ) < (prime (n + 1) : ℝ) - (prime n : ℝ)

def primeIndex (p : ℕ) : ℕ := Nat.primeCounting' p + 1

noncomputable def successor (p : ℕ) : ℕ := prime (primeIndex p + 1)

theorem prime_isPrime (n : ℕ) : Nat.Prime (prime n) :=
  Nat.prime_nth_prime _

theorem prime_primeIndex {p : ℕ} (hp : Nat.Prime p) : prime (primeIndex p) = p := by
  simpa [prime, primeIndex, Nat.primeCounting'] using Nat.nth_count hp

theorem primeIndex_pos (p : ℕ) : 0 < primeIndex p := by
  simp [primeIndex]

theorem primeIndex_prime {n : ℕ} (hn : 0 < n) : primeIndex (prime n) = n := by
  simp [primeIndex, prime, Nat.primeCounting'_nth_eq, Nat.sub_add_cancel hn]

theorem prime_lt_prime {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    prime m < prime n := by
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

theorem prime_le_prime {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    prime m ≤ prime n := by
  apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  omega

theorem lt_successor {p : ℕ} (hp : Nat.Prime p) : p < successor p := by
  calc
    p = prime (primeIndex p) := (prime_primeIndex hp).symm
    _ < successor p := prime_lt_prime (primeIndex_pos _) (Nat.lt_succ_self _)

theorem successor_isPrime (p : ℕ) : Nat.Prime (successor p) := prime_isPrime _

theorem successor_le_of_prime_lt {p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : p < q) : successor p ≤ q := by
  by_contra! h
  have hqle := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime)
    (k := Nat.primeCounting' p) (a := q) (by simpa [successor, prime, primeIndex] using h) hq
  have hp' := prime_primeIndex hp
  simp only [prime, primeIndex, Nat.add_sub_cancel] at hp'
  omega

noncomputable def goodStarts (X h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X)).filter fun m =>
    (∃ p, Nat.Prime p ∧ m < p ∧ p ≤ m + h) ∧
      ∀ q, m + h < q → q ≤ m + 2 * h → ¬ Nat.Prime q

noncomputable def gapPrimes (X h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X + h)).filter fun p =>
    Nat.Prime p ∧ p + h < successor p

theorem exists_gapPrime_of_goodStart {X h m : ℕ} (hm : m ∈ goodStarts X h) :
    ∃ p ∈ gapPrimes X h, m ∈ Finset.Ico (p - h) p := by
  classical
  obtain ⟨hmrange, ⟨hex, hempty⟩⟩ := Finset.mem_filter.mp hm
  obtain ⟨hp, hpprime, hmp, hpend⟩ := hex
  let S := (Finset.Ioc m (m + h)).filter Nat.Prime
  have hSne : S.Nonempty := ⟨hp, by simp [S, hpprime, hmp, hpend]⟩
  let p := S.max' hSne
  have hpS : p ∈ S := Finset.max'_mem S hSne
  obtain ⟨hprange, hpprime⟩ := Finset.mem_filter.mp hpS
  obtain ⟨hmp, hpend⟩ := Finset.mem_Ioc.mp hprange
  have hn : m + 2 * h < successor p := by
    by_contra! hend
    have hnext := successor_isPrime p
    have hlt := lt_successor hpprime
    by_cases hsmall : successor p ≤ m + h
    · have hnS : successor p ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨lt_trans hmp hlt, hsmall⟩, hnext⟩
      have := Finset.le_max' S (successor p) hnS
      exact (not_le_of_gt hlt) this
    · exact hempty (successor p) (by omega) hend hnext
  refine ⟨p, ?_, ?_⟩
  · simp only [gapPrimes, Finset.mem_filter, Finset.mem_Ioc]
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hmrange
    exact ⟨⟨by omega, by omega⟩, hpprime, by omega⟩
  · simp only [Finset.mem_Ico]
    omega

theorem goodStarts_card_le (X h : ℕ) :
    (goodStarts X h).card ≤ (gapPrimes X h).card * h := by
  classical
  calc
    (goodStarts X h).card ≤
        ((gapPrimes X h).biUnion fun p => Finset.Ico (p - h) p).card := by
      apply Finset.card_le_card
      intro m hm
      obtain ⟨p, hp, hmp⟩ := exists_gapPrime_of_goodStart hm
      exact Finset.mem_biUnion.mpr ⟨p, hp, hmp⟩
    _ ≤ ∑ p ∈ gapPrimes X h, (Finset.Ico (p - h) p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ gapPrimes X h, h := by
      apply Finset.sum_le_sum
      intro p _
      rw [Nat.card_Ico]
      omega
    _ = (gapPrimes X h).card * h := by simp

theorem primeIndex_injOn : Set.InjOn primeIndex {p | Nat.Prime p} := by
  intro p hp q hq h
  simpa [prime_primeIndex hp, prime_primeIndex hq] using congrArg prime h

theorem gapPrimes_card_le_largeGapIndices (C : ℝ) (X h N : ℕ) (hN : 0 < N)
    (hrange : 2 * X + h ≤ prime N)
    (hthreshold : ∀ p ∈ gapPrimes X h, C * Real.log (p : ℝ) ≤ (h : ℝ)) :
    (gapPrimes X h).card ≤ (largeGapIndices C N).card := by
  classical
  apply Finset.card_le_card_of_injOn primeIndex
  · intro p hp
    obtain ⟨hprange, hpprime, hgap⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpupper⟩ := Finset.mem_Ioc.mp hprange
    have hipos := primeIndex_pos p
    have hiN : primeIndex p ≤ N := by
      by_contra! hi
      have := prime_lt_prime hN hi
      rw [prime_primeIndex hpprime] at this
      omega
    have hgapR : (p : ℝ) + (h : ℝ) < (successor p : ℝ) := by exact_mod_cast hgap
    change primeIndex p ∈ largeGapIndices C N
    simp only [largeGapIndices, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hipos, hiN⟩, ?_⟩
    rw [prime_primeIndex hpprime]
    have hth := hthreshold p hp
    change C * Real.log (p : ℝ) < (successor p : ℝ) - (p : ℝ)
    linarith
  · intro p hp q hq h
    exact primeIndex_injOn (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1 h

theorem detector_cauchy {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, w i * u i) ^ 2 ≤
      (∑ i ∈ s with 0 < u i, w i) * (∑ i ∈ s, w i * u i ^ 2) := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    split_ifs
    · exact hw i hi
    · exact le_rfl
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i hi
    by_cases hui : 0 < u i
    · simp only [ite_eq_left hui]
      nlinarith [sq_nonneg (w i * u i)]
    · have huzero : u i = 0 := le_antisymm (le_of_not_gt hui) (hu i hi)
      simp [huzero]

theorem mass_after_suppression {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hvone : ∀ i ∈ s, 0 < v i → 1 ≤ v i) :
    (∑ i ∈ s with 0 < u i, w i) ≤
      (∑ i ∈ s with 0 < u i ∧ v i = 0, w i) + ∑ i ∈ s, w i * v i := by
  classical
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hui : 0 < u i
  · by_cases hvi : v i = 0
    · simp [hui, hvi]
    · simp only [hui, hvi, and_false, ite_false, ite_true, zero_add]
      exact le_mul_of_one_le_right (hw i hi) (hvone i hi (lt_of_le_of_ne (hv i hi) (Ne.symm hvi)))
  · simp only [hui, false_and, ite_false, zero_add]
    exact mul_nonneg (hw i hi) (hv i hi)

theorem mass_cauchy {ι : Type*} [DecidableEq ι] (s t : Finset ι) (w : ι → ℝ)
    (ht : t ⊆ s) :
    (∑ i ∈ t, w i) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ s, w i ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) w
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)

theorem finite_moment_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w u v : ι → ℝ) (X a K b M : ℝ)
    (hX : 0 < X) (ha : 0 < a) (hK : 0 < K) (hM : 0 < M)
    (hb : b < a ^ 2 / K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hvone : ∀ i ∈ s, 0 < v i → 1 ≤ v i)
    (hfirst : a * X ≤ ∑ i ∈ s, w i * u i)
    (hdetect : (∑ i ∈ s, w i * u i ^ 2) ≤ K * X)
    (hsuppress : (∑ i ∈ s, w i * v i) ≤ b * X)
    (hsecond : (∑ i ∈ s, w i ^ 2) ≤ M * X) :
    (a ^ 2 / K - b) ^ 2 / M * X ≤
      ((s.filter fun i => 0 < u i ∧ v i = 0).card : ℝ) := by
  classical
  let A := s.filter fun i => 0 < u i
  let T := s.filter fun i => 0 < u i ∧ v i = 0
  have hAnonneg : 0 ≤ ∑ i ∈ A, w i :=
    Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1
  have hAsq := detector_cauchy s w u hw hu
  have hfirstsq := mul_self_le_mul_self (le_of_lt (mul_pos ha hX)) hfirst
  have hAsq' : (a ^ 2 * X) * X ≤ ((∑ i ∈ A, w i) * K) * X := by
    calc
      _ = (a * X) * (a * X) := by ring
      _ ≤ (∑ i ∈ s, w i * u i) * (∑ i ∈ s, w i * u i) := hfirstsq
      _ = (∑ i ∈ s, w i * u i) ^ 2 := by ring
      _ ≤ (∑ i ∈ A, w i) * (∑ i ∈ s, w i * u i ^ 2) := hAsq
      _ ≤ (∑ i ∈ A, w i) * (K * X) := mul_le_mul_of_nonneg_left hdetect hAnonneg
      _ = _ := by ring
  have hAlower : a ^ 2 / K * X ≤ ∑ i ∈ A, w i := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    exact (mul_le_mul_iff_left₀ hX).mp (by nlinarith only [hAsq'])
  have hremoved := mass_after_suppression s w u v hw hv hvone
  have hTlower : (a ^ 2 / K - b) * X ≤ ∑ i ∈ T, w i := by
    dsimp [A] at hAlower
    dsimp [T]
    linarith
  have hTnonneg : 0 ≤ (a ^ 2 / K - b) * X := mul_nonneg (sub_nonneg.mpr hb.le) hX.le
  have hTfirstsq := mul_self_le_mul_self hTnonneg hTlower
  have hTsq := mass_cauchy s T w (Finset.filter_subset _ s)
  have hTcardnonneg : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hTbound : (a ^ 2 / K - b) ^ 2 * X * X ≤ (T.card : ℝ) * M * X := by
    calc
      _ = ((a ^ 2 / K - b) * X) * ((a ^ 2 / K - b) * X) := by ring
      _ ≤ (∑ i ∈ T, w i) * (∑ i ∈ T, w i) := hTfirstsq
      _ = (∑ i ∈ T, w i) ^ 2 := by ring
      _ ≤ (T.card : ℝ) * (∑ i ∈ s, w i ^ 2) := hTsq
      _ ≤ (T.card : ℝ) * (M * X) := mul_le_mul_of_nonneg_left hsecond hTcardnonneg
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  exact (mul_le_mul_iff_left₀ hX).mp hTbound

noncomputable def theta (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0

noncomputable def average (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ m ∈ Finset.Ioc X (2 * X), f m) / (X : ℝ)

noncomputable def detector (X : ℕ) (B : Finset ℕ) (m : ℕ) : ℝ :=
  (∑ b ∈ B, theta (m + b)) / Real.log (X : ℝ)

noncomputable def blockLength (lam : ℝ) (X : ℕ) : ℕ :=
  ⌊lam * Real.log (X : ℝ)⌋₊

theorem log_pos_of_two_le {X : ℕ} (hX : 2 ≤ X) : 0 < Real.log (X : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < X by omega))

theorem theta_nonneg (n : ℕ) : 0 ≤ theta n := by
  by_cases hn : Nat.Prime n
  · simp only [theta, ite_eq_left hn]
    exact (log_pos_of_two_le hn.two_le).le
  · simp [theta, hn]

theorem theta_pos_iff (n : ℕ) : 0 < theta n ↔ Nat.Prime n := by
  by_cases hn : Nat.Prime n
  · simp only [theta, hn, iff_true]
    exact log_pos_of_two_le hn.two_le
  · simp [theta, hn]

theorem detector_nonneg {X : ℕ} (hX : 2 ≤ X) (B : Finset ℕ) (m : ℕ) :
    0 ≤ detector X B m :=
  div_nonneg (Finset.sum_nonneg fun _ _ => theta_nonneg _) (log_pos_of_two_le hX).le

theorem detector_pos_iff {X : ℕ} (hX : 2 ≤ X) (B : Finset ℕ) (m : ℕ) :
    0 < detector X B m ↔ ∃ b ∈ B, Nat.Prime (m + b) := by
  rw [detector, div_pos_iff_of_pos_right (log_pos_of_two_le hX),
    Finset.sum_pos_iff_of_nonneg (fun _ _ => theta_nonneg _)]
  simp only [theta_pos_iff]

theorem one_le_detector {X m : ℕ} (hX : 2 ≤ X) (hm : X < m)
    (B : Finset ℕ) (hv : 0 < detector X B m) : 1 ≤ detector X B m := by
  obtain ⟨b, hb, hp⟩ := (detector_pos_iff hX B m).mp hv
  have hlog : Real.log (X : ℝ) ≤ theta (m + b) := by
    rw [theta, ite_eq_left hp]
    apply Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
    exact_mod_cast (show X ≤ m + b by omega)
  have hsum := Finset.single_le_sum (fun q (_ : q ∈ B) => theta_nonneg (m + q)) hb
  rw [detector, le_div_iff₀ (log_pos_of_two_le hX), one_mul]
  exact hlog.trans hsum

theorem first_detector_pos_iff {X : ℕ} (hX : 2 ≤ X) (h m : ℕ) :
    0 < detector X (Finset.Ioc 0 h) m ↔
      ∃ p, Nat.Prime p ∧ m < p ∧ p ≤ m + h := by
  rw [detector_pos_iff hX]
  constructor
  · rintro ⟨b, hb, hp⟩
    obtain ⟨hb0, hbh⟩ := Finset.mem_Ioc.mp hb
    exact ⟨m + b, hp, by omega, by omega⟩
  · rintro ⟨p, hp, hmp, hph⟩
    refine ⟨p - m, ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      omega
    · simpa [Nat.add_sub_of_le hmp.le] using hp

theorem second_detector_zero_iff {X : ℕ} (hX : 2 ≤ X) (h m : ℕ) :
    detector X (Finset.Ioc h (2 * h)) m = 0 ↔
      ∀ q, m + h < q → q ≤ m + 2 * h → ¬ Nat.Prime q := by
  have hnonneg := detector_nonneg hX (Finset.Ioc h (2 * h)) m
  have heq : detector X (Finset.Ioc h (2 * h)) m = 0 ↔
      ¬ 0 < detector X (Finset.Ioc h (2 * h)) m := by
    constructor <;> intro nh <;> linarith
  rw [heq, detector_pos_iff hX]
  constructor
  · intro hnone q hqlo hqhi hp
    apply hnone
    refine ⟨q - m, ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      omega
    · simpa [Nat.add_sub_of_le (show m ≤ q by omega)] using hp
  · intro hnone
    rintro ⟨b, hb, hp⟩
    obtain ⟨hblo, hbhi⟩ := Finset.mem_Ioc.mp hb
    exact hnone (m + b) (by omega) (by omega) hp

theorem goodStarts_eq_detector_filter {X : ℕ} (hX : 2 ≤ X) (h : ℕ) :
    goodStarts X h = (Finset.Ioc X (2 * X)).filter fun m =>
      0 < detector X (Finset.Ioc 0 h) m ∧ detector X (Finset.Ioc h (2 * h)) m = 0 := by
  classical
  ext m
  simp only [goodStarts, Finset.mem_filter, first_detector_pos_iff hX,
    second_detector_zero_iff hX]

theorem goodStarts_bound_of_moments {X h : ℕ} (hX : 2 ≤ X) (w : ℕ → ℝ)
    (a K b M : ℝ) (ha : 0 < a) (hK : 0 < K) (hM : 0 < M) (hb : b < a ^ 2 / K)
    (hw : ∀ m ∈ Finset.Ioc X (2 * X), 0 ≤ w m)
    (hfirst : a ≤ average X (fun m => w m * detector X (Finset.Ioc 0 h) m))
    (hdetect : average X (fun m => w m * detector X (Finset.Ioc 0 h) m ^ 2) ≤ K)
    (hsuppress : average X (fun m => w m * detector X (Finset.Ioc h (2 * h)) m) ≤ b)
    (hsecond : average X (fun m => w m ^ 2) ≤ M) :
    (a ^ 2 / K - b) ^ 2 / M * (X : ℝ) ≤ ((goodStarts X h).card : ℝ) := by
  classical
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [goodStarts_eq_detector_filter hX]
  apply finite_moment_bound _ w _ _ (X : ℝ) a K b M hXpos ha hK hM hb hw
  · intro m _
    exact detector_nonneg hX _ m
  · intro m _
    exact detector_nonneg hX _ m
  · intro m hm hv
    exact one_le_detector hX (Finset.mem_Ioc.mp hm).1 _ hv
  · exact (le_div_iff₀ hXpos).mp hfirst
  · exact (div_le_iff₀ hXpos).mp hdetect
  · exact (div_le_iff₀ hXpos).mp hsuppress
  · exact (div_le_iff₀ hXpos).mp hsecond

open Filter

theorem le_prime (n : ℕ) : n ≤ prime n := by
  have := Nat.add_two_le_nth_prime (n - 1)
  change n ≤ Nat.nth Nat.Prime (n - 1)
  omega

theorem tendsto_prime : Tendsto prime atTop atTop :=
  tendsto_atTop_mono le_prime tendsto_id

theorem primeCounting_prime {n : ℕ} (hn : 0 < n) : Nat.primeCounting (prime n) = n := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (prime n + 1) = n
  rw [Nat.count_succ, ite_eq_left (prime_isPrime n)]
  have := primeIndex_prime hn
  exact this

theorem eventually_index_log_prime_le :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * Real.log (prime n : ℝ) ≤ (Real.log 4 + 1) * (prime n : ℝ) := by
  have hcheb := (tendsto_natCast_atTop_atTop.comp tendsto_prime).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hcheb, eventually_ge_atTop 1] with n hn hnpos
  simp only [Function.comp_apply, Nat.floor_natCast, primeCounting_prime (by omega : 0 < n)] at hn
  exact (le_div_iff₀ (log_pos_of_two_le (prime_isPrime n).two_le)).mp hn

noncomputable def indexScale (N : ℕ) : ℕ := prime N / 3

theorem tendsto_indexScale : Tendsto indexScale atTop atTop :=
  (Nat.tendsto_div_const_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_prime

theorem eventually_scale_comparison :
    ∀ᶠ N : ℕ in atTop, 2 ≤ indexScale N ∧
      (N : ℝ) * Real.log (indexScale N : ℝ) ≤
        (6 * (Real.log 4 + 1)) * (indexScale N : ℝ) := by
  filter_upwards [eventually_index_log_prime_le,
    tendsto_indexScale.eventually (eventually_ge_atTop 2)] with N hcheb hX
  refine ⟨hX, ?_⟩
  have hprime : indexScale N ≤ prime N := Nat.div_le_self _ _
  have hlog : Real.log (indexScale N : ℝ) ≤ Real.log (prime N : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < indexScale N by omega))
      (by exact_mod_cast hprime)
  have hsizeN : prime N ≤ 6 * indexScale N := by
    have hmod := Nat.mod_lt (prime N) (by norm_num : 0 < 3)
    have hdiv := Nat.div_add_mod (prime N) 3
    change 2 ≤ prime N / 3 at hX
    change prime N ≤ 6 * (prime N / 3)
    omega
  have hsize : (prime N : ℝ) ≤ 6 * (indexScale N : ℝ) := by exact_mod_cast hsizeN
  have hA : 0 ≤ Real.log 4 + 1 := by positivity
  calc
    (N : ℝ) * Real.log (indexScale N : ℝ) ≤
        (N : ℝ) * Real.log (prime N : ℝ) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ (Real.log 4 + 1) * (prime N : ℝ) := hcheb
    _ ≤ (6 * (Real.log 4 + 1)) * (indexScale N : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hsize hA]

theorem blockLength_le_mul_log {lam : ℝ} (hlam : 0 ≤ lam) {X : ℕ} (hX : 2 ≤ X) :
    (blockLength lam X : ℝ) ≤ lam * Real.log (X : ℝ) :=
  Nat.floor_le (mul_nonneg hlam (log_pos_of_two_le hX).le)

theorem eventually_blockLength_le (lam : ℝ) (hlam : 0 < lam) :
    ∀ᶠ X : ℕ in atTop, blockLength lam X ≤ X := by
  have he := tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound
    (by positivity : 0 < 1 / lam))
  filter_upwards [he, eventually_ge_atTop 2] with X hbound hX
  have hlog := log_pos_of_two_le hX
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hlog.le,
    abs_of_nonneg (show (0 : ℝ) ≤ (X : ℝ) from Nat.cast_nonneg X)] at hbound
  have hmul : lam * Real.log (X : ℝ) ≤ (X : ℝ) := by
    calc
      lam * Real.log (X : ℝ) ≤ lam * ((1 / lam) * (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound hlam.le
      _ = (X : ℝ) := by field_simp
  exact_mod_cast (blockLength_le_mul_log hlam.le hX).trans hmul

theorem eventually_blockLength_threshold (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, 0 < p → p ≤ 3 * X →
      C * Real.log (p : ℝ) ≤ (blockLength (C + 1) X : ℝ) := by
  have hlim : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (C * Real.log 3 + 1)),
    eventually_ge_atTop 2] with X hlog hX
  intro p hp hpX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hupper : Real.log (p : ℝ) ≤ Real.log (3 * (X : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpX)
  rw [Real.log_mul (by norm_num) hXpos.ne'] at hupper
  have hfloor := Nat.lt_floor_add_one ((C + 1) * Real.log (X : ℝ))
  change (C + 1) * Real.log (X : ℝ) < (blockLength (C + 1) X : ℝ) + 1 at hfloor
  nlinarith [mul_le_mul_of_nonneg_left hupper hC.le]

theorem index_bound_of_goodStarts {C delta lam A : ℝ} {X N : ℕ}
    (hdelta : 0 < delta) (hlam : 0 < lam) (hA : 0 < A)
    (hX : 2 ≤ X) (hN : 0 < N)
    (hrange : 2 * X + blockLength lam X ≤ prime N)
    (hthreshold : ∀ p ∈ gapPrimes X (blockLength lam X),
      C * Real.log (p : ℝ) ≤ (blockLength lam X : ℝ))
    (hcompare : (N : ℝ) * Real.log (X : ℝ) ≤ A * (X : ℝ))
    (hstarts : delta * (X : ℝ) ≤ ((goodStarts X (blockLength lam X)).card : ℝ)) :
    delta / (A * lam) * (N : ℝ) ≤ ((largeGapIndices C N).card : ℝ) := by
  have hcount := goodStarts_card_le X (blockLength lam X)
  have hindices := gapPrimes_card_le_largeGapIndices C X (blockLength lam X) N hN
    hrange hthreshold
  have hmul : delta * (X : ℝ) ≤
      ((largeGapIndices C N).card : ℝ) * (lam * Real.log (X : ℝ)) := by
    calc
      delta * (X : ℝ) ≤ ((goodStarts X (blockLength lam X)).card : ℝ) := hstarts
      _ ≤ ((gapPrimes X (blockLength lam X)).card : ℝ) * (blockLength lam X : ℝ) :=
        by exact_mod_cast hcount
      _ ≤ ((largeGapIndices C N).card : ℝ) * (blockLength lam X : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hindices) (Nat.cast_nonneg _)
      _ ≤ ((largeGapIndices C N).card : ℝ) * (lam * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (blockLength_le_mul_log hlam.le hX) (Nat.cast_nonneg _)
  have hcomp := mul_le_mul_of_nonneg_left hcompare hdelta.le
  have hmulA := mul_le_mul_of_nonneg_left hmul hA.le
  have hpos := log_pos_of_two_le hX
  apply (mul_le_mul_iff_left₀ hpos).mp
  apply (mul_le_mul_iff_right₀ (mul_pos hA hlam)).mp
  calc
    (A * lam) * (delta / (A * lam) * (N : ℝ) * Real.log (X : ℝ)) =
        delta * ((N : ℝ) * Real.log (X : ℝ)) := by field_simp [hA.ne', hlam.ne']
    _ ≤ A * (delta * (X : ℝ)) := by nlinarith
    _ ≤ (A * lam) * (((largeGapIndices C N).card : ℝ) * Real.log (X : ℝ)) := by
      nlinarith

end LargePrimeGaps

end OAI

end

-- Source module OAI.NumberTheory.PrimeGaps.DivisorSums
section
namespace OAI

namespace LargePrimeGaps

open Filter

noncomputable def logCoordinates {ι : Type*} (X : ℕ) (d : ι → ℕ) : ι → ℝ :=
  fun i => Real.log (d i : ℝ) / Real.log (X : ℝ)

noncomputable def divisorCoefficient {ι : Type*} [Fintype ι]
    (X : ℕ) (F : (ι → ℝ) → ℝ) (d : ι → ℕ) : ℝ :=
  (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) * F (logCoordinates X d)

noncomputable def divisorSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ℕ) (F : (ι → ℝ) → ℝ) (m : ℕ) (b : ι → ℕ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun i => (m + b i).divisors), divisorCoefficient X F d

def HasBudget {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) (rho : ℝ) : Prop :=
  ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → rho < ∑ i, v i → F v = 0

theorem divisorCoefficient_ne_zero_iff {ι : Type*} [Fintype ι]
    {X : ℕ} {F : (ι → ℝ) → ℝ} {d : ι → ℕ} :
    divisorCoefficient X F d ≠ 0 ↔
      (∀ i, Squarefree (d i)) ∧ F (logCoordinates X d) ≠ 0 := by
  simp only [divisorCoefficient, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_true_left, Int.cast_ne_zero,
    ArithmeticFunction.moebius_ne_zero_iff_squarefree]

theorem logCoordinates_nonneg {ι : Type*} {X : ℕ} (hX : 2 ≤ X)
    {d : ι → ℕ} (hd : ∀ i, 0 < d i) (i : ι) : 0 ≤ logCoordinates X d i := by
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hd i)) (log_pos_of_two_le hX).le

theorem divisor_product_bound {ι : Type*} [Fintype ι]
    {X : ℕ} (hX : 2 ≤ X) {F : (ι → ℝ) → ℝ} {rho : ℝ}
    (hbudget : HasBudget F rho) {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (hF : F (logCoordinates X d) ≠ 0) :
    ((∏ i, d i : ℕ) : ℝ) ≤ Real.exp (rho * Real.log (X : ℝ)) := by
  have hsum : ∑ i, logCoordinates X d i ≤ rho := by
    by_contra! hgt
    exact hF (hbudget _ (logCoordinates_nonneg hX hd) hgt)
  have hlog : ∑ i, Real.log (d i : ℝ) ≤ rho * Real.log (X : ℝ) := by
    apply (div_le_iff₀ (log_pos_of_two_le hX)).mp
    simpa only [logCoordinates, Finset.sum_div] using hsum
  calc
    ((∏ i, d i : ℕ) : ℝ) = Real.exp (∑ i, Real.log (d i : ℝ)) := by
      rw [Real.exp_sum, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      exact (Real.exp_log (by exact_mod_cast hd i)).symm
    _ ≤ Real.exp (rho * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hlog

theorem divisor_coordinate_bound {ι : Type*} [Fintype ι]
    {X : ℕ} (hX : 2 ≤ X) {F : (ι → ℝ) → ℝ} {rho : ℝ}
    (hbudget : HasBudget F rho) {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (hF : F (logCoordinates X d) ≠ 0) (i : ι) :
    d i ≤ ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊ := by
  have hprod : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hd i
  have hle : d i ≤ ∏ i, d i := Nat.le_of_dvd hprod (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    ((by exact_mod_cast hle : (d i : ℝ) ≤ ((∏ i, d i : ℕ) : ℝ)).trans
      (divisor_product_bound hX hbudget hd hF))

theorem abs_divisorCoefficient_le {ι : Type*} [Fintype ι]
    (X : ℕ) (F : (ι → ℝ) → ℝ) (d : ι → ℕ) :
    |divisorCoefficient X F d| ≤ |F (logCoordinates X d)| := by
  rw [divisorCoefficient, abs_mul, Finset.abs_prod]
  have hp : (∏ i, |(ArithmeticFunction.moebius (d i) : ℝ)|) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro i _
      exact abs_nonneg _
    · intro i _
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d i))
  simpa using mul_le_mul_of_nonneg_right hp (abs_nonneg (F (logCoordinates X d)))

theorem divisorSum_eq_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℕ} (hX : 2 ≤ X) {F : (ι → ℝ) → ℝ} {rho : ℝ}
    (hbudget : HasBudget F rho) (m : ℕ) (hm : 0 < m) (b : ι → ℕ) :
    divisorSum X F m b =
      ∑ d ∈ (Fintype.piFinset (fun _ : ι =>
        Finset.Icc 1 ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊)).filter
          (fun d => ∀ i, d i ∣ m + b i), divisorCoefficient X F d := by
  classical
  unfold divisorSum
  symm
  apply Finset.sum_subset
  · intro d hd
    have hdbox := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1
    have hddiv := (Finset.mem_filter.mp hd).2
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Nat.mem_divisors.mpr ⟨hddiv i, by omega⟩
  · intro d hd hdnot
    by_contra hne
    have hdpos : ∀ i, 0 < d i := by
      intro i
      have hdmem := Fintype.mem_piFinset.mp hd i
      exact Nat.pos_of_mem_divisors hdmem
    have hF := (divisorCoefficient_ne_zero_iff.mp hne).2
    apply hdnot
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_), fun i => ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hdpos i, divisor_coordinate_bound hX hbudget hdpos hF i⟩
    · exact (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hd i)).1

def residueStarts (X q c : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun m => m % q = c

theorem residueStarts_card_error (X : ℕ) {q c : ℕ} (hq : 0 < q) (hc : c < q) :
    |((residueStarts X q c).card : ℝ) - (X : ℝ) / (q : ℝ)| ≤ 2 := by
  have hupper : (residueStarts X q c).card ≤
      (Finset.Icc (X / q) ((2 * X) / q)).card := by
    apply Finset.card_le_card_of_injOn (fun m => m / q)
    · intro m hm
      obtain ⟨hmrange, hmc⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hmrange
      exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hmlo.le, Nat.div_le_div_right hmhi⟩
    · intro m hm n hn heq
      have hmc := (Finset.mem_filter.mp hm).2
      have hnc := (Finset.mem_filter.mp hn).2
      have hmdiv := Nat.div_add_mod m q
      have hndiv := Nat.div_add_mod n q
      change m / q = n / q at heq
      rw [heq, hmc] at hmdiv
      rw [hnc] at hndiv
      omega
  have hlower : (Finset.Ioo (X / q) ((2 * X) / q)).card ≤
      (residueStarts X q c).card := by
    apply Finset.card_le_card_of_injOn (fun k => q * k + c)
    · intro k hk
      obtain ⟨hklo, hkhi⟩ := Finset.mem_Ioo.mp hk
      have hrX := Nat.mod_lt X hq
      have hr2X := Nat.mod_lt (2 * X) hq
      have hXdiv := Nat.div_add_mod X q
      have h2Xdiv := Nat.div_add_mod (2 * X) q
      change q * k + c ∈ residueStarts X q c
      simp only [residueStarts, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hh := Nat.mul_le_mul_left q (show X / q + 1 ≤ k by omega)
        simp only [Nat.mul_add, Nat.mul_one] at hh
        omega
      · have hh := Nat.mul_le_mul_left q (show k + 1 ≤ (2 * X) / q by omega)
        simp only [Nat.mul_add, Nat.mul_one] at hh
        omega
      · simp [Nat.add_mod, Nat.mod_eq_of_lt hc]
    · intro k _ l _ heq
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel heq)
  rw [Nat.card_Icc] at hupper
  rw [Nat.card_Ioo] at hlower
  have hord : X / q ≤ (2 * X) / q := Nat.div_le_div_right (by omega)
  have hu : (residueStarts X q c).card + X / q ≤ (2 * X) / q + 1 := by omega
  have hl : (2 * X) / q ≤ (residueStarts X q c).card + X / q + 1 := by omega
  have hrX := Nat.mod_lt X hq
  have hr2X := Nat.mod_lt (2 * X) hq
  have hXdiv := Nat.div_add_mod X q
  have h2Xdiv := Nat.div_add_mod (2 * X) q
  have hupperN : (residueStarts X q c).card * q ≤ X + 2 * q := by
    have hh := Nat.mul_le_mul_left q hu
    rw [Nat.mul_comm]
    simp only [Nat.mul_add, Nat.mul_one] at hh
    omega
  have hlowerN : X ≤ (residueStarts X q c).card * q + 2 * q := by
    have hh := Nat.mul_le_mul_left q hl
    rw [Nat.mul_comm]
    simp only [Nat.mul_add, Nat.mul_one] at hh
    omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hupperR : ((residueStarts X q c).card : ℝ) * q ≤ (X : ℝ) + 2 * q := by
    exact_mod_cast hupperN
  have hlowerR : (X : ℝ) ≤ ((residueStarts X q c).card : ℝ) * q + 2 * q := by
    exact_mod_cast hlowerN
  have hu' : ((residueStarts X q c).card : ℝ) ≤ (X : ℝ) / q + 2 := by
    have hh := (le_div_iff₀ hqR).mpr hupperR
    simpa [add_div, hqR.ne'] using hh
  have hl' : (X : ℝ) / q ≤ ((residueStarts X q c).card : ℝ) + 2 := by
    apply (div_le_iff₀ hqR).mpr
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def tupleModulus {ι : Type*} [Fintype ι] (d : ι → ℕ) : ℕ := Finset.univ.lcm d

theorem tupleModulus_pos {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) : 0 < tupleModulus d := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr fun i _ => (hd i).ne'

theorem tupleModulus_dvd_prod {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    tupleModulus d ∣ ∏ i, d i :=
  Finset.lcm_dvd fun _ hi => Finset.dvd_prod_of_mem d hi

theorem tupleModulus_le_prod {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) : tupleModulus d ≤ ∏ i, d i :=
  Nat.le_of_dvd (Finset.prod_pos fun i _ => hd i) (tupleModulus_dvd_prod d)

theorem modEq_lcm_iff {ι : Type*} (s : Finset ι) (d : ι → ℕ) (m c : ℕ) :
    Nat.ModEq (s.lcm d) m c ↔ ∀ i ∈ s, Nat.ModEq (d i) m c := by
  classical
  constructor
  · intro h i hi
    exact h.of_dvd (Finset.dvd_lcm hi)
  · induction s using Finset.induction_on with
    | empty => intro _; exact Nat.modEq_one
    | @insert a s ha ih =>
      intro h
      rw [Finset.lcm_insert]
      exact Nat.mod_lcm (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem tuple_divisibility_iff_modEq {ι : Type*} [Fintype ι]
    (d b : ι → ℕ) {c : ℕ} (hc : ∀ i, d i ∣ c + b i) (m : ℕ) :
    (∀ i, d i ∣ m + b i) ↔ Nat.ModEq (tupleModulus d) m c := by
  rw [tupleModulus, modEq_lcm_iff]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro hm i
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (b i))
    exact (Nat.modEq_zero_iff_dvd.mpr (hm i)).trans (Nat.modEq_zero_iff_dvd.mpr (hc i)).symm
  · intro hm i
    exact ((hm i |>.add_right (b i)).dvd_iff (dvd_refl (d i))).mpr (hc i)

def tupleCompatible {ι : Type*} [Fintype ι] (d b : ι → ℕ) : Prop :=
  ∃ c < tupleModulus d, ∀ i, d i ∣ c + b i

theorem compatible_of_solution {ι : Type*} [Fintype ι] {d b : ι → ℕ}
    (hd : ∀ i, 0 < d i) {m : ℕ} (hm : ∀ i, d i ∣ m + b i) : tupleCompatible d b := by
  refine ⟨m % tupleModulus d, Nat.mod_lt _ (tupleModulus_pos hd), ?_⟩
  apply (tuple_divisibility_iff_modEq d b hm _).mpr
  simp [Nat.ModEq]

def localCompatible {ι : Type*} [Fintype ι] (d b : ι → ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ∣ tupleModulus d →
    ∀ i j, p ∣ d i → p ∣ d j → Nat.ModEq p (b i) (b j)

theorem localCompatible_of_tupleCompatible {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} (h : tupleCompatible d b) : localCompatible d b := by
  obtain ⟨c, _, hc⟩ := h
  intro p _ _ i j hpi hpj
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl c)
  exact (Nat.modEq_zero_iff_dvd.mpr (hpi.trans (hc i))).trans
    (Nat.modEq_zero_iff_dvd.mpr (hpj.trans (hc j))).symm

theorem squarefree_dvd_of_prime_dvd {n k : ℕ} (hn : Squarefree n)
    (h : ∀ p, Nat.Prime p → p ∣ n → p ∣ k) : n ∣ k := by
  by_cases hk : k = 0
  · simp [hk]
  rw [← Nat.prod_primeFactors_of_squarefree hn, Nat.prod_primeFactors_dvd_iff hk]
  intro p hp
  obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hpp, h p hpp hpn, hk⟩

theorem tupleCompatible_of_localCompatible {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} (hd : ∀ i, Squarefree (d i)) (h : localCompatible d b) :
    tupleCompatible d b := by
  classical
  have hdpos : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd i).ne_zero
  let P := {p : ℕ // p ∈ (tupleModulus d).primeFactors}
  have hp : ∀ p : P, Nat.Prime p.val := fun p => Nat.prime_of_mem_primeFactors p.property
  have hit : ∀ p : P, ∃ i, p.val ∣ d i := by
    intro p
    have hpq := (Nat.mem_primeFactors.mp p.property).2.1
    obtain ⟨i, _, hi⟩ := ((hp p).prime.dvd_finsetProd_iff d).mp
      (hpq.trans (tupleModulus_dvd_prod d))
    exact ⟨i, hi⟩
  choose idx hidx using hit
  let a : P → ℕ := fun p => (p.val - b (idx p) % p.val) % p.val
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset a (fun p : P => p.val) Finset.univ
    (fun p _ => (hp p).ne_zero) (by
      intro p _ q _ hpq
      exact (Nat.coprime_primes (hp p) (hp q)).mpr fun heq => hpq (Subtype.ext heq))
  apply compatible_of_solution hdpos (m := c)
  intro i
  apply squarefree_dvd_of_prime_dvd (hd i)
  intro p hpp hpi
  have hpq : p ∣ tupleModulus d := hpi.trans (Finset.dvd_lcm (Finset.mem_univ i))
  let p' : P := ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hpq, (tupleModulus_pos hdpos).ne'⟩⟩
  have hshift : Nat.ModEq p (b (idx p')) (b i) := h p hpp hpq (idx p') i (hidx p') hpi
  have hres : Nat.ModEq p c (a p') := hc p' (Finset.mem_univ _)
  have hb : b (idx p') % p < p := Nat.mod_lt _ hpp.pos
  have hzero : Nat.ModEq p (a p' + b (idx p')) 0 := by
    change (((p - b (idx p') % p) % p + b (idx p')) % p) = 0 % p
    rw [Nat.zero_mod, Nat.add_mod, Nat.mod_mod]
    calc
      ((p - b (idx p') % p) % p + b (idx p') % p) % p =
          ((p - b (idx p') % p) + b (idx p') % p) % p := by
            rw [Nat.add_mod (p - b (idx p') % p) (b (idx p') % p) p,
              Nat.mod_eq_of_lt hb]
      _ = 0 := by rw [Nat.sub_add_cancel hb.le, Nat.mod_self]
  exact Nat.modEq_zero_iff_dvd.mp ((hres.add hshift.symm).trans hzero)

theorem tupleCompatible_iff_localCompatible {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} (hd : ∀ i, Squarefree (d i)) :
    tupleCompatible d b ↔ localCompatible d b :=
  ⟨localCompatible_of_tupleCompatible, tupleCompatible_of_localCompatible hd⟩

noncomputable def tupleStarts {ι : Type*} [Fintype ι] (X : ℕ) (d b : ι → ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun m => ∀ i, d i ∣ m + b i

theorem tupleStarts_eq_residueStarts {ι : Type*} [Fintype ι] (X : ℕ)
    (d b : ι → ℕ) {c : ℕ} (hc : c < tupleModulus d) (hsol : ∀ i, d i ∣ c + b i) :
    tupleStarts X d b = residueStarts X (tupleModulus d) c := by
  classical
  ext m
  simp only [tupleStarts, residueStarts, Finset.mem_filter]
  rw [tuple_divisibility_iff_modEq d b hsol, Nat.ModEq, Nat.mod_eq_of_lt hc]

theorem tupleStarts_eq_empty_of_incompatible {ι : Type*} [Fintype ι] (X : ℕ)
    {d b : ι → ℕ} (hd : ∀ i, 0 < d i) (h : ¬ tupleCompatible d b) :
    tupleStarts X d b = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  exact h (compatible_of_solution hd (Finset.mem_filter.mp hm).2)

theorem tupleStarts_card_error {ι : Type*} [Fintype ι] (X : ℕ)
    {d b : ι → ℕ} (hd : ∀ i, 0 < d i) (h : tupleCompatible d b) :
    |((tupleStarts X d b).card : ℝ) - (X : ℝ) / (tupleModulus d : ℝ)| ≤ 2 := by
  obtain ⟨c, hc, hsol⟩ := h
  rw [tupleStarts_eq_residueStarts X d b hc hsol]
  exact residueStarts_card_error X (tupleModulus_pos hd) hc

theorem tupleModulus_squarefree {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) : Squarefree (tupleModulus d) := by
  have hq : 0 < tupleModulus d := tupleModulus_pos fun i => Nat.pos_of_ne_zero (hd i).ne_zero
  apply Squarefree.squarefree_of_dvd (y := primorial (tupleModulus d))
  · apply Finset.lcm_dvd
    intro i _
    apply squarefree_dvd_of_prime_dvd (hd i)
    intro p hp hpi
    apply hp.dvd_primorial_iff.mpr
    exact Nat.le_of_dvd hq (hpi.trans (Finset.dvd_lcm (Finset.mem_univ i)))
  · exact squarefree_primorial _

theorem not_prime_on_nonreduced_class {m c a q : ℕ} (hq : 0 < q)
    (hmc : Nat.ModEq q m c) (hcop : ¬ Nat.Coprime (c + a) q) (hlt : q < m + a) :
    ¬ Nat.Prime (m + a) := by
  intro hp
  have hnq : Nat.Coprime (m + a) q := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq hlt)
  apply hcop
  rw [Nat.coprime_iff_gcd_eq_one, ← (hmc.add_right a).gcd_eq]
  exact hnq.gcd_eq_one

noncomputable def tupleDensity {ι : Type*} [Fintype ι] (d b : ι → ℕ) : ℝ := by
  classical
  exact if tupleCompatible d b then (tupleModulus d : ℝ)⁻¹ else 0

theorem tupleStarts_density_error {ι : Type*} [Fintype ι] (X : ℕ)
    {d b : ι → ℕ} (hd : ∀ i, 0 < d i) :
    |((tupleStarts X d b).card : ℝ) - (X : ℝ) * tupleDensity d b| ≤ 2 := by
  classical
  by_cases h : tupleCompatible d b
  · simpa [tupleDensity, h, div_eq_mul_inv] using tupleStarts_card_error X hd h
  · simp [tupleDensity, h, tupleStarts_eq_empty_of_incompatible X hd h]

theorem sum_divisibility_eq_counts {ι : Type*} [Fintype ι]
    (X : ℕ) (s : Finset (ι → ℕ)) (A : (ι → ℕ) → ℝ) (b : ι → ℕ) :
    (∑ m ∈ Finset.Ioc X (2 * X), ∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) =
      ∑ d ∈ s, A d * ((tupleStarts X d b).card : ℝ) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp only [tupleStarts, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem finite_density_sum_error {ι : Type*} [Fintype ι]
    {X : ℕ} (hX : 0 < X) (s : Finset (ι → ℕ)) (A : (ι → ℕ) → ℝ)
    (b : ι → ℕ) (hs : ∀ d ∈ s, ∀ i, 0 < d i) :
    |average X (fun m => ∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) -
        ∑ d ∈ s, A d * tupleDensity d b| ≤
      2 / (X : ℝ) * ∑ d ∈ s, |A d| := by
  classical
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hexp : average X (fun m => ∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) -
      ∑ d ∈ s, A d * tupleDensity d b =
      (X : ℝ)⁻¹ * ∑ d ∈ s, A d * (((tupleStarts X d b).card : ℝ) -
        (X : ℝ) * tupleDensity d b) := by
    unfold average
    rw [sum_divisibility_eq_counts]
    simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    field_simp [hXR.ne']
  rw [hexp, abs_mul, abs_of_pos (inv_pos.mpr hXR)]
  have he : |∑ d ∈ s, A d * (((tupleStarts X d b).card : ℝ) -
        (X : ℝ) * tupleDensity d b)| ≤ 2 * ∑ d ∈ s, |A d| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    rw [abs_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (tupleStarts_density_error X (hs d hd)) (abs_nonneg _)
  calc
    _ ≤ (X : ℝ)⁻¹ * (2 * ∑ d ∈ s, |A d|) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hXR.le)
    _ = _ := by ring

def positiveProductTuples (n Y : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 Y)).filter fun d => ∏ i, d i ≤ Y

theorem positiveProductTuples_card_bound (n Y : ℕ) :
    ((positiveProductTuples (n + 1) Y).card : ℝ) ≤
      (Y : ℝ) * (harmonic Y : ℝ) ^ n := by
  classical
  let B := Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 Y)
  let A : (Fin n → ℕ) → Finset (Fin (n + 1) → ℕ) :=
    fun e => (Finset.Icc 1 (Y / ∏ i, e i)).image fun v => Fin.cons v e
  have hsubset : positiveProductTuples (n + 1) Y ⊆ B.biUnion A := by
    intro d hd
    obtain ⟨hbox, hprod⟩ := Finset.mem_filter.mp hd
    have hemem : Fin.tail d ∈ B := Fintype.mem_piFinset.mpr
      fun i => (Fintype.mem_piFinset.mp hbox) i.succ
    have hdpos : ∀ i, 0 < d i := fun i => (Finset.mem_Icc.mp
      (Fintype.mem_piFinset.mp hbox i)).1
    have hepos : 0 < ∏ i : Fin n, Fin.tail d i := Finset.prod_pos fun i _ => hdpos i.succ
    refine Finset.mem_biUnion.mpr ⟨Fin.tail d, hemem, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨d 0, Finset.mem_Icc.mpr ⟨hdpos 0, ?_⟩, Fin.cons_self_tail d⟩
    apply (Nat.le_div_iff_mul_le hepos).mpr
    simpa only [Fin.prod_univ_succ, Fin.tail] using hprod
  have hcard : (positiveProductTuples (n + 1) Y).card ≤
      ∑ e ∈ B, Y / ∏ i, e i := by
    calc
      _ ≤ (B.biUnion A).card := Finset.card_le_card hsubset
      _ ≤ ∑ e ∈ B, (A e).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ B, (Finset.Icc 1 (Y / ∏ i, e i)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = _ := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
  calc
    ((positiveProductTuples (n + 1) Y).card : ℝ) ≤
        ∑ e ∈ B, ((Y / ∏ i, e i : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ e ∈ B, (Y : ℝ) / ((∏ i, e i : ℕ) : ℝ) :=
      Finset.sum_le_sum fun _ _ => Nat.cast_div_le
    _ = (Y : ℝ) * ∑ e ∈ B, ∏ i, (e i : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, Nat.cast_prod, Finset.prod_inv_distrib, Finset.mul_sum]
    _ = (Y : ℝ) * (harmonic Y : ℝ) ^ n := by
      congr 1
      dsimp only [B]
      rw [Finset.sum_prod_piFinset _ (fun (_ : Fin n) (a : ℕ) => (a : ℝ)⁻¹)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem positiveProductTuples_card_log_bound (n Y : ℕ) :
    ((positiveProductTuples (n + 1) Y).card : ℝ) ≤
      (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ n := by
  apply (positiveProductTuples_card_bound n Y).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Y)
  apply pow_le_pow_left₀ (by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  exact harmonic_le_one_add_log Y

end LargePrimeGaps

end OAI

end

-- Source module OAI.NumberTheory.PrimeGaps.DivisorBounds
section
namespace OAI

namespace LargePrimeGaps

open Filter

theorem divisorSum_eq_product_bounded {n X : ℕ} (hX : 2 ≤ X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : HasBudget F rho)
    (m : ℕ) (hm : 0 < m) (b : Fin n → ℕ) :
    divisorSum X F m b =
      ∑ d ∈ positiveProductTuples n ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊,
        if ∀ i, d i ∣ m + b i then divisorCoefficient X F d else 0 := by
  classical
  rw [divisorSum_eq_bounded hX hbudget m hm b, ← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨(Finset.mem_filter.mp hd.1).1, hd.2⟩
  · intro d hd hdnot
    by_contra hne
    simp only [Finset.mem_filter] at hd
    obtain ⟨hbox, hdiv⟩ := hd
    have hdpos : ∀ i, 0 < d i := fun i =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbox i)).1
    have hF := (divisorCoefficient_ne_zero_iff.mp hne).2
    have hp : ∏ i, d i ≤ ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊ :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mpr (divisor_product_bound hX hbudget hdpos hF)
    exact hdnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbox, hp⟩, hdiv⟩)

noncomputable def unmarkedDensitySum {n : ℕ} (X : ℕ) (F : (Fin n → ℝ) → ℝ)
    (rho : ℝ) (b : Fin n → ℕ) : ℝ :=
  ∑ d ∈ positiveProductTuples n ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊,
    divisorCoefficient X F d * tupleDensity d b

theorem unmarked_arithmetic_error {n X : ℕ} (hX : 2 ≤ X)
    {F : (Fin (n + 1) → ℝ) → ℝ} {rho M : ℝ} (hbudget : HasBudget F rho)
    (hM : 0 ≤ M) (hbound : ∀ v, (∀ i, 0 ≤ v i) → |F v| ≤ M)
    (b : Fin (n + 1) → ℕ) :
    |average X (fun m => divisorSum X F m b) - unmarkedDensitySum X F rho b| ≤
      2 * M / (X : ℝ) * ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊ *
       (1 + Real.log (⌊Real.exp (rho * Real.log (X : ℝ))⌋₊ : ℝ)) ^ n := by
  classical
  let Y : ℕ := ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊
  let s := positiveProductTuples (n + 1) Y
  have hs : ∀ d ∈ s, ∀ i, 0 < d i := by
    intro d hd i
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 i)).1
  have heq : average X (fun m => divisorSum X F m b) =
      average X (fun m => ∑ d ∈ s, if ∀ i, d i ∣ m + b i then divisorCoefficient X F d else 0) := by
    unfold average
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    exact divisorSum_eq_product_bounded hX hbudget m
      (lt_trans (by omega : 0 < X) (Finset.mem_Ioc.mp hm).1) b
  rw [heq]
  have he := finite_density_sum_error (by omega : 0 < X) s (divisorCoefficient X F) b hs
  have he' : |average X (fun m => ∑ d ∈ s, if ∀ i, d i ∣ m + b i then divisorCoefficient X F d else 0) -
      unmarkedDensitySum X F rho b| ≤ 2 / (X : ℝ) * ∑ d ∈ s, |divisorCoefficient X F d| := by
    convert he using 1
    congr 2
    unfold average
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> rfl
  apply he'.trans
  have habs : ∑ d ∈ s, |divisorCoefficient X F d| ≤ (s.card : ℝ) * M := by
    calc
      _ ≤ ∑ _d ∈ s, M := Finset.sum_le_sum fun d hd =>
        (abs_divisorCoefficient_le X F d).trans (hbound _ (logCoordinates_nonneg hX (hs d hd)))
      _ = _ := by simp
  have hcard := positiveProductTuples_card_log_bound n Y
  have hXR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  calc
    2 / (X : ℝ) * ∑ d ∈ s, |divisorCoefficient X F d| ≤
        2 / (X : ℝ) * ((s.card : ℝ) * M) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    _ ≤ 2 / (X : ℝ) * (((Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ n) * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hM) (by positivity)
    _ = _ := by ring

theorem unmarked_arithmetic_error_exponential {n X : ℕ} (hX : 2 ≤ X)
    (hlog : 1 ≤ Real.log (X : ℝ)) {F : (Fin (n + 1) → ℝ) → ℝ} {rho M : ℝ}
    (hrho : 0 ≤ rho) (hbudget : HasBudget F rho) (hM : 0 ≤ M)
    (hbound : ∀ v, (∀ i, 0 ≤ v i) → |F v| ≤ M) (b : Fin (n + 1) → ℕ) :
    |average X (fun m => divisorSum X F m b) - unmarkedDensitySum X F rho b| ≤
      (2 * M * (1 + rho) ^ n) * (Real.log (X : ℝ)) ^ n *
        Real.exp (-(1 - rho) * Real.log (X : ℝ)) := by
  let L := Real.log (X : ℝ)
  let Y : ℕ := ⌊Real.exp (rho * L)⌋₊
  have hL : 0 ≤ L := le_trans (by norm_num) hlog
  have hY : 1 ≤ Y := (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    (by simpa using Real.one_le_exp_iff.mpr (mul_nonneg hrho hL))
  have hYR : (0 : ℝ) < Y := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hY)
  have hfloor : (Y : ℝ) ≤ Real.exp (rho * L) := Nat.floor_le (Real.exp_pos _).le
  have hlogY : Real.log (Y : ℝ) ≤ rho * L := by
    simpa only [Real.log_exp] using Real.log_le_log hYR hfloor
  have hlogY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  have hlogbound : 1 + Real.log (Y : ℝ) ≤ (1 + rho) * L := by nlinarith
  have hXR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  apply (unmarked_arithmetic_error hX hbudget hM hbound b).trans
  calc
    2 * M / (X : ℝ) * (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ n ≤
        2 * M / (X : ℝ) * Real.exp (rho * L) * ((1 + rho) * L) ^ n := by
      gcongr
    _ = (2 * M * (1 + rho) ^ n) * L ^ n * Real.exp (-(1 - rho) * L) := by
      rw [show -(1 - rho) * L = rho * L - L by ring, Real.exp_sub, Real.exp_log hXR]
      rw [mul_pow]
      ring

theorem unmarked_arithmetic_error_log_decay {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ}
    {rho M : ℝ} (hrho : 0 ≤ rho) (hrho1 : rho < 1) (hbudget : HasBudget F rho)
    (hM : 0 ≤ M) (hbound : ∀ v, (∀ i, 0 ≤ v i) → |F v| ≤ M)
    (b : ℕ → Fin (n + 1) → ℕ) (A : ℕ) :
    Filter.Tendsto (fun X : ℕ =>
      |average X (fun m => divisorSum X F m (b X)) - unmarkedDensitySum X F rho (b X)| *
         (Real.log (X : ℝ)) ^ A) Filter.atTop (nhds 0) := by
  have hloglim : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : Filter.Tendsto (fun x : ℝ => x ^ (n + A) * Real.exp (-(1 - rho) * x))
      Filter.atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n + A : ℕ) (1 - rho) (by linarith)
  have hlimit := (hbase.comp hloglim).const_mul (2 * M * (1 + rho) ^ n)
  simp only [mul_zero] at hlimit
  apply squeeze_zero' _ _ hlimit
  · filter_upwards [hloglim.eventually (Filter.eventually_ge_atTop 1)] with X hLX
    exact mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)
  · filter_upwards [Filter.eventually_ge_atTop 2,
      hloglim.eventually (Filter.eventually_ge_atTop 1)] with X hX hLX
    have he := mul_le_mul_of_nonneg_right
      (unmarked_arithmetic_error_exponential hX hLX hrho hbudget hM hbound (b X))
      (pow_nonneg (by linarith : 0 ≤ Real.log (X : ℝ)) A)
    dsimp only [Function.comp_def]
    convert he using 1
    rw [pow_add]
    ring

def squarefreeModulusFiber (n Y q : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 Y)).filter
    fun d => (∀ i, Squarefree (d i)) ∧ tupleModulus d = q

theorem card_divisors_of_squarefree {q : ℕ} (hq : Squarefree q) :
    q.divisors.card = 2 ^ q.primeFactors.card := by
  rw [Nat.card_divisors hq.ne_zero]
  calc
    _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro p hp
      have h := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hq h.1 h.2.1]
    _ = _ := by simp

theorem squarefreeModulusFiber_card_le (n Y q : ℕ) (hq : 0 < q) :
    (squarefreeModulusFiber n Y q).card ≤ (q.divisors.card) ^ n := by
  classical
  calc
    _ ≤ (Fintype.piFinset (fun _ : Fin n => q.divisors)).card := by
      apply Finset.card_le_card
      intro d hd
      have hd' := (Finset.mem_filter.mp hd).2
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Nat.mem_divisors.mpr
      exact ⟨hd'.2 ▸ Finset.dvd_lcm (Finset.mem_univ i), hq.ne'⟩
    _ = _ := by simp

theorem squarefreeModulusFiber_card_le_pow (n Y q : ℕ) (hq : Squarefree q) :
    (squarefreeModulusFiber n Y q).card ≤ (2 ^ n) ^ q.primeFactors.card := by
  have h := squarefreeModulusFiber_card_le n Y q (Nat.pos_of_ne_zero hq.ne_zero)
  rw [card_divisors_of_squarefree hq, ← pow_mul, Nat.mul_comm, pow_mul] at h
  exact h

def markedTupleCompatible {ι : Type*} [Fintype ι] (d b : ι → ℕ) (a : ℕ) : Prop :=
  ∃ c < tupleModulus d, (∀ i, d i ∣ c + b i) ∧ Nat.Coprime (c + a) (tupleModulus d)

noncomputable def markedTupleDensity {ι : Type*} [Fintype ι] (d b : ι → ℕ) (a : ℕ) : ℝ := by
  classical
  exact if markedTupleCompatible d b a then ((tupleModulus d).totient : ℝ)⁻¹ else 0

noncomputable def markedError (X H q : ℕ) : NNReal :=
  ((Finset.range (H + 1)) ×ˢ (Finset.range q)).sup fun ac =>
    if Nat.Coprime (ac.2 + ac.1) q then
      NNReal.mk (|(∑ m ∈ residueStarts X q ac.2, theta (m + ac.1)) - (X : ℝ) / q.totient|)
        (abs_nonneg _) else 0

theorem markedClassError_le {X H q a c : ℕ} (ha : a ≤ H) (hc : c < q)
    (hcop : Nat.Coprime (c + a) q) :
    |(∑ m ∈ residueStarts X q c, theta (m + a)) - (X : ℝ) / q.totient| ≤
      (markedError X H q : ℝ) := by
  have hm : (a, c) ∈ (Finset.range (H + 1)) ×ˢ (Finset.range q) := by simp; omega
  have h := Finset.le_sup (f := fun ac : ℕ × ℕ =>
    if Nat.Coprime (ac.2 + ac.1) q then
      NNReal.mk (|(∑ m ∈ residueStarts X q ac.2, theta (m + ac.1)) -
        (X : ℝ) / q.totient|) (abs_nonneg _) else 0) hm
  have hr := NNReal.coe_le_coe.mpr h
  simpa only [Prod.fst, Prod.snd, ite_eq_left hcop, NNReal.coe_mk, markedError] using hr

theorem markedTupleCompatible_iff_coprime {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} {a c : ℕ} (hc : c < tupleModulus d)
    (hsol : ∀ i, d i ∣ c + b i) :
    markedTupleCompatible d b a ↔ Nat.Coprime (c + a) (tupleModulus d) := by
  constructor
  · rintro ⟨c', hc', hsol', hcop'⟩
    have hmod := (tuple_divisibility_iff_modEq d b hsol c').mp hsol'
    change c' % tupleModulus d = c % tupleModulus d at hmod
    rw [Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hc] at hmod
    simpa [hmod] using hcop'
  · intro hcop
    exact ⟨c, hc, hsol, hcop⟩

theorem markedTupleCompatible_imp {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} {a : ℕ} (h : markedTupleCompatible d b a) : tupleCompatible d b := by
  obtain ⟨c, hc, hs, _⟩ := h
  exact ⟨c, hc, hs⟩

theorem markedTuple_density_error {ι : Type*} [Fintype ι]
    {X H a : ℕ} {d b : ι → ℕ} (hd : ∀ i, 0 < d i)
    (hmod : tupleModulus d ≤ X) (ha : a ≤ H) :
    |(∑ m ∈ tupleStarts X d b, theta (m + a)) - (X : ℝ) * markedTupleDensity d b a| ≤
      (markedError X H (tupleModulus d) : ℝ) := by
  classical
  by_cases h : tupleCompatible d b
  · obtain ⟨c, hc, hsol⟩ := h
    by_cases hcop : Nat.Coprime (c + a) (tupleModulus d)
    · rw [tupleStarts_eq_residueStarts X d b hc hsol, markedTupleDensity,
        ite_eq_left ((markedTupleCompatible_iff_coprime hc hsol).mpr hcop)]
      simpa only [div_eq_mul_inv] using markedClassError_le (X := X) ha hc hcop
    · have hr : ¬ markedTupleCompatible d b a :=
        fun hr => hcop ((markedTupleCompatible_iff_coprime hc hsol).mp hr)
      have hz : ∑ m ∈ tupleStarts X d b, theta (m + a) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        obtain ⟨hmX, hmdiv⟩ := Finset.mem_filter.mp hm
        have hmX' := (Finset.mem_Ioc.mp hmX).1
        have hn := not_prime_on_nonreduced_class (tupleModulus_pos hd)
          ((tuple_divisibility_iff_modEq d b hsol m).mp hmdiv) hcop (by omega)
        simp [theta, hn]
      simp only [hz, markedTupleDensity, ite_eq_right hr, mul_zero, sub_zero, abs_zero]
      exact NNReal.coe_nonneg _
  · rw [tupleStarts_eq_empty_of_incompatible X hd h]
    have hr : ¬ markedTupleCompatible d b a := fun hr => h (markedTupleCompatible_imp hr)
    simp only [Finset.sum_empty, markedTupleDensity, ite_eq_right hr, mul_zero, sub_zero, abs_zero]
    exact NNReal.coe_nonneg _

def markedLocalCompatible {ι : Type*} [Fintype ι] (d b : ι → ℕ) (a : ℕ) : Prop :=
  localCompatible d b ∧ ∀ p, Nat.Prime p → p ∣ tupleModulus d →
    ∀ i, p ∣ d i → ¬ Nat.ModEq p (b i) a

theorem markedTupleCompatible_iff_local {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} {a : ℕ} (hd : ∀ i, Squarefree (d i)) :
    markedTupleCompatible d b a ↔ markedLocalCompatible d b a := by
  constructor
  · intro h
    refine ⟨localCompatible_of_tupleCompatible (markedTupleCompatible_imp h), ?_⟩
    obtain ⟨c, _, hsol, hcop⟩ := h
    intro p hp hpq i hpi hba
    have hcb : Nat.ModEq p (c + b i) 0 := Nat.modEq_zero_iff_dvd.mpr (hpi.trans (hsol i))
    have hca : p ∣ c + a := Nat.modEq_zero_iff_dvd.mp ((hba.add_left c).symm.trans hcb)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hca hpq) hcop
  · rintro ⟨hlocal, hexcl⟩
    obtain ⟨c, hc, hsol⟩ := tupleCompatible_of_localCompatible hd hlocal
    refine ⟨c, hc, hsol, ?_⟩
    by_contra hcop
    obtain ⟨p, hp, hpca, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    obtain ⟨i, _, hpi⟩ := (hp.prime.dvd_finsetProd_iff d).mp
      (hpq.trans (tupleModulus_dvd_prod d))
    apply hexcl p hp hpq i hpi
    have hcb : Nat.ModEq p (c + b i) 0 := Nat.modEq_zero_iff_dvd.mpr (hpi.trans (hsol i))
    have hca : Nat.ModEq p (c + a) 0 := Nat.modEq_zero_iff_dvd.mpr hpca
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) (hcb.trans hca.symm)

theorem totient_eq_primeFactors_prod_of_squarefree {q : ℕ} (hq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
    Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul]

theorem sum_marked_divisibility_eq {ι : Type*} [Fintype ι]
    (X a : ℕ) (s : Finset (ι → ℕ)) (A : (ι → ℕ) → ℝ) (b : ι → ℕ) :
    (∑ m ∈ Finset.Ioc X (2 * X),
      (∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) * theta (m + a)) =
      ∑ d ∈ s, A d * ∑ m ∈ tupleStarts X d b, theta (m + a) := by
  classical
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  rfl

theorem finite_marked_density_sum_error {ι : Type*} [Fintype ι]
    {X H a : ℕ} (hX : 0 < X) (ha : a ≤ H)
    (s : Finset (ι → ℕ)) (A : (ι → ℕ) → ℝ) (b : ι → ℕ)
    (hs : ∀ d ∈ s, (∀ i, 0 < d i) ∧ tupleModulus d ≤ X) :
    |average X (fun m =>
        (∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) * theta (m + a)) -
      ∑ d ∈ s, A d * markedTupleDensity d b a| ≤
      (X : ℝ)⁻¹ * ∑ d ∈ s, |A d| * (markedError X H (tupleModulus d) : ℝ) := by
  classical
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hexp : average X (fun m =>
      (∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) * theta (m + a)) -
        ∑ d ∈ s, A d * markedTupleDensity d b a =
      (X : ℝ)⁻¹ * ∑ d ∈ s, A d * ((∑ m ∈ tupleStarts X d b, theta (m + a)) -
        (X : ℝ) * markedTupleDensity d b a) := by
    unfold average
    rw [sum_marked_divisibility_eq]
    let T : (ι → ℕ) → ℝ := fun d => ∑ m ∈ tupleStarts X d b, theta (m + a)
    change (∑ d ∈ s, A d * T d) / X - (∑ d ∈ s, A d * markedTupleDensity d b a) =
      (X : ℝ)⁻¹ * ∑ d ∈ s, A d * (T d - (X : ℝ) * markedTupleDensity d b a)
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    field_simp [hXR.ne']
  rw [hexp, abs_mul, abs_of_pos (inv_pos.mpr hXR)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hXR.le)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (markedTuple_density_error (hs d hd).1 (hs d hd).2 ha)
    (abs_nonneg _)

theorem squarefree_tuple_modulus_sum_bound (n Y : ℕ) (s : Finset (Fin n → ℕ))
    (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    (hbox : ∀ d ∈ s, ∀ i, d i ∈ Finset.Icc 1 Y)
    (hsq : ∀ d ∈ s, ∀ i, Squarefree (d i))
    (hmod : ∀ d ∈ s, tupleModulus d ≤ Y) :
    (∑ d ∈ s, E (tupleModulus d)) ≤
      ∑ q ∈ Finset.Icc 1 Y, if Squarefree q then
        (((2 ^ n) ^ q.primeFactors.card : ℕ) : ℝ) * E q else 0 := by
  classical
  have hmap : ∀ d ∈ s, tupleModulus d ∈ Finset.Icc 1 Y := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨tupleModulus_pos
      (fun i => (Finset.mem_Icc.mp (hbox d hd i)).1), hmod d hd⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_le_sum
  intro q _hqY
  let T := s.filter fun d => tupleModulus d = q
  have hT : T ⊆ squarefreeModulusFiber n Y q := by
    intro d hd
    obtain ⟨hds, hdq⟩ := Finset.mem_filter.mp hd
    simp only [squarefreeModulusFiber, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨hbox d hds, hsq d hds, hdq⟩
  have heq : (∑ d ∈ T, E (tupleModulus d)) = (T.card : ℝ) * E q := by
    calc
      _ = ∑ _d ∈ T, E q := Finset.sum_congr rfl fun d hd => by
        rw [(Finset.mem_filter.mp hd).2]
      _ = _ := by simp
  change (∑ d ∈ T, E (tupleModulus d)) ≤ _
  rw [heq]
  by_cases hq : Squarefree q
  · rw [ite_eq_left hq]
    have hcard := (Finset.card_le_card hT).trans (squarefreeModulusFiber_card_le_pow n Y q hq)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hE q)
  · rw [ite_eq_right hq]
    have hT0 : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hds, hdq⟩ := Finset.mem_filter.mp hd
      exact hq (hdq ▸ tupleModulus_squarefree (hsq d hds))
    simp [hT0]

def squarefreeProductTuples (n Y : ℕ) : Finset (Fin n → ℕ) :=
  (positiveProductTuples n Y).filter fun d => ∀ i, Squarefree (d i)

theorem divisorSum_eq_squarefree_product_bounded {n X : ℕ} (hX : 2 ≤ X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : HasBudget F rho)
    (m : ℕ) (hm : 0 < m) (b : Fin n → ℕ) :
    divisorSum X F m b =
      ∑ d ∈ squarefreeProductTuples n ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊,
        if ∀ i, d i ∣ m + b i then divisorCoefficient X F d else 0 := by
  classical
  rw [divisorSum_eq_product_bounded hX hbudget m hm b]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d hd hnot
  have hz : divisorCoefficient X F d = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hd, (divisorCoefficient_ne_zero_iff.mp hne).1⟩)
  simp only [hz, ite_self]

noncomputable def markedDensitySum {n : ℕ} (X : ℕ)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ) (b : Fin n → ℕ) (a : ℕ) : ℝ :=
  ∑ d ∈ squarefreeProductTuples n ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊,
    divisorCoefficient X F d * markedTupleDensity d b a

theorem floor_support_le_X {X : ℕ} (hX : 2 ≤ X) {rho : ℝ} (hrho1 : rho ≤ 1) :
    ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊ ≤ X := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  apply Nat.floor_le_of_le
  calc
    Real.exp (rho * Real.log (X : ℝ)) ≤ Real.exp (Real.log (X : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [log_pos_of_two_le hX]
    _ = _ := Real.exp_log hXR

theorem marked_arithmetic_error {n X H a : ℕ} (hX : 2 ≤ X) (ha : a ≤ H)
    {F : (Fin n → ℝ) → ℝ} {rho M : ℝ} (hrho1 : rho ≤ 1)
    (hbudget : HasBudget F rho) (hM : 0 ≤ M)
    (hbound : ∀ v, (∀ i, 0 ≤ v i) → |F v| ≤ M) (b : Fin n → ℕ) :
    |average X (fun m => divisorSum X F m b * theta (m + a)) -
      markedDensitySum X F rho b a| ≤
      M / (X : ℝ) * ∑ q ∈ Finset.Icc 1 ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊,
        if Squarefree q then (((2 ^ n) ^ q.primeFactors.card : ℕ) : ℝ) *
          (markedError X H q : ℝ) else 0 := by
  classical
  let Y : ℕ := ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊
  let s := squarefreeProductTuples n Y
  have hbox : ∀ d ∈ s, ∀ i, d i ∈ Finset.Icc 1 Y := by
    intro d hd i
    exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1 i
  have hpos : ∀ d ∈ s, ∀ i, 0 < d i := fun d hd i => (Finset.mem_Icc.mp (hbox d hd i)).1
  have hsq : ∀ d ∈ s, ∀ i, Squarefree (d i) := fun d hd => (Finset.mem_filter.mp hd).2
  have hmod : ∀ d ∈ s, tupleModulus d ≤ Y := by
    intro d hd
    exact (tupleModulus_le_prod (hpos d hd)).trans (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
  have hs : ∀ d ∈ s, (∀ i, 0 < d i) ∧ tupleModulus d ≤ X :=
    fun d hd => ⟨hpos d hd, (hmod d hd).trans (floor_support_le_X hX hrho1)⟩
  have he := finite_marked_density_sum_error (by omega : 0 < X) ha s (divisorCoefficient X F) b hs
  have hexp : average X (fun m => divisorSum X F m b * theta (m + a)) =
      average X (fun m => (∑ d ∈ s, if ∀ i, d i ∣ m + b i then
        divisorCoefficient X F d else 0) * theta (m + a)) := by
    unfold average
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    dsimp only
    rw [divisorSum_eq_squarefree_product_bounded hX hbudget m (by
      have := (Finset.mem_Ioc.mp hm).1
      omega) b]
  rw [hexp]
  have he' : |average X (fun m => (∑ d ∈ s, if ∀ i, d i ∣ m + b i then
        divisorCoefficient X F d else 0) * theta (m + a)) - markedDensitySum X F rho b a| ≤
      (X : ℝ)⁻¹ * ∑ d ∈ s, |divisorCoefficient X F d| *
        (markedError X H (tupleModulus d) : ℝ) := by
    convert he using 1
    congr 2
    unfold average
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    dsimp only
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> rfl
  apply he'.trans
  have hcoeff : ∑ d ∈ s, |divisorCoefficient X F d| *
      (markedError X H (tupleModulus d) : ℝ) ≤
      M * ∑ d ∈ s, (markedError X H (tupleModulus d) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_right
      ((abs_divisorCoefficient_le X F d).trans (hbound _ (logCoordinates_nonneg hX (hpos d hd))))
      (NNReal.coe_nonneg _)
  have hgroup := squarefree_tuple_modulus_sum_bound n Y s
    (fun q => (markedError X H q : ℝ)) (fun q => NNReal.coe_nonneg _) hbox hsq hmod
  calc
    (X : ℝ)⁻¹ * ∑ d ∈ s, |divisorCoefficient X F d| *
        (markedError X H (tupleModulus d) : ℝ) ≤
      (X : ℝ)⁻¹ * (M * ∑ d ∈ s, (markedError X H (tupleModulus d) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ ≤ (X : ℝ)⁻¹ * (M * ∑ q ∈ Finset.Icc 1 Y, if Squarefree q then
        (((2 ^ n) ^ q.primeFactors.card : ℕ) : ℝ) * (markedError X H q : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgroup hM) (by positivity)
    _ = _ := by ring

end LargePrimeGaps

end OAI

end

-- Source module OAI.NumberTheory.PrimeGaps.Profiles
section
namespace OAI

namespace LargePrimeGaps

open Filter

noncomputable def weightedMarkedError (n X H Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q,
    if Squarefree q then (((2 ^ n) ^ q.primeFactors.card : ℕ) : ℝ) *
      (markedError X H q : ℝ) else 0

theorem dyadic_theta_error_le_markedError_one (X H : ℕ) :
    |(∑ m ∈ Finset.Ioc X (2 * X), theta m) - (X : ℝ)| ≤
      (markedError X H 1 : ℝ) := by
  simpa only [residueStarts, Nat.mod_one, Finset.filter_true, Nat.add_zero, Nat.totient_one,
      Nat.cast_one, div_one] using
    (markedClassError_le (X := X) (H := H) (q := 1) (a := 0) (c := 0)
      (Nat.zero_le H) (by norm_num) (by simp))

theorem dyadic_theta_error_le_weightedMarkedError (n X H : ℕ) {Q : ℕ}
    (hQ : 1 ≤ Q) :
    |(∑ m ∈ Finset.Ioc X (2 * X), theta m) - (X : ℝ)| ≤
      weightedMarkedError n X H Q := by
  apply (dyadic_theta_error_le_markedError_one X H).trans
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 Q := by simp [hQ]
  have h := Finset.single_le_sum (s := Finset.Icc 1 Q)
    (f := fun q => if Squarefree q then (((2 ^ n) ^ q.primeFactors.card : ℕ) : ℝ) *
      (markedError X H q : ℝ) else 0) (fun q _ => by split_ifs <;> positivity) h1
  simpa only [weightedMarkedError, squarefree_one, ite_true, Nat.primeFactors_one,
    Finset.card_empty, pow_zero, Nat.cast_one, one_mul] using h

open Set Filter MeasureTheory

open scoped Topology ContDiff

noncomputable def reciprocalBump (R : ℝ) (hR : 2 ≤ R) :
    ContDiffBump ((R + 1) / 2) where
  rIn := (R - 1) / 2
  rOut := R / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

noncomputable def reciprocalProfile (R : ℝ) (hR : 2 ≤ R) (u : ℝ) : ℝ :=
  reciprocalBump R hR u / u

theorem reciprocalBump_eq_zero_left {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : u ≤ 1 / 2) : reciprocalBump R hR u = 0 := by
  apply ContDiffBump.zero_of_le_dist
  change R / 2 ≤ dist u ((R + 1) / 2)
  rw [Real.dist_eq, abs_of_nonpos (by linarith : u - (R + 1) / 2 ≤ 0)]
  linarith

theorem reciprocalBump_eq_zero_right {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : 2 * R ≤ u) : reciprocalBump R hR u = 0 := by
  apply ContDiffBump.zero_of_le_dist
  change R / 2 ≤ dist u ((R + 1) / 2)
  rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ u - (R + 1) / 2)]
  linarith

theorem reciprocalProfile_zero_left {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : u ≤ 1 / 2) : reciprocalProfile R hR u = 0 := by
  simp [reciprocalProfile, reciprocalBump_eq_zero_left hR hu]

theorem reciprocalProfile_zero_right {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : 2 * R ≤ u) : reciprocalProfile R hR u = 0 := by
  simp [reciprocalProfile, reciprocalBump_eq_zero_right hR hu]

theorem reciprocalProfile_eq_inv {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : u ∈ Icc 1 R) : reciprocalProfile R hR u = u⁻¹ := by
  have hb : reciprocalBump R hR u = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    change dist u ((R + 1) / 2) ≤ (R - 1) / 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  simp [reciprocalProfile, hb]

theorem reciprocalProfile_nonneg {R : ℝ} (hR : 2 ≤ R) (u : ℝ) :
    0 ≤ reciprocalProfile R hR u := by
  by_cases hu : u ≤ 1 / 2
  · rw [reciprocalProfile_zero_left hR hu]
  · exact div_nonneg (ContDiffBump.nonneg _) (by linarith)

theorem reciprocalProfile_smooth {R : ℝ} (hR : 2 ≤ R) :
    ContDiff ℝ ∞ (reciprocalProfile R hR) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst u
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    exact reciprocalProfile_zero_left hR hx.le
  · exact (ContDiffBump.contDiffAt _).div contDiffAt_id hu

theorem reciprocalProfile_compact {R : ℝ} (hR : 2 ≤ R) :
    HasCompactSupport (reciprocalProfile R hR) := by
  unfold reciprocalProfile
  simp only [div_eq_mul_inv]
  exact ((reciprocalBump R hR).hasCompactSupport.mul_right (f' := fun u : ℝ => u⁻¹))

theorem reciprocalProfile_tsupport {R : ℝ} (hR : 2 ≤ R) :
    tsupport (reciprocalProfile R hR) ⊆ Icc (1/2) (2*R) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  constructor
  · by_contra hx
    exact hu (reciprocalProfile_zero_left hR (le_of_not_ge hx))
  · by_contra hx
    exact hu (reciprocalProfile_zero_right hR (le_of_not_ge hx))

theorem reciprocalProfile_integrable {R : ℝ} (hR : 2 ≤ R) :
    Integrable (reciprocalProfile R hR) :=
  (reciprocalProfile_smooth hR).continuous.integrable_of_hasCompactSupport
    (reciprocalProfile_compact hR)

theorem reciprocalProfile_sq_integrable {R : ℝ} (hR : 2 ≤ R) :
    Integrable (fun u => reciprocalProfile R hR u ^ 2) := by
  apply ((reciprocalProfile_smooth hR).continuous.pow 2).integrable_of_hasCompactSupport
  simpa only [pow_two] using (reciprocalProfile_compact hR).mul_right

theorem reciprocalProfile_moment_integrable {R : ℝ} (hR : 2 ≤ R) :
    Integrable (fun u => u * reciprocalProfile R hR u ^ 2) := by
  apply (continuous_id.mul ((reciprocalProfile_smooth hR).continuous.pow 2)).integrable_of_hasCompactSupport
  apply HasCompactSupport.mul_left
  simpa only [pow_two] using (reciprocalProfile_compact hR).mul_right

theorem reciprocalProfile_mass_lower {R : ℝ} (hR : 2 ≤ R) :
    Real.log R ≤ ∫ u, reciprocalProfile R hR u := by
  have h1 : (1 : ℝ) ≤ R := by linarith
  have heq : (∫ u in (1 : ℝ)..R, reciprocalProfile R hR u) = Real.log R := by
    rw [intervalIntegral.integral_congr (g := fun u : ℝ => u⁻¹) (by
      intro u hu
      rw [uIcc_of_le h1] at hu
      exact reciprocalProfile_eq_inv hR hu)]
    simpa using integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < R)
  rw [← heq, intervalIntegral.integral_of_le h1]
  exact setIntegral_le_integral (reciprocalProfile_integrable hR)
    (Filter.Eventually.of_forall (reciprocalProfile_nonneg hR))

theorem reciprocalProfile_sq_mass_pos {R : ℝ} (hR : 2 ≤ R) :
    0 < ∫ u, reciprocalProfile R hR u ^ 2 := by
  apply integral_pos_of_integrable_nonneg_nonzero
    ((reciprocalProfile_smooth hR).continuous.pow 2) (reciprocalProfile_sq_integrable hR)
      (fun u => sq_nonneg _) (x := 1)
  have h := reciprocalProfile_eq_inv hR (show (1 : ℝ) ∈ Icc 1 R by constructor <;> linarith)
  simp [h]

theorem reciprocalProfile_moment_upper {R : ℝ} (hR : 2 ≤ R) :
    (∫ u, u * reciprocalProfile R hR u ^ 2) ≤ Real.log (4 * R) := by
  have heq : (∫ u in (1/2 : ℝ)..(2*R), u * reciprocalProfile R hR u ^ 2) =
      ∫ u, u * reciprocalProfile R hR u ^ 2 := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro u hu
    constructor
    · by_contra hx
      have hz := reciprocalProfile_zero_left hR (le_of_not_gt hx)
      exact hu (by simp [hz])
    · by_contra hx
      have hz := reciprocalProfile_zero_right hR (le_of_not_ge hx)
      exact hu (by simp [hz])
  rw [← heq]
  calc
    _ ≤ ∫ u in (1/2 : ℝ)..(2*R), u⁻¹ := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (reciprocalProfile_moment_integrable hR).intervalIntegrable
      · apply intervalIntegral.intervalIntegrable_inv (f := fun u : ℝ => u)
        · intro u hu
          rw [uIcc_of_le (by linarith : (1/2 : ℝ) ≤ 2*R)] at hu
          linarith [hu.1]
        · exact continuous_id.continuousOn
      · intro u hu
        have hup : 0 < u := by linarith [hu.1]
        have hb0 : 0 ≤ reciprocalBump R hR u := ContDiffBump.nonneg _
        have hb1 : reciprocalBump R hR u ≤ 1 := ContDiffBump.le_one _
        calc
          u * reciprocalProfile R hR u ^ 2 = reciprocalBump R hR u ^ 2 / u := by
            dsimp [reciprocalProfile]
            field_simp
          _ ≤ 1 / u := div_le_div_of_nonneg_right (by nlinarith) hup.le
          _ = _ := one_div u
    _ = _ := by
      rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 1/2) (by linarith : 0 < 2*R)]
      congr 1
      ring

theorem exists_normalized_reciprocal_profile {lambda R : ℝ}
    (hlambda : 0 < lambda) (hR : 2 ≤ R) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Ioi 0 ∧ (∀ u, 0 ≤ g u) ∧
      (∫ u, g u ^ 2) = 1 ∧ (∫ u, g u) = Real.sqrt lambda ∧
      (∫ u, u * g u ^ 2) = lambda * (∫ u, u * reciprocalProfile R hR u ^ 2) /
        (∫ u, reciprocalProfile R hR u) ^ 2 := by
  let A : ℝ := ∫ u, reciprocalProfile R hR u
  let Q : ℝ := ∫ u, reciprocalProfile R hR u ^ 2
  let B : ℝ := ∫ u, u * reciprocalProfile R hR u ^ 2
  have hA : 0 < A := lt_of_lt_of_le (Real.log_pos (by linarith : 1 < R))
    (reciprocalProfile_mass_lower hR)
  have hQ : 0 < Q := reciprocalProfile_sq_mass_pos hR
  have hroot : 0 < Real.sqrt lambda := Real.sqrt_pos.2 hlambda
  have hroot2 := Real.sq_sqrt hlambda.le
  let a : ℝ := A / (Real.sqrt lambda * Q)
  let b : ℝ := A ^ 2 / (lambda * Q)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let g : ℝ → ℝ := fun u => a * reciprocalProfile R hR (b * u)
  have hsmooth : ContDiff ℝ ∞ g :=
    contDiff_const.mul ((reciprocalProfile_smooth hR).comp (contDiff_const.mul contDiff_id))
  have hcompact : HasCompactSupport g := by
    exact ((reciprocalProfile_compact hR).comp_smul hb.ne').mul_left
  have hsupp : tsupport g ⊆ Ioi 0 := by
    have hs : tsupport g ⊆ Ici ((1/2) / b) := by
      apply closure_minimal _ isClosed_Ici
      intro u hu
      by_contra hn
      have hub : b * u ≤ 1/2 := by
        have := (lt_div_iff₀ hb).mp (lt_of_not_ge hn)
        nlinarith
      exact hu (by dsimp [g]; rw [reciprocalProfile_zero_left hR hub, mul_zero])
    intro u hu
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (1/2)/b) (hs hu)
  have hmass1 : (∫ u, g u) = a * b⁻¹ * A := by
    dsimp only [g]
    rw [integral_const_mul, Measure.integral_comp_mul_left]
    rw [abs_of_pos (inv_pos.mpr hb)]
    simp only [smul_eq_mul, A]
    ring
  have hmass2 : (∫ u, g u ^ 2) = a ^ 2 * b⁻¹ * Q := by
    simp only [g, mul_pow]
    rw [integral_const_mul]
    change a ^ 2 * (∫ u, (fun x => reciprocalProfile R hR x ^ 2) (b * u)) = _
    rw [Measure.integral_comp_mul_left (fun x => reciprocalProfile R hR x ^ 2) b,
      abs_of_pos (inv_pos.mpr hb)]
    simp only [smul_eq_mul, Q]
    ring
  have hmom : (∫ u, u * g u ^ 2) = (a ^ 2 / b) * b⁻¹ * B := by
    calc
      _ = ∫ u, (a ^ 2 / b) * ((b * u) * reciprocalProfile R hR (b * u) ^ 2) := by
        apply integral_congr_ae
        filter_upwards [] with u
        dsimp only [g]
        field_simp
      _ = _ := by
        rw [integral_const_mul]
        change (a ^ 2 / b) * (∫ u, (fun x => x * reciprocalProfile R hR x ^ 2) (b * u)) = _
        rw [Measure.integral_comp_mul_left (fun x => x * reciprocalProfile R hR x ^ 2) b,
          abs_of_pos (inv_pos.mpr hb)]
        simp only [smul_eq_mul, B]
        ring
  refine ⟨g, hsmooth, hcompact, hsupp, (fun u => mul_nonneg ha.le (reciprocalProfile_nonneg hR _)), ?_, ?_, ?_⟩
  · rw [hmass2]
    dsimp only [a, b]
    field_simp
    nlinarith [hroot2]
  · rw [hmass1]
    dsimp only [a, b]
    field_simp
    nlinarith [hroot2]
  · rw [hmom]
    change (a ^ 2 / b) * b⁻¹ * B = lambda * B / A ^ 2
    dsimp only [a, b]
    field_simp
    rw [hroot2]

theorem exists_small_first_moment_profile {lambda beta : ℝ}
    (hlambda : 0 < lambda) (hbeta : 0 < beta) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Ioi 0 ∧ (∀ u, 0 ≤ g u) ∧
      (∫ u, g u ^ 2) = 1 ∧ (∫ u, g u) = Real.sqrt lambda ∧
      (∫ u, u * g u ^ 2) < beta := by
  let t : ℝ := max (Real.log 4) (2 * lambda / beta) + 1
  have htlog : Real.log 4 < t := by dsimp [t]; linarith [le_max_left (Real.log 4) (2*lambda/beta)]
  have htlarge : 2 * lambda / beta < t := by dsimp [t]; linarith [le_max_right (Real.log 4) (2*lambda/beta)]
  have htpos : 0 < t := lt_trans (Real.log_pos (by norm_num : (1 : ℝ) < 4)) htlog
  let R : ℝ := Real.exp t
  have hR : 2 ≤ R := by
    have : 4 < R := by
      dsimp [R]
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      exact Real.exp_lt_exp.mpr htlog
    linarith
  obtain ⟨g, hgs, hgc, hgp, hgn, hg2, hg1, hgB⟩ :=
    exists_normalized_reciprocal_profile hlambda hR
  refine ⟨g, hgs, hgc, hgp, hgn, hg2, hg1, ?_⟩
  rw [hgB]
  have hA : t ≤ ∫ u, reciprocalProfile R hR u := by
    simpa only [R, Real.log_exp] using reciprocalProfile_mass_lower hR
  have hB : (∫ u, u * reciprocalProfile R hR u ^ 2) ≤ Real.log 4 + t := by
    convert reciprocalProfile_moment_upper hR using 1
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by exact (Real.exp_pos t).ne' : R ≠ 0)]
    simp only [R, Real.log_exp]
  apply (div_lt_iff₀ (sq_pos_of_pos (htpos.trans_le hA))).mpr
  have hva : 2 * lambda < t * beta := (div_lt_iff₀ hbeta).mp htlarge
  have hsq : t ^ 2 ≤ (∫ u, reciprocalProfile R hR u) ^ 2 := by nlinarith
  have hBt : (∫ u, u * reciprocalProfile R hR u ^ 2) < 2 * t := by linarith
  nlinarith

noncomputable def scaledProfileDensity (g : ℝ → ℝ) (k : ℝ) (u : ℝ) : ℝ :=
  k * g (k * u) ^ 2

noncomputable def productProfile (g : ℝ → ℝ) (k : ℝ) (j : ℕ) (t : Fin j → ℝ) : ℝ :=
  ∏ i, Real.sqrt k * g (k * t i)

noncomputable def productDensity (p : ℝ → ℝ) (j : ℕ) (t : Fin j → ℝ) : ℝ :=
  ∏ i, p (t i)

def coordinateSum {j : ℕ} (t : Fin j → ℝ) : ℝ := ∑ i, t i

theorem productProfile_sq (g : ℝ → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (j : ℕ) (t : Fin j → ℝ) :
    productProfile g k j t ^ 2 = productDensity (scaledProfileDensity g k) j t := by
  simp only [productProfile, productDensity, ← Finset.prod_pow, mul_pow,
    Real.sq_sqrt hk, scaledProfileDensity]

theorem scaledProfileDensity_integral {g : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hg : (∫ u, g u ^ 2) = 1) : (∫ u, scaledProfileDensity g k u) = 1 := by
  unfold scaledProfileDensity
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun u => g u ^ 2) k,
    abs_of_pos (inv_pos.mpr hk), smul_eq_mul, hg]
  field_simp

theorem scaledProfileDensity_moment (g : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ u, u * scaledProfileDensity g k u) = (∫ u, u * g u ^ 2) / k := by
  calc
    _ = ∫ u, (k * u) * g (k * u) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [] with u
      dsimp [scaledProfileDensity]
      ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun u => u * g u ^ 2) k,
        abs_of_pos (inv_pos.mpr hk), smul_eq_mul]
      ring

theorem productDensity_integral {p : ℝ → ℝ} (hp : (∫ u, p u) = 1) (j : ℕ) :
    (∫ t : Fin j → ℝ, productDensity p j t) = 1 := by
  simp only [productDensity, integral_fintype_prod_volume_eq_pow, hp, one_pow]

theorem productDensity_nonneg {p : ℝ → ℝ} (hp : ∀ u, 0 ≤ p u)
    (j : ℕ) (t : Fin j → ℝ) : 0 ≤ productDensity p j t :=
  Finset.prod_nonneg fun i _ => hp (t i)

theorem coordinate_mul_productDensity {p : ℝ → ℝ} {j : ℕ} (i : Fin j) (t : Fin j → ℝ) :
    t i * productDensity p j t =
      ∏ l, (if l = i then t l else 1) * p (t l) := by
  rw [Finset.prod_mul_distrib]
  simp [productDensity]

theorem coordinate_productDensity_integrable {p : ℝ → ℝ} {j : ℕ}
    (hp : Integrable p) (hp1 : Integrable (fun u => u * p u)) (i : Fin j) :
    Integrable (fun t : Fin j → ℝ => t i * productDensity p j t) := by
  simp only [coordinate_mul_productDensity]
  change Integrable (fun t : Fin j → ℝ =>
    ∏ l, (fun u : ℝ => (if l = i then u else 1) * p u) (t l))
      (Measure.pi fun _ : Fin j => (volume : Measure ℝ))
  apply Integrable.fintype_prod (f := fun l u => (if l = i then u else 1) * p u)
    (μ := fun _ : Fin j => (volume : Measure ℝ))
  intro l
  by_cases hl : l = i
  · simpa only [ite_eq_left hl] using hp1
  · simpa only [ite_eq_right hl, one_mul] using hp

theorem coordinate_productDensity_integral {p : ℝ → ℝ} {j : ℕ}
    (hp : (∫ u, p u) = 1) (i : Fin j) :
    (∫ t : Fin j → ℝ, t i * productDensity p j t) = ∫ u, u * p u := by
  simp only [coordinate_mul_productDensity]
  change (∫ t : Fin j → ℝ,
    ∏ l, (fun u : ℝ => (if l = i then u else 1) * p u) (t l)) = _
  rw [integral_fintype_prod_volume_eq_prod
    (fun l u => (if l = i then u else 1) * p u)]
  have hf : (fun l : Fin j => ∫ u : ℝ, (if l = i then u else 1) * p u) =
      fun l => if l = i then ∫ u, u * p u else 1 := by
    funext l
    split_ifs with hl
    · rfl
    · simpa only [one_mul] using hp
  rw [hf]
  simp

theorem coordinateSum_productDensity_integrable {p : ℝ → ℝ}
    (hp : Integrable p) (hp1 : Integrable (fun u => u * p u)) (j : ℕ) :
    Integrable (fun t : Fin j → ℝ => coordinateSum t * productDensity p j t) := by
  simp only [coordinateSum, Finset.sum_mul]
  exact integrable_finsetSum _ (fun i _ => coordinate_productDensity_integrable hp hp1 i)

theorem coordinateSum_productDensity_integral {p : ℝ → ℝ} (hp : (∫ u, p u) = 1)
    (hp0 : Integrable p) (hp1 : Integrable (fun u => u * p u)) (j : ℕ) :
    (∫ t : Fin j → ℝ, coordinateSum t * productDensity p j t) =
      (j : ℝ) * ∫ u, u * p u := by
  simp only [coordinateSum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => coordinate_productDensity_integrable hp0 hp1 i)]
  simp only [coordinate_productDensity_integral hp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem productDensity_ne_zero_coordinates {p : ℝ → ℝ} {j : ℕ}
    (hs : Function.support p ⊆ Ioi 0) {t : Fin j → ℝ}
    (ht : productDensity p j t ≠ 0) (i : Fin j) : 0 < t i := by
  apply hs
  exact (Finset.prod_ne_zero_iff.mp ht) i (Finset.mem_univ i)

theorem productDensity_ne_zero_sum_nonneg {p : ℝ → ℝ} {j : ℕ}
    (hs : Function.support p ⊆ Ioi 0) {t : Fin j → ℝ}
    (ht : productDensity p j t ≠ 0) : 0 ≤ coordinateSum t := by
  exact Finset.sum_nonneg fun i _ => (productDensity_ne_zero_coordinates hs ht i).le

theorem productDensity_compact {p : ℝ → ℝ} (hp : HasCompactSupport p) (j : ℕ) :
    HasCompactSupport (productDensity p j) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _ => hp)
  intro t ht i _
  exact subset_closure (show t i ∈ Function.support p from
    (Finset.prod_ne_zero_iff.mp ht) i (Finset.mem_univ i))

theorem productDensity_continuous {p : ℝ → ℝ} (hp : Continuous p) (j : ℕ) :
    Continuous (productDensity p j) := by
  unfold productDensity
  fun_prop

theorem productDensity_integrable {p : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (j : ℕ) : Integrable (productDensity p j) :=
  (productDensity_continuous hp j).integrable_of_hasCompactSupport (productDensity_compact hpc j)

theorem poly_productDensity_integrable {p : ℝ → ℝ} {j : ℕ} (hp : Continuous p)
    (hpc : HasCompactSupport p) {P : (Fin j → ℝ) → ℝ} (hP : Continuous P) :
    Integrable (fun t => P t * productDensity p j t) :=
  (hP.mul (productDensity_continuous hp j)).integrable_of_hasCompactSupport
    ((productDensity_compact hpc j).mul_left)

theorem one_coordinate_productDensity {p f : ℝ → ℝ} {j : ℕ}
    (i : Fin j) (t : Fin j → ℝ) :
    f (t i) * productDensity p j t =
      ∏ l, (if l = i then f (t l) else 1) * p (t l) := by
  rw [Finset.prod_mul_distrib]
  simp [productDensity]

theorem two_coordinate_productDensity {p f : ℝ → ℝ} {j : ℕ}
    (i l : Fin j) (hil : i ≠ l) (t : Fin j → ℝ) :
    (f (t i) * f (t l)) * productDensity p j t =
      ∏ a, (if a = i then f (t a) else if a = l then f (t a) else 1) * p (t a) := by
  have hf : (fun a : Fin j => if a = i then f (t a) else if a = l then f (t a) else 1) =
      fun a => (if a = i then f (t a) else 1) * (if a = l then f (t a) else 1) := by
    funext a
    by_cases hai : a = i
    · subst a
      simp [hil]
    · simp [hai]
  rw [Finset.prod_mul_distrib, hf, Finset.prod_mul_distrib]
  simp [productDensity]

theorem one_coordinate_productDensity_integral {p f : ℝ → ℝ} {j : ℕ}
    (hp : (∫ u, p u) = 1) (i : Fin j) :
    (∫ t : Fin j → ℝ, f (t i) * productDensity p j t) = ∫ u, f u * p u := by
  simp only [one_coordinate_productDensity]
  rw [integral_fintype_prod_volume_eq_prod
    (fun l u => (if l = i then f u else 1) * p u)]
  have hf : (fun l : Fin j => ∫ u : ℝ, (if l = i then f u else 1) * p u) =
      fun l => if l = i then ∫ u, f u * p u else 1 := by
    funext l
    split_ifs with hl
    · rfl
    · simpa only [one_mul] using hp
  rw [hf]
  simp

theorem two_coordinate_productDensity_integral {p f : ℝ → ℝ} {j : ℕ}
    (hp : (∫ u, p u) = 1) (i l : Fin j) (hil : i ≠ l) :
    (∫ t : Fin j → ℝ, (f (t i) * f (t l)) * productDensity p j t) =
      (∫ u, f u * p u)^2 := by
  simp only [two_coordinate_productDensity i l hil]
  rw [integral_fintype_prod_volume_eq_prod
    (fun a u => (if a = i then f u else if a = l then f u else 1) * p u)]
  have hf : (fun a : Fin j => ∫ u : ℝ,
      (if a = i then f u else if a = l then f u else 1) * p u) =
      fun a => (if a = i then ∫ u, f u * p u else 1) *
        (if a = l then ∫ u, f u * p u else 1) := by
    funext a
    by_cases hai : a = i
    · subst a
      simp [hil]
    · by_cases hal : a = l
      · subst a
        simp [hil.symm]
      · simp [hai, hal, hp]
  rw [hf, Finset.prod_mul_distrib]
  simp [pow_two]

end LargePrimeGaps

end OAI

end

-- Source module OAI.NumberTheory.PrimeGaps.ProfileVariance
section
namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

theorem centered_profile_integral {p : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpi : (∫ u, p u) = 1) :
    (∫ u, (u - ∫ v, v * p v) * p u) = 0 := by
  simp only [sub_mul]
  have hp0 : Integrable p := hp.integrable_of_hasCompactSupport hpc
  have hp1 : Integrable (fun u => u * p u) :=
    (continuous_id.mul hp).integrable_of_hasCompactSupport hpc.mul_left
  rw [integral_sub hp1 (hp0.const_mul _), integral_const_mul, hpi]
  ring

theorem coordinateSum_variance {p : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpi : (∫ u, p u) = 1) (j : ℕ) :
    (∫ t : Fin j → ℝ, (coordinateSum t - (j : ℝ) * ∫ u, u * p u)^2 *
      productDensity p j t) = (j : ℝ) * ∫ u, (u - ∫ v, v * p v)^2 * p u := by
  let m : ℝ := ∫ u, u * p u
  have hexpand (t : Fin j → ℝ) :
      (coordinateSum t - (j : ℝ) * m)^2 * productDensity p j t =
      ∑ i, ∑ l, ((t i - m) * (t l - m)) * productDensity p j t := by
    have hs : coordinateSum t - (j : ℝ) * m = ∑ i : Fin j, (t i - m) := by
      simp [coordinateSum, Finset.sum_sub_distrib]
    rw [hs, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
  change (∫ t : Fin j → ℝ, (coordinateSum t - (j : ℝ) * m)^2 *
    productDensity p j t) = (j : ℝ) * ∫ u, (u - m)^2 * p u
  simp only [hexpand]
  have hint (i l : Fin j) : Integrable (fun t : Fin j → ℝ =>
      ((t i - m) * (t l - m)) * productDensity p j t) :=
    poly_productDensity_integrable hp hpc (by fun_prop)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hint i l))]
  simp only [integral_finsetSum _ (fun l _ => hint _ l)]
  have hterm (i l : Fin j) :
      (∫ t : Fin j → ℝ, ((t i - m) * (t l - m)) * productDensity p j t) =
      if l = i then ∫ u, (u - m)^2 * p u else 0 := by
    split_ifs with hli
    · subst l
      simpa only [← pow_two] using
        (one_coordinate_productDensity_integral (f := fun u => (u-m)^2) hpi i)
    · rw [two_coordinate_productDensity_integral (f := fun u => u-m) hpi i l (Ne.symm hli),
        centered_profile_integral hp hpc hpi]
      norm_num
  simp only [hterm]
  simp [m]

theorem scaledProfileDensity_continuous {g : ℝ → ℝ} (hg : Continuous g) (k : ℝ) :
    Continuous (scaledProfileDensity g k) := by
  unfold scaledProfileDensity
  fun_prop

theorem scaledProfileDensity_compact {g : ℝ → ℝ} (hg : HasCompactSupport g)
    {k : ℝ} (hk : k ≠ 0) : HasCompactSupport (scaledProfileDensity g k) := by
  have hh : HasCompactSupport (fun u => g (k*u)^2) := by
    have hh := (hg.comp_smul hk).mul_right (f' := fun u => g (k*u))
    change HasCompactSupport (fun u => g (k*u) * g (k*u)) at hh
    simpa only [pow_two] using hh
  exact hh.mul_left

theorem scaledProfileDensity_variance (g : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ u, (u - (∫ v, v * g v^2)/k)^2 * scaledProfileDensity g k u) =
      (∫ u, (u - ∫ v, v * g v^2)^2 * g u^2) / k^2 := by
  let m : ℝ := ∫ u, u * g u^2
  calc
    _ = k⁻¹ * ∫ u, (k*u - m)^2 * g (k*u)^2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      dsimp only [scaledProfileDensity]
      change (u - m / k)^2 * (k * g (k*u)^2) = _
      field_simp
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun u => (u-m)^2 * g u^2) k,
        abs_of_pos (inv_pos.mpr hk), smul_eq_mul]
      dsimp only [m]
      ring

theorem concentrated_cutoff_mass {p chi : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpn : ∀ u, 0 ≤ p u) (hpi : (∫ u, p u) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    {beta d : ℝ} (hd : 0 < d) (hflat : ∀ s ≤ beta, chi s = 1)
    (j : ℕ) (hmean : (j : ℝ) * (∫ u, u*p u) + d ≤ beta) :
    1 - ((j : ℝ) * ∫ u, (u - ∫ v, v*p v)^2 * p u) / d^2 ≤
      ∫ t : Fin j → ℝ, productDensity p j t * chi (coordinateSum t)^2 := by
  let m : ℝ := (j : ℝ) * (∫ u, u*p u)
  have hD := productDensity_integrable hp hpc j
  have hC : Integrable (fun t : Fin j → ℝ =>
      productDensity p j t * chi (coordinateSum t)^2) := by
    simpa only [mul_comm] using
      (poly_productDensity_integrable hp hpc
        (P := fun t : Fin j → ℝ => chi (coordinateSum t)^2) (by
          unfold coordinateSum
          fun_prop))
  have hV : Integrable (fun t : Fin j → ℝ =>
      (coordinateSum t - m)^2 * productDensity p j t) :=
    poly_productDensity_integrable hp hpc (by unfold coordinateSum; fun_prop)
  have hle (t : Fin j → ℝ) :
      productDensity p j t - productDensity p j t * chi (coordinateSum t)^2 ≤
        ((coordinateSum t - m)^2 * productDensity p j t) / d^2 := by
    have hDn := productDensity_nonneg hpn j t
    have hc0 := hchi0 (coordinateSum t)
    have hc1 := hchi1 (coordinateSum t)
    by_cases ht : coordinateSum t ≤ beta
    · rw [hflat _ ht]
      simpa only [one_pow, mul_one, sub_self] using
        (div_nonneg (mul_nonneg (sq_nonneg _) hDn) (sq_nonneg d))
    · have hdm : d ≤ coordinateSum t - m := by dsimp only [m]; linarith
      have hd2 : 0 < d^2 := sq_pos_of_pos hd
      apply (le_div_iff₀ hd2).mpr
      have hc2 : 0 ≤ chi (coordinateSum t)^2 := sq_nonneg _
      have hv2 : d^2 ≤ (coordinateSum t - m)^2 := by nlinarith
      calc
        _ ≤ productDensity p j t * d^2 :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hDn hc2)) hd2.le
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hv2 hDn]
  have hint := integral_mono (hD.sub hC) (hV.div_const (d^2)) hle
  dsimp only [Pi.sub_apply] at hint
  rw [integral_sub hD hC, productDensity_integral hpi, integral_div] at hint
  change 1 - _ ≤ (∫ t : Fin j → ℝ,
    (coordinateSum t - (j:ℝ)*(∫ u, u*p u))^2 * productDensity p j t) / d^2 at hint
  rw [coordinateSum_variance hp hpc hpi] at hint
  linarith

theorem cutoff_mass_le_one {p chi : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpn : ∀ u, 0 ≤ p u) (hpi : (∫ u, p u) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1) (j : ℕ) :
    (∫ t : Fin j → ℝ, productDensity p j t * chi (coordinateSum t)^2) ≤ 1 := by
  rw [← productDensity_integral hpi j]
  apply integral_mono
  · simpa only [mul_comm] using
      (poly_productDensity_integrable hp hpc
        (P := fun t : Fin j → ℝ => chi (coordinateSum t)^2) (by
          unfold coordinateSum
          fun_prop))
  · exact productDensity_integrable hp hpc j
  · intro t
    have hc0 := hchi0 (coordinateSum t)
    have hc1 := hchi1 (coordinateSum t)
    have hc2 : chi (coordinateSum t)^2 ≤ 1 := by nlinarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc2 (productDensity_nonneg hpn j t)

noncomputable def simplexCutoff (beta gamma : ℝ) (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s-beta)/(gamma-beta))

theorem simplexCutoff_smooth (beta gamma : ℝ) : ContDiff ℝ ∞ (simplexCutoff beta gamma) := by
  unfold simplexCutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem simplexCutoff_nonneg (beta gamma s : ℝ) : 0 ≤ simplexCutoff beta gamma s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem simplexCutoff_le_one (beta gamma s : ℝ) : simplexCutoff beta gamma s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem simplexCutoff_eq_one {beta gamma s : ℝ} (hbg : beta < gamma) (hs : s ≤ beta) :
    simplexCutoff beta gamma s = 1 := by
  unfold simplexCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) (sub_pos.mpr hbg).le), sub_zero]

theorem simplexCutoff_eq_zero {beta gamma s : ℝ} (hbg : beta < gamma) (hs : gamma ≤ s) :
    simplexCutoff beta gamma s = 0 := by
  unfold simplexCutoff
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hbg)).mpr (by linarith))]
  ring

noncomputable def cutoffDeletion (g chi : ℝ → ℝ) (k s : ℝ) : ℝ :=
  ∫ u, g u * chi (s+u/k)

theorem cutoffDeletion_continuous {g chi : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hchi : Continuous chi) (k : ℝ) :
    Continuous (cutoffDeletion g chi k) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support hgc
  · exact (show Continuous (Function.uncurry fun s u : ℝ => g u * chi (s+u/k)) by
      unfold Function.uncurry
      fun_prop).continuousOn
  · intro s u _ hu
    rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]

theorem cutoffDeletion_integrable {g chi : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hchi : Continuous chi) (k s : ℝ) :
    Integrable (fun u => g u * chi (s+u/k)) :=
  (hg.mul (hchi.comp (by fun_prop))).integrable_of_hasCompactSupport hgc.mul_right

theorem cutoffDeletion_nonneg {g chi : ℝ → ℝ} (hg : ∀ u, 0 ≤ g u)
    (hchi : ∀ s, 0 ≤ chi s) (k s : ℝ) : 0 ≤ cutoffDeletion g chi k s :=
  integral_nonneg fun u => mul_nonneg (hg u) (hchi _)

theorem cutoffDeletion_le_mass {g chi : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hchi : Continuous chi)
    (hgn : ∀ u, 0 ≤ g u) (hchi1 : ∀ s, chi s ≤ 1) (k s : ℝ) :
    cutoffDeletion g chi k s ≤ ∫ u, g u := by
  apply integral_mono (cutoffDeletion_integrable hg hgc hchi k s)
    (hg.integrable_of_hasCompactSupport hgc)
  intro u
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hchi1 _) (hgn u)

theorem cutoffDeletion_eq_mass {g chi : ℝ → ℝ} {k beta B s : ℝ} (hk : 0 < k)
    (hB : ∀ u ∈ Function.support g, u ≤ B)
    (hflat : ∀ x ≤ beta, chi x = 1) (hs : s ≤ beta-B/k) :
    cutoffDeletion g chi k s = ∫ u, g u := by
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu : g u = 0
  · simp only [hu, zero_mul]
  · rw [hflat (s+u/k) ?_, mul_one]
    have hub := hB u hu
    have hud := (div_le_div_iff_of_pos_right hk).mpr hub
    linarith

noncomputable def cancellationBracket (g chi : ℝ → ℝ) (lambda k : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  chi s - (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * cutoffDeletion g chi k s

theorem cancellationBracket_continuous {g chi : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hchi : Continuous chi) (lambda k : ℝ) (j : ℕ) :
    Continuous (cancellationBracket g chi lambda k j) :=
  hchi.sub ((cutoffDeletion_continuous hg hgc hchi k).const_mul _)

theorem cancellationBracket_abs_le_one {g chi : ℝ → ℝ} {lambda k : ℝ}
    (hlambda : 0 < lambda) (hk : 0 < k) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgn : ∀ u, 0 ≤ g u) (hgi : (∫ u, g u) = Real.sqrt lambda)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (j : ℕ) (hjk : (j:ℝ)+1 ≤ k) (s : ℝ) :
    |cancellationBracket g chi lambda k j s| ≤ 1 := by
  have hlr : 0 < Real.sqrt lambda := Real.sqrt_pos.mpr hlambda
  have h0 := cutoffDeletion_nonneg hgn hchi0 k s
  have h1 := cutoffDeletion_le_mass hg hgc hchi hgn hchi1 k s
  rw [hgi] at h1
  have ha0 : 0 ≤ Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda := by positivity
  have ha1 : Real.sqrt (((j:ℝ)+1)/k) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by rw [one_pow]; exact (div_le_one hk).mpr hjk⟩
  have hprod : (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * cutoffDeletion g chi k s ≤ 1 := calc
    _ ≤ (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * Real.sqrt lambda :=
      mul_le_mul_of_nonneg_left h1 ha0
    _ = Real.sqrt (((j:ℝ)+1)/k) := div_mul_cancel₀ _ hlr.ne'
    _ ≤ 1 := ha1
  have hprodn := mul_nonneg ha0 h0
  unfold cancellationBracket
  rw [abs_le]
  constructor <;> linarith [hchi0 s, hchi1 s]

theorem cancellationBracket_flat {g chi : ℝ → ℝ} {lambda k beta B s : ℝ}
    (hlambda : 0 < lambda) (hk : 0 < k)
    (hgi : (∫ u, g u) = Real.sqrt lambda)
    (hB : ∀ u ∈ Function.support g, u ≤ B) (hB0 : 0 ≤ B)
    (hflat : ∀ x ≤ beta, chi x = 1) (hs : s ≤ beta-B/k) (j : ℕ) :
    cancellationBracket g chi lambda k j s = 1 - Real.sqrt (((j:ℝ)+1)/k) := by
  unfold cancellationBracket
  rw [cutoffDeletion_eq_mass hk hB hflat hs, hgi,
    hflat s (by linarith [div_nonneg hB0 hk.le]),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hlambda).ne']

theorem concentrated_function_sq {p b : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpn : ∀ u, 0 ≤ p u) (hpi : (∫ u, p u) = 1)
    (hb : Continuous b) (hb1 : ∀ s, |b s| ≤ 1)
    {beta d eta : ℝ} (hd : 0 < d) (heta : 0 ≤ eta)
    (hflat : ∀ s ≤ beta, b s^2 ≤ eta) (j : ℕ)
    (hmean : (j : ℝ) * (∫ u, u*p u) + d ≤ beta) :
    (∫ t : Fin j → ℝ, productDensity p j t * b (coordinateSum t)^2) ≤
      eta + ((j : ℝ) * ∫ u, (u - ∫ v, v*p v)^2 * p u) / d^2 := by
  let m : ℝ := (j : ℝ) * (∫ u, u*p u)
  have hD := productDensity_integrable hp hpc j
  have hC : Integrable (fun t : Fin j → ℝ =>
      productDensity p j t * b (coordinateSum t)^2) := by
    simpa only [mul_comm] using
      (poly_productDensity_integrable hp hpc
        (P := fun t : Fin j → ℝ => b (coordinateSum t)^2) (by
          unfold coordinateSum
          fun_prop))
  have hV : Integrable (fun t : Fin j → ℝ =>
      (coordinateSum t - m)^2 * productDensity p j t) :=
    poly_productDensity_integrable hp hpc (by unfold coordinateSum; fun_prop)
  have hle (t : Fin j → ℝ) :
      productDensity p j t * b (coordinateSum t)^2 ≤
        eta * productDensity p j t +
        ((coordinateSum t - m)^2 * productDensity p j t) / d^2 := by
    have hDn := productDensity_nonneg hpn j t
    have hvn : 0 ≤ ((coordinateSum t-m)^2 * productDensity p j t) / d^2 := by positivity
    by_cases ht : coordinateSum t ≤ beta
    · have hb2 := hflat _ ht
      nlinarith [mul_le_mul_of_nonneg_left hb2 hDn]
    · have hdm : d ≤ coordinateSum t - m := by dsimp only [m]; linarith
      have hd2 : 0 < d^2 := sq_pos_of_pos hd
      have hv2 : d^2 ≤ (coordinateSum t - m)^2 := by nlinarith
      have hDle : productDensity p j t ≤
          ((coordinateSum t - m)^2 * productDensity p j t) / d^2 := by
        apply (le_div_iff₀ hd2).mpr
        nlinarith [mul_le_mul_of_nonneg_left hv2 hDn]
      have hb2 : b (coordinateSum t)^2 ≤ 1 := by
        have := abs_le.mp (hb1 (coordinateSum t))
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hb2 hDn, mul_nonneg heta hDn]
  have hint := integral_mono hC ((hD.const_mul eta).add (hV.div_const (d^2))) hle
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (hD.const_mul eta) (hV.div_const (d^2)), integral_const_mul,
    productDensity_integral hpi, mul_one, integral_div] at hint
  change _ ≤ eta + (∫ t : Fin j → ℝ,
    (coordinateSum t - (j:ℝ)*(∫ u, u*p u))^2 * productDensity p j t) / d^2 at hint
  rwa [coordinateSum_variance hp hpc hpi] at hint

theorem profile_first_moment_nonneg {g : ℝ → ℝ}
    (hs : Function.support g ⊆ Ioi 0) : 0 ≤ ∫ u, u * g u^2 := by
  apply integral_nonneg
  intro u
  by_cases hu : g u = 0
  · simp only [hu, zero_pow (by decide : 2 ≠ 0), mul_zero, Pi.zero_apply, le_refl]
  · exact mul_nonneg (hs hu).le (sq_nonneg _)

theorem scaled_level_moment_bound {g : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hm : 0 ≤ ∫ u, u*g u^2) (j : ℕ) (hjk : (j:ℝ) ≤ k) :
    (j:ℝ) * (∫ u, u * scaledProfileDensity g k u) ≤ ∫ u, u*g u^2 := by
  rw [scaledProfileDensity_moment g hk]
  have : (j:ℝ) / k ≤ 1 := (div_le_one hk).mpr hjk
  have h := mul_le_mul_of_nonneg_right this hm
  simpa only [div_mul_eq_mul_div, mul_div_assoc, one_mul] using h

theorem scaled_level_variance_bound {g : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (j : ℕ) (hjk : (j:ℝ) ≤ k) :
    (j:ℝ) * (∫ u, (u-∫ v, v * scaledProfileDensity g k v)^2 *
      scaledProfileDensity g k u) ≤ (∫ u, (u-∫ v, v*g v^2)^2 * g u^2)/k := by
  rw [scaledProfileDensity_moment g hk, scaledProfileDensity_variance g hk]
  have hv : 0 ≤ ∫ u, (u-∫ v, v*g v^2)^2 * g u^2 :=
    integral_nonneg fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdiv : (j:ℝ) / k^2 ≤ 1/k := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hk) hk).mpr
    nlinarith
  have h := mul_le_mul_of_nonneg_right hdiv hv
  simpa only [div_mul_eq_mul_div, mul_div_assoc, one_mul] using h

theorem scaled_cutoff_mass_bounds {g chi : ℝ → ℝ} {k beta : ℝ}
    (hk : 0 < k) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hg2 : (∫ u, g u^2) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta)
    (j : ℕ) (hjk : (j:ℝ) ≤ k) :
    let d := beta - ∫ u, u*g u^2
    let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
    1-v/(k*d^2) ≤ (∫ t : Fin j → ℝ,
      productDensity (scaledProfileDensity g k) j t * chi (coordinateSum t)^2) ∧
    (∫ t : Fin j → ℝ,
      productDensity (scaledProfileDensity g k) j t * chi (coordinateSum t)^2) ≤ 1 := by
  dsimp only
  have hp := scaledProfileDensity_continuous hg k
  have hpc := scaledProfileDensity_compact hgc hk.ne'
  have hpn : ∀ u, 0 ≤ scaledProfileDensity g k u := fun u => mul_nonneg hk.le (sq_nonneg _)
  have hpi := scaledProfileDensity_integral hk hg2
  constructor
  · have hb := concentrated_cutoff_mass hp hpc hpn hpi hchi hchi0 hchi1
      (sub_pos.mpr hmu) hflat j (by
        have := scaled_level_moment_bound hk (profile_first_moment_nonneg hgs) j hjk
        linarith)
    have hv := scaled_level_variance_bound (g := g) hk j hjk
    have hd2 : 0 < (beta - ∫ u, u*g u^2)^2 := sq_pos_of_pos (sub_pos.mpr hmu)
    have hdiv := div_le_div_of_nonneg_right hv hd2.le
    have heq : (∫ u, (u-∫ v, v*g v^2)^2 * g u^2)/k/(beta-∫ u, u*g u^2)^2 =
      (∫ u, (u-∫ v, v*g v^2)^2 * g u^2)/(k*(beta-∫ u, u*g u^2)^2) := by rw [div_div]
    rw [heq] at hdiv
    linarith
  · exact cutoff_mass_le_one hp hpc hpn hpi hchi hchi0 hchi1 j

theorem one_sub_sqrt_level_sq {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r)
    (j : ℕ) (hupper : (j:ℝ)+1 ≤ k) (hlower : k-r ≤ (j:ℝ)+1) :
    (1-Real.sqrt (((j:ℝ)+1)/k))^2 ≤ (r/k)^2 := by
  have hx : 0 ≤ ((j:ℝ)+1)/k := by positivity
  have hx1 : ((j:ℝ)+1)/k ≤ 1 := (div_le_one hk).mpr hupper
  have hs : Real.sqrt (((j:ℝ)+1)/k)^2 = ((j:ℝ)+1)/k := Real.sq_sqrt hx
  have hs0 := Real.sqrt_nonneg (((j:ℝ)+1)/k)
  have hs1 : Real.sqrt (((j:ℝ)+1)/k) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using hx1⟩
  have hxs : ((j:ℝ)+1)/k ≤ Real.sqrt (((j:ℝ)+1)/k) := by nlinarith
  have hl : 1-r/k ≤ ((j:ℝ)+1)/k := by
    have := (div_le_div_iff_of_pos_right hk).mpr hlower
    rw [sub_div, div_self hk.ne'] at this
    exact this
  have hrk : 0 ≤ r/k := div_nonneg hr hk.le
  nlinarith

theorem scaled_cancellation_integral_bound {g chi : ℝ → ℝ}
    {lambda k r beta B : ℝ} (hlambda : 0 < lambda) (hk : 0 < k) (hr : 0 ≤ r)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hgn : ∀ u, 0 ≤ g u)
    (hg2 : (∫ u, g u^2) = 1) (hg1 : (∫ u, g u) = Real.sqrt lambda)
    (hB : ∀ u ∈ Function.support g, u ≤ B) (hB0 : 0 ≤ B)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta)
    (hBk : B/k ≤ (beta - ∫ u, u*g u^2)/2)
    (j : ℕ) (hupper : (j:ℝ)+1 ≤ k) (hlower : k-r ≤ (j:ℝ)+1) :
    let d := beta - ∫ u, u*g u^2
    let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
    (∫ t : Fin j → ℝ, productDensity (scaledProfileDensity g k) j t *
      cancellationBracket g chi lambda k j (coordinateSum t)^2) ≤
      (r/k)^2 + 4*v/(k*d^2) := by
  dsimp only
  let d : ℝ := beta - ∫ u, u*g u^2
  have hd : 0 < d := sub_pos.mpr hmu
  have hp := scaledProfileDensity_continuous hg k
  have hpc := scaledProfileDensity_compact hgc hk.ne'
  have hpn : ∀ u, 0 ≤ scaledProfileDensity g k u := fun u => mul_nonneg hk.le (sq_nonneg _)
  have hpi := scaledProfileDensity_integral hk hg2
  have hb := concentrated_function_sq hp hpc hpn hpi
    (cancellationBracket_continuous hg hgc hchi lambda k j)
    (cancellationBracket_abs_le_one hlambda hk hg hgc hgn hg1 hchi hchi0 hchi1 j hupper)
    (beta := beta-B/k) (d := d/2) (div_pos hd (by norm_num)) (sq_nonneg (r/k))
    (fun s hs => by
      rw [cancellationBracket_flat hlambda hk hg1 hB hB0 hflat hs j]
      exact one_sub_sqrt_level_sq hk hr j hupper hlower) j (by
      have := scaled_level_moment_bound hk (profile_first_moment_nonneg hgs) j (by linarith)
      dsimp only [d]
      linarith)
  have hv := scaled_level_variance_bound (g := g) hk j (by linarith)
  have hdiv := div_le_div_of_nonneg_right hv (sq_nonneg (d/2))
  have heq (v : ℝ) : v/k/(d/2)^2 = 4*v/(k*d^2) := by
    field_simp
    norm_num
  rw [heq] at hdiv
  exact hb.trans (add_le_add (le_refl _) hdiv)

noncomputable def alpha (lambda : ℝ) (j : ℕ) : ℝ := lambda^j / j.factorial

theorem alpha_pos {lambda : ℝ} (hlambda : 0 < lambda) (j : ℕ) : 0 < alpha lambda j :=
  div_pos (pow_pos hlambda j) (by exact_mod_cast Nat.factorial_pos j)

theorem alpha_succ (lambda : ℝ) (j : ℕ) :
    alpha lambda (j+1) = alpha lambda j * lambda / ((j:ℝ)+1) := by
  unfold alpha
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_mul_div, div_div, mul_comm (j.factorial:ℝ)]

theorem sqrt_alpha_succ_ratio {lambda k : ℝ} (hlambda : 0 < lambda) (hk : 0 < k) (j : ℕ) :
    Real.sqrt (alpha lambda j) * (Real.sqrt k / k) /
      Real.sqrt (alpha lambda (j+1)) = Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda := by
  have ha := alpha_pos hlambda j
  have ha1 := alpha_pos hlambda (j+1)
  have hlr := Real.sqrt_pos.mpr hlambda
  have hkr := Real.sqrt_pos.mpr hk
  have har := Real.sqrt_pos.mpr ha
  have ha1r := Real.sqrt_pos.mpr ha1
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hs : (Real.sqrt (((j:ℝ)+1)/k))^2 = ((j:ℝ)+1)/k :=
    Real.sq_sqrt (div_nonneg hj.le hk.le)
  have heq : (Real.sqrt (alpha lambda j) * (Real.sqrt k / k) /
      Real.sqrt (alpha lambda (j+1)))^2 =
      (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda)^2 := by
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hk.le,
      Real.sq_sqrt ha1.le, div_pow, hs, Real.sq_sqrt hlambda.le, alpha_succ]
    field_simp [ha.ne', hk.ne', hlambda.ne', hj.ne']
  have hleft : 0 ≤ Real.sqrt (alpha lambda j) * (Real.sqrt k / k) /
      Real.sqrt (alpha lambda (j+1)) := by positivity
  have hright : 0 ≤ Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda := by positivity
  nlinarith

theorem productProfile_snoc (g : ℝ → ℝ) (k : ℝ) (j : ℕ) (t : Fin j → ℝ) (u : ℝ) :
    productProfile g k (j+1) (Fin.snoc t u) = productProfile g k j t * Real.sqrt k * g (k*u) := by
  unfold productProfile
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

theorem coordinateSum_snoc (j : ℕ) (t : Fin j → ℝ) (u : ℝ) :
    coordinateSum (Fin.snoc t u) = coordinateSum t + u := by
  unfold coordinateSum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

noncomputable def levelFunction (g chi : ℝ → ℝ) (lambda k r : ℝ)
    (j : ℕ) (t : Fin j → ℝ) : ℝ :=
  ((-1:ℝ)^j / (Real.sqrt r * Real.sqrt (alpha lambda j))) *
    productProfile g k j t * chi (coordinateSum t)

noncomputable def deleteCoordinate {j : ℕ} (f : (Fin (j+1) → ℝ) → ℝ)
    (t : Fin j → ℝ) : ℝ := ∫ u : ℝ, f (Fin.snoc t u)

theorem levelFunction_delete {g chi : ℝ → ℝ} {lambda k r : ℝ}
    (hk : 0 < k) (j : ℕ) (t : Fin j → ℝ) :
    deleteCoordinate (levelFunction g chi lambda k r (j+1)) t =
      ((-1:ℝ)^(j+1) / (Real.sqrt r * Real.sqrt (alpha lambda (j+1)))) *
      productProfile g k j t * (Real.sqrt k / k) * cutoffDeletion g chi k (coordinateSum t) := by
  unfold deleteCoordinate levelFunction
  simp only [productProfile_snoc, coordinateSum_snoc]
  let A := ((-1:ℝ)^(j+1) / (Real.sqrt r * Real.sqrt (alpha lambda (j+1)))) *
    productProfile g k j t * Real.sqrt k
  have heq : (fun u => ((-1:ℝ)^(j+1) / (Real.sqrt r * Real.sqrt (alpha lambda (j+1)))) *
      (productProfile g k j t * Real.sqrt k * g (k*u)) * chi (coordinateSum t+u)) =
      fun u => A * (g (k*u) * chi (coordinateSum t+(k*u)/k)) := by
    funext u
    dsimp only [A]
    rw [mul_div_cancel_left₀ _ hk.ne']
    ring
  rw [heq, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun u => g u * chi (coordinateSum t+u/k)) k,
    abs_of_pos (inv_pos.mpr hk), smul_eq_mul]
  unfold cutoffDeletion
  dsimp only [A]
  ring

end LargePrimeGaps

end OAI

end
