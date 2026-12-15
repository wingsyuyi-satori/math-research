module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU024
public import XU026
public import XUCommon

@[expose] public section

-- Source module Erdos821.P7Char.SmallConductor
section
/-! Small conductors: for a fixed complementary variable the extracted prime sum is
separated harmonically; the coprimality to `h` removes boundedly many primes. -/
noncomputable section
open scoped BigOperators ContDiff
open Filter MeasureTheory Erdos821.Blueprint.Analytic
open scoped Classical

namespace Erdos821.P7Char

open Erdos821.Blueprint

/-- Character value restricted to integers coprime to `h`. -/
def cv {Q : ℕ} (h : ℕ) (χ : CharacterIndex Q) (n : ℕ) : ℂ :=
  if Nat.Coprime n h then charValue χ n else 0

theorem charValue_mul {Q : ℕ} (χ : CharacterIndex Q) (m n : ℕ) :
    charValue χ (m * n) = charValue χ m * charValue χ n := by
  unfold charValue
  rw [Nat.cast_mul, map_mul]

theorem charValue_norm_le {Q : ℕ} (χ : CharacterIndex Q) (n : ℕ) : ‖charValue χ n‖ ≤ 1 :=
  DirichletCharacter.norm_le_one _ _

theorem cv_mul {Q : ℕ} (h : ℕ) (χ : CharacterIndex Q) (m n : ℕ) :
    cv h χ (m * n) = cv h χ m * cv h χ n := by
  unfold cv
  by_cases hm : Nat.Coprime m h
  · by_cases hn : Nat.Coprime n h
    · rw [if_pos (Nat.coprime_mul_iff_left.2 ⟨hm, hn⟩), if_pos hm, if_pos hn, charValue_mul]
    · rw [if_neg (fun H => hn (Nat.coprime_mul_iff_left.1 H).2), if_neg hn, mul_zero]
  · rw [if_neg (fun H => hm (Nat.coprime_mul_iff_left.1 H).1), if_neg hm, zero_mul]

theorem cv_norm_le {Q : ℕ} (h : ℕ) (χ : CharacterIndex Q) (n : ℕ) : ‖cv h χ n‖ ≤ 1 := by
  unfold cv
  split_ifs
  · exact charValue_norm_le χ n
  · simp

theorem twisted_eq_cv (I : Finset ℕ) (w : ℕ → ℝ) (h : ℕ) {Q : ℕ} (χ : CharacterIndex Q) :
    twisted I w h χ = ∑ u ∈ I, (w u : ℂ) * cv h χ u := by
  unfold twisted cv
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  split_ifs <;> simp

theorem harmonic_sum_continuous {Q : ℕ} (χ : CharacterIndex Q) (S : Finset ℕ) :
    Continuous (fun t => ∑ p ∈ S, charValue χ p * tw p t / (p : ℂ)) :=
  continuous_finset_sum _ (fun p _ => (continuous_const.mul (tw_continuous p)).div_const _)

/-- Small-conductor bound for one character and one `h`. -/
theorem small_twisted_bound (C : CandidateData) (x : ℝ) (hx : 0 < x) (jstar : ℕ)
    (s₀ : C.bands.Slot x)
    (hB : ∀ p ∈ C.bands.slotValues x jstar s₀,
      p.Prime ∧ S56Core.GroupFree (C.bands.groups x) p)
    (hψ : Function.support C.psi ⊆ Set.Icc 1 2) (Mψ : ℝ) (hMψ : ∀ y, |C.psi y| ≤ Mψ)
    (N₀ : ℕ) (hN : ∀ p ∈ C.bands.slotValues x jstar s₀, ⌊2 * x⌋₊ / p ≤ N₀)
    (a₂ : ℝ → ℂ) (hrep : CutoffRep (fun y => y * C.psi y) a₂)
    (Q h : ℕ) (χ : CharacterIndex Q) (cS : ℝ)
    (hcount : (((C.bands.slotValues x jstar s₀).filter (fun p => ¬ Nat.Coprime p h)).card : ℝ)
      ≤ cS)
    (T0 ε MH : ℝ) (hε : 0 ≤ ε)
    (hMH : ∀ t, ‖∑ p ∈ C.bands.slotValues x jstar s₀, charValue χ p * tw p t / (p : ℂ)‖ ≤ MH)
    (hsmall : ∀ t, ‖t‖ ≤ T0 →
      ‖∑ p ∈ C.bands.slotValues x jstar s₀, charValue χ p * tw p t / (p : ℂ)‖ ≤ ε) :
    ‖twisted (Finset.Icc 1 ⌊2 * x⌋₊) (C.weighted x jstar) h χ‖ ≤
      ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r *
        ((x / r) * (ε * (∫ t, ‖a₂ t‖) + MH * ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖) + Mψ * cS) := by
  set B0 := C.bands.slotValues x jstar s₀ with hB0
  set β := beta C.bands x jstar s₀ with hβ
  have hB0pos : ∀ p ∈ B0, 0 < p := fun p hp => (hB p hp).1.pos
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ 0)
  rw [twisted_eq_cv, weighted_sum_extract C x hx jstar s₀ hB hψ (cv h χ) (fun _ => N₀) hN]
  have hswap : (∑ p ∈ B0, ∑ r ∈ Finset.Icc 1 N₀,
      (β r : ℂ) * (C.psi ((p : ℝ) * r / x) : ℂ) * cv h χ (p * r)) =
      ∑ r ∈ Finset.Icc 1 N₀, ((β r : ℂ) * cv h χ r) *
        ∑ p ∈ B0, cv h χ p * (C.psi ((p : ℝ) * r / x) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [cv_mul]
    ring
  rw [hswap]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => ?_))
  have hr0 : 0 < r := (Finset.mem_Icc.1 hr).1
  have hβ0 : 0 ≤ β r := beta_nonneg C.bands x jstar s₀ r
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ0]
  have hcv : ‖cv h χ r‖ ≤ 1 := cv_norm_le h χ r
  have hinner : ‖∑ p ∈ B0, cv h χ p * (C.psi ((p : ℝ) * r / x) : ℂ)‖ ≤
      (x / r) * (ε * (∫ t, ‖a₂ t‖) + MH * ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖) + Mψ * cS := by
    have hsplit : (∑ p ∈ B0, cv h χ p * (C.psi ((p : ℝ) * r / x) : ℂ)) =
        (∑ p ∈ B0, charValue χ p * (C.psi ((p : ℝ) * r / x) : ℂ)) -
          ∑ p ∈ B0, (if Nat.Coprime p h then 0 else charValue χ p) *
            (C.psi ((p : ℝ) * r / x) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      unfold cv
      split_ifs <;> ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [harmonic_fourier C.psi a₂ hrep x hx B0 hB0pos r hr0 (fun p => charValue χ p)]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_split_bound a₂ hrep.1 _
        (((e_continuous_lin (Real.log x)).mul (tw_continuous r)).mul
          (harmonic_sum_continuous χ B0)) T0 ε MH hε
      · intro t
        simp only [Pi.mul_apply]
        rw [norm_mul, norm_mul, e_norm, tw_norm, one_mul, one_mul]
        exact hMH t
      · intro t ht
        simp only [Pi.mul_apply]
        rw [norm_mul, norm_mul, e_norm, tw_norm, one_mul, one_mul]
        exact hsmall t ht
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ B0, ‖(if Nat.Coprime p h then 0 else charValue χ p) *
              (C.psi ((p : ℝ) * r / x) : ℂ)‖
          ≤ ∑ p ∈ B0, (if Nat.Coprime p h then (0 : ℝ) else Mψ) := by
            apply Finset.sum_le_sum
            intro p _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            split_ifs
            · simp
            · exact (mul_le_mul (charValue_norm_le χ p) (hMψ _) (abs_nonneg _)
                zero_le_one).trans (by rw [one_mul])
        _ = ∑ p ∈ B0, (if ¬ Nat.Coprime p h then Mψ else 0) :=
            Finset.sum_congr rfl (fun p _ => by by_cases hp : Nat.Coprime p h <;> simp [hp])
        _ = ∑ p ∈ B0.filter (fun p => ¬ Nat.Coprime p h), Mψ := (Finset.sum_filter _ _).symm
        _ = Mψ * ((B0.filter (fun p => ¬ Nat.Coprime p h)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ Mψ * cS := mul_le_mul_of_nonneg_left hcount hMψ0
  have hinner0 : 0 ≤ ‖∑ p ∈ B0, cv h χ p * (C.psi ((p : ℝ) * r / x) : ℂ)‖ := norm_nonneg _
  calc β r * ‖cv h χ r‖ * ‖∑ p ∈ B0, cv h χ p * (C.psi ((p : ℝ) * r / x) : ℂ)‖
      ≤ β r * 1 * ‖∑ p ∈ B0, cv h χ p * (C.psi ((p : ℝ) * r / x) : ℂ)‖ := by
        apply mul_le_mul_of_nonneg_right _ hinner0
        exact mul_le_mul_of_nonneg_left hcv hβ0
    _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hinner hβ0

/-- The reciprocal-totient mass of all character indices of level at most `R` is at most `R`. -/
theorem sum_inv_totient_small (Q R : ℕ) :
    ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => fC χ ≤ R), ((fC χ).totient : ℝ)⁻¹ ≤ R := by
  calc _ ≤ ∑ χ ∈ (Finset.univ : Finset (CharacterIndex Q)).filter (fun χ => fC χ ≤ R),
        ((fC χ).totient : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro χ hχ
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hχ).2⟩
        · intro _ _ _
          positivity
    _ = ∑ r : Fin Q, if r.val + 1 ≤ R then (1 : ℝ) else 0 := by
        rw [Finset.sum_filter, Fintype.sum_sigma]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        by_cases hr : r.val + 1 ≤ R
        · have hcard : Fintype.card (DirichletCharacter ℂ (r.val + 1)) = (r.val + 1).totient := by
            rw [← Nat.card_eq_fintype_card]
            exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _
          have hφ : (0 : ℝ) < ((r.val + 1).totient : ℝ) := by
            exact_mod_cast Nat.totient_pos.2 (Nat.succ_pos _)
          have e1 : ∀ c : DirichletCharacter ℂ (r.val + 1),
              (if fC (⟨r, c⟩ : CharacterIndex Q) ≤ R then
                ((fC (⟨r, c⟩ : CharacterIndex Q)).totient : ℝ)⁻¹ else 0) =
              ((r.val + 1).totient : ℝ)⁻¹ := fun c => if_pos hr
          rw [if_pos hr, Finset.sum_congr rfl (fun c _ => e1 c), Finset.sum_const,
            Finset.card_univ, hcard, nsmul_eq_mul]
          field_simp
        · rw [if_neg hr]
          refine Finset.sum_eq_zero (fun c _ => ?_)
          exact if_neg hr
    _ = ∑ m ∈ Finset.range Q, if m + 1 ≤ R then (1 : ℝ) else 0 :=
        Fin.sum_univ_eq_sum_range (fun m => if m + 1 ≤ R then (1 : ℝ) else 0) Q
    _ ≤ ∑ m ∈ Finset.range R, (1 : ℝ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
          omega
        · intro _ _ _
          norm_num
    _ = R := by simp

/-- At most `θ/σ` primes `p ≥ x^σ` divide `h ≤ x^θ`. -/
theorem card_large_prime_divisors (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (h : ℕ) (hh : 0 < h)
    (lo : ℝ) (hlo : 1 < lo) (hSlo : ∀ p ∈ S, lo ≤ p) :
    ((S.filter (fun p => ¬ Nat.Coprime p h)).card : ℝ) ≤ Real.log h / Real.log lo := by
  set S' := S.filter (fun p => ¬ Nat.Coprime p h)
  have hdvd : ∀ p ∈ S', p ∣ h := by
    intro p hp
    obtain ⟨hpS, hpc⟩ := Finset.mem_filter.1 hp
    exact (Nat.Prime.dvd_iff_not_coprime (hS p hpS)).2 hpc
  have hprod : (∏ p ∈ S', p) ∣ h := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (hS p (Finset.mem_filter.1 hp).1).prime
    · intro p hp; exact hdvd p hp
  have hle : (∏ p ∈ S', p) ≤ h := Nat.le_of_dvd hh hprod
  have hlog : (S'.card : ℝ) * Real.log lo ≤ Real.log h := by
    calc (S'.card : ℝ) * Real.log lo = ∑ _p ∈ S', Real.log lo := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S', Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact Real.log_le_log (by linarith) (hSlo p (Finset.mem_filter.1 hp).1)
      _ = Real.log (∏ p ∈ S', (p : ℝ)) := by
          rw [Real.log_prod]
          intro p hp
          exact Nat.cast_ne_zero.2 (hS p (Finset.mem_filter.1 hp).1).ne_zero
      _ ≤ Real.log h := by
          apply Real.log_le_log
          · apply Finset.prod_pos
            intro p hp
            exact Nat.cast_pos.2 (hS p (Finset.mem_filter.1 hp).1).pos
          · rw [← Nat.cast_prod]
            exact Nat.cast_le.2 hle
  have hlo' : 0 < Real.log lo := Real.log_pos hlo
  rw [le_div_iff₀ hlo']
  exact hlog

end Erdos821.P7Char

end
end

-- Source module Erdos821.P7Char.LargeConductor
section
/-! Large conductors: dyadic decomposition of the extracted prime, Fourier separation of
the cutoff, and the large sieve on dyadic conductor blocks. -/
noncomputable section
open scoped BigOperators ContDiff
open Filter MeasureTheory Erdos821.Blueprint.Analytic
open scoped Classical

namespace Erdos821.P7Char

open Erdos821.Blueprint

def bandBlock (B0 : Finset ℕ) (k : ℕ) : Finset ℕ := B0.filter (fun p => Nat.log 2 p = k)

/-- Prime-side coefficients on the `k`-th dyadic block. -/
def aco (B0 : Finset ℕ) (h k : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  if n ∈ bandBlock B0 k ∧ Nat.Coprime n h then tw n t else 0

/-- Complementary coefficients. -/
def bco (β : ℕ → ℝ) (h : ℕ) (t : ℝ) (r : ℕ) : ℂ :=
  if Nat.Coprime r h then (β r : ℂ) * tw r t else 0

theorem aco_continuous (B0 : Finset ℕ) (h k n : ℕ) : Continuous (fun t => aco B0 h k t n) := by
  unfold aco
  exact Continuous.if_const _ (tw_continuous n) continuous_const

theorem bco_continuous (β : ℕ → ℝ) (h r : ℕ) : Continuous (fun t => bco β h t r) := by
  unfold bco
  exact Continuous.if_const _ (continuous_const.mul (tw_continuous r)) continuous_const

theorem aco_norm_le (B0 : Finset ℕ) (h k : ℕ) (t : ℝ) (n : ℕ) : ‖aco B0 h k t n‖ ≤ 1 := by
  unfold aco
  split_ifs
  · rw [tw_norm]
  · simp

theorem bco_norm_le (β : ℕ → ℝ) (hβ : ∀ r, 0 ≤ β r) (h : ℕ) (t : ℝ) (r : ℕ) :
    ‖bco β h t r‖ ≤ β r := by
  unfold bco
  split_ifs
  · rw [norm_mul, tw_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ r)]
  · simpa using hβ r

theorem charPoly_continuous {Q : ℕ} (N : ℕ) (a : ℝ → ℕ → ℂ) (ha : ∀ n, Continuous (fun t => a t n))
    (χ : CharacterIndex Q) : Continuous (fun t => charPoly N (a t) χ) := by
  unfold charPoly
  exact continuous_finset_sum _ (fun n _ => (ha n).mul continuous_const)

theorem charPoly_norm_le {Q : ℕ} (N : ℕ) (a : ℕ → ℂ) (χ : CharacterIndex Q) (c : ℕ → ℝ)
    (hc : ∀ n, ‖a n‖ ≤ c n) : ‖charPoly N a χ‖ ≤ ∑ n ∈ Finset.Icc 1 N, c n := by
  unfold charPoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  rw [norm_mul]
  exact (mul_le_mul (hc n) (charValue_norm_le χ n) (norm_nonneg _)
    ((norm_nonneg _).trans (hc n))).trans (by rw [mul_one])

theorem bandBlock_subset (B0 : Finset ℕ) (hB0 : ∀ p ∈ B0, 0 < p) (k : ℕ) :
    bandBlock B0 k ⊆ Finset.Icc 1 (2 ^ (k + 1)) := by
  intro p hp
  obtain ⟨hpB, hpk⟩ := Finset.mem_filter.1 hp
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  rw [hpk] at hlt
  exact Finset.mem_Icc.2 ⟨hB0 p hpB, hlt.le⟩

/-- Dyadic Fourier representation of the twisted sum. -/
theorem twisted_dyadic (C : CandidateData) (x : ℝ) (hx : 0 < x) (jstar : ℕ)
    (s₀ : C.bands.Slot x)
    (hB : ∀ p ∈ C.bands.slotValues x jstar s₀,
      p.Prime ∧ S56Core.GroupFree (C.bands.groups x) p)
    (hψ : Function.support C.psi ⊆ Set.Icc 1 2) (a : ℝ → ℂ) (hrep : CutoffRep C.psi a)
    (Q h : ℕ) (χ : CharacterIndex Q) :
    twisted (Finset.Icc 1 ⌊2 * x⌋₊) (C.weighted x jstar) h χ =
      ∑ k ∈ (C.bands.slotValues x jstar s₀).image (Nat.log 2),
        ∫ t, a t * (e (-t * Real.log x) *
          (charPoly (2 ^ (k + 1)) (aco (C.bands.slotValues x jstar s₀) h k t) χ *
            charPoly (⌊2 * x⌋₊ / 2 ^ k) (bco (beta C.bands x jstar s₀) h t) χ)) := by
  set B0 := C.bands.slotValues x jstar s₀ with hB0
  set β := beta C.bands x jstar s₀ with hβ
  set M := ⌊2 * x⌋₊ with hM
  have hB0pos : ∀ p ∈ B0, 0 < p := fun p hp => (hB p hp).1.pos
  have hN : ∀ p ∈ B0, M / p ≤ M / 2 ^ (Nat.log 2 p) := by
    intro p hp
    exact Nat.div_le_div_left (Nat.pow_log_le_self 2 (hB0pos p hp).ne') (by positivity)
  rw [twisted_eq_cv, weighted_sum_extract C x hx jstar s₀ hB hψ (cv h χ)
    (fun p => M / 2 ^ (Nat.log 2 p)) hN]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.log 2) (t := B0.image (Nat.log 2))
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hstep : (∑ p ∈ B0.filter (fun p => Nat.log 2 p = k),
      ∑ r ∈ Finset.Icc 1 (M / 2 ^ (Nat.log 2 p)),
        (β r : ℂ) * (C.psi ((p : ℝ) * r / x) : ℂ) * cv h χ (p * r)) =
      ∑ p ∈ bandBlock B0 k, ∑ r ∈ Finset.Icc 1 (M / 2 ^ k),
        cv h χ p * ((β r : ℂ) * cv h χ r) * (C.psi ((p : ℝ) * r / x) : ℂ) := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.1 hp).2]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [cv_mul]
    ring
  rw [hstep, bilinear_fourier C.psi a hrep x hx (bandBlock B0 k) (Finset.Icc 1 (M / 2 ^ k))
    (fun p hp => hB0pos p (Finset.mem_filter.1 hp).1)
    (fun r hr => (Finset.mem_Icc.1 hr).1) (cv h χ) (fun r => (β r : ℂ) * cv h χ r)]
  congr 1
  ext t
  have hA : (∑ n ∈ bandBlock B0 k, cv h χ n * tw n t) =
      charPoly (2 ^ (k + 1)) (aco B0 h k t) χ := by
    unfold charPoly
    have hterm : ∀ n, aco B0 h k t n * charValue χ n =
        if n ∈ bandBlock B0 k then cv h χ n * tw n t else 0 := by
      intro n
      unfold aco cv
      by_cases hn : n ∈ bandBlock B0 k
      · by_cases hc : Nat.Coprime n h
        · simp [hn, hc]; ring
        · simp [hn, hc]
      · simp [hn]
    rw [Finset.sum_congr rfl (fun n _ => hterm n), Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (bandBlock_subset B0 hB0pos k)]
  have hBsum : (∑ r ∈ Finset.Icc 1 (M / 2 ^ k), ((β r : ℂ) * cv h χ r) * tw r t) =
      charPoly (M / 2 ^ k) (bco β h t) χ := by
    unfold charPoly
    refine Finset.sum_congr rfl (fun r _ => ?_)
    unfold bco cv
    split_ifs <;> ring
  rw [hA, hBsum]

/-- Dyadic conductor blocks cover the large conductors. -/
theorem large_conductor_blocks (Q R : ℕ) (G : CharacterIndex Q → ℝ) (hG : ∀ χ, 0 ≤ G χ) :
    ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => R < fC χ), G χ ≤
      ∑ j ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun j => R < 2 ^ (j + 1)),
        ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => 2 ^ j ≤ fC χ ∧ fC χ ≤ 2 ^ (j + 1)),
          G χ := by
  have hfQ : ∀ χ : CharacterIndex Q, fC χ ≤ Q := fun χ => by
    have := χ.1.isLt; unfold fC; omega
  have hmaps : ∀ χ ∈ (primitiveCharacters Q).filter (fun χ => R < fC χ),
      Nat.log 2 (fC χ) ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun j => R < 2 ^ (j + 1)) := by
    intro χ hχ
    have hR := (Finset.mem_filter.1 hχ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.log_mono_right (hfQ χ))), ?_⟩
    exact lt_trans hR (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro χ hχ
    obtain ⟨hχ1, hj⟩ := Finset.mem_filter.1 hχ
    obtain ⟨hprim, _⟩ := Finset.mem_filter.1 hχ1
    refine Finset.mem_filter.2 ⟨hprim, ?_, ?_⟩
    · rw [← hj]; exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    · rw [← hj]; exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).le
  · intro χ _ _
    exact hG χ

/-- The uniform dyadic block bound. -/
def blockBB (K : ℝ) (Q R NA NB : ℕ) (βB : ℝ) : ℝ :=
  2 * K * Real.sqrt (((NA : ℝ) + 1) * βB) *
    (Real.sqrt (((NA : ℝ) + 1) * ((NB : ℝ) + 1)) / ((R : ℝ) + 1) +
      Real.sqrt (Real.log (4 * Q)) * (Real.sqrt ((NA : ℝ) + 1) + Real.sqrt ((NB : ℝ) + 1)) +
      2 * Q * Real.log (4 * Q))

theorem block_bound (K : ℝ) (hK : 0 ≤ K) (hLSK : LSBound K) (Q R j NA NB : ℕ) (hQ : 1 ≤ Q)
    (hj : j ≤ Nat.log 2 Q) (hRj : R < 2 ^ (j + 1)) (a b : ℕ → ℂ) (βB : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : sqNorm (Finset.Icc 1 NB) b ≤ βB) :
    ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => 2 ^ j ≤ fC χ ∧ fC χ ≤ 2 ^ (j + 1)),
        ((fC χ).totient : ℝ)⁻¹ * (‖charPoly NA a χ‖ * ‖charPoly NB b χ‖) ≤
      blockBB K Q R NA NB βB := by
  set Rj : ℝ := ((2 ^ (j + 1) : ℕ) : ℝ) with hRjdef
  set Λj : ℝ := Real.log (2 * Rj) with hΛjdef
  set α := sqNorm (Finset.Icc 1 NA) a
  set β := sqNorm (Finset.Icc 1 NB) b
  have hα0 : 0 ≤ α := Finset.sum_nonneg (fun _ _ => by positivity)
  have hβ0 : 0 ≤ β := Finset.sum_nonneg (fun _ _ => by positivity)
  have hαA : α ≤ (NA : ℝ) + 1 := by
    have : α ≤ ∑ n ∈ Finset.Icc 1 NA, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      have := ha n
      have h0 := norm_nonneg (a n)
      nlinarith
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at this
    simp at this
    linarith
  have hRjpos : 0 < Rj := by rw [hRjdef]; positivity
  have hRR : (R : ℝ) + 1 ≤ Rj := by
    rw [hRjdef]; exact_mod_cast hRj
  have hRjQ : Rj ≤ 2 * Q := by
    rw [hRjdef]
    have h1 : 2 ^ j ≤ Q :=
      (Nat.pow_le_pow_right (by norm_num) hj).trans (Nat.pow_log_le_self 2 (by omega))
    have : 2 ^ (j + 1) ≤ 2 * Q := by rw [pow_succ]; omega
    exact_mod_cast this
  have hΛ0 : 0 ≤ Λj := Real.log_nonneg (by
    have : (1 : ℝ) ≤ Rj := by rw [hRjdef]; exact_mod_cast Nat.one_le_two_pow
    linarith)
  have hΛle : Λj ≤ Real.log (4 * Q) := Real.log_le_log (by positivity) (by linarith)
  have hstep1 := block_cauchy K hLSK Q j NA NB a b
  have hstep2 := sqrt_ls_product K α β ((NA : ℝ) + 1) ((NB : ℝ) + 1) Rj Λj hK hα0 hβ0
    (by positivity) (by positivity) hRjpos hΛ0
  refine hstep1.trans (hstep2.trans ?_)
  unfold blockBB
  have hsq1 : Real.sqrt (α * β) ≤ Real.sqrt (((NA : ℝ) + 1) * βB) :=
    Real.sqrt_le_sqrt (mul_le_mul hαA hb hβ0 (by positivity))
  have h2 : Real.sqrt (((NA : ℝ) + 1) * ((NB : ℝ) + 1)) / Rj ≤
      Real.sqrt (((NA : ℝ) + 1) * ((NB : ℝ) + 1)) / ((R : ℝ) + 1) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hRR
  have h3 : Real.sqrt Λj * (Real.sqrt ((NA : ℝ) + 1) + Real.sqrt ((NB : ℝ) + 1)) ≤
      Real.sqrt (Real.log (4 * Q)) * (Real.sqrt ((NA : ℝ) + 1) + Real.sqrt ((NB : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hΛle) (by positivity)
  have h4 : Rj * Λj ≤ 2 * Q * Real.log (4 * Q) := mul_le_mul hRjQ hΛle hΛ0 (by positivity)
  apply mul_le_mul (mul_le_mul_of_nonneg_left hsq1 (by positivity))
    (add_le_add (add_le_add h2 h3) h4) (by positivity) (by positivity)

/-- Large-conductor contribution for one `h`. -/
theorem large_part_bound (C : CandidateData) (x : ℝ) (hx : 0 < x) (jstar : ℕ)
    (s₀ : C.bands.Slot x)
    (hB : ∀ p ∈ C.bands.slotValues x jstar s₀,
      p.Prime ∧ S56Core.GroupFree (C.bands.groups x) p)
    (hψ : Function.support C.psi ⊆ Set.Icc 1 2) (a : ℝ → ℂ) (hrep : CutoffRep C.psi a)
    (K : ℝ) (hK : 0 ≤ K) (hLSK : LSBound K) (Q h R : ℕ) (hQ : 1 ≤ Q) (βB : ℕ → ℝ)
    (hβB : ∀ k, ∑ r ∈ Finset.Icc 1 (⌊2 * x⌋₊ / 2 ^ k), (beta C.bands x jstar s₀ r) ^ 2 ≤ βB k) :
    ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => R < fC χ),
        ((fC χ).totient : ℝ)⁻¹ * ‖twisted (Finset.Icc 1 ⌊2 * x⌋₊) (C.weighted x jstar) h χ‖ ≤
      ∑ k ∈ (C.bands.slotValues x jstar s₀).image (Nat.log 2),
        (∫ t, ‖a t‖) * ((((Finset.range (Nat.log 2 Q + 1)).filter
          (fun j => R < 2 ^ (j + 1))).card : ℝ) *
            blockBB K Q R (2 ^ (k + 1)) (⌊2 * x⌋₊ / 2 ^ k) (βB k)) := by
  set B0 := C.bands.slotValues x jstar s₀ with hB0
  set β := beta C.bands x jstar s₀ with hβ
  set M := ⌊2 * x⌋₊ with hM
  set P := (primitiveCharacters Q).filter (fun χ => R < fC χ)
  set J := (Finset.range (Nat.log 2 Q + 1)).filter (fun j => R < 2 ^ (j + 1))
  have hβ0 : ∀ r, 0 ≤ β r := fun r => beta_nonneg C.bands x jstar s₀ r
  set g : ℕ → CharacterIndex Q → ℝ → ℂ := fun k χ t => e (-t * Real.log x) *
    (charPoly (2 ^ (k + 1)) (aco B0 h k t) χ * charPoly (M / 2 ^ k) (bco β h t) χ) with hg
  calc ∑ χ ∈ P, ((fC χ).totient : ℝ)⁻¹ *
        ‖twisted (Finset.Icc 1 M) (C.weighted x jstar) h χ‖
      ≤ ∑ χ ∈ P, ((fC χ).totient : ℝ)⁻¹ * ∑ k ∈ B0.image (Nat.log 2),
          ‖∫ t, a t * g k χ t‖ := by
        apply Finset.sum_le_sum
        intro χ _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [twisted_dyadic C x hx jstar s₀ hB hψ a hrep Q h χ]
        exact norm_sum_le _ _
    _ = ∑ k ∈ B0.image (Nat.log 2), ∑ χ ∈ P, ((fC χ).totient : ℝ)⁻¹ *
          ‖∫ t, a t * g k χ t‖ := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        apply sum_norm_integral_le P a hrep.1 (fun χ => ((fC χ).totient : ℝ)⁻¹)
          (fun _ _ => by positivity) (g k)
          (fun χ _ => (e_continuous_lin _).mul
            ((charPoly_continuous _ _ (fun n => aco_continuous B0 h k n) χ).mul
              (charPoly_continuous _ _ (fun r => bco_continuous β h r) χ)))
          ((2 ^ (k + 1) : ℕ) * ∑ r ∈ Finset.Icc 1 (M / 2 ^ k), β r)
        · intro χ _ t
          rw [hg]
          simp only
          rw [norm_mul, e_norm, one_mul, norm_mul]
          apply mul_le_mul
          · refine (charPoly_norm_le _ _ χ (fun _ => 1) (aco_norm_le B0 h k t)).trans ?_
            simp
          · exact charPoly_norm_le _ _ χ β (bco_norm_le β hβ0 h t)
          · exact norm_nonneg _
          · positivity
        · intro t
          have hnorm : ∀ χ, ‖g k χ t‖ = ‖charPoly (2 ^ (k + 1)) (aco B0 h k t) χ‖ *
              ‖charPoly (M / 2 ^ k) (bco β h t) χ‖ := by
            intro χ
            rw [hg]
            simp only
            rw [norm_mul, e_norm, one_mul, norm_mul]
          simp_rw [hnorm]
          refine (large_conductor_blocks Q R _ (fun χ => by positivity)).trans ?_
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjr, hjR⟩ := Finset.mem_filter.1 hj
          apply block_bound K hK hLSK Q R j _ _ hQ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hjr))
            hjR _ _ (βB k) (aco_norm_le B0 h k t)
          refine le_trans ?_ (hβB k)
          apply Finset.sum_le_sum
          intro r _
          have := bco_norm_le β hβ0 h t r
          have h0 := norm_nonneg (bco β h t r)
          nlinarith

end Erdos821.P7Char

end
end

-- Source module Erdos821.P7Char.Assembly
section
/-! Deterministic assembly for one `x`: the summed nonprincipal differences are bounded by
the small-conductor and large-conductor contributions. -/
noncomputable section
open scoped BigOperators ContDiff
open Filter MeasureTheory Erdos821.Blueprint.Analytic
open scoped Classical

namespace Erdos821.P7Char

open Erdos821.Blueprint

theorem deterministic_bound (C : CandidateData) (x : ℝ) (hx : 0 < x) (jstar : ℕ)
    (s₀ : C.bands.Slot x)
    (hB : ∀ p ∈ C.bands.slotValues x jstar s₀,
      p.Prime ∧ S56Core.GroupFree (C.bands.groups x) p)
    (hψ : Function.support C.psi ⊆ Set.Icc 1 2) (Mψ : ℝ) (hMψ : ∀ y, |C.psi y| ≤ Mψ)
    (a a₂ : ℝ → ℂ) (hrep : CutoffRep C.psi a) (hrep₂ : CutoffRep (fun y => y * C.psi y) a₂)
    (K : ℝ) (hK : 0 ≤ K) (hLSK : LSBound K)
    (X : ℝ) (hX : 1 ≤ X) (R : ℕ) (SH : ℝ)
    (hSH : ∑ h ∈ Erdos821.P7B.squarefreeModuli X, (h.totient : ℝ)⁻¹ ≤ SH)
    (N₀ : ℕ) (hN : ∀ p ∈ C.bands.slotValues x jstar s₀, ⌊2 * x⌋₊ / p ≤ N₀)
    (cS : ℝ) (hcS : 0 ≤ cS)
    (hcount : ∀ h ∈ Erdos821.P7B.squarefreeModuli X,
      (((C.bands.slotValues x jstar s₀).filter (fun p => ¬ Nat.Coprime p h)).card : ℝ) ≤ cS)
    (T0 ε MH : ℝ) (hε : 0 ≤ ε) (hMH0 : 0 ≤ MH)
    (hMH : ∀ χ ∈ (primitiveCharacters ⌊X⌋₊).filter (fun χ => 1 < fC χ ∧ fC χ ≤ R), ∀ t,
      ‖∑ p ∈ C.bands.slotValues x jstar s₀, charValue χ p * tw p t / (p : ℂ)‖ ≤ MH)
    (hsmall : ∀ χ ∈ (primitiveCharacters ⌊X⌋₊).filter (fun χ => 1 < fC χ ∧ fC χ ≤ R), ∀ t,
      ‖t‖ ≤ T0 →
      ‖∑ p ∈ C.bands.slotValues x jstar s₀, charValue χ p * tw p t / (p : ℂ)‖ ≤ ε)
    (βB : ℕ → ℝ)
    (hβB : ∀ k, ∑ r ∈ Finset.Icc 1 (⌊2 * x⌋₊ / 2 ^ k), (beta C.bands x jstar s₀ r) ^ 2 ≤ βB k)
    (BBmax : ℝ) (hBB0 : 0 ≤ BBmax)
    (hBB : ∀ k ∈ (C.bands.slotValues x jstar s₀).image (Nat.log 2),
      blockBB K ⌊X⌋₊ R (2 ^ (k + 1)) (⌊2 * x⌋₊ / 2 ^ k) (βB k) ≤ BBmax) :
    (∑ d ∈ oddSqfreeModuli X,
        |progressionSum C x jstar d -
          Erdos821.P7B.coprimeMass C x jstar d / (Nat.totient d : ℝ)|) ≤
      SH * ((R : ℝ) * (∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r *
          ((x / r) * (ε * (∫ t, ‖a₂ t‖) + MH * ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖) + Mψ * cS)) +
        (((C.bands.slotValues x jstar s₀).image (Nat.log 2)).card : ℝ) *
          ((∫ t, ‖a t‖) * ((((Finset.range (Nat.log 2 ⌊X⌋₊ + 1)).filter
            (fun j => R < 2 ^ (j + 1))).card : ℝ) * BBmax))) := by
  set B0 := C.bands.slotValues x jstar s₀ with hB0
  set β := beta C.bands x jstar s₀ with hβ
  set I := Finset.Icc 1 ⌊2 * x⌋₊
  set w := C.weighted x jstar
  set Q := ⌊X⌋₊ with hQdef
  have hQ : 1 ≤ Q := by rw [hQdef]; exact Nat.le_floor (by simpa using hX)
  set SB := ∑ r ∈ Finset.Icc 1 N₀, β r *
    ((x / r) * (ε * (∫ t, ‖a₂ t‖) + MH * ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖) + Mψ * cS) with hSB
  set A₁ := ∫ t, ‖a t‖
  set J := (Finset.range (Nat.log 2 Q + 1)).filter (fun j => R < 2 ^ (j + 1))
  set Ks := B0.image (Nat.log 2)
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ 0)
  have hA₁ : 0 ≤ A₁ := integral_nonneg (fun _ => norm_nonneg _)
  have htail : 0 ≤ ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖ :=
    setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => norm_nonneg _))
  have hA₂ : 0 ≤ ∫ t, ‖a₂ t‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hSB0 : 0 ≤ SB := by
    apply Finset.sum_nonneg
    intro r _
    apply mul_nonneg (beta_nonneg _ _ _ _ _)
    apply add_nonneg _ (mul_nonneg hMψ0 hcS)
    apply mul_nonneg (by positivity)
    exact add_nonneg (mul_nonneg hε hA₂) (mul_nonneg hMH0 htail)
  set Ymax := (R : ℝ) * SB + (Ks.card : ℝ) * (A₁ * ((J.card : ℝ) * BBmax)) with hYmax
  have hY0 : 0 ≤ Ymax := by positivity
  have hred := typeI_character_reduction X I w
  refine le_trans hred ?_
  have hper : ∀ h ∈ Erdos821.P7B.squarefreeModuli X,
      ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => 1 < fC χ),
        (((fC χ).totient : ℝ)⁻¹ * ‖twisted I w h χ‖) ≤ Ymax := by
    intro h hh
    set P := (primitiveCharacters Q).filter (fun χ => 1 < fC χ)
    rw [← Finset.sum_filter_add_sum_filter_not P (fun χ => fC χ ≤ R)]
    apply add_le_add
    · -- small conductors
      calc ∑ χ ∈ P.filter (fun χ => fC χ ≤ R), ((fC χ).totient : ℝ)⁻¹ * ‖twisted I w h χ‖
          ≤ ∑ χ ∈ P.filter (fun χ => fC χ ≤ R), ((fC χ).totient : ℝ)⁻¹ * SB := by
            apply Finset.sum_le_sum
            intro χ hχ
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hχ' : χ ∈ (primitiveCharacters Q).filter (fun χ => 1 < fC χ ∧ fC χ ≤ R) := by
              obtain ⟨hχP, hR⟩ := Finset.mem_filter.1 hχ
              obtain ⟨hprim, h1⟩ := Finset.mem_filter.1 hχP
              exact Finset.mem_filter.2 ⟨hprim, h1, hR⟩
            exact small_twisted_bound C x hx jstar s₀ hB hψ Mψ hMψ N₀ hN a₂ hrep₂ Q h χ cS
              (hcount h hh) T0 ε MH hε (hMH χ hχ') (hsmall χ hχ')
        _ = (∑ χ ∈ P.filter (fun χ => fC χ ≤ R), ((fC χ).totient : ℝ)⁻¹) * SB := by
            rw [Finset.sum_mul]
        _ ≤ (R : ℝ) * SB := by
            apply mul_le_mul_of_nonneg_right _ hSB0
            refine le_trans ?_ (sum_inv_totient_small Q R)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro χ hχ
              obtain ⟨hχP, hR⟩ := Finset.mem_filter.1 hχ
              exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hχP).1, hR⟩
            · intro _ _ _
              positivity
    · -- large conductors
      calc ∑ χ ∈ P.filter (fun χ => ¬ fC χ ≤ R), ((fC χ).totient : ℝ)⁻¹ * ‖twisted I w h χ‖
          ≤ ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => R < fC χ),
              ((fC χ).totient : ℝ)⁻¹ * ‖twisted I w h χ‖ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro χ hχ
              obtain ⟨hχP, hR⟩ := Finset.mem_filter.1 hχ
              exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hχP).1, not_le.1 hR⟩
            · intro _ _ _
              positivity
        _ ≤ ∑ k ∈ Ks, A₁ * ((J.card : ℝ) *
              blockBB K Q R (2 ^ (k + 1)) (⌊2 * x⌋₊ / 2 ^ k) (βB k)) :=
            large_part_bound C x hx jstar s₀ hB hψ a hrep K hK hLSK Q h R hQ βB hβB
        _ ≤ ∑ k ∈ Ks, A₁ * ((J.card : ℝ) * BBmax) := by
            apply Finset.sum_le_sum
            intro k hk
            apply mul_le_mul_of_nonneg_left _ hA₁
            exact mul_le_mul_of_nonneg_left (hBB k hk) (Nat.cast_nonneg _)
        _ = (Ks.card : ℝ) * (A₁ * ((J.card : ℝ) * BBmax)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ h ∈ Erdos821.P7B.squarefreeModuli X, (h.totient : ℝ)⁻¹ *
        ∑ χ ∈ (primitiveCharacters Q).filter (fun χ => 1 < fC χ),
          (((fC χ).totient : ℝ)⁻¹ * ‖twisted I w h χ‖)
      ≤ ∑ h ∈ Erdos821.P7B.squarefreeModuli X, (h.totient : ℝ)⁻¹ * Ymax := by
        apply Finset.sum_le_sum
        intro h hh
        exact mul_le_mul_of_nonneg_left (hper h hh) (by positivity)
    _ = (∑ h ∈ Erdos821.P7B.squarefreeModuli X, (h.totient : ℝ)⁻¹) * Ymax := by
        rw [Finset.sum_mul]
    _ ≤ SH * Ymax := mul_le_mul_of_nonneg_right hSH hY0

end Erdos821.P7Char

end
end

-- Source module Erdos821.P7Char.Asymptotics
section
/-! Elementary eventual comparisons between powers of `x` and of `L x = log x`, and
divisor-moment bounds in the form used by the Type I assembly. -/
noncomputable section
open scoped BigOperators
open Filter Erdos821.Blueprint.Analytic

namespace Erdos821.P7Char

open Erdos821.Blueprint

theorem tendsto_L' : Tendsto L atTop atTop := Real.tendsto_log_atTop

theorem ev_log_rpow_le_rpow (a b c : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, c * L x ^ a ≤ x ^ b := by
  have hlo := (isLittleO_log_rpow_rpow_atTop a hb).bound (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [hlo, eventually_gt_atTop 1] with x hx hx1
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hLa : 0 ≤ Real.log x ^ a := Real.rpow_nonneg hL.le a
  have hxb : 0 ≤ x ^ b := Real.rpow_nonneg (by linarith) b
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLa, abs_of_nonneg hxb] at hx
  have h1 : (|c| + 1) * Real.log x ^ a ≤ x ^ b := by
    have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ |c| + 1)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  have h2 : c * Real.log x ^ a ≤ (|c| + 1) * Real.log x ^ a :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hLa
  exact h2.trans h1

/-- A power saving beats every power of the logarithm. -/
theorem ev_small_power (c a b D : ℝ) (hb : b < 1) :
    ∀ᶠ x : ℝ in atTop, c * L x ^ a * x ^ b ≤ x * L x ^ (-D) := by
  filter_upwards [ev_log_rpow_le_rpow (a + D) (1 - b) c (by linarith),
    eventually_gt_atTop 1] with x h hx1
  have hL : 0 < L x := Real.log_pos hx1
  have hx0 : 0 < x := by linarith
  have e1 : c * L x ^ a * x ^ b = (c * L x ^ (a + D)) * (L x ^ (-D) * x ^ b) := by
    rw [Real.rpow_add hL, Real.rpow_neg hL.le]
    have : L x ^ D ≠ 0 := (Real.rpow_pos_of_pos hL D).ne'
    field_simp
  have e2 : x * L x ^ (-D) = x ^ (1 - b) * (L x ^ (-D) * x ^ b) := by
    have : x ^ (1 - b) * x ^ b = x := by
      rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
    calc x * L x ^ (-D) = (x ^ (1 - b) * x ^ b) * L x ^ (-D) := by rw [this]
      _ = _ := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- A larger logarithmic saving beats any constant. -/
theorem ev_small_log (c a D : ℝ) (ha : a < -D) :
    ∀ᶠ x : ℝ in atTop, c * x * L x ^ a ≤ x * L x ^ (-D) := by
  have hpos : 0 < -(a + D) := by linarith
  filter_upwards [((tendsto_rpow_atTop hpos).comp tendsto_L').eventually
    (eventually_ge_atTop |c|), eventually_gt_atTop 1] with x h hx1
  have hL : 0 < L x := Real.log_pos hx1
  have hx0 : 0 < x := by linarith
  simp only [Function.comp] at h
  have h1 : c * L x ^ (a + D) ≤ 1 := by
    have hp : 0 < L x ^ (a + D) := Real.rpow_pos_of_pos hL _
    calc c * L x ^ (a + D) ≤ |c| * L x ^ (a + D) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) hp.le
      _ ≤ L x ^ (-(a + D)) * L x ^ (a + D) := mul_le_mul_of_nonneg_right h hp.le
      _ = 1 := by rw [← Real.rpow_add hL]; simp
  have e1 : c * x * L x ^ a = (c * L x ^ (a + D)) * (x * L x ^ (-D)) := by
    rw [Real.rpow_add hL, Real.rpow_neg hL.le]
    have : L x ^ D ≠ 0 := (Real.rpow_pos_of_pos hL D).ne'
    field_simp
  rw [e1]
  have : 0 ≤ x * L x ^ (-D) := by positivity
  nlinarith

/-- Dyadic counts are logarithmic. -/
theorem natLog_add_one_le (x : ℝ) (hx : 1 < x) (hL : 1 ≤ L x) (n : ℕ) (hn : (n : ℝ) ≤ x) :
    ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ 3 * L x := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp; linarith
  · have hpow : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ x := by
      have : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hpos.ne'
      calc ((2 : ℝ) ^ (Nat.log 2 n)) = ((2 ^ (Nat.log 2 n) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ n := by exact_mod_cast this
        _ ≤ x := hn
    have hlog : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ L x := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * L x := by
      have h0 : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith

/-- Divisor moments, in the uniform form `≤ L^c` for moduli up to `4x`. -/
theorem divisor_moment_L (hdiv : DivisorMoments) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ 4 * x →
      (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n) ≤ L x ^ c := by
  obtain ⟨C, K, hK, hY⟩ := hdiv k
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 1,
    tendsto_L'.eventually (eventually_ge_atTop (K * 2 ^ |C|)),
    tendsto_L'.eventually (eventually_ge_atTop (Real.log 8)),
    tendsto_L'.eventually (eventually_ge_atTop 1)] with x hx1 hLK hL8 hL1
  intro N hN
  have hx0 : 0 < x := by linarith
  have hY1 : (1 : ℝ) ≤ 4 * x := by linarith
  have hsub : (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n) ≤
      ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊, (n.divisors.card : ℝ) ^ k / n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
      exact Finset.mem_Icc.2 ⟨h1, h2.trans (Nat.le_floor hN)⟩
    · intro _ _ _
      positivity
  refine hsub.trans ((hY (4 * x) hY1).1.trans ?_)
  have hlog8 : Real.log (2 * (4 * x)) = Real.log 8 + L x := by
    rw [show 2 * (4 * x) = 8 * x by ring, Real.log_mul (by norm_num) hx0.ne']
    rfl
  have hl1 : 1 ≤ Real.log (2 * (4 * x)) := by
    rw [hlog8]
    have : (1 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hl2 : Real.log (2 * (4 * x)) ≤ 2 * L x := by rw [hlog8]; linarith
  have hA : Real.log (2 * (4 * x)) ^ C ≤ Real.log (2 * (4 * x)) ^ |C| :=
    Real.rpow_le_rpow_of_exponent_le hl1 (le_abs_self C)
  have hB : Real.log (2 * (4 * x)) ^ |C| ≤ (2 * L x) ^ |C| :=
    Real.rpow_le_rpow (by linarith) hl2 (abs_nonneg C)
  have hL0 : 0 < L x := by linarith
  calc K * Real.log (2 * (4 * x)) ^ C ≤ K * (2 * L x) ^ |C| :=
        mul_le_mul_of_nonneg_left (hA.trans hB) hK.le
    _ = (K * 2 ^ |C|) * L x ^ |C| := by
        rw [Real.mul_rpow (by norm_num) hL0.le]; ring
    _ ≤ L x * L x ^ |C| := mul_le_mul_of_nonneg_right hLK (by positivity)
    _ = L x ^ (|C| + 1) := by
        rw [Real.rpow_add hL0, Real.rpow_one]; ring

end Erdos821.P7Char

end
end

-- Source module Erdos821.P7Char.Main
section
/-! Proof of `NonprincipalTypeITask`: parameter choices and asymptotic bookkeeping. -/
noncomputable section
open scoped BigOperators ContDiff
open Filter MeasureTheory Erdos821.Blueprint.Analytic
open scoped Classical

namespace Erdos821.P7Char

open Erdos821.Blueprint

theorem sqrt_le_of_le_sq {y z : ℝ} (hz : 0 ≤ z) (h : y ≤ z ^ 2) : Real.sqrt y ≤ z :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hz).le

theorem rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem rpow_div_two_sq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ (a / 2)) ^ 2 = x ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

theorem sum_le_mul_sum_div (N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ Finset.Icc 1 N, f n ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, f n / n := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast h2
  calc f n = (n : ℝ) * (f n / n) := by field_simp
    _ ≤ (N : ℝ) * (f n / n) := mul_le_mul_of_nonneg_right hnN (div_nonneg (hf n) hn0.le)

theorem bb_le (K : ℝ) (hK : 0 ≤ K) (Q R NA NB : ℕ) (hQ : 1 ≤ Q) (βB : ℝ)
    (P1 P2 P3 P4 P5 P6 : ℝ) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 < P3) (hP4 : 0 ≤ P4)
    (hP5 : 0 ≤ P5)
    (h1 : ((NA : ℝ) + 1) * βB ≤ P1 ^ 2) (h2 : ((NA : ℝ) + 1) * ((NB : ℝ) + 1) ≤ P2 ^ 2)
    (hR : P3 ≤ (R : ℝ) + 1) (h3 : Real.log (4 * Q) ≤ P4 ^ 2) (h4 : (NA : ℝ) + 1 ≤ P5 ^ 2)
    (h5 : (NB : ℝ) + 1 ≤ P5 ^ 2) (h6 : 2 * (Q : ℝ) * Real.log (4 * Q) ≤ P6) :
    blockBB K Q R NA NB βB ≤ 2 * K * P1 * (P2 / P3 + P4 * (P5 + P5) + P6) := by
  unfold blockBB
  have hlog0 : 0 ≤ Real.log (4 * (Q : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith)
  have b1 := sqrt_le_of_le_sq hP1 h1
  have b2 : Real.sqrt (((NA : ℝ) + 1) * ((NB : ℝ) + 1)) / ((R : ℝ) + 1) ≤ P2 / P3 := by
    calc _ ≤ Real.sqrt (((NA : ℝ) + 1) * ((NB : ℝ) + 1)) / P3 :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hP3 hR
      _ ≤ P2 / P3 := div_le_div_of_nonneg_right (sqrt_le_of_le_sq hP2 h2) hP3.le
  have b3 := sqrt_le_of_le_sq hP4 h3
  have b4 := sqrt_le_of_le_sq hP5 h4
  have b5 := sqrt_le_of_le_sq hP5 h5
  have hs0 : 0 ≤ Real.sqrt ((NA : ℝ) + 1) + Real.sqrt ((NB : ℝ) + 1) := by positivity
  have hK2 : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK
  have hfac : 0 ≤ Real.sqrt (((NA : ℝ) + 1) * ((NB : ℝ) + 1)) / ((R : ℝ) + 1) +
      Real.sqrt (Real.log (4 * Q)) * (Real.sqrt ((NA : ℝ) + 1) + Real.sqrt ((NB : ℝ) + 1)) +
      2 * Q * Real.log (4 * Q) :=
    add_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      (mul_nonneg (Real.sqrt_nonneg _) hs0)) (mul_nonneg (by positivity) hlog0)
  apply mul_le_mul (mul_le_mul_of_nonneg_left b1 hK2) _ hfac (mul_nonneg hK2 hP1)
  exact add_le_add (add_le_add b2 (mul_le_mul b3 (add_le_add b4 b5) hs0 hP4)) h6

theorem twisted_zero_of_empty (C : CandidateData) (x : ℝ) (hx : 0 < x) (jstar : ℕ)
    (s₀ : C.bands.Slot x) (hψ : Function.support C.psi ⊆ Set.Icc 1 2)
    (hempty : C.bands.slotValues x jstar s₀ = ∅) (Q h : ℕ) (χ : CharacterIndex Q) :
    twisted (Finset.Icc 1 ⌊2 * x⌋₊) (C.weighted x jstar) h χ = 0 := by
  have hB : ∀ p ∈ C.bands.slotValues x jstar s₀,
      p.Prime ∧ S56Core.GroupFree (C.bands.groups x) p := by
    intro p hp
    rw [hempty] at hp
    simp at hp
  rw [twisted_eq_cv, weighted_sum_extract C x hx jstar s₀ hB hψ (cv h χ) (fun _ => 0)
    (by intro p hp; rw [hempty] at hp; simp at hp), hempty, Finset.sum_empty]

set_option maxHeartbeats 4000000 in
theorem main_bound (hc : ClassicalInputs) (δ : ℝ) (C : CandidateData) (hC : C.Geometry δ)
    (θ D : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1 / 2) (hD : 0 < D) (jstar : ℕ) (hj : C.j₀ ≤ jstar) :
    ∀ᶠ x : ℝ in atTop, (∑ d ∈ oddSqfreeModuli (x ^ θ),
        |progressionSum C x jstar d -
          Erdos821.P7B.coprimeMass C x jstar d / (Nat.totient d : ℝ)|) ≤
      5 * (x * L x ^ (-D)) := by
  obtain ⟨Mψ, hMψ0, hMψ⟩ := Erdos821.P7B.candidate_psi_bounds C δ hC
  have hMψabs : ∀ y, |C.psi y| ≤ Mψ := fun y => by
    rw [abs_of_nonneg (hMψ y).1]; exact (hMψ y).2
  obtain ⟨hV, _, _, _, _, _, _, hpre, _, _, _, _, _, _, _, _, _, _, _, _, hψs, hψsupp, _, _⟩ :=
    hC
  have hjpos : 0 < jstar := by omega
  have hV' := hV
  obtain ⟨hr₀, hc1, hc12, hs', _, hc2s, _⟩ := hV'
  obtain ⟨σ₁, hσ₁def⟩ : ∃ σ₁ : ℝ, σ₁ = C.bands.c₁ * C.bands.s' := ⟨_, rfl⟩
  obtain ⟨σ₂, hσ₂def⟩ : ∃ σ₂ : ℝ, σ₂ = C.bands.c₂ * C.bands.s' := ⟨_, rfl⟩
  have hσ₁ : 0 < σ₁ := by rw [hσ₁def]; exact mul_pos hc1 hs'
  have hσ12 : σ₁ < σ₂ := by rw [hσ₁def, hσ₂def]; exact mul_lt_mul_of_pos_right hc12 hs'
  have hσ₂ : σ₂ < 1 / 4 := by rw [hσ₂def]; exact hc2s
  -- Fourier coefficients of the cutoff and of `y ψ(y)`
  obtain ⟨a, hrep, _⟩ := cutoffRep_of C.psi hψs hψsupp
  have hψ₂s : ContDiff ℝ ∞ (fun y => y * C.psi y) := contDiff_id.mul hψs
  have hψ₂supp : Function.support (fun y => y * C.psi y) ⊆ Set.Icc 1 2 := by
    intro y hy
    apply hψsupp
    rw [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    simp [h0]
  obtain ⟨a₂, hrep₂, hmom₂⟩ := cutoffRep_of _ hψ₂s hψ₂supp
  obtain ⟨A₁, hA₁def⟩ : ∃ A₁ : ℝ, A₁ = ∫ t, ‖a t‖ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂def⟩ : ∃ A₂ : ℝ, A₂ = ∫ t, ‖a₂ t‖ := ⟨_, rfl⟩
  obtain ⟨Mom1, hMom1def⟩ : ∃ M : ℝ, M = ∫ t, ‖t‖ ^ 1 * ‖a₂ t‖ := ⟨_, rfl⟩
  have hA₁ : 0 ≤ A₁ := by rw [hA₁def]; exact integral_nonneg (fun _ => norm_nonneg _)
  have hA₂ : 0 ≤ A₂ := by rw [hA₂def]; exact integral_nonneg (fun _ => norm_nonneg _)
  have hMom1 : 0 ≤ Mom1 := by rw [hMom1def]; exact integral_nonneg (fun _ => by positivity)
  -- classical inputs
  obtain ⟨K, hK, hLSK⟩ := largeSieve_prim hc.largeSieve
  obtain ⟨c0, hc0, hd0⟩ := divisor_moment_L hc.divisors 0
  obtain ⟨c1, hc1', hd1⟩ := divisor_moment_L hc.divisors 1
  obtain ⟨c2, hc2', hd2⟩ := divisor_moment_L hc.divisors 2
  obtain ⟨E, hE, hβev⟩ := beta_divisor_bound C.bands hV
  obtain ⟨Kh, hKh, hHev⟩ := Erdos821.P7B.reciprocalTotientSquarefreeSum_eventually_le_log hc
  -- exponents
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = 4 + E + c2 / 2 + D := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 + C' + E + c1 + D := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 = A + c0 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = C' + B1 + 1 := ⟨_, rfl⟩
  have hC'pos : 0 < C' := by rw [hC']; linarith
  have hApos : 0 < A := by rw [hA]; linarith
  have hB1pos : 0 < B1 := by rw [hB1]; linarith
  have hBpos : 0 < B := by rw [hBdef]; linarith
  obtain ⟨KHC, hKHC, hHC⟩ := hc.harmonic (1 / 2) 1 B A (by norm_num) one_pos hBpos hApos
  obtain ⟨cS, hcSdef⟩ : ∃ cS : ℝ, cS = θ / σ₁ := ⟨_, rfl⟩
  have hcS : 0 ≤ cS := by rw [hcSdef]; exact div_nonneg hθ0.le hσ₁.le
  -- the five final terms
  have evA : ∀ᶠ x : ℝ in atTop, (Kh * L x) * (L x ^ C' * (x * ((KHC * A₂ + Mom1) *
      L x ^ (-A)) * (2 * (L x ^ E * L x ^ c1)))) ≤ x * L x ^ (-D) := by
    filter_upwards [ev_small_log (2 * Kh * (KHC * A₂ + Mom1)) (1 + C' + -A + (E + c1)) D
      (by linarith), eventually_gt_atTop 1] with x h hx1
    have hL : 0 < L x := Real.log_pos hx1
    refine le_trans (le_of_eq ?_) h
    simp only [Real.rpow_add hL, Real.rpow_one]
    ring
  have evB : ∀ᶠ x : ℝ in atTop, (Kh * L x) * (L x ^ C' * (Mψ * cS *
      (4 * (L x ^ E * L x ^ c1) * x ^ (1 - σ₁)))) ≤ x * L x ^ (-D) := by
    filter_upwards [ev_small_power (4 * Kh * Mψ * cS) (1 + C' + (E + c1)) (1 - σ₁) D
      (by linarith), eventually_gt_atTop 1] with x h hx1
    have hL : 0 < L x := Real.log_pos hx1
    refine le_trans (le_of_eq ?_) h
    simp only [Real.rpow_add hL, Real.rpow_one]
    ring
  have evC : ∀ᶠ x : ℝ in atTop, (Kh * L x) * ((3 * L x) * (A₁ * ((3 * L x) *
      (2 * K * (6 * (L x ^ E * L x ^ (c2 / 2)) * x ^ (1 / 2 : ℝ)) *
        (3 * x ^ (1 / 2 : ℝ) / L x ^ C'))))) ≤ x * L x ^ (-D) := by
    filter_upwards [ev_small_log (324 * K * Kh * A₁) (1 + 1 + 1 + (E + c2 / 2) + -C') D
      (by linarith), eventually_gt_atTop 1] with x h hx1
    have hL : 0 < L x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    have hxx : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    refine le_trans (le_of_eq ?_) h
    calc _ = 324 * K * Kh * A₁ * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) *
          L x ^ (1 + 1 + 1 + (E + c2 / 2) + -C') := by
          simp only [Real.rpow_add hL, Real.rpow_neg hL.le, Real.rpow_one]
          ring
      _ = _ := by rw [hxx]
  have evD : ∀ᶠ x : ℝ in atTop, (Kh * L x) * ((3 * L x) * (A₁ * ((3 * L x) *
      (2 * K * (6 * (L x ^ E * L x ^ (c2 / 2)) * x ^ (1 / 2 : ℝ)) *
        (2 * L x ^ (1 / 2 : ℝ) * (3 * x ^ ((1 - σ₁) / 2) + 3 * x ^ ((1 - σ₁) / 2))))))) ≤
      x * L x ^ (-D) := by
    filter_upwards [ev_small_power (1296 * K * Kh * A₁) (1 + 1 + 1 + (E + c2 / 2) + 1 / 2)
      (1 / 2 + (1 - σ₁) / 2) D (by linarith), eventually_gt_atTop 1] with x h hx1
    have hL : 0 < L x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    refine le_trans (le_of_eq ?_) h
    simp only [Real.rpow_add hL, Real.rpow_add hx0, Real.rpow_one]
    ring
  have evE : ∀ᶠ x : ℝ in atTop, (Kh * L x) * ((3 * L x) * (A₁ * ((3 * L x) *
      (2 * K * (6 * (L x ^ E * L x ^ (c2 / 2)) * x ^ (1 / 2 : ℝ)) *
        (2 * x ^ θ * (2 * L x)))))) ≤ x * L x ^ (-D) := by
    filter_upwards [ev_small_power (432 * K * Kh * A₁) (1 + 1 + 1 + (E + c2 / 2) + 1)
      (1 / 2 + θ) D (by linarith), eventually_gt_atTop 1] with x h hx1
    have hL : 0 < L x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    refine le_trans (le_of_eq ?_) h
    simp only [Real.rpow_add hL, Real.rpow_add hx0, Real.rpow_one]
    ring
  -- the main eventual estimate
  filter_upwards [eventually_gt_atTop 1, tendsto_L'.eventually (eventually_ge_atTop 8),
    band_zero_prime_free C.bands hV, hβev jstar, hd0, hd1, hd2,
    (tendsto_rpow_atTop hθ0).eventually hHev, hHC,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_L').eventually
      (eventually_ge_atTop (1 / σ₁)),
    evA, evB, evC, evD, evE] with x hx1 hL8 hband hβ hd0x hd1x hd2x hH hHCx hsqrtL
      hA' hB' hC'' hD' hE'
  have hx0 : 0 < x := by linarith
  have hL : 0 < L x := by linarith
  have hL1 : 1 ≤ L x := by linarith
  have hLx : L x = Real.log x := rfl
  simp only [Function.comp] at hsqrtL
  -- basic objects
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = x ^ θ := ⟨_, rfl⟩
  rw [← hXdef]
  have hX1 : 1 ≤ X := by rw [hXdef]; exact Real.one_le_rpow hx1.le hθ0.le
  have hXx : X ≤ x := by
    rw [hXdef]
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      _ = x := Real.rpow_one x
  set Q := ⌊X⌋₊ with hQdef
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using hX1)
  have hQX : (Q : ℝ) ≤ X := Nat.floor_le (by linarith)
  set R := ⌊L x ^ C'⌋₊ with hRdef
  have hLC' : 0 < L x ^ C' := Real.rpow_pos_of_pos hL _
  have hRle : (R : ℝ) ≤ L x ^ C' := Nat.floor_le hLC'.le
  have hRge : L x ^ C' ≤ (R : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  set s₀ := Erdos821.P7B.firstSlot C.bands x hr₀ with hs₀
  have hpure : C.bands.slotValues x jstar s₀ = C.bands.band x 0 :=
    Erdos821.P7B.firstSlot_is_pure C.bands x jstar hr₀ hjpos
  set lo := Real.exp (C.bands.c₁ * C.bands.scale x 0) with hlodef
  set hi := Real.exp (C.bands.c₂ * C.bands.scale x 0) with hhidef
  have hscale : C.bands.scale x 0 = C.bands.s' * L x := by
    simp [BandData.scale]
  have hloσ : C.bands.c₁ * C.bands.scale x 0 = σ₁ * L x := by rw [hscale, hσ₁def]; ring
  have hhiσ : C.bands.c₂ * C.bands.scale x 0 = σ₂ * L x := by rw [hscale, hσ₂def]; ring
  have hlo : lo = x ^ σ₁ := by
    rw [hlodef, hloσ, Real.rpow_def_of_pos hx0, hLx, mul_comm]
  have hhi : hi = x ^ σ₂ := by
    rw [hhidef, hhiσ, Real.rpow_def_of_pos hx0, hLx, mul_comm]
  have hlo1 : 1 < lo := by rw [hlo]; exact Real.one_lt_rpow hx1 hσ₁
  have hlo0 : 0 < lo := by linarith
  have hhix : hi ≤ x := by
    rw [hhi]
    calc x ^ σ₂ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      _ = x := Real.rpow_one x
  have hlogLo : Real.log lo = σ₁ * L x := by rw [hlodef, Real.log_exp, hloσ]
  have hxlo : x / lo = x ^ (1 - σ₁) := by
    rw [hlo, Real.rpow_sub hx0, Real.rpow_one]
  have hx1σ : 1 ≤ x ^ (1 - σ₁) := Real.one_le_rpow hx1.le (by linarith)
  have hσ₂le : x ^ σ₂ ≤ x ^ (1 - σ₁) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hplo : ∀ p ∈ C.bands.band x 0, lo ≤ p ∧ (p : ℝ) ≤ hi := fun p hp =>
    band_zero_bounds C.bands x p hp
  have hBs₀ : ∀ p ∈ C.bands.slotValues x jstar s₀,
      p.Prime ∧ S56Core.GroupFree (C.bands.groups x) p := by
    rw [hpure]; exact hband
  have hLsum : ∀ c : ℝ, 0 ≤ L x ^ c := fun c => Real.rpow_nonneg hL.le c
  have hxsum : ∀ c : ℝ, 0 ≤ x ^ c := fun c => Real.rpow_nonneg hx0.le c
  have hRHS0 : 0 ≤ x * L x ^ (-D) := mul_nonneg hx0.le (hLsum _)
  -- empty slot: everything vanishes
  by_cases hne : (C.bands.band x 0).Nonempty
  swap
  · have hempty : C.bands.slotValues x jstar s₀ = ∅ := by
      rw [hpure]; exact Finset.not_nonempty_iff_eq_empty.1 hne
    refine le_trans (typeI_character_reduction X (Finset.Icc 1 ⌊2 * x⌋₊) (C.weighted x jstar))
      ?_
    have hz : ∀ (Q' h : ℕ) (χ : CharacterIndex Q'),
        twisted (Finset.Icc 1 ⌊2 * x⌋₊) (C.weighted x jstar) h χ = 0 :=
      fun Q' h χ => twisted_zero_of_empty C x hx0 jstar s₀ hψsupp hempty Q' h χ
    simp only [hz, norm_zero, mul_zero, Finset.sum_const_zero]
    linarith
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀s : p₀ ∈ C.bands.slotValues x jstar s₀ := by rw [hpure]; exact hp₀
  have hβb : ∀ r : ℕ, 0 < r →
      beta C.bands x jstar s₀ r ≤ 2 * L x ^ E * (r.divisors.card : ℝ) :=
    hβ s₀ p₀ hp₀s (hband p₀ hp₀).1
  have hβ0 : ∀ r, 0 ≤ beta C.bands x jstar s₀ r := fun r => beta_nonneg C.bands x jstar s₀ r
  -- parameters for the deterministic bound
  set N₀ := ⌊2 * x / lo⌋₊ with hN₀def
  have hN₀ : (N₀ : ℝ) ≤ 2 * x ^ (1 - σ₁) := by
    calc (N₀ : ℝ) ≤ 2 * x / lo := Nat.floor_le (div_nonneg (by linarith) hlo0.le)
      _ = 2 * (x / lo) := by ring
      _ = 2 * x ^ (1 - σ₁) := by rw [hxlo]
  have hN₀x : (N₀ : ℝ) ≤ 4 * x := by
    have : x ^ (1 - σ₁) ≤ x := by
      calc x ^ (1 - σ₁) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        _ = x := Real.rpow_one x
    linarith
  have hN : ∀ p ∈ C.bands.slotValues x jstar s₀, ⌊2 * x⌋₊ / p ≤ N₀ := by
    intro p hp
    rw [hpure] at hp
    have hplo' := (hplo p hp).1
    have hp0 : (0 : ℝ) < p := by linarith
    apply Nat.le_floor
    calc ((⌊2 * x⌋₊ / p : ℕ) : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) / p := Nat.cast_div_le
      _ ≤ 2 * x / p := div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hp0.le
      _ ≤ 2 * x / lo := div_le_div_of_nonneg_left (by linarith) hlo0 hplo'
  have hSH : ∑ h ∈ Erdos821.P7B.squarefreeModuli X, (h.totient : ℝ)⁻¹ ≤ Kh * L x := by
    have h1 : Erdos821.P7B.reciprocalTotientSquarefreeSum (x ^ θ) ≤
        Kh * Real.log (x ^ θ) := hH
    rw [← hXdef] at h1
    unfold Erdos821.P7B.reciprocalTotientSquarefreeSum at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hKh.le)
    rw [hXdef, Real.log_rpow hx0, ← hLx]
    have : θ * L x ≤ 1 * L x := mul_le_mul_of_nonneg_right (by linarith) hL.le
    linarith
  have hcount : ∀ h ∈ Erdos821.P7B.squarefreeModuli X,
      (((C.bands.slotValues x jstar s₀).filter (fun p => ¬ Nat.Coprime p h)).card : ℝ) ≤ cS := by
    intro h hh
    obtain ⟨hhI, _⟩ := Finset.mem_filter.1 hh
    obtain ⟨hh1, hhX⟩ := Finset.mem_Icc.1 hhI
    rw [hpure]
    refine (card_large_prime_divisors (C.bands.band x 0) (fun p hp => (hband p hp).1) h hh1
      lo hlo1 (fun p hp => (hplo p hp).1)).trans ?_
    rw [hlogLo, hcSdef]
    have hlogh : Real.log h ≤ θ * L x := by
      have hhX' : (h : ℝ) ≤ X := (Nat.cast_le.2 hhX).trans hQX
      calc Real.log h ≤ Real.log X := Real.log_le_log (by exact_mod_cast hh1) hhX'
        _ = θ * L x := by rw [hXdef, Real.log_rpow hx0]; rfl
    have hσL : 0 < σ₁ * L x := mul_pos hσ₁ hL
    calc Real.log h / (σ₁ * L x) ≤ θ * L x / (σ₁ * L x) :=
          div_le_div_of_nonneg_right hlogh hσL.le
      _ = θ / σ₁ := by field_simp
  set T0 := L x ^ B1 with hT0def
  have hT0 : 0 < T0 := Real.rpow_pos_of_pos hL _
  set ε := KHC * L x ^ (-A) with hεdef
  have hε : 0 ≤ ε := mul_nonneg hKHC.le (hLsum _)
  set MH := L x ^ c0 with hMHdef
  have hMH0 : 0 ≤ MH := hLsum _
  have hband_sub : C.bands.band x 0 ⊆ Finset.Icc 1 ⌊hi⌋₊ := by
    intro p hp
    have hpI := (Finset.mem_filter.1 hp).1
    exact Finset.mem_Icc.2 ⟨(hband p hp).1.one_lt.le, (Finset.mem_Icc.1 hpI).2⟩
  have hMH : ∀ χ ∈ (primitiveCharacters Q).filter (fun χ => 1 < fC χ ∧ fC χ ≤ R), ∀ t,
      ‖∑ p ∈ C.bands.slotValues x jstar s₀, charValue χ p * tw p t / (p : ℂ)‖ ≤ MH := by
    intro χ _ t
    rw [hpure]
    calc ‖∑ p ∈ C.bands.band x 0, charValue χ p * tw p t / (p : ℂ)‖
        ≤ ∑ p ∈ C.bands.band x 0, ‖charValue χ p * tw p t / (p : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ C.bands.band x 0, (1 : ℝ) / p := by
          apply Finset.sum_le_sum
          intro p _
          rw [norm_div, norm_mul, tw_norm, mul_one, Complex.norm_natCast]
          exact div_le_div_of_nonneg_right (charValue_norm_le χ p) (Nat.cast_nonneg _)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊hi⌋₊, (n.divisors.card : ℝ) ^ 0 / n := by
          simp only [pow_zero]
          apply Finset.sum_le_sum_of_subset_of_nonneg hband_sub
          intro _ _ _
          positivity
      _ ≤ MH := hd0x _ (by
          have : (⌊hi⌋₊ : ℝ) ≤ hi := Nat.floor_le (Real.exp_pos _).le
          linarith)
  have hsmall : ∀ χ ∈ (primitiveCharacters Q).filter (fun χ => 1 < fC χ ∧ fC χ ≤ R), ∀ t,
      ‖t‖ ≤ T0 →
      ‖∑ p ∈ C.bands.slotValues x jstar s₀, charValue χ p * tw p t / (p : ℂ)‖ ≤ ε := by
    intro χ hχ t ht
    obtain ⟨hprim, hf1, hfR⟩ := Finset.mem_filter.1 hχ
    rw [hpure]
    have hχ1 : χ.2 ≠ 1 := by
      intro h1
      have hp : χ.2.IsPrimitive := by
        simpa [primitiveCharacters] using hprim
      unfold DirichletCharacter.IsPrimitive at hp
      rw [h1, DirichletCharacter.conductor_one] at hp
      unfold fC at hf1
      omega
    have hlo_exp : Real.exp (L x ^ (1 / 2 : ℝ)) ≤ lo := by
      rw [hlodef, hloσ]
      apply Real.exp_le_exp.2
      have hsq : L x ^ (1 / 2 : ℝ) * L x ^ (1 / 2 : ℝ) = L x := by
        rw [← Real.rpow_add hL]; norm_num
      have h1 : 1 ≤ σ₁ * L x ^ (1 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hsqrtL hσ₁.le
        rwa [mul_one_div_cancel hσ₁.ne'] at this
      calc L x ^ (1 / 2 : ℝ) = 1 * L x ^ (1 / 2 : ℝ) := by ring
        _ ≤ (σ₁ * L x ^ (1 / 2 : ℝ)) * L x ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (hLsum _)
        _ = σ₁ * L x := by rw [mul_assoc, hsq]
    have hlohi : lo ≤ hi := by
      rw [hlodef, hhidef, hloσ, hhiσ]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hσ12.le hL.le)
    have hhi1 : hi ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hhix
    have hrB : (((χ.1.val + 1 : ℕ)) : ℝ) ≤ L x ^ B := by
      have hfR' : χ.1.val + 1 ≤ R := hfR
      have h1 : ((χ.1.val + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hfR'
      have h2 : L x ^ C' ≤ L x ^ B :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBdef]; linarith)
      linarith
    have htB : |2 * Real.pi * t| ≤ L x ^ B := by
      have hpi : 2 * Real.pi ≤ L x := by have := Real.pi_le_four; linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have ht' : |t| ≤ L x ^ B1 := by rw [← Real.norm_eq_abs]; exact ht
      calc 2 * Real.pi * |t| ≤ L x * L x ^ B1 :=
            mul_le_mul hpi ht' (abs_nonneg _) hL.le
        _ = L x ^ (B1 + 1) := by rw [Real.rpow_add hL, Real.rpow_one]; ring
        _ ≤ L x ^ B := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBdef]; linarith)
    exact hHCx lo hi (2 * Real.pi * t) (χ.1.val + 1) χ.2 hlo_exp hlohi hhi1
      (Nat.le_add_left 1 _) hrB hχ1 htB
  -- dyadic data
  set M := ⌊2 * x⌋₊ with hMdef
  have hM : (M : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  set βB : ℕ → ℝ := fun k => ∑ r ∈ Finset.Icc 1 (M / 2 ^ k), (beta C.bands x jstar s₀ r) ^ 2
    with hβBdef
  have hβB : ∀ k, ∑ r ∈ Finset.Icc 1 (M / 2 ^ k), (beta C.bands x jstar s₀ r) ^ 2 ≤ βB k :=
    fun k => le_refl _
  set BBm := 2 * K * (6 * (L x ^ E * L x ^ (c2 / 2)) * x ^ (1 / 2 : ℝ)) *
    (3 * x ^ (1 / 2 : ℝ) / L x ^ C' +
      2 * L x ^ (1 / 2 : ℝ) * (3 * x ^ ((1 - σ₁) / 2) + 3 * x ^ ((1 - σ₁) / 2)) +
      2 * x ^ θ * (2 * L x)) with hBBmdef
  have hBB0 : 0 ≤ BBm := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK.le)
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hLsum _) (hLsum _))) (hxsum _)))
    apply add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (hxsum _)) hLC'.le)
      (mul_nonneg (mul_nonneg (by norm_num) (hLsum _))
        (add_nonneg (mul_nonneg (by norm_num) (hxsum _)) (mul_nonneg (by norm_num) (hxsum _)))))
    exact mul_nonneg (mul_nonneg (by norm_num) (hxsum _)) (mul_nonneg (by norm_num) hL.le)
  have hlog4Q : Real.log (4 * Q) ≤ 2 * L x := by
    have hQ0 : (0 : ℝ) < 4 * Q := by
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
      linarith
    have hlog4 : Real.log 4 ≤ L x := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    calc Real.log (4 * Q) ≤ Real.log (4 * x) := Real.log_le_log hQ0 (by linarith)
      _ = Real.log 4 + L x := by rw [Real.log_mul (by norm_num) hx0.ne']; rfl
      _ ≤ 2 * L x := by linarith
  have hBB : ∀ k ∈ (C.bands.slotValues x jstar s₀).image (Nat.log 2),
      blockBB K Q R (2 ^ (k + 1)) (M / 2 ^ k) (βB k) ≤ BBm := by
    intro k hk
    rw [hpure] at hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
    have hpp := (hband p hp).1
    obtain ⟨hplo', hphi'⟩ := hplo p hp
    have hp2k : 2 ^ (Nat.log 2 p) ≤ p := Nat.pow_log_le_self 2 hpp.ne_zero
    have hp2k1 : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    set k := Nat.log 2 p with hkdef
    set NA : ℕ := 2 ^ (k + 1) with hNAdef
    set NB : ℕ := M / 2 ^ k with hNBdef
    have h2k0 : (0 : ℝ) < 2 ^ k := by positivity
    have hNA : (NA : ℝ) ≤ 2 * hi := by
      have : NA ≤ 2 * p := by rw [hNAdef, pow_succ]; omega
      have : (NA : ℝ) ≤ 2 * p := by exact_mod_cast this
      linarith
    have hNB : (NB : ℝ) ≤ 4 * x / lo := by
      have hlo2 : lo < 2 * (2 : ℝ) ^ k := by
        have : (p : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hp2k1
        push_cast at this
        rw [pow_succ] at this
        linarith
      calc (NB : ℝ) ≤ (M : ℝ) / ((2 ^ k : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ 2 * x / (2 : ℝ) ^ k := by
            push_cast
            exact div_le_div_of_nonneg_right hM h2k0.le
        _ ≤ 2 * x / (lo / 2) := div_le_div_of_nonneg_left (by linarith) (by linarith)
            (by linarith)
        _ = 4 * x / lo := by rw [div_div_eq_mul_div]; ring
    have hNBM : (NB : ℝ) ≤ 2 * x := by
      have : NB ≤ M := Nat.div_le_self M _
      have : (NB : ℝ) ≤ M := by exact_mod_cast this
      linarith
    have hNANB : (NA : ℝ) * NB ≤ 4 * x := by
      have : NA * NB ≤ 2 * M := by
        rw [hNAdef, hNBdef, pow_succ]
        calc 2 ^ k * 2 * (M / 2 ^ k) = 2 * (2 ^ k * (M / 2 ^ k)) := by ring
          _ ≤ 2 * M := Nat.mul_le_mul_left 2 (Nat.mul_div_le M _)
      have : (NA : ℝ) * NB ≤ 2 * M := by exact_mod_cast this
      linarith
    have hNAx : (NA : ℝ) ≤ 2 * x := by linarith
    have hprod9 : ((NA : ℝ) + 1) * ((NB : ℝ) + 1) ≤ 9 * x := by
      have e : ((NA : ℝ) + 1) * ((NB : ℝ) + 1) = (NA : ℝ) * NB + NA + NB + 1 := by ring
      linarith only [e, hNANB, hNAx, hNBM, hx1]
    have hβBk : βB k ≤ 4 * (L x ^ E) ^ 2 * ((NB : ℝ) * L x ^ c2) := by
      have hsq : ∀ r ∈ Finset.Icc 1 NB, (beta C.bands x jstar s₀ r) ^ 2 ≤
          4 * (L x ^ E) ^ 2 * (r.divisors.card : ℝ) ^ 2 := by
        intro r hr
        have hr0 : 0 < r := (Finset.mem_Icc.1 hr).1
        have := pow_le_pow_left₀ (hβ0 r) (hβb r hr0) 2
        calc (beta C.bands x jstar s₀ r) ^ 2 ≤ (2 * L x ^ E * (r.divisors.card : ℝ)) ^ 2 := this
          _ = 4 * (L x ^ E) ^ 2 * (r.divisors.card : ℝ) ^ 2 := by ring
      calc βB k = ∑ r ∈ Finset.Icc 1 NB, (beta C.bands x jstar s₀ r) ^ 2 := rfl
        _ ≤ ∑ r ∈ Finset.Icc 1 NB, 4 * (L x ^ E) ^ 2 * (r.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum hsq
        _ = 4 * (L x ^ E) ^ 2 * ∑ r ∈ Finset.Icc 1 NB, (r.divisors.card : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ 4 * (L x ^ E) ^ 2 * ((NB : ℝ) * L x ^ c2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine (sum_le_mul_sum_div NB _ (fun _ => by positivity)).trans ?_
            exact mul_le_mul_of_nonneg_left (hd2x NB (by linarith)) (Nat.cast_nonneg _)
    have hLc2sq : (L x ^ (c2 / 2)) ^ 2 = L x ^ c2 := rpow_div_two_sq hL.le c2
    apply bb_le K hK.le Q R NA NB hQ1 (βB k) (6 * (L x ^ E * L x ^ (c2 / 2)) * x ^ (1 / 2 : ℝ))
      (3 * x ^ (1 / 2 : ℝ)) (L x ^ C') (2 * L x ^ (1 / 2 : ℝ)) (3 * x ^ ((1 - σ₁) / 2))
      (2 * x ^ θ * (2 * L x))
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hLsum _) (hLsum _))) (hxsum _))
      (mul_nonneg (by norm_num) (hxsum _)) hLC' (mul_nonneg (by norm_num) (hLsum _))
      (mul_nonneg (by norm_num) (hxsum _))
    · rw [mul_pow, mul_pow, mul_pow, hLc2sq, rpow_half_sq hx0.le]
      have hNB0 : (0 : ℝ) ≤ NB := Nat.cast_nonneg _
      have hA1 : (0 : ℝ) ≤ (NA : ℝ) + 1 := by positivity
      have hk1 : ((NA : ℝ) + 1) * NB ≤ 9 * x := by
        have e : ((NA : ℝ) + 1) * NB = (NA : ℝ) * NB + NB := by ring
        linarith only [e, hNANB, hNBM, hx1]
      calc ((NA : ℝ) + 1) * βB k ≤ ((NA : ℝ) + 1) * (4 * (L x ^ E) ^ 2 * ((NB : ℝ) * L x ^ c2)) :=
            mul_le_mul_of_nonneg_left hβBk hA1
        _ = 4 * (L x ^ E) ^ 2 * L x ^ c2 * (((NA : ℝ) + 1) * NB) := by ring
        _ ≤ 4 * (L x ^ E) ^ 2 * L x ^ c2 * (9 * x) :=
            mul_le_mul_of_nonneg_left hk1 (mul_nonneg (by positivity) (hLsum c2))
        _ = 6 ^ 2 * ((L x ^ E) ^ 2 * L x ^ c2) * x := by ring
    · rw [mul_pow, rpow_half_sq hx0.le]
      linarith
    · exact hRge
    · rw [mul_pow, rpow_half_sq hL.le]
      linarith
    · rw [mul_pow, rpow_div_two_sq hx0.le]
      have : hi ≤ x ^ (1 - σ₁) := by rw [hhi]; exact hσ₂le
      linarith
    · rw [mul_pow, rpow_div_two_sq hx0.le]
      have : (NB : ℝ) ≤ 4 * x ^ (1 - σ₁) := by
        calc (NB : ℝ) ≤ 4 * x / lo := hNB
          _ = 4 * (x / lo) := by ring
          _ = 4 * x ^ (1 - σ₁) := by rw [hxlo]
      linarith
    · have hlog0 : 0 ≤ Real.log (4 * (Q : ℝ)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
        linarith)
      calc 2 * (Q : ℝ) * Real.log (4 * Q) ≤ 2 * x ^ θ * (2 * L x) :=
            mul_le_mul (by rw [← hXdef]; linarith) hlog4Q hlog0
              (mul_nonneg (by norm_num) (hxsum θ))
        _ = _ := rfl
  -- apply the deterministic bound
  have hdet := deterministic_bound C x hx0 jstar s₀ hBs₀ hψsupp Mψ hMψabs a a₂ hrep hrep₂
    K hK.le hLSK X hX1 R (Kh * L x) hSH N₀ hN cS hcS hcount T0 ε MH hε hMH0 hMH hsmall βB hβB
    BBm hBB0 hBB
  refine le_trans hdet ?_
  -- bound the small-conductor sum
  set SB := ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r *
    ((x / r) * (ε * (∫ t, ‖a₂ t‖) + MH * ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖) + Mψ * cS)
    with hSBdef
  have htail : (∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖) ≤ (T0 ^ 1)⁻¹ * Mom1 := by
    rw [hMom1def]
    exact S56Core.fourier_tail_le_moment a₂ hrep₂.1 1 (hmom₂ 1) T0 hT0
  have htail0 : 0 ≤ ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖ :=
    setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => norm_nonneg _))
  have hΔ : ε * (∫ t, ‖a₂ t‖) + MH * ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖ ≤
      (KHC * A₂ + Mom1) * L x ^ (-A) := by
    have hMHT : MH * (T0 ^ 1)⁻¹ = L x ^ (-A) := by
      rw [hMHdef, hT0def, pow_one, ← Real.rpow_neg hL.le, ← Real.rpow_add hL, hB1]
      congr 1
      ring
    calc ε * (∫ t, ‖a₂ t‖) + MH * ∫ t in {t : ℝ | T0 < ‖t‖}, ‖a₂ t‖
        ≤ ε * A₂ + MH * ((T0 ^ 1)⁻¹ * Mom1) := by
          rw [← hA₂def]
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left htail hMH0)
      _ = (KHC * A₂ + Mom1) * L x ^ (-A) := by
          rw [← mul_assoc, hMHT, hεdef]
          ring
  have hSig1 : ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r / r ≤ 2 * (L x ^ E * L x ^ c1) := by
    calc ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r / r
        ≤ ∑ r ∈ Finset.Icc 1 N₀, 2 * L x ^ E * ((r.divisors.card : ℝ) ^ 1 / r) := by
          apply Finset.sum_le_sum
          intro r hr
          have hr0 : 0 < r := (Finset.mem_Icc.1 hr).1
          rw [pow_one, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hβb r hr0) (Nat.cast_nonneg _)
      _ = 2 * L x ^ E * ∑ r ∈ Finset.Icc 1 N₀, (r.divisors.card : ℝ) ^ 1 / r := by
          rw [Finset.mul_sum]
      _ ≤ 2 * L x ^ E * L x ^ c1 :=
          mul_le_mul_of_nonneg_left (hd1x N₀ hN₀x) (mul_nonneg (by norm_num) (hLsum _))
      _ = 2 * (L x ^ E * L x ^ c1) := by ring
  have hSig0 : ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r ≤
      4 * (L x ^ E * L x ^ c1) * x ^ (1 - σ₁) := by
    calc ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r
        ≤ (N₀ : ℝ) * ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r / r :=
          sum_le_mul_sum_div N₀ _ hβ0
      _ ≤ (2 * x ^ (1 - σ₁)) * (2 * (L x ^ E * L x ^ c1)) :=
          mul_le_mul hN₀ hSig1 (Finset.sum_nonneg (fun r _ => div_nonneg (hβ0 r) (Nat.cast_nonneg _)))
            (mul_nonneg (by norm_num) (hxsum _))
      _ = 4 * (L x ^ E * L x ^ c1) * x ^ (1 - σ₁) := by ring
  have hSB : SB ≤ x * ((KHC * A₂ + Mom1) * L x ^ (-A)) * (2 * (L x ^ E * L x ^ c1)) +
      Mψ * cS * (4 * (L x ^ E * L x ^ c1) * x ^ (1 - σ₁)) := by
    have hΔ0 : 0 ≤ (KHC * A₂ + Mom1) * L x ^ (-A) :=
      mul_nonneg (add_nonneg (mul_nonneg hKHC.le hA₂) hMom1) (hLsum _)
    calc SB ≤ ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r *
          ((x / r) * ((KHC * A₂ + Mom1) * L x ^ (-A)) + Mψ * cS) := by
          apply Finset.sum_le_sum
          intro r _
          apply mul_le_mul_of_nonneg_left _ (hβ0 r)
          exact add_le_add (mul_le_mul_of_nonneg_left hΔ (div_nonneg hx0.le (Nat.cast_nonneg _)))
            le_rfl
      _ = x * ((KHC * A₂ + Mom1) * L x ^ (-A)) *
            ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r / r +
          Mψ * cS * ∑ r ∈ Finset.Icc 1 N₀, beta C.bands x jstar s₀ r := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r hr => ?_)
          ring
      _ ≤ x * ((KHC * A₂ + Mom1) * L x ^ (-A)) * (2 * (L x ^ E * L x ^ c1)) +
          Mψ * cS * (4 * (L x ^ E * L x ^ c1) * x ^ (1 - σ₁)) :=
          add_le_add (mul_le_mul_of_nonneg_left hSig1 (mul_nonneg hx0.le hΔ0))
            (mul_le_mul_of_nonneg_left hSig0 (mul_nonneg hMψ0 hcS))
  have hSB0 : 0 ≤ SB := by
    apply Finset.sum_nonneg
    intro r _
    apply mul_nonneg (hβ0 r)
    apply add_nonneg _ (mul_nonneg hMψ0 hcS)
    apply mul_nonneg (div_nonneg hx0.le (Nat.cast_nonneg _))
    exact add_nonneg (mul_nonneg hε (integral_nonneg (fun _ => norm_nonneg _)))
      (mul_nonneg hMH0 htail0)
  -- counts
  have hKs : (((C.bands.slotValues x jstar s₀).image (Nat.log 2)).card : ℝ) ≤ 3 * L x := by
    rw [hpure]
    have hsub : (C.bands.band x 0).image (Nat.log 2) ⊆ Finset.range (Nat.log 2 ⌊x⌋₊ + 1) := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      apply Finset.mem_range.2
      apply Nat.lt_succ_of_le
      apply Nat.log_mono_right
      apply Nat.le_floor
      exact (hplo p hp).2.trans hhix
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have h2 : ((Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ 3 * L x :=
      natLog_add_one_le x hx1 hL1 ⌊x⌋₊ (Nat.floor_le hx0.le)
    have : (((C.bands.band x 0).image (Nat.log 2)).card : ℝ) ≤ ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this
    linarith
  have hJ : ((((Finset.range (Nat.log 2 Q + 1)).filter (fun j => R < 2 ^ (j + 1))).card : ℕ) : ℝ)
      ≤ 3 * L x := by
    have h1 := Finset.card_filter_le (Finset.range (Nat.log 2 Q + 1)) (fun j => R < 2 ^ (j + 1))
    rw [Finset.card_range] at h1
    have h2 : ((Nat.log 2 Q : ℕ) : ℝ) + 1 ≤ 3 * L x :=
      natLog_add_one_le x hx1 hL1 Q (hQX.trans hXx)
    have : ((((Finset.range (Nat.log 2 Q + 1)).filter (fun j => R < 2 ^ (j + 1))).card : ℕ) : ℝ)
        ≤ ((Nat.log 2 Q + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  -- assemble
  have hKL : 0 ≤ Kh * L x := mul_nonneg hKh.le hL.le
  have hY1 : (R : ℝ) * SB ≤ L x ^ C' * (x * ((KHC * A₂ + Mom1) * L x ^ (-A)) *
      (2 * (L x ^ E * L x ^ c1)) + Mψ * cS * (4 * (L x ^ E * L x ^ c1) * x ^ (1 - σ₁))) :=
    mul_le_mul hRle hSB hSB0 hLC'.le
  have hY2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ hBB0) hA₁
  have hY3 := mul_le_mul hKs hY2 (mul_nonneg hA₁ (mul_nonneg (Nat.cast_nonneg _) hBB0))
    (by linarith)
  have hYsum := add_le_add hY1 hY3
  have hYfin := mul_le_mul_of_nonneg_left hYsum hKL
  rw [hA₁def] at hYfin
  refine le_trans hYfin ?_
  rw [← hA₁def]
  have hsplit : (Kh * L x) * (L x ^ C' * (x * ((KHC * A₂ + Mom1) * L x ^ (-A)) *
      (2 * (L x ^ E * L x ^ c1)) + Mψ * cS * (4 * (L x ^ E * L x ^ c1) * x ^ (1 - σ₁))) +
      3 * L x * (A₁ * (3 * L x * BBm))) =
    (Kh * L x) * (L x ^ C' * (x * ((KHC * A₂ + Mom1) * L x ^ (-A)) *
      (2 * (L x ^ E * L x ^ c1)))) +
    (Kh * L x) * (L x ^ C' * (Mψ * cS * (4 * (L x ^ E * L x ^ c1) * x ^ (1 - σ₁)))) +
    (Kh * L x) * ((3 * L x) * (A₁ * ((3 * L x) *
      (2 * K * (6 * (L x ^ E * L x ^ (c2 / 2)) * x ^ (1 / 2 : ℝ)) *
        (3 * x ^ (1 / 2 : ℝ) / L x ^ C'))))) +
    (Kh * L x) * ((3 * L x) * (A₁ * ((3 * L x) *
      (2 * K * (6 * (L x ^ E * L x ^ (c2 / 2)) * x ^ (1 / 2 : ℝ)) *
        (2 * L x ^ (1 / 2 : ℝ) * (3 * x ^ ((1 - σ₁) / 2) + 3 * x ^ ((1 - σ₁) / 2))))))) +
    (Kh * L x) * ((3 * L x) * (A₁ * ((3 * L x) *
      (2 * K * (6 * (L x ^ E * L x ^ (c2 / 2)) * x ^ (1 / 2 : ℝ)) *
        (2 * x ^ θ * (2 * L x)))))) := by
    rw [hBBmdef]
    ring
  linarith only [hsplit, hA', hB', hC'', hD', hE']

theorem nonprincipalTypeITask_proof : NonprincipalTypeITask := by
  intro hc δ C hC _hb θ D hθ hD jstar hj
  set θ' := max θ (1 / 4) with hθ'def
  have hθ'0 : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ'1 : θ' < 1 / 2 := max_lt hθ (by norm_num)
  refine ⟨5, by norm_num, ?_⟩
  filter_upwards [main_bound hc δ C hC θ' D hθ'0 hθ'1 hD jstar hj, eventually_ge_atTop 1]
    with x hx hx1
  refine le_trans ?_ hx
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    simp only [oddSqfreeModuli, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    refine ⟨⟨hd.1.1, hd.1.2.trans (Nat.floor_mono ?_)⟩, hd.2⟩
    exact Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  · intro _ _ _
    exact abs_nonneg _


end Erdos821.P7Char

end
end

-- Source module Erdos821.P7Char.Combine
section
noncomputable section

namespace Erdos821.P7Char

open Erdos821.Blueprint

theorem candidate_typeI_via_nonprincipal (hc : ClassicalInputs) (δ : ℝ) (C : CandidateData)
    (hC : C.Geometry δ) (hb : C.Bounds δ) : C.TypeI :=
  Erdos821.P7B.candidate_typeI_of_nonprincipal_bounds hc C δ hb
    (nonprincipalTypeITask_proof hc δ C hC hb)

example : Erdos821.Blueprint.candidate_typeI_statement := @candidate_typeI_via_nonprincipal

end Erdos821.P7Char

end
end

-- Source module Erdos821.S34.PrimeProducts
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34Core

noncomputable section

def primeTupleFiber (S : Finset ℕ) (j n : ℕ) : Finset (Fin j → ↥S) :=
  Finset.univ.filter fun z => (∏ i, (z i).val) = n

/-- Repetitions of primes are allowed; the number of ordered representations
of a product with j selected primes is at most j factorial. -/
theorem primeTupleFiber_card_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (j n : ℕ) :
    (primeTupleFiber S j n).card ≤ Nat.factorial j := by
  by_cases hne : (primeTupleFiber S j n).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    let Φ : (Fin j → ↥S) → List ℕ := fun z => List.ofFn (fun i => (z i).val)
    have hΦ : Function.Injective Φ := by
      intro z w h
      have hv := List.ofFn_injective h
      funext i
      apply Subtype.ext
      exact congrFun hv i
    have hp (z : Fin j → ↥S) : ∀ p ∈ Φ z, p.Prime := by
      intro p hp
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hp
      subst p
      exact hS _ (z i).property
    have hzprod : (Φ z₀).prod = n := by
      rw [List.prod_ofFn]
      exact (Finset.mem_filter.mp hz₀).2
    have hsub : (primeTupleFiber S j n).image Φ ⊆ (Φ z₀).permutations.toFinset := by
      intro l hl
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hl
      apply List.mem_toFinset.mpr
      apply List.mem_permutations.mpr
      have hz' : (Φ z).prod = n := by
        rw [List.prod_ofFn]
        exact (Finset.mem_filter.mp hz).2
      exact (Nat.primeFactorsList_unique hz' (hp z)).trans
        (Nat.primeFactorsList_unique hzprod (hp z₀)).symm
    calc
      _ = ((primeTupleFiber S j n).image Φ).card := (Finset.card_image_of_injective _ hΦ).symm
      _ ≤ (Φ z₀).permutations.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Φ z₀).permutations.length := List.toFinset_card_le _
      _ = Nat.factorial j := by rw [List.length_permutations]; simp [Φ]
  · have h := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [h]
    simp

theorem count_nat_ofFn (j : ℕ) (f : Fin j → ℕ) (p : ℕ) :
    List.count p (List.ofFn f) = ∑ i, if f i = p then 1 else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih]
    by_cases h : f 0 = p
    · simp [h, Nat.add_comm]
    · simp [h, Nat.add_comm]

theorem tuple_factorization (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)
    (z : S34.Core.Tuple G k) :
    (S34.Core.product G k z).factorization =
      ∑ g, ∑ i, Finsupp.single (z g i).val 1 := by
  have hrow (g : Fin G.size) : (∏ i, (z g i).val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (G.prime g _ (z g i).property).ne_zero
  unfold S34.Core.product
  rw [Nat.factorization_prod (fun g _ => hrow g)]
  apply Finset.sum_congr rfl
  intro g _
  rw [Nat.factorization_prod (fun i _ => (G.prime g _ (z g i).property).ne_zero)]
  apply Finset.sum_congr rfl
  intro i _
  exact (G.prime g _ (z g i).property).factorization

theorem group_count_factorization (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)
    (z : S34.Core.Tuple G k) (g : Fin G.size) (p : ℕ) (hp : p ∈ G.primes g) :
    (S34.Core.product G k z).factorization p =
      List.count p (List.ofFn (fun i => (z g i).val)) := by
  rw [tuple_factorization, count_nat_ofFn]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
  apply Finset.sum_eq_single g
  · intro h _ hne
    apply Finset.sum_eq_zero
    intro i _
    have hneq : (z h i).val ≠ p := by
      intro heq
      have hmem : p ∈ G.primes h := heq ▸ (z h i).property
      exact Finset.disjoint_left.mp (G.disjoint h g hne) hmem hp
    simp [hneq]
  · intro hcontra
    exact False.elim (hcontra (Finset.mem_univ g))

theorem group_row_perm (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)
    (z w : S34.Core.Tuple G k) (g : Fin G.size)
    (hprod : S34.Core.product G k z = S34.Core.product G k w) :
    (List.ofFn (fun i => (z g i).val)).Perm (List.ofFn (fun i => (w g i).val)) := by
  apply List.perm_iff_count.mpr
  intro p
  by_cases hp : p ∈ G.primes g
  · rw [← group_count_factorization G k z g p hp,
      ← group_count_factorization G k w g p hp, hprod]
  · have hmem (v : S34.Core.Tuple G k) : p ∉ List.ofFn (fun i => (v g i).val) := by
      intro h
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
      apply hp
      rw [← hi]
      exact (v g i).property
    rw [List.count_eq_zero.mpr (hmem z), List.count_eq_zero.mpr (hmem w)]

def tupleFiber (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ) (n : ℕ) :
    Finset (S34.Core.Tuple G k) := Finset.univ.filter fun z => S34.Core.product G k z = n

/-- Unique factorization and disjoint prime groups keep the representation
cost multiplicative in the individual slot counts. -/
theorem tupleFiber_card_le (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ) (n : ℕ) :
    (tupleFiber G k n).card ≤ ∏ g, Nat.factorial (k g) := by
  by_cases hne : (tupleFiber G k n).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    let target : Type := ∀ g : Fin G.size,
      ↥((List.ofFn (fun i => (z₀ g i).val)).permutations.toFinset)
    let encode : ↥(tupleFiber G k n) → target := fun z g =>
      ⟨List.ofFn (fun i => (z.val g i).val), by
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        apply group_row_perm G k z.val z₀ g
        exact (Finset.mem_filter.mp z.property).2.trans (Finset.mem_filter.mp hz₀).2.symm⟩
    have hinj : Function.Injective encode := by
      intro z w h
      apply Subtype.ext
      funext g i
      apply Subtype.ext
      have hg := congrArg Subtype.val (congrFun h g)
      exact congrFun (List.ofFn_injective hg) i
    have hc := Fintype.card_le_of_injective encode hinj
    calc
      _ = Fintype.card ↥(tupleFiber G k n) := by simp
      _ ≤ Fintype.card target := hc
      _ = ∏ g, (List.ofFn (fun i => (z₀ g i).val)).permutations.toFinset.card := by simp [target]
      _ ≤ ∏ g, Nat.factorial (k g) := by
        gcongr with g
        calc
          _ ≤ (List.ofFn (fun i => (z₀ g i).val)).permutations.length := List.toFinset_card_le _
          _ = _ := by rw [List.length_permutations]; simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.AtomBound
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34Core

noncomputable section

theorem tupleWeight_factorized (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)
    (z : S34.Core.Tuple G k) :
    S34.Core.tupleWeight G k z =
      (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (S34.Core.product G k z : ℝ)⁻¹ := by
  simp only [S34.Core.tupleWeight, S34.Core.mu, one_div, mul_inv_rev,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    S34.Core.product, Nat.cast_prod, Finset.prod_inv_distrib]
  ring

theorem rho_fiber_formula (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ) (n : ℕ) :
    S34.Core.rho G k n = (tupleFiber G k n).card *
      ((∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹) := by
  change (∑ z ∈ Finset.univ, if S34.Core.product G k z = n then
    S34.Core.tupleWeight G k z else 0) = _
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _ ∈ tupleFiber G k n, (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [tupleWeight_factorized, (Finset.mem_filter.mp hz).2]
    _ = _ := by simp

/-- Finite atom estimate before inserting the logarithmic group bounds. -/
theorem product_atom_finite (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)
    (n : ℕ) :
    S34.Core.rho G k n ≤
      (∏ g, (Nat.factorial (k g) : ℝ) * (S34.Core.mass G g)⁻¹ ^ k g) / n := by
  have hc : ((tupleFiber G k n).card : ℝ) ≤ ∏ g, (Nat.factorial (k g) : ℝ) := by
    exact_mod_cast tupleFiber_card_le G k n
  have hw : 0 ≤ (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹ := by
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro g _
      exact pow_nonneg (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g)) _
    · positivity
  rw [rho_fiber_formula]
  have h := mul_le_mul_of_nonneg_right hc hw
  simpa only [Finset.prod_mul_distrib, div_eq_mul_inv, mul_assoc] using h

theorem product_atom_group_count (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)
    (m : ℕ) (S : Finset (Fin G.size)) (v : ℝ) (hv : 0 < v)
    (hmass : ∀ g ∈ S, v ≤ S34.Core.mass G g)
    (hcap : ∀ g, k g ≤ m) (hinactive : ∀ g, g ∉ S → k g = 0) (n : ℕ) :
    S34.Core.rho G k n ≤
      ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ S.card / n := by
  let cost : Fin G.size → ℝ := fun g =>
    (Nat.factorial (k g) : ℝ) * (S34.Core.mass G g)⁻¹ ^ k g
  have hcost₀ (g : Fin G.size) : 0 ≤ cost g := by
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g)) _)
  have hcost (g : Fin G.size) (hg : g ∈ S) :
      cost g ≤ (Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m := by
    have hfac : (Nat.factorial (k g) : ℝ) ≤ Nat.factorial m := by
      exact_mod_cast Nat.factorial_le (hcap g)
    have hinv : (S34.Core.mass G g)⁻¹ ≤ v⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hv (hmass g hg)
    have hp : (S34.Core.mass G g)⁻¹ ^ k g ≤ (max 1 v⁻¹) ^ m :=
      (pow_le_pow_left₀ (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g))
        (hinv.trans (le_max_right _ _)) (k g)).trans
          (pow_le_pow_right₀ (le_max_left _ _) (hcap g))
    exact mul_le_mul hfac hp
      (pow_nonneg (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g)) _) (Nat.cast_nonneg _)
  have hdrop : (∏ g, cost g) = ∏ g ∈ S, cost g := by
    symm
    apply Finset.prod_subset (Finset.subset_univ S)
    intro g _ hg
    dsimp [cost]
    rw [hinactive g hg]
    simp
  have hprod : (∏ g, cost g) ≤
      ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ S.card := by
    rw [hdrop]
    calc
      _ ≤ ∏ _ ∈ S, (Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m :=
        Finset.prod_le_prod₀ (fun g _ => hcost₀ g) hcost
      _ = _ := by simp
  exact (product_atom_finite G k n).trans
    (div_le_div_of_nonneg_right hprod (Nat.cast_nonneg _))

theorem group_cost_log_power (m s : ℕ) (v C L : ℝ) (hv : 0 < v)
    (hL : 1 ≤ L) (hs : (s : ℝ) ≤ C * Real.log L) :
    ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ s ≤
      L ^ (C * (Real.log (Nat.factorial m) + m * Real.log (max 1 v⁻¹))) := by
  have hfacpos : 0 < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hfac : (1 : ℝ) ≤ Nat.factorial m := by
    exact_mod_cast (show 1 ≤ Nat.factorial m by have := Nat.factorial_pos m; omega)
  have hmax : (1 : ℝ) ≤ max 1 v⁻¹ := le_max_left _ _
  have hpow : (1 : ℝ) ≤ (max 1 v⁻¹) ^ m := one_le_pow₀ hmax
  have hbase : 1 ≤ (Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m := by
    simpa only [one_mul] using mul_le_mul hfac hpow (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg _)
  have hbasepos : 0 < (Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m := lt_of_lt_of_le zero_lt_one hbase
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  calc
    _ = ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ (s : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ((Nat.factorial m : ℝ) * (max 1 v⁻¹) ^ m) ^ (C * Real.log L) :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    _ = _ := by
      rw [Real.rpow_def_of_pos hbasepos, Real.rpow_def_of_pos hLpos,
        Real.log_mul (ne_of_gt hfacpos) (by positivity), Real.log_pow]
      congr 1
      ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.AtomProof
section
set_option autoImplicit false

open scoped BigOperators Classical
open Filter

namespace Erdos821.Blueprint.Analytic

theorem product_atom_bound_proof : Erdos821.Blueprint.Analytic.product_atom_bound_statement := by
  intro P m
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  intro G hG k hk n hn
  have hL : 1 ≤ L x := by
    rw [L, ← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hv : 0 < P.vmin := P.positive.2.2.1
  have hmass : ∀ g ∈ G.big, P.vmin ≤ Erdos821.S34.Core.mass (Erdos821.S34Core.coreGroups G) g := by
    intro g _
    exact (hG.2.2.1 g).1
  have hcap : ∀ g, k g ≤ m := fun g => (hk.2 g).1
  have hinactive : ∀ g, g ∉ G.big → k g = 0 := by
    intro g hg
    have hsmall : g ∈ G.small := by simpa only [PrimeGroups.big, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_not] using hg
    exact (hk.2 g).2 hsmall
  have hc := Erdos821.S34Core.product_atom_group_count
    (Erdos821.S34Core.coreGroups G) k m G.big P.vmin hv hmass hcap hinactive n
  have hpow := Erdos821.S34Core.group_cost_log_power m G.big.card P.vmin P.C₀ (L x)
    hv hL (hG.2.1.2)
  exact hc.trans (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg n))

example : Erdos821.Blueprint.Analytic.product_atom_bound_statement := @product_atom_bound_proof

end Erdos821.Blueprint.Analytic

end

-- Source module Erdos821.P4Cell.CharacterCellTask
section
set_option autoImplicit false

open Filter

namespace Erdos821.P4Cell

open Blueprint Blueprint.Analytic

noncomputable section

/-- §3 ideal-character-cell, with harmonic SW supplied as a hypothesis.
Use the common lcm modulus of two distinct primitive characters, whose
quotient is nonprincipal. Condition on all but one selected big group;
the log cell and the prime group restrict that label to an interval.
Apply HarmonicCharacters, divide by the group mass, and average the other
labels. Precision is absolute and uniform in the cell width/location.
Use no owned blueprint placeholder. -/
def CharacterCellTask : Prop :=
  HarmonicCharacters → ∀ (P : Geometry) (m : ℕ) (qexp D : ℝ),
    0 < qexp → 0 < D → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop,
      ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ∀ (Q : ℕ) (h : ℝ) (j : ℤ) (χ ψ : CharacterIndex Q),
        (Q : ℝ) ≤ L x ^ qexp → 0 < h → χ ∈ primitiveCharacters Q →
        ψ ∈ primitiveCharacters Q → χ ≠ ψ →
        ‖expect G k (fun z => if cell h (product G k z) = j then
          star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤
          K * L x ^ (-D)

private def level {Q : ℕ} (χ : CharacterIndex Q) : ℕ := χ.1.val + 1

/-- The quotient character after both characters have been lifted to their common level. -/
private noncomputable def cellQuotient {Q : ℕ} (χ ψ : CharacterIndex Q) :
    DirichletCharacter ℂ (Nat.lcm (level χ) (level ψ)) :=
  (DirichletCharacter.changeLevel (Nat.dvd_lcm_left _ _) χ.2)⁻¹ *
    DirichletCharacter.changeLevel (Nat.dvd_lcm_right _ _) ψ.2

private lemma primitive_of_mem {Q : ℕ} {χ : CharacterIndex Q}
    (hχ : χ ∈ primitiveCharacters Q) : χ.2.IsPrimitive := by
  classical
  exact (Finset.mem_filter.mp hχ).2

private lemma cellQuotient_ne_one {Q : ℕ} {χ ψ : CharacterIndex Q}
    (hχ : χ ∈ primitiveCharacters Q) (hψ : ψ ∈ primitiveCharacters Q)
    (hne : χ ≠ ψ) : cellQuotient χ ψ ≠ 1 := by
  intro hq
  let n := level χ
  let m := level ψ
  have hn : 0 < n := Nat.succ_pos _
  have hm : 0 < m := Nat.succ_pos _
  have hL : 0 < Nat.lcm n m := Nat.lcm_pos hn hm
  letI : NeZero (Nat.lcm n m) := ⟨ne_of_gt hL⟩
  have hEq :
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2 =
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2 := by
    let A := DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2
    let B := DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2
    have hq' : A⁻¹ * B = 1 := by
      change A⁻¹ * B = 1 at hq
      exact hq
    calc
      A = A * 1 := by simp
      _ = A * (A⁻¹ * B) := by rw [← hq']
      _ = B := by group
  have hCond := congrArg DirichletCharacter.conductor hEq
  have hlevels : n = m := by
    have hnprim : χ.2.conductor = n := primitive_of_mem hχ
    have hmprim : ψ.2.conductor = m := primitive_of_mem hψ
    have hCondχ :
        (DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2).conductor = χ.2.conductor :=
      χ.2.conductor_changeLevel (Nat.dvd_lcm_left n m)
    have hCondψ :
        (DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2).conductor = ψ.2.conductor :=
      ψ.2.conductor_changeLevel (Nat.dvd_lcm_right n m)
    simpa [hCondχ, hCondψ, hnprim, hmprim] using hCond
  apply hne
  cases χ with
  | mk a c =>
    cases ψ with
    | mk b d =>
      have hab : a.val = b.val := by
        simpa [n, m, level] using congrArg (fun q : ℕ => q - 1) hlevels
      have hab' : a = b := Fin.ext hab
      subst b
      have hcd : c = d := by
        letI : NeZero (Nat.lcm (a.val + 1) (a.val + 1)) :=
          ⟨Nat.ne_of_gt (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
        have hEq' :
            DirichletCharacter.changeLevel
                (Nat.dvd_lcm_left (a.val + 1) (a.val + 1)) c =
              DirichletCharacter.changeLevel
                (Nat.dvd_lcm_left (a.val + 1) (a.val + 1)) d := by
          exact hEq
        exact DirichletCharacter.changeLevel_injective
          (Nat.dvd_lcm_left (a.val + 1) (a.val + 1)) hEq'
      subst d
      rfl

private lemma cellQuotient_eval {Q : ℕ} (χ ψ : CharacterIndex Q) (a : ℕ) :
    cellQuotient χ ψ (a : ZMod (Nat.lcm (level χ) (level ψ))) =
      star (charValue χ a) * charValue ψ a := by
  classical
  let n := level χ
  let m := level ψ
  let r := Nat.lcm n m
  letI : NeZero r := ⟨Nat.ne_of_gt (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  by_cases ha : IsUnit (a : ZMod r)
  · have hac : a.Coprime r := (ZMod.isUnit_iff_coprime a r).mp ha
    have hχ :
        DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2 (a : ZMod r) =
          χ.2 (a : ZMod n) := by
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.2
        (Nat.dvd_lcm_left n m) ha.unit
      calc
        _ = DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2
            (ha.unit : ZMod r) := by rw [ha.unit_spec]
        _ = χ.2 (ZMod.cast (ha.unit : ZMod r)) := h
        _ = χ.2 (a : ZMod n) := by
          congr 1
          calc
            ZMod.cast (ha.unit : ZMod r) = ZMod.cast (a : ZMod r) := by
              rw [ha.unit_spec]
            _ = (a : ZMod n) := ZMod.cast_natCast (Nat.dvd_lcm_left n m) a
    have hψ :
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2 (a : ZMod r) =
          ψ.2 (a : ZMod m) := by
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ.2
        (Nat.dvd_lcm_right n m) ha.unit
      calc
        _ = DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2
            (ha.unit : ZMod r) := by rw [ha.unit_spec]
        _ = ψ.2 (ZMod.cast (ha.unit : ZMod r)) := h
        _ = ψ.2 (a : ZMod m) := by
          congr 1
          calc
            ZMod.cast (ha.unit : ZMod r) = ZMod.cast (a : ZMod r) := by
              rw [ha.unit_spec]
            _ = (a : ZMod m) := ZMod.cast_natCast (Nat.dvd_lcm_right n m) a
    change
      ((DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2)⁻¹ *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2)
          (a : ZMod r) = _
    rw [MulChar.mul_apply, ← MulChar.star_apply']
    rw [hχ, hψ]
    rfl
  · have hnot : ¬ (a.Coprime n ∧ a.Coprime m) := by
      intro h
      have hprod : a.Coprime (n * m) := Nat.Coprime.mul_right h.1 h.2
      exact ha ((ZMod.isUnit_iff_coprime a r).2 <|
        Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul n m) hprod)
    rcases not_and_or.mp hnot with hn | hm
    · have hχ : ¬ IsUnit (a : ZMod n) := by
        rwa [ZMod.isUnit_iff_coprime]
      have hq : cellQuotient χ ψ (a : ZMod r) = 0 := by
        exact MulChar.map_nonunit (cellQuotient χ ψ) ha
      have hv : charValue χ a = 0 := by
        exact MulChar.map_nonunit χ.2 hχ
      simp [hq, hv]
    · have hψ : ¬ IsUnit (a : ZMod m) := by
        rwa [ZMod.isUnit_iff_coprime]
      have hq : cellQuotient χ ψ (a : ZMod r) = 0 := by
        exact MulChar.map_nonunit (cellQuotient χ ψ) ha
      have hv : charValue ψ a = 0 := by
        exact MulChar.map_nonunit ψ.2 hψ
      simp [hq, hv]

private abbrev Coordinate (G : PrimeGroups) (k : Fin G.size → ℕ) :=
  Σ g, Fin (k g)

private def coordinateEquiv (G : PrimeGroups) (k : Fin G.size → ℕ) :
    Tuple G k ≃ (∀ i : Coordinate G k, Label G i.1) :=
  (Equiv.piCurry (fun g (j : Fin (k g)) => Label G g)).symm

private def splitCoordinate (G : PrimeGroups) (k : Fin G.size → ℕ)
    (i₀ : Coordinate G k) :
    Tuple G k ≃ Label G i₀.1 ×
      (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :=
  (coordinateEquiv G k).trans
    (Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1))

private def restWeight {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k) (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) : ℝ :=
  ∏ i, mu G i.1.1 (y i).val

private def restProduct {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k) (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) : ℕ :=
  ∏ i, (y i).val

private lemma product_coordinate {G : PrimeGroups} {k : Fin G.size → ℕ}
    (z : Tuple G k) :
    product G k z = ∏ i : Coordinate G k, (coordinateEquiv G k z i).val := by
  classical
  simp [product, coordinateEquiv, Finset.prod_sigma']
  rfl

private lemma tupleWeight_coordinate {G : PrimeGroups} {k : Fin G.size → ℕ}
    (z : Tuple G k) :
    tupleWeight G k z = ∏ i : Coordinate G k,
      mu G i.1 (coordinateEquiv G k z i).val := by
  classical
  simp [tupleWeight, coordinateEquiv, Finset.prod_sigma']
  rfl

private lemma tupleWeight_split {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k) (p : Label G i₀.1)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :
    tupleWeight G k ((splitCoordinate G k i₀).symm (p, y)) =
      mu G i₀.1 p.val * restWeight i₀ y := by
  classical
  rw [tupleWeight_coordinate]
  change
    (∏ i : Coordinate G k,
      mu G i.1 (((Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1)).symm
        (p, y) i).val) = _)
  let f : Coordinate G k → ℝ := fun i =>
    mu G i.1 (((Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1)).symm
      (p, y) i).val)
  calc
    ∏ i, f i = f i₀ * ∏ i ∈ Finset.univ.erase i₀, f i := by
      symm
      exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)
    _ = mu G i₀.1 p.val * restWeight i₀ y := by
      have hfirst : f i₀ = mu G i₀.1 p.val := by simp [f, Equiv.piSplitAt]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, f i = restWeight i₀ y := by
        rw [Finset.prod_subtype (s := Finset.univ.erase i₀)
          (p := fun i : Coordinate G k => i ≠ i₀) (F := inferInstance)
          (by intro i; simp)]
        apply Finset.prod_congr rfl
        intro i hi
        simp [f, restWeight, Equiv.piSplitAt, i.property]
      rw [hfirst, hrest]

private lemma product_split {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k) (p : Label G i₀.1)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :
    product G k ((splitCoordinate G k i₀).symm (p, y)) =
      restProduct i₀ y * p.val := by
  classical
  rw [product_coordinate]
  change
    (∏ i : Coordinate G k,
      (((Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1)).symm
        (p, y) i).val) = _)
  let f : Coordinate G k → ℕ := fun i =>
    (((Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1)).symm
      (p, y) i).val)
  calc
    ∏ i, f i = f i₀ * ∏ i ∈ Finset.univ.erase i₀, f i := by
      symm
      exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)
    _ = restProduct i₀ y * p.val := by
      have hfirst : f i₀ = p.val := by simp [f, Equiv.piSplitAt]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, f i = restProduct i₀ y := by
        rw [Finset.prod_subtype (s := Finset.univ.erase i₀)
          (p := fun i : Coordinate G k => i ≠ i₀) (F := inferInstance)
          (by intro i; simp)]
        apply Finset.prod_congr rfl
        intro i hi
        simp [f, restProduct, Equiv.piSplitAt, i.property]
      rw [hfirst, hrest, Nat.mul_comm]

private lemma labelWeight_sum {G : PrimeGroups} (g : Fin G.size)
    (hmass : 0 < mass G g) :
    ∑ p : Label G g, mu G g p.val = 1 := by
  classical
  have hrecip : ∑ p : Label G g, (p.val : ℝ)⁻¹ = mass G g := by
    simpa [mass, Label] using
      (Finset.sum_attach (G.primes g) fun p : ℕ => (p : ℝ)⁻¹)
  have hm0 : mass G g ≠ 0 := ne_of_gt hmass
  calc
    ∑ p : Label G g, mu G g p.val =
        ∑ p : Label G g, (mass G g)⁻¹ * (p.val : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpPrime := G.prime g p.val p.property
      have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast hpPrime.ne_zero
      simp [mu, div_eq_mul_inv]
      field_simp
    _ = (mass G g)⁻¹ * ∑ p : Label G g, (p.val : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
    _ = 1 := by rw [hrecip]; field_simp

set_option maxHeartbeats 1000000 in
private lemma groupWeight_sum_one {G : PrimeGroups} {k : Fin G.size → ℕ}
    (g : Fin G.size) (hmass : 0 < mass G g) :
    ∑ f : Fin (k g) → Label G g, ∏ j, mu G g (f j).val = 1 := by
  classical
  calc
    (∑ f : Fin (k g) → Label G g, ∏ j, mu G g (f j).val) =
      (∑ p : Label G g, mu G g p.val) ^ k g := by
        exact (Fintype.sum_pow (fun p : Label G g => mu G g p.val) (k g)).symm
    _ = 1 := by rw [labelWeight_sum g hmass]; simp

set_option maxHeartbeats 1000000 in
private lemma tupleWeight_sum_one {G : PrimeGroups} {k : Fin G.size → ℕ}
    (hmass : ∀ g, 0 < mass G g) :
    ∑ z : Tuple G k, tupleWeight G k z = 1 := by
  classical
  calc
    (∑ z : Tuple G k, tupleWeight G k z) =
        ∏ g : Fin G.size,
          ∑ f : Fin (k g) → Label G g, ∏ j, mu G g (f j).val := by
      unfold tupleWeight
      exact (Fintype.prod_sum
        (κ := fun g : Fin G.size => Fin (k g) → Label G g)
        (f := fun g f => ∏ j, mu G g (f j).val)).symm
    _ = 1 := by
      calc
        _ = ∏ g : Fin G.size, (1 : ℝ) := by
          apply Finset.prod_congr rfl
          intro g hg
          exact groupWeight_sum_one g (hmass g)
        _ = 1 := by simp

private lemma restWeight_sum_one {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k) (hmass : ∀ g, 0 < mass G g) :
    ∑ y : (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1), restWeight i₀ y = 1 := by
  classical
  let e := splitCoordinate G k i₀
  have htotal : ∑ z : Tuple G k, tupleWeight G k z = 1 := tupleWeight_sum_one hmass
  have hfactor :
      (∑ z : Tuple G k, tupleWeight G k z) =
        (∑ p : Label G i₀.1, mu G i₀.1 p.val) *
          ∑ y : (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1), restWeight i₀ y := by
    calc
      (∑ z : Tuple G k, tupleWeight G k z) =
          ∑ xy : Label G i₀.1 ×
              (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1),
            tupleWeight G k (e.symm xy) := by
        exact Fintype.sum_equiv e (fun z => tupleWeight G k z)
          (fun xy => tupleWeight G k (e.symm xy)) (by intro z; simp [e])
      _ = ∑ xy : Label G i₀.1 ×
              (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1),
            mu G i₀.1 xy.1.val * restWeight i₀ xy.2 := by
        apply Finset.sum_congr rfl
        intro xy hxy
        exact tupleWeight_split i₀ xy.1 xy.2
      _ = _ := by
        rw [Fintype.sum_prod_type]
        exact (Finset.sum_mul_sum Finset.univ Finset.univ
          (fun p : Label G i₀.1 => mu G i₀.1 p.val)
          (fun y : (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) =>
            restWeight i₀ y)).symm
  have hlabel := labelWeight_sum i₀.1 (hmass i₀.1)
  rw [htotal, hlabel] at hfactor
  simpa using hfactor.symm

private lemma restProduct_pos {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :
    0 < restProduct i₀ y := by
  classical
  unfold restProduct
  apply Finset.prod_pos
  intro i hi
  exact Nat.Prime.pos (G.prime i.1.1 (y i).val (y i).property)

private lemma restWeight_nonneg {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1)
    (hmass : ∀ g, 0 < mass G g) :
    0 ≤ restWeight i₀ y := by
  classical
  unfold restWeight
  apply Finset.prod_nonneg
  intro i hi
  exact one_div_nonneg.mpr (mul_nonneg (le_of_lt (hmass i.1.1)) (Nat.cast_nonneg _))

private lemma cell_mul_eq_iff_band (h : ℝ) (j : ℤ) (a p : ℕ)
    (hh : 0 < h) (ha : 0 < a) (hp : 0 < p) :
    cell h (a * p) = j ↔
      Real.exp ((j : ℝ) * h) / (a : ℝ) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ) := by
  have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hprod : 0 < ((a * p : ℕ) : ℝ) := by positivity
  rw [cell, Int.floor_eq_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : (j : ℝ) * h ≤ Real.log ((a * p : ℕ) : ℝ) := by
      exact (le_div_iff₀ hh).mp hlo
    have hhi' : Real.log ((a * p : ℕ) : ℝ) < ((j + 1 : ℤ) : ℝ) * h := by
      simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hh).mp hhi
    constructor
    · apply (div_le_iff₀ haR).2
      calc
        Real.exp ((j : ℝ) * h) ≤ Real.exp (Real.log ((a * p : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr hlo'
        _ = ((a * p : ℕ) : ℝ) := Real.exp_log hprod
        _ = (p : ℝ) * (a : ℝ) := by rw [Nat.cast_mul]; ring
    · apply (lt_div_iff₀ haR).2
      calc
        (p : ℝ) * (a : ℝ) = (a : ℝ) * (p : ℝ) := by ring
        _ = ((a * p : ℕ) : ℝ) := by rw [Nat.cast_mul]
        _ = Real.exp (Real.log ((a * p : ℕ) : ℝ)) := (Real.exp_log hprod).symm
        _ < Real.exp (((j + 1 : ℤ) : ℝ) * h) := Real.exp_lt_exp.mpr hhi'
  · rintro ⟨hlo, hhi⟩
    constructor
    · apply (le_div_iff₀ hh).2
      have hmul : Real.exp ((j : ℝ) * h) ≤ ((a * p : ℕ) : ℝ) := by
        calc
          Real.exp ((j : ℝ) * h) ≤ (a : ℝ) * (p : ℝ) := by
            nlinarith [(div_le_iff₀ haR).1 hlo]
          _ = ((a * p : ℕ) : ℝ) := by rw [Nat.cast_mul]
      have hmul' : Real.exp ((j : ℝ) * h) ≤ Real.exp (Real.log ((a * p : ℕ) : ℝ)) := by
        calc
          Real.exp ((j : ℝ) * h) ≤ ((a * p : ℕ) : ℝ) := hmul
          _ = Real.exp (Real.log ((a * p : ℕ) : ℝ)) := (Real.exp_log hprod).symm
      have hlog := Real.exp_le_exp.mp hmul'
      simpa using hlog
    ·
      have hmul : ((a * p : ℕ) : ℝ) < Real.exp (((j + 1 : ℤ) : ℝ) * h) := by
        calc
          ((a * p : ℕ) : ℝ) = (a : ℝ) * (p : ℝ) := by rw [Nat.cast_mul]
          _ < Real.exp (((j + 1 : ℤ) : ℝ) * h) := by
            nlinarith [(lt_div_iff₀ haR).1 hhi]
      have hmul' : Real.exp (Real.log ((a * p : ℕ) : ℝ)) <
          Real.exp (((j + 1 : ℤ) : ℝ) * h) := by
        calc
          Real.exp (Real.log ((a * p : ℕ) : ℝ)) = ((a * p : ℕ) : ℝ) := Real.exp_log hprod
          _ < Real.exp (((j + 1 : ℤ) : ℝ) * h) := hmul
      have hloghi := Real.exp_lt_exp.mp hmul'
      have hloghi' : Real.log ((a * p : ℕ) : ℝ) < ((j + 1 : ℤ) : ℝ) * h := by
        exact hloghi
      simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hh).2 hloghi'

private lemma nat_mem_Icc_ceil_floor (lo hi : ℝ) (hhi : 0 ≤ hi) (p : ℕ) :
    p ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ ↔ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi := by
  simp [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hhi]

private lemma cell_group_interval_set_eq {G : PrimeGroups} (g : Fin G.size)
    (a : ℕ) (h : ℝ) (j : ℤ) (loGroup hiGroup lowerPrime upperPrime lo hi : ℝ)
    (hgroup : ∀ p, p ∈ G.primes g ↔ p.Prime ∧ loGroup ≤ (p : ℝ) ∧ (p : ℝ) ≤ hiGroup)
    (hprimeLower : ∀ p, p ∈ G.primes g → lowerPrime ≤ (p : ℝ))
    (hprimeUpper : ∀ p, p ∈ G.primes g → (p : ℝ) ≤ upperPrime)
    (ha : 0 < a) (hh : 0 < h) (hhiNonneg : 0 ≤ hi)
    (hlo : lo = max loGroup (max lowerPrime
      (Real.exp ((j : ℝ) * h) / (a : ℝ))))
    (hhi : hi = min hiGroup (min upperPrime
      ((Nat.ceil (Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ)) - 1 : ℕ) : ℝ))) :
    (G.primes g).filter (fun p => cell h (a * p) = j) =
      (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime := by
  classical
  let upperCell := Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ)
  let lastNat := Nat.ceil upperCell - 1
  have hupperCell : 0 < upperCell := by
    dsimp [upperCell]
    positivity
  have hceil : 1 ≤ Nat.ceil upperCell := Nat.one_le_ceil_iff.mpr hupperCell
  have hlast_lt : (lastNat : ℝ) < upperCell := by
    dsimp [lastNat]
    rw [Nat.cast_sub hceil]
    simpa [sub_lt_iff_lt_add] using Nat.ceil_lt_add_one hupperCell.le
  have hceil_of_lt {p : ℕ} (hp : (p : ℝ) < upperCell) : p < Nat.ceil upperCell := by
    exact Nat.lt_ceil.mpr hp
  have hp_le_last {p : ℕ} (hp : (p : ℝ) < upperCell) : p ≤ lastNat := by
    have := hceil_of_lt hp
    dsimp [lastNat]
    omega
  have hlastNat_lt {p : ℕ} (hp : p ≤ lastNat) : (p : ℝ) < upperCell := by
    exact lt_of_le_of_lt (Nat.cast_le.mpr hp) hlast_lt
  ext p
  simp only [Finset.mem_filter]
  rw [nat_mem_Icc_ceil_floor lo hi hhiNonneg p]
  constructor
  · rintro ⟨hpgroup, hcell⟩
    have hpinfo := (hgroup p).mp hpgroup
    rcases hpinfo with ⟨hpprime, hpLoGroup, hpHiGroup⟩
    have hpBounds := cell_mul_eq_iff_band h j a p hh ha (Nat.Prime.pos hpprime) |>.mp hcell
    have hpLo : lo ≤ (p : ℝ) := by
      rw [hlo]
      exact max_le_iff.mpr ⟨hpLoGroup, max_le_iff.mpr ⟨hprimeLower p hpgroup, hpBounds.1⟩⟩
    have hpHi : (p : ℝ) ≤ hi := by
      rw [hhi]
      apply le_min
      · exact hpHiGroup
      · apply le_min
        · exact hprimeUpper p hpgroup
        · exact_mod_cast hp_le_last hpBounds.2
    exact ⟨⟨hpLo, hpHi⟩, hpprime⟩
  · rintro ⟨⟨hpLo, hpHi⟩, hpprime⟩
    rw [hlo] at hpLo
    rcases max_le_iff.mp hpLo with ⟨hpLoGroup, hpLower⟩
    rcases max_le_iff.mp hpLower with ⟨hpLowerPrime, hpCellLower⟩
    rw [hhi] at hpHi
    rcases le_min_iff.mp hpHi with ⟨hpHiGroup, hpUpper⟩
    rcases le_min_iff.mp hpUpper with ⟨hpUpperPrime, hpLast⟩
    have hpLast' : p ≤ lastNat := by exact_mod_cast hpLast
    have hpCellUpper : (p : ℝ) < upperCell := hlastNat_lt hpLast'
    have hpgroup : p ∈ G.primes g := (hgroup p).mpr ⟨hpprime, hpLoGroup, hpHiGroup⟩
    have hcell := (cell_mul_eq_iff_band h j a p hh ha (Nat.Prime.pos hpprime)).mpr
      ⟨hpCellLower, hpCellUpper⟩
    exact ⟨hpgroup, hcell⟩

private lemma commonModulus_bound {x qexp : ℝ} {Q : ℕ} (χ ψ : CharacterIndex Q)
    (hlog : 1 ≤ L x) (hQ : (Q : ℝ) ≤ L x ^ qexp) :
    (Nat.lcm (level χ) (level ψ) : ℝ) ≤ L x ^ (2 * qexp) := by
  have hn : level χ ≤ Q := Nat.succ_le_of_lt χ.1.is_lt
  have hm : level ψ ≤ Q := Nat.succ_le_of_lt ψ.1.is_lt
  have hnpos : 0 < level χ := Nat.succ_pos _
  have hmpos : 0 < level ψ := Nat.succ_pos _
  have hlcm : Nat.lcm (level χ) (level ψ) ≤ level χ * level ψ :=
    Nat.le_of_dvd (Nat.mul_pos hnpos hmpos) (Nat.lcm_dvd_mul _ _)
  have hprod : level χ * level ψ ≤ Q * Q := Nat.mul_le_mul hn hm
  calc
    (Nat.lcm (level χ) (level ψ) : ℝ) ≤ (level χ : ℝ) * (level ψ : ℝ) := by
      exact_mod_cast hlcm
    _ ≤ (Q : ℝ) * (Q : ℝ) := by exact_mod_cast hprod
    _ = (Q : ℝ) ^ 2 := by ring
    _ ≤ (L x ^ qexp) ^ 2 := by gcongr
    _ = L x ^ (2 * qexp) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one hlog)]
      ring_nf

private lemma conditional_cell_harmonic_bound
    {P : Geometry} {x qexp D Kharm : ℝ} {G : PrimeGroups} {g : Fin G.size}
    (hHarm : ∀ (lo hi t : ℝ) (r : ℕ) (q : DirichletCharacter ℂ r),
      Real.exp (L x ^ P.c) ≤ lo → lo ≤ hi → hi ≤ x ^ (1 : ℝ) →
      1 ≤ r → (r : ℝ) ≤ L x ^ (2 * qexp) → q ≠ 1 →
      |t| ≤ L x ^ (2 * qexp) →
      ‖∑ p ∈ ((Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime),
        q (p : ZMod r) * mellin p t / (p : ℂ)‖ ≤ Kharm * L x ^ (-D))
    (hKharm : 0 < Kharm) (hG : Admissible P x G) (hgsmall : g ∉ G.small)
    (a : ℕ) (ha : 0 < a) (h : ℝ) (hh : 0 < h) (j : ℤ)
    (Q : ℕ) (χ ψ : CharacterIndex Q) (hQ : (Q : ℝ) ≤ L x ^ qexp)
    (hχ : χ ∈ primitiveCharacters Q) (hψ : ψ ∈ primitiveCharacters Q)
    (hne : χ ≠ ψ) (hlog : 1 ≤ L x)
    (hExpUpper : Real.exp (L x ^ P.d) ≤ x) :
    ‖∑ p : Label G g, if cell h (a * p.val) = j then
        (mu G g p.val : ℂ) * cellQuotient χ ψ (a * p.val) else 0‖ ≤
      (Kharm / P.vmin) * L x ^ (-D) := by
  classical
  let n := level χ
  let m := level ψ
  let r := Nat.lcm n m
  let q := cellQuotient χ ψ
  have hrpos : 0 < r := Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hrone : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hrpos.ne'
  have hrBound : (r : ℝ) ≤ L x ^ (2 * qexp) := by
    exact commonModulus_bound χ ψ hlog hQ
  have hqnot : q ≠ 1 := cellQuotient_ne_one hχ hψ hne
  have hmass : P.vmin ≤ mass G g := (hG.2.2.1 g).1
  have hvmin : 0 < P.vmin := P.positive.2.2.1
  have hmassPos : 0 < mass G g := lt_of_lt_of_le hvmin hmass
  have hgBig : g ∈ G.big := by simp [PrimeGroups.big, hgsmall]
  obtain ⟨loGroup, hiGroup, hgroup⟩ := hG.2.2.2.2 g hgBig
  have hprimeLower : ∀ p, p ∈ G.primes g → Real.exp (L x ^ P.c) ≤ (p : ℝ) := by
    intro p hp
    have h := hG.2.2.2.1 g p hp
    have h' : Real.exp (L x ^ P.c) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
      simpa [hgsmall] using h
    exact h'.1
  have hprimeUpper : ∀ p, p ∈ G.primes g → (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
    intro p hp
    have h := hG.2.2.2.1 g p hp
    have h' : Real.exp (L x ^ P.c) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
      simpa [hgsmall] using h
    exact h'.2
  have hprimesNonempty : (G.primes g).Nonempty := by
    by_contra hne'
    have hempty : G.primes g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
    have : mass G g = 0 := by simp [mass, hempty]
    linarith
  obtain ⟨p₀, hp₀⟩ := hprimesNonempty
  have hhiGroupNonneg : 0 ≤ hiGroup := by
    have hpInfo := (hgroup p₀).mp hp₀
    exact le_trans (Nat.cast_nonneg _) hpInfo.2.2
  let upperCell := Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ)
  let lastNat := Nat.ceil upperCell - 1
  let lo := max loGroup (max (Real.exp (L x ^ P.c)) (Real.exp ((j : ℝ) * h) / (a : ℝ)))
  let hi := min hiGroup (min (Real.exp (L x ^ P.d)) (lastNat : ℝ))
  have hhiNonneg : 0 ≤ hi := by
    dsimp [hi]
    apply le_min_iff.mpr
    constructor
    · exact hhiGroupNonneg
    · apply le_min_iff.mpr
      exact ⟨le_of_lt (Real.exp_pos _), Nat.cast_nonneg _⟩
  have hLoBound : Real.exp (L x ^ P.c) ≤ lo := by
    dsimp [lo]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hHiBound : hi ≤ x := by
    dsimp [hi]
    exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hExpUpper)
  have hIntervalSet := cell_group_interval_set_eq g a h j loGroup hiGroup
    (Real.exp (L x ^ P.c)) (Real.exp (L x ^ P.d)) lo hi hgroup
    hprimeLower hprimeUpper ha hh hhiNonneg rfl rfl
  let S : Finset ℕ := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime
  have hSet : (G.primes g).filter (fun p => cell h (a * p) = j) = S := by
    simpa [S] using hIntervalSet
  have hμ (p : Label G g) :
      (mu G g p.val : ℂ) = (mass G g : ℂ)⁻¹ * (p.val : ℂ)⁻¹ := by
    have hm0 : (mass G g : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hmassPos
    have hpPrime := G.prime g p.val p.property
    have hp0 : (p.val : ℂ) ≠ 0 := by exact_mod_cast hpPrime.ne_zero
    simp [mu, map_div, map_one, map_mul, map_inv]
    ring
  have hqmul (p : ℕ) : q ((a : ZMod r) * (p : ZMod r)) =
      q (a : ZMod r) * q (p : ZMod r) := map_mul q _ _
  let c : ℂ := (mass G g : ℂ)⁻¹ * q (a : ZMod r)
  let f (p : ℕ) : ℂ := q (p : ZMod r) * mellin p 0 / (p : ℂ)
  have hterm (p : Label G g) :
      (mu G g p.val : ℂ) * q (a * p.val) = c * f p.val := by
    rw [hμ p, hqmul p.val]
    have hmell : mellin p.val 0 = 1 := by
      simp [Erdos821.Blueprint.Analytic.mellin]
    dsimp [c, f]
    simp only [hmell, div_eq_mul_inv]
    ring
  have hsum :
      (∑ p : Label G g, if cell h (a * p.val) = j then
          (mu G g p.val : ℂ) * q (a * p.val) else 0) =
        c * ∑ p ∈ S, f p := by
    calc
      _ = ∑ p : Label G g, c * (if cell h (a * p.val) = j then f p.val else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hc : cell h (a * p.val) = j
        · simp only [if_pos hc]
          exact hterm p
        · simp [hc]
      _ = c * ∑ p : Label G g, if cell h (a * p.val) = j then f p.val else 0 := by
        rw [Finset.mul_sum]
      _ = c * ∑ p ∈ G.primes g, if cell h (a * p) = j then f p else 0 := by
        congr 1
        simpa [Label] using (Finset.sum_attach (G.primes g)
          (fun p : ℕ => if cell h (a * p) = j then f p else 0))
      _ = c * ∑ p ∈ (G.primes g).filter (fun p => cell h (a * p) = j), f p := by
        rw [← Finset.sum_filter]
      _ = c * ∑ p ∈ S, f p := by rw [hSet]
  by_cases hlohi : lo ≤ hi
  · have hHarmVal := hHarm lo hi 0 r q hLoBound hlohi (by simpa using hHiBound)
      hrone hrBound hqnot (by simp; positivity)
    have hqNorm : ‖q (a : ZMod r)‖ ≤ 1 := DirichletCharacter.norm_le_one q _
    have hInvNorm : ‖(mass G g : ℂ)⁻¹‖ = (mass G g)⁻¹ := by
      simp [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmassPos]
    have hCoeff : ‖c‖ ≤ P.vmin⁻¹ := by
      dsimp [c]
      rw [norm_mul, hInvNorm]
      calc
        (mass G g)⁻¹ * ‖q (a : ZMod r)‖ ≤ (mass G g)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hqNorm (by positivity)
        _ ≤ P.vmin⁻¹ := by
          simpa using one_div_le_one_div_of_le hvmin hmass
    rw [hsum]
    calc
      ‖c * ∑ p ∈ S, f p‖ = ‖c‖ * ‖∑ p ∈ S, f p‖ := norm_mul _ _
      _ ≤ P.vmin⁻¹ * (Kharm * L x ^ (-D)) :=
        mul_le_mul hCoeff hHarmVal (norm_nonneg _) (by positivity)
      _ = (Kharm / P.vmin) * L x ^ (-D) := by ring
  · have hSempty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hpint := (nat_mem_Icc_ceil_floor lo hi hhiNonneg p).mp (Finset.mem_filter.mp hp).1
      exact (not_le_of_gt (lt_of_not_ge hlohi)) (hpint.1.trans hpint.2)
    rw [hsum, hSempty]
    simp
    positivity

theorem CharacterCellTask_proof : CharacterCellTask := by
  intro H P m qexp D hqexp hD
  have hPc : 0 < P.c := by
    rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩
    linarith
  have hB : 0 < 2 * qexp := by positivity
  have hC : (0 : ℝ) < 1 := by norm_num
  obtain ⟨K0, hK0, hHEvent⟩ := H P.c 1 (2 * qexp) D hPc hC hB hD
  have hvmin : 0 < P.vmin := P.positive.2.2.1
  have hK : 0 < K0 / P.vmin := div_pos hK0 hvmin
  refine ⟨K0 / P.vmin, hK, ?_⟩
  have hLarge : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x :=
    Filter.eventually_atTop.2 ⟨Real.exp 1, fun _ hx => hx⟩
  filter_upwards [hHEvent, hLarge] with x hHarm hxLarge
  have hlogx : 1 ≤ L x := by
    unfold L
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxLarge
  have hdle1 : P.d ≤ 1 := by
    rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩
    linarith
  have hpow : L x ^ P.d ≤ L x := Real.rpow_le_self_of_one_le hlogx hdle1
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxLarge
  have hExpUpper : Real.exp (L x ^ P.d) ≤ x := by
    calc
      Real.exp (L x ^ P.d) ≤ Real.exp (L x) := Real.exp_le_exp.mpr hpow
      _ = x := Real.exp_log hxpos
  intro G hG k hk Q h j χ ψ hQ hwidth hχ hψ hne
  have hactive : ∃ g : Fin G.size, 0 < k g := by
    have hsumPos := hk.1
    by_contra hnone
    have hzero : ∀ g : Fin G.size, k g = 0 := by
      intro g
      have hn : ¬ 0 < k g := fun hkg => hnone ⟨g, hkg⟩
      omega
    have hsum : (∑ g : Fin G.size, k g) = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      exact hzero g
    omega
  obtain ⟨g, hgk⟩ := hactive
  have hgsmall : g ∉ G.small := by
    intro hgs
    have hkzero := (hk.2 g).2 hgs
    omega
  let i0 : Coordinate G k := ⟨g, ⟨0, hgk⟩⟩
  have hmassAll : ∀ g : Fin G.size, 0 < mass G g := by
    intro g
    exact lt_of_lt_of_le hvmin (hG.2.2.1 g).1
  let e := splitCoordinate G k i0
  have hrestMass : ∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
      restWeight i0 y = 1 := restWeight_sum_one i0 hmassAll
  let F : Tuple G k → ℂ := fun z =>
    if cell h (product G k z) = j then
      star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0
  have hsplit :
      expect G k F =
        ∑ xy : Label G g ×
            (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
          (restWeight i0 xy.2 : ℂ) *
            (if cell h (restProduct i0 xy.2 * xy.1.val) = j then
              (mu G g xy.1.val : ℂ) * cellQuotient χ ψ
                (restProduct i0 xy.2 * xy.1.val) else 0) := by
    calc
      expect G k F =
          ∑ z : Tuple G k, (tupleWeight G k z : ℂ) * F z := rfl
      _ = ∑ xy : Label G g ×
              (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
            (tupleWeight G k (e.symm xy) : ℂ) * F (e.symm xy) := by
        exact Fintype.sum_equiv e
          (fun z => (tupleWeight G k z : ℂ) * F z)
          (fun xy => (tupleWeight G k (e.symm xy) : ℂ) * F (e.symm xy))
          (by intro z; simp [e])
      _ = ∑ xy : Label G g ×
              (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
            (restWeight i0 xy.2 : ℂ) *
              (if cell h (restProduct i0 xy.2 * xy.1.val) = j then
                (mu G g xy.1.val : ℂ) *
                  cellQuotient χ ψ (restProduct i0 xy.2 * xy.1.val) else 0) := by
        apply Finset.sum_congr rfl
        intro xy hxy
        change
          (tupleWeight G k ((splitCoordinate G k i0).symm xy) : ℂ) *
            (if cell h (product G k ((splitCoordinate G k i0).symm xy)) = j then
              star (charValue χ (product G k ((splitCoordinate G k i0).symm xy))) *
                charValue ψ (product G k ((splitCoordinate G k i0).symm xy)) else 0) = _
        rw [tupleWeight_split, product_split]
        by_cases hc : cell h (restProduct i0 xy.2 * xy.1.val) = j
        · simp only [if_pos hc]
          rw [← cellQuotient_eval χ ψ (restProduct i0 xy.2 * xy.1.val)]
          push_cast
          ring
        · simp [hc]
  have hsplitOuter :
      (∑ xy : Label G g ×
          (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
        (restWeight i0 xy.2 : ℂ) *
          (if cell h (restProduct i0 xy.2 * xy.1.val) = j then
            (mu G g xy.1.val : ℂ) *
              cellQuotient χ ψ (restProduct i0 xy.2 * xy.1.val) else 0)) =
        ∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
          (restWeight i0 y : ℂ) *
            ∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
              (mu G g p.val : ℂ) *
                cellQuotient χ ψ (restProduct i0 y * p.val) else 0 := by
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mul_sum]
  have hinner (y : ∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1) :
      ‖∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
        (mu G g p.val : ℂ) *
          cellQuotient χ ψ (restProduct i0 y * p.val) else 0‖ ≤
        (K0 / P.vmin) * L x ^ (-D) := by
    exact conditional_cell_harmonic_bound hHarm hK0 hG hgsmall
      (restProduct i0 y) (restProduct_pos i0 y) h hwidth j Q χ ψ hQ hχ hψ hne
      hlogx hExpUpper
  have htermNorm (y : ∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1) :
      ‖(restWeight i0 y : ℂ) *
        (∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
          (mu G g p.val : ℂ) *
            cellQuotient χ ψ (restProduct i0 y * p.val) else 0)‖ ≤
        restWeight i0 y * ((K0 / P.vmin) * L x ^ (-D)) := by
    have hnonneg := restWeight_nonneg i0 y hmassAll
    rw [norm_mul]
    have hnormCast : ‖(restWeight i0 y : ℂ)‖ = restWeight i0 y := by
      simp [Complex.norm_real, abs_of_nonneg hnonneg]
    rw [hnormCast]
    exact mul_le_mul_of_nonneg_left (hinner y) hnonneg
  rw [hsplit, hsplitOuter]
  calc
    ‖∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
        (restWeight i0 y : ℂ) *
          ∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
            (mu G g p.val : ℂ) *
              cellQuotient χ ψ (restProduct i0 y * p.val) else 0‖ ≤
      ∑ y, ‖(restWeight i0 y : ℂ) *
          ∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
            (mu G g p.val : ℂ) *
              cellQuotient χ ψ (restProduct i0 y * p.val) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ y, restWeight i0 y * ((K0 / P.vmin) * L x ^ (-D)) := by
      apply Finset.sum_le_sum
      intro y hy
      exact htermNorm y
    _ = (K0 / P.vmin) * L x ^ (-D) := by
      rw [← Finset.sum_mul, hrestMass]
      simp

end

end Erdos821.P4Cell

end

-- Source module Erdos821.S34.CharacterCellTasks
section
set_option autoImplicit false

open Filter

namespace Erdos821.S34Core

open Blueprint Blueprint.Analytic

/-- §3 ideal-character-cell, with harmonic SW supplied as a hypothesis.
Use the common lcm modulus of two distinct primitive characters, whose
quotient is nonprincipal. Condition on all but one selected big label;
the log cell and the prime group restrict that label to an interval.
Apply HarmonicCharacters, divide by the group mass, and average the other
labels. Precision is absolute and uniform in the cell width/location.
Use no owned blueprint placeholder. -/
def CharacterCellTask : Prop :=
  HarmonicCharacters → ∀ (P : Geometry) (m : ℕ) (qexp D : ℝ),
    0 < qexp → 0 < D → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop,
      ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ∀ (Q : ℕ) (h : ℝ) (j : ℤ) (χ ψ : CharacterIndex Q),
        (Q : ℝ) ≤ L x ^ qexp → 0 < h → χ ∈ primitiveCharacters Q →
        ψ ∈ primitiveCharacters Q → χ ≠ ψ →
        ‖expect G k (fun z => if cell h (product G k z) = j then
          star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤
          K * L x ^ (-D)

end Erdos821.S34Core

end
