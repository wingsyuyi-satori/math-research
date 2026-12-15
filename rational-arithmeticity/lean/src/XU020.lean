module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU014
public import XU016
public import XU017
public import XU018
public import XU019
public import XUCommon
public import XUPNT

@[expose] public section

-- Source module Erdos821.P8.ProxyDenominator
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

def logCellLower (x S : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((logIndex (L x ^ (-S)) n : ℝ) * L x ^ (-S))

def logCellUpper (x S : ℝ) (n : ℕ) : ℝ :=
  Real.exp (((logIndex (L x ^ (-S)) n : ℝ) + 1) * L x ^ (-S))

lemma logCell_eq_endpoints (x S : ℝ) (n : ℕ) :
    logCell x S n = Finset.Ioc ⌊logCellLower x S n⌋₊ ⌊logCellUpper x S n⌋₊ := rfl

lemma logCell_endpoint_relation (x S : ℝ) (n : ℕ) :
    logCellUpper x S n = logCellLower x S n * Real.exp (L x ^ (-S)) := by
  unfold logCellUpper logCellLower
  rw [add_mul, one_mul, Real.exp_add]

lemma logCell_length_lower {x : ℝ} (_hx : 1 < x) (S : ℝ) (n : ℕ) :
    logCellLower x S n * L x ^ (-S) ≤ logCellUpper x S n - logCellLower x S n := by
  rw [logCell_endpoint_relation]
  have he := Real.add_one_le_exp (L x ^ (-S))
  have hy : 0 < logCellLower x S n := Real.exp_pos _
  nlinarith

theorem eventually_logCell_endpoint_bounds (b S : ℝ) (hb : 0 < b) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
      x ^ (b / 4) ≤ (n : ℝ) → (n : ℝ) ≤ x ^ (1 - b / 4) →
      x ^ (b / 8) ≤ logCellLower x S n ∧
        logCellLower x S n ≤ logCellUpper x S n ∧ logCellUpper x S n ≤ x ^ (2 : ℝ) := by
  have hL : ∀ᶠ x : ℝ in atTop, max 1 (8 / b) ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL] with x hx hLx
  intro n hnlo hnhi
  have hx0 : 0 < x := by linarith
  have hn0 : 0 < (n : ℝ) := (Real.rpow_pos_of_pos hx0 (b / 4)).trans_le hnlo
  have hn : 0 < n := by exact_mod_cast hn0
  have hL1 : 1 ≤ L x := (le_max_left _ _).trans hLx
  have hLb : 8 / b ≤ L x := (le_max_right _ _).trans hLx
  have hwidth : L x ^ (-S) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hmem := (mem_logCellAt_iff (L x ^ (-S)) (logIndex (L x ^ (-S)) n) n).mp
    (mem_assigned_logCell (cell_width_pos hx S) hn)
  have hloglo : b / 4 * L x ≤ Real.log n := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 (b / 4)) hnlo
    simpa only [Real.log_rpow hx0, L, mul_comm] using h
  have hloghi : Real.log n ≤ (1 - b / 4) * L x := by
    have h := Real.log_le_log hn0 hnhi
    simpa only [Real.log_rpow hx0, L, mul_comm] using h
  have hbL : 1 ≤ b / 8 * L x := by
    have := (div_le_iff₀ hb).mp hLb
    nlinarith
  constructor
  · rw [logCellLower, Real.rpow_def_of_pos hx0, Real.exp_le_exp]
    simp only [L] at hloglo hbL hwidth hmem ⊢
    nlinarith [hmem.2.2]
  constructor
  · rw [logCellUpper, logCellLower, Real.exp_le_exp]
    nlinarith [cell_width_pos hx S]
  · rw [logCellUpper, Real.rpow_def_of_pos hx0, Real.exp_le_exp]
    simp only [L] at hloghi hwidth hmem hL1 ⊢
    nlinarith [hmem.2.1]

lemma tendsto_W_atTop : Tendsto W atTop atTop :=
  Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)

/-- A weaker logarithmic lower bound is enough for positive cell counts. -/
theorem eventually_sieveProduct_W_lower (hc : ClassicalInputs) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-Real.eulerMascheroniConstant) / (2 * L x) ≤ sieveProduct (W x) := by
  let c := Real.exp (-Real.eulerMascheroniConstant)
  have hcpos : 0 < c := Real.exp_pos _
  have ht := hc.mertens.2.comp tendsto_W_atTop
  have hlower : ∀ᶠ x : ℝ in atTop, c / 2 ≤ Real.log (W x) * sieveProduct (W x) :=
    (ht.eventually (eventually_gt_nhds (by dsimp [c]; linarith [hcpos] : c / 2 < c))).mono
      (fun _ h => h.le)
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hL, hlower] with x hLx hlow
  have hLpos : 0 < L x := zero_lt_one.trans_le hLx
  have hsqrt : Real.sqrt (L x) ≤ L x := Real.sqrt_le_self_iff.mpr (Or.inr hLx)
  have hsieve : 0 ≤ sieveProduct (W x) := (sieveProduct_pos _).le
  have hprod : c / 2 ≤ L x * sieveProduct (W x) := by
    rw [W, Real.log_exp] at hlow
    exact hlow.trans (mul_le_mul_of_nonneg_right hsqrt hsieve)
  apply (div_le_iff₀ (by positivity : 0 < 2 * L x)).mpr
  dsimp only [c] at hprod
  nlinarith

theorem eventually_denominator_main_lower (hc : ClassicalInputs) (b S : ℝ)
    (hb : 0 < b) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
      x ^ (b / 4) ≤ (n : ℝ) → (n : ℝ) ≤ x ^ (1 - b / 4) →
      4 * x ^ (b / 16) ≤
        (logCellUpper x S n - logCellLower x S n) * sieveProduct (W x) := by
  let c := Real.exp (-Real.eulerMascheroniConstant)
  have hcpos : 0 < c := Real.exp_pos _
  have hratio : ∀ᶠ x : ℝ in atTop, L x ^ (S + 1) / x ^ (b / 16) ≤ c / 8 :=
    ((tendsto_log_rpow_div_rpow (S + 1) (b / 16) (by linarith)).eventually
      (eventually_lt_nhds (by positivity : (0 : ℝ) < c / 8))).mono (fun _ h => h.le)
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL, hratio,
    eventually_logCell_endpoint_bounds b S hb hS, eventually_sieveProduct_W_lower hc]
    with x hx hLx hr hcells hsieve
  intro n hnlo hnhi
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L x := zero_lt_one.trans_le hLx
  have hxeta : 0 < x ^ (b / 16) := Real.rpow_pos_of_pos hx0 _
  have hLP : 0 < L x ^ (S + 1) := Real.rpow_pos_of_pos hL0 _
  have hLS : 0 < L x ^ S := Real.rpow_pos_of_pos hL0 _
  have hratio' : 8 * L x ^ (S + 1) ≤ c * x ^ (b / 16) := by
    have := (div_le_div_iff₀ hxeta (by norm_num : (0 : ℝ) < 8)).mp hr
    nlinarith
  have hxpow : x ^ (b / 16) * x ^ (b / 16) = x ^ (b / 8) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hratio_mul := mul_le_mul_of_nonneg_right hratio' hxeta.le
  have hpoly : 4 * x ^ (b / 16) ≤
      x ^ (b / 8) * L x ^ (-S) * (c / (2 * L x)) := by
    have heq : x ^ (b / 8) * L x ^ (-S) * (c / (2 * L x)) =
        x ^ (b / 8) * c / (2 * L x ^ (S + 1)) := by
      rw [Real.rpow_neg hL0.le, Real.rpow_add_one hL0.ne']
      field_simp
    rw [heq]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L x ^ (S + 1))).mpr
    have hmul : 8 * L x ^ (S + 1) * x ^ (b / 16) ≤ c * x ^ (b / 8) := by
      simpa only [mul_assoc, hxpow] using hratio_mul
    nlinarith
  have hY : x ^ (b / 8) ≤ logCellLower x S n := (hcells n hnlo hnhi).1
  have hdelta : 0 < L x ^ (-S) := cell_width_pos hx S
  have hYdelta := mul_le_mul_of_nonneg_right hY hdelta.le
  have hV : c / (2 * L x) ≤ sieveProduct (W x) := hsieve
  have hV0 : 0 ≤ sieveProduct (W x) := (sieveProduct_pos _).le
  calc
    4 * x ^ (b / 16) ≤ x ^ (b / 8) * L x ^ (-S) * (c / (2 * L x)) := hpoly
    _ ≤ logCellLower x S n * L x ^ (-S) * sieveProduct (W x) :=
      mul_le_mul hYdelta hV (by positivity) (by unfold logCellLower; positivity)
    _ ≤ (logCellUpper x S n - logCellLower x S n) * sieveProduct (W x) :=
      mul_le_mul_of_nonneg_right (logCell_length_lower hx S n) hV0

/-- The r=1 residue estimate gives positivity throughout the ambient range. -/
theorem eventually_proxyDenominator_pos (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (b S : ℝ) (hb : 0 < b) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
      x ^ (b / 4) ≤ (n : ℝ) → (n : ℝ) ≤ x ^ (1 - b / 4) →
      0 < proxyDenominator x S n := by
  have hcounts := hresidue hc hs (b / 8) 2 1 1 (b / 16)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hL : ∀ᶠ x : ℝ in atTop, 4 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL, hcounts,
    eventually_logCell_endpoint_bounds b S hb hS,
    eventually_denominator_main_lower hc b S hb hS] with x hx hLx hcount hcells hmain
  intro n hnlo hnhi
  rcases hcells n hnlo hnhi with ⟨hY, hYZ, hZ⟩
  have hq : L x ^ (-1 : ℝ) ≤ (1 / 4 : ℝ) := by
    rw [Real.rpow_neg_one]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hLx
  have herr := hcount (logCellLower x S n) (logCellUpper x S n) 1 0 hY hYZ hZ
    (by norm_num) (by simpa only [Nat.cast_one, Real.rpow_one] using (by linarith : 1 ≤ L x))
    (by simp)
  let M := (logCellUpper x S n - logCellLower x S n) * sieveProduct (W x)
  have herr' : |(proxyDenominator x S n : ℝ) - M| ≤ M * L x ^ (-1 : ℝ) + x ^ (b / 16) := by
    simpa only [proxyDenominator, logCell_eq_endpoints, Nat.mod_one, Nat.totient_one,
      Nat.cast_one, div_one, and_true, M] using herr
  have hmain' : 4 * x ^ (b / 16) ≤ M := hmain n hnlo hnhi
  have hxeta : 0 < x ^ (b / 16) := Real.rpow_pos_of_pos (by linarith) _
  have hM : 0 < M := by linarith
  have hqM := mul_le_mul_of_nonneg_left hq hM.le
  have hN : (0 : ℝ) < proxyDenominator x S n := by
    have hlow := (abs_le.mp herr').1
    linarith
  exact_mod_cast hN

theorem eventually_proxy_bounds_from_residue (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (b kappa S : ℝ) (hb : 0 < b) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (n : ℕ), TestAllowed b kappa I →
      x ^ (b / 4) ≤ (n : ℝ) → (n : ℝ) ≤ x ^ (1 - b / 4) →
      0 < proxyDenominator x S n ∧
      0 ≤ proxyConstant I x S n ∧ proxyConstant I x S n ≤ 1 ∧
      0 ≤ proxy I x S n ∧ proxy I x S n ≤ 1 := by
  filter_upwards [eventually_proxyDenominator_pos hc hs hresidue b S hb hS,
    eventually_proxy_bounds_given_denominator b kappa S hb hS] with x hden hbounds
  intro I n hallowed hnlo hnhi
  have hn := hden n hnlo hnhi
  exact ⟨hn, hbounds I n hallowed hnlo hn⟩

theorem eventually_principal_discrepancy_from_residue (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (b kappa B S : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hS : 2 * B + 3 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (lo hi : ℝ),
      TestAllowed b kappa I → x ^ (b / 4) ≤ lo → lo ≤ hi → hi ≤ x ^ (1 - b / 4) →
      ∀ (probeLo probeHi u : ℝ) (r : ℕ),
        1 ≤ probeLo → probeLo ≤ probeHi → probeHi ≤ x ^ (2 : ℕ) →
        1 ≤ r → (r : ℝ) ≤ L x ^ B → |u| ≤ L x ^ B →
        ‖∑ n ∈ Finset.Icc ⌈probeLo⌉₊ ⌊probeHi⌋₊,
          proxyDifference I x S lo hi n * (1 : DirichletCharacter ℂ r) (n : ZMod r) *
            mellin n u / (n : ℂ)‖ ≤ L x ^ (-B) := by
  have hSpos : 0 < S := by linarith
  filter_upwards [eventually_proxyDenominator_pos hc hs hresidue b S hb hSpos,
    eventually_principal_discrepancy_given_denominator b kappa B S hb hB hS]
    with x hden hprincipal
  intro I lo hi hallowed hlo horder hhi
  apply hprincipal I lo hi hallowed hlo horder
  intro n hnlo hnhi
  exact hden n (hlo.trans hnlo) (hnhi.trans hhi)

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.RoughCharacters
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

lemma natCast_eq_residue {r : ℕ} [NeZero r] (n : ℕ) (a : ZMod r) :
    (n : ZMod r) = a ↔ n % r = a.val % r := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact ZMod.natCast_eq_natCast_iff' n a.val r

lemma rough_character_sum_by_residue (s : Finset ℕ) (y : ℝ) {r : ℕ} [NeZero r]
    (chi : DirichletCharacter ℂ r) :
    (∑ n ∈ s.filter (rough y), chi (n : ZMod r)) =
      ∑ a : ZMod r, chi a *
        (((s.filter (fun n => rough y n ∧ n % r = a.val % r)).card : ℕ) : ℂ) := by
  rw [← Finset.sum_fiberwise (s.filter (rough y)) (fun n => (n : ZMod r))]
  apply Finset.sum_congr rfl
  intro a _
  have hf : (s.filter (rough y)).filter (fun n : ℕ => (n : ZMod r) = a) =
      s.filter (fun n => rough y n ∧ n % r = a.val % r) := by
    ext n
    simp only [Finset.mem_filter, natCast_eq_residue]
    tauto
  calc
    (∑ n ∈ (s.filter (rough y)).filter (fun n : ℕ => (n : ZMod r) = a), chi (n : ZMod r)) =
        ∑ _n ∈ (s.filter (rough y)).filter (fun n : ℕ => (n : ZMod r) = a), chi a := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [(Finset.mem_filter.mp hn).2]
    _ = _ := by simp [hf, mul_comm]

/-- Equal main terms disappear when summed against a nonprincipal character. -/
theorem norm_rough_character_sum_le_residue_error (s : Finset ℕ) (y : ℝ)
    {r : ℕ} [NeZero r] (chi : DirichletCharacter ℂ r) (hchi : chi ≠ 1)
    (main error : ℝ) (herror : 0 ≤ error)
    (hcounts : ∀ a : ZMod r, Nat.Coprime a.val r →
      |(((s.filter (fun n => rough y n ∧ n % r = a.val % r)).card : ℕ) : ℝ) - main| ≤ error) :
    ‖∑ n ∈ s.filter (rough y), chi (n : ZMod r)‖ ≤ (r : ℝ) * error := by
  let counts : ZMod r → ℝ := fun a =>
    ((s.filter (fun n => rough y n ∧ n % r = a.val % r)).card : ℝ)
  have hzero : (∑ a : ZMod r, chi a) = 0 := MulChar.sum_eq_zero_of_ne_one hchi
  have hcenter : (∑ a : ZMod r, chi a * (counts a : ℂ)) =
      ∑ a : ZMod r, chi a * ((counts a - main : ℝ) : ℂ) := by
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]
  rw [rough_character_sum_by_residue]
  change ‖∑ a : ZMod r, chi a * (counts a : ℂ)‖ ≤ _
  rw [hcenter]
  calc
    ‖∑ a : ZMod r, chi a * ((counts a - main : ℝ) : ℂ)‖ ≤
        ∑ a : ZMod r, ‖chi a * ((counts a - main : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod r, error := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : IsUnit a
      · have hcop : Nat.Coprime a.val r := by
          apply (ZMod.isUnit_iff_coprime a.val r).mp
          simpa only [ZMod.natCast_zmod_val] using ha
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        simpa only [one_mul] using mul_le_mul (chi.norm_le_one a) (hcounts a hcop)
          (abs_nonneg _) (by norm_num)
      · rw [chi.map_nonunit ha, zero_mul, norm_zero]
        exact herror
    _ = (r : ℝ) * error := by simp [ZMod.card]

theorem eventually_rough_character_interval_bound (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (b C B A eta : ℝ)
    (hb : 0 < b) (hC : 0 < C) (hB : 0 < B) (hA : 0 < A) (heta : 0 < eta) :
    ∀ᶠ x : ℝ in atTop, ∀ (lo hi : ℝ) (r : ℕ) (chi : DirichletCharacter ℂ r),
      x ^ b ≤ lo → lo ≤ hi → hi ≤ x ^ C →
      1 ≤ r → (r : ℝ) ≤ L x ^ B → chi ≠ 1 →
      ‖∑ n ∈ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (rough (W x)), chi (n : ZMod r)‖ ≤
        (r : ℝ) * ((hi - lo) * sieveProduct (W x) / (Nat.totient r : ℝ) * L x ^ (-A) +
          x ^ eta) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hresidue hc hs b C B A eta hb hC hB hA heta] with x hx hcount
  intro lo hi r chi hlo horder hhi hr hrB hchi
  letI : NeZero r := ⟨by omega⟩
  apply norm_rough_character_sum_le_residue_error _ _ chi hchi
    ((hi - lo) * sieveProduct (W x) / (Nat.totient r : ℝ))
  · have hlength : 0 ≤ hi - lo := sub_nonneg.mpr horder
    have hL : 0 < L x := Real.log_pos hx
    have hV : 0 < sieveProduct (W x) := sieveProduct_pos _
    have hx0 : 0 < x := by linarith
    positivity
  · intro a ha
    exact hcount lo hi r a.val hlo horder hhi hr hrB ha

lemma norm_weighted_sum_le_center (s : Finset ℕ) (c w : ℕ → ℂ) (z : ℂ)
    (E : ℝ) (M : ℕ → ℝ) (hcenter : ‖∑ n ∈ s, c n‖ ≤ E)
    (hc : ∀ n ∈ s, ‖c n‖ ≤ 1) (hw : ∀ n ∈ s, ‖w n - z‖ ≤ M n) :
    ‖∑ n ∈ s, c n * w n‖ ≤ E * ‖z‖ + ∑ n ∈ s, M n := by
  have heq : (∑ n ∈ s, c n * w n) =
      (∑ n ∈ s, c n) * z + ∑ n ∈ s, c n * (w n - z) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, add_sub_cancel]
  have hvariation : ‖∑ n ∈ s, c n * (w n - z)‖ ≤ ∑ n ∈ s, M n := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro n hn
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hc n hn) (hw n hn) (norm_nonneg _) (by norm_num)
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hcenter (norm_nonneg _)) hvariation

/-- Centering within a cell transfers residue-count cancellation to Mellin weights. -/
theorem norm_rough_subcell_mellin_le {x : ℝ} (hx : 1 < x) (S u : ℝ)
    (n : ℕ) (hn : 0 < n) (s : Finset ℕ) (hs : s ⊆ logCell x S n)
    {r : ℕ} (chi : DirichletCharacter ℂ r) (E : ℝ)
    (hcenter : ‖∑ m ∈ s.filter (rough (W x)), chi (m : ZMod r)‖ ≤ E)
    (hsmall : (1 + |u|) * L x ^ (-S) ≤ 1) :
    ‖∑ m ∈ s.filter (rough (W x)), chi (m : ZMod r) * mellin m u / (m : ℂ)‖ ≤
      E / (n : ℝ) + 2 * (1 + |u|) * L x ^ (-S) * (∑ m ∈ s, (m : ℝ)⁻¹) := by
  have ht : s.filter (rough (W x)) ⊆ logCell x S n :=
    (Finset.filter_subset _ _).trans hs
  have hb := norm_weighted_sum_le_center (s.filter (rough (W x)))
    (fun m => chi (m : ZMod r)) (fun m => mellinWeight m u) (mellinWeight n u) E
    (fun m => 2 * (1 + |u|) * L x ^ (-S) / (m : ℝ)) hcenter
    (fun m _ => chi.norm_le_one _) (fun m hm => mellin_cell_variation hx S u hn (ht hm) hsmall)
  rw [norm_mellinWeight (by exact_mod_cast hn : 0 < (n : ℝ)) u] at hb
  have hmass : (∑ m ∈ s.filter (rough (W x)), (m : ℝ)⁻¹) ≤ ∑ m ∈ s, (m : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun m _ _ => by positivity)
  have hcoeff : 0 ≤ 2 * (1 + |u|) * L x ^ (-S) :=
    mul_nonneg (by positivity) (cell_width_pos hx S).le
  have hb' :
      ‖∑ m ∈ s.filter (rough (W x)), chi (m : ZMod r) * mellin m u / (m : ℂ)‖ ≤
        E / (n : ℝ) + 2 * (1 + |u|) * L x ^ (-S) *
          (∑ m ∈ s.filter (rough (W x)), (m : ℝ)⁻¹) := by
    simpa only [div_eq_mul_inv, Finset.mul_sum, mellinWeight, Complex.ofReal_natCast, mul_assoc]
      using hb
  exact hb'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hcoeff))

theorem norm_proxy_subcell_character_mellin_le (I : FactorTest) {x : ℝ} (hx : 1 < x)
    (S u : ℝ) (n : ℕ) (hn : 0 < n) (s : Finset ℕ) (hs : s ⊆ logCell x S n)
    (hden : 0 < proxyDenominator x S n)
    (hsubset : ∀ m ∈ logCell x S n, test I x m ≠ 0 → rough (W x) m)
    {r : ℕ} (chi : DirichletCharacter ℂ r) (E : ℝ)
    (hcenter : ‖∑ m ∈ s.filter (rough (W x)), chi (m : ZMod r)‖ ≤ E)
    (hsmall : (1 + |u|) * L x ^ (-S) ≤ 1) :
    ‖∑ m ∈ s, (proxy I x S m : ℂ) * chi (m : ZMod r) * mellin m u / (m : ℂ)‖ ≤
      E / (n : ℝ) + 2 * (1 + |u|) * L x ^ (-S) * (∑ m ∈ s, (m : ℝ)⁻¹) := by
  have heq : (∑ m ∈ s, (proxy I x S m : ℂ) * chi (m : ZMod r) *
      mellin m u / (m : ℂ)) = (proxyConstant I x S n : ℂ) *
      (∑ m ∈ s.filter (rough (W x)), chi (m : ZMod r) * mellin m u / (m : ℂ)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hr : rough (W x) m
    · simp only [proxy, hr, ite_true,
        proxyConstant_eq_of_mem I hx S (hs hm), mul_assoc, mul_div_assoc]
    · simp only [proxy, hr, ite_false, Complex.ofReal_zero, zero_mul, zero_div]
  have hc : ‖(proxyConstant I x S n : ℂ)‖ ≤ 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (proxyConstant_nonneg I x S n)]
    exact proxyConstant_le_one I x S n hden hsubset
  rw [heq, norm_mul]
  apply (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
  simpa only [one_mul] using norm_rough_subcell_mellin_le hx S u n hn s hs chi E hcenter hsmall

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.CellCounting
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

lemma logIndex_nonneg_shift {delta : ℝ} (hdelta : 0 < delta) (n : ℕ) :
    -1 ≤ logIndex delta n := by
  have hceil : 0 ≤ ⌈Real.log n / delta⌉ :=
    Int.ceil_nonneg (div_nonneg (Real.log_natCast_nonneg n) hdelta.le)
  unfold logIndex
  omega

lemma logIndex_le_probe {x delta : ℝ} (hx : 1 < x) (hdelta : 0 < delta)
    {n : ℕ} (hn : 0 < n) (hhi : (n : ℝ) ≤ x ^ (2 : ℕ)) :
    logIndex delta n ≤ ⌈2 * L x / delta⌉ - 1 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log n ≤ 2 * L x := by
    simpa only [Real.log_pow, Nat.cast_ofNat, L] using Real.log_le_log hn0 hhi
  unfold logIndex
  exact sub_le_sub_right (Int.ceil_mono (div_le_div_of_nonneg_right hlog hdelta.le)) _

theorem interval_logIndex_count_le {x delta : ℝ} (hx : 1 < x) (hdelta : 0 < delta)
    {a z : ℕ} (ha : 0 < a) (hz : (z : ℝ) ≤ x ^ (2 : ℕ)) :
    (((Finset.Icc a z).image (logIndex delta)).card : ℝ) ≤ 2 * L x / delta + 2 := by
  let J : ℤ := ⌈2 * L x / delta⌉
  have hJ : 0 ≤ J := Int.ceil_nonneg (by unfold L; have := (Real.log_pos hx).le; positivity)
  have hsubset : (Finset.Icc a z).image (logIndex delta) ⊆ Finset.Icc (-1) (J - 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
    rcases Finset.mem_Icc.mp hn with ⟨han, hnz⟩
    exact Finset.mem_Icc.mpr ⟨logIndex_nonneg_shift hdelta n,
      logIndex_le_probe hx hdelta (ha.trans_le han) ((by exact_mod_cast hnz : (n : ℝ) ≤ z).trans hz)⟩
  have hcard := Finset.card_le_card hsubset
  have hJ1 : 0 ≤ J + 1 := by omega
  have hceil := Int.ceil_lt_add_one (2 * L x / delta)
  calc
    (((Finset.Icc a z).image (logIndex delta)).card : ℝ) ≤
        ((Finset.Icc (-1 : ℤ) (J - 1)).card : ℝ) := by exact_mod_cast hcard
    _ = (J : ℝ) + 1 := by
      rw [Int.card_Icc]
      have heq : J - 1 + 1 - (-1) = J + 1 := by ring
      rw [heq, ← Int.cast_natCast, Int.toNat_of_nonneg hJ1]
      push_cast
      ring
    _ ≤ 2 * L x / delta + 2 := by change (⌈2 * L x / delta⌉ : ℝ) + 1 ≤ _; linarith

theorem interval_logCell_count_le {x : ℝ} (hx : 1 < x) (hL : 1 ≤ L x) (S : ℝ)
    (hS : 0 < S) {a z : ℕ} (ha : 0 < a) (hz : (z : ℝ) ≤ x ^ (2 : ℕ)) :
    (((Finset.Icc a z).image (logIndex (L x ^ (-S)))).card : ℝ) ≤ 4 * L x ^ (S + 1) := by
  have hL0 : 0 < L x := zero_lt_one.trans_le hL
  have hLP : 1 ≤ L x ^ (S + 1) := Real.one_le_rpow hL (by linarith)
  apply (interval_logIndex_count_le hx (cell_width_pos hx S) ha hz).trans
  have heq : 2 * L x / L x ^ (-S) = 2 * L x ^ (S + 1) := by
    rw [Real.rpow_neg hL0.le, div_inv_eq_mul, Real.rpow_add_one hL0.ne']
    ring
  rw [heq]
  linarith

lemma interval_logIndex_fiber_shape {delta : ℝ} (hdelta : 0 < delta)
    {a z : ℕ} (ha : 0 < a) (j : ℤ) :
    ((Finset.Icc a z).filter (fun m => logIndex delta m = j)) =
      Finset.Icc (max a (⌊Real.exp ((j : ℝ) * delta)⌋₊ + 1))
        (min z ⌊Real.exp (((j : ℝ) + 1) * delta)⌋₊) := by
  have heq : ((Finset.Icc a z).filter (fun m => logIndex delta m = j)) =
      Finset.Icc a z ∩ logCellAt delta j := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · intro hm
      exact ⟨hm.1, interval_logIndex_fiber_subset hdelta ha j (Finset.mem_filter.mpr hm)⟩
    · intro hm
      exact ⟨hm.1, logIndex_eq_of_mem hdelta hm.2⟩
  rw [heq]
  ext m
  simp only [Finset.mem_inter, logCellAt, Finset.mem_Icc, Finset.mem_Ioc, max_le_iff, le_min_iff]
  omega

lemma Icc_eq_real_Ioc {m k : ℕ} (hm : 0 < m) :
    Finset.Icc m k = Finset.Ioc ⌊(m : ℝ) - 1⌋₊ ⌊(k : ℝ)⌋₊ := by
  have hfloor : ⌊(m : ℝ) - 1⌋₊ = m - 1 := by
    have heq : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [heq, Nat.floor_natCast]
  rw [hfloor, Nat.floor_natCast]
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

theorem eventually_integer_lower_endpoint (b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, x ^ (b / 4) ≤ (m : ℝ) →
      x ^ (b / 8) ≤ (m : ℝ) - 1 := by
  have hlarge : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (b / 8) :=
    (tendsto_rpow_atTop (by linarith : 0 < b / 8)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlarge] with x hx hpow
  intro m hm
  have hx0 : 0 < x := by linarith
  have heq : x ^ (b / 4) = x ^ (b / 8) * x ^ (b / 8) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  rw [heq] at hm
  nlinarith

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.NonprincipalProxy
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

lemma sieveProduct_le_one (y : ℝ) : sieveProduct y ≤ 1 := by
  change (∏ p ∈ primesUpTo y, (1 - (p : ℝ)⁻¹)) ≤ 1
  calc
    _ ≤ ∏ _p ∈ primesUpTo y, (1 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp2 := (mem_primesUpTo.mp hp).1.two_le
        have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        have hinv : (p : ℝ)⁻¹ ≤ 1 := by
          simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hp1
        linarith
      · intro p _
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = 1 := by simp

lemma subcell_span_div_le {x : ℝ} (hx : 1 < x) (S : ℝ) (hle : L x ^ (-S) ≤ 1)
    {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hmk : m ≤ k)
    (hsubset : Finset.Icc m k ⊆ logCell x S n) :
    ((k : ℝ) - ((m : ℝ) - 1)) / (n : ℝ) ≤ Real.exp 1 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hm.trans_le hmk
  have hmem := hsubset (Finset.right_mem_Icc.mpr hmk)
  have hlog := (abs_le.mp (abs_log_sub_le_width hx S hn hmem)).2
  have hkexp : (k : ℝ) ≤ Real.exp 1 * (n : ℝ) := by
    have hln : Real.log k ≤ Real.log n + 1 := by linarith
    have he := Real.exp_le_exp.mpr hln
    simpa only [Real.exp_add, Real.exp_log hk0, Real.exp_log hn0, mul_comm] using he
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  apply (div_le_iff₀ hn0).mpr
  linarith

lemma residue_error_div_le {x : ℝ} (hx : 1 < x) (b B A : ℝ) {r n : ℕ}
    (hr : 1 ≤ r) (hrB : (r : ℝ) ≤ L x ^ B) (hn : x ^ (b / 4) ≤ (n : ℝ))
    (span : ℝ) (hspan : 0 ≤ span) (hspanDiv : span / (n : ℝ) ≤ Real.exp 1) :
    ((r : ℝ) * (span * sieveProduct (W x) / (Nat.totient r : ℝ) * L x ^ (-A) +
      x ^ (b / 16))) / (n : ℝ) ≤
      L x ^ B * (Real.exp 1 * L x ^ (-A) + x ^ (-3 * b / 16)) := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L x := Real.log_pos hx
  have hxpow : 0 < x ^ (b / 4) := Real.rpow_pos_of_pos hx0 _
  have hn0 : 0 < (n : ℝ) := hxpow.trans_le hn
  have hphi : (1 : ℝ) ≤ Nat.totient r := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < r))
  have hV0 : 0 ≤ sieveProduct (W x) := (sieveProduct_pos _).le
  have hmain : span * sieveProduct (W x) / (Nat.totient r : ℝ) ≤ span := by
    calc
      _ ≤ span * sieveProduct (W x) := div_le_self (mul_nonneg hspan hV0) hphi
      _ ≤ span := by simpa using mul_le_mul_of_nonneg_left (sieveProduct_le_one _) hspan
  have hmainDiv : (span * sieveProduct (W x) / (Nat.totient r : ℝ)) / (n : ℝ) ≤
      Real.exp 1 := (div_le_div_of_nonneg_right hmain hn0.le).trans hspanDiv
  have habs : x ^ (b / 16) / (n : ℝ) ≤ x ^ (-3 * b / 16) := by
    have h := div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le (b / 16)) hxpow hn
    have heq : x ^ (b / 16) / x ^ (b / 4) = x ^ (-3 * b / 16) := by
      rw [← Real.rpow_sub hx0]
      congr 1
      ring
    exact h.trans_eq heq
  have hpow0 : 0 ≤ L x ^ (-A) := Real.rpow_nonneg hL0.le _
  calc
    _ = (r : ℝ) * ((span * sieveProduct (W x) / (Nat.totient r : ℝ)) / (n : ℝ) *
        L x ^ (-A) + x ^ (b / 16) / (n : ℝ)) := by ring
    _ ≤ (r : ℝ) * (Real.exp 1 * L x ^ (-A) + x ^ (-3 * b / 16)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
      exact add_le_add (mul_le_mul_of_nonneg_right hmainDiv hpow0) habs
    _ ≤ L x ^ B * (Real.exp 1 * L x ^ (-A) + x ^ (-3 * b / 16)) :=
      mul_le_mul_of_nonneg_right hrB (by positivity)

theorem eventually_proxy_subcell_bound (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (b kappa B S A : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hA : 0 < A) (hBS : B < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (n m k r : ℕ)
      (chi : DirichletCharacter ℂ r) (u : ℝ),
      TestAllowed b kappa I → x ^ (b / 4) ≤ (n : ℝ) → (n : ℝ) ≤ x ^ (1 - b / 4) →
      x ^ (b / 4) ≤ (m : ℝ) → m ≤ k → (k : ℝ) ≤ x ^ (2 : ℕ) →
      Finset.Icc m k ⊆ logCell x S n →
      1 ≤ r → (r : ℝ) ≤ L x ^ B → chi ≠ 1 → |u| ≤ L x ^ B →
      ‖∑ v ∈ Finset.Icc m k, (proxy I x S v : ℂ) * chi (v : ZMod r) *
        mellin v u / (v : ℂ)‖ ≤
        L x ^ B * (Real.exp 1 * L x ^ (-A) + x ^ (-3 * b / 16)) +
        2 * (1 + |u|) * L x ^ (-S) * (∑ v ∈ Finset.Icc m k, (v : ℝ)⁻¹) := by
  have hS : 0 < S := hB.trans hBS
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL,
    eventually_integer_lower_endpoint b hb,
    eventually_proxyDenominator_pos hc hs hresidue b S hb hS,
    eventually_test_supported_on_cells b kappa S hb hS,
    eventually_mellin_small_argument B S hB hBS,
    eventually_rough_character_interval_bound hc hs hresidue (b / 8) 2 B A (b / 16)
      (by linarith) (by norm_num) hB hA (by linarith)] with x hx hLx hstart hden hsupport harg hcount
  intro I n m k r chi u hallowed hnlo hnhi hmlo hmk hkhi hcell hr hrB hchi hu
  have hx0 : 0 < x := by linarith
  have hn0 : 0 < n := by exact_mod_cast (Real.rpow_pos_of_pos hx0 (b / 4)).trans_le hnlo
  have hm0 : 0 < m := by exact_mod_cast (Real.rpow_pos_of_pos hx0 (b / 4)).trans_le hmlo
  have hwidth : L x ^ (-S) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLx (by linarith)
  have hspan : 0 ≤ (k : ℝ) - ((m : ℝ) - 1) := by
    have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    linarith
  have hcount' := hcount ((m : ℝ) - 1) (k : ℝ) r chi (hstart m hmlo)
    (by linarith) (by simpa only [Real.rpow_two] using hkhi) hr hrB hchi
  rw [← Icc_eq_real_Ioc hm0] at hcount'
  have hweighted := norm_proxy_subcell_character_mellin_le I hx S u n hn0 (Finset.Icc m k)
    hcell (hden n hnlo hnhi) (hsupport I n hallowed hnlo) chi _ hcount' (harg u hu)
  have herror := residue_error_div_le hx b B A hr hrB hnlo _ hspan
    (subcell_span_div_le hx S hwidth hn0 hm0 hmk hcell)
  exact hweighted.trans (add_le_add herror le_rfl)

theorem eventually_proxy_interval_estimate (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (b kappa B S A : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hA : 0 < A) (hBS : B < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (a z r : ℕ)
      (chi : DirichletCharacter ℂ r) (u : ℝ),
      TestAllowed b kappa I → x ^ (b / 4) ≤ (a : ℝ) → a ≤ z →
      (z : ℝ) ≤ x ^ (1 - b / 4) → 1 ≤ r → (r : ℝ) ≤ L x ^ B → chi ≠ 1 → |u| ≤ L x ^ B →
      ‖∑ v ∈ Finset.Icc a z, (proxy I x S v : ℂ) * chi (v : ZMod r) *
        mellin v u / (v : ℂ)‖ ≤
        4 * L x ^ (S + 1) * L x ^ B * (Real.exp 1 * L x ^ (-A) + x ^ (-3 * b / 16)) +
        2 * (1 + |u|) * L x ^ (-S) * (∑ v ∈ Finset.Icc a z, (v : ℝ)⁻¹) := by
  have hS : 0 < S := hB.trans hBS
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL,
    eventually_proxy_subcell_bound hc hs hresidue b kappa B S A hb hB hA hBS]
    with x hx hLx hcells
  intro I a z r chi u hallowed halo haz hzhi hr hrB hchi hu
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L x := zero_lt_one.trans_le hLx
  have ha : 0 < a := by exact_mod_cast (Real.rpow_pos_of_pos hx0 (b / 4)).trans_le halo
  have hzprobe : (z : ℝ) ≤ x ^ (2 : ℕ) := by
    apply hzhi.trans
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 1 - b / 4 ≤ 2)
  let t := (Finset.Icc a z).image (logIndex (L x ^ (-S)))
  let fiber := fun j => (Finset.Icc a z).filter (fun v => logIndex (L x ^ (-S)) v = j)
  let C := L x ^ B * (Real.exp 1 * L x ^ (-A) + x ^ (-3 * b / 16))
  let M := 2 * (1 + |u|) * L x ^ (-S)
  let f := fun v => (proxy I x S v : ℂ) * chi (v : ZMod r) * mellin v u / (v : ℂ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ j ∈ t, ‖∑ v ∈ fiber j, f v‖ ≤ C + M * (∑ v ∈ fiber j, (v : ℝ)⁻¹) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨n, hn, hnj⟩
    rcases Finset.mem_Icc.mp hn with ⟨han, hnz⟩
    let m := max a (⌊Real.exp ((j : ℝ) * L x ^ (-S))⌋₊ + 1)
    let k := min z ⌊Real.exp (((j : ℝ) + 1) * L x ^ (-S))⌋₊
    have hf : fiber j = Finset.Icc m k := interval_logIndex_fiber_shape (cell_width_pos hx S) ha j
    have hnf : n ∈ fiber j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨han, hnz⟩, hnj⟩
    have hmk : m ≤ k := by rw [hf] at hnf; exact (Finset.mem_Icc.mp hnf).1.trans (Finset.mem_Icc.mp hnf).2
    have hcell : Finset.Icc m k ⊆ logCell x S n := by
      rw [← hf, logCell_eq_index, hnj]
      exact interval_logIndex_fiber_subset (cell_width_pos hx S) ha j
    have hnlo : x ^ (b / 4) ≤ (n : ℝ) := halo.trans (by exact_mod_cast han)
    have hnhi : (n : ℝ) ≤ x ^ (1 - b / 4) := (by exact_mod_cast hnz : (n : ℝ) ≤ z).trans hzhi
    have hmlo : x ^ (b / 4) ≤ (m : ℝ) := halo.trans (by exact_mod_cast (le_max_left a _))
    have hkprobe : (k : ℝ) ≤ x ^ (2 : ℕ) :=
      (by exact_mod_cast (min_le_left z _) : (k : ℝ) ≤ z).trans hzprobe
    have h := hcells I n m k r chi u hallowed hnlo hnhi hmlo hmk hkprobe hcell hr hrB hchi hu
    simpa only [hf, C, M, f] using h
  have hcount : (t.card : ℝ) ≤ 4 * L x ^ (S + 1) := interval_logCell_count_le hx hLx S hS ha hzprobe
  calc
    ‖∑ v ∈ Finset.Icc a z, f v‖ = ‖∑ j ∈ t, ∑ v ∈ fiber j, f v‖ := by
      rw [interval_sum_by_logIndex]
    _ ≤ ∑ j ∈ t, ‖∑ v ∈ fiber j, f v‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ t, (C + M * (∑ v ∈ fiber j, (v : ℝ)⁻¹)) := Finset.sum_le_sum hbound
    _ = (t.card : ℝ) * C + M * (∑ v ∈ Finset.Icc a z, (v : ℝ)⁻¹) := by
      rw [Finset.sum_add_distrib]
      have hconst : (∑ _j ∈ t, C) = (t.card : ℝ) * C := by simp only [Finset.sum_const, nsmul_eq_mul]
      have hmass : (∑ j ∈ t, M * (∑ v ∈ fiber j, (v : ℝ)⁻¹)) =
          M * (∑ v ∈ Finset.Icc a z, (v : ℝ)⁻¹) := by
        rw [← Finset.mul_sum, interval_sum_by_logIndex]
      rw [hconst, hmass]
    _ ≤ 4 * L x ^ (S + 1) * C + M * (∑ v ∈ Finset.Icc a z, (v : ℝ)⁻¹) :=
      add_le_add (mul_le_mul_of_nonneg_right hcount hC) le_rfl
    _ = _ := by dsimp [C, M]; ring

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.ProxyErrorBudget
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

theorem eventually_nonprincipal_error_budget (b B S : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hS : 2 * B + 3 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, |u| ≤ L x ^ B →
      4 * L x ^ (S + 1) * L x ^ B *
          (Real.exp 1 * L x ^ (-(S + 2 * B + 10)) + x ^ (-3 * b / 16)) +
        2 * (1 + |u|) * L x ^ (-S) * (1 + 2 * L x) ≤ L x ^ (-B) / 2 := by
  have ht1 : Tendsto (fun x : ℝ => 4 * Real.exp 1 * L x ^ (-9 : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, L, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9)).comp
      Real.tendsto_log_atTop).const_mul (4 * Real.exp 1)
  have ht2 : Tendsto (fun x : ℝ => 4 * (L x ^ (S + 1 + 2 * B) / x ^ (3 * b / 16)))
      atTop (nhds 0) := by
    simpa using (tendsto_log_rpow_div_rpow (S + 1 + 2 * B) (3 * b / 16) (by linarith)).const_mul 4
  have ht3 : Tendsto (fun x : ℝ => 12 * L x ^ (2 * B + 1 - S)) atTop (nhds 0) := by
    have hneg : 0 < -(2 * B + 1 - S) := by linarith
    simpa only [neg_neg, Function.comp_def, L, mul_zero] using
      ((tendsto_rpow_neg_atTop hneg).comp Real.tendsto_log_atTop).const_mul 12
  let R := fun x : ℝ => 4 * Real.exp 1 * L x ^ (-9 : ℝ) +
    4 * (L x ^ (S + 1 + 2 * B) / x ^ (3 * b / 16)) + 12 * L x ^ (2 * B + 1 - S)
  have hR : Tendsto R atTop (nhds 0) := by simpa only [add_zero] using (ht1.add ht2).add ht3
  have hsmall : ∀ᶠ x : ℝ in atTop, R x ≤ (1 / 2 : ℝ) :=
    (hR.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono (fun _ h => h.le)
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL, hsmall] with x hx hLx hRx
  intro u hu
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L x := zero_lt_one.trans_le hLx
  have hLB : 1 ≤ L x ^ B := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hLx hB.le
  have hvar : 2 * (1 + |u|) * L x ^ (-S) * (1 + 2 * L x) ≤
      12 * L x ^ (B + 1 - S) := by
    calc
      _ ≤ 2 * (2 * L x ^ B) * L x ^ (-S) * (3 * L x) := by gcongr <;> linarith
      _ = _ := by
        rw [show B + 1 - S = B + (-S) + 1 by ring, Real.rpow_add hL0,
          Real.rpow_one, Real.rpow_add hL0]
        ring
  have he1 : L x ^ (S + 1) * L x ^ B * L x ^ (-(S + 2 * B + 10)) =
      L x ^ (-B) * L x ^ (-9 : ℝ) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    ring
  have he2 : L x ^ (S + 1) * L x ^ B = L x ^ (-B) * L x ^ (S + 1 + 2 * B) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    ring
  have he3 : L x ^ (B + 1 - S) = L x ^ (-B) * L x ^ (2 * B + 1 - S) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hxneg : x ^ (-3 * b / 16) = (x ^ (3 * b / 16))⁻¹ := by
    rw [show -3 * b / 16 = -(3 * b / 16) by ring, Real.rpow_neg hx0.le]
  calc
    _ ≤ 4 * L x ^ (S + 1) * L x ^ B *
          (Real.exp 1 * L x ^ (-(S + 2 * B + 10)) + x ^ (-3 * b / 16)) +
        12 * L x ^ (B + 1 - S) := add_le_add le_rfl hvar
    _ = L x ^ (-B) * R x := by
      calc
        _ = 4 * Real.exp 1 * (L x ^ (S + 1) * L x ^ B * L x ^ (-(S + 2 * B + 10))) +
            4 * (L x ^ (S + 1) * L x ^ B) * x ^ (-3 * b / 16) +
            12 * L x ^ (B + 1 - S) := by ring
        _ = _ := by rw [he1, he2, he3, hxneg]; dsimp [R]; rw [div_eq_mul_inv]; ring
    _ ≤ L x ^ (-B) * (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hRx (Real.rpow_nonneg hL0.le _)
    _ = L x ^ (-B) / 2 := by ring

theorem eventually_nonprincipal_proxy_bound (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (b kappa B S : ℝ)
    (hb : 0 < b) (hB : 0 < B) (hS : 2 * B + 3 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : FactorTest) (a z r : ℕ)
      (chi : DirichletCharacter ℂ r) (u : ℝ),
      TestAllowed b kappa I → x ^ (b / 4) ≤ (a : ℝ) → a ≤ z →
      (z : ℝ) ≤ x ^ (1 - b / 4) → 1 ≤ r → (r : ℝ) ≤ L x ^ B → chi ≠ 1 → |u| ≤ L x ^ B →
      ‖∑ v ∈ Finset.Icc a z, (proxy I x S v : ℂ) * chi (v : ZMod r) *
        mellin v u / (v : ℂ)‖ ≤ L x ^ (-B) / 2 := by
  have hA : 0 < S + 2 * B + 10 := by linarith
  have hBS : B < S := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_proxy_interval_estimate hc hs hresidue b kappa B S (S + 2 * B + 10) hb hB hA hBS,
    eventually_nonprincipal_error_budget b B S hb hB hS] with x hx hestimate hbudget
  intro I a z r chi u hallowed halo haz hzhi hr hrB hchi hu
  have hx0 : 0 < x := by linarith
  have ha : 0 < a := by exact_mod_cast (Real.rpow_pos_of_pos hx0 (b / 4)).trans_le halo
  have hzprobe : (z : ℝ) ≤ x ^ (2 : ℕ) := by
    apply hzhi.trans
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 1 - b / 4 ≤ 2)
  have hm := interval_harmonic_mass_le_probe hx ha hzprobe
  have hM : 0 ≤ 2 * (1 + |u|) * L x ^ (-S) :=
    mul_nonneg (by positivity) (cell_width_pos hx S).le
  have h := hestimate I a z r chi u hallowed halo haz hzhi hr hrB hchi hu
  apply (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hM))).trans
  exact hbudget u hu

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.NonprincipalTasks
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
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

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.DiscrepancyAssembly
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

lemma proxy_difference_probe_sum_eq (I : FactorTest) (x S lo hi probeLo probeHi u : ℝ)
    {r : ℕ} (chi : DirichletCharacter ℂ r) (hhi : 0 ≤ hi) :
    (∑ n ∈ Finset.Icc ⌈probeLo⌉₊ ⌊probeHi⌋₊,
      proxyDifference I x S lo hi n * chi (n : ZMod r) * mellin n u / (n : ℂ)) =
    ∑ n ∈ Finset.Icc (max ⌈probeLo⌉₊ ⌈lo⌉₊) (min ⌊probeHi⌋₊ ⌊hi⌋₊),
      ((test I x n - proxy I x S n : ℝ) : ℂ) * chi (n : ZMod r) * mellin n u / (n : ℂ) := by
  calc
    _ = ∑ n ∈ Finset.Icc ⌈probeLo⌉₊ ⌊probeHi⌋₊,
        if lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi then
          ((test I x n - proxy I x S n : ℝ) : ℂ) * chi (n : ZMod r) * mellin n u / (n : ℂ)
        else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      simp only [proxyDifference]
      split_ifs <;> simp
    _ = _ := interval_restrict_sum _ _ lo hi hhi _

lemma stronger_log_saving_le_half {x : ℝ} (hL : 2 ≤ L x) (B : ℝ) :
    L x ^ (-(B + 1)) ≤ L x ^ (-B) / 2 := by
  have hL0 : 0 < L x := by linarith
  have hfactor : L x ^ (-(B + 1)) = L x ^ (-B) * (L x)⁻¹ := by
    rw [show -(B + 1) = -B + (-1 : ℝ) by ring, Real.rpow_add hL0, Real.rpow_neg_one]
  have hinv : (L x)⁻¹ ≤ (1 / 2 : ℝ) := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hL
  rw [hfactor]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hL0.le (-B))

theorem proxyDiscrepancy_from_tasks (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (hactual : ActualTestNonprincipalTask) :
    ProxyDiscrepancy := by
  intro b kappa B hb hk hk50 hB S hS
  have hSpos : 0 < S := by linarith
  have hA : 0 < B + 1 := by linarith
  have hL : ∀ᶠ x : ℝ in atTop, 2 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL,
    eventually_proxy_bounds_from_residue hc hs hresidue b kappa S hb hSpos,
    eventually_principal_discrepancy_from_residue hc hs hresidue b kappa B S hb hB hS,
    eventually_nonprincipal_proxy_bound hc hs hresidue b kappa B S hb hB hS,
    hactual hc b kappa B (B + 1) hb hk hk50 hB hA]
    with x hx hLx hbounds hprincipal hproxy htest
  intro I lo hi hallowed hlo horder hhi
  constructor
  · intro probeLo probeHi u r chi hpLo hpOrder hpHi hr hrB hu
    by_cases hchi : chi = 1
    · rw [hchi]
      exact hprincipal I lo hi hallowed hlo horder hhi probeLo probeHi u r
        hpLo hpOrder hpHi hr hrB hu
    have hx0 : 0 < x := by linarith
    have hxpow : 0 < x ^ (b / 4) := Real.rpow_pos_of_pos hx0 _
    have hlo0 : 0 < lo := hxpow.trans_le hlo
    have hhi0 : 0 ≤ hi := (hlo0.trans_le horder).le
    rw [proxy_difference_probe_sum_eq I x S lo hi probeLo probeHi u chi hhi0]
    let a := max ⌈probeLo⌉₊ ⌈lo⌉₊
    let z := min ⌊probeHi⌋₊ ⌊hi⌋₊
    change ‖∑ n ∈ Finset.Icc a z, ((test I x n - proxy I x S n : ℝ) : ℂ) *
      chi (n : ZMod r) * mellin n u / (n : ℂ)‖ ≤ L x ^ (-B)
    by_cases haz : a ≤ z
    · have halo : x ^ (b / 4) ≤ (a : ℝ) :=
        hlo.trans ((Nat.le_ceil lo).trans (by exact_mod_cast (le_max_right ⌈probeLo⌉₊ ⌈lo⌉₊)))
      have hzhi : (z : ℝ) ≤ x ^ (1 - b / 4) :=
        ((Nat.le_floor_iff hhi0).mp (min_le_right ⌊probeHi⌋₊ ⌊hi⌋₊)).trans hhi
      have haz' : (a : ℝ) ≤ z := by exact_mod_cast haz
      have hzprobe : (z : ℝ) ≤ x ^ (2 : ℕ) := by
        apply hzhi.trans
        simpa only [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 1 - b / 4 ≤ 2)
      have hactual' := htest I (a : ℝ) (z : ℝ) u r chi hallowed halo haz' hzprobe hr hrB hchi hu
      simp only [Nat.ceil_natCast, Nat.floor_natCast] at hactual'
      have hactualHalf := hactual'.trans (stronger_log_saving_le_half hLx B)
      have hproxyHalf := hproxy I a z r chi u hallowed halo haz hzhi hr hrB hchi hu
      have heq : (∑ n ∈ Finset.Icc a z, ((test I x n - proxy I x S n : ℝ) : ℂ) *
          chi (n : ZMod r) * mellin n u / (n : ℂ)) =
          (∑ n ∈ Finset.Icc a z, (test I x n : ℂ) * chi (n : ZMod r) * mellin n u / (n : ℂ)) -
          (∑ n ∈ Finset.Icc a z, (proxy I x S n : ℂ) * chi (n : ZMod r) * mellin n u / (n : ℂ)) := by
        simp only [Complex.ofReal_sub, sub_mul, sub_div, Finset.sum_sub_distrib]
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge haz), Finset.sum_empty, norm_zero]
      exact Real.rpow_nonneg (Real.log_pos hx).le _
  · intro n hnlo hnhi
    have h := hbounds I n hallowed (hlo.trans hnlo) (hnhi.trans hhi)
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.ActualCancellation
section
noncomputable section

namespace Erdos821.P8Core
open Blueprint

example : ActualTestNonprincipalTask = P8Np.ActualTestNonprincipalTask := rfl

/-- Bridge the delivered cancellation task to the lead's fixed task definition. -/
theorem actualTestNonprincipalTask_proof : ActualTestNonprincipalTask :=
  P8Np.ActualTestNonprincipalTask_proof

/-- Actual-test cancellation is discharged; only the residue sieve task remains. -/
theorem proxyDiscrepancy_from_residue (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) : ProxyDiscrepancy :=
  proxyDiscrepancy_from_tasks hc hs hresidue actualTestNonprincipalTask_proof

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.SharpDenominator
section
noncomputable section
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

/-- The absolute sieve error is negligible relative to every ambient cell main term. -/
theorem eventually_proxyDenominator_relative_lower (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (b S eps : ℝ)
    (hb : 0 < b) (hS : 0 < S) (heps : 0 < eps) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
      x ^ (b / 4) ≤ (n : ℝ) → (n : ℝ) ≤ x ^ (1 - b / 4) →
      (1 - eps) * (logCellUpper x S n - logCellLower x S n) * sieveProduct (W x) ≤
        (proxyDenominator x S n : ℝ) := by
  have hcounts := hresidue hc hs (b / 8) 2 1 1 (b / 32)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hq : ∀ᶠ x : ℝ in atTop, L x ^ (-1 : ℝ) ≤ eps / 2 :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
      Real.tendsto_log_atTop).eventually
        (eventually_lt_nhds (by linarith : (0 : ℝ) < eps / 2))).mono (fun _ h => h.le)
  have hpower : ∀ᶠ x : ℝ in atTop, x ^ (-(b / 32)) ≤ 2 * eps :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < b / 32)).eventually
      (eventually_lt_nhds (by linarith : (0 : ℝ) < 2 * eps))).mono (fun _ h => h.le)
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL, hcounts, hq, hpower,
    eventually_logCell_endpoint_bounds b S hb hS,
    eventually_denominator_main_lower hc b S hb hS]
    with x hx hLx hcount hqx hpx hcells hmain
  intro n hnlo hnhi
  rcases hcells n hnlo hnhi with ⟨hY, hYZ, hZ⟩
  have hx0 : 0 < x := by linarith
  have herr := hcount (logCellLower x S n) (logCellUpper x S n) 1 0 hY hYZ hZ
    (by norm_num) (by simpa only [Nat.cast_one, Real.rpow_one] using hLx) (by simp)
  let M := (logCellUpper x S n - logCellLower x S n) * sieveProduct (W x)
  have herr' : |(proxyDenominator x S n : ℝ) - M| ≤
      M * L x ^ (-1 : ℝ) + x ^ (b / 32) := by
    simpa only [proxyDenominator, logCell_eq_endpoints, Nat.mod_one, Nat.totient_one,
      Nat.cast_one, div_one, and_true, M] using herr
  have hmain' : 4 * x ^ (b / 16) ≤ M := hmain n hnlo hnhi
  have hp16 : 0 < x ^ (b / 16) := Real.rpow_pos_of_pos hx0 _
  have hM : 0 < M := by linarith
  have hpower_eq : x ^ (-(b / 32)) * x ^ (b / 16) = x ^ (b / 32) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hsmall : x ^ (b / 32) ≤ 2 * eps * x ^ (b / 16) := by
    simpa only [hpower_eq] using mul_le_mul_of_nonneg_right hpx hp16.le
  have habsolute : x ^ (b / 32) ≤ eps / 2 * M := by
    have := mul_le_mul_of_nonneg_left hmain' (by linarith : 0 ≤ eps / 2)
    nlinarith
  have hrelative := mul_le_mul_of_nonneg_left hqx hM.le
  have hlower := (abs_le.mp herr').1
  change (1 - eps) * (logCellUpper x S n - logCellLower x S n) *
    sieveProduct (W x) ≤ _
  change -(M * L x ^ (-1 : ℝ) + x ^ (b / 32)) ≤
    (proxyDenominator x S n : ℝ) - M at hlower
  dsimp only [M] at hrelative habsolute hlower
  nlinarith

/-- A sharp denominator lower bound in the normalization used by density cell counts. -/
theorem eventually_proxyDenominator_sharp_lower (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (b S eps : ℝ)
    (hb : 0 < b) (hS : 0 < S) (heps : 0 < eps) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
      x ^ (b / 4) ≤ (n : ℝ) → (n : ℝ) ≤ x ^ (1 - b / 4) →
      (1 - eps) * L x ^ (-S) * logCellLower x S n * sieveProduct (W x) ≤
        (proxyDenominator x S n : ℝ) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_proxyDenominator_relative_lower hc hs hresidue b S eps hb hS heps]
    with x hx hlower
  intro n hnlo hnhi
  by_cases heps1 : eps ≤ 1
  · have hlength := mul_le_mul_of_nonneg_right
      (logCell_length_lower hx S n) (sieveProduct_pos (W x)).le
    have hscaled := mul_le_mul_of_nonneg_left hlength (by linarith : 0 ≤ 1 - eps)
    calc
      (1 - eps) * L x ^ (-S) * logCellLower x S n * sieveProduct (W x) =
          (1 - eps) * (logCellLower x S n * L x ^ (-S) * sieveProduct (W x)) := by ring
      _ ≤ (1 - eps) * ((logCellUpper x S n - logCellLower x S n) *
          sieveProduct (W x)) := hscaled
      _ = (1 - eps) * (logCellUpper x S n - logCellLower x S n) *
          sieveProduct (W x) := by ring
      _ ≤ (proxyDenominator x S n : ℝ) := hlower n hnlo hnhi
  · have hdelta := (cell_width_pos hx S).le
    have hY := (Real.exp_pos ((logIndex (L x ^ (-S)) n : ℝ) * L x ^ (-S))).le
    have hV := (sieveProduct_pos (W x)).le
    have hnonpos : (1 - eps) * L x ^ (-S) * logCellLower x S n *
        sieveProduct (W x) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hdelta) hY) hV
    exact hnonpos.trans (Nat.cast_nonneg _)

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.PrimeDensity
section
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

lemma primesUpTo_mono {Y Z : ℝ} (hYZ : Y ≤ Z) : primesUpTo Y ⊆ primesUpTo Z := by
  intro p hp
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hYZ)⟩, hp.2⟩

lemma prime_Ioc_eq_sdiff (Y Z : ℝ) :
    (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime = primesUpTo Z \ primesUpTo Y := by
  ext p
  by_cases hp : p.Prime
  · have hp1 := hp.one_lt
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc,
      Finset.mem_Ioc, hp, and_true]
    omega
  · simp [primesUpTo, hp]

lemma prime_Ioc_card (Y Z : ℝ) (hYZ : Y ≤ Z) :
    (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) =
      ((primesUpTo Z).card : ℝ) - ((primesUpTo Y).card : ℝ) := by
  have hcard := Finset.card_sdiff_add_card_eq_card (primesUpTo_mono hYZ)
  rw [← prime_Ioc_eq_sdiff] at hcard
  have hcast : (((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime).card : ℝ) +
      ((primesUpTo Y).card : ℝ) = ((primesUpTo Z).card : ℝ) := by exact_mod_cast hcard
  linarith

lemma inv_log_intervalIntegrable {Y Z : ℝ} (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume Y Z := by
  have hcont : ContinuousOn Real.log (Set.Icc Y Z) :=
    Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : t ≠ 0))
  exact (hcont.inv₀ (fun t ht => (Real.log_pos (by linarith [ht.1])).ne')).intervalIntegrable_of_Icc hYZ

lemma li_sub_le {Y Z : ℝ} (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    li Z - li Y ≤ (Z - Y) / Real.log Y := by
  have hintYZ := inv_log_intervalIntegrable hY hYZ
  have hint2Y := inv_log_intervalIntegrable (by norm_num : (2 : ℝ) ≤ 2) hY
  have hint2Z := inv_log_intervalIntegrable (by norm_num : (2 : ℝ) ≤ 2) (hY.trans hYZ)
  rw [li, li, intervalIntegral.integral_interval_sub_left hint2Z hint2Y]
  calc
    (∫ t : ℝ in Y..Z, (Real.log t)⁻¹) ≤ ∫ _t : ℝ in Y..Z, (Real.log Y)⁻¹ := by
      apply intervalIntegral.integral_mono_on hYZ hintYZ (intervalIntegrable_const)
      intro t ht
      exact inv_anti₀ (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith : 0 < Y) ht.1)
    _ = (Z - Y) / Real.log Y := by
      rw [intervalIntegral.integral_const]
      simp [div_eq_mul_inv]

lemma logCell_length_upper {x : ℝ} (hx : 1 < x) (S : ℝ) (n : ℕ)
    (hdelta : L x ^ (-S) ≤ 1) :
    logCellUpper x S n - logCellLower x S n ≤ 2 * L x ^ (-S) * logCellLower x S n := by
  have hdelta0 := cell_width_pos hx S
  have hexp := Real.abs_exp_sub_one_le (show |L x ^ (-S)| ≤ 1 by rwa [abs_of_pos hdelta0])
  rw [abs_of_pos hdelta0] at hexp
  have hexp' : Real.exp (L x ^ (-S)) - 1 ≤ 2 * L x ^ (-S) := (le_abs_self _).trans hexp
  have hY : 0 ≤ logCellLower x S n := by unfold logCellLower; positivity
  have hmul := mul_le_mul_of_nonneg_left hexp' hY
  rw [logCell_endpoint_relation]
  nlinarith

/-- Ordinary PNT endpoint errors give an absolute cell bound independent of the mesh exponent. -/
theorem eventually_prime_logCell_upper (hc : ClassicalInputs) (S : ℝ) (hS : 0 < S) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
      x ^ ((1 : ℝ) / 4) ≤ (n : ℝ) → (n : ℝ) ≤ x ^ ((3 : ℝ) / 4) →
      (((logCell x S n).filter Nat.Prime).card : ℝ) ≤
        17 * L x ^ (-S) * logCellLower x S n / L x := by
  obtain ⟨K, hK, hprog⟩ := hc.progressions (S + 2) 1 (by linarith) (by norm_num)
  obtain ⟨y0, hy0⟩ := eventually_atTop.mp hprog
  let c : ℝ := (1 / 8 : ℝ) ^ (-(S + 2))
  let E : ℝ := 4 * K * c
  have hsmall : ∀ᶠ x : ℝ in atTop, E * L x ^ (-1 : ℝ) ≤ 1 :=
    ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
      Real.tendsto_log_atTop).const_mul E).eventually
      (eventually_lt_nhds (by simp : E * (0 : ℝ) < 1))).mono (fun _ h => h.le)
  have hL : ∀ᶠ x : ℝ in atTop, 8 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hlarge : ∀ᶠ x : ℝ in atTop, max 2 y0 ≤ x ^ ((1 : ℝ) / 8) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually (eventually_ge_atTop _)
  have hcells := eventually_logCell_endpoint_bounds 1 S (by norm_num) hS
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL, hlarge, hsmall, hcells]
    with x hx hLx hlargeX hsmallX hcellsX
  intro n hnlo hnhi
  rcases hcellsX n hnlo (by convert hnhi using 1; norm_num) with ⟨hY, hYZ, _hZ⟩
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L x := by linarith
  have hY2 : 2 ≤ logCellLower x S n := (le_max_left _ _).trans (hlargeX.trans hY)
  have hYthreshold : y0 ≤ logCellLower x S n := (le_max_right _ _).trans (hlargeX.trans hY)
  have hY0 : 0 < logCellLower x S n := by linarith
  have hZ0 : 0 < logCellUpper x S n := hY0.trans_le hYZ
  have hlogY : L x / 8 ≤ Real.log (logCellLower x S n) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 ((1 : ℝ) / 8)) hY
    rw [Real.log_rpow hx0] at h
    dsimp only [L]
    linarith
  have hlogZ : L x / 8 ≤ Real.log (logCellUpper x S n) :=
    hlogY.trans (Real.log_le_log hY0 hYZ)
  have hlogY1 : 1 ≤ Real.log (logCellLower x S n) := by linarith
  have hlogZ1 : 1 ≤ Real.log (logCellUpper x S n) := by linarith
  have hdelta : L x ^ (-S) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hlength := logCell_length_upper hx S n hdelta
  have hZthree : logCellUpper x S n ≤ 3 * logCellLower x S n := by
    have := mul_le_mul_of_nonneg_right hdelta hY0.le
    nlinarith
  have hpower : ∀ t : ℝ, L x / 8 ≤ Real.log t →
      Real.log t ^ (-(S + 2)) ≤ L x ^ (-(S + 2)) * c := by
    intro t ht
    calc
      Real.log t ^ (-(S + 2)) ≤ (L x / 8) ^ (-(S + 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)
      _ = L x ^ (-(S + 2)) * c := by
        rw [show L x / 8 = L x * (1 / 8) by ring, Real.mul_rpow hL0.le (by norm_num)]
  have hcountY := hy0 (logCellLower x S n) hYthreshold 1 0 (by norm_num)
    (by simpa only [Nat.cast_one, Real.rpow_one] using hlogY1) (by simp)
  have hcountZ := hy0 (logCellUpper x S n) (hYthreshold.trans hYZ) 1 0 (by norm_num)
    (by simpa only [Nat.cast_one, Real.rpow_one] using hlogZ1) (by simp)
  simp only [Nat.mod_one, Nat.totient_one, Nat.cast_one, div_one, eq_self,
    Finset.filter_true] at hcountY hcountZ
  have herror : K * logCellLower x S n * Real.log (logCellLower x S n) ^ (-(S + 2)) +
      K * logCellUpper x S n * Real.log (logCellUpper x S n) ^ (-(S + 2)) ≤
        E * logCellLower x S n * L x ^ (-(S + 2)) := by
    calc
      _ ≤ K * logCellLower x S n * (L x ^ (-(S + 2)) * c) +
          K * logCellUpper x S n * (L x ^ (-(S + 2)) * c) := by
        gcongr
        · exact hpower _ hlogY
        · exact hpower _ hlogZ
      _ ≤ K * logCellLower x S n * (L x ^ (-(S + 2)) * c) +
          K * (3 * logCellLower x S n) * (L x ^ (-(S + 2)) * c) := by
        gcongr
      _ = E * logCellLower x S n * L x ^ (-(S + 2)) := by dsimp [E]; ring
  have hfactor : L x ^ (-(S + 2)) = L x ^ (-S) / L x * L x ^ (-1 : ℝ) := by
    rw [← Real.rpow_sub_one hL0.ne', ← Real.rpow_add hL0]
    congr 1
    ring
  have herrorSmall : E * logCellLower x S n * L x ^ (-(S + 2)) ≤
      L x ^ (-S) * logCellLower x S n / L x := by
    calc
      _ = (L x ^ (-S) * logCellLower x S n / L x) * (E * L x ^ (-1 : ℝ)) := by
        rw [hfactor]
        ring
      _ ≤ (L x ^ (-S) * logCellLower x S n / L x) * 1 := by gcongr
      _ = _ := mul_one _
  have hli : li (logCellUpper x S n) - li (logCellLower x S n) ≤
      16 * L x ^ (-S) * logCellLower x S n / L x := by
    calc
      _ ≤ (logCellUpper x S n - logCellLower x S n) / Real.log (logCellLower x S n) :=
        li_sub_le hY2 hYZ
      _ ≤ (2 * L x ^ (-S) * logCellLower x S n) / (L x / 8) := by
        exact div_le_div₀ (by positivity) hlength (by positivity) hlogY
      _ = _ := by field_simp; ring
  rw [logCell_eq_endpoints, prime_Ioc_card _ _ hYZ]
  rw [show 17 * L x ^ (-S) * logCellLower x S n / L x =
    16 * L x ^ (-S) * logCellLower x S n / L x +
      L x ^ (-S) * logCellLower x S n / L x by ring]
  have hupper := (abs_le.mp hcountZ).2
  have hlower := (abs_le.mp hcountY).1
  linarith [herror.trans herrorSmall]

/-- The prime part of ProxyDensities, with one constant for every allowed kappa and S. -/
theorem prime_proxy_density_from_residue (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) :
    ∃ K : ℝ, 0 < K ∧ ∀ kappa S : ℝ, 0 < kappa → kappa < 1 / 50 → 0 < S →
      ∀ᶠ x : ℝ in atTop, ∀ m : ℕ,
        x ^ (1 / 2 - 2 * kappa) ≤ (m : ℝ) → (m : ℝ) ≤ x ^ (1 / 2 + 2 * kappa) →
        proxyConstant .prime x S m ≤ K / (L x * sieveProduct (W x)) := by
  refine ⟨34, by norm_num, ?_⟩
  intro kappa S hkappa hkappaMax hS
  have hden := eventually_proxyDenominator_sharp_lower hc hs hresidue 1 S (1 / 2)
    (by norm_num) hS (by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hden,
    eventually_prime_logCell_upper hc S hS] with x hx hdenX hprime
  intro m hmlo hmhi
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L x := Real.log_pos hx
  have hmlo' : x ^ ((1 : ℝ) / 4) ≤ (m : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)).trans hmlo
  have hmhi' : (m : ℝ) ≤ x ^ ((3 : ℝ) / 4) :=
    hmhi.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  have hdenM := hdenX m hmlo' (by convert hmhi' using 1; norm_num)
  norm_num at hdenM
  have hprimeM := hprime m hmlo' hmhi'
  have hV0 := sieveProduct_pos (W x)
  have hY0 : 0 < logCellLower x S m := by unfold logCellLower; positivity
  have hdelta0 := cell_width_pos hx S
  have hD0 : 0 < (proxyDenominator x S m : ℝ) :=
    lt_of_lt_of_le (by positivity) hdenM
  have hnum : (∑ p ∈ logCell x S m, test .prime x p) =
      (((logCell x S m).filter Nat.Prime).card : ℝ) := by
    simp [test, Finset.sum_boole]
  rw [proxyConstant, hnum]
  apply (div_le_div_iff₀ hD0 (by positivity : 0 < L x * sieveProduct (W x))).mpr
  have hscaled := mul_le_mul_of_nonneg_right hprimeM (by positivity : 0 ≤ L x * sieveProduct (W x))
  have hcancel : (17 * L x ^ (-S) * logCellLower x S m / L x) *
      (L x * sieveProduct (W x)) = 17 * L x ^ (-S) * logCellLower x S m *
        sieveProduct (W x) := by field_simp
  rw [hcancel] at hscaled
  nlinarith

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.CofactorGeometry
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

def cellExponent (x S : ℝ) (m : ℕ) : ℝ := Real.log (logCellLower x S m) / L x

lemma rpow_cellExponent {x : ℝ} (hx : 1 < x) (S : ℝ) (m : ℕ) :
    x ^ cellExponent x S m = logCellLower x S m := by
  have hL0 : 0 < L x := Real.log_pos hx
  have hY0 : 0 < logCellLower x S m := Real.exp_pos _
  have heq : Real.log x * cellExponent x S m = Real.log (logCellLower x S m) := by
    unfold cellExponent
    change L x * (Real.log (logCellLower x S m) / L x) = _
    field_simp
  rw [Real.rpow_def_of_pos (by linarith : 0 < x), heq, Real.exp_log hY0]

lemma logCellLower_log_error {x : ℝ} (hx : 1 < x) (S : ℝ) {m : ℕ} (hm : 0 < m) :
    0 ≤ Real.log m - Real.log (logCellLower x S m) ∧
      Real.log m - Real.log (logCellLower x S m) ≤ L x ^ (-S) := by
  have hmem := (mem_logCellAt_iff _ _ m).mp (mem_assigned_logCell (cell_width_pos hx S) hm)
  unfold logCellLower
  rw [Real.log_exp]
  constructor <;> nlinarith [hmem.2.1, hmem.2.2]

lemma cellExponent_bounds {x : ℝ} (hx : 1 < x) (S : ℝ) {m : ℕ} (hm : 0 < m) :
    cellExponent x S m ≤ Real.log m / L x ∧
      Real.log m / L x ≤ cellExponent x S m + L x ^ (-S) / L x := by
  have hL0 : 0 < L x := Real.log_pos hx
  rcases logCellLower_log_error hx S hm with ⟨hlo, hhi⟩
  have hlow := div_le_div_of_nonneg_right (sub_nonneg.mp hlo) hL0.le
  have hhigh := div_le_div_of_nonneg_right hhi hL0.le
  rw [sub_div] at hhigh
  exact ⟨hlow, by dsimp [cellExponent]; linarith⟩

lemma cofactor_pos {m n u : ℕ} (hfactor : m * n = 2 * u + 1) : 0 < m ∧ 0 < n := by
  constructor
  · by_contra hm
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hfactor
    omega
  · by_contra hn
    have hn0 : n = 0 := by omega
    rw [hn0, mul_zero] at hfactor
    omega

lemma cofactor_log_bounds {x : ℝ} (hx : 1 ≤ x) {m n u : ℕ}
    (hfactor : m * n = 2 * u + 1) (hulo : x ≤ (u : ℝ)) (huhi : (u : ℝ) ≤ 2 * x) :
    L x ≤ Real.log m + Real.log n ∧
      Real.log m + Real.log n ≤ L x + Real.log 5 := by
  have hx0 : 0 < x := by linarith
  rcases cofactor_pos hfactor with ⟨hm, hn⟩
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmul : (m : ℝ) * (n : ℝ) = 2 * (u : ℝ) + 1 := by exact_mod_cast hfactor
  have hlow := Real.log_le_log hx0 (show x ≤ (m : ℝ) * (n : ℝ) by linarith)
  have hhigh := Real.log_le_log (mul_pos hm0 hn0)
    (show (m : ℝ) * (n : ℝ) ≤ 5 * x by linarith)
  rw [Real.log_mul hm0.ne' hn0.ne'] at hlow hhigh
  rw [Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) hx0.ne'] at hhigh
  exact ⟨hlow, by dsimp [L]; linarith⟩

lemma cofactor_scaled_log_bounds {x : ℝ} (hx : 1 < x) {m n u : ℕ}
    (hfactor : m * n = 2 * u + 1) (hulo : x ≤ (u : ℝ)) (huhi : (u : ℝ) ≤ 2 * x) :
    1 - Real.log n / L x ≤ Real.log m / L x ∧
      Real.log m / L x ≤ 1 - Real.log n / L x + Real.log 5 / L x := by
  have hL0 : 0 < L x := Real.log_pos hx
  rcases cofactor_log_bounds hx.le hfactor hulo huhi with ⟨hlow, hhigh⟩
  have hlo := div_le_div_of_nonneg_right hlow hL0.le
  have hhi := div_le_div_of_nonneg_right hhigh hL0.le
  rw [add_div, div_self hL0.ne'] at hlo
  rw [add_div, add_div, div_self hL0.ne'] at hhi
  exact ⟨by linarith, by linarith⟩

/-- The cell cofactor exponent differs from the complementary exponent by O(1/log x). -/
lemma cofactor_cellExponent_near {x : ℝ} (hx : 1 < x) (S : ℝ)
    (hdelta : L x ^ (-S) ≤ 1) {m n u : ℕ}
    (hfactor : m * n = 2 * u + 1) (hulo : x ≤ (u : ℝ)) (huhi : (u : ℝ) ≤ 2 * x) :
    |cellExponent x S m - (1 - Real.log n / L x)| ≤ (Real.log 5 + 1) / L x := by
  have hL0 : 0 < L x := Real.log_pos hx
  have hlog5 : 0 ≤ Real.log 5 := (Real.log_pos (by norm_num : (1 : ℝ) < 5)).le
  have hlog5div : 0 ≤ Real.log 5 / L x := div_nonneg hlog5 hL0.le
  have hdeltaDiv := div_le_div_of_nonneg_right hdelta hL0.le
  rcases cellExponent_bounds hx S (cofactor_pos hfactor).1 with ⟨hcellLo, hcellHi⟩
  rcases cofactor_scaled_log_bounds hx hfactor hulo huhi with ⟨hlo, hhi⟩
  rw [add_div]
  exact abs_le.mpr ⟨by linarith, by linarith [one_div_pos.mpr hL0]⟩

/-- The source's cofactor hypotheses put every cell in the compact density and sieve ranges. -/
theorem eventually_cofactor_geometry (b kappa S gamma gamma' : ℝ)
    (hb : 0 < b) (hkappa : 0 < kappa) (hS : 0 < S)
    (hbgamma : b ≤ gamma) (horder : gamma < gamma') (hhi : gamma' ≤ 1 / 2 - kappa) :
    ∀ᶠ x : ℝ in atTop, ∀ m n u : ℕ,
      m * n = 2 * u + 1 → x ≤ (u : ℝ) → (u : ℝ) ≤ 2 * x →
      gamma < Real.log n / L x → Real.log n / L x ≤ gamma' →
      x ^ (b / 4) ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ (1 - b / 4) ∧
      gamma + kappa ≤ cellExponent x S m ∧ cellExponent x S m ≤ 2 ∧
      |cellExponent x S m - (1 - Real.log n / L x)| ≤ (Real.log 5 + 1) / L x := by
  have ht : Tendsto (fun x : ℝ => (L x)⁻¹) atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hinv : ∀ᶠ x : ℝ in atTop, 1 / L x ≤ kappa := by
    simpa only [one_div] using
      (ht.eventually (eventually_lt_nhds hkappa)).mono (fun _ h => h.le)
  have hlog5 : ∀ᶠ x : ℝ in atTop, Real.log 5 / L x ≤ min 1 (b / 2) := by
    have hsmall := (ht.const_mul (Real.log 5)).eventually
      (eventually_lt_nhds (show Real.log 5 * 0 < min 1 (b / 2) by simp; positivity))
    simpa only [div_eq_mul_inv] using hsmall.mono (fun _ h => h.le)
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL, hinv, hlog5] with x hx hLx hinvX hlog5X
  intro m n u hfactor hulo huhi haLo haHi
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L x := zero_lt_one.trans_le hLx
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (cofactor_pos hfactor).1
  have hdelta : L x ^ (-S) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLx (by linarith)
  have hdeltaDiv := div_le_div_of_nonneg_right hdelta hL0.le
  have hlog5One : Real.log 5 / L x ≤ 1 := hlog5X.trans (min_le_left _ _)
  have hlog5b : Real.log 5 / L x ≤ b / 2 := hlog5X.trans (min_le_right _ _)
  rcases cofactor_scaled_log_bounds hx hfactor hulo huhi with ⟨hlo, hupper⟩
  rcases cellExponent_bounds hx S (cofactor_pos hfactor).1 with ⟨hcellLo, hcellHi⟩
  have hmlower : b / 4 ≤ Real.log m / L x := by linarith
  have hmupper : Real.log m / L x ≤ 1 - b / 4 := by linarith
  have hmloglo : b / 4 * L x ≤ Real.log m := (le_div_iff₀ hL0).mp hmlower
  have hmloghi : Real.log m ≤ (1 - b / 4) * L x := (div_le_iff₀ hL0).mp hmupper
  refine ⟨?_, ?_, ?_, ?_, cofactor_cellExponent_near hx S hdelta hfactor hulo huhi⟩
  · calc
      x ^ (b / 4) = Real.exp (b / 4 * L x) := by
        rw [Real.rpow_def_of_pos hx0]
        congr 1
        dsimp [L]
        ring
      _ ≤ Real.exp (Real.log m) := Real.exp_le_exp.mpr hmloglo
      _ = (m : ℝ) := Real.exp_log hm0
  · calc
      (m : ℝ) = Real.exp (Real.log m) := (Real.exp_log hm0).symm
      _ ≤ Real.exp ((1 - b / 4) * L x) := Real.exp_le_exp.mpr hmloghi
      _ = x ^ (1 - b / 4) := by
        rw [Real.rpow_def_of_pos hx0]
        congr 1
        dsimp [L]
        ring
  · linarith
  · linarith

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.RoughProxyDensity
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

/-- The rough-proxy component has exactly the requested complement-density supremum. -/
theorem rough_proxy_density_from_tasks (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (hcell : RoughCellDensityTask) :
    ∀ b kappa S gamma gamma' eps : ℝ, 0 < b → 0 < kappa → kappa < 1 / 50 →
      0 < S → b ≤ gamma → gamma < gamma' → gamma' ≤ 1 / 2 - kappa → 0 < eps →
      ∀ᶠ x : ℝ in atTop, ∀ m n u : ℕ,
        m * n = 2 * u + 1 → x ≤ (u : ℝ) → (u : ℝ) ≤ 2 * x →
        gamma < Real.log n / L x → Real.log n / L x ≤ gamma' →
        proxyConstant (.rough gamma) x S m ≤
          (sSup ((fun a : ℝ => roughDensity gamma (1 - a)) '' Set.Icc gamma gamma') + eps) /
            (L x * sieveProduct (W x)) := by
  intro b kappa S gamma gamma' eps hb hkappa _hkappaMax hS hbgamma horder hhi heps
  have hgamma : 0 < gamma := hb.trans_le hbgamma
  have hgap : gamma + gamma' < 1 := by linarith
  let M := sSup ((fun a : ℝ => roughDensity gamma (1 - a)) '' Set.Icc gamma gamma')
  have hM : 0 < M := densityComplement_sup_pos hgamma horder.le hgap
  let eta : ℝ := eps / (2 * (M + eps))
  have hMeta : 0 < M + eps := by linarith
  have heta : 0 < eta := div_pos heps (by positivity)
  have hetaHalf : eta < 1 / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (M + eps))).mpr
    linarith
  have hetaOne : 0 < 1 - eta := by linarith
  have hbudget : (1 - eta) * (M + eps) = M + eps / 2 := by
    dsimp [eta]
    field_simp
    ring
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_cofactor_geometry b kappa S gamma gamma' hb hkappa hS hbgamma horder hhi,
    eventually_proxyDenominator_sharp_lower hc hs hresidue b S eta hb hS heta,
    hcell hc b 2 kappa S hb (by norm_num) hkappa hS (eps / 4) (by linarith),
    eventually_density_complement_upper gamma gamma' (Real.log 5 + 1) (eps / 4)
      hgamma hgap (by linarith)] with x hx hgeometry hden hcount hcontinuous
  intro m n u hfactor hulo huhi haLo haHi
  rcases hgeometry m n u hfactor hulo huhi haLo haHi with ⟨hmlo, hmhi, hwgap, hwmax, hnear⟩
  have hL0 : 0 < L x := Real.log_pos hx
  have hY0 : 0 < logCellLower x S m := Real.exp_pos _
  have hdelta0 := cell_width_pos hx S
  have hV0 := sieveProduct_pos (W x)
  have hdenM := hden m hmlo hmhi
  have hD0 : 0 < (proxyDenominator x S m : ℝ) := lt_of_lt_of_le (by positivity) hdenM
  have hcontinuousM := hcontinuous (Real.log n / L x) (cellExponent x S m)
    ⟨haLo.le, haHi⟩ hnear
  change roughDensity gamma (cellExponent x S m) ≤ M + eps / 4 at hcontinuousM
  have hcountM := hcount gamma (cellExponent x S m) hbgamma hwgap hwmax
  rw [rpow_cellExponent hx S m] at hcountM
  have hupper : Real.exp (L x ^ (-S)) * logCellLower x S m = logCellUpper x S m := by
    rw [logCell_endpoint_relation]
    ring
  rw [hupper, ← logCell_eq_endpoints] at hcountM
  have hcoefficient : roughDensity gamma (cellExponent x S m) + eps / 4 ≤ M + eps / 2 := by
    linarith
  have hscaledCoefficient := mul_le_mul_of_nonneg_right hcoefficient
    (by positivity : 0 ≤ L x ^ (-S) * logCellLower x S m / L x)
  have hcountUpper : (((logCell x S m).filter (rough (x ^ gamma))).card : ℝ) ≤
      (M + eps / 2) * L x ^ (-S) * logCellLower x S m / L x := by
    apply hcountM.trans
    simpa only [mul_assoc, mul_div_assoc] using hscaledCoefficient
  have hnum : (∑ k ∈ logCell x S m, test (.rough gamma) x k) =
      (((logCell x S m).filter (rough (x ^ gamma))).card : ℝ) := by
    simp [test, Finset.sum_boole]
  change proxyConstant (.rough gamma) x S m ≤ (M + eps) / (L x * sieveProduct (W x))
  rw [proxyConstant, hnum]
  apply (div_le_div_iff₀ hD0 (by positivity : 0 < L x * sieveProduct (W x))).mpr
  have hscaledCount := mul_le_mul_of_nonneg_right hcountUpper
    (by positivity : 0 ≤ L x * sieveProduct (W x))
  have hcancel : ((M + eps / 2) * L x ^ (-S) * logCellLower x S m / L x) *
      (L x * sieveProduct (W x)) =
        (M + eps / 2) * L x ^ (-S) * logCellLower x S m * sieveProduct (W x) := by
    field_simp
  rw [hcancel] at hscaledCount
  calc
    _ ≤ (M + eps / 2) * L x ^ (-S) * logCellLower x S m * sieveProduct (W x) := hscaledCount
    _ = (M + eps) * ((1 - eta) * L x ^ (-S) * logCellLower x S m * sieveProduct (W x)) := by
      rw [show (M + eps / 2) = (M + eps) * (1 - eta) by rw [mul_comm]; exact hbudget.symm]
      ring
    _ ≤ (M + eps) * (proxyDenominator x S m : ℝ) :=
      mul_le_mul_of_nonneg_left hdenM hMeta.le

/-- Complete lead-side density assembly; the two assigned analytic count tasks remain explicit. -/
theorem proxyDensities_from_tasks (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (hcell : RoughCellDensityTask) : ProxyDensities :=
  ⟨prime_proxy_density_from_residue hc hs hresidue,
    rough_proxy_density_from_tasks hc hs hresidue hcell⟩

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.SieveBasics
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core.SieveBasics
open Blueprint Blueprint.Analytic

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

end Erdos821.P8Core.SieveBasics

end
end

-- Source module Erdos821.P8.DensityLowerTask
section
noncomputable section
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic

/-- The lower-count limit used to compare the simplex density with the block sieve. -/
def RoughDyadicDensityLowerTask : Prop :=
  ClassicalInputs → ∀ b : ℝ, 0 < b → b < 1 →
    ∀ eps : ℝ, 0 < eps → ∀ᶠ x : ℝ in atTop,
      roughDensity b 1 - eps ≤ L x / x *
        (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (rough (x ^ b))).card : ℝ)

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.DensitySieveLevel
section
noncomputable section
open Filter

namespace Erdos821.P8Core

def dyadicSieveLevel (b : ℝ) : ℕ := 2 * ⌊(1 : ℝ) / (40 * b)⌋₊

/-- A fixed even sieve level gives exponential saving while keeping the remainder sublinear. -/
theorem dyadicSieveLevel_bounds (h0 : ℕ) {b : ℝ} (hb : 0 < b)
    (hsmall : b < min (1 / 100 : ℝ) (1 / (40 * ((h0 : ℝ) + 2)))) :
    h0 ≤ dyadicSieveLevel b ∧ Even (dyadicSieveLevel b) ∧
      b * ((4 * dyadicSieveLevel b + 2 : ℕ) : ℝ) ≤ 1 / 4 ∧
      1 / (20 * b) - 2 ≤ (dyadicSieveLevel b : ℝ) := by
  have hb100 : b < 1 / 100 := hsmall.trans_le (min_le_left _ _)
  have hbH : b < 1 / (40 * ((h0 : ℝ) + 2)) := hsmall.trans_le (min_le_right _ _)
  have hqpos : 0 ≤ (1 : ℝ) / (40 * b) := by positivity
  have hfloorLo := Nat.lt_floor_add_one ((1 : ℝ) / (40 * b))
  have hfloorHi := Nat.floor_le hqpos
  have hqH : (h0 : ℝ) + 2 < 1 / (40 * b) := by
    apply (lt_div_iff₀ (by positivity : 0 < 40 * b)).mpr
    have hmul := (lt_div_iff₀ (by positivity : 0 < 40 * ((h0 : ℝ) + 2))).mp hbH
    nlinarith
  have h0floor : h0 ≤ ⌊(1 : ℝ) / (40 * b)⌋₊ := by
    have hcast : (h0 : ℝ) ≤ (⌊(1 : ℝ) / (40 * b)⌋₊ : ℝ) := by linarith
    exact_mod_cast hcast
  have hlevel : (dyadicSieveLevel b : ℝ) = 2 * (⌊(1 : ℝ) / (40 * b)⌋₊ : ℝ) := by
    simp [dyadicSieveLevel]
  have hqmul : ((1 : ℝ) / (40 * b)) * b = 1 / 40 := by field_simp
  have hqtwice : 2 * ((1 : ℝ) / (40 * b)) = 1 / (20 * b) := by field_simp; norm_num
  refine ⟨h0floor.trans (by unfold dyadicSieveLevel; omega), ?_, ?_, ?_⟩
  · exact ⟨⌊(1 : ℝ) / (40 * b)⌋₊, by unfold dyadicSieveLevel; ring⟩
  · have hmul := mul_le_mul_of_nonneg_left hfloorHi hb.le
    push_cast
    nlinarith
  · linarith

lemma dyadicSieveLevel_exp_upper (h0 : ℕ) {b : ℝ} (hb : 0 < b)
    (hsmall : b < min (1 / 100 : ℝ) (1 / (40 * ((h0 : ℝ) + 2)))) :
    Real.exp (-(dyadicSieveLevel b : ℝ)) ≤ Real.exp 2 * Real.exp (-(1 / 20 : ℝ) / b) := by
  have hlevel := (dyadicSieveLevel_bounds h0 hb hsmall).2.2.2
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have heq : (1 : ℝ) / (20 * b) = (1 / 20 : ℝ) / b := by ring
  rw [heq] at hlevel
  rw [neg_div]
  linarith

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.DensitySieve
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P8Core
open Blueprint Blueprint.Analytic SieveBasics

/-- The block sieve applied to ordinary integers has a bounded error at every level. -/
theorem ordinary_rough_dyadic_sieve_upper (hc : ClassicalInputs) (hs : SieveInputs) :
    ∃ K : ℝ, 0 < K ∧ ∃ h0 : ℕ, ∀ h : ℕ, h0 ≤ h → Even h →
      ∀ x z : ℝ, 1 ≤ x → 1 < z →
      (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (rough z)).card : ℝ) ≤
        x * sieveProduct z * (1 + K * Real.exp (-(h : ℝ))) +
          4 * K * (z ^ (4 * h + 2) + 1) := by
  obtain ⟨KM, hKM⟩ := hc.mertens.1
  have hM : ∀ y : ℝ, 2 ≤ y →
      |reciprocalPrimeSum y - Real.log (Real.log y)| ≤ max KM 0 := by
    intro y hy
    exact (hKM y hy).trans (le_max_left _ _)
  have hKM0 : 0 ≤ max KM 0 := le_max_right _ _
  have hC0 : 0 < 2 * max KM 0 + 10 := by linarith
  obtain ⟨K, hK, h0, hblock⟩ := hs.block (1 / 2) (2 * max KM 0 + 10) (by norm_num) hC0
  refine ⟨K, hK, h0, ?_⟩
  intro h hh heven x z hx hz
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 * x := by linarith
  let S := apSieveData z x x (2 * x) 1 0 hx0
  have hdb : S.densityBounds z (1 / 2) (2 * max KM 0 + 10) :=
    (apSieve_density_bounds (max KM 0) hM hKM0 z x x (2 * x) 1 0 hx0 hz).2
  have herr := ((hblock ℕ S z hdb).2 h hh heven).1
  have hpr : ∀ p : ℕ, p.Prime → p ∣ 1 → (p : ℝ) ≤ z := by
    intro p hp hpd
    have hp1 := Nat.le_of_dvd (by norm_num : 0 < (1 : ℕ)) hpd
    have hp2 := hp.two_le
    omega
  have hcount : S.sifted =
      (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (rough z)).card : ℝ) := by
    have hraw := apSieve_sifted_count z x (2 * x) 1 0 hx hx2 (by norm_num) (by simp) hpr
    have hXeq : 2 * x - x = x := by ring
    simpa only [Nat.cast_one, div_one, hXeq, Nat.mod_one, eq_self, and_true, S] using hraw
  have hprimes : apSievePrimes z 1 = primesUpTo z := by
    apply Finset.filter_eq_self.mpr
    intro p hp hpd
    have hp1 := Nat.le_of_dvd (by norm_num : 0 < (1 : ℕ)) hpd
    have hp2 := (SieveBasics.mem_primesUpTo.mp hp).1.two_le
    omega
  have hproduct : S.product = sieveProduct z := by
    change (∏ p ∈ apSievePrimes z 1, (1 - (p : ℝ)⁻¹)) = sieveProduct z
    rw [hprimes]
    rfl
  have hD : 1 ≤ z ^ (4 * h + 2) := one_le_pow₀ hz.le
  have hrem : S.remainderSum (z ^ (4 * h + 2)) ≤ 4 * (z ^ (4 * h + 2) + 1) := by
    have hraw := apSieve_remainderSum_bound z x (2 * x) 1 0 hx hx2 (by norm_num)
      (z ^ (4 * h + 2)) hD
    have hXeq : 2 * x - x = x := by ring
    simpa only [Nat.cast_one, div_one, hXeq, S] using hraw
  change |S.sifted - x * S.product| ≤
    K * Real.exp (-(h : ℝ)) * x * S.product + K * S.remainderSum (z ^ (4 * h + 2)) at herr
  rw [hcount, hproduct] at herr
  have hupper := (abs_le.mp herr).2
  calc
    _ ≤ x * sieveProduct z + K * Real.exp (-(h : ℝ)) * x * sieveProduct z +
        K * S.remainderSum (z ^ (4 * h + 2)) := by linarith
    _ ≤ x * sieveProduct z + K * Real.exp (-(h : ℝ)) * x * sieveProduct z +
        K * (4 * (z ^ (4 * h + 2) + 1)) := by gcongr
    _ = _ := by ring

lemma tendsto_log_mul_sieveProduct_rpow (hc : ClassicalInputs) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => L x * sieveProduct (x ^ b)) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant) / b)) := by
  have hM := hc.mertens.2.comp (tendsto_rpow_atTop hb)
  refine (hM.div_const b).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp, L]
  rw [Real.log_rpow hx]
  field_simp

lemma tendsto_normalized_sieve_remainder (K : ℝ) :
    Tendsto (fun x : ℝ => 4 * K * (L x / x * (x ^ (1 / 4 : ℝ) + 1))) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => L x / x ^ (3 / 4 : ℝ)) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using tendsto_log_rpow_div_rpow 1 (3 / 4) (by norm_num)
  have h2 : Tendsto (fun x : ℝ => L x / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using tendsto_log_rpow_div_rpow 1 1 (by norm_num)
  have ht : Tendsto (fun x : ℝ => 4 * K * (L x / x ^ (3 / 4 : ℝ) + L x / x))
      atTop (nhds 0) := by simpa only [zero_add, mul_zero] using (h1.add h2).const_mul (4 * K)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpow : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
    rw [← Real.rpow_add hx]
    norm_num
  have heq : L x / x * (x ^ (1 / 4 : ℝ) + 1) = L x / x ^ (3 / 4 : ℝ) + L x / x := by
    field_simp
    linear_combination (L x) * hpow
  rw [heq]

lemma roughDensity_le_of_count_upper (hc : ClassicalInputs)
    (hlower : RoughDyadicDensityLowerTask) (b : ℝ) (hb : 0 < b) (hb1 : b < 1)
    (F : ℝ → ℝ) (y : ℝ) (hF : Tendsto F atTop (nhds y))
    (hupper : ∀ᶠ x : ℝ in atTop, L x / x *
      (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (rough (x ^ b))).card : ℝ) ≤ F x) :
    roughDensity b 1 ≤ y := by
  apply le_of_forall_pos_le_add
  intro eps heps
  have hbelow : ∀ᶠ x : ℝ in atTop, roughDensity b 1 - eps ≤ F x := by
    filter_upwards [hlower hc b hb hb1 eps heps, hupper] with x hx hu
    exact hx.trans hu
  have hlim := ge_of_tendsto hF hbelow
  linarith

/-- The lower ordinary count limit and the block sieve imply the density sieve upper field. -/
theorem density_sieve_upper_from_lower (hc : ClassicalInputs) (hs : SieveInputs)
    (hlower : RoughDyadicDensityLowerTask) :
    ∃ c K b0 : ℝ, 0 < c ∧ 0 < K ∧ 0 < b0 ∧ ∀ b : ℝ, 0 < b → b < b0 →
      roughDensity b 1 ≤ Real.exp (-Real.eulerMascheroniConstant) / b *
        (1 + K * Real.exp (-c / b)) := by
  obtain ⟨K, hK, h0, hupper⟩ := ordinary_rough_dyadic_sieve_upper hc hs
  refine ⟨1 / 20, K * Real.exp 2,
    min (1 / 100 : ℝ) (1 / (40 * ((h0 : ℝ) + 2))), by norm_num, by positivity, by positivity, ?_⟩
  intro b hb hbsmall
  rcases dyadicSieveLevel_bounds h0 hb hbsmall with ⟨hh, heven, hexp, _hlevelLo⟩
  let h := dyadicSieveLevel b
  let F : ℝ → ℝ := fun x =>
    (1 + K * Real.exp (-(h : ℝ))) * (L x * sieveProduct (x ^ b)) +
      4 * K * (L x / x * (x ^ (1 / 4 : ℝ) + 1))
  have hb1 : b < 1 := (hbsmall.trans_le (min_le_left _ _)).trans (by norm_num)
  have hF : Tendsto F atTop (nhds (Real.exp (-Real.eulerMascheroniConstant) / b *
      (1 + K * Real.exp (-(h : ℝ))))) := by
    simpa only [F, add_zero, mul_comm] using
      ((tendsto_log_mul_sieveProduct_rpow hc b hb).const_mul
        (1 + K * Real.exp (-(h : ℝ)))).add (tendsto_normalized_sieve_remainder K)
  have hcountUpper : ∀ᶠ x : ℝ in atTop, L x / x *
      (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (rough (x ^ b))).card : ℝ) ≤ F x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hL0 : 0 < L x := Real.log_pos hx
    have hz : 1 < x ^ b := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_lt_rpow_of_exponent_lt hx hb : x ^ (0 : ℝ) < x ^ b)
    have hraw := hupper h hh heven x (x ^ b) hx.le hz
    have hD : (x ^ b) ^ (4 * h + 2) ≤ x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx.le hexp
    have hscaled := mul_le_mul_of_nonneg_left hraw (div_nonneg hL0.le hx0.le)
    calc
      _ ≤ L x / x * (x * sieveProduct (x ^ b) * (1 + K * Real.exp (-(h : ℝ))) +
          4 * K * ((x ^ b) ^ (4 * h + 2) + 1)) := hscaled
      _ ≤ L x / x * (x * sieveProduct (x ^ b) * (1 + K * Real.exp (-(h : ℝ))) +
          4 * K * (x ^ (1 / 4 : ℝ) + 1)) := by gcongr
      _ = F x := by dsimp [F]; field_simp
  have hdensity := roughDensity_le_of_count_upper hc hlower b hb hb1 F _ hF hcountUpper
  have hExp := dyadicSieveLevel_exp_upper h0 hb hbsmall
  have hconstant : 1 + K * Real.exp (-(h : ℝ)) ≤
      1 + (K * Real.exp 2) * Real.exp (-(1 / 20 : ℝ) / b) := by
    have := mul_le_mul_of_nonneg_left hExp hK.le
    dsimp [h] at this ⊢
    nlinarith
  exact hdensity.trans (mul_le_mul_of_nonneg_left hconstant (by positivity))

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.IdentityAssembly
section
noncomputable section

namespace Erdos821.P8Core
open Blueprint

/-- Continuity is proved; the integral and ordinary lower-count tasks are the remaining leaves. -/
theorem densityIdentities_from_tasks (hc : ClassicalInputs) (hs : SieveInputs)
    (hintegral : DensityIntegralTask) (hlower : RoughDyadicDensityLowerTask) : DensityIdentities :=
  ⟨densityContinuityTask_proof, hintegral, density_sieve_upper_from_lower hc hs hlower⟩

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.ProxyAssembly
section
noncomputable section

namespace Erdos821.P8Core
open Blueprint

/-- The exact proxy-input constructor reduced to the four independently assigned analytic tasks. -/
theorem proxyInputs_from_tasks (hc : ClassicalInputs) (hs : SieveInputs)
    (hresidue : RoughResidueIntervalTask) (hcell : RoughCellDensityTask)
    (hintegral : DensityIntegralTask) (hlower : RoughDyadicDensityLowerTask) : ProxyInputs :=
  { discrepancy := proxyDiscrepancy_from_residue hc hs hresidue
    densities := proxyDensities_from_tasks hc hs hresidue hcell
    identities := densityIdentities_from_tasks hc hs hintegral hlower
    products := sieveProducts_proof }

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.ResidueAssembly
section
noncomputable section

namespace Erdos821.P8Core
open Blueprint

example : RoughResidueIntervalTask = P8Res.RoughResidueIntervalTask := rfl

/-- The delivered residue sieve proof has exactly the fixed lead-side task type. -/
theorem roughResidueIntervalTask_proof : RoughResidueIntervalTask :=
  P8Res.RoughResidueIntervalTask_proof

/-- All discrepancy tasks are discharged from the given classical and sieve inputs. -/
theorem proxyDiscrepancy_proof (hc : ClassicalInputs) (hs : SieveInputs) :
    ProxyDiscrepancy :=
  proxyDiscrepancy_from_residue hc hs roughResidueIntervalTask_proof

/-- Only the assigned rough-cell density task remains in the density estimates. -/
theorem proxyDensities_from_cell (hc : ClassicalInputs) (hs : SieveInputs)
    (hcell : RoughCellDensityTask) : ProxyDensities :=
  proxyDensities_from_tasks hc hs roughResidueIntervalTask_proof hcell

/-- The full boundary now needs only the three assigned density tasks. -/
theorem proxyInputs_from_density_tasks (hc : ClassicalInputs) (hs : SieveInputs)
    (hcell : RoughCellDensityTask) (hintegral : DensityIntegralTask)
    (hlower : RoughDyadicDensityLowerTask) : ProxyInputs :=
  proxyInputs_from_tasks hc hs roughResidueIntervalTask_proof hcell hintegral hlower

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8.IntegralAssembly
section
noncomputable section

namespace Erdos821.P8Core
open Blueprint

example : DensityIntegralTask = P8Low.DensityIntegralIdentity := rfl
example : RoughDyadicDensityLowerTask = P8Low.RoughDyadicDensityLowerTask := rfl

/-- Least-prime-factor induction uses the same density integral identity as the package. -/
theorem roughDyadicDensityLowerTask_proof : RoughDyadicDensityLowerTask :=
  P8Low.roughDyadicDensityLowerTask_of_densityIntegralIdentity densityIntegralTask_proof

/-- Continuity, the integral identity and the density sieve upper bound are discharged. -/
theorem densityIdentities_proof (hc : ClassicalInputs) (hs : SieveInputs) :
    DensityIdentities :=
  densityIdentities_from_tasks hc hs densityIntegralTask_proof roughDyadicDensityLowerTask_proof

/-- The sole remaining analytic task in the full proxy boundary is rough-cell density. -/
theorem proxyInputs_from_cell (hc : ClassicalInputs) (hs : SieveInputs)
    (hcell : RoughCellDensityTask) : ProxyInputs :=
  proxyInputs_from_density_tasks hc hs hcell densityIntegralTask_proof
    roughDyadicDensityLowerTask_proof

end Erdos821.P8Core

end
end

-- Source module Erdos821.P8Grid.ProxyInputs
section
noncomputable section

namespace Erdos821.P8Core
open Blueprint

/-- Both proxy density estimates follow from the given classical and sieve inputs. -/
theorem proxyDensities_proof (hc : ClassicalInputs) (hs : SieveInputs) :
    ProxyDensities :=
  proxyDensities_from_cell hc hs roughCellDensityTask_proof

end Erdos821.P8Core

namespace Erdos821.Blueprint

/-- The full proxy package is independent of Type II. -/
theorem proxy_inputs_proof (hc : ClassicalInputs) (hs : SieveInputs) : ProxyInputs :=
  P8Core.proxyInputs_from_cell hc hs P8Core.roughCellDensityTask_proof

example : Erdos821.Blueprint.proxy_inputs_statement := @proxy_inputs_proof

end Erdos821.Blueprint

end
end

-- Source module Erdos821.P7.EarlyParameters
section
noncomputable section
open scoped ContDiff

namespace Erdos821.P7Core

/-- The fixed choices made before selecting any rough-slot index. -/
structure EarlyParameters (δ : ℝ) where
  r₀ : ℕ
  s' : ℝ
  prefixLen : ℕ
  micro : ℕ
  j₀ : ℕ
  theta : ℝ
  r₀_large : 6 ≤ r₀
  s'_eq : s' = 1 / ((r₀ : ℝ) * (1 + 6 / 5))
  s'_pos : 0 < s'
  smoothness_margin : (6 / 5 : ℝ) * s' < δ
  band_room : ((r₀ : ℝ) - 1) / 2 ≥ 6 / 5 + 1
  prefix_before : prefixLen < j₀
  prefix_tail : 2 * r₀ * (6 / 5 : ℝ) * s' / 2 ^ (prefixLen + 1) <
    ((6 / 5 : ℝ) - 1) * s' / 24
  micro_before : micro ≤ j₀
  micro_lower : (6 / 5 : ℝ) * s' / 2 ^ micro < theta
  micro_upper : theta < 2 * s' / 2 ^ micro
  theta_small : 10 * theta ≤ 1 / 20
  micro_tail : 2 * r₀ * (6 / 5 : ℝ) * s' / 2 ^ micro ≤ 1 / 25

theorem earlyParameters_nonempty (δ : ℝ) (hδ : 0 < δ) :
    Nonempty (EarlyParameters δ) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max (6 : ℝ) δ⁻¹)
  have hr6 : 6 < (r : ℝ) := (le_max_left _ _).trans_lt hr
  have hrδ : δ⁻¹ < (r : ℝ) := (le_max_right _ _).trans_lt hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have hrδ' : 1 < δ * r := by
    have := mul_lt_mul_of_pos_left hrδ hδ
    simpa only [mul_inv_cancel₀ hδ.ne'] using this
  let s : ℝ := 1 / ((r : ℝ) * (1 + 6 / 5))
  have hs : 0 < s := by dsimp [s]; positivity
  have hseq : s * ((r : ℝ) * (1 + 6 / 5)) = 1 := by
    dsimp [s]
    field_simp
  have hsm : (6 / 5 : ℝ) * s < δ := by
    dsimp [s]
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (288 * (r : ℝ))
    (show (1 : ℝ) < 2 by norm_num)
  have hp0 : (0 : ℝ) < 2 ^ p := by positivity
  have hp1 : (288 : ℝ) * r < 2 ^ (p + 1) := by
    rw [pow_succ]
    linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max (320 * s) (60 * r * s))
    (show (1 : ℝ) < 2 by norm_num)
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  have hmθ : 320 * s < (2 : ℝ) ^ m := (le_max_left _ _).trans_lt hm
  have hmt : 60 * r * s < (2 : ℝ) ^ m := (le_max_right _ _).trans_lt hm
  let θ : ℝ := (8 / 5 : ℝ) * s / 2 ^ m
  refine ⟨{
    r₀ := r, s' := s, prefixLen := p, micro := m,
    j₀ := max p m + 1, theta := θ,
    r₀_large := ?_, s'_eq := rfl, s'_pos := hs,
    smoothness_margin := hsm, band_room := ?_,
    prefix_before := ?_, prefix_tail := ?_, micro_before := ?_,
    micro_lower := ?_, micro_upper := ?_, theta_small := ?_, micro_tail := ?_ }⟩
  · exact_mod_cast hr6.le
  · linarith
  · omega
  · rw [div_lt_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_left hp1 hs
    nlinarith
  · omega
  · dsimp [θ]
    apply (div_lt_div_iff_of_pos_right hm0).mpr
    nlinarith
  · dsimp [θ]
    apply (div_lt_div_iff_of_pos_right hm0).mpr
    nlinarith
  · dsimp [θ]
    rw [← mul_div_assoc, div_le_iff₀ hm0]
    linarith
  · rw [div_le_iff₀ hm0]
    linarith

/-- A smooth cutoff supported in `[1,2]`, equal to one on `[5/4,7/4]`. -/
def candidateBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem candidateBump_properties :
    ContDiff ℝ ∞ (candidateBump : ℝ → ℝ) ∧
    Function.support (candidateBump : ℝ → ℝ) ⊆ Set.Icc 1 2 ∧
    (∀ y : ℝ, 0 ≤ candidateBump y) ∧
    (∃ a b c : ℝ, 1 < a ∧ a < b ∧ b < 2 ∧ 0 < c ∧
      ∀ y ∈ Set.Icc a b, c ≤ candidateBump y) := by
  refine ⟨candidateBump.contDiff, ?_, candidateBump.nonneg', ?_⟩
  · rw [candidateBump.support_eq]
    intro y hy
    have hy' : |y - 3 / 2| < 1 / 2 := by
      simpa [candidateBump, Real.dist_eq] using hy
    exact ⟨by linarith [(abs_lt.mp hy').1], by linarith [(abs_lt.mp hy').2]⟩
  · refine ⟨5 / 4, 7 / 4, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_⟩
    intro y hy
    have hball : y ∈ Metric.closedBall (3 / 2 : ℝ) candidateBump.rIn := by
      simp only [Metric.mem_closedBall, Real.dist_eq, candidateBump]
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    rw [candidateBump.one_of_mem_closedBall hball]

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.BandGeometryTask
section
noncomputable section
open Filter

namespace Erdos821.P7Core
open Erdos821.Blueprint
open Erdos821.Blueprint.Analytic

/-- The remaining analytic construction in `candidate_geometry`: prime groups
in the gaps between the dyadic Q-bands, and the last band at scale `20 log log x`.
This is a task statement, with no assumed proof.

Proof outline: set `s' = 1/(r₀*(1+6/5))`, and use `P7Core.lastBand s'`.
Enumerate the dyadic indices whose `[3s_j/2,9s_j/5]` interval is contained
in either `[L^(1/10),L^(1/5)]` or `[L^(3/10),L^(2/5)]`. The primes in
the exponential interval give each P-group. Dyadic inequalities give
pairwise disjointness and separation from every Q-band. Taking logarithms
of the dyadic endpoints gives both group counts comparable to `T`.
PNT/partial summation (or the stronger available Mertens asymptotic) gives
uniform reciprocal prime mass bounds near `log(6/5)` as their lower
endpoints tend to infinity. Import `Erdos821.P1.ClassicalInputs` for the
proved inputs. `LastBand.lean` supplies the terminal-scale and index
growth estimates, and `BandDisjoint.lean` supplies Q-band disjointness.
The already imported `Erdos970.Mertens.sum_prime_div_eq` and
`Erdos970.Mertens.E₂p.abs_le` give the stronger Mertens error directly;
the OAI `TotientAsymptotic.MertensReciprocal` wrapper is not prebuilt.
No candidate-mass estimate is part of this task. -/
def BandGeometryTask : Prop :=
  ∀ r₀ : ℕ, 6 ≤ r₀ → ∃ D : BandData,
    D.Valid ∧ D.r₀ = r₀ ∧ D.c₁ = 1 ∧ D.c₂ = 6 / 5 ∧ D.ratio = 2 ∧
    D.s' = 1 / ((r₀ : ℝ) * (1 + 6 / 5)) ∧
    D.geometry.q = 1 / 2 ∧ D.geometry.ell = 1 ∧
    D.geometry.a = 1 / 10 ∧ D.geometry.b = 1 / 5 ∧
    D.geometry.c = 3 / 10 ∧ D.geometry.d = 2 / 5 ∧
    (∀ᶠ x : ℝ in atTop,
      20 * T x ≤ D.c₁ * D.scale x (D.last x) ∧
      D.c₁ * D.scale x (D.last x + 1) < 20 * T x)

/-- Once the prime-band family has been constructed, all remaining choices
in the blueprint geometry follow from the fixed early parameters. -/
theorem candidate_geometry_of_bandGeometryTask (hbands : BandGeometryTask)
    (δ : ℝ) (hδ : 0 < δ) : ∃ C : CandidateData, C.Geometry δ := by
  obtain ⟨E⟩ := earlyParameters_nonempty δ hδ
  obtain ⟨D, hD, hr, hc₁, hc₂, hratio, hs, hq, hell, ha, hb, hc, hd, hlast⟩ :=
    hbands E.r₀ E.r₀_large
  have hDE : D.s' = E.s' := hs.trans E.s'_eq.symm
  let C : CandidateData := {
    bands := D, j₀ := E.j₀, prefixLen := E.prefixLen, micro := E.micro,
    theta := E.theta, psi := candidateBump }
  refine ⟨C, ?_⟩
  change D.Valid ∧ D.c₁ = 1 ∧ D.c₂ = 6 / 5 ∧ D.ratio = 2 ∧
    D.s' = 1 / ((D.r₀ : ℝ) * (D.c₁ + D.c₂)) ∧
    D.c₂ * D.s' < δ ∧ _
  dsimp only [C]
  refine ⟨hD, hc₁, hc₂, hratio, ?_, ?_, hlast, E.prefix_before, ?_,
    hq, hell, ha, hb, hc, hd, E.micro_before, ?_, ?_, E.theta_small, ?_,
    candidateBump_properties⟩
  · simpa only [hr, hc₁, hc₂] using hs
  · simpa only [hc₂, hDE] using E.smoothness_margin
  · simpa only [hr, hc₁, hc₂, hDE] using E.prefix_tail
  · simpa only [hc₂, hDE] using E.micro_lower
  · simpa only [hc₁, hDE, mul_one] using E.micro_upper
  · simpa only [hr, hc₂, hDE] using E.micro_tail

/-- Exact compatibility with the owned blueprint statement; only the explicit
prime-band construction remains as a hypothesis. -/
theorem candidateGeometryTask_closes (hbands : BandGeometryTask) :
    Erdos821.Blueprint.candidate_geometry_statement := by
  intro _ δ hδ _
  exact candidate_geometry_of_bandGeometryTask hbands δ hδ

example (hbands : BandGeometryTask) : Erdos821.Blueprint.candidate_geometry_statement :=
  candidateGeometryTask_closes hbands

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.LastBand
section
noncomputable section
open Filter
open scoped Topology

namespace Erdos821.P7Core
open Erdos821.Blueprint.Analytic

def terminalRatio (s x : ℝ) : ℝ := s * L x / (20 * T x)

/-- Choose the last dyadic scale still above `20 log log x`. -/
def lastBand (s x : ℝ) : ℕ :=
  if h : 1 ≤ terminalRatio s x then
    (exists_nat_pow_near h (show (1 : ℝ) < 2 by norm_num)).choose
  else 0

theorem lastBand_pow_bounds (s x : ℝ) (h : 1 ≤ terminalRatio s x) :
    (2 : ℝ) ^ lastBand s x ≤ terminalRatio s x ∧
      terminalRatio s x < (2 : ℝ) ^ (lastBand s x + 1) := by
  simp only [lastBand, dite_eq_left h]
  exact (exists_nat_pow_near h (show (1 : ℝ) < 2 by norm_num)).choose_spec

theorem terminalRatio_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (terminalRatio s) atTop atTop := by
  have ht₀ : Tendsto (fun x : ℝ => T x / L x) atTop (nhds 0) := by
    simpa [T, L, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        Real.tendsto_log_atTop
  have ht : Tendsto (fun x : ℝ => 20 / s * (T x / L x)) atTop (nhds 0) := by
    simpa using ht₀.const_mul (20 / s)
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < 20 / s * (T x / L x) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx
    have hL : 0 < L x := by dsimp [L]; linarith
    have hT : 0 < T x := Real.log_pos hx
    positivity
  have hinv := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, hpos⟩)
  convert hinv using 1
  ext x
  simp [terminalRatio, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm,
    mul_assoc]

theorem lastBand_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (lastBand s) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(terminalRatio_tendsto s hs).eventually_ge_atTop
    ((2 : ℝ) ^ n)] with x hx
  have h1 : 1 ≤ terminalRatio s x :=
    (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)).trans hx
  have hpow := (lastBand_pow_bounds s x h1).2
  have hlt : (2 : ℝ) ^ n < 2 ^ (lastBand s x + 1) := hx.trans_lt hpow
  have hindex : n < lastBand s x + 1 :=
    (pow_lt_pow_iff_right₀ (show (1 : ℝ) < 2 by norm_num)).mp hlt
  omega

theorem lastBand_scale_bounds (s : ℝ) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop,
      20 * T x ≤ s * L x / 2 ^ lastBand s x ∧
      s * L x / 2 ^ (lastBand s x + 1) < 20 * T x ∧
      s * L x / 2 ^ lastBand s x < 40 * T x := by
  filter_upwards [(terminalRatio_tendsto s hs).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx hL
  have hT : 0 < T x := Real.log_pos hL
  obtain ⟨hlo, hhi⟩ := lastBand_pow_bounds s x hx
  have hlo' : 2 ^ lastBand s x * (20 * T x) ≤ s * L x := by
    exact (le_div_iff₀ (by positivity)).mp hlo
  have hhi' : s * L x < 2 ^ (lastBand s x + 1) * (20 * T x) := by
    exact (div_lt_iff₀ (by positivity)).mp hhi
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    simpa only [mul_comm] using hhi'
  · rw [div_lt_iff₀ (by positivity)]
    rw [pow_succ] at hhi'
    nlinarith

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.BandDisjoint
section
noncomputable section

namespace Erdos821.P7Core
open Erdos821.Blueprint

theorem band_upper_lt_lower (D : BandData) (x : ℝ)
    (hc₁ : D.c₁ = 1) (hc₂ : D.c₂ = 6 / 5) (hratio : D.ratio = 2)
    (hscale : 0 < D.s' * Analytic.L x) {i j : ℕ} (hij : i < j) :
    Real.exp (D.c₂ * D.scale x j) < Real.exp (D.c₁ * D.scale x i) := by
  have hpow : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hij)
  have hscale' : D.scale x j ≤ D.scale x i / 2 := by
    have h := div_le_div_of_nonneg_left hscale.le
      (pow_pos (show (0 : ℝ) < 2 by norm_num) (i + 1)) hpow
    simpa only [BandData.scale, hratio, pow_succ, div_div] using h
  have hi : 0 < D.scale x i := by
    dsimp [BandData.scale]
    rw [hratio]
    exact div_pos hscale (by positivity)
  apply Real.exp_lt_exp.mpr
  rw [hc₁, hc₂, one_mul]
  nlinarith

theorem bands_disjoint (D : BandData) (x : ℝ)
    (hc₁ : D.c₁ = 1) (hc₂ : D.c₂ = 6 / 5) (hratio : D.ratio = 2)
    (hscale : 0 < D.s' * Analytic.L x) (i j : ℕ) (hij : i ≠ j) :
    Disjoint (D.band x i) (D.band x j) := by
  classical
  have hordered : ∀ i j : ℕ, i < j → Disjoint (D.band x i) (D.band x j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have hpi' := Finset.mem_Icc.mp (Finset.mem_filter.mp hpi).1
    have hpj' := Finset.mem_Icc.mp (Finset.mem_filter.mp hpj).1
    have hlo : Real.exp (D.c₁ * D.scale x i) ≤ (p : ℝ) :=
      Nat.le_of_ceil_le hpi'.1
    have hhi : (p : ℝ) ≤ Real.exp (D.c₂ * D.scale x j) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp hpj'.2
    exact (not_lt_of_ge (hlo.trans hhi))
      (band_upper_lt_lower D x hc₁ hc₂ hratio hscale hij)
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hordered i j hij
  · exact (hordered j i hji).symm

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7Band.Dyadic
section
/-! Dyadic prime groups for the candidate geometry: elementary interval facts
and the reciprocal-mass estimate. -/

noncomputable section
open Filter

namespace Erdos821.P7Band
open Erdos821.Blueprint
open Erdos821.Blueprint.Analytic

/-- The first power of two strictly above `y` (when `1 ≤ y`). -/
def dyadicAbove (y : ℝ) : ℕ :=
  if h : 1 ≤ y then (exists_nat_pow_near h (show (1 : ℝ) < 2 by norm_num)).choose + 1
  else 0

theorem dyadicAbove_spec {y : ℝ} (h : 1 ≤ y) :
    y < (2 : ℝ) ^ dyadicAbove y ∧ (2 : ℝ) ^ dyadicAbove y ≤ 2 * y := by
  have hs := (exists_nat_pow_near h (show (1 : ℝ) < 2 by norm_num)).choose_spec
  simp only [dyadicAbove, h, ↓reduceDIte]
  refine ⟨hs.2, ?_⟩
  rw [pow_succ]
  linarith [hs.1]

/-- The prime group at dyadic exponent `b`: primes in `(exp (3b/2), exp (9b/5)]`. -/
def grp (b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp (3 / 2 * b)⌋₊ ⌊Real.exp (9 / 5 * b)⌋₊).filter Nat.Prime

theorem mem_grp {b : ℝ} {p : ℕ} :
    p ∈ grp b ↔ p.Prime ∧ Real.exp (3 / 2 * b) < p ∧ (p : ℝ) ≤ Real.exp (9 / 5 * b) := by
  simp only [grp, Finset.mem_filter, Finset.mem_Ioc,
    Nat.floor_lt (Real.exp_pos _).le, Nat.le_floor_iff (Real.exp_pos _).le]
  tauto

theorem pow_two_div_le {u : ℝ} (hu : 0 ≤ u) {i j : ℕ} (hij : i ≤ j) :
    u / (2 : ℝ) ^ j ≤ u / 2 ^ i :=
  div_le_div_of_nonneg_left hu (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

theorem pow_two_div_le_half {u : ℝ} (hu : 0 ≤ u) {i j : ℕ} (hij : i < j) :
    u / (2 : ℝ) ^ j ≤ u / 2 ^ i / 2 := by
  have h := pow_two_div_le hu (Nat.succ_le_of_lt hij)
  simpa only [pow_succ, div_div] using h

theorem grp_disjoint {u : ℝ} (hu : 0 < u) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (grp (u / 2 ^ i)) (grp (u / 2 ^ j)) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (grp (u / 2 ^ i)) (grp (u / 2 ^ j)) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
    obtain ⟨-, hi1, -⟩ := mem_grp.mp hpi
    obtain ⟨-, -, hj2⟩ := mem_grp.mp hpj
    have hle := pow_two_div_le_half hu.le hij
    have hpos : 0 < u / 2 ^ i := by positivity
    have : Real.exp (9 / 5 * (u / 2 ^ j)) < Real.exp (3 / 2 * (u / 2 ^ i)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- A Q-band at exponent `u / 2^i` misses the prime group at exponent `u / 2^j`. -/
theorem band_grp_disjoint {u : ℝ} (hu : 0 < u) (i j : ℕ) {p : ℕ}
    (h1 : Real.exp (u / 2 ^ i) ≤ p) (h2 : (p : ℝ) ≤ Real.exp (6 / 5 * (u / 2 ^ i)))
    (hp : p ∈ grp (u / 2 ^ j)) : False := by
  obtain ⟨-, hg1, hg2⟩ := mem_grp.mp hp
  have ha : u / 2 ^ i ≤ 9 / 5 * (u / 2 ^ j) := Real.exp_le_exp.mp (h1.trans hg2)
  have hb : 3 / 2 * (u / 2 ^ j) < 6 / 5 * (u / 2 ^ i) := Real.exp_lt_exp.mp (hg1.trans_le h2)
  have hj : 0 < u / 2 ^ j := by positivity
  rcases lt_or_ge i j with h | h
  · have := pow_two_div_le_half hu.le h
    nlinarith
  · have := pow_two_div_le hu.le h
    nlinarith

/-! ## Reciprocal mass of a group -/

open Erdos970.Mertens in
theorem grp_mass_eventually :
    ∃ Y : ℝ, ∀ b : ℝ, 0 < b → Y ≤ Real.exp (3 / 2 * b) →
      Real.log (6 / 5) / 2 ≤ ∑ p ∈ grp b, 1 / (p : ℝ) ∧
        ∑ p ∈ grp b, 1 / (p : ℝ) ≤ 2 * Real.log (6 / 5) := by
  have hE : Tendsto E₂p atTop (nhds 0) := (Asymptotics.isLittleO_one_iff ℝ).mp E₂p.bound'
  have hl : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hev : ∀ᶠ y in atTop, |E₂p y| < Real.log (6 / 5) / 4 := by
    have := (Metric.tendsto_nhds.mp hE) (Real.log (6 / 5) / 4) (by positivity)
    simpa [Real.dist_eq] using this
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hev
  refine ⟨Y, fun b hb hYb => ?_⟩
  set lo := Real.exp (3 / 2 * b)
  set hi := Real.exp (9 / 5 * b)
  have hlohi : lo ≤ hi := Real.exp_le_exp.mpr (by linarith)
  have hfl : ⌊lo⌋₊ ≤ ⌊hi⌋₊ := Nat.floor_le_floor hlohi
  have hsplit : ∑ p ∈ grp b, 1 / (p : ℝ) =
      (∑ p ∈ Finset.Ioc 0 ⌊hi⌋₊ with p.Prime, (1 : ℝ) / p) -
        ∑ p ∈ Finset.Ioc 0 ⌊lo⌋₊ with p.Prime, (1 : ℝ) / p := by
    rw [grp, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
    ring
  rw [hsplit, sum_prime_div_eq, sum_prime_div_eq]
  have hlogs : Real.log (Real.log hi) - Real.log (Real.log lo) = Real.log (6 / 5) := by
    simp only [hi, lo, Real.log_exp]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  have e1 := hY lo hYb
  have e2 := hY hi (hYb.trans hlohi)
  rw [abs_lt] at e1 e2
  constructor <;> nlinarith

end Erdos821.P7Band

end
end
