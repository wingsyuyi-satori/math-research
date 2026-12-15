module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU020
public import XUCommon

@[expose] public section

-- Source module Erdos821.P7Band.Geometry
section
/-! The prime-band family of `candidate_geometry`: dyadic P-groups in the gaps
between the Q-bands, gated to the empty family outside the eventual range. -/

noncomputable section
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Band
open Erdos821.Blueprint
open Erdos821.Blueprint.Analytic

/-! ## Real-variable facts -/

theorem T_tendsto : Tendsto T atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem L_eq_exp {x : ℝ} (hL : 0 < L x) : L x = Real.exp (T x) := by
  rw [T, Real.exp_log hL]

theorem L_rpow {x r : ℝ} (hL : 0 < L x) : L x ^ r = Real.exp (T x * r) := by
  rw [Real.rpow_def_of_pos hL, T]

/-- Pure dyadic bookkeeping for one group of a family. -/
theorem range_of {u A B y : ℝ} {m k n : ℕ} (hu : 0 < u) (hA : 0 < A) (hB : 0 < B)
    (hy : y = 9 / 5 * u / B) (hy1 : y < 2 ^ m) (hy2 : (2 : ℝ) ^ m ≤ 2 * y)
    (hN : (2 : ℝ) ^ n * A * (12 / 5) ≤ B) (hk : k < n) :
    A ≤ 3 / 2 * (u / 2 ^ (m + k)) ∧ 9 / 5 * (u / 2 ^ (m + k)) ≤ B := by
  have hyB : y * B = 9 / 5 * u := by rw [hy]; field_simp
  have hy0 : 0 < y := by rw [hy]; positivity
  have hpk : (2 : ℝ) ^ (m + k) ≤ 2 ^ m * 2 ^ n := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpm : (2 : ℝ) ^ m ≤ 2 ^ (m + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2mk : (0 : ℝ) < 2 ^ (m + k) := by positivity
  constructor
  · rw [mul_div_assoc', le_div_iff₀ h2mk]
    have h1 : A * 2 ^ (m + k) ≤ A * (2 * y * 2 ^ n) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      calc (2 : ℝ) ^ (m + k) ≤ 2 ^ m * 2 ^ n := hpk
        _ ≤ 2 * y * 2 ^ n := by gcongr
    have h2 : A * (2 * y * 2 ^ n) = 5 / 6 * y * (2 ^ n * A * (12 / 5)) := by ring
    have h3 : 5 / 6 * y * (2 ^ n * A * (12 / 5)) ≤ 5 / 6 * y * B := by
      apply mul_le_mul_of_nonneg_left hN; positivity
    nlinarith
  · rw [mul_div_assoc', div_le_iff₀ h2mk]
    have : B * y < B * 2 ^ (m + k) :=
      mul_lt_mul_of_pos_left (hy1.trans_le hpm) hB
    nlinarith

/-! ## Indices and the gate -/

/-- Number of groups in each family. -/
def nG (x : ℝ) : ℕ := ⌊T x / 20⌋₊

/-- Dyadic exponent `s L / 2^j`; equal to `BandData.scale` for ratio `2`. -/
def ex (s x : ℝ) (j : ℕ) : ℝ := s * L x / 2 ^ j

/-- First index of the family whose upper exponent limit is `L^β`. -/
def startIdx (s β x : ℝ) : ℕ := dyadicAbove (9 / 5 * (s * L x) / L x ^ β)

def rangeOK (s α β x : ℝ) (j : ℕ) : Prop :=
  L x ^ α ≤ 3 / 2 * ex s x j ∧ 9 / 5 * ex s x j ≤ L x ^ β

def good (s x : ℝ) : Prop :=
  1 < L x ∧ 0 < s ∧
  (∀ k < nG x, rangeOK s (1 / 10) (1 / 5) x (startIdx s (1 / 5) x + k)) ∧
  (∀ k < nG x, rangeOK s (3 / 10) (2 / 5) x (startIdx s (2 / 5) x + k))

theorem rangeOK_of {s α β x : ℝ} (hL : 1 < L x) (hs : 0 < s) (hT : 28 ≤ T x)
    (hy : 1 ≤ 9 / 5 * (s * L x) / L x ^ β) (hαβ : β = α + 1 / 10) :
    ∀ k < nG x, rangeOK s α β x (startIdx s β x + k) := by
  intro k hk
  have hL0 : 0 < L x := by linarith
  obtain ⟨hy1, hy2⟩ := dyadicAbove_spec hy
  have hT0 : 0 ≤ T x / 20 := by linarith
  have hn : (2 : ℝ) ^ nG x ≤ Real.exp (T x / 20) := by
    calc (2 : ℝ) ^ nG x ≤ Real.exp 1 ^ nG x := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (nG x) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (T x / 20) := Real.exp_le_exp.mpr (Nat.floor_le hT0)
  have he : (12 / 5 : ℝ) ≤ Real.exp (T x / 20) := by
    linarith [Real.add_one_le_exp (T x / 20)]
  have hN : (2 : ℝ) ^ nG x * L x ^ α * (12 / 5) ≤ L x ^ β := by
    rw [L_rpow hL0, L_rpow hL0]
    calc (2 : ℝ) ^ nG x * Real.exp (T x * α) * (12 / 5) ≤
          Real.exp (T x / 20) * Real.exp (T x * α) * Real.exp (T x / 20) := by gcongr
      _ = Real.exp (T x * β) := by
          rw [← Real.exp_add, ← Real.exp_add, hαβ]; congr 1; ring
  exact range_of (by positivity) (Real.rpow_pos_of_pos hL0 _) (Real.rpow_pos_of_pos hL0 _)
    rfl hy1 hy2 hN hk

theorem eventually_dyadic_start {c β : ℝ} (hc : 0 < c) (hβ : β < 1) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ c * L x / L x ^ β := by
  have ht : Tendsto (fun x => c * Real.exp ((1 - β) * T x)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (T_tendsto.const_mul_atTop (by linarith))).const_mul_atTop hc
  filter_upwards [ht.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x h1 hL
  have hL0 : 0 < L x := hL
  rw [L_rpow hL0, mul_div_assoc, L_eq_exp hL0, ← Real.exp_sub]
  convert h1 using 3
  ring

theorem eventually_good {s : ℝ} (hs : 0 < s) : ∀ᶠ x : ℝ in atTop, good s x := by
  have hc : 0 < 9 / 5 * s := by positivity
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
    T_tendsto.eventually_ge_atTop 28,
    eventually_dyadic_start hc (show (1 / 5 : ℝ) < 1 by norm_num),
    eventually_dyadic_start hc (show (2 / 5 : ℝ) < 1 by norm_num)] with x hL hT hyS hyB
  have hL' : 1 < L x := hL
  refine ⟨hL', hs, rangeOK_of hL' hs hT ?_ (by norm_num),
    rangeOK_of hL' hs hT ?_ (by norm_num)⟩
  · simpa only [mul_assoc] using hyS
  · simpa only [mul_assoc] using hyB

/-! ## The groups -/

def idx (s x : ℝ) (g : Fin (nG x + nG x)) : ℕ :=
  if (g : ℕ) < nG x then startIdx s (1 / 5) x + g else startIdx s (2 / 5) x + (g - nG x)

def smallSet (n : ℕ) : Finset (Fin (n + n)) := Finset.univ.filter fun g => (g : ℕ) < n

theorem mem_smallSet {n : ℕ} {g : Fin (n + n)} : g ∈ smallSet n ↔ (g : ℕ) < n := by
  simp [smallSet]

theorem card_smallSet (n : ℕ) : (smallSet n).card = n := by
  rw [smallSet, Fin.card_filter_val_lt]; omega

theorem card_bigSet (n : ℕ) : (Finset.univ \ smallSet n).card = n := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_smallSet]; omega

theorem idx_range {s x : ℝ} (h : good s x) (g : Fin (nG x + nG x)) :
    if (g : ℕ) < nG x then rangeOK s (1 / 10) (1 / 5) x (idx s x g)
    else rangeOK s (3 / 10) (2 / 5) x (idx s x g) := by
  obtain ⟨-, -, hS, hB⟩ := h
  by_cases hg : (g : ℕ) < nG x
  · simp only [hg, ↓reduceIte, idx]; exact hS _ hg
  · simp only [hg, ↓reduceIte, idx]; exact hB _ (by omega)

theorem small_le {s x : ℝ} {j : ℕ} {p : ℕ} (hr : rangeOK s (1 / 10) (1 / 5) x j)
    (hp : p ∈ grp (ex s x j)) : (p : ℝ) ≤ Real.exp (L x ^ (1 / 5 : ℝ)) :=
  (mem_grp.mp hp).2.2.trans (Real.exp_le_exp.mpr hr.2)

theorem big_gt {s x : ℝ} {j : ℕ} {p : ℕ} (hr : rangeOK s (3 / 10) (2 / 5) x j)
    (hp : p ∈ grp (ex s x j)) : Real.exp (L x ^ (3 / 10 : ℝ)) < p :=
  (Real.exp_le_exp.mpr hr.1).trans_lt (mem_grp.mp hp).2.1

theorem grp_disjoint' {s x : ℝ} (hu : 0 < s * L x) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (grp (ex s x i)) (grp (ex s x j)) :=
  grp_disjoint hu hij

theorem mixed_disjoint {s x : ℝ} (hL : 1 < L x) {i j : ℕ}
    (hi : rangeOK s (1 / 10) (1 / 5) x i) (hj : rangeOK s (3 / 10) (2 / 5) x j) :
    Disjoint (grp (ex s x i)) (grp (ex s x j)) := by
  refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
  have h1 := small_le hi hpi
  have h2 := big_gt hj hpj
  have h3 : Real.exp (L x ^ (1 / 5 : ℝ)) < Real.exp (L x ^ (3 / 10 : ℝ)) :=
    Real.exp_lt_exp.mpr (Real.rpow_lt_rpow_of_exponent_lt hL (by norm_num))
  linarith

def mkGroups (s x : ℝ) (h : good s x) : PrimeGroups where
  size := nG x + nG x
  primes g := grp (ex s x (idx s x g))
  small := smallSet (nG x)
  prime g p hp := (mem_grp.mp hp).1
  disjoint g g' hgg' := by
    have hL : 1 < L x := h.1
    have hu : 0 < s * L x := mul_pos h.2.1 (by linarith)
    have rg := idx_range h g
    have rg' := idx_range h g'
    have hne : (g : ℕ) ≠ g' := fun e => hgg' (Fin.ext e)
    by_cases hg : (g : ℕ) < nG x <;> by_cases hg' : (g' : ℕ) < nG x <;>
      simp only [hg, hg', ↓reduceIte] at rg rg'
    · apply grp_disjoint' hu
      simp only [idx, hg, hg', ↓reduceIte]; omega
    · exact mixed_disjoint hL rg rg'
    · exact (mixed_disjoint hL rg' rg).symm
    · apply grp_disjoint' hu
      simp only [idx, hg, hg', ↓reduceIte]; omega

def emptyGroups : PrimeGroups where
  size := 0
  primes := Fin.elim0
  small := ∅
  prime g := g.elim0
  disjoint g := g.elim0

def groups (s x : ℝ) : PrimeGroups :=
  if h : good s x then mkGroups s x h else emptyGroups

theorem groups_eq {s x : ℝ} (h : good s x) : groups s x = mkGroups s x h := by
  simp only [groups, h, ↓reduceDIte]

end Erdos821.P7Band

end
end

-- Source module Erdos821.P7Band.Proof
section
/-! Proof of `Erdos821.P7Core.BandGeometryTask`: the explicit prime-band family. -/

noncomputable section
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Band
open Erdos821.Blueprint
open Erdos821.Blueprint.Analytic

/-- The fixed candidate geometry. -/
def geom : Geometry where
  a := 1 / 10
  b := 1 / 5
  c := 3 / 10
  d := 2 / 5
  c₀ := 1 / 40
  C₀ := 1 / 20
  vmin := Real.log (6 / 5) / 2
  vmax := 2 * Real.log (6 / 5)
  q := 1 / 2
  ell := 1
  ordered := by norm_num
  positive := by
    have := Real.log_pos (show (1 : ℝ) < 6 / 5 by norm_num)
    exact ⟨by norm_num, by norm_num, by positivity, by linarith⟩
  damping := by norm_num
  marks := le_rfl

/-- The band family for a given `r₀`. -/
def bandData (r₀ : ℕ) : BandData where
  geometry := geom
  groups := groups (1 / ((r₀ : ℝ) * (1 + 6 / 5)))
  r₀ := r₀
  c₁ := 1
  c₂ := 6 / 5
  s' := 1 / ((r₀ : ℝ) * (1 + 6 / 5))
  ratio := 2
  last := P7Core.lastBand (1 / ((r₀ : ℝ) * (1 + 6 / 5)))

theorem band_mem {D : BandData} (hc₁ : D.c₁ = 1) (hc₂ : D.c₂ = 6 / 5) (hratio : D.ratio = 2)
    {x : ℝ} {j p : ℕ} (hp : p ∈ D.band x j) :
    Real.exp (D.s' * L x / 2 ^ j) ≤ p ∧ (p : ℝ) ≤ Real.exp (6 / 5 * (D.s' * L x / 2 ^ j)) := by
  simp only [BandData.band, BandData.scale, hc₁, hc₂, hratio, one_mul, Finset.mem_filter,
    Finset.mem_Icc] at hp
  exact ⟨Nat.ceil_le.mp hp.1.1, (Nat.le_floor_iff (Real.exp_pos _).le).mp hp.1.2⟩

theorem admissible_of {s x : ℝ} (h : good s x) (hT : 40 ≤ T x) {Y : ℝ}
    (hYmass : ∀ b : ℝ, 0 < b → Y ≤ Real.exp (3 / 2 * b) →
      Real.log (6 / 5) / 2 ≤ ∑ p ∈ grp b, 1 / (p : ℝ) ∧
        ∑ p ∈ grp b, 1 / (p : ℝ) ≤ 2 * Real.log (6 / 5))
    (hY : Y ≤ L x ^ (1 / 10 : ℝ)) :
    Admissible geom x (mkGroups s x h) := by
  have hL : 1 < L x := h.1
  have hL0 : 0 < L x := by linarith
  have hcount : (1 / 40 : ℝ) * T x ≤ (nG x : ℝ) ∧ (nG x : ℝ) ≤ 1 / 20 * T x := by
    have h1 := Nat.lt_floor_add_one (T x / 20)
    have h2 := Nat.floor_le (show 0 ≤ T x / 20 by linarith)
    simp only [nG]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change _ ≤ ((smallSet (nG x)).card : ℝ) ∧ ((smallSet (nG x)).card : ℝ) ≤ _
    rw [card_smallSet]; exact hcount
  · change _ ≤ ((Finset.univ \ smallSet (nG x)).card : ℝ) ∧
      ((Finset.univ \ smallSet (nG x)).card : ℝ) ≤ _
    rw [card_bigSet]; exact hcount
  · intro g
    have rg := idx_range h g
    have hlow : L x ^ (1 / 10 : ℝ) ≤ 3 / 2 * ex s x (idx s x g) := by
      split_ifs at rg with hg
      · exact rg.1
      · exact (Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)).trans rg.1
    have hpos : 0 < ex s x (idx s x g) := by
      have := Real.rpow_pos_of_pos hL0 (1 / 10 : ℝ); linarith
    have hYb : Y ≤ Real.exp (3 / 2 * ex s x (idx s x g)) := by
      have := Real.add_one_le_exp (3 / 2 * ex s x (idx s x g))
      linarith
    exact hYmass _ hpos hYb
  · intro g p hp
    have rg := idx_range h g
    change p ∈ grp (ex s x (idx s x g)) at hp
    obtain ⟨-, h1, h2⟩ := mem_grp.mp hp
    by_cases hg : (g : ℕ) < nG x
    · have hm : g ∈ (mkGroups s x h).small := mem_smallSet.mpr hg
      simp only [hm, hg, ↓reduceIte] at rg ⊢
      exact ⟨(Real.exp_le_exp.mpr rg.1).trans h1.le, h2.trans (Real.exp_le_exp.mpr rg.2)⟩
    · have hm : g ∉ (mkGroups s x h).small := fun h' => hg (mem_smallSet.mp h')
      simp only [hm, hg, ↓reduceIte] at rg ⊢
      exact ⟨(Real.exp_le_exp.mpr rg.1).trans h1.le, h2.trans (Real.exp_le_exp.mpr rg.2)⟩
  · intro g _
    refine ⟨((⌊Real.exp (3 / 2 * ex s x (idx s x g))⌋₊ + 1 : ℕ) : ℝ),
      Real.exp (9 / 5 * ex s x (idx s x g)), fun p => ?_⟩
    change p ∈ grp (ex s x (idx s x g)) ↔ _
    rw [mem_grp, Nat.cast_le, Nat.add_one_le_iff, Nat.floor_lt (Real.exp_pos _).le]

theorem _root_.Erdos821.P7Core.BandGeometryTask_proof : Erdos821.P7Core.BandGeometryTask := by
  intro r₀ hr₀
  set s : ℝ := 1 / ((r₀ : ℝ) * (1 + 6 / 5)) with hs_def
  have hr : (6 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hs : 0 < s := by positivity
  have hlast := P7Core.lastBand_scale_bounds s hs
  refine ⟨bandData r₀, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · obtain ⟨Y, hYmass⟩ := grp_mass_eventually
    have hY : ∀ᶠ x : ℝ in atTop, Y ≤ L x ^ (1 / 10 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop).eventually_ge_atTop Y
    have hc₂s : (6 / 5 : ℝ) * s < 1 / 4 := by
      have hpos : 0 < (r₀ : ℝ) * (1 + 6 / 5) := by positivity
      have : (6 / 5 : ℝ) * s = (6 / 5) / ((r₀ : ℝ) * (1 + 6 / 5)) := by rw [hs_def]; ring
      rw [this, div_lt_iff₀ hpos]
      linarith
    refine ⟨show 1 ≤ r₀ by omega, show (0 : ℝ) < 1 by norm_num,
      show (1 : ℝ) < 6 / 5 by norm_num, hs, show (1 : ℝ) < 2 by norm_num, hc₂s,
      show ((r₀ : ℝ) - 1) * 1 / 2 ≥ 6 / 5 + 1 by linarith,
      P7Core.lastBand_tendsto s hs, 20, 40, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_good hs, T_tendsto.eventually_ge_atTop 40, hY, hlast,
      Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hg hT hYx hl hL
    have hu : 0 < s * L x := mul_pos hs (by change 0 < Real.log x; linarith)
    have hadm := admissible_of hg hT hYmass hYx
    rw [← groups_eq hg] at hadm
    have hbg : ∀ j : ℕ, ∀ g : Fin (groups s x).size,
        Disjoint ((bandData r₀).band x j) ((groups s x).primes g) := by
      rw [groups_eq hg]
      intro j g
      refine Finset.disjoint_left.mpr fun p hp hq => ?_
      obtain ⟨h1, h2⟩ := band_mem (D := bandData r₀) rfl rfl rfl hp
      exact band_grp_disjoint hu j (idx s x g) h1 h2 hq
    exact ⟨hadm, hl.1, hl.2.2.le,
      fun i _ j _ hij => P7Core.bands_disjoint (bandData r₀) x rfl rfl rfl hu i j hij,
      fun j _ g => hbg j g⟩
  · filter_upwards [hlast] with x hl
    refine ⟨?_, ?_⟩
    · rw [show (bandData r₀).c₁ = 1 from rfl, one_mul]; exact hl.1
    · rw [show (bandData r₀).c₁ = 1 from rfl, one_mul]; exact hl.2.1

end Erdos821.P7Band

/-- The owned blueprint goal follows. -/
example : Erdos821.Blueprint.candidate_geometry_statement :=
  Erdos821.P7Core.candidateGeometryTask_closes Erdos821.P7Core.BandGeometryTask_proof

end
end

-- Source module Erdos821.P7.Geometry
section
namespace Erdos821.Blueprint

/-- Exact closure of the frozen P7 geometry statement using the explicit
prime-group construction and the early candidate parameters. -/
theorem candidate_geometry_proof : Erdos821.Blueprint.candidate_geometry_statement :=
  Erdos821.P7Core.candidateGeometryTask_closes Erdos821.P7Core.BandGeometryTask_proof

example : Erdos821.Blueprint.candidate_geometry_statement := @candidate_geometry_proof

end Erdos821.Blueprint

end

-- Source module Erdos821.P7.Positivity
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P7Core
open Erdos821.Blueprint
open Erdos821.Blueprint.Analytic

theorem groupMass_nonneg (G : PrimeGroups) (g : Fin G.size) : 0 ≤ mass G g := by
  apply Finset.sum_nonneg
  intro p _
  exact div_nonneg zero_le_one (Nat.cast_nonneg p)

theorem markWeight_nonneg (G : PrimeGroups) (q : ℝ) (hq : 0 ≤ q)
    (t : Fin G.size → ℕ) (n : ℕ) : 0 ≤ markWeight G q t n := by
  unfold markWeight
  apply mul_nonneg (zpow_nonneg hq _)
  apply Finset.prod_nonneg
  intro g _
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (groupMass_nonneg G g) _)

theorem bandCoefficient_nonneg (D : BandData) (x : ℝ) (jstar v : ℕ) :
    0 ≤ D.aQ x jstar v := by
  unfold BandData.aQ
  positivity

theorem weighted_nonneg (C : CandidateData) (hq : 0 ≤ C.bands.geometry.q)
    (hpsi : ∀ y, 0 ≤ C.psi y) (x : ℝ) (jstar u : ℕ) :
    0 ≤ C.weighted x jstar u := by
  apply mul_nonneg _ (hpsi _)
  exact mul_nonneg (bandCoefficient_nonneg _ _ _ _)
    (markWeight_nonneg _ _ hq _ _)

theorem geometry_weighted_nonneg (C : CandidateData) (δ : ℝ) (hC : C.Geometry δ)
    (x : ℝ) (jstar u : ℕ) : 0 ≤ C.weighted x jstar u := by
  rcases hC with ⟨_, _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _, _,
    _, _, hpsi, _⟩
  apply weighted_nonneg C _ hpsi x jstar u
  rw [hq]
  norm_num

theorem weighted_interval_support (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2)
    (x : ℝ) (hx : 0 < x) (jstar u : ℕ) (hu : C.weighted x jstar u ≠ 0) :
    x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x := by
  have hne : C.psi ((u : ℝ) / x) ≠ 0 := (mul_ne_zero_iff.mp hu).2
  have hmem := hpsi hne
  exact ⟨by linarith [(le_div_iff₀ hx).mp hmem.1],
    (div_le_iff₀ hx).mp hmem.2⟩

end Erdos821.P7Core

end
end

-- Source module Erdos821.S56.BlueprintInvariant
section
noncomputable section
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def groupPrimes (G : PrimeGroups) : Finset ℕ := Finset.univ.biUnion G.primes

def GroupFree (G : PrimeGroups) (e : ℕ) : Prop :=
  ∀ p ∈ groupPrimes G, ¬p ∣ e

private theorem factorization_zero_of_not_mem (n p : ℕ) (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  exact Finsupp.notMem_support_iff.mp hp

/-- Extending a prime-factor product only inserts factors of exponent zero. -/
private theorem factorization_product_extend (n : ℕ) (hn : n ≠ 0)
    (s : Finset ℕ) (hs : n.primeFactors ⊆ s) :
    (∏ p ∈ s, p ^ n.factorization p) = n := by
  calc
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      symm
      apply Finset.prod_subset hs
      intro p _ hp
      rw [factorization_zero_of_not_mem n p hp, pow_zero]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- Multiplication by a group-free factor preserves the literal blueprint
outside part, including arbitrary prime-power multiplicities. -/
theorem groupFreePart_mul (G : PrimeGroups) (e h : ℕ)
    (he : 0 < e) (hh : 0 < h) (hfree : GroupFree G e) :
    groupFreePart G (e * h) = e * groupFreePart G h := by
  classical
  let s := (e * h).primeFactors \ groupPrimes G
  have hes : e.primeFactors ⊆ s := by
    intro p hp
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, ?_⟩
    · rw [Nat.primeFactors_mul he.ne' hh.ne']
      exact Finset.mem_union_left _ hp
    · intro hpg
      exact hfree p hpg (Nat.dvd_of_mem_primeFactors hp)
  have hhs : h.primeFactors \ groupPrimes G ⊆ s := by
    intro p hp
    obtain ⟨hph, hpg⟩ := Finset.mem_sdiff.mp hp
    apply Finset.mem_sdiff.mpr
    rw [Nat.primeFactors_mul he.ne' hh.ne']
    exact ⟨Finset.mem_union_right _ hph, hpg⟩
  change (∏ p ∈ s, p ^ (e * h).factorization p) =
    e * ∏ p ∈ h.primeFactors \ groupPrimes G, p ^ h.factorization p
  simp_rw [Nat.factorization_mul he.ne' hh.ne', Finsupp.add_apply, pow_add]
  rw [Finset.prod_mul_distrib, factorization_product_extend e he.ne' s hes]
  congr 1
  symm
  apply Finset.prod_subset hhs
  intro p hp hpnot
  have hpn : p ∉ h.primeFactors := by
    intro hph
    exact hpnot (Finset.mem_sdiff.mpr ⟨hph, (Finset.mem_sdiff.mp hp).2⟩)
  rw [factorization_zero_of_not_mem h p hpn, pow_zero]

theorem omegaGroup_mul (G : PrimeGroups) (e h : ℕ) (hfree : GroupFree G e)
    (g : Fin G.size) : omegaGroup G g (e * h) = omegaGroup G g h := by
  classical
  unfold omegaGroup
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hpg : p ∈ groupPrimes G := Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hp⟩
    exact ⟨hp, ((G.prime g p hp).dvd_mul.mp hdvd).resolve_left (hfree p hpg)⟩
  · rintro ⟨hp, hdvd⟩
    exact ⟨hp, dvd_mul_of_dvd_right hdvd e⟩

theorem markWeight_mul (G : PrimeGroups) (e h : ℕ) (hfree : GroupFree G e)
    (q : ℝ) (t : Fin G.size → ℕ) :
    markWeight G q t (e * h) = markWeight G q t h := by
  have hω : omega G (e * h) = omega G h := by
    unfold omega
    exact Finset.sum_congr rfl (fun g _ => omegaGroup_mul G e h hfree g)
  simp_rw [markWeight, hω, omegaGroup_mul G e h hfree]


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.Allocation
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- A branch assigns only pure-prime slots to its small factor e. -/
def allocationFactor (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : D.Slot x → Bool) : ℕ :=
  ∏ s, if delta s then (z s).val else 1

theorem slot_value_pos (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (s : D.Slot x) : 0 < (z s).val := by
  have hmem := (z s).property
  have hlo : ⌈Real.exp (D.c₁ * D.scale x s.1.val)⌉₊ ≤ (z s).val := by
    unfold BandData.slotValues at hmem
    split_ifs at hmem
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
  have hr : 0 < ((z s).val : ℝ) :=
    (Real.exp_pos _).trans_le (Nat.ceil_le.mp hlo)
  exact_mod_cast hr

theorem allocation_pos (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : D.Slot x → Bool) :
    0 < allocationFactor D z delta := by
  unfold allocationFactor
  apply Finset.prod_pos
  intro s _
  cases delta s
  · simp
  · simpa using slot_value_pos D z s

theorem allocation_product (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : D.Slot x → Bool) :
    allocationFactor D z delta * allocationFactor D z (fun s => !delta s) =
      D.listProduct z := by
  rw [allocationFactor, allocationFactor, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  cases delta s <;> simp

theorem groupFree_prod {ι : Type*} (G : PrimeGroups) (s : Finset ι) (f : ι → ℕ)
    (hfree : ∀ i ∈ s, GroupFree G (f i)) : GroupFree G (∏ i ∈ s, f i) := by
  intro p hp
  obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
  apply (G.prime g p hpg).prime.not_dvd_finsetProd
  intro i hi
  exact hfree i hi p hp

theorem allocation_groupFree (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : D.Slot x → Bool)
    (hdisjoint : ∀ j ≤ D.last x, ∀ g,
      Disjoint (D.band x j) ((D.groups x).primes g))
    (hexcept : ∀ s, s.1.val = jstar → s.2.val = 0 → delta s = false) :
    GroupFree (D.groups x) (allocationFactor D z delta) := by
  unfold allocationFactor
  apply groupFree_prod
  intro s _
  by_cases hd : delta s = true
  · rw [hd]
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hnexception : ¬(s.1.val = jstar ∧ s.2.val = 0) := by
      rintro ⟨hs1, hs2⟩
      have hfalse := hexcept s hs1 hs2
      simp [hd] at hfalse
    have hz : (z s).val ∈ D.band x s.1.val := by
      have hmem := (z s).property
      simpa only [BandData.slotValues, if_neg hnexception] using hmem
    have hzprime : ((z s).val).Prime := (Finset.mem_filter.mp hz).2
    intro p hp hdiv
    obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
    have heq : p = (z s).val := (Nat.prime_dvd_prime_iff_eq
      ((D.groups x).prime g p hpg) hzprime).mp hdiv
    subst p
    exact Finset.disjoint_left.mp (hdisjoint s.1.val (by omega) g) hz hpg
  · have hd' : delta s = false := Bool.eq_false_iff.mpr hd
    rw [hd']
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro p hp hdiv
    obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
    exact ((D.groups x).prime g p hpg).not_dvd_one hdiv


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.BandSize
section
noncomputable section
open Filter
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem tendsto_L : Tendsto L atTop atTop := Real.tendsto_log_atTop

theorem tendsto_T : Tendsto T atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L

/-- The terminal scale forces O(T) bands. Its constant depends on the fixed
band data alone, before K₀ and every separation precision. -/
theorem band_count_bound (D : BandData) (hD : D.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ((D.last x + 1 : ℕ) : ℝ) ≤ C * T x := by
  obtain ⟨hr, hc1, hc12, hs, hratio, hsmall, hroom, hlast, cmin, cmax,
    hcmin, hcmax, hevent⟩ := hD
  have hlogratio : 0 < Real.log D.ratio := Real.log_pos hratio
  let C : ℝ := 2 / Real.log D.ratio + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hlarge : ∀ᶠ x : ℝ in atTop,
      max 1 (Real.log (D.s' / cmin)) ≤ T x :=
    tendsto_T.eventually (eventually_ge_atTop _)
  filter_upwards [hevent, hlarge, tendsto_L.eventually (eventually_ge_atTop 1)] with x hx hTx hL1
  have hT1 : 1 ≤ T x := (le_max_left _ _).trans hTx
  have hlogconst : Real.log (D.s' / cmin) ≤ T x := (le_max_right _ _).trans hTx
  have hL : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  have hscale : cmin * T x ≤ D.s' * L x / D.ratio ^ D.last x := hx.2.1
  have hpow : D.ratio ^ D.last x ≤ (D.s' / cmin) * L x := by
    have hbase := (le_div_iff₀ (pow_pos (by linarith : 0 < D.ratio) _)).mp hscale
    have hTc : cmin ≤ cmin * T x := by nlinarith
    calc
      D.ratio ^ D.last x ≤ (D.s' * L x) / cmin := by
        apply (le_div_iff₀ hcmin).mpr
        calc
          D.ratio ^ D.last x * cmin ≤ (cmin * T x) * D.ratio ^ D.last x := by
            simpa [mul_comm] using mul_le_mul_of_nonneg_right hTc
              (pow_pos (by linarith : 0 < D.ratio) (D.last x)).le
          _ ≤ D.s' * L x := hbase
      _ = (D.s' / cmin) * L x := by ring
  have hpowlog := Real.log_le_log (pow_pos (by linarith : 0 < D.ratio) _) hpow
  rw [Real.log_pow, Real.log_mul (by positivity : D.s' / cmin ≠ 0) hL.ne'] at hpowlog
  have hindex : (D.last x : ℝ) ≤ 2 * T x / Real.log D.ratio := by
    apply (le_div_iff₀ hlogratio).mpr
    change (D.last x : ℝ) * Real.log D.ratio ≤ _
    change (D.last x : ℝ) * Real.log D.ratio ≤ Real.log (D.s' / cmin) + T x at hpowlog
    linarith
  dsimp [C]
  push_cast
  calc
    (D.last x : ℝ) + 1 ≤ 2 * T x / Real.log D.ratio + T x := by linarith
    _ = _ := by ring


/-- A fixed cost per slot becomes a fixed power of L when there are O(T) slots. -/
theorem polylog_of_loglog_count (x C M : ℝ) (n : ℕ) (hL : 0 < L x)
    (hM : 1 ≤ M) (hn : (n : ℝ) ≤ C * T x) :
    M ^ n ≤ L x ^ (C * Real.log M) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  calc
    M ^ n = Real.exp (Real.log M * (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hMpos]
    _ ≤ Real.exp (Real.log M * (C * T x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hlogM)
    _ = L x ^ (C * Real.log M) := by
      rw [Real.rpow_def_of_pos hL]
      congr 1
      unfold T
      ring

theorem band_factorial_bound (D : BandData) (hD : D.Valid) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      (D.r₀.factorial : ℝ) ^ (D.last x + 1) ≤ L x ^ C := by
  obtain ⟨C, hC, hevent⟩ := band_count_bound D hD
  refine ⟨C * Real.log D.r₀.factorial, ?_⟩
  filter_upwards [hevent, tendsto_L.eventually (eventually_gt_atTop 0)] with x hx hL
  exact polylog_of_loglog_count x C D.r₀.factorial _ hL
    (by exact_mod_cast Nat.factorial_pos D.r₀) hx


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.SlotBounds
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem slot_value_bounds (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (s : D.Slot x) :
    Real.exp (D.c₁ * D.scale x s.1.val) ≤ (z s).val ∧
      ((z s).val : ℝ) ≤ Real.exp (D.c₂ * D.scale x s.1.val) := by
  have hmem := (z s).property
  have hb : ⌈Real.exp (D.c₁ * D.scale x s.1.val)⌉₊ ≤ (z s).val ∧
      (z s).val ≤ ⌊Real.exp (D.c₂ * D.scale x s.1.val)⌋₊ := by
    unfold BandData.slotValues at hmem
    split_ifs at hmem
    · exact Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1
    · exact Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1
  exact ⟨Nat.ceil_le.mp hb.1, (Nat.le_floor_iff (Real.exp_pos _).le).mp hb.2⟩

theorem slot_log_bounds (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (s : D.Slot x) :
    D.c₁ * D.scale x s.1.val ≤ Real.log (z s).val ∧
      Real.log (z s).val ≤ D.c₂ * D.scale x s.1.val := by
  obtain ⟨hlo, hhi⟩ := slot_value_bounds D z s
  have hp : (0 : ℝ) < (z s).val := by exact_mod_cast slot_value_pos D z s
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
  · simpa only [Real.log_exp] using Real.log_le_log hp hhi

theorem scale_pos (D : BandData) (hD : D.Valid) (x : ℝ) (hL : 0 < L x) (j : ℕ) :
    0 < D.scale x j := by
  have hs := hD.2.2.2.1
  have hratio : 0 < D.ratio := zero_lt_one.trans hD.2.2.2.2.1
  exact div_pos (mul_pos hs hL) (pow_pos hratio _)

theorem log_allocation (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : D.Slot x → Bool) :
    Real.log (allocationFactor D z delta) =
      ∑ s, if delta s then Real.log (z s).val else 0 := by
  have hp (s : D.Slot x) : (0 : ℝ) < (z s).val := by
    exact_mod_cast slot_value_pos D z s
  simp only [allocationFactor, Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro s _
    cases delta s <;> simp
  · intro s _
    cases delta s <;> simp [hp s, (hp s).ne']


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.HarmonicQ
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint

/-- The literal labelled-list harmonic mass factors slot by slot. -/
theorem tuple_harmonic_factorization (D : BandData) (x : ℝ) (jstar : ℕ) :
    (∑ z : D.Lists x jstar, (D.listProduct z : ℝ)⁻¹) =
      ∏ s : D.Slot x, ∑ v ∈ D.slotValues x jstar s, (v : ℝ)⁻¹ := by
  calc
    _ = ∑ z : D.Lists x jstar, ∏ s, ((z s).val : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [BandData.listProduct, Nat.cast_prod, Finset.prod_inv_distrib]
    _ = ∏ s : D.Slot x, ∑ v : D.SlotValue x jstar s, (v.val : ℝ)⁻¹ :=
      (Fintype.prod_sum (fun s (v : D.SlotValue x jstar s) => (v.val : ℝ)⁻¹)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro s _
      exact Finset.sum_coe_sort (D.slotValues x jstar s) (fun v : ℕ => (v : ℝ)⁻¹)

/-- Every finite ordinary product range is dominated by harmonicQ. -/
theorem harmonic_aQ_le (D : BandData) (x : ℝ) (jstar N : ℕ) :
    (∑ v ∈ Finset.Icc 1 N, D.aQ x jstar v / v) ≤ D.harmonicQ x jstar := by
  have hcard (v : ℕ) :
      ((Finset.univ.filter (fun z : D.Lists x jstar => D.listProduct z = v)).card : ℝ) / v =
        ∑ z : D.Lists x jstar, if D.listProduct z = v then (v : ℝ)⁻¹ else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  simp only [BandData.aQ, mul_div_assoc]
  rw [← Finset.mul_sum]
  rw [BandData.harmonicQ, ← tuple_harmonic_factorization]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [hcard]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · positivity


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.GroupParts
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def groupPart (G : PrimeGroups) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors ∩ groupPrimes G, p ^ n.factorization p

theorem groupPart_mul_freePart (G : PrimeGroups) (n : ℕ) (hn : 0 < n) :
    groupPart G n * groupFreePart G n = n := by
  have hd : Disjoint (n.primeFactors ∩ groupPrimes G) (n.primeFactors \ groupPrimes G) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (Finset.mem_sdiff.mp hp').2 (Finset.mem_inter.mp hp).2
  have hu : n.primeFactors ∩ groupPrimes G ∪ (n.primeFactors \ groupPrimes G) =
      n.primeFactors := by ext p; simp; tauto
  change (∏ p ∈ n.primeFactors ∩ groupPrimes G, p ^ n.factorization p) *
    (∏ p ∈ n.primeFactors \ groupPrimes G, p ^ n.factorization p) = n
  rw [← Finset.prod_union hd, hu]
  exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm

theorem groupFreePart_pos (G : PrimeGroups) (n : ℕ) : 0 < groupFreePart G n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) _

theorem groupPart_pos (G : PrimeGroups) (n : ℕ) : 0 < groupPart G n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1) _

theorem groupFreePart_dvd (G : PrimeGroups) (n : ℕ) (hn : 0 < n) :
    groupFreePart G n ∣ n := by
  refine ⟨groupPart G n, ?_⟩
  simpa [mul_comm] using (groupPart_mul_freePart G n hn).symm

theorem groupFreePart_groupFree (G : PrimeGroups) (n : ℕ) :
    GroupFree G (groupFreePart G n) := by
  intro p hp
  obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
  have hpprime := G.prime g p hpg
  apply hpprime.prime.not_dvd_finsetProd
  intro q hq hdiv
  have hqprime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
  have heq : p = q := Nat.prime_eq_prime_of_dvd_pow hpprime hqprime hdiv
  exact (Finset.mem_sdiff.mp hq).2 (heq ▸ hp)

theorem groupFreePart_eq_self (G : PrimeGroups) (n : ℕ) (hn : 0 < n)
    (hfree : GroupFree G n) : groupFreePart G n = n := by
  have hp : groupFreePart G 1 = 1 := by simp [groupFreePart]
  simpa [hp] using groupFreePart_mul G n 1 hn (by norm_num) hfree


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.GroupComponents
section
noncomputable section
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint.Analytic

theorem group_components (G : PrimeGroups) (u : ℕ) (hu : 0 < u) (q : ℝ)
    (t : Fin G.size → ℕ) :
    groupFreePart G u * groupPart G u = u ∧
      groupFreePart G (groupPart G u) = 1 ∧
      markWeight G q t u = markWeight G q t (groupPart G u) := by
  have hfree := groupFreePart_groupFree G u
  have hfp := groupFreePart_pos G u
  have hgp := groupPart_pos G u
  have hprod : groupFreePart G u * groupPart G u = u := by
    simpa only [mul_comm] using groupPart_mul_freePart G u hu
  have hparts := groupFreePart_mul G (groupFreePart G u) (groupPart G u) hfp hgp hfree
  rw [hprod] at hparts
  have hpure : groupFreePart G (groupPart G u) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hfp
    simpa only [mul_one] using hparts.symm
  have hweight := markWeight_mul G (groupFreePart G u) (groupPart G u) hfree q t
  rw [hprod] at hweight
  exact ⟨hprod, hpure, hweight⟩

theorem groupPart_dvd (G : PrimeGroups) (u : ℕ) (hu : 0 < u) : groupPart G u ∣ u :=
  ⟨groupFreePart G u, (groupPart_mul_freePart G u hu).symm⟩


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.RoughFree
section
noncomputable section
open Filter
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- Every group prime lies below the compulsory roughness threshold. -/
theorem group_primes_lt_W (P : Geometry) :
    ∀ᶠ x : ℝ in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ p ∈ groupPrimes G, (p : ℝ) < W x := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 1)] with x hL
  intro G hG p hp
  obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hs, hb, hm, hpr, hi⟩ := hG
  have hpd : (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
    have h := hpr g p hpg
    split_ifs at h
    · have hbd : P.b < P.d := P.ordered.2.2.1.trans P.ordered.2.2.2.1
      have hpow := Real.rpow_le_rpow_of_exponent_le hL.le hbd.le
      exact h.2.trans (Real.exp_le_exp.mpr hpow)
    · exact h.2
  have hd : P.d < (1 / 2 : ℝ) := by linarith [P.ordered.2.2.2.2]
  have hroot : L x ^ P.d < Real.sqrt (L x) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hL hd
  exact hpd.trans_lt (Real.exp_lt_exp.mpr hroot)

theorem rough_groupFree (G : PrimeGroups) (x : ℝ) (n : ℕ)
    (hg : ∀ p ∈ groupPrimes G, (p : ℝ) < W x) (hn : rough (W x) n) :
    GroupFree G n := by
  intro p hp hdvd
  obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
  exact (not_lt_of_ge (hg p hp).le) (hn.2 p (G.prime g p hpg) hdvd)

theorem eventually_rough_groupFree (P : Geometry) :
    ∀ᶠ x : ℝ in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ n : ℕ, rough (W x) n → GroupFree G n := by
  filter_upwards [group_primes_lt_W P] with x hx
  intro G hG n hn
  exact rough_groupFree G x n (hx G hG) hn


end Erdos821.S56Core

end
end

-- Source module Erdos821.P7.LiteralMass
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- Reindex the literal fibers without discarding repeated labelled lists. -/
theorem aQ_test_sum (D : BandData) (x : ℝ) (jstar : ℕ)
    (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ v ∈ s, D.aQ x jstar v * f v) =
      ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ *
        ∑ z : D.Lists x jstar, if D.listProduct z ∈ s then f (D.listProduct z) else 0 := by
  have hf (v : ℕ) :
      ((Finset.univ.filter (fun z : D.Lists x jstar => D.listProduct z = v)).card : ℝ) * f v =
        ∑ z : D.Lists x jstar, if D.listProduct z = v then f v else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
  simp only [BandData.aQ, mul_assoc, hf, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simpa only [eq_comm] using Finset.sum_ite_eq' s (D.listProduct z) f

/-- The coefficient harmonic sum on its complete finite support is exactly HQ. -/
theorem harmonicQ_eq_image_sum (D : BandData) (x : ℝ) (jstar : ℕ) :
    (∑ v ∈ Finset.univ.image (fun z : D.Lists x jstar => D.listProduct z),
      D.aQ x jstar v / v) = D.harmonicQ x jstar := by
  simp only [div_eq_mul_inv]
  rw [aQ_test_sum]
  have hm (z : D.Lists x jstar) :
      D.listProduct z ∈ Finset.univ.image (fun z : D.Lists x jstar => D.listProduct z) :=
    Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
  simp only [hm, ite_true]
  rw [Erdos821.S56Core.tuple_harmonic_factorization]
  rfl

theorem listProduct_pos (D : BandData) {x : ℝ} {jstar : ℕ} (z : D.Lists x jstar) :
    0 < D.listProduct z := by
  exact Finset.prod_pos (fun s _ => Erdos821.S56Core.slot_value_pos D z s)

/-- Disjoint pure bands and the roughness threshold make the full Q-list
group-free, including the exceptional slot. -/
theorem listProduct_groupFree (D : BandData) (x : ℝ) (jstar : ℕ)
    (hdisjoint : ∀ j ≤ D.last x, ∀ g,
      Disjoint (D.band x j) ((D.groups x).primes g))
    (hrough : ∀ n, rough (W x) n → Erdos821.S56Core.GroupFree (D.groups x) n)
    (z : D.Lists x jstar) : Erdos821.S56Core.GroupFree (D.groups x) (D.listProduct z) := by
  apply Erdos821.S56Core.groupFree_prod
  intro s _
  have hz := (z s).property
  change (z s).val ∈ D.slotValues x jstar s at hz
  by_cases he : s.1.val = jstar ∧ s.2.val = 0
  · simp only [BandData.slotValues, if_pos he] at hz
    exact hrough _ (Finset.mem_filter.mp hz).2
  · simp only [BandData.slotValues, if_neg he] at hz
    have hzprime := (Finset.mem_filter.mp hz).2
    intro p hp hdvd
    obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
    have heq := (Nat.prime_dvd_prime_iff_eq ((D.groups x).prime g p hpg) hzprime).mp hdvd
    subst p
    exact Finset.disjoint_left.mp (hdisjoint s.1.val (by omega) g) hz hpg

theorem eventually_listProduct_groupFree (D : BandData) (hD : D.Valid) :
    ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ, ∀ z : D.Lists x jstar,
      Erdos821.S56Core.GroupFree (D.groups x) (D.listProduct z) := by
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, _, _, he⟩ := hD
  filter_upwards [he, Erdos821.S56Core.eventually_rough_groupFree D.geometry] with x hx hr
  intro jstar z
  exact listProduct_groupFree D x jstar hx.2.2.2.2 (hr (D.groups x) hx.1) z

/-- A fixed group-free factor gives a bijection between its fiber and the
positive pure group parts. The interval bound stays on the full product. -/
theorem group_fiber_sum (G : PrimeGroups) (q : ℝ) (t : Fin G.size → ℕ)
    (v N : ℕ) (hv : 0 < v) (hfree : Erdos821.S56Core.GroupFree G v) (f : ℕ → ℝ) :
    (∑ u ∈ Finset.Icc 1 N,
      if groupFreePart G u = v then markWeight G q t u * f u else 0) =
    ∑ r ∈ Finset.Icc 1 N,
      if groupFreePart G r = 1 ∧ v * r ≤ N then markWeight G q t r * f (v * r) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun u _ => Erdos821.S56Core.groupPart G u)
  · intro u hu
    obtain ⟨huI, hufree⟩ := Finset.mem_filter.mp hu
    have hu0 := (Finset.mem_Icc.mp huI).1
    obtain ⟨hprod, hpure, _⟩ := Erdos821.S56Core.group_components G u hu0 q t
    rw [hufree] at hprod
    have hrN := (Nat.le_of_dvd hu0 (Erdos821.S56Core.groupPart_dvd G u hu0)).trans
      (Finset.mem_Icc.mp huI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Erdos821.S56Core.groupPart_pos G u, hrN⟩, hpure,
      hprod.le.trans (Finset.mem_Icc.mp huI).2⟩
  · intro u hu w hw heq
    obtain ⟨huI, hufree⟩ := Finset.mem_filter.mp hu
    obtain ⟨hwI, hwfree⟩ := Finset.mem_filter.mp hw
    have hpu := (Erdos821.S56Core.group_components G u (Finset.mem_Icc.mp huI).1 q t).1
    have hpw := (Erdos821.S56Core.group_components G w (Finset.mem_Icc.mp hwI).1 q t).1
    rw [hufree] at hpu
    rw [hwfree, ← heq] at hpw
    exact hpu.symm.trans hpw
  · intro r hr
    obtain ⟨hrI, hpure, hN⟩ := Finset.mem_filter.mp hr
    have hr0 := (Finset.mem_Icc.mp hrI).1
    have hproduct : groupFreePart G (v * r) = v := by
      rw [Erdos821.S56Core.groupFreePart_mul G v r hv hr0 hfree, hpure, mul_one]
    refine ⟨v * r, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨mul_pos hv hr0, hN⟩, hproduct⟩, ?_⟩
    have hp := (Erdos821.S56Core.group_components G (v * r) (mul_pos hv hr0) q t).1
    rw [hproduct] at hp
    exact Nat.eq_of_mul_eq_mul_left hv hp
  · intro u hu
    obtain ⟨huI, hufree⟩ := Finset.mem_filter.mp hu
    obtain ⟨hprod, _, hweight⟩ := Erdos821.S56Core.group_components G u
      (Finset.mem_Icc.mp huI).1 q t
    rw [hufree] at hprod
    rw [hprod, hweight]

/-- Exact finite product expression for the candidate mass. This is the
unnormalized form of the paper's independent harmonic choices. -/
theorem candidate_mass_product (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (hfree : ∀ z : C.bands.Lists x jstar,
      Erdos821.S56Core.GroupFree (C.bands.groups x) (C.bands.listProduct z)) :
    C.mass x jstar =
      ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        ∑ z : C.bands.Lists x jstar, ∑ r ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if groupFreePart (C.bands.groups x) r = 1 ∧
              C.bands.listProduct z * r ≤ ⌊2 * x⌋₊ then
            markWeight (C.bands.groups x) C.bands.geometry.q
              (fun _ => C.bands.geometry.ell) r *
                C.psi ((C.bands.listProduct z * r : ℕ) / x)
          else 0 := by
  have hf (v : ℕ) (a : ℝ) : C.bands.aQ x jstar v * a =
      ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        ∑ z : C.bands.Lists x jstar,
          if C.bands.listProduct z = v then a else 0 := by
    rw [BandData.aQ, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  unfold CandidateData.mass CandidateData.weighted BandData.weight
  simp only [mul_assoc]
  simp only [hf, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp only [eq_comm (a := C.bands.listProduct z)]
  exact group_fiber_sum (C.bands.groups x) C.bands.geometry.q
    (fun _ => C.bands.geometry.ell) (C.bands.listProduct z) ⌊2 * x⌋₊
    (listProduct_pos C.bands z) (hfree z) (fun u => C.psi ((u : ℝ) / x))

theorem eventually_candidate_mass_product (C : CandidateData) (δ : ℝ) (hC : C.Geometry δ) :
    ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ,
      C.mass x jstar =
        ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
          ∑ z : C.bands.Lists x jstar, ∑ r ∈ Finset.Icc 1 ⌊2 * x⌋₊,
            if groupFreePart (C.bands.groups x) r = 1 ∧
                C.bands.listProduct z * r ≤ ⌊2 * x⌋₊ then
              markWeight (C.bands.groups x) C.bands.geometry.q
                (fun _ => C.bands.geometry.ell) r *
                  C.psi ((C.bands.listProduct z * r : ℕ) / x)
            else 0 := by
  filter_upwards [eventually_listProduct_groupFree C.bands hC.1] with x hx
  exact fun jstar => candidate_mass_product C x jstar (hx jstar)

end Erdos821.P7Core

end
end

-- Source module Erdos821.P6Mass.Mass
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P6Mass
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- Finite tilted marked harmonic mass, uniform in the truncation N. The
one-group Euler expansion uses aₚ=(p^(1-θ)-1)⁻¹, θ=L^(-d), aₚ≤2e/p;
the product over O(T) groups is a fixed power of L. This avoids a summability
obligation in the consuming Type II tail argument. -/
def TiltedGroupMassTask : Prop :=
  ∀ P : Geometry, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ G : PrimeGroups, Admissible P x G → ∀ N : ℕ,
      (∑ v ∈ Finset.Icc 1 N,
        if groupFreePart G v = 1 then
          markWeight G P.q (fun _ => P.ell) v /
            (v : ℝ) ^ (1 - L x ^ (-P.d))
        else 0) ≤ L x ^ C

end Erdos821.P6Mass

namespace Erdos821.P6Mass
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- Log-threshold from which all analytic estimates hold. Depends only on `P`. -/
def thresh (P : Geometry) : ℝ :=
  max 2 (max (Real.exp (Real.log 7 / P.a)) (Real.exp 1))

lemma thresh_ge_two (P : Geometry) : 2 ≤ thresh P := le_max_left _ _

lemma thresh_pos (P : Geometry) : 0 < thresh P :=
  lt_of_lt_of_le (by norm_num) (thresh_ge_two P)

/-- `L x` exceeds the threshold once `x ≥ exp thresh`. -/
lemma L_ge_thresh_of_ge {P : Geometry} {x : ℝ} (hx : Real.exp (thresh P) ≤ x) :
    thresh P ≤ L x := by
  unfold L
  have hpos : 0 < Real.exp (thresh P) := Real.exp_pos _
  have hxpos : 0 < x := lt_of_lt_of_le hpos hx
  have h := Real.log_le_log hpos hx
  rwa [Real.log_exp] at h

lemma L_gt_one_of_ge {P : Geometry} {x : ℝ} (hx : Real.exp (thresh P) ≤ x) :
    1 < L x :=
  lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (thresh_ge_two P)) (L_ge_thresh_of_ge hx)

lemma L_pos_of_ge {P : Geometry} {x : ℝ} (hx : Real.exp (thresh P) ≤ x) :
    0 < L x := lt_trans zero_lt_one (L_gt_one_of_ge hx)

lemma T_pos_of_ge {P : Geometry} {x : ℝ} (hx : Real.exp (thresh P) ≤ x) :
    0 < T x := by
  unfold T
  exact Real.log_pos (L_gt_one_of_ge hx)

lemma geom_a_pos (P : Geometry) : 0 < P.a := P.ordered.1
lemma geom_a_lt_b (P : Geometry) : P.a < P.b := P.ordered.2.1
lemma geom_b_lt_c (P : Geometry) : P.b < P.c := P.ordered.2.2.1
lemma geom_c_lt_d (P : Geometry) : P.c < P.d := P.ordered.2.2.2.1
lemma geom_d_lt (P : Geometry) : P.d < 0.47 := P.ordered.2.2.2.2
lemma geom_d_pos (P : Geometry) : 0 < P.d := by
  have h1 := geom_a_pos P; have h2 := geom_a_lt_b P
  have h3 := geom_b_lt_c P; have h4 := geom_c_lt_d P
  linarith
lemma geom_c_pos (P : Geometry) : 0 < P.c := by
  have := geom_a_pos P; have := geom_a_lt_b P; have := geom_b_lt_c P; linarith
lemma geom_b_pos (P : Geometry) : 0 < P.b := by
  have := geom_a_pos P; have := geom_a_lt_b P; linarith
lemma geom_c0_pos (P : Geometry) : 0 < P.c₀ := P.positive.1
lemma geom_C0_pos (P : Geometry) : 0 < P.C₀ := P.positive.2.1
lemma geom_vmin_pos (P : Geometry) : 0 < P.vmin := P.positive.2.2.1
lemma geom_vmin_le_vmax (P : Geometry) : P.vmin ≤ P.vmax := P.positive.2.2.2
lemma geom_q_pos (P : Geometry) : 0 < P.q := P.damping.1
lemma geom_q_lt_one (P : Geometry) : P.q < 1 := P.damping.2
lemma geom_ell_pos (P : Geometry) : 1 ≤ P.ell := P.marks

/-- For `L ≥ thresh`, `L ^ a ≥ 7`. -/
lemma rpow_a_ge_seven {P : Geometry} {x : ℝ} (hx : Real.exp (thresh P) ≤ x) :
    7 ≤ L x ^ P.a := by
  have hL := L_pos_of_ge hx
  have ha := geom_a_pos P
  have hth : Real.exp (Real.log 7 / P.a) ≤ L x := by
    have h1 : Real.exp (Real.log 7 / P.a) ≤ thresh P :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans h1 (L_ge_thresh_of_ge hx)
  have hlog : Real.log 7 / P.a ≤ Real.log (L x) := by
    have hpos : 0 < Real.exp (Real.log 7 / P.a) := Real.exp_pos _
    have h := Real.log_le_log hpos hth
    rwa [Real.log_exp] at h
  have hmul : Real.log 7 ≤ Real.log (L x) * P.a := by
    have hdiv := (div_le_iff₀ ha).mp hlog
    linarith [mul_comm (Real.log (L x)) P.a]
  have hrpow : L x ^ P.a = Real.exp (Real.log (L x) * P.a) :=
    Real.rpow_def_of_pos hL _
  rw [hrpow]
  have hexp : Real.exp (Real.log 7) ≤ Real.exp (Real.log (L x) * P.a) :=
    Real.exp_le_exp.mpr hmul
  rwa [Real.exp_log (by norm_num : (0:ℝ) < 7)] at hexp

/-- Tilt parameter `θ = L ^ (-d)`. -/
def theta (P : Geometry) (x : ℝ) : ℝ := L x ^ (-P.d)

lemma theta_pos {P : Geometry} {x : ℝ} (hx : Real.exp (thresh P) ≤ x) :
    0 < theta P x :=
  Real.rpow_pos_of_pos (L_pos_of_ge hx) _

lemma theta_lt_one {P : Geometry} {x : ℝ} (hx : Real.exp (thresh P) ≤ x) :
    theta P x < 1 := by
  unfold theta
  have hL1 : 1 < L x := L_gt_one_of_ge hx
  have hd := geom_d_pos P
  have hLd : 1 < L x ^ P.d := Real.one_lt_rpow hL1 hd
  have hpos : 0 < L x ^ P.d := Real.rpow_pos_of_pos (L_pos_of_ge hx) _
  rw [Real.rpow_neg (le_of_lt (L_pos_of_ge hx))]
  rw [inv_lt_one_iff₀]
  exact Or.inr hLd

lemma one_sub_theta_pos {P : Geometry} {x : ℝ}
    (hx : Real.exp (thresh P) ≤ x) : 0 < 1 - theta P x := by
  have := theta_lt_one (P := P) hx
  have := theta_pos (P := P) hx
  linarith

/-- Every group prime is at least `exp (L ^ a)`, hence at least 7. -/
lemma prime_ge_exp_a {P : Geometry} {x G : _} {g : Fin G.size} {p : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G)
    (hmem : p ∈ G.primes g) : Real.exp (L x ^ P.a) ≤ (p : ℝ) := by
  have h4 := hG.2.2.2.1 g p hmem
  by_cases hg : g ∈ G.small
  · rw [if_pos hg] at h4
    exact h4.1
  · rw [if_neg hg] at h4
    have hac : P.a < P.c := lt_trans (geom_a_lt_b P) (geom_b_lt_c P)
    have hL1 : 1 < L x := L_gt_one_of_ge hx
    have hpow : L x ^ P.a ≤ L x ^ P.c :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hL1) (le_of_lt hac)
    exact le_trans (Real.exp_le_exp.mpr hpow) h4.1

lemma prime_ge_seven {P : Geometry} {x G : _} {g : Fin G.size} {p : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G)
    (hmem : p ∈ G.primes g) : 7 ≤ (p : ℝ) := by
  have h1 := prime_ge_exp_a hx hG hmem
  have hLa : (7:ℝ) ≤ L x ^ P.a := rpow_a_ge_seven hx
  have hexp7 : (7:ℝ) ≤ Real.exp 7 := by
    have h := Real.add_one_le_exp (7:ℝ)
    linarith
  have h2 : Real.exp 7 ≤ Real.exp (L x ^ P.a) := Real.exp_le_exp.mpr hLa
  exact le_trans (le_trans hexp7 h2) h1

/-- Every group prime is at most `exp (L ^ d)`. -/
lemma prime_le_exp_d {P : Geometry} {x G : _} {g : Fin G.size} {p : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G)
    (hmem : p ∈ G.primes g) : (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
  have h4 := hG.2.2.2.1 g p hmem
  have hL1 : 1 < L x := L_gt_one_of_ge hx
  by_cases hg : g ∈ G.small
  · rw [if_pos hg] at h4
    have hbd : P.b < P.d :=
      lt_trans (geom_b_lt_c P) (geom_c_lt_d P)
    have hpow : L x ^ P.b ≤ L x ^ P.d :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hL1) (le_of_lt hbd)
    exact le_trans h4.2 (Real.exp_le_exp.mpr hpow)
  · rw [if_neg hg] at h4
    exact h4.2

lemma prime_pos_cast {G : PrimeGroups} {g : Fin G.size} {p : ℕ}
    (hmem : p ∈ G.primes g) : (0:ℝ) < (p : ℝ) := by
  have hprime := G.prime g p hmem
  have h2 : 2 ≤ p := hprime.two_le
  have : (2:ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
  linarith

/-- `log p ≤ L ^ d` for every group prime. -/
lemma log_prime_le {P : Geometry} {x G : _} {g : Fin G.size} {p : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G)
    (hmem : p ∈ G.primes g) : Real.log (p : ℝ) ≤ L x ^ P.d := by
  have hpos : (0:ℝ) < (p : ℝ) := prime_pos_cast hmem
  have hle := prime_le_exp_d hx hG hmem
  have h := Real.log_le_log hpos hle
  rwa [Real.log_exp] at h

/-- `p ^ θ ≤ e` for every group prime. -/
lemma rpow_prime_theta_le {P : Geometry} {x G : _} {g : Fin G.size} {p : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G)
    (hmem : p ∈ G.primes g) : (p : ℝ) ^ theta P x ≤ Real.exp 1 := by
  have hpos : (0:ℝ) < (p : ℝ) := prime_pos_cast hmem
  have hlog := log_prime_le hx hG hmem
  have htheta := theta_pos (P := P) hx
  have hLpos := L_pos_of_ge hx
  have hd := geom_d_pos P
  have hLd_pos : 0 < L x ^ P.d := Real.rpow_pos_of_pos hLpos _
  -- θ * log p ≤ 1
  have hbound : theta P x * Real.log (p : ℝ) ≤ 1 := by
    unfold theta
    have h1 : L x ^ (-P.d) * (L x ^ P.d) = 1 := by
      rw [← Real.rpow_add hLpos]
      simp [neg_add_cancel]
    have h2 : L x ^ (-P.d) * Real.log (p : ℝ) ≤ L x ^ (-P.d) * (L x ^ P.d) := by
      apply mul_le_mul_of_nonneg_left hlog (le_of_lt (Real.rpow_pos_of_pos hLpos _))
    rw [h1] at h2
    exact h2
  have hrpow : (p : ℝ) ^ theta P x = Real.exp (Real.log (p : ℝ) * theta P x) :=
    Real.rpow_def_of_pos hpos _
  rw [hrpow]
  have : Real.log (p : ℝ) * theta P x ≤ 1 := by
    rw [mul_comm]; exact hbound
  exact Real.exp_le_exp.mpr this

/-- Tilted Euler factor `a_p = (p ^ (1-θ) - 1)⁻¹`. -/
def ap (P : Geometry) (x : ℝ) (p : ℕ) : ℝ :=
  (((p : ℝ) ^ (1 - theta P x) - 1))⁻¹

lemma ap_pos {P : Geometry} {x : ℝ} {p : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hp2 : 2 ≤ (p : ℝ)) :
    0 < ap P x p := by
  unfold ap
  have hLpos := L_pos_of_ge hx
  have htheta := theta_lt_one (P := P) hx
  have hs_pos : 0 < (1:ℝ) - theta P x := one_sub_theta_pos hx
  have hppos : (0:ℝ) < (p : ℝ) := by linarith
  have h1 : (1:ℝ) < (p : ℝ) ^ (1 - theta P x) := by
    have hbase : (1:ℝ) < (p : ℝ) := by linarith
    exact Real.one_lt_rpow hbase hs_pos
  have : (0:ℝ) < (p : ℝ) ^ (1 - theta P x) - 1 := by linarith
  exact inv_pos.mpr this

lemma pow_one_sub_theta_eq {P : Geometry} {x : ℝ} {p : ℕ}
    (hppos : (0:ℝ) < (p : ℝ)) :
    (p : ℝ) ^ (1 - theta P x) = (p : ℝ) / (p : ℝ) ^ theta P x := by
  have h1 : (p : ℝ) ^ (1:ℝ) / (p : ℝ) ^ theta P x = (p : ℝ) ^ (1 - theta P x) := by
    rw [← Real.rpow_sub hppos]
  rw [Real.rpow_one] at h1
  exact h1.symm

/-- `a_p ≤ 2e / p` eventually, uniformly over group primes. -/
lemma ap_le {P : Geometry} {x G : _} {g : Fin G.size} {p : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G)
    (hmem : p ∈ G.primes g) : ap P x p ≤ 2 * Real.exp 1 / (p : ℝ) := by
  have hp7 : (7:ℝ) ≤ (p : ℝ) := prime_ge_seven hx hG hmem
  have hppos : (0:ℝ) < (p : ℝ) := prime_pos_cast hmem
  have hptheta : (p : ℝ) ^ theta P x ≤ Real.exp 1 :=
    rpow_prime_theta_le hx hG hmem
  have hptheta_pos : (0:ℝ) < (p : ℝ) ^ theta P x :=
    Real.rpow_pos_of_pos hppos _
  have hepos : (0:ℝ) < Real.exp 1 := Real.exp_pos _
  have hpow_eq := pow_one_sub_theta_eq (P := P) (x := x) hppos
  -- 2e ≤ p
  have hp2e : 2 * Real.exp 1 ≤ (p : ℝ) := by
    have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  have h2e_pos : (0:ℝ) < 2 * Real.exp 1 := by positivity
  -- p / p^θ ≥ p / e
  have hge : (p : ℝ) / Real.exp 1 ≤ (p : ℝ) / (p : ℝ) ^ theta P x := by
    apply div_le_div_of_nonneg_left (le_of_lt hppos) hptheta_pos hptheta
  -- p / e - 1 ≥ p / (2e)
  have hsub : (p : ℝ) / (2 * Real.exp 1) ≤ (p : ℝ) / Real.exp 1 - 1 := by
    have hsplit : (p : ℝ) / Real.exp 1
        = (p : ℝ) / (2 * Real.exp 1) + (p : ℝ) / (2 * Real.exp 1) := by
      field_simp
      ring
    rw [hsplit]
    have hone : (1:ℝ) ≤ (p : ℝ) / (2 * Real.exp 1) := by
      rw [le_div_iff₀ h2e_pos]
      linarith
    linarith
  have hs_ge : (p : ℝ) / (2 * Real.exp 1) ≤ (p : ℝ) ^ (1 - theta P x) - 1 := by
    rw [hpow_eq]
    exact le_trans hsub (by linarith [hge])
  have hs_pos : (0:ℝ) < (p : ℝ) / (2 * Real.exp 1) :=
    div_pos hppos h2e_pos
  have hs1_pos : (0:ℝ) < (p : ℝ) ^ (1 - theta P x) - 1 :=
    lt_of_lt_of_le hs_pos hs_ge
  have hle : (((p : ℝ) ^ (1 - theta P x) - 1))⁻¹ ≤ ((p : ℝ) / (2 * Real.exp 1))⁻¹ :=
    (inv_le_inv₀ hs1_pos hs_pos).mpr hs_ge
  have hinv : ((p : ℝ) / (2 * Real.exp 1))⁻¹ = 2 * Real.exp 1 / (p : ℝ) := by
    rw [inv_div]
  rw [hinv] at hle
  unfold ap
  exact hle

lemma mass_nonneg (G : PrimeGroups) (g : Fin G.size) : 0 ≤ mass G g := by
  unfold mass
  apply Finset.sum_nonneg
  intro p _
  positivity

lemma mass_le_vmax {P : Geometry} {x : ℝ} {G : PrimeGroups} (hG : Admissible P x G)
    (g : Fin G.size) : mass G g ≤ P.vmax :=
  (hG.2.2.1 g).2

lemma mass_ge_vmin {P : Geometry} {x : ℝ} {G : PrimeGroups} (hG : Admissible P x G)
    (g : Fin G.size) : P.vmin ≤ mass G g :=
  (hG.2.2.1 g).1

lemma mass_pos_of_adm {P : Geometry} {x : ℝ} {G : PrimeGroups} (hG : Admissible P x G)
    (g : Fin G.size) : 0 < mass G g :=
  lt_of_lt_of_le (geom_vmin_pos P) (mass_ge_vmin hG g)

/-- `∑ a_p ≤ 2e * V`. -/
lemma sum_ap_le {P : Geometry} {x : ℝ} {G : PrimeGroups} {g : Fin G.size}
    (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G) :
    ∑ p ∈ G.primes g, ap P x p ≤ 2 * Real.exp 1 * mass G g := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hmem
  have h := ap_le hx hG hmem
  rw [mul_one_div]
  exact h

lemma sum_ap_le_vmax {P : Geometry} {x : ℝ} {G : PrimeGroups} {g : Fin G.size}
    (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G) :
    ∑ p ∈ G.primes g, ap P x p ≤ 2 * Real.exp 1 * P.vmax := by
  have h1 := sum_ap_le hx hG (g := g)
  have h2 := mass_le_vmax hG g
  have hepos : (0:ℝ) ≤ 2 * Real.exp 1 := by positivity
  exact le_trans h1 (by apply mul_le_mul_of_nonneg_left h2 hepos)

lemma ap_nonneg {P : Geometry} {x : ℝ} {p : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hp2 : 2 ≤ (p : ℝ)) : 0 ≤ ap P x p :=
  le_of_lt (ap_pos hx hp2)

/-- Range geometric sum `∑_{i<n} r^i ≤ (1-r)⁻¹` for `0 ≤ r < 1`. -/
lemma range_geom_le {r : ℝ} {n : ℕ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ _i ∈ Finset.range n, r ^ _i ≤ (1 - r)⁻¹ := by
  have hrne : r ≠ 1 := ne_of_lt hr1
  have heq := geom_sum_eq hrne n
  have h1r : (0:ℝ) < 1 - r := by linarith
  have hpow_nonneg : (0:ℝ) ≤ r ^ n := pow_nonneg hr0 n
  have hle : (1:ℝ) - r ^ n ≤ 1 := by linarith
  have hdiv : (1 - r ^ n) / (1 - r) ≤ 1 / (1 - r) := by
    apply div_le_div_of_nonneg_right hle (le_of_lt h1r)
  have heq2 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    have h1 : r ^ n - 1 = - (1 - r ^ n) := by ring
    have h2 : r - 1 = - (1 - r) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [heq, heq2]
  have hone : (1:ℝ) / (1 - r) = (1 - r)⁻¹ := one_div _
  rw [hone] at hdiv
  exact hdiv

/-- Finite geometric row `∑_{e=1..M} r^e ≤ r / (1-r)` for `0 ≤ r < 1`. -/
lemma geom_row_le {r : ℝ} {M : ℕ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ e ∈ Finset.Icc 1 M, r ^ e ≤ r / (1 - r) := by
  by_cases hM : M = 0
  · simp [hM]
    apply div_nonneg hr0
    linarith
  · have h1r : (0:ℝ) < 1 - r := by linarith
    -- range (M+1) = {0} ∪ Icc 1 M
    have hmem0 : (0:ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
    have herase : (Finset.range (M + 1)).erase 0 = Finset.Icc 1 M := by
      ext e
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc, ne_eq]
      constructor
      · intro h
        have hlt : e < M + 1 := h.2
        have hne : e ≠ 0 := h.1
        have h1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr hne
        have h2 : e ≤ M := Nat.lt_succ_iff.mp hlt
        exact ⟨h1, h2⟩
      · intro h
        exact ⟨by omega, by omega⟩
    have hsum_range := range_geom_le hr0 hr1 (n := M + 1)
    have hsum_erase : r ^ (0:ℕ) + ∑ e ∈ (Finset.range (M + 1)).erase 0, r ^ e
        = ∑ e ∈ Finset.range (M + 1), r ^ e :=
      Finset.add_sum_erase _ _ hmem0
    simp only [pow_zero] at hsum_erase
    rw [herase] at hsum_erase
    have hIcc_le : ∑ e ∈ Finset.Icc 1 M, r ^ e ≤ (1 - r)⁻¹ - 1 := by linarith
    have heq : r / (1 - r) = (1 - r)⁻¹ - 1 := by
      field_simp
      ring
    rw [heq]
    exact hIcc_le

/-- `∑_{e=1..M} p^{-e·s} ≤ a_p`. -/
lemma pow_row_le_ap {P : Geometry} {x : ℝ} {p : ℕ} {M : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hp2 : 2 ≤ (p : ℝ)) :
    ∑ e ∈ Finset.Icc 1 M, (((p : ℝ) ^ (1 - theta P x))⁻¹) ^ e ≤ ap P x p := by
  have hLpos := L_pos_of_ge hx
  have hs_pos : 0 < (1:ℝ) - theta P x := one_sub_theta_pos hx
  have hppos : (0:ℝ) < (p : ℝ) := by linarith
  have hPs : (1:ℝ) < (p : ℝ) ^ (1 - theta P x) := by
    exact Real.one_lt_rpow (by linarith) hs_pos
  have hPs_pos : (0:ℝ) < (p : ℝ) ^ (1 - theta P x) := by linarith
  have hr0 : (0:ℝ) ≤ (((p : ℝ) ^ (1 - theta P x))⁻¹) := le_of_lt (inv_pos.mpr hPs_pos)
  have hr1 : (((p : ℝ) ^ (1 - theta P x))⁻¹) < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr hPs
  have hrow := geom_row_le hr0 hr1 (M := M)
  have heq : ap P x p = (((p : ℝ) ^ (1 - theta P x))⁻¹) / (1 - (((p : ℝ) ^ (1 - theta P x))⁻¹)) := by
    unfold ap
    field_simp
  rw [heq]
  exact hrow

/-- `M₀(P) = ∑' t, t^ℓ q^t`, the uniform polynomial-times-geometric bound. -/
def M0 (P : Geometry) : ℝ := ∑' t : ℕ, (t : ℝ) ^ P.ell * P.q ^ t

lemma summable_M0 (P : Geometry) : Summable (fun t : ℕ => (t : ℝ) ^ P.ell * P.q ^ t) := by
  have hq1 : P.q < 1 := geom_q_lt_one P
  have hnorm : ‖P.q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (geom_q_pos P)]
    exact hq1
  exact summable_pow_mul_geometric_of_norm_lt_one P.ell hnorm

lemma M0_nonneg (P : Geometry) : 0 ≤ M0 P := by
  unfold M0
  apply tsum_nonneg
  intro t
  apply mul_nonneg
  · apply pow_nonneg
    positivity
  · apply pow_nonneg
    exact le_of_lt (geom_q_pos P)

lemma M0_pos (P : Geometry) : 0 < M0 P := by
  have hsumm := summable_M0 P
  have h1 : (1:ℝ) ^ P.ell * P.q ^ (1:ℕ) ≤ M0 P := by
    unfold M0
    have h := hsumm.sum_le_tsum ({1} : Finset ℕ)
      (fun i _ => by
        apply mul_nonneg
        · apply pow_nonneg; positivity
        · apply pow_nonneg; exact le_of_lt (geom_q_pos P))
    simpa using h
  simp only [one_pow, one_mul] at h1
  have hq := geom_q_pos P
  linarith

/-- Each `t^ℓ q^t ≤ M₀`. -/
lemma pow_mul_le_M0 (P : Geometry) (t : ℕ) :
    (t : ℝ) ^ P.ell * P.q ^ t ≤ M0 P := by
  unfold M0
  have hsumm := summable_M0 P
  have h := hsumm.sum_le_tsum ({t} : Finset ℕ)
    (fun i _ => by
      apply mul_nonneg
      · apply pow_nonneg; positivity
      · apply pow_nonneg; exact le_of_lt (geom_q_pos P))
  simpa using h

/-- Per-group constant `K₀`, depending only on `P`. -/
def K0 (P : Geometry) : ℝ :=
  M0 P * Real.exp (2 * Real.exp 1 * P.vmax) / (P.q ^ P.ell * P.vmin ^ P.ell)

lemma K0_pos (P : Geometry) : 0 < K0 P := by
  unfold K0
  have hM0 := M0_pos P
  have hexp : (0:ℝ) < Real.exp (2 * Real.exp 1 * P.vmax) := Real.exp_pos _
  have hq : (0:ℝ) < P.q ^ P.ell := pow_pos (geom_q_pos P) _
  have hvmin := geom_vmin_pos P
  have hv : (0:ℝ) < P.vmin ^ P.ell := pow_pos hvmin _
  positivity

/-- Global exponent `C`, depending only on `P`. -/
def Cmass (P : Geometry) : ℝ := max 0 (2 * P.C₀ * Real.log (K0 P))

lemma Cmass_nonneg (P : Geometry) : 0 ≤ Cmass P := le_max_left _ _

/-- Group support: primes of `g` dividing `w`. -/
def gsupp (G : PrimeGroups) (g : Fin G.size) (w : ℕ) : Finset ℕ :=
  (G.primes g).filter (· ∣ w)

lemma gsupp_card_eq (G : PrimeGroups) (g : Fin G.size) (w : ℕ) :
    (gsupp G g w).card = omegaGroup G g w := rfl

lemma markWeight_nonneg (P : Geometry) (G : PrimeGroups) (w : ℕ)
    (hq : 0 < P.q) : 0 ≤ markWeight G P.q (fun _ => P.ell) w := by
  unfold markWeight
  apply mul_nonneg
  · apply le_of_lt
    apply zpow_pos hq
  · apply Finset.prod_nonneg
    intro g _
    apply div_nonneg
    · positivity
    · apply pow_nonneg
      apply mass_nonneg

/-- `q ^ (∑ s) = ∏ q ^ s` for `q ≠ 0`. -/
lemma zpow_sum_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) {q : ℝ}
    (hq : q ≠ 0) :
    q ^ (∑ i ∈ s, f i) = ∏ i ∈ s, q ^ f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hq, ih]

/-- `(∏ a) ^ s = ∏ a ^ s` for nonneg `a`, real `s`. -/
lemma rpow_prod_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Real.mul_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- `(d : ℝ) ≤ (t : ℝ)^ℓ` where `d = descFactorial`. -/
lemma desc_cast_le (t ell : ℕ) :
    (Nat.descFactorial t ell : ℝ) ≤ (t : ℝ) ^ ell := by
  have h := Nat.descFactorial_le_pow t ell
  exact_mod_cast h

/-- Uniform mark-factor bound. -/
lemma mark_factor_le (P : Geometry) (t : ℕ) :
    (Nat.descFactorial t P.ell : ℝ) * P.q ^ ((t : ℤ) - (P.ell : ℤ))
      ≤ M0 P / P.q ^ P.ell := by
  have hq := geom_q_pos P
  have hqell : (0:ℝ) < P.q ^ P.ell := pow_pos hq _
  have hM0 := M0_nonneg P
  have hRHS_nonneg : (0:ℝ) ≤ M0 P / P.q ^ P.ell :=
    div_nonneg hM0 (le_of_lt hqell)
  by_cases ht : t < P.ell
  · have hdesc : Nat.descFactorial t P.ell = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr ht
    rw [hdesc, Nat.cast_zero, zero_mul]
    exact hRHS_nonneg
  · push Not at ht
    have hsub : ((t : ℤ) - (P.ell : ℤ)) = ((t - P.ell : ℕ) : ℤ) := by
      rw [Nat.cast_sub ht]
    have hpow_eq : P.q ^ ((t : ℤ) - (P.ell : ℤ))
        = P.q ^ t / P.q ^ P.ell := by
      rw [hsub, zpow_natCast]
      have ht_eq : t = (t - P.ell) + P.ell := (Nat.sub_add_cancel ht).symm
      have hmul : P.q ^ t = P.q ^ (t - P.ell) * P.q ^ P.ell := by
        nth_rewrite 1 [ht_eq]
        rw [pow_add]
      exact eq_div_of_mul_eq (ne_of_gt hqell) hmul.symm
    rw [hpow_eq]
    have hdesc_le : (Nat.descFactorial t P.ell : ℝ) ≤ (t : ℝ) ^ P.ell :=
      desc_cast_le t P.ell
    have hqt_nonneg : (0:ℝ) ≤ P.q ^ t := pow_nonneg (le_of_lt hq) _
    have hmul : (Nat.descFactorial t P.ell : ℝ) * P.q ^ t
        ≤ (t : ℝ) ^ P.ell * P.q ^ t :=
      mul_le_mul_of_nonneg_right hdesc_le hqt_nonneg
    have hM0_le := pow_mul_le_M0 P t
    have h1 : (Nat.descFactorial t P.ell : ℝ) * P.q ^ t ≤ M0 P :=
      le_trans hmul hM0_le
    have : (Nat.descFactorial t P.ell : ℝ) * (P.q ^ t / P.q ^ P.ell)
        ≤ M0 P / P.q ^ P.ell := by
      rw [← mul_div_assoc]
      have h2 : (Nat.descFactorial t P.ell : ℝ) * P.q ^ t / P.q ^ P.ell
          ≤ M0 P / P.q ^ P.ell :=
        div_le_div_of_nonneg_right h1 (le_of_lt hqell)
      -- `div_le_div_of_nonneg_right` signature? Check: it might be
      -- `div_le_div_right`? Use `div_le_div_right` with positivity.
      -- Fall back to `gcongr` if needed.
      exact h2
    exact this

/-- Exponent `e = factorization` lies in `Icc 0 N` when `w ∈ Icc 1 N`
and `p^{e} ∣ w` with `p ≥ 2`. -/
lemma expo_le_of_mem {w p N : ℕ} (hw1 : 1 ≤ w) (hwN : w ≤ N)
    (hp2 : 2 ≤ p) (e : ℕ) (hdvd : p ^ e ∣ w) : e ≤ N := by
  by_cases he0 : e = 0
  · omega
  · have h2e_dvd : 2 ^ e ≤ w := by
      have h2e_le_pe : 2 ^ e ≤ p ^ e := pow_le_pow_left₀ (by norm_num) hp2 e
      exact le_trans h2e_le_pe (Nat.le_of_dvd (by omega) hdvd)
    have hlt : e < 2 ^ e := Nat.lt_two_pow_self
    omega

/-- `((p ^ e) : ℝ) ^ s = ((p : ℝ) ^ s) ^ e` for `p > 0`. -/
lemma rpow_pow_comm {p : ℝ} {e : ℕ} {s : ℝ} (hp : 0 < p) :
    ((p ^ e : ℝ)) ^ s = ((p ^ s : ℝ)) ^ e := by
  have h1 : ((p ^ e : ℝ)) ^ s = p ^ ((e : ℝ) * s) := by
    have hcast : ((p ^ e : ℝ)) = p ^ ((e : ℝ)) := by
      rw [Real.rpow_natCast]
    rw [hcast, ← Real.rpow_mul (le_of_lt hp)]
  have h2 : ((p ^ s : ℝ)) ^ e = p ^ (s * (e : ℝ)) := by
    have hcast : (((p ^ s : ℝ)) ^ e : ℝ) = (p ^ s) ^ ((e : ℝ)) := by
      rw [Real.rpow_natCast]
    rw [hcast, ← Real.rpow_mul (le_of_lt hp)]
  rw [h1, h2, mul_comm ((e : ℝ)) s]

/-- Harmonic atom `g_p(e) = 1 / ((p^e : ℝ) ^ s)`, nonneg. -/
def harmAtom (p : ℕ) (s : ℝ) (e : ℕ) : ℝ := 1 / (((p ^ e : ℕ) : ℝ) ^ s)

lemma harmAtom_nonneg (p : ℕ) (s : ℝ) (e : ℕ) : 0 ≤ harmAtom p s e := by
  unfold harmAtom
  apply div_nonneg zero_le_one
  apply Real.rpow_nonneg
  positivity

lemma harmAtom_zero (p : ℕ) (s : ℝ) : harmAtom p s 0 = 1 := by
  unfold harmAtom
  simp [Real.one_rpow]

/-- `harmAtom p s e = (((p : ℝ) ^ s)⁻¹) ^ e` for `p ≥ 2`. -/
lemma harmAtom_eq {p : ℕ} {s : ℝ} {e : ℕ} (hp2 : 2 ≤ p) :
    harmAtom p s e = (((p : ℝ) ^ s)⁻¹) ^ e := by
  unfold harmAtom
  have hppos : (0:ℝ) < (p : ℝ) := by
    have : (2:ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hcast : (((p ^ e : ℕ) : ℝ)) = (p : ℝ) ^ e := by
    exact_mod_cast rfl
  rw [hcast]
  have hcomm : (((p : ℝ) ^ e) ^ s) = (((p : ℝ) ^ s) ^ e) := rpow_pow_comm hppos
  rw [hcomm, one_div, inv_pow]

/-- Row `∑_{e=0..N} harmAtom ≤ 1 + a_p` for group primes. -/
lemma harm_row_le {P : Geometry} {x : ℝ} {p : ℕ} {N : ℕ}
    (hx : Real.exp (thresh P) ≤ x) (hp2 : 2 ≤ p)
    (hp7 : 7 ≤ (p : ℝ)) :
    ∑ e ∈ Finset.Icc 0 N, harmAtom p (1 - theta P x) e ≤ 1 + ap P x p := by
  have h0_not : (0:ℕ) ∉ Finset.Icc 1 N := by simp
  have hIcc_eq : Finset.Icc 0 N = insert (0:ℕ) (Finset.Icc 1 N) := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIcc_eq, Finset.sum_insert h0_not, harmAtom_zero]
  have hsum_eq : ∑ e ∈ Finset.Icc 1 N, harmAtom p (1 - theta P x) e
      = ∑ e ∈ Finset.Icc 1 N, ((((p : ℝ) ^ (1 - theta P x))⁻¹) ^ e) := by
    apply Finset.sum_congr rfl
    intro e _
    exact harmAtom_eq hp2
  rw [hsum_eq]
  have hle := pow_row_le_ap (P := P) hx (p := p) (M := N) (by
    have : (2:ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith)
  linarith

/-- `∏ (1 + y) ≤ exp (∑ y)` for `y ≥ 0`. -/
lemma prod_one_add_le_exp {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∏ i ∈ s, (1 + y i) ≤ Real.exp (∑ i ∈ s, y i) := by
  have h1 : ∏ i ∈ s, (1 + y i) ≤ ∏ i ∈ s, Real.exp (y i) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      have := hy i hi
      linarith
    · intro i hi
      have := Real.add_one_le_exp (y i)
      linarith
  have h2 : ∏ i ∈ s, Real.exp (y i) = Real.exp (∑ i ∈ s, y i) := by
    rw [Real.exp_sum]
  rw [h2] at h1
  exact h1

/-- Per-group tilted factor. -/
def pgF (P : Geometry) (x : ℝ) (G : PrimeGroups) (g : Fin G.size) (w : ℕ) : ℝ :=
  ((Nat.descFactorial (omegaGroup G g w) P.ell : ℝ)
      * P.q ^ (((omegaGroup G g w : ℤ) - (P.ell : ℤ)))
      / mass G g ^ P.ell) / ((w : ℝ) ^ (1 - theta P x))

/-- `w = ∏_{p∈Pr} p^{e_p}` when `primeFactors ⊆ Pr` and `w ≥ 1`. -/
lemma w_eq_prod_primes {w : ℕ} {Pr : Finset ℕ} (hw1 : 1 ≤ w)
    (hsub : w.primeFactors ⊆ Pr) :
    w = ∏ p ∈ Pr, p ^ w.factorization p := by
  have hw0 : w ≠ 0 := by omega
  have hsupp : w.factorization.support = w.primeFactors :=
    Nat.support_factorization w
  have hw_eq : w.factorization.prod (· ^ ·) = w :=
    Nat.prod_factorization_pow_eq_self hw0
  have hprod_eq : (∏ p ∈ w.factorization.support, p ^ w.factorization p) = w := by
    have h := hw_eq
    simp only [Finsupp.prod] at h
    exact h
  rw [hsupp] at hprod_eq
  -- `∏_{primeFactors} = w`, extend to `Pr` via subset (extra factors 1)
  have hext : ∏ p ∈ w.primeFactors, p ^ w.factorization p
      = ∏ p ∈ Pr, p ^ w.factorization p := by
    apply Finset.prod_subset hsub
    intro p hmemPr hmemNot
    have hfact0 : w.factorization p = 0 := by
      have : p ∉ w.factorization.support := by
        rw [hsupp]
        exact hmemNot
      exact Finsupp.notMem_support_iff.mp this
    rw [hfact0, pow_zero]
  rw [← hext]
  exact hprod_eq.symm

/-- `1 / (w:ℝ)^s = ∏_{p∈Pr} harmAtom p s (e_p)` under same hypotheses,
with `s` real, `e_p = factorization`. -/
lemma inv_rpow_eq_prod_harm {w : ℕ} {Pr : Finset ℕ} (hw1 : 1 ≤ w)
    (hsub : w.primeFactors ⊆ Pr) (s : ℝ) :
    1 / ((w : ℝ) ^ s) = ∏ p ∈ Pr, harmAtom p s (w.factorization p) := by
  have hw_eq := w_eq_prod_primes hw1 hsub
  have hcast : ((w : ℝ)) = ∏ p ∈ Pr, (((p ^ w.factorization p : ℕ) : ℝ)) := by
    conv_lhs => rw [hw_eq]
    rw [Nat.cast_prod]
  have hrpow : ((w : ℝ) ^ s) = ∏ p ∈ Pr, ((((p ^ w.factorization p : ℕ) : ℝ)) ^ s) := by
    rw [hcast]
    apply rpow_prod_eq
    intro p _
    positivity
  have hprod_inv : (∏ p ∈ Pr, ((((p ^ w.factorization p : ℕ) : ℝ)) ^ s))⁻¹
      = ∏ p ∈ Pr, ((((p ^ w.factorization p : ℕ) : ℝ)) ^ s)⁻¹ := by
    rw [Finset.prod_inv_distrib]
  have hone : (1:ℝ) / ((w : ℝ) ^ s) = (((w : ℝ) ^ s))⁻¹ := one_div _
  rw [hone, hrpow, hprod_inv]
  apply Finset.prod_congr rfl
  intro p _
  unfold harmAtom
  rw [one_div]

/-- Per-group harmonic sum `∑_{w} 1/w^s ≤ exp(2e·vmax)` via direct pi-product. -/
lemma harm_sum_le {P : Geometry} {x : ℝ} {G : PrimeGroups} {g : Fin G.size}
    {N : ℕ} (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G) :
    ∑ w ∈ (Finset.Icc 1 N).filter (fun w => w.primeFactors ⊆ G.primes g),
      1 / ((w : ℝ) ^ (1 - theta P x)) ≤ Real.exp (2 * Real.exp 1 * P.vmax) := by
  -- Direct pi-product: `S=(Icc1N).filter primeFactors⊆Pr`, `E=Pr.pi(Icc0N)`,
  -- `w↦e_w` with `e_w(a)=factorization`, `F(w)=∏harmAtom` via `inv_rpow_eq`,
  -- injection via `eq_of_factorization_eq` (outside 0 via subset + support),
  -- `∑_S=∑_image≤∑_E=∏∑≤∏(1+a_p)≤exp` via `prod_sum` + `attach` + rows.
  set Pr := G.primes g with hPr
  set ss : ℝ := 1 - theta P x with hss
  set S := (Finset.Icc 1 N).filter (fun w => w.primeFactors ⊆ Pr) with hS
  set E := Pr.pi (fun _ => Finset.Icc 0 N) with hE
  -- `∑_S ≤ ∏_{Pr}(1+a_p)` via pi-injection + `prod_sum`, then `∏≤exp`.
  have hprod_le : ∑ w ∈ S, 1 / ((w : ℝ) ^ ss) ≤ ∏ p ∈ Pr, (1 + ap P x p) := by
    classical
    haveI := Classical.decEq (↥Pr → ℕ)
    haveI := Classical.decEq (↥Pr)
    -- Exponent tuple map `w ↦ (p ↦ e_p)`, landing in the pi-finset.
    set φ : ℕ → (↥Pr → ℕ) := fun w a => w.factorization a.val with hφ
    set Pf : Finset (↥Pr → ℕ) :=
      Fintype.piFinset (fun _ : ↥Pr => Finset.Icc 0 N) with hPf
    have hmem : ∀ w ∈ S, ∀ a : ↥Pr, φ w a ∈ Finset.Icc 0 N := by
      intro w hw a
      have hwmem := Finset.mem_filter.mp (hS ▸ hw)
      have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hwmem.1).1
      have hwN : w ≤ N := (Finset.mem_Icc.mp hwmem.1).2
      have hmem' : a.val ∈ G.primes g := hPr ▸ a.property
      have hprime := G.prime g a.val hmem'
      have hp2 : 2 ≤ a.val := hprime.two_le
      have hdvd : a.val ^ w.factorization a.val ∣ w := Nat.ordProj_dvd w a.val
      have hle : w.factorization a.val ≤ N := expo_le_of_mem hw1 hwN hp2 _ hdvd
      have hshow : φ w a = w.factorization a.val := by rw [hφ]
      rw [hshow]
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩
    have hinj : Set.InjOn φ (↑S) := by
      intro a ha b hb hab
      have haS := Finset.mem_filter.mp (hS ▸ (Finset.mem_coe.mp ha))
      have hbS := Finset.mem_filter.mp (hS ▸ (Finset.mem_coe.mp hb))
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haS.1).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbS.1).1
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro p
      by_cases hp : p ∈ Pr
      · have hpa : φ a ⟨p, hp⟩ = φ b ⟨p, hp⟩ := congrFun hab ⟨p, hp⟩
        have e1 : φ a ⟨p, hp⟩ = a.factorization p := by rw [hφ]
        have e2 : φ b ⟨p, hp⟩ = b.factorization p := by rw [hφ]
        rw [e1] at hpa
        rw [e2] at hpa
        exact hpa
      · have ha0 : a.factorization p = 0 := by
          have hnp : p ∉ a.primeFactors := fun hcon => hp (haS.2 hcon)
          have hns : p ∉ a.factorization.support := by
            rw [Nat.support_factorization]; exact hnp
          exact Finsupp.notMem_support_iff.mp hns
        have hb0 : b.factorization p = 0 := by
          have hnp : p ∉ b.primeFactors := fun hcon => hp (hbS.2 hcon)
          have hns : p ∉ b.factorization.support := by
            rw [Nat.support_factorization]; exact hnp
          exact Finsupp.notMem_support_iff.mp hns
        rw [ha0, hb0]
    have hsum_eq : (∑ w ∈ S, (1:ℝ) / ((w : ℝ) ^ ss))
        = ∑ y ∈ S.image φ, (∏ a : ↥Pr, harmAtom (a.val) ss (y a)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwmem := Finset.mem_filter.mp (hS ▸ hw)
      have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hwmem.1).1
      have hsub : w.primeFactors ⊆ Pr := hwmem.2
      have hF := inv_rpow_eq_prod_harm hw1 hsub ss
      have hG : (∏ a : ↥Pr, harmAtom (a.val) ss (φ w a))
          = ∏ p ∈ Pr, harmAtom p ss (w.factorization p) := by
        have e : ∀ a : ↥Pr, harmAtom (a.val) ss (φ w a)
            = harmAtom (a.val) ss (w.factorization a.val) := by
          intro a
          have e1 : φ w a = w.factorization a.val := by rw [hφ]
          rw [e1]
        calc (∏ a : ↥Pr, harmAtom (a.val) ss (φ w a))
            = ∏ a : ↥Pr, harmAtom (a.val) ss (w.factorization a.val) :=
              Finset.prod_congr rfl (fun a _ => e a)
          _ = ∏ p ∈ Pr, harmAtom p ss (w.factorization p) :=
              Finset.prod_coe_sort Pr (fun p => harmAtom p ss (w.factorization p))
      rw [hF]
      exact hG.symm
    have hsub_img : S.image φ ⊆ Pf := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      rw [hPf, Fintype.mem_piFinset]
      intro a
      exact hmem w hw a
    have hnnG : ∀ y ∈ Pf, y ∉ S.image φ →
        0 ≤ ∏ a : ↥Pr, harmAtom (a.val) ss (y a) := by
      intro y _ _
      exact Finset.prod_nonneg (fun a _ => harmAtom_nonneg _ _ _)
    have hle : (∑ y ∈ S.image φ, ∏ a : ↥Pr, harmAtom (a.val) ss (y a))
        ≤ ∑ y ∈ Pf, ∏ a : ↥Pr, harmAtom (a.val) ss (y a) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_img hnnG
    have hpi : (∑ y ∈ Pf, ∏ a : ↥Pr, harmAtom (a.val) ss (y a))
        = ∏ a : ↥Pr, ∑ e ∈ Finset.Icc 0 N, harmAtom (a.val) ss e := by
      rw [hPf]
      exact (Finset.prod_univ_sum _ _).symm
    have hrow : ∀ a ∈ (Finset.univ : Finset ↥Pr),
        ∑ e ∈ Finset.Icc 0 N, harmAtom (a.val) ss e ≤ 1 + ap P x (a.val) := by
      intro a _
      have hmem' : a.val ∈ G.primes g := hPr ▸ a.property
      have hprime := G.prime g a.val hmem'
      have hp2 : 2 ≤ a.val := hprime.two_le
      have hp7 : 7 ≤ ((a.val : ℕ) : ℝ) := prime_ge_seven hx hG hmem'
      exact harm_row_le hx hp2 hp7
    have hnn_sum : ∀ a ∈ (Finset.univ : Finset ↥Pr),
        0 ≤ ∑ e ∈ Finset.Icc 0 N, harmAtom (a.val) ss e := by
      intro a _
      exact Finset.sum_nonneg (fun e _ => harmAtom_nonneg _ _ _)
    have hfin : (∏ a : ↥Pr, ∑ e ∈ Finset.Icc 0 N, harmAtom (a.val) ss e)
        ≤ ∏ a : ↥Pr, (1 + ap P x (a.val)) :=
      Finset.prod_le_prod₀ hnn_sum hrow
    have hconv : (∏ a : ↥Pr, (1 + ap P x (a.val)))
        = ∏ p ∈ Pr, (1 + ap P x p) :=
      Finset.prod_coe_sort Pr (fun p => 1 + ap P x p)
    calc ∑ w ∈ S, 1 / ((w : ℝ) ^ ss)
        = ∑ y ∈ S.image φ, ∏ a : ↥Pr, harmAtom (a.val) ss (y a) := hsum_eq
      _ ≤ ∑ y ∈ Pf, ∏ a : ↥Pr, harmAtom (a.val) ss (y a) := hle
      _ = ∏ a : ↥Pr, ∑ e ∈ Finset.Icc 0 N, harmAtom (a.val) ss e := hpi
      _ ≤ ∏ a : ↥Pr, (1 + ap P x (a.val)) := hfin
      _ = ∏ p ∈ Pr, (1 + ap P x p) := hconv
  have hprod_exp : ∏ p ∈ Pr, (1 + ap P x p)
      ≤ Real.exp (2 * Real.exp 1 * P.vmax) := by
    have hap_nonneg : ∀ p ∈ Pr, 0 ≤ ap P x p := by
      intro p hmem
      have hmem' : p ∈ G.primes g := hPr ▸ hmem
      have hprime := G.prime g p hmem'
      have hp2 : 2 ≤ p := hprime.two_le
      have hp2r : (2:ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      exact ap_nonneg hx hp2r
    have h1 := prod_one_add_le_exp Pr (fun p => ap P x p)
      (fun p hmem => hap_nonneg p hmem)
    have h2 : ∑ p ∈ Pr, ap P x p ≤ 2 * Real.exp 1 * P.vmax := hPr ▸ sum_ap_le_vmax hx hG
    exact le_trans h1 (Real.exp_le_exp.mpr h2)
  exact le_trans hprod_le hprod_exp

/-- `pgF` is nonneg (numerator nonneg, `w^s ≥ 0`). -/
lemma pgF_nonneg (P : Geometry) (x : ℝ) (G : PrimeGroups) (g : Fin G.size) (w : ℕ) :
    0 ≤ pgF P x G g w := by
  unfold pgF
  apply div_nonneg
  · apply div_nonneg
    · apply mul_nonneg
      · positivity
      · exact le_of_lt (zpow_pos (geom_q_pos P) _)
    · exact pow_nonneg (mass_nonneg G g) _
  · exact Real.rpow_nonneg (Nat.cast_nonneg w) _

/-- Per-group tilted mass `∑ pgF ≤ K₀`. -/
lemma per_group_le {P : Geometry} {x : ℝ} {G : PrimeGroups} {g : Fin G.size}
    {N : ℕ} (hx : Real.exp (thresh P) ≤ x) (hG : Admissible P x G) :
    ∑ w ∈ (Finset.Icc 1 N).filter (fun w => w.primeFactors ⊆ G.primes g),
      pgF P x G g w ≤ K0 P := by
  have hq := geom_q_pos P
  have hqell : (0:ℝ) < P.q ^ P.ell := pow_pos hq _
  have hvmin := geom_vmin_pos P
  have hvminell : (0:ℝ) < P.vmin ^ P.ell := pow_pos hvmin _
  have hM0 : (0:ℝ) ≤ M0 P := M0_nonneg P
  have hC1_nonneg : (0:ℝ) ≤ M0 P / (P.q ^ P.ell * P.vmin ^ P.ell) :=
    div_nonneg hM0 (le_of_lt (mul_pos hqell hvminell))
  have hmasspos : (0:ℝ) < mass G g := mass_pos_of_adm hG g
  have hMpos : (0:ℝ) < mass G g ^ P.ell := pow_pos hmasspos _
  have hkey : ∀ w ∈ (Finset.Icc 1 N).filter
      (fun w => w.primeFactors ⊆ G.primes g),
      pgF P x G g w ≤ (M0 P / (P.q ^ P.ell * P.vmin ^ P.ell))
        * (1 / ((w : ℝ) ^ (1 - theta P x))) := by
    intro w hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp (Finset.mem_of_mem_filter w hw)).1
    have hwpos : (0:ℝ) < (w : ℝ) := by exact_mod_cast hw1
    have hws : (0:ℝ) < ((w : ℝ) ^ (1 - theta P x)) := Real.rpow_pos_of_pos hwpos _
    have hA : (Nat.descFactorial (omegaGroup G g w) P.ell : ℝ)
          * P.q ^ (((omegaGroup G g w : ℤ) - (P.ell : ℤ)))
          ≤ M0 P / P.q ^ P.ell :=
      mark_factor_le P (omegaGroup G g w)
    have hmass : P.vmin ≤ mass G g := mass_ge_vmin hG g
    have hB : P.vmin ^ P.ell ≤ mass G g ^ P.ell :=
      pow_le_pow_left₀ (le_of_lt hvmin) hmass _
    have hA0_nonneg : (0:ℝ) ≤ M0 P / P.q ^ P.ell :=
      div_nonneg hM0 (le_of_lt hqell)
    have hdiv : (Nat.descFactorial (omegaGroup G g w) P.ell : ℝ)
          * P.q ^ (((omegaGroup G g w : ℤ) - (P.ell : ℤ))) / mass G g ^ P.ell
          ≤ (M0 P / P.q ^ P.ell) / P.vmin ^ P.ell := by
      rw [div_le_div_iff₀ hMpos hvminell]
      calc (Nat.descFactorial (omegaGroup G g w) P.ell : ℝ)
            * P.q ^ (((omegaGroup G g w : ℤ) - (P.ell : ℤ))) * P.vmin ^ P.ell
          ≤ (M0 P / P.q ^ P.ell) * P.vmin ^ P.ell :=
            mul_le_mul_of_nonneg_right hA (le_of_lt hvminell)
        _ ≤ (M0 P / P.q ^ P.ell) * mass G g ^ P.ell :=
            mul_le_mul_of_nonneg_left hB hA0_nonneg
    have hfin : ((Nat.descFactorial (omegaGroup G g w) P.ell : ℝ)
          * P.q ^ (((omegaGroup G g w : ℤ) - (P.ell : ℤ))) / mass G g ^ P.ell)
          / ((w : ℝ) ^ (1 - theta P x))
          ≤ ((M0 P / P.q ^ P.ell) / P.vmin ^ P.ell)
          / ((w : ℝ) ^ (1 - theta P x)) :=
      div_le_div_of_nonneg_right hdiv (le_of_lt hws)
    have hC1eq : ((M0 P / P.q ^ P.ell) / P.vmin ^ P.ell)
          / ((w : ℝ) ^ (1 - theta P x))
          = (M0 P / (P.q ^ P.ell * P.vmin ^ P.ell))
          * (1 / ((w : ℝ) ^ (1 - theta P x))) := by
      have hqne : P.q ^ P.ell ≠ 0 := ne_of_gt hqell
      have hvne : P.vmin ^ P.ell ≠ 0 := ne_of_gt hvminell
      have hwne : ((w : ℝ) ^ (1 - theta P x)) ≠ 0 := ne_of_gt hws
      field_simp
    unfold pgF
    rwa [hC1eq] at hfin
  calc ∑ w ∈ (Finset.Icc 1 N).filter (fun w => w.primeFactors ⊆ G.primes g),
        pgF P x G g w
      ≤ ∑ w ∈ (Finset.Icc 1 N).filter (fun w => w.primeFactors ⊆ G.primes g),
        (M0 P / (P.q ^ P.ell * P.vmin ^ P.ell))
        * (1 / ((w : ℝ) ^ (1 - theta P x))) := Finset.sum_le_sum hkey
    _ = (M0 P / (P.q ^ P.ell * P.vmin ^ P.ell)) * (∑ w ∈ (Finset.Icc 1 N).filter
        (fun w => w.primeFactors ⊆ G.primes g),
        1 / ((w : ℝ) ^ (1 - theta P x))) := by rw [Finset.mul_sum]
    _ ≤ (M0 P / (P.q ^ P.ell * P.vmin ^ P.ell))
        * Real.exp (2 * Real.exp 1 * P.vmax) :=
        mul_le_mul_of_nonneg_left (harm_sum_le hx hG) hC1_nonneg
    _ = K0 P := by unfold K0; ring

/-- Main task, proved from per-group bounds via product over groups. -/
theorem TiltedGroupMassTask_proof : TiltedGroupMassTask := by
  classical
  unfold TiltedGroupMassTask
  intro P
  refine ⟨Cmass P, ?_⟩
  apply Filter.Eventually.mono (Filter.eventually_ge_atTop (Real.exp (thresh P)))
  intro x hx G hG N
  show (∑ v ∈ Finset.Icc 1 N, if groupFreePart G v = 1 then
      markWeight G P.q (fun _ => P.ell) v / (v : ℝ) ^ (1 - theta P x) else 0)
    ≤ L x ^ Cmass P
  rw [← Finset.sum_filter]
  set S0 := (Finset.Icc 1 N).filter (fun v => groupFreePart G v = 1) with hS0
  set U := Finset.univ.biUnion G.primes with hU
  set Sg : Fin G.size → Finset ℕ :=
    fun g => (Finset.Icc 1 N).filter (fun w => w.primeFactors ⊆ G.primes g) with hSg
  set Pg : Finset (Fin G.size → ℕ) := Fintype.piFinset Sg with hPg
  set ψ : ℕ → (Fin G.size → ℕ) :=
    fun v g => ∏ p ∈ G.primes g, p ^ v.factorization p with hψ
  haveI := Classical.decEq (Fin G.size → ℕ)
  have hq : 0 < P.q := geom_q_pos P
  -- Free part characterization.
  have hfree : ∀ v : ℕ, groupFreePart G v = 1 ↔ v.primeFactors ⊆ U := by
    intro v
    unfold groupFreePart
    rw [← hU]
    constructor
    · intro h1 p hp
      by_contra hcon
      have hmem : p ∈ v.primeFactors \ U := Finset.mem_sdiff.mpr ⟨hp, hcon⟩
      have hdvd : p ^ v.factorization p
          ∣ ∏ q ∈ v.primeFactors \ U, q ^ v.factorization q :=
        Finset.dvd_prod_of_mem _ hmem
      have hpmem := Nat.mem_primeFactors.mp hp
      have hprime : p.Prime := hpmem.1
      have hpdvd : p ∣ v := hpmem.2.1
      have hvne0 : v ≠ 0 := hpmem.2.2
      have he : v.factorization p ≠ 0 := by
        intro h0
        have hdis := (Nat.factorization_eq_zero_iff v p).mp h0
        rcases hdis with h1' | h2' | h3'
        · exact h1' hprime
        · exact h2' hpdvd
        · exact hvne0 h3'
      have hge : 2 ≤ p ^ v.factorization p := by
        have hp1 : 1 ≤ p := by
          have h2 := hprime.two_le
          omega
        exact le_trans hprime.two_le (le_self_pow₀ hp1 he)
      have hpos : 0 < ∏ q ∈ v.primeFactors \ U, q ^ v.factorization q := by
        apply Finset.prod_pos
        intro q hqmem
        have hqp : q.Prime :=
          (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hqmem).1).1
        exact pow_pos hqp.pos _
      have hle : 2 ≤ ∏ q ∈ v.primeFactors \ U, q ^ v.factorization q :=
        le_trans hge (Nat.le_of_dvd hpos hdvd)
      omega
    · intro hsub
      have hempty : v.primeFactors \ U = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr hsub
      rw [hempty, Finset.prod_empty]
  have hmem0 : ∀ v ∈ S0, 1 ≤ v ∧ v ≤ N ∧ v.primeFactors ⊆ U := by
    intro v hv
    have hmem := Finset.mem_filter.mp (hS0 ▸ hv)
    have hw1 : 1 ≤ v := (Finset.mem_Icc.mp hmem.1).1
    have hwN : v ≤ N := (Finset.mem_Icc.mp hmem.1).2
    exact ⟨hw1, hwN, (hfree v).mp hmem.2⟩
  -- Splitting `v = ∏_g ψ v g`.
  have hsplit_all : ∀ v ∈ S0, v = ∏ g, ψ v g := by
    intro v hv
    obtain ⟨hv1, hvN, hvU⟩ := hmem0 v hv
    have hv := w_eq_prod_primes hv1 hvU
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin G.size))) G.primes := by
      intro g _ h _ hne
      exact G.disjoint g h hne
    have hbi : (∏ x ∈ Finset.univ.biUnion G.primes, x ^ v.factorization x)
        = ∏ x ∈ Finset.univ, ∏ i ∈ G.primes x, i ^ v.factorization i :=
      Finset.prod_biUnion hdisj
    rw [hU] at hv
    rw [hbi] at hv
    have eψ : (∏ g, ψ v g)
        = ∏ g ∈ Finset.univ, ∏ p ∈ G.primes g, p ^ v.factorization p :=
      Finset.prod_congr rfl (fun g _ => by rw [hψ])
    rw [eψ]
    exact hv
  have hpdvd_all : ∀ v ∈ S0, ∀ g, ψ v g ∣ v := by
    intro v hv g
    conv_rhs => rw [hsplit_all v hv]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g)
  have h1_all : ∀ v ∈ S0, ∀ g, 1 ≤ ψ v g := by
    intro v hv g
    have eψ : ψ v g = ∏ p ∈ G.primes g, p ^ v.factorization p := by rw [hψ]
    rw [eψ]
    show (0 : ℕ) < ∏ p ∈ G.primes g, p ^ v.factorization p
    apply Finset.prod_pos
    intro p hp
    have hprime : p.Prime := G.prime g p hp
    exact pow_pos hprime.pos _
  have hsub_all : ∀ v ∈ S0, ∀ g, (ψ v g).primeFactors ⊆ G.primes g := by
    intro v hv g q hq
    have hqmem := Nat.mem_primeFactors.mp hq
    have hqprime : q.Prime := hqmem.1
    have hqdvd : q ∣ ψ v g := hqmem.2.1
    have eψ : ψ v g = ∏ p ∈ G.primes g, p ^ v.factorization p := by rw [hψ]
    rw [eψ] at hqdvd
    have hqP : Prime q := hqprime.prime
    rw [hqP.dvd_finsetProd_iff _] at hqdvd
    obtain ⟨p, hpmem, hpdvdqp⟩ := hqdvd
    have hpdvd' : q ∣ p := hqprime.dvd_of_dvd_pow hpdvdqp
    have hprime : p.Prime := G.prime g p hpmem
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hprime).mp hpdvd'
    rw [heq]; exact hpmem
  have hmemG_all : ∀ v ∈ S0, ∀ g, ψ v g ∈ Sg g := by
    intro v hv g
    obtain ⟨hv1, hvN, _⟩ := hmem0 v hv
    have h1g := h1_all v hv g
    have hNg : ψ v g ≤ N :=
      le_trans (Nat.le_of_dvd (by omega) (hpdvd_all v hv g)) hvN
    have hmem : ψ v g ∈ (Finset.Icc 1 N).filter
        (fun w => w.primeFactors ⊆ G.primes g) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1g, hNg⟩, hsub_all v hv g⟩
    exact hmem
  -- `omegaGroup` agrees on `v` and its parts.
  have homega_all : ∀ v ∈ S0, ∀ g,
      omegaGroup G g v = omegaGroup G g (ψ v g) := by
    intro v hv g
    unfold omegaGroup
    have hfe : (G.primes g).filter (· ∣ v)
        = (G.primes g).filter (· ∣ ψ v g) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpmem, hpdvd⟩
        refine ⟨hpmem, ?_⟩
        have hprime : p.Prime := G.prime g p hpmem
        have hP : Prime p := hprime.prime
        rw [hsplit_all v hv] at hpdvd
        rw [hP.dvd_finsetProd_iff _] at hpdvd
        obtain ⟨h, _, hdh⟩ := hpdvd
        by_cases heq : h = g
        · rw [← heq]; exact hdh
        · have h1h := h1_all v hv h
          have hne : ψ v h ≠ 0 := by omega
          have hpmem' : p ∈ (ψ v h).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hprime, hdh, hne⟩
          have hinh : p ∈ G.primes h := (hsub_all v hv h) hpmem'
          have hdis := G.disjoint g h (fun e => heq e.symm)
          exact absurd hinh (Finset.disjoint_left.mp hdis hpmem)
      · rintro ⟨hpmem, hpdvd⟩
        exact ⟨hpmem, Dvd.dvd.trans hpdvd (hpdvd_all v hv g)⟩
    exact congrArg Finset.card hfe
  -- `markWeight` splits as a product of `pgF`s.
  have hmark_all : ∀ v ∈ S0,
      markWeight G P.q (fun _ => P.ell) v / (v : ℝ) ^ (1 - theta P x)
      = ∏ g, pgF P x G g (ψ v g) := by
    intro v hv
    obtain ⟨hv1, hvN, hvU⟩ := hmem0 v hv
    have e1 : ∀ g : Fin G.size,
        ((Nat.descFactorial (omegaGroup G g (ψ v g)) P.ell : ℝ)
          * P.q ^ (((omegaGroup G g (ψ v g) : ℤ)) - (P.ell : ℤ))
          / mass G g ^ P.ell)
        = (((Nat.descFactorial (omegaGroup G g v) P.ell : ℝ)) / mass G g ^ P.ell)
          * P.q ^ ((((omegaGroup G g v : ℤ)) - (P.ell : ℤ))) := by
      intro g
      rw [← homega_all v hv g]
      ring
    have e2 : (∏ g, ((Nat.descFactorial (omegaGroup G g (ψ v g)) P.ell : ℝ)
          * P.q ^ (((omegaGroup G g (ψ v g) : ℤ)) - (P.ell : ℤ))
          / mass G g ^ P.ell))
        = (∏ g, ((Nat.descFactorial (omegaGroup G g v) P.ell : ℝ))
          / mass G g ^ P.ell)
          * (∏ g, P.q ^ ((((omegaGroup G g v : ℤ)) - (P.ell : ℤ)))) :=
      calc (∏ g, ((Nat.descFactorial (omegaGroup G g (ψ v g)) P.ell : ℝ)
            * P.q ^ (((omegaGroup G g (ψ v g) : ℤ)) - (P.ell : ℤ))
            / mass G g ^ P.ell))
          = ∏ g, (((Nat.descFactorial (omegaGroup G g v) P.ell : ℝ))
            / mass G g ^ P.ell
            * P.q ^ ((((omegaGroup G g v : ℤ)) - (P.ell : ℤ)))) :=
            Finset.prod_congr rfl (fun g _ => e1 g)
        _ = (∏ g, ((Nat.descFactorial (omegaGroup G g v) P.ell : ℝ))
            / mass G g ^ P.ell)
            * (∏ g, P.q ^ ((((omegaGroup G g v : ℤ)) - (P.ell : ℤ)))) :=
            Finset.prod_mul_distrib
    have hexp : (∑ g : Fin G.size,
          ((omegaGroup G g v : ℤ) - (P.ell : ℤ)))
        = ((omega G v : ℤ) - ∑ g : Fin G.size, (((fun _ => P.ell) g : ℤ))) := by
      unfold omega
      rw [Nat.cast_sum, Finset.sum_sub_distrib]
    have hQ : P.q ^ ((omega G v : ℤ) - ∑ g : Fin G.size, (((fun _ => P.ell) g : ℤ)))
        = ∏ g, P.q ^ ((((omegaGroup G g v : ℤ)) - (P.ell : ℤ))) := by
      rw [← zpow_sum_eq (Finset.univ : Finset (Fin G.size))
        (fun g => ((omegaGroup G g v : ℤ) - (P.ell : ℤ))) (ne_of_gt hq)]
      congr 1
      exact hexp.symm
    have e3 : (∏ g, ((ψ v g : ℝ)) ^ (1 - theta P x))
        = (v : ℝ) ^ (1 - theta P x) := by
      have hnn : ∀ g ∈ (Finset.univ : Finset (Fin G.size)),
          (0 : ℝ) ≤ (((ψ v g : ℕ)) : ℝ) :=
        fun g _ => Nat.cast_nonneg _
      have e := rpow_prod_eq Finset.univ
        (fun g => (((ψ v g : ℕ)) : ℝ)) (1 - theta P x) hnn
      rw [← e]
      congr 1
      have hc := (congrArg (fun n : ℕ => ((n : ℝ))) (hsplit_all v hv)).symm
      rw [Nat.cast_prod] at hc
      exact hc
    have r1 : (∏ g, pgF P x G g (ψ v g))
        = (∏ g, ((Nat.descFactorial (omegaGroup G g (ψ v g)) P.ell : ℝ)
          * P.q ^ (((omegaGroup G g (ψ v g) : ℤ)) - (P.ell : ℤ))
          / mass G g ^ P.ell))
          / (∏ g, ((ψ v g : ℝ)) ^ (1 - theta P x)) := by
      unfold pgF
      exact Finset.prod_div_distrib _ _
    have hmw : markWeight G P.q (fun _ => P.ell) v
        = (P.q ^ ((omega G v : ℤ) - ∑ g : Fin G.size, (((fun _ => P.ell) g : ℤ))))
          * (∏ g, ((Nat.descFactorial (omegaGroup G g v) P.ell : ℝ))
            / mass G g ^ P.ell) := rfl
    rw [r1, e2, ← hQ, e3, hmw]
    ring
  -- Injection into the pi-product.
  have hinjG : Set.InjOn ψ (↑S0) := by
    intro a ha b hb hab
    have ha0 := Finset.mem_coe.mp ha
    have hb0 := Finset.mem_coe.mp hb
    have ha_eq := hsplit_all a ha0
    have hb_eq := hsplit_all b hb0
    have hparts : (∏ g, ψ a g) = ∏ g, ψ b g :=
      congrArg (fun f => ∏ g, f g) hab
    exact ha_eq.trans (hparts.trans hb_eq.symm)
  have hsumG : (∑ v ∈ S0, markWeight G P.q (fun _ => P.ell) v
        / (v : ℝ) ^ (1 - theta P x))
      = ∑ y ∈ S0.image ψ, ∏ g, pgF P x G g (y g) := by
    rw [Finset.sum_image hinjG]
    exact Finset.sum_congr rfl (fun v hv => hmark_all v hv)
  have hsubG_img : S0.image ψ ⊆ Pg := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact Fintype.mem_piFinset.mpr (hmemG_all v hv)
  have hnnG2 : ∀ y ∈ Pg, y ∉ S0.image ψ →
      0 ≤ ∏ g, pgF P x G g (y g) := by
    intro y _ _
    exact Finset.prod_nonneg (fun g _ => pgF_nonneg P x G g (y g))
  have hleG : (∑ y ∈ S0.image ψ, ∏ g, pgF P x G g (y g))
      ≤ ∑ y ∈ Pg, ∏ g, pgF P x G g (y g) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubG_img hnnG2
  have hpiG : (∑ y ∈ Pg, ∏ g, pgF P x G g (y g))
      = ∏ g, ∑ w ∈ Sg g, pgF P x G g w :=
    (Finset.prod_univ_sum _ _).symm
  have hfinG1 : (∏ g, ∑ w ∈ Sg g, pgF P x G g w) ≤ ∏ g, K0 P :=
    Finset.prod_le_prod₀
      (fun g _ => Finset.sum_nonneg (fun w _ => pgF_nonneg P x G g w))
      (fun g _ => per_group_le hx hG)
  have hfinG2 : (∏ _g : Fin G.size, K0 P) = (K0 P) ^ G.size := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Size bound and `K0^size ≤ L^C`.
  have hcard : G.small.card + G.big.card = G.size := by
    have hbig : G.big = Finset.univ \ G.small := rfl
    have h1 : G.small.card + (Finset.univ \ G.small).card
        = (Finset.univ : Finset (Fin G.size)).card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
      exact Nat.add_sub_cancel' (Finset.card_le_univ _)
    rw [hbig, h1, Finset.card_univ, Fintype.card_fin]
  have hsize : (G.size : ℝ) ≤ 2 * P.C₀ * T x := by
    have hs : ((G.small.card : ℕ) : ℝ) ≤ P.C₀ * T x := hG.1.2
    have hb : ((G.big.card : ℕ) : ℝ) ≤ P.C₀ * T x := hG.2.1.2
    have hc : (G.size : ℝ) = ((G.small.card : ℕ) : ℝ) + ((G.big.card : ℕ) : ℝ) := by
      exact_mod_cast hcard.symm
    rw [hc]
    linarith
  have hKL : (K0 P) ^ G.size ≤ L x ^ Cmass P := by
    have hK0 : 0 < K0 P := K0_pos P
    have hL1 : 1 < L x := L_gt_one_of_ge hx
    have hLpos : 0 < L x := L_pos_of_ge hx
    have e1 : (K0 P) ^ G.size = Real.exp ((G.size : ℝ) * Real.log (K0 P)) := by
      conv_lhs => rw [← Real.exp_log hK0, ← Real.exp_nat_mul]
    have e2 : L x ^ Cmass P = Real.exp (Real.log (L x) * Cmass P) :=
      Real.rpow_def_of_pos hLpos _
    rw [e1, e2]
    apply Real.exp_le_exp.mpr
    have hT : T x = Real.log (L x) := rfl
    have hlogL : 0 < Real.log (L x) := Real.log_pos hL1
    have hC0 : 0 < P.C₀ := geom_C0_pos P
    by_cases hK : Real.log (K0 P) ≤ 0
    · have h1 : (G.size : ℝ) * Real.log (K0 P) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hK
      have h2 : 0 ≤ Real.log (L x) * Cmass P :=
        mul_nonneg (le_of_lt hlogL) (Cmass_nonneg P)
      linarith
    · push Not at hK
      have hnn : (0 : ℝ) ≤ 2 * P.C₀ * Real.log (K0 P) :=
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hC0)) (le_of_lt hK)
      have hmax : Cmass P = 2 * P.C₀ * Real.log (K0 P) := by
        unfold Cmass
        exact max_eq_right hnn
      rw [hmax]
      have hsize2 : (G.size : ℝ) ≤ 2 * P.C₀ * Real.log (L x) := by
        rw [← hT]; exact hsize
      calc (G.size : ℝ) * Real.log (K0 P)
          ≤ (2 * P.C₀ * Real.log (L x)) * Real.log (K0 P) :=
            mul_le_mul_of_nonneg_right hsize2 (le_of_lt hK)
        _ = Real.log (L x) * (2 * P.C₀ * Real.log (K0 P)) := by ring
  calc (∑ v ∈ S0, markWeight G P.q (fun _ => P.ell) v / (v : ℝ) ^ (1 - theta P x))
      = ∑ y ∈ S0.image ψ, ∏ g, pgF P x G g (y g) := hsumG
    _ ≤ ∑ y ∈ Pg, ∏ g, pgF P x G g (y g) := hleG
    _ = ∏ g, ∑ w ∈ Sg g, pgF P x G g w := hpiG
    _ ≤ ∏ _g : Fin G.size, K0 P := hfinG1
    _ = (K0 P) ^ G.size := hfinG2
    _ ≤ L x ^ Cmass P := hKL

end Erdos821.P6Mass

end
end

-- Source module Erdos821.S56.Tasks
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- The exceptional slot is fixed first as a divisor. Pure-prime slots in
each disjoint band have at most r₀! orderings, cancelled by the normalization.
This is §5, equation typeii-weight-bounds, first assertion. -/
def SlotMultiplicityTask : Prop :=
  ∀ D : BandData, D.Valid → ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop,
    ∀ v : ℕ, D.aQ x jstar v ≤ (v.divisors.card : ℝ)

/-- Finite tilted marked harmonic mass, uniform in the truncation N. The
one-group Euler expansion uses aₚ=(p^(1-θ)-1)⁻¹, θ=L^(-d), aₚ≤2e/p;
the product over O(T) groups is a fixed power of L. This avoids a summability
obligation in the consuming Type II tail argument. -/
def TiltedGroupMassTask : Prop :=
  ∀ P : Geometry, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ G : PrimeGroups, Admissible P x G → ∀ N : ℕ,
      (∑ v ∈ Finset.Icc 1 N,
        if groupFreePart G v = 1 then
          markWeight G P.q (fun _ => P.ell) v /
            (v : ℝ) ^ (1 - L x ^ (-P.d))
        else 0) ≤ L x ^ C

end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.Rankin
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem markWeight_nonneg (G : PrimeGroups) (q : ℝ) (hq : 0 ≤ q)
    (t : Fin G.size → ℕ) (n : ℕ) : 0 ≤ markWeight G q t n := by
  unfold markWeight
  apply mul_nonneg (zpow_nonneg hq _)
  apply Finset.prod_nonneg
  intro g _
  have hm : 0 ≤ mass G g := Finset.sum_nonneg (fun p _ => by positivity)
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm _)

/-- The finite Rankin inequality has no summability premise. -/
theorem rankin_tail_bound (s : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ n ∈ s, 0 < n) (hw : ∀ n ∈ s, 0 ≤ w n)
    (Y theta : ℝ) (hY : 0 < Y) (htheta : 0 < theta) :
    (∑ n ∈ s, if Y < (n : ℝ) then w n / n else 0) ≤
      Y ^ (-theta) * ∑ n ∈ s, w n / (n : ℝ) ^ (1 - theta) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hs n hn
  by_cases hlarge : Y < (n : ℝ)
  · rw [ite_eq_left hlarge]
    have hbase : (n : ℝ) ^ (-theta) ≤ Y ^ (-theta) :=
      Real.rpow_le_rpow_of_nonpos hY hlarge.le (by linarith)
    have heq : w n / n = (n : ℝ) ^ (-theta) *
        (w n / (n : ℝ) ^ (1 - theta)) := by
      calc
        _ = w n * (n : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; rfl
        _ = w n * ((n : ℝ) ^ (-theta) * (n : ℝ) ^ (-(1 - theta))) := by
          rw [← Real.rpow_add hp]
          congr 2
          ring
        _ = _ := by rw [Real.rpow_neg hp.le (1 - theta)]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hbase
      (div_nonneg (hw n hn) (Real.rpow_nonneg hp.le _))
  · rw [ite_eq_right hlarge]
    exact mul_nonneg (Real.rpow_nonneg hY.le _) (div_nonneg (hw n hn)
      (Real.rpow_nonneg hp.le _))

theorem rankin_log_identity (x sigma d : ℝ) (hx : 1 < x) :
    (x ^ sigma) ^ (-(L x ^ (-d))) =
      Real.exp (-sigma * L x ^ (1 - d)) := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hL : 0 < L x := Real.log_pos hx
  rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos]
  have hpow : L x ^ (1 - d) = L x * L x ^ (-d) := by
    rw [sub_eq_add_neg, Real.rpow_add hL, Real.rpow_one]
  rw [hpow]
  congr 1
  unfold L
  ring

/-- The only analytic input here is the explicitly named tilted mass task.
The conversion to the paper's group-prime tail is exact. -/
theorem group_tail_of_tilted (hMass : TiltedGroupMassTask)
    (P : Geometry) (sigma : ℝ) (_hsigma : 0 < sigma) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ G : PrimeGroups, Admissible P x G → ∀ N : ℕ,
        (∑ v ∈ Finset.Icc 1 N,
          if groupFreePart G v = 1 ∧ x ^ sigma < (v : ℝ) then
            markWeight G P.q (fun _ => P.ell) v / v else 0) ≤
          Real.exp (-sigma * L x ^ (1 - P.d)) * L x ^ C := by
  obtain ⟨C, hevent⟩ := hMass P
  refine ⟨C, ?_⟩
  filter_upwards [hevent, eventually_gt_atTop 1] with x hx hx1
  intro G hG N
  let w : ℕ → ℝ := fun v => if groupFreePart G v = 1 then
    markWeight G P.q (fun _ => P.ell) v else 0
  have hw (v : ℕ) : 0 ≤ w v := by
    dsimp [w]
    split_ifs
    · exact markWeight_nonneg G P.q P.damping.1.le _ v
    · exact le_rfl
  have htail := rankin_tail_bound (Finset.Icc 1 N) w
    (fun v hv => Nat.zero_lt_of_lt (Finset.mem_Icc.mp hv).1)
    (fun v _ => hw v) (x ^ sigma) (L x ^ (-P.d))
    (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _) (Real.rpow_pos_of_pos (Real.log_pos hx1) _)
  have hmass' : (∑ v ∈ Finset.Icc 1 N, w v / (v : ℝ) ^ (1 - L x ^ (-P.d))) ≤
      L x ^ C := by
    simpa only [w, ite_div, zero_div] using hx G hG N
  have hfinal := htail.trans (mul_le_mul_of_nonneg_left hmass'
    (Real.rpow_nonneg (Real.rpow_nonneg (le_of_lt (zero_lt_one.trans hx1)) _) _))
  rw [rankin_log_identity x sigma P.d hx1] at hfinal
  convert hfinal using 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hp : groupFreePart G v = 1 <;> by_cases hcut : x ^ sigma < (v : ℝ) <;>
    simp [w, hp, hcut]


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.ProcessedSlots
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

abbrev AllSlotIndex (D : BandData) (x : ℝ) := Fin ((D.last x + 1) * D.r₀)

def decodeSlot (D : BandData) (x : ℝ) : AllSlotIndex D x ≃ D.Slot x :=
  finProdFinEquiv.symm

def pureIndices (D : BandData) (x : ℝ) (jstar : ℕ) : Finset (AllSlotIndex D x) :=
  Finset.univ.filter fun i => ¬((decodeSlot D x i).1.val = jstar ∧
    (decodeSlot D x i).2.val = 0)

abbrev ProcessedIndex (D : BandData) (x : ℝ) (jstar : ℕ) :=
  Fin (pureIndices D x jstar).card

def processedSlot (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar) : D.Slot x :=
  decodeSlot D x (((pureIndices D x jstar).orderIsoOfFin rfl i).val)

def processedLog (D : BandData) {x : ℝ} {jstar : ℕ} (z : D.Lists x jstar)
    (i : ProcessedIndex D x jstar) : ℝ := Real.log (z (processedSlot D x jstar i)).val

def processedScale (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar) : ℝ := D.scale x (processedSlot D x jstar i).1.val

theorem processed_not_exceptional (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar) :
    ¬((processedSlot D x jstar i).1.val = jstar ∧
      (processedSlot D x jstar i).2.val = 0) :=
  (Finset.mem_filter.mp ((pureIndices D x jstar).orderEmbOfFin_mem rfl i)).2

theorem processedSlot_injective (D : BandData) (x : ℝ) (jstar : ℕ) :
    Function.Injective (processedSlot D x jstar) :=
  (decodeSlot D x).injective.comp ((pureIndices D x jstar).orderEmbOfFin rfl).injective

theorem processed_log_bounds (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (i : ProcessedIndex D x jstar) :
    D.c₁ * processedScale D x jstar i ≤ processedLog D z i ∧
      processedLog D z i ≤ D.c₂ * processedScale D x jstar i :=
  slot_log_bounds D z (processedSlot D x jstar i)

theorem processed_log_pos (D : BandData) (hD : D.Valid) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (hL : 0 < L x) (i : ProcessedIndex D x jstar) :
    0 < processedLog D z i ∧ 0 < processedScale D x jstar i := by
  have hs := scale_pos D hD x hL (processedSlot D x jstar i).1.val
  exact ⟨(mul_pos hD.2.1 hs).trans_le (processed_log_bounds D z i).1, hs⟩

theorem processed_card_bound (D : BandData) (hD : D.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ jstar : ℕ, ((pureIndices D x jstar).card : ℝ) ≤ C * T x := by
  obtain ⟨C, hC, hx⟩ := band_count_bound D hD
  refine ⟨C * D.r₀, mul_pos hC (by exact_mod_cast (zero_lt_one.trans_le hD.1)), ?_⟩
  filter_upwards [hx] with x hx
  intro jstar
  have hcard : (pureIndices D x jstar).card ≤ (D.last x + 1) * D.r₀ := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  calc
    _ ≤ (((D.last x + 1) * D.r₀ : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ C * D.r₀ * T x := by
      push_cast at hx ⊢
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg D.r₀ : (0 : ℝ) ≤ D.r₀)


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.GeometricScales
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem scale_add (D : BandData) (x : ℝ) (j k : ℕ) :
    D.scale x (j + k) = D.scale x j * (D.ratio⁻¹) ^ k := by
  simp only [BandData.scale, pow_add, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

theorem scale_tail_bound (D : BandData) (hD : D.Valid) (x : ℝ) (hL : 0 < L x)
    (j N : ℕ) :
    (∑ k ∈ Finset.Icc j N, D.scale x k) ≤ D.scale x j / (1 - D.ratio⁻¹) := by
  have hr : 1 < D.ratio := hD.2.2.2.2.1
  have hrpos : 0 < D.ratio := zero_lt_one.trans hr
  have hir : 0 ≤ D.ratio⁻¹ := inv_nonneg.mpr hrpos.le
  have hir1 : D.ratio⁻¹ < 1 := (inv_lt_one₀ hrpos).mpr hr
  have hg := hasSum_geometric_of_lt_one hir hir1
  let s := (Finset.Icc j N).image (fun k => k - j)
  have hinj : Set.InjOn (fun k : ℕ => k - j) (Finset.Icc j N) := by
    intro k hk l hl heq
    obtain ⟨hk, _⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hl, _⟩ := Finset.mem_Icc.mp hl
    dsimp only at heq
    omega
  have heq : (∑ k ∈ Finset.Icc j N, D.scale x k) =
      D.scale x j * ∑ k ∈ s, (D.ratio⁻¹) ^ k := by
    rw [Finset.mul_sum, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : j ≤ k := (Finset.mem_Icc.mp hk).1
    conv_lhs => rw [← Nat.add_sub_of_le hkj, scale_add]
  rw [heq, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (scale_pos D hD x hL j).le
  simpa only [hg.tsum_eq] using hg.summable.sum_le_tsum s (fun k _ => pow_nonneg hir k)

theorem processed_band_monotone (D : BandData) (x : ℝ) (jstar : ℕ)
    (i t : ProcessedIndex D x jstar) (hit : i ≤ t) :
    (processedSlot D x jstar i).1.val ≤ (processedSlot D x jstar t).1.val := by
  have h := ((pureIndices D x jstar).orderIsoOfFin rfl).monotone hit
  have hval : (((pureIndices D x jstar).orderIsoOfFin rfl i).val).val ≤
      (((pureIndices D x jstar).orderIsoOfFin rfl t).val).val := h
  exact Nat.div_le_div_right hval


theorem all_slot_scale_sum (D : BandData) (x : ℝ) (j : ℕ) :
    (∑ s ∈ Finset.univ.filter (fun s : D.Slot x => j ≤ s.1.val),
      D.c₂ * D.scale x s.1.val) =
      (D.r₀ : ℝ) * D.c₂ * ∑ k ∈ Finset.Icc j (D.last x), D.scale x k := by
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [mul_ite, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    if j ≤ k then (D.r₀ : ℝ) * (D.c₂ * D.scale x k) else 0) (D.last x + 1)]
  have hset : (Finset.range (D.last x + 1)).filter (fun k => j ≤ k) =
      Finset.Icc j (D.last x) := by ext k; simp; omega
  rw [← Finset.sum_filter, hset]
  simp only [← mul_assoc, ← Finset.mul_sum]

theorem processed_log_tail_bound (D : BandData) (hD : D.Valid) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (hL : 0 < L x) (i : ProcessedIndex D x jstar) :
    (∑ t ∈ Finset.univ.filter (fun t : ProcessedIndex D x jstar => i.val ≤ t.val),
      processedLog D z t) ≤
      (D.r₀ : ℝ) * D.c₂ * processedScale D x jstar i / (1 - D.ratio⁻¹) := by
  let s := Finset.univ.filter (fun t : ProcessedIndex D x jstar => i.val ≤ t.val)
  let f := processedSlot D x jstar
  let q := Finset.univ.filter (fun a : D.Slot x => (f i).1.val ≤ a.1.val)
  have hsub : s.image f ⊆ q := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      processed_band_monotone D x jstar i t (Finset.mem_filter.mp ht).2⟩
  have hc2 : 0 < D.c₂ := hD.2.1.trans hD.2.2.1
  calc
    _ ≤ ∑ t ∈ s, D.c₂ * D.scale x (f t).1.val := by
      apply Finset.sum_le_sum
      intro t _
      exact (processed_log_bounds D z t).2
    _ = ∑ a ∈ s.image f, D.c₂ * D.scale x a.1.val := by
      rw [Finset.sum_image]
      exact fun a _ b _ h => processedSlot_injective D x jstar h
    _ ≤ ∑ a ∈ q, D.c₂ * D.scale x a.1.val :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun a _ _ => mul_nonneg hc2.le (scale_pos D hD x hL a.1.val).le)
    _ = (D.r₀ : ℝ) * D.c₂ * ∑ k ∈ Finset.Icc (f i).1.val (D.last x), D.scale x k :=
      all_slot_scale_sum D x (f i).1.val
    _ ≤ (D.r₀ : ℝ) * D.c₂ * (D.scale x (f i).1.val / (1 - D.ratio⁻¹)) :=
      mul_le_mul_of_nonneg_left (scale_tail_bound D hD x hL _ _) (by positivity)
    _ = _ := by dsimp [f, processedScale]; ring

theorem scale_antitone (D : BandData) (hD : D.Valid) (x : ℝ) (hL : 0 < L x)
    (i j : ℕ) (hij : i ≤ j) : D.scale x j ≤ D.scale x i := by
  have hr : 1 < D.ratio := hD.2.2.2.2.1
  exact div_le_div_of_nonneg_left (mul_pos hD.2.2.2.1 hL).le
    (pow_pos (zero_lt_one.trans hr) i) (pow_le_pow_right₀ hr.le hij)

def argumentRadius (D : BandData) : ℝ :=
  (D.r₀ : ℝ) * D.c₂ / (1 - D.ratio⁻¹) + D.c₂ + 1

theorem processed_argument_cap (D : BandData) (hD : D.Valid) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (hL : 0 < L x) (i : ProcessedIndex D x jstar) :
    (∑ t ∈ Finset.univ.filter (fun t : ProcessedIndex D x jstar => i.val ≤ t.val),
      processedLog D z t) + (D.c₂ + 1) * D.scale x (D.last x) ≤
        argumentRadius D * processedScale D x jstar i := by
  have ht := processed_log_tail_bound D hD z hL i
  have hc2 : 0 < D.c₂ := hD.2.1.trans hD.2.2.1
  have hs := scale_antitone D hD x hL (processedSlot D x jstar i).1.val (D.last x)
    (Nat.le_of_lt_succ (processedSlot D x jstar i).1.isLt)
  have hterm := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ D.c₂ + 1)
  have heq : (D.r₀ : ℝ) * D.c₂ * processedScale D x jstar i / (1 - D.ratio⁻¹) +
      (D.c₂ + 1) * processedScale D x jstar i =
      argumentRadius D * processedScale D x jstar i := by unfold argumentRadius; ring
  rw [← heq]
  exact add_le_add ht hterm


end Erdos821.S56Core

end
end

-- Source module Erdos821.P7.HarmonicP
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- A uniform bound on positive initial intervals also bounds all finite
subsets, hence the genuine infinite mass. -/
theorem summable_and_tsum_le_of_Icc (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ n, 0 ≤ f n) (hf0 : f 0 = 0)
    (hB : ∀ N, (∑ n ∈ Finset.Icc 1 N, f n) ≤ B) :
    Summable f ∧ (∑' n, f n) ≤ B := by
  have hs (s : Finset ℕ) : (∑ n ∈ s, f n) ≤ B := by
    have heq : (∑ n ∈ s, f n) = ∑ n ∈ s.filter (fun n => 0 < n), f n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : 0 < n
      · simp [hn]
      · have hn0 : n = 0 := by omega
        simp [hn, hn0, hf0]
    have hsub : s.filter (fun n => 0 < n) ⊆ Finset.Icc 1 (s.sup id) := by
      intro n hn
      obtain ⟨hns, hn0⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨hn0, Finset.le_sup (f := id) hns⟩
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)).trans (hB _)
  exact ⟨summable_of_sum_le hf hs, Real.tsum_le_of_sum_le hf hs⟩

def groupHarmonicTerm (P : Geometry) (G : PrimeGroups) (r : ℕ) : ℝ :=
  if 0 < r ∧ groupFreePart G r = 1 then
    markWeight G P.q (fun _ => P.ell) r / r else 0

theorem groupHarmonicTerm_nonneg (P : Geometry) (G : PrimeGroups) (r : ℕ) :
    0 ≤ groupHarmonicTerm P G r := by
  unfold groupHarmonicTerm
  split_ifs
  · exact div_nonneg (markWeight_nonneg G P.q P.damping.1.le _ _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- The ordinary harmonic terms are dominated by the accepted tilted terms. -/
theorem harmonic_sum_le_tilted (P : Geometry) (G : PrimeGroups) (x : ℝ)
    (hL : 0 ≤ L x) (N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, groupHarmonicTerm P G r) ≤
      ∑ r ∈ Finset.Icc 1 N, if groupFreePart G r = 1 then
        markWeight G P.q (fun _ => P.ell) r /
          (r : ℝ) ^ (1 - L x ^ (-P.d)) else 0 := by
  apply Finset.sum_le_sum
  intro r hr
  have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  by_cases hp : groupFreePart G r = 1
  · simp only [groupHarmonicTerm, hr0, hp, and_self, ite_true]
    have hpow : (r : ℝ) ^ (1 - L x ^ (-P.d)) ≤ r := by
      calc
        _ ≤ (r : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1
          (by linarith [Real.rpow_nonneg hL (-P.d)])
        _ = r := Real.rpow_one _
    exact div_le_div_of_nonneg_left (markWeight_nonneg G P.q P.damping.1.le _ _)
      (Real.rpow_pos_of_pos hrR _) hpow
  · simp [groupHarmonicTerm, hp]

/-- Summability and the polynomial upper bound are consequences of the finite
tilted mass estimate; no convention for divergent tsums is used. -/
theorem group_harmonic_summable_polylog (P : Geometry) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ G : PrimeGroups, Admissible P x G →
      Summable (groupHarmonicTerm P G) ∧
        (∑' r, groupHarmonicTerm P G r) ≤ L x ^ C := by
  obtain ⟨C, he⟩ := Erdos821.P6Mass.TiltedGroupMassTask_proof P
  refine ⟨C, ?_⟩
  filter_upwards [he, Erdos821.S56Core.tendsto_L.eventually (eventually_ge_atTop 0)]
    with x hx hL
  intro G hG
  apply summable_and_tsum_le_of_Icc _ _ (groupHarmonicTerm_nonneg P G)
    (by simp [groupHarmonicTerm])
  intro N
  exact (harmonic_sum_le_tilted P G x hL N).trans (hx G hG N)

theorem harmonicP_summable_polylog (D : BandData) (hD : D.Valid) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      Summable (groupHarmonicTerm D.geometry (D.groups x)) ∧
        D.harmonicP x ≤ L x ^ C := by
  obtain ⟨C, he⟩ := group_harmonic_summable_polylog D.geometry
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, _, _, hv⟩ := hD
  refine ⟨C, ?_⟩
  filter_upwards [he, hv] with x hx hvx
  exact hx (D.groups x) hvx.1

/-- The finite Rankin tail estimate passes to the infinite harmonic measure. -/
theorem group_harmonic_tail (P : Geometry) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ G : PrimeGroups, Admissible P x G →
      (∑' r : ℕ, if x ^ sigma < (r : ℝ) then groupHarmonicTerm P G r else 0) ≤
        Real.exp (-sigma * L x ^ (1 - P.d)) * L x ^ C := by
  have hm : Erdos821.S56Core.TiltedGroupMassTask :=
    Erdos821.P6Mass.TiltedGroupMassTask_proof
  obtain ⟨C, he⟩ := Erdos821.S56Core.group_tail_of_tilted hm P sigma hsigma
  refine ⟨C, ?_⟩
  filter_upwards [he] with x hx
  intro G hG
  apply (summable_and_tsum_le_of_Icc
    (fun r => if x ^ sigma < (r : ℝ) then groupHarmonicTerm P G r else 0)
    _ (fun r => by split_ifs; exact groupHarmonicTerm_nonneg P G r; exact le_rfl)
    (by simp [groupHarmonicTerm]) ?_).2
  intro N
  have heq : (∑ r ∈ Finset.Icc 1 N,
      if x ^ sigma < (r : ℝ) then groupHarmonicTerm P G r else 0) =
      ∑ r ∈ Finset.Icc 1 N, if groupFreePart G r = 1 ∧ x ^ sigma < (r : ℝ) then
        markWeight G P.q (fun _ => P.ell) r / r else 0 := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
    by_cases hp : groupFreePart G r = 1 <;> by_cases hc : x ^ sigma < (r : ℝ) <;>
      simp [groupHarmonicTerm, hr0, hp, hc]
  rw [heq]
  exact hx G hG N

theorem harmonicP_tail (D : BandData) (hD : D.Valid) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      (∑' r : ℕ, if x ^ sigma < (r : ℝ) then
        groupHarmonicTerm D.geometry (D.groups x) r else 0) ≤
          Real.exp (-sigma * L x ^ (1 - D.geometry.d)) * L x ^ C := by
  obtain ⟨C, he⟩ := group_harmonic_tail D.geometry sigma hsigma
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, _, _, hv⟩ := hD
  refine ⟨C, ?_⟩
  filter_upwards [he, hv] with x hx hvx
  exact hx (D.groups x) hvx.1

end Erdos821.P7Core

end
end
