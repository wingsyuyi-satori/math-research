module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import XU012
public import XU070
public import XU073
public import XU074
public import XUCommon

@[expose] public section

-- Source module Erdos821.P5MarkedEnergy.FinalPiece
section
/-! The energy of one smooth piece and one character, at a fixed large `x`. -/

noncomputable section
open scoped BigOperators
open MeasureTheory Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic P5Core

/-- The support of a smooth piece inside the summation range. -/
def spiece (lo hi Y : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊).filter
    (fun n => ptA lo i * Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (ptA lo i * Y))

/-- The local Mellin energy statement at a fixed decay index. -/
def LocalMellinAt (j : ℕ) (K : ℝ) : Prop :=
  ∀ (Y H : ℝ) (s : Finset ℕ) (a : ℕ → ℂ),
    10 ≤ Y → 1 ≤ H → H ≤ Y / 10 →
    (∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
    (∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s a θ‖ ^ 2) ≤
      K / Y * (∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a t‖ ^ 2) +
      K * (H / Y) ^ 2 * sqNorm s a

theorem psi_support {lo : ℝ} (hlo : 0 < lo) (i : ℕ) {y : ℝ} (hy : psi lo i y ≠ 0) :
    ptA lo i ≤ y ∧ y ≤ 2 * ptA lo i := by
  by_contra h
  apply hy
  apply psi_eq_zero hlo i
  intro hmem
  apply h
  exact ⟨hmem.1, hmem.2.trans (ptA_two_step_le hlo i)⟩

theorem wmv_frac_le {Z ih ℓ Lx : ℝ} (hZ : 0 < Z) (hinv : ih ≤ 16 * Z) (hℓ : ℓ ≤ 2 * Lx) :
    (ih + 16 * Z * ℓ) / Z ≤ 16 * (1 + 2 * Lx) := by
  rw [div_le_iff₀ hZ]
  have := mul_le_mul_of_nonneg_left hℓ (show (0 : ℝ) ≤ 16 * Z by positivity)
  linarith

set_option maxHeartbeats 2000000 in
theorem piece_bound : ∃ K3r c3r Y0sp KW cW : ℝ, 0 < K3r ∧ 0 ≤ c3r ∧ 1 < Y0sp ∧ 0 < KW ∧ 0 ≤ cW ∧
    ∀ (P : Geometry) (x C τ η B A_s A_l B0 K_ex K_l lo hi KLM Kmc Cmk R εt : ℝ) (j : ℕ)
      (G : PrimeGroups) (E : Endpoint) (Y H v : ℝ) (t : Fin G.size → ℕ) (b : Tuple G t → ℂ)
      (Ψ : ℝ → ℂ) (r : ℕ) (u : ℤ) (gs : Fin G.size) (ls : Fin (t gs)) (i : ℕ)
      (χ : DirichletCharacter ℂ r) (a : (Fin 1 → ℝ) → ℂ),
      ExcAt P.a P.b A_s K_ex x → LongAt τ η C B0 K_l A_l x → 0 < K_l →
      LocalMellinAt j KLM → 0 < KLM → 4 ≤ j →
      Admissible P x G → EndpointBound x C τ η E → discrepancy x B E.alpha → gs ∈ G.small →
      1 ≤ r → (r : ℝ) ≤ L x ^ C →
      (∀ k, ‖Wres G t gs ls P.q b k‖ ≤ mass G gs * L x ^ Cmk) →
      0 < lo → (∀ y, Ψ y ≠ 0 → lo ≤ y ∧ y ≤ hi) →
      Integrable a → (∫ ξ, ‖a ξ‖) ≤ L x ^ Kmc →
      (∀ y : ℝ, 0 < y → Ψ y * chiW lo i y = ∫ ξ, a ξ * Blueprint.Analytic.mellin y (2 * Real.pi * ξ 0)) →
      (∫ ξ in {ξ : Fin 1 → ℝ | R < ‖ξ‖}, ‖a ξ‖) ≤ εt → 0 ≤ R →
      -- sizes
      1 ≤ x → 1 ≤ L x → 0 < C → 0 < Y → 1 ≤ hi * Y →
      10 ≤ ptA lo i * Y → 1 ≤ H → H ≤ ptA lo i * Y / 10 →
      Y0sp ≤ Y → x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ (2 : ℕ) →
      2 * L x / (H / (ptA lo i * Y)) + 1 ≤ Y →
      2 * L x / (H / (ptA lo i * Y)) + L x ^ C ≤ x ^ (2 : ℕ) →
      (∀ P1 P2 : ℝ, Real.exp (L x ^ P.a) / 2 ≤ P1 → P1 ≤ Real.exp (L x ^ P.b) →
        x ^ τ / 2 ≤ P2 → P2 ≤ x ^ η →
        Y ^ (0.6 : ℝ) * (16 * P1 * P2) ≤ ptA lo i * Y ∧ 4 * (ptA lo i) * Y ≤ Y * (P1 * P2)) →
      2 * (2 * L x / (H / (ptA lo i * Y))) * (16 * Real.exp (L x ^ P.b)) ≤ ptA lo i * Y →
      64 * (ptA lo i) * Y ≤ x ^ (2 : ℕ) → 2 * Y ≤ x ^ (2 : ℕ) →
      Real.exp (K_ex * (L x ^ P.b + L x ^ (1 - P.a) * Real.log (L x))) ≤ Y ^ (0.05 : ℝ) →
      L x ^ (2 * C) ≤ L x ^ B → L x ^ B0 + L x ^ C ≤ L x ^ B → L x ^ (2 * C) < W x →
      |v| + 2 * Real.pi * R ≤ L x / (H / (ptA lo i * Y)) →
      ∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial (spiece lo hi Y i)
          (bpiece G x Y v lo E Ψ gs (Wres G t gs ls P.q b) r u ⌊hi * Y⌋₊ i χ) θ‖ ^ 2 ≤
        KLM / (ptA lo i * Y) * (Y ^ 2 *
          (((relBoxes (Nat.log 2 ⌊hi * Y⌋₊) (ptA lo i * Y)).card : ℝ) * L x ^ Kmc *
            (((relBoxes (Nat.log 2 ⌊hi * Y⌋₊) (ptA lo i * Y)).card : ℝ) *
              (L x ^ Kmc * ((K3r * ((((mass G gs)⁻¹ * L x ^ (-A_s)) ^ 2 * (1 + 16 * L x) *
                (L x ^ C * (L x ^ C * (mass G gs * L x ^ Cmk))) ^ 2 * (2 * L x) ^ c3r) +
              (K_l * L x ^ (-A_l)) ^ 2 * (L x ^ C * (L x ^ C * (mass G gs * L x ^ Cmk))) ^ 2 *
                (2 * L x) ^ c3r * (2 * L x)) +
              2 * L x ^ B0 * ((L x ^ (-B)) ^ 2 * (L x ^ C * (mass G gs * L x ^ Cmk)) ^ 2)) +
              ((1 + L x) ^ (j - 4))⁻¹ * (KW * (16 * (1 + 2 * L x)) *
                ((L x ^ C * (mass G gs)⁻¹ * 1 * (L x ^ C * (mass G gs * L x ^ Cmk))) ^ 2 *
                  (2 * L x) ^ cW))) +
              εt * (KW * (16 * (1 + 2 * L x)) *
                ((L x ^ C * (mass G gs)⁻¹ * 1 * (L x ^ C * (mass G gs * L x ^ Cmk))) ^ 2 *
                  (2 * L x) ^ cW)))))) +
        KLM * (H / (ptA lo i * Y)) ^ 2 * sqNorm (spiece lo hi Y i)
          (bpiece G x Y v lo E Ψ gs (Wres G t gs ls P.q b) r u ⌊hi * Y⌋₊ i χ) := by
  obtain ⟨K3r, c3r, Y0sp, hK3r, hc3r, hY0sp, hJ3⟩ := box_J3
  obtain ⟨KW, cW, hKW, hcW, hWMV⟩ := box_wmv
  refine ⟨K3r, c3r, Y0sp, KW, cW, hK3r, hc3r, hY0sp, hKW, hcW, ?_⟩
  intro P x C τ η B A_s A_l B0 K_ex K_l lo hi KLM Kmc Cmk R εt j G E Y H v t b Ψ r u gs ls i χ a
    hexc hlong hKl hLM hKLM hj hG hE hdisc hgs hr1 hrC hWres hlo hΨsupp ha haL1 hrep htail hR
    hx1 hL1 hC hY hhiY hYi10 hH1 hHYi hY0 hYx1 hYx2 hT1Y hT1x hz1 hz2 hz3 hz3' hcount hBC hBB0
    hWC hfreq
  set Wr := Wres G t gs ls P.q b with hWr
  set Wb := mass G gs * L x ^ Cmk with hWb
  set N := ⌊hi * Y⌋₊ with hN
  set α := ptA lo i with hα
  set Yi := α * Y with hYi
  set h' := H / Yi with hh'
  set s := spiece lo hi Y i with hs
  set bco := bpiece G x Y v lo E Ψ gs Wr r u N i χ with hbco
  set Rel := relBoxes (Nat.log 2 N) (α * Y) with hRel
  set f1 := cf1 E r χ with hf1
  set f2 := cf2 G gs r χ with hf2
  set f3 := cf3 E x r χ with hf3
  set f4 := cf4 G E Wr r u χ with hf4
  have hαpos : 0 < α := ptA_pos hlo i
  have hYipos : 0 < Yi := by positivity
  have hHpos : 0 < H := by linarith
  have hh'pos : 0 < h' := by positivity
  have hmass : 0 < mass G gs := P.positive.2.2.1.trans_le (hG.2.2.1 gs).1
  have hLpos : 0 < L x := by linarith
  have hLC : 0 ≤ L x ^ C := Real.rpow_nonneg hLpos.le _
  have hWb0 : 0 ≤ Wb := mul_nonneg hmass.le (Real.rpow_nonneg hLpos.le _)
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hhiY)
  have hT10 : 0 ≤ 2 * L x / h' := by positivity
  -- local Mellin energy
  have hsub : ∀ n ∈ s, Yi ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Yi := fun n hn => (Finset.mem_filter.mp hn).2
  have hLM' := hLM Yi H s bco hYi10 hH1 hHYi hsub
  -- the Mellin box identity
  set Ψi : ℝ → ℂ := fun y => Ψ y * (psi lo i y : ℂ) with hΨi
  have hsuppi : ∀ y, Ψi y ≠ 0 → α ≤ y ∧ y ≤ 2 * α := by
    intro y hy
    have hpsi : psi lo i y ≠ 0 := by
      intro h; apply hy; simp [hΨi, h]
    exact psi_support hlo i hpsi
  have hrepi : ∀ y : ℝ, 0 < y → (y : ℂ) * Ψi y = ∫ ξ, a ξ * Blueprint.Analytic.mellin y (2 * Real.pi * ξ 0) := by
    intro y hy
    rw [← hrep y hy]
    simp only [hΨi, chiW]
    push_cast; ring
  have hSi : ∀ n : ℕ, Ψi (n / Y) ≠ 0 → n ∈ s := by
    intro n hn
    have hΨ : Ψ (n / Y) ≠ 0 := by intro h; apply hn; simp [hΨi, h]
    have hpsi : psi lo i (n / Y) ≠ 0 := by intro h; apply hn; simp [hΨi, h]
    obtain ⟨h1, h2⟩ := hΨsupp _ hΨ
    obtain ⟨h3, h4⟩ := psi_support hlo i hpsi
    rw [le_div_iff₀ hY] at h1 h3
    rw [div_le_iff₀ hY] at h2 h4
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith),
      Nat.le_floor (by linarith)⟩, by linarith, by linarith⟩
  have hSN : s ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hn1, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn1
    have hlY : (0 : ℝ) < lo * Y := by positivity
    have : 0 < ⌈lo * Y⌉₊ := Nat.ceil_pos.mpr hlY
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hid := mellin_box_identity f1 f2 f3 f4 Ψi a ha Y α v hY hαpos hsuppi hrepi N hN1 s hSi hSN
  -- the separation measure
  set b' : (Fin 1 → ℝ) → ℂ := fun ξ => a ξ * Blueprint.Analytic.mellin (1 / Y) (2 * Real.pi * ξ 0) with hb'
  have hb'norm : ∀ ξ, ‖b' ξ‖ = ‖a ξ‖ := by
    intro ξ; simp only [hb', norm_mul, P5Core.norm_mellin, mul_one]
  have hb'int : Integrable b' :=
    ha.mul_bdd (continuous_mellin_freq _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => (P5Core.norm_mellin _ _).le)
  have hA1 : ∫ ξ, ‖b' ξ‖ ≤ L x ^ Kmc := by simp_rw [hb'norm]; exact haL1
  have htail' : ∫ ξ in {ξ : Fin 1 → ℝ | R < ‖ξ‖}, ‖b' ξ‖ ≤ εt := by
    simp_rw [hb'norm]; exact htail
  -- three-range bounds for every relevant box
  have hJ3' : ∀ β ∈ Rel, ∫ t in (-(2 * L x / h'))..(2 * L x / h'),
      ‖boxPoly f1 f2 f3 f4 β t‖ ^ 2 ≤
        K3r * ((((mass G gs)⁻¹ * L x ^ (-A_s)) ^ 2 * (1 + 16 * L x) *
            (L x ^ C * (L x ^ C * Wb)) ^ 2 * (2 * L x) ^ c3r) +
          (K_l * L x ^ (-A_l)) ^ 2 * (L x ^ C * (L x ^ C * Wb)) ^ 2 * (2 * L x) ^ c3r * (2 * L x)) +
          2 * L x ^ B0 * ((L x ^ (-B)) ^ 2 * (L x ^ C * Wb) ^ 2) := by
    intro β hβ
    exact hJ3 P x C τ η B A_s A_l B0 K_ex K_l hexc hlong hKl G E gs r χ u Wr Wb Y α
      (2 * L x / h') β (Nat.log 2 N) hG hE hdisc hgs hr1 hrC hWres hβ hx1 hL1 hC hαpos hY hY0
      hYx1 hYx2 hT10 hT1Y hT1x hz1 hz2 (by linarith) hz3' hcount hBC hBB0 hWC
  -- weighted mean values for every relevant box
  set BB4 := L x ^ C * (mass G gs)⁻¹ * 1 * (L x ^ C * Wb) with hBB4
  have hWM' : ∀ β ∈ Rel, ∀ c : ℝ,
      Integrable (fun t => wt h' t * ‖boxPoly f1 f2 f3 f4 β (t + c)‖ ^ 2) ∧
      ∫ t, wt h' t * ‖boxPoly f1 f2 f3 f4 β (t + c)‖ ^ 2 ≤
        KW * (16 * (1 + 2 * L x)) * (BB4 ^ 2 * (2 * L x) ^ cW) := by
    intro β hβ c
    obtain ⟨hint, hle⟩ := hWMV f1 f2 f3 f4 β (L x ^ C) (mass G gs)⁻¹ 1 (L x ^ C * Wb) h' c hLC
      (inv_nonneg.mpr hmass.le) zero_le_one (mul_nonneg hLC hWb0)
      (fun m _ => norm_cf1_le hE r χ m) (fun m _ => norm_cf2_le G gs hmass r χ m)
      (fun m _ => norm_cf3_le E x r χ m) (fun m _ => norm_cf4_le G hE Wr Wb hWres r u χ m) hh'pos
    refine ⟨hint, hle.trans ?_⟩
    obtain ⟨_, hrel1, hrel2⟩ := Finset.mem_filter.mp hβ
    set Z : ℝ := (2 : ℝ) ^ bsize β with hZ
    have hZpos : 0 < Z := by positivity
    have hinv : 1 / h' ≤ 16 * Z := by
      rw [hh', one_div_div]
      calc Yi / H ≤ Yi := div_le_self hYipos.le hH1
        _ ≤ 16 * Z := hrel1.le
    have hpow4 : (2 : ℝ) ^ (bsize β + 4) = 16 * Z := by rw [hZ, pow_add]; ring
    have hℓ4 : Real.log (2 * 2 ^ (bsize β + 4)) ≤ 2 * L x := by
      have hlogx2 : Real.log (x ^ (2 : ℕ)) = 2 * L x := by rw [Real.log_pow]; push_cast; rfl
      rw [← hlogx2]
      apply Real.log_le_log (by positivity)
      rw [hpow4]; linarith
    have hℓ4' : 0 ≤ Real.log (2 * 2 ^ (bsize β + 4)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ 2 ^ (bsize β + 4) := one_le_pow₀ (by norm_num); linarith)
    have hX : (1 / h' + 2 ^ (bsize β + 4) * Real.log (2 * 2 ^ (bsize β + 4))) / Z ≤
        16 * (1 + 2 * L x) := by
      have := wmv_frac_le hZpos hinv hℓ4
      rwa [← hpow4] at this
    have hpw : Real.log (2 * 2 ^ (bsize β + 4)) ^ cW ≤ (2 * L x) ^ cW :=
      Real.rpow_le_rpow hℓ4' hℓ4 hcW
    have hpw0 : 0 ≤ Real.log (2 * 2 ^ (bsize β + 4)) ^ cW := Real.rpow_nonneg hℓ4' _
    have hX0 : 0 ≤ (1 / h' + 2 ^ (bsize β + 4) * Real.log (2 * 2 ^ (bsize β + 4))) / Z := by
      positivity
    calc KW * (1 / h' + 2 ^ (bsize β + 4) * Real.log (2 * 2 ^ (bsize β + 4))) *
          ((L x ^ C * (mass G gs)⁻¹ * 1 * (L x ^ C * Wb)) ^ 2 *
            Real.log (2 * 2 ^ (bsize β + 4)) ^ cW / 2 ^ bsize β)
        = KW * BB4 ^ 2 * (((1 / h' + 2 ^ (bsize β + 4) * Real.log (2 * 2 ^ (bsize β + 4))) / Z) *
            Real.log (2 * 2 ^ (bsize β + 4)) ^ cW) := by
          rw [hBB4, hZ]; ring
      _ ≤ KW * BB4 ^ 2 * ((16 * (1 + 2 * L x)) * (2 * L x) ^ cW) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hX hpw hpw0 (by positivity)
      _ = KW * (16 * (1 + 2 * L x)) * (BB4 ^ 2 * (2 * L x) ^ cW) := by ring
  -- the core estimate
  have hcont : ∀ β, Continuous (boxPoly f1 f2 f3 f4 β) := fun β => continuous_boxPoly _ _ _ _ _
  have hMb : ∀ β t, ‖boxPoly f1 f2 f3 f4 β t‖ ≤
      L x ^ C * (mass G gs)⁻¹ * 1 * (L x ^ C * Wb) := fun β t =>
    norm_boxPoly_le f1 f2 f3 f4 β _ _ _ _ (fun m _ => norm_cf1_le hE r χ m)
      (fun m _ => norm_cf2_le G gs hmass r χ m) (fun m _ => norm_cf3_le E x r χ m)
      (fun m _ => norm_cf4_le G hE Wr Wb hWres r u χ m) t
  have hJ30 : 0 ≤ K3r * ((((mass G gs)⁻¹ * L x ^ (-A_s)) ^ 2 * (1 + 16 * L x) *
            (L x ^ C * (L x ^ C * Wb)) ^ 2 * (2 * L x) ^ c3r) +
          (K_l * L x ^ (-A_l)) ^ 2 * (L x ^ C * (L x ^ C * Wb)) ^ 2 * (2 * L x) ^ c3r * (2 * L x)) +
          2 * L x ^ B0 * ((L x ^ (-B)) ^ 2 * (L x ^ C * Wb) ^ 2) := by
    have : 0 ≤ (2 * L x) ^ c3r := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ L x ^ B0 := Real.rpow_nonneg hLpos.le _
    positivity
  have hWM0 : 0 ≤ KW * (16 * (1 + 2 * L x)) * (BB4 ^ 2 * (2 * L x) ^ cW) := by
    have : 0 ≤ (2 * L x) ^ cW := Real.rpow_nonneg (by positivity) _
    positivity
  have hcore := piece_energy_core Rel (boxPoly f1 f2 f3 f4) hcont (fun _ => BB4) hMb s bco Y Yi H
    (L x) v R (L x ^ Kmc) εt _ _ KLM j b' hb'int hj hL1 hYipos hHpos hKLM.le hJ30 hWM0 hR hLM'
    hid hA1 htail' hJ3' hWM' hfreq
  rw [Finset.sum_const, nsmul_eq_mul] at hcore
  exact hcore

/-- The fixed-`x` piece bound, as a predicate on its constants. -/
def PieceBoundSpec (K3r c3r Y0sp KW cW : ℝ) : Prop :=
    ∀ (P : Geometry) (x C τ η B A_s A_l B0 K_ex K_l lo hi KLM Kmc Cmk R εt : ℝ) (j : ℕ)
      (G : PrimeGroups) (E : Endpoint) (Y H v : ℝ) (t : Fin G.size → ℕ) (b : Tuple G t → ℂ)
      (Ψ : ℝ → ℂ) (r : ℕ) (u : ℤ) (gs : Fin G.size) (ls : Fin (t gs)) (i : ℕ)
      (χ : DirichletCharacter ℂ r) (a : (Fin 1 → ℝ) → ℂ),
      ExcAt P.a P.b A_s K_ex x → LongAt τ η C B0 K_l A_l x → 0 < K_l →
      LocalMellinAt j KLM → 0 < KLM → 4 ≤ j →
      Admissible P x G → EndpointBound x C τ η E → discrepancy x B E.alpha → gs ∈ G.small →
      1 ≤ r → (r : ℝ) ≤ L x ^ C →
      (∀ k, ‖Wres G t gs ls P.q b k‖ ≤ mass G gs * L x ^ Cmk) →
      0 < lo → (∀ y, Ψ y ≠ 0 → lo ≤ y ∧ y ≤ hi) →
      Integrable a → (∫ ξ, ‖a ξ‖) ≤ L x ^ Kmc →
      (∀ y : ℝ, 0 < y → Ψ y * chiW lo i y = ∫ ξ, a ξ * Blueprint.Analytic.mellin y (2 * Real.pi * ξ 0)) →
      (∫ ξ in {ξ : Fin 1 → ℝ | R < ‖ξ‖}, ‖a ξ‖) ≤ εt → 0 ≤ R →
      -- sizes
      1 ≤ x → 1 ≤ L x → 0 < C → 0 < Y → 1 ≤ hi * Y →
      10 ≤ ptA lo i * Y → 1 ≤ H → H ≤ ptA lo i * Y / 10 →
      Y0sp ≤ Y → x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ (2 : ℕ) →
      2 * L x / (H / (ptA lo i * Y)) + 1 ≤ Y →
      2 * L x / (H / (ptA lo i * Y)) + L x ^ C ≤ x ^ (2 : ℕ) →
      (∀ P1 P2 : ℝ, Real.exp (L x ^ P.a) / 2 ≤ P1 → P1 ≤ Real.exp (L x ^ P.b) →
        x ^ τ / 2 ≤ P2 → P2 ≤ x ^ η →
        Y ^ (0.6 : ℝ) * (16 * P1 * P2) ≤ ptA lo i * Y ∧ 4 * (ptA lo i) * Y ≤ Y * (P1 * P2)) →
      2 * (2 * L x / (H / (ptA lo i * Y))) * (16 * Real.exp (L x ^ P.b)) ≤ ptA lo i * Y →
      64 * (ptA lo i) * Y ≤ x ^ (2 : ℕ) → 2 * Y ≤ x ^ (2 : ℕ) →
      Real.exp (K_ex * (L x ^ P.b + L x ^ (1 - P.a) * Real.log (L x))) ≤ Y ^ (0.05 : ℝ) →
      L x ^ (2 * C) ≤ L x ^ B → L x ^ B0 + L x ^ C ≤ L x ^ B → L x ^ (2 * C) < W x →
      |v| + 2 * Real.pi * R ≤ L x / (H / (ptA lo i * Y)) →
      ∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial (spiece lo hi Y i)
          (bpiece G x Y v lo E Ψ gs (Wres G t gs ls P.q b) r u ⌊hi * Y⌋₊ i χ) θ‖ ^ 2 ≤
        KLM / (ptA lo i * Y) * (Y ^ 2 *
          (((relBoxes (Nat.log 2 ⌊hi * Y⌋₊) (ptA lo i * Y)).card : ℝ) * L x ^ Kmc *
            (((relBoxes (Nat.log 2 ⌊hi * Y⌋₊) (ptA lo i * Y)).card : ℝ) *
              (L x ^ Kmc * ((K3r * ((((mass G gs)⁻¹ * L x ^ (-A_s)) ^ 2 * (1 + 16 * L x) *
                (L x ^ C * (L x ^ C * (mass G gs * L x ^ Cmk))) ^ 2 * (2 * L x) ^ c3r) +
              (K_l * L x ^ (-A_l)) ^ 2 * (L x ^ C * (L x ^ C * (mass G gs * L x ^ Cmk))) ^ 2 *
                (2 * L x) ^ c3r * (2 * L x)) +
              2 * L x ^ B0 * ((L x ^ (-B)) ^ 2 * (L x ^ C * (mass G gs * L x ^ Cmk)) ^ 2)) +
              ((1 + L x) ^ (j - 4))⁻¹ * (KW * (16 * (1 + 2 * L x)) *
                ((L x ^ C * (mass G gs)⁻¹ * 1 * (L x ^ C * (mass G gs * L x ^ Cmk))) ^ 2 *
                  (2 * L x) ^ cW))) +
              εt * (KW * (16 * (1 + 2 * L x)) *
                ((L x ^ C * (mass G gs)⁻¹ * 1 * (L x ^ C * (mass G gs * L x ^ Cmk))) ^ 2 *
                  (2 * L x) ^ cW)))))) +
        KLM * (H / (ptA lo i * Y)) ^ 2 * sqNorm (spiece lo hi Y i)
          (bpiece G x Y v lo E Ψ gs (Wres G t gs ls P.q b) r u ⌊hi * Y⌋₊ i χ)

theorem piece_bound' : ∃ K3r c3r Y0sp KW cW : ℝ, 0 < K3r ∧ 0 ≤ c3r ∧ 1 < Y0sp ∧ 0 < KW ∧ 0 ≤ cW ∧
    PieceBoundSpec K3r c3r Y0sp KW cW := piece_bound

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.FinalAux
section
/-! The two square sums of the final assembly: the square-multiple error and
the coefficient square sum of one piece. -/

noncomputable section
open scoped BigOperators
open MeasureTheory Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic P5Core

/-- The square-multiple error sum. -/
theorem error_total : ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
    ∀ (P : Geometry) (G : PrimeGroups) (x C τ η Y v lo hi M0 Mw : ℝ) (E : Endpoint)
      (t : Fin G.size → ℕ) (b : Tuple G t → ℂ) (Ψ : ℝ → ℂ) (gs : Fin G.size) (ls : Fin (t gs))
      (r : ℕ) (u : ℤ) (J0 : ℕ),
      1 ≤ L x → EndpointBound x C τ η E → 0 < lo → 0 < Y → hi ≤ lo * 2 ^ J0 →
      gs ∈ G.small → 0 < mass G gs →
      (∀ z z' : Tuple G t, (∀ g, g ∈ G.big → z g = z' g) → b z = b z') →
      (∀ p ∈ G.primes gs, ((p ^ 2 : ℕ) : ℝ) ≤ lo * Y) →
      (∀ y, ‖Ψ y‖ ≤ M0) →
      (∀ n ∈ Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊,
        ‖weightedMarks G P.q t b n - Wtil G gs (Wres G t gs ls P.q b) n‖ ≤ Mw) →
      (∑ n ∈ Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊,
          ‖epsf P G x Y v E t b Ψ gs (Wres G t gs ls P.q b) r u n‖ ^ 2) ≤
        (M0 * Mw) ^ 2 * ((J0 + 1) * K * (lo * Y * 2 ^ J0) * L x ^ (4 * C) *
          Real.log (4 * (lo * Y * 2 ^ J0)) ^ c * ∑ p ∈ G.primes gs, 1 / ((p : ℝ) ^ 2)) := by
  obtain ⟨c, K, hc, hK, hbad⟩ := bad_endpoint_sum
  refine ⟨c, K, hc, hK, ?_⟩
  intro P G x C τ η Y v lo hi M0 Mw E t b Ψ gs ls r u J0 hL hE hlo hY hJ0 hgs hmass hb hp2 hM0 hMw
  set S := Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊ with hS
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hpt : ∀ n ∈ S, ‖epsf P G x Y v E t b Ψ gs (Wres G t gs ls P.q b) r u n‖ ^ 2 ≤
      (if ∃ p ∈ G.primes gs, p ^ 2 ∣ n then (M0 * Mw) ^ 2 * ‖endpoint G x E n‖ ^ 2 else 0) := by
    intro n hn
    split_ifs with hbadn
    · unfold epsf
      rw [norm_mul, norm_mul, norm_mul, norm_mul, P5Core.norm_mellin, mul_one]
      have he : ‖e (u * n / r)‖ = 1 := norm_e _
      rw [he, mul_one]
      have h1 := hM0 (n / Y)
      have h2 := hMw n hn
      have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans h2
      calc (‖Ψ (n / Y)‖ * ‖endpoint G x E n‖ *
            ‖weightedMarks G P.q t b n - Wtil G gs (Wres G t gs ls P.q b) n‖) ^ 2
          ≤ (M0 * ‖endpoint G x E n‖ * Mw) ^ 2 := by
            apply pow_le_pow_left₀ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
              (by positivity)
        _ = (M0 * Mw) ^ 2 * ‖endpoint G x E n‖ ^ 2 := by ring
    · push Not at hbadn
      rw [epsf_eq_zero_of_good P G x Y v E t b Ψ gs ls r u hgs hb hmass n hbadn]
      simp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply hbad G x C τ η lo hi Y E J0 (G.primes gs) hL hE hlo hY hJ0
  intro p hp
  exact ⟨G.prime gs p hp, Finset.mem_biUnion.mpr ⟨gs, Finset.mem_univ _, hp⟩, hp2 p hp⟩

/-- The coefficient square sum of one piece. -/
theorem sq_total : ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
    ∀ (G : PrimeGroups) (x Y v lo hi M0 B1 B2 B3 B4 : ℝ) (E : Endpoint) (Ψ : ℝ → ℂ)
      (gs : Fin G.size) (Wr : ℕ → ℂ) (r : ℕ) (u : ℤ) (i : ℕ) (χ : DirichletCharacter ℂ r),
      0 < lo → 0 < Y → 1 ≤ hi * Y → (∀ y, ‖Ψ y‖ ≤ M0) →
      (∀ m, ‖cf1 E r χ m‖ ≤ B1) → (∀ m, ‖cf2 G gs r χ m‖ ≤ B2) →
      (∀ m, ‖cf3 E x r χ m‖ ≤ B3) → (∀ m, ‖cf4 G E Wr r u χ m‖ ≤ B4) →
      sqNorm (spiece lo hi Y i) (bpiece G x Y v lo E Ψ gs Wr r u ⌊hi * Y⌋₊ i χ) ≤
        M0 ^ 2 * (B1 * B2 * B3 * B4) ^ 2 * (K * (hi * Y) * Real.log (2 * (hi * Y)) ^ c) := by
  obtain ⟨c, K, hc, hK, hcount⟩ := divisor_pow_count 6
  refine ⟨c, K, hc, hK, ?_⟩
  intro G x Y v lo hi M0 B1 B2 B3 B4 E Ψ gs Wr r u i χ hlo hY hhiY hM0 h1 h2 h3 h4
  set N := ⌊hi * Y⌋₊ with hN
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hBB : 0 ≤ B1 * B2 * B3 * B4 := by
    have b1 := (norm_nonneg _).trans (h1 0); have b2 := (norm_nonneg _).trans (h2 0)
    have b3 := (norm_nonneg _).trans (h3 0); have b4 := (norm_nonneg _).trans (h4 0)
    positivity
  have hsub : spiece lo hi Y i ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hn1, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp hn1
    have : 0 < ⌈lo * Y⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact Finset.mem_Icc.mpr ⟨by omega, a2⟩
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      ‖bpiece G x Y v lo E Ψ gs Wr r u N i χ n‖ ^ 2 ≤
        M0 ^ 2 * (B1 * B2 * B3 * B4) ^ 2 * (n.divisors.card : ℝ) ^ 6 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    unfold bpiece
    rw [norm_mul, norm_mul, norm_mul, P5Core.norm_mellin, mul_one, Complex.norm_real]
    have hpsi : ‖psi lo i (n / Y)‖ ≤ 1 := by
      unfold psi gstep
      rw [Real.norm_eq_abs, abs_le]
      have a1 := Real.smoothTransition.nonneg ((n / Y - ptA lo i) / (ptA lo (i + 1) - ptA lo i))
      have a2 := Real.smoothTransition.le_one ((n / Y - ptA lo i) / (ptA lo (i + 1) - ptA lo i))
      have a3 := Real.smoothTransition.nonneg
        ((n / Y - ptA lo (i + 1)) / (ptA lo (i + 1 + 1) - ptA lo (i + 1)))
      have a4 := Real.smoothTransition.le_one
        ((n / Y - ptA lo (i + 1)) / (ptA lo (i + 1 + 1) - ptA lo (i + 1)))
      constructor <;> linarith
    have hq := norm_quad_le (cf1 E r χ) (cf2 G gs r χ) (cf3 E x r χ) (cf4 G E Wr r u χ)
      B1 B2 B3 B4 h1 h2 h3 h4 N n hn1
    have hΨ := hM0 (n / Y)
    calc (‖Ψ (n / Y)‖ * ‖psi lo i (n / Y)‖ *
          ‖quad (cf1 E r χ) (cf2 G gs r χ) (cf3 E x r χ) (cf4 G E Wr r u χ) N n‖) ^ 2
        ≤ (M0 * 1 * ((n.divisors.card : ℝ) ^ 3 * (B1 * B2 * B3 * B4))) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          exact mul_le_mul (mul_le_mul hΨ hpsi (norm_nonneg _) hM00) hq (norm_nonneg _)
            (by positivity)
      _ = M0 ^ 2 * (B1 * B2 * B3 * B4) ^ 2 * (n.divisors.card : ℝ) ^ 6 := by ring
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.le_floor (by exact_mod_cast hhiY)
  calc sqNorm (spiece lo hi Y i) (bpiece G x Y v lo E Ψ gs Wr r u N i χ)
      ≤ sqNorm (Finset.Icc 1 N) (bpiece G x Y v lo E Ψ gs Wr r u N i χ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Finset.Icc 1 N, M0 ^ 2 * (B1 * B2 * B3 * B4) ^ 2 * (n.divisors.card : ℝ) ^ 6 :=
        Finset.sum_le_sum hpt
    _ = M0 ^ 2 * (B1 * B2 * B3 * B4) ^ 2 *
          ∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, (n.divisors.card : ℝ) ^ 6 := by
        rw [Finset.mul_sum, Nat.floor_natCast]
    _ ≤ M0 ^ 2 * (B1 * B2 * B3 * B4) ^ 2 * (K * N * Real.log (2 * N) ^ c) :=
        mul_le_mul_of_nonneg_left (hcount N hN1) (by positivity)
    _ ≤ M0 ^ 2 * (B1 * B2 * B3 * B4) ^ 2 * (K * (hi * Y) * Real.log (2 * (hi * Y)) ^ c) := by
        have hNle : (N : ℝ) ≤ hi * Y := Nat.floor_le (by linarith)
        have hlog0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
        have hlog : Real.log (2 * N) ≤ Real.log (2 * (hi * Y)) :=
          Real.log_le_log (by linarith) (by linarith)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul (mul_le_mul_of_nonneg_left hNle hK.le) (Real.rpow_le_rpow hlog0 hlog hc)
          (Real.rpow_nonneg hlog0 _) (by positivity)

def ErrorSpec (c K : ℝ) : Prop :=
    ∀ (P : Geometry) (G : PrimeGroups) (x C τ η Y v lo hi M0 Mw : ℝ) (E : Endpoint)
      (t : Fin G.size → ℕ) (b : Tuple G t → ℂ) (Ψ : ℝ → ℂ) (gs : Fin G.size) (ls : Fin (t gs))
      (r : ℕ) (u : ℤ) (J0 : ℕ),
      1 ≤ L x → EndpointBound x C τ η E → 0 < lo → 0 < Y → hi ≤ lo * 2 ^ J0 →
      gs ∈ G.small → 0 < mass G gs →
      (∀ z z' : Tuple G t, (∀ g, g ∈ G.big → z g = z' g) → b z = b z') →
      (∀ p ∈ G.primes gs, ((p ^ 2 : ℕ) : ℝ) ≤ lo * Y) →
      (∀ y, ‖Ψ y‖ ≤ M0) →
      (∀ n ∈ Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊,
        ‖weightedMarks G P.q t b n - Wtil G gs (Wres G t gs ls P.q b) n‖ ≤ Mw) →
      (∑ n ∈ Finset.Icc ⌈lo * Y⌉₊ ⌊hi * Y⌋₊,
          ‖epsf P G x Y v E t b Ψ gs (Wres G t gs ls P.q b) r u n‖ ^ 2) ≤
        (M0 * Mw) ^ 2 * ((J0 + 1) * K * (lo * Y * 2 ^ J0) * L x ^ (4 * C) *
          Real.log (4 * (lo * Y * 2 ^ J0)) ^ c * ∑ p ∈ G.primes gs, 1 / ((p : ℝ) ^ 2))

theorem error_total' : ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧ ErrorSpec c K := error_total

def SqSpec (c K : ℝ) : Prop :=
    ∀ (G : PrimeGroups) (x Y v lo hi M0 B1 B2 B3 B4 : ℝ) (E : Endpoint) (Ψ : ℝ → ℂ)
      (gs : Fin G.size) (Wr : ℕ → ℂ) (r : ℕ) (u : ℤ) (i : ℕ) (χ : DirichletCharacter ℂ r),
      0 < lo → 0 < Y → 1 ≤ hi * Y → (∀ y, ‖Ψ y‖ ≤ M0) →
      (∀ m, ‖cf1 E r χ m‖ ≤ B1) → (∀ m, ‖cf2 G gs r χ m‖ ≤ B2) →
      (∀ m, ‖cf3 E x r χ m‖ ≤ B3) → (∀ m, ‖cf4 G E Wr r u χ m‖ ≤ B4) →
      sqNorm (spiece lo hi Y i) (bpiece G x Y v lo E Ψ gs Wr r u ⌊hi * Y⌋₊ i χ) ≤
        M0 ^ 2 * (B1 * B2 * B3 * B4) ^ 2 * (K * (hi * Y) * Real.log (2 * (hi * Y)) ^ c)

theorem sq_total' : ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧ SqSpec c K := sq_total

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.FinalSimplify
section
/-! Uniform simplifications of the piece bound. -/

noncomputable section
open scoped BigOperators
open Classical

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- The uniform three-range bound. -/
def PhiJ (ℓ K3r c3r As Al Kl B0 B C Cmk vmax : ℝ) : ℝ :=
  K3r * ((ℓ ^ (-As)) ^ 2 * (1 + 16 * ℓ) * (ℓ ^ C * ℓ ^ C * ℓ ^ Cmk) ^ 2 * (2 * ℓ) ^ c3r +
    (Kl * ℓ ^ (-Al)) ^ 2 * (ℓ ^ C * ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2 * (2 * ℓ) ^ c3r * (2 * ℓ)) +
  2 * ℓ ^ B0 * ((ℓ ^ (-B)) ^ 2 * (ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2)

/-- The uniform weighted mean value. -/
def PhiW (ℓ KW cW C Cmk : ℝ) : ℝ :=
  KW * (16 * (1 + 2 * ℓ)) * ((ℓ ^ C * ℓ ^ C * ℓ ^ Cmk) ^ 2 * (2 * ℓ) ^ cW)

theorem J3_le_PhiJ {ℓ K3r c3r As Al Kl B0 B C Cmk vmax m : ℝ} (hℓ : 0 < ℓ) (hK : 0 ≤ K3r)
    (hm : 0 < m) (hmv : m ≤ vmax) :
    K3r * (((m⁻¹ * ℓ ^ (-As)) ^ 2 * (1 + 16 * ℓ) *
        (ℓ ^ C * (ℓ ^ C * (m * ℓ ^ Cmk))) ^ 2 * (2 * ℓ) ^ c3r) +
      (Kl * ℓ ^ (-Al)) ^ 2 * (ℓ ^ C * (ℓ ^ C * (m * ℓ ^ Cmk))) ^ 2 * (2 * ℓ) ^ c3r * (2 * ℓ)) +
      2 * ℓ ^ B0 * ((ℓ ^ (-B)) ^ 2 * (ℓ ^ C * (m * ℓ ^ Cmk)) ^ 2) ≤
    PhiJ ℓ K3r c3r As Al Kl B0 B C Cmk vmax := by
  unfold PhiJ
  have e1 : (m⁻¹ * ℓ ^ (-As)) ^ 2 * (1 + 16 * ℓ) * (ℓ ^ C * (ℓ ^ C * (m * ℓ ^ Cmk))) ^ 2 *
      (2 * ℓ) ^ c3r = (ℓ ^ (-As)) ^ 2 * (1 + 16 * ℓ) * (ℓ ^ C * ℓ ^ C * ℓ ^ Cmk) ^ 2 *
      (2 * ℓ) ^ c3r := by
    field_simp
  rw [e1]
  have hC : 0 ≤ ℓ ^ C := Real.rpow_nonneg hℓ.le _
  have hCm : 0 ≤ ℓ ^ Cmk := Real.rpow_nonneg hℓ.le _
  have hc3 : 0 ≤ (2 * ℓ) ^ c3r := Real.rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ ℓ ^ B0 := Real.rpow_nonneg hℓ.le _
  have hmm : m * ℓ ^ Cmk ≤ vmax * ℓ ^ Cmk := mul_le_mul_of_nonneg_right hmv hCm
  have h2 : (ℓ ^ C * (ℓ ^ C * (m * ℓ ^ Cmk))) ^ 2 ≤ (ℓ ^ C * ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2 := by
    rw [← mul_assoc]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hmm (by positivity)
  have h3 : (ℓ ^ C * (m * ℓ ^ Cmk)) ^ 2 ≤ (ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmm hC) 2
  gcongr

theorem WM_eq_PhiW {ℓ KW cW C Cmk m : ℝ} (hm : 0 < m) :
    KW * (16 * (1 + 2 * ℓ)) *
        ((ℓ ^ C * m⁻¹ * 1 * (ℓ ^ C * (m * ℓ ^ Cmk))) ^ 2 * (2 * ℓ) ^ cW) =
      PhiW ℓ KW cW C Cmk := by
  unfold PhiW
  field_simp

/-- The piece bound with uniform atoms. -/
theorem piece_rhs_le {KLM α αmin Y cR cRb A1 A1b J3 J3b w WM WMb εt εb SqT : ℝ}
    (hKLM : 0 ≤ KLM) (hα : αmin ≤ α) (hαmin : 0 < αmin) (hY : 0 < Y) (hcR0 : 0 ≤ cR)
    (hcR : cR ≤ cRb) (hA1 : 0 ≤ A1) (hA1b : A1 ≤ A1b) (hJ0 : 0 ≤ J3) (hJ : J3 ≤ J3b) (hw : 0 ≤ w)
    (hWM0 : 0 ≤ WM) (hWM : WM ≤ WMb) (hεt0 : 0 ≤ εt) (hεt : εt ≤ εb) :
    KLM / (α * Y) * (Y ^ 2 * (cR * A1 * (cR * (A1 * (J3 + w * WM) + εt * WM)))) + SqT ≤
      Y * (KLM / αmin * (cRb * A1b * (cRb * (A1b * (J3b + w * WMb) + εb * WMb)))) + SqT := by
  have hα0 : 0 < α := lt_of_lt_of_le hαmin hα
  have e : KLM / (α * Y) * (Y ^ 2 * (cR * A1 * (cR * (A1 * (J3 + w * WM) + εt * WM)))) =
      Y * (KLM / α * (cR * A1 * (cR * (A1 * (J3 + w * WM) + εt * WM)))) := by
    field_simp
  rw [e]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hY.le
  have h1 : KLM / α ≤ KLM / αmin := div_le_div_of_nonneg_left hKLM hαmin hα
  have hcRb : 0 ≤ cRb := hcR0.trans hcR
  have hJb : 0 ≤ J3b := hJ0.trans hJ
  have hWb : 0 ≤ WMb := hWM0.trans hWM
  have hεb : 0 ≤ εb := hεt0.trans hεt
  have hA1b0 : 0 ≤ A1b := hA1.trans hA1b
  gcongr

theorem card_relBoxes_le (K : ℕ) (αY : ℝ) : ((relBoxes K αY).card : ℝ) ≤ ((K : ℝ) + 1) ^ 4 := by
  have h : (relBoxes K αY).card ≤ (allBoxes K).card := Finset.card_filter_le _ _
  have h2 : (allBoxes K).card = (K + 1) ^ 4 := by
    simp [allBoxes, Finset.card_product]; ring
  have : ((relBoxes K αY).card : ℝ) ≤ (((K + 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast h.trans h2.le
  push_cast at this
  exact this

theorem log2_floor_le {x z : ℝ} (hx : 1 ≤ x) (hz : 1 ≤ z) (hzx : z ≤ x ^ (2 : ℕ)) :
    ((Nat.log 2 ⌊z⌋₊ : ℕ) : ℝ) ≤ 3 * L x := by
  set N := ⌊z⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hz)
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hNz : (N : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ x ^ (2 : ℕ) := by
    have : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpow
    push_cast at this
    linarith
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hl2 : (2 : ℝ) / 3 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLx : 0 ≤ Real.log x := Real.log_nonneg hx
  unfold L
  push_cast at hlog
  nlinarith

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.Numerics
section
/-! Eventual inequalities in `x`, with `L x = log x`. -/

noncomputable section
open Filter Real

namespace Erdos821.P5Marked
open Blueprint.Analytic

theorem tendsto_L : Tendsto L atTop atTop := Real.tendsto_log_atTop

theorem ev_L_ge (M : ℝ) : ∀ᶠ x : ℝ in atTop, M ≤ L x := tendsto_L.eventually_ge_atTop M

theorem ev_x_ge (M : ℝ) : ∀ᶠ x : ℝ in atTop, M ≤ x := eventually_ge_atTop M

theorem rpow_x_eq {x : ℝ} (hx : 0 < x) (s : ℝ) : x ^ s = Real.exp (s * L x) := by
  rw [Real.rpow_def_of_pos hx, mul_comm]; rfl

/-- A positive power of `L` eventually dominates any constant. -/
theorem ev_const_le_rpow (c e : ℝ) (he : 0 < e) : ∀ᶠ x : ℝ in atTop, c ≤ L x ^ e :=
  ((tendsto_rpow_atTop he).comp tendsto_L).eventually_ge_atTop c

/-- For `b < 1`, `c + L^b ≤ ε L` eventually. -/
theorem ev_rpow_small (b ε c : ℝ) (hb : b < 1) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, c + L x ^ b ≤ ε * L x := by
  have h1 := ev_const_le_rpow (2 / ε) (1 - b) (by linarith)
  have h2 := ev_L_ge (max 1 (2 * |c| / ε))
  filter_upwards [h1, h2] with x hx1 hx2
  have hL1 : 1 ≤ L x := (le_max_left _ _).trans hx2
  have hLpos : 0 < L x := by linarith
  have hsplit : L x ^ b * L x ^ (1 - b) = L x := by
    rw [← Real.rpow_add hLpos]; simp
  have hbpos : 0 < L x ^ b := Real.rpow_pos_of_pos hLpos b
  have hA : L x ^ b ≤ ε / 2 * L x := by
    have : L x ^ b * (2 / ε) ≤ L x ^ b * L x ^ (1 - b) := mul_le_mul_of_nonneg_left hx1 hbpos.le
    rw [hsplit] at this
    have e : L x ^ b = L x ^ b * (2 / ε) * (ε / 2) := by field_simp
    rw [e]
    calc L x ^ b * (2 / ε) * (ε / 2) ≤ L x * (ε / 2) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε / 2 * L x := by ring
  have hB : c ≤ ε / 2 * L x := by
    have h := (le_max_right _ _).trans hx2
    rw [div_le_iff₀ hε] at h
    have := le_abs_self c
    linarith
  linarith

/-- For `a > 0`, `L^(1-a) log L ≤ ε L` eventually. -/
theorem ev_rpow_log_small (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, L x ^ (1 - a) * Real.log (L x) ≤ ε * L x := by
  have hlo := (isLittleO_log_rpow_atTop (show 0 < a by linarith)).comp_tendsto tendsto_L
  have hev := hlo.def hε
  filter_upwards [hev, ev_L_ge 1] with x hx hL1
  have hLpos : 0 < L x := by linarith
  simp only [Function.comp, Real.norm_eq_abs] at hx
  have hlog0 : 0 ≤ Real.log (L x) := Real.log_nonneg hL1
  rw [abs_of_nonneg hlog0, abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hx
  calc L x ^ (1 - a) * Real.log (L x) ≤ L x ^ (1 - a) * (ε * L x ^ a) :=
        mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hLpos.le _)
    _ = ε * (L x ^ (1 - a) * L x ^ a) := by ring
    _ = ε * L x := by rw [← Real.rpow_add hLpos]; simp

/-- Polylogarithms against negative powers of `x`. -/
theorem ev_poly_mul_exp_neg (c e s : ℝ) (hs : 0 < s) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, c * L x ^ e * Real.exp (-(s * L x)) ≤ L x ^ (-A) := by
  have ht : Tendsto (fun y : ℝ => y ^ (e + A) * Real.exp (-s * y)) atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hs
  have ht2 := ht.comp tendsto_L
  have hev : ∀ᶠ x : ℝ in atTop, L x ^ (e + A) * Real.exp (-s * L x) ≤ 1 / (|c| + 1) :=
    ht2.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev, ev_L_ge 1] with x hx hL1
  have hLpos : 0 < L x := by linarith
  have hsplit : L x ^ e = L x ^ (e + A) * L x ^ (-A) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have hc : c ≤ |c| + 1 := by linarith [le_abs_self c]
  have hLA : 0 < L x ^ (-A) := Real.rpow_pos_of_pos hLpos _
  have hE : 0 ≤ L x ^ (e + A) * Real.exp (-s * L x) := by positivity
  calc c * L x ^ e * Real.exp (-(s * L x))
      = c * (L x ^ (e + A) * Real.exp (-s * L x)) * L x ^ (-A) := by
        rw [hsplit, neg_mul]; ring
    _ ≤ (|c| + 1) * (1 / (|c| + 1)) * L x ^ (-A) := by
        apply mul_le_mul_of_nonneg_right _ hLA.le
        exact mul_le_mul hc hx hE (by positivity)
    _ = L x ^ (-A) := by field_simp

/-- A monomial in `L` with exponent below `-A` is eventually below `L^(-A)/M`. -/
theorem ev_monomial_le (c e A M : ℝ) (he : e < -A) (hM : 0 < M) :
    ∀ᶠ x : ℝ in atTop, c * L x ^ e ≤ L x ^ (-A) / M := by
  filter_upwards [ev_const_le_rpow ((|c| + 1) * M) (-A - e) (by linarith), ev_L_ge 1] with x hx hL1
  have hLpos : 0 < L x := by linarith
  have hsplit : L x ^ (-A) = L x ^ e * L x ^ (-A - e) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have he0 : 0 < L x ^ e := Real.rpow_pos_of_pos hLpos e
  rw [hsplit, le_div_iff₀ hM]
  calc c * L x ^ e * M ≤ (|c| + 1) * M * L x ^ e := by
        have : c ≤ |c| + 1 := by linarith [le_abs_self c]
        have h2 := mul_le_mul_of_nonneg_right this (mul_nonneg he0.le hM.le)
        linarith
    _ ≤ L x ^ (-A - e) * L x ^ e := mul_le_mul_of_nonneg_right hx he0.le
    _ = L x ^ e * L x ^ (-A - e) := by ring

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.Sizes
section
/-! The scale conditions of the final assembly, uniform over the admissible
`Y`, `H` and smooth pieces. -/

noncomputable section
open Filter Real

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- `c * x^s ≤ x^t` eventually when `s < t`. -/
theorem ev_const_xpow_le (c s t : ℝ) (hst : s < t) :
    ∀ᶠ x : ℝ in atTop, c * x ^ s ≤ x ^ t := by
  have h := (tendsto_rpow_atTop (show 0 < t - s by linarith)).eventually_ge_atTop c
  filter_upwards [h, ev_x_ge 1] with x hx hx1
  have hxpos : 0 < x := by linarith
  have : x ^ t = x ^ (t - s) * x ^ s := by rw [← Real.rpow_add hxpos]; congr 1; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hxpos.le _)

/-- `c * exp(L^b) * x^s ≤ x^t` eventually when `b < 1`, `s < t`. -/
theorem ev_exp_xpow_le (c b s t : ℝ) (hb : b < 1) (hst : s < t) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, c * Real.exp (L x ^ b) * x ^ s ≤ x ^ t := by
  filter_upwards [ev_rpow_small b (t - s) (Real.log c) hb (by linarith), ev_x_ge 1] with x hx hx1
  have hxpos : 0 < x := by linarith
  rw [rpow_x_eq hxpos, rpow_x_eq hxpos, ← Real.exp_log hc, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- `exp(L^b) * c ≤ exp(L^c'/2)` eventually when `b < c'`, with a polylog factor. -/
theorem ev_exp_small_le (c b c' : ℝ) (hb : 0 ≤ b) (hbc : b < c') (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, c * L x * Real.exp (L x ^ b) ≤ Real.exp (L x ^ c' / 2) := by
  -- L^b + log c + log L ≤ L^c'/2
  have hc'pos : 0 < c' := by linarith
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log c + L x ^ b + Real.log (L x) ≤ L x ^ c' / 2 := by
    have hlog := (isLittleO_log_rpow_atTop hc'pos).comp_tendsto tendsto_L
    have hev := hlog.def (show (0 : ℝ) < 1 / 6 by norm_num)
    have hA := ev_const_le_rpow 6 (c' - b) (by linarith)
    have hB := ev_const_le_rpow (6 * Real.log c) c' hc'pos
    filter_upwards [hev, hA, hB, ev_L_ge 1] with x hx hxA hxB hL1
    have hLpos : 0 < L x := by linarith
    simp only [Function.comp, Real.norm_eq_abs] at hx
    rw [abs_of_nonneg (Real.log_nonneg hL1), abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hx
    have hsplit : L x ^ c' = L x ^ b * L x ^ (c' - b) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have hbpos : 0 ≤ L x ^ b := Real.rpow_nonneg hLpos.le _
    have h6 : 6 * L x ^ b ≤ L x ^ c' := by
      rw [hsplit]; nlinarith
    linarith
  filter_upwards [h1, ev_L_ge 1] with x hx hL1
  have hLpos : 0 < L x := by linarith
  have e : c * L x * Real.exp (L x ^ b) = Real.exp (Real.log c + Real.log (L x) + L x ^ b) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hc, Real.exp_log hLpos]
  rw [e]
  exact Real.exp_le_exp.mpr (by linarith)

theorem xpow_mono {x : ℝ} (hx : 1 ≤ x) {s t : ℝ} (hst : s ≤ t) : x ^ s ≤ x ^ t :=
  Real.rpow_le_rpow_of_exponent_le hx hst

/-- `Y`-range consequences. -/
theorem sz_Y (Y0 hi : ℝ) (hhi : 0 < hi) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x ^ (0.99 : ℝ) ≤ Y → Y ≤ x ^ (1.01 : ℝ) →
      1 ≤ hi * Y ∧ Y0 ≤ Y ∧ 2 ≤ Y ∧ x ^ (1 / 2 : ℝ) ≤ Y ∧ Y ≤ x ^ (2 : ℕ) ∧
        2 * Y ≤ x ^ (2 : ℕ) := by
  filter_upwards [ev_const_xpow_le (max (1 / hi) (max Y0 2)) 0 0.99 (by norm_num),
    ev_const_xpow_le 2 1.01 2 (by norm_num), ev_x_ge 1] with x h1 h2 hx1
  intro Y hY1 hY2
  have hxpos : 0 < x := by linarith
  rw [Real.rpow_zero, mul_one] at h1
  have hm1 : 1 / hi ≤ Y := (le_max_left _ _).trans (h1.trans hY1)
  have hm2 : Y0 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans (h1.trans hY1)
  have hm3 : (2 : ℝ) ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans (h1.trans hY1)
  have hx2 : x ^ (2 : ℕ) = x ^ (2 : ℝ) := by norm_cast
  refine ⟨?_, hm2, hm3, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hhi] at hm1; linarith
  · exact (xpow_mono hx1 (by norm_num)).trans hY1
  · rw [hx2]; exact hY2.trans (xpow_mono hx1 (by norm_num))
  · rw [hx2]
    have : 2 * x ^ (1.01 : ℝ) ≤ x ^ (2 : ℝ) := h2
    linarith

/-- Piece-size consequences. -/
theorem sz_alpha (αmin αmax : ℝ) (hmin : 0 < αmin) :
    ∀ᶠ x : ℝ in atTop, ∀ Y α : ℝ, x ^ (0.99 : ℝ) ≤ Y → Y ≤ x ^ (1.01 : ℝ) → αmin ≤ α → α ≤ αmax →
      10 ≤ α * Y ∧ x ^ (0.01 : ℝ) ≤ α * Y / 10 ∧ 64 * α * Y ≤ x ^ (2 : ℕ) := by
  filter_upwards [ev_const_xpow_le (10 / αmin) 0 0.99 (by norm_num),
    ev_const_xpow_le (10 / αmin) 0.01 0.99 (by norm_num),
    ev_const_xpow_le (64 * |αmax|) 1.01 2 (by norm_num), ev_x_ge 1] with x h1 h2 h3 hx1
  intro Y α hY1 hY2 hα1 hα2
  have hxpos : 0 < x := by linarith
  have hα : 0 < α := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hY1
  rw [Real.rpow_zero, mul_one] at h1
  refine ⟨?_, ?_, ?_⟩
  · have : 10 / αmin ≤ Y := h1.trans hY1
    rw [div_le_iff₀ hmin] at this
    nlinarith
  · have : 10 / αmin * x ^ (0.01 : ℝ) ≤ Y := h2.trans hY1
    rw [div_mul_eq_mul_div, div_le_iff₀ hmin] at this
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    have hx01 : 0 ≤ x ^ (0.01 : ℝ) := Real.rpow_nonneg hxpos.le _
    nlinarith
  · have hx2 : x ^ (2 : ℕ) = x ^ (2 : ℝ) := by norm_cast
    rw [hx2]
    have : α ≤ |αmax| := hα2.trans (le_abs_self _)
    calc 64 * α * Y ≤ 64 * |αmax| * x ^ (1.01 : ℝ) := by
          apply mul_le_mul (by linarith) hY2 hY0.le (by positivity)
      _ ≤ _ := h3

/-- Medium time range consequences. -/
theorem sz_T1 (C b c αmax : ℝ) (hb : 0 ≤ b) (hbc : b < c) :
    ∀ᶠ x : ℝ in atTop, ∀ Y H α : ℝ, x ^ (0.99 : ℝ) ≤ Y → Y ≤ x ^ (1.01 : ℝ) →
      Real.exp (L x ^ c / 2) ≤ H → 0 < α → α ≤ αmax → 2 ≤ Y →
      2 * L x / (H / (α * Y)) + 1 ≤ Y ∧ 2 * L x / (H / (α * Y)) + L x ^ C ≤ x ^ (2 : ℕ) ∧
        2 * (2 * L x / (H / (α * Y))) * (16 * Real.exp (L x ^ b)) ≤ α * Y := by
  have hc : 0 < c := by linarith
  filter_upwards [ev_exp_small_le 64 b c hb hbc (by norm_num),
    ev_exp_small_le (4 * (|αmax| + 1)) 0 c (le_refl 0) hc (by positivity),
    ev_poly_mul_exp_neg 1 C 1 (by norm_num) 0, ev_const_xpow_le 2 1.01 2 (by norm_num),
    ev_x_ge 2, ev_L_ge 1] with x h64 h4 hLC hx2 hx1 hL1
  intro Y H α hY1 hY2 hH hα hαm hY2'
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le (Real.exp_pos _) hH
  have hYpos : 0 < Y := by linarith
  have hT : 2 * L x / (H / (α * Y)) = 2 * L x * α * Y / H := by field_simp
  rw [hT]
  have hexp1 : (1 : ℝ) ≤ Real.exp (L x ^ (0 : ℝ)) := by rw [Real.rpow_zero]; exact Real.one_le_exp zero_le_one
  have hTY : 2 * L x * α * Y / H ≤ Y / 2 := by
    rw [div_le_iff₀ hHpos]
    have h4' : 4 * (|αmax| + 1) * L x ≤ H := by
      calc 4 * (|αmax| + 1) * L x ≤ 4 * (|αmax| + 1) * L x * Real.exp (L x ^ (0 : ℝ)) :=
            le_mul_of_one_le_right (by positivity) hexp1
        _ ≤ _ := h4
        _ ≤ H := hH
    have : α ≤ |αmax| + 1 := by linarith [le_abs_self αmax]
    calc 2 * L x * α * Y ≤ 2 * L x * (|αmax| + 1) * Y := by gcongr
      _ = Y / 2 * (4 * (|αmax| + 1) * L x) := by ring
      _ ≤ Y / 2 * H := mul_le_mul_of_nonneg_left h4' (by positivity)
  refine ⟨by linarith, ?_, ?_⟩
  · have hLC' : L x ^ C ≤ x := by
      rw [neg_zero, Real.rpow_zero] at hLC
      have := hLC
      rw [one_mul] at this
      have hexp : Real.exp (-(1 * L x)) = 1 / x := by
        rw [one_mul, Real.exp_neg]; unfold L; rw [Real.exp_log hxpos]; ring
      rw [hexp] at this
      rwa [mul_one_div, div_le_iff₀ hxpos, one_mul] at this
    have hxx : x ^ (2 : ℕ) = x ^ (2 : ℝ) := by norm_cast
    have h101 : x ≤ x ^ (1.01 : ℝ) := by
      have := xpow_mono (show 1 ≤ x by linarith) (show (1 : ℝ) ≤ 1.01 by norm_num)
      rwa [Real.rpow_one] at this
    rw [hxx]
    have h0 : 0 ≤ x ^ (1.01 : ℝ) := Real.rpow_nonneg hxpos.le _
    linarith [hx2]
  · have := mul_le_mul_of_nonneg_left (h64.trans hH) (show (0 : ℝ) ≤ α * Y by positivity)
    have e : 2 * (2 * L x * α * Y / H) * (16 * Real.exp (L x ^ b)) =
        α * Y * (64 * L x * Real.exp (L x ^ b)) / H := by field_simp; ring
    rw [e, div_le_iff₀ hHpos]
    exact this

/-- The box-scale condition of the three-range estimate. -/
theorem sz_hz1 (a b τ η αmin αmax : ℝ) (hb : b < 1) (hτ : 0 < τ) (hη : η < 1 / 4)
    (hmin : 0 < αmin) :
    ∀ᶠ x : ℝ in atTop, ∀ Y α P1 P2 : ℝ, x ^ (0.99 : ℝ) ≤ Y → αmin ≤ α → α ≤ αmax →
      Real.exp (L x ^ a) / 2 ≤ P1 → P1 ≤ Real.exp (L x ^ b) → x ^ τ / 2 ≤ P2 → P2 ≤ x ^ η →
      Y ^ (0.6 : ℝ) * (16 * P1 * P2) ≤ α * Y ∧ 4 * α * Y ≤ Y * (P1 * P2) := by
  filter_upwards [ev_exp_xpow_le (16 / αmin) b η 0.396 hb (by linarith) (by positivity),
    ev_const_xpow_le (16 * (|αmax| + 1)) 0 τ hτ, ev_x_ge 1] with x h1 h2 hx1
  intro Y α P1 P2 hY hα1 hα2 hP1a hP1b hP2a hP2b
  have hxpos : 0 < x := by linarith
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hY
  have hα : 0 < α := by linarith
  have hP1pos : 0 < P1 := lt_of_lt_of_le (by positivity) hP1a
  have hP2pos : 0 < P2 := lt_of_lt_of_le (by positivity) hP2a
  constructor
  · have hY04 : x ^ (0.396 : ℝ) ≤ Y ^ (0.4 : ℝ) := by
      have : x ^ (0.396 : ℝ) = (x ^ (0.99 : ℝ)) ^ (0.4 : ℝ) := by
        rw [← Real.rpow_mul hxpos.le]; norm_num
      rw [this]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hY (by norm_num)
    have hsplit : Y = Y ^ (0.6 : ℝ) * Y ^ (0.4 : ℝ) := by
      rw [← Real.rpow_add hYpos]; norm_num
    have hPP : 16 * P1 * P2 ≤ αmin * Y ^ (0.4 : ℝ) := by
      have hb1 : 16 * P1 * P2 ≤ 16 * Real.exp (L x ^ b) * x ^ η := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hP1b (by norm_num)) hP2b hP2pos.le
          (by positivity)
      have : 16 / αmin * Real.exp (L x ^ b) * x ^ η * αmin = 16 * Real.exp (L x ^ b) * x ^ η := by
        field_simp
      calc 16 * P1 * P2 ≤ 16 * Real.exp (L x ^ b) * x ^ η := hb1
        _ = 16 / αmin * Real.exp (L x ^ b) * x ^ η * αmin := this.symm
        _ ≤ x ^ (0.396 : ℝ) * αmin := mul_le_mul_of_nonneg_right h1 hmin.le
        _ ≤ Y ^ (0.4 : ℝ) * αmin := mul_le_mul_of_nonneg_right hY04 hmin.le
        _ = αmin * Y ^ (0.4 : ℝ) := by ring
    have hY06 : 0 ≤ Y ^ (0.6 : ℝ) := Real.rpow_nonneg hYpos.le _
    calc Y ^ (0.6 : ℝ) * (16 * P1 * P2) ≤ Y ^ (0.6 : ℝ) * (αmin * Y ^ (0.4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hPP hY06
      _ = αmin * (Y ^ (0.6 : ℝ) * Y ^ (0.4 : ℝ)) := by ring
      _ = αmin * Y := by rw [← hsplit]
      _ ≤ α * Y := mul_le_mul_of_nonneg_right hα1 hYpos.le
  · rw [Real.rpow_zero, mul_one] at h2
    have hexp : 1 ≤ Real.exp (L x ^ a) := Real.one_le_exp (Real.rpow_nonneg (by
      unfold L; exact Real.log_nonneg hx1) _)
    have hPP : 4 * α ≤ P1 * P2 := by
      calc 4 * α ≤ 4 * (|αmax| + 1) := by linarith [le_abs_self αmax]
        _ = 16 * (|αmax| + 1) * 1 / 4 := by ring
        _ ≤ x ^ τ * Real.exp (L x ^ a) / 4 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul h2 hexp (by norm_num) (Real.rpow_nonneg hxpos.le _)
        _ = (Real.exp (L x ^ a) / 2) * (x ^ τ / 2) := by ring
        _ ≤ P1 * P2 := mul_le_mul hP1a hP2a (by positivity) hP1pos.le
    nlinarith

/-- The count of exceptional intervals is a small power of `Y`. -/
theorem sz_count (a b K : ℝ) (ha : 0 < a) (hb : b < 1) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x ^ (0.99 : ℝ) ≤ Y →
      Real.exp (K * (L x ^ b + L x ^ (1 - a) * Real.log (L x))) ≤ Y ^ (0.05 : ℝ) := by
  filter_upwards [ev_rpow_small b (0.0495 / (2 * K)) 0 hb (by positivity),
    ev_rpow_log_small a (0.0495 / (2 * K)) ha (by positivity), ev_x_ge 1] with x h1 h2 hx1
  intro Y hY
  have hxpos : 0 < x := by linarith
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hY
  have hstep : K * (L x ^ b + L x ^ (1 - a) * Real.log (L x)) ≤ 0.0495 * L x := by
    have e : K * (0.0495 / (2 * K) * L x + 0.0495 / (2 * K) * L x) = 0.0495 * L x := by
      field_simp; ring
    rw [← e]
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith
  calc Real.exp (K * (L x ^ b + L x ^ (1 - a) * Real.log (L x))) ≤ Real.exp (0.0495 * L x) :=
        Real.exp_le_exp.mpr hstep
    _ = (x ^ (0.99 : ℝ)) ^ (0.05 : ℝ) := by
        rw [← Real.rpow_mul hxpos.le, rpow_x_eq hxpos]; norm_num
    _ ≤ Y ^ (0.05 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hY (by norm_num)

/-- A power of `L` against a positive power of `x`. -/
theorem ev_rpow_le_xpow (c e s : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, L x ^ e ≤ c * x ^ s := by
  filter_upwards [ev_poly_mul_exp_neg (1 / c) e s hs 0, ev_x_ge 1] with x h hx1
  have hxpos : 0 < x := by linarith
  rw [neg_zero, Real.rpow_zero] at h
  rw [rpow_x_eq hxpos]
  have hE : 0 < Real.exp (s * L x) := Real.exp_pos _
  have e1 : Real.exp (-(s * L x)) = (Real.exp (s * L x))⁻¹ := Real.exp_neg _
  rw [e1] at h
  have : 1 / c * L x ^ e ≤ Real.exp (s * L x) := by
    have := mul_le_mul_of_nonneg_right h hE.le
    rwa [mul_assoc, inv_mul_cancel₀ hE.ne', mul_one, one_mul] at this
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc] at this
  linarith

/-- The Mellin frequency condition. -/
theorem sz_freq (C Cf αmin : ℝ) (hmin : 0 < αmin) :
    ∀ᶠ x : ℝ in atTop, ∀ Y H α : ℝ, x ^ (0.99 : ℝ) ≤ Y → 0 < H → H ≤ x ^ (0.01 : ℝ) →
      αmin ≤ α → L x ^ C + 2 * Real.pi * L x ^ Cf ≤ L x / (H / (α * Y)) := by
  filter_upwards [ev_rpow_le_xpow (αmin / 2) C 0.98 (by norm_num) (by positivity),
    ev_rpow_le_xpow (αmin / (4 * Real.pi)) Cf 0.98 (by norm_num) (by positivity),
    ev_x_ge 1, ev_L_ge 1] with x h1 h2 hx1 hL1
  intro Y H α hY hH0 hH hα
  have hxpos : 0 < x := by linarith
  have hα0 : 0 < α := by linarith
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hY
  have hx98 : x ^ (0.98 : ℝ) * x ^ (0.01 : ℝ) = x ^ (0.99 : ℝ) := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hlow : αmin * x ^ (0.98 : ℝ) ≤ L x / (H / (α * Y)) := by
    rw [div_div_eq_mul_div, le_div_iff₀ hH0]
    have hx01 : 0 ≤ x ^ (0.01 : ℝ) := Real.rpow_nonneg hxpos.le _
    calc αmin * x ^ (0.98 : ℝ) * H ≤ αmin * x ^ (0.98 : ℝ) * x ^ (0.01 : ℝ) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = αmin * x ^ (0.99 : ℝ) := by rw [mul_assoc, hx98]
      _ ≤ α * Y := mul_le_mul hα hY (Real.rpow_nonneg hxpos.le _) hα0.le
      _ ≤ L x * (α * Y) := le_mul_of_one_le_left (by positivity) hL1
  have e2 : 2 * Real.pi * (αmin / (4 * Real.pi) * x ^ (0.98 : ℝ)) = αmin / 2 * x ^ (0.98 : ℝ) := by
    field_simp; ring
  have h2' : 2 * Real.pi * L x ^ Cf ≤ αmin / 2 * x ^ (0.98 : ℝ) := by
    rw [← e2]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- The removed primes are far below the size scale. -/
theorem sz_err (b lo : ℝ) (hb : b < 1) (hlo : 0 < lo) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x ^ (0.99 : ℝ) ≤ Y → ∀ p : ℕ, (p : ℝ) ≤ Real.exp (L x ^ b) →
      ((p ^ 2 : ℕ) : ℝ) ≤ lo * Y := by
  filter_upwards [ev_rpow_small b (0.99 / 2) (-(Real.log lo) / 2) hb (by norm_num), ev_x_ge 1]
    with x h hx1
  intro Y hY p hp
  have hxpos : 0 < x := by linarith
  push_cast
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc (p : ℝ) ^ 2 ≤ Real.exp (L x ^ b) ^ 2 := pow_le_pow_left₀ hp0 hp 2
    _ = Real.exp (2 * L x ^ b) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (Real.log lo + 0.99 * L x) := Real.exp_le_exp.mpr (by linarith)
    _ = lo * x ^ (0.99 : ℝ) := by rw [Real.exp_add, Real.exp_log hlo, rpow_x_eq hxpos]
    _ ≤ lo * Y := mul_le_mul_of_nonneg_left hY hlo.le

/-- `W x` exceeds the group primes and polylogarithmic moduli. -/
theorem sz_W (C d : ℝ) (hd : d < 1 / 2) :
    ∀ᶠ x : ℝ in atTop, L x ^ (2 * C) < W x ∧ Real.exp (L x ^ d) < W x := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto tendsto_L
  have hev := hlog.def (show (0 : ℝ) < 1 / (4 * |C| + 1) by positivity)
  filter_upwards [hev, ev_L_ge 2] with x hx hL2
  have hLpos : 0 < L x := by linarith
  have hL1 : 1 < L x := by linarith
  simp only [Function.comp, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (Real.log_nonneg hL1.le), abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hx
  have hsqrt : Real.sqrt (L x) = L x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (L x)
  unfold W
  rw [hsqrt]
  have hpos : 0 < L x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hLpos _
  constructor
  · rw [← Real.exp_log (Real.rpow_pos_of_pos hLpos (2 * C)), Real.log_rpow hLpos]
    apply Real.exp_lt_exp.mpr
    have h1 : 2 * C * Real.log (L x) ≤ 2 * |C| * Real.log (L x) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.log_nonneg hL1.le)
    have h2 : 2 * |C| * Real.log (L x) ≤ 2 * |C| * (1 / (4 * |C| + 1) * L x ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    have h3 : 2 * |C| * (1 / (4 * |C| + 1) * L x ^ (1 / 2 : ℝ)) < L x ^ (1 / 2 : ℝ) := by
      rw [← mul_assoc, mul_one_div]
      have : 2 * |C| / (4 * |C| + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
      nlinarith
    linarith
  · exact Real.exp_lt_exp.mpr (Real.rpow_lt_rpow_of_exponent_lt hL1 hd)

theorem sz_B {Lx C B B0 : ℝ} (hL : 2 ≤ Lx) (h1 : 2 * C ≤ B) (h2 : B0 + 1 ≤ B) (h3 : C + 1 ≤ B) :
    Lx ^ (2 * C) ≤ Lx ^ B ∧ Lx ^ B0 + Lx ^ C ≤ Lx ^ B := by
  have hLpos : 0 < Lx := by linarith
  have hL1 : 1 ≤ Lx := by linarith
  refine ⟨Real.rpow_le_rpow_of_exponent_le hL1 h1, ?_⟩
  have hB : Lx ^ B = Lx ^ (B - 1) * Lx := by
    rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
  have e1 : Lx ^ B0 ≤ Lx ^ (B - 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have e2 : Lx ^ C ≤ Lx ^ (B - 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have e3 : 0 ≤ Lx ^ (B - 1) := Real.rpow_nonneg hLpos.le _
  rw [hB]; nlinarith

/-- Polylogarithmic quantities are below the smallest group prime. -/
theorem sz_expa (C a : ℝ) (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, L x ^ C < Real.exp (L x ^ a) := by
  have hlog := (isLittleO_log_rpow_atTop ha).comp_tendsto tendsto_L
  have hev := hlog.def (show (0 : ℝ) < 1 / (2 * |C| + 1) by positivity)
  filter_upwards [hev, ev_L_ge 2] with x hx hL2
  have hLpos : 0 < L x := by linarith
  have hL1 : 1 < L x := by linarith
  simp only [Function.comp, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (Real.log_nonneg hL1.le), abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hx
  rw [← Real.exp_log (Real.rpow_pos_of_pos hLpos C), Real.log_rpow hLpos]
  apply Real.exp_lt_exp.mpr
  have hpos : 0 < L x ^ a := Real.rpow_pos_of_pos hLpos _
  have h1 : C * Real.log (L x) ≤ |C| * Real.log (L x) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.log_nonneg hL1.le)
  have h2 : |C| * Real.log (L x) ≤ |C| * (1 / (2 * |C| + 1) * L x ^ a) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg C)
  have h3 : |C| * (1 / (2 * |C| + 1) * L x ^ a) < L x ^ a := by
    rw [← mul_assoc, mul_one_div]
    have : |C| / (2 * |C| + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
    nlinarith
  linarith

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5MarkedEnergy.FinalNumeric
section
/-! The final numerical inequalities: every term of the piece bound is a
monomial in `L x` of exponent below `-A` once the parameters are chosen. -/

noncomputable section
open Filter Real

namespace Erdos821.P5Marked
open Blueprint.Analytic

/-- Product of monomial bounds. -/
theorem mono_mul {ℓ x y cx cy ax ay : ℝ} (hℓ : 0 < ℓ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ cx * ℓ ^ ax) (hy : y ≤ cy * ℓ ^ ay) : x * y ≤ (cx * cy) * ℓ ^ (ax + ay) := by
  rw [Real.rpow_add hℓ]
  calc x * y ≤ (cx * ℓ ^ ax) * (cy * ℓ ^ ay) := mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = cx * cy * (ℓ ^ ax * ℓ ^ ay) := by ring

theorem mono_atom {ℓ : ℝ} (a : ℝ) : ℓ ^ a ≤ 1 * ℓ ^ a := by rw [one_mul]

theorem mono_const {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) : c ≤ c * ℓ ^ (0 : ℝ) := by
  rw [Real.rpow_zero, mul_one]

theorem mono_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) : (ℓ ^ a) ^ 2 ≤ 1 * ℓ ^ (2 * a) := by
  rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]; norm_num; rw [mul_comm]

theorem mono_lin {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    c + d * ℓ ≤ (c + d) * ℓ ^ (1 : ℝ) := by
  rw [Real.rpow_one]; nlinarith

theorem mono_two_pow {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) : (2 * ℓ) ^ c ≤ 2 ^ c * ℓ ^ c := by
  rw [Real.mul_rpow (by norm_num) hℓ.le]

theorem mono_box {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : (3 * ℓ + 1) ^ 4 ≤ 256 * ℓ ^ (4 : ℝ) := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have : 3 * ℓ + 1 ≤ 4 * ℓ := by linarith
  calc (3 * ℓ + 1) ^ 4 ≤ (4 * ℓ) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
    _ = 256 * ℓ ^ 4 := by ring

theorem mono_w {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (n : ℕ) : ((1 + ℓ) ^ n)⁻¹ ≤ 1 * ℓ ^ (-(n : ℝ)) := by
  rw [one_mul, Real.rpow_neg (by linarith), Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith) n

/-- The uniform piece bound divided by `Y`. -/
def Psi1 (ℓ KLM αmin Kmm K3r c3r As Al Kl B0 B C Cmk vmax KW cW KAm At : ℝ) (j : ℕ) : ℝ :=
  KLM / αmin * ((3 * ℓ + 1) ^ 4 * ℓ ^ Kmm * ((3 * ℓ + 1) ^ 4 *
    (ℓ ^ Kmm * (PhiJ ℓ K3r c3r As Al Kl B0 B C Cmk vmax +
      ((1 + ℓ) ^ (j - 4))⁻¹ * PhiW ℓ KW cW C Cmk) + KAm * ℓ ^ (-At) * PhiW ℓ KW cW C Cmk)))

theorem rpow3 {ℓ : ℝ} (hℓ : 0 < ℓ) (a b c : ℝ) : ℓ ^ a * ℓ ^ b * ℓ ^ c = ℓ ^ (a + b + c) := by
  rw [Real.rpow_add hℓ, Real.rpow_add hℓ]

theorem psi1_le_terms {ℓ kk KLM αmin Kmm K3r c3r As Al Kl B0 B C Cmk vmax KW cW KAm At : ℝ}
    {j : ℕ} (hℓ : 1 ≤ ℓ) (hkk : 0 ≤ kk) (hKLM : 0 ≤ KLM) (hα : 0 < αmin) (hK3 : 0 ≤ K3r)
    (hKl : 0 ≤ Kl) (hv : 0 ≤ vmax) (hKW : 0 ≤ KW) (hKA : 0 ≤ KAm) :
    2 * kk ^ 2 * ℓ ^ (2 * C) * Psi1 ℓ KLM αmin Kmm K3r c3r As Al Kl B0 B C Cmk vmax KW cW KAm At j ≤
      (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * K3r * 1 * 17 * 1 * 2 ^ c3r) *
          ℓ ^ ((2 * C + 4 + 4) + Kmm + Kmm + 0 + 2 * (-As) + 1 + 2 * (C + C + Cmk) + c3r) +
        (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * K3r * Kl ^ 2 * vmax ^ 2 * 2 ^ c3r * 2) *
          ℓ ^ ((2 * C + 4 + 4) + Kmm + Kmm + 0 + 2 * (-Al) + 2 * (C + C + Cmk) + c3r + 1) +
        (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * 2 * 1 * vmax ^ 2) *
          ℓ ^ ((2 * C + 4 + 4) + Kmm + Kmm + B0 + 2 * (-B) + 2 * (C + Cmk)) +
        (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * 1 * (3 * (16 * KW)) * 1 * 2 ^ cW) *
          ℓ ^ ((2 * C + 4 + 4) + Kmm + Kmm + (-((j - 4 : ℕ) : ℝ)) + 1 + 2 * (C + C + Cmk) + cW) +
        (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * KAm * (3 * (16 * KW)) * 1 * 2 ^ cW) *
          ℓ ^ ((2 * C + 4 + 4) + Kmm + (-At) + 1 + 2 * (C + C + Cmk) + cW) := by
  have hℓ0 : 0 < ℓ := by linarith
  -- common blocks
  have hPre : 2 * kk ^ 2 * ℓ ^ (2 * C) * (KLM / αmin) * (3 * ℓ + 1) ^ 4 * (3 * ℓ + 1) ^ 4 ≤
      (2 * kk ^ 2 * (KLM / αmin) * 256 * 256) * ℓ ^ (2 * C + 4 + 4) := by
    have h1 := mono_mul hℓ0 (by positivity) (by positivity) (mono_const hℓ0 (2 * kk ^ 2))
      (mono_atom (ℓ := ℓ) (2 * C))
    have h2 := mono_mul hℓ0 (by positivity) (by positivity) h1 (mono_const hℓ0 (KLM / αmin))
    have h3 := mono_mul hℓ0 (by positivity) (by positivity) h2 (mono_box hℓ)
    have h4 := mono_mul hℓ0 (by positivity) (by positivity) h3 (mono_box hℓ)
    convert h4 using 2 <;> ring
  have hCC : (ℓ ^ C * ℓ ^ C * ℓ ^ Cmk) ^ 2 ≤ 1 * ℓ ^ (2 * (C + C + Cmk)) := by
    rw [rpow3 hℓ0]; exact mono_sq hℓ0 _
  have hCCv : (ℓ ^ C * ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2 ≤ vmax ^ 2 * ℓ ^ (2 * (C + C + Cmk)) := by
    have e : (ℓ ^ C * ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2 = vmax ^ 2 * (ℓ ^ C * ℓ ^ C * ℓ ^ Cmk) ^ 2 := by
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hCC (sq_nonneg vmax)
    linarith
  have hCv : (ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2 ≤ vmax ^ 2 * ℓ ^ (2 * (C + Cmk)) := by
    have e : (ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2 = vmax ^ 2 * (ℓ ^ C * ℓ ^ Cmk) ^ 2 := by ring
    rw [e, ← Real.rpow_add hℓ0]
    have := mul_le_mul_of_nonneg_left (mono_sq hℓ0 (C + Cmk)) (sq_nonneg vmax)
    linarith
  have hKl2 : (Kl * ℓ ^ (-Al)) ^ 2 ≤ Kl ^ 2 * ℓ ^ (2 * (-Al)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((mono_sq hℓ0 _).trans_eq (one_mul _)) (sq_nonneg Kl)
  have hW16 : KW * (16 * (1 + 2 * ℓ)) ≤ 3 * (16 * KW) * ℓ ^ (1 : ℝ) := by
    rw [Real.rpow_one]; nlinarith
  have h2l : 2 * ℓ ≤ 2 * ℓ ^ (1 : ℝ) := by rw [Real.rpow_one]
  have h16 : 1 + 16 * ℓ ≤ 17 * ℓ ^ (1 : ℝ) := by
    have := mono_lin hℓ 1 16 (by norm_num) (by norm_num); norm_num at this ⊢; linarith
  have hB0 : 2 * ℓ ^ B0 ≤ 2 * ℓ ^ B0 := le_rfl
  -- expansion
  have hexp : 2 * kk ^ 2 * ℓ ^ (2 * C) *
      Psi1 ℓ KLM αmin Kmm K3r c3r As Al Kl B0 B C Cmk vmax KW cW KAm At j =
      2 * kk ^ 2 * ℓ ^ (2 * C) * (KLM / αmin) * (3 * ℓ + 1) ^ 4 * (3 * ℓ + 1) ^ 4 * ℓ ^ Kmm *
          ℓ ^ Kmm * K3r * (ℓ ^ (-As)) ^ 2 * (1 + 16 * ℓ) * (ℓ ^ C * ℓ ^ C * ℓ ^ Cmk) ^ 2 *
          (2 * ℓ) ^ c3r +
        2 * kk ^ 2 * ℓ ^ (2 * C) * (KLM / αmin) * (3 * ℓ + 1) ^ 4 * (3 * ℓ + 1) ^ 4 * ℓ ^ Kmm *
          ℓ ^ Kmm * K3r * (Kl * ℓ ^ (-Al)) ^ 2 * (ℓ ^ C * ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2 *
          (2 * ℓ) ^ c3r * (2 * ℓ) +
        2 * kk ^ 2 * ℓ ^ (2 * C) * (KLM / αmin) * (3 * ℓ + 1) ^ 4 * (3 * ℓ + 1) ^ 4 * ℓ ^ Kmm *
          ℓ ^ Kmm * (2 * ℓ ^ B0) * (ℓ ^ (-B)) ^ 2 * (ℓ ^ C * (vmax * ℓ ^ Cmk)) ^ 2 +
        2 * kk ^ 2 * ℓ ^ (2 * C) * (KLM / αmin) * (3 * ℓ + 1) ^ 4 * (3 * ℓ + 1) ^ 4 * ℓ ^ Kmm *
          ℓ ^ Kmm * ((1 + ℓ) ^ (j - 4))⁻¹ * (KW * (16 * (1 + 2 * ℓ))) *
          (ℓ ^ C * ℓ ^ C * ℓ ^ Cmk) ^ 2 * (2 * ℓ) ^ cW +
        2 * kk ^ 2 * ℓ ^ (2 * C) * (KLM / αmin) * (3 * ℓ + 1) ^ 4 * (3 * ℓ + 1) ^ 4 * ℓ ^ Kmm *
          (KAm * ℓ ^ (-At)) * (KW * (16 * (1 + 2 * ℓ))) * (ℓ ^ C * ℓ ^ C * ℓ ^ Cmk) ^ 2 *
          (2 * ℓ) ^ cW := by
    unfold Psi1 PhiJ PhiW; ring
  rw [hexp]
  set Pre := 2 * kk ^ 2 * ℓ ^ (2 * C) * (KLM / αmin) * (3 * ℓ + 1) ^ 4 * (3 * ℓ + 1) ^ 4
  have hPre0 : 0 ≤ Pre := by positivity
  -- term bounds
  have t1 := mono_mul hℓ0 (by positivity) (by positivity)
    (mono_mul hℓ0 (by positivity) (by positivity)
      (mono_mul hℓ0 (by positivity) (by positivity)
        (mono_mul hℓ0 (by positivity) (by positivity)
          (mono_mul hℓ0 (by positivity) (by positivity)
            (mono_mul hℓ0 (by positivity) (by positivity)
              (mono_mul hℓ0 hPre0 (by positivity) hPre (mono_atom (ℓ := ℓ) Kmm))
              (mono_atom (ℓ := ℓ) Kmm)) (mono_const hℓ0 K3r)) (mono_sq hℓ0 (-As))) h16) hCC)
    (mono_two_pow hℓ0 c3r)
  have t2 := mono_mul hℓ0 (by positivity) (by positivity)
    (mono_mul hℓ0 (by positivity) (by positivity)
      (mono_mul hℓ0 (by positivity) (by positivity)
        (mono_mul hℓ0 (by positivity) (by positivity)
          (mono_mul hℓ0 (by positivity) (by positivity)
            (mono_mul hℓ0 (by positivity) (by positivity)
              (mono_mul hℓ0 hPre0 (by positivity) hPre (mono_atom (ℓ := ℓ) Kmm))
              (mono_atom (ℓ := ℓ) Kmm)) (mono_const hℓ0 K3r)) hKl2) hCCv)
      (mono_two_pow hℓ0 c3r)) h2l
  have t3 := mono_mul hℓ0 (by positivity) (by positivity)
    (mono_mul hℓ0 (by positivity) (by positivity)
      (mono_mul hℓ0 (by positivity) (by positivity)
        (mono_mul hℓ0 (by positivity) (by positivity)
          (mono_mul hℓ0 hPre0 (by positivity) hPre (mono_atom (ℓ := ℓ) Kmm))
          (mono_atom (ℓ := ℓ) Kmm))
        (show 2 * ℓ ^ B0 ≤ 2 * ℓ ^ B0 from le_rfl)) (mono_sq hℓ0 (-B))) hCv
  have t4 := mono_mul hℓ0 (by positivity) (by positivity)
    (mono_mul hℓ0 (by positivity) (by positivity)
      (mono_mul hℓ0 (by positivity) (by positivity)
        (mono_mul hℓ0 (by positivity) (by positivity)
          (mono_mul hℓ0 (by positivity) (by positivity)
            (mono_mul hℓ0 hPre0 (by positivity) hPre (mono_atom (ℓ := ℓ) Kmm))
            (mono_atom (ℓ := ℓ) Kmm)) (mono_w hℓ (j - 4))) hW16) hCC)
    (mono_two_pow hℓ0 cW)
  have t5 := mono_mul hℓ0 (by positivity) (by positivity)
    (mono_mul hℓ0 (by positivity) (by positivity)
      (mono_mul hℓ0 (by positivity) (by positivity)
        (mono_mul hℓ0 (by positivity) (by positivity)
          (mono_mul hℓ0 hPre0 (by positivity) hPre (mono_atom (ℓ := ℓ) Kmm))
          (show KAm * ℓ ^ (-At) ≤ KAm * ℓ ^ (-At) from le_rfl)) hW16) hCC)
    (mono_two_pow hℓ0 cW)
  have e3 : (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * 2 * 1 * vmax ^ 2) *
      ℓ ^ ((2 * C + 4 + 4) + Kmm + Kmm + B0 + 2 * (-B) + 2 * (C + Cmk)) =
      (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * 2 * 1 * vmax ^ 2) *
      ℓ ^ ((2 * C + 4 + 4) + Kmm + Kmm + B0 + 2 * (-B) + 2 * (C + Cmk)) := rfl
  linarith

theorem ev_psi1 (kk KLM αmin Kmm K3r c3r As Al Kl B0 B C Cmk vmax KW cW KAm At A : ℝ) (j : ℕ)
    (hkk : 0 ≤ kk) (hKLM : 0 ≤ KLM) (hα : 0 < αmin) (hK3 : 0 ≤ K3r)
    (hKl : 0 ≤ Kl) (hv : 0 ≤ vmax) (hKW : 0 ≤ KW) (hKA : 0 ≤ KAm)
    (he1 : (2 * C + 4 + 4) + Kmm + Kmm + 0 + 2 * (-As) + 1 + 2 * (C + C + Cmk) + c3r < -A)
    (he2 : (2 * C + 4 + 4) + Kmm + Kmm + 0 + 2 * (-Al) + 2 * (C + C + Cmk) + c3r + 1 < -A)
    (he3 : (2 * C + 4 + 4) + Kmm + Kmm + B0 + 2 * (-B) + 2 * (C + Cmk) < -A)
    (he4 : (2 * C + 4 + 4) + Kmm + Kmm + (-((j - 4 : ℕ) : ℝ)) + 1 + 2 * (C + C + Cmk) + cW < -A)
    (he5 : (2 * C + 4 + 4) + Kmm + (-At) + 1 + 2 * (C + C + Cmk) + cW < -A) :
    ∀ᶠ x : ℝ in atTop, 2 * kk ^ 2 * L x ^ (2 * C) *
      Psi1 (L x) KLM αmin Kmm K3r c3r As Al Kl B0 B C Cmk vmax KW cW KAm At j ≤
        L x ^ (-A) / 3 := by
  filter_upwards [
    ev_monomial_le (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * K3r * 1 * 17 * 1 * 2 ^ c3r)
      _ A 15 he1 (by norm_num),
    ev_monomial_le (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * K3r * Kl ^ 2 * vmax ^ 2 *
      2 ^ c3r * 2) _ A 15 he2 (by norm_num),
    ev_monomial_le (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * 2 * 1 * vmax ^ 2)
      _ A 15 he3 (by norm_num),
    ev_monomial_le (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * 1 * 1 * (3 * (16 * KW)) * 1 * 2 ^ cW)
      _ A 15 he4 (by norm_num),
    ev_monomial_le (2 * kk ^ 2 * (KLM / αmin) * 256 * 256 * 1 * KAm * (3 * (16 * KW)) * 1 * 2 ^ cW)
      _ A 15 he5 (by norm_num), ev_L_ge 1] with x h1 h2 h3 h4 h5 hL
  have := psi1_le_terms (ℓ := L x) (kk := kk) (KLM := KLM) (αmin := αmin) (Kmm := Kmm) (K3r := K3r)
    (c3r := c3r) (As := As) (Al := Al) (Kl := Kl) (B0 := B0) (B := B) (C := C) (Cmk := Cmk)
    (vmax := vmax) (KW := KW) (cW := cW) (KAm := KAm) (At := At) (j := j)
    hL hkk hKLM hα hK3 hKl hv hKW hKA
  linarith

theorem sq_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) : (ℓ ^ a) ^ 2 = ℓ ^ (2 * a) := by
  have := mono_sq hℓ a
  rw [one_mul] at this
  apply le_antisymm this
  rw [← Real.rpow_natCast (ℓ ^ a) 2, ← Real.rpow_mul hℓ.le]
  norm_num; rw [mul_comm]

/-- Polylogarithms against `exp(-L^a)`. -/
theorem ev_poly_mul_exp_neg_rpow (c e a A : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, c * L x ^ e * Real.exp (-(L x ^ a)) ≤ L x ^ (-A) := by
  have ht : Tendsto (fun u : ℝ => u ^ ((e + A) / a) * Real.exp (-1 * u)) atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by norm_num)
  have ht2 := ht.comp ((tendsto_rpow_atTop ha).comp tendsto_L)
  have hev : ∀ᶠ x : ℝ in atTop, (L x ^ a) ^ ((e + A) / a) * Real.exp (-1 * L x ^ a) ≤
      1 / (|c| + 1) := ht2.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev, ev_L_ge 1] with x hx hL1
  have hLpos : 0 < L x := by linarith
  have hpow : (L x ^ a) ^ ((e + A) / a) = L x ^ (e + A) := by
    rw [← Real.rpow_mul hLpos.le]; congr 1; field_simp
  rw [hpow, neg_one_mul] at hx
  have hsplit : L x ^ e = L x ^ (e + A) * L x ^ (-A) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have hc : c ≤ |c| + 1 := by linarith [le_abs_self c]
  have hLA : 0 < L x ^ (-A) := Real.rpow_pos_of_pos hLpos _
  have hE : 0 ≤ L x ^ (e + A) * Real.exp (-(L x ^ a)) := by positivity
  calc c * L x ^ e * Real.exp (-(L x ^ a))
      = c * (L x ^ (e + A) * Real.exp (-(L x ^ a))) * L x ^ (-A) := by rw [hsplit]; ring
    _ ≤ (|c| + 1) * (1 / (|c| + 1)) * L x ^ (-A) := by
        apply mul_le_mul_of_nonneg_right _ hLA.le
        exact mul_le_mul hc hx hE (by positivity)
    _ = L x ^ (-A) := by field_simp

/-- The piece coefficient term divided by `Y`. -/
theorem ev_psi2 (kk K0 b0 C v1 v2 Cmk KS hi cS αmin A : ℝ) (hkk : 0 ≤ kk) (hK0 : 0 ≤ K0)
    (hb0 : 0 ≤ b0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hKS : 0 ≤ KS) (hhi : 0 ≤ hi) (hα : 0 < αmin) :
    ∀ᶠ x : ℝ in atTop, 2 * kk ^ 2 * L x ^ (2 * C) *
      (K0 * (b0 * L x ^ C) ^ 2 * (L x ^ C * v1 * 1 * (L x ^ C * (v2 * L x ^ Cmk))) ^ 2 *
        (KS * hi * (2 * L x) ^ cS) / αmin ^ 2 * Real.exp (-(1.96 * L x))) ≤ L x ^ (-A) / 3 := by
  filter_upwards [ev_poly_mul_exp_neg (3 * (2 * kk ^ 2 * K0 * b0 ^ 2 * v1 ^ 2 * v2 ^ 2 * KS * hi *
      2 ^ cS / αmin ^ 2)) (2 * C + 2 * C + 2 * (C + C + Cmk) + cS) 1.96 (by norm_num) A,
    ev_L_ge 1] with x h hL1
  have hLpos : 0 < L x := by linarith
  have hL : ∀ y : ℝ, 0 ≤ L x ^ y := fun y => Real.rpow_nonneg hLpos.le y
  have e1 : (b0 * L x ^ C) ^ 2 = b0 ^ 2 * L x ^ (2 * C) := by
    rw [mul_pow, sq_rpow hLpos]
  have e2 : (L x ^ C * v1 * 1 * (L x ^ C * (v2 * L x ^ Cmk))) ^ 2 =
      v1 ^ 2 * v2 ^ 2 * L x ^ (2 * (C + C + Cmk)) := by
    have : L x ^ C * v1 * 1 * (L x ^ C * (v2 * L x ^ Cmk)) = v1 * v2 * (L x ^ C * L x ^ C * L x ^ Cmk) := by
      ring
    rw [this, rpow3 hLpos, mul_pow, mul_pow, sq_rpow hLpos]
  have e3 : (2 * L x) ^ cS = 2 ^ cS * L x ^ cS := Real.mul_rpow (by norm_num) hLpos.le
  have hcomb : L x ^ (2 * C) * L x ^ (2 * C) * L x ^ (2 * (C + C + Cmk)) * L x ^ cS =
      L x ^ (2 * C + 2 * C + 2 * (C + C + Cmk) + cS) := by
    rw [Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_add hLpos]
  rw [e1, e2, e3]
  have hexpr : 2 * kk ^ 2 * L x ^ (2 * C) * (K0 * (b0 ^ 2 * L x ^ (2 * C)) *
      (v1 ^ 2 * v2 ^ 2 * L x ^ (2 * (C + C + Cmk))) * (KS * hi * (2 ^ cS * L x ^ cS)) / αmin ^ 2 *
      Real.exp (-(1.96 * L x))) = (2 * kk ^ 2 * K0 * b0 ^ 2 * v1 ^ 2 * v2 ^ 2 * KS * hi *
      2 ^ cS / αmin ^ 2) * (L x ^ (2 * C) * L x ^ (2 * C) * L x ^ (2 * (C + C + Cmk)) * L x ^ cS) *
      Real.exp (-(1.96 * L x)) := by ring
  rw [hexpr, hcomb]
  have h3 : 3 * (2 * kk ^ 2 * K0 * b0 ^ 2 * v1 ^ 2 * v2 ^ 2 * KS * hi * 2 ^ cS / αmin ^ 2) *
      L x ^ (2 * C + 2 * C + 2 * (C + C + Cmk) + cS) * Real.exp (-(1.96 * L x)) =
      3 * ((2 * kk ^ 2 * K0 * b0 ^ 2 * v1 ^ 2 * v2 ^ 2 * KS * hi * 2 ^ cS / αmin ^ 2) *
      L x ^ (2 * C + 2 * C + 2 * (C + C + Cmk) + cS) * Real.exp (-(1.96 * L x))) := by ring
  rw [h3] at h
  linarith

/-- The error term divided by `Y`. -/
theorem ev_psi3 (b0 C Cms Cmk J0 KE lo cE vmax a A : ℝ) (ha : 0 < a) (hb0 : 0 ≤ b0)
    (hJ0 : 0 ≤ J0) (hKE : 0 ≤ KE) (hlo : 0 ≤ lo) (hv : 0 ≤ vmax) :
    ∀ᶠ x : ℝ in atTop, 2 * ((b0 * L x ^ C * (L x ^ Cms + 3 * L x * L x ^ Cmk)) ^ 2 *
      (J0 * KE * lo * L x ^ (4 * C) * (2 * L x) ^ cE * (vmax * Real.exp (-(L x ^ a))))) ≤
        L x ^ (-A) / 3 := by
  set N := |Cms| + |Cmk| + 1 with hN
  filter_upwards [ev_poly_mul_exp_neg_rpow (6 * (b0 ^ 2 * 16 * J0 * KE * lo * 2 ^ cE * vmax))
      (2 * C + 2 * N + 4 * C + cE) a A ha, ev_L_ge 1] with x h hL1
  have hLpos : 0 < L x := by linarith
  have hM : L x ^ Cms + 3 * L x * L x ^ Cmk ≤ 4 * L x ^ N := by
    have h1 : L x ^ Cms ≤ L x ^ N :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hN]; linarith [le_abs_self Cms, abs_nonneg Cmk])
    have h2 : L x * L x ^ Cmk ≤ L x ^ N := by
      rw [show L x * L x ^ Cmk = L x ^ (1 + Cmk) by rw [Real.rpow_add hLpos, Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hN]; linarith [le_abs_self Cmk, abs_nonneg Cms])
    linarith
  have hM0 : 0 ≤ L x ^ Cms + 3 * L x * L x ^ Cmk := by positivity
  have hpoly : (b0 * L x ^ C * (L x ^ Cms + 3 * L x * L x ^ Cmk)) ^ 2 ≤
      b0 ^ 2 * 16 * L x ^ (2 * C + 2 * N) := by
    have : (b0 * L x ^ C * (L x ^ Cms + 3 * L x * L x ^ Cmk)) ^ 2 ≤ (b0 * L x ^ C * (4 * L x ^ N)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hM (by positivity)) 2
    refine this.trans (le_of_eq ?_)
    calc (b0 * L x ^ C * (4 * L x ^ N)) ^ 2 = b0 ^ 2 * 16 * ((L x ^ C) ^ 2 * (L x ^ N) ^ 2) := by ring
      _ = b0 ^ 2 * 16 * (L x ^ (2 * C) * L x ^ (2 * N)) := by rw [sq_rpow hLpos, sq_rpow hLpos]
      _ = b0 ^ 2 * 16 * L x ^ (2 * C + 2 * N) := by rw [← Real.rpow_add hLpos]
  have e3 : (2 * L x) ^ cE = 2 ^ cE * L x ^ cE := Real.mul_rpow (by norm_num) hLpos.le
  have hrest0 : 0 ≤ J0 * KE * lo * L x ^ (4 * C) * (2 * L x) ^ cE * (vmax * Real.exp (-(L x ^ a))) := by
    positivity
  calc 2 * ((b0 * L x ^ C * (L x ^ Cms + 3 * L x * L x ^ Cmk)) ^ 2 *
        (J0 * KE * lo * L x ^ (4 * C) * (2 * L x) ^ cE * (vmax * Real.exp (-(L x ^ a)))))
      ≤ 2 * (b0 ^ 2 * 16 * L x ^ (2 * C + 2 * N) *
        (J0 * KE * lo * L x ^ (4 * C) * (2 * L x) ^ cE * (vmax * Real.exp (-(L x ^ a))))) := by
        gcongr
    _ = (6 * (b0 ^ 2 * 16 * J0 * KE * lo * 2 ^ cE * vmax)) *
          (L x ^ (2 * C + 2 * N) * L x ^ (4 * C) * L x ^ cE) * Real.exp (-(L x ^ a)) / 3 := by
        rw [e3]; ring
    _ = (6 * (b0 ^ 2 * 16 * J0 * KE * lo * 2 ^ cE * vmax)) *
          L x ^ (2 * C + 2 * N + 4 * C + cE) * Real.exp (-(L x ^ a)) / 3 := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    _ ≤ L x ^ (-A) / 3 := by linarith

end Erdos821.P5Marked

end
end

-- Source module Erdos821.P5Energy.Additive
section
noncomputable section
open scoped BigOperators ContDiff FourierTransform SchwartzMap
open MeasureTheory

namespace Erdos821.P5Energy
open Blueprint.Analytic P5Core

noncomputable def unitKernelBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / (16 * Real.pi), 1 / (8 * Real.pi), by positivity, by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [Real.pi_pos]⟩

noncomputable def localKernel : ℝ → ℝ := unitKernelBump.normed volume

theorem localKernel_nonneg (x : ℝ) : 0 ≤ localKernel x :=
  unitKernelBump.nonneg_normed x

theorem localKernel_integral : (∫ x : ℝ, localKernel x) = 1 :=
  unitKernelBump.integral_normed

theorem localKernel_integrable : Integrable localKernel :=
  unitKernelBump.integrable_normed

theorem localKernel_contDiff : ContDiff ℝ ∞ localKernel :=
  unitKernelBump.contDiff_normed

theorem localKernel_hasCompactSupport : HasCompactSupport localKernel :=
  unitKernelBump.hasCompactSupport_normed

noncomputable def complexKernelSchwartz : 𝓢(ℝ, ℂ) :=
  (localKernel_hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.contDiff.comp localKernel_contDiff))

noncomputable def localKernelFourier (ξ : ℝ) : ℂ :=
  𝓕 complexKernelSchwartz ξ

theorem localKernelFourier_eq_integral (ξ : ℝ) :
    localKernelFourier ξ = ∫ x : ℝ, e (-(x * ξ)) * (localKernel x : ℂ) := by
  rw [localKernelFourier, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, e]
  congr 1
  funext x
  congr 1
  · push_cast
    ring_nf

theorem localKernel_fourier_inversion (x : ℝ) :
    (localKernel x : ℂ) = ∫ ξ : ℝ, e (x * ξ) * localKernelFourier ξ := by
  have hinv := complexKernelSchwartz.continuous.fourierInv_fourier_eq
    complexKernelSchwartz.integrable (𝓕 complexKernelSchwartz).integrable
  have hinvx := congrFun hinv x
  rw [Real.fourierInv_eq'] at hinvx
  simpa [localKernelFourier, complexKernelSchwartz, SchwartzMap.fourier_coe,
    e, Circle.smul_def, mul_comm, mul_left_comm, mul_assoc] using hinvx.symm

theorem localKernelFourier_decay (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
      ‖localKernelFourier ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 complexKernelSchwartz
  let C₀ : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) G
  refine ⟨C₀ + 1, by dsimp [C₀]; positivity, ?_⟩
  intro ξ
  have hseminorm := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (E := ℝ) (F := ℂ)
    (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl G ξ
  have hdec : (1 + |ξ|) ^ N * ‖localKernelFourier ξ‖ ≤ C₀ := by
    simpa [C₀, G, localKernelFourier, Real.norm_eq_abs] using hseminorm
  have hpos : 0 < (1 + |ξ|) ^ N := pow_pos (by positivity) _
  have hnorm : ‖localKernelFourier ξ‖ * (1 + |ξ|) ^ N ≤ C₀ := by
    nlinarith [hdec]
  have h₀ : ‖localKernelFourier ξ‖ ≤ C₀ / (1 + |ξ|) ^ N :=
    (le_div_iff₀ hpos).2 hnorm
  have hconst : C₀ / (1 + |ξ|) ^ N ≤ (C₀ + 1) / (1 + |ξ|) ^ N :=
    (div_le_div_iff₀ hpos hpos).2 (by linarith)
  exact h₀.trans hconst

theorem localKernelFourier_iterated_decay (r N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
      ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 complexKernelSchwartz
  let C₀ : ℝ := 2 ^ N * (Finset.Iic (N, r)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) G
  refine ⟨C₀ + 1, by dsimp [C₀]; positivity, ?_⟩
  intro ξ
  have hseminorm := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (E := ℝ) (F := ℂ)
    (m := (N, r)) (k := N) (n := r) le_rfl le_rfl G ξ
  have hdec : (1 + |ξ|) ^ N * ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C₀ := by
    rw [show localKernelFourier = fun ξ => (𝓕 complexKernelSchwartz) ξ by rfl]
    simpa [C₀, G, Real.norm_eq_abs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hseminorm
  have hpos : 0 < (1 + |ξ|) ^ N := pow_pos (by positivity) _
  have hnorm : ‖iteratedDeriv r localKernelFourier ξ‖ * (1 + |ξ|) ^ N ≤ C₀ := by
    nlinarith [hdec]
  have h₀ : ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C₀ / (1 + |ξ|) ^ N :=
    (le_div_iff₀ hpos).2 hnorm
  have hconst : C₀ / (1 + |ξ|) ^ N ≤ (C₀ + 1) / (1 + |ξ|) ^ N :=
    (div_le_div_iff₀ hpos hpos).2 (by linarith)
  exact h₀.trans hconst

noncomputable def logCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def logCutoff (u : ℝ) : ℝ := logCutoffBump u

theorem logCutoff_eq_one (u : ℝ) (hu : |u| ≤ 1) : logCutoff u = 1 := by
  apply logCutoffBump.one_of_mem_closedBall
  simpa [logCutoff, logCutoffBump, Metric.mem_closedBall, Real.dist_eq] using hu

theorem logCutoff_eq_zero (u : ℝ) (hu : 2 ≤ |u|) : logCutoff u = 0 := by
  apply logCutoffBump.zero_of_le_dist
  simpa [logCutoff, logCutoffBump, Metric.mem_closedBall, Real.dist_eq,
    dist_zero_right] using hu

theorem logCutoff_contDiff : ContDiff ℝ ∞ logCutoff := by
  exact logCutoffBump.contDiff

def logCompactWeight (u : ℝ) : ℂ :=
  (logCutoff u : ℂ) * Complex.exp ((-u : ℝ) : ℂ)

theorem logCompactWeight_contDiff : ContDiff ℝ ∞ logCompactWeight := by
  have hcut : ContDiff ℝ ∞ (fun u : ℝ => (logCutoff u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp logCutoff_contDiff
  have hexp : ContDiff ℝ ∞ (fun u : ℝ => Complex.exp ((-u : ℝ) : ℂ)) := by
    have hneg : ContDiff ℝ ∞ (fun u : ℝ => -u) := contDiff_neg.comp contDiff_id
    have harg : ContDiff ℝ ∞ (fun u : ℝ => ((-u : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hneg
    exact Complex.contDiff_exp.comp harg
  change ContDiff ℝ ∞ (fun u : ℝ => (logCutoff u : ℂ) *
    Complex.exp ((-u : ℝ) : ℂ))
  exact hcut.mul hexp

theorem logCompactWeight_support_subset :
    Function.support logCompactWeight ⊆ Set.Icc (-2 : ℝ) 2 := by
  intro u hu
  by_contra hnot
  have hout : u < -2 ∨ 2 < u := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hnot
  have hrad : 2 ≤ |u| := by
    rcases hout with hleft | hright
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have hz : logCutoff u = 0 := logCutoff_eq_zero u hrad
  have hzero : logCompactWeight u = 0 := by simp [logCompactWeight, hz]
  exact hu hzero

theorem logCompactWeight_hasCompactSupport : HasCompactSupport logCompactWeight :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc logCompactWeight_support_subset

noncomputable def logCompactWeightSchwartz : 𝓢(ℝ, ℂ) :=
  logCompactWeight_hasCompactSupport.toSchwartzMap logCompactWeight_contDiff

theorem logCompactWeight_deriv_bound (r : ℕ) (u : ℝ) :
    ‖iteratedDeriv r logCompactWeight u‖ ≤
      SchwartzMap.seminorm ℝ 0 r logCompactWeightSchwartz := by
  change ‖iteratedDeriv r (logCompactWeightSchwartz : ℝ → ℂ) u‖ ≤
    SchwartzMap.seminorm ℝ 0 r logCompactWeightSchwartz
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ logCompactWeightSchwartz r u

def logAmplitudeArgument (h t u : ℝ) : ℝ :=
  h * Real.exp (-u) * t / (2 * Real.pi)

def logAmplitude (h t u : ℝ) : ℂ :=
  logCompactWeight u * localKernelFourier (logAmplitudeArgument h t u)

theorem iteratedDeriv_exp_neg_one (u : ℝ) :
    iteratedDeriv 1 (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) u =
      -Real.exp ((-1 : ℝ) * u) := by
  rw [iteratedDeriv_exp_const_mul]
  norm_num

theorem iteratedDeriv_exp_neg_two (u : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) u =
      Real.exp ((-1 : ℝ) * u) := by
  rw [iteratedDeriv_exp_const_mul]
  norm_num

theorem logAmplitudeArgument_deriv_one (h t u : ℝ) :
    iteratedDeriv 1 (logAmplitudeArgument h t) u = -logAmplitudeArgument h t u := by
  let c : ℝ := h * t / (2 * Real.pi)
  have heq : logAmplitudeArgument h t = fun u => c * Real.exp ((-1 : ℝ) * u) := by
    funext x
    dsimp [logAmplitudeArgument, c]
    rw [neg_eq_neg_one_mul]
    ring
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_one]
  ring

theorem logAmplitudeArgument_deriv_two (h t u : ℝ) :
    iteratedDeriv 2 (logAmplitudeArgument h t) u = logAmplitudeArgument h t u := by
  let c : ℝ := h * t / (2 * Real.pi)
  have heq : logAmplitudeArgument h t = fun u => c * Real.exp ((-1 : ℝ) * u) := by
    funext x
    dsimp [logAmplitudeArgument, c]
    rw [neg_eq_neg_one_mul]
    ring
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_two]

theorem localKernelFourier_contDiff : ContDiff ℝ ∞ localKernelFourier := by
  simpa [localKernelFourier] using (𝓕 complexKernelSchwartz).smooth ⊤

theorem logAmplitudeArgument_contDiff (h t : ℝ) :
    ContDiff ℝ ∞ (logAmplitudeArgument h t) := by
  have hneg : ContDiff ℝ ∞ (fun u : ℝ => -u) := contDiff_neg.comp contDiff_id
  have hexp : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-u)) := Real.contDiff_exp.comp hneg
  unfold logAmplitudeArgument
  fun_prop

theorem logAmplitudeArgument_contDiff_two (h t : ℝ) :
    ContDiff ℝ 2 (logAmplitudeArgument h t) := by
  have hneg : ContDiff ℝ 2 (fun u : ℝ => -u) := contDiff_neg.comp contDiff_id
  have hexp : ContDiff ℝ 2 (fun u : ℝ => Real.exp (-u)) := Real.contDiff_exp.comp hneg
  unfold logAmplitudeArgument
  fun_prop

theorem localKernelFourier_contDiff_two :
    ContDiff ℝ 2 localKernelFourier := by
  simpa [localKernelFourier] using (𝓕 complexKernelSchwartz).smooth 2

theorem logAmplitudeKernel_iterated_two (h t u : ℝ) :
    iteratedDeriv 2 (fun u => localKernelFourier (logAmplitudeArgument h t u)) u =
      iteratedFDeriv ℝ 2 localKernelFourier (logAmplitudeArgument h t u)
        (fun _ => iteratedDeriv 1 (logAmplitudeArgument h t) u) +
      fderiv ℝ localKernelFourier (logAmplitudeArgument h t u)
        (iteratedDeriv 2 (logAmplitudeArgument h t) u) := by
  have hcomp := iteratedDeriv_vcomp_two
    (x := u)
    (localKernelFourier_contDiff_two.contDiffAt)
    ((logAmplitudeArgument_contDiff_two h t).contDiffAt)
  rw [← iteratedDeriv_one] at hcomp
  change iteratedDeriv 2 (localKernelFourier ∘ logAmplitudeArgument h t) u = _
  exact hcomp

theorem logAmplitude_contDiff (h t : ℝ) :
    ContDiff ℝ ∞ (logAmplitude h t) := by
  unfold logAmplitude
  exact logCompactWeight_contDiff.mul
    (localKernelFourier_contDiff.comp (logAmplitudeArgument_contDiff h t))

theorem logAmplitude_support_subset (h t : ℝ) :
    Function.support (logAmplitude h t) ⊆ Set.Icc (-2 : ℝ) 2 := by
  intro u hu
  have hW : u ∈ Function.support logCompactWeight := by
    apply Function.mem_support.mpr
    intro hz
    apply hu
    simp [logAmplitude, hz]
  exact logCompactWeight_support_subset hW

theorem logAmplitude_hasCompactSupport (h t : ℝ) :
    HasCompactSupport (logAmplitude h t) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (logAmplitude_support_subset h t)

noncomputable def logAmplitudeSchwartz (h t : ℝ) : 𝓢(ℝ, ℂ) :=
  (logAmplitude_hasCompactSupport h t).toSchwartzMap (logAmplitude_contDiff h t)

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [Complex.ofReal_add]
  rw [show 2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ)) * Complex.I =
      2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I by ring,
    Complex.exp_add]

def localLogConvolutionTerm (n : ℕ) (c : ℂ) (H v : ℝ) : ℂ :=
  c * (localKernel (v * Real.log ((n : ℝ) / v) / H) : ℂ)

def localLogConvolution (s : Finset ℕ) (a : ℕ → ℂ) (H v : ℝ) : ℂ :=
  ∑ n ∈ s, localLogConvolutionTerm n (a n) H v

theorem localLogConvolutionTerm_fourier (n : ℕ) (c : ℂ) (H v : ℝ)
    (hH : 0 < H) (hv : 0 < v) (hn : 0 < (n : ℝ)) :
    localLogConvolutionTerm n c H v =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (H / (2 * Real.pi * v) * t) *
          mellin v (-t) * (c * mellin n t) := by
  let q : ℝ := H / (2 * Real.pi * v)
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos hH (mul_pos (by positivity) hv)
  have hqne : q ≠ 0 := hq.ne'
  have hscale : q * (v / H) = 1 / (2 * Real.pi) := by
    dsimp [q]
    field_simp [hH.ne', hv.ne', Real.pi_ne_zero]
  have hphase (t : ℝ) :
      e (q * t * (v / H * Real.log ((n : ℝ) / v))) = mellin v (-t) * mellin n t := by
    rw [Real.log_div hn.ne' hv.ne']
    have hqv : q * t * (v / H) = t / (2 * Real.pi) := by
      calc
        q * t * (v / H) = (q * (v / H)) * t := by ring
        _ = _ := by rw [hscale]; ring
    rw [show q * t * (v / H * (Real.log (n : ℝ) - Real.log v)) =
      (t / (2 * Real.pi)) * (Real.log (n : ℝ) - Real.log v) by
        calc
          _ = (q * t * (v / H)) * (Real.log (n : ℝ) - Real.log v) := by ring
          _ = _ := by rw [hqv]]
    rw [show t / (2 * Real.pi) * (Real.log (n : ℝ) - Real.log v) =
      t * Real.log (n : ℝ) / (2 * Real.pi) +
        (-(t * Real.log v / (2 * Real.pi))) by ring, e_add]
    have hmn : e (t * Real.log (n : ℝ) / (2 * Real.pi)) = mellin n t := by
      simp only [Blueprint.Analytic.mellin, e]
      congr 1 <;> push_cast <;> field_simp [Real.pi_ne_zero] <;> ring
    have hmv : e (-(t * Real.log v / (2 * Real.pi))) = mellin v (-t) := by
      simp only [Blueprint.Analytic.mellin, e]
      congr 1 <;> push_cast <;> field_simp [Real.pi_ne_zero] <;> ring
    rw [hmn, hmv]
    ring
  let F : ℝ → ℂ := fun ξ =>
    e (ξ * (v / H * Real.log ((n : ℝ) / v))) * localKernelFourier ξ
  have hEcont : Continuous (fun ξ : ℝ => e (ξ * (v / H * Real.log ((n : ℝ) / v)))) := by
    unfold e
    fun_prop
  have hFint : Integrable F := by
    have hKint : Integrable localKernelFourier := (𝓕 complexKernelSchwartz).integrable
    have hmul := hKint.bdd_mul (c := 1) hEcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by simp [e, Complex.norm_exp])
    exact hmul.congr (Filter.Eventually.of_forall fun ξ => by rfl)
  have hscaleInt : (∫ ξ : ℝ, F ξ) =
      (q : ℂ) * ∫ t : ℝ, F (q * t) := by
    have hcomp := MeasureTheory.Measure.integral_comp_div
      (fun t : ℝ => F (q * t)) q
    have hcomp' : (∫ ξ : ℝ, (fun t : ℝ => F (q * t)) (ξ / q)) =
        ∫ ξ : ℝ, F ξ := by
      apply integral_congr_ae
      filter_upwards with ξ
      congr 1
      field_simp [hqne]
    calc
      (∫ ξ : ℝ, F ξ) = ∫ ξ : ℝ, (fun t : ℝ => F (q * t)) (ξ / q) := hcomp'.symm
      _ = |q| • ∫ t : ℝ, F (q * t) := hcomp
      _ = (q : ℂ) * ∫ t : ℝ, F (q * t) := by
        rw [abs_of_pos hq]
        simp only [Complex.real_smul]
  have hinv := localKernel_fourier_inversion (v * Real.log ((n : ℝ) / v) / H)
  have harg (ξ : ℝ) :
      (v * Real.log ((n : ℝ) / v) / H) * ξ =
        ξ * (v / H * Real.log ((n : ℝ) / v)) := by ring
  have hleft : localLogConvolutionTerm n c H v = c * ∫ ξ : ℝ, F ξ := by
    rw [localLogConvolutionTerm, hinv]
    congr 1
    rw [show (fun ξ : ℝ => e ((v * Real.log ((n : ℝ) / v) / H) * ξ) *
        localKernelFourier ξ) = F by
      funext ξ
      dsimp [F]
      rw [harg]]
  rw [hleft, hscaleInt]
  change c * ((q : ℂ) * ∫ t : ℝ, F (q * t)) =
    (q : ℂ) * ∫ t : ℝ, localKernelFourier (q * t) *
      mellin v (-t) * (c * mellin n t)
  calc
    c * ((q : ℂ) * ∫ t : ℝ, F (q * t)) =
        (q : ℂ) * ∫ t : ℝ, c * F (q * t) := by
      rw [integral_const_mul]
      ring
    _ = (q : ℂ) *
          ∫ t : ℝ, localKernelFourier (q * t) *
            mellin v (-t) * (c * mellin n t) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      dsimp [F]
      rw [hphase]
      ring

theorem localLogConvolution_fourier (s : Finset ℕ) (a : ℕ → ℂ)
    (H v : ℝ) (hH : 0 < H) (hv : 0 < v)
    (hns : ∀ n ∈ s, 0 < (n : ℝ)) :
    localLogConvolution s a H v =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (H / (2 * Real.pi * v) * t) *
          mellin v (-t) * dp s a t := by
  let q : ℝ := H / (2 * Real.pi * v)
  have hq : 0 < q := div_pos hH (mul_pos (by positivity) hv)
  have hnormMellin (x t : ℝ) : ‖mellin x t‖ = 1 := by
    simp [Blueprint.Analytic.mellin, Complex.norm_exp]
  have hKint : Integrable (fun t : ℝ => localKernelFourier (q * t)) := by
    simpa [q, localKernelFourier] using
      (𝓕 complexKernelSchwartz).integrable.comp_mul_left' hq.ne'
  have htermInt (n : ℕ) : Integrable (fun t : ℝ =>
      localKernelFourier (q * t) * mellin v (-t) * (a n * mellin n t)) := by
    have hcont : Continuous (fun t : ℝ => mellin v (-t) * (a n * mellin n t)) := by
      unfold Blueprint.Analytic.mellin
      fun_prop
    have hbound : ∀ t : ℝ,
        ‖mellin v (-t) * (a n * mellin n t)‖ ≤ ‖a n‖ := by
      intro t
      rw [norm_mul, hnormMellin, norm_mul, hnormMellin]
      simp
    have hmul := hKint.bdd_mul (c := ‖a n‖) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
    exact hmul.congr (Filter.Eventually.of_forall fun t => by ring)
  have hsumInt : Integrable (fun t : ℝ =>
      ∑ n ∈ s, localKernelFourier (q * t) * mellin v (-t) *
        (a n * mellin n t)) :=
    integrable_finsetSum s (fun n hn => htermInt n)
  have hsum : (∑ n ∈ s,
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) *
          (a n * mellin n t)) =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, ∑ n ∈ s, localKernelFourier (q * t) * mellin v (-t) *
          (a n * mellin n t) := by
    calc
      _ = ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∑ n ∈ s, ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) *
            (a n * mellin n t) := by rw [← Finset.mul_sum]
      _ = _ := by rw [integral_finsetSum s (fun n hn => htermInt n)]
  calc
    localLogConvolution s a H v =
        ∑ n ∈ s, ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) *
            (a n * mellin n t) := by
      unfold localLogConvolution
      apply Finset.sum_congr rfl
      intro n hn
      simpa [q] using localLogConvolutionTerm_fourier n (a n) H v hH hv (hns n hn)
    _ = ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∫ t : ℝ, ∑ n ∈ s, localKernelFourier (q * t) * mellin v (-t) *
            (a n * mellin n t) := hsum
    _ = ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) * dp s a t := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [Blueprint.Analytic.dp]
      rw [Finset.mul_sum]

theorem localKernel_eq_zero_of_radius (x : ℝ)
    (hx : 1 / (8 * Real.pi) ≤ |x|) : localKernel x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support localKernel := Function.mem_support.mpr hne
  change x ∈ Function.support (unitKernelBump.normed volume) at hmem
  rw [unitKernelBump.support_normed_eq] at hmem
  have hxsmall : |x| < 1 / (8 * Real.pi) := by
    simpa [Metric.mem_ball, Real.dist_eq, unitKernelBump] using hmem
  linarith

theorem localKernel_phase_bound (x ξ : ℝ) (hξ : |ξ| ≤ 1)
    (hx : |x| < 1 / (8 * Real.pi)) :
    ‖e (-(x * ξ)) - 1‖ ≤ 1 / 2 := by
  let z : ℂ := ((2 * Real.pi * (-(x * ξ)) : ℝ) : ℂ) * Complex.I
  have hprod : |x * ξ| ≤ 1 / (8 * Real.pi) := by
    rw [abs_mul]
    calc
      |x| * |ξ| ≤ |x| * 1 := mul_le_mul_of_nonneg_left hξ (abs_nonneg x)
      _ ≤ 1 / (8 * Real.pi) := by simpa using le_of_lt hx
  have hz : ‖z‖ ≤ 1 / 4 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_neg]
    simp only [mul_one]
    calc
      2 * Real.pi * |x * ξ| ≤ 2 * Real.pi * (1 / (8 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 1 / 4 := by field_simp [Real.pi_ne_zero]; norm_num
  have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have h := Complex.norm_exp_sub_one_le hz1
  have he : e (-(x * ξ)) = Complex.exp z := by
    simp [e, z]
  rw [he]
  calc
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := h
    _ ≤ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hz (by norm_num)
    _ = 1 / 2 := by norm_num

theorem localKernel_phase_sub_one_mul_bound (ξ : ℝ) (hξ : |ξ| ≤ 1) (x : ℝ) :
    ‖(e (-(x * ξ)) - 1) * (localKernel x : ℂ)‖ ≤ (1 / 2) * localKernel x := by
  by_cases hk : localKernel x = 0
  · simp [hk]
  have hmem : x ∈ Function.support localKernel := Function.mem_support.mpr hk
  change x ∈ Function.support (unitKernelBump.normed volume) at hmem
  rw [unitKernelBump.support_normed_eq] at hmem
  have hx : |x| < 1 / (8 * Real.pi) := by
    simpa [Metric.mem_ball, Real.dist_eq, unitKernelBump] using hmem
  have hphase := localKernel_phase_bound x ξ hξ hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (localKernel_nonneg x)]
  exact mul_le_mul_of_nonneg_right hphase (localKernel_nonneg x)

theorem localKernel_complex_integrable :
    Integrable (fun x : ℝ => (localKernel x : ℂ)) := by
  exact complexKernelSchwartz.integrable

theorem localKernel_phase_integrable (ξ : ℝ) :
    Integrable (fun x : ℝ => e (-(x * ξ)) * (localKernel x : ℂ)) := by
  have hk := localKernel_complex_integrable
  have hecont : Continuous (fun x : ℝ => e (-(x * ξ))) := by
    unfold e
    fun_prop
  exact hk.bdd_mul (c := 1) hecont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp [e, Complex.norm_exp])

theorem localKernel_complex_integral :
    (∫ x : ℝ, (localKernel x : ℂ)) = 1 := by
  rw [integral_complex_ofReal, localKernel_integral]
  norm_num

theorem localKernelFourier_close_one (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    ‖localKernelFourier ξ - 1‖ ≤ 1 / 2 := by
  have hk := localKernel_complex_integrable
  have hp := localKernel_phase_integrable ξ
  have hsub : Integrable (fun x : ℝ =>
      e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ)) := hp.sub hk
  have hbound : Integrable (fun x : ℝ => (1 / 2) * localKernel x) := by
    simpa [mul_comm] using localKernel_integrable.const_mul (1 / 2)
  have heq : localKernelFourier ξ - 1 =
      ∫ x : ℝ, e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ) := by
    rw [localKernelFourier_eq_integral, ← localKernel_complex_integral,
      ← integral_sub hp hk]
  rw [heq]
  calc
    ‖∫ x : ℝ, e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ)‖ ≤
        ∫ x : ℝ, ‖e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (1 / 2) * localKernel x := by
      apply integral_mono hsub.norm hbound
      intro x
      have h := localKernel_phase_sub_one_mul_bound ξ hξ x
      have he : e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ) =
          (e (-(x * ξ)) - 1) * (localKernel x : ℂ) := by ring
      calc
        ‖e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ)‖ =
            ‖(e (-(x * ξ)) - 1) * (localKernel x : ℂ)‖ := congrArg norm he
        _ ≤ (1 / 2) * localKernel x := h
    _ = 1 / 2 := by rw [integral_const_mul, localKernel_integral]; norm_num

theorem localKernelFourier_norm_lower (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    1 / 2 ≤ ‖localKernelFourier ξ‖ := by
  have h := localKernelFourier_close_one ξ hξ
  have ht := norm_sub_le (localKernelFourier ξ) (localKernelFourier ξ - 1)
  have heq : localKernelFourier ξ - (localKernelFourier ξ - 1) = 1 := by ring
  rw [heq, norm_one] at ht
  linarith

def localConvolutionTerm (n : ℕ) (c : ℂ) (H v : ℝ) : ℂ :=
  c * (localKernel (((n : ℝ) - v) / H) : ℂ)

def localConvolution (s : Finset ℕ) (a : ℕ → ℂ) (H v : ℝ) : ℂ :=
  ∑ n ∈ s, localConvolutionTerm n (a n) H v

theorem localConvolution_support_subset (s : Finset ℕ) (a : ℕ → ℂ)
    (H : ℝ) (hH : 0 < H) :
    Function.support (localConvolution s a H) ⊆
      Set.Icc (-(1 / (8 * Real.pi)) * H)
        (((s.sup id : ℕ) : ℝ) + (1 / (8 * Real.pi)) * H) := by
  intro v hv
  by_contra hvin
  have hvout : v < -(1 / (8 * Real.pi)) * H ∨
      ((s.sup id : ℕ) : ℝ) + (1 / (8 * Real.pi)) * H < v := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hvin
  have hzero : localConvolution s a H v = 0 := by
    unfold localConvolution
    apply Finset.sum_eq_zero
    intro n hn
    have hnle : n ≤ s.sup id := Finset.le_sup (f := id) hn
    have hrH : 0 < (1 / (8 * Real.pi)) * H := mul_pos (by positivity) hH
    have hrad : 1 / (8 * Real.pi) ≤ |((n : ℝ) - v) / H| := by
      have hdiff : 1 / (8 * Real.pi) * H ≤ |(n : ℝ) - v| := by
        rcases hvout with hleft | hright
        · have hpos : 0 < (n : ℝ) - v := by
            have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith [hrH]
          rw [abs_of_pos hpos]
          nlinarith [hrH]
        · have hpos : 0 < v - (n : ℝ) := by
            have hnle' : (n : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := by exact_mod_cast hnle
            nlinarith [hrH]
          have hnle' : (n : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := by exact_mod_cast hnle
          have hsum : (n : ℝ) + (1 / (8 * Real.pi)) * H ≤
              ((s.sup id : ℕ) : ℝ) + (1 / (8 * Real.pi)) * H := by linarith
          have hmain : (n : ℝ) + (1 / (8 * Real.pi)) * H < v := hsum.trans_lt hright
          have hneg : (n : ℝ) - v < 0 := by linarith
          rw [abs_of_neg hneg]
          linarith [hmain]
      rw [abs_div, abs_of_pos hH]
      exact (le_div_iff₀ hH).2 hdiff
    simp [localConvolutionTerm, localKernel_eq_zero_of_radius _ hrad]
  exact hv hzero

theorem localConvolution_contDiff (s : Finset ℕ) (a : ℕ → ℂ) (H : ℝ) :
    ContDiff ℝ ∞ (localConvolution s a H) := by
  unfold localConvolution
  apply ContDiff.sum
  intro n hn
  have harg : ContDiff ℝ ∞ (fun v : ℝ => ((n : ℝ) - v) / H) := by fun_prop
  have hK : ContDiff ℝ ∞ (fun v : ℝ => localKernel (((n : ℝ) - v) / H)) :=
    localKernel_contDiff.comp harg
  have hKc : ContDiff ℝ ∞ (fun v : ℝ => (localKernel (((n : ℝ) - v) / H) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hK
  simpa [localConvolutionTerm] using contDiff_const.mul hKc

theorem localConvolutionTerm_support_subset (n : ℕ) (c : ℂ) (H : ℝ)
    (hH : 0 < H) :
    Function.support (localConvolutionTerm n c H) ⊆
      Set.Icc ((n : ℝ) - (1 / (8 * Real.pi)) * H)
        ((n : ℝ) + (1 / (8 * Real.pi)) * H) := by
  intro v hv
  by_contra hvin
  have hvout : v < (n : ℝ) - (1 / (8 * Real.pi)) * H ∨
      (n : ℝ) + (1 / (8 * Real.pi)) * H < v := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hvin
  have hrad : 1 / (8 * Real.pi) ≤ |((n : ℝ) - v) / H| := by
    have hrH : 0 < (1 / (8 * Real.pi)) * H := mul_pos (by positivity) hH
    have hdiff : (1 / (8 * Real.pi)) * H ≤ |(n : ℝ) - v| := by
      rcases hvout with hleft | hright
      · have hpos : 0 < (n : ℝ) - v := by linarith [hrH]
        rw [abs_of_pos hpos]
        linarith [hrH]
      · have hpos : 0 < v - (n : ℝ) := by linarith [hrH]
        have hneg : (n : ℝ) - v < 0 := by linarith [hpos]
        rw [abs_of_neg hneg]
        linarith [hrH]
    rw [abs_div, abs_of_pos hH]
    exact (le_div_iff₀ hH).2 hdiff
  have hzero : localConvolutionTerm n c H v = 0 := by
    simp [localConvolutionTerm, localKernel_eq_zero_of_radius _ hrad]
  exact hv hzero

theorem localConvolutionTerm_contDiff (n : ℕ) (c : ℂ) (H : ℝ) :
    ContDiff ℝ ∞ (localConvolutionTerm n c H) := by
  unfold localConvolutionTerm
  have harg : ContDiff ℝ ∞ (fun v : ℝ => ((n : ℝ) - v) / H) := by fun_prop
  have hK : ContDiff ℝ ∞ (fun v : ℝ => localKernel (((n : ℝ) - v) / H)) :=
    localKernel_contDiff.comp harg
  have hKc : ContDiff ℝ ∞ (fun v : ℝ => (localKernel (((n : ℝ) - v) / H) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hK
  simpa using contDiff_const.mul hKc

theorem localConvolutionTerm_integrable (n : ℕ) (c : ℂ) (H : ℝ)
    (hH : 0 < H) : Integrable (localConvolutionTerm n c H) := by
  have hcs : HasCompactSupport (localConvolutionTerm n c H) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (localConvolutionTerm_support_subset n c H hH)
  exact (localConvolutionTerm_contDiff n c H).continuous.integrable_of_hasCompactSupport hcs

theorem localConvolutionTerm_phase_integrable (n : ℕ) (c : ℂ) (H θ : ℝ)
    (hH : 0 < H) :
    Integrable (fun v : ℝ => e (-(v * θ)) * localConvolutionTerm n c H v) := by
  have hterm := localConvolutionTerm_integrable n c H hH
  have hecont : Continuous (fun v : ℝ => e (-(v * θ))) := by
    unfold e
    fun_prop
  exact hterm.bdd_mul (c := 1) hecont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by simp [e, Complex.norm_exp])

theorem localConvolutionTerm_fourier (n : ℕ) (c : ℂ) (H θ : ℝ)
    (hH : 0 < H) :
    (∫ v : ℝ, e (-(v * θ)) * localConvolutionTerm n c H v) =
      c * e (-((n : ℝ) * θ)) * (H : ℂ) * localKernelFourier (-(H * θ)) := by
  let g : ℝ → ℂ := fun u => e (u * (H * θ)) * (localKernel u : ℂ)
  have hphase (v : ℝ) :
      e (-(v * θ)) * localConvolutionTerm n c H v =
        c * e (-((n : ℝ) * θ)) * g (((n : ℝ) - v) / H) := by
    have harg : -(v * θ) = -((n : ℝ) * θ) +
        (((n : ℝ) - v) / H) * (H * θ) := by
      field_simp [hH.ne']
      ring
    unfold localConvolutionTerm g
    rw [harg, e_add]
    ring
  have htermIntegral :
      (∫ v : ℝ, e (-(v * θ)) * localConvolutionTerm n c H v) =
        c * e (-((n : ℝ) * θ)) * (∫ v : ℝ, g (((n : ℝ) - v) / H)) := by
    calc
      _ = ∫ v : ℝ, c * e (-((n : ℝ) * θ)) * g (((n : ℝ) - v) / H) := by
        apply integral_congr_ae
        filter_upwards with v
        exact hphase v
      _ = _ := by rw [integral_const_mul]
  have hsubst : (∫ v : ℝ, g (((n : ℝ) - v) / H)) =
      (H : ℂ) * (∫ u : ℝ, g u) := by
    have hshift : (∫ v : ℝ, g (-(v - (n : ℝ)) / H)) =
        ∫ v : ℝ, g (-v / H) := by
      simpa [sub_eq_add_neg] using
        (MeasureTheory.integral_add_right_eq_self
          (fun v : ℝ => g (-v / H)) (-(n : ℝ)))
    have hscale : (∫ v : ℝ, g (-v / H)) =
        |(-1 / H : ℝ)⁻¹| • (∫ u : ℝ, g u) := by
      have heq : (fun v : ℝ => g (-v / H)) = fun v => g ((-1 / H) * v) := by
        funext v
        congr 1
        ring
      rw [heq, MeasureTheory.Measure.integral_comp_mul_left]
    calc
      _ = ∫ v : ℝ, g (-(v - (n : ℝ)) / H) := by
        apply integral_congr_ae
        filter_upwards with v
        congr 1
        ring
      _ = ∫ v : ℝ, g (-v / H) := hshift
      _ = |(-1 / H : ℝ)⁻¹| • (∫ u : ℝ, g u) := hscale
      _ = (H : ℂ) * (∫ u : ℝ, g u) := by
        have hinv : (-1 / H : ℝ)⁻¹ = -H := by field_simp
        rw [hinv, abs_neg, abs_of_pos hH]
        simp
  have hg : (∫ u : ℝ, g u) = localKernelFourier (-(H * θ)) := by
    rw [localKernelFourier_eq_integral]
    apply integral_congr_ae
    filter_upwards with u
    change e (u * (H * θ)) * (localKernel u : ℂ) =
      e (-(u * (-(H * θ)))) * (localKernel u : ℂ)
    congr 1
    congr 1
    ring
  rw [htermIntegral, hsubst, hg]
  ring

noncomputable def localConvolutionSchwartz (s : Finset ℕ) (a : ℕ → ℂ)
    (H : ℝ) (hH : 0 < H) : 𝓢(ℝ, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc
      (localConvolution_support_subset s a H hH)).toSchwartzMap
    (localConvolution_contDiff s a H)


theorem fourierSchwartz_eq_e_integral (f : 𝓢(ℝ, ℂ)) (θ : ℝ) :
    (𝓕 f) θ = ∫ v : ℝ, e (-(v * θ)) * f v := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  congr 1
  funext v
  simp only [e]
  congr 1
  push_cast
  ring_nf

theorem localConvolutionFourier_eq (s : Finset ℕ) (a : ℕ → ℂ)
    (H θ : ℝ) (hH : 0 < H) :
    (𝓕 (localConvolutionSchwartz s a H hH)) θ =
      (H : ℂ) * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
  rw [fourierSchwartz_eq_e_integral]
  calc
    _ = ∫ v : ℝ, ∑ n ∈ s,
        e (-(v * θ)) * localConvolutionTerm n (a n) H v := by
      apply integral_congr_ae
      filter_upwards with v
      change e (-(v * θ)) *
          (∑ n ∈ s, localConvolutionTerm n (a n) H v) =
        ∑ n ∈ s, e (-(v * θ)) * localConvolutionTerm n (a n) H v
      rw [Finset.mul_sum]
    _ = ∑ n ∈ s, ∫ v : ℝ,
        e (-(v * θ)) * localConvolutionTerm n (a n) H v :=
      integral_finsetSum s (fun n hn => localConvolutionTerm_phase_integrable n (a n) H θ hH)
    _ = ∑ n ∈ s,
        a n * e (-((n : ℝ) * θ)) * (H : ℂ) * localKernelFourier (-(H * θ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact localConvolutionTerm_fourier n (a n) H θ hH
    _ = (H : ℂ) * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
      rw [localAdditivePolynomial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hfreq : -((n : ℝ) * θ) = (-θ) * (n : ℝ) := by ring
      rw [hfreq]
      ring

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp]

@[simp] theorem norm_mellin (x t : ℝ) : ‖mellin x t‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]

theorem norm_localAdditivePolynomial_le (s : Finset ℕ) (a : ℕ → ℂ) (θ : ℝ) :
    ‖localAdditivePolynomial s a θ‖ ≤ ∑ n ∈ s, ‖a n‖ := by
  unfold localAdditivePolynomial
  calc
    ‖∑ n ∈ s, a n * e (θ * n)‖ ≤ ∑ n ∈ s, ‖a n * e (θ * n)‖ := norm_sum_le _ _
    _ = ∑ n ∈ s, ‖a n‖ := by simp [norm_e]

theorem continuous_localAdditivePolynomial (s : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (localAdditivePolynomial s a) := by
  unfold localAdditivePolynomial
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (by
    unfold e
    fun_prop))

theorem integrable_norm_sq_schwartz (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ => ‖f x‖ ^ 2) := by
  have hnorm : Integrable (fun x : ℝ => ‖f x‖) := f.integrable.norm
  have hbound (x : ℝ) : ‖‖f x‖‖ ≤ (SchwartzMap.seminorm ℝ 0 0) f := by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact SchwartzMap.norm_le_seminorm ℝ f x
  have hsq := hnorm.bdd_mul (f.continuous.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall hbound)
  simpa [pow_two] using hsq

set_option maxHeartbeats 1000000 in
theorem localConvolution_energy_bound (s : Finset ℕ) (a : ℕ → ℂ)
    (H : ℝ) (hH : 0 < H) :
    (∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s a θ‖ ^ 2) ≤
      4 / H ^ 2 * (∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2) := by
  let lo : ℝ := -1 / H
  let hi : ℝ := 1 / H
  let F : 𝓢(ℝ, ℂ) := localConvolutionSchwartz s a H hH
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    have hp : 0 < 1 / H := one_div_pos.mpr hH
    have hstrict : -(1 / H) < 1 / H := by linarith [hp]
    simpa only [neg_div] using hstrict.le
  have hθBound (θ : ℝ) (hmem : θ ∈ Set.Icc lo hi) : |H * θ| ≤ 1 := by
    have hθabs : |θ| ≤ 1 / H := by
      have hθ' := hmem.1
      have hθ'' := hmem.2
      dsimp [lo, hi] at hθ' hθ''
      have hlow : -(1 / H) ≤ θ := by simpa only [neg_div] using hθ'
      exact abs_le.mpr ⟨hlow, hθ''⟩
    rw [abs_mul, abs_of_pos hH]
    calc
      H * |θ| ≤ H * (1 / H) := mul_le_mul_of_nonneg_left hθabs hH.le
      _ = 1 := by field_simp [hH.ne']
  have hpoint (θ : ℝ) (hmem : θ ∈ Set.Icc lo hi) :
      ‖localAdditivePolynomial s a (-θ)‖ ^ 2 ≤
        4 / H ^ 2 * ‖(𝓕 F) θ‖ ^ 2 := by
    have hlow := localKernelFourier_norm_lower (-(H * θ)) (by
      simpa only [abs_neg] using hθBound θ hmem)
    have hFEq : (𝓕 F) θ =
        (H : ℂ) * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
      dsimp [F]
      exact localConvolutionFourier_eq s a H θ hH
    have hnorm : ‖(𝓕 F) θ‖ = H *
        ‖localKernelFourier (-(H * θ))‖ *
        ‖localAdditivePolynomial s a (-θ)‖ := by
      rw [hFEq, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hH]
    have hlin : ‖localAdditivePolynomial s a (-θ)‖ ≤
        (2 / H) * ‖(𝓕 F) θ‖ := by
      rw [hnorm]
      have hK : 1 ≤ 2 * ‖localKernelFourier (-(H * θ))‖ := by linarith
      calc
        ‖localAdditivePolynomial s a (-θ)‖ = 1 * ‖localAdditivePolynomial s a (-θ)‖ := by ring
        _ ≤ (2 * ‖localKernelFourier (-(H * θ))‖) *
            ‖localAdditivePolynomial s a (-θ)‖ :=
          mul_le_mul_of_nonneg_right hK (norm_nonneg _)
        _ = (2 / H) *
            (H * ‖localKernelFourier (-(H * θ))‖ *
              ‖localAdditivePolynomial s a (-θ)‖) := by
          field_simp [hH.ne']
    have hsq : ‖localAdditivePolynomial s a (-θ)‖ ^ 2 ≤
        ((2 / H) * ‖(𝓕 F) θ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlin 2
    have hcoef : (2 / H) ^ 2 = 4 / H ^ 2 := by field_simp [hH.ne']; ring
    rw [mul_pow] at hsq
    rw [hcoef] at hsq
    exact hsq
  let A : ℝ → ℝ := fun θ => ‖localAdditivePolynomial s a (-θ)‖ ^ 2
  let B : ℝ → ℝ := fun θ => (4 / H ^ 2) * ‖(𝓕 F) θ‖ ^ 2
  have hleftCont : Continuous A := by
    dsimp [A]
    exact ((continuous_localAdditivePolynomial s a).comp continuous_neg).norm.pow 2
  have hFourierCont : Continuous
      (fun θ : ℝ => (𝓕 F) θ) := by fun_prop
  have hrightCont : Continuous B := by
    dsimp [B]
    exact continuous_const.mul (hFourierCont.norm.pow 2)
  have hpoint' : ∀ θ ∈ Set.Icc lo hi, A θ ≤ B θ := by
    intro θ hθ
    exact hpoint θ hθ
  have hintervalCore : (∫ θ in lo..hi, A θ) ≤ ∫ θ in lo..hi, B θ := by
    apply intervalIntegral.integral_mono_on hlohi
      (hleftCont.intervalIntegrable lo hi) (hrightCont.intervalIntegrable lo hi)
    exact hpoint'
  have hinterval :
      (∫ θ in lo..hi, ‖localAdditivePolynomial s a (-θ)‖ ^ 2) ≤
        ∫ θ in lo..hi, B θ := by
    have hA : (∫ θ in lo..hi, ‖localAdditivePolynomial s a (-θ)‖ ^ 2) =
        ∫ θ in lo..hi, A θ := rfl
    rw [hA]
    exact hintervalCore
  have hsym :
      (∫ θ in lo..hi, ‖localAdditivePolynomial s a θ‖ ^ 2) =
        (∫ θ in lo..hi, ‖localAdditivePolynomial s a (-θ)‖ ^ 2) := by
    let G : ℝ → ℝ := fun θ => ‖localAdditivePolynomial s a θ‖ ^ 2
    change (∫ θ in lo..hi, G θ) = ∫ θ in lo..hi, G (-θ)
    have hstart : -hi = lo := by simp [lo, hi, neg_div]
    have hend : -lo = hi := by simp [lo, hi, neg_div]
    have hcomp := intervalIntegral.integral_comp_neg (f := G) (a := lo) (b := hi)
    have hcomp' : (∫ θ in lo..hi, G (-θ)) = ∫ θ in lo..hi, G θ := by
      simpa only [hstart, hend] using hcomp
    exact hcomp'.symm
  have hFint : Integrable (fun θ : ℝ => ‖(𝓕 F) θ‖ ^ 2) := by
    exact integrable_norm_sq_schwartz (𝓕 F)
  have hBint : Integrable B := by
    dsimp [B]
    simpa [mul_comm] using hFint.const_mul (4 / H ^ 2)
  have hBset : (∫ θ in Set.Ioc lo hi, B θ) ≤ ∫ θ : ℝ, B θ :=
    setIntegral_le_integral hBint (Filter.Eventually.of_forall fun θ => by positivity)
  have hBinterval : (∫ θ in lo..hi, B θ) ≤ ∫ θ : ℝ, B θ := by
    rw [intervalIntegral.integral_of_le hlohi]
    exact hBset
  have hBfull : (∫ θ : ℝ, B θ) =
      4 / H ^ 2 * (∫ θ : ℝ, ‖(𝓕 F) θ‖ ^ 2) := by
    dsimp [B]
    rw [integral_const_mul]
  calc
    _ = ∫ θ in lo..hi, ‖localAdditivePolynomial s a θ‖ ^ 2 := by
      dsimp [lo, hi]
    _ = ∫ θ in lo..hi, ‖localAdditivePolynomial s a (-θ)‖ ^ 2 := hsym
    _ ≤ ∫ θ in lo..hi, B θ := hinterval
    _ ≤ ∫ θ : ℝ, B θ := hBinterval
    _ = 4 / H ^ 2 * (∫ θ : ℝ, ‖(𝓕 F) θ‖ ^ 2) := hBfull
    _ = 4 / H ^ 2 * (∫ v : ℝ, ‖F v‖ ^ 2) := by
      rw [SchwartzMap.integral_norm_sq_fourier]

theorem norm_dp_le (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖dp s a t‖ ≤ ∑ n ∈ s, ‖a n‖ := by
  unfold dp
  calc
    ‖∑ n ∈ s, a n * mellin n t‖ ≤ ∑ n ∈ s, ‖a n * mellin n t‖ := norm_sum_le _ _
    _ = ∑ n ∈ s, ‖a n‖ := by simp [norm_mellin]


end Erdos821.P5Energy

end
end

-- Source module Erdos821.P5Energy.Kernel
section
/-! Derivative bounds for the dilated Fourier amplitude and the resulting decay of the
`u`-Fourier transform of the compact Mellin amplitude product. -/

noncomputable section
open scoped BigOperators ContDiff FourierTransform SchwartzMap Nat
open MeasureTheory

namespace Erdos821.P5Energy
open Blueprint.Analytic

/-- The dilated amplitude `u ↦ K̂(c e^{-u})`. -/
def amp (c u : ℝ) : ℂ := localKernelFourier (c * Real.exp (-u))

theorem amp_contDiff (c : ℝ) : ContDiff ℝ ∞ (amp c) := by
  unfold amp
  exact localKernelFourier_contDiff.comp (by fun_prop)

theorem localKernelFourier_iter_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ 2, ∀ ξ : ℝ,
    ‖iteratedFDeriv ℝ i localKernelFourier ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  obtain ⟨C0, hC0, h0⟩ := localKernelFourier_iterated_decay 0 N
  obtain ⟨C1, hC1, h1⟩ := localKernelFourier_iterated_decay 1 N
  obtain ⟨C2, hC2, h2⟩ := localKernelFourier_iterated_decay 2 N
  refine ⟨C0 + C1 + C2, by positivity, ?_⟩
  intro i hi ξ
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hp : 0 < (1 + |ξ|) ^ N := by positivity
  interval_cases i
  · exact (h0 ξ).trans (div_le_div_of_nonneg_right (by linarith) hp.le)
  · exact (h1 ξ).trans (div_le_div_of_nonneg_right (by linarith) hp.le)
  · exact (h2 ξ).trans (div_le_div_of_nonneg_right (by linarith) hp.le)

theorem iteratedDeriv_scaled_exp (c : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun u : ℝ => c * Real.exp (-u)) u = c * ((-1) ^ k * Real.exp (-u)) := by
  have heq : (fun u : ℝ => c * Real.exp (-u)) = fun u => c * Real.exp ((-1) * u) := by
    funext x; congr 2; ring
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  ring_nf

theorem amp_iter_bound (N : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ i ≤ 2, ∀ c u : ℝ,
    ‖iteratedFDeriv ℝ i (amp c) u‖ ≤ B / (1 + |c * Real.exp (-u)|) ^ N := by
  obtain ⟨C, hC, hbound⟩ := localKernelFourier_iter_bound (N + 2)
  refine ⟨2 * C, by positivity, ?_⟩
  intro i hi c u
  set x : ℝ := c * Real.exp (-u) with hx
  set D : ℝ := 1 + |x| with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [abs_nonneg x]
  have hDpos : 0 < D := by linarith
  have hf : ContDiff ℝ ∞ (fun u : ℝ => c * Real.exp (-u)) := by fun_prop
  have hcomp := norm_iteratedFDeriv_comp_le (g := localKernelFourier)
    (f := fun u : ℝ => c * Real.exp (-u)) (n := i) localKernelFourier_contDiff hf
    (by exact_mod_cast le_top) u (C := C / D ^ (N + 2)) (D := D)
    (fun k hk => by simpa [hD, hx] using hbound k (hk.trans hi) x)
    (fun k hk1 hk2 => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_scaled_exp]
      have hnorm : ‖c * ((-1) ^ k * Real.exp (-u))‖ = |x| := by
        rw [hx, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [hnorm]
      calc |x| ≤ D := by rw [hD]; linarith
        _ ≤ D ^ k := le_self_pow₀ hD1 (by omega))
  have hamp : amp c = localKernelFourier ∘ (fun u : ℝ => c * Real.exp (-u)) := rfl
  rw [hamp]
  refine hcomp.trans ?_
  have hfact : (i ! : ℝ) ≤ 2 := by
    interval_cases i <;> norm_num [Nat.factorial]
  have hpowi : D ^ i ≤ D ^ 2 := pow_le_pow_right₀ hD1 hi
  have hsplit : D ^ (N + 2) = D ^ N * D ^ 2 := pow_add D N 2
  have hDN : 0 < D ^ N := pow_pos hDpos N
  have hD2 : 0 < D ^ 2 := pow_pos hDpos 2
  calc (i ! : ℝ) * (C / D ^ (N + 2)) * D ^ i ≤ 2 * (C / D ^ (N + 2)) * D ^ 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hfact (by positivity)) hpowi
          (by positivity) (by positivity)
    _ = 2 * C / D ^ N := by
        rw [hsplit]; field_simp

/-- On `u ≤ 2` the dilation `e^{-u}` is bounded below, giving decay in the scale `c`. -/
theorem amp_iter_bound_le_two (N : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ i ≤ 2, ∀ c u : ℝ, u ≤ 2 →
    ‖iteratedFDeriv ℝ i (amp c) u‖ ≤ B / (1 + |c|) ^ N := by
  obtain ⟨B, hB, hbound⟩ := amp_iter_bound N
  refine ⟨B * Real.exp 2 ^ N, by positivity, ?_⟩
  intro i hi c u hu
  refine (hbound i hi c u).trans ?_
  have he : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have heu : Real.exp u ≤ Real.exp 2 := Real.exp_le_exp.mpr hu
  have he1 : 1 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2; linarith
  have hcx : 1 + |c| ≤ Real.exp 2 * (1 + |c * Real.exp (-u)|) := by
    have hc : |c| = |c * Real.exp (-u)| * Real.exp u := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, he, mul_one]
    rw [hc]
    have h0 : 0 ≤ |c * Real.exp (-u)| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left heu h0]
  have hpos : 0 < 1 + |c * Real.exp (-u)| := by positivity
  have hpow : (1 + |c|) ^ N ≤ Real.exp 2 ^ N * (1 + |c * Real.exp (-u)|) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcx N
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc B * (1 + |c|) ^ N ≤ B * (Real.exp 2 ^ N * (1 + |c * Real.exp (-u)|) ^ N) :=
        mul_le_mul_of_nonneg_left hpow hB.le
    _ = B * Real.exp 2 ^ N * (1 + |c * Real.exp (-u)|) ^ N := by ring

/-- Binomial bookkeeping for second-order Leibniz bounds. -/
theorem choose_sum_bound {n : ℕ} (hn : n ≤ 2) (a b : ℕ → ℝ) (A B : ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (ha : ∀ i ≤ n, a i ≤ A) (hb : ∀ i ≤ n, b i ≤ B) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ 4 * A * B := by
  have hA : 0 ≤ A := (ha0 0).trans (ha 0 (Nat.zero_le _))
  have hB : 0 ≤ B := (hb0 0).trans (hb 0 (Nat.zero_le _))
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        apply mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi') (by positivity))
          (hb (n - i) (Nat.sub_le n i)) (hb0 _) (by positivity)
    _ = (2 : ℝ) ^ n * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        have := Nat.sum_range_choose n
        exact_mod_cast this
    _ ≤ 4 * A * B := by
        have : (2 : ℝ) ^ n ≤ 4 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
            _ = 4 := by norm_num
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hA) hB

theorem mul_iter_bound {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : ℝ)
    {A B : ℝ} (hA : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i f u‖ ≤ A)
    (hB : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g u‖ ≤ B) :
    ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (fun y => f y * g y) u‖ ≤ 4 * A * B := by
  intro n hn
  refine (norm_iteratedFDeriv_mul_le hf hg u (by exact_mod_cast le_top)).trans ?_
  exact choose_sum_bound hn (fun i => ‖iteratedFDeriv ℝ i f u‖)
    (fun i => ‖iteratedFDeriv ℝ i g u‖) A B (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun i hi => hA i (hi.trans hn)) (fun i hi => hB i (hi.trans hn))

/-- Iterated derivatives vanish off a closed interval containing the support. -/
theorem iteratedFDeriv_eq_zero_of_notMem {g : ℝ → ℂ}
    (hsupp : Function.support g ⊆ Set.Icc (-2) 2) (i : ℕ) {u : ℝ} (hu : u ∉ Set.Icc (-2 : ℝ) 2) :
    iteratedFDeriv ℝ i g u = 0 := by
  have hts : tsupport g ⊆ Set.Icc (-2) 2 := closure_minimal hsupp isClosed_Icc
  by_contra hne
  exact hu (hts (support_iteratedFDeriv_subset i (Function.mem_support.mpr hne)))

theorem iteratedDeriv_eq_zero_of_notMem {g : ℝ → ℂ}
    (hsupp : Function.support g ⊆ Set.Icc (-2) 2) (i : ℕ) {u : ℝ} (hu : u ∉ Set.Icc (-2 : ℝ) 2) :
    iteratedDeriv i g u = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedFDeriv_eq_zero_of_notMem hsupp i hu, norm_zero]

/-- The Fourier transform of a function supported in `[-2,2]` and bounded by `A`. -/
theorem norm_fourier_le_of_support {f : ℝ → ℂ} (hsupp : ∀ u ∉ Set.Icc (-2 : ℝ) 2, f u = 0)
    {A : ℝ} (hA : ∀ u, ‖f u‖ ≤ A) (η : ℝ) : ‖𝓕 f η‖ ≤ 4 * A := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-2 : ℝ) 2)
    (fun u hu => by simp [hsupp u hu])]
  have hfin : volume (Set.Icc (-2 : ℝ) 2) < ⊤ := by simp [Real.volume_Icc]
  refine (norm_setIntegral_le_of_norm_le_const hfin (C := A) (fun u _ => ?_)).trans ?_
  · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hA u
  · have : volume.real (Set.Icc (-2 : ℝ) 2) = 4 := by
      simp [Measure.real, Real.volume_Icc]; norm_num
    rw [this]; linarith

/-- Two integrations by parts: decay of the Fourier transform of a compactly supported `C²`
function, quantified by sup bounds of its derivatives of order at most two. -/
theorem fourier_decay_of_compact {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆ Set.Icc (-2) 2) {A : ℝ}
    (hA : ∀ i ≤ 2, ∀ u, ‖iteratedFDeriv ℝ i g u‖ ≤ A) (η : ℝ) :
    (1 + (2 * Real.pi * η) ^ 2) * ‖𝓕 g η‖ ≤ 8 * A := by
  have hzero : ∀ n : ℕ, ∀ u ∉ Set.Icc (-2 : ℝ) 2, iteratedDeriv n g u = 0 :=
    fun n u hu => iteratedDeriv_eq_zero_of_notMem hsupp n hu
  have hbd : ∀ n ≤ 2, ∀ u, ‖iteratedDeriv n g u‖ ≤ A := by
    intro n hn u
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hA n hn u
  have hint : ∀ n : ℕ, Integrable (iteratedDeriv n g) := by
    intro n
    apply Continuous.integrable_of_hasCompactSupport
    · exact hg.continuous_iteratedDeriv n (by exact_mod_cast le_top)
    · apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      intro u hu
      by_contra hnot
      exact hu (hzero n u hnot)
  have h0 : ‖𝓕 g η‖ ≤ 4 * A := by
    have := norm_fourier_le_of_support (f := iteratedDeriv 0 g) (hzero 0) (hbd 0 (by norm_num)) η
    simpa using this
  have h2 : ‖𝓕 (iteratedDeriv 2 g) η‖ ≤ 4 * A :=
    norm_fourier_le_of_support (hzero 2) (hbd 2 le_rfl) η
  have hF := Real.fourier_iteratedDeriv (f := g) (N := 2) (n := 2) (hg.of_le (by exact_mod_cast le_top))
    (fun n _ => hint n) le_rfl
  rw [hF] at h2
  have hnorm : ‖(2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ 2 • 𝓕 g η‖ =
      (2 * Real.pi * η) ^ 2 * ‖𝓕 g η‖ := by
    rw [norm_smul, norm_pow]
    congr 1
    have : ‖2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)‖ = |2 * Real.pi * η| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      simp
    rw [this, sq_abs]
  simp only at h2
  rw [hnorm] at h2
  nlinarith

/-- The compact amplitude product whose `u`-Fourier transform is the Mellin kernel. -/
def gfun (c c' u : ℝ) : ℂ := logCompactWeight u * (amp c u * (starRingEnd ℂ) (amp c' u))

theorem conj_amp_eq (c : ℝ) :
    (fun u => (starRingEnd ℂ) (amp c u)) = (Complex.conjLIE : ℂ → ℂ) ∘ amp c := by
  funext u; simp

theorem conj_amp_contDiff (c : ℝ) : ContDiff ℝ ∞ (fun u => (starRingEnd ℂ) (amp c u)) := by
  rw [conj_amp_eq]
  exact Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp (amp_contDiff c)

theorem gfun_contDiff (c c' : ℝ) : ContDiff ℝ ∞ (gfun c c') :=
  logCompactWeight_contDiff.mul ((amp_contDiff c).mul (conj_amp_contDiff c'))

theorem gfun_support (c c' : ℝ) : Function.support (gfun c c') ⊆ Set.Icc (-2) 2 := by
  intro u hu
  apply logCompactWeight_support_subset
  intro hz
  apply hu
  simp [gfun, hz]

theorem gfun_iter_bound (N : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ c c' : ℝ, ∀ i ≤ 2, ∀ u : ℝ,
    ‖iteratedFDeriv ℝ i (gfun c c') u‖ ≤ A / ((1 + |c|) ^ N * (1 + |c'|) ^ N) := by
  obtain ⟨B, hB, hamp⟩ := amp_iter_bound_le_two N
  let W : ℝ := SchwartzMap.seminorm ℝ 0 0 logCompactWeightSchwartz +
    SchwartzMap.seminorm ℝ 0 1 logCompactWeightSchwartz +
    SchwartzMap.seminorm ℝ 0 2 logCompactWeightSchwartz
  have hW0 : 0 ≤ W := by positivity
  refine ⟨16 * (W + 1) * B ^ 2, by positivity, ?_⟩
  intro c c' i hi u
  have hpc : 0 < (1 + |c|) ^ N := by positivity
  have hpc' : 0 < (1 + |c'|) ^ N := by positivity
  by_cases hu : u ∈ Set.Icc (-2 : ℝ) 2
  · have hu2 : u ≤ 2 := hu.2
    have hw : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k logCompactWeight u‖ ≤ W := by
      intro k hk
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (logCompactWeight_deriv_bound k u).trans ?_
      have h0 := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) logCompactWeightSchwartz
      have h1 := apply_nonneg (SchwartzMap.seminorm ℝ 0 1) logCompactWeightSchwartz
      have h2 := apply_nonneg (SchwartzMap.seminorm ℝ 0 2) logCompactWeightSchwartz
      interval_cases k <;> simp only [W] <;> linarith
    have hconj : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun u => (starRingEnd ℂ) (amp c' u)) u‖ ≤
        B / (1 + |c'|) ^ N := by
      intro k hk
      rw [conj_amp_eq, Complex.conjLIE.norm_iteratedFDeriv_comp_left]
      exact hamp k hk c' u hu2
    have hprod := mul_iter_bound (amp_contDiff c) (conj_amp_contDiff c') u
      (fun k hk => hamp k hk c u hu2) hconj
    have hall := mul_iter_bound logCompactWeight_contDiff
      ((amp_contDiff c).mul (conj_amp_contDiff c')) u hw hprod i hi
    refine hall.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hexp : 4 * W * (4 * (B / (1 + |c|) ^ N) * (B / (1 + |c'|) ^ N)) *
        ((1 + |c|) ^ N * (1 + |c'|) ^ N) = 16 * W * B ^ 2 := by
      field_simp
      ring
    rw [hexp]
    nlinarith [sq_nonneg B]
  · rw [iteratedFDeriv_eq_zero_of_notMem (gfun_support c c') i hu, norm_zero]
    positivity

end Erdos821.P5Energy

end
end

-- Source module Erdos821.P5Energy.Mellin
section
/-! The Mellin kernel `M(t,t')`, its decay, and the Schur bound for the weighted
`u`-energy of the log-coordinate amplitude transform. -/

noncomputable section
open scoped BigOperators ContDiff FourierTransform
open MeasureTheory

namespace Erdos821.P5Energy
open Blueprint.Analytic

/-- `e^{i x}`. -/
def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp_ofReal_mul_I]

theorem continuous_phase : Continuous phase := by
  unfold phase; fun_prop

/-- The amplitude with its oscillation, in log coordinates. -/
def ampE (h t u : ℝ) : ℂ := amp (h * t / (2 * Real.pi)) u * phase (-(t * u))

/-- Polynomial decay weight. -/
def omega (h : ℝ) (N : ℕ) (t : ℝ) : ℝ := ((1 + |h * t|) ^ N)⁻¹

/-- Schur kernel. -/
def kern (ξ : ℝ) : ℝ := (1 + ξ ^ 2)⁻¹

theorem omega_nonneg (h : ℝ) (N : ℕ) (t : ℝ) : 0 ≤ omega h N t := by
  unfold omega; positivity

theorem omega_le_one (h : ℝ) (N : ℕ) (t : ℝ) : omega h N t ≤ 1 := by
  unfold omega
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by linarith [abs_nonneg (h * t)])

theorem continuous_omega (h : ℝ) (N : ℕ) : Continuous (omega h N) := by
  unfold omega
  apply Continuous.inv₀ (by fun_prop)
  intro t; positivity

theorem integrable_omega {h : ℝ} (hh : h ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    Integrable (omega h N) := by
  have hint : Integrable (fun t : ℝ => (1 + (h * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' hh
  refine hint.mono' (continuous_omega h N).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (omega_nonneg h N t)]
  unfold omega
  apply inv_anti₀ (by positivity)
  have h1 : 1 ≤ 1 + |h * t| := by linarith [abs_nonneg (h * t)]
  calc 1 + (h * t) ^ 2 ≤ (1 + |h * t|) ^ 2 := by
        nlinarith [sq_abs (h * t), abs_nonneg (h * t)]
    _ ≤ (1 + |h * t|) ^ N := pow_le_pow_right₀ h1 hN

theorem kern_nonneg (ξ : ℝ) : 0 ≤ kern ξ := by unfold kern; positivity

theorem continuous_kern : Continuous kern := by
  unfold kern
  apply Continuous.inv₀ (by fun_prop)
  intro t; positivity

theorem integrable_kern : Integrable kern := integrable_inv_one_add_sq

theorem integral_kern_sub (t : ℝ) : ∫ t' : ℝ, kern (t - t') = Real.pi := by
  rw [integral_sub_left_eq_self (fun x => kern x) volume t]
  exact integral_univ_inv_one_add_sq

/-- The Mellin kernel. -/
def Mker (h t t' : ℝ) : ℂ :=
  ∫ u : ℝ, logCompactWeight u * (ampE h t u * (starRingEnd ℂ) (ampE h t' u))

theorem Mker_eq_fourier (h t t' : ℝ) :
    Mker h t t' = 𝓕 (gfun (h * t / (2 * Real.pi)) (h * t' / (2 * Real.pi)))
      ((t - t') / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Mker]
  congr 1
  funext u
  have he : phase (-(t * u)) * (starRingEnd ℂ) (phase (-(t' * u))) =
      Complex.exp (((-2 * Real.pi * u * ((t - t') / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) := by
    unfold phase
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring
  rw [smul_eq_mul, ← he]
  unfold ampE gfun
  rw [map_mul]
  ring

theorem Mker_bound (N : ℕ) : ∃ Cm : ℝ, 0 < Cm ∧ ∀ h t t' : ℝ,
    ‖Mker h t t'‖ ≤ Cm * (omega h N t * omega h N t') * kern (t - t') := by
  obtain ⟨A, hA, hg⟩ := gfun_iter_bound N
  refine ⟨8 * A * (2 * Real.pi) ^ N * (2 * Real.pi) ^ N, by positivity, ?_⟩
  intro h t t'
  set c := h * t / (2 * Real.pi) with hc
  set c' := h * t' / (2 * Real.pi) with hc'
  have hpc : 0 < (1 + |c|) ^ N := by positivity
  have hpc' : 0 < (1 + |c'|) ^ N := by positivity
  have hdec := fourier_decay_of_compact (gfun_contDiff c c') (gfun_support c c')
    (A := A / ((1 + |c|) ^ N * (1 + |c'|) ^ N)) (fun i hi u => hg c c' i hi u)
    ((t - t') / (2 * Real.pi))
  have h2pi : 2 * Real.pi * ((t - t') / (2 * Real.pi)) = t - t' := by
    field_simp
  rw [h2pi, ← Mker_eq_fourier] at hdec
  -- compare the scales `c` and `h t`
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hscale : ∀ x : ℝ, (1 + |h * x|) ^ N ≤
      (2 * Real.pi) ^ N * (1 + |h * x / (2 * Real.pi)|) ^ N := by
    intro x
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : |h * x| = 2 * Real.pi * |h * x / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      field_simp
    rw [this]
    nlinarith [abs_nonneg (h * x / (2 * Real.pi))]
  have hw : ∀ x : ℝ, ((1 + |h * x / (2 * Real.pi)|) ^ N)⁻¹ ≤
      (2 * Real.pi) ^ N * omega h N x := by
    intro x
    unfold omega
    have hp1 : 0 < (1 + |h * x|) ^ N := by positivity
    have hp2 : 0 < (1 + |h * x / (2 * Real.pi)|) ^ N := by positivity
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hp2, div_mul_eq_mul_div, le_div_iff₀ hp1]
    linarith [hscale x]
  have hk : 0 < 1 + (t - t') ^ 2 := by positivity
  have hM : ‖Mker h t t'‖ ≤ 8 * (A / ((1 + |c|) ^ N * (1 + |c'|) ^ N)) * kern (t - t') := by
    unfold kern
    rw [← div_eq_mul_inv, le_div_iff₀ hk]
    linarith
  refine hM.trans ?_
  have hwc := hw t
  have hwc' := hw t'
  rw [← hc] at hwc
  rw [← hc'] at hwc'
  have hprod : A / ((1 + |c|) ^ N * (1 + |c'|) ^ N) ≤
      A * ((2 * Real.pi) ^ N * omega h N t) * ((2 * Real.pi) ^ N * omega h N t') := by
    rw [div_eq_mul_inv, mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hwc hwc' (by positivity) (mul_nonneg (by positivity) (omega_nonneg _ _ _))) hA.le
  have hk0 := kern_nonneg (t - t')
  calc 8 * (A / ((1 + |c|) ^ N * (1 + |c'|) ^ N)) * kern (t - t') ≤
      8 * (A * ((2 * Real.pi) ^ N * omega h N t) * ((2 * Real.pi) ^ N * omega h N t')) *
        kern (t - t') := by gcongr
    _ = _ := by ring

end Erdos821.P5Energy

end
end
