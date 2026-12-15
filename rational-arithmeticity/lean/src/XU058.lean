module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU024
public import XU047
public import XU048
public import XU050
public import XU052
public import XU055
public import XU057
public import XUCommon

@[expose] public section

-- Source module Erdos821.S2Contr.Contraction
section
open Filter
open Erdos821.Blueprint.Graph

noncomputable section

namespace Erdos821.S2Contr

theorem normBound_mono {α : Type*} {mass : α → ℝ} {K : α → α → ℂ}
    {C D : ℝ} (hCD : C ≤ D) (hK : NormBound mass K C) :
    NormBound mass K D := by
  intro s t f g
  calc
    _ ≤ C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) := hK s t f g
    _ ≤ D * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_right hCD
        exact Real.sqrt_nonneg _
      · exact Real.sqrt_nonneg _

private theorem choose_lower_linear (ell : ℕ) (hell : 0 < ell) (J : ℕ) :
    J + 1 ≤ Nat.choose (J + ell) ell := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hrec : Nat.choose (J + 1 + ell) ell =
        Nat.choose (J + ell) (ell - 1) + Nat.choose (J + ell) ell := by
      calc
        Nat.choose (J + 1 + ell) ell =
            Nat.choose (J + ell).succ (ell - 1).succ := by
              congr 2 <;> omega
        _ = Nat.choose (J + ell) (ell - 1) +
            Nat.choose (J + ell) (ell - 1).succ := Nat.choose_succ_succ _ _
        _ = _ := by rw [show (ell - 1).succ = ell by omega]
    have hpos : 0 < Nat.choose (J + ell) (ell - 1) :=
      Nat.choose_pos (by omega)
    rw [hrec]
    omega

private theorem log_choose_tendsto (ell : ℕ) (hell : 0 < ell) :
    Tendsto (fun J : ℕ => Real.log (Nat.choose (J + ell) ell : ℝ)) atTop atTop := by
  have hsucc : Tendsto (fun J : ℕ => J + 1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with J hJ
    omega
  have hcast : Tendsto (fun J : ℕ => ((J + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsucc
  apply Filter.tendsto_atTop_mono ?_ (Real.tendsto_log_atTop.comp hcast)
  intro J
  change Real.log ((J + 1 : ℕ) : ℝ) ≤
    Real.log (Nat.choose (J + ell) ell : ℝ)
  apply Real.log_le_log
  · positivity
  · exact_mod_cast choose_lower_linear ell hell J

private theorem omission_power_lower (F : FixedData) (P : PrimeGroups)
    (J : ℕ) (x : ℝ) (hL : 0 < L x)
    (hsmall : F.c₀ * T x ≤ (P.smallGroups.card : ℝ)) :
    (L x) ^ (F.c₀ * Real.log (Nat.choose (J + F.ell) F.ell : ℝ)) ≤
      (omissionNumber F P J : ℝ) := by
  let c : ℕ := Nat.choose (J + F.ell) F.ell
  have hcposN : 0 < c := by
    dsimp [c]
    exact Nat.choose_pos (by omega)
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast hcposN
  have hcOne : 1 ≤ (c : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hcposN)
  have hOpos : 0 < (omissionNumber F P J : ℝ) := by
    unfold omissionNumber
    positivity
  have hlogc : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hcOne
  have hlogO : Real.log (omissionNumber F P J : ℝ) =
      (P.smallGroups.card : ℝ) * Real.log (c : ℝ) := by
    simp [omissionNumber, c, Nat.cast_pow, Real.log_pow]
  have hlog : Real.log (L x) * (F.c₀ * Real.log (c : ℝ)) ≤
      Real.log (omissionNumber F P J : ℝ) := by
    rw [show Real.log (L x) = T x by rfl, hlogO]
    have hmul := mul_le_mul_of_nonneg_right hsmall hlogc
    calc
      T x * (F.c₀ * Real.log (c : ℝ)) =
          (F.c₀ * T x) * Real.log (c : ℝ) := by ring
      _ ≤ (P.smallGroups.card : ℝ) * Real.log (c : ℝ) := hmul
  rw [Real.rpow_def_of_pos hL]
  calc
    Real.exp (Real.log (L x) * (F.c₀ * Real.log (c : ℝ))) ≤
        Real.exp (Real.log (omissionNumber F P J : ℝ)) :=
      Real.exp_le_exp.mpr hlog
    _ = (omissionNumber F P J : ℝ) := Real.exp_log hOpos

private theorem rpow_mono_exp {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hxpos]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hab (Real.log_nonneg hx)

private theorem gap_two_bound (x G : ℝ) (hx : 4 ≤ x) :
    4 * x ^ (-G - 2) ≤ (1 / 2 : ℝ) * x ^ (-G) := by
  have hxpos : 0 < x := by linarith
  have hx2 : 8 ≤ x ^ (2 : ℕ) := by nlinarith [sq_nonneg (x - 4)]
  have hfrac : 4 / x ^ (2 : ℕ) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < x ^ (2 : ℕ))).2
    nlinarith
  have hpow2 : x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hxpos.le]
    exact congrArg (fun z : ℝ => z⁻¹) (Real.rpow_natCast x 2)
  have hadd : x ^ (-G - 2) = x ^ (-G) * x ^ (-2 : ℝ) := by
    rw [show -G - 2 = -G + (-2) by ring, Real.rpow_add hxpos]
  calc
    4 * x ^ (-G - 2) = (4 / x ^ (2 : ℕ)) * x ^ (-G) := by
      rw [hadd, hpow2]
      ring
    _ ≤ (1 / 2 : ℝ) * x ^ (-G) :=
      mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hxpos.le _)

private theorem gap_four_bound (x G : ℝ) (hx : 4 ≤ x) :
    2 * x ^ (-G - 4) ≤ (1 / 2 : ℝ) * x ^ (-G) := by
  have hxpos : 0 < x := by linarith
  have hx2 : 8 ≤ x ^ (2 : ℕ) := by nlinarith [sq_nonneg (x - 4)]
  have hx4 : 4 ≤ x ^ (4 : ℕ) := by
    nlinarith [sq_nonneg (x ^ (2 : ℕ) - 4)]
  have hfrac : 2 / x ^ (4 : ℕ) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < x ^ (4 : ℕ))).2
    nlinarith
  have hpow4 : x ^ (-4 : ℝ) = (x ^ (4 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hxpos.le]
    exact congrArg (fun z : ℝ => z⁻¹) (Real.rpow_natCast x 4)
  have hadd : x ^ (-G - 4) = x ^ (-G) * x ^ (-4 : ℝ) := by
    rw [show -G - 4 = -G + (-4) by ring, Real.rpow_add hxpos]
  calc
    2 * x ^ (-G - 4) = (2 / x ^ (4 : ℕ)) * x ^ (-G) := by
      rw [hadd, hpow4]
      ring
    _ ≤ (1 / 2 : ℝ) * x ^ (-G) :=
      mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hxpos.le _)

private theorem rare_decay_bound (F : FixedData) (P : PrimeGroups) (J : ℕ)
    (Ca G : ℝ) (x : ℝ) (hL : 4 ≤ L x)
    (hsmall : F.c₀ * T x ≤ (P.smallGroups.card : ℝ))
    (hgain : Ca + G + 3 < (F.c₀ / 2) *
      Real.log (Nat.choose (J + F.ell) F.ell : ℝ)) :
    2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J) ≤
      (1 / 2 : ℝ) * (L x) ^ (-G) := by
  let c : ℝ := Nat.choose (J + F.ell) F.ell
  let d : ℝ := (F.c₀ / 2) * Real.log c
  have hLpos : 0 < L x := by linarith
  have hcut : (memoryCutoff x : ℝ) ≤ 2 * (L x) ^ (2 : ℕ) := by
    have hceil : (memoryCutoff x : ℝ) < (L x) ^ (2 : ℕ) + 1 := by
      simpa only [memoryCutoff] using
        (Nat.ceil_lt_add_one (sq_nonneg (L x)))
    have hLsq : 1 ≤ (L x) ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (L x - 4)]
    linarith
  have hO : (L x) ^ (F.c₀ * Real.log c) ≤ (omissionNumber F P J : ℝ) := by
    simpa [c] using omission_power_lower F P J x hLpos hsmall
  have hE : (L x) ^ d ≤ Real.sqrt (omissionNumber F P J : ℝ) := by
    have hs := Real.sqrt_le_sqrt hO
    have hsEq : Real.sqrt ((L x) ^ (F.c₀ * Real.log c)) = (L x) ^ d := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
      congr 1
      dsimp [d]
      ring
    rw [← hsEq]
    exact hs
  have hdiv : (memoryCutoff x : ℝ) / (omissionNumber F P J : ℝ) ≤
      (2 * (L x) ^ (2 : ℕ)) / (L x) ^ (F.c₀ * Real.log c) := by
    exact div_le_div₀ (by positivity) hcut
      (Real.rpow_pos_of_pos hLpos _) hO
  have hsqrtCut : Real.sqrt (2 * (L x) ^ (2 : ℕ)) =
      Real.sqrt 2 * L x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs,
      abs_of_pos hLpos]
  have hsqrtO : Real.sqrt ((L x) ^ (F.c₀ * Real.log c)) = (L x) ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
    congr 1
    dsimp [d]
    ring
  have hsqrtDiv : Real.sqrt ((2 * (L x) ^ (2 : ℕ)) /
      (L x) ^ (F.c₀ * Real.log c)) =
      Real.sqrt 2 * L x / (L x) ^ d := by
    rw [Real.sqrt_div (by positivity), hsqrtCut, hsqrtO]
  have hratio : Real.sqrt ((memoryCutoff x : ℝ) /
      (omissionNumber F P J : ℝ)) ≤ Real.sqrt 2 * L x / (L x) ^ d := by
    calc
      _ ≤ Real.sqrt ((2 * (L x) ^ (2 : ℕ)) /
          (L x) ^ (F.c₀ * Real.log c)) := Real.sqrt_le_sqrt hdiv
      _ = _ := hsqrtDiv
  have hcombine : (L x) ^ Ca * (Real.sqrt 2 * L x / (L x) ^ d) =
      Real.sqrt 2 * (L x) ^ (Ca + 1 - d) := by
    calc
      _ = Real.sqrt 2 * ((L x) ^ Ca * (L x) ^ (1 : ℝ)) / (L x) ^ d := by
        rw [Real.rpow_one]
        ring
      _ = Real.sqrt 2 * (L x) ^ (Ca + 1) / (L x) ^ d := by
        rw [← Real.rpow_add hLpos]
      _ = _ := by rw [Real.rpow_sub hLpos]; ring
  have hExp : Ca + 1 - d ≤ -G - 2 := by
    dsimp [d] at hgain ⊢
    linarith
  have hpow : (L x) ^ (Ca + 1 - d) ≤ (L x) ^ (-G - 2) :=
    rpow_mono_exp (by linarith) hExp
  have hs2 : 2 * Real.sqrt 2 ≤ (4 : ℝ) := by
    have hs : Real.sqrt 2 ≤ 2 := by
      calc
        Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by norm_num
    nlinarith
  calc
    2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) /
        omissionNumber F P J)
        ≤ 2 * (L x) ^ Ca * (Real.sqrt 2 * L x / (L x) ^ d) := by
          exact mul_le_mul_of_nonneg_left hratio
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
    _ = 2 * Real.sqrt 2 * (L x) ^ (Ca + 1 - d) := by
      calc
        _ = 2 * ((L x) ^ Ca * (Real.sqrt 2 * L x / (L x) ^ d)) := by ring
        _ = 2 * (Real.sqrt 2 * (L x) ^ (Ca + 1 - d)) :=
          congrArg (fun z : ℝ => 2 * z) hcombine
        _ = _ := by ring
    _ ≤ 4 * (L x) ^ (-G - 2) := by
      calc
        _ ≤ 4 * (L x) ^ (Ca + 1 - d) :=
          mul_le_mul_of_nonneg_right hs2 (Real.rpow_nonneg hLpos.le _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ _ := gap_two_bound (L x) G hL

private theorem clean_decay_bound (G Eid Cs x : ℝ) (hL : 4 ≤ x)
    (hEid : G + Cs + 4 ≤ Eid) :
    2 * x ^ (-Eid + Cs) ≤ (1 / 2 : ℝ) * x ^ (-G) := by
  have hExp : -Eid + Cs ≤ -G - 4 := by linarith
  calc
    2 * x ^ (-Eid + Cs) ≤ 2 * x ^ (-G - 4) := by
      exact mul_le_mul_of_nonneg_left
        (rpow_mono_exp (by linarith) hExp) (by norm_num)
    _ ≤ _ := gap_four_bound x G hL

theorem WholeEdgeContractionTask_proof (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.WholeEdgeContractionTask F r := by
  intro hRare hClean G hG
  obtain ⟨Cs, hCleanBound⟩ := hClean
  let Eid : ℝ := max 1 (G + Cs + 4)
  have hEid : 0 < Eid := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hEidLower : G + Cs + 4 ≤ Eid := le_max_right _ _
  refine ⟨Eid, hEid, ?_⟩
  intro m C₁
  obtain ⟨Ca, hRareBound⟩ := hRare m C₁
  have hChoose := log_choose_tendsto F.ell
    (lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ)) F.ell_pos)
  let Jgain : ℝ := (2 / F.c₀) * (Ca + G + 4)
  have hJEventually : ∀ᶠ J : ℕ in atTop,
      Jgain ≤ Real.log (Nat.choose (J + F.ell) F.ell : ℝ) :=
    Filter.tendsto_atTop.1 hChoose Jgain
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.1 hJEventually
  have hScaleEventually : ∀ᶠ x : ℝ in atTop, 4 ≤ L x := by
    simpa [L] using (Filter.tendsto_atTop.1 Real.tendsto_log_atTop (4 : ℝ))
  obtain ⟨xScale, hScale⟩ := Filter.eventually_atTop.1 hScaleEventually
  refine ⟨J₀, ?_⟩
  intro J hJ C₂
  obtain ⟨xRare, hRareX⟩ := hRareBound J C₂
  obtain ⟨xClean, hCleanX⟩ := hCleanBound m C₁ J C₂ Eid hEid
  refine ⟨max xScale (max xRare xClean), ?_⟩
  intro x hx P hP A hA hk hk' hIdeal theta i
  have hxScale : 4 ≤ L x := hScale x (le_trans (le_max_left _ _) hx)
  have hsmall : F.c₀ * T x ≤ (P.smallGroups.card : ℝ) := hP.1
  have hJgain : Ca + G + 3 < (F.c₀ / 2) *
      Real.log (Nat.choose (J + F.ell) F.ell : ℝ) := by
    have h := hJ₀ J hJ
    have hc₀ : 0 < F.c₀ := F.c₀_pos
    have hscaled : Ca + G + 4 ≤ (F.c₀ / 2) *
        Real.log (Nat.choose (J + F.ell) F.ell : ℝ) := by
      calc
        _ = (F.c₀ / 2) * Jgain := by
          dsimp [Jgain]
          field_simp [ne_of_gt hc₀] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    linarith
  have hxRare : xRare ≤ x := by
    apply le_trans _ hx
    exact le_trans (le_max_left xRare xClean)
      (le_max_right xScale (max xRare xClean))
  have hxClean : xClean ≤ x := by
    apply le_trans _ hx
    exact le_trans (le_max_right xRare xClean)
      (le_max_right xScale (max xRare xClean))
  have hRareAt := hRareX x hxRare P hP A hA hk hk' theta i
    (fun _ _ _ => (1 : ℂ)) (by intro s t c; simp)
  have hCleanAt := hCleanX x hxClean P hP A hA hk hk' hIdeal theta i
  have hrareConst := rare_decay_bound F P J Ca G x hxScale hsmall hJgain
  have hcleanConst := clean_decay_bound G Eid Cs (L x) hxScale hEidLower
  let keep : P.MemoryState (J + F.ell) → Prop :=
    fun s => P.memorySize s ≤ memoryCutoff x
  let Kclean : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ :=
    projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A (N x) r.rho theta i .clean
      (fun _ _ _ => 1))
  let Kdirty : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ :=
    projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A (N x) r.rho theta i .dirty
      (fun _ _ _ => 1))
  let Kall : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ :=
    projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A (N x) r.rho theta i .all
      (fun _ _ _ => 1))
  have hKernel : Kall = fun s t => Kclean s t + Kdirty s t := by
    funext s t
    simp only [Kall, Kclean, Kdirty]
    have hAll := Erdos821.S2Core.memoryEdgeKernel_all A (N x) r.rho theta i
      (fun _ _ _ => (1 : ℂ)) s t
    by_cases hkeep : keep s ∧ keep t
    · simp only [projectKernel, if_pos hkeep]
      exact hAll
    · simp [projectKernel, hkeep]
  have hCleanNorm : NormBound (P.memoryMass F J (N x)) Kclean
      (2 * (L x) ^ (-Eid + Cs)) := by
    simpa only [Kclean] using hCleanAt
  have hDirtyNorm : NormBound (P.memoryMass F J (N x)) Kdirty
      (2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J)) := by
    simpa only [Kdirty] using hRareAt
  have hSumNorm := Erdos821.S2Core.normBound_add (P.memoryMass F J (N x)) Kclean Kdirty
    (2 * (L x) ^ (-Eid + Cs))
    (2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J))
    hCleanNorm hDirtyNorm
  have hconst : 2 * (L x) ^ (-Eid + Cs) +
      2 * (L x) ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J) ≤
        (L x) ^ (-G) := by
    linarith
  have hTargetNorm := normBound_mono hconst hSumNorm
  change NormBound (P.memoryMass F J (N x)) Kall ((L x) ^ (-G))
  rw [hKernel]
  exact hTargetNorm

example (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.WholeEdgeContractionTask F r :=
  Erdos821.S2Contr.WholeEdgeContractionTask_proof F r


end Erdos821.S2Contr

end
end

-- Source module Erdos821.S2Gpar.GhostAnalyticParameters
section
noncomputable section
open Filter
open scoped BigOperators

namespace Erdos821.S2Gpar

open Erdos821.Blueprint.Graph

theorem eventually_N_plus_one_le_half_exp (F : FixedData) :
    ∀ᶠ x : ℝ in atTop,
      (N x : ℝ) + 1 ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := by
  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
  have hscale₀ := Erdos821.S34Core.eventually_power_le_label_scale
    1 F.c (1 / 10) hc (by norm_num : (0 : ℝ) < 1 / 10)
  have hscale : ∀ᶠ x : ℝ in atTop,
      (L x) ^ (1 : ℝ) ≤ (1 / 10) * Real.exp ((L x) ^ F.c) := by
    filter_upwards [hscale₀] with x hx
    simpa [Erdos821.Blueprint.Analytic.L, Erdos821.Blueprint.Graph.L] using hx
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hscale, hL.eventually_ge_atTop 1] with x hx hLx
  have hLpow : (L x) ^ (1 : ℝ) = L x := Real.rpow_one _
  have hscale' : L x ≤ (1 / 10) * Real.exp ((L x) ^ F.c) := by
    simpa only [hLpow] using hx
  have hpow₀ : (L x) ^ ((52 : ℝ) / 100) ≤ (L x) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hLx (by norm_num : (52 : ℝ) / 100 ≤ 1)
  have hpow : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by
    simpa only [Real.rpow_one] using hpow₀
  have hceil : (R x : ℝ) < (L x) ^ ((52 : ℝ) / 100) + 1 := by
    dsimp [R]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  have hR : (R x : ℝ) ≤ L x + 1 := by
    calc
      (R x : ℝ) ≤ (L x) ^ ((52 : ℝ) / 100) + 1 := hceil.le
      _ ≤ L x + 1 := by simpa [add_comm] using add_le_add_right hpow 1
  have hN : (N x : ℝ) + 1 ≤ 5 * L x := by
    dsimp [N]
    push_cast
    calc
      2 * (R x : ℝ) + 1 ≤ 2 * (L x + 1) + 1 := by
        gcongr
      _ ≤ 5 * L x := by nlinarith [hLx]
  calc
    (N x : ℝ) + 1 ≤ 5 * L x := hN
    _ ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := by
      calc
        5 * L x ≤ 5 * ((1 / 10) * Real.exp ((L x) ^ F.c)) :=
          mul_le_mul_of_nonneg_left hscale' (by norm_num)
        _ = (1 / 2) * Real.exp ((L x) ^ F.c) := by ring

theorem baselinePrime_ge_half_of_scale
    (F : FixedData) (x : ℝ) (p : ℕ)
    (_hL : 1 ≤ L x)
    (hN : (N x : ℝ) + 1 ≤ (1 / 2) * Real.exp ((L x) ^ F.c))
    (hp : Real.exp ((L x) ^ F.c) ≤ (p : ℝ))
    (hppos : 0 < (p : ℝ)) :
    1 / 2 ≤ baselinePrime F (N x) p := by
  have heta (i : Fin (N x + 1)) : eta F (N x) i ≤ 1 := by
    unfold eta
    have hv : 0 ≤ visitQ F.q (N x) i := by
      unfold visitQ
      split
      · exact Real.sqrt_nonneg _
      · exact F.q_pos.le
    linarith
  have hsum :
      (∑ i : Fin (N x + 1), eta F (N x) i) ≤ ((N x + 1 : ℕ) : ℝ) := by
    calc
      (∑ i : Fin (N x + 1), eta F (N x) i) ≤
          ∑ _i : Fin (N x + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => heta i)
      _ = ((N x + 1 : ℕ) : ℝ) := by simp
  have hN' : ((N x + 1 : ℕ) : ℝ) ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hN
  have hpHalf : ((N x + 1 : ℕ) : ℝ) ≤ (p : ℝ) / 2 := by
    calc
      ((N x + 1 : ℕ) : ℝ) ≤ Real.exp ((L x) ^ F.c) / 2 := by nlinarith [hN']
      _ ≤ (p : ℝ) / 2 := div_le_div_of_nonneg_right hp (by norm_num)
  have hinvprod : (p : ℝ)⁻¹ * ((N x + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hpHalf (inv_nonneg.mpr hppos.le)
    have heq : (p : ℝ)⁻¹ * ((p : ℝ) / 2) = 1 / 2 := by
      field_simp [ne_of_gt hppos]
    rw [heq] at hmul
    exact hmul
  have hprod :
      (p : ℝ)⁻¹ * (∑ i : Fin (N x + 1), eta F (N x) i) ≤ 1 / 2 := by
    calc
      _ ≤ (p : ℝ)⁻¹ * ((N x + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hppos.le)
      _ ≤ 1 / 2 := hinvprod
  unfold baselinePrime
  linarith

theorem GhostAnalyticParametersTask_proof :
    ∀ (F : FixedData) (r : MemoryParameters F),
      Erdos821.S2Core.GhostAnalyticParametersTask F r := by
  intro F r
  let Acoef : ℝ := 4 * max 1 F.vMax * r.v / r.rho
  let Cv : ℝ := Acoef * F.C₀
  have hmax : 0 < max 1 F.vMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv : 0 < r.v := lt_trans zero_lt_one r.v_gt
  have hAcoefPos : 0 < Acoef := by
    dsimp [Acoef]
    exact div_pos (mul_pos (mul_pos (by norm_num) hmax) hv) r.rho_pos
  have hAcoef : 0 ≤ Acoef := hAcoefPos.le
  have hCv : 0 ≤ Cv := by dsimp [Cv]; exact mul_nonneg hAcoef F.C₀_pos.le
  have hscale := eventually_N_plus_one_le_half_exp F
  have hgood : ∀ᶠ x : ℝ in atTop,
      Real.exp 1 ≤ x ∧ (N x : ℝ) + 1 ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := by
    filter_upwards [hscale, eventually_ge_atTop (Real.exp 1)] with x hxscale hxexp
    exact ⟨hxexp, hxscale⟩
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hgood
  refine ⟨Cv, hCv, x₀, ?_⟩
  intro x hx P hP
  rcases hx₀ x hx with ⟨hxexp, hN⟩
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hL : 1 ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos 1) hxexp
    simpa only [L, Real.log_exp] using hlog
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  rcases hP with ⟨_, _, _, hBigCount, hV, hPrime⟩
  have hVpos : ∀ g : P.Group, 0 < P.V g ∧ P.V g ≤ F.vMax := by
    intro g
    rcases hV g with ⟨hlo, hhi⟩
    exact ⟨lt_of_lt_of_le F.vMin_pos hlo, hhi⟩
  have hBaselineHalf : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      (1 / 2 : ℝ) ≤ baselinePrime F (N x) p.val := by
    intro g p
    have hrange := hPrime g.val p.val p.property
    rw [g.property] at hrange
    have hpLower : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) := hrange.1
    have hpPos : 0 < (p.val : ℝ) := by
      exact_mod_cast (P.prime g.val p.val p.property).pos
    exact baselinePrime_ge_half_of_scale F x p.val hL hN hpLower hpPos
  have hBaseline : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 < baselinePrime F (N x) p.val := by
    intro g p
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hBaselineHalf g p)
  refine ⟨hVpos, ?_, ?_, ?_⟩
  · exact hBaseline
  · intro g
    have hVg : 0 < P.V g.val := (hVpos g.val).1
    calc
      (∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p) ≤
          ∑ p : P.Prime g.val,
            2 * (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p _
        have hpPos : 0 < (p.val : ℝ) := by
          exact_mod_cast (P.prime g.val p.val p.property).pos
        have hbase := hBaselineHalf g p
        have hden : P.V g.val * (p.val : ℝ) * (1 / 2) ≤
            P.V g.val * (p.val : ℝ) * baselinePrime F (N x) p.val := by
          have hmul := mul_le_mul_of_nonneg_left hbase
            (mul_nonneg hVg.le hpPos.le)
          simpa [mul_assoc] using hmul
        have hminPos : 0 < P.V g.val * (p.val : ℝ) * (1 / 2) := by positivity
        have hmaxPos : 0 < P.V g.val * (p.val : ℝ) *
            baselinePrime F (N x) p.val := by positivity
        calc
          tiltedMu F P (N x) g.val p =
              (P.V g.val * (p.val : ℝ) * baselinePrime F (N x) p.val)⁻¹ := rfl
          _ ≤ (P.V g.val * (p.val : ℝ) * (1 / 2))⁻¹ :=
            (inv_le_inv₀ hmaxPos hminPos).mpr hden
          _ = 2 * (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
            field_simp [ne_of_gt hVg, ne_of_gt hpPos] <;> ring
      _ = 2 * (P.V g.val)⁻¹ *
          (∑ p : P.Prime g.val, (p.val : ℝ)⁻¹) := by
        rw [← Finset.mul_sum]
      _ = 2 := by
        have hVsum : (∑ p : P.Prime g.val, (p.val : ℝ)⁻¹) = P.V g.val := by
          change (∑ p ∈ (P.primes g.val).attach, (p.val : ℝ)⁻¹) =
            ∑ p ∈ P.primes g.val, (p : ℝ)⁻¹
          exact Finset.sum_attach (P.primes g.val) (fun p : ℕ => (p : ℝ)⁻¹)
        rw [hVsum]
        field_simp [ne_of_gt hVg]
  · calc
      (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card =
          Real.exp (Acoef * (P.bigGroups.card : ℝ)) := by
            dsimp [Acoef]
            rw [← Real.exp_nat_mul]
            congr 1 <;> ring
      _ ≤ Real.exp (Acoef * (F.C₀ * T x)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hBigCount hAcoef
      _ = (L x) ^ Cv := by
        rw [Real.rpow_def_of_pos hLpos]
        congr 1
        dsimp [Cv, Acoef, T, L]
        ring

example (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.GhostAnalyticParametersTask F r :=
  GhostAnalyticParametersTask_proof F r


end Erdos821.S2Gpar

end
end

-- Source module Erdos821.S2Tail.TailAbsorption
section
open Filter

namespace Erdos821.S2Tail

open Erdos821.Blueprint.Graph

/-- The graph scales satisfy the crude polynomial bounds needed for the tail. -/
theorem tail_scale_bounds : ∀ᶠ x : ℝ in atTop,
    1 ≤ L x ∧ 0 ≤ T x ∧ T x ≤ (L x) ^ ((1 : ℝ) / 10) ∧
      (N x : ℝ) * T x ≤ 4 * L x ∧
      ((N x + 1 : ℕ) : ℝ) * T x ≤ 5 * L x := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hsmall : (fun x : ℝ => Real.log (L x)) =o[atTop]
      fun x => (L x) ^ ((1 : ℝ) / 10) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)).comp_tendsto hL
  filter_upwards [hL.eventually_ge_atTop 1, hsmall.bound (by norm_num : (0 : ℝ) < 1)] with x hx hsmallx
  have hLpos : 0 < L x := by linarith
  have hLnonneg : 0 ≤ L x := hLpos.le
  have hTnonneg : 0 ≤ T x := Real.log_nonneg hx
  have hlogNonneg : 0 ≤ Real.log (L x) := Real.log_nonneg hx
  have hpowNonneg : 0 ≤ (L x) ^ ((1 : ℝ) / 10) := Real.rpow_nonneg hLnonneg _
  have hTle : T x ≤ (L x) ^ ((1 : ℝ) / 10) := by
    change ‖Real.log (L x)‖ ≤ 1 * ‖(L x) ^ ((1 : ℝ) / 10)‖ at hsmallx
    have habs : |Real.log (L x)| ≤ 1 * |(L x) ^ ((1 : ℝ) / 10)| := by
      simpa only [Real.norm_eq_abs] using hsmallx
    rw [abs_of_nonneg hlogNonneg, abs_of_nonneg hpowNonneg] at habs
    simpa [T] using habs
  let w : ℝ := (L x) ^ ((52 : ℝ) / 100)
  have hwge : 1 ≤ w := by
    dsimp [w]
    exact Real.one_le_rpow hx (by norm_num)
  have hceil : (R x : ℝ) < w + 1 := by
    dsimp [R, w]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hLnonneg _)
  have hN : (N x : ℝ) ≤ 4 * w := by
    calc
      (N x : ℝ) = 2 * (R x : ℝ) := by simp [N]
      _ ≤ 2 * (w + 1) := by nlinarith
      _ ≤ 4 * w := by nlinarith
  have hNplus : ((N x + 1 : ℕ) : ℝ) ≤ 5 * w := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith
  have hwpow : w * (L x) ^ ((1 : ℝ) / 10) ≤ L x := by
    have hadd : (52 : ℝ) / 100 + (1 : ℝ) / 10 ≤ 1 := by norm_num
    calc
      w * (L x) ^ ((1 : ℝ) / 10) = (L x) ^ ((52 : ℝ) / 100 + (1 : ℝ) / 10) := by
        dsimp [w]
        rw [← Real.rpow_add hLpos]
      _ ≤ (L x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hadd
      _ = L x := Real.rpow_one _
  have hwt : w * T x ≤ L x := by
    calc
      w * T x ≤ w * (L x) ^ ((1 : ℝ) / 10) := mul_le_mul_of_nonneg_left hTle (by positivity)
      _ ≤ L x := hwpow
  have hNT : (N x : ℝ) * T x ≤ 4 * L x := by
    calc
      (N x : ℝ) * T x ≤ (4 * w) * T x := mul_le_mul_of_nonneg_right hN hTnonneg
      _ = 4 * (w * T x) := by ring
      _ ≤ 4 * L x := mul_le_mul_of_nonneg_left hwt (by norm_num)
  have hNplusT : ((N x + 1 : ℕ) : ℝ) * T x ≤ 5 * L x := by
    calc
      ((N x + 1 : ℕ) : ℝ) * T x ≤ (5 * w) * T x := mul_le_mul_of_nonneg_right hNplus hTnonneg
      _ = 5 * (w * T x) := by ring
      _ ≤ 5 * L x := mul_le_mul_of_nonneg_left hwt (by norm_num)
  exact ⟨hx, hTnonneg, hTle, hNT, hNplusT⟩

theorem TailAbsorptionTask_proof : Erdos821.S2Core.TailAbsorptionTask := by
  intro Ccap Cpath E hCcap hCpath hE
  let D : ℝ := 4 * Ccap * Real.log 2 + 5 * Cpath + 4 * E
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDnonneg : 0 ≤ D := by
    dsimp [D]
    positivity
  have hDsmall : ∀ᶠ x : ℝ in atTop, D / Real.log 2 ≤ L x := by
    exact Real.tendsto_log_atTop.eventually_ge_atTop (D / Real.log 2)
  have hgood : ∀ᶠ x : ℝ in atTop, ∀ cap : ℕ,
      (cap : ℝ) ≤ Ccap * (N x : ℝ) * T x →
      (2 : ℝ) ^ ((cap : ℤ) - (memoryCutoff x : ℤ)) *
          (L x) ^ (Cpath * (N x + 1 : ℕ)) ≤
        (L x) ^ (-E * (N x : ℝ)) := by
    filter_upwards [tail_scale_bounds, hDsmall] with x hs hsD cap hcap
    rcases hs with ⟨hLone, hTnonneg, hTle, hNT, hNplusT⟩
    let n : ℝ := (N x : ℝ)
    let n1 : ℝ := ((N x + 1 : ℕ) : ℝ)
    let l : ℝ := L x
    let t : ℝ := T x
    have hnT : n * t ≤ 4 * l := by simpa [n, l, t] using hNT
    have hn1T : n1 * t ≤ 5 * l := by simpa [n1, l, t] using hNplusT
    have hcap' : (cap : ℝ) ≤ Ccap * n * t := by simpa [n, t] using hcap
    have hLpos : 0 < l := by dsimp [l]; linarith
    have hcut : l ^ (2 : ℕ) ≤ (memoryCutoff x : ℝ) := by
      dsimp [l, memoryCutoff]
      exact Nat.le_ceil _
    have hCcapLog : 0 ≤ Ccap * Real.log 2 := mul_nonneg hCcap.le hlog2.le
    have hE : 0 ≤ E := hE.le
    have htermCap : Ccap * n * t * Real.log 2 ≤ 4 * Ccap * Real.log 2 * l := by
      calc
        Ccap * n * t * Real.log 2 = (Ccap * Real.log 2) * (n * t) := by ring
        _ ≤ (Ccap * Real.log 2) * (4 * l) :=
          mul_le_mul_of_nonneg_left hnT hCcapLog
        _ = 4 * Ccap * Real.log 2 * l := by ring
    have htermPath : Cpath * n1 * t ≤ 5 * Cpath * l := by
      calc
        Cpath * n1 * t = Cpath * (n1 * t) := by ring
        _ ≤ Cpath * (5 * l) := mul_le_mul_of_nonneg_left hn1T hCpath
        _ = 5 * Cpath * l := by ring
    have htermE : E * n * t ≤ 4 * E * l := by
      calc
        E * n * t = E * (n * t) := by ring
        _ ≤ E * (4 * l) := mul_le_mul_of_nonneg_left hnT hE
        _ = 4 * E * l := by ring
    have hsum : Ccap * n * t * Real.log 2 + Cpath * n1 * t + E * n * t ≤ D * l := by
      dsimp [D]
      linarith [htermCap, htermPath, htermE]
    have hcapLog : (cap : ℝ) * Real.log 2 ≤ Ccap * n * t * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcap' hlog2.le
    have hcutLog : l ^ (2 : ℕ) * Real.log 2 ≤
        (memoryCutoff x : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcut hlog2.le
    have hDle : D ≤ Real.log 2 * l := by
      calc
        D ≤ l * Real.log 2 := (div_le_iff₀ hlog2).mp (by simpa [l] using hsD)
        _ = Real.log 2 * l := by ring
    have hDmul : D * l ≤ l ^ (2 : ℕ) * Real.log 2 := by
      calc
        D * l ≤ (Real.log 2 * l) * l := mul_le_mul_of_nonneg_right hDle hLpos.le
        _ = l ^ (2 : ℕ) * Real.log 2 := by ring
    have hExponent :
        (((cap : ℤ) - (memoryCutoff x : ℤ) : ℤ) : ℝ) * Real.log 2 +
          Cpath * n1 * t + E * n * t ≤ 0 := by
      have hcast : (((cap : ℤ) - (memoryCutoff x : ℤ) : ℤ) : ℝ) =
          (cap : ℝ) - (memoryCutoff x : ℝ) := by simp
      calc
        _ = ((cap : ℝ) - (memoryCutoff x : ℝ)) * Real.log 2 +
              Cpath * n1 * t + E * n * t := by rw [hcast]
        _ ≤ Ccap * n * t * Real.log 2 + Cpath * n1 * t + E * n * t -
              l ^ (2 : ℕ) * Real.log 2 := by nlinarith [hcapLog, hcutLog]
        _ ≤ D * l - l ^ (2 : ℕ) * Real.log 2 := by linarith [hsum]
        _ ≤ 0 := sub_nonpos.mpr hDmul
    have hBase : (2 : ℝ) ^ ((cap : ℤ) - (memoryCutoff x : ℤ)) =
        Real.exp (Real.log 2 *
          (((cap : ℤ) - (memoryCutoff x : ℤ) : ℤ) : ℝ)) := by
      rw [← Real.rpow_intCast (2 : ℝ) ((cap : ℤ) - (memoryCutoff x : ℤ))]
      exact Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _
    have hPowL (a : ℝ) : l ^ a = Real.exp (Real.log l * a) :=
      Real.rpow_def_of_pos hLpos a
    rw [hBase, hPowL, hPowL, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show Real.log l = t by rfl]
    dsimp [n, n1, t, l] at hExponent ⊢
    nlinarith [hExponent]
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hgood
  exact ⟨x₀, fun x hx cap hcap => hx₀ x hx cap hcap⟩


end Erdos821.S2Tail

end

-- Source module Erdos821.S2.ConcreteNorms
section
/-! Use all completed memory norm leaves while retaining the remaining proof inputs. -/

noncomputable section
namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem concrete_truncated_memory_estimate (F : FixedData) (r : MemoryParameters F)
    (hBoundary : EmptyBoundaryMassTask) (hRare : MemoryRareTask F r)
    (hHigh : HighRankMemoryTask F r) : UniformTruncatedMemoryEstimate F r :=
  RestoredMemoryNormTask_proof F r
    (Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r) hBoundary
    (MemoryEdgeAbsoluteTask_proof F r) hRare (MemoryCleanTask_proof F r)
    (Erdos821.S2Contr.WholeEdgeContractionTask_proof F r) LowRankMemoryTask_proof hHigh

theorem concrete_full_memory_estimate (F : FixedData) (r : MemoryParameters F)
    (hBoundary : EmptyBoundaryMassTask) (hRare : MemoryRareTask F r)
    (hHigh : HighRankMemoryTask F r) (hFull : FullMemoryNormTask F r) :
    UniformFullMemoryEstimate F r :=
  hFull (Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r) hBoundary
    (MemoryEdgeAbsoluteTask_proof F r) (concrete_truncated_memory_estimate F r hBoundary hRare hHigh)
    Erdos821.S2Tail.TailAbsorptionTask_proof


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.PhysicalPathTask
section
/-! The finite physical path expansion before CRT replaces the root residue. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

def closedPhysicalExpression {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (n : ℕ) (z : ℤ) : ℂ :=
  ∑ Q : ResiduePath A n,
    if Q.Valid ∧ Q.offset (Fin.last n) = 0 then
      (P.markMass (J + F.ell) : ℂ) * (∏ i : Fin n, Q.edgeCoefficient 0 i) *
        (P.pathFactor n (visitQ F.q n) Q.offset Q.active z : ℂ)
    else 0

def PhysicalPathExpansionTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m r : ℕ) (A : Model F P J m),
    0 < r → ∀ z : ℤ,
      A.rootMoment r z = (closedPhysicalExpression A (2 * r) z).re


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.ClosedPaths
section
/-! Finite root averaging preserves the relative CRT error term by term. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem finite_average_product {α β : Type*} [Fintype α] (s : Finset β)
    (d : ℝ) (c : α → ℂ) (f : β → α → ℝ) :
    (d : ℂ) * (∑ z ∈ s, ∑ a : α, c a * (f z a : ℂ)) =
      ∑ a : α, c a * ((d * ∑ z ∈ s, f z a : ℝ) : ℂ) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (n : ℕ)

def closedPathCoefficient (Q : ResiduePath A n) : ℂ :=
  if Q.Valid ∧ Q.offset (Fin.last n) = 0 then
    (P.markMass (J + F.ell) : ℂ) * ∏ i : Fin n, Q.edgeCoefficient 0 i
  else 0

def closedResidueExpression : ℂ :=
  ∑ Q : ResiduePath A n, closedPathCoefficient A n Q *
    (P.residueExpectation n (visitQ F.q n) Q.offset Q.active : ℂ)

def closedAbsoluteResidueExpression : ℝ :=
  ∑ Q : ResiduePath A n, ‖closedPathCoefficient A n Q‖ *
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active

theorem closedPhysicalExpression_eq :
    ∀ z, closedPhysicalExpression A n z =
      ∑ Q : ResiduePath A n, closedPathCoefficient A n Q *
        (P.pathFactor n (visitQ F.q n) Q.offset Q.active z : ℂ) := by
  intro z
  apply Finset.sum_congr rfl
  intro Q _
  by_cases h : Q.Valid ∧ Q.offset (Fin.last n) = 0 <;>
    simp [closedPathCoefficient, h]

theorem closed_replacement_bound (X epsilon : ℝ)
    (hreplace : ∀ Q : ResiduePath A n, Q.Valid →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor n (visitQ F.q n) Q.offset Q.active z -
        P.residueExpectation n (visitQ F.q n) Q.offset Q.active| ≤
      epsilon * P.residueExpectation n (visitQ F.q n) Q.offset Q.active) :
    ‖Complex.ofReal (((dyad X).card : ℝ)⁻¹) *
        (∑ z ∈ dyad X, closedPhysicalExpression A n z) - closedResidueExpression A n‖ ≤
      epsilon * closedAbsoluteResidueExpression A n := by
  let avg (Q : ResiduePath A n) : ℝ := ((dyad X).card : ℝ)⁻¹ *
    ∑ z ∈ dyad X, P.pathFactor n (visitQ F.q n) Q.offset Q.active z
  let res (Q : ResiduePath A n) : ℝ :=
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active
  have he : Complex.ofReal (((dyad X).card : ℝ)⁻¹) *
        (∑ z ∈ dyad X, closedPhysicalExpression A n z) - closedResidueExpression A n =
      ∑ Q : ResiduePath A n, closedPathCoefficient A n Q * ((avg Q - res Q : ℝ) : ℂ) := by
    simp_rw [closedPhysicalExpression_eq]
    rw [finite_average_product]
    unfold closedResidueExpression
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro Q _
    simp only [Complex.ofReal_sub]
    ring
  rw [he]
  calc
    _ ≤ ∑ Q : ResiduePath A n,
        ‖closedPathCoefficient A n Q * ((avg Q - res Q : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ Q : ResiduePath A n,
        ‖closedPathCoefficient A n Q‖ * (epsilon * res Q) := by
      apply Finset.sum_le_sum
      intro Q _
      by_cases hv : Q.Valid ∧ Q.offset (Fin.last n) = 0
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hreplace Q hv.1) (norm_nonneg _)
      · simp only [closedPathCoefficient, ite_eq_right hv, norm_zero, zero_mul, le_refl]
    _ = epsilon * closedAbsoluteResidueExpression A n := by
      unfold closedAbsoluteResidueExpression
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q _
      dsimp only [res]
      ring


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.AbsoluteRootTask
section
/-! Absolute closed paths from the same finite history fibers and absolute rows. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

def AbsoluteClosedRootTask : Prop :=
  HistoryStructureProofs → SpanGhostWeightTask → SpanMarkWeightTask → SpanSumTask →
  ResidueFactorizationTask →
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m), 0 < n →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    (∀ g, P.V g ≠ 0) →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
    ∀ rho v CG CE : ℝ, rho ≠ 0 → 1 ≤ v → 0 ≤ CG → 0 ≤ CE →
    (∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s) →
    (∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho 0 i .all s t * P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho 0 i .all s t * P.memoryWeight v t) ≤
        CE * P.memoryWeight v s) →
      closedAbsoluteResidueExpression A n ≤
        CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.TransferenceAssemblyTask
section
/-! Exact final §2 theorem from explicit memory, physical and CRT proof inputs. -/

noncomputable section
namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

structure MemoryTransferenceProofs : Prop where
  ghostParameters : ∀ (F : FixedData) (r : MemoryParameters F), GhostAnalyticParametersTask F r
  emptyBoundary : EmptyBoundaryMassTask
  nondiv : BigPrimeNondivTask
  absoluteEdge : ∀ (F : FixedData) (r : MemoryParameters F), MemoryEdgeAbsoluteTask F r
  fullMemory : ∀ (F : FixedData) (r : MemoryParameters F), UniformFullMemoryEstimate F r
  structureProofs : HistoryStructureProofs
  ghostWeights : SpanGhostWeightTask
  markWeights : SpanMarkWeightTask
  spanSum : SpanSumTask
  residues : ResidueFactorizationTask
  physicalPaths : PhysicalPathExpansionTask
  absoluteRoot : AbsoluteClosedRootTask
  crt : Erdos821.Blueprint.Graph.uniform_residue_replacement_statement

def LocalTransferenceAssemblyTask : Prop :=
  MemoryTransferenceProofs → Erdos821.Blueprint.Graph.local_transference_statement

def AbsolutePhysicalPacketTask : Prop := AbsolutePhysicalBounds

end Erdos821.S2Core

end
end
