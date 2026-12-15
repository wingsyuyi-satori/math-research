module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU047
public import XU048
public import XU050
public import XU052
public import XU053
public import XU061
public import XUCommon

@[expose] public section

-- Source module Erdos821.S2Full.FullMemoryNorm
section
noncomputable section

namespace Erdos821.S2Full

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel absoluteScaledMemoryGhostKernel MemoryHistory MemoryHistory.mk.injEq ghostBirthCount ghostChoiceValid GhostChoice MemoryHistory.Weight MemoryHistory.totalGhostBirths memoryGhostKernel MemoryHistory.freshTargetSlots MemoryHistory.initialBirthValues MemoryHistory.ghostBirthValues MemoryHistory.freshBirthValues

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem FullMemoryNormTask_proof (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.FullMemoryNormTask F r := by
  intro hGA hBoundary hEdge hTruncated hAbsorb
  intro E hE
  have hEplus : 0 < E + 1 := by linarith
  obtain ⟨Cv, hCv, xg, hGx⟩ := hGA
  obtain ⟨Eid, hEid, hTruncatedAt⟩ := hTruncated (E + 1) hEplus
  refine ⟨Eid, hEid, ?_⟩
  intro m C₁
  obtain ⟨J₀, hJ₀⟩ := hTruncatedAt m C₁
  obtain ⟨Ca, hCa⟩ := hEdge m C₁
  refine ⟨J₀, ?_⟩
  intro J hJ C₂
  obtain ⟨xtr, hxtr⟩ := hJ₀ J hJ C₂
  obtain ⟨xa, hxa⟩ := hCa J
  obtain ⟨xb, hxb⟩ := hBoundary F J

  let Ccap : ℝ := F.C₀ * ((J + F.ell : ℕ) : ℝ)
  let Cpath : ℝ := Cv + max Ca 0 + 1
  have hJellNat : 0 < J + F.ell := by
    have hell := F.ell_pos
    omega
  have hJell : 0 < ((J + F.ell : ℕ) : ℝ) := by exact_mod_cast hJellNat
  have hCcap : 0 < Ccap := by
    dsimp [Ccap]
    exact mul_pos F.C₀_pos hJell
  have hCpath : 0 ≤ Cpath := by
    dsimp [Cpath]
    have : 0 ≤ max Ca 0 := le_max_right _ _
    linarith [hCv]
  obtain ⟨xtail, hxtail⟩ := hAbsorb Ccap Cpath (E + 1) hCcap hCpath hEplus

  have hL_atTop : Filter.Tendsto (fun x : ℝ => L x) Filter.atTop Filter.atTop := by
    simpa [L] using Real.tendsto_log_atTop
  obtain ⟨xscale, hxscale⟩ :=
    Filter.eventually_atTop.1 (hL_atTop.eventually_ge_atTop (2 : ℝ))

  let x3 : ℝ := max xtail xscale
  let x2 : ℝ := max xtr x3
  let x1 : ℝ := max xa x2
  let xlower : ℝ := max xb x1
  let x₀ : ℝ := max xg xlower
  refine ⟨x₀, ?_⟩
  intro x hx P hP A hA hk0 hk hId theta
  have hxlower : xlower ≤ x := (le_max_right xg xlower).trans hx
  have hx1 : x1 ≤ x := (le_max_right xb x1).trans hxlower
  have hx2 : x2 ≤ x := (le_max_right xa x2).trans hx1
  have hx3 : x3 ≤ x := (le_max_right xtr x3).trans hx2
  have hxg : xg ≤ x := (le_max_left xg xlower).trans hx
  have hxbx : xb ≤ x := (le_max_left xb x1).trans hxlower
  have hxax : xa ≤ x := (le_max_left xa x2).trans hx1
  have hxtrx : xtr ≤ x := (le_max_left xtr x3).trans hx2
  have hxtailx : xtail ≤ x := (le_max_left xtail xscale).trans hx3
  have hxscalex : xscale ≤ x := (le_max_right xtail xscale).trans hx3
  have hLtwo : 2 ≤ L x := hxscale x hxscalex
  have hLone : 1 ≤ L x := by linarith
  have hLpos : 0 < L x := by linarith
  have hNpos : 1 ≤ N x := by
    have hR : 1 ≤ R x := by
      dsimp [R]
      exact Nat.one_le_ceil_iff.mpr
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
          (Real.one_le_rpow hLone (by norm_num : (0 : ℝ) ≤ (52 : ℝ) / 100)))
    dsimp [N]
    omega
  have hNreal : 1 ≤ (N x : ℝ) := by exact_mod_cast hNpos

  obtain ⟨hV, hBase, hMu, hCGle⟩ := hGx x hxg P hP
  let CG : ℝ :=
    (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card
  let CE : ℝ := (L x) ^ Ca
  let Cedge : ℝ := max Ca 0
  let U : ℝ := (L x) ^ (-(E + 1) * (N x : ℝ))
  let V : ℝ := (L x) ^ (Cpath * (N x + 1 : ℕ))
  have hCG0 : 0 ≤ CG := by
    dsimp [CG]
    exact pow_nonneg (Real.exp_pos _).le _
  have hCE0 : 0 ≤ CE := by
    dsimp [CE]
    exact Real.rpow_nonneg hLpos.le _
  have hCedge0 : 0 ≤ Cedge := le_max_right _ _
  have hCGbound : CG ≤ (L x) ^ Cv := by
    simpa [CG] using hCGle
  have hCEbound : CE ≤ (L x) ^ Cedge := by
    dsimp [CE, Cedge]
    exact Real.rpow_le_rpow_of_exponent_le hLone (le_max_left Ca 0)
  have hVpos : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax := hV
  have hBasepos : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 < baselinePrime F (N x) p.val := hBase
  have hMuBound : ∀ g : P.BigGroup,
      (∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p) ≤ 2 := hMu

  have hGhostRows :
      ∀ (i : Fin (N x + 1)) (s : P.MemoryState (J + F.ell)),
        Summable (fun t =>
          Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J (N x) r.rho 2 i s t *
            P.memoryWeight r.v t) ∧
        (∑' t,
          Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J (N x) r.rho 2 i s t *
            P.memoryWeight r.v t) ≤ CG * P.memoryWeight r.v s := by
    intro i s
    have hrow := Erdos821.S2Core.GhostRowsTask_proof F P J (N x) r
      hV hBase hMu (2 : ℝ) (Or.inr rfl) i s
    exact ⟨hrow.1, by simpa [CG] using hrow.2.1⟩

  have hEdgeRows :
      ∀ (i : Fin (N x)) (s : P.MemoryState (J + F.ell)),
        Summable (fun t =>
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
            P.memoryWeight r.v t) ∧
        (∑' t,
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
            P.memoryWeight r.v t) ≤ CE * P.memoryWeight r.v s := by
    intro i s
    have hW : WeightedBounds (P.memoryMass F J (N x)) (P.memoryWeight r.v)
        (fun s t => (Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i
          .all s t : ℂ)) ((L x) ^ Ca) := hxa x hxax P hP A hA theta i
    have hrow := hW.1 s
    have hnorm (t : P.MemoryState (J + F.ell)) :
        ‖(Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i
          .all s t : ℂ)‖ =
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t :=
      Erdos821.P3Edge.norm_cast_absolute A (N x) r.rho theta i s t
    refine ⟨?_, ?_⟩
    · simpa only [hnorm] using hrow.1
    · simpa only [hnorm, CE] using hrow.2

  have hboundary :
      Erdos821.S2Core.initialMemoryBoundaryMass A (N x) ≤ 2 := hxb x hxbx P hP m A
  let cap : ℕ := N x * ((J + F.ell) * Fintype.card P.BigGroup)
  have hcard : (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) := by
    congr 1
    simp only [PrimeGroups.bigGroups, Fintype.card_subtype]
  have hbig : (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x := by
    rw [hcard]
    exact hP.2.2.2.1
  have hcap : (cap : ℝ) ≤ Ccap * (N x : ℝ) * T x := by
    calc
      (cap : ℝ) = (N x : ℝ) * ((J + F.ell : ℕ) : ℝ) *
          (Fintype.card P.BigGroup : ℝ) := by
            simp [cap, Nat.cast_mul, Nat.cast_add, mul_assoc]
      _ ≤ (N x : ℝ) * ((J + F.ell : ℕ) : ℝ) * (F.C₀ * T x) :=
        mul_le_mul_of_nonneg_left hbig (by positivity)
      _ = Ccap * (N x : ℝ) * T x := by
        dsimp [Ccap]
        ring

  have hgain :
      (2 : ℝ) ^ (((N x * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) -
        (memoryCutoff x : ℤ)) * V ≤ U := by
    simpa [cap, U, V] using hxtail x hxtailx cap hcap

  have htrunc :
      ‖Erdos821.S2Core.truncatedDistinctMemoryExpression A (N x) (memoryCutoff x)
        r.rho theta‖ ≤ U := by
    simpa [U] using hxtr x hxtrx P hP A hA hk0 hk hId theta

  have hpathcost : CG ^ (N x + 1) * CE ^ (N x) *
      Erdos821.S2Core.initialMemoryBoundaryMass A (N x) ≤ V := by
    have hCGpow : CG ^ (N x + 1) ≤ ((L x) ^ Cv) ^ (N x + 1) :=
      pow_le_pow_left₀ hCG0 hCGbound _
    have hCEpow : CE ^ (N x) ≤ ((L x) ^ Cedge) ^ (N x) :=
      pow_le_pow_left₀ hCE0 hCEbound _
    have hproduct : CG ^ (N x + 1) * CE ^ (N x) ≤
        ((L x) ^ Cv) ^ (N x + 1) * ((L x) ^ Cedge) ^ (N x) :=
      mul_le_mul hCGpow hCEpow (pow_nonneg hCE0 _)
        (pow_nonneg (Real.rpow_nonneg hLpos.le _) _)
    have hpower : ((L x) ^ Cv) ^ (N x + 1) * ((L x) ^ Cedge) ^ (N x) =
        (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) := by
      rw [← Real.rpow_natCast ((L x) ^ Cv) (N x + 1),
        ← Real.rpow_natCast ((L x) ^ Cedge) (N x)]
      rw [← Real.rpow_mul hLpos.le Cv (N x + 1 : ℕ),
        ← Real.rpow_mul hLpos.le Cedge (N x : ℝ)]
      rw [← Real.rpow_add hLpos]
    have halpha :
        Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ) + 1 ≤
          Cpath * (N x + 1 : ℕ) := by
      change Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ) + 1 ≤
        (Cv + Cedge + 1) * (N x + 1 : ℕ)
      push_cast
      have hn : 0 ≤ (N x : ℝ) := Nat.cast_nonneg _
      nlinarith [hCedge0]
    have htwo :
        2 * (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) ≤ V := by
      calc
        2 * (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) ≤
            (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ) + 1) := by
          let alpha : ℝ := Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)
          have hnonneg : 0 ≤ (L x) ^ alpha := Real.rpow_nonneg hLpos.le _
          have hmul : 2 * (L x) ^ alpha ≤ (L x) * (L x) ^ alpha :=
            mul_le_mul_of_nonneg_right hLtwo hnonneg
          have hpowadd : (L x) ^ alpha * (L x) = (L x) ^ (alpha + 1) := by
            simpa only [Real.rpow_one] using (Real.rpow_add hLpos alpha 1).symm
          calc
            _ = 2 * (L x) ^ alpha := by dsimp [alpha]
            _ ≤ (L x) * (L x) ^ alpha := hmul
            _ = (L x) ^ alpha * (L x) := by ring
            _ = (L x) ^ (alpha + 1) := hpowadd
            _ = _ := by dsimp [alpha]
        _ ≤ V := by
          dsimp [V]
          exact Real.rpow_le_rpow_of_exponent_le hLone halpha
    have hfac0 : 0 ≤ CG ^ (N x + 1) * CE ^ (N x) :=
      mul_nonneg (pow_nonneg hCG0 _) (pow_nonneg hCE0 _)
    calc
      CG ^ (N x + 1) * CE ^ (N x) *
          Erdos821.S2Core.initialMemoryBoundaryMass A (N x) ≤
        CG ^ (N x + 1) * CE ^ (N x) * 2 :=
          mul_le_mul_of_nonneg_left hboundary hfac0
      _ = 2 * (CG ^ (N x + 1) * CE ^ (N x)) := by ring
      _ ≤ 2 * (((L x) ^ Cv) ^ (N x + 1) * ((L x) ^ Cedge) ^ (N x)) :=
        mul_le_mul_of_nonneg_left hproduct (by norm_num)
      _ = 2 * (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) := by rw [hpower]
      _ ≤ V := htwo

  have hfull := Erdos821.S2Core.full_memory_norm_le_two A (N x) (memoryCutoff x)
    r.rho r.v theta CG CE U V (by linarith [r.v_gt]) hCG0 hCE0 hGhostRows hEdgeRows
    htrunc hpathcost hgain

  have hLpow : 2 ≤ (L x) ^ (N x : ℝ) := by
    calc
      2 ≤ L x := hLtwo
      _ = (L x) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (L x) ^ (N x : ℝ) := Real.rpow_le_rpow_of_exponent_le hLone hNreal
  have hinv : (L x) ^ (-(N x : ℝ)) ≤ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hLpos.le]
    simpa [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hLpow)
  have habsorb : 2 * U ≤ (L x) ^ (-E * (N x : ℝ)) := by
    have hexp : -(E + 1) * (N x : ℝ) =
        -E * (N x : ℝ) + (-(N x : ℝ)) := by ring
    change 2 * (L x) ^ (-(E + 1) * (N x : ℝ)) ≤ _
    rw [hexp, Real.rpow_add hLpos]
    calc
      2 * ((L x) ^ (-E * (N x : ℝ)) * (L x) ^ (-(N x : ℝ))) =
          (L x) ^ (-E * (N x : ℝ)) *
            (2 * (L x) ^ (-(N x : ℝ))) := by ring
      _ ≤ (L x) ^ (-E * (N x : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hinv])
          (Real.rpow_nonneg hLpos.le _)
      _ = (L x) ^ (-E * (N x : ℝ)) := by ring
  exact hfull.trans habsorb


example : type_of% @FullMemoryNormTask_proof =
    ∀ (F : FixedData) (r : MemoryParameters F), Erdos821.S2Core.FullMemoryNormTask F r := rfl

end Erdos821.S2Full

end
end

-- Source module Erdos821.S2Hist.HistoryReconstruction
section
noncomputable section

namespace Erdos821.S2Hist

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel absoluteScaledMemoryGhostKernel MemoryHistory MemoryHistory.mk.injEq ghostBirthCount ghostChoiceValid GhostChoice MemoryHistory.Weight MemoryHistory.totalGhostBirths memoryGhostKernel MemoryHistory.freshTargetSlots MemoryHistory.initialBirthValues MemoryHistory.ghostBirthValues MemoryHistory.freshBirthValues
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
variable {A : Model F P J m} (H : MemoryHistory A n)

theorem reconstructed_before_eq
    (hH : H.Valid) (S : LifespanAssignment P n)
    (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin (n + 1)) :
    (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).before i = H.before i := by
  change H.toResiduePath.stateBefore S (H.before 0).1 i = H.before i
  apply Prod.ext
  · exact (H.small_residue_translation hH i).symm
  · apply Prod.ext
    · rfl
    · funext g
      exact (hm i g).1

theorem reconstructed_after_eq
    (hH : H.Valid) (S : LifespanAssignment P n)
    (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin (n + 1)) :
    (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).after i = H.after i := by
  change H.toResiduePath.stateAfter S (H.before 0).1 i = H.after i
  apply Prod.ext
  · exact (H.small_residue_translation hH i).symm.trans (hH.2.2.1 i).1
  · apply Prod.ext
    · exact (hH.2.2.1 i).2.1
    · funext g
      exact (hm i g).2

theorem initial_small_compatible (hn : 0 < n) (hH : H.Valid) :
    H.toResiduePath.SmallCompatible (H.before 0).1 := by
  intro i
  have hs := H.smallPhysical_before hn hH i
  rw [H.small_residue_translation hH i] at hs
  simpa [MemoryHistory.toResiduePath] using hs

def birthAddressBeforeVisit (i : Fin (n + 1)) :
    BirthAddress P (J + F.ell) n H.birthBound → Prop
  | .inl _ => True
  | .inr (.inl (e, _, _)) => e.val < i.val
  | .inr (.inr (j, _, _)) => j.val < i.val

theorem birthAddressBeforeVisit_mono (i j : Fin (n + 1)) (hij : i.val ≤ j.val)
    (a : BirthAddress P (J + F.ell) n H.birthBound)
    (ha : birthAddressBeforeVisit (H := H) i a) :
    birthAddressBeforeVisit (H := H) j a := by
  cases a with
  | inl x => trivial
  | inr a =>
    cases a with
    | inl x => exact lt_of_lt_of_le ha hij
    | inr x => exact lt_of_lt_of_le ha hij

theorem pendingPrime_mem_liveValues {M : ℕ} (s : P.MemoryState M)
    (g : P.BigGroup) (p : P.Prime g.val)
    (hp : p ∈ pendingPrimes (s.2.2 g)) : p.val ∈ liveValues s := by
  simp only [liveValues, Multiset.mem_sum, Finset.mem_univ, true_and,
    Multiset.mem_map]
  refine ⟨g, p, ?_, rfl⟩
  simp only [groupLivePrimes, Multiset.mem_add]
  exact Or.inr hp

theorem liveValue_origin_before (hH : H.Valid) (hd : H.DistinctBirths)
    (i : Fin (n + 1)) (p : ℕ) (hp : p ∈ liveValues (H.before i)) :
    ∃ a : BirthAddress P (J + F.ell) n H.birthBound,
      H.addressPerformed H.birthBound a ∧ H.addressValue H.birthBound a = p ∧
        birthAddressBeforeVisit (H := H) i a := by
  classical
  have htr : H.Truncated H.birthBound := H.distinct_truncated hH hd
  revert p
  induction i using Fin.induction with
  | zero =>
      intro p hp
      rw [H.initial_liveValues hH] at hp
      simp only [MemoryHistory.initialBirthValues, Multiset.mem_sum, Finset.mem_univ,
        true_and, Multiset.mem_sum, Finset.mem_univ, true_and,
        Multiset.mem_singleton] at hp
      obtain ⟨g, j, rfl⟩ := hp
      exact ⟨.inl (g, j), True.intro, rfl, True.intro⟩
  | succ i ih =>
      intro p hp
      have hbound : liveValues (H.before i.succ) ≤
          liveValues (H.before i.castSucc) + H.ghostBirthValues i.castSucc +
            H.freshBirthValues i := by
        calc
          _ ≤ liveValues (H.after i.castSucc) + H.freshBirthValues i :=
            H.edge_liveValues_le EdgeLiveConservationTask_proof hH i
          _ ≤ (liveValues (H.before i.castSucc) + H.ghostBirthValues i.castSucc) +
              H.freshBirthValues i :=
            add_le_add (H.ghost_liveValues_le hH i.castSucc) (le_refl _)
      have hp' := Multiset.mem_of_le hbound hp
      rcases Multiset.mem_add.mp hp' with hpOld | hpFresh
      · rcases Multiset.mem_add.mp hpOld with hpOld | hpGhost
        · obtain ⟨a, hperf, hvalue, hbefore⟩ := ih p hpOld
          exact ⟨a, hperf, hvalue,
            birthAddressBeforeVisit_mono (H := H) i.castSucc i.succ (by simp) a hbefore⟩
        · simp only [MemoryHistory.ghostBirthValues, Multiset.mem_sum, Finset.mem_univ,
            true_and, Multiset.mem_sum, Finset.mem_univ, true_and,
            Multiset.mem_singleton] at hpGhost
          obtain ⟨g, h, rfl⟩ := hpGhost
          let hB : Fin H.birthBound :=
            ⟨h.val, lt_of_lt_of_le h.isLt (H.ghostBatch_le H.birthBound htr i.castSucc g)⟩
          refine ⟨.inr (.inr (i.castSucc, g, hB)), ?_, ?_, ?_⟩
          · exact h.isLt
          · simp [MemoryHistory.addressValue, hB]
          · simp [birthAddressBeforeVisit]
      · simp only [MemoryHistory.freshBirthValues, Multiset.mem_sum, Finset.mem_univ,
          true_and, Multiset.mem_sum, Finset.mem_univ,
          true_and, Multiset.mem_singleton] at hpFresh
        obtain ⟨g, h, hh, rfl⟩ := hpFresh
        refine ⟨.inr (.inl (i, g, h)), hh, rfl, ?_⟩
        simp [birthAddressBeforeVisit]

theorem actual_ghost_birth_not_before (hH : H.Valid) (hd : H.DistinctBirths)
    (i : Fin (n + 1)) (g : P.BigGroup) (h : Fin ((H.ghost i).2.1 g).val) :
    (H.ghost i).2.2 g h ∉ pendingPrimes ((H.before i).2.2 g) := by
  classical
  intro hmem
  have hpLive := pendingPrime_mem_liveValues (H.before i) g ((H.ghost i).2.2 g h) hmem
  obtain ⟨a, haPerf, haVal, haBefore⟩ :=
    liveValue_origin_before (H := H) hH hd i _ hpLive
  have htr := H.distinct_truncated hH hd
  let hB : Fin H.birthBound :=
    ⟨h.val, lt_of_lt_of_le h.isLt (H.ghostBatch_le H.birthBound htr i g)⟩
  let a' : BirthAddress P (J + F.ell) n H.birthBound := .inr (.inr (i, g, hB))
  have ha'Perf : H.addressPerformed H.birthBound a' := h.isLt
  have ha'Val : H.addressValue H.birthBound a' = ((H.ghost i).2.2 g h).val := by
    simp [a', MemoryHistory.addressValue, hB]
  have hinj := (H.distinctBirths_iff_addresses H.birthBound htr).mp hd
  have heq := hinj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haPerf⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'Perf⟩)
    (haVal.trans ha'Val.symm)
  have hbad : ¬ birthAddressBeforeVisit (H := H) i a' := by
    simp [a', birthAddressBeforeVisit]
  exact hbad (heq ▸ haBefore)

theorem memoryEntry_mem_delete_iff {g : P.Group} (z : P.Memory g)
    (B : Finset (Fin z.card)) (hz : (pendingPrimes z).Nodup)
    (i : Fin z.card) :
    memoryEntry z i ∈ deleteMemoryIndices z B ↔ i ∉ B := by
  rw [deleteMemoryIndices_eq_map]
  constructor
  · intro hi
    rcases Multiset.mem_map.mp hi with ⟨j, hj, hEntry⟩
    have hPrime : (memoryEntry z j).1 = (memoryEntry z i).1 :=
      congrArg (fun x : P.Particle g => x.1) hEntry
    have hji := memoryEntry_prime_injective z hz hPrime
    have hjVal : j ∈ (Finset.univ \ B).val := by
      simpa only [Finset.sdiff_val] using hj
    have hj' : j ∈ Finset.univ \ B := Finset.mem_val.mp hjVal
    intro hiB
    exact (Finset.mem_sdiff.mp hj').2 (hji ▸ hiB)
  · intro hi
    apply Multiset.mem_map.mpr
    refine ⟨i, ?_, rfl⟩
    have hiFin : i ∈ Finset.univ \ B :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    have hiVal : i ∈ (Finset.univ \ B).val := Finset.mem_val.mpr hiFin
    simpa only [Finset.sdiff_val] using hiVal

theorem canonical_ghost_birth_not_before (Q : ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (p : P.Prime g.val) (hp : p ∈ Q.ghostBirthPrimes S i g) :
    p ∉ pendingPrimes (Q.memoryBefore S i g) := by
  classical
  intro hmem
  rw [Q.pendingPrimes_memoryBefore] at hmem
  have hbefore : Q.pendingBefore g p (S g p) i := by
    have hfin : p ∈ Q.pendingBeforePrimes S i g := Finset.mem_val.mp hmem
    simpa [ResiduePath.pendingBeforePrimes] using hfin
  have hborn : Q.ghostBirthAt g p (S g p) i :=
    (Finset.mem_filter.mp hp).2
  cases hs : S g p with
  | none =>
      simp [ResiduePath.ghostBirthAt, hs] at hborn
  | some pair =>
      rcases pair with ⟨b, e⟩
      rw [hs] at hbefore hborn
      simp only [ResiduePath.pendingBefore, ResiduePath.ghostBirthAt] at hbefore hborn
      omega

theorem ghostChoice_selected_iff_not_target {M : ℕ}
    {s t : P.MemoryState M} (c : GhostChoice s t)
    (hc : ghostChoiceValid c) (g : P.BigGroup)
    (hsrc : (pendingPrimes (s.2.2 g)).Nodup)
    (hfresh : ∀ h : Fin (c.2.1 g).val,
      c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (i : Fin (s.2.2 g).card) :
    i ∈ c.1 g ↔ memoryEntry (s.2.2 g) i ∉ t.2.2 g := by
  classical
  let z := memoryEntry (s.2.2 g) i
  have hdelete := memoryEntry_mem_delete_iff (s.2.2 g) (c.1 g) hsrc i
  constructor
  · intro hi htarget
    have hleft : z ∈ deleteMemoryIndices (s.2.2 g) (c.1 g) +
        zeroBirthBatch (c.2.2 g) := by
      rw [(hc g).2]
      exact htarget
    rcases Multiset.mem_add.mp hleft with hdel | hbatch
    · exact (hdelete.mp hdel) hi
    · have hprime : z.1 ∈ pendingPrimes (zeroBirthBatch (c.2.2 g)) :=
        Multiset.mem_map.mpr ⟨z, hbatch, rfl⟩
      rw [pendingPrimes_birthBatch] at hprime
      simp only [Multiset.mem_sum, Finset.mem_univ, true_and,
        Multiset.mem_singleton] at hprime
      obtain ⟨j, hj⟩ := hprime
      have hsrcMem : z.1 ∈ pendingPrimes (s.2.2 g) :=
        Multiset.mem_map.mpr ⟨z, memoryEntry_mem (s.2.2 g) i, rfl⟩
      exact hfresh j (hj ▸ hsrcMem)
  · intro hnotTarget
    by_contra hnotSelected
    have hdel := hdelete.mpr hnotSelected
    have hleft : z ∈ deleteMemoryIndices (s.2.2 g) (c.1 g) +
        zeroBirthBatch (c.2.2 g) := Multiset.mem_add.mpr (Or.inl hdel)
    rw [(hc g).2] at hleft
    exact hnotTarget hleft

theorem ghostChoice_deletions_eq {M : ℕ}
    {s t : P.MemoryState M} (c d : GhostChoice s t)
    (hc : ghostChoiceValid c) (hd : ghostChoiceValid d)
    (hsrc : ∀ g : P.BigGroup, (pendingPrimes (s.2.2 g)).Nodup)
    (hfc : ∀ g h, c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (hfd : ∀ g h, d.2.2 g h ∉ pendingPrimes (s.2.2 g)) :
    c.1 = d.1 := by
  classical
  funext g
  apply Finset.ext
  intro i
  exact Iff.trans
    (ghostChoice_selected_iff_not_target c hc g (hsrc g) (hfc g) i)
    (ghostChoice_selected_iff_not_target d hd g (hsrc g) (hfd g) i).symm

theorem batch_perm_of_map_eq {α : Type*} {b₁ b₂ : ℕ}
    (p : Fin b₁ → α) (q : Fin b₂ → α) (hcount : b₁ = b₂)
    (hrange : (Finset.univ : Finset (Fin b₁)).val.map p =
      (Finset.univ : Finset (Fin b₂)).val.map q)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ sigma : Equiv.Perm (Fin b₂),
      ∀ i, q (sigma i) = p (Fin.cast hcount.symm i) := by
  classical
  cases hcount
  have hmatch (i : Fin b₁) : ∃ j : Fin b₁, q j = p i := by
    have hi : p i ∈ (Finset.univ : Finset (Fin b₁)).val.map q := by
      rw [← hrange]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rcases Multiset.mem_map.mp hi with ⟨j, _, hqj⟩
    exact ⟨j, hqj⟩
  let f : Fin b₁ → Fin b₁ := fun i => Classical.choose (hmatch i)
  have hspec (i : Fin b₁) : q (f i) = p i := Classical.choose_spec (hmatch i)
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      apply hp
      calc
        p i = q (f i) := (hspec i).symm
        _ = q (f j) := congrArg q hij
        _ = p j := hspec j
    · intro j
      have hj : q j ∈ (Finset.univ : Finset (Fin b₁)).val.map p := by
        rw [hrange]
        exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
      rcases Multiset.mem_map.mp hj with ⟨i, _, hpi⟩
      refine ⟨i, ?_⟩
      apply hq
      calc
        q (f i) = p i := hspec i
        _ = q j := hpi
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro i
  exact hspec i

theorem history_pending_prime_nodup (hH : H.Valid) (hd : H.DistinctBirths)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    (pendingPrimes ((H.before i).2.2 g)).Nodup := by
  have hlive := H.liveValues_nodup_of_distinct hH hd i
  exact (big_live_structure (H.before i) hlive.1 g).2.1

theorem actual_ghost_batch_injective (hH : H.Valid) (hd : H.DistinctBirths)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective ((H.ghost i).2.2 g) := by
  classical
  intro h k he
  have htr := H.distinct_truncated hH hd
  let embed (j : Fin ((H.ghost i).2.1 g).val) : Fin H.birthBound :=
    ⟨j.val, lt_of_lt_of_le j.isLt (H.ghostBatch_le H.birthBound htr i g)⟩
  let addr (j : Fin ((H.ghost i).2.1 g).val) :
      BirthAddress P (J + F.ell) n H.birthBound := .inr (.inr (i, g, embed j))
  have hperf (j : Fin ((H.ghost i).2.1 g).val) :
      H.addressPerformed H.birthBound (addr j) := by
    change (embed j).val < ((H.ghost i).2.1 g).val
    simp [embed]
  have hval (j : Fin ((H.ghost i).2.1 g).val) :
      H.addressValue H.birthBound (addr j) = ((H.ghost i).2.2 g j).val := by
    simp [addr, embed, MemoryHistory.addressValue]
  have hinj := (H.distinctBirths_iff_addresses H.birthBound htr).mp hd
  have haddr := hinj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperf h⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperf k⟩)
    ((hval h).trans ((congrArg Subtype.val he).trans (hval k).symm))
  have hsum := Sum.inr.inj haddr
  have htuple := Sum.inr.inj hsum
  have hpair := congrArg Prod.snd htuple
  have hembed := congrArg Prod.snd hpair
  apply Fin.ext
  simpa [embed] using congrArg Fin.val hembed

theorem canonical_ghost_batch_injective (Q : ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective (Q.ghostBatchLabels S i g) := by
  intro h k he
  have hlist := (Q.ghostBirthPrimes S i g).nodup_toList
  have hget : (Q.ghostBirthPrimes S i g).toList.get
      ⟨h.val, by simpa using h.isLt⟩ = (Q.ghostBirthPrimes S i g).toList.get
      ⟨k.val, by simpa using k.isLt⟩ := by
    simpa [ResiduePath.ghostBatchLabels] using congrArg Subtype.val he
  have hidx := (hlist.get_inj_iff).mp hget
  apply Fin.ext
  have hvalEq := congrArg
    (fun j : Fin (Q.ghostBirthPrimes S i g).toList.length => j.val) hidx
  simpa using hvalEq

theorem ghostChoice_reorder {M : ℕ} {s t : P.MemoryState M}
    (c d : GhostChoice s t) (hc : ghostChoiceValid c) (hd : ghostChoiceValid d)
    (hsrc : ∀ g : P.BigGroup, (pendingPrimes (s.2.2 g)).Nodup)
    (hfc : ∀ g h, c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (hfd : ∀ g h, d.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (hic : ∀ g, Function.Injective (c.2.2 g))
    (hid : ∀ g, Function.Injective (d.2.2 g)) :
    ∃ sigma : (g : P.BigGroup) → Equiv.Perm (Fin ((d.2.1 g).val)),
      c = reorderGhostChoice d sigma := by
  classical
  have hdelete := ghostChoice_deletions_eq c d hc hd hsrc hfc hfd
  have hcount : c.2.1 = d.2.1 := by
    funext g
    apply Fin.ext
    have hcCard := ghostChoiceValid_memory_card c hc g
    have hdCard := ghostChoiceValid_memory_card d hd g
    rw [hdelete] at hcCard
    omega
  have hbatch (g : P.BigGroup) :
      zeroBirthBatch (c.2.2 g) = zeroBirthBatch (d.2.2 g) := by
    have hsum := (hc g).2.trans ((hd g).2).symm
    rw [hdelete] at hsum
    exact add_left_cancel hsum
  have hrange (g : P.BigGroup) :
      (Finset.univ : Finset (Fin ((c.2.1 g).val))).val.map (c.2.2 g) =
        (Finset.univ : Finset (Fin ((d.2.1 g).val))).val.map (d.2.2 g) := by
    calc
      _ = ∑ h : Fin ((c.2.1 g).val), ({c.2.2 g h} : Multiset (P.Prime g.val)) :=
        (sum_singletons_eq_map Finset.univ (c.2.2 g)).symm
      _ = pendingPrimes (zeroBirthBatch (c.2.2 g)) :=
        (pendingPrimes_birthBatch (c.2.2 g)).symm
      _ = pendingPrimes (zeroBirthBatch (d.2.2 g)) :=
        congrArg (pendingPrimes (P := P)) (hbatch g)
      _ = ∑ h : Fin ((d.2.1 g).val), ({d.2.2 g h} : Multiset (P.Prime g.val)) :=
        pendingPrimes_birthBatch (d.2.2 g)
      _ = _ := sum_singletons_eq_map Finset.univ (d.2.2 g)
  have hperm (g : P.BigGroup) :
      ∃ sigma : Equiv.Perm (Fin ((d.2.1 g).val)),
        ∀ i, d.2.2 g (sigma i) =
          c.2.2 g (Fin.cast (congrArg Fin.val (congrFun hcount g)).symm i) :=
    batch_perm_of_map_eq (c.2.2 g) (d.2.2 g)
      (congrArg Fin.val (congrFun hcount g)) (hrange g) (hic g) (hid g)
  let sigma : (g : P.BigGroup) → Equiv.Perm (Fin ((d.2.1 g).val)) :=
    fun g => Classical.choose (hperm g)
  have hsigma (g : P.BigGroup) :
      ∀ i, d.2.2 g (sigma g i) =
        c.2.2 g (Fin.cast (congrArg Fin.val (congrFun hcount g)).symm i) :=
    Classical.choose_spec (hperm g)
  refine ⟨sigma, ?_⟩
  rcases c with ⟨cDel, ⟨cCount, cBatch⟩⟩
  rcases d with ⟨dDel, ⟨dCount, dBatch⟩⟩
  cases hcount
  unfold reorderGhostChoice
  apply Prod.ext
  · exact hdelete
  · apply Sigma.ext
    · rfl
    · have hbatchEq : cBatch = fun g i => dBatch g (sigma g i) := by
        funext g i
        exact (hsigma g i).symm
      exact heq_of_eq hbatchEq

theorem ghostChoice_reorder_heq {M : ℕ} {s s' t t' : P.MemoryState M}
    (hs : s = s') (ht : t = t')
    (c : GhostChoice s t) (d : GhostChoice s' t')
    (hc : ghostChoiceValid c) (hd : ghostChoiceValid d)
    (hsrc : ∀ g : P.BigGroup, (pendingPrimes (s.2.2 g)).Nodup)
    (hfc : ∀ g h, c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (hfd : ∀ g h, d.2.2 g h ∉ pendingPrimes (s'.2.2 g))
    (hic : ∀ g, Function.Injective (c.2.2 g))
    (hid : ∀ g, Function.Injective (d.2.2 g)) :
    ∃ sigma : (g : P.BigGroup) → Equiv.Perm (Fin ((d.2.1 g).val)),
      HEq c (reorderGhostChoice d sigma) := by
  cases hs
  cases ht
  obtain ⟨sigma, he⟩ := ghostChoice_reorder c d hc hd hsrc hfc hfd hic hid
  exact ⟨sigma, heq_of_eq he⟩

theorem reconstructed_ghost_reorder_exists (hH : H.Valid) (hd : H.DistinctBirths)
    (S : LifespanAssignment P n) (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g) :
    ∃ sigma : (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).BatchOrders,
      ∀ i, HEq (H.ghost i)
        (reorderGhostChoice
          ((H.toResiduePath.reconstructedHistory S hS (H.before 0).1).ghost i) (sigma i)) := by
  classical
  let Q := H.toResiduePath
  let K := Q.reconstructedHistory S hS (H.before 0).1
  have hghost (i : Fin (n + 1)) :
      ∃ sigma : (g : P.BigGroup) →
          Equiv.Perm (Fin ((K.ghost i).2.1 g).val),
        HEq (H.ghost i) (reorderGhostChoice (K.ghost i) sigma) := by
    have hbefore := reconstructed_before_eq (H := H) hH S hS hm i
    have hafter := reconstructed_after_eq (H := H) hH S hS hm i
    have hsrc : ∀ g : P.BigGroup, (pendingPrimes ((H.before i).2.2 g)).Nodup :=
      fun g => history_pending_prime_nodup (H := H) hH hd i g
    have hfc : ∀ g h, (H.ghost i).2.2 g h ∉ pendingPrimes ((H.before i).2.2 g) :=
      fun g h => actual_ghost_birth_not_before (H := H) hH hd i g h
    have hfd : ∀ g h, (K.ghost i).2.2 g h ∉ pendingPrimes ((K.before i).2.2 g) := by
      intro g h
      have hpBirth : Q.ghostBatchLabels S i g h ∈ Q.ghostBirthPrimes S i g := by
        have hget : Q.ghostBatchLabels S i g h ∈
            List.ofFn (Q.ghostBatchLabels S i g) :=
          List.mem_ofFn.mpr ⟨h, rfl⟩
        rw [Q.ghostBatchLabels_enumeration] at hget
        exact Finset.mem_toList.mp hget
      change Q.ghostBatchLabels S i g h ∉ pendingPrimes (Q.memoryBefore S i g)
      exact canonical_ghost_birth_not_before Q S i g _ hpBirth
    obtain ⟨sigma, hEq⟩ := ghostChoice_reorder_heq hbefore.symm hafter.symm
      (H.ghost i) (K.ghost i)
      ((hH.2.2.1 i).2.2) (Q.reconstructedGhostChoice_valid S hS (H.before 0).1 i)
      hsrc hfc hfd
      (fun g => actual_ghost_batch_injective (H := H) hH hd i g)
      (fun g => canonical_ghost_batch_injective Q S i g)
    exact ⟨sigma, hEq⟩
  let sigma : K.BatchOrders := fun i => Classical.choose (hghost i)
  refine ⟨sigma, ?_⟩
  intro i
  exact Classical.choose_spec (hghost i)

theorem memoryHistory_eq_of_fields {H K : MemoryHistory A n}
    (hbefore : H.before = K.before) (hafter : H.after = K.after)
    (hghost : ∀ i, HEq (H.ghost i) (K.ghost i))
    (hedge : ∀ i, HEq (H.edge i) (K.edge i)) : H = K := by
  cases H with
  | mk before after ghost edge =>
    cases K with
    | mk before' after' ghost' edge' =>
      have hbefore' : before = before' := hbefore
      have hafter' : after = after' := hafter
      subst before'
      subst after'
      have hghost' : ghost = ghost' := funext fun i => eq_of_heq (hghost i)
      subst ghost'
      have hedge' : edge = edge' := funext fun i => eq_of_heq (hedge i)
      subst edge'
      rfl

theorem pendingPrimes_delete_le {g : P.Group} (z : P.Memory g)
    (B : Finset (Fin z.card)) :
    pendingPrimes (deleteMemoryIndices z B) ≤ pendingPrimes z := by
  calc
    _ ≤ pendingPrimes (deleteMemoryIndices z B) +
        B.val.map (fun k => (memoryEntry z k).1) := Multiset.le_add_right _ _
    _ = pendingPrimes z := (pendingPrimes_delete_add z B).symm

theorem activePrimes_mem_of_index {M : ℕ} (a : P.Labels M)
    (g : P.Group) (i : Fin M) : a g i ∈ activePrimes a g := by
  simp [activePrimes]

theorem slotPrimes_mem_iff {M : ℕ} {g : P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) (p : P.Prime g) :
    p ∈ slotPrimes a B ↔ ∃ i, i ∈ B ∧ a i = p := by
  rw [slotPrimes_eq_val_map]
  simp only [Multiset.mem_map, Finset.mem_val]

theorem pendingBefore_iff_pendingPrimes (Q : ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (p : P.Prime g.val) (z : P.Memory g.val)
    (hmem : Q.memoryBefore S i g = z) :
    Q.pendingBefore g p (S g p) i ↔ p ∈ pendingPrimes z := by
  constructor
  · intro hp
    have hpFin : p ∈ Q.pendingBeforePrimes S i g := by
      simpa [ResiduePath.pendingBeforePrimes] using hp
    have hpCanon : p ∈ pendingPrimes (Q.memoryBefore S i g) := by
      rw [Q.pendingPrimes_memoryBefore]
      exact Finset.mem_val.mpr hpFin
    rw [hmem] at hpCanon
    exact hpCanon
  · intro hp
    have hpCanon : p ∈ pendingPrimes (Q.memoryBefore S i g) := by
      rw [hmem]
      exact hp
    rw [Q.pendingPrimes_memoryBefore] at hpCanon
    have hpFin := Finset.mem_val.mp hpCanon
    simpa [ResiduePath.pendingBeforePrimes] using hpFin

theorem pendingAfter_iff_pendingPrimes (Q : ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (p : P.Prime g.val) (z : P.Memory g.val)
    (hmem : Q.memoryAfter S i g = z) :
    Q.pendingAfter g p (S g p) i ↔ p ∈ pendingPrimes z := by
  constructor
  · intro hp
    have hpFin : p ∈ Q.pendingAfterPrimes S i g := by
      simpa [ResiduePath.pendingAfterPrimes] using hp
    have hpCanon : p ∈ pendingPrimes (Q.memoryAfter S i g) := by
      rw [Q.pendingPrimes_memoryAfter]
      exact Finset.mem_val.mpr hpFin
    rw [hmem] at hpCanon
    exact hpCanon
  · intro hp
    have hpCanon : p ∈ pendingPrimes (Q.memoryAfter S i g) := by
      rw [hmem]
      exact hp
    rw [Q.pendingPrimes_memoryAfter] at hpCanon
    have hpFin := Finset.mem_val.mp hpCanon
    simpa [ResiduePath.pendingAfterPrimes] using hpFin

theorem history_edge_pending_primes_eq (hH : H.Valid) (i : Fin n) (g : P.BigGroup) :
    pendingPrimes ((H.before i.succ).2.2 g) =
      pendingPrimes (deleteMemoryIndices ((H.after i.castSucc).2.2 g)
        (retrievedIndices (H.edge i).2.2.2.2 g)) +
        slotPrimes ((permuteActive (H.edge i).1 (H.after i.castSucc)).2.1 g.val)
          ((H.edge i).2.2.2.2.1 g) := by
  have hraw : rawEdgeValid A (A.pattern (H.edge i).2.2.1) (edgeForward i)
      (H.edge i).2.2.2.1 (permuteActive (H.edge i).1 (H.after i.castSucc))
      (permuteActive (H.edge i).2.1 (H.before i.succ)) (H.edge i).2.2.2.2 :=
    (hH.2.2.2 i).1
  obtain ⟨_, _, _, _, _, hgroups⟩ := hraw
  obtain ⟨_, _, _, _, hmem⟩ := hgroups g
  simp only [permuteActive] at hmem
  have hp := congrArg (pendingPrimes (P := P) (g := g.val)) hmem
  rw [pendingPrimes_translate, pendingPrimes_add, pendingPrimes_stored] at hp
  exact hp

theorem history_edge_store_slots_eq (hH : H.Valid) (hd : H.DistinctBirths)
    (S : LifespanAssignment P n) (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin n) :
    (H.edge i).2.2.2.2.1 = H.toResiduePath.storeSlots S i := by
  classical
  let Q := H.toResiduePath
  let c := (H.edge i).2.2.2.2
  let source := permuteActive (H.edge i).1 (H.after i.castSucc)
  let target := permuteActive (H.edge i).2.1 (H.before i.succ)
  have hsourceLabels : source.2.1 = Q.source i := by
    change P.act (H.edge i).1 (H.after i.castSucc).2.1 =
      P.act (H.edge i).1 (H.before i.castSucc).2.1
    exact congrArg (P.act (H.edge i).1) ((hH.2.2.1 i.castSucc).2.1).symm
  have hraw : rawEdgeValid A (A.pattern (H.edge i).2.2.1) (edgeForward i)
      (H.edge i).2.2.2.1 source target c := by
    simpa [source, target, c] using (hH.2.2.2 i).1
  obtain ⟨_, _, _, _, _, hgroups⟩ := hraw
  have hLiveSource : (liveValues source).Nodup := by
    rw [show liveValues source = liveValues (H.after i.castSucc) from by
      simp [source, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.castSucc).2
  have hPrimeUpdate := history_edge_pending_primes_eq (H := H) hH i
  rw [hsourceLabels] at hPrimeUpdate
  apply funext
  intro g
  obtain ⟨hStoreAllowed, _, _, _, _⟩ := hgroups g
  have hSourceStruct := big_live_structure source hLiveSource g
  have hSourceDisjoint :
      Disjoint (activePrimes (Q.source i) g.val) (pendingPrimes (source.2.2 g)) := by
    rw [← hsourceLabels]
    exact hSourceStruct.2.2
  have hSourceInj : Function.Injective (Q.source i g.val) := by
    intro k l he
    apply hSourceStruct.1
    simpa [hsourceLabels] using he
  apply Finset.ext
  intro j
  have hStoreActual : j ∈ c.1 g ↔
      Q.source i g.val j ∈ pendingPrimes ((H.before i.succ).2.2 g) := by
    constructor
    · intro hj
      rw [hPrimeUpdate g]
      exact Multiset.mem_add.mpr (Or.inr
        ((slotPrimes_mem_iff (Q.source i g.val) (c.1 g) _).2 ⟨j, hj, rfl⟩))
    · intro hp
      rw [hPrimeUpdate g] at hp
      rcases Multiset.mem_add.mp hp with hpDel | hpStore
      · have hpOld : (Q.source i g.val j) ∈ pendingPrimes ((H.after i.castSucc).2.2 g) :=
          Multiset.mem_of_le (pendingPrimes_delete_le ((H.after i.castSucc).2.2 g)
            (retrievedIndices c g)) hpDel
        have hpActive : Q.source i g.val j ∈ activePrimes (Q.source i) g.val :=
          activePrimes_mem_of_index (Q.source i) g.val j
        have hNoMem := (Multiset.disjoint_left.mp hSourceDisjoint hpActive)
        exact False.elim (hNoMem hpOld)
      · obtain ⟨k, hk, hEq⟩ :=
          (slotPrimes_mem_iff (Q.source i g.val) (c.1 g) (Q.source i g.val j)).mp hpStore
        have hkj : k = j := hSourceInj hEq
        subst k
        exact hk
  have hPend := pendingBefore_iff_pendingPrimes Q S i.succ g
    (Q.source i g.val j) ((H.before i.succ).2.2 g) (hm i.succ g).1
  change j ∈ c.1 g ↔ j ∈ Q.storeSlots S i g
  rw [ResiduePath.storeSlots, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hj
    refine ⟨(hStoreAllowed j hj).1, ?_⟩
    exact hPend.mpr (hStoreActual.mp hj)
  · rintro ⟨hshared, hpending⟩
    exact hStoreActual.mpr (hPend.mp hpending)

theorem history_edge_promotion_slots_eq (hH : H.Valid) (hd : H.DistinctBirths)
    (S : LifespanAssignment P n)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin n) :
    (H.edge i).2.2.2.2.2.1 = H.toResiduePath.promotionSlots S i := by
  classical
  let Q := H.toResiduePath
  let c := (H.edge i).2.2.2.2
  let source := permuteActive (H.edge i).1 (H.after i.castSucc)
  let target := permuteActive (H.edge i).2.1 (H.before i.succ)
  have hsourceLabels : source.2.1 = Q.source i := by
    change P.act (H.edge i).1 (H.after i.castSucc).2.1 =
      P.act (H.edge i).1 (H.before i.castSucc).2.1
    exact congrArg (P.act (H.edge i).1) ((hH.2.2.1 i.castSucc).2.1).symm
  have htargetLabels : target.2.1 = Q.target i := rfl
  have hraw : rawEdgeValid A (A.pattern (H.edge i).2.2.1) (edgeForward i)
      (H.edge i).2.2.2.1 source target c := by
    simpa [source, target, c] using (hH.2.2.2 i).1
  obtain ⟨_, _, hcompat, _, _, hgroups⟩ := hraw
  have hLiveSource : (liveValues source).Nodup := by
    rw [show liveValues source = liveValues (H.after i.castSucc) from by
      simp [source, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.castSucc).2
  have hLiveTarget : (liveValues target).Nodup := by
    rw [show liveValues target = liveValues (H.before i.succ) from by
      simp [target, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.succ).1
  have hPrimeUpdate := history_edge_pending_primes_eq (H := H) hH i
  rw [hsourceLabels] at hPrimeUpdate
  have hPrimeUpdate' (g : P.BigGroup) :
      pendingPrimes (target.2.2 g) =
        pendingPrimes (deleteMemoryIndices (source.2.2 g) (retrievedIndices c g)) +
          slotPrimes (Q.source i g.val) (c.1 g) := by
    simpa [source, target, c, permuteActive] using hPrimeUpdate g
  apply funext
  intro g
  obtain ⟨_, hPromotionAllowed, _, hRet, _⟩ := hgroups g
  have hSourceStruct := big_live_structure source hLiveSource g
  have hTargetStruct := big_live_structure target hLiveTarget g
  have hSourceInj : Function.Injective (Q.source i g.val) := by
    intro j k hEq
    apply hSourceStruct.1
    simpa [hsourceLabels] using hEq
  have hTargetInj : Function.Injective (Q.target i g.val) := by
    intro j k hEq
    apply hTargetStruct.1
    simpa [htargetLabels] using hEq
  have hSourceDisjoint :
      Disjoint (activePrimes (Q.source i) g.val) (pendingPrimes (source.2.2 g)) := by
    rw [← hsourceLabels]
    exact hSourceStruct.2.2
  have hTargetDisjoint :
      Disjoint (activePrimes (Q.target i) g.val) (pendingPrimes (target.2.2 g)) := by
    rw [← htargetLabels]
    exact hTargetStruct.2.2
  have hPromActual (j : Fin (J + F.ell)) :
      j ∈ c.2.1 g ↔ Q.target i g.val j ∈ pendingPrimes ((H.after i.castSucc).2.2 g) := by
    constructor
    · intro hj
      let u : {k : Fin (J + F.ell) // k ∈ c.2.1 g} := ⟨j, hj⟩
      have hEntry := (hRet u).1
      have hEntryMem := memoryEntry_mem (source.2.2 g) (c.2.2 g u)
      have hPrimeMem : (memoryEntry (source.2.2 g) (c.2.2 g u)).1 ∈
          pendingPrimes (source.2.2 g) :=
        Multiset.mem_map.mpr ⟨_, hEntryMem, rfl⟩
      rw [hEntry, htargetLabels] at hPrimeMem
      simpa [source, permuteActive] using hPrimeMem
    · intro hp
      have hpSource : Q.target i g.val j ∈ pendingPrimes (source.2.2 g) := by
        simpa [source, permuteActive] using hp
      have hUnshared : ¬ (A.pattern (H.edge i).2.2.1).shared g.val j := by
        intro hs
        have hsame : Q.source i g.val j = Q.target i g.val j := by
          calc
            _ = source.2.1 g.val j := (congrFun (congrFun hsourceLabels g.val) j).symm
            _ = target.2.1 g.val j := hcompat g.val j hs
            _ = _ := congrFun (congrFun htargetLabels g.val) j
        have hpSource : Q.source i g.val j ∈ pendingPrimes ((source.2.2 g)) := by
          rw [hsame]
          exact hpSource
        have hpActive : Q.source i g.val j ∈ activePrimes (Q.source i) g.val :=
          activePrimes_mem_of_index (Q.source i) g.val j
        exact (Multiset.disjoint_left.mp hSourceDisjoint hpActive) hpSource
      obtain ⟨k, hEntryPrime⟩ :=
        (pendingPrime_mem_iff (source.2.2 g) (Q.target i g.val j)).mp hpSource
      have hkRetrieved : k ∈ retrievedIndices c g := by
        by_contra hk
        have hEntryDelete : memoryEntry ((source.2.2 g)) k ∈
            deleteMemoryIndices (source.2.2 g) (retrievedIndices c g) :=
          (memoryEntry_mem_delete_iff ((source.2.2 g)) (retrievedIndices c g)
            hSourceStruct.2.1 k).2 hk
        have hpDelete : (memoryEntry ((source.2.2 g)) k).1 ∈
            pendingPrimes (deleteMemoryIndices (source.2.2 g) (retrievedIndices c g)) :=
          Multiset.mem_map.mpr ⟨_, hEntryDelete, rfl⟩
        have hpTarget : Q.target i g.val j ∈ pendingPrimes (target.2.2 g) := by
          rw [hPrimeUpdate' g]
          exact Multiset.mem_add.mpr (Or.inl (by simpa [hEntryPrime] using hpDelete))
        have hpTargetActive : Q.target i g.val j ∈ activePrimes (Q.target i) g.val :=
          activePrimes_mem_of_index (Q.target i) g.val j
        exact (Multiset.disjoint_left.mp hTargetDisjoint hpTargetActive) hpTarget
      change k ∈ Finset.univ.image (c.2.2 g) at hkRetrieved
      rcases Finset.mem_image.mp hkRetrieved with ⟨u, _, hidx⟩
      have hTargetEq : Q.target i g.val u.val = Q.target i g.val j := by
        calc
          _ = target.2.1 g.val u.val := (congrFun (congrFun htargetLabels g.val) u.val).symm
          _ = (memoryEntry ((source.2.2 g)) (c.2.2 g u)).1 := by
            exact (hRet u).1.symm
          _ = (memoryEntry ((source.2.2 g)) k).1 :=
            congrArg (fun a => (memoryEntry ((source.2.2 g)) a).1) hidx
          _ = Q.target i g.val j := hEntryPrime
      have huEq : u.val = j := hTargetInj hTargetEq
      simpa [huEq] using u.property
  apply Finset.ext
  intro j
  have hPendJ := pendingAfter_iff_pendingPrimes Q S i.castSucc g
    (Q.target i g.val j) ((H.after i.castSucc).2.2 g) (hm i.castSucc g).2
  have hPendFin : Q.target i g.val j ∈ Q.pendingAfterPrimes S i.castSucc g ↔
      Q.target i g.val j ∈ pendingPrimes ((H.after i.castSucc).2.2 g) := by
    exact Iff.trans (by simp [ResiduePath.pendingAfterPrimes]) hPendJ
  change j ∈ c.2.1 g ↔ j ∈ Q.promotionSlots S i g
  rw [ResiduePath.promotionSlots, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hj
    refine ⟨(hPromotionAllowed j hj), ?_⟩
    exact hPendFin.mpr (hPromActual j |>.mp hj)
  · rintro ⟨_, hpending⟩
    exact hPromActual j |>.mpr (hPendFin.mp hpending)

theorem memoryEntry_cast_eq {g : P.Group} {z w : P.Memory g} (h : z = w)
    (i : Fin z.card) :
    memoryEntry w (Fin.cast (congrArg Multiset.card h) i) = memoryEntry z i := by
  cases h
  rfl

theorem history_edge_promotion_index_eq (hH : H.Valid) (hd : H.DistinctBirths)
    (S : LifespanAssignment P n)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (hProm : ∀ i, (H.edge i).2.2.2.2.2.1 = H.toResiduePath.promotionSlots S i)
    (i : Fin n) (g : P.BigGroup)
    (j : {j : Fin (J + F.ell) // j ∈ (H.edge i).2.2.2.2.2.1 g}) :
    (H.edge i).2.2.2.2.2.2 g j =
      Fin.cast (congrArg Multiset.card (hm i.castSucc g).2)
        (H.toResiduePath.promotionIndex S i g ⟨j.val, by
          rw [← congrFun (hProm i) g]
          exact j.property⟩) := by
  classical
  let Q := H.toResiduePath
  let c := (H.edge i).2.2.2.2
  let source := permuteActive (H.edge i).1 (H.after i.castSucc)
  let target := permuteActive (H.edge i).2.1 (H.before i.succ)
  have htargetLabels : target.2.1 = Q.target i := rfl
  have hraw : rawEdgeValid A (A.pattern (H.edge i).2.2.1) (edgeForward i)
      (H.edge i).2.2.2.1 source target c := by
    simpa [source, target, c] using (hH.2.2.2 i).1
  obtain ⟨_, _, _, _, _, hgroups⟩ := hraw
  obtain ⟨_, _, _, hRet, _⟩ := hgroups g
  have hLiveSource : (liveValues source).Nodup := by
    rw [show liveValues source = liveValues (H.after i.castSucc) from by
      simp [source, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.castSucc).2
  have hSourceStruct := big_live_structure source hLiveSource g
  have hjCan : j.val ∈ Q.promotionSlots S i g := by
    rw [← congrFun (hProm i) g]
    exact j.property
  let jCan : {k : Fin (J + F.ell) // k ∈ Q.promotionSlots S i g} :=
    ⟨j.val, hjCan⟩
  have hPrimeEq :
      (memoryEntry ((H.after i.castSucc).2.2 g) (c.2.2 g j)).1 =
        (memoryEntry ((H.after i.castSucc).2.2 g)
          (Fin.cast (congrArg Multiset.card (hm i.castSucc g).2)
            (Q.promotionIndex S i g jCan))).1 := by
    calc
      _ = Q.target i g.val j.val := by
        simpa [source, target, c, htargetLabels, permuteActive, Q,
          MemoryHistory.toResiduePath, ResiduePath.target] using (hRet j).1
      _ = (memoryEntry (Q.memoryAfter S i.castSucc g)
          (Q.promotionIndex S i g jCan)).1 :=
        (Q.promotionIndex_spec S i g jCan).symm
      _ = _ := by
        rw [memoryEntry_cast_eq (hm i.castSucc g).2 (Q.promotionIndex S i g jCan)]
  exact memoryEntry_prime_injective ((H.after i.castSucc).2.2 g)
    hSourceStruct.2.1 hPrimeEq

def finsetSubtypeCast {α : Type*} {s t : Finset α} (h : s = t)
    (x : {x // x ∈ s}) : {x // x ∈ t} := ⟨x.val, h ▸ x.property⟩

theorem transferChoice_heq_of_components {M : ℕ}
    {s s' : P.MemoryState M} (c : TransferChoice s) (d : TransferChoice s')
    (hMem : s.2.2 = s'.2.2) (hStore : c.1 = d.1) (hProm : c.2.1 = d.2.1)
    (hIndex : ∀ g (j : {j : Fin M // j ∈ c.2.1 g}),
      c.2.2 g j = Fin.cast (congrArg Multiset.card (congrFun hMem g)).symm
        (d.2.2 g (finsetSubtypeCast (congrFun hProm g) j))) : HEq c d := by
  rcases s with ⟨sSmall, sLabels, sMem⟩
  rcases s' with ⟨sSmall', sLabels', sMem'⟩
  rcases c with ⟨cStore, ⟨cPromotion, cIndex⟩⟩
  rcases d with ⟨dStore, ⟨dPromotion, dIndex⟩⟩
  cases hStore
  cases hProm
  cases hMem
  have hindex : cIndex = dIndex := by
    funext g j
    simpa [finsetSubtypeCast] using hIndex g j
  let IndexFamily : ((g : P.BigGroup) → Finset (Fin M)) → Type := fun B =>
    (g : P.BigGroup) → (j : {j : Fin M // j ∈ B g}) → Fin (sMem g).card
  have hmiddle : (Sigma.mk cPromotion cIndex : Sigma IndexFamily) =
      Sigma.mk cPromotion dIndex := by
    rw [hindex]
  have hchoice : (Prod.mk cStore (Sigma.mk cPromotion cIndex) :
      TransferChoice (sSmall, sLabels, sMem)) =
      Prod.mk cStore (Sigma.mk cPromotion dIndex) := congrArg (Prod.mk cStore) hmiddle
  exact heq_of_eq hchoice

theorem history_edge_transfer_choice_heq (hH : H.Valid) (hd : H.DistinctBirths)
    (S : LifespanAssignment P n) (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin n) :
    HEq (H.edge i).2.2.2.2
      (H.toResiduePath.reconstructedTransferChoice S (H.before 0).1 i) := by
  classical
  let Q := H.toResiduePath
  let c := (H.edge i).2.2.2.2
  let d := Q.reconstructedTransferChoice S (H.before 0).1 i
  have hStore := history_edge_store_slots_eq (H := H) hH hd S hS hm i
  have hPromAll : ∀ e, (H.edge e).2.2.2.2.2.1 = Q.promotionSlots S e :=
    fun e => history_edge_promotion_slots_eq (H := H) hH hd S hm e
  have hProm := hPromAll i
  have hSourceMem : ((H.after i.castSucc).2.2) = (Q.memoryAfter S i.castSucc) := by
    funext g
    exact (hm i.castSucc g).2.symm
  have hIndex (g : P.BigGroup) (j : {j : Fin (J + F.ell) // j ∈ c.2.1 g}) :
      c.2.2 g j =
        Fin.cast (congrArg Multiset.card (congrFun hSourceMem g)).symm
          (d.2.2 g (finsetSubtypeCast (congrFun hProm g) j)) := by
    have he := history_edge_promotion_index_eq (H := H) hH hd S hm hPromAll i g j
    simpa [Q, c, d, ResiduePath.reconstructedTransferChoice, finsetSubtypeCast] using he
  exact transferChoice_heq_of_components c d hSourceMem hStore hProm hIndex

universe u v

theorem prod_heq_of_components {α α' : Type u} {β β' : Type v}
    (a : α) (b : β) (a' : α') (b' : β')
    (ha : HEq a a') (hb : HEq b b') : HEq (a, b) (a', b') := by
  cases ha
  cases hb
  rfl

theorem edgeChoice_heq_of_fields {s s' : P.MemoryState (J + F.ell)}
    (e : EdgeChoice A s) (f : EdgeChoice A s')
    (hsource : e.1 = f.1) (htarget : e.2.1 = f.2.1)
    (hpattern : e.2.2.1 = f.2.2.1) (hfree : e.2.2.2.1 = f.2.2.2.1)
    (htransfer : HEq e.2.2.2.2 f.2.2.2.2) : HEq e f :=
  prod_heq_of_components _ _ _ _ (heq_of_eq hsource)
    (prod_heq_of_components _ _ _ _ (heq_of_eq htarget)
      (prod_heq_of_components _ _ _ _ (heq_of_eq hpattern)
        (prod_heq_of_components _ _ _ _ (heq_of_eq hfree) htransfer)))

theorem history_edge_choice_heq (hH : H.Valid) (hd : H.DistinctBirths)
    (S : LifespanAssignment P n) (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin n) :
    HEq (H.edge i)
      ((H.toResiduePath.reconstructedHistory S hS (H.before 0).1).edge i) := by
  have htransfer := history_edge_transfer_choice_heq (H := H) hH hd S hS hm i
  exact edgeChoice_heq_of_fields (H.edge i)
    ((H.toResiduePath.reconstructedHistory S hS (H.before 0).1).edge i)
    rfl rfl rfl rfl htransfer

theorem HistoryReconstructionTask_proof : HistoryReconstructionTask := by
  classical
  intro hClass hAnchor F P J m n A H hn hH hd hk
  let Q := H.toResiduePath
  obtain ⟨S, hS, hm⟩ := hClass hAnchor F P J m n A H hH hd
  have hy := initial_small_compatible (H := H) hn hH
  let K := Q.reconstructedHistory S hS (H.before 0).1
  have hbefore : K.before = H.before := funext fun i =>
    reconstructed_before_eq (H := H) hH S hS hm i
  have hafter : K.after = H.after := funext fun i =>
    reconstructed_after_eq (H := H) hH S hS hm i
  obtain ⟨sigma, hGhost⟩ :=
    reconstructed_ghost_reorder_exists (H := H) hH hd S hS hm
  let K' := K.reorderBatches sigma
  have hbefore' : H.before = K'.before := by
    simpa [K', MemoryHistory.reorderBatches] using hbefore.symm
  have hafter' : H.after = K'.after := by
    simpa [K', MemoryHistory.reorderBatches] using hafter.symm
  have hghost' : ∀ i, HEq (H.ghost i) (K'.ghost i) := by
    intro i
    simpa [K', MemoryHistory.reorderBatches] using hGhost i
  have hedge' : ∀ i, HEq (H.edge i) (K'.edge i) := by
    intro i
    simpa [K', MemoryHistory.reorderBatches] using
      (history_edge_choice_heq (H := H) hH hd S hS hm i)
  refine ⟨S, hS, hy, ⟨sigma, ?_⟩⟩
  exact memoryHistory_eq_of_fields hbefore' hafter' hghost' hedge'


end Erdos821.S2Hist

end

end

-- Source module Erdos821.S2Resid.ResidueFactorization
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Resid

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel absoluteScaledMemoryGhostKernel MemoryHistory MemoryHistory.mk.injEq ghostBirthCount ghostChoiceValid GhostChoice MemoryHistory.Weight MemoryHistory.totalGhostBirths memoryGhostKernel MemoryHistory.freshTargetSlots MemoryHistory.initialBirthValues MemoryHistory.ghostBirthValues MemoryHistory.freshBirthValues

variable (P : PrimeGroups)

theorem sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (f : ∀ i, α i → ℝ) :
    (∑ x : (i : ι) → α i, ∏ i, f i (x i)) = ∏ i, ∑ a : α i, f i a := by
  classical
  simpa using
    (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (α i))) f).symm

theorem uniform_pi_average {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (f : ∀ i, α i → ℝ) :
    (Fintype.card ((i : ι) → α i) : ℝ)⁻¹ *
        ∑ x : (i : ι) → α i, ∏ i, f i (x i) =
      ∏ i, ((Fintype.card (α i) : ℝ)⁻¹ * ∑ a : α i, f i a) := by
  classical
  rw [sum_pi_prod, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib,
    Finset.prod_mul_distrib]

theorem uniform_product_average {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → ℝ) (g : β → ℝ) :
    (Fintype.card (α × β) : ℝ)⁻¹ *
        ∑ z : α × β, f z.1 * g z.2 =
      ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a) *
        ((Fintype.card β : ℝ)⁻¹ * ∑ b : β, g b) := by
  classical
  have hcardA : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ‹Nonempty α›
  have hcardB : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ‹Nonempty β›
  have hsum :
      (∑ z : α × β, f z.1 * g z.2) =
        (∑ a : α, f a) * ∑ b : β, g b := by
    calc
      (∑ z : α × β, f z.1 * g z.2) =
          ∑ a : α, ∑ b : β, f a * g b := by
        rw [Fintype.sum_prod_type]
      _ = ∑ a : α, f a * ∑ b : β, g b := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.mul_sum]
      _ = (∑ a : α, f a) * ∑ b : β, g b := by
        rw [← Finset.sum_mul]
  rw [Fintype.card_prod, Nat.cast_mul, hsum]
  have hA : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcardA)
  have hB : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcardB)
  field_simp [hA, hB]

theorem edge_product_formula (n : ℕ) (f : Fin (n + 2) → ℝ) :
    (∏ e : Fin (n + 1), f e.castSucc * f e.succ) =
      f 0 * f (Fin.last (n + 1)) * ∏ i : Fin n, f i.succ.castSucc ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htail :
        (∏ e : Fin (n + 1), f e.succ.castSucc * f e.succ.succ) =
          f 1 * f (Fin.last (n + 2)) *
            ∏ i : Fin n, f (i.succ.castSucc).succ ^ 2 := by
      have h := ih (fun i : Fin (n + 2) => f i.succ)
      calc
        (∏ e : Fin (n + 1), f e.succ.castSucc * f e.succ.succ) =
            ∏ e : Fin (n + 1), f e.castSucc.succ * f e.succ.succ := by
          apply Finset.prod_congr rfl
          intro e he
          congr 1
        _ = f 1 * f (Fin.last (n + 2)) *
              ∏ i : Fin n, f (i.succ.castSucc).succ ^ 2 := by
          simpa only [Fin.succ_zero_eq_one, Fin.succ_last] using h
    calc
      (∏ e : Fin (n + 2), f e.castSucc * f e.succ) =
          (f 0 * f 1) *
            ∏ e : Fin (n + 1), f e.succ.castSucc * f e.succ.succ := by
        rw [Fin.prod_univ_succ]
        simp
      _ = (f 0 * f 1) *
            (f 1 * f (Fin.last (n + 2)) *
              ∏ i : Fin n, f (i.succ.castSucc).succ ^ 2) := by
        rw [htail]
      _ = f 0 * f (Fin.last (n + 2)) *
            ∏ i : Fin (n + 1), f i.succ.castSucc ^ 2 := by
        rw [Fin.prod_univ_succ]
        have hOne : (Fin.succ (0 : Fin (n + 1))).castSucc =
            Fin.succ (0 : Fin (n + 2)) := by
          apply Fin.ext
          rfl
        have hidx (i : Fin n) : i.succ.castSucc.succ = i.succ.succ.castSucc := by
          apply Fin.ext
          rfl
        have hprod :
            (∏ i : Fin n, f i.succ.castSucc.succ ^ 2) =
              ∏ i : Fin n, f i.succ.succ.castSucc ^ 2 := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [hidx i]
        rw [hOne, hprod]
        simp only [Fin.succ_zero_eq_one]
        ring_nf

theorem zmod_finEquiv_val {p : ℕ} [NeZero p] (z : Fin p) :
    ZMod.finEquiv p z = (z.val : ZMod p) := by
  cases p with
  | zero => exact Fin.elim0 z
  | succ n => exact (Fin.cast_val_eq_self z).symm

def pointResidueFactor {n : ℕ} (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p : ℕ) (r : ZMod p) : ℝ :=
  ∏ i : Fin (n + 1),
    if p ∈ active i then (if r + (h i : ZMod p) = 0 then 1 else 0)
    else if r + (h i : ZMod p) = 0 then q i else 1

def onePrimePointFactor {n p : ℕ} (eta : Fin n → ℝ)
    (h : Fin n → ZMod p) (active : Finset (Fin n)) (r : ZMod p) : ℝ :=
  ∏ i : Fin n,
    if i ∈ active then (if r + h i = 0 then 1 else 0)
    else 1 - eta i * (if r + h i = 0 then 1 else 0)

theorem pointResidueFactor_fin {n : ℕ} (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    {p : ℕ} [NeZero p] (z : Fin p) :
    pointResidueFactor q h active p (ZMod.finEquiv p z) =
      ∏ i : Fin (n + 1),
        if p ∈ active i then (if (p : ℤ) ∣ (z.val : ℤ) + h i then 1 else 0)
        else if (p : ℤ) ∣ (z.val : ℤ) + h i then q i else 1 := by
  classical
  unfold pointResidueFactor
  apply Finset.prod_congr rfl
  intro i hi
  have hcast : ((z.val : ℤ) + h i : ZMod p) =
      (z.val : ZMod p) + (h i : ZMod p) := by
    simp [Int.cast_add, Int.cast_natCast]
  have hhit : ZMod.finEquiv p z + (h i : ZMod p) = 0 ↔
      (p : ℤ) ∣ (z.val : ℤ) + h i := by
    rw [zmod_finEquiv_val, ← hcast]
    simpa only [Int.cast_add] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) + h i) p)
  by_cases ha : p ∈ active i <;> simp [ha, hhit]

def globalPrime (g : P.Group) (p : P.Prime g) : P.GroupPrime :=
  ⟨p.val, by
    change p.val ∈ Finset.univ.biUnion P.primes
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, p.property⟩⟩

noncomputable def groupOfPrime (p : P.GroupPrime) : P.Group := by
  classical
  let hp : ∃ g : P.Group, p.val ∈ P.primes g := by
    rcases Finset.mem_biUnion.mp p.property with ⟨g, _, hg⟩
    exact ⟨g, hg⟩
  exact Classical.choose hp

theorem groupOfPrime_spec (p : P.GroupPrime) :
    p.val ∈ P.primes (groupOfPrime P p) := by
  classical
  exact Classical.choose_spec (show ∃ g : P.Group, p.val ∈ P.primes g from by
    rcases Finset.mem_biUnion.mp p.property with ⟨g, _, hg⟩
    exact ⟨g, hg⟩)

theorem groupOfPrime_eq (p : P.GroupPrime) (g : P.Group) (hp : p.val ∈ P.primes g) :
    groupOfPrime P p = g := by
  classical
  by_contra hne
  have hd := P.disjoint (groupOfPrime P p) g hne
  exact (Finset.disjoint_left.mp hd) (groupOfPrime_spec P p) hp

noncomputable def groupPrimeEquiv : P.GroupPrime ≃ Σ g : P.Group, P.Prime g where
  toFun p := ⟨groupOfPrime P p, ⟨p.val, groupOfPrime_spec P p⟩⟩
  invFun gp := globalPrime P gp.1 gp.2
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv gp := by
    rcases gp with ⟨g, p⟩
    let q : P.GroupPrime := globalPrime P g p
    have hg : groupOfPrime P q = g := groupOfPrime_eq P q g p.property
    apply Sigma.mk.inj_iff.mpr
    refine ⟨hg, ?_⟩
    apply (Subtype.heq_iff_coe_eq (by
      intro x
      have hiff := congrArg (fun k : P.Group => x ∈ P.primes k) hg
      exact ⟨hiff.mp, hiff.mpr⟩)).2
    rfl

abbrev GroupResidues := (g : P.Group) → (p : P.Prime g) → ZMod p.val
abbrev BigGroupResidues := (g : P.BigGroup) → (p : P.Prime g.val) → ZMod p.val

def groupResiduePathFactor {n : ℕ} (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (r : GroupResidues P) : ℝ :=
  ∏ g : P.Group, ∏ p : P.Prime g, pointResidueFactor q h active p.val (r g p)

theorem active_mem_iff {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1)) :
    p.val ∈ Q.active i ↔ i ∈ Q.activeVisits g p := by
  classical
  constructor
  · intro hp
    obtain ⟨g', -, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp
    have hgroup : g' = g.val := by
      by_contra hne
      have hd := P.disjoint g' g.val hne
      have h₁ : p.val ∈ P.primes g' := by
        rw [← hj]
        exact (Q.labels i g' j).property
      exact (Finset.disjoint_left.mp hd) h₁ p.property
    subst g'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change ∃ j' : Fin (J + F.ell), Q.labels i g.val j' = p
    refine ⟨j, ?_⟩
    exact Subtype.ext hj
  · intro hi
    have hi' : ∃ j : Fin (J + F.ell), Q.labels i g.val j = p := by
      simpa [Erdos821.S2Core.ResiduePath.activeVisits] using hi
    obtain ⟨j, hj⟩ := hi'
    apply Finset.mem_biUnion.mpr
    refine ⟨g.val, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val hj

theorem pointResidueFactor_eq_onePrimePointFactor {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (g : P.BigGroup) (p : P.Prime g.val) (r : ZMod p.val) :
    pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val r =
      onePrimePointFactor (eta F n) (fun i => (Q.offset i : ZMod p.val))
        (Q.activeVisits g p) r := by
  classical
  apply Finset.prod_congr rfl
  intro i hi
  have hactive := active_mem_iff P Q g p i
  by_cases ha : p.val ∈ Q.active i
  · have hv : i ∈ Q.activeVisits g p := hactive.mp ha
    by_cases hh : r + (Q.offset i : ZMod p.val) = 0 <;>
      simp [pointResidueFactor, onePrimePointFactor, ha, hv, hh]
  · have hv : i ∉ Q.activeVisits g p := fun hi => ha (hactive.mpr hi)
    by_cases hh : r + (Q.offset i : ZMod p.val) = 0 <;>
      simp [pointResidueFactor, onePrimePointFactor, ha, hv, hh, eta] <;> ring

noncomputable def primeCoordinateEquiv (p : P.GroupPrime) :
    Fin p.val ≃ ZMod ((groupPrimeEquiv P p).2.val) := by
    let g := groupOfPrime P p
    let hp : P.Prime g := ⟨p.val, groupOfPrime_spec P p⟩
    letI := P.primeNeZero g hp
    exact (ZMod.finEquiv p.val).toEquiv

noncomputable def residuesEquivSigma : P.Residues ≃
    ((gp : Σ g : P.Group, P.Prime g) → ZMod gp.2.val) :=
  (groupPrimeEquiv P).piCongr (primeCoordinateEquiv P)

noncomputable def residuesEquivGroup : P.Residues ≃ GroupResidues P :=
  (residuesEquivSigma P).trans
    (Equiv.piCurry (fun (g : P.Group) (p : P.Prime g) => ZMod p.val))

theorem residuesEquivSigma_apply (y : P.Residues) (p : P.GroupPrime) :
    residuesEquivSigma P y (groupPrimeEquiv P p) = primeCoordinateEquiv P p (y p) := by
  simpa [residuesEquivSigma] using
    (Equiv.piCongr_apply_apply
      (Z := fun gp : Σ g : P.Group, P.Prime g => ZMod gp.2.val)
      (groupPrimeEquiv P) (primeCoordinateEquiv P) y p)

theorem residuesEquivGroup_apply (y : P.Residues) (g : P.Group) (p : P.Prime g) :
    residuesEquivGroup P y g p = residuesEquivSigma P y ⟨g, p⟩ := by
  rfl

theorem groupResiduePathFactor_eq_residuePathFactor {n : ℕ}
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (y : P.Residues) :
    groupResiduePathFactor P q h active (residuesEquivGroup P y) =
      P.residuePathFactor n q h active y := by
  classical
  unfold groupResiduePathFactor
  rw [← Fintype.prod_sigma']
  calc
    (∏ gp : Σ g : P.Group, P.Prime g,
        pointResidueFactor q h active gp.2.val
          (residuesEquivGroup P y gp.1 gp.2)) =
        ∏ gp : Σ g : P.Group, P.Prime g,
          pointResidueFactor q h active gp.2.val (residuesEquivSigma P y gp) := by
      apply Finset.prod_congr rfl
      intro gp hgp
      rw [residuesEquivGroup_apply]
    _ = ∏ p : P.GroupPrime,
          pointResidueFactor q h active p.val
            (residuesEquivSigma P y (groupPrimeEquiv P p)) := by
      exact ((groupPrimeEquiv P).prod_comp
        (fun gp : Σ g : P.Group, P.Prime g =>
          pointResidueFactor q h active gp.2.val (residuesEquivSigma P y gp))).symm
    _ = ∏ p : P.GroupPrime,
          pointResidueFactor q h active p.val
            (primeCoordinateEquiv P p (y p)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [residuesEquivSigma_apply]
    _ = P.residuePathFactor n q h active y := by
      unfold PrimeGroups.residuePathFactor
      apply Finset.prod_congr rfl
      intro p hp
      let gp := groupPrimeEquiv P p
      letI : NeZero p.val := ⟨(P.prime gp.1 gp.2.val gp.2.property).ne_zero⟩
      change pointResidueFactor q h active p.val
        (ZMod.finEquiv p.val (y p)) = _
      exact pointResidueFactor_fin q h active (p := p.val) (z := y p)

noncomputable def groupResiduesSplit : GroupResidues P ≃
    P.SmallResidues × BigGroupResidues P where
  toFun r := (fun g p => r g.val p, fun g p => r g.val p)
  invFun z g p := by
    by_cases hb : P.big g = false
    · exact z.1 ⟨g, hb⟩ p
    · have ht : P.big g = true := by
        cases h : P.big g <;> simp_all
      exact z.2 ⟨g, ht⟩ p
  left_inv r := by
    funext g
    funext p
    by_cases hb : P.big g = false
    · simp [hb]
    · have ht : P.big g = true := by
        cases h : P.big g <;> simp_all
      simp [hb]
  right_inv z := by
    rcases z with ⟨s, b⟩
    apply Prod.ext
    · funext g
      funext p
      simp [g.property]
    · funext g
      funext p
      simp [g.property]

noncomputable def groupSplitEquiv : P.Group ≃ P.SmallGroup ⊕ P.BigGroup where
  toFun g := by
    by_cases hg : P.big g = false
    · exact Sum.inl ⟨g, hg⟩
    · have ht : P.big g = true := by
        cases h : P.big g <;> simp_all
      exact Sum.inr ⟨g, ht⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv g := by
    by_cases hg : P.big g = false
    · simp [hg]
    · have ht : P.big g = true := by
        cases h : P.big g <;> simp_all
      simp [hg]
  right_inv s := by
    cases s with
    | inl g => simp [g.property]
    | inr g => simp [g.property]

def smallResiduePathFactor {n : ℕ} (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (s : P.SmallResidues) : ℝ :=
  ∏ g : P.SmallGroup, ∏ p : P.Prime g.val,
    pointResidueFactor q h active p.val (s g p)

def smallActiveLabelSet {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (i : Fin (n + 1)) (g : P.SmallGroup) : Finset (P.Prime g.val) :=
  Finset.univ.image (fun j : Fin (J + F.ell) => Q.labels i g.val j)

def smallHitSet {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (y : P.SmallResidues) (i : Fin (n + 1)) (g : P.SmallGroup) :
    Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p =>
    Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0)

def smallGroupVisitFactor {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (y : P.SmallResidues) (i : Fin (n + 1)) (g : P.SmallGroup) : ℝ :=
  ∏ p : P.Prime g.val,
    if p.val ∈ Q.active i then
      (if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then 1 else 0)
    else if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then
      visitQ F.q n i else 1

theorem active_mem_iff_smallActiveLabelSet {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (i : Fin (n + 1)) (g : P.SmallGroup) (p : P.Prime g.val) :
    p.val ∈ Q.active i ↔ p ∈ smallActiveLabelSet P Q i g := by
  classical
  constructor
  · intro hp
    obtain ⟨g', -, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp
    have hgroup : g' = g.val := by
      by_contra hne
      have hd := P.disjoint g' g.val hne
      have h₁ : p.val ∈ P.primes g' := by
        rw [← hj]
        exact (Q.labels i g' j).property
      exact (Finset.disjoint_left.mp hd) h₁ p.property
    subst g'
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    exact Subtype.ext hj
  · intro hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp
    apply Finset.mem_biUnion.mpr
    refine ⟨g.val, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩

theorem smallCompatible_iff_labels_hit {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) :
    Q.SmallCompatible y ↔
      ∀ i (g : P.SmallGroup) (j : Fin (J + F.ell)),
        Erdos821.S2Core.translateSmallResidues (Q.offset i) y g (Q.labels i g.val j) = 0 := by
  constructor
  · intro hy i g j
    exact (hy i g).2 j
  · intro hh i g
    exact ⟨hq.1 i g.val, hh i g⟩

theorem smallGroupVisitFactor_eq_pow {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (i : Fin (n + 1)) (g : P.SmallGroup) :
    smallGroupVisitFactor P Q y i g =
      (visitQ F.q n i) ^
        ((smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card) := by
  classical
  let T := smallActiveLabelSet P Q i g
  let U := smallHitSet P Q y i g
  have hTU : T ⊆ U := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (smallCompatible_iff_labels_hit P Q hq y).mp hcompat i g j⟩
  have hfactor : smallGroupVisitFactor P Q y i g =
      ∏ p : P.Prime g.val, if p ∈ U \ T then visitQ F.q n i else 1 := by
    unfold smallGroupVisitFactor
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hT : p ∈ T
    · have hA : p.val ∈ Q.active i :=
        (active_mem_iff_smallActiveLabelSet P Q i g p).2 hT
      have hU : p ∈ U := hTU hT
      have hhit := (Finset.mem_filter.mp hU).2
      simp [T, U, hA, hU, hT, hhit]
    · have hA : p.val ∉ Q.active i := fun hA => hT
        ((active_mem_iff_smallActiveLabelSet P Q i g p).1 hA)
      by_cases hU : p ∈ U
      · have hhit := (Finset.mem_filter.mp hU).2
        simp [T, U, hA, hU, hT, hhit]
      · by_cases hzero :
          Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0
        · exact False.elim (hU
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩))
        · simp [T, U, hA, hU, hT, hzero]
  rw [hfactor, Fintype.prod_ite_mem]
  exact Finset.prod_eq_pow_card (by intro p hp; rfl)

theorem smallOmega_eq_active_plus_unmarked {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (i : Fin (n + 1)) :
    Erdos821.S2Core.smallOmega (Erdos821.S2Core.translateSmallResidues (Q.offset i) y) =
      (J + F.ell) * Fintype.card P.SmallGroup +
        ∑ g : P.SmallGroup,
          (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card := by
  classical
  let T : (g : P.SmallGroup) → Finset (P.Prime g.val) := fun g =>
    smallActiveLabelSet P Q i g
  let U : (g : P.SmallGroup) → Finset (P.Prime g.val) := fun g =>
    smallHitSet P Q y i g
  have hTU (g : P.SmallGroup) : T g ⊆ U g := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (smallCompatible_iff_labels_hit P Q hq y).mp hcompat i g j⟩
  have hcardT (g : P.SmallGroup) : (T g).card = J + F.ell := by
    dsimp [T, smallActiveLabelSet]
    rw [Finset.card_image_of_injective _ (hq.1 i g.val)]
    simp
  calc
    Erdos821.S2Core.smallOmega (Erdos821.S2Core.translateSmallResidues (Q.offset i) y) =
        ∑ g : P.SmallGroup, (U g).card := by
      simp [Erdos821.S2Core.smallOmega, U, smallHitSet,
        Erdos821.S2Core.translateSmallResidues]
    _ = (∑ g : P.SmallGroup, (T g).card) +
          ∑ g : P.SmallGroup, (U g \ T g).card := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g hg
      have hc := Finset.card_sdiff_add_card_eq_card (hTU g)
      omega
    _ = (J + F.ell) * Fintype.card P.SmallGroup +
          ∑ g : P.SmallGroup, (U g \ T g).card := by
      have hsum : (∑ g : P.SmallGroup, (T g).card) =
          Fintype.card P.SmallGroup * (J + F.ell) := by
        simp [hcardT]
      rw [hsum]
      congr 1
      exact Nat.mul_comm _ _

def smallVisitPathFactor {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (y : P.SmallResidues) (i : Fin (n + 1)) : ℝ :=
  ∏ g : P.SmallGroup, smallGroupVisitFactor P Q y i g

theorem smallVisitPathFactor_eq_pow {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (i : Fin (n + 1)) :
    smallVisitPathFactor P Q y i =
      (visitQ F.q n i) ^
        (∑ g : P.SmallGroup,
          (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card) := by
  classical
  unfold smallVisitPathFactor
  calc
    (∏ g : P.SmallGroup, smallGroupVisitFactor P Q y i g) =
        ∏ g : P.SmallGroup, (visitQ F.q n i) ^
          (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card := by
      apply Finset.prod_congr rfl
      intro g hg
      exact smallGroupVisitFactor_eq_pow P Q hq y hcompat i g
    _ = (visitQ F.q n i) ^
          (∑ g : P.SmallGroup,
            (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card) := by
      simpa using
        (Finset.prod_pow_eq_pow_sum (Finset.univ : Finset P.SmallGroup)
          (fun g => (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card)
          (visitQ F.q n i))

theorem smallResiduePathFactor_eq_visitProduct {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (y : P.SmallResidues) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      ∏ i : Fin (n + 1), smallVisitPathFactor P Q y i := by
  classical
  unfold smallResiduePathFactor smallVisitPathFactor smallGroupVisitFactor
    pointResidueFactor
  let f : (g : P.SmallGroup) → (p : P.Prime g.val) → Fin (n + 1) → ℝ :=
    fun g p i =>
      if p.val ∈ Q.active i then
        if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then 1 else 0
      else if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then
        visitQ F.q n i else 1
  change (∏ g : P.SmallGroup, ∏ p : P.Prime g.val, ∏ i : Fin (n + 1), f g p i) =
    ∏ i : Fin (n + 1), ∏ g : P.SmallGroup, ∏ p : P.Prime g.val, f g p i
  calc
    (∏ g : P.SmallGroup, ∏ p : P.Prime g.val, ∏ i : Fin (n + 1), f g p i) =
        ∏ k : Σ g : P.SmallGroup, P.Prime g.val, ∏ i : Fin (n + 1), f k.1 k.2 i := by
          rw [← Fintype.prod_sigma']
    _ = ∏ i : Fin (n + 1), ∏ k : Σ g : P.SmallGroup, P.Prime g.val,
          f k.1 k.2 i := by
      exact Finset.prod_comm
    _ = ∏ i : Fin (n + 1), ∏ g : P.SmallGroup, ∏ p : P.Prime g.val, f g p i := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [← Fintype.prod_sigma']

theorem smallDamping_eq_unmarked_rpow {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (i : Fin (n + 1)) :
    Erdos821.S2Core.smallDamping F J
        (Erdos821.S2Core.translateSmallResidues (Q.offset i) y) =
      F.q ^ (((∑ g : P.SmallGroup,
        (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card : ℕ) : ℝ) / 2) := by
  unfold Erdos821.S2Core.smallDamping
  rw [smallOmega_eq_active_plus_unmarked P Q hq y hcompat i]
  congr 1
  push_cast
  ring

theorem rpow_half_nat_sq (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    (q ^ ((k : ℝ) / 2)) ^ 2 = q ^ k := by
  rw [← Real.rpow_natCast q k,
    ← Real.rpow_natCast (q ^ ((k : ℝ) / 2)) 2,
    ← Real.rpow_mul hq]
  congr 1
  ring

theorem sqrt_nat_pow_eq_rpow_half (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    (Real.sqrt q) ^ k = q ^ ((k : ℝ) / 2) := by
  rw [← Real.rpow_natCast (Real.sqrt q) k, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hq]
  congr 1
  ring

theorem prod_fin_endpoints (m : ℕ) {α : Type*} [CommMonoid α]
    (f : Fin (m + 2) → α) :
    (∏ i : Fin (m + 2), f i) =
      f 0 * f (Fin.last (m + 1)) * ∏ i : Fin m, f i.succ.castSucc := by
  have hprod :
      (∏ i : Fin m, f i.castSucc.succ) = ∏ i : Fin m, f i.succ.castSucc := by
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := by
    apply Fin.ext
    rfl
  calc
    (∏ i : Fin (m + 2), f i) =
        f 0 * ∏ i : Fin (m + 1), f i.succ := by
      rw [Fin.prod_univ_succ]
    _ = f 0 * ((∏ i : Fin m, f i.castSucc.succ) * f (Fin.last m).succ) := by
      rw [Fin.prod_univ_castSucc]
    _ = f 0 * f (Fin.last (m + 1)) * ∏ i : Fin m, f i.succ.castSucc := by
      rw [hprod, hlast]
      ac_rfl

theorem visit_power_prod_eq_edge_half (q : ℝ) (hq : 0 ≤ q) (n : ℕ) (hn : 0 < n)
    (c : Fin (n + 1) → ℕ) :
    (∏ i : Fin (n + 1), (visitQ q n i) ^ c i) =
      ∏ e : Fin n,
        q ^ ((c e.castSucc : ℝ) / 2) * q ^ ((c e.succ : ℝ) / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    let f : Fin (m + 2) → ℝ := fun i => q ^ ((c i : ℝ) / 2)
    have hvisit :
        (∏ i : Fin (m + 2), (visitQ q (m + 1) i) ^ c i) =
          f 0 * f (Fin.last (m + 1)) *
            ∏ i : Fin m, f i.succ.castSucc ^ 2 := by
      rw [prod_fin_endpoints m (fun i => (visitQ q (m + 1) i) ^ c i)]
      have hzero : visitQ q (m + 1) (0 : Fin (m + 2)) = Real.sqrt q := by
        simp [visitQ]
      have hlast : visitQ q (m + 1) (Fin.last (m + 1)) = Real.sqrt q := by
        simp [visitQ]
      have hinterior (i : Fin m) :
          visitQ q (m + 1) i.succ.castSucc = q := by
        have hne : i.val ≠ m := by omega
        simp [visitQ, hne]
      have hmiddle :
          (∏ i : Fin m, q ^ c (i.succ.castSucc)) =
            ∏ i : Fin m, (q ^ ((c (i.succ.castSucc) : ℝ) / 2)) ^ 2 := by
        apply Finset.prod_congr rfl
        intro i hi
        exact (rpow_half_nat_sq q hq (c (i.succ.castSucc))).symm
      simp_rw [hinterior]
      rw [hmiddle]
      have hzero' := sqrt_nat_pow_eq_rpow_half q hq (c (0 : Fin (m + 2)))
      have hlast' := sqrt_nat_pow_eq_rpow_half q hq (c (Fin.last (m + 1)))
      dsimp [f]
      rw [hzero, hlast, hzero', hlast']
    have hedge := edge_product_formula m f
    calc
      (∏ i : Fin (m + 2), (visitQ q (m + 1) i) ^ c i) =
          f 0 * f (Fin.last (m + 1)) * ∏ i : Fin m, f i.succ.castSucc ^ 2 := hvisit
      _ = ∏ e : Fin (m + 1),
            q ^ ((c e.castSucc : ℝ) / 2) * q ^ ((c e.succ : ℝ) / 2) := by
        simpa [f] using hedge.symm

theorem smallResiduePathFactor_eq_edgeDamping {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (hn : 0 < n) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      ∏ e : Fin n,
        Erdos821.S2Core.smallDamping F J
          (Erdos821.S2Core.translateSmallResidues (Q.offset e.castSucc) y) *
        Erdos821.S2Core.smallDamping F J
          (Erdos821.S2Core.translateSmallResidues (Q.offset e.succ) y) := by
  rw [smallResiduePathFactor_eq_visitProduct P Q y]
  simp_rw [smallVisitPathFactor_eq_pow P Q hq y hcompat]
  simp_rw [smallDamping_eq_unmarked_rpow P Q hq y hcompat]
  exact visit_power_prod_eq_edge_half F.q (le_of_lt F.q_pos) n hn _

theorem smallResiduePathFactor_eq_zero_of_not_compatible {F : FixedData}
    {J m n : ℕ} {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hbad : ¬ Q.SmallCompatible y) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y = 0 := by
  classical
  have hnot : ¬ ∀ i (g : P.SmallGroup) (j : Fin (J + F.ell)),
      Erdos821.S2Core.translateSmallResidues (Q.offset i) y g (Q.labels i g.val j) = 0 := by
    intro hh
    exact hbad ((smallCompatible_iff_labels_hit P Q hq y).2 hh)
  push Not at hnot
  obtain ⟨i, g, j, hres⟩ := hnot
  let p : P.Prime g.val := Q.labels i g.val j
  have hactive : p.val ∈ Q.active i := by
    apply Finset.mem_biUnion.mpr
    refine ⟨g.val, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ _, rfl⟩
  have hhit : y g p + (Q.offset i : ZMod p.val) ≠ 0 := by
    simpa [Erdos821.S2Core.translateSmallResidues, p] using hres
  have hlocal : pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val (y g p) = 0 := by
    unfold pointResidueFactor
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hactive, hhit]
  unfold smallResiduePathFactor
  apply Finset.prod_eq_zero (Finset.mem_univ g)
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  exact hlocal

theorem smallResiduePathFactor_eq_compatible_edgeDamping {F : FixedData}
    {J m n : ℕ} {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (hn : 0 < n) (y : P.SmallResidues) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      if Q.SmallCompatible y then
        ∏ e : Fin n,
          Erdos821.S2Core.smallDamping F J
            (Erdos821.S2Core.translateSmallResidues (Q.offset e.castSucc) y) *
          Erdos821.S2Core.smallDamping F J
            (Erdos821.S2Core.translateSmallResidues (Q.offset e.succ) y)
      else 0 := by
  by_cases hcompat : Q.SmallCompatible y
  · simp [hcompat, smallResiduePathFactor_eq_edgeDamping P Q hq y hcompat hn]
  · simp [hcompat, smallResiduePathFactor_eq_zero_of_not_compatible P Q hq y hcompat]

theorem smallResidueAverage_eq_smallResidueExpression {F : FixedData}
    {J m n : ℕ} {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (hn : 0 < n) :
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        ∑ y : P.SmallResidues,
          smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      Q.smallResidueExpression := by
  unfold Erdos821.S2Core.ResiduePath.smallResidueExpression
  simp_rw [smallResiduePathFactor_eq_compatible_edgeDamping P Q hq hn]

def bigGroupResiduePathFactor {n : ℕ} (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (b : BigGroupResidues P) : ℝ :=
  ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
    pointResidueFactor q h active p.val (b g p)

abbrev BigResidueCoords :=
  (gp : Σ g : P.BigGroup, P.Prime g.val) → ZMod gp.2.val

noncomputable def bigResidueCoordsEquiv : BigGroupResidues P ≃ BigResidueCoords P :=
  (Equiv.piCurry (fun (g : P.BigGroup) (p : P.Prime g.val) => ZMod p.val)).symm

def bigCoordinatePathFactor {n : ℕ} (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (b : BigResidueCoords P) : ℝ :=
  ∏ gp : Σ g : P.BigGroup, P.Prime g.val,
    pointResidueFactor q h active gp.2.val (b gp)

theorem bigGroupPathFactor_eq_coords {n : ℕ} (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (b : BigGroupResidues P) :
    bigGroupResiduePathFactor P q h active b =
      bigCoordinatePathFactor P q h active (bigResidueCoordsEquiv P b) := by
  classical
  unfold bigGroupResiduePathFactor bigCoordinatePathFactor
  rw [← Fintype.prod_sigma']
  apply Finset.prod_congr rfl
  intro gp hgp
  rfl

theorem bigLocalAverage_eq_onePrimeExpectation {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (g : P.BigGroup) (p : P.Prime g.val) :
    (Fintype.card (ZMod p.val) : ℝ)⁻¹ *
        ∑ r : ZMod p.val,
          pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val r =
      Erdos821.S2Core.onePrimeExpectation p.val (n + 1) (eta F n)
        (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
  classical
  letI := P.primeNeZero g.val p
  rw [ZMod.card]
  unfold Erdos821.S2Core.onePrimeExpectation
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  simpa [onePrimePointFactor] using
    (pointResidueFactor_eq_onePrimePointFactor P Q g p r)

theorem bigResidueExpectation_eq_product {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n) :
    (Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
        ∑ b : BigGroupResidues P,
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b =
      ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
        Erdos821.S2Core.onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
  classical
  let e := bigResidueCoordsEquiv P
  calc
    (Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
        ∑ b : BigGroupResidues P,
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b =
      (Fintype.card (BigResidueCoords P) : ℝ)⁻¹ *
        ∑ c : BigResidueCoords P,
          bigCoordinatePathFactor P (visitQ F.q n) Q.offset Q.active c := by
        rw [Fintype.card_congr e]
        congr 1
        exact Fintype.sum_equiv e
          (fun b => bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b)
          (fun c => bigCoordinatePathFactor P (visitQ F.q n) Q.offset Q.active c)
          (fun b => bigGroupPathFactor_eq_coords P (visitQ F.q n) Q.offset Q.active b)
    _ = ∏ gp : Σ g : P.BigGroup, P.Prime g.val,
          ((Fintype.card (ZMod gp.2.val) : ℝ)⁻¹ *
            ∑ r : ZMod gp.2.val,
              pointResidueFactor (visitQ F.q n) Q.offset Q.active gp.2.val r) := by
        simpa [bigCoordinatePathFactor] using
          (uniform_pi_average
            (ι := Σ g : P.BigGroup, P.Prime g.val)
            (α := fun gp => ZMod gp.2.val)
            (fun gp r => pointResidueFactor (visitQ F.q n) Q.offset Q.active gp.2.val r))
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
          ((Fintype.card (ZMod p.val) : ℝ)⁻¹ *
            ∑ r : ZMod p.val,
              pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val r) :=
        Fintype.prod_sigma'
          (fun (g : P.BigGroup) (p : P.Prime g.val) =>
            (Fintype.card (ZMod p.val) : ℝ)⁻¹ *
              ∑ r : ZMod p.val,
                pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val r)
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
          Erdos821.S2Core.onePrimeExpectation p.val (n + 1) (eta F n)
            (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
        apply Finset.prod_congr rfl
        intro g hg
        apply Finset.prod_congr rfl
        intro p hp
        exact bigLocalAverage_eq_onePrimeExpectation P Q g p

theorem groupResiduePathFactor_split {n : ℕ} (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (s : P.SmallResidues) (b : BigGroupResidues P) :
    groupResiduePathFactor P q h active ((groupResiduesSplit P).symm (s, b)) =
      smallResiduePathFactor P q h active s * bigGroupResiduePathFactor P q h active b := by
  classical
  let fs : P.SmallGroup → ℝ := fun g =>
    ∏ p : P.Prime g.val, pointResidueFactor q h active p.val (s g p)
  let fb : P.BigGroup → ℝ := fun g =>
    ∏ p : P.Prime g.val, pointResidueFactor q h active p.val (b g p)
  calc
    groupResiduePathFactor P q h active ((groupResiduesSplit P).symm (s, b)) =
        ∏ g : P.Group, Sum.elim fs fb (groupSplitEquiv P g) := by
      unfold groupResiduePathFactor
      apply Finset.prod_congr rfl
      intro g hg
      cases hg' : P.big g with
      | false => simp [groupSplitEquiv, groupResiduesSplit, hg', fs]
      | true => simp [groupSplitEquiv, groupResiduesSplit, hg', fb]
    _ = ∏ x : P.SmallGroup ⊕ P.BigGroup, Sum.elim fs fb x :=
      (groupSplitEquiv P).prod_comp (Sum.elim fs fb)
    _ = smallResiduePathFactor P q h active s * bigGroupResiduePathFactor P q h active b := by
      simp [smallResiduePathFactor, bigGroupResiduePathFactor, fs, fb,
        Fintype.prod_sum_type]

theorem residueExpectation_eq_smallBigAverages {F : FixedData} {J m n : ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n) :
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
      ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
        ∑ s : P.SmallResidues,
          smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active s) *
      ((Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
        ∑ b : BigGroupResidues P,
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b) := by
  classical
  let e : P.Residues ≃ P.SmallResidues × BigGroupResidues P :=
    (residuesEquivGroup P).trans (groupResiduesSplit P)
  have hfactor (y : P.Residues) :
      P.residuePathFactor n (visitQ F.q n) Q.offset Q.active y =
        smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active (e y).1 *
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active (e y).2 := by
    rw [← groupResiduePathFactor_eq_residuePathFactor P
      (visitQ F.q n) Q.offset Q.active y]
    have heq : residuesEquivGroup P y = (groupResiduesSplit P).symm (e y) := by
      dsimp [e]
      exact (Equiv.symm_apply_apply (groupResiduesSplit P)
        (residuesEquivGroup P y)).symm
    rw [heq]
    exact groupResiduePathFactor_split P (visitQ F.q n) Q.offset Q.active (e y).1 (e y).2
  calc
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
        (Fintype.card (P.SmallResidues × BigGroupResidues P) : ℝ)⁻¹ *
          ∑ z : P.SmallResidues × BigGroupResidues P,
            smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.1 *
              bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.2 := by
      unfold PrimeGroups.residueExpectation
      rw [Fintype.card_congr e]
      congr 1
      exact Fintype.sum_equiv e
        (fun y => P.residuePathFactor n (visitQ F.q n) Q.offset Q.active y)
        (fun z => smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.1 *
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.2)
        hfactor
    _ =
        ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
          ∑ s : P.SmallResidues,
            smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active s) *
        ((Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
          ∑ b : BigGroupResidues P,
            bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b) := by
      letI : Nonempty (P.SmallResidues) := ⟨fun _ _ => 0⟩
      letI : Nonempty (BigGroupResidues P) := ⟨fun _ _ => 0⟩
      exact uniform_product_average
        (fun s => smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active s)
        (fun b => bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b)

theorem residueFactorizationTask_proof :
    Erdos821.S2Core.ResidueFactorizationTask := by
  intro F P J m n A Q hn hq
  rw [residueExpectation_eq_smallBigAverages P Q]
  rw [smallResidueAverage_eq_smallResidueExpression P Q hq hn]
  rw [bigResidueExpectation_eq_product P Q]


end Erdos821.S2Resid

end

end
