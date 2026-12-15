module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU030
public import XU031
public import XUCommon

@[expose] public section

-- Source module Erdos821.P4Probe.AuxTupleLaw
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

local instance auxTupleSiteDecidableEq (P : PrimeGroups) (J : ℕ) :
    DecidableEq (BigSite P J) := Classical.decEq _

local instance auxAnalyticTupleFintype (P : PrimeGroups) (k : P.Group → ℕ) :
    Fintype (Blueprint.Analytic.Tuple (analyticGroups P) k) :=
  inferInstanceAs (Fintype (∀ g : P.Group, Fin (k g) → P.Prime g))

lemma auxSideSets_disjoint (ν : Pattern P J ell m) (block : P.BigGroup → Bool) :
    Disjoint (bigFlatSet P J (patternAuxCoordinates ν block false))
      (bigFlatSet P J (patternAuxCoordinates ν block true)) := by
  rw [Finset.disjoint_left]
  intro z hzF hzT
  have hF : block z.1 = false := by
    by_contra hh
    have hz := (Finset.mem_filter.mp hzF).2
    change z.2 ∈ (if block z.1 = false then ν.changed z.1.val else ∅) at hz
    rw [if_neg hh] at hz
    exact Finset.notMem_empty _ hz
  have hT : block z.1 = true := by
    by_contra hh
    have hz := (Finset.mem_filter.mp hzT).2
    change z.2 ∈ (if block z.1 = true then ν.changed z.1.val else ∅) at hz
    rw [if_neg hh] at hz
    exact Finset.notMem_empty _ hz
  cases hF.symm.trans hT

lemma bigAux_selected_pair_expect (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g)
    (H : Blueprint.Analytic.Tuple (analyticGroups P)
        (selectedCounts (patternAuxCoordinates ν block false)) →
      Blueprint.Analytic.Tuple (analyticGroups P)
        (selectedCounts (patternAuxCoordinates ν block true)) → ℂ) :
    (∑ u : P.BigAux J, (ν.bigAuxMass u : ℂ) *
      H (selectedAuxTuple ν block false u) (selectedAuxTuple ν block true u)) =
        ∑ a : Blueprint.Analytic.Tuple (analyticGroups P)
            (selectedCounts (patternAuxCoordinates ν block false)),
          ∑ b : Blueprint.Analytic.Tuple (analyticGroups P)
              (selectedCounts (patternAuxCoordinates ν block true)),
            ((Blueprint.Analytic.tupleWeight (analyticGroups P)
              (selectedCounts (patternAuxCoordinates ν block false)) a *
              Blueprint.Analytic.tupleWeight (analyticGroups P)
              (selectedCounts (patternAuxCoordinates ν block true)) b : ℝ) : ℂ) * H a b := by
  let SF := patternAuxCoordinates ν block false
  let ST := patternAuxCoordinates ν block true
  let eF := (flatPartialRows SF).trans (rowPartialTupleEquiv SF)
  let eT := (flatPartialRows ST).trans (rowPartialTupleEquiv ST)
  have hind := DisjointMarginalTask_proof (BigSite P J) (BigAlphabet P J)
    (bigFlatWeight P J) (bigFlatSet P J SF) (bigFlatSet P J ST)
    (fun z => graph_mu_sum P z.1.val (hV z.1.val)) (auxSideSets_disjoint ν block)
    (fun a b => H (eF a) (eT b))
  have hl : (∑ u : P.BigAux J, (ν.bigAuxMass u : ℂ) *
      H (selectedAuxTuple ν block false u) (selectedAuxTuple ν block true u)) =
      ∑ y : ProductSample (BigAlphabet P J), (productWeight (bigFlatWeight P J) y : ℂ) *
        H (eF (fun i => y i.val)) (eT (fun i => y i.val)) := by
    apply Fintype.sum_equiv (flattenBig P J)
    intro u
    rw [bigFlatWeight_eq]
    rfl
  rw [hl, hind]
  letI : Fintype (Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts SF)) :=
    inferInstanceAs (Fintype (∀ g : P.Group, Fin (selectedCounts SF g) → P.Prime g))
  letI : Fintype (Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts ST)) :=
    inferInstanceAs (Fintype (∀ g : P.Group, Fin (selectedCounts ST g) → P.Prime g))
  apply Fintype.sum_equiv eF
  intro a
  apply Fintype.sum_equiv eT
  intro b
  have hwF : partialProductWeight (bigFlatWeight P J) (bigFlatSet P J SF) a =
      Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts SF) (eF a) :=
    (partialProductWeight_rows SF a).trans (rowPartialTuple_weight SF (flatPartialRows SF a)).symm
  have hwT : partialProductWeight (bigFlatWeight P J) (bigFlatSet P J ST) b =
      Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts ST) (eT b) :=
    (partialProductWeight_rows ST b).trans (rowPartialTuple_weight ST (flatPartialRows ST b)).symm
  exact congrArg (fun r : ℝ => (r : ℂ) * H (eF a) (eT b))
    (congrArg₂ (fun r s : ℝ => r * s) hwF hwT)

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Bridge.UnsignedKernel
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P : PrimeGroups} {J ell m : ℕ}

def tupleMultiplier (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (C : ℕ) (θ ζ : ℝ) (a : SideTuple ν block false) (b : SideTuple ν block true) : ℂ :=
  Blueprint.Analytic.mellin
    ((Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a : ℝ) *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
    Blueprint.Analytic.e ((θ * C) *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b)

def auxCorrection (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (C : ℕ)
    (a : SideTuple ν block false) (b : SideTuple ν block true) : ℂ :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun dA =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun dB =>
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block false) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) dA)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a) *
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block true) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) dB)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) *
      tupleMultiplier ν block C θ ζ dA dB

def correctionConditional (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (C : ℕ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) : ℂ :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun b =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun a =>
      star (f b) * g a * auxCorrection ν block Q h ξ θ ζ C a b

def unsignedKernel (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (a b : P.BigLabels (J + ell)) : ℂ :=
  ∑ u : P.BigAux J, if ν.matchesBig a b then
    ((ν.bigAuxMass u * ν.freshMass b : ℝ) : ℂ) *
    (selectedKernel ν block false Q h ξ
      (selectedProduct ν block false u) (selectedEndpoint ν block false b) *
    selectedKernel ν block true Q h ξ
      (selectedProduct ν block true u) (selectedEndpoint ν block true a)) *
    imaginaryPower (ν.DBig a u) ζ * phase (θ * ν.DBig a u)
  else 0

lemma unsignedKernel_join (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (Q : ℕ) (h ξ θ ζ : ℝ)
    (s s' : SharedRows ν) (a a' : SideTuple ν block false) (b b' : SideTuple ν block true)
    (t t' : P.BigLabels ell) :
    unsignedKernel ν block Q h ξ θ ζ (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') =
      if s = s' then
        ((Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a' *
          Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b' *
          P.idealMass t' : ℝ) : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b
      else 0 := by
  unfold unsignedKernel
  by_cases hs : s = s'
  · subst s'
    simp only [matchesBig_join, ite_true]
    let C := rowProduct (sharedRows ν) s
    let H : SideTuple ν block false → SideTuple ν block true → ℂ := fun dA dB =>
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block false) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) dA)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a') *
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block true) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) dB)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) *
      tupleMultiplier ν block C θ ζ dA dB
    have ht (u : P.BigAux J) :
        ((ν.bigAuxMass u * ν.freshMass (labelJoin ν block s a' b' t') : ℝ) : ℂ) *
        (selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false (labelJoin ν block s a' b' t')) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true (labelJoin ν block s a b t))) *
        imaginaryPower (ν.DBig (labelJoin ν block s a b t) u) ζ *
        phase (θ * ν.DBig (labelJoin ν block s a b t) u) =
        (ν.freshMass (labelJoin ν block s a' b' t') : ℂ) * Blueprint.Analytic.mellin C ζ *
          ((ν.bigAuxMass u : ℂ) *
            H (selectedAuxTuple ν block false u) (selectedAuxTuple ν block true u)) := by
      rw [DBig_split ν block, sharedPrefixProduct_join_rows,
        selectedEndpoint_join_false, selectedEndpoint_join_true,
        selectedKernel_eq ν block false hV, selectedKernel_eq ν block true hV]
      have hm := multiplier_factor C (selectedProduct ν block false u)
        (selectedProduct ν block true u) (rowProduct_pos _ s)
        (selectedProduct_pos ν block false u) (selectedProduct_pos ν block true u) θ ζ
      dsimp only [C] at hm
      dsimp only [H, tupleMultiplier, C, sideCounts]
      simp only [selectedAuxTuple_product, Complex.ofReal_mul, Nat.cast_mul, mul_assoc]
      simp only [mul_assoc] at hm
      linear_combination ((ν.bigAuxMass u : ℂ) *
        (ν.freshMass (labelJoin ν block s a' b' t') : ℂ) *
        (Blueprint.Analytic.cellKernel (analyticGroups P)
          (selectedCounts (patternAuxCoordinates ν block false)) Q h ξ
          (selectedProduct ν block false u)
          (Blueprint.Analytic.product (analyticGroups P)
            (selectedCounts (patternAuxCoordinates ν block false)) a') *
        Blueprint.Analytic.cellKernel (analyticGroups P)
          (selectedCounts (patternAuxCoordinates ν block true)) Q h ξ
          (selectedProduct ν block true u)
          (Blueprint.Analytic.product (analyticGroups P)
            (selectedCounts (patternAuxCoordinates ν block true)) b))) * hm
    simp_rw [ht]
    rw [← Finset.mul_sum, bigAux_selected_pair_expect ν block hV H,
      freshMass_join ν block hV]
    unfold auxCorrection Blueprint.Analytic.expect
    dsimp only [H]
    simp only [Finset.mul_sum, Complex.ofReal_mul, mul_assoc]
    rfl
  · simp [matchesBig_join, hs]

lemma analyticError_eq (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (C : ℕ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) :
    Blueprint.Analytic.comparisonError (analyticGroups P)
      (sideCounts ν block false) (sideCounts ν block true) Q h ξ (θ * C) ζ f g =
      rawConditional ν block C θ ζ f g - correctionConditional ν block Q h ξ θ ζ C f g := by
  unfold Blueprint.Analytic.comparisonError rawConditional correctionConditional
    auxCorrection tupleMultiplier Blueprint.Analytic.expect
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]

end
end Erdos821.P4Bridge

end

-- Source module Erdos821.P4Bridge.SignedPairing
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P : PrimeGroups} {J ell m : ℕ}

lemma unsignedFullPair_states (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (Q : ℕ) (h ξ θ ζ : ℝ)
    (f g : P.BigLabels (J + ell) → ℂ) :
    idealFullPair (unsignedKernel ν block Q h ξ θ ζ) f g =
      ∑ s : SharedRows ν, ∑ a : SideTuple ν block false, ∑ b : SideTuple ν block true,
        ∑ t : P.BigLabels ell, ∑ a' : SideTuple ν block false,
        ∑ b' : SideTuple ν block true, ∑ t' : P.BigLabels ell,
          ((rowWeight (sharedRows ν) s *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b *
            P.idealMass t *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a' *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b' *
            P.idealMass t' : ℝ) : ℂ) *
          star (f (labelJoin ν block s a b t)) * g (labelJoin ν block s a' b' t') *
          Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
          auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b := by
  unfold idealFullPair
  rw [sum_labels ν block]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_labels ν block]
  simp only [unsignedKernel_join ν block hV, idealMass_labelJoin,
    mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  apply Finset.sum_congr rfl
  intro a' _
  apply Finset.sum_congr rfl
  intro b' _
  apply Finset.sum_congr rfl
  intro t' _
  simp only [Complex.ofReal_mul]
  ring

lemma unsignedFullPair_conditional (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (Q : ℕ) (h ξ θ ζ : ℝ)
    (f g : P.BigLabels (J + ell) → ℂ) :
    idealFullPair (unsignedKernel ν block Q h ξ θ ζ) f g =
      ∑ s : SharedRows ν, (rowWeight (sharedRows ν) s : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        correctionConditional ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s)
          (conditionalF ν block f s) (conditionalG ν block g s) := by
  rw [unsignedFullPair_states ν block hV]
  apply Finset.sum_congr rfl
  intro s _
  rw [sum_six_permute]
  unfold correctionConditional Blueprint.Analytic.expect
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a' _
  let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false)
  let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true)
  let K : ℂ := ((rowWeight (sharedRows ν) s * wy b * wx a' : ℝ) : ℂ) *
    Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
    auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b
  calc
    _ = ∑ a, ∑ t : P.BigLabels ell, ∑ b', ∑ t' : P.BigLabels ell,
        ((wx a * P.idealMass t * wy b' * P.idealMass t' : ℝ) : ℂ) *
          star (f (labelJoin ν block s a b t)) * g (labelJoin ν block s a' b' t') * K := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro b' _
      apply Finset.sum_congr rfl
      intro t' _
      dsimp only [K, wx, wy]
      simp only [Complex.ofReal_mul]
      ring
    _ = star (conditionalF ν block f s b) * conditionalG ν block g s a' * K :=
      sum_four_factor wx (P.idealMass (M := ell)) wy (P.idealMass (M := ell))
        (fun a t => f (labelJoin ν block s a b t))
        (fun b' t' => g (labelJoin ν block s a' b' t')) K
    _ = _ := by
      dsimp only [K, wx, wy]
      simp only [Complex.ofReal_mul]
      ring

end
end Erdos821.P4Bridge

end

-- Source module Erdos821.P4Bridge.Bridge
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

lemma signedRaw_eq (hj : m ≤ J) (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (c : ProbeChoice P m block)
    (a b : P.BigLabels (J + F.ell)) :
    (((onePatternFamily F P J m (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) a b =
      -((-1 : ℂ) ^ (∑ j, ((choiceBase hj c.val : Pattern P J F.ell m).changed j).card)) *
      unsignedKernel (choiceBase hj c.val : Pattern P J F.ell m) block Q h ξ θ ζ a b := by
  dsimp only [onePatternFamily, Family.model, Model.idealRaw]
  simp only [Fin.sum_univ_one]
  unfold unsignedKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  let ν : Pattern P J F.ell m := choiceBase hj c.val
  change (if ν.matchesBig a b then
    ((ν.bigAuxMass u * ν.freshMass b : ℝ) : ℂ) *
      (-((-1 : ℂ) ^ (∑ j, (ν.changed j).card)) *
        selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false b) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true a)) * imaginaryPower (ν.DBig a u) ζ *
        phase (θ * ν.DBig a u) else 0) = _
  by_cases hm : ν.matchesBig a b
  · dsimp only [ν] at hm ⊢
    simp only [hm, ite_true]
    ring
  · dsimp only [ν] at hm ⊢
    simp only [hm, ite_false, mul_zero]

lemma signedFullPair_eq (hj : m ≤ J) (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (c : ProbeChoice P m block)
    (f g : P.BigLabels (J + F.ell) → ℂ) :
    idealFullPair (((onePatternFamily F P J m (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) f g =
      -((-1 : ℂ) ^ (∑ j, ((choiceBase hj c.val : Pattern P J F.ell m).changed j).card)) *
        idealFullPair (unsignedKernel (choiceBase hj c.val : Pattern P J F.ell m)
          block Q h ξ θ ζ) f g := by
  unfold idealFullPair
  simp_rw [signedRaw_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma analytic_mellin_norm (n ζ : ℝ) : ‖Blueprint.Analytic.mellin n ζ‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]

end
end Erdos821.P4Bridge

namespace Erdos821.P4Probe
open Blueprint.Graph Erdos821.P4Bridge
noncomputable section

theorem PatternComparisonBridgeTask_proof : PatternComparisonBridgeTask := by
  intro F P J m hj block Q h ξ θ ζ ε c hV hε hLC f g
  dsimp only
  let ν : Pattern P J F.ell m := choiceBase hj c.val
  let sigma : ℂ := (-1 : ℂ) ^ (∑ j, (ν.changed j).card)
  let fA := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block false) f
  let gB := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block true) g
  have hmarg := Erdos821.P4Marg.PatternAveragingTask_proof
    F P J m hj block Q h ξ θ ζ c hV f g
  change idealFullPair (((onePatternFamily F P J m
      (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) f g =
    idealFullPair (((onePatternFamily F P J m
      (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) fA gB at hmarg
  change ‖idealFullPair (((onePatternFamily F P J m
      (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) f g +
    sigma * idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ) fA gB‖ ≤ _
  rw [hmarg, signedFullPair_eq]
  have hrawK : (((rawFamily F P J m).model 1 ζ).idealRaw θ) =
      rawPrefixKernel P J F.ell θ ζ := by
    funext a b
    exact rawModel_idealRaw_eq F P J m hV θ ζ a b
  rw [hrawK]
  change ‖-sigma * idealFullPair (unsignedKernel ν block Q h ξ θ ζ) fA gB +
    sigma * idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB‖ ≤ _
  have halg : -sigma * idealFullPair (unsignedKernel ν block Q h ξ θ ζ) fA gB +
      sigma * idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB =
      sigma * (idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB -
        idealFullPair (unsignedKernel ν block Q h ξ θ ζ) fA gB) := by ring
  have hsigma : ‖sigma‖ = 1 := by simp [sigma]
  rw [halg, norm_mul, hsigma, one_mul]
  have hF : ∀ s a a' b t, fA (labelJoin ν block s a b t) = fA (labelJoin ν block s a' b t) :=
    bigAverage_join_false ν block f
  have hG : ∀ s a b b' t, gB (labelJoin ν block s a b t) = gB (labelJoin ν block s a b' t) :=
    bigAverage_join_true ν block g
  have herror : idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB -
      idealFullPair (unsignedKernel ν block Q h ξ θ ζ) fA gB =
      ∑ s : SharedRows ν, (rowWeight (sharedRows ν) s : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        Blueprint.Analytic.comparisonError (analyticGroups P)
          (sideCounts ν block false) (sideCounts ν block true) Q h ξ
          (θ * rowProduct (sharedRows ν) s) ζ
          (conditionalF ν block fA s) (conditionalG ν block gB s) := by
    rw [rawFullPair_conditional ν block hV θ ζ fA gB hF hG,
      unsignedFullPair_conditional ν block hV, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [analyticError_eq]
    ring
  rw [herror]
  obtain ⟨gF, hgF, hneF⟩ := c.property false
  obtain ⟨gT, hgT, hneT⟩ := c.property true
  have hkF : Blueprint.Analytic.bigSlots (analyticGroups P) (sideCounts ν block false) m := by
    change Blueprint.Analytic.bigSlots (analyticGroups P)
      (selectedCounts (patternAuxCoordinates ν block false)) m
    rw [sideCounts_false_eq]
    exact kFalse_bigSlots hj block c gF hgF hneF
  have hkT : Blueprint.Analytic.bigSlots (analyticGroups P) (sideCounts ν block true) m := by
    change Blueprint.Analytic.bigSlots (analyticGroups P)
      (selectedCounts (patternAuxCoordinates ν block true)) m
    rw [sideCounts_true_eq]
    exact kTrue_bigSlots hj block c gT hgT hneT
  let a : SharedRows ν → ℝ := fun s => ∑ y,
    Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y *
      ‖conditionalF ν block fA s y‖ ^ 2
  let b : SharedRows ν → ℝ := fun s => ∑ x,
    Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x *
      ‖conditionalG ν block gB s x‖ ^ 2
  have ha : ∀ s, 0 ≤ a s := fun s => Finset.sum_nonneg (fun y _ =>
    mul_nonneg (sideWeight_pos hV _ y).le (sq_nonneg _))
  have hb : ∀ s, 0 ≤ b s := fun s => Finset.sum_nonneg (fun x _ =>
    mul_nonneg (sideWeight_pos hV _ x).le (sq_nonneg _))
  have he : ∀ s, ‖Blueprint.Analytic.comparisonError (analyticGroups P)
      (sideCounts ν block false) (sideCounts ν block true) Q h ξ
      (θ * rowProduct (sharedRows ν) s) ζ
      (conditionalF ν block fA s) (conditionalG ν block gB s)‖ ≤
      ε * Real.sqrt (a s) * Real.sqrt (b s) := fun s =>
    hLC _ _ hkF hkT _ _ _
  have hbound := weighted_error_sum_bound (rowWeight (sharedRows ν)) a b
    (fun s => Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ)
    (fun s => Blueprint.Analytic.comparisonError (analyticGroups P)
      (sideCounts ν block false) (sideCounts ν block true) Q h ξ
      (θ * rowProduct (sharedRows ν) s) ζ
      (conditionalF ν block fA s) (conditionalG ν block gB s)) ε
    (fun s => (rowWeight_pos hV _ s).le) ha hb
    (fun s => (analytic_mellin_norm _ _).le) hε he
  have hEf : (∑ s, rowWeight (sharedRows ν) s * a s) ≤ ∑ x, P.idealMass x * ‖f x‖ ^ 2 :=
    (conditionalF_energy_le ν block hV fA).trans
      (bigCoordinateAverage_sqNorm_le P (J + F.ell) hV (patternSideCoordinates ν block false) f)
  have hEg : (∑ s, rowWeight (sharedRows ν) s * b s) ≤ ∑ x, P.idealMass x * ‖g x‖ ^ 2 :=
    (conditionalG_energy_le ν block hV gB).trans
      (bigCoordinateAverage_sqNorm_le P (J + F.ell) hV (patternSideCoordinates ν block true) g)
  apply hbound.trans
  unfold idealVectorNorm
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEf) hε)
    (Real.sqrt_le_sqrt hEg) (Real.sqrt_nonneg _) (mul_nonneg hε (Real.sqrt_nonneg _))

example : PatternComparisonBridgeTask := PatternComparisonBridgeTask_proof

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Cancel.Proof
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Cancel
open Blueprint.Graph P4Probe

noncomputable section

local instance (priority := high) rowSiteDecEq'' (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _

variable {P : PrimeGroups}

/-- `SymmetricFullComponentTask`, transported to big labels: the tail-averaged
full component of one side of a symmetric test is small. -/
lemma sideFull_tail_norm (hSFC : SymmetricFullComponentTask) (hV : ∀ g, 0 < P.V g)
    (J ell m : ℕ) (hm : 1 ≤ m) (hell : 1 ≤ ell) (hmJ : m ≤ J)
    (hcond : (m + ell) * (m + ell - 1) ≤ J + ell)
    (block : P.BigGroup → Bool) (side : Bool) (F : P.BigLabels (J + ell) → ℂ)
    (hF : ∀ (π : P.BigPermutations (J + ell)) a, F (P.actBig π a) = F a) :
    idealVectorNorm P (J + ell)
        (bigCoordinateAverage P (J + ell) (tailCoordinates P J ell)
          (sideFull (sideSites (P := P) (M := J + ell) m block side) F)) ≤
      Real.sqrt ((2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^
          (Finset.univ.filter (fun g : P.BigGroup => block g = side)).card) *
        idealVectorNorm P (J + ell) F := by
  have hβ : 0 ≤ 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by positivity
  rw [tail_sideFull hV, idealVectorNorm_flat, idealVectorNorm_flat, flatTest_of,
    ← Real.sqrt_mul (pow_nonneg hβ _)]
  apply Real.sqrt_le_sqrt
  let f : ProbeSample (rowAlpha P) (J + ell) → ℂ := fun x => F ((toRows P (J + ell)).symm x)
  have hft : flatTest F = fun y => f (flattenRows.symm y) := rfl
  have hfun : productProbeProjection (flatW P (J + ell)) (tailSites J ell)
      (sideSites m block side) (flatTest F) =
      fun y => fullProbeComponent (rowW P) (tailSites J ell) (sideSites m block side) f
        (flattenRows.symm y) := by
    funext y
    rw [hft]
    have h := flat_fullProbe (rowW P) (rowW_sum hV) (tailSites J ell) (sideSites m block side)
      f (flattenRows.symm y)
    simpa only [Equiv.apply_symm_apply] using h
  rw [hfun, hft, flatSqNorm_eq (rowW P)
      (fullProbeComponent (rowW P) (tailSites J ell) (sideSites m block side) f),
    flatSqNorm_eq (rowW P) f, ← blockSet_card]
  have hsym : ∀ (π : Fin (rowCount P) → Equiv.Perm (Fin (J + ell))) x,
      f (fun g i => x g (π g i)) = f x := fun π x => rows_symmetric F hF π x
  exact hSFC (rowCount P) J ell m (rowAlpha P) (rowW P) (blockSet block side) f
    (rowW_nonneg hV) (rowW_sum hV) hm hell hmJ hcond hsym

lemma probeChoice_card_le (m : ℕ) (block : P.BigGroup → Bool) :
    (Fintype.card (ProbeChoice P m block) : ℝ) ≤ (3 : ℝ) ^ (m * Fintype.card P.BigGroup) := by
  have h1 : Fintype.card (ProbeChoice P m block) ≤
      Fintype.card (P.BigGroup → Finset (Fin m)) :=
    Fintype.card_le_of_injective (fun c : ProbeChoice P m block => c.val) Subtype.val_injective
  rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, ← pow_mul] at h1
  have h2 : 2 ^ (m * Fintype.card P.BigGroup) ≤ 3 ^ (m * Fintype.card P.BigGroup) :=
    Nat.pow_le_pow_left (by norm_num) _
  exact_mod_cast h1.trans h2

end
end Erdos821.P4Cancel

namespace Erdos821.P4Probe
open Blueprint.Graph Erdos821.P4Cancel

noncomputable section

local instance (priority := high) rowSiteDecEqFinal (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _

theorem FiniteProbeCancellationTask_proof : FiniteProbeCancellationTask := by
  intro hSFC Fd P J m hj block Q h ξ θ ζ ε hV hm hcond hε hLC
  dsimp only
  set beta : ℝ := 2 * (Fd.ell : ℝ) ^ Fd.ell / (m : ℝ) ^ Fd.ell with hbeta
  set b₁ := (Finset.univ.filter (fun g : P.BigGroup => block g = false)).card with hb₁
  set b₂ := (Finset.univ.filter (fun g : P.BigGroup => block g = true)).card with hb₂
  apply normBound_of_full_pair
  intro f g
  change ‖idealFullPair (fun a b =>
      ((Fintype.card (P.BigPermutations (J + Fd.ell)) : ℂ) ^ 2)⁻¹ *
        ∑ π : P.BigPermutations (J + Fd.ell), ∑ τ : P.BigPermutations (J + Fd.ell),
          ((probeFamily Fd P J m hj block Q h ξ).model 1 ζ).idealRaw θ
            (P.actBig π a) (P.actBig τ b)) f g‖ ≤
    (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
        (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε) *
      idealVectorNorm P (J + Fd.ell) f * idealVectorNorm P (J + Fd.ell) g
  rw [symmetrized_pair]
  set Fs := symTest P (J + Fd.ell) f with hFs
  set Gs := symTest P (J + Fd.ell) g with hGs
  set R := ((rawFamily Fd P J m).model 1 ζ).idealRaw θ with hR
  set Kp := ((probeFamily Fd P J m hj block Q h ξ).model 1 ζ).idealRaw θ with hKp
  set u := sideFull (sideSites (P := P) (M := J + Fd.ell) m block false) Fs with hu
  set v := sideFull (sideSites (P := P) (M := J + Fd.ell) m block true) Gs with hv
  set nF := idealVectorNorm P (J + Fd.ell) Fs with hnF
  set nG := idealVectorNorm P (J + Fd.ell) Gs with hnG
  set nf := idealVectorNorm P (J + Fd.ell) f with hnf
  set ng := idealVectorNorm P (J + Fd.ell) g with hng
  have hnF0 : 0 ≤ nF := Real.sqrt_nonneg _
  have hnG0 : 0 ≤ nG := Real.sqrt_nonneg _
  have hFf : nF ≤ nf := symTest_norm_le hV f
  have hGg : nG ≤ ng := symTest_norm_le hV g
  have hsF : ∀ (π : P.BigPermutations (J + Fd.ell)) a, Fs (P.actBig π a) = Fs a :=
    fun π a => symTest_invariant f π a
  have hsG : ∀ (π : P.BigPermutations (J + Fd.ell)) a, Gs (P.actBig π a) = Gs a :=
    fun π a => symTest_invariant g π a
  -- per-pattern comparison, summed over all probe choices
  have hcmp : ‖idealFullPair Kp Fs Gs - idealFullPair R Fs Gs +
      idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b)‖ ≤
      (Fintype.card (ProbeChoice P m block) : ℝ) * ε * nF * nG := by
    have h0 := probeFamily_comparison_bound PatternComparisonBridgeTask_proof Fd P J m hj block
      Q h ξ θ ζ ε hV hε hLC Fs Gs
    rw [← correction_sum_eq hV hj block Q h ξ R Fs Gs]
    exact h0
  -- the two projection exceptions
  have hsplit : idealFullPair R Fs Gs -
      idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b) =
      idealFullPair R u Gs + idealFullPair R (fun a => Fs a - u a) v := by
    rw [idealFullPair_sub_target, idealFullPair_sub_source]
    ring
  have hUb : ‖idealFullPair R u Gs‖ ≤ Real.sqrt (beta ^ b₁) * nF * nG := by
    rw [rawFullPair_tail_average Fd P J m hV θ ζ u Gs]
    refine (rawFullPair_bound Fd P J m hV θ ζ _ _).trans ?_
    apply mul_le_mul
    · exact sideFull_tail_norm hSFC hV J Fd.ell m hm Fd.ell_pos hj hcond block false Fs hsF
    · exact bigCoordinateAverage_norm_le P (J + Fd.ell) hV _ Gs
    · exact Real.sqrt_nonneg _
    · exact mul_nonneg (Real.sqrt_nonneg _) hnF0
  have hVb : ‖idealFullPair R (fun a => Fs a - u a) v‖ ≤ nF * (Real.sqrt (beta ^ b₂) * nG) := by
    rw [rawFullPair_tail_average Fd P J m hV θ ζ _ v]
    refine (rawFullPair_bound Fd P J m hV θ ζ _ _).trans ?_
    apply mul_le_mul
    · exact (bigCoordinateAverage_norm_le P (J + Fd.ell) hV _ _).trans
        (sub_sideFull_norm_le hV _ Fs)
    · exact sideFull_tail_norm hSFC hV J Fd.ell m hm Fd.ell_pos hj hcond block true Gs hsG
    · exact Real.sqrt_nonneg _
    · exact hnF0
  have hcard : (Fintype.card (ProbeChoice P m block) : ℝ) ≤
      (3 : ℝ) ^ (m * Fintype.card P.BigGroup) := by
    exact_mod_cast (probeChoice_card_le (P := P) m block).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have hkey : idealFullPair Kp Fs Gs =
      (idealFullPair Kp Fs Gs - idealFullPair R Fs Gs +
        idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b)) +
      (idealFullPair R u Gs + idealFullPair R (fun a => Fs a - u a) v) := by
    rw [← hsplit]
    ring
  have hβ1 : 0 ≤ Real.sqrt (beta ^ b₁) := Real.sqrt_nonneg _
  have hβ2 : 0 ≤ Real.sqrt (beta ^ b₂) := Real.sqrt_nonneg _
  have h3 : 0 ≤ (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε := by positivity
  rw [hkey]
  calc _ ≤ ‖idealFullPair Kp Fs Gs - idealFullPair R Fs Gs +
        idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b)‖ +
        (‖idealFullPair R u Gs‖ + ‖idealFullPair R (fun a => Fs a - u a) v‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (Fintype.card (ProbeChoice P m block) : ℝ) * ε * nF * nG +
        (Real.sqrt (beta ^ b₁) * nF * nG + nF * (Real.sqrt (beta ^ b₂) * nG)) :=
        add_le_add hcmp (add_le_add hUb hVb)
    _ = (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
          (Fintype.card (ProbeChoice P m block) : ℝ) * ε) * (nF * nG) := by ring
    _ ≤ (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
          (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε) * (nf * ng) := by
        apply mul_le_mul
        · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hε)
        · exact mul_le_mul hFf hGg hnG0 (hnF0.trans hFf)
        · exact mul_nonneg hnF0 hnG0
        · exact add_nonneg (add_nonneg hβ1 hβ2) h3
    _ = _ := by ring

end
end Erdos821.P4Probe

end

-- Source module Erdos821.S34.IdealInputs
section
set_option autoImplicit false

namespace Erdos821.Blueprint

theorem ideal_inputs_proof : Erdos821.Blueprint.ideal_inputs_statement := by
  intro _hc
  exact S34Core.ideal_inputs_of_cancellation_task
    P4Probe.FiniteProbeCancellationTask_proof

example : Erdos821.Blueprint.ideal_inputs_statement := @ideal_inputs_proof

end Erdos821.Blueprint

end

-- Source module Erdos821.Prelim.SieveCalculus
section
/-!
# Sieve calculus: one-block inclusion–exclusion and product telescoping

Combinatorial core of the proof of the block sieve (`lem:sieve` in
`01-preliminaries.tex`, "An elementary weighted sieve"). The analytic half
(independent-probability expectations, the `O(e^{-h})` error and the counting
conclusion `eq:block-sieve`, and the rough-integer corollary
`lem:rough-sieve-polynomial`) will follow in `BlockSieve.lean` on top of
these algebraic identities.

For one block with `t` bad conditions holding and (even) truncation degree
`h`, the inclusion–exclusion polynomial through degree `h` evaluates to
`U(t) = ∑_{a=0}^{min(h,t)} (-1)^a C(t,a)`, which is `1` for `t = 0` and
`C(t-1,h)` for `t ≥ 1` (the paper's displayed computation). Hence
`U ≥ 1_{t=0}` with overcount `U - 1_{t=0} ≤ C(t,h+1)`, and telescoping a
product of nonnegative block factors gives the paper's
`0 ≤ ∏ U_j - ∏ I_j ≤ ∑_j E_j ∏_{k≠j} U_k`.
-/

namespace Erdos821
namespace Prelim
namespace SieveCalculus

open Finset

/-- One-block truncated inclusion–exclusion sum: `U(t)` for truncation
degree `h` and `t` bad conditions holding. Terms with `a > t` vanish, so
this is `∑_{a=0}^{min(h,t)} (-1)^a C(t,a)`. -/
def blockUpper (h t : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (h + 1), (-1 : ℤ) ^ a * (t.choose a : ℤ)

/-- Closed form at `t = n + 1`: the whole sum collapses to the top term.
This is the paper's `U_j = C(t-1,h_j)` computation (up to the `(-1)^h`
sign, which is `1` for the paper's even `h_j`). -/
theorem blockUpper_succ (h n : ℕ) :
    blockUpper h (n + 1) = (-1 : ℤ) ^ h * (n.choose h : ℤ) := by
  have hS1 : (∑ b ∈ Finset.range h, (-1 : ℤ) ^ b * ((n.choose b : ℕ) : ℤ))
      = (∑ b ∈ Finset.range (h + 1), (-1 : ℤ) ^ b * ((n.choose b : ℕ) : ℤ))
        - (-1 : ℤ) ^ h * ((n.choose h : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ]
    ring
  have hS2 : (∑ b ∈ Finset.range h, (-1 : ℤ) ^ b * ((n.choose (b + 1) : ℕ) : ℤ))
      = -((∑ b ∈ Finset.range (h + 1), (-1 : ℤ) ^ b * ((n.choose b : ℕ) : ℤ))
        - 1) := by
    have e1 : ∀ b : ℕ, (-1 : ℤ) ^ b * ((n.choose (b + 1) : ℕ) : ℤ)
        = -((-1 : ℤ) ^ (b + 1) * ((n.choose (b + 1) : ℕ) : ℤ)) := by
      intro b
      rw [pow_succ]
      ring
    simp only [e1, Finset.sum_neg_distrib]
    congr 1
    have hpeel := Finset.sum_range_succ'
      (fun b => (-1 : ℤ) ^ b * ((n.choose b : ℕ) : ℤ)) h
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hpeel
    linarith
  have hsplit : (∑ b ∈ Finset.range h,
        (-1 : ℤ) ^ (b + 1) * (((n + 1).choose (b + 1) : ℕ) : ℤ))
      = -(∑ b ∈ Finset.range h, (-1 : ℤ) ^ b * ((n.choose b : ℕ) : ℤ))
        - (∑ b ∈ Finset.range h, (-1 : ℤ) ^ b * ((n.choose (b + 1) : ℕ) : ℤ)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [pow_succ, Nat.choose_succ_succ', Nat.cast_add]
    ring
  unfold blockUpper
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  show (∑ b ∈ Finset.range h,
      (-1 : ℤ) ^ (b + 1) * (((n + 1).choose (b + 1) : ℕ) : ℤ)) + 1
      = (-1 : ℤ) ^ h * ((n.choose h : ℕ) : ℤ)
  rw [hsplit, hS1, hS2]
  ring

/-- Value at `t = 0`: only the empty monomial contributes. -/
theorem blockUpper_zero (h : ℕ) : blockUpper h 0 = 1 := by
  have hvan : ∀ b ∈ Finset.range (h + 1), b ≠ 0 →
      (-1 : ℤ) ^ b * (((0 : ℕ).choose b : ℕ) : ℤ) = 0 := by
    intro b _ hb0
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb0), Nat.cast_zero, mul_zero]
  unfold blockUpper
  rw [Finset.sum_eq_single 0 hvan]
  · simp
  · intro hc
    simp at hc

/-- Paper's displayed formula: `1` at `t = 0`, `(-1)^h C(t-1,h)` at `t ≥ 1`. -/
theorem blockUpper_eq (h t : ℕ) :
    blockUpper h t
      = if t = 0 then 1 else (-1 : ℤ) ^ h * (((t - 1).choose h : ℕ) : ℤ) := by
  cases t with
  | zero =>
    rw [if_pos rfl]
    exact blockUpper_zero h
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    exact blockUpper_succ h n

/-- For even `h` (the paper's `h_j` are even) and `t ≥ 1`: `U(t) = C(t-1,h)`. -/
theorem blockUpper_of_even (h t : ℕ) (he : Even h) (ht : 1 ≤ t) :
    blockUpper h t = (((t - 1).choose h : ℕ) : ℤ) := by
  have ht' : t - 1 + 1 = t := Nat.sub_add_cancel ht
  conv_lhs => rw [← ht']
  rw [blockUpper_succ, he.neg_one_pow, one_mul]

/-- Nonnegativity for `t ≥ 1` (towards `U_j ≥ I_j`). -/
theorem blockUpper_nonneg_of_even (h t : ℕ) (he : Even h) (ht : 1 ≤ t) :
    0 ≤ blockUpper h t := by
  rw [blockUpper_of_even h t he ht]
  exact Nat.cast_nonneg _

/-- The paper's `U_j ≥ I_j`: the block polynomial dominates avoidance. -/
theorem blockUpper_ge_indicator (h t : ℕ) (he : Even h) :
    (if t = 0 then (1 : ℤ) else 0) ≤ blockUpper h t := by
  by_cases ht : t = 0
  · subst ht
    simp [blockUpper_zero]
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    rw [if_neg ht, blockUpper_of_even h t he ht1]
    exact Nat.cast_nonneg _

/-- The paper's `U_j - I_j ≤ E_j`: overcount bounded by the degree-`h+1`
monomial sum `C(t,h+1)`, via Pascal's rule. -/
theorem blockUpper_sub_indicator_le_error (h t : ℕ) (he : Even h) :
    blockUpper h t - (if t = 0 then (1 : ℤ) else 0)
      ≤ ((t.choose (h + 1) : ℕ) : ℤ) := by
  by_cases ht : t = 0
  · subst ht
    have e : Nat.choose 0 (h + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [blockUpper_zero, e]
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    rw [if_neg ht, blockUpper_of_even h t he ht1, sub_zero]
    have hpascal : t.choose (h + 1)
        = (t - 1).choose h + (t - 1).choose (h + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht1, Nat.choose_succ_succ']
    calc (((t - 1).choose h : ℕ) : ℤ)
        ≤ (((t - 1).choose h : ℕ) : ℤ)
            + (((t - 1).choose (h + 1) : ℕ) : ℤ) :=
          le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = ((t.choose (h + 1) : ℕ) : ℤ) := by
          rw [hpascal, Nat.cast_add]

/-- Monotonicity of finite products under pointwise bounds (all factors
nonnegative on one side). -/
theorem prod_le_prod_of_nonneg_le {ι : Type*} (J : Finset ι) (I U : ι → ℝ)
    (hI : ∀ j ∈ J, 0 ≤ I j) (hIU : ∀ j ∈ J, I j ≤ U j) :
    ∏ j ∈ J, I j ≤ ∏ j ∈ J, U j :=
  Finset.prod_le_prod₀ (fun j hj => hI j hj) (fun j hj => hIU j hj)

/-- The paper's telescoping inequality for a product of nonnegative block
factors: `0 ≤ ∏ U_j - ∏ I_j ≤ ∑_j E_j ∏_{k≠j} U_k`. -/
theorem prod_telescope_le {ι : Type*} [DecidableEq ι] (J : Finset ι) (I U E : ι → ℝ)
    (hI : ∀ j ∈ J, 0 ≤ I j) (hIU : ∀ j ∈ J, I j ≤ U j)
    (hUE : ∀ j ∈ J, U j - I j ≤ E j) :
    ∏ j ∈ J, U j - ∏ j ∈ J, I j
      ≤ ∑ j ∈ J, E j * ∏ k ∈ J.erase j, U k := by
  revert hI hIU hUE
  induction J using Finset.induction with
  | empty =>
    intro hI hIU hUE
    simp
  | @insert a s has ih =>
    intro hI hIU hUE
    have hIs : ∀ j ∈ s, 0 ≤ I j := fun j hj => hI j (Finset.mem_insert_of_mem hj)
    have hIUs : ∀ j ∈ s, I j ≤ U j := fun j hj => hIU j (Finset.mem_insert_of_mem hj)
    have hUEs : ∀ j ∈ s, U j - I j ≤ E j :=
      fun j hj => hUE j (Finset.mem_insert_of_mem hj)
    have ihle := ih hIs hIUs hUEs
    have hPIU : ∏ j ∈ s, I j ≤ ∏ j ∈ s, U j :=
      prod_le_prod_of_nonneg_le s I U hIs hIUs
    have hPI0 : 0 ≤ ∏ j ∈ s, I j :=
      Finset.prod_nonneg (fun j hj => hIs j hj)
    have hPU0 : 0 ≤ ∏ j ∈ s, U j :=
      Finset.prod_nonneg (fun j hj => le_trans (hIs j hj) (hIUs j hj))
    have hUa0 : 0 ≤ U a :=
      le_trans (hI a (Finset.mem_insert_self a s))
        (hIU a (Finset.mem_insert_self a s))
    have hsuba : 0 ≤ U a - I a :=
      sub_nonneg.mpr (hIU a (Finset.mem_insert_self a s))
    have hterm : ∀ j ∈ s, ∏ k ∈ (insert a s).erase j, U k
        = U a * ∏ k ∈ s.erase j, U k := by
      intro j hj
      have hja : j ≠ a := fun heq => has (heq ▸ hj)
      have herase : (insert a s).erase j = insert a (s.erase j) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hkj, rfl | hks⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hkj, hks⟩
        · rintro (rfl | ⟨hkj, hks⟩)
          · exact ⟨Ne.symm hja, Or.inl rfl⟩
          · exact ⟨hkj, Or.inr hks⟩
      rw [herase, Finset.prod_insert (fun hc => has (Finset.mem_of_mem_erase hc))]
    have hsum : (∑ j ∈ s, E j * ∏ k ∈ (insert a s).erase j, U k)
        = ∑ j ∈ s, E j * (U a * ∏ k ∈ s.erase j, U k) :=
      Finset.sum_congr rfl (fun j hj => by rw [hterm j hj])
    have hb1 : U a * (∏ j ∈ s, U j - ∏ j ∈ s, I j)
        ≤ U a * ∑ j ∈ s, E j * ∏ k ∈ s.erase j, U k :=
      mul_le_mul_of_nonneg_left ihle hUa0
    have hb2 : (U a - I a) * ∏ j ∈ s, I j ≤ E a * ∏ j ∈ s, U j := by
      calc (U a - I a) * ∏ j ∈ s, I j
          ≤ (U a - I a) * ∏ j ∈ s, U j :=
            mul_le_mul_of_nonneg_left hPIU hsuba
        _ ≤ E a * ∏ j ∈ s, U j :=
            mul_le_mul_of_nonneg_right
              (hUE a (Finset.mem_insert_self a s)) hPU0
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.sum_insert has,
      Finset.erase_insert has, hsum]
    calc U a * ∏ j ∈ s, U j - I a * ∏ j ∈ s, I j
        = U a * (∏ j ∈ s, U j - ∏ j ∈ s, I j)
          + (U a - I a) * ∏ j ∈ s, I j := by ring
      _ ≤ U a * (∑ j ∈ s, E j * ∏ k ∈ s.erase j, U k)
          + E a * ∏ j ∈ s, U j :=
          add_le_add hb1 hb2
      _ = E a * ∏ j ∈ s, U j
          + ∑ j ∈ s, E j * (U a * ∏ k ∈ s.erase j, U k) := by
          have e : U a * (∑ j ∈ s, E j * ∏ k ∈ s.erase j, U k)
              = ∑ j ∈ s, E j * (U a * ∏ k ∈ s.erase j, U k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          rw [e]
          exact add_comm _ _

/-! ## Independent-trial expectation bounds -/

/-- One-factor exponential lower bound: `1 - u ≥ exp(-u/η₀)` for
`u ∈ [0, 1-η₀]` (paper: `-log(1-u) ≤ u/η₀`). From `exp t ≥ 1 + t` and
`(1 + v)(1 - η₀v) ≥ 1` on the range. -/
theorem one_sub_ge_exp_neg (η₀ u : ℝ) (hη : 0 < η₀) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 - η₀) : Real.exp (-u / η₀) ≤ 1 - u := by
  have h1u : (0 : ℝ) ≤ 1 - u := by linarith
  have key : (1 : ℝ) ≤ (1 + u / η₀) * (1 - u) := by
    have hηne : η₀ ≠ 0 := ne_of_gt hη
    have h1 : (1 + u / η₀) * (1 - u) - 1 = (u / η₀) * (1 - η₀ - u) := by
      field_simp
      ring
    have h2 : 0 ≤ (u / η₀) * (1 - η₀ - u) :=
      mul_nonneg (div_nonneg hu0 hη.le) (by linarith)
    linarith
  have hexp : (1 : ℝ) + u / η₀ ≤ Real.exp (u / η₀) := by
    have h := Real.add_one_le_exp (u / η₀)
    linarith
  have hprod : (1 : ℝ) ≤ Real.exp (u / η₀) * (1 - u) :=
    calc (1 : ℝ) ≤ (1 + u / η₀) * (1 - u) := key
      _ ≤ Real.exp (u / η₀) * (1 - u) :=
          mul_le_mul_of_nonneg_right (by linarith [hexp]) h1u
  have hE : (0 : ℝ) < Real.exp (-u / η₀) := Real.exp_pos _
  calc Real.exp (-u / η₀) = Real.exp (-u / η₀) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-u / η₀) * (Real.exp (u / η₀) * (1 - u)) :=
        mul_le_mul_of_nonneg_left hprod hE.le
    _ = 1 - u := by
        have hexp0 : -u / η₀ + u / η₀ = (0 : ℝ) := by
          rw [neg_div]
          exact neg_add_cancel _
        calc Real.exp (-u / η₀) * (Real.exp (u / η₀) * (1 - u))
            = (Real.exp (-u / η₀) * Real.exp (u / η₀)) * (1 - u) := by ring
          _ = Real.exp (-u / η₀ + u / η₀) * (1 - u) := by
              rw [Real.exp_add]
          _ = 1 - u := by rw [hexp0, Real.exp_zero, one_mul]

/-- Block avoidance lower bound: under `0 ≤ g ≤ 1 - η₀` and total mass
`≤ C`, `∏ (1 - g) ≥ exp(-C/η₀)` (paper's `a_j ≥ exp(-C/η₀) =: a_*`). -/
theorem block_avoidance_ge {ι : Type*} (B : Finset ι) (g : ι → ℝ) (η₀ C : ℝ)
    (hη : 0 < η₀)
    (hg0 : ∀ p ∈ B, 0 ≤ g p) (hg1 : ∀ p ∈ B, g p ≤ 1 - η₀)
    (hsum : ∑ p ∈ B, g p ≤ C) :
    Real.exp (-C / η₀) ≤ ∏ p ∈ B, (1 - g p) := by
  have hfac : ∀ p ∈ B, Real.exp (-(g p) / η₀) ≤ 1 - g p :=
    fun p hp => one_sub_ge_exp_neg η₀ (g p) hη (hg0 p hp) (hg1 p hp)
  have hexp_prod : ∏ p ∈ B, Real.exp (-(g p) / η₀)
      = Real.exp (-(∑ p ∈ B, g p) / η₀) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  have hsd : (∑ p ∈ B, g p) / η₀ ≤ C / η₀ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hη.le)
  calc Real.exp (-C / η₀) ≤ Real.exp (-(∑ p ∈ B, g p) / η₀) := by
        apply Real.exp_le_exp.mpr
        simp only [neg_div]
        exact neg_le_neg hsd
    _ = ∏ p ∈ B, Real.exp (-(g p) / η₀) := hexp_prod.symm
    _ ≤ ∏ p ∈ B, (1 - g p) :=
        Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) hfac

/-- Degree-zero case of the symmetric bound (both sides are one). -/
theorem esymm_zero {ι : Type*} [DecidableEq ι] (B : Finset ι) (g : ι → ℝ) :
    (∑ d ∈ B.powersetCard 0, ∏ p ∈ d, g p) * (Nat.factorial 0 : ℝ)
      ≤ (∑ p ∈ B, g p) ^ 0 := by
  simp [Finset.powersetCard_zero]

/-- Elementary symmetric bound, multiplied form (paper's
`e_j ≤ C^{h_j+1}/(h_j+1)!` core): the degree-`m` squarefree monomial sum
times `m!` is at most the `m`-th power of the total. Induction on the
index set; the step uses `powersetCard_succ_insert` and a binomial
two-term bound proved by its own induction (no analysis). -/
theorem esymm_mul_factorial_le {ι : Type*} [DecidableEq ι] (B : Finset ι)
    (g : ι → ℝ) (m : ℕ) (h0 : ∀ p ∈ B, 0 ≤ g p) :
    (∑ d ∈ B.powersetCard m, ∏ p ∈ d, g p) * (Nat.factorial m : ℝ)
      ≤ (∑ p ∈ B, g p) ^ m := by
  revert m h0
  induction B using Finset.induction with
  | empty =>
    intro m h0
    cases m with
    | zero => exact esymm_zero _ _
    | succ n =>
      show (∑ d ∈ (∅ : Finset ι).powersetCard (n + 1), ∏ p ∈ d, g p)
          * ((Nat.factorial (n + 1) : ℝ)) ≤ (∑ p ∈ (∅ : Finset ι), g p) ^ (n + 1)
      have hempty : (∅ : Finset ι).powersetCard (n + 1) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_powersetCard,
          Finset.card_empty]
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hempty, Finset.sum_empty, zero_mul]
      exact pow_nonneg (Finset.sum_nonneg (fun p hp => h0 p hp)) _
  | @insert q B₀ has ih =>
    intro m h0
    have h0₀ : ∀ p ∈ B₀, 0 ≤ g p := fun p hp => h0 p (Finset.mem_insert_of_mem hp)
    have h0q : 0 ≤ g q := h0 q (Finset.mem_insert_self q B₀)
    have hS0 : 0 ≤ ∑ p ∈ B₀, g p := Finset.sum_nonneg (fun p hp => h0₀ p hp)
    cases m with
    | zero => exact esymm_zero _ _
    | succ n =>
      show (∑ d ∈ (insert q B₀).powersetCard (n + 1), ∏ p ∈ d, g p)
          * ((Nat.factorial (n + 1) : ℝ))
          ≤ (∑ p ∈ insert q B₀, g p) ^ (n + 1)
      have hS : (∑ p ∈ insert q B₀, g p) = (∑ p ∈ B₀, g p) + g q := by
        rw [Finset.sum_insert has]; ring
      have hsplit : ((insert q B₀).powersetCard (n + 1))
          = B₀.powersetCard (n + 1) ∪ (B₀.powersetCard n).image (insert q) :=
        Finset.powersetCard_succ_insert has n
      have hdisj : Disjoint (B₀.powersetCard (n + 1))
          ((B₀.powersetCard n).image (insert q)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        obtain ⟨d', hd'mem, hd'eq⟩ := Finset.mem_image.mp hd2
        have hqd : q ∈ d := hd'eq ▸ Finset.mem_insert_self q d'
        have hqd' : q ∉ d := by
          have hdsub : d ⊆ B₀ := (Finset.mem_powersetCard.mp hd1).1
          exact fun h => has (hdsub h)
        exact hqd' hqd
      have hsum : (∑ d ∈ (insert q B₀).powersetCard (n + 1), ∏ p ∈ d, g p)
          = (∑ d ∈ B₀.powersetCard (n + 1), ∏ p ∈ d, g p)
            + ∑ d ∈ (B₀.powersetCard n).image (insert q), ∏ p ∈ d, g p := by
        rw [hsplit, Finset.sum_union hdisj]
      have hinj : Set.InjOn (insert q : Finset ι → Finset ι)
          ↑(B₀.powersetCard n) := by
        intro d₁ hd₁ d₂ hd₂ heq
        have hq1 : q ∉ d₁ := by
          have hdsub : d₁ ⊆ B₀ :=
            (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hd₁)).1
          exact fun h => has (hdsub h)
        have hq2 : q ∉ d₂ := by
          have hdsub : d₂ ⊆ B₀ :=
            (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hd₂)).1
          exact fun h => has (hdsub h)
        calc d₁ = (insert q d₁).erase q := (Finset.erase_insert hq1).symm
          _ = (insert q d₂).erase q := by rw [heq]
          _ = d₂ := Finset.erase_insert hq2
      have hprod_ins : ∀ d ∈ B₀.powersetCard n,
          (∏ p ∈ insert q d, g p) = g q * ∏ p ∈ d, g p := by
        intro d hd
        have hqd : q ∉ d := fun h =>
          has ((Finset.mem_powersetCard.mp hd).1 h)
        exact Finset.prod_insert hqd
      have himg : (∑ d ∈ (B₀.powersetCard n).image (insert q), ∏ p ∈ d, g p)
          = g q * ∑ d ∈ B₀.powersetCard n, ∏ p ∈ d, g p := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        exact hprod_ins d hd
      -- binomial two-term bound by its own induction
      have hbin : ∀ k : ℕ, (∑ p ∈ B₀, g p) ^ (k + 1)
            + ((k + 1 : ℕ) : ℝ) * g q * (∑ p ∈ B₀, g p) ^ k
          ≤ ((∑ p ∈ B₀, g p) + g q) ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          show (∑ p ∈ B₀, g p) ^ (k + 1 + 1)
              + (((k + 1 + 1 : ℕ)) : ℝ) * g q * (∑ p ∈ B₀, g p) ^ (k + 1)
              ≤ ((∑ p ∈ B₀, g p) + g q) ^ (k + 1 + 1)
          have hSg : (0 : ℝ) ≤ (∑ p ∈ B₀, g p) + g q := add_nonneg hS0 h0q
          have hmul := mul_le_mul_of_nonneg_right ihk hSg
          have hexp : ((∑ p ∈ B₀, g p) + g q) ^ (k + 1)
              * ((∑ p ∈ B₀, g p) + g q)
              = ((∑ p ∈ B₀, g p) + g q) ^ (k + 1 + 1) := by
            calc ((∑ p ∈ B₀, g p) + g q) ^ (k + 1)
                * ((∑ p ∈ B₀, g p) + g q)
                = ((∑ p ∈ B₀, g p) + g q) ^ ((k + 1) + 1) :=
                  (pow_succ _ _).symm
              _ = ((∑ p ∈ B₀, g p) + g q) ^ (k + 1 + 1) := rfl
          have hnn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
              * (g q ^ 2 * (∑ p ∈ B₀, g p) ^ k) :=
            mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (sq_nonneg _) (pow_nonneg hS0 _))
          have key : ((∑ p ∈ B₀, g p) ^ (k + 1)
                + ((k + 1 : ℕ) : ℝ) * g q * (∑ p ∈ B₀, g p) ^ k)
              * ((∑ p ∈ B₀, g p) + g q)
              - ((∑ p ∈ B₀, g p) ^ (k + 1 + 1)
                + (((k + 1 + 1 : ℕ)) : ℝ) * g q * (∑ p ∈ B₀, g p) ^ (k + 1))
              = ((k + 1 : ℕ) : ℝ) * (g q ^ 2 * (∑ p ∈ B₀, g p) ^ k) := by
            push_cast
            ring
          rw [hexp] at hmul
          linarith [hmul, key, hnn]
      have hA : (∑ d ∈ B₀.powersetCard (n + 1), ∏ p ∈ d, g p)
          * ((Nat.factorial (n + 1) : ℝ)) ≤ (∑ p ∈ B₀, g p) ^ (n + 1) := ih _ h0₀
      have hAn : (∑ d ∈ B₀.powersetCard n, ∏ p ∈ d, g p) * (Nat.factorial n : ℝ)
          ≤ (∑ p ∈ B₀, g p) ^ n := ih _ h0₀
      have hfactR : ((Nat.factorial (n + 1) : ℝ))
          = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
        exact_mod_cast Nat.factorial_succ n
      have e2 : (g q * ∑ d ∈ B₀.powersetCard n, ∏ p ∈ d, g p)
          * ((Nat.factorial (n + 1) : ℝ))
          ≤ ((n + 1 : ℕ) : ℝ) * g q * (∑ p ∈ B₀, g p) ^ n := by
        have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * g q :=
          mul_nonneg (Nat.cast_nonneg _) h0q
        have hstep : (g q * ∑ d ∈ B₀.powersetCard n, ∏ p ∈ d, g p)
            * (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ))
            ≤ (((n + 1 : ℕ) : ℝ) * g q) * ((∑ p ∈ B₀, g p) ^ n) := by
          have hbase : (∑ d ∈ B₀.powersetCard n, ∏ p ∈ d, g p)
              * (Nat.factorial n : ℝ) ≤ (∑ p ∈ B₀, g p) ^ n := hAn
          calc (g q * ∑ d ∈ B₀.powersetCard n, ∏ p ∈ d, g p)
              * (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ))
              = (((n + 1 : ℕ) : ℝ) * g q)
                * ((∑ d ∈ B₀.powersetCard n, ∏ p ∈ d, g p)
                  * (Nat.factorial n : ℝ)) := by ring
            _ ≤ (((n + 1 : ℕ) : ℝ) * g q) * ((∑ p ∈ B₀, g p) ^ n) :=
                mul_le_mul_of_nonneg_left hbase hnn
        rw [hfactR]
        exact hstep
      rw [hS, hsum, himg]
      calc ((∑ d ∈ B₀.powersetCard (n + 1), ∏ p ∈ d, g p)
            + g q * ∑ d ∈ B₀.powersetCard n, ∏ p ∈ d, g p)
          * ((Nat.factorial (n + 1) : ℝ))
          = ((∑ d ∈ B₀.powersetCard (n + 1), ∏ p ∈ d, g p)
            * ((Nat.factorial (n + 1) : ℝ)))
            + ((g q * ∑ d ∈ B₀.powersetCard n, ∏ p ∈ d, g p)
              * ((Nat.factorial (n + 1) : ℝ))) := by ring
        _ ≤ (∑ p ∈ B₀, g p) ^ (n + 1)
            + ((n + 1 : ℕ) : ℝ) * g q * (∑ p ∈ B₀, g p) ^ n :=
            add_le_add hA e2
        _ ≤ ((∑ p ∈ B₀, g p) + g q) ^ (n + 1) := hbin n

/-- Divided form of the symmetric bound. -/
theorem esymm_le {ι : Type*} [DecidableEq ι] (B : Finset ι)
    (g : ι → ℝ) (m : ℕ) (h0 : ∀ p ∈ B, 0 ≤ g p) :
    (∑ d ∈ B.powersetCard m, ∏ p ∈ d, g p)
      ≤ (∑ p ∈ B, g p) ^ m / (Nat.factorial m : ℝ) := by
  have hpos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.factorial_ne_zero m))
  rw [le_div_iff₀ hpos]
  exact esymm_mul_factorial_le B g m h0

/-! ## Factorial tails and the `R_h ≪ e^{-h}` decay -/

/-- Factorial tail term `C^{m+1}/(m+1)!` dominating `e_j`
(paper's `C^{h_j+1}/(h_j+1)!`). -/
noncomputable def tailTerm (C : ℝ) (m : ℕ) : ℝ :=
  C ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)

theorem tailTerm_nonneg {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    0 ≤ tailTerm C m := by
  unfold tailTerm
  apply div_nonneg (pow_nonneg hC _)
  exact Nat.cast_nonneg _

theorem tailTerm_succ (C : ℝ) (m : ℕ) :
    tailTerm C (m + 1) = tailTerm C m * (C / ((m : ℝ) + 2)) := by
  unfold tailTerm
  have hfact1 : ((Nat.factorial (m + 1) : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _)))
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have h_nat : Nat.factorial (m + 1 + 1) = (m + 1 + 1) * Nat.factorial (m + 1) :=
    Nat.factorial_succ (m + 1)
  have hcast : (((m + 1 + 1 : ℕ)) : ℝ) = ((m : ℝ) + 2) := by push_cast; ring
  have hfact_eq : ((Nat.factorial (m + 1 + 1) : ℕ) : ℝ)
      = (((m : ℝ) + 2)) * ((Nat.factorial (m + 1) : ℕ) : ℝ) := by
    calc ((Nat.factorial (m + 1 + 1) : ℕ) : ℝ)
        = (((m + 1 + 1 : ℕ)) : ℝ) * ((Nat.factorial (m + 1) : ℕ) : ℝ) := by
          rw [h_nat, Nat.cast_mul]
      _ = (((m : ℝ) + 2)) * ((Nat.factorial (m + 1) : ℕ) : ℝ) := by
          rw [hcast]
  rw [pow_succ, hfact_eq]
  field_simp

/-- One-step ratio bound by `1/e` once the denominator exceeds `e*C`. -/
theorem ratio_le_inv_exp_one {C : ℝ} (hC : 0 ≤ C) (m : ℕ)
    (hden : Real.exp 1 * C ≤ (m : ℝ) + 2) :
    C / ((m : ℝ) + 2) ≤ (Real.exp 1)⁻¹ := by
  have hexp : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  by_cases hC0 : C = 0
  · simp [hC0, inv_nonneg.mpr hexp.le]
  · have h2 : C * Real.exp 1 ≤ (m : ℝ) + 2 := by
      calc C * Real.exp 1 = Real.exp 1 * C := by ring
        _ ≤ (m : ℝ) + 2 := hden
    rw [div_le_iff₀ hm]
    have hdiv : (Real.exp 1)⁻¹ * ((m : ℝ) + 2) = ((m : ℝ) + 2) / Real.exp 1 := by
      rw [div_eq_mul_inv, mul_comm]
    rw [hdiv, le_div_iff₀ hexp]
    exact h2

/-- Geometric decay of the tail from `m₀` onward. -/
theorem tailTerm_le_geometric {C : ℝ} (hC : 0 ≤ C) (m₀ m : ℕ)
    (hden : Real.exp 1 * C ≤ (m₀ : ℝ) + 2) (hm : m₀ ≤ m) :
    tailTerm C m ≤ tailTerm C m₀ * ((Real.exp 1)⁻¹ ^ (m - m₀)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ n hn ih =>
    have hden_n : Real.exp 1 * C ≤ (n : ℝ) + 2 := by
      have h1 : ((m₀ : ℝ) + 2) ≤ ((n : ℝ) + 2) := by
        have : (m₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact le_trans hden h1
    have hratio := ratio_le_inv_exp_one hC n hden_n
    have hr_nonneg : (0 : ℝ) ≤ (Real.exp 1)⁻¹ :=
      inv_nonneg.mpr (Real.exp_pos _).le
    have hpow_nn : (0 : ℝ) ≤ (Real.exp 1)⁻¹ ^ (n - m₀) :=
      pow_nonneg hr_nonneg _
    have htail0 : (0 : ℝ) ≤ tailTerm C m₀ := tailTerm_nonneg hC m₀
    have hratio_nn : (0 : ℝ) ≤ C / ((n : ℝ) + 2) :=
      div_nonneg hC (by positivity)
    have hsub : n + 1 - m₀ = (n - m₀) + 1 := by omega
    rw [tailTerm_succ, hsub, pow_succ]
    calc tailTerm C n * (C / ((n : ℝ) + 2))
        ≤ (tailTerm C m₀ * (Real.exp 1)⁻¹ ^ (n - m₀)) * (Real.exp 1)⁻¹ :=
          mul_le_mul ih hratio hratio_nn (mul_nonneg htail0 hpow_nn)
      _ = tailTerm C m₀ * ((Real.exp 1)⁻¹ ^ (n - m₀) * (Real.exp 1)⁻¹) := by ring

/-- Finite geometric partial sums: `(∑ s^j)(1-s) = 1-s^N`. -/
theorem geom_mul_one_sub {s : ℝ} (N : ℕ) :
    (∑ j ∈ Finset.range N, s ^ j) * (1 - s) = 1 - s ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

/-- Partial geometric sums are bounded by `1/(1-s)` for `0 ≤ s < 1`. -/
theorem geom_sum_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, s ^ j ≤ 1 / (1 - s) := by
  have h1s : (0 : ℝ) < 1 - s := by linarith
  have hsN : (0 : ℝ) ≤ s ^ N := pow_nonneg hs0 _
  have h := geom_mul_one_sub (s := s) N
  have hle : (∑ j ∈ Finset.range N, s ^ j) * (1 - s) ≤ 1 := by
    rw [h]
    linarith
  rw [le_div_iff₀ h1s]
  exact hle

/-- Shifted geometric sums `∑ s^{j+1} ≤ s/(1-s)`. -/
theorem geom_succ_sum_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, s ^ (j + 1) ≤ s / (1 - s) := by
  have h : ∑ j ∈ Finset.range N, s ^ (j + 1)
      = s * ∑ j ∈ Finset.range N, s ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', mul_comm]
  rw [h]
  have hsum := geom_sum_le hs0 hs1 N
  calc s * ∑ j ∈ Finset.range N, s ^ j
      ≤ s * (1 / (1 - s)) := by
        apply mul_le_mul_of_nonneg_left hsum hs0
    _ = s / (1 - s) := by rw [mul_one_div]

/-- Level exponent sum: partial sums of `(j+1)/2^j` equal `4-(N+2)/2^{N-1}`. -/
theorem level_sum_eq (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range N, (((j : ℝ) + 1) / (2 : ℝ) ^ j)
      = 4 - (((N : ℝ) + 2) / (2 : ℝ) ^ (N - 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih]
    have hexp_eq : n + 1 - 1 = n := by omega
    rw [hexp_eq]
    push_cast
    have hn1 : n = (n - 1) + 1 := by omega
    have hpow_rel : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [hn1]
      rw [pow_succ']
    have h1 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpow_rel]
    field_simp
    ring

/-- Level exponent sums are at most `4` (paper: `∑ h(j+1)2^{-j} = 4h`). -/
theorem level_sum_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (((j : ℝ) + 1) / (2 : ℝ) ^ j) ≤ 4 := by
  by_cases hN : N = 0
  · simp [hN, Finset.sum_empty]
  · have h1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    rw [level_sum_eq N h1]
    have hnn : (0 : ℝ) ≤ (((N : ℝ) + 2) / (2 : ℝ) ^ (N - 1)) := by positivity
    linarith

/-- . -/
theorem exp_neg_one : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := by
  have h : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  exact eq_inv_of_mul_eq_one_left h

/--  for . -/
theorem exp_neg_nat (n : ℕ) :
    Real.exp (-((n : ℕ) : ℝ)) = ((Real.exp 1)⁻¹ ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hcast : (((k + 1 : ℕ)) : ℝ) = ((k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, neg_add, Real.exp_add, ih, exp_neg_one, pow_succ]

/-- Uniform factorial-tail sum bound ,
independent of the number of blocks (paper's ). -/
theorem exists_tailSum_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ m₀ : ℕ, ∃ K₀ : ℝ, 0 < K₀ ∧ Real.exp 1 * C ≤ (m₀ : ℝ) + 2 ∧
      ∀ h : ℕ, m₀ ≤ h → 1 ≤ h → ∀ N : ℕ,
        ∑ j ∈ Finset.range N, tailTerm C ((j + 1) * h)
          ≤ K₀ * Real.exp (-((h : ℕ) : ℝ)) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (Real.exp 1 * C - 2)
  have hden0 : Real.exp 1 * C ≤ (m₀ : ℝ) + 2 := by linarith
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hr0 : (0 : ℝ) ≤ (Real.exp 1)⁻¹ := inv_nonneg.mpr hexp_pos.le
  have hr1 : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ he1
  have hrpos : (0 : ℝ) < (Real.exp 1)⁻¹ := inv_pos.mpr hexp_pos
  have h1r : (0 : ℝ) < 1 - (Real.exp 1)⁻¹ := by linarith
  have hrpow0 : ∀ n : ℕ, (0 : ℝ) < (Real.exp 1)⁻¹ ^ n :=
    fun n => pow_pos hrpos n
  -- constant , plus one for positivity
  set r : ℝ := (Real.exp 1)⁻¹ with hrdef
  have hrm0 : (0 : ℝ) < r ^ m₀ := hrpow0 m₀
  set K1 : ℝ := tailTerm C m₀ / r ^ m₀ / (1 - r) with hK1
  have hK1nn : 0 ≤ K1 := by
    unfold K1
    apply div_nonneg
    · apply div_nonneg (tailTerm_nonneg hC m₀) (pow_nonneg hr0 _)
    · linarith
  refine ⟨m₀, K1 + 1, by positivity, hden0, fun h hh0 hh1 N => ?_⟩
  have hrh : r ^ h = Real.exp (-((h : ℕ) : ℝ)) := by
    rw [hrdef, ← exp_neg_nat]
  -- each term bounded by 
  have hterm : ∀ j : ℕ, tailTerm C ((j + 1) * h)
      ≤ (tailTerm C m₀ / r ^ m₀) * (r ^ h) ^ (j + 1) := by
    intro j
    have hmh : m₀ ≤ (j + 1) * h := by
      calc m₀ ≤ h := hh0
        _ ≤ (j + 1) * h := Nat.le_mul_of_pos_left h (Nat.succ_pos j)
    have hgeo := tailTerm_le_geometric hC m₀ ((j + 1) * h) hden0 hmh
    have hsub_add : m₀ + ((j + 1) * h - m₀) = (j + 1) * h :=
      Nat.add_sub_cancel' hmh
    have hpow_eq : r ^ ((j + 1) * h)
        = r ^ m₀ * r ^ ((j + 1) * h - m₀) := by
      rw [← pow_add, hsub_add]
    have hpow_eq2 : r ^ ((j + 1) * h) = (r ^ h) ^ (j + 1) := by
      rw [← pow_mul, mul_comm]
    have hdiv : r ^ ((j + 1) * h - m₀)
        = r ^ ((j + 1) * h) / r ^ m₀ := by
      rw [eq_div_iff (ne_of_gt hrm0), hpow_eq, mul_comm]
    rw [← hrdef] at hgeo
    calc tailTerm C ((j + 1) * h)
        ≤ tailTerm C m₀ * r ^ ((j + 1) * h - m₀) := hgeo
      _ = tailTerm C m₀ * (r ^ ((j + 1) * h) / r ^ m₀) := by rw [hdiv]
      _ = (tailTerm C m₀ / r ^ m₀) * r ^ ((j + 1) * h) := by ring
      _ = (tailTerm C m₀ / r ^ m₀) * (r ^ h) ^ (j + 1) := by rw [hpow_eq2]
  have hsum : ∑ j ∈ Finset.range N, tailTerm C ((j + 1) * h)
      ≤ (tailTerm C m₀ / r ^ m₀) * ((r ^ h) / (1 - r ^ h)) := by
    calc ∑ j ∈ Finset.range N, tailTerm C ((j + 1) * h)
        ≤ ∑ j ∈ Finset.range N, (tailTerm C m₀ / r ^ m₀) * (r ^ h) ^ (j + 1) := by
          apply Finset.sum_le_sum
          intro j _
          exact hterm j
      _ = (tailTerm C m₀ / r ^ m₀) * ∑ j ∈ Finset.range N, (r ^ h) ^ (j + 1) := by
          rw [Finset.mul_sum]
      _ ≤ (tailTerm C m₀ / r ^ m₀) * ((r ^ h) / (1 - r ^ h)) := by
          have hrh0 : (0 : ℝ) ≤ r ^ h := pow_nonneg hr0 _
          have hrh1 : r ^ h < 1 := by
            calc r ^ h ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le hh1
              _ = r := pow_one r
              _ < 1 := hr1
          have hle := geom_succ_sum_le hrh0 hrh1 N
          apply mul_le_mul_of_nonneg_left hle
          apply div_nonneg (tailTerm_nonneg hC m₀) (pow_nonneg hr0 _)
  have hrh_le : r ^ h ≤ r := by
    calc r ^ h ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le hh1
      _ = r := pow_one r
  have hden_ineq : (1 : ℝ) - r ≤ 1 - r ^ h := by linarith [pow_nonneg hr0 h]
  have h1rh : (0 : ℝ) < 1 - r ^ h := by
    have : r ^ h < 1 := by
      calc r ^ h ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le hh1
        _ = r := pow_one r
        _ < 1 := hr1
    linarith
  have hfrac : (r ^ h) / (1 - r ^ h) ≤ r ^ h / (1 - r) :=
    div_le_div_of_nonneg_left (pow_nonneg hr0 h) h1r hden_ineq
  have hpos_div : (0 : ℝ) ≤ tailTerm C m₀ / r ^ m₀ :=
    div_nonneg (tailTerm_nonneg hC m₀) (pow_nonneg hr0 _)
  have heqK : K1 * (r ^ h)
      = (tailTerm C m₀ / r ^ m₀) * (r ^ h / (1 - r)) := by
    unfold K1
    ring
  have hK1_eq : (tailTerm C m₀ / r ^ m₀) * ((r ^ h) / (1 - r ^ h))
      ≤ K1 * (r ^ h) := by
    rw [heqK]
    exact mul_le_mul_of_nonneg_left hfrac hpos_div
  calc ∑ j ∈ Finset.range N, tailTerm C ((j + 1) * h)
      ≤ (tailTerm C m₀ / r ^ m₀) * ((r ^ h) / (1 - r ^ h)) := hsum
    _ ≤ K1 * (r ^ h) := hK1_eq
    _ = K1 * Real.exp (-((h : ℕ) : ℝ)) := by rw [← hrh]
    _ ≤ (K1 + 1) * Real.exp (-((h : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith

end SieveCalculus
end Prelim
end Erdos821

end

-- Source module Erdos821.Prelim.BlockSieve
section
/-!
# Block sieve, pointwise assembly (`lem:sieve`, "more precisely" part)

This file assembles the block polynomials of `lem:sieve` in
`01-preliminaries.tex` at the pointwise (evaluation) level, on top of the
identities in `SieveCalculus`.

Setup: finitely many blocks `B j` of sieve primes (`J : Finset ιb`), even
truncation degrees `e j`, and for each object the finset `bad` of its bad
primes covered by the blocks. With `t_j = |(bad ∩ B j)|`:
* `blkU j = U_j(t_j)` (one-block inclusion–exclusion value),
* `blkI j = 1_{t_j = 0}` (block avoidance),
* `blkE j = C(t_j, e_j + 1)` (degree-`e_j+1` error),
* `Uval = ∏ blkU`, `Vval = Uval - ∑ blkE_j ∏_{k≠j} blkU_k`.

We prove the paper's pointwise claims: `V ≤ 1_{no bad} ≤ U`, `U ≥ 0`,
and that the overcount `U - 1_{no bad}` is dominated by the pointwise
nonnegative `U - V`.

The expanded coefficient/support/level bounds (`|λ_d| ≤ 1` on squarefree
`d ≤ z^{4h+2}`), the expectation estimates (`a_j`, `e_j`, `R_h ≪ e^{-h}`),
the counting conclusion `eq:block-sieve`, and the rough-integer corollary
follow next, using `Mertens` for the density products.
-/

namespace Erdos821
namespace Prelim
namespace BlockSieve

open Finset

variable {ιb : Type*} [DecidableEq ιb]

/-- One-block inclusion–exclusion value at the bad count of the block. -/
def blkU (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (j : ιb) : ℝ :=
  ((SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) : ℤ) : ℝ)

/-- One-block avoidance indicator. -/
def blkI (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (j : ιb) : ℝ :=
  if bad ∩ B j = ∅ then 1 else 0

/-- One-block degree-`(e_j+1)` error value. -/
def blkE (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (j : ιb) : ℝ :=
  (((bad ∩ B j).card.choose (e j + 1) : ℕ) : ℝ)

/-- Upper polynomial value: product of block values. -/
def Uval (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) : ℝ :=
  ∏ j ∈ J, blkU J B e bad j

/-- Lower polynomial value: upper minus the correction sum. -/
def Vval (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) : ℝ :=
  Uval J B e bad - ∑ j ∈ J, blkE J B e bad j * ∏ k ∈ J.erase j, blkU J B e bad k

theorem blkU_nonneg (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (he : ∀ j ∈ J, Even (e j)) {j : ιb} (hj : j ∈ J) :
    0 ≤ blkU J B e bad j := by
  by_cases hempty : bad ∩ B j = ∅
  · have ht0 : (bad ∩ B j).card = 0 := Finset.card_eq_zero.mpr hempty
    have gU : blkU J B e bad j
        = ((SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) : ℤ) : ℝ) := rfl
    rw [gU, ht0, SieveCalculus.blockUpper_zero, Int.cast_one]
    exact zero_le_one
  · have ht1 : 1 ≤ (bad ∩ B j).card := Nat.pos_of_ne_zero (fun hcon =>
      hempty (Finset.card_eq_zero.mp hcon))
    have h := SieveCalculus.blockUpper_nonneg_of_even (e j) _ (he j hj) ht1
    have gU : blkU J B e bad j
        = ((SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) : ℤ) : ℝ) := rfl
    rw [gU]
    exact_mod_cast h

theorem blkI_nonneg (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) {j : ιb} : 0 ≤ blkI J B e bad j := by
  simp only [blkI]
  split_ifs <;> norm_num

theorem blkI_le_blkU (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (he : ∀ j ∈ J, Even (e j)) {j : ιb} (hj : j ∈ J) :
    blkI J B e bad j ≤ blkU J B e bad j := by
  by_cases hempty : bad ∩ B j = ∅
  · have ht0 : (bad ∩ B j).card = 0 := Finset.card_eq_zero.mpr hempty
    have gU : blkU J B e bad j
        = ((SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) : ℤ) : ℝ) := rfl
    have gI : blkI J B e bad j = 1 := by simp only [blkI, if_pos hempty]
    rw [gU, gI, ht0, SieveCalculus.blockUpper_zero, Int.cast_one]
  · have gI : blkI J B e bad j = 0 := by simp only [blkI, if_neg hempty]
    rw [gI]
    exact blkU_nonneg J B e bad he hj

theorem blkU_sub_blkI_le_blkE (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (he : ∀ j ∈ J, Even (e j)) {j : ιb} (hj : j ∈ J) :
    blkU J B e bad j - blkI J B e bad j ≤ blkE J B e bad j := by
  by_cases hempty : bad ∩ B j = ∅
  · have ht0 : (bad ∩ B j).card = 0 := Finset.card_eq_zero.mpr hempty
    have gU : blkU J B e bad j
        = ((SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) : ℤ) : ℝ) := rfl
    have gI : blkI J B e bad j = 1 := by simp only [blkI, if_pos hempty]
    have gE : blkE J B e bad j
        = ((((bad ∩ B j).card.choose (e j + 1) : ℕ)) : ℝ) := rfl
    rw [gU, gI, gE, ht0, SieveCalculus.blockUpper_zero, Int.cast_one, sub_self]
    exact Nat.cast_nonneg _
  · have htne : (bad ∩ B j).card ≠ 0 := fun hcon =>
      hempty (Finset.card_eq_zero.mp hcon)
    have ht1 : 1 ≤ (bad ∩ B j).card := Nat.pos_of_ne_zero htne
    have gU : blkU J B e bad j
        = ((SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) : ℤ) : ℝ) := rfl
    have gI : blkI J B e bad j = 0 := by simp only [blkI, if_neg hempty]
    have gE : blkE J B e bad j
        = ((((bad ∩ B j).card.choose (e j + 1) : ℕ)) : ℝ) := rfl
    rw [gU, gI, gE, sub_zero]
    have h := SieveCalculus.blockUpper_sub_indicator_le_error (e j)
      ((bad ∩ B j).card) (he j hj)
    rw [if_neg htne, sub_zero] at h
    exact_mod_cast h

/-- The product of block avoidances is the global avoidance indicator
(needs every bad prime to live in some block). -/
theorem prod_blkI_eq_avoid (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (hcov : bad ⊆ J.biUnion B) :
    ∏ j ∈ J, blkI J B e bad j = (if bad = ∅ then (1 : ℝ) else 0) := by
  by_cases hb : bad = ∅
  · simp only [if_pos hb]
    apply Finset.prod_eq_one
    intro j _
    simp only [blkI]
    simp [hb]
  · simp only [if_neg hb]
    obtain ⟨p, hpb⟩ := Finset.nonempty_iff_ne_empty.mpr hb
    have hcovp := hcov hpb
    rw [Finset.mem_biUnion] at hcovp
    obtain ⟨j, hjJ, hjB⟩ := hcovp
    apply Finset.prod_eq_zero hjJ
    have hne : ¬ bad ∩ B j = ∅ := by
      intro hcon
      have hmem : p ∈ bad ∩ B j := Finset.mem_inter.mpr ⟨hpb, hjB⟩
      rw [hcon] at hmem
      exact Finset.notMem_empty p hmem
    simp only [blkI, if_neg hne]

/-- The paper's `1_{no bad} ≤ U`: the upper value dominates avoidance. -/
theorem Uval_ge_avoid (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (hcov : bad ⊆ J.biUnion B)
    (he : ∀ j ∈ J, Even (e j)) :
    (if bad = ∅ then (1 : ℝ) else 0) ≤ Uval J B e bad := by
  have hle := SieveCalculus.prod_le_prod_of_nonneg_le J (blkI J B e bad)
    (blkU J B e bad) (fun j _ => blkI_nonneg J B e bad)
    (fun j hj => blkI_le_blkU J B e bad he hj)
  rw [prod_blkI_eq_avoid J B e bad hcov] at hle
  show (if bad = ∅ then (1 : ℝ) else 0) ≤ ∏ j ∈ J, blkU J B e bad j
  exact hle

/-- The paper's `U ≥ 0`. -/
theorem Uval_nonneg (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (he : ∀ j ∈ J, Even (e j)) : 0 ≤ Uval J B e bad :=
  Finset.prod_nonneg (fun j hj => blkU_nonneg J B e bad he hj)

/-- The paper's `V ≤ 1_{no bad}`: the lower value is below avoidance,
by the telescoping inequality. -/
theorem Vval_le_avoid (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (hcov : bad ⊆ J.biUnion B)
    (he : ∀ j ∈ J, Even (e j)) :
    Vval J B e bad ≤ (if bad = ∅ then (1 : ℝ) else 0) := by
  have htele := SieveCalculus.prod_telescope_le J (blkI J B e bad)
    (blkU J B e bad) (blkE J B e bad)
    (fun j _ => blkI_nonneg J B e bad)
    (fun j hj => blkI_le_blkU J B e bad he hj)
    (fun j hj => blkU_sub_blkI_le_blkE J B e bad he hj)
  have hprod := prod_blkI_eq_avoid J B e bad hcov
  have hV : Vval J B e bad
      = ∏ j ∈ J, blkU J B e bad j
        - ∑ j ∈ J, blkE J B e bad j * ∏ k ∈ J.erase j, blkU J B e bad k := rfl
  rw [hV]
  rw [hprod] at htele
  linarith

/-- The overcount `U - 1_{no bad}` is dominated by `U - V`. -/
theorem overcount_le_sub (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (hcov : bad ⊆ J.biUnion B)
    (he : ∀ j ∈ J, Even (e j)) :
    Uval J B e bad - (if bad = ∅ then (1 : ℝ) else 0)
      ≤ Uval J B e bad - Vval J B e bad := by
  have h := Vval_le_avoid J B e bad hcov he
  linarith

/-- The paper's pointwise nonnegativity of `U - V`. -/
theorem Uval_sub_Vval_nonneg (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ) (bad : Finset ℕ) (he : ∀ j ∈ J, Even (e j)) :
    0 ≤ Uval J B e bad - Vval J B e bad := by
  have hV : Uval J B e bad - Vval J B e bad
      = ∑ j ∈ J, blkE J B e bad j * ∏ k ∈ J.erase j, blkU J B e bad k := by
    show Uval J B e bad
        - (Uval J B e bad
          - ∑ j ∈ J, blkE J B e bad j * ∏ k ∈ J.erase j, blkU J B e bad k)
        = ∑ j ∈ J, blkE J B e bad j * ∏ k ∈ J.erase j, blkU J B e bad k
    rw [sub_sub_cancel]
  rw [hV]
  apply Finset.sum_nonneg
  intro j hj
  have hE0 : 0 ≤ blkE J B e bad j := by
    simp only [blkE]
    exact Nat.cast_nonneg _
  have hP0 : 0 ≤ ∏ k ∈ J.erase j, blkU J B e bad k := by
    apply Finset.prod_nonneg
    intro k hk
    exact blkU_nonneg J B e bad he (Finset.mem_of_mem_erase hk)
  exact mul_nonneg hE0 hP0

/-! ## Sieve support, coefficients, and level -/

/-- Sieve support: squarefree indices (as prime sets) within ambient `P`
respecting per-block degree caps. Each `d` here carries coefficient
`(-1)^{|d|}` in the upper polynomial (`eq:sieve-polynomials`). -/
def SieveSupport (P : Finset ℕ) (J : Finset ιb) (B : ιb → Finset ℕ)
    (e : ιb → ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun d => ∀ j ∈ J, (d ∩ B j).card ≤ e j)

theorem mem_sieveSupport (P : Finset ℕ) (J : Finset ιb) (B : ιb → Finset ℕ)
    (e : ιb → ℕ) (d : Finset ℕ) :
    d ∈ SieveSupport P J B e ↔ d ⊆ P ∧ ∀ j ∈ J, (d ∩ B j).card ≤ e j := by
  simp only [SieveSupport, Finset.mem_filter, Finset.mem_powerset]

/-- Block subset sum: summing `(-1)^{|u|}` over subsets of `T` of size at
most `e` gives the one-block value `blockUpper e |T|`. Via
`Finset.sum_powerset_apply_card` (grouping by cardinality) and Mertens-free
range restriction. -/
theorem blockSubsetSum_eq (e : ℕ) (T : Finset ℕ) :
    (∑ u ∈ T.powerset.filter (fun u => u.card ≤ e), (-1 : ℤ) ^ (u.card))
      = SieveCalculus.blockUpper e (T.card) := by
  have hif : (∑ u ∈ T.powerset.filter (fun u => u.card ≤ e), (-1 : ℤ) ^ (u.card))
      = ∑ u ∈ T.powerset, (if u.card ≤ e then (-1 : ℤ) ^ (u.card) else 0) := by
    rw [Finset.sum_filter]
  rw [hif]
  refine (Finset.sum_powerset_apply_card
    (fun m : ℕ => if m ≤ e then (-1 : ℤ) ^ m else 0)).trans ?_
  unfold SieveCalculus.blockUpper
  by_cases hle : e ≤ T.card
  · have hsub : Finset.range (e + 1) ⊆ Finset.range (T.card + 1) := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hvan : ∀ x ∈ Finset.range (T.card + 1), x ∉ Finset.range (e + 1) →
        T.card.choose x • (if x ≤ e then (-1 : ℤ) ^ x else 0) = 0 := by
      intro x _ hx
      have hxe : ¬ x ≤ e := by
        intro hle2
        exact hx (Finset.mem_range.mpr (Nat.lt_succ_of_le hle2))
      rw [if_neg hxe, smul_zero]
    rw [← Finset.sum_subset hsub hvan]
    apply Finset.sum_congr rfl
    intro m hm
    have hme : m ≤ e := by
      have hmr := Finset.mem_range.mp hm
      omega
    rw [if_pos hme, nsmul_eq_mul, mul_comm]
  · have hlt : T.card < e := by omega
    have hsub : Finset.range (T.card + 1) ⊆ Finset.range (e + 1) := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hvan : ∀ x ∈ Finset.range (e + 1), x ∉ Finset.range (T.card + 1) →
        T.card.choose x • (if x ≤ e then (-1 : ℤ) ^ x else 0) = 0 := by
      intro x _ hx
      have hxT : T.card < x := by
        have hnx : ¬ x < T.card + 1 := fun hlt => hx (Finset.mem_range.mpr hlt)
        omega
      simp only [Nat.choose_eq_zero_of_lt hxT, zero_smul]
    rw [Finset.sum_subset hsub hvan]
    apply Finset.sum_congr rfl
    intro m hm
    have hme : m ≤ e := by
      have hmr := Finset.mem_range.mp hm
      omega
    rw [if_pos hme, nsmul_eq_mul, mul_comm]

/-- Sieve coefficients have absolute value one (paper: "absolute
coefficients at most one"). -/
theorem sieve_coeff_abs_eq_one (d : Finset ℕ) :
    |(-1 : ℤ) ^ (d.card)| = 1 := by
  rcases neg_one_pow_eq_or ℤ d.card with h | h <;> simp [h]

/-- Level bound: a constrained index has product at most the per-block cap
powers (`z^{4h+2}` in the paper follows from the geometric block choice).
Needs the index covered by the blocks and the blocks disjoint. -/
theorem sieve_prod_le (J : Finset ιb) (B : ιb → Finset ℕ) (e : ιb → ℕ)
    (Z : ιb → ℕ) (d : Finset ℕ)
    (hcon : ∀ j ∈ J, ((d ∩ B j).card) ≤ e j)
    (hsub : d ⊆ J.biUnion B)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
    (hcaps : ∀ j ∈ J, ∀ p ∈ B j, p ≤ Z j)
    (hZ1 : ∀ j ∈ J, 1 ≤ Z j) :
    ∏ p ∈ d, p ≤ ∏ j ∈ J, Z j ^ (e j) := by
  have hdecomp : J.biUnion (fun j => d ∩ B j) = d := by
    apply le_antisymm
    · intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨j, _, hj⟩ := hp
      exact (Finset.mem_inter.mp hj).1
    · intro p hp
      have hpp := hsub hp
      rw [Finset.mem_biUnion] at hpp ⊢
      obtain ⟨j, hjJ, hjB⟩ := hpp
      exact ⟨j, hjJ, Finset.mem_inter.mpr ⟨hp, hjB⟩⟩
  have hdisj' : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ →
      Disjoint (d ∩ B j₁) (d ∩ B j₂) := by
    intro j₁ h1 j₂ h2 hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hb1 := (Finset.mem_inter.mp hp1).2
    have hb2 := (Finset.mem_inter.mp hp2).2
    exact (Finset.disjoint_left.mp (hdisj j₁ h1 j₂ h2 hne)) hb1 hb2
  have hPD : Set.PairwiseDisjoint (↑J) (fun j => d ∩ B j) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe] at hj₁ hj₂
    exact hdisj' j₁ hj₁ j₂ hj₂ hne
  have hinner : ∀ j ∈ J, ∏ p ∈ d ∩ B j, p ≤ Z j ^ ((d ∩ B j).card) := by
    intro j hj
    calc ∏ p ∈ d ∩ B j, p ≤ ∏ _p ∈ d ∩ B j, Z j :=
          Finset.prod_le_prod₀ (fun p _ => Nat.zero_le _)
            (fun p hp => hcaps j hj p ((Finset.mem_inter.mp hp).2))
      _ = Z j ^ ((d ∩ B j).card) := Finset.prod_const _
  calc ∏ p ∈ d, p = ∏ j ∈ J, ∏ p ∈ d ∩ B j, p := by
        conv_lhs => rw [← hdecomp]
        rw [Finset.prod_biUnion hPD]
    _ ≤ ∏ j ∈ J, Z j ^ (e j) := by
        apply Finset.prod_le_prod₀
        · intro j hj
          exact Finset.prod_nonneg (fun p _ => Nat.zero_le _)
        · intro j hj
          calc ∏ p ∈ d ∩ B j, p ≤ Z j ^ ((d ∩ B j).card) := hinner j hj
            _ ≤ Z j ^ (e j) :=
                Nat.pow_le_pow_right (by have h := hZ1 j hj; omega) (hcon j hj)

/-- Level bound on the support: every supported index satisfies the
product cap (with ambient covered by the blocks). -/
theorem sieveSupport_prod_le (P : Finset ℕ) (J : Finset ιb) (B : ιb → Finset ℕ)
    (e : ιb → ℕ) (Z : ιb → ℕ) (d : Finset ℕ)
    (hd : d ∈ SieveSupport P J B e) (hP : P ⊆ J.biUnion B)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
    (hcaps : ∀ j ∈ J, ∀ p ∈ B j, p ≤ Z j)
    (hZ1 : ∀ j ∈ J, 1 ≤ Z j) :
    ∏ p ∈ d, p ≤ ∏ j ∈ J, Z j ^ (e j) := by
  have hdm := (mem_sieveSupport P J B e d).mp hd
  exact sieve_prod_le J B e Z d hdm.2 (hdm.1.trans hP) hdisj hcaps hZ1

/-- Disjointness gives contradictions from double membership (avoids
chained `disjoint_left.mp` applications through strict-implicit binders). -/
theorem disjoint_mem_false {s t : Finset ℕ} (h : Disjoint s t) {p : ℕ}
    (hps : p ∈ s) (hpt : p ∈ t) : False := by
  have hempty : s ∩ t = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h
  have hmem : p ∈ s ∩ t := Finset.mem_inter.mpr ⟨hps, hpt⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty p hmem

/-- Subset-sum bridge: the upper value equals the signed sum over the
support (`eq:sieve-polynomials`, upper part). Needs disjoint blocks and
the bad set covered by them. Proved by induction on the block set,
splitting indices as `d = (d ∩ B a) ∪ (d \ B a)`; the one-block factor
is `blockSubsetSum_eq`. -/
theorem sieveSupport_sum_eq (P : Finset ℕ) (J : Finset ιb) (B : ιb → Finset ℕ)
    (e : ιb → ℕ) (bad : Finset ℕ)
    (hbad : bad ⊆ P) (hbadcov : bad ⊆ J.biUnion B)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) :
    (∑ d ∈ (SieveSupport P J B e).filter (· ⊆ bad), (-1 : ℤ) ^ (d.card))
      = ∏ j ∈ J, SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) := by
  revert bad hbad hbadcov hdisj
  induction J using Finset.induction with
  | empty =>
    intro bad hbad hbadcov hdisj
    have hbad0 : bad = ∅ := Finset.subset_empty.mp (by simpa using hbadcov)
    subst hbad0
    have hset : (SieveSupport P ∅ B e).filter (· ⊆ (∅ : Finset ℕ)) = {∅} := by
      ext d
      constructor
      · intro hd
        rw [Finset.mem_filter] at hd
        have hd0 : d = ∅ := Finset.subset_empty.mp hd.2
        rw [hd0]
        exact Finset.mem_singleton_self ∅
      · intro hd
        have hd0 : d = ∅ := Finset.mem_singleton.mp hd
        subst hd0
        rw [Finset.mem_filter, mem_sieveSupport]
        exact ⟨⟨Finset.empty_subset _, fun j hj =>
          absurd hj (Finset.notMem_empty j)⟩, Finset.empty_subset _⟩
    rw [hset, Finset.sum_singleton, Finset.card_empty, pow_zero,
      Finset.prod_empty]
  | @insert a s has ih =>
    intro bad hbad hbadcov hdisj
    have hbad' : bad \ B a ⊆ P := Finset.Subset.trans Finset.sdiff_subset hbad
    have hcov' : bad \ B a ⊆ s.biUnion B := by
      intro p hp
      have hpmem : p ∈ bad := (Finset.mem_sdiff.mp hp).1
      have hpnot : p ∉ B a := (Finset.mem_sdiff.mp hp).2
      have hcovp := hbadcov hpmem
      rw [Finset.mem_biUnion] at hcovp ⊢
      obtain ⟨j, hjJ, hjB⟩ := hcovp
      rw [Finset.mem_insert] at hjJ
      cases hjJ with
      | inl hja =>
        subst hja
        exact absurd hjB hpnot
      | inr hjs => exact ⟨j, hjs, hjB⟩
    have hdisj' : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) :=
      fun j₁ h1 j₂ h2 hne =>
        hdisj j₁ (Finset.mem_insert_of_mem h1) j₂ (Finset.mem_insert_of_mem h2)
          hne
    have ih' := ih (bad \ B a) hbad' hcov' hdisj'
    have hinter_eq : ∀ j ∈ s, (bad \ B a) ∩ B j = bad ∩ B j := by
      intro j hj
      have hdisjaj : Disjoint (B a) (B j) :=
        hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
          (fun heq => has (heq.symm ▸ hj))
      ext p
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hpb, -⟩, hpj⟩
        exact ⟨hpb, hpj⟩
      · rintro ⟨hpb, hpj⟩
        refine ⟨⟨hpb, ?_⟩, hpj⟩
        intro hpa
        exact False.elim (disjoint_mem_false hdisjaj hpa hpj)
    have ih'' : (∑ d ∈ (SieveSupport P s B e).filter (· ⊆ bad \ B a),
          (-1 : ℤ) ^ (d.card))
        = ∏ j ∈ s, SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) := by
      rw [ih']
      apply Finset.prod_congr rfl
      intro j hj
      rw [hinter_eq j hj]
    have ha_side : (∑ u ∈ (bad ∩ B a).powerset.filter (fun u => u.card ≤ e a),
          (-1 : ℤ) ^ (u.card))
        = SieveCalculus.blockUpper (e a) ((bad ∩ B a).card) :=
      blockSubsetSum_eq (e a) (bad ∩ B a)
    have hprod : (∏ j ∈ insert a s,
          SieveCalculus.blockUpper (e j) ((bad ∩ B j).card))
        = SieveCalculus.blockUpper (e a) ((bad ∩ B a).card)
          * ∏ j ∈ s, SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) := by
      rw [Finset.prod_insert has]
    have hdecomp : ((SieveSupport P (insert a s) B e).filter (· ⊆ bad))
        = ((((bad ∩ B a).powerset.filter (fun u => u.card ≤ e a)) ×ˢ
            ((SieveSupport P s B e).filter (· ⊆ bad \ B a))).image
            (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)) := by
      ext d
      simp only [Finset.mem_image]
      constructor
      · intro hd
        rw [Finset.mem_filter] at hd
        obtain ⟨hdsup, hdsub⟩ := hd
        rw [mem_sieveSupport] at hdsup
        obtain ⟨hdP, hcon⟩ := hdsup
        have huP : d ∩ B a ∈ (bad ∩ B a).powerset :=
          Finset.mem_powerset.mpr
            (Finset.inter_subset_inter hdsub (fun p hp => hp))
        have huC : (d ∩ B a).card ≤ e a :=
          hcon a (Finset.mem_insert_self a s)
        have hvP : d \ B a ∈ SieveSupport P s B e := by
          rw [mem_sieveSupport]
          refine ⟨Finset.Subset.trans Finset.sdiff_subset hdP, fun j hj => ?_⟩
          have hdisjaj : Disjoint (B a) (B j) :=
            hdisj a (Finset.mem_insert_self a s) j
              (Finset.mem_insert_of_mem hj) (fun heq => has (heq.symm ▸ hj))
          have hinter : (d \ B a) ∩ B j = d ∩ B j := by
            ext p
            simp only [Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hpd, -⟩, hpj⟩
              exact ⟨hpd, hpj⟩
            · rintro ⟨hpd, hpj⟩
              refine ⟨⟨hpd, ?_⟩, hpj⟩
              intro hpa
              exact False.elim (disjoint_mem_false hdisjaj hpa hpj)
          rw [hinter]
          exact hcon j (Finset.mem_insert_of_mem hj)
        have hvsub : d \ B a ⊆ bad \ B a := by
          intro p hp
          rw [Finset.mem_sdiff] at hp ⊢
          exact ⟨hdsub hp.1, hp.2⟩
        have hunion : d ∩ B a ∪ d \ B a = d := by
          ext p
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        exact ⟨(d ∩ B a, d \ B a),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨huP, huC⟩,
            Finset.mem_filter.mpr ⟨hvP, hvsub⟩⟩,
          by show d ∩ B a ∪ d \ B a = d; exact hunion⟩
      · intro hd
        obtain ⟨uv, huv, heq⟩ := hd
        rw [Finset.mem_product] at huv
        obtain ⟨huU, huV⟩ := huv
        have heq' : uv.1 ∪ uv.2 = d := heq
        subst d
        rw [Finset.mem_filter] at huU huV
        obtain ⟨huUp, huC⟩ := huU
        obtain ⟨huVsup, huVsub⟩ := huV
        rw [mem_sieveSupport] at huVsup
        obtain ⟨huVP, huVcon⟩ := huVsup
        have huUsub : uv.1 ⊆ bad ∩ B a := Finset.mem_powerset.mp huUp
        have huB : uv.1 ⊆ B a :=
          Finset.Subset.trans huUsub Finset.inter_subset_right
        have hvD : Disjoint uv.2 (B a) :=
          Finset.disjoint_left.mpr (fun p hpv =>
            (Finset.mem_sdiff.mp (huVsub hpv)).2)
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mem_sieveSupport]
          refine ⟨?_, ?_⟩
          · -- uv.1 ∪ uv.2 ⊆ P
            intro p hp
            rw [Finset.mem_union] at hp
            cases hp with
            | inl hpu => exact hbad (huUsub.trans Finset.inter_subset_left hpu)
            | inr hpv => exact huVP hpv
          · intro j hj
            rw [Finset.mem_insert] at hj
            cases hj with
            | inl hja =>
              subst j
              have hinter_a : (uv.1 ∪ uv.2) ∩ B a = uv.1 := by
                ext p
                simp only [Finset.mem_inter, Finset.mem_union]
                constructor
                · rintro ⟨hp | hp, hpa⟩
                  · exact hp
                  · exact False.elim (disjoint_mem_false hvD hp hpa)
                · intro hp
                  exact ⟨Or.inl hp, huB hp⟩
              rw [hinter_a]
              exact huC
            | inr hjs =>
              have hdisjaj : Disjoint (B a) (B j) :=
                hdisj a (Finset.mem_insert_self a s) j
                  (Finset.mem_insert_of_mem hjs)
                  (fun heq => has (heq.symm ▸ hjs))
              have hinter_j : (uv.1 ∪ uv.2) ∩ B j = uv.2 ∩ B j := by
                ext p
                simp only [Finset.mem_inter, Finset.mem_union]
                constructor
                · rintro ⟨hp | hp, hpj⟩
                  · exact False.elim
                      (disjoint_mem_false hdisjaj (huB hp) hpj)
                  · exact ⟨hp, hpj⟩
                · rintro ⟨hpv, hpj⟩
                  exact ⟨Or.inr hpv, hpj⟩
              rw [hinter_j]
              exact huVcon j hjs
        · intro p hp
          rw [Finset.mem_union] at hp
          cases hp with
          | inl hpu =>
            exact huUsub.trans Finset.inter_subset_left hpu
          | inr hpv =>
            exact huVsub.trans Finset.sdiff_subset hpv
    have hinj : Set.InjOn (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)
        ↑(((bad ∩ B a).powerset.filter (fun u => u.card ≤ e a)) ×ˢ
          ((SieveSupport P s B e).filter (· ⊆ bad \ B a))) := by
      intro uv huv uv' huv' heq
      have heq' : uv.1 ∪ uv.2 = uv'.1 ∪ uv'.2 := heq
      obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv)
      obtain ⟨hu1', hu2'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv')
      have huB : uv.1 ⊆ B a := by
        have hsub : uv.1 ⊆ bad ∩ B a :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp hu1).1
        exact Finset.Subset.trans hsub Finset.inter_subset_right
      have huB' : uv'.1 ⊆ B a := by
        have hsub : uv'.1 ⊆ bad ∩ B a :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp hu1').1
        exact Finset.Subset.trans hsub Finset.inter_subset_right
      have hvD : Disjoint uv.2 (B a) := by
        have hsub : uv.2 ⊆ bad \ B a :=
          (Finset.mem_filter.mp hu2).2
        exact Finset.disjoint_left.mpr (fun p hp =>
          (Finset.mem_sdiff.mp (hsub hp)).2)
      have hvD' : Disjoint uv'.2 (B a) := by
        have hsub : uv'.2 ⊆ bad \ B a :=
          (Finset.mem_filter.mp hu2').2
        exact Finset.disjoint_left.mpr (fun p hp =>
          (Finset.mem_sdiff.mp (hsub hp)).2)
      have rec1 : uv.1 = (uv.1 ∪ uv.2) ∩ B a := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hp
          exact ⟨Or.inl hp, huB hp⟩
        · rintro ⟨hp | hp, hpa⟩
          · exact hp
          · exact False.elim (disjoint_mem_false hvD hp hpa)
      have rec1' : uv'.1 = (uv'.1 ∪ uv'.2) ∩ B a := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hp
          exact ⟨Or.inl hp, huB' hp⟩
        · rintro ⟨hp | hp, hpa⟩
          · exact hp
          · exact False.elim (disjoint_mem_false hvD' hp hpa)
      have rec2 : uv.2 = (uv.1 ∪ uv.2) \ B a := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro hp
          exact ⟨Or.inr hp, fun h => disjoint_mem_false hvD hp h⟩
        · rintro ⟨hp | hp, hnb⟩
          · exact absurd (huB hp) hnb
          · exact hp
      have rec2' : uv'.2 = (uv'.1 ∪ uv'.2) \ B a := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro hp
          exact ⟨Or.inr hp, fun h => disjoint_mem_false hvD' hp h⟩
        · rintro ⟨hp | hp, hnb⟩
          · exact absurd (huB' hp) hnb
          · exact hp
      have e1 : uv.1 = uv'.1 := by rw [rec1, rec1', heq']
      have e2 : uv.2 = uv'.2 := by rw [rec2, rec2', heq']
      exact Prod.ext e1 e2
    have himg : (∑ d ∈ ((((bad ∩ B a).powerset.filter
            (fun u => u.card ≤ e a)) ×ˢ
            ((SieveSupport P s B e).filter (· ⊆ bad \ B a))).image
            (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)),
          (-1 : ℤ) ^ (d.card))
        = ∑ uv ∈ ((bad ∩ B a).powerset.filter (fun u => u.card ≤ e a)) ×ˢ
          ((SieveSupport P s B e).filter (· ⊆ bad \ B a)),
          (-1 : ℤ) ^ ((uv.1 ∪ uv.2).card) :=
      Finset.sum_image hinj
    have hdouble : (∑ uv ∈ ((bad ∩ B a).powerset.filter
            (fun u => u.card ≤ e a)) ×ˢ
            ((SieveSupport P s B e).filter (· ⊆ bad \ B a)),
          (-1 : ℤ) ^ ((uv.1 ∪ uv.2).card))
        = (∑ u ∈ (bad ∩ B a).powerset.filter (fun u => u.card ≤ e a),
            (-1 : ℤ) ^ (u.card))
          * (∑ v ∈ (SieveSupport P s B e).filter (· ⊆ bad \ B a),
            (-1 : ℤ) ^ (v.card)) := by
      have eprod : (∑ uv ∈ ((bad ∩ B a).powerset.filter
              (fun u => u.card ≤ e a)) ×ˢ
              ((SieveSupport P s B e).filter (· ⊆ bad \ B a)),
            (-1 : ℤ) ^ ((uv.1 ∪ uv.2).card))
          = ∑ u ∈ (bad ∩ B a).powerset.filter (fun u => u.card ≤ e a),
            ∑ v ∈ (SieveSupport P s B e).filter (· ⊆ bad \ B a),
            (-1 : ℤ) ^ ((u ∪ v).card) :=
        Finset.sum_product _ _ _
      have emul : (∑ u ∈ (bad ∩ B a).powerset.filter (fun u => u.card ≤ e a),
            (-1 : ℤ) ^ (u.card))
          * (∑ v ∈ (SieveSupport P s B e).filter (· ⊆ bad \ B a),
            (-1 : ℤ) ^ (v.card))
          = ∑ u ∈ (bad ∩ B a).powerset.filter (fun u => u.card ≤ e a),
            ∑ v ∈ (SieveSupport P s B e).filter (· ⊆ bad \ B a),
            (-1 : ℤ) ^ (u.card) * (-1 : ℤ) ^ (v.card) :=
        Finset.sum_mul_sum _ _ _ _
      rw [eprod, emul]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      have huB : u ⊆ B a := by
        have hsub : u ⊆ bad ∩ B a :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
        exact Finset.Subset.trans hsub Finset.inter_subset_right
      have hvD : Disjoint v (B a) := by
        have hsub : v ⊆ bad \ B a := (Finset.mem_filter.mp hv).2
        exact Finset.disjoint_left.mpr (fun p hp =>
          (Finset.mem_sdiff.mp (hsub hp)).2)
      have hdisjuv : Disjoint u v :=
        Finset.disjoint_left.mpr (fun p hpu hpv =>
          disjoint_mem_false hvD hpv (huB hpu))
      rw [Finset.card_union_of_disjoint hdisjuv, pow_add]
    rw [hdecomp, himg, hdouble, ha_side, ih'', hprod.symm]

end BlockSieve
end Prelim
end Erdos821

end

-- Source module Erdos821.Prelim.SieveGeometry
section
/-!
# Sieve geometry: dyadic blocks `B_j = {p : Z_{j+1} < p ≤ Z_j}` (`lem:sieve`)

For `z > 1`, `Z_j = z^{1/2^j}` (`Real.rpow`), so `Z_0 = z`, `Z_j = (Z_{j+1})^2`,
`Z_j > 1`, decreasing to `1`. For `Jmax` with `Z_{Jmax} < 2`, the blocks
`B_j`, `j < Jmax`, partition `{p ∈ S.primes}` (`2 ≤ p ≤ z`), each of the form
`(w, w^2]` with `w > 1`, so the blueprint density hypothesis gives block mass
`≤ C`. The level exponent sum `∑ (j+1)/2^j ≤ 4` (`SieveCalculus.level_sum_le`)
gives the paper's `z^{4h+2}` level.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821
namespace PrelimLemmas

/-- Geometric scale `Z_j = z^{1/2^j}`. -/
noncomputable def Zscale (z : ℝ) (j : ℕ) : ℝ :=
  z ^ ((1 : ℝ) / ((2 : ℝ) ^ j))

theorem Zscale_pos {z : ℝ} (hz : 0 < z) (j : ℕ) : 0 < Zscale z j := by
  unfold Zscale
  exact Real.rpow_pos_of_pos hz _

theorem Zscale_gt_one {z : ℝ} (hz : 1 < z) (j : ℕ) : 1 < Zscale z j := by
  unfold Zscale
  apply Real.one_lt_rpow hz
  apply one_div_pos.mpr
  exact pow_pos (by norm_num) j

theorem Zscale_zero {z : ℝ} : Zscale z 0 = z := by
  unfold Zscale
  simp [Real.rpow_one]

/-- `Z_j = (Z_{j+1})^2` (so each block is `(w, w^2]`). -/
theorem Zscale_succ_sq {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    Zscale z j = (Zscale z (j + 1)) ^ (2 : ℕ) := by
  unfold Zscale
  have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := pow_succ' 2 j
  have hexp : (1 : ℝ) / (2 : ℝ) ^ (j + 1) * 2 = (1 : ℝ) / (2 : ℝ) ^ j := by
    rw [h2j1]
    field_simp
  have h1 : (z ^ ((1 : ℝ) / (2 : ℝ) ^ (j + 1))) ^ (2 : ℕ)
      = z ^ (((1 : ℝ) / (2 : ℝ) ^ (j + 1)) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    congr 1
  rw [h1, hexp]

theorem Zscale_succ_le {z : ℝ} (hz : 1 < z) (j : ℕ) :
    Zscale z (j + 1) ≤ Zscale z j := by
  have hsq : Zscale z j = (Zscale z (j + 1)) ^ (2 : ℕ) :=
    Zscale_succ_sq (le_of_lt (lt_trans one_pos hz)) j
  have hw : 1 ≤ Zscale z (j + 1) := le_of_lt (Zscale_gt_one hz _)
  have hle : Zscale z (j + 1) ≤ (Zscale z (j + 1)) ^ (2 : ℕ) := by
    calc Zscale z (j + 1) = Zscale z (j + 1) * 1 := (mul_one _).symm
      _ ≤ Zscale z (j + 1) * Zscale z (j + 1) :=
          mul_le_mul_of_nonneg_left hw (le_of_lt (Zscale_pos (lt_trans one_pos hz) _))
      _ = (Zscale z (j + 1)) ^ (2 : ℕ) := by rw [pow_two]
  calc Zscale z (j + 1) ≤ (Zscale z (j + 1)) ^ (2 : ℕ) := hle
    _ = Zscale z j := hsq.symm

theorem Zscale_antitone {z : ℝ} (hz : 1 < z) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    Zscale z j₂ ≤ Zscale z j₁ := by
  induction j₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact le_trans (Zscale_succ_le hz n) ih

/-- There is `J` with `Z_J < 2` (so blocks up to `J` cover all primes `≥ 2`). -/
theorem exists_Zscale_lt_two {z : ℝ} (hz : 1 < z) :
    ∃ J : ℕ, Zscale z J < 2 := by
  have hz0 : (0 : ℝ) < z := lt_trans one_pos hz
  have hlogz : (0 : ℝ) < Real.log z := Real.log_pos hz
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (Real.log z / Real.log 2) one_lt_two
  refine ⟨J, ?_⟩
  have h2J : (0 : ℝ) < (2 : ℝ) ^ J := pow_pos (by norm_num) J
  have hlt : Real.log z * ((1 : ℝ) / (2 : ℝ) ^ J) < Real.log 2 := by
    rw [mul_one_div, div_lt_iff₀ h2J]
    rw [div_lt_iff₀ hlog2] at hJ
    linarith [hJ]
  have hzJ : Zscale z J = Real.exp (Real.log z * ((1 : ℝ) / (2 : ℝ) ^ J)) := by
    unfold Zscale
    rw [Real.rpow_def_of_pos hz0]
  rw [hzJ]
  have h2eq : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  conv_rhs => rw [← h2eq]
  exact Real.exp_lt_exp.mpr hlt

/-- Geometric block `B_j` of sieve primes. -/
noncomputable def Block (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (j : ℕ) : Finset ℕ :=
  S.primes.filter (fun p => Zscale z (j + 1) < (p : ℝ) ∧ (p : ℝ) ≤ Zscale z j)

theorem Block_subset (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (j : ℕ) : Block α S z j ⊆ S.primes :=
  Finset.filter_subset _ _

theorem Block_disjoint (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (Block α S z j₁) (Block α S z j₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Block, Finset.mem_filter] at hp1 hp2
  obtain ⟨_, hlow1, hhigh1⟩ := hp1
  obtain ⟨_, hlow2, hhigh2⟩ := hp2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j₁ + 1 ≤ j₂ := hlt
    have hZle : Zscale z j₂ ≤ Zscale z (j₁ + 1) :=
      Zscale_antitone hz hle
    linarith
  · have hle : j₂ + 1 ≤ j₁ := hgt
    have hZle : Zscale z j₁ ≤ Zscale z (j₂ + 1) :=
      Zscale_antitone hz hle
    linarith

/-- Every prime `p ≤ z` lies in some block `j < Jmax` (with `Z_Jmax < 2`). -/
theorem Block_cover (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (p : ℕ) (hpmem : p ∈ S.primes) (hple : (p : ℝ) ≤ z) :
    ∃ j, j < Jmax ∧ p ∈ Block α S z j := by
  have hprime : p.Prime := S.prime p hpmem
  have h2p : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hprime.two_le
  have hZJlt : Zscale z Jmax < (p : ℝ) := lt_of_lt_of_le hJ h2p
  have hZ0 : Zscale z 0 = z := Zscale_zero
  have hex : ∃ j, Zscale z j < (p : ℝ) := ⟨Jmax, hZJlt⟩
  set j₀ : ℕ := Nat.find hex with hj₀def
  have hj₀spec : Zscale z j₀ < (p : ℝ) := Nat.find_spec hex
  have hj₀min : ∀ m, m < j₀ → ¬ Zscale z m < (p : ℝ) :=
    fun m hm => Nat.find_min hex hm
  have hj₀le : j₀ ≤ Jmax := Nat.find_min' hex hZJlt
  have hj₀ne0 : j₀ ≠ 0 := by
    intro h0
    rw [h0, hZ0] at hj₀spec
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj₀ne0
  have hj_lt : j < j₀ := by omega
  have hj_notlt : ¬ Zscale z j < (p : ℝ) := hj₀min j hj_lt
  have hj_ge : (p : ℝ) ≤ Zscale z j := le_of_not_gt hj_notlt
  have hj_J : j < Jmax := by omega
  have hj_succ : Zscale z (j + 1) < (p : ℝ) := by
    have : j + 1 = j₀ := by omega
    rw [this]
    exact hj₀spec
  refine ⟨j, hj_J, ?_⟩
  simp only [Block, Finset.mem_filter]
  exact ⟨hpmem, hj_succ, hj_ge⟩

/-- Block mass bound from the blueprint density hypothesis
(`∑_{w<p≤w²} g ≤ C` with `w = Z_{j+1}`). -/
theorem Block_mass_le (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z η C : ℝ) (hdb : S.densityBounds z η C) (j : ℕ) :
    ∑ p ∈ Block α S z j, S.density p ≤ C := by
  obtain ⟨hz1, hη, hprime_mem, hmass⟩ := hdb
  have hz0 : (0 : ℝ) < z := lt_trans one_pos hz1
  have hw1 : (1 : ℝ) < Zscale z (j + 1) := Zscale_gt_one hz1 _
  have hZeq : Zscale z j = (Zscale z (j + 1)) ^ (2 : ℕ) :=
    Zscale_succ_sq hz0.le j
  have hBlock_eq : Block α S z j
      = S.primes.filter (fun p : ℕ =>
        Zscale z (j + 1) < (p : ℝ) ∧ (p : ℝ) ≤ (Zscale z (j + 1)) ^ (2 : ℕ)) := by
    unfold Block
    apply Finset.filter_congr
    intro p _
    rw [hZeq]
  rw [hBlock_eq]
  exact hmass (Zscale z (j + 1)) hw1

/-- Every block prime is `≤ Z_j` (for the level bound). -/
theorem Block_le_Z (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (j : ℕ) (p : ℕ) (hp : p ∈ Block α S z j) :
    (p : ℝ) ≤ Zscale z j := by
  simp only [Block, Finset.mem_filter] at hp
  exact hp.2.2

end PrelimLemmas
end Erdos821

end
end

-- Source module Erdos821.Prelim.SieveExpectation
section
/-!
# Sieve expectations: independent-trial averaging for one block (`lem:sieve`)

For a block `B` with densities `g`, independent inclusion with `Prob(T)` gives
`S - a` between `0` and `e` from the pointwise `0 ≤ U - I ≤ E`
(`Prelim.SieveCalculus.blockUpper_*`, even truncation), and `e ≤ tailTerm` from
`esymm_le`. No alternating-series analysis: averaging preserves pointwise
bounds. Product factorization across disjoint blocks follows in the bridge.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821
namespace PrelimLemmas

/-- Independent-trial weight of `T ⊆ B`: each `p` included with prob `g p`. -/
noncomputable def trialProb (B : Finset ℕ) (g : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  (∏ p ∈ T, g p) * (∏ p ∈ B \ T, (1 - g p))

theorem trialProb_nonneg (B : Finset ℕ) (g : ℕ → ℝ)
    (hg0 : ∀ p ∈ B, 0 ≤ g p) (hg1 : ∀ p ∈ B, g p ≤ 1)
    (T : Finset ℕ) (_hT : T ⊆ B) : 0 ≤ trialProb B g T := by
  unfold trialProb
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => hg0 p (by
      have := _hT hp
      exact this))
  · apply Finset.prod_nonneg
    intro p hp
    have hpmem : p ∈ B := (Finset.mem_sdiff.mp hp).1
    have := hg1 p hpmem
    linarith

/-- Weights sum to one: `∑_{T⊆B} Prob = ∏ (g + (1-g)) = 1`. -/
theorem trialProb_sum_one (B : Finset ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ B.powerset, trialProb B g T = 1 := by
  induction B using Finset.induction with
  | empty =>
    simp [trialProb]
  | @insert q B₀ has ih =>
    have hps : (insert q B₀).powerset
        = B₀.powerset ∪ (B₀.powerset.image (insert q)) :=
      Finset.powerset_insert B₀ q
    have hdisj : Disjoint B₀.powerset (B₀.powerset.image (insert q)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨U, _, hUeq⟩ := Finset.mem_image.mp hT2
      have hqT : q ∈ T := hUeq ▸ Finset.mem_insert_self q U
      have hqB : q ∉ T := by
        have hTsub : T ⊆ B₀ := Finset.mem_powerset.mp hT1
        exact fun h => has (hTsub h)
      exact hqB hqT
    rw [hps, Finset.sum_union hdisj]
    have h1 : ∑ T ∈ B₀.powerset, trialProb (insert q B₀) g T
        = (1 - g q) * ∑ T ∈ B₀.powerset, trialProb B₀ g T := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      have hTsub : T ⊆ B₀ := Finset.mem_powerset.mp hT
      have hqT : q ∉ T := fun h => has (hTsub h)
      have hsdiff : (insert q B₀) \ T = insert q (B₀ \ T) := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hpm, hpT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hpm, hpT⟩
        · rintro (rfl | ⟨hpm, hpT⟩)
          · exact ⟨Or.inl rfl, hqT⟩
          · exact ⟨Or.inr hpm, hpT⟩
      unfold trialProb
      rw [hsdiff, Finset.prod_insert (by
        intro hcon
        have := (Finset.mem_sdiff.mp hcon).1
        exact has this)]
      ring
    have hinj : Set.InjOn (insert q : Finset ℕ → Finset ℕ) (↑B₀.powerset : Set (Finset ℕ)) := by
      intro U hU V hV heq
      have hqU : q ∉ U := fun h => has ((Finset.mem_powerset.mp
        (Finset.mem_coe.mp hU)) h)
      have hqV : q ∉ V := fun h => has ((Finset.mem_powerset.mp
        (Finset.mem_coe.mp hV)) h)
      calc U = (insert q U).erase q := (Finset.erase_insert hqU).symm
        _ = (insert q V).erase q := by rw [heq]
        _ = V := Finset.erase_insert hqV
    have h2 : ∑ T ∈ B₀.powerset.image (insert q), trialProb (insert q B₀) g T
        = g q * ∑ U ∈ B₀.powerset, trialProb B₀ g U := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hU
      have hUsub : U ⊆ B₀ := Finset.mem_powerset.mp hU
      have hqU : q ∉ U := fun h => has (hUsub h)
      have hsdiff : (insert q B₀) \ (insert q U) = B₀ \ U := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hpm, hpT⟩
          · exfalso
            exact hpT (Or.inl rfl)
          · simp only [not_or] at hpT
            exact ⟨hpm, hpT.2⟩
        · rintro ⟨hpm, hpU⟩
          have hpq : p ≠ q := fun heq => has (heq ▸ hpm)
          exact ⟨Or.inr hpm, by simp [hpq, hpU]⟩
      unfold trialProb
      rw [Finset.prod_insert hqU, hsdiff]
      ring
    rw [h1, h2, ih]
    ring

/-- Disjointness of `u` from the remainder `B \\ u`. -/
theorem disjoint_sdiff_rem (B u : Finset ℕ) (hu : u ⊆ B) :
    Disjoint u (B \ u) := by
  rw [Finset.disjoint_left]
  intro p hpu hpB
  have hpm := Finset.mem_sdiff.mp hpB
  exact hpm.2 hpu

/-- Superset averaging: `∑_{T⊇u} Prob(T) = ∏_{u} g`. -/
theorem trialProb_superset (B : Finset ℕ) (g : ℕ → ℝ)
    {u : Finset ℕ} (hu : u ⊆ B) :
    ∑ T ∈ B.powerset.filter (fun T => u ⊆ T), trialProb B g T
      = ∏ p ∈ u, g p := by
  have hdisj : Disjoint u (B \ u) := disjoint_sdiff_rem B u hu
  have hinj : Set.InjOn (fun V : Finset ℕ => u ∪ V)
      (↑(B \ u).powerset : Set (Finset ℕ)) := by
    intro V hV W hW heq
    have hVsub : V ⊆ B \ u :=
      Finset.mem_powerset.mp (Finset.mem_coe.mp hV)
    have hWsub : W ⊆ B \ u :=
      Finset.mem_powerset.mp (Finset.mem_coe.mp hW)
    have hVeq : (u ∪ V) \ u = V := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hpu | hpV, hpu2⟩
        · exact absurd hpu hpu2
        · exact hpV
      · intro hpV
        have hpu : p ∉ u := by
          intro hpu
          have hVB : p ∈ B \ u := hVsub hpV
          exact (Finset.disjoint_left.mp hdisj hpu) hVB
        exact ⟨Or.inr hpV, hpu⟩
    have hWeq : (u ∪ W) \ u = W := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hpu | hpW, hpu2⟩
        · exact absurd hpu hpu2
        · exact hpW
      · intro hpW
        have hpu : p ∉ u := by
          intro hpu
          have hWB : p ∈ B \ u := hWsub hpW
          exact (Finset.disjoint_left.mp hdisj hpu) hWB
        exact ⟨Or.inr hpW, hpu⟩
    have heq' : u ∪ V = u ∪ W := heq
    calc V = (u ∪ V) \ u := hVeq.symm
      _ = (u ∪ W) \ u := by rw [heq']
      _ = W := hWeq
  have himg : (B \ u).powerset.image (fun V => u ∪ V)
      = B.powerset.filter (fun T => u ⊆ T) := by
    ext T
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨V, hV, rfl⟩
      have hVsubB : V ⊆ B := Finset.Subset.trans hV Finset.sdiff_subset
      exact ⟨Finset.union_subset hu hVsubB, Finset.subset_union_left⟩
    · rintro ⟨hTsub, huT⟩
      refine ⟨T \ u, ?_, ?_⟩
      · intro p hp
        have hpm := Finset.mem_sdiff.mp hp
        exact Finset.mem_sdiff.mpr ⟨hTsub hpm.1, hpm.2⟩
      · ext p
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hpu | ⟨hpm, -⟩)
          · exact huT hpu
          · exact hpm
        · intro hpm
          by_cases hpu : p ∈ u
          · exact Or.inl hpu
          · exact Or.inr ⟨hpm, hpu⟩
  have hsum : ∑ T ∈ B.powerset.filter (fun T => u ⊆ T), trialProb B g T
      = ∑ V ∈ (B \ u).powerset, trialProb B g (u ∪ V) := by
    rw [← himg, Finset.sum_image hinj]
  rw [hsum]
  have hprob : ∀ V ∈ (B \ u).powerset, trialProb B g (u ∪ V)
      = (∏ p ∈ u, g p) * trialProb (B \ u) g V := by
    intro V hV
    have hVsub : V ⊆ B \ u := Finset.mem_powerset.mp hV
    have hVsubB : V ⊆ B := Finset.Subset.trans hVsub Finset.sdiff_subset
    have hdisjUV : Disjoint u V := by
      rw [Finset.disjoint_left]
      intro p hpu hpV
      exact (Finset.disjoint_left.mp hdisj hpu) (hVsub hpV)
    have hprod : ∏ p ∈ u ∪ V, g p = (∏ p ∈ u, g p) * ∏ p ∈ V, g p :=
      Finset.prod_union hdisjUV
    have hsdiff : B \ (u ∪ V) = (B \ u) \ V := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      tauto
    unfold trialProb
    rw [hprod, hsdiff]
    ring
  calc ∑ V ∈ (B \ u).powerset, trialProb B g (u ∪ V)
      = ∑ V ∈ (B \ u).powerset, (∏ p ∈ u, g p) * trialProb (B \ u) g V := by
        apply Finset.sum_congr rfl
        intro V hV
        exact hprob V hV
    _ = (∏ p ∈ u, g p) * ∑ V ∈ (B \ u).powerset, trialProb (B \ u) g V := by
        rw [Finset.mul_sum]
    _ = ∏ p ∈ u, g p := by
        rw [trialProb_sum_one, mul_one]

/-- One-block values from `Prelim.SieveCalculus.blockUpper` (as reals). -/
noncomputable def blockUval (h : ℕ) (T : Finset ℕ) : ℝ :=
  ((Prelim.SieveCalculus.blockUpper h T.card : ℤ) : ℝ)

/-- One-block avoidance indicator via cardinality (matches `blockUpper`). -/
noncomputable def blockIval (T : Finset ℕ) : ℝ :=
  if T.card = 0 then 1 else 0

/-- One-block error value `C(|T|, h+1)`. -/
noncomputable def blockEval (h : ℕ) (T : Finset ℕ) : ℝ :=
  ((T.card.choose (h + 1) : ℕ) : ℝ)

/-- Block expectations `S`, `A`, `E` under independent trials. -/
noncomputable def blockExpS (B : Finset ℕ) (g : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ T ∈ B.powerset, trialProb B g T * blockUval h T

noncomputable def blockExpA (B : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∏ p ∈ B, (1 - g p)

noncomputable def blockExpE (B : Finset ℕ) (g : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ T ∈ B.powerset, trialProb B g T * blockEval h T

/-- `A` equals the averaged indicator (only `∅` contributes). -/
theorem blockExpA_eq_sum (B : Finset ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ B.powerset, trialProb B g T * blockIval T = blockExpA B g := by
  have hmem : (∅ : Finset ℕ) ∈ B.powerset := Finset.empty_mem_powerset B
  have hsingle : ∀ T ∈ B.powerset, T ≠ ∅ →
      trialProb B g T * blockIval T = 0 := by
    intro T _ hne
    have hcard : T.card ≠ 0 := fun h0 =>
      hne (Finset.card_eq_zero.mp h0)
    simp [blockIval, hcard]
  rw [Finset.sum_eq_single_of_mem ∅ hmem hsingle]
  simp [blockIval, trialProb, blockExpA]

/-- Averaged bounds `0 ≤ S - A ≤ E` for even truncation (pointwise
`0 ≤ U - I ≤ E` from `SieveCalculus`, preserved by `Prob ≥ 0`). -/
theorem blockExp_bounds (B : Finset ℕ) (g : ℕ → ℝ) (h : ℕ)
    (he : Even h)
    (hg0 : ∀ p ∈ B, 0 ≤ g p) (hg1 : ∀ p ∈ B, g p ≤ 1) :
    0 ≤ blockExpS B g h - blockExpA B g ∧
      blockExpS B g h - blockExpA B g ≤ blockExpE B g h := by
  have hA := blockExpA_eq_sum B g
  have hSsub : blockExpS B g h
      - (∑ T ∈ B.powerset, trialProb B g T * blockIval T)
      = ∑ T ∈ B.powerset,
        trialProb B g T * (blockUval h T - blockIval T) := by
    unfold blockExpS
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    ring
  rw [hA] at hSsub
  -- pointwise `0 ≤ U - I ≤ E`
  have hpt0 : ∀ T ∈ B.powerset, 0 ≤ blockUval h T - blockIval T := by
    intro T _
    unfold blockUval blockIval
    have hle := Prelim.SieveCalculus.blockUpper_ge_indicator h T.card he
    have hcast : (0 : ℝ) ≤ ((Prelim.SieveCalculus.blockUpper h T.card : ℤ) : ℝ)
        - (if T.card = 0 then (1 : ℝ) else 0) := by
      have hleR : ((if T.card = 0 then (1 : ℤ) else 0) : ℝ)
          ≤ ((Prelim.SieveCalculus.blockUpper h T.card : ℤ) : ℝ) := by
        exact_mod_cast hle
      simp only [Int.cast_ite, Int.cast_one, Int.cast_zero] at hleR
      linarith
    exact hcast
  have hpt1 : ∀ T ∈ B.powerset,
      blockUval h T - blockIval T ≤ blockEval h T := by
    intro T _
    unfold blockUval blockIval blockEval
    have hle := Prelim.SieveCalculus.blockUpper_sub_indicator_le_error h T.card he
    have hleR : ((Prelim.SieveCalculus.blockUpper h T.card : ℤ) : ℝ)
        - ((if T.card = 0 then (1 : ℤ) else 0) : ℝ)
        ≤ (((T.card.choose (h + 1) : ℕ)) : ℝ) := by
      exact_mod_cast hle
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero] at hleR
    linarith
  constructor
  · rw [hSsub]
    apply Finset.sum_nonneg
    intro T hT
    have hP := trialProb_nonneg B g hg0 hg1 T (Finset.mem_powerset.mp hT)
    have hD := hpt0 T hT
    exact mul_nonneg hP hD
  · rw [hSsub]
    unfold blockExpE
    apply Finset.sum_le_sum
    intro T hT
    have hP := trialProb_nonneg B g hg0 hg1 T (Finset.mem_powerset.mp hT)
    have hD := hpt1 T hT
    exact mul_le_mul_of_nonneg_left hD hP

/-- `E` equals the symmetric sum (double counting via `sum_comm` +
`trialProb_superset`). -/
theorem blockExpE_eq_symm (B : Finset ℕ) (g : ℕ → ℝ) (h : ℕ) :
    blockExpE B g h
      = ∑ u ∈ B.powersetCard (h + 1), ∏ p ∈ u, g p := by
  have hfil : ∀ T ∈ B.powerset,
      (B.powersetCard (h + 1)).filter (· ⊆ T)
        = T.powersetCard (h + 1) := by
    intro T hT
    have hTsub : T ⊆ B := Finset.mem_powerset.mp hT
    ext u
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, huCard⟩, huT⟩
      exact ⟨huT, huCard⟩
    · rintro ⟨huT, huCard⟩
      exact ⟨⟨Finset.Subset.trans huT hTsub, huCard⟩, huT⟩
  have hcard : ∀ T ∈ B.powerset,
      trialProb B g T * blockEval h T
      = ∑ u ∈ B.powersetCard (h + 1),
        (if u ⊆ T then trialProb B g T else 0) := by
    intro T hT
    unfold blockEval
    have hE : ((T.card.choose (h + 1) : ℕ) : ℝ)
        = ((T.powersetCard (h + 1)).card : ℝ) := by
      rw [Finset.card_powersetCard]
    have hF : ((T.powersetCard (h + 1)).card : ℝ)
        = ∑ u ∈ B.powersetCard (h + 1),
          (if u ⊆ T then (1 : ℝ) else 0) := by
      have hFeq : T.powersetCard (h + 1)
          = (B.powersetCard (h + 1)).filter (· ⊆ T) := (hfil T hT).symm
      have hFnat : (T.powersetCard (h + 1)).card
          = ∑ u ∈ B.powersetCard (h + 1),
            (if u ⊆ T then 1 else 0 : ℕ) := by
        rw [hFeq, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact_mod_cast hFnat
    rw [hE, hF, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases huT : u ⊆ T <;> simp [huT]
  calc blockExpE B g h
      = ∑ T ∈ B.powerset, ∑ u ∈ B.powersetCard (h + 1),
        (if u ⊆ T then trialProb B g T else 0) := by
        unfold blockExpE
        apply Finset.sum_congr rfl
        intro T hT
        exact hcard T hT
    _ = ∑ u ∈ B.powersetCard (h + 1), ∑ T ∈ B.powerset,
        (if u ⊆ T then trialProb B g T else 0) :=
        Finset.sum_comm
    _ = ∑ u ∈ B.powersetCard (h + 1), ∑ T ∈ B.powerset.filter (fun T => u ⊆ T),
        trialProb B g T := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_filter]
    _ = ∑ u ∈ B.powersetCard (h + 1), ∏ p ∈ u, g p := by
        apply Finset.sum_congr rfl
        intro u hu
        have huB : u ⊆ B := (Finset.mem_powersetCard.mp hu).1
        exact trialProb_superset B g huB

/-- `e ≤ C^{h+1}/(h+1)!` from `esymm_le` and total mass `≤ C`. -/
theorem blockExpE_le_tail (B : Finset ℕ) (g : ℕ → ℝ) (h : ℕ) (C : ℝ)
    (hg0 : ∀ p ∈ B, 0 ≤ g p)
    (hsum : ∑ p ∈ B, g p ≤ C) :
    blockExpE B g h ≤ Prelim.SieveCalculus.tailTerm C h := by
  rw [blockExpE_eq_symm]
  have hle := Prelim.SieveCalculus.esymm_le B g (h + 1) hg0
  have hfact_pos : (0 : ℝ) < (Nat.factorial (h + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  have hpow : (∑ p ∈ B, g p) ^ (h + 1) / (Nat.factorial (h + 1) : ℝ)
      ≤ C ^ (h + 1) / (Nat.factorial (h + 1) : ℝ) := by
    rw [div_le_div_iff_of_pos_right hfact_pos]
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun p hp => hg0 p hp)) hsum _
  calc ∑ u ∈ B.powersetCard (h + 1), ∏ p ∈ u, g p
      ≤ (∑ p ∈ B, g p) ^ (h + 1) / (Nat.factorial (h + 1) : ℝ) := hle
    _ ≤ C ^ (h + 1) / (Nat.factorial (h + 1) : ℝ) := hpow
    _ = Prelim.SieveCalculus.tailTerm C h := rfl

/-- `S` equals the signed symmetric sum (for product factorization). -/
theorem blockExpS_eq_symm (B : Finset ℕ) (g : ℕ → ℝ) (h : ℕ) :
    blockExpS B g h
      = ∑ u ∈ B.powerset.filter (fun u => u.card ≤ h),
        (-1 : ℝ) ^ u.card * ∏ p ∈ u, g p := by
  have hfil : ∀ T ∈ B.powerset,
      (B.powerset.filter (fun u => u.card ≤ h)).filter (· ⊆ T)
        = T.powerset.filter (fun u => u.card ≤ h) := by
    intro T hT
    have hTsub : T ⊆ B := Finset.mem_powerset.mp hT
    ext u
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨_, huCard⟩, huT⟩
      exact ⟨huT, huCard⟩
    · rintro ⟨huT, huCard⟩
      exact ⟨⟨Finset.Subset.trans huT hTsub, huCard⟩, huT⟩
  have hU : ∀ T ∈ B.powerset, blockUval h T
      = ∑ u ∈ B.powerset.filter (fun u => u.card ≤ h),
        (if u ⊆ T then (-1 : ℝ) ^ u.card else 0) := by
    intro T hT
    have hSubset := Prelim.BlockSieve.blockSubsetSum_eq h T
    have hcast : blockUval h T
        = ((∑ u ∈ T.powerset.filter (fun u => u.card ≤ h),
          (-1 : ℤ) ^ u.card : ℤ) : ℝ) := by
      unfold blockUval
      rw [← hSubset]
    have hFeq : T.powerset.filter (fun u => u.card ≤ h)
        = (B.powerset.filter (fun u => u.card ≤ h)).filter (· ⊆ T) :=
      (hfil T hT).symm
    calc blockUval h T
        = ((∑ u ∈ T.powerset.filter (fun u => u.card ≤ h),
          (-1 : ℤ) ^ u.card : ℤ) : ℝ) := hcast
      _ = ∑ u ∈ T.powerset.filter (fun u => u.card ≤ h),
          (-1 : ℝ) ^ u.card := by simp
      _ = ∑ u ∈ B.powerset.filter (fun u => u.card ≤ h),
          (if u ⊆ T then (-1 : ℝ) ^ u.card else 0) := by
          rw [hFeq, Finset.sum_filter]
  calc blockExpS B g h
      = ∑ T ∈ B.powerset, ∑ u ∈ B.powerset.filter (fun u => u.card ≤ h),
        (if u ⊆ T then trialProb B g T * ((-1 : ℝ) ^ u.card) else 0) := by
        unfold blockExpS
        apply Finset.sum_congr rfl
        intro T hT
        rw [hU T hT, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        by_cases huT : u ⊆ T <;> simp [huT]
    _ = ∑ u ∈ B.powerset.filter (fun u => u.card ≤ h),
        ∑ T ∈ B.powerset,
        (if u ⊆ T then trialProb B g T * ((-1 : ℝ) ^ u.card) else 0) :=
        Finset.sum_comm
    _ = ∑ u ∈ B.powerset.filter (fun u => u.card ≤ h),
        (-1 : ℝ) ^ u.card * ∑ T ∈ B.powerset.filter (fun T => u ⊆ T),
        trialProb B g T := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_filter]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T _
        by_cases huT : u ⊆ T <;> simp [huT, mul_comm]
    _ = ∑ u ∈ B.powerset.filter (fun u => u.card ≤ h),
        (-1 : ℝ) ^ u.card * ∏ p ∈ u, g p := by
        apply Finset.sum_congr rfl
        intro u hu
        have huB : u ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
        rw [trialProb_superset B g huB]

end PrelimLemmas
end Erdos821

end
end
