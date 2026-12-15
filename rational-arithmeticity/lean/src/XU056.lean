module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU047
public import XU050
public import XU055
public import XUCommon

@[expose] public section

-- Source module Erdos821.P3Clean.ResidueAction
section
/-! Uniform small residues and cutoff multiset memory carry a finite translation action. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups}

abbrev PendingState (P : PrimeGroups) := P.SmallResidues × ((g : P.BigGroup) → P.Memory g.val)

def pendingSize (s : PendingState P) : ℕ := ∑ g : P.BigGroup, (s.2 g).card

abbrev CutPendingState (P : PrimeGroups) (B : ℕ) := {s : PendingState P // pendingSize s ≤ B}

instance finite_cutPendingState (P : PrimeGroups) (B : ℕ) : Finite (CutPendingState P B) := by
  let encode (s : CutPendingState P B) :
      P.SmallResidues × ((g : P.BigGroup) → {z : P.Memory g.val // z.card ≤ B}) :=
    (s.val.1, fun g => ⟨s.val.2 g, by
      exact (Finset.single_le_sum (fun h _ => Nat.zero_le ((s.val.2 h).card))
        (Finset.mem_univ g)).trans s.property⟩)
  apply Finite.of_injective encode
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun c => c.1) h
  · funext g
    exact congrArg (fun c => (c.2 g).val) h

theorem translateParticle_add (a b : ℤ) {g : P.Group} (z : P.Particle g) :
    translateParticle a (translateParticle b z) = translateParticle (a + b) z := by
  rcases z with ⟨p, r⟩
  simp only [translateParticle]
  congr 1
  push_cast
  abel

theorem translateParticle_zero {g : P.Group} (z : P.Particle g) : translateParticle 0 z = z := by
  rcases z with ⟨p, r⟩
  simp [translateParticle]

theorem translateMemory_add (a b : ℤ) {g : P.Group} (z : P.Memory g) :
    translateMemory a (translateMemory b z) = translateMemory (a + b) z := by
  simp only [translateMemory, Multiset.map_map]
  congr 1
  funext p
  exact translateParticle_add a b p

theorem translateMemory_zero {g : P.Group} (z : P.Memory g) : translateMemory 0 z = z := by
  unfold translateMemory
  simpa only [translateParticle_zero] using Multiset.map_id' z

theorem translateSmallResidues_add (a b : ℤ) (y : P.SmallResidues) :
    translateSmallResidues a (translateSmallResidues b y) = translateSmallResidues (a + b) y := by
  funext g p
  simp only [translateSmallResidues]
  push_cast
  abel

theorem translateSmallResidues_zero (y : P.SmallResidues) : translateSmallResidues 0 y = y := by
  funext g p
  simp [translateSmallResidues]

def translatePending (delta : ℤ) (s : PendingState P) : PendingState P :=
  (translateSmallResidues delta s.1, fun g => translateMemory delta (s.2 g))

theorem translatePending_size (delta : ℤ) (s : PendingState P) :
    pendingSize (translatePending delta s) = pendingSize s := by
  simp only [pendingSize, translatePending, translateMemory_card]

theorem translatePending_add (a b : ℤ) (s : PendingState P) :
    translatePending a (translatePending b s) = translatePending (a + b) s := by
  apply Prod.ext
  · exact translateSmallResidues_add a b s.1
  · funext g
    exact translateMemory_add a b (s.2 g)

theorem translatePending_zero (s : PendingState P) : translatePending 0 s = s := by
  apply Prod.ext
  · exact translateSmallResidues_zero s.1
  · funext g
    exact translateMemory_zero (s.2 g)

def pendingTranslationEquiv (B : ℕ) (delta : ℤ) : Equiv.Perm (CutPendingState P B) where
  toFun s := ⟨translatePending delta s.val, by simpa only [translatePending_size] using s.property⟩
  invFun s := ⟨translatePending (-delta) s.val, by simpa only [translatePending_size] using s.property⟩
  left_inv := by
    intro s
    apply Subtype.ext
    exact (translatePending_add (-delta) delta s.val).trans
      (by simpa only [neg_add_cancel] using translatePending_zero s.val)
  right_inv := by
    intro s
    apply Subtype.ext
    exact (translatePending_add delta (-delta) s.val).trans
      (by simpa only [add_neg_cancel] using translatePending_zero s.val)

theorem pendingTranslationEquiv_add (B : ℕ) (a b : ℤ) :
    pendingTranslationEquiv (P := P) B (a + b) =
      pendingTranslationEquiv B a * pendingTranslationEquiv B b := by
  apply Equiv.ext
  intro s
  apply Subtype.ext
  exact (translatePending_add a b s.val).symm

theorem pendingTranslationEquiv_zero (B : ℕ) :
    pendingTranslationEquiv (P := P) B 0 = 1 := by
  apply Equiv.ext
  intro s
  apply Subtype.ext
  exact translatePending_zero s.val

def pendingTranslationHom (B : ℕ) : ℤ →+ Additive (Equiv.Perm (CutPendingState P B)) where
  toFun delta := Additive.ofMul (pendingTranslationEquiv B delta)
  map_zero' := congrArg Additive.ofMul (pendingTranslationEquiv_zero B)
  map_add' a b := congrArg Additive.ofMul (pendingTranslationEquiv_add B a b)

theorem pendingTranslationEquiv_zpow (B : ℕ) (delta : ℤ) :
    pendingTranslationEquiv (P := P) B delta = pendingTranslationEquiv B 1 ^ delta := by
  have h := (pendingTranslationHom (P := P) B).map_zsmul delta 1
  have hh := congrArg Additive.toMul h
  simpa [zsmul_eq_mul, pendingTranslationHom, toMul_zsmul] using hh

def pendingMass (F : FixedData) (n : ℕ) (s : PendingState P) : ℝ :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ *
    ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (s.2 g)

theorem pendingMass_translate (F : FixedData) (n : ℕ) (delta : ℤ) (s : PendingState P) :
    pendingMass F n (translatePending delta s) = pendingMass F n s := by
  simp only [pendingMass, translatePending, translateMemory_groupMass]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Coordinates
section
/-! Exact coordinates and mass factors for a clean edge. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups}

def stateCoordinates (P : PrimeGroups) (M : ℕ) :
    P.MemoryState M ≃ SmallLabels P M × P.BigLabels M × PendingState P where
  toFun s := (restrictSmall s.2.1, P.restrictBig s.2.1, s.1, s.2.2)
  invFun c := (c.2.2.1, joinLabels c.1 c.2.1, c.2.2.2)
  left_inv := by
    intro s
    have h := (splitLabels P M).left_inv s.2.1
    change joinLabels (restrictSmall s.2.1) (P.restrictBig s.2.1) = s.2.1 at h
    change (s.1, joinLabels (restrictSmall s.2.1) (P.restrictBig s.2.1), s.2.2) = s
    rw [h]
  right_inv := by
    intro c
    apply Prod.ext
    · funext g
      exact joinLabels_small c.1 c.2.1 g
    · apply Prod.ext
      · funext g
        exact joinLabels_big c.1 c.2.1 g
      · rfl

def cutoffStateCoordinates (P : PrimeGroups) (M B : ℕ) :
    {s : P.MemoryState M // P.memorySize s ≤ B} ≃
      SmallLabels P M × P.BigLabels M × CutPendingState P B where
  toFun s := (restrictSmall s.val.2.1, P.restrictBig s.val.2.1,
    ⟨(s.val.1, s.val.2.2), s.property⟩)
  invFun c := ⟨(c.2.2.val.1, joinLabels c.1 c.2.1, c.2.2.val.2), c.2.2.property⟩
  left_inv := by
    intro s
    apply Subtype.ext
    exact (stateCoordinates P M).left_inv s.val
  right_inv := by
    intro c
    apply Prod.ext
    · funext g
      exact joinLabels_small c.1 c.2.1 g
    · apply Prod.ext
      · funext g
        exact joinLabels_big c.1 c.2.1 g
      · apply Subtype.ext
        rfl

theorem mem_smallArrayStates (M : ℕ) (y : P.SmallResidues) (a : SmallLabels P M) :
    a ∈ smallArrayStates P M y ↔
      ∀ g : P.SmallGroup, Function.Injective (a g) ∧ ∀ i, y g (a g i) = 0 := by
  simp only [smallArrayStates, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem smallPhysical_join {M : ℕ} (y : P.SmallResidues)
    (a : SmallLabels P M) (b : P.BigLabels M) :
    P.smallPhysical y (joinLabels a b) ↔ a ∈ smallArrayStates P M y := by
  rw [mem_smallArrayStates]
  unfold PrimeGroups.smallPhysical
  apply forall_congr'
  intro g
  exact iff_of_eq (congrArg
    (fun f : Fin M → P.Prime g.val => Function.Injective f ∧ ∀ i, y g (f i) = 0)
    (joinLabels_small a b g))

def tiltedIdealMass (F : FixedData) (n : ℕ) {M : ℕ} (a : P.BigLabels M) : ℝ :=
  ∏ g : P.BigGroup, ∏ i, tiltedMu F P n g.val (a g i)

theorem memoryMass_coordinates (F : FixedData) (J n : ℕ)
    (a : SmallLabels P (J + F.ell)) (b : P.BigLabels (J + F.ell)) (u : PendingState P) :
    P.memoryMass F J n (u.1, joinLabels a b, u.2) =
      (if a ∈ smallArrayStates P (J + F.ell) u.1 then smallMarkMass P (J + F.ell) else 0) *
        tiltedIdealMass F n b * pendingMass F n u := by
  classical
  simp only [PrimeGroups.memoryMass, smallPhysical_join, joinLabels_big,
    smallMarkMass, tiltedIdealMass, pendingMass]
  split_ifs <;> ring


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Laws
section
/-! Probability normalization of the original auxiliary laws. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups}

theorem V_pos_of_prime (g : P.Group) (p : P.Prime g) : 0 < P.V g := by
  unfold PrimeGroups.V
  apply Finset.sum_pos'
  · intro n hn
    exact inv_nonneg.mpr (Nat.cast_nonneg n)
  · refine ⟨p.val, p.property, ?_⟩
    exact inv_pos.mpr (by exact_mod_cast (P.prime g p.val p.property).pos)

theorem mu_pos (g : P.Group) (p : P.Prime g) : 0 < P.mu g p := by
  unfold PrimeGroups.mu
  exact inv_pos.mpr (mul_pos (V_pos_of_prime g p)
    (by exact_mod_cast (P.prime g p.val p.property).pos))

theorem mu_sum (g : P.Group) (hV : P.V g ≠ 0) : (∑ p : P.Prime g, P.mu g p) = 1 := by
  classical
  have hsum : (∑ p : P.Prime g, (p.val : ℝ)⁻¹) = P.V g := by
    symm
    exact Finset.sum_subtype (P.primes g) (fun _ => Iff.rfl) (fun p => (p : ℝ)⁻¹)
  simp only [PrimeGroups.mu, mul_inv_rev]
  rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ hV]

theorem auxMass_sum {J ell m : ℕ} (ν : Pattern P J ell m)
    (hV : ∀ g, P.V g ≠ 0) : (∑ u : P.Aux J, ν.auxMass u) = 1 := by
  classical
  unfold Pattern.auxMass
  rw [← Fintype.prod_sum (fun g (a : Fin J → P.Prime g) => ∏ i, P.mu g (a i))]
  simp only [← Fintype.prod_sum]
  simp only [mu_sum _ (hV _), Finset.prod_const_one]

theorem bigAuxMass_sum {J ell m : ℕ} (ν : Pattern P J ell m)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) : (∑ u : P.BigAux J, ν.bigAuxMass u) = 1 := by
  classical
  unfold Pattern.bigAuxMass
  rw [← Fintype.prod_sum (fun (g : P.BigGroup) (a : Fin J → P.Prime g.val) =>
    ∏ i, P.mu g.val (a i))]
  simp only [← Fintype.prod_sum]
  simp only [mu_sum _ (hV _), Finset.prod_const_one]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.LiteralClean
section
/-! Literal clean patterns after separating small prefixes and big labels. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups} {F : FixedData} {J ell m : ℕ}

def prefixPrimeProduct (J : ℕ) (d : SmallLabels P J) : ℕ :=
  ∏ g : P.SmallGroup, ∏ j : Fin J, (d g j).val

theorem prefixPrimeProduct_pos (J : ℕ) (d : SmallLabels P J) : 0 < prefixPrimeProduct J d := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro j _
  exact (P.prime g.val (d g j).val (d g j).property).pos

theorem D_pos (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J) :
    0 < ν.D a u := by
  unfold Pattern.D
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact (P.prime g (u g i).val (u g i).property).pos
  · exact (P.prime g (a g (ν.slot i)).val (a g (ν.slot i)).property).pos

theorem DBig_pos (ν : Pattern P J ell m) (a : P.BigLabels (J + ell)) (u : P.BigAux J) :
    0 < ν.DBig a u := by
  unfold Pattern.DBig
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact (P.prime g.val (u g i).val (u g i).property).pos
  · exact (P.prime g.val (a g (ν.slot i)).val (a g (ν.slot i)).property).pos

theorem smallPrefixProduct_eq (J ell : ℕ) (a : SmallLabels P (J + ell)) :
    smallPrefixProduct J (Nat.le_add_right J ell) a =
      prefixPrimeProduct J (smallArrayPrefix J ell a) := rfl

theorem compatible_join (ν : Pattern P J ell m) (a c : SmallLabels P (J + ell))
    (b d : P.BigLabels (J + ell)) :
    ν.compatible (joinLabels a b) (joinLabels c d) ↔
      smallArrayPrefix J ell a = smallArrayPrefix J ell c ∧ ν.matchesBig b d := by
  rw [compatible_split]
  have hb : P.restrictBig (joinLabels a b) = b := by funext g; exact joinLabels_big a b g
  have hd : P.restrictBig (joinLabels c d) = d := by funext g; exact joinLabels_big c d g
  rw [hb, hd]
  simp only [joinLabels_small, smallArrayPrefix, funext_iff, Pattern.slot,
    Fin.castAdd, Fin.castLE]

def bigBan (ν : Pattern P J ell m) (a b : P.BigLabels (J + ell)) (u : P.BigAux J) : Prop :=
  ∀ g : P.BigGroup, ∀ i ∈ ν.changed g.val, ∀ j, u g i ≠ a g j ∧ u g i ≠ b g j

theorem ban_join (ν : Pattern P J ell m) (a c : SmallLabels P (J + ell))
    (b d : P.BigLabels (J + ell)) (v : SmallLabels P J) (u : P.BigAux J) :
    ν.ban (joinLabels a b) (joinLabels c d) (joinLabels v u) ↔ bigBan ν b d u := by
  rw [ban_split]
  simp only [bigBan, joinLabels_big]

theorem D_join (ν : Pattern P J ell m) (a : SmallLabels P (J + ell))
    (b : P.BigLabels (J + ell)) (v : SmallLabels P J) (u : P.BigAux J) :
    ν.D (joinLabels a b) (joinLabels v u) =
      prefixPrimeProduct J (smallArrayPrefix J ell a) * ν.DBig b u := by
  rw [D_split]
  have ha : restrictSmall (joinLabels a b) = a := by funext g; exact joinLabels_small a b g
  have hb : P.restrictBig (joinLabels a b) = b := by funext g; exact joinLabels_big a b g
  have hu : (fun g : P.BigGroup => joinLabels v u g.val) = u := by
    funext g
    exact joinLabels_big v u g
  rw [ha, hb, hu, smallPrefixProduct_eq]

def smallAuxMass {J : ℕ} (u : SmallLabels P J) : ℝ :=
  ∏ g : P.SmallGroup, ∏ i : Fin J, P.mu g.val (u g i)

theorem auxMass_join (ν : Pattern P J ell m) (v : SmallLabels P J) (u : P.BigAux J) :
    ν.auxMass (joinLabels v u) = smallAuxMass v * ν.bigAuxMass u := by
  unfold Pattern.auxMass Pattern.bigAuxMass smallAuxMass
  rw [prod_group_split]
  simp only [joinLabels_small, joinLabels_big]

theorem smallAuxMass_sum (J : ℕ) (hV : ∀ g : P.SmallGroup, P.V g.val ≠ 0) :
    (∑ v : SmallLabels P J, smallAuxMass v) = 1 := by
  classical
  unfold smallAuxMass
  rw [← Fintype.prod_sum (fun (g : P.SmallGroup) (a : Fin J → P.Prime g.val) =>
    ∏ i, P.mu g.val (a i))]
  simp only [← Fintype.prod_sum]
  simp only [mu_sum _ (hV _), Finset.prod_const_one]

def tiltedFreshMass (F : FixedData) (n : ℕ) (ν : Pattern P J ell m)
    (b : P.BigLabels (J + ell)) : ℝ :=
  ∏ g : P.BigGroup, ∏ i : Fin (J + ell), if ν.shared g.val i then 1 else tiltedMu F P n g.val (b g i)

theorem freshBigFactor_empty (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a : SmallLabels P (J + F.ell)) (b : P.BigLabels (J + F.ell)) :
    freshBigFactor F n ν (fun _ => ∅) (joinLabels a b) = tiltedFreshMass F n ν b := by
  simp only [freshBigFactor, tiltedFreshMass, Finset.notMem_empty, or_false, joinLabels_big]

def bigStep (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (d : SmallLabels P J) (a : P.BigLabels (J + F.ell)) (u : P.BigAux J) : ℤ :=
  (if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ) * (ν.DBig a u : ℤ)

theorem edgeDelta_join (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (a : SmallLabels P (J + F.ell)) (b : P.BigLabels (J + F.ell))
    (v : SmallLabels P J) (u : P.BigAux J) :
    edgeDelta A ν forward (joinLabels a b) (joinLabels v u) =
      bigStep A ν forward (smallArrayPrefix J F.ell a) b u := by
  simp only [edgeDelta, D_join, Nat.cast_mul, bigStep]
  split_ifs <;> ring

theorem rawEdgeValid_empty_join (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (a c : SmallLabels P (J + F.ell))
    (b d : P.BigLabels (J + F.ell)) (v : SmallLabels P J) (u : P.BigAux J)
    (s t : PendingState P) :
    rawEdgeValid A ν forward (joinLabels v u)
      (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
      (emptyTransfer (s.1, joinLabels a b, s.2)) ↔
      a ∈ smallArrayStates P (J + F.ell) s.1 ∧
      c ∈ smallArrayStates P (J + F.ell) t.1 ∧
      smallArrayPrefix J F.ell a = smallArrayPrefix J F.ell c ∧
      ν.matchesBig b d ∧ bigBan ν b d u ∧
      t = translatePending (bigStep A ν forward (smallArrayPrefix J F.ell a) b u) s := by
  rw [rawEdgeValid_empty]
  simp only [smallPhysical_join, compatible_join, ban_join, edgeDelta_join]
  have ht : t = translatePending (bigStep A ν forward (smallArrayPrefix J F.ell a) b u) s ↔
      t.1 = translateSmallResidues (bigStep A ν forward (smallArrayPrefix J F.ell a) b u) s.1 ∧
        ∀ g : P.BigGroup,
          t.2 g = translateMemory (bigStep A ν forward (smallArrayPrefix J F.ell a) b u) (s.2 g) := by
    simp only [translatePending, Prod.ext_iff, funext_iff]
  rw [ht]
  tauto

def rawCleanCoefficient (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (ν : Pattern P J F.ell m) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  let D := ν.D s.2.1 u
  let z := ν.coefficient (P.restrictBig s.2.1) (P.restrictBig t.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig t.2.1) (P.restrictBig s.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta)
  (rawEdgeWeight A n 1 ν u s t (emptyTransfer s) : ℂ) * (if forward then z else zr) *
    phase (theta * (edgeDelta A ν forward s.2.1 u : ℝ))

def rawCleanKernel (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
    if rawEdgeValid A (A.pattern v) forward u s t (emptyTransfer s) then
      rawCleanCoefficient A n theta forward (A.pattern v) u s t else 0

theorem cleanEdgeKernel_one (A : Model F P J m) (n : ℕ) (theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    cleanEdgeKernel A n 1 theta i s t =
      (edgeSymmetryFactor P (J + F.ell) : ℂ) *
        ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
          rawCleanKernel A n theta (edgeForward i) (permuteActive π s) (permuteActive τ t) := by
  rfl


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.CleanCoefficients
section
/-! Signed clean coefficients after the exact small normalization. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem restrictBig_join {M : ℕ} (a : SmallLabels P M) (b : P.BigLabels M) :
    P.restrictBig (joinLabels a b) = b := by funext g; exact joinLabels_big a b g

theorem rawEdgeWeight_empty_join (A : Model F P J m) (n : ℕ) (ν : Pattern P J F.ell m)
    (a c : SmallLabels P (J + F.ell)) (b d : P.BigLabels (J + F.ell))
    (v : SmallLabels P J) (u : P.BigAux J) (s t : PendingState P) :
    rawEdgeWeight A n 1 ν (joinLabels v u)
      (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
      (emptyTransfer (s.1, joinLabels a b, s.2)) =
      (smallAuxMass v * ν.bigAuxMass u) * tiltedFreshMass F n ν d *
        smallTargetFactor (P := P) F * smallDamping F J s.1 * smallDamping F J t.1 := by
  simp only [rawEdgeWeight, emptyTransfer, auxMass_join, freshBigFactor_empty,
    Finset.card_empty, Nat.cast_zero, neg_zero, zpow_zero, Finset.prod_const_one,
    one_pow, mul_one]

def smallSignedCoefficient (A : Model F P J m) (forward : Bool) (d : SmallLabels P J) : ℂ :=
  if forward then imaginaryPower (prefixPrimeProduct J d) A.zeta
  else star (imaginaryPower (prefixPrimeProduct J d) A.zeta)

def bigSignedCoefficient (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) : ℂ :=
  if forward then ν.coefficient a b u * imaginaryPower (ν.DBig a u) A.zeta
  else star (ν.coefficient b a u * imaginaryPower (ν.DBig a u) A.zeta)

theorem imaginaryPower_norm (n : ℕ) (zeta : ℝ) : ‖imaginaryPower n zeta‖ = 1 := by
  simp only [imaginaryPower, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, mul_one, add_zero, zero_add, sub_zero, Real.exp_zero]

theorem smallSignedCoefficient_norm (A : Model F P J m) (forward : Bool) (d : SmallLabels P J) :
    ‖smallSignedCoefficient A forward d‖ = 1 := by
  unfold smallSignedCoefficient
  split_ifs <;> simp only [norm_star, imaginaryPower_norm]

theorem rawCleanCoefficient_join (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (ν : Pattern P J F.ell m) (a c : SmallLabels P (J + F.ell))
    (b d : P.BigLabels (J + F.ell)) (v : SmallLabels P J) (u : P.BigAux J)
    (s t : PendingState P) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    (smallMarkMass P (J + F.ell) : ℂ) *
      rawCleanCoefficient A n theta forward ν (joinLabels v u)
        (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) =
      (smallAuxMass v : ℂ) *
        (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1) *
        (ν.bigAuxMass u * tiltedFreshMass F n ν d : ℝ) *
        smallSignedCoefficient A forward (smallArrayPrefix J F.ell a) *
        bigSignedCoefficient A ν forward b d u *
        phase (theta * (bigStep A ν forward (smallArrayPrefix J F.ell a) b u : ℝ)) := by
  have hu : (fun g : P.BigGroup => joinLabels v u g.val) = u := by
    funext g
    exact joinLabels_big v u g
  simp only [rawCleanCoefficient, rawEdgeWeight_empty_join, restrictBig_join, hu,
    D_join, edgeDelta_join]
  rw [imaginaryPower_mul _ _ (prefixPrimeProduct_pos J (smallArrayPrefix J F.ell a))
    (DBig_pos ν b u) A.zeta, physicalSmallCoefficient_joint F P J s.1 t.1 hV]
  simp only [smallSignedCoefficient, bigSignedCoefficient]
  split_ifs <;> simp only [star_mul, Complex.ofReal_mul] <;> ring


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.ConditionedKernel
section
/-! The exact conditioned signed kernel, retaining every big auxiliary draw. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def smallCleanGate (J ell : ℕ) (a c : SmallLabels P (J + ell)) (s t : PendingState P) : Prop :=
  a ∈ smallArrayStates P (J + ell) s.1 ∧ c ∈ smallArrayStates P (J + ell) t.1 ∧
    smallArrayPrefix J ell a = smallArrayPrefix J ell c

def bigCleanGate (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (d0 : SmallLabels P J) (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J)
    (s t : PendingState P) : Prop :=
  ν.matchesBig a b ∧ bigBan ν a b u ∧ t = translatePending (bigStep A ν forward d0 a u) s

def bigCleanCoefficient (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (ν : Pattern P J F.ell m) (d0 : SmallLabels P J)
    (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) : ℂ :=
  (ν.bigAuxMass u * tiltedFreshMass F n ν b : ℝ) *
    smallSignedCoefficient A forward d0 * bigSignedCoefficient A ν forward a b u *
    phase (theta * (bigStep A ν forward d0 a u : ℝ))

def conditionedPatternEntry (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (ν : Pattern P J F.ell m) (d0 : SmallLabels P J)
    (a b : P.BigLabels (J + F.ell)) (s t : PendingState P) : ℂ :=
  ∑ u : P.BigAux J, if bigCleanGate A ν forward d0 a b u s t then
    bigCleanCoefficient A n theta forward ν d0 a b u else 0

def conditionedKernel (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (d0 : SmallLabels P J)
    (a b : P.BigLabels (J + F.ell) × PendingState P) : ℂ :=
  ∑ v : Fin A.patternCount, conditionedPatternEntry A n theta forward (A.pattern v) d0
    a.1 b.1 a.2 b.2

theorem rawEdgeValid_split (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (a c : SmallLabels P (J + F.ell)) (b d : P.BigLabels (J + F.ell))
    (v : SmallLabels P J) (u : P.BigAux J) (s t : PendingState P) :
    rawEdgeValid A ν forward (joinLabels v u)
      (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
      (emptyTransfer (s.1, joinLabels a b, s.2)) ↔
      smallCleanGate J F.ell a c s t ∧
        bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t := by
  rw [rawEdgeValid_empty_join]
  unfold smallCleanGate bigCleanGate
  tauto

theorem rawClean_summand_split (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (ν : Pattern P J F.ell m) (a c : SmallLabels P (J + F.ell))
    (b d : P.BigLabels (J + F.ell)) (v : SmallLabels P J) (u : P.BigAux J)
    (s t : PendingState P) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    (smallMarkMass P (J + F.ell) : ℂ) *
      (if rawEdgeValid A ν forward (joinLabels v u)
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
          (emptyTransfer (s.1, joinLabels a b, s.2)) then
        rawCleanCoefficient A n theta forward ν (joinLabels v u)
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) else 0) =
      if smallCleanGate J F.ell a c s t then
        (smallAuxMass v : ℂ) *
          (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1) *
          (if bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t then
            bigCleanCoefficient A n theta forward ν (smallArrayPrefix J F.ell a) b d u else 0)
      else 0 := by
  have hr := rawEdgeValid_split A ν forward a c b d v u s t
  by_cases hs : smallCleanGate J F.ell a c s t
  · by_cases hb : bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t
    · have hv := hr.mpr ⟨hs, hb⟩
      rw [if_pos hs, if_pos hb, if_pos hv, rawCleanCoefficient_join A n theta forward ν a c b d v u s t hV]
      unfold bigCleanCoefficient
      ring
    · have hv : ¬ rawEdgeValid A ν forward (joinLabels v u)
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
          (emptyTransfer (s.1, joinLabels a b, s.2)) := fun h => hb (hr.mp h).2
      simp only [if_pos hs, if_neg hb, if_neg hv, mul_zero]
  · have hv : ¬ rawEdgeValid A ν forward (joinLabels v u)
        (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
        (emptyTransfer (s.1, joinLabels a b, s.2)) := fun h => hs (hr.mp h).1
    simp only [if_neg hs, if_neg hv, mul_zero]

theorem sum_aux_split (f : P.Aux J → ℂ) :
    (∑ u : P.Aux J, f u) = ∑ v : SmallLabels P J, ∑ u : P.BigAux J, f (joinLabels v u) := by
  have h := Equiv.sum_comp (splitLabels P J).symm f
  change (∑ w : SmallLabels P J × P.BigAux J, f (joinLabels w.1 w.2)) = ∑ u : P.Aux J, f u at h
  rw [Fintype.sum_prod_type] at h
  exact h.symm

theorem rawCleanPattern_sum_split (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (ν : Pattern P J F.ell m) (a c : SmallLabels P (J + F.ell))
    (b d : P.BigLabels (J + F.ell)) (s t : PendingState P)
    (hV : ∀ g : P.SmallGroup, 0 < P.V g.val) :
    (smallMarkMass P (J + F.ell) : ℂ) *
      (∑ u : P.Aux J, if rawEdgeValid A ν forward u
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
          (emptyTransfer (s.1, joinLabels a b, s.2)) then
        rawCleanCoefficient A n theta forward ν u
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) else 0) =
      if smallCleanGate J F.ell a c s t then
        (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1) *
          conditionedPatternEntry A n theta forward ν (smallArrayPrefix J F.ell a) b d s t
      else 0 := by
  rw [Finset.mul_sum, sum_aux_split]
  simp_rw [rawClean_summand_split A n theta forward ν a c b d _ _ s t (fun g => (hV g).le)]
  by_cases hs : smallCleanGate J F.ell a c s t
  · simp only [if_pos hs]
    rw [Finset.sum_comm]
    unfold conditionedPatternEntry
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hsmall : (∑ v : SmallLabels P J, (smallAuxMass v : ℂ)) = 1 := by
      exact_mod_cast smallAuxMass_sum J (fun g => (hV g).ne')
    calc
      _ = (∑ v : SmallLabels P J, (smallAuxMass v : ℂ)) *
          ((star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1) *
            (if bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t then
              bigCleanCoefficient A n theta forward ν (smallArrayPrefix J F.ell a) b d u else 0)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [hsmall, one_mul]
  · simp only [if_neg hs, Finset.sum_const_zero]

theorem rawCleanKernel_coordinates (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (a c : SmallLabels P (J + F.ell)) (b d : P.BigLabels (J + F.ell))
    (s t : PendingState P) (hV : ∀ g : P.SmallGroup, 0 < P.V g.val) :
    (smallMarkMass P (J + F.ell) : ℂ) *
      rawCleanKernel A n theta forward
        (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) =
      if smallCleanGate J F.ell a c s t then
        (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1) *
          conditionedKernel A n theta forward (smallArrayPrefix J F.ell a) (b, s) (d, t)
      else 0 := by
  unfold rawCleanKernel
  rw [Finset.mul_sum]
  simp_rw [rawCleanPattern_sum_split A n theta forward _ a c b d s t hV]
  by_cases hs : smallCleanGate J F.ell a c s t
  · simp only [if_pos hs]
    rw [← Finset.mul_sum]
    rfl
  · simp only [if_neg hs, Finset.sum_const_zero]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.PermutationSplit
section
/-! Separate the two small and two big endpoint permutation averages. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

abbrev SmallPermutations (P : PrimeGroups) (M : ℕ) := P.SmallGroup → Equiv.Perm (Fin M)

def joinPermutations {P : PrimeGroups} {M : ℕ} (s : SmallPermutations P M)
    (b : P.BigPermutations M) : P.Permutations M :=
  fun g => if hg : P.big g = true then b ⟨g, hg⟩ else s ⟨g, by cases h : P.big g <;> simp_all⟩

theorem joinPermutations_small {P : PrimeGroups} {M : ℕ} (s : SmallPermutations P M)
    (b : P.BigPermutations M) (g : P.SmallGroup) : joinPermutations s b g.val = s g := by
  simp [joinPermutations, g.property]

theorem joinPermutations_big {P : PrimeGroups} {M : ℕ} (s : SmallPermutations P M)
    (b : P.BigPermutations M) (g : P.BigGroup) : joinPermutations s b g.val = b g := by
  simp [joinPermutations, g.property]

def splitPermutations (P : PrimeGroups) (M : ℕ) :
    P.Permutations M ≃ SmallPermutations P M × P.BigPermutations M where
  toFun p := (fun g => p g.val, fun g => p g.val)
  invFun p := joinPermutations p.1 p.2
  left_inv := by
    intro p
    funext g
    simp only [joinPermutations]
    split_ifs <;> rfl
  right_inv := by
    intro p
    apply Prod.ext
    · funext g
      exact joinPermutations_small p.1 p.2 g
    · funext g
      exact joinPermutations_big p.1 p.2 g

theorem permutations_card (P : PrimeGroups) (M : ℕ) :
    Fintype.card (P.Permutations M) =
      Fintype.card (SmallPermutations P M) * Fintype.card (P.BigPermutations M) := by
  rw [Fintype.card_congr (splitPermutations P M), Fintype.card_prod]

def smallSymmetryFactor (P : PrimeGroups) (M : ℕ) : ℂ :=
  ((Fintype.card (SmallPermutations P M) : ℂ) ^ (2 : ℕ))⁻¹

def bigSymmetryFactor (P : PrimeGroups) (M : ℕ) : ℂ :=
  ((Fintype.card (P.BigPermutations M) : ℂ) ^ (2 : ℕ))⁻¹

theorem edgeSymmetryFactor_split (P : PrimeGroups) (M : ℕ) :
    (edgeSymmetryFactor P M : ℂ) = smallSymmetryFactor P M * bigSymmetryFactor P M := by
  unfold edgeSymmetryFactor smallSymmetryFactor bigSymmetryFactor
  rw [permutations_card]
  simp only [Nat.cast_mul, mul_pow, mul_inv_rev, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

theorem sum_permutations_split {P : PrimeGroups} {M : ℕ} (f : P.Permutations M → ℂ) :
    (∑ p : P.Permutations M, f p) =
      ∑ s : SmallPermutations P M, ∑ b : P.BigPermutations M, f (joinPermutations s b) := by
  have h := Equiv.sum_comp (splitPermutations P M).symm f
  change (∑ p : SmallPermutations P M × P.BigPermutations M,
    f (joinPermutations p.1 p.2)) = ∑ p : P.Permutations M, f p at h
  rw [Fintype.sum_prod_type] at h
  exact h.symm


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Sandwich
section
/-! The norm consequence of an exact conditioned bilinear-form identity. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem normBound_conditioned_form {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
    (mass : α → ℝ) (targetMass : β → ℝ) (K : α → α → ℂ)
    (H : δ → β → β → ℂ) (P : δ → (α → ℂ) → β → ℂ) (C S : ℝ)
    (hm : ∀ b, 0 ≤ targetMass b) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hH : ∀ d, NormBound targetMass (H d) C)
    (hP : ∀ f, (∑ d, ∑ b, targetMass b * ‖P d f b‖ ^ 2) ≤
      S * ∑ a, mass a * ‖f a‖ ^ 2)
    (hform : ∀ f g,
      (∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b) =
        ∑ d, ∑ a, ∑ b, (targetMass a : ℂ) * star (P d f a) * H d a b * P d g b) :
    NormBound mass K (C * S) := by
  apply (normBound_iff_univ _ _ _).mpr
  intro f g
  rw [hform]
  have h := sum_fibre_forms_bound targetMass H C hm hC hH
    (fun d => P d f) (fun d => P d g)
  have hbound := h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hP f)) hC)
    (Real.sqrt_le_sqrt (hP g)) (Real.sqrt_nonneg _)
    (mul_nonneg hC (Real.sqrt_nonneg _)))
  rw [Real.sqrt_mul hS, Real.sqrt_mul hS] at hbound
  have heq (U V : ℝ) : C * (Real.sqrt S * Real.sqrt U) * (Real.sqrt S * Real.sqrt V) =
      (C * S) * Real.sqrt U * Real.sqrt V := by
    calc
      _ = (C * (Real.sqrt S) ^ 2) * Real.sqrt U * Real.sqrt V := by ring
      _ = _ := by rw [Real.sq_sqrt hS]
  simpa only [heq] using hbound


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.MatrixSandwich
section
/-! Recover a conditioned bilinear form from an entrywise matrix factorization. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

def finiteLinearMap {α β : Type*} [Fintype α] (B : β → α → ℂ) (f : α → ℂ) (y : β) : ℂ :=
  ∑ a, B y a * f a

theorem finiteLinearMap_form_entry {α β : Type*} [Fintype α]
    (B : β → α → ℂ) (mass : β → ℝ) (H : β → β → ℂ)
    (f g : α → ℂ) (y z : β) :
    (mass y : ℂ) * star (finiteLinearMap B f y) * H y z * finiteLinearMap B g z =
      ∑ a, ∑ b, star (f a) * ((mass y : ℂ) * star (B y a) * H y z * B z b) * g b := by
  simp only [finiteLinearMap, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem matrixSandwich_form {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
    (mass : α → ℝ) (targetMass : β → ℝ) (K : α → α → ℂ)
    (H : δ → β → β → ℂ) (B : δ → β → α → ℂ)
    (hentry : ∀ a b, (mass a : ℂ) * K a b =
      ∑ d, ∑ y, ∑ z, (targetMass y : ℂ) * star (B d y a) * H d y z * B d z b)
    (f g : α → ℂ) :
    (∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b) =
      ∑ d, ∑ y, ∑ z, (targetMass y : ℂ) *
        star (finiteLinearMap (B d) f y) * H d y z * finiteLinearMap (B d) g z := by
  have he (a b : α) : (mass a : ℂ) * star (f a) * K a b * g b =
      ∑ d, ∑ y, ∑ z, star (f a) *
        ((targetMass y : ℂ) * star (B d y a) * H d y z * B d z b) * g b := by
    calc
      _ = star (f a) * ((mass a : ℂ) * K a b) * g b := by ring
      _ = _ := by rw [hentry]; simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [he, finiteLinearMap_form_entry]
  calc
    (∑ a, ∑ b, ∑ d, ∑ y, ∑ z, star (f a) *
        ((targetMass y : ℂ) * star (B d y a) * H d y z * B d z b) * g b) =
        ∑ a, ∑ d, ∑ y, ∑ z, ∑ b, star (f a) *
          ((targetMass y : ℂ) * star (B d y a) * H d y z * B d z b) * g b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]

theorem normBound_matrixSandwich {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
    (mass : α → ℝ) (targetMass : β → ℝ) (K : α → α → ℂ)
    (H : δ → β → β → ℂ) (B : δ → β → α → ℂ) (C S : ℝ)
    (hm : ∀ y, 0 ≤ targetMass y) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hH : ∀ d, NormBound targetMass (H d) C)
    (hB : ∀ f, (∑ d, ∑ y, targetMass y * ‖finiteLinearMap (B d) f y‖ ^ 2) ≤
      S * ∑ a, mass a * ‖f a‖ ^ 2)
    (hentry : ∀ a b, (mass a : ℂ) * K a b =
      ∑ d, ∑ y, ∑ z, (targetMass y : ℂ) * star (B d y a) * H d y z * B d z b) :
    NormBound mass K (C * S) := by
  exact normBound_conditioned_form mass targetMass K H
    (fun d => finiteLinearMap (B d)) C S hm hC hS hH hB
    (matrixSandwich_form mass targetMass K H B hentry)


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.FibreSandwich
section
/-! Sparse coefficients for conditioning a finite fibre at each residue state. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

def fibreCoefficient {X Y D : Type*} (s : Y → Finset X) (p : X → D) (c : Y → ℂ)
    (d : D) (y : Y) (a : X × Y) : ℂ :=
  if y = a.2 ∧ a.1 ∈ s a.2 ∧ p a.1 = d then c a.2 else 0

theorem finiteLinearMap_fibre {X Y D : Type*} [Fintype X] [Fintype Y]
    (s : Y → Finset X) (p : X → D) (c : Y → ℂ) (d : D) (f : X × Y → ℂ) (y : Y) :
    finiteLinearMap (fibreCoefficient s p c d) f y =
      c y * ∑ x ∈ (s y).filter (fun x => p x = d), f (x, y) := by
  classical
  simp only [finiteLinearMap, Fintype.sum_prod_type, fibreCoefficient]
  simp [ite_and, mul_ite, ite_mul, Finset.sum_ite_mem, Finset.mul_sum, Finset.sum_filter]

theorem fibre_entry_sum {X Y D : Type*} [Fintype Y] [Fintype D]
    (s : Y → Finset X) (p : X → D) (c : Y → ℂ) (mass : Y → ℝ)
    (H : D → Y → Y → ℂ) (a b : X × Y) :
    (∑ d : D, ∑ y : Y, ∑ z : Y,
      (mass y : ℂ) * star (fibreCoefficient s p c d y a) * H d y z *
        fibreCoefficient s p c d z b) =
      if a.1 ∈ s a.2 ∧ b.1 ∈ s b.2 ∧ p a.1 = p b.1 then
        (mass a.2 : ℂ) * star (c a.2) * H (p a.1) a.2 b.2 * c b.2 else 0 := by
  classical
  rcases a with ⟨x, y⟩
  rcases b with ⟨w, z⟩
  simp only [fibreCoefficient]
  by_cases hx : x ∈ s y <;> by_cases hw : w ∈ s z <;> by_cases hp : p x = p w
  all_goals simp [hx, hw, hp, apply_ite, ite_and, mul_ite, ite_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_assoc]

def fibreMass {X Y : Type*} (s : Y → Finset X) (m : ℝ) (mass : Y → ℝ) (a : X × Y) : ℝ :=
  if a.1 ∈ s a.2 then m * mass a.2 else 0

theorem fibreMass_entry {X Y D : Type*} [Fintype Y] [Fintype D]
    (s : Y → Finset X) (p : X → D) (c : Y → ℂ) (m : ℝ) (mass : Y → ℝ)
    (K : (X × Y) → (X × Y) → ℂ) (H : D → Y → Y → ℂ)
    (hentry : ∀ a b, (m : ℂ) * K a b =
      if a.1 ∈ s a.2 ∧ b.1 ∈ s b.2 ∧ p a.1 = p b.1 then
        star (c a.2) * c b.2 * H (p a.1) a.2 b.2 else 0)
    (a b : X × Y) :
    (fibreMass s m mass a : ℂ) * K a b =
      ∑ d, ∑ y, ∑ z, (mass y : ℂ) * star (fibreCoefficient s p c d y a) *
        H d y z * fibreCoefficient s p c d z b := by
  classical
  rw [fibre_entry_sum]
  by_cases ha : a.1 ∈ s a.2
  · simp only [fibreMass, if_pos ha, Complex.ofReal_mul]
    calc
      _ = (mass a.2 : ℂ) * ((m : ℂ) * K a b) := by ring
      _ = _ := by
        rw [hentry]
        by_cases h : a.1 ∈ s a.2 ∧ b.1 ∈ s b.2 ∧ p a.1 = p b.1
        · simp only [if_pos h]
          ring
        · simp only [if_neg h, mul_zero]
  · simp [fibreMass, ha]

theorem fibreMass_energy {X Y : Type*} [Fintype X] [Fintype Y]
    (s : Y → Finset X) (m : ℝ) (mass : Y → ℝ) (f : X × Y → ℂ) :
    (∑ a : X × Y, fibreMass s m mass a * ‖f a‖ ^ 2) =
      ∑ y : Y, mass y * (m * ∑ x ∈ s y, ‖f (x, y)‖ ^ 2) := by
  classical
  simp only [Fintype.sum_prod_type, fibreMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem fibre_energy_bound {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]
    (s : Y → Finset X) (p : X → D) (c : Y → ℂ) (m S : ℝ) (mass : Y → ℝ)
    (hm : ∀ y, 0 ≤ mass y)
    (hper : ∀ y (f : X → ℂ),
      (∑ d : D, ‖c y * ∑ x ∈ (s y).filter (fun x => p x = d), f x‖ ^ 2) ≤
        S * (m * ∑ x ∈ s y, ‖f x‖ ^ 2)) (f : X × Y → ℂ) :
    (∑ d : D, ∑ y : Y, mass y * ‖finiteLinearMap (fibreCoefficient s p c d) f y‖ ^ 2) ≤
      S * ∑ a : X × Y, fibreMass s m mass a * ‖f a‖ ^ 2 := by
  classical
  rw [fibreMass_energy, Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  simp only [finiteLinearMap_fibre]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hper y (fun x => f (x, y))) (hm y)).trans_eq (by ring)

theorem normBound_fibreSandwich {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]
    (s : Y → Finset X) (p : X → D) (c : Y → ℂ) (m : ℝ) (mass : Y → ℝ)
    (K : (X × Y) → (X × Y) → ℂ) (H : D → Y → Y → ℂ) (C S : ℝ)
    (hm : ∀ y, 0 ≤ mass y) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hH : ∀ d, NormBound mass (H d) C)
    (hper : ∀ y (f : X → ℂ),
      (∑ d : D, ‖c y * ∑ x ∈ (s y).filter (fun x => p x = d), f x‖ ^ 2) ≤
        S * (m * ∑ x ∈ s y, ‖f x‖ ^ 2))
    (hentry : ∀ a b, (m : ℂ) * K a b =
      if a.1 ∈ s a.2 ∧ b.1 ∈ s b.2 ∧ p a.1 = p b.1 then
        star (c a.2) * c b.2 * H (p a.1) a.2 b.2 else 0) :
    NormBound (fibreMass s m mass) K (C * S) := by
  apply normBound_matrixSandwich _ mass K H (fibreCoefficient s p c) C S hm hC hS hH
  · exact fibre_energy_bound s p c m S mass hm hper
  · exact fibreMass_entry s p c m mass K H hentry


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.PhysicalConditioning
section
/-! The physical conditioning map, in the original small mark measure. -/

noncomputable section
open scoped BigOperators
attribute [local instance 10000] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

local instance (priority := 11000) physicalBoolEqDecidable (b c : Bool) : Decidable (b = c) :=
  instDecidableEqBool b c

local instance physicalLabelsDecidableEq (P : PrimeGroups) (M : ℕ) :
    DecidableEq (SmallLabels P M) := Classical.decEq _

theorem physicalSmallCoefficient_norm_sq (F : FixedData) (P : PrimeGroups) (J : ℕ)
    (y : P.SmallResidues) (z : ℂ) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    ‖physicalSmallCoefficient F P J y * z‖ ^ 2 =
      smallMarkMass P (J + F.ell) * ‖smallArrayCoefficient F P J y * z‖ ^ 2 := by
  have hm : 0 ≤ smallMarkMass P (J + F.ell) :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g) _)
  rw [physicalSmallCoefficient, mul_assoc, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hm]

theorem physical_conditioning_log_gain (F : FixedData) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J : ℕ) (y : P.SmallResidues) (f : SmallLabels P (J + F.ell) → ℂ),
        (∑ d : SmallLabels P J,
          ‖physicalSmallCoefficient F P J y *
            ∑ a ∈ (smallArrayStates P (J + F.ell) y).filter
              (fun a => smallArrayPrefix J F.ell a = d), f a‖ ^ 2) ≤
          (L x) ^ Cs * (smallMarkMass P (J + F.ell) *
            ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2) := by
  obtain ⟨Cs, hbound⟩ := small_array_conditioning_log_gain F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J y f
  have hV (g : P.SmallGroup) : 0 ≤ P.V g.val :=
    (F.vMin_pos.trans_le ((hP.2.2.2.2.1 g.val).1)).le
  have hm : 0 ≤ smallMarkMass P (J + F.ell) :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g) _)
  simp only [physicalSmallCoefficient_norm_sq F P J y _ hV]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (hbound x P hP hL J y f) hm
  calc
    _ ≤ smallMarkMass P (J + F.ell) *
        ((L x) ^ Cs * ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2) := h
    _ = _ := by ring


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.RawNormAssembly
section
/-! Assemble the literal raw clean norm from its conditioned family. -/

noncomputable section
open scoped BigOperators
attribute [local instance 10000] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

local instance (priority := 11000) assemblyBoolEqDecidable (b c : Bool) : Decidable (b = c) :=
  instDecidableEqBool b c

local instance assemblyLabelsDecidableEq (P : PrimeGroups) (M : ℕ) :
    DecidableEq (SmallLabels P M) := Classical.decEq _

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

abbrev BetweenState (P : PrimeGroups) (M B : ℕ) := P.BigLabels M × CutPendingState P B

abbrev CoordinateState (P : PrimeGroups) (M B : ℕ) := SmallLabels P M × BetweenState P M B

def betweenMass (F : FixedData) (n : ℕ) {M B : ℕ} (a : BetweenState P M B) : ℝ :=
  tiltedIdealMass F n a.1 * pendingMass F n a.2.val

def coordinateMass (F : FixedData) (J n B : ℕ) (a : CoordinateState P (J + F.ell) B) : ℝ :=
  fibreMass (fun y => smallArrayStates P (J + F.ell) y.2.val.1)
    (smallMarkMass P (J + F.ell)) (betweenMass F n) a

def coordinateRawKernel (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) {B : ℕ}
    (a b : CoordinateState P (J + F.ell) B) : ℂ :=
  rawCleanKernel A n theta forward
    (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
    (b.2.2.val.1, joinLabels b.1 b.2.1, b.2.2.val.2)

def cutoffConditionedKernel (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) {B : ℕ}
    (d : SmallLabels P J) (a b : BetweenState P (J + F.ell) B) : ℂ :=
  conditionedKernel A n theta forward d (a.1, a.2.val) (b.1, b.2.val)

theorem coordinateMass_eq_memoryMass (F : FixedData) (J n B : ℕ)
    (a : CoordinateState P (J + F.ell) B) :
    coordinateMass F J n B a =
      P.memoryMass F J n ((cutoffStateCoordinates P (J + F.ell) B).symm a).val := by
  change coordinateMass F J n B a =
    P.memoryMass F J n (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
  rw [memoryMass_coordinates]
  unfold coordinateMass fibreMass betweenMass
  split_ifs <;> ring

theorem clean_norm_from_entry (F : FixedData) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J n B : ℕ) [Fintype (CutPendingState P B)]
        (K : CoordinateState P (J + F.ell) B → CoordinateState P (J + F.ell) B → ℂ)
        (H : SmallLabels P J → BetweenState P (J + F.ell) B → BetweenState P (J + F.ell) B → ℂ)
        (C : ℝ), 0 ≤ C →
        (∀ a : BetweenState P (J + F.ell) B, 0 ≤ betweenMass F n a) →
        (∀ d : SmallLabels P J, NormBound (betweenMass F n (B := B)) (H d) C) →
        (∀ a b, (smallMarkMass P (J + F.ell) : ℂ) * K a b =
          if a.1 ∈ smallArrayStates P (J + F.ell) a.2.2.val.1 ∧
            b.1 ∈ smallArrayStates P (J + F.ell) b.2.2.val.1 ∧
            smallArrayPrefix J F.ell a.1 = smallArrayPrefix J F.ell b.1 then
              star (physicalSmallCoefficient F P J a.2.2.val.1) *
                physicalSmallCoefficient F P J b.2.2.val.1 *
                H (smallArrayPrefix J F.ell a.1) a.2 b.2 else 0) →
        NormBound (coordinateMass F J n B) K (C * (L x) ^ Cs) := by
  obtain ⟨Cs, hmap⟩ := physical_conditioning_log_gain F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J n B _ K H C hC hm hH hentry
  apply normBound_fibreSandwich
    (fun y : BetweenState P (J + F.ell) B => smallArrayStates P (J + F.ell) y.2.val.1)
    (smallArrayPrefix J F.ell)
    (fun y : BetweenState P (J + F.ell) B => physicalSmallCoefficient F P J y.2.val.1)
    (smallMarkMass P (J + F.ell)) (betweenMass F n (B := B)) K H
    C ((L x) ^ Cs) hm hC (Real.rpow_nonneg hL.le _) hH
  · intro y f
    exact hmap x P hP hL J y.2.val.1 f
  · intro a b
    have h := hentry a b
    by_cases hs : a.1 ∈ smallArrayStates P (J + F.ell) a.2.2.val.1 ∧
        b.1 ∈ smallArrayStates P (J + F.ell) b.2.2.val.1 ∧
        smallArrayPrefix J F.ell a.1 = smallArrayPrefix J F.ell b.1
    · simpa only [if_pos hs] using h
    · simpa only [if_neg hs] using h

theorem raw_clean_norm_from_conditioned (F : FixedData) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J m n B : ℕ) [Fintype (CutPendingState P B)]
        (A : Model F P J m) (theta : ℝ) (forward : Bool) (C : ℝ), 0 ≤ C →
        (∀ a : BetweenState P (J + F.ell) B, 0 ≤ betweenMass F n a) →
        (∀ d : SmallLabels P J,
          NormBound (betweenMass F n (B := B)) (cutoffConditionedKernel A n theta forward (B := B) d) C) →
        NormBound (coordinateMass F J n B) (coordinateRawKernel A n theta forward (B := B)) (C * (L x) ^ Cs) := by
  obtain ⟨Cs, hmap⟩ := physical_conditioning_log_gain F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J m n B _ A theta forward C hC hm hH
  have hV (g : P.SmallGroup) : 0 < P.V g.val :=
    F.vMin_pos.trans_le ((hP.2.2.2.2.1 g.val).1)
  apply normBound_fibreSandwich
    (fun y : BetweenState P (J + F.ell) B => smallArrayStates P (J + F.ell) y.2.val.1)
    (smallArrayPrefix J F.ell)
    (fun y : BetweenState P (J + F.ell) B => physicalSmallCoefficient F P J y.2.val.1)
    (smallMarkMass P (J + F.ell)) (betweenMass F n (B := B))
    (coordinateRawKernel A n theta forward (B := B)) (cutoffConditionedKernel A n theta forward (B := B))
    C ((L x) ^ Cs) hm hC (Real.rpow_nonneg hL.le _) hH
  · intro y f
    exact hmap x P hP hL J y.2.val.1 f
  · intro a b
    have h := rawCleanKernel_coordinates A n theta forward a.1 b.1 a.2.1 b.2.1
      a.2.2.val b.2.2.val hV
    by_cases hs : smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val
    · rw [if_pos hs] at h
      simp only [smallCleanGate] at hs
      rw [if_pos hs]
      exact h
    · rw [if_neg hs] at h
      simp only [smallCleanGate] at hs
      rw [if_neg hs]
      exact h


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.BigAverage
section
/-! Big symmetrization remains inside the exact conditioned family. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def permuteBetween {M B : ℕ} (p : P.BigPermutations M) (a : BetweenState P M B) :
    BetweenState P M B := (P.actBig p a.1, a.2)

def permuteCoordinateBig {M B : ℕ} (p : P.BigPermutations M) (a : CoordinateState P M B) :
    CoordinateState P M B := (a.1, permuteBetween p a.2)

def bigAveragedRawKernel (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) {B : ℕ}
    (a b : CoordinateState P (J + F.ell) B) : ℂ :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      coordinateRawKernel A n theta forward (permuteCoordinateBig p a) (permuteCoordinateBig q b)

def bigAveragedConditionedKernel (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) {B : ℕ}
    (d : SmallLabels P J) (a b : BetweenState P (J + F.ell) B) : ℂ :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      cutoffConditionedKernel A n theta forward d (permuteBetween p a) (permuteBetween q b)

theorem bigAveragedRawKernel_entry (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    {B : ℕ} (a b : CoordinateState P (J + F.ell) B)
    (hV : ∀ g : P.SmallGroup, 0 < P.V g.val) :
    (smallMarkMass P (J + F.ell) : ℂ) * bigAveragedRawKernel A n theta forward a b =
      if smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val then
        star (physicalSmallCoefficient F P J a.2.2.val.1) *
          physicalSmallCoefficient F P J b.2.2.val.1 *
          bigAveragedConditionedKernel A n theta forward (smallArrayPrefix J F.ell a.1) a.2 b.2
      else 0 := by
  have he (p q : P.BigPermutations (J + F.ell)) :
      (smallMarkMass P (J + F.ell) : ℂ) *
        coordinateRawKernel A n theta forward (permuteCoordinateBig p a) (permuteCoordinateBig q b) =
      if smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val then
        star (physicalSmallCoefficient F P J a.2.2.val.1) *
          physicalSmallCoefficient F P J b.2.2.val.1 *
          cutoffConditionedKernel A n theta forward (smallArrayPrefix J F.ell a.1)
            (permuteBetween p a.2) (permuteBetween q b.2) else 0 := by
    exact rawCleanKernel_coordinates A n theta forward a.1 b.1
      (P.actBig p a.2.1) (P.actBig q b.2.1) a.2.2.val b.2.2.val hV
  unfold bigAveragedRawKernel bigAveragedConditionedKernel
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [Finset.mul_sum, he]
  by_cases hs : smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val
  · simp only [if_pos hs]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  · simp only [if_neg hs, Finset.sum_const_zero, mul_zero]


theorem big_averaged_clean_norm (F : FixedData) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J m n B : ℕ) [Fintype (CutPendingState P B)]
        (A : Model F P J m) (theta : ℝ) (forward : Bool) (C : ℝ), 0 ≤ C →
        (∀ a : BetweenState P (J + F.ell) B, 0 ≤ betweenMass F n a) →
        (∀ d : SmallLabels P J, NormBound (betweenMass F n (B := B))
          (bigAveragedConditionedKernel A n theta forward (B := B) d) C) →
        NormBound (coordinateMass F J n B)
          (bigAveragedRawKernel A n theta forward (B := B)) (C * (L x) ^ Cs) := by
  obtain ⟨Cs, hentryNorm⟩ := clean_norm_from_entry F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J m n B _ A theta forward C hC hm hH
  apply hentryNorm x P hP hL J n B
    (bigAveragedRawKernel A n theta forward (B := B))
    (bigAveragedConditionedKernel A n theta forward (B := B)) C hC hm hH
  intro a b
  have hV (g : P.SmallGroup) : 0 < P.V g.val := F.vMin_pos.trans_le ((hP.2.2.2.2.1 g.val).1)
  have h := bigAveragedRawKernel_entry A n theta forward a b hV
  by_cases hs : smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val
  · rw [if_pos hs] at h
    simp only [smallCleanGate] at hs
    simpa only [if_pos hs] using h
  · rw [if_neg hs] at h
    simp only [smallCleanGate] at hs
    simpa only [if_neg hs] using h


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Symmetry
section
/-! Endpoint reindexing and finite convex averaging for the clean symmetrizations. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem normBound_relabel {α : Type*} (mass : α → ℝ)
    (K : α → α → ℂ) (C : ℝ) (hK : NormBound mass K C) (e d : α ≃ α)
    (he : ∀ a, mass (e a) = mass a) (hd : ∀ a, mass (d a) = mass a) :
    NormBound mass (fun a b => K (e a) (d b)) C := by
  classical
  intro s t f g
  have h := hK (s.map e.toEmbedding) (t.map d.toEmbedding)
    (fun a => f (e.symm a)) (fun b => g (d.symm b))
  simpa only [Finset.sum_map, Equiv.toEmbedding_apply,
    e.symm_apply_apply, d.symm_apply_apply, he, hd] using h

theorem normBound_convex_sum {α β : Type*} [Fintype β]
    (mass : α → ℝ) (K : β → α → α → ℂ) (w : β → ℝ) (C : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hK : ∀ j, NormBound mass (K j) C) :
    NormBound mass (fun a b => ∑ j, (w j : ℂ) * K j a b) C := by
  intro s t f g
  have hform : (∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) *
      (∑ j, (w j : ℂ) * K j a b) * g b) =
      ∑ j, (w j : ℂ) * ∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * K j a b * g b := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hform]
  calc
    _ ≤ ∑ j, ‖(w j : ℂ) * ∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * K j a b * g b‖ := norm_sum_le _ _
    _ = ∑ j, w j * ‖∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * K j a b * g b‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
    _ ≤ ∑ j, w j * (C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hK j s t f g) (hw j)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.ActiveSymmetry
section
/-! Active-list permutations preserve the literal memory measure. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups}

def activePermutationEquiv {M : ℕ} (π : P.Permutations M) :
    P.MemoryState M ≃ P.MemoryState M where
  toFun := permuteActive π
  invFun := permuteActive (fun g => (π g).symm)
  left_inv := by
    intro s
    rcases s with ⟨y, a, z⟩
    have h : P.act (fun g => (π g).symm) (P.act π a) = a := by
      funext g i
      change a g (π g ((π g).symm i)) = a g i
      rw [Equiv.apply_symm_apply]
    change (y, P.act (fun g => (π g).symm) (P.act π a), z) = (y, a, z)
    rw [h]
  right_inv := by
    intro s
    rcases s with ⟨y, a, z⟩
    have h : P.act π (P.act (fun g => (π g).symm) a) = a := by
      funext g i
      change a g ((π g).symm (π g i)) = a g i
      rw [Equiv.symm_apply_apply]
    change (y, P.act π (P.act (fun g => (π g).symm) a), z) = (y, a, z)
    rw [h]

theorem smallPhysical_act {M : ℕ} (π : P.Permutations M)
    (y : P.SmallResidues) (a : P.Labels M) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  constructor
  · intro h g
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hh : P.act π a g.val ((π g.val).symm i) =
          P.act π a g.val ((π g.val).symm j) := by
        simpa only [PrimeGroups.act, Equiv.apply_symm_apply] using hij
      have hi := congrArg (π g.val) ((h g).1 hh)
      simpa only [Equiv.apply_symm_apply] using hi
    · intro i
      obtain ⟨j, rfl⟩ := (π g.val).surjective i
      exact (h g).2 j
  · intro h g
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact (π g.val).injective ((h g).1 hij)
    · intro i
      exact (h g).2 (π g.val i)

theorem memoryMass_permuteActive (F : FixedData) (J n : ℕ)
    (π : P.Permutations (J + F.ell)) (s : P.MemoryState (J + F.ell)) :
    P.memoryMass F J n (permuteActive π s) = P.memoryMass F J n s := by
  classical
  have ha : (∏ g : P.BigGroup, ∏ i : Fin (J + F.ell),
      tiltedMu F P n g.val ((P.act π s.2.1) g.val i)) =
      ∏ g : P.BigGroup, ∏ i : Fin (J + F.ell), tiltedMu F P n g.val (s.2.1 g.val i) := by
    apply Finset.prod_congr rfl
    intro g _
    exact Equiv.prod_comp (π g.val) (fun i => tiltedMu F P n g.val (s.2.1 g.val i))
  simp only [PrimeGroups.memoryMass, permuteActive, smallPhysical_act, ha]

theorem normBound_active_symmetry {F : FixedData} {J n : ℕ} {C : ℝ}
    (K : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ)
    (hK : NormBound (P.memoryMass F J n) K C)
    (π τ : P.Permutations (J + F.ell)) :
    NormBound (P.memoryMass F J n)
      (fun s t => K (permuteActive π s) (permuteActive τ t)) C := by
  exact normBound_relabel _ K C hK (activePermutationEquiv π) (activePermutationEquiv τ)
    (memoryMass_permuteActive F J n π) (memoryMass_permuteActive F J n τ)


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.NormTransport
section
/-! Equivalence and cutoff-subtype transport for finite-support norms. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem normBound_equiv {alpha beta : Type*} (mass : alpha → ℝ)
    (K : alpha → alpha → ℂ) (C : ℝ) (e : beta ≃ alpha) (hK : NormBound mass K C) :
    NormBound (fun b => mass (e b)) (fun a b => K (e a) (e b)) C := by
  classical
  intro s t f g
  have h := hK (s.map e.toEmbedding) (t.map e.toEmbedding)
    (fun a => f (e.symm a)) (fun b => g (e.symm b))
  simpa only [Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using h

theorem normBound_subtype_project {alpha : Type*} (mass : alpha → ℝ)
    (K : alpha → alpha → ℂ) (keep : alpha → Prop) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hK : NormBound (fun a : {a // keep a} => mass a.val) (fun a b => K a.val b.val) C) :
    NormBound mass (projectKernel keep K) C := by
  classical
  intro s t f g
  have h := hK (s.subtype keep) (t.subtype keep) (fun a => f a.val) (fun b => g b.val)
  rw [Finset.sum_subtype_eq_sum_filter (fun a => mass a * ‖f a‖ ^ 2),
    Finset.sum_subtype_eq_sum_filter (fun b => mass b * ‖g b‖ ^ 2)] at h
  have hform : (∑ a ∈ s.subtype keep, ∑ b ∈ t.subtype keep,
      (mass a.val : ℂ) * star (f a.val) * K a.val b.val * g b.val) =
      ∑ a ∈ s.filter keep, ∑ b ∈ t.filter keep,
        (mass a : ℂ) * star (f a) * K a b * g b := by
    have hi (a : alpha) : (∑ b ∈ t.subtype keep,
        (mass a : ℂ) * star (f a) * K a b.val * g b.val) =
        ∑ b ∈ t.filter keep, (mass a : ℂ) * star (f a) * K a b * g b :=
      Finset.sum_subtype_eq_sum_filter (fun b => (mass a : ℂ) * star (f a) * K a b * g b)
    simp only [hi]
    exact Finset.sum_subtype_eq_sum_filter
      (fun a => ∑ b ∈ t.filter keep, (mass a : ℂ) * star (f a) * K a b * g b)
  rw [hform] at h
  have he : (∑ a ∈ s, ∑ b ∈ t,
      (mass a : ℂ) * star (f a) * projectKernel keep K a b * g b) =
      ∑ a ∈ s.filter keep, ∑ b ∈ t.filter keep,
        (mass a : ℂ) * star (f a) * K a b * g b := by
    simp only [Finset.sum_filter, projectKernel]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : keep a
    · simp only [if_pos ha, true_and]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : keep b <;> simp [ha, hb]
    · simp [ha]
  rw [he]
  have hs : (∑ a ∈ s.filter keep, mass a * ‖f a‖ ^ 2) ≤ ∑ a ∈ s, mass a * ‖f a‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => mul_nonneg (hm a) (sq_nonneg _))
  have ht : (∑ b ∈ t.filter keep, mass b * ‖g b‖ ^ 2) ≤ ∑ b ∈ t, mass b * ‖g b‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun b _ _ => mul_nonneg (hm b) (sq_nonneg _))
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hC)
    (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _)
    (mul_nonneg hC (Real.sqrt_nonneg _)))


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.SmallAverage
section
/-! Recover the full clean endpoint symmetrization after small conditioning. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def actSmall {M : ℕ} (p : SmallPermutations P M) (a : SmallLabels P M) : SmallLabels P M :=
  fun g i => a g (p g i)

theorem act_joinPermutations {M : ℕ} (p : SmallPermutations P M) (q : P.BigPermutations M)
    (a : SmallLabels P M) (b : P.BigLabels M) :
    P.act (joinPermutations p q) (joinLabels a b) = joinLabels (actSmall p a) (P.actBig q b) := by
  funext g i
  unfold PrimeGroups.act joinPermutations joinLabels actSmall PrimeGroups.actBig
  split_ifs <;> rfl

def smallCoordinatePermEquiv {M B : ℕ} (p : SmallPermutations P M) :
    CoordinateState P M B ≃ CoordinateState P M B where
  toFun a := (actSmall p a.1, a.2)
  invFun a := (actSmall (fun g => (p g).symm) a.1, a.2)
  left_inv := by
    intro a
    apply Prod.ext
    · funext g i; simp [actSmall]
    · rfl
  right_inv := by
    intro a
    apply Prod.ext
    · funext g i; simp [actSmall]
    · rfl

theorem smallArrayStates_actSmall {M : ℕ} (p : SmallPermutations P M)
    (y : P.SmallResidues) (a : SmallLabels P M) (b : P.BigLabels M) :
    actSmall p a ∈ smallArrayStates P M y ↔ a ∈ smallArrayStates P M y := by
  have h := smallPhysical_act (joinPermutations p (fun _ => Equiv.refl _)) y (joinLabels a b)
  rw [act_joinPermutations] at h
  simpa only [smallPhysical_join] using h

theorem coordinateMass_actSmall (F : FixedData) (J n B : ℕ)
    (p : SmallPermutations P (J + F.ell)) (a : CoordinateState P (J + F.ell) B) :
    coordinateMass F J n B (smallCoordinatePermEquiv p a) = coordinateMass F J n B a := by
  rw [coordinateMass_eq_memoryMass, coordinateMass_eq_memoryMass]
  change P.memoryMass F J n (a.2.2.val.1, joinLabels (actSmall p a.1) a.2.1, a.2.2.val.2) =
    P.memoryMass F J n (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
  have h := memoryMass_permuteActive F J n
    (joinPermutations p (fun _ => Equiv.refl _))
    (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
  simp only [permuteActive, act_joinPermutations] at h
  exact h

def averageSmallCoordinateKernel {M B : ℕ}
    (K : CoordinateState P M B → CoordinateState P M B → ℂ) (a b : CoordinateState P M B) : ℂ :=
  smallSymmetryFactor P M * ∑ p : SmallPermutations P M, ∑ q : SmallPermutations P M,
    K (smallCoordinatePermEquiv p a) (smallCoordinatePermEquiv q b)

theorem normBound_averageSmallCoordinateKernel (F : FixedData) (J n B : ℕ)
    (K : CoordinateState P (J + F.ell) B → CoordinateState P (J + F.ell) B → ℂ)
    (C : ℝ) (hK : NormBound (coordinateMass F J n B) K C) :
    NormBound (coordinateMass F J n B) (averageSmallCoordinateKernel K) C := by
  let T := SmallPermutations P (J + F.ell) × SmallPermutations P (J + F.ell)
  let w : T → ℝ := fun _ => (Fintype.card T : ℝ)⁻¹
  have hn : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∀ t, 0 ≤ w t := fun _ => inv_nonneg.mpr hn.le
  have hw1 : (∑ t : T, w t) = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hrel (t : T) : NormBound (coordinateMass F J n B)
      (fun a b => K (smallCoordinatePermEquiv t.1 a) (smallCoordinatePermEquiv t.2 b)) C :=
    normBound_relabel _ K C hK (smallCoordinatePermEquiv t.1) (smallCoordinatePermEquiv t.2)
      (coordinateMass_actSmall F J n B t.1) (coordinateMass_actSmall F J n B t.2)
  have h := normBound_convex_sum (coordinateMass F J n B)
    (fun t : T => fun a b => K (smallCoordinatePermEquiv t.1 a) (smallCoordinatePermEquiv t.2 b))
    w C hw hw1 hrel
  have he : (fun a b => ∑ t : T, (w t : ℂ) *
      K (smallCoordinatePermEquiv t.1 a) (smallCoordinatePermEquiv t.2 b)) =
      averageSmallCoordinateKernel K := by
    funext a b
    simp only [w, T, Fintype.card_prod, Nat.cast_mul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_natCast, Fintype.sum_prod_type,
      averageSmallCoordinateKernel, smallSymmetryFactor, pow_two, Finset.mul_sum]
  rw [he] at h
  exact h

theorem averageSmallCoordinateKernel_clean (A : Model F P J m) (n : ℕ) (theta : ℝ) (i : Fin n)
    {B : ℕ} (a b : CoordinateState P (J + F.ell) B) :
    averageSmallCoordinateKernel (bigAveragedRawKernel A n theta (edgeForward i) (B := B)) a b =
      cleanEdgeKernel A n 1 theta i ((cutoffStateCoordinates P (J + F.ell) B).symm a).val
        ((cutoffStateCoordinates P (J + F.ell) B).symm b).val := by
  change _ = cleanEdgeKernel A n 1 theta i
    (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
    (b.2.2.val.1, joinLabels b.1 b.2.1, b.2.2.val.2)
  rw [cleanEdgeKernel_one, edgeSymmetryFactor_split]
  simp_rw [sum_permutations_split]
  have he (p q : SmallPermutations P (J + F.ell)) (r s : P.BigPermutations (J + F.ell)) :
      rawCleanKernel A n theta (edgeForward i)
        (permuteActive (joinPermutations p r) (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2))
        (permuteActive (joinPermutations q s) (b.2.2.val.1, joinLabels b.1 b.2.1, b.2.2.val.2)) =
      coordinateRawKernel A n theta (edgeForward i)
        (permuteCoordinateBig r (smallCoordinatePermEquiv p a))
        (permuteCoordinateBig s (smallCoordinatePermEquiv q b)) := by
    simp only [permuteActive, act_joinPermutations]
    rfl
  simp only [he, averageSmallCoordinateKernel, bigAveragedRawKernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.ControlledKernel
section
/-! Kernel formulation of the finite weighted action norm bridge. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

def controlledKernel {α G V : Type*} [Fintype G]
    (H : α → α → G → ℂ) (act : G → V ≃ V) (a b : α × V) : ℂ :=
  ∑ r : G, if act r a.2 = b.2 then H a.1 b.1 r else 0

theorem controlledKernel_row {α G V : Type*} [Fintype α] [Fintype G] [Fintype V]
    (H : α → α → G → ℂ) (act : G → V ≃ V) (g : α × V → ℂ) (a : α × V) :
    (∑ b : α × V, controlledKernel H act a b * g b) =
      ∑ b : α, ∑ r : G, H a.1 b r * g (b, act r a.2) := by
  classical
  simp only [Fintype.sum_prod_type, controlledKernel, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem controlledKernel_form {α G V : Type*} [Fintype α] [Fintype G] [Fintype V]
    (mass : α → ℝ) (weight : V → ℝ) (H : α → α → G → ℂ) (act : G → V ≃ V)
    (f g : α × V → ℂ) :
    (∑ a : α × V, ∑ b : α × V,
      (mass a.1 * weight a.2 : ℝ) * star (f a) * controlledKernel H act a b * g b) =
      ∑ a : α, ∑ b : α, ∑ r : G, ∑ v : V,
        (weight v : ℂ) * ((mass a : ℂ) * star (f (a, v)) * H a b r * g (b, act r v)) := by
  have he (a : α × V) :
      (∑ b : α × V, (mass a.1 * weight a.2 : ℝ) * star (f a) * controlledKernel H act a b * g b) =
      (mass a.1 * weight a.2 : ℝ) * star (f a) *
        ∑ b : α, ∑ r : G, H a.1 b r * g (b, act r a.2) := by
    rw [← controlledKernel_row H act g a]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [he, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro v _
  simp only [Complex.ofReal_mul]
  ring

theorem normBound_controlledKernel {α G V : Type*} [Fintype α] [AddCommGroup G]
    [Fintype G] [Fintype V] (mass : α → ℝ) (weight : V → ℝ)
    (act : G → V ≃ V) (hw : ∀ r v, weight (act r v) = weight v)
    (hact : ∀ r d v, act (r + d) v = act d (act r v))
    (H : α → α → G → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw0 : ∀ v, 0 ≤ weight v) (hC : 0 ≤ C)
    (hH : ∀ psi : AddChar G ℂ, NormBound mass (fourierFibre H psi) C) :
    NormBound (fun a : α × V => mass a.1 * weight a.2) (controlledKernel H act) C := by
  apply (normBound_iff_univ _ _ _).mpr
  intro f g
  rw [controlledKernel_form]
  exact controlled_translation_form_bound mass weight act hw hact H C hm hw0 hC hH f g


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.CycleDisplacement
section
/-! The big dilation exponent gives a natural power of one fixed cyclic translation. -/

noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

abbrev PendingCycle (P : PrimeGroups) (B : ℕ) :=
  TranslationCycle (pendingTranslationEquiv (P := P) B 1)

def dilationCycleStep (A : Model F P J m) (B : ℕ) (forward : Bool)
    (d : SmallLabels P J) : PendingCycle P B :=
  ((if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ)) •
    cycleStep (pendingTranslationEquiv (P := P) B 1)

def cycleDisplacement (A : Model F P J m) (B : ℕ) (ν : Pattern P J F.ell m)
    (forward : Bool) (d : SmallLabels P J) (a : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
    PendingCycle P B :=
  (ν.DBig a u) • dilationCycleStep A B forward d

theorem cycleDisplacement_act (A : Model F P J m) (B : ℕ) (ν : Pattern P J F.ell m)
    (forward : Bool) (d : SmallLabels P J) (a : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
    cycleAct (pendingTranslationEquiv (P := P) B 1)
      (cycleDisplacement A B ν forward d a u) = pendingTranslationEquiv B (bigStep A ν forward d a u) := by
  unfold cycleDisplacement dilationCycleStep
  rw [← natCast_zsmul, ← mul_zsmul]
  rw [cycleAct_step_zsmul]
  have he : (ν.DBig a u : ℤ) *
      ((if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ)) =
      bigStep A ν forward d a u := by unfold bigStep; ring
  rw [he]
  exact (pendingTranslationEquiv_zpow B (bigStep A ν forward d a u)).symm

theorem cycleDisplacement_character (A : Model F P J m) (B : ℕ)
    [Fintype (CutPendingState P B)] (forward : Bool) (d : SmallLabels P J)
    (psi : AddChar (PendingCycle P B) ℂ) :
    ∃ theta : ℝ, ∀ (ν : Pattern P J F.ell m) (a : P.BigLabels (J + F.ell)) (u : P.BigAux J),
      psi (cycleDisplacement A B ν forward d a u) = phase (theta * (ν.DBig a u : ℝ)) := by
  obtain ⟨theta, ht⟩ := character_nsmul_phase psi (dilationCycleStep A B forward d)
  exact ⟨theta, fun ν a u => ht (ν.DBig a u)⟩


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.TwistedKernel
section
/-! The regular cyclic lift of the literal conditioned kernel. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem ite_fintype_sum_zero {α : Type*} [Fintype α] (p : Prop) [Decidable p] (f : α → ℂ) :
    (if p then ∑ a, f a else 0) = ∑ a, if p then f a else 0 := by
  classical
  by_cases h : p <;> simp [h]

instance pendingCycleFintype (P : PrimeGroups) (B : ℕ) [Fintype (CutPendingState P B)] :
    Fintype (PendingCycle P B) := Fintype.ofFinite _

def regularCycleKernel (A : Model F P J m) (n B : ℕ) [Fintype (CutPendingState P B)]
    (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (a b : P.BigLabels (J + F.ell)) (r : PendingCycle P B) : ℂ :=
  ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u ∧
        r = cycleDisplacement A B (A.pattern v) forward d a u then
      bigCleanCoefficient A n theta forward (A.pattern v) d a b u else 0

theorem regularCycleKernel_fibre (A : Model F P J m) (n B : ℕ)
    [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (psi : AddChar (PendingCycle P B) ℂ) (a b : P.BigLabels (J + F.ell)) :
    fourierFibre (regularCycleKernel A n B theta forward d) psi a b =
      ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
        if (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u then
          bigCleanCoefficient A n theta forward (A.pattern v) d a b u *
            psi (cycleDisplacement A B (A.pattern v) forward d a u) else 0 := by
  classical
  simp only [fourierFibre, regularCycleKernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u
  · simp [h, and_assoc, ite_mul]
  · have hf (r : PendingCycle P B) :
        ¬ ((A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u ∧
          r = cycleDisplacement A B (A.pattern v) forward d a u) := by tauto
    simp only [if_neg h, if_neg (hf _), zero_mul, Finset.sum_const_zero]

theorem cutoffConditionedKernel_cycle (A : Model F P J m) (n B : ℕ)
    [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (a b : BetweenState P (J + F.ell) B) :
    cutoffConditionedKernel A n theta forward d a b =
      ∑ r : PendingCycle P B,
        if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
          regularCycleKernel A n B theta forward d a.1 b.1 r else 0 := by
  classical
  unfold cutoffConditionedKernel conditionedKernel conditionedPatternEntry
  simp only [regularCycleKernel]
  simp_rw [ite_fintype_sum_zero]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have he : cycleAct (pendingTranslationEquiv (P := P) B 1)
      (cycleDisplacement A B (A.pattern v) forward d a.1 u) a.2 = b.2 ↔
      b.2.val = translatePending (bigStep A (A.pattern v) forward d a.1 u) a.2.val := by
    rw [cycleDisplacement_act]
    change pendingTranslationEquiv B (bigStep A (A.pattern v) forward d a.1 u) a.2 = b.2 ↔ _
    rw [Subtype.ext_iff]
    exact eq_comm
  by_cases h : (A.pattern v).matchesBig a.1 b.1 ∧ bigBan (A.pattern v) a.1 b.1 u
  · simp only [bigCleanGate, h.1, h.2, true_and]
    symm
    rw [Finset.sum_eq_single (cycleDisplacement A B (A.pattern v) forward d a.1 u)]
    · simp only [if_pos rfl]
      by_cases ht : b.2.val = translatePending (bigStep A (A.pattern v) forward d a.1 u) a.2.val
      · simp only [if_pos ht, if_pos (he.mpr ht), ite_true]
      · simp only [if_neg ht, if_neg (fun hh => ht (he.mp hh)), ite_true]
    · intro r _ hr
      by_cases ha : cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2
      · simp only [if_pos ha, if_neg hr]
      · simp only [if_neg ha]
    · simp
  · have hf (r : PendingCycle P B) :
        ¬ ((A.pattern v).matchesBig a.1 b.1 ∧ bigBan (A.pattern v) a.1 b.1 u ∧
          r = cycleDisplacement A B (A.pattern v) forward d a.1 u) := by tauto
    have hg : ¬ bigCleanGate A (A.pattern v) forward d a.1 b.1 u a.2.val b.2.val := by
      unfold bigCleanGate
      tauto
    simp only [if_neg hg, if_neg (hf _), ite_self, Finset.sum_const_zero]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Baseline
section
/-! Positivity and a uniform density ratio for the tilted active laws. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem visitQ_pos (F : FixedData) (n : ℕ) (i : Fin (n + 1)) : 0 < visitQ F.q n i := by
  unfold visitQ
  split_ifs
  · exact Real.sqrt_pos.mpr F.q_pos
  · exact F.q_pos

theorem visitQ_lt_one (F : FixedData) (n : ℕ) (i : Fin (n + 1)) : visitQ F.q n i < 1 := by
  unfold visitQ
  split_ifs
  · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt F.q_pos.le F.q_lt
  · exact F.q_lt

theorem eta_nonneg (F : FixedData) (n : ℕ) (i : Fin (n + 1)) : 0 ≤ eta F n i :=
  sub_nonneg.mpr (visitQ_lt_one F n i).le

theorem eta_le_one (F : FixedData) (n : ℕ) (i : Fin (n + 1)) : eta F n i ≤ 1 :=
  sub_le_self 1 (visitQ_pos F n i).le

theorem eta_sum_bounds (F : FixedData) (n : ℕ) :
    0 ≤ (∑ i : Fin (n + 1), eta F n i) ∧
      (∑ i : Fin (n + 1), eta F n i) ≤ (n + 1 : ℕ) := by
  refine ⟨Finset.sum_nonneg (fun i _ => eta_nonneg F n i), ?_⟩
  calc
    _ ≤ ∑ _ : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum (fun i _ => eta_le_one F n i)
    _ = _ := by simp

theorem baselinePrime_bounds (F : FixedData) (n p : ℕ) (hp : 0 < p)
    (hn : 2 * (n + 1) ≤ p) :
    0 < baselinePrime F n p ∧ 1 ≤ (baselinePrime F n p)⁻¹ ∧
      (baselinePrime F n p)⁻¹ ≤ 1 + 2 * ((n + 1 : ℕ) : ℝ) / p := by
  obtain ⟨he0, he1⟩ := eta_sum_bounds F n
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have he2 : 2 * (∑ i : Fin (n + 1), eta F n i) ≤ (p : ℝ) := by
    have hnR : 2 * ((n + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hn
    linarith
  have h := tilted_density_bound (p : ℝ) (∑ i : Fin (n + 1), eta F n i) hpR he0 he2
  have heq : baselinePrime F n p = 1 - (∑ i : Fin (n + 1), eta F n i) / (p : ℝ) := by
    unfold baselinePrime
    simp only [div_eq_mul_inv, mul_comm]
  rw [heq]
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  simpa only [add_comm] using add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 2)) hpR.le) 1

theorem tiltedMu_eq_mu_mul (F : FixedData) (P : PrimeGroups) (n : ℕ)
    (g : P.Group) (p : P.Prime g) :
    tiltedMu F P n g p = P.mu g p * (baselinePrime F n p.val)⁻¹ := by
  unfold tiltedMu PrimeGroups.mu
  rw [mul_inv_rev]
  ring

theorem tiltedMu_density_bounds (F : FixedData) (P : PrimeGroups) (n : ℕ)
    (g : P.Group) (p : P.Prime g) (hn : 2 * (n + 1) ≤ p.val) :
    P.mu g p ≤ tiltedMu F P n g p ∧
      tiltedMu F P n g p ≤ P.mu g p * (1 + 2 * ((n + 1 : ℕ) : ℝ) / p.val) := by
  obtain ⟨_, h1, h2⟩ := baselinePrime_bounds F n p.val
    (P.prime g p.val p.property).pos hn
  rw [tiltedMu_eq_mu_mul]
  exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (mu_pos g p).le,
    mul_le_mul_of_nonneg_left h2 (mu_pos g p).le⟩


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.RefreshLaws
section
/-! Product laws with deterministic shared coordinates and fresh unshared coordinates. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

def productMass {I : Type*} [Fintype I] {α : I → Type*} (mu : ∀ i, α i → ℝ)
    (a : ∀ i, α i) : ℝ := ∏ i, mu i (a i)

def refreshMatches {I : Type*} {α : I → Type*} (shared : I → Prop) (a b : ∀ i, α i) : Prop :=
  ∀ i, shared i → a i = b i

def refreshMass {I : Type*} [Fintype I] {α : I → Type*} (shared : I → Prop)
    (mu : ∀ i, α i → ℝ) (b : ∀ i, α i) : ℝ :=
  ∏ i, if shared i then 1 else mu i (b i)

def refreshKernel {I : Type*} [Fintype I] {α : I → Type*} (shared : I → Prop)
    (mu : ∀ i, α i → ℝ) (a b : ∀ i, α i) : ℝ :=
  if refreshMatches shared a b then refreshMass shared mu b else 0

theorem refreshKernel_eq_prod {I : Type*} [Fintype I] {α : I → Type*}
    (shared : I → Prop) (mu : ∀ i, α i → ℝ) (a b : ∀ i, α i) :
    refreshKernel shared mu a b =
      ∏ i, if shared i then (if a i = b i then 1 else 0) else mu i (b i) := by
  classical
  by_cases h : refreshMatches shared a b
  · simp only [refreshKernel, if_pos h, refreshMass]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : shared i
    · simp only [if_pos hi, if_pos (h i hi)]
    · simp only [if_neg hi]
  · rw [refreshKernel, if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hs : shared i := by by_contra hh; exact hi (fun hp => False.elim (hh hp))
    have hab : a i ≠ b i := fun hh => hi (fun _ => hh)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [if_pos hs, if_neg hab]

theorem refreshKernel_row_sum {I : Type*} [Fintype I] [DecidableEq I] {α : I → Type*} [∀ i, Fintype (α i)]
    (shared : I → Prop) (mu : ∀ i, α i → ℝ) (hmu : ∀ i, (∑ x, mu i x) = 1)
    (a : ∀ i, α i) : (∑ b, refreshKernel shared mu a b) = 1 := by
  classical
  simp only [refreshKernel_eq_prod]
  rw [← Fintype.prod_sum (fun i x => if shared i then (if a i = x then 1 else 0) else mu i x)]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : shared i
  · simp [hi]
  · simp only [if_neg hi, hmu i]

theorem refreshMass_reversal {I : Type*} [Fintype I] {α : I → Type*}
    (shared : I → Prop) (mu : ∀ i, α i → ℝ) (a b : ∀ i, α i)
    (h : refreshMatches shared a b) :
    productMass mu a * refreshMass shared mu b = productMass mu b * refreshMass shared mu a := by
  simp only [productMass, refreshMass, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : shared i
  · simp only [if_pos hi, h i hi]
  · simp only [if_neg hi]
    ring

theorem refreshKernel_reversal {I : Type*} [Fintype I] {α : I → Type*}
    (shared : I → Prop) (mu : ∀ i, α i → ℝ) (a b : ∀ i, α i) :
    productMass mu a * refreshKernel shared mu a b =
      productMass mu b * refreshKernel shared mu b a := by
  classical
  have hs : refreshMatches shared a b ↔ refreshMatches shared b a := by
    unfold refreshMatches
    exact forall_congr' (fun _ => imp_congr_right (fun _ => eq_comm))
  by_cases h : refreshMatches shared a b
  · simp only [refreshKernel, if_pos h, if_pos (hs.mp h)]
    exact refreshMass_reversal shared mu a b h
  · simp only [refreshKernel, if_neg h, if_neg (fun hh => h (hs.mpr hh)), mul_zero]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.BigRefresh
section
/-! The product refresh laws in the literal big-label coordinates. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups} {J ell m : ℕ}

def flattenBigLabels (P : PrimeGroups) (M : ℕ) :
    P.BigLabels M ≃ ((z : P.BigGroup × Fin M) → P.Prime z.1.val) where
  toFun a z := a z.1 z.2
  invFun a g i := a (g, i)
  left_inv := by intro a; rfl
  right_inv := by intro a; funext z; cases z; rfl

def bigProductMass {M : ℕ} (mu : (g : P.BigGroup) → P.Prime g.val → ℝ)
    (a : P.BigLabels M) : ℝ := ∏ g : P.BigGroup, ∏ i : Fin M, mu g (a g i)

def bigFreshMass (ν : Pattern P J ell m) (mu : (g : P.BigGroup) → P.Prime g.val → ℝ)
    (a : P.BigLabels (J + ell)) : ℝ :=
  ∏ g : P.BigGroup, ∏ i : Fin (J + ell), if ν.shared g.val i then 1 else mu g (a g i)

theorem flat_productMass {M : ℕ} (mu : (g : P.BigGroup) → P.Prime g.val → ℝ)
    (a : P.BigLabels M) :
    productMass (fun z : P.BigGroup × Fin M => mu z.1) (flattenBigLabels P M a) =
      bigProductMass mu a := by
  simp only [productMass, bigProductMass, Fintype.prod_prod_type, flattenBigLabels]
  rfl

theorem flat_refreshMass (ν : Pattern P J ell m)
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (a : P.BigLabels (J + ell)) :
    refreshMass (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2)
      (fun z => mu z.1) (flattenBigLabels P (J + ell) a) = bigFreshMass ν mu a := by
  simp only [refreshMass, bigFreshMass, Fintype.prod_prod_type, flattenBigLabels]
  rfl

theorem flat_refreshMatches (ν : Pattern P J ell m) (a b : P.BigLabels (J + ell)) :
    refreshMatches (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2)
      (flattenBigLabels P (J + ell) a) (flattenBigLabels P (J + ell) b) ↔ ν.matchesBig a b := by
  constructor
  · intro h g i hi
    exact h (g, i) hi
  · intro h z hz
    exact h z.1 z.2 hz

theorem bigFreshMass_reversal (ν : Pattern P J ell m)
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (a b : P.BigLabels (J + ell))
    (h : ν.matchesBig a b) :
    bigProductMass mu a * bigFreshMass ν mu b = bigProductMass mu b * bigFreshMass ν mu a := by
  have hh := refreshMass_reversal
    (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2) (fun z => mu z.1)
    (flattenBigLabels P (J + ell) a) (flattenBigLabels P (J + ell) b)
    ((flat_refreshMatches ν a b).mpr h)
  simpa only [flat_productMass, flat_refreshMass] using hh

theorem bigFreshMass_row_sum (ν : Pattern P J ell m)
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ)
    (hmu : ∀ g, (∑ p : P.Prime g.val, mu g p) = 1) (a : P.BigLabels (J + ell)) :
    (∑ b : P.BigLabels (J + ell), if ν.matchesBig a b then bigFreshMass ν mu b else 0) = 1 := by
  have h := refreshKernel_row_sum
    (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2)
    (fun z => mu z.1) (fun z => hmu z.1) (flattenBigLabels P (J + ell) a)
  have hs := Equiv.sum_comp (flattenBigLabels P (J + ell))
    (fun b => refreshKernel
      (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2)
      (fun z => mu z.1) (flattenBigLabels P (J + ell) a) b)
  have hh := hs.trans h
  simpa only [refreshKernel, flat_refreshMatches, flat_refreshMass] using hh


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.TiltedIdealKernel
section
/-! The signed big kernel at the character frequency, with literal density and ban changes. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def tiltedBannedRaw (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (a b : P.BigLabels (J + F.ell)) : ℂ :=
  ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u then
      ( (A.pattern v).bigAuxMass u * tiltedFreshMass F n (A.pattern v) b : ℝ) *
        bigSignedCoefficient A (A.pattern v) forward a b u *
        phase (theta * ((A.pattern v).DBig a u : ℝ)) else 0

def tiltedBannedKernel (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool)
    (a b : P.BigLabels (J + F.ell)) : ℂ :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      tiltedBannedRaw A n theta forward (P.actBig p a) (P.actBig q b)

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_combine (s t a : ℝ) : phase (s * a) * phase (t * a) = phase ((s + t) * a) := by
  rw [← phase_add]
  congr 1
  ring

theorem bigStep_real (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (d : SmallLabels P J) (a : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
    (bigStep A ν forward d a u : ℝ) =
      (((if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ) : ℤ) : ℝ) *
        (ν.DBig a u : ℝ) := by
  unfold bigStep
  push_cast
  ring

theorem DBig_eq_of_matches (ν : Pattern P J F.ell m) (a b : P.BigLabels (J + F.ell))
    (u : P.BigAux J) (h : ν.matchesBig a b) : ν.DBig a u = ν.DBig b u := by
  unfold Pattern.DBig
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ ν.changed g.val
  · simp only [if_pos hi]
  · simp only [if_neg hi, h g (ν.slot i) ⟨i, rfl, hi⟩]

theorem regularCycleKernel_ideal_frequency (A : Model F P J m) (n B : ℕ)
    [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (psi : AddChar (PendingCycle P B) ℂ) :
    ∃ theta' : ℝ, ∀ a b : P.BigLabels (J + F.ell),
      fourierFibre (regularCycleKernel A n B theta forward d) psi a b =
        smallSignedCoefficient A forward d * tiltedBannedRaw A n theta' forward a b := by
  obtain ⟨t, ht⟩ := cycleDisplacement_character A B forward d psi
  let base : ℝ := (((if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ) : ℤ) : ℝ)
  refine ⟨theta * base + t, ?_⟩
  intro a b
  rw [regularCycleKernel_fibre]
  simp only [tiltedBannedRaw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u
  · simp only [if_pos h, bigCleanCoefficient, ht, bigStep_real]
    change _ = _
    have hp : phase (theta * (base * ((A.pattern v).DBig a u : ℝ))) *
        phase (t * ((A.pattern v).DBig a u : ℝ)) =
        phase ((theta * base + t) * ((A.pattern v).DBig a u : ℝ)) := by
      rw [← mul_assoc]
      exact phase_combine _ _ _
    calc
      _ = smallSignedCoefficient A forward d *
          (((A.pattern v).bigAuxMass u * tiltedFreshMass F n (A.pattern v) b : ℝ) *
            bigSignedCoefficient A (A.pattern v) forward a b u *
            (phase (theta * (base * ((A.pattern v).DBig a u : ℝ))) *
              phase (t * ((A.pattern v).DBig a u : ℝ)))) := by ring
      _ = _ := by rw [hp]
  · simp only [if_neg h, mul_zero]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.SymmetricFibre
section
/-! Big endpoint averaging commutes with the finite cyclic Fourier reduction. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def symmetricCycleKernel (A : Model F P J m) (n B : ℕ) [Fintype (CutPendingState P B)]
    (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (a b : P.BigLabels (J + F.ell)) (r : PendingCycle P B) : ℂ :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      regularCycleKernel A n B theta forward d (P.actBig p a) (P.actBig q b) r

theorem symmetricCycleKernel_fibre (A : Model F P J m) (n B : ℕ)
    [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (psi : AddChar (PendingCycle P B) ℂ) (a b : P.BigLabels (J + F.ell)) :
    fourierFibre (symmetricCycleKernel A n B theta forward d) psi a b =
      bigSymmetryFactor P (J + F.ell) *
        ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
          fourierFibre (regularCycleKernel A n B theta forward d) psi (P.actBig p a) (P.actBig q b) := by
  unfold fourierFibre symmetricCycleKernel
  simp only [Finset.mul_sum, Finset.sum_mul]
  have h (r : PendingCycle P B) :
      (∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
        bigSymmetryFactor P (J + F.ell) *
          regularCycleKernel A n B theta forward d (P.actBig p a) (P.actBig q b) r * psi r) =
      ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
        bigSymmetryFactor P (J + F.ell) *
          (regularCycleKernel A n B theta forward d (P.actBig p a) (P.actBig q b) r * psi r) := by
    simp only [mul_assoc]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]

theorem symmetricCycleKernel_ideal_frequency (A : Model F P J m) (n B : ℕ)
    [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (psi : AddChar (PendingCycle P B) ℂ) :
    ∃ theta' : ℝ, ∀ a b : P.BigLabels (J + F.ell),
      fourierFibre (symmetricCycleKernel A n B theta forward d) psi a b =
        smallSignedCoefficient A forward d * tiltedBannedKernel A n theta' forward a b := by
  obtain ⟨theta', ht⟩ := regularCycleKernel_ideal_frequency A n B theta forward d psi
  refine ⟨theta', ?_⟩
  intro a b
  rw [symmetricCycleKernel_fibre]
  simp only [ht, tiltedBannedKernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.MassPositivity
section
/-! Positivity of the between-map measure once all big baselines are positive. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem tiltedMu_pos (F : FixedData) (P : PrimeGroups) (n : ℕ) (g : P.Group) (p : P.Prime g)
    (hb : 0 < baselinePrime F n p.val) : 0 < tiltedMu F P n g p := by
  rw [tiltedMu_eq_mu_mul]
  exact mul_pos (mu_pos g p) (inv_pos.mpr hb)

theorem groupMemoryMass_nonneg (F : FixedData) (P : PrimeGroups) (n : ℕ)
    (g : P.Group) (hb : ∀ p : P.Prime g, 0 < baselinePrime F n p.val) (z : P.Memory g) :
    0 ≤ P.groupMemoryMass F n g z := by
  classical
  unfold PrimeGroups.groupMemoryMass
  apply div_nonneg
  · apply Multiset.prod_nonneg
    intro r hr
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hr
    exact (tiltedMu_pos F P n g p.1 (hb p.1)).le
  · positivity

theorem betweenMass_nonneg (F : FixedData) (P : PrimeGroups) (n : ℕ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    {M B : ℕ} (a : BetweenState P M B) : 0 ≤ betweenMass F n a := by
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro g _
    apply Finset.prod_nonneg
    intro i _
    exact (tiltedMu_pos F P n g.val (a.1 g i) (hb g _)).le
  · unfold pendingMass
    apply mul_nonneg
    · positivity
    · apply Finset.prod_nonneg
      intro g _
      exact groupMemoryMass_nonneg F P n g.val (hb g) (a.2.val.2 g)


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.ConditionedNorm
section
/-! Transfer the symmetrized big Fourier bounds to the literal conditioned family. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem bigAveragedConditionedKernel_controlled (A : Model F P J m) (n B : ℕ)
    [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J) :
    bigAveragedConditionedKernel A n theta forward (B := B) d =
      controlledKernel (symmetricCycleKernel A n B theta forward d)
        (cycleAct (pendingTranslationEquiv (P := P) B 1)) := by
  funext a b
  simp only [bigAveragedConditionedKernel, cutoffConditionedKernel_cycle, permuteBetween]
  change (bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell), ∑ r : PendingCycle P B,
      if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
        regularCycleKernel A n B theta forward d (P.actBig p a.1) (P.actBig q b.1) r else 0) = _
  have hs : (∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell), ∑ r : PendingCycle P B,
      if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
        regularCycleKernel A n B theta forward d (P.actBig p a.1) (P.actBig q b.1) r else 0) =
      ∑ r : PendingCycle P B, ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
        if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
          regularCycleKernel A n B theta forward d (P.actBig p a.1) (P.actBig q b.1) r else 0 := by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun q r => if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
        regularCycleKernel A n B theta forward d (P.actBig _ a.1) (P.actBig q b.1) r else 0)]
    rw [Finset.sum_comm]
  rw [hs, Finset.mul_sum]
  unfold controlledKernel
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2
  · simp only [if_pos h, symmetricCycleKernel]
  · simp only [if_neg h, Finset.sum_const_zero, mul_zero]

theorem normBound_bigAveragedConditionedKernel (A : Model F P J m) (n B : ℕ)
    [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hbig : ∀ theta' : ℝ, NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta' forward) C) :
    NormBound (betweenMass F n (B := B))
      (bigAveragedConditionedKernel A n theta forward (B := B) d) C := by
  have hm (a : P.BigLabels (J + F.ell)) : 0 ≤ tiltedIdealMass F n a := by
    exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ =>
      (tiltedMu_pos F P n g.val (a g i) (hb g _)).le))
  have hw (a : CutPendingState P B) : 0 ≤ pendingMass F n a.val := by
    unfold pendingMass
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun g _ =>
      groupMemoryMass_nonneg F P n g.val (hb g) (a.val.2 g)))
  have hf (psi : AddChar (PendingCycle P B) ℂ) :
      NormBound (tiltedIdealMass F n) (fourierFibre (symmetricCycleKernel A n B theta forward d) psi) C := by
    obtain ⟨theta', he⟩ := symmetricCycleKernel_ideal_frequency A n B theta forward d psi
    have h := normBound_mul_endpoints hm hC (hbig theta')
      (fun _ => smallSignedCoefficient A forward d) (fun _ => 1)
      (fun _ => (smallSignedCoefficient_norm A forward d).le) (fun _ => by simp)
    have hk : fourierFibre (symmetricCycleKernel A n B theta forward d) psi =
        (fun a b => smallSignedCoefficient A forward d * tiltedBannedKernel A n theta' forward a b) :=
      funext (fun a => funext (he a))
    rw [hk]
    simpa only [mul_one] using h
  rw [bigAveragedConditionedKernel_controlled A n B theta forward d]
  exact normBound_controlledKernel (tiltedIdealMass F n) (fun a : CutPendingState P B => pendingMass F n a.val)
    (cycleAct (pendingTranslationEquiv (P := P) B 1))
    (cycleAct_preserves_weight (pendingTranslationEquiv (P := P) B 1)
      (fun a : CutPendingState P B => pendingMass F n a.val)
      (fun a : CutPendingState P B => pendingMass_translate F n 1 a.val))
    (cycleAct_add _) (symmetricCycleKernel A n B theta forward d) C hm hw hC hf


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.CutoffNorm
section
/-! The finite conditioned estimate controls the original projected clean memory kernel. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem clean_projected_norm (F : FixedData) (r : MemoryParameters F) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J m n B : ℕ) (A : Model F P J m) (theta : ℝ) (i : Fin n) (C : ℝ), 0 ≤ C →
        (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
        (∀ theta' : ℝ, ∀ forward : Bool,
          NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta' forward) C) →
        NormBound (P.memoryMass F J n)
          (projectKernel (fun s => P.memorySize s ≤ B)
            (memoryEdgeKernel A n r.rho theta i .clean (fun _ _ _ => 1)))
          (C * (L x) ^ Cs) := by
  obtain ⟨Cs, hraw⟩ := big_averaged_clean_norm F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J m n B A theta i C hC hb hbig
  letI : Fintype (CutPendingState P B) := Fintype.ofFinite _
  have hV (g : P.Group) : 0 < P.V g := F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1
  have hm := memoryMass_nonneg (P := P) (F := F) J n hV hb
  have hCC : 0 ≤ C * (L x) ^ Cs := mul_nonneg hC (Real.rpow_nonneg hL.le _)
  have hcoordinate := hraw x P hP hL J m n B A theta (edgeForward i) C hC
    (betweenMass_nonneg F P n hb)
    (fun d => normBound_bigAveragedConditionedKernel A n B theta (edgeForward i) d C hC hb
      (fun theta' => hbig theta' (edgeForward i)))
  have hsmall := normBound_averageSmallCoordinateKernel F J n B _ _ hcoordinate
  let e := cutoffStateCoordinates P (J + F.ell) B
  have hcut := normBound_equiv (coordinateMass F J n B)
    (averageSmallCoordinateKernel (bigAveragedRawKernel A n theta (edgeForward i) (B := B)))
    (C * (L x) ^ Cs) e hsmall
  have hmass : (fun s : {s : P.MemoryState (J + F.ell) // P.memorySize s ≤ B} =>
      coordinateMass F J n B (e s)) = fun s => P.memoryMass F J n s.val := by
    funext s
    simpa only [e, Equiv.symm_apply_apply] using coordinateMass_eq_memoryMass F J n B (e s)
  have hkernel : (fun s t : {s : P.MemoryState (J + F.ell) // P.memorySize s ≤ B} =>
      averageSmallCoordinateKernel (bigAveragedRawKernel A n theta (edgeForward i) (B := B)) (e s) (e t)) =
      fun s t => cleanEdgeKernel A n 1 theta i s.val t.val := by
    funext s t
    simpa only [e, Equiv.symm_apply_apply] using averageSmallCoordinateKernel_clean A n theta i (e s) (e t)
  rw [hmass, hkernel] at hcut
  have hproject := normBound_subtype_project (P.memoryMass F J n) (cleanEdgeKernel A n 1 theta i)
    (fun s => P.memorySize s ≤ B) (C * (L x) ^ Cs) hm hCC hcut
  have h := normBound_mul_endpoints hm hCC hproject
    (fun s => (pendingDamping r.rho s : ℂ)) (fun s => (pendingDamping r.rho s : ℂ))
    (fun s => by simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pendingDamping_nonneg r s)] using pendingDamping_le_one r s)
    (fun s => by simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pendingDamping_nonneg r s)] using pendingDamping_le_one r s)
  have he : (fun s t => (pendingDamping r.rho s : ℂ) *
      projectKernel (fun s => P.memorySize s ≤ B) (cleanEdgeKernel A n 1 theta i) s t *
        (pendingDamping r.rho t : ℂ)) =
      projectKernel (fun s => P.memorySize s ≤ B)
        (memoryEdgeKernel A n r.rho theta i .clean (fun _ _ _ => 1)) := by
    funext s t
    unfold projectKernel
    rw [memoryEdgeKernel_rho]
    rw [memoryEdgeKernel_clean]
    by_cases hs : P.memorySize s ≤ B <;> by_cases ht : P.memorySize t ≤ B <;>
      simp [projectKernel, hs, ht]
  rw [he] at h
  exact h


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.DensityIdentification
section
/-! Unitary square-root density identification in the finite-support norm. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

def densityNormalizedKernel {α : Type*} (density : α → ℝ) (K : α → α → ℂ) (a b : α) : ℂ :=
  (Real.sqrt (density a) : ℂ) / (Real.sqrt (density b) : ℂ) * K a b

theorem normBound_density_identification {α : Type*} (mass density : α → ℝ)
    (K : α → α → ℂ) (C : ℝ) (hd : ∀ a, 0 < density a)
    (hK : NormBound mass (densityNormalizedKernel density K) C) :
    NormBound (fun a => mass a * density a) K C := by
  intro s t f g
  have hs (a : α) : 0 ≤ density a := (hd a).le
  have hnorm (a : α) (z : ℂ) : ‖(Real.sqrt (density a) : ℂ) * z‖ ^ 2 = density a * ‖z‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hs a)]
  have h := hK s t (fun a => (Real.sqrt (density a) : ℂ) * f a)
    (fun b => (Real.sqrt (density b) : ℂ) * g b)
  have hentry (a b : α) :
      (mass a : ℂ) * star ((Real.sqrt (density a) : ℂ) * f a) *
        densityNormalizedKernel density K a b * ((Real.sqrt (density b) : ℂ) * g b) =
      (mass a * density a : ℝ) * star (f a) * K a b * g b := by
    have hb : (Real.sqrt (density b) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hd b)))
    have ha : (Real.sqrt (density a) : ℂ) ^ 2 = (density a : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hs a)
    simp only [densityNormalizedKernel, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
    simp only [starRingEnd_apply]
    field_simp [hb]
    calc
      _ = (mass a : ℂ) * (Real.sqrt (density a) : ℂ) ^ 2 * star (f a) * K a b * g b := by ring
      _ = _ := by rw [ha]; ring
  simp only [hentry, hnorm] at h
  simpa only [mul_assoc] using h


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.ActiveDensity
section
/-! Density factors for the tilted active labels and their fresh integrations. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def activeDensity (F : FixedData) (n : ℕ) {M : ℕ} (a : P.BigLabels M) : ℝ :=
  bigProductMass (fun g p => (baselinePrime F n p.val)⁻¹) a

def freshDensity (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a : P.BigLabels (J + F.ell)) : ℝ :=
  bigFreshMass ν (fun g p => (baselinePrime F n p.val)⁻¹) a

theorem tiltedIdealMass_density (F : FixedData) (n : ℕ) {M : ℕ} (a : P.BigLabels M) :
    tiltedIdealMass F n a = P.idealMass a * activeDensity F n a := by
  unfold tiltedIdealMass PrimeGroups.idealMass activeDensity bigProductMass
  simp only [tiltedMu_eq_mu_mul, Finset.prod_mul_distrib]

theorem tiltedFreshMass_density (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a : P.BigLabels (J + F.ell)) :
    tiltedFreshMass F n ν a = ν.freshMass a * freshDensity F n ν a := by
  unfold tiltedFreshMass Pattern.freshMass freshDensity bigFreshMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : ν.shared g.val i
  · simp only [if_pos hi, one_mul]
  · simp only [if_neg hi, tiltedMu_eq_mu_mul]

theorem activeDensity_pos (F : FixedData) (n : ℕ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    {M : ℕ} (a : P.BigLabels M) : 0 < activeDensity F n a := by
  unfold activeDensity bigProductMass
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact inv_pos.mpr (hb g (a g i))

theorem freshDensity_pos (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (a : P.BigLabels (J + F.ell)) : 0 < freshDensity F n ν a := by
  unfold freshDensity bigFreshMass
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact zero_lt_one
  · exact inv_pos.mpr (hb g (a g i))

theorem density_reversal (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a b : P.BigLabels (J + F.ell)) (h : ν.matchesBig a b) :
    activeDensity F n a * freshDensity F n ν b =
      activeDensity F n b * freshDensity F n ν a :=
  bigFreshMass_reversal ν (fun g p => (baselinePrime F n p.val)⁻¹) a b h

theorem bigProductMass_actBig {M : ℕ}
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (p : P.BigPermutations M) (a : P.BigLabels M) :
    bigProductMass mu (P.actBig p a) = bigProductMass mu a := by
  apply Finset.prod_congr rfl
  intro g _
  exact Equiv.prod_comp (p g) (fun i => mu g (a g i))

theorem activeDensity_actBig (F : FixedData) (n : ℕ) {M : ℕ}
    (p : P.BigPermutations M) (a : P.BigLabels M) :
    activeDensity F n (P.actBig p a) = activeDensity F n a :=
  bigProductMass_actBig _ p a

theorem tiltedIdealMass_actBig (F : FixedData) (n : ℕ) {M : ℕ}
    (p : P.BigPermutations M) (a : P.BigLabels M) :
    tiltedIdealMass F n (P.actBig p a) = tiltedIdealMass F n a :=
  bigProductMass_actBig (fun g q => tiltedMu F P n g.val q) p a


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.FreshDensityFactor
section
/-! Shared density factors cancel under the square-root identification. -/

noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem sqrt_density_balance (A B P Q : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hP : 0 < P) (hQ : 0 < Q) (h : A * Q = B * P) :
    Real.sqrt A / Real.sqrt B * Q = Real.sqrt P * Real.sqrt Q := by
  have hx : 0 ≤ Real.sqrt A / Real.sqrt B * Q :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hQ.le
  have hy : 0 ≤ Real.sqrt P * Real.sqrt Q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ hx hy).mp
  simp only [mul_pow, div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le,
    Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le]
  calc
    _ = (A * Q) / B * Q := by field_simp [hB.ne']
    _ = _ := by rw [h]; field_simp [hB.ne']

theorem normalizedFreshDensityFactor (F : FixedData) (P : PrimeGroups) (n : ℕ)
    {J m : ℕ} (ν : Pattern P J F.ell m) (a b : P.BigLabels (J + F.ell))
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (h : ν.matchesBig a b) :
    Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) * tiltedFreshMass F n ν b =
      ν.freshMass b * (Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b)) := by
  rw [tiltedFreshMass_density]
  have he := sqrt_density_balance
    (activeDensity F n a) (activeDensity F n b) (freshDensity F n ν a) (freshDensity F n ν b)
    (activeDensity_pos F n hb a) (activeDensity_pos F n hb b)
    (freshDensity_pos F n ν hb a) (freshDensity_pos F n ν hb b)
    (density_reversal F n ν a b h)
  calc
    _ = ν.freshMass b *
        (Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) * freshDensity F n ν b) := by ring
    _ = _ := by rw [he]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.DensityBounds
section
/-! Uniform bounds for the fresh density factors. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem bigFreshMass_bounds {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (eps : ℝ) (he : 0 ≤ eps)
    (hmu : ∀ g p, 1 ≤ mu g p ∧ mu g p ≤ 1 + eps) (a : P.BigLabels (J + ell)) :
    1 ≤ bigFreshMass ν mu a ∧
      bigFreshMass ν mu a ≤ (1 + eps) ^ ((J + ell) * Fintype.card P.BigGroup) := by
  have hlo (g : P.BigGroup) (i : Fin (J + ell)) :
      1 ≤ (if ν.shared g.val i then (1 : ℝ) else mu g (a g i)) := by
    split_ifs
    · exact le_rfl
    · exact (hmu g _).1
  have hhi (g : P.BigGroup) (i : Fin (J + ell)) :
      (if ν.shared g.val i then (1 : ℝ) else mu g (a g i)) ≤ 1 + eps := by
    split_ifs
    · linarith
    · exact (hmu g _).2
  have hlg (g : P.BigGroup) : 1 ≤
      ∏ i : Fin (J + ell), if ν.shared g.val i then (1 : ℝ) else mu g (a g i) := by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin (J + ell) => (1 : ℝ))
        (fun _ _ => zero_le_one) (fun i _ => hlo g i))
  refine ⟨?_, ?_⟩
  · simpa only [Finset.prod_const_one, bigFreshMass] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : P.BigGroup => (1 : ℝ))
        (fun _ _ => zero_le_one) (fun g _ => hlg g))
  have hg (g : P.BigGroup) :
      (∏ i : Fin (J + ell), if ν.shared g.val i then (1 : ℝ) else mu g (a g i)) ≤
        (1 + eps) ^ (J + ell) := by
    calc
      _ ≤ ∏ _ : Fin (J + ell), (1 + eps) := Finset.prod_le_prod₀
        (fun i _ => zero_le_one.trans (hlo g i)) (fun i _ => hhi g i)
      _ = _ := by simp
  calc
    _ ≤ ∏ _ : P.BigGroup, (1 + eps) ^ (J + ell) := Finset.prod_le_prod₀
      (fun g _ => Finset.prod_nonneg (fun i _ => zero_le_one.trans (hlo g i))) (fun g _ => hg g)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem freshDensity_bounds (F : FixedData) (P : PrimeGroups) (n : ℕ) {J m : ℕ}
    (ν : Pattern P J F.ell m) (eps : ℝ) (he : 0 ≤ eps)
    (hmu : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 ≤ (baselinePrime F n p.val)⁻¹ ∧ (baselinePrime F n p.val)⁻¹ ≤ 1 + eps)
    (a : P.BigLabels (J + F.ell)) :
    1 ≤ freshDensity F n ν a ∧
      freshDensity F n ν a ≤ (1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup) :=
  bigFreshMass_bounds ν (fun _ p => (baselinePrime F n p.val)⁻¹) eps he hmu a

theorem freshSqrtFactor_bounds (F : FixedData) (P : PrimeGroups) (n : ℕ) {J m : ℕ}
    (ν : Pattern P J F.ell m) (eps : ℝ) (he : 0 ≤ eps)
    (hmu : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 ≤ (baselinePrime F n p.val)⁻¹ ∧ (baselinePrime F n p.val)⁻¹ ≤ 1 + eps)
    (a b : P.BigLabels (J + F.ell)) :
    1 ≤ Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ∧
      Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ≤
        (1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup) := by
  obtain ⟨ha0, ha1⟩ := freshDensity_bounds F P n ν eps he hmu a
  obtain ⟨hb0, hb1⟩ := freshDensity_bounds F P n ν eps he hmu b
  have hsa : 1 ≤ Real.sqrt (freshDensity F n ν a) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha0
  have hsb : 1 ≤ Real.sqrt (freshDensity F n ν b) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb0
  refine ⟨by nlinarith, ?_⟩
  calc
    _ ≤ Real.sqrt ((1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup)) *
        Real.sqrt ((1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup)) :=
      mul_le_mul (Real.sqrt_le_sqrt ha1) (Real.sqrt_le_sqrt hb1)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (pow_nonneg (by linarith) _)


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.QuantitativeScales
section
/-! Elementary scale estimates and exponential domination of fixed polynomials. -/

noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem N_add_one_le (x : ℝ) (hL : 1 ≤ L x) : (N x : ℝ) + 1 ≤ 5 * L x := by
  have hp : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      (show (52 : ℝ) / 100 ≤ 1 by norm_num)
  have hc := (Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hL) ((52 : ℝ) / 100))).le
  change (⌈(L x) ^ ((52 : ℝ) / 100)⌉₊ : ℝ) ≤ (L x) ^ ((52 : ℝ) / 100) + 1 at hc
  unfold N R
  push_cast
  linarith

theorem bigGroup_card (P : PrimeGroups) : Fintype.card P.BigGroup = P.bigGroups.card := by
  rw [Fintype.card_subtype]
  rfl

theorem bigGroup_card_le (F : FixedData) (x : ℝ) (P : PrimeGroups)
    (hP : P.Admissible F x) (hL : 1 ≤ L x) :
    (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * L x := by
  rw [bigGroup_card]
  exact hP.2.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (zero_le_one.trans hL)) F.C₀_pos.le)

theorem bigPrime_lower (F : FixedData) (x : ℝ) (P : PrimeGroups) (hP : P.Admissible F x)
    (g : P.BigGroup) (p : P.Prime g.val) : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) := by
  have h := hP.2.2.2.2.2 g.val p.val p.property
  have hh : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) ∧
      (p.val : ℝ) ≤ Real.exp ((L x) ^ F.d) := by
    simpa [g.property] using h
  exact hh.1

theorem density_power_error (eps : ℝ) (he : 0 ≤ eps) (q : ℕ) (ht : (q : ℝ) * eps ≤ 1) :
    1 ≤ (1 + eps) ^ q ∧ (1 + eps) ^ q - 1 ≤ 2 * q * eps ∧ (1 + eps) ^ q ≤ 3 := by
  have hlo : 1 ≤ (1 + eps) ^ q := one_le_pow₀ (by linarith)
  have hpow : (1 + eps) ^ q ≤ Real.exp ((q : ℝ) * eps) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp eps) q
  have ht0 : 0 ≤ (q : ℝ) * eps := mul_nonneg (Nat.cast_nonneg _) he
  have herr := Real.abs_exp_sub_one_le (x := (q : ℝ) * eps)
    (by simpa only [abs_of_nonneg ht0] using ht)
  have hexp : 0 ≤ Real.exp ((q : ℝ) * eps) - 1 := by
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht0)
  rw [abs_of_nonneg hexp, abs_of_nonneg ht0] at herr
  refine ⟨hlo, ?_, ?_⟩ <;> nlinarith

theorem eventually_polynomial_exp (c : ℝ) (hc : 0 < c) (K s E : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * (L x) ^ s / Real.exp ((L x) ^ c) ≤ (L x) ^ (-E) := by
  have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hpow : Tendsto (fun x => (L x) ^ c) atTop atTop := (tendsto_rpow_atTop hc).comp hlog
  have hlim := (tendsto_exp_div_rpow_atTop ((s + E) / c)).comp hpow
  filter_upwards [hlim.eventually (eventually_ge_atTop K), hlog.eventually (eventually_ge_atTop 1)] with x hx hL
  have hp : 0 < L x := zero_lt_one.trans_le hL
  have hpc : 0 ≤ L x := hp.le
  have heq : ((L x) ^ c) ^ ((s + E) / c) = (L x) ^ (s + E) := by
    rw [← Real.rpow_mul hpc]
    congr 1
    field_simp [hc.ne']
  change K ≤ Real.exp ((L x) ^ c) / ((L x) ^ c) ^ ((s + E) / c) at hx
  rw [heq] at hx
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hp (s + E))).mp hx
  rw [Real.rpow_add hp] at h
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [Real.rpow_neg hp.le, mul_comm ((L x) ^ E)⁻¹]
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hp E)).mpr (by simpa only [mul_assoc] using h)


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.PatternAmplitude
section
/-! The finite coefficient supremum used by the literal pattern-mass hypothesis. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def patternAmplitude (A : Model F P J m) (v : Fin A.patternCount) : ℝ :=
  sSup (Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
    ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))

theorem coefficient_norm_le_amplitude (A : Model F P J m) (v : Fin A.patternCount)
    (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
    ‖(A.pattern v).coefficient a b u‖ ≤ patternAmplitude A v := by
  apply le_csSup (Set.finite_range _).bddAbove
  exact ⟨(a, b, u), rfl⟩

theorem patternAmplitude_nonneg (A : Model F P J m) (v : Fin A.patternCount) :
    0 ≤ patternAmplitude A v := by
  classical
  let T := P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J
  cases isEmpty_or_nonempty T with
  | inl h =>
    letI : IsEmpty T := h
    have hr : Set.range (fun z : T => ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖) = ∅ := by
      ext x
      simp
    change 0 ≤ sSup (Set.range (fun z : T => ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
    rw [hr]
    simp
  | inr h =>
    obtain ⟨a, b, u⟩ := h.some
    exact (norm_nonneg _).trans (coefficient_norm_le_amplitude A v a b u)

theorem sum_patternAmplitude (A : Model F P J m) :
    (∑ v : Fin A.patternCount, patternAmplitude A v) = A.patternMass := rfl


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.ProbabilitySchur
section
/-! Schur control by a finite mixture of reversible probability transition laws. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem normBound_probability_mixture {α δ : Type*} [Fintype α] [Fintype δ]
    (mass : α → ℝ) (R : δ → α → α → ℝ) (amplitude : δ → ℝ) (K : α → α → ℂ)
    (hm : ∀ a, 0 ≤ mass a) (hR : ∀ d a b, 0 ≤ R d a b)
    (ha : ∀ d, 0 ≤ amplitude d)
    (hrow : ∀ d a, (∑ b, R d a b) = 1)
    (hrev : ∀ d a b, mass a * R d a b = mass b * R d b a)
    (hK : ∀ a b, ‖K a b‖ ≤ ∑ d, amplitude d * R d a b) :
    NormBound mass K (∑ d, amplitude d) := by
  have hC : 0 ≤ ∑ d, amplitude d := Finset.sum_nonneg (fun d _ => ha d)
  have hb := finite_support_schur mass (fun _ => 1) K
    (∑ d, amplitude d) (∑ d, amplitude d) hm (fun _ => zero_lt_one) hC hC
  have hr (a : α) (t : Finset α) : ∑ b ∈ t, ‖K a b‖ * (1 : ℝ) ≤ (∑ d, amplitude d) * 1 := by
    simp only [mul_one]
    calc
      _ ≤ ∑ b ∈ t, ∑ d, amplitude d * R d a b := Finset.sum_le_sum (fun b _ => hK a b)
      _ ≤ ∑ b, ∑ d, amplitude d * R d a b :=
        Finset.sum_le_univ_sum_of_nonneg (fun b => Finset.sum_nonneg (fun d _ => mul_nonneg (ha d) (hR d a b)))
      _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hrow, mul_one]
  have hc (b : α) (s : Finset α) :
      ∑ a ∈ s, mass a * ‖K a b‖ * 1 ≤ (∑ d, amplitude d) * mass b * 1 := by
    simp only [mul_one]
    calc
      _ ≤ ∑ a ∈ s, mass a * ∑ d, amplitude d * R d a b :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hK a b) (hm a))
      _ ≤ ∑ a, mass a * ∑ d, amplitude d * R d a b :=
        Finset.sum_le_univ_sum_of_nonneg (fun a => mul_nonneg (hm a)
          (Finset.sum_nonneg (fun d _ => mul_nonneg (ha d) (hR d a b))))
      _ = ∑ d, amplitude d * (mass b * ∑ a, R d b a) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = amplitude d * (mass a * R d a b) := by ring
          _ = _ := by rw [hrev]
      _ = _ := by simp only [hrow, mul_one, Finset.sum_mul]
  simpa only [Real.sqrt_mul_self hC] using hb hr hc


end Erdos821.P3Clean

end
end
