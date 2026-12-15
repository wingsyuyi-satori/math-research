module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU046
public import XUCommon

@[expose] public section

-- Source module Erdos821.S2.GhostResources
section
/-! Termination removes precisely the selected old indices; births add fresh primes. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

theorem memory_indices_partition {g : P.Group} (z : P.Memory g) (B : Finset (Fin z.card)) :
    deleteMemoryIndices z B + B.val.map (memoryEntry z) = z := by
  have hb : B.val ≤ (Finset.univ : Finset (Fin z.card)).val :=
    (Multiset.le_iff_subset B.nodup).mpr (fun i _ => Finset.mem_univ i)
  have he : (Finset.univ \ B).val + B.val = (Finset.univ : Finset (Fin z.card)).val :=
    Multiset.sub_add_cancel hb
  rw [deleteMemoryIndices_eq_map, ← Multiset.map_add, he, memoryEntry_enumeration]

def selectedPendingPrimes {g : P.Group} (z : P.Memory g) (B : Finset (Fin z.card)) :
    Multiset (P.Prime g) := B.val.map (fun i => (memoryEntry z i).1)

theorem pendingPrimes_add_ghost {g : P.Group} (z w : P.Memory g) :
    pendingPrimes (z + w) = pendingPrimes z + pendingPrimes w :=
  Multiset.map_add _ _ _

theorem pendingPrimes_birthBatch {g : P.Group} {b : ℕ} (p : Fin b → P.Prime g) :
    pendingPrimes (zeroBirthBatch p) = ∑ i : Fin b, ({p i} : Multiset (P.Prime g)) := by
  calc
    _ = (List.ofFn p : Multiset (P.Prime g)) := by
      simp only [pendingPrimes, zeroBirthBatch, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    _ = (Finset.univ : Finset (Fin b)).val.map p := by
      rw [Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
    _ = _ := (sum_singletons_eq_map Finset.univ p).symm

theorem ghost_live_conservation {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (g : P.BigGroup) :
    pendingPrimes (t.2.2 g) + selectedPendingPrimes (s.2.2 g) (c.1 g) =
      pendingPrimes (s.2.2 g) + ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
  have hs : pendingPrimes (deleteMemoryIndices (s.2.2 g) (c.1 g)) +
      selectedPendingPrimes (s.2.2 g) (c.1 g) = pendingPrimes (s.2.2 g) := by
    have he := congrArg pendingPrimes (memory_indices_partition (s.2.2 g) (c.1 g))
    simpa only [pendingPrimes, Multiset.map_add, Multiset.map_map, Function.comp_def,
      selectedPendingPrimes] using he
  have ht : pendingPrimes (t.2.2 g) = pendingPrimes (deleteMemoryIndices (s.2.2 g) (c.1 g)) +
      ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
    have he := congrArg pendingPrimes (hc g).2
    simpa only [pendingPrimes_add_ghost, pendingPrimes_birthBatch] using he.symm
  rw [ht, add_right_comm, hs]


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.LiveValues
section
/-! Live prime multiplicities are bounded by the original performed births. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem multiset_map_sum {α β ι : Type*} (s : Finset ι) (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Multiset.map_add]

theorem activePrimes_act {M : ℕ} (π : P.Permutations M) (a : P.Labels M) (g : P.Group) :
    activePrimes (P.act π a) g = activePrimes a g := by
  exact Equiv.sum_comp (π g) (fun i => ({a g i} : Multiset (P.Prime g)))

def groupLivePrimes {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup) : Multiset (P.Prime g.val) :=
  activePrimes s.2.1 g.val + pendingPrimes (s.2.2 g)

def liveValues {M : ℕ} (s : P.MemoryState M) : Multiset ℕ :=
  ∑ g : P.BigGroup, (groupLivePrimes s g).map Subtype.val

def ghostNewValues {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h : Fin (c.2.1 g).val, {(c.2.2 g h).val}

def edgeNewValues {J ell m : ℕ} (ν : Pattern P J ell m) (a : P.Labels (J + ell))
    (prom : P.BigGroup → Finset (Fin (J + ell))) : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h ∈ unsharedDroppedSlots ν g.val (prom g), {(a g.val h).val}

theorem liveValues_permActive {M : ℕ} (π : P.Permutations M) (s : P.MemoryState M) :
    liveValues (permuteActive π s) = liveValues s := by
  simp only [liveValues, groupLivePrimes, permuteActive, activePrimes_act]

theorem ghost_liveValues_le {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (ha : s.2.1 = t.2.1) :
    liveValues t ≤ liveValues s + ghostNewValues c := by
  have hg (g : P.BigGroup) : groupLivePrimes t g ≤ groupLivePrimes s g +
      ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
    have hp : pendingPrimes (t.2.2 g) ≤ pendingPrimes (s.2.2 g) +
        ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
      rw [← ghost_live_conservation c hc g]
      exact Multiset.le_add_right _ _
    dsimp only [groupLivePrimes]
    rw [← ha]
    calc
      _ ≤ activePrimes s.2.1 g.val + (pendingPrimes (s.2.2 g) +
          ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val))) := add_le_add (le_refl _) hp
      _ = _ := by ac_rfl
  simp only [liveValues, ghostNewValues, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have he := Multiset.map_le_map (f := Subtype.val) (hg g)
  simpa only [Multiset.map_add, multiset_map_sum, Multiset.map_singleton] using he

theorem edge_liveValues_le (hTask : EdgeLiveConservationTask) (A : Model F P J m)
    (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s) (hc : rawEdgeValid A ν forward u s t c) :
    liveValues t ≤ liveValues s + edgeNewValues ν t.2.1 c.2.1 := by
  simp only [liveValues, edgeNewValues, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have hp : groupLivePrimes t g ≤ groupLivePrimes s g +
      slotPrimes (t.2.1 g.val) (unsharedDroppedSlots ν g.val (c.2.1 g)) := by
    calc
      _ ≤ groupLivePrimes t g + slotPrimes (s.2.1 g.val)
          (unsharedDroppedSlots ν g.val (c.1 g)) := Multiset.le_add_right _ _
      _ = _ := hTask F P J m A ν forward u s t c hc g
  have he := Multiset.map_le_map (f := Subtype.val) hp
  simpa only [Multiset.map_add, slotPrimes, multiset_map_sum, Multiset.map_singleton] using he

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem ghost_liveValues_le (hH : H.Valid) (i : Fin (n + 1)) :
    liveValues (H.after i) ≤ liveValues (H.before i) + H.ghostBirthValues i :=
  Erdos821.S2Core.ghost_liveValues_le (H.ghost i) (hH.2.2.1 i).2.2 (hH.2.2.1 i).2.1

theorem edge_liveValues_le (hTask : EdgeLiveConservationTask) (hH : H.Valid) (i : Fin n) :
    liveValues (H.before i.succ) ≤ liveValues (H.after i.castSucc) + H.freshBirthValues i := by
  have he := Erdos821.S2Core.edge_liveValues_le hTask A (A.pattern (H.edge i).2.2.1)
    (edgeForward i) (H.edge i).2.2.2.1 (permuteActive (H.edge i).1 (H.after i.castSucc))
    (permuteActive (H.edge i).2.1 (H.before i.succ)) (H.edge i).2.2.2.2 (hH.2.2.2 i).1
  rw [liveValues_permActive, liveValues_permActive] at he
  exact he

end MemoryHistory


end Erdos821.S2Core

end
end

-- Source module Erdos821.P3Live.Conservation
section
set_option autoImplicit false

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

/-- Finset sum of singletons equals the mapped finset value. -/
theorem slotPrimes_eq_val_map {M : ℕ} {g : P.Group}
    (a : Fin M → P.Prime g) (s : Finset (Fin M)) :
    slotPrimes a s = s.val.map (fun i => a i) := by
  unfold slotPrimes
  rw [Finset.sum_eq_multiset_sum]
  have h : s.1.map (fun i => ({a i} : Multiset (P.Prime g)))
      = (s.1.map (fun i => a i)).map (fun p => ({p} : Multiset (P.Prime g))) := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.sum_map_singleton]

theorem activePrimes_eq_slotPrimes_univ {M : ℕ} (a : P.Labels M) (g : P.Group) :
    activePrimes a g = slotPrimes (a g) Finset.univ :=
  rfl

/-- Translation preserves the prime projection. -/
theorem pendingPrimes_translate (delta : ℤ) {g : P.Group} (w : P.Memory g) :
    pendingPrimes (translateMemory delta w) = pendingPrimes w := by
  unfold pendingPrimes translateMemory
  rw [Multiset.map_map]
  have h : ((fun u : P.Particle g => u.1) ∘ translateParticle delta)
      = (fun u : P.Particle g => u.1) := by
    funext u
    rfl
  rw [h]

theorem pendingPrimes_add {g : P.Group} (a b : P.Memory g) :
    pendingPrimes (a + b) = pendingPrimes a + pendingPrimes b :=
  Multiset.map_add _ _ _

/-- Stored memory contributes exactly the stored slot primes. -/
theorem pendingPrimes_stored {M : ℕ} {g : P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) :
    pendingPrimes (storedMemory (P := P) a B) = slotPrimes a B := by
  unfold pendingPrimes storedMemory
  have hlist : ((B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g))).map (fun u => u.1))
      = B.toList.map (fun i => a i) := by
    rw [List.map_map]
    rfl
  have hmap : Multiset.map (fun u : P.Particle g => u.1)
      ((B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g)) : List (P.Particle g)) : Multiset (P.Particle g))
      = ((B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g))).map (fun u => u.1) : List (P.Prime g)) := by
    rw [Multiset.map_coe]
  rw [hmap, hlist]
  have hcoe : ((B.toList.map (fun i => a i) : List (P.Prime g)) : Multiset (P.Prime g))
      = B.val.map (fun i => a i) := by
    rw [← Multiset.map_coe, Finset.coe_toList]
  rw [hcoe, ← slotPrimes_eq_val_map]

/-- Source pending splits into deleted pending plus retrieved primes. -/
theorem pendingPrimes_delete_add {g : P.Group} (z : P.Memory g)
    (B : Finset (Fin z.card)) :
    pendingPrimes z =
      pendingPrimes (deleteMemoryIndices z B)
        + B.val.map (fun k => (memoryEntry z k).1) := by
  classical
  set f : Fin z.card → P.Prime g := fun k => (memoryEntry z k).1 with hf
  have hsrc : pendingPrimes z = slotPrimes f Finset.univ := by
    have he := memoryEntry_enumeration (P := P) z
    unfold pendingPrimes
    have h1 : z.map (fun u : P.Particle g => u.1)
        = (Finset.univ.val.map (memoryEntry z)).map (fun u : P.Particle g => u.1) := by
      rw [he]
    rw [h1, Multiset.map_map]
    rw [← slotPrimes_eq_val_map]
    rfl
  have hdel : pendingPrimes (deleteMemoryIndices z B) =
      slotPrimes f (Finset.univ \ B) := by
    have hd := deleteMemoryIndices_eq_map (P := P) z B
    unfold pendingPrimes
    rw [hd, Multiset.map_map]
    rw [← slotPrimes_eq_val_map]
    rfl
  have hret : B.val.map (fun k => (memoryEntry z k).1) = slotPrimes f B := by
    rw [slotPrimes_eq_val_map]
  rw [hsrc, hdel, hret]
  exact (Finset.sum_sdiff (Finset.subset_univ B)).symm

/-- Promoted target slots carry exactly the retrieved primes. -/
theorem promoted_eq_retrieved {M : ℕ} {s : P.MemoryState M}
    (c : TransferChoice s) (g : P.BigGroup)
    (Tact : Fin M → P.Prime g.val)
    (hInj : Function.Injective (c.2.2 g))
    (hRet : ∀ i : {i : Fin M // i ∈ c.2.1 g},
      (memoryEntry (s.2.2 g) (c.2.2 g i)).1 = Tact i.val) :
    slotPrimes Tact (c.2.1 g)
      = (retrievedIndices c g).val.map (fun k => (memoryEntry (s.2.2 g) k).1) := by
  classical
  have hdef : retrievedIndices c g = Finset.univ.image (c.2.2 g) := rfl
  rw [hdef, ← slotPrimes_eq_val_map]
  have hInjOn : Set.InjOn (c.2.2 g) (↑(Finset.univ : Finset {i : Fin M // i ∈ c.2.1 g})) := by
    exact hInj.injOn
  have himage : slotPrimes (fun k : Fin (s.2.2 g).card => (memoryEntry (s.2.2 g) k).1)
      (Finset.univ.image (c.2.2 g))
      = ∑ j : {i : Fin M // i ∈ c.2.1 g},
        ({(memoryEntry (s.2.2 g) (c.2.2 g j)).1} : Multiset (P.Prime g.val)) := by
    unfold slotPrimes
    rw [Finset.sum_image hInjOn]
  rw [himage]
  have hval : (∑ j : {i : Fin M // i ∈ c.2.1 g},
        ({(memoryEntry (s.2.2 g) (c.2.2 g j)).1} : Multiset (P.Prime g.val)))
      = (∑ j : {i : Fin M // i ∈ c.2.1 g},
        ({Tact j.val} : Multiset (P.Prime g.val))) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hRet j]
  rw [hval]
  have hatt : (Finset.univ : Finset {i : Fin M // i ∈ c.2.1 g}) = (c.2.1 g).attach :=
    rfl
  rw [hatt]
  exact (Finset.sum_attach (c.2.1 g) (fun i => ({Tact i} : Multiset (P.Prime g.val)))).symm

theorem EdgeLiveConservationTask_proof : EdgeLiveConservationTask := by
  classical
  intro F P J m A ν forward u s t c hvalid g
  obtain ⟨_, _, hcompat, _, _, hg⟩ := hvalid
  obtain ⟨hStores, hPromMem, hInj, hRetFull, hMemEq⟩ := hg g
  have hRet : ∀ i : {i : Fin (J + F.ell) // i ∈ c.2.1 g},
      (memoryEntry (s.2.2 g) (c.2.2 g i)).1 = t.2.1 g.val i.val := by
    intro i
    exact (hRetFull i).1
  set Shared : Finset (Fin (J + F.ell)) :=
    Finset.univ.filter (ν.shared g.val) with hSharedDef
  set Unshared : Finset (Fin (J + F.ell)) :=
    Finset.univ.filter (fun i => ¬ ν.shared g.val i) with hUnsharedDef
  set Ds : Finset (Fin (J + F.ell)) :=
    unsharedDroppedSlots ν g.val (c.1 g) with hDsDef
  set Dt : Finset (Fin (J + F.ell)) :=
    unsharedDroppedSlots ν g.val (c.2.1 g) with hDtDef
  have hStoresSub : c.1 g ⊆ Unshared := by
    intro i hi
    rw [hUnsharedDef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hStores i hi).1
  have hPromSub : c.2.1 g ⊆ Unshared := by
    intro i hi
    rw [hUnsharedDef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hPromMem i hi
  have hDsEq : Unshared \ c.1 g = Ds := by
    rw [hDsDef, hUnsharedDef]
    unfold unsharedDroppedSlots
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hDtEq : Unshared \ c.2.1 g = Dt := by
    rw [hDtDef, hUnsharedDef]
    unfold unsharedDroppedSlots
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSharedEq : slotPrimes (s.2.1 g.val) Shared
      = slotPrimes (t.2.1 g.val) Shared := by
    show (∑ i ∈ Shared, ({s.2.1 g.val i} : Multiset _))
      = (∑ i ∈ Shared, ({t.2.1 g.val i} : Multiset _))
    apply Finset.sum_congr rfl
    intro i hi
    have hmem : ν.shared g.val i := by
      rw [hSharedDef] at hi
      simpa using (Finset.mem_filter.mp hi).2
    have heq : s.2.1 g.val i = t.2.1 g.val i := hcompat g.val i hmem
    rw [heq]
  have hS_split : slotPrimes (s.2.1 g.val) Shared
        + slotPrimes (s.2.1 g.val) Unshared
      = slotPrimes (s.2.1 g.val) Finset.univ := by
    show (∑ i ∈ Shared, ({s.2.1 g.val i} : Multiset _))
        + (∑ i ∈ Unshared, ({s.2.1 g.val i} : Multiset _))
      = (∑ i ∈ (Finset.univ : Finset (Fin (J + F.ell))),
        ({s.2.1 g.val i} : Multiset _))
    rw [hSharedDef, hUnsharedDef]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hT_split : slotPrimes (t.2.1 g.val) Shared
        + slotPrimes (t.2.1 g.val) Unshared
      = slotPrimes (t.2.1 g.val) Finset.univ := by
    show (∑ i ∈ Shared, ({t.2.1 g.val i} : Multiset _))
        + (∑ i ∈ Unshared, ({t.2.1 g.val i} : Multiset _))
      = (∑ i ∈ (Finset.univ : Finset (Fin (J + F.ell))),
        ({t.2.1 g.val i} : Multiset _))
    rw [hSharedDef, hUnsharedDef]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hS_unshared : slotPrimes (s.2.1 g.val) Unshared
      = slotPrimes (s.2.1 g.val) (c.1 g) + slotPrimes (s.2.1 g.val) Ds := by
    show (∑ i ∈ Unshared, ({s.2.1 g.val i} : Multiset _))
      = (∑ i ∈ c.1 g, ({s.2.1 g.val i} : Multiset _))
        + (∑ i ∈ Ds, ({s.2.1 g.val i} : Multiset _))
    have h : (∑ i ∈ Unshared \ c.1 g, ({s.2.1 g.val i} : Multiset (P.Prime g.val)))
        + (∑ i ∈ c.1 g, ({s.2.1 g.val i} : Multiset (P.Prime g.val)))
        = (∑ i ∈ Unshared, ({s.2.1 g.val i} : Multiset (P.Prime g.val))) :=
      Finset.sum_sdiff hStoresSub
    rw [hDsEq] at h
    rw [add_comm] at h
    exact h.symm.trans (by rw [add_comm])
  have hT_unshared : slotPrimes (t.2.1 g.val) Unshared
      = slotPrimes (t.2.1 g.val) (c.2.1 g) + slotPrimes (t.2.1 g.val) Dt := by
    show (∑ i ∈ Unshared, ({t.2.1 g.val i} : Multiset _))
      = (∑ i ∈ c.2.1 g, ({t.2.1 g.val i} : Multiset _))
        + (∑ i ∈ Dt, ({t.2.1 g.val i} : Multiset _))
    have h : (∑ i ∈ Unshared \ c.2.1 g, ({t.2.1 g.val i} : Multiset (P.Prime g.val)))
        + (∑ i ∈ c.2.1 g, ({t.2.1 g.val i} : Multiset (P.Prime g.val)))
        = (∑ i ∈ Unshared, ({t.2.1 g.val i} : Multiset (P.Prime g.val))) :=
      Finset.sum_sdiff hPromSub
    rw [hDtEq] at h
    rw [add_comm] at h
    exact h.symm.trans (by rw [add_comm])
  have hSP : pendingPrimes (s.2.2 g)
      = pendingPrimes (deleteMemoryIndices (s.2.2 g) (retrievedIndices c g))
        + slotPrimes (t.2.1 g.val) (c.2.1 g) := by
    have hdel := pendingPrimes_delete_add (s.2.2 g) (retrievedIndices c g)
    have hprom := promoted_eq_retrieved c g (t.2.1 g.val) hInj hRet
    rw [← hprom] at hdel
    exact hdel
  have hTP : pendingPrimes (t.2.2 g)
      = pendingPrimes (deleteMemoryIndices (s.2.2 g) (retrievedIndices c g))
        + slotPrimes (s.2.1 g.val) (c.1 g) := by
    rw [hMemEq, pendingPrimes_translate, pendingPrimes_add,
      pendingPrimes_stored]
  have hSA : activePrimes s.2.1 g.val = slotPrimes (s.2.1 g.val) Finset.univ := rfl
  have hTA : activePrimes t.2.1 g.val = slotPrimes (t.2.1 g.val) Finset.univ := rfl
  rw [hSA, hTA]
  rw [← hS_split, ← hT_split, hS_unshared, hT_unshared, hSP, hTP, hSharedEq]
  ac_rfl


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.LiveGrowth
section
/-! A chronological multiset bound: stores and promotions do not create births. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem sum_fin_through {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Fin n → R) (i : Fin n) :
    (∑ j : Fin n, if j.val ≤ i.val then f j else 0) =
      (∑ j : Fin n, if j.val < i.val then f j else 0) + f i := by
  calc
    _ = ∑ j : Fin n, ((if j.val < i.val then f j else 0) + (if j = i then f i else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : j = i
      · subst j; simp
      · have hv : j.val ≠ i.val := fun hv => he (Fin.ext hv)
        by_cases hl : j.val < i.val
        · simp [he, hl, Nat.le_of_lt hl]
        · have hn : ¬ j.val ≤ i.val := by omega
          simp [he, hl, hn]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem finite_multiset_growth (n : ℕ) (initial : Multiset ℕ)
    (before after ghost : Fin (n + 1) → Multiset ℕ) (fresh : Fin n → Multiset ℕ)
    (hzero : before 0 = initial)
    (hghost : ∀ i, after i ≤ before i + ghost i)
    (hedge : ∀ i : Fin n, before i.succ ≤ after i.castSucc + fresh i) :
    ∀ i, before i ≤ initial + (∑ j, if j.val < i.val then ghost j else 0) +
        (∑ e : Fin n, if e.val < i.val then fresh e else 0) ∧
      after i ≤ initial + (∑ j, if j.val ≤ i.val then ghost j else 0) +
        (∑ e : Fin n, if e.val < i.val then fresh e else 0) := by
  have hG (i : Fin n) : (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) =
      ∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then ghost j else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
  have hE (i : Fin n) : (∑ e : Fin n, if e.val < i.succ.val then fresh e else 0) =
      (∑ e : Fin n, if e.val < i.castSucc.val then fresh e else 0) + fresh i := by
    simpa only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff] using sum_fin_through n fresh i
  intro i
  induction i using Fin.induction with
  | zero =>
      constructor
      · simp [hzero]
      · rw [sum_fin_through]
        simpa [hzero] using hghost 0
  | succ i ih =>
      have hb : before i.succ ≤ initial + (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) +
          (∑ e : Fin n, if e.val < i.succ.val then fresh e else 0) := by
        calc
          _ ≤ after i.castSucc + fresh i := hedge i
          _ ≤ (initial + (∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then ghost j else 0) +
              (∑ e : Fin n, if e.val < i.castSucc.val then fresh e else 0)) + fresh i :=
            add_le_add ih.2 (le_refl _)
          _ = _ := by rw [hG, hE]; ac_rfl
      constructor
      · exact hb
      · calc
          _ ≤ before i.succ + ghost i.succ := hghost i.succ
          _ ≤ (initial + (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) +
              (∑ e : Fin n, if e.val < i.succ.val then fresh e else 0)) + ghost i.succ :=
            add_le_add hb (le_refl _)
          _ = _ := by rw [sum_fin_through]; ac_rfl

theorem groupLivePrimes_nodup {M : ℕ} (s : P.MemoryState M) (hs : (liveValues s).Nodup)
    (g : P.BigGroup) : (groupLivePrimes s g).Nodup := by
  have hg : (groupLivePrimes s g).map Subtype.val ≤ liveValues s := by
    unfold liveValues
    exact Finset.single_le_sum (f := fun h => (groupLivePrimes s h).map Subtype.val)
      (fun _ _ => zero_le) (Finset.mem_univ g)
  exact Multiset.Nodup.of_map Subtype.val (Multiset.nodup_of_le hg hs)

theorem big_live_structure {M : ℕ} (s : P.MemoryState M) (hs : (liveValues s).Nodup) (g : P.BigGroup) :
    Function.Injective (s.2.1 g.val) ∧ (pendingPrimes (s.2.2 g)).Nodup ∧
      Disjoint (activePrimes s.2.1 g.val) (pendingPrimes (s.2.2 g)) := by
  have hg := Multiset.nodup_add.mp (groupLivePrimes_nodup s hs g)
  refine ⟨?_, hg.2⟩
  have ha : ((Finset.univ : Finset (Fin M)).val.map (s.2.1 g.val)).Nodup := by
    rw [← sum_singletons_eq_map]
    exact hg.1
  intro i j he
  exact Multiset.inj_on_of_nodup_map ha i (Finset.mem_univ i) j (Finset.mem_univ j) he

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem initial_liveValues (hH : H.Valid) : liveValues (H.before 0) = H.initialBirthValues := by
  simp only [liveValues, groupLivePrimes, hH.1, pendingPrimes, Multiset.map_zero, add_zero,
    activePrimes, multiset_map_sum, Multiset.map_singleton, initialBirthValues]

theorem liveValues_le_births (hTask : EdgeLiveConservationTask) (hH : H.Valid) (i : Fin (n + 1)) :
    liveValues (H.before i) ≤ H.birthValues ∧ liveValues (H.after i) ≤ H.birthValues := by
  have he := finite_multiset_growth n H.initialBirthValues
    (fun i => liveValues (H.before i)) (fun i => liveValues (H.after i))
    H.ghostBirthValues H.freshBirthValues (H.initial_liveValues hH)
    (H.ghost_liveValues_le hH) (H.edge_liveValues_le hTask hH) i
  have hg₁ : (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) ≤
      ∑ j, H.ghostBirthValues j := by
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> simp
  have hg₂ : (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) ≤
      ∑ j, H.ghostBirthValues j := by
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> simp
  have hf : (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
      ∑ e, H.freshBirthValues e := by
    apply Finset.sum_le_sum
    intro e _
    split_ifs <;> simp
  exact ⟨he.1.trans (add_le_add (add_le_add (le_refl _) hg₁) hf),
    he.2.trans (add_le_add (add_le_add (le_refl _) hg₂) hf)⟩

theorem liveValues_nodup (hTask : EdgeLiveConservationTask) (hH : H.Valid) (hd : H.DistinctBirths)
    (i : Fin (n + 1)) : (liveValues (H.before i)).Nodup ∧ (liveValues (H.after i)).Nodup :=
  ⟨Multiset.nodup_of_le (H.liveValues_le_births hTask hH i).1 hd,
    Multiset.nodup_of_le (H.liveValues_le_births hTask hH i).2 hd⟩

theorem big_active_injective (hTask : EdgeLiveConservationTask) (hH : H.Valid) (hd : H.DistinctBirths)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective ((H.before i).2.1 g.val) ∧ Function.Injective ((H.after i).2.1 g.val) :=
  ⟨(big_live_structure (H.before i) (H.liveValues_nodup hTask hH hd i).1 g).1,
    (big_live_structure (H.after i) (H.liveValues_nodup hTask hH hd i).2 g).1⟩

theorem liveValues_nodup_of_distinct (hH : H.Valid) (hd : H.DistinctBirths) (i : Fin (n + 1)) :
    (liveValues (H.before i)).Nodup ∧ (liveValues (H.after i)).Nodup :=
  H.liveValues_nodup EdgeLiveConservationTask_proof hH hd i

theorem big_active_injective_of_distinct (hH : H.Valid) (hd : H.DistinctBirths)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective ((H.before i).2.1 g.val) ∧ Function.Injective ((H.after i).2.1 g.val) :=
  H.big_active_injective EdgeLiveConservationTask_proof hH hd i g

end MemoryHistory


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.ResiduePaths
section
/-! Literal finite alternating paths, before independent residues are averaged. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

structure ResiduePath (A : Model F P J m) (n : ℕ) where
  labels : Fin (n + 1) → P.Labels (J + F.ell)
  sourcePerm : Fin n → P.Permutations (J + F.ell)
  targetPerm : Fin n → P.Permutations (J + F.ell)
  pattern : Fin n → Fin A.patternCount
  free : Fin n → P.Aux J

instance (A : Model F P J m) (n : ℕ) : Fintype (ResiduePath A n) := by
  classical
  exact Fintype.ofEquiv
    ((Fin (n + 1) → P.Labels (J + F.ell)) ×
      (Fin n → P.Permutations (J + F.ell)) ×
      (Fin n → P.Permutations (J + F.ell)) ×
      (Fin n → Fin A.patternCount) × (Fin n → P.Aux J))
    { toFun := fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
      invFun := fun Q => ⟨Q.labels, Q.sourcePerm, Q.targetPerm, Q.pattern, Q.free⟩
      left_inv := fun v => by rcases v with ⟨a, b, c, d, e⟩; rfl
      right_inv := fun Q => by cases Q; rfl }

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def source (i : Fin n) : P.Labels (J + F.ell) := P.act (Q.sourcePerm i) (Q.labels i.castSucc)
def target (i : Fin n) : P.Labels (J + F.ell) := P.act (Q.targetPerm i) (Q.labels i.succ)
def step (i : Fin n) : ℤ := edgeDelta A (A.pattern (Q.pattern i)) (edgeForward i) (Q.source i) (Q.free i)
def offset (i : Fin (n + 1)) : ℤ := ∑ e : Fin n, if e.val < i.val then Q.step e else 0

def active (i : Fin (n + 1)) : Finset ℕ :=
  Finset.univ.biUnion (fun g : P.Group => Finset.univ.image (fun h => (Q.labels i g h).val))

def Valid : Prop :=
  (∀ i g, Function.Injective (Q.labels i g)) ∧
  (∀ i, (A.pattern (Q.pattern i)).compatible (Q.source i) (Q.target i) ∧
    (A.pattern (Q.pattern i)).ban (Q.source i) (Q.target i) (Q.free i))

def edgeCoefficient (theta : ℝ) (i : Fin n) : ℂ :=
  let ν := A.pattern (Q.pattern i)
  let D := ν.D (Q.source i) (Q.free i)
  let uBig : P.BigAux J := fun g => Q.free i g.val
  let z := ν.coefficient (P.restrictBig (Q.source i)) (P.restrictBig (Q.target i)) uBig *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig (Q.target i)) (P.restrictBig (Q.source i)) uBig *
    imaginaryPower D A.zeta)
  (edgeSymmetryFactor P (J + F.ell) * ν.auxMass (Q.free i) * ν.physicalTargetMass : ℝ) *
    (if edgeForward i then z else zr) * phase (theta * (Q.step i : ℝ))

def Weight (theta : ℝ) : ℂ :=
  (P.markMass (J + F.ell) : ℂ) * (∏ i, Q.edgeCoefficient theta i) *
    (P.residueExpectation n (visitQ F.q n) Q.offset Q.active : ℂ)

theorem offset_zero : Q.offset 0 = 0 := by
  simp [offset]

theorem active_subset (i : Fin (n + 1)) : Q.active i ⊆ P.allPrimes := by
  intro p hp
  obtain ⟨g, _, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (Q.labels i g h).property⟩

theorem active_card_le (i : Fin (n + 1)) : (Q.active i).card ≤ (J + F.ell) * P.count := by
  calc
    _ ≤ ∑ g : P.Group, (Finset.univ.image (fun h => (Q.labels i g h).val)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _g : P.Group, (J + F.ell) := by
      apply Finset.sum_le_sum
      intro g _
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin (J + F.ell))))
        (f := fun h => (Q.labels i g h).val)
    _ = _ := by simp [PrimeGroups.Group, Nat.mul_comm]

end ResiduePath

/-- All orientations, permutations, patterns and free draws remain inside this sum. -/
def residueExpression (A : Model F P J m) (n : ℕ) (theta : ℝ) : ℂ :=
  ∑ Q : ResiduePath A n, if Q.Valid then Q.Weight theta else 0


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.HistoryProjection
section
/-! Forgetting a distinct memory history gives a compatible physical label path. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem smallPhysical_act_iff {M : ℕ} (y : P.SmallResidues) (π : P.Permutations M) (a : P.Labels M) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  constructor
  · intro hs g
    constructor
    · intro i j he
      have he' : (P.act π a) g.val ((π g.val).symm i) = (P.act π a) g.val ((π g.val).symm j) := by
        simpa only [PrimeGroups.act, Equiv.apply_symm_apply] using he
      exact (π g.val).symm.injective ((hs g).1 he')
    · intro i
      have he : (P.act π a) g.val ((π g.val).symm i) = a g.val i := by
        simp [PrimeGroups.act]
      exact Eq.mp (congrArg (fun p : P.Prime g.val => y g p = 0) he)
        ((hs g).2 ((π g.val).symm i))
  · intro hs g
    exact ⟨(hs g).1.comp (π g.val).injective, fun i => (hs g).2 (π g.val i)⟩

theorem translateSmallResidues_zero (y : P.SmallResidues) : translateSmallResidues 0 y = y := by
  funext g p
  simp [translateSmallResidues]

theorem translateSmallResidues_add (delta epsilon : ℤ) (y : P.SmallResidues) :
    translateSmallResidues (delta + epsilon) y =
      translateSmallResidues epsilon (translateSmallResidues delta y) := by
  funext g p
  simp only [translateSmallResidues, Int.cast_add, add_assoc]

theorem residuePath_offset_succ {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n) (i : Fin n) :
    Q.offset i.succ = Q.offset i.castSucc + Q.step i := by
  simpa only [ResiduePath.offset, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff] using
    sum_fin_through n Q.step i

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def toResiduePath : ResiduePath A n where
  labels := fun i => (H.before i).2.1
  sourcePerm := fun i => (H.edge i).1
  targetPerm := fun i => (H.edge i).2.1
  pattern := fun i => (H.edge i).2.2.1
  free := fun i => (H.edge i).2.2.2.1

theorem smallPhysical_before (hn : 0 < n) (hH : H.Valid) (i : Fin (n + 1)) :
    P.smallPhysical (H.before i).1 (H.before i).2.1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · let e : Fin n := ⟨0, hn⟩
    have hs := (hH.2.2.2 e).1.1
    have hp : P.smallPhysical (H.after 0).1 (H.after 0).2.1 :=
      (smallPhysical_act_iff (H.after 0).1 (H.edge e).1 (H.after 0).2.1).mp hs
    rw [(hH.2.2.1 0).1, (hH.2.2.1 0).2.1]
    exact hp
  · have hs := (hH.2.2.2 j).1.2.1
    exact (smallPhysical_act_iff (H.before j.succ).1 (H.edge j).2.1 (H.before j.succ).2.1).mp hs

theorem toResiduePath_valid (hTask : EdgeLiveConservationTask) (hn : 0 < n)
    (hH : H.Valid) (hd : H.DistinctBirths) : H.toResiduePath.Valid := by
  constructor
  · intro i g
    by_cases hg : P.big g = true
    · exact (H.big_active_injective hTask hH hd i ⟨g, hg⟩).1
    · have hs : P.big g = false := by cases he : P.big g <;> simp_all
      exact (H.smallPhysical_before hn hH i ⟨g, hs⟩).1
  · intro i
    dsimp only [toResiduePath, ResiduePath.source, ResiduePath.target]
    rw [(hH.2.2.1 i.castSucc).2.1]
    exact ⟨(hH.2.2.2 i).1.2.2.1, (hH.2.2.2 i).1.2.2.2.1⟩

theorem toResiduePath_valid_of_distinct (hn : 0 < n) (hH : H.Valid) (hd : H.DistinctBirths) :
    H.toResiduePath.Valid := H.toResiduePath_valid EdgeLiveConservationTask_proof hn hH hd

theorem small_residue_step (hH : H.Valid) (i : Fin n) :
    (H.before i.succ).1 = translateSmallResidues (H.toResiduePath.step i) (H.before i.castSucc).1 := by
  have he := (hH.2.2.2 i).1.2.2.2.2.1
  dsimp only [permuteActive] at he
  rw [← (hH.2.2.1 i.castSucc).1, ← (hH.2.2.1 i.castSucc).2.1] at he
  exact he

theorem small_residue_translation (hH : H.Valid) (i : Fin (n + 1)) :
    (H.before i).1 = translateSmallResidues (H.toResiduePath.offset i) (H.before 0).1 := by
  induction i using Fin.induction with
  | zero => rw [ResiduePath.offset_zero, translateSmallResidues_zero]
  | succ i ih =>
      calc
        _ = translateSmallResidues (H.toResiduePath.step i) (H.before i.castSucc).1 := H.small_residue_step hH i
        _ = translateSmallResidues (H.toResiduePath.step i)
            (translateSmallResidues (H.toResiduePath.offset i.castSucc) (H.before 0).1) :=
          congrArg (translateSmallResidues (H.toResiduePath.step i)) ih
        _ = translateSmallResidues (H.toResiduePath.offset i.castSucc + H.toResiduePath.step i) (H.before 0).1 :=
          (translateSmallResidues_add _ _ _).symm
        _ = _ := by rw [residuePath_offset_succ]

end MemoryHistory


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.HistoryFinite
section
/-! Distinct birth histories have bounded memory independently of ghost batches. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem multiset_card_sum {α ι : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Multiset.card_add]

theorem group_prime_mem_all (g : P.Group) (p : P.Prime g) : p.val ∈ P.allPrimes :=
  Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, p.property⟩

/-- A bounded multiset over a finite alphabet is the image of a bounded
ordered-list representation. This keeps diagonal multiplicities. -/
theorem bounded_multiset_finite (α : Type*) [Finite α] (B : ℕ) :
    Finite {z : Multiset α // z.card ≤ B} := by
  classical
  let mk : (Σ b : Fin (B + 1), Fin b.val → α) → {z : Multiset α // z.card ≤ B} :=
    fun v => ⟨(List.ofFn v.2 : Multiset α), by simpa using Nat.le_of_lt_succ v.1.isLt⟩
  apply Finite.of_surjective mk
  intro z
  let v : List.Vector α z.val.card := ⟨z.val.toList, Multiset.length_toList z.val⟩
  refine ⟨⟨⟨z.val.card, Nat.lt_succ_of_le z.property⟩, v.get⟩, ?_⟩
  apply Subtype.ext
  change (List.ofFn v.get : Multiset α) = z.val
  rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  exact Multiset.coe_toList z.val

abbrev BoundedMemoryState (P : PrimeGroups) (M B : ℕ) :=
  {s : P.MemoryState M // P.memorySize s ≤ B}

theorem bounded_memoryState_finite (P : PrimeGroups) (M B : ℕ) :
    Finite (BoundedMemoryState P M B) := by
  classical
  letI (g : P.BigGroup) : Finite {z : P.Memory g.val // z.card ≤ B} :=
    bounded_multiset_finite (P.Particle g.val) B
  let enc : BoundedMemoryState P M B →
      P.SmallResidues × P.Labels M × ((g : P.BigGroup) → {z : P.Memory g.val // z.card ≤ B}) :=
    fun s => (s.val.1, s.val.2.1, fun g => ⟨s.val.2.2 g, by
      have hg : (s.val.2.2 g).card ≤ P.memorySize s.val := by
        unfold PrimeGroups.memorySize
        exact Finset.single_le_sum (f := fun h => (s.val.2.2 h).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
      exact hg.trans s.property⟩)
  apply Finite.of_injective enc
  intro s t he
  apply Subtype.ext
  have hy : s.val.1 = t.val.1 := congrArg (fun z => z.1) he
  have ha : s.val.2.1 = t.val.2.1 := congrArg (fun z => z.2.1) he
  have hz : s.val.2.2 = t.val.2.2 := by
    funext g
    exact congrArg (fun z => (z.2.2 g).val) he
  exact Prod.ext hy (Prod.ext ha hz)

abbrev BoundedHistoryData (A : Model F P J m) (n B : ℕ) :=
  Σ before : Fin (n + 1) → BoundedMemoryState P (J + F.ell) B,
    Σ after : Fin (n + 1) → BoundedMemoryState P (J + F.ell) B,
      ((i : Fin (n + 1)) → GhostChoice (before i).val (after i).val) ×
        ((i : Fin n) → EdgeChoice A (after i.castSucc).val)

theorem truncated_history_finite (A : Model F P J m) (n B : ℕ) :
    Finite {H : MemoryHistory A n // H.Truncated B} := by
  classical
  letI : Finite (BoundedMemoryState P (J + F.ell) B) := bounded_memoryState_finite P _ B
  letI : Fintype (BoundedMemoryState P (J + F.ell) B) := Fintype.ofFinite _
  letI (s t : P.MemoryState (J + F.ell)) : Fintype (GhostChoice s t) := inferInstance
  letI (s : P.MemoryState (J + F.ell)) : Fintype (EdgeChoice A s) := inferInstance
  letI : Fintype (BoundedHistoryData A n B) := by
    unfold BoundedHistoryData
    infer_instance
  let mk : BoundedHistoryData A n B → {H : MemoryHistory A n // H.Truncated B} :=
    fun d => ⟨⟨(fun i => (d.1 i).val), (fun i => (d.2.1 i).val), d.2.2.1, d.2.2.2⟩,
      fun i => ⟨(d.1 i).property, (d.2.1 i).property⟩⟩
  apply Finite.of_surjective mk
  intro H
  refine ⟨⟨(fun i => ⟨H.val.before i, (H.property i).1⟩),
    (fun i => ⟨H.val.after i, (H.property i).2⟩), H.val.ghost, H.val.edge⟩, ?_⟩
  apply Subtype.ext
  rfl

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem ghostBirthValues_card (i : Fin (n + 1)) : (H.ghostBirthValues i).card = ghostBirthCount (H.ghost i) := by
  simp [ghostBirthValues, multiset_card_sum, ghostBirthCount]

theorem totalGhostBirths_le_card : H.totalGhostBirths ≤ H.birthValues.card := by
  simp only [birthValues, Multiset.card_add, multiset_card_sum, H.ghostBirthValues_card, totalGhostBirths]
  omega

theorem birthValues_subset_allprimes : H.birthValues ⊆ P.allPrimes.val := by
  intro p hp
  simp only [birthValues, Multiset.mem_add] at hp
  rcases hp with (hp | hp) | hp
  · simp only [initialBirthValues, Multiset.mem_sum, Finset.mem_univ, true_and,
      Multiset.mem_singleton] at hp
    obtain ⟨g, i, rfl⟩ := hp
    exact group_prime_mem_all g.val ((H.before 0).2.1 g.val i)
  · simp only [Multiset.mem_sum, Finset.mem_univ, true_and, ghostBirthValues,
      Multiset.mem_singleton] at hp
    obtain ⟨i, g, h, rfl⟩ := hp
    exact group_prime_mem_all g.val ((H.ghost i).2.2 g h)
  · simp only [Multiset.mem_sum, Finset.mem_univ, true_and, freshBirthValues,
      Multiset.mem_singleton] at hp
    obtain ⟨i, g, h, _, rfl⟩ := hp
    exact group_prime_mem_all g.val ((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h)

theorem birthValues_card_le (hH : H.DistinctBirths) : H.birthValues.card ≤ P.allPrimes.card := by
  have he : H.birthValues ≤ P.allPrimes.val :=
    (Multiset.le_iff_subset hH).mpr H.birthValues_subset_allprimes
  exact Multiset.card_le_card he

/-- This bound makes the exact distinct-history sum a finite object.
Actual finiteness of the history index type is proved separately. -/
theorem distinct_truncated (hH : H.Valid) (hd : H.DistinctBirths) :
    H.Truncated (P.allPrimes.card + n * ((J + F.ell) * Fintype.card P.BigGroup)) := by
  intro i
  have hb := H.size_le_births_stores hH i
  have ht := H.totalGhostBirths_le_card.trans (H.birthValues_card_le hd)
  have hi : i.val ≤ n := by omega
  have hc := Nat.mul_le_mul_right ((J + F.ell) * Fintype.card P.BigGroup) hi
  constructor <;> omega

theorem valid_distinct_finite (A : Model F P J m) (n : ℕ) :
    Finite {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths} := by
  classical
  let B := P.allPrimes.card + n * ((J + F.ell) * Fintype.card P.BigGroup)
  letI := truncated_history_finite A n B
  let enc : {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths} →
      {H : MemoryHistory A n // H.Truncated B} :=
    fun H => ⟨H.val, H.val.distinct_truncated H.property.1 H.property.2⟩
  apply Finite.of_injective enc
  intro H K he
  apply Subtype.ext
  exact congrArg (fun z : {H : MemoryHistory A n // H.Truncated B} => z.val) he

end MemoryHistory

theorem distinct_history_hasFiniteSupport {β : Type*} [Zero β]
    (A : Model F P J m) (n : ℕ) (f : MemoryHistory A n → β) :
    Function.HasFiniteSupport (fun H => if H.Valid ∧ H.DistinctBirths then f H else 0) := by
  letI : Finite {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths} :=
    MemoryHistory.valid_distinct_finite A n
  have hf : Set.Finite {H : MemoryHistory A n | H.Valid ∧ H.DistinctBirths} :=
    @Set.toFinite (MemoryHistory A n) {H | H.Valid ∧ H.DistinctBirths}
      (MemoryHistory.valid_distinct_finite A n)
  apply hf.subset
  intro H hH
  change (if H.Valid ∧ H.DistinctBirths then f H else 0) ≠ 0 at hH
  by_contra hn
  exact hH (ite_eq_right hn)

theorem distinctMemoryExpression_summable (A : Model F P J m) (n : ℕ) (rho theta : ℝ) :
    Summable (fun H : MemoryHistory A n => if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0) :=
  summable_of_hasFiniteSupport (distinct_history_hasFiniteSupport A n (fun H => H.Weight rho theta))

theorem distinctMemoryExpression_abs_summable (A : Model F P J m) (n : ℕ) (rho theta : ℝ) :
    Summable (fun H : MemoryHistory A n => if H.Valid ∧ H.DistinctBirths then ‖H.Weight rho theta‖ else 0) :=
  summable_of_hasFiniteSupport (distinct_history_hasFiniteSupport A n (fun H => ‖H.Weight rho theta‖))

abbrev ValidDistinctHistory (A : Model F P J m) (n : ℕ) :=
  {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths}

instance (A : Model F P J m) (n : ℕ) : Finite (ValidDistinctHistory A n) :=
  MemoryHistory.valid_distinct_finite A n

instance (A : Model F P J m) (n : ℕ) : Fintype (ValidDistinctHistory A n) := Fintype.ofFinite _

theorem distinctMemoryExpression_eq_finite_sum (A : Model F P J m) (n : ℕ) (rho theta : ℝ) :
    distinctMemoryExpression A n rho theta = ∑ H : ValidDistinctHistory A n, H.val.Weight rho theta := by
  have hs : Function.support (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0) ⊆
      {H | H.Valid ∧ H.DistinctBirths} := by
    intro H hH
    change (if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0) ≠ 0 at hH
    by_contra hn
    exact hH (ite_eq_right hn)
  unfold distinctMemoryExpression
  rw [← tsum_subtype_eq_of_support_subset hs]
  change (∑' H : ValidDistinctHistory A n,
    if H.val.Valid ∧ H.val.DistinctBirths then H.val.Weight rho theta else 0) = _
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro H _
  exact ite_eq_left H.property


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.HistoryAnchors
section
/-! Each distinct birth fixes one prime's congruence anchor for its entire lifespan. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def birthBound (_H : MemoryHistory A n) : ℕ := P.allPrimes.card + n * ((J + F.ell) * Fintype.card P.BigGroup)

def birthOffset : BirthAddress P (J + F.ell) n H.birthBound → ℤ
  | .inl _ => 0
  | .inr (.inl (i, _, _)) => H.toResiduePath.offset i.succ
  | .inr (.inr (i, _, _)) => H.toResiduePath.offset i

def anchorOffset (p : ℕ) : ℤ :=
  if h : ∃ a : BirthAddress P (J + F.ell) n H.birthBound,
      H.addressPerformed H.birthBound a ∧ H.addressValue H.birthBound a = p then
    H.birthOffset (Classical.choose h)
  else 0

/-- Distinctness makes this choice independent of the witness. -/
theorem anchorOffset_eq_birth (hH : H.Valid) (hd : H.DistinctBirths)
    (a : BirthAddress P (J + F.ell) n H.birthBound) (p : ℕ)
    (ha : H.addressPerformed H.birthBound a) (hp : H.addressValue H.birthBound a = p) :
    H.anchorOffset p = H.birthOffset a := by
  have hx : ∃ a : BirthAddress P (J + F.ell) n H.birthBound,
      H.addressPerformed H.birthBound a ∧ H.addressValue H.birthBound a = p := ⟨a, ha, hp⟩
  rw [anchorOffset, dite_eq_left hx]
  have hs := Classical.choose_spec hx
  have ht : H.Truncated H.birthBound := H.distinct_truncated hH hd
  have hi := (H.distinctBirths_iff_addresses H.birthBound ht).mp hd
  have he : Classical.choose hx = a := hi
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) (hs.2.trans hp.symm)
  exact congrArg H.birthOffset he

theorem anchorOffset_initial (hH : H.Valid) (hd : H.DistinctBirths) (g : P.BigGroup) (i : Fin (J + F.ell)) :
    H.anchorOffset ((H.before 0).2.1 g.val i).val = 0 :=
  H.anchorOffset_eq_birth hH hd (.inl (g, i)) _ True.intro rfl

/-- All big active and pending coordinates keep the same unique birth anchor. -/
def AnchorInvariant (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)) : Prop :=
  (∀ g : P.BigGroup, ∀ j : Fin (J + F.ell),
    (H.toResiduePath.offset i : ZMod (s.2.1 g.val j).val) =
      (H.anchorOffset (s.2.1 g.val j).val : ZMod (s.2.1 g.val j).val)) ∧
  (∀ g : P.BigGroup, ∀ z ∈ s.2.2 g,
    z.2 = ((H.toResiduePath.offset i - H.anchorOffset z.1.val : ℤ) : ZMod z.1.val))

theorem anchorInvariant_initial (hH : H.Valid) (hd : H.DistinctBirths) : H.AnchorInvariant 0 (H.before 0) := by
  constructor
  · intro g j
    rw [ResiduePath.offset_zero, H.anchorOffset_initial hH hd]
  · intro g z hz
    rw [hH.1 g] at hz
    have hz' : False := by simpa using hz
    exact hz'.elim

end MemoryHistory

/-- Structural forward correctness of the residue anchors. No analytic bounds,
step-size asymptotics, or auxiliary label laws enter this task. -/
def HistoryAnchorTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (H : MemoryHistory A n), H.Valid → H.DistinctBirths →
      ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i)


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanLifecycle
section
/-! Finite prime lifespans and their before/after ghost occupancy. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

abbrev PrimeSpan (n : ℕ) := Option (Fin (n + 1) × Fin (n + 1))

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def activeVisits (g : P.BigGroup) (p : P.Prime g.val) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => ∃ j : Fin (J + F.ell), Q.labels i g.val j = p)

def spanValid (g : P.BigGroup) (p : P.Prime g.val) : PrimeSpan n → Prop
  | none => Q.activeVisits g p = ∅
  | some (birth, stop) =>
      birth ≤ stop ∧ (Q.activeVisits g p = ∅ → birth < stop) ∧
      (∀ i ∈ Q.activeVisits g p, birth ≤ i ∧ i ≤ stop) ∧
      ((Q.offset stop - Q.offset birth : ℤ) : ZMod p.val) = 0 ∧
      (∀ i ∈ Q.activeVisits g p, ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0)

def pendingBefore (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n) (i : Fin (n + 1)) : Prop :=
  match span with
  | none => False
  | some (birth, stop) => birth < i ∧ i ≤ stop ∧ i ∉ Q.activeVisits g p

def pendingAfter (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n) (i : Fin (n + 1)) : Prop :=
  match span with
  | none => False
  | some (birth, stop) => birth ≤ i ∧ i < stop ∧ i ∉ Q.activeVisits g p

def ghostBirthAt (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n) (i : Fin (n + 1)) : Prop :=
  match span with
  | none => False
  | some (birth, _) => birth = i ∧ i ∉ Q.activeVisits g p

def ghostStopAt (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n) (i : Fin (n + 1)) : Prop :=
  match span with
  | none => False
  | some (_, stop) => stop = i ∧ i ∉ Q.activeVisits g p

def spanAnchor : PrimeSpan n → ℤ
  | none => 0
  | some (birth, _) => Q.offset birth

/-- Original marks charge once per maximal consecutive active run. -/
def activeRunStarts (g : P.BigGroup) (p : P.Prime g.val) : Finset (Fin (n + 1)) :=
  (Q.activeVisits g p).filter (fun i => ¬ ∃ j ∈ Q.activeVisits g p, j.val + 1 = i.val)

def spanWeight (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n) : ℝ :=
  match span with
  | none => if Q.activeVisits g p = ∅ then 1 else 0
  | some (birth, stop) =>
      if Q.spanValid g p span then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ *
        (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth) *
        (if stop ∈ Q.activeVisits g p then 1 else -eta F n stop) *
        ∏ i ∈ Finset.univ.filter (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p),
          (1 - eta F n i * if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0)
      else 0

end ResiduePath

abbrev LifespanAssignment (P : PrimeGroups) (n : ℕ) := (g : P.BigGroup) → P.Prime g.val → PrimeSpan n

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def lifespanValid (S : LifespanAssignment P n) : Prop := ∀ g p, Q.spanValid g p (S g p)

def memoryBefore (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) : P.Memory g.val :=
  ∑ p : P.Prime g.val, if Q.pendingBefore g p (S g p) i then
    {(⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)} else 0

def memoryAfter (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) : P.Memory g.val :=
  ∑ p : P.Prime g.val, if Q.pendingAfter g p (S g p) i then
    {(⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)} else 0

def stateBefore (S : LifespanAssignment P n) (y : P.SmallResidues) (i : Fin (n + 1)) :
    P.MemoryState (J + F.ell) :=
  (translateSmallResidues (Q.offset i) y, Q.labels i, Q.memoryBefore S i)

def stateAfter (S : LifespanAssignment P n) (y : P.SmallResidues) (i : Fin (n + 1)) :
    P.MemoryState (J + F.ell) :=
  (translateSmallResidues (Q.offset i) y, Q.labels i, Q.memoryAfter S i)

def pendingBeforePrimes (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) : Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p => Q.pendingBefore g p (S g p) i)

def pendingAfterPrimes (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) : Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p => Q.pendingAfter g p (S g p) i)

def ghostBirthPrimes (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) : Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p => Q.ghostBirthAt g p (S g p) i)

def ghostStopPrimes (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) : Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p => Q.ghostStopAt g p (S g p) i)

theorem memoryBefore_eq_map (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    Q.memoryBefore S i g = (Q.pendingBeforePrimes S i g).val.map
      (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  rw [memoryBefore, ← Finset.sum_filter, sum_singletons_eq_map]
  rfl

theorem memoryAfter_eq_map (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    Q.memoryAfter S i g = (Q.pendingAfterPrimes S i g).val.map
      (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  rw [memoryAfter, ← Finset.sum_filter, sum_singletons_eq_map]
  rfl

theorem pendingPrimes_memoryBefore (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    pendingPrimes (Q.memoryBefore S i g) = (Q.pendingBeforePrimes S i g).val := by
  rw [memoryBefore_eq_map]
  simp only [pendingPrimes, Multiset.map_map]
  exact Multiset.map_id _

theorem pendingPrimes_memoryAfter (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    pendingPrimes (Q.memoryAfter S i g) = (Q.pendingAfterPrimes S i g).val := by
  rw [memoryAfter_eq_map]
  simp only [pendingPrimes, Multiset.map_map]
  exact Multiset.map_id _

theorem memoryBefore_card (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    (Q.memoryBefore S i g).card = (Q.pendingBeforePrimes S i g).card := by
  rw [memoryBefore_eq_map, Multiset.card_map]
  rfl

theorem memoryAfter_card (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    (Q.memoryAfter S i g).card = (Q.pendingAfterPrimes S i g).card := by
  rw [memoryAfter_eq_map, Multiset.card_map]
  rfl


theorem pendingBefore_zero (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n) :
    ¬ Q.pendingBefore g p span 0 := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingBefore]
  · simp [pendingBefore]

theorem pendingAfter_last (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n) :
    ¬ Q.pendingAfter g p span (Fin.last n) := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingAfter]
  · intro hs
    have hlt := hs.2.1
    change n < stop.val at hlt
    have hstop := stop.isLt
    omega

theorem memoryBefore_zero (S : LifespanAssignment P n) (g : P.BigGroup) : Q.memoryBefore S 0 g = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right (Q.pendingBefore_zero g p (S g p))

theorem memoryAfter_last (S : LifespanAssignment P n) (g : P.BigGroup) :
    Q.memoryAfter S (Fin.last n) g = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right (Q.pendingAfter_last g p (S g p))

theorem coincident_span_active (g : P.BigGroup) (p : P.Prime g.val) (birth stop : Fin (n + 1))
    (hs : Q.spanValid g p (some (birth, stop))) (he : birth = stop) : birth ∈ Q.activeVisits g p := by
  have hn : Q.activeVisits g p ≠ ∅ := by
    intro hn
    have hlt := hs.2.1 hn
    rw [he] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have hc := hs.2.2.1 i hi
  have hie : i = birth := le_antisymm (he.symm ▸ hc.2) hc.1
  exact hie ▸ hi

/-- Termination uses old pending particles; a new ghost starts only afterwards. -/
theorem ghost_occupancy_update (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n)
    (hs : Q.spanValid g p span) (i : Fin (n + 1)) :
    ((Q.pendingBefore g p span i ∧ ¬ Q.ghostStopAt g p span i) ∨ Q.ghostBirthAt g p span i) ↔
      Q.pendingAfter g p span i := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt]
  · by_cases hi : i ∈ Q.activeVisits g p
    · simp [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt, hi]
    · have hord := hs.1
      have hbad : ¬ (birth = stop ∧ birth = i) := by
        rintro ⟨he, rfl⟩
        exact hi (Q.coincident_span_active g p birth stop hs he)
      simp only [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt, hi, not_false_eq_true, and_true]
      omega

theorem ghostBirthPrimes_subset (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) : Q.ghostBirthPrimes S i g ⊆ Q.pendingAfterPrimes S i g := by
  intro p hp
  have hb := (Finset.mem_filter.mp hp).2
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, (Q.ghost_occupancy_update g p (S g p) (hS g p) i).mp (Or.inr hb)⟩

theorem ghostStopPrimes_subset (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) : Q.ghostStopPrimes S i g ⊆ Q.pendingBeforePrimes S i g := by
  intro p hp
  have hb := (Finset.mem_filter.mp hp).2
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostStopAt] at hb
  · rw [he] at hs hb
    change stop = i ∧ i ∉ Q.activeVisits g p at hb
    obtain ⟨rfl, hnot⟩ := hb
    have hne : birth ≠ stop := by
      intro heq
      exact hnot (heq ▸ Q.coincident_span_active g p birth stop hs heq)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [he]
    exact ⟨lt_of_le_of_ne hs.1 hne, le_refl _, hnot⟩

theorem ghostBirthPrimes_card_le (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) : (Q.ghostBirthPrimes S i g).card ≤ (Q.memoryAfter S i g).card := by
  rw [memoryAfter_card]
  exact Finset.card_le_card (Q.ghostBirthPrimes_subset S hS i g)


end ResiduePath


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.PrimeIndices
section
/-! Prime lookup in a memory with no repeated prime values. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

theorem pendingPrimes_enumeration {g : P.Group} (z : P.Memory g) :
    pendingPrimes z = (Finset.univ : Finset (Fin z.card)).val.map (fun i => (memoryEntry z i).1) := by
  have he := congrArg pendingPrimes (memoryEntry_enumeration z)
  simpa only [pendingPrimes, Multiset.map_map, Function.comp_def] using he.symm

theorem memoryEntry_mem {g : P.Group} (z : P.Memory g) (i : Fin z.card) : memoryEntry z i ∈ z := by
  have he : memoryEntry z i ∈ (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rwa [memoryEntry_enumeration] at he

theorem pendingPrime_mem_iff {g : P.Group} (z : P.Memory g) (p : P.Prime g) :
    p ∈ pendingPrimes z ↔ ∃ i : Fin z.card, (memoryEntry z i).1 = p := by
  rw [pendingPrimes_enumeration]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]

theorem memoryEntry_prime_injective {g : P.Group} (z : P.Memory g) (hz : (pendingPrimes z).Nodup) :
    Function.Injective (fun i : Fin z.card => (memoryEntry z i).1) := by
  rw [pendingPrimes_enumeration] at hz
  intro i j he
  exact Multiset.inj_on_of_nodup_map hz i (Finset.mem_univ i) j (Finset.mem_univ j) he

def primeIndex {g : P.Group} (z : P.Memory g) (p : P.Prime g) (hp : p ∈ pendingPrimes z) : Fin z.card :=
  Classical.choose ((pendingPrime_mem_iff z p).mp hp)

theorem primeIndex_spec {g : P.Group} (z : P.Memory g) (p : P.Prime g) (hp : p ∈ pendingPrimes z) :
    (memoryEntry z (primeIndex z p hp)).1 = p :=
  Classical.choose_spec ((pendingPrime_mem_iff z p).mp hp)

theorem primeIndex_unique {g : P.Group} (z : P.Memory g) (hz : (pendingPrimes z).Nodup)
    (p : P.Prime g) (hp : p ∈ pendingPrimes z) (i : Fin z.card) (hi : (memoryEntry z i).1 = p) :
    primeIndex z p hp = i :=
  memoryEntry_prime_injective z hz ((primeIndex_spec z p hp).trans hi.symm)

theorem primeIndex_injective {g : P.Group} (z : P.Memory g) :
    Function.Injective (fun p : {p : P.Prime g // p ∈ pendingPrimes z} => primeIndex z p.val p.property) := by
  intro p q he
  apply Subtype.ext
  calc
    p.val = (memoryEntry z (primeIndex z p.val p.property)).1 := (primeIndex_spec z p.val p.property).symm
    _ = (memoryEntry z (primeIndex z q.val q.property)).1 := congrArg (fun i => (memoryEntry z i).1) he
    _ = q.val := primeIndex_spec z q.val q.property

theorem deleteMemoryIndices_filter {g : P.Group} (z : P.Memory g) (R : P.Particle g → Prop) :
    deleteMemoryIndices z (Finset.univ.filter (fun i => R (memoryEntry z i))) =
      z.filter (fun u => ¬ R u) := by
  have hs : (Finset.univ : Finset (Fin z.card)) \ Finset.univ.filter (fun i => R (memoryEntry z i)) =
      Finset.univ.filter (fun i => ¬ R (memoryEntry z i)) := by
    ext i
    simp
  rw [deleteMemoryIndices_eq_map, hs]
  calc
    _ = ((Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z)).filter (fun u => ¬ R u) := by
      rw [Multiset.filter_map]
      rfl
    _ = _ := by rw [memoryEntry_enumeration]


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanGhost
section
/-! The visit choices reconstructed from finite prime lifespans. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

theorem memoryBefore_member_form (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (z : P.Particle g.val) (hz : z ∈ Q.memoryBefore S i g) :
    ∃ p ∈ Q.pendingBeforePrimes S i g,
      z = (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) := by
  have he := Q.memoryBefore_eq_map S i g
  have hm := Eq.mp (congrArg (fun m : P.Memory g.val => z ∈ m) he) hz
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp hm
  exact ⟨p, hp, he.symm⟩

def ghostBatchLabels (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (h : Fin (Q.ghostBirthPrimes S i g).card) : P.Prime g.val :=
  (Q.ghostBirthPrimes S i g).toList.get ⟨h.val, by simpa using h.isLt⟩

theorem ghostBatchLabels_enumeration (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    List.ofFn (Q.ghostBatchLabels S i g) = (Q.ghostBirthPrimes S i g).toList := by
  let v : List.Vector (P.Prime g.val) (Q.ghostBirthPrimes S i g).card :=
    ⟨(Q.ghostBirthPrimes S i g).toList, Finset.length_toList _⟩
  have he : Q.ghostBatchLabels S i g = v.get := by funext h; rfl
  rw [he, ← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  rfl

theorem ghostBatch_eq_map (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    zeroBirthBatch (Q.ghostBatchLabels S i g) = (Q.ghostBirthPrimes S i g).val.map
      (fun p => (⟨p, 0⟩ : P.Particle g.val)) := by
  unfold zeroBirthBatch
  rw [List.ofFn_comp' (Q.ghostBatchLabels S i g) (fun p => (⟨p, 0⟩ : P.Particle g.val))]
  rw [Q.ghostBatchLabels_enumeration]
  rw [← Multiset.map_coe, Finset.coe_toList]

def ghostTerminationIndices (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    Finset (Fin (Q.memoryBefore S i g).card) :=
  Finset.univ.filter (fun h => (memoryEntry (Q.memoryBefore S i g) h).1 ∈ Q.ghostStopPrimes S i g)

def reconstructedGhostChoice (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (y : P.SmallResidues) (i : Fin (n + 1)) : GhostChoice (Q.stateBefore S y i) (Q.stateAfter S y i) :=
  ⟨Q.ghostTerminationIndices S i,
    ⟨(fun g : P.BigGroup => (⟨(Q.ghostBirthPrimes S i g).card,
      Nat.lt_succ_of_le (Q.ghostBirthPrimes_card_le S hS i g)⟩ : Fin ((Q.memoryAfter S i g).card + 1))),
      Q.ghostBatchLabels S i⟩⟩

theorem ghostStop_residue_zero (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) (p : P.Prime g.val) (hp : p ∈ Q.ghostStopPrimes S i g) :
    ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 := by
  have hb := (Finset.mem_filter.mp hp).2
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostStopAt] at hb
  · rw [he] at hb hs
    obtain ⟨rfl, _⟩ := hb
    exact hs.2.2.2.1

theorem ghostTerminationIndices_zero (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    Q.ghostTerminationIndices S i g ⊆ zeroMemoryIndices (Q.memoryBefore S i g) := by
  intro h hh
  have hs := (Finset.mem_filter.mp hh).2
  have hm := Q.memoryBefore_member_form S i g (memoryEntry (Q.memoryBefore S i g) h)
    (memoryEntry_mem (Q.memoryBefore S i g) h)
  obtain ⟨p, _, he⟩ := hm
  have hp : p ∈ Q.ghostStopPrimes S i g := by simpa only [he] using hs
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [he]
  exact Q.ghostStop_residue_zero S hS i g p hp


theorem ghost_pending_sets (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g) ∪ Q.ghostBirthPrimes S i g =
      Q.pendingAfterPrimes S i g := by
  ext p
  simp only [Finset.mem_union, Finset.mem_sdiff, pendingBeforePrimes, pendingAfterPrimes,
    ghostStopPrimes, ghostBirthPrimes, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Q.ghost_occupancy_update g p (S g p) (hS g p) i

theorem ghost_pending_disjoint (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    Disjoint (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g) (Q.ghostBirthPrimes S i g) := by
  apply Finset.disjoint_left.mpr
  intro p hp hb
  have hpre := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hborn := (Finset.mem_filter.mp hb).2
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, pendingBefore] at hpre
  · rw [he] at hpre hborn
    obtain ⟨rfl, _⟩ := hborn
    exact lt_irrefl _ hpre.1

theorem ghostBorn_particle_zero (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (p : P.Prime g.val) (hp : p ∈ Q.ghostBirthPrimes S i g) :
    (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) = ⟨p, 0⟩ := by
  have hb := (Finset.mem_filter.mp hp).2
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostBirthAt] at hb
  · rw [he] at hb
    obtain ⟨rfl, _⟩ := hb
    simp only [he, spanAnchor, sub_self, Int.cast_zero]

theorem ghostDeleted_eq_map (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    deleteMemoryIndices (Q.memoryBefore S i g) (Q.ghostTerminationIndices S i g) =
      (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g).val.map
        (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  let R : P.Particle g.val → Prop := fun z => z.1 ∈ Q.ghostStopPrimes S i g
  have hi : Q.ghostTerminationIndices S i g = Finset.univ.filter
      (fun h => R (memoryEntry (Q.memoryBefore S i g) h)) := by
    ext h
    simp only [ghostTerminationIndices, Finset.mem_filter, Finset.mem_univ, true_and, R]
  have hd := deleteMemoryIndices_filter (P := P) (g := g.val) (Q.memoryBefore S i g) R
  rw [hi]
  calc
    _ = (Q.memoryBefore S i g).filter (fun z => ¬ R z) := by
      convert hd using 1
      · congr 1
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · apply Multiset.ext.mpr
        intro z
        by_cases hz : ¬ R z
        · simp only [Multiset.count_filter, ite_eq_left hz]
        · simp only [Multiset.count_filter, ite_eq_right hz]
    _ = _ := by
      rw [memoryBefore_eq_map, Multiset.filter_map]
      change ((Q.pendingBeforePrimes S i g).filter (fun p => p ∉ Q.ghostStopPrimes S i g)).val.map _ = _
      congr 2
      ext p
      simp

theorem reconstructed_ghost_memory (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    deleteMemoryIndices (Q.memoryBefore S i g) (Q.ghostTerminationIndices S i g) +
      zeroBirthBatch (Q.ghostBatchLabels S i g) = Q.memoryAfter S i g := by
  rw [ghostDeleted_eq_map, ghostBatch_eq_map, memoryAfter_eq_map]
  have hb : (Q.ghostBirthPrimes S i g).val.map (fun p => (⟨p, 0⟩ : P.Particle g.val)) =
      (Q.ghostBirthPrimes S i g).val.map
        (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
    apply Multiset.map_congr rfl
    intro p hp
    exact (Q.ghostBorn_particle_zero S i g p hp).symm
  have hu : (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g).val +
      (Q.ghostBirthPrimes S i g).val = (Q.pendingAfterPrimes S i g).val := by
    rw [← Q.ghost_pending_sets S hS i g, Finset.union_val]
    apply Multiset.add_eq_union_iff_disjoint.mpr
    apply Multiset.disjoint_left.mpr
    intro p hp ht
    exact Finset.disjoint_left.mp (Q.ghost_pending_disjoint S i g) hp ht
  rw [hb, ← Multiset.map_add, hu]

theorem reconstructedGhostChoice_valid (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (y : P.SmallResidues) (i : Fin (n + 1)) : ghostChoiceValid (Q.reconstructedGhostChoice S hS y i) := by
  intro g
  exact ⟨Q.ghostTerminationIndices_zero S hS i g, Q.reconstructed_ghost_memory S hS i g⟩

end ResiduePath


end Erdos821.S2Core

end
end

-- Source module Erdos821.Leaves.Arith
section
open scoped BigOperators

namespace Erdos821.Blueprint.Graph

/-- §2 ghost-joint-integral normalization: 1/(k+t)! · C(k+t,t) = 1/k! · 1/t!. -/
theorem ghost_factorial (k t : ℕ) :
    (((k + t).factorial : ℝ)⁻¹ * ((k + t).choose t : ℝ)) =
      (k.factorial : ℝ)⁻¹ * (t.factorial : ℝ)⁻¹ := by
  have hle : t ≤ k + t := Nat.le_add_left t k
  have h := Nat.choose_mul_factorial_mul_factorial hle
  have hsub : k + t - t = k := Nat.add_sub_cancel k t
  rw [hsub] at h
  have hR : ((k + t).choose t : ℝ) * (t.factorial : ℝ) * (k.factorial : ℝ)
      = ((k + t).factorial : ℝ) := by
    exact_mod_cast h
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have ht : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have hkt : ((k + t).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + t))
  field_simp
  linear_combination hR

example : @Erdos821.Blueprint.Graph.ghost_factorial =
    @Erdos821.Blueprint.Graph.ghost_factorial := rfl

/-- §2 edge-factorial-reversal, both retrieval counts. -/
theorem edge_factorial (j a b : ℕ) (ha : a ≤ j) :
    (j.descFactorial a : ℝ) / (j.factorial : ℝ) = ((j - a).factorial : ℝ)⁻¹ ∧
      (((j - a + b).descFactorial b : ℝ) / ((j - a + b).factorial : ℝ)) =
        ((j - a).factorial : ℝ)⁻¹ := by
  have h1 := Nat.factorial_mul_descFactorial ha
  have h1R : ((j - a).factorial : ℝ) * (j.descFactorial a : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast h1
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hja : ((j - a).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - a))
  have hb : b ≤ j - a + b := Nat.le_add_left b (j - a)
  have h2 := Nat.factorial_mul_descFactorial hb
  have hsub : j - a + b - b = j - a := Nat.add_sub_cancel (j - a) b
  rw [hsub] at h2
  have h2R : ((j - a).factorial : ℝ) * ((j - a + b).descFactorial b : ℝ)
      = ((j - a + b).factorial : ℝ) := by
    exact_mod_cast h2
  have hjb : ((j - a + b).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - a + b))
  constructor
  · rw [div_eq_iff hj]
    field_simp
    linear_combination h1R
  · rw [div_eq_iff hjb]
    field_simp
    linear_combination h2R

example : @Erdos821.Blueprint.Graph.edge_factorial =
    @Erdos821.Blueprint.Graph.edge_factorial := rfl

/-- §2 lifespan weights: both birth conventions pay V⁻ʳ/(p·b). -/
theorem lifespan_weight (V p b : ℝ) (r : ℕ) (hr : 0 < r)
    (hV : V ≠ 0) (hp : p ≠ 0) (hb : b ≠ 0) :
    (V * p * b)⁻¹ * (V⁻¹) ^ (r - 1) = V ^ (-(r : ℤ)) / (p * b) ∧
      (p * b)⁻¹ * (V⁻¹) ^ r = V ^ (-(r : ℤ)) / (p * b) := by
  have _hV : V ≠ 0 := hV
  have _hpb : p * b ≠ 0 := mul_ne_zero hp hb
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hVinv_r : (V⁻¹) ^ r = V ^ (-(r : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hsplit : (V * p * b)⁻¹ = V⁻¹ * (p * b)⁻¹ := by
    rw [show V * p * b = V * (p * b) from by ring, mul_inv_rev, mul_comm]
  have hcomb : V⁻¹ * (V⁻¹) ^ (r - 1) = (V⁻¹) ^ r := by
    conv_lhs => rw [mul_comm]
    rw [← pow_succ, hr1]
  constructor
  · rw [hsplit, div_eq_mul_inv, ← hVinv_r]
    calc V⁻¹ * (p * b)⁻¹ * (V⁻¹) ^ (r - 1)
        = (V⁻¹ * (V⁻¹) ^ (r - 1)) * (p * b)⁻¹ := by ring
      _ = (V⁻¹) ^ r * (p * b)⁻¹ := by rw [hcomb]
  · rw [div_eq_mul_inv, ← hVinv_r, mul_comm]

example : @Erdos821.Blueprint.Graph.lifespan_weight =
    @Erdos821.Blueprint.Graph.lifespan_weight := rfl

/-- §2 tilted reciprocal-prime law is uniformly close to the original. -/
theorem tilted_density_bound (p e : ℝ) (hp : 0 < p) (he : 0 ≤ e) (he' : 2 * e ≤ p) :
    0 < 1 - e / p ∧ 1 ≤ (1 - e / p)⁻¹ ∧ (1 - e / p)⁻¹ ≤ 1 + 2 * e / p := by
  have hep_nonneg : 0 ≤ e / p := div_nonneg he (le_of_lt hp)
  have hep_le : e / p ≤ 1 / 2 := by
    rw [div_le_iff₀ hp]
    linarith
  have h1 : 0 < 1 - e / p := by linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [one_le_inv_iff₀]
    exact ⟨h1, by linarith⟩
  · rw [inv_le_iff_one_le_mul₀ h1]
    have hexpand : (1 + 2 * e / p) * (1 - e / p) = 1 + (e / p) * (1 - 2 * (e / p)) := by
      ring
    have h2t : 0 ≤ (e / p) * (1 - 2 * (e / p)) := by
      apply mul_nonneg hep_nonneg
      linarith
    rw [hexpand]
    linarith

example : @Erdos821.Blueprint.Graph.tilted_density_bound =
    @Erdos821.Blueprint.Graph.tilted_density_bound := rfl

/-- §2 compatibility of a prime active at both endpoints. -/
theorem active_both_divides_step (p : ℕ) (n k D : ℤ) (hp : Nat.Prime p)
    (hn : (p : ℤ) ∣ n) (hn' : (p : ℤ) ∣ n + k * D) (hk : ¬ (p : ℤ) ∣ k) :
    (p : ℤ) ∣ D := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hsub : (p : ℤ) ∣ (n + k * D) - n := dvd_sub hn' hn
  have heq : (n + k * D) - n = k * D := by ring
  rw [heq] at hsub
  rw [Prime.dvd_mul hprime] at hsub
  rcases hsub with h | h
  · exact absurd h hk
  · exact h

example : @Erdos821.Blueprint.Graph.active_both_divides_step =
    @Erdos821.Blueprint.Graph.active_both_divides_step := rfl

end Erdos821.Blueprint.Graph

end

-- Source module Erdos821.S2.PhysicalCompatibility
section
/-! Unshared active entries cannot be factors of the dilation step. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups} {J ell m : ℕ}

theorem prime_group_eq {g h : P.Group} (p : P.Prime g) (q : P.Prime h) (he : p.val = q.val) : g = h := by
  by_contra hgh
  exact Finset.disjoint_left.mp (P.disjoint g h hgh) p.property (he.symm ▸ q.property)

theorem source_label_dvd_D_iff (ν : Pattern P J ell m) (a b : P.Labels (J + ell)) (u : P.Aux J)
    (hinj : ∀ g, Function.Injective (a g)) (hban : ν.ban a b u) (g : P.Group) (i : Fin (J + ell)) :
    (a g i).val ∣ ν.D a u ↔ ν.shared g i := by
  constructor
  · intro hd
    have hp := P.prime g (a g i).val (a g i).property
    unfold Pattern.D at hd
    obtain ⟨h, _, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨j, _, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    by_cases hj : j ∈ ν.changed h
    · rw [ite_eq_left hj] at hd
      have he := (Nat.prime_dvd_prime_iff_eq hp (P.prime h _ (u h j).property)).mp hd
      have hg := prime_group_eq (a g i) (u h j) he
      subst h
      exact False.elim ((hban g j hj i).1 (Subtype.ext he.symm))
    · rw [ite_eq_right hj] at hd
      have he := (Nat.prime_dvd_prime_iff_eq hp (P.prime h _ (a h (ν.slot j)).property)).mp hd
      have hg := prime_group_eq (a g i) (a h (ν.slot j)) he
      subst h
      exact ⟨j, (hinj g (Subtype.ext he)).symm, hj⟩
  · rintro ⟨j, hj, hc⟩
    rw [← hj]
    have h1 := Finset.dvd_prod_of_mem
      (fun j : Fin J => if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val)
      (Finset.mem_univ j)
    have h2 := Finset.dvd_prod_of_mem
      (fun h : P.Group => ∏ j : Fin J,
        if j ∈ ν.changed h then (u h j).val else (a h (ν.slot j)).val)
      (Finset.mem_univ g)
    simpa only [ite_eq_right hc, Pattern.D] using h1.trans h2

theorem compatible_D_eq (ν : Pattern P J ell m) (a b : P.Labels (J + ell)) (u : P.Aux J)
    (hc : ν.compatible a b) : ν.D a u = ν.D b u := by
  unfold Pattern.D
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j ∈ ν.changed g
  · simp only [ite_eq_left hj]
  · simp only [ite_eq_right hj]
    exact congrArg Subtype.val (hc g (ν.slot j) ⟨j, rfl, hj⟩)

theorem target_label_dvd_D_iff (ν : Pattern P J ell m) (a b : P.Labels (J + ell)) (u : P.Aux J)
    (hinj : ∀ g, Function.Injective (b g)) (hcompat : ν.compatible a b)
    (hban : ν.ban a b u) (g : P.Group) (i : Fin (J + ell)) :
    (b g i).val ∣ ν.D a u ↔ ν.shared g i := by
  rw [compatible_D_eq ν a b u hcompat]
  apply source_label_dvd_D_iff ν b a u hinj
  intro h j hj i
  exact ⟨(hban h j hj i).2, (hban h j hj i).1⟩

/-- A repeated active prime across one physical step must occupy the same
canonical shared slot. This prevents an immediate new-store promotion. -/
theorem active_both_shared (ν : Pattern P J ell m) (a b : P.Labels (J + ell)) (u : P.Aux J)
    (hinjA : ∀ g, Function.Injective (a g)) (hinjB : ∀ g, Function.Injective (b g))
    (hcompat : ν.compatible a b) (hban : ν.ban a b u)
    (g : P.Group) (i j : Fin (J + ell)) (he : a g i = b g j)
    (n k : ℤ) (hn : ((a g i).val : ℤ) ∣ n)
    (hn' : ((a g i).val : ℤ) ∣ n + k * (ν.D a u : ℤ))
    (hk : ¬ ((a g i).val : ℤ) ∣ k) :
    ν.shared g i ∧ ν.shared g j ∧ i = j := by
  have hp := P.prime g (a g i).val (a g i).property
  have hdZ := active_both_divides_step (a g i).val n k (ν.D a u) hp hn hn' hk
  have hd : (a g i).val ∣ ν.D a u := by exact_mod_cast hdZ
  have hshared := (source_label_dvd_D_iff ν a b u hinjA hban g i).mp hd
  have hij : i = j := hinjB g ((hcompat g i hshared).symm.trans he)
  exact ⟨hshared, hij ▸ hshared, hij⟩


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanEdge
section
/-! Transfer masks and old-index injections reconstructed from prime lifespans. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def storeSlots (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup) : Finset (Fin (J + F.ell)) :=
  Finset.univ.filter (fun j => ¬ (A.pattern (Q.pattern i)).shared g.val j ∧
    Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i.succ)

def promotionSlots (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup) : Finset (Fin (J + F.ell)) :=
  Finset.univ.filter (fun j => ¬ (A.pattern (Q.pattern i)).shared g.val j ∧
    Q.target i g.val j ∈ Q.pendingAfterPrimes S i.castSucc g)

theorem promotion_prime_mem (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup)
    (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    Q.target i g.val j.val ∈ pendingPrimes (Q.memoryAfter S i.castSucc g) := by
  rw [pendingPrimes_memoryAfter]
  exact (Finset.mem_filter.mp j.property).2.2

def promotionIndex (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup)
    (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) : Fin (Q.memoryAfter S i.castSucc g).card :=
  primeIndex (Q.memoryAfter S i.castSucc g) (Q.target i g.val j.val) (Q.promotion_prime_mem S i g j)

theorem promotionIndex_spec (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup)
    (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    (memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j)).1 = Q.target i g.val j.val :=
  primeIndex_spec _ _ _

theorem target_injective (hq : Q.Valid) (i : Fin n) (g : P.Group) : Function.Injective (Q.target i g) :=
  (hq.1 i.succ g).comp (Q.targetPerm i g).injective

theorem source_injective (hq : Q.Valid) (i : Fin n) (g : P.Group) : Function.Injective (Q.source i g) :=
  (hq.1 i.castSucc g).comp (Q.sourcePerm i g).injective

theorem promotionIndex_injective (S : LifespanAssignment P n) (hq : Q.Valid) (i : Fin n) (g : P.BigGroup) :
    Function.Injective (Q.promotionIndex S i g) := by
  intro j k he
  apply Subtype.ext
  apply Q.target_injective hq i g.val
  calc
    _ = (memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j)).1 :=
      (Q.promotionIndex_spec S i g j).symm
    _ = (memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g k)).1 :=
      congrArg (fun h => (memoryEntry (Q.memoryAfter S i.castSucc g) h).1) he
    _ = _ := Q.promotionIndex_spec S i g k

def reconstructedTransferChoice (S : LifespanAssignment P n) (y : P.SmallResidues) (i : Fin n) :
    TransferChoice (Q.stateAfter S y i.castSucc) :=
  ⟨Q.storeSlots S i, ⟨Q.promotionSlots S i, Q.promotionIndex S i⟩⟩

theorem store_slot_allowed (S : LifespanAssignment P n) (hq : Q.Valid)
    (i : Fin n) (g : P.BigGroup) (j : Fin (J + F.ell)) (hj : j ∈ Q.storeSlots S i g) :
    ¬ (A.pattern (Q.pattern i)).shared g.val j ∧
      ¬ (Q.source i g.val j).val ∣ (A.pattern (Q.pattern i)).D (Q.source i) (Q.free i) := by
  have hs := (Finset.mem_filter.mp hj).2.1
  refine ⟨hs, ?_⟩
  intro hd
  exact hs ((source_label_dvd_D_iff (A.pattern (Q.pattern i)) (Q.source i) (Q.target i) (Q.free i)
    (Q.source_injective hq i) (hq.2 i).2 g.val j).mp hd)

theorem promotion_slot_allowed (S : LifespanAssignment P n) (hq : Q.Valid)
    (i : Fin n) (g : P.BigGroup) (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    ¬ (A.pattern (Q.pattern i)).shared g.val j.val ∧
      ¬ (Q.target i g.val j.val).val ∣ (A.pattern (Q.pattern i)).D (Q.source i) (Q.free i) := by
  have hs := (Finset.mem_filter.mp j.property).2.1
  refine ⟨hs, ?_⟩
  intro hd
  exact hs ((target_label_dvd_D_iff (A.pattern (Q.pattern i)) (Q.source i) (Q.target i) (Q.free i)
    (Q.target_injective hq i) (hq.2 i).1 (hq.2 i).2 g.val j.val).mp hd)

theorem memoryAfter_member_form (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (z : P.Particle g.val) (hz : z ∈ Q.memoryAfter S i g) :
    ∃ p ∈ Q.pendingAfterPrimes S i g,
      z = (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) := by
  have he := Q.memoryAfter_eq_map S i g
  have hm := Eq.mp (congrArg (fun m : P.Memory g.val => z ∈ m) he) hz
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp hm
  exact ⟨p, hp, he.symm⟩

theorem source_activeVisit (i : Fin n) (g : P.BigGroup) (j : Fin (J + F.ell)) :
    i.castSucc ∈ Q.activeVisits g (Q.source i g.val j) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, ⟨Q.sourcePerm i g.val j, rfl⟩⟩

theorem target_activeVisit (i : Fin n) (g : P.BigGroup) (j : Fin (J + F.ell)) :
    i.succ ∈ Q.activeVisits g (Q.target i g.val j) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, ⟨Q.targetPerm i g.val j, rfl⟩⟩

theorem span_active_hit (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) (p : P.Prime g.val) (hi : i ∈ Q.activeVisits g p) :
    ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 := by
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at hs
    rw [hs] at hi
    exact False.elim (Finset.notMem_empty i hi)
  · rw [he] at hs
    exact hs.2.2.2.2 i hi

theorem promotion_translated_zero (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin n) (g : P.BigGroup) (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    let z := memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j)
    z.2 + (Q.step i : ZMod z.1.val) = 0 := by
  have hm := Q.memoryAfter_member_form S i.castSucc g _
    (memoryEntry_mem (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j))
  obtain ⟨p, _, he⟩ := hm
  have hp : p = Q.target i g.val j.val := by
    have hspec := Q.promotionIndex_spec S i g j
    rw [he] at hspec
    exact hspec
  subst p
  dsimp only
  rw [he]
  have hh := Q.span_active_hit S hS i.succ g (Q.target i g.val j.val) (Q.target_activeVisit i g j.val)
  rw [residuePath_offset_succ] at hh
  simp only [Int.cast_sub, Int.cast_add] at hh ⊢
  linear_combination hh

end ResiduePath


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanEdgeMemoryTask
section
/-! The remaining inverse-edge equality, separated from gates and hit tests. -/

noncomputable section
namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

/-- Source stores, surviving old memory and promotions give exactly the
pending set before the next ghost. Numerical coincidences are retained by indices. -/
def SpanEdgeMemoryTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n), Q.Valid → Q.lifespanValid S →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∀ i : Fin n, ∀ g : P.BigGroup,
      Q.memoryBefore S i.succ g = translateMemory (Q.step i)
        (deleteMemoryIndices (Q.memoryAfter S i.castSucc g)
          (retrievedIndices (Q.reconstructedTransferChoice S (fun _ _ => 0) i) g) +
          storedMemory (Q.source i g.val) (Q.storeSlots S i g))


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanEdgeValidity
section
/-! All inverse-edge gates follow once the pending-memory equality is known. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def SmallCompatible (y : P.SmallResidues) : Prop :=
  ∀ i, P.smallPhysical (translateSmallResidues (Q.offset i) y) (Q.labels i)

theorem reconstructedTransferChoice_valid (hMem : SpanEdgeMemoryTask)
    (S : LifespanAssignment P n) (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (hy : Q.SmallCompatible y) (i : Fin n) :
    rawEdgeValid A (A.pattern (Q.pattern i)) (edgeForward i) (Q.free i)
      (permuteActive (Q.sourcePerm i) (Q.stateAfter S y i.castSucc))
      (permuteActive (Q.targetPerm i) (Q.stateBefore S y i.succ))
      (Q.reconstructedTransferChoice S y i) := by
  dsimp only [rawEdgeValid, permuteActive, stateAfter, stateBefore, reconstructedTransferChoice]
  refine ⟨?_, ?_, (hq.2 i).1, (hq.2 i).2, ?_, ?_⟩
  · exact (smallPhysical_act_iff _ _ _).mpr (hy i.castSucc)
  · exact (smallPhysical_act_iff _ _ _).mpr (hy i.succ)
  · change translateSmallResidues (Q.offset i.succ) y =
      translateSmallResidues (Q.step i) (translateSmallResidues (Q.offset i.castSucc) y)
    rw [residuePath_offset_succ, translateSmallResidues_add]
  · intro g
    refine ⟨?_, ?_, Q.promotionIndex_injective S hq i g, ?_, ?_⟩
    · intro j hj
      exact Q.store_slot_allowed S hq i g j hj
    · intro j hj
      exact (Q.promotion_slot_allowed S hq i g ⟨j, hj⟩).1
    · intro j
      refine ⟨Q.promotionIndex_spec S i g j, Q.promotion_translated_zero S hS i g j, ?_⟩
      have he := Q.promotionIndex_spec S i g j
      rw [he]
      exact (Q.promotion_slot_allowed S hq i g j).2
    · exact hMem F P J m n A Q S hq hS hk i g

end ResiduePath


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanHistory
section
/-! A literal history reconstructed from a residue path and prime lifespans. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def reconstructedHistory (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (y : P.SmallResidues) : MemoryHistory A n where
  before := Q.stateBefore S y
  after := Q.stateAfter S y
  ghost := Q.reconstructedGhostChoice S hS y
  edge := fun i => ⟨Q.sourcePerm i, Q.targetPerm i, Q.pattern i, Q.free i,
    Q.reconstructedTransferChoice S y i⟩

theorem reconstructedHistory_valid (hMem : SpanEdgeMemoryTask)
    (S : LifespanAssignment P n) (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (hy : Q.SmallCompatible y) :
    (Q.reconstructedHistory S hS y).Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    exact Q.memoryBefore_zero S g
  · intro g
    exact Q.memoryAfter_last S g
  · intro i
    exact ⟨rfl, rfl, Q.reconstructedGhostChoice_valid S hS y i⟩
  · intro i
    exact ⟨Q.reconstructedTransferChoice_valid hMem S hq hS hk y hy i, trivial⟩

theorem reconstructedHistory_projection (S : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (y : P.SmallResidues) :
    (Q.reconstructedHistory S hS y).toResiduePath = Q := by
  cases Q
  rfl


end ResiduePath
end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanCoefficients
section
/-! Signed coefficients and phases are unchanged by the lifespan construction. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def edgeOscillation (theta : ℝ) (i : Fin n) : ℂ :=
  let ν := A.pattern (Q.pattern i)
  let D := ν.D (Q.source i) (Q.free i)
  let uBig : P.BigAux J := fun g => Q.free i g.val
  let z := ν.coefficient (P.restrictBig (Q.source i)) (P.restrictBig (Q.target i)) uBig *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig (Q.target i)) (P.restrictBig (Q.source i)) uBig *
    imaginaryPower D A.zeta)
  (if edgeForward i then z else zr) * phase (theta * (Q.step i : ℝ))

theorem edgeCoefficient_split (theta : ℝ) (i : Fin n) :
    Q.edgeCoefficient theta i =
      (edgeSymmetryFactor P (J + F.ell) *
        (A.pattern (Q.pattern i)).auxMass (Q.free i) *
        (A.pattern (Q.pattern i)).physicalTargetMass : ℝ) * Q.edgeOscillation theta i := by
  dsimp only [edgeCoefficient, edgeOscillation]
  rw [mul_assoc]

def reconstructedRawWeight (S : LifespanAssignment P n) (y : P.SmallResidues)
    (rho : ℝ) (i : Fin n) : ℝ :=
  rawEdgeWeight A n rho (A.pattern (Q.pattern i)) (Q.free i)
    (permuteActive (Q.sourcePerm i) (Q.stateAfter S y i.castSucc))
    (permuteActive (Q.targetPerm i) (Q.stateBefore S y i.succ))
    (Q.reconstructedTransferChoice S y i)

theorem reconstructed_edge_coefficient (S : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (y : P.SmallResidues) (rho theta : ℝ) (i : Fin n) :
    edgeChoiceCoefficient A n rho theta i
        ((Q.reconstructedHistory S hS y).after i.castSucc)
        ((Q.reconstructedHistory S hS y).before i.succ)
        ((Q.reconstructedHistory S hS y).edge i) =
      (Q.reconstructedRawWeight S y rho i : ℂ) * Q.edgeOscillation theta i := by
  dsimp only [reconstructedHistory, edgeChoiceCoefficient, reconstructedRawWeight,
    edgeOscillation, stateAfter, stateBefore, permuteActive, source, target, step]
  rw [mul_assoc]

def reconstructedScalarWeight (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (y : P.SmallResidues) (rho : ℝ) : ℝ :=
  P.memoryMass F J n (Q.stateBefore S y 0) *
    (∏ i : Fin (n + 1), ghostChoiceWeight F n rho i (Q.reconstructedGhostChoice S hS y i)) *
    (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) * Q.reconstructedRawWeight S y rho i)

theorem reconstructed_weight_split (S : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (y : P.SmallResidues) (rho theta : ℝ) :
    (Q.reconstructedHistory S hS y).Weight rho theta =
      (Q.reconstructedScalarWeight S hS y rho : ℂ) * ∏ i : Fin n, Q.edgeOscillation theta i := by
  unfold MemoryHistory.Weight
  simp_rw [Q.reconstructed_edge_coefficient S hS y rho theta]
  simp only [reconstructedHistory, reconstructedScalarWeight, Complex.ofReal_mul,
    Complex.ofReal_prod, Finset.prod_mul_distrib]
  ac_rfl


end ResiduePath
end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.MassDecomposition
section
/-! The original small and big mark normalizations split without extra charges. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem primeGroups_prod_split {R : Type*} [CommMonoid R] (P : PrimeGroups)
    (f : P.Group → R) :
    (∏ g : P.Group, f g) = (∏ g : P.SmallGroup, f g.val) * ∏ g : P.BigGroup, f g.val := by
  let e : {g : P.Group // ¬ P.big g = false} ≃ P.BigGroup :=
    Equiv.subtypeEquivRight (fun g => by cases P.big g <;> simp)
  have hc : (∏ g : {g : P.Group // ¬ P.big g = false}, f g.val) =
      ∏ g : P.BigGroup, f g.val := Fintype.prod_equiv e _ _ (fun _ => rfl)
  have he := Fintype.prod_subtype_mul_prod_subtype (fun g : P.Group => P.big g = false) f
  rw [hc] at he
  exact he.symm

theorem markMass_split (P : PrimeGroups) (M : ℕ) :
    P.markMass M = (∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℤ))) *
      ∏ g : P.BigGroup, (P.V g.val) ^ (-(M : ℤ)) :=
  primeGroups_prod_split P _

theorem physicalTargetMass_split {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (nu : Pattern P J F.ell m) :
    nu.physicalTargetMass = smallTargetFactor (P := P) F *
      ∏ g : P.BigGroup, (P.V g.val) ^ (-(nu.t g.val : ℤ)) := by
  unfold Pattern.physicalTargetMass smallTargetFactor
  rw [primeGroups_prod_split]
  congr 1
  apply Finset.prod_congr rfl
  intro g _
  simp only [Pattern.t, nu.small g.val g.property, Finset.card_empty, Nat.add_zero]

theorem memoryMass_empty {F : FixedData} {P : PrimeGroups} (J n : ℕ)
    (y : P.SmallResidues) (a : P.Labels (J + F.ell)) :
    P.memoryMass F J n (y, a, fun _ => 0) =
      if P.smallPhysical y a then
        (Fintype.card P.SmallResidues : ℝ)⁻¹ *
          (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
          (∏ g : P.BigGroup, ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (a g.val j))
      else 0 := by
  simp [PrimeGroups.memoryMass, PrimeGroups.groupMemoryMass]

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

theorem stateBefore_initial (S : LifespanAssignment P n) (y : P.SmallResidues) :
    Q.stateBefore S y 0 = (y, Q.labels 0, fun _ => 0) := by
  apply Prod.ext
  · change translateSmallResidues (Q.offset 0) y = y
    rw [offset_zero, translateSmallResidues_zero]
  · apply Prod.ext
    · rfl
    · funext g
      exact Q.memoryBefore_zero S g

theorem reconstructed_initial_mass (S : LifespanAssignment P n) (y : P.SmallResidues)
    (hy : Q.SmallCompatible y) :
    P.memoryMass F J n (Q.stateBefore S y 0) =
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ g : P.BigGroup, ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)) := by
  rw [Q.stateBefore_initial, memoryMass_empty]
  have hp := hy 0
  rw [offset_zero, translateSmallResidues_zero] at hp
  exact ite_eq_left hp


end ResiduePath


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanGhostWeightTask
section
/-! Factorial-normalized ghost coefficients factor over distinct prime lifespans. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
  {A : Model F P J m} (Q : ResiduePath A n)

def spanGhostFactor (S : LifespanAssignment P n) (i : Fin (n + 1))
    (g : P.BigGroup) (p : P.Prime g.val) : ℝ :=
  (if Q.ghostBirthAt g p (S g p) i then
    -eta F n i * (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
  (if Q.ghostStopAt g p (S g p) i then -eta F n i else 1) *
  (if Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
      ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 then
    visitQ F.q n i else 1)

end ResiduePath

def SpanGhostWeightTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n),
    (∀ g, P.V g ≠ 0) → ∀ hS : Q.lifespanValid S,
    ∀ (y : P.SmallResidues) (i : Fin (n + 1)),
      ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i) *
          (∏ g : P.BigGroup, ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)) =
        ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanMarkWeightTask
section
/-! Original active-mark costs and one reciprocal charge per prime lifespan. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

def SpanMarkWeightTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n),
    Q.Valid → Q.lifespanValid S →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∀ g : P.BigGroup, P.V g.val ≠ 0 →
      (∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)) *
        (∏ i : Fin n,
          (∏ j : Fin (J + F.ell),
            if (A.pattern (Q.pattern i)).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
            else tiltedMu F P n g.val (Q.target i g.val j)) *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
        (∏ i : Fin (n + 1), ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p) =
      (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) *
        (∏ i : Fin n, (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) *
        (∏ p : P.Prime g.val, Q.spanWeight g p (S g p))


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.GroupWeights
section
/-! Assemble per-prime lifespan costs across all big groups and operations. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem group_operation_product {G I K R : Type*} [Fintype G] [Fintype I] [Fintype K]
    [CommMonoid R] (f0 : G → R) (f1 : I → G → R) (f2 : K → G → R) :
    (∏ g, f0 g) * (∏ i, ∏ g, f1 i g) * (∏ i, ∏ g, f2 i g) =
      ∏ g, f0 g * (∏ i, f1 i g) * (∏ i, f2 i g) := by
  have h1 : (∏ i, ∏ g, f1 i g) = ∏ g, ∏ i, f1 i g := Finset.prod_comm
  have h2 : (∏ i, ∏ g, f2 i g) = ∏ g, ∏ i, f2 i g := Finset.prod_comm
  rw [h1, h2]
  simp only [Finset.prod_mul_distrib]

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def initialBigGroupFactor (g : P.BigGroup) : ℝ :=
  ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)

def freshBigGroupFactor (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup) : ℝ :=
  ∏ j : Fin (J + F.ell),
    if (A.pattern (Q.pattern i)).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
    else tiltedMu F P n g.val (Q.target i g.val j)

theorem all_big_group_weights (hMark : SpanMarkWeightTask) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) :
    (∏ g : P.BigGroup, Q.initialBigGroupFactor g) *
        (∏ i : Fin n, ∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
        (∏ i : Fin (n + 1), ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p) =
      (∏ g : P.BigGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ i : Fin n, ∏ g : P.BigGroup,
          (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) *
        (∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p)) := by
  rw [group_operation_product]
  calc
    _ = ∏ g : P.BigGroup,
        (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) *
          (∏ i : Fin n, (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) *
          ∏ p : P.Prime g.val, Q.spanWeight g p (S g p) := by
      apply Finset.prod_congr rfl
      intro g _
      exact hMark F P J m n A Q S hQ hS hk g (hV g)
    _ = _ := by
      simp only [Finset.prod_mul_distrib]
      have hTarget :
          (∏ g : P.BigGroup, ∏ i : Fin n,
            (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) =
          ∏ i : Fin n, ∏ g : P.BigGroup,
            (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) := Finset.prod_comm
      rw [hTarget]


end ResiduePath


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.ScalarAssembly
section
/-! Literal inverse-edge factors and factorial-normalized ghost factors. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def ghostFactorial (S : LifespanAssignment P n) : ℝ :=
  ∏ i : Fin (n + 1), ∏ g : P.BigGroup, ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)

def smallEdgeDamping (y : P.SmallResidues) (i : Fin n) : ℝ :=
  smallDamping (P := P) F J (translateSmallResidues (Q.offset i.castSucc) y) *
    smallDamping (P := P) F J (translateSmallResidues (Q.offset i.succ) y)

def scalarPathPrefactor (y : P.SmallResidues) : ℝ :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ * P.markMass (J + F.ell) *
    (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) *
      (A.pattern (Q.pattern i)).auxMass (Q.free i) *
      (A.pattern (Q.pattern i)).physicalTargetMass) *
    ∏ i : Fin n, Q.smallEdgeDamping y i

theorem reconstructedRawWeight_one (S : LifespanAssignment P n)
    (y : P.SmallResidues) (i : Fin n) :
    Q.reconstructedRawWeight S y 1 i =
      (A.pattern (Q.pattern i)).auxMass (Q.free i) *
        (∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
        smallTargetFactor (P := P) F * Q.smallEdgeDamping y i := by
  dsimp only [reconstructedRawWeight, rawEdgeWeight, permuteActive, stateAfter,
    stateBefore, reconstructedTransferChoice, freshBigFactor, freshBigGroupFactor,
    target, smallEdgeDamping]
  simp only [one_pow, mul_one, Finset.prod_mul_distrib]
  ring

theorem ghost_weight_factorial_product (hGhost : SpanGhostWeightTask)
    (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) :
    (∏ i : Fin (n + 1), ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i)) *
        Q.ghostFactorial S =
      ∏ i : Fin (n + 1), ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p := by
  unfold ghostFactorial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact hGhost F P J m n A Q S hV hS y i

theorem reconstructedScalarWeight_factorial (hGhost : SpanGhostWeightTask)
    (hMark : SpanMarkWeightTask) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) (hy : Q.SmallCompatible y) :
    Q.reconstructedScalarWeight S hS y 1 * Q.ghostFactorial S =
      Q.scalarPathPrefactor y *
        ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p) := by
  have hG := Q.ghost_weight_factorial_product hGhost S hS hV y
  have hM := Q.all_big_group_weights hMark S hQ hS hk (fun g => hV g.val)
  have hStart := Q.reconstructed_initial_mass S y hy
  unfold reconstructedScalarWeight
  rw [hStart]
  simp_rw [Q.reconstructedRawWeight_one S y]
  have he :
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ g : P.BigGroup, Q.initialBigGroupFactor g) *
        (∏ i : Fin (n + 1), ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i)) *
        (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) *
          ((A.pattern (Q.pattern i)).auxMass (Q.free i) *
            (∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
              (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
            smallTargetFactor (P := P) F * Q.smallEdgeDamping y i)) * Q.ghostFactorial S =
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) *
          (A.pattern (Q.pattern i)).auxMass (Q.free i) * smallTargetFactor (P := P) F *
          Q.smallEdgeDamping y i) *
        ((∏ g : P.BigGroup, Q.initialBigGroupFactor g) *
          (∏ i : Fin n, ∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
            (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
          ((∏ i : Fin (n + 1), ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i)) *
            Q.ghostFactorial S)) := by
    simp only [Finset.prod_mul_distrib]
    ac_rfl
  dsimp only [initialBigGroupFactor] at he hM
  rw [he, hG, hM]
  unfold scalarPathPrefactor
  rw [markMass_split]
  simp_rw [physicalTargetMass_split]
  simp only [Finset.prod_mul_distrib]
  ac_rfl


end ResiduePath
end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.BatchOrders
section
/-! Ordered ghost batches have permutation fibers with invariant coefficients. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

theorem zeroBirthBatch_perm {g : P.Group} {b : ℕ} (p : Fin b → P.Prime g)
    (sigma : Equiv.Perm (Fin b)) :
    zeroBirthBatch (fun i => p (sigma i)) = zeroBirthBatch p := by
  unfold zeroBirthBatch
  exact Multiset.coe_eq_coe.mpr (sigma.ofFn_comp_perm (fun i => (⟨p i, 0⟩ : P.Particle g)))

def reorderGhostChoice {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
    (sigma : (g : P.BigGroup) → Equiv.Perm (Fin (c.2.1 g).val)) : GhostChoice s t :=
  ⟨c.1, c.2.1, fun g i => c.2.2 g (sigma g i)⟩

theorem reorderGhostChoice_valid {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
    (sigma : (g : P.BigGroup) → Equiv.Perm (Fin (c.2.1 g).val)) :
    ghostChoiceValid (reorderGhostChoice c sigma) ↔ ghostChoiceValid c := by
  unfold ghostChoiceValid reorderGhostChoice
  simp only [zeroBirthBatch_perm]

theorem reorderGhostChoice_weight (F : FixedData) (n : ℕ) (rho : ℝ)
    (i : Fin (n + 1)) {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
    (sigma : (g : P.BigGroup) → Equiv.Perm (Fin (c.2.1 g).val)) :
    ghostChoiceWeight F n rho i (reorderGhostChoice c sigma) =
      ghostChoiceWeight F n rho i c := by
  unfold ghostChoiceWeight reorderGhostChoice
  apply Finset.prod_congr rfl
  intro g _
  congr 1
  exact Equiv.prod_comp (sigma g) (fun h => tiltedMu F P n g.val (c.2.2 g h))

theorem reorderGhostChoice_injective {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hp : ∀ g, Function.Injective (c.2.2 g)) :
    Function.Injective (reorderGhostChoice c) := by
  intro sigma tau he
  have hbatch : (fun g i => c.2.2 g (sigma g i)) =
      (fun g i => c.2.2 g (tau g i)) := by
    have hs := (Prod.mk.inj he).2
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  funext g
  apply Equiv.ext
  intro i
  exact hp g (congrFun (congrFun hbatch g) i)

theorem ghostOrder_card {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) :
    Fintype.card ((g : P.BigGroup) → Equiv.Perm (Fin (c.2.1 g).val)) =
      ∏ g : P.BigGroup, (c.2.1 g).val.factorial := by
  simp [Fintype.card_pi, Fintype.card_perm]


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.HistoryOrders
section
/-! Full histories retain all ghost-batch orderings with the same weight. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

abbrev BatchOrders := (i : Fin (n + 1)) →
  (g : P.BigGroup) → Equiv.Perm (Fin ((H.ghost i).2.1 g).val)

def reorderBatches (sigma : H.BatchOrders) : MemoryHistory A n where
  before := H.before
  after := H.after
  ghost := fun i => reorderGhostChoice (H.ghost i) (sigma i)
  edge := H.edge

theorem reorderBatches_valid (sigma : H.BatchOrders) :
    (H.reorderBatches sigma).Valid ↔ H.Valid := by
  simp only [Valid, reorderBatches, reorderGhostChoice_valid]

theorem reorderBatches_weight (rho theta : ℝ) (sigma : H.BatchOrders) :
    (H.reorderBatches sigma).Weight rho theta = H.Weight rho theta := by
  simp only [Weight, reorderBatches, reorderGhostChoice_weight]

theorem reorderBatches_birthValues (sigma : H.BatchOrders) :
    (H.reorderBatches sigma).birthValues = H.birthValues := by
  have hg (i : Fin (n + 1)) :
      (H.reorderBatches sigma).ghostBirthValues i = H.ghostBirthValues i := by
    dsimp only [ghostBirthValues, reorderBatches, reorderGhostChoice]
    apply Finset.sum_congr rfl
    intro g _
    exact Equiv.sum_comp (sigma i g) (fun h => ({((H.ghost i).2.2 g h).val} : Multiset ℕ))
  unfold birthValues
  rw [Finset.sum_congr rfl (fun i _ => hg i)]
  rfl

theorem reorderBatches_distinct (sigma : H.BatchOrders) :
    (H.reorderBatches sigma).DistinctBirths ↔ H.DistinctBirths := by
  unfold DistinctBirths
  rw [H.reorderBatches_birthValues]

theorem reorderBatches_projection (sigma : H.BatchOrders) :
    (H.reorderBatches sigma).toResiduePath = H.toResiduePath := rfl

theorem reorderBatches_injective
    (hp : ∀ i g, Function.Injective ((H.ghost i).2.2 g)) :
    Function.Injective H.reorderBatches := by
  intro sigma tau he
  let pack (K : MemoryHistory A n) :
      Σ b : Fin (n + 1) → P.MemoryState (J + F.ell),
        Σ a : Fin (n + 1) → P.MemoryState (J + F.ell),
          (i : Fin (n + 1)) → GhostChoice (b i) (a i) :=
    ⟨K.before, K.after, K.ghost⟩
  have hpack := congrArg pack he
  have ha := eq_of_heq (Sigma.mk.inj_iff.mp hpack).2
  have hg := eq_of_heq (Sigma.mk.inj_iff.mp ha).2
  funext i
  apply reorderGhostChoice_injective (H.ghost i) (hp i)
  exact congrFun hg i

theorem batchOrders_card :
    Fintype.card H.BatchOrders =
      ∏ i : Fin (n + 1), ∏ g : P.BigGroup, ((H.ghost i).2.1 g).val.factorial := by
  simp [BatchOrders, Fintype.card_pi, Fintype.card_perm]

theorem reorderBatches_weight_sum (rho theta : ℝ) :
    (∑ sigma : H.BatchOrders, (H.reorderBatches sigma).Weight rho theta) =
      ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        ((H.ghost i).2.1 g).val.factorial : ℕ) : ℂ) * H.Weight rho theta := by
  simp only [H.reorderBatches_weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    H.batchOrders_card]


end MemoryHistory
end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanBirthTask
section
/-! A prime lifespan creates exactly one original birth in the inverse history. -/

noncomputable section
namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

def SpanBirthTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n),
    Q.Valid → ∀ hS : Q.lifespanValid S,
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∀ y : P.SmallResidues, (Q.reconstructedHistory S hS y).DistinctBirths


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanUniqueness
section
/-! Prime lifespans are determined by their active and pending occupancies. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def spanLiveAt (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n)
    (i : Fin (n + 1)) : Prop :=
  i ∈ Q.activeVisits g p ∨ Q.pendingBefore g p span i ∨ Q.pendingAfter g p span i

theorem spanLiveAt_none (g : P.BigGroup) (p : P.Prime g.val)
    (hs : Q.spanValid g p none) (i : Fin (n + 1)) :
    ¬ Q.spanLiveAt g p none i := by
  simp only [spanLiveAt, pendingBefore, pendingAfter, or_false]
  change Q.activeVisits g p = ∅ at hs
  rw [hs]
  simp

theorem spanLiveAt_some (g : P.BigGroup) (p : P.Prime g.val) (b e : Fin (n + 1))
    (hs : Q.spanValid g p (some (b, e))) (i : Fin (n + 1)) :
    Q.spanLiveAt g p (some (b, e)) i ↔ b ≤ i ∧ i ≤ e := by
  constructor
  · rintro (ha | hp | hp)
    · exact hs.2.2.1 i ha
    · exact ⟨le_of_lt hp.1, hp.2.1⟩
    · exact ⟨hp.1, le_of_lt hp.2.1⟩
  · intro hi
    by_cases ha : i ∈ Q.activeVisits g p
    · exact Or.inl ha
    · by_cases hb : b < i
      · exact Or.inr (Or.inl ⟨hb, hi.2, ha⟩)
      · have hib : i = b := le_antisymm (le_of_not_gt hb) hi.1
        have hbe : b ≠ e := by
          intro he
          apply ha
          simpa only [hib] using Q.coincident_span_active g p b e hs he
        have he : i < e := by
          subst i
          exact lt_of_le_of_ne hs.1 hbe
        exact Or.inr (Or.inr ⟨hi.1, he, ha⟩)

theorem span_eq_of_live_iff (g : P.BigGroup) (p : P.Prime g.val)
    (s t : PrimeSpan n) (hs : Q.spanValid g p s) (ht : Q.spanValid g p t)
    (he : ∀ i, Q.spanLiveAt g p s i ↔ Q.spanLiveAt g p t i) : s = t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some be =>
      rcases be with ⟨b, e⟩
      have hl := (Q.spanLiveAt_some g p b e ht b).mpr ⟨le_rfl, ht.1⟩
      exact False.elim (Q.spanLiveAt_none g p hs b ((he b).mpr hl))
  | some be =>
    rcases be with ⟨b, e⟩
    cases t with
    | none =>
      have hl := (Q.spanLiveAt_some g p b e hs b).mpr ⟨le_rfl, hs.1⟩
      exact False.elim (Q.spanLiveAt_none g p ht b ((he b).mp hl))
    | some bf =>
      rcases bf with ⟨c, d⟩
      have hb := (Q.spanLiveAt_some g p c d ht b).mp
        ((he b).mp ((Q.spanLiveAt_some g p b e hs b).mpr ⟨le_rfl, hs.1⟩))
      have hc := (Q.spanLiveAt_some g p b e hs c).mp
        ((he c).mpr ((Q.spanLiveAt_some g p c d ht c).mpr ⟨le_rfl, ht.1⟩))
      have he' := (Q.spanLiveAt_some g p c d ht e).mp
        ((he e).mp ((Q.spanLiveAt_some g p b e hs e).mpr ⟨hs.1, le_rfl⟩))
      have hd := (Q.spanLiveAt_some g p b e hs d).mp
        ((he d).mpr ((Q.spanLiveAt_some g p c d ht d).mpr ⟨ht.1, le_rfl⟩))
      have hbc : b = c := le_antisymm hc.1 hb.1
      have hed : e = d := le_antisymm he'.2 hd.2
      simp [hbc, hed]

theorem lifespan_eq_of_memories (S T : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (hT : Q.lifespanValid T)
    (hb : ∀ i g, Q.memoryBefore S i g = Q.memoryBefore T i g)
    (ha : ∀ i g, Q.memoryAfter S i g = Q.memoryAfter T i g) : S = T := by
  funext g p
  apply Q.span_eq_of_live_iff g p (S g p) (T g p) (hS g p) (hT g p)
  intro i
  have hbefore : Q.pendingBefore g p (S g p) i ↔ Q.pendingBefore g p (T g p) i := by
    have he := congrArg (pendingPrimes (P := P)) (hb i g)
    rw [Q.pendingPrimes_memoryBefore, Q.pendingPrimes_memoryBefore] at he
    have hm := congrArg (fun s : Multiset (P.Prime g.val) => p ∈ s) he
    simpa only [pendingBeforePrimes, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and] using Iff.of_eq hm
  have hafter : Q.pendingAfter g p (S g p) i ↔ Q.pendingAfter g p (T g p) i := by
    have he := congrArg (pendingPrimes (P := P)) (ha i g)
    rw [Q.pendingPrimes_memoryAfter, Q.pendingPrimes_memoryAfter] at he
    have hm := congrArg (fun s : Multiset (P.Prime g.val) => p ∈ s) he
    simpa only [pendingAfterPrimes, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and] using Iff.of_eq hm
  exact or_congr Iff.rfl (or_congr hbefore hafter)


end ResiduePath
end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.SpanConfigurations
section
/-! Finite configurations parameterize the full ordered lifespan construction. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

theorem ghostBatchLabels_injective {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective (Q.ghostBatchLabels S i g) := by
  apply List.nodup_ofFn.mp
  rw [Q.ghostBatchLabels_enumeration]
  exact Finset.nodup_toList _


end ResiduePath

abbrev SpanConfiguration (A : Model F P J m) (n : ℕ) :=
  (Q : {Q : ResiduePath A n // Q.Valid}) ×
    (S : {S : LifespanAssignment P n // Q.val.lifespanValid S}) ×
      (y : {y : P.SmallResidues // Q.val.SmallCompatible y}) ×
        (Q.val.reconstructedHistory S.val S.property y.val).BatchOrders

instance (A : Model F P J m) (n : ℕ) : Fintype (SpanConfiguration A n) := inferInstance

namespace SpanConfiguration

variable {A : Model F P J m} {n : ℕ} (c : SpanConfiguration A n)

def history : MemoryHistory A n :=
  (c.1.val.reconstructedHistory c.2.1.val c.2.1.property c.2.2.1.val).reorderBatches c.2.2.2

theorem history_valid (hMem : SpanEdgeMemoryTask)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    c.history.Valid := by
  apply (MemoryHistory.reorderBatches_valid _ _).mpr
  exact c.1.val.reconstructedHistory_valid hMem c.2.1.val c.1.property c.2.1.property
    hk c.2.2.1.val c.2.2.1.property

theorem history_distinct (hBirth : SpanBirthTask)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    c.history.DistinctBirths := by
  apply (MemoryHistory.reorderBatches_distinct _ _).mpr
  exact hBirth F P J m n A c.1.val c.2.1.val c.1.property c.2.1.property hk c.2.2.1.val

theorem history_projection : c.history.toResiduePath = c.1.val := by
  unfold history
  rw [MemoryHistory.reorderBatches_projection, ResiduePath.reconstructedHistory_projection]

theorem history_initialSmall : (c.history.before 0).1 = c.2.2.1.val := by
  change translateSmallResidues (c.1.val.offset 0) c.2.2.1.val = c.2.2.1.val
  rw [ResiduePath.offset_zero, translateSmallResidues_zero]

theorem history_injective : Function.Injective (history (A := A) (n := n)) := by
  intro c d he
  have hq : c.1 = d.1 := Subtype.ext (by
    rw [← c.history_projection, ← d.history_projection, he])
  rcases c with ⟨q, s, y, sigma⟩
  rcases d with ⟨q', s', y', tau⟩
  dsimp only at hq
  cases hq
  have hs : s = s' := Subtype.ext (q.val.lifespan_eq_of_memories s.val s'.val
    s.property s'.property
    (fun i g => congrArg (fun H : MemoryHistory A n => (H.before i).2.2 g) he)
    (fun i g => congrArg (fun H : MemoryHistory A n => (H.after i).2.2 g) he))
  cases hs
  have hy : y = y' := Subtype.ext (by
    have hv := congrArg (fun H : MemoryHistory A n => (H.before 0).1) he
    change translateSmallResidues (q.val.offset 0) y.val =
      translateSmallResidues (q.val.offset 0) y'.val at hv
    simpa only [ResiduePath.offset_zero, translateSmallResidues_zero] using hv)
  cases hy
  have ho : sigma = tau :=
    MemoryHistory.reorderBatches_injective _
      (fun i g => q.val.ghostBatchLabels_injective s.val i g) he
  cases ho
  rfl


end SpanConfiguration
end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.LifespanClassificationTask
section
/-! The forward classification of a literal distinct history into prime spans. -/

noncomputable section
namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

/-- The structural anchor theorem is an explicit input. The task reconstructs
all pending memories; coefficients, analytic estimates and permutations of ghost
batches are left to the lead's weighted fiber identity. -/
def LifespanClassificationTask : Prop :=
  HistoryAnchorTask →
    ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
      (H : MemoryHistory A n), H.Valid → H.DistinctBirths →
      ∃ S : LifespanAssignment P n,
        H.toResiduePath.lifespanValid S ∧
        ∀ (i : Fin (n + 1)) (g : P.BigGroup),
          H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
          H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.HistoryReconstructionTask
section
/-! Surjectivity of the lifespan construction, retaining ordered ghost fibers. -/

noncomputable section
namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

def HistoryReconstructionTask : Prop :=
  LifespanClassificationTask → HistoryAnchorTask →
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (H : MemoryHistory A n),
    0 < n → H.Valid → H.DistinctBirths →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∃ S : LifespanAssignment P n, ∃ hS : H.toResiduePath.lifespanValid S,
      H.toResiduePath.SmallCompatible (H.before 0).1 ∧
      ∃ sigma : (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).BatchOrders,
        H = (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).reorderBatches sigma


end Erdos821.S2Core

end
end
