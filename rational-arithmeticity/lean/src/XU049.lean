module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU046
public import XU047
public import XU048
public import XUCommon

@[expose] public section

-- Source module Erdos821.P3Span.LifespanClassification
section
/-! The actual history has one contiguous lifetime for each big prime. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def birthPrefixBefore (i : Fin (n + 1)) : Multiset ℕ :=
  H.initialBirthValues +
    (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) +
    (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0)

def birthPrefixAfter (i : Fin (n + 1)) : Multiset ℕ :=
  H.initialBirthValues +
    (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) +
    (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0)

theorem liveValues_prefix (hH : H.Valid) (i : Fin (n + 1)) :
    liveValues (H.before i) ≤ H.birthPrefixBefore i ∧
      liveValues (H.after i) ≤ H.birthPrefixAfter i := by
  exact finite_multiset_growth n H.initialBirthValues
    (fun i => liveValues (H.before i)) (fun i => liveValues (H.after i))
    H.ghostBirthValues H.freshBirthValues (H.initial_liveValues hH)
    (H.ghost_liveValues_le hH) (H.edge_liveValues_le EdgeLiveConservationTask_proof hH) i

private theorem ghostPrefix_le_all (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) ≤
      ∑ j : Fin (n + 1), H.ghostBirthValues j := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> simp

private theorem ghostPrefix_lt_le_all (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) ≤
      ∑ j : Fin (n + 1), H.ghostBirthValues j := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> simp

private theorem freshPrefix_lt_le_all (i : Fin (n + 1)) :
    (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
      ∑ e : Fin n, H.freshBirthValues e := by
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> simp

private theorem freshPrefix_le_all (i : Fin n) :
    (∑ e : Fin n, if e.val ≤ i.val then H.freshBirthValues e else 0) ≤
      ∑ e : Fin n, H.freshBirthValues e := by
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> simp

theorem birthPrefixBefore_add_ghost_le (i : Fin (n + 1)) :
    H.birthPrefixBefore i + H.ghostBirthValues i ≤ H.birthValues := by
  have hid :
      (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) +
          H.ghostBirthValues i =
        ∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0 :=
    (sum_fin_through (n + 1) H.ghostBirthValues i).symm
  have hg := H.ghostPrefix_le_all i
  have hf := H.freshPrefix_lt_le_all i
  calc
    _ = H.initialBirthValues +
        (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) +
        (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) := by
          simp only [birthPrefixBefore]
          rw [← hid]
          ac_rfl
    _ ≤ H.initialBirthValues + (∑ j : Fin (n + 1), H.ghostBirthValues j) +
        (∑ e : Fin n, H.freshBirthValues e) := by
          exact add_le_add (add_le_add (le_refl _) hg) hf
    _ = H.birthValues := rfl

theorem birthPrefixAfter_add_fresh_le (i : Fin n) :
    H.birthPrefixAfter i.castSucc + H.freshBirthValues i ≤ H.birthValues := by
  have hid :
      (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) +
          H.freshBirthValues i =
        ∑ e : Fin n, if e.val ≤ i.val then H.freshBirthValues e else 0 :=
    (sum_fin_through n H.freshBirthValues i).symm
  have hg := H.ghostPrefix_le_all i.castSucc
  have hf := H.freshPrefix_le_all i
  calc
    _ = H.initialBirthValues +
        (∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then H.ghostBirthValues j else 0) +
        (∑ e : Fin n, if e.val ≤ i.val then H.freshBirthValues e else 0) := by
          simp only [birthPrefixAfter]
          rw [← hid]
          ac_rfl
    _ ≤ H.initialBirthValues + (∑ j : Fin (n + 1), H.ghostBirthValues j) +
        (∑ e : Fin n, H.freshBirthValues e) := by
          exact add_le_add (add_le_add (le_refl _) hg) hf
    _ = H.birthValues := rfl

theorem birthPrefixBefore_ghost_disjoint (hd : H.DistinctBirths) (i : Fin (n + 1)) :
    Disjoint (H.birthPrefixBefore i) (H.ghostBirthValues i) := by
  have hn := Multiset.nodup_of_le (H.birthPrefixBefore_add_ghost_le i) hd
  exact (Multiset.nodup_add.mp hn).2.2

theorem birthPrefixAfter_fresh_disjoint (hd : H.DistinctBirths) (i : Fin n) :
    Disjoint (H.birthPrefixAfter i.castSucc) (H.freshBirthValues i) := by
  have hn := Multiset.nodup_of_le (H.birthPrefixAfter_add_fresh_le i) hd
  exact (Multiset.nodup_add.mp hn).2.2


theorem birthPrefixAfter_mono (i j : Fin (n + 1)) (hij : i ≤ j) :
    H.birthPrefixAfter i ≤ H.birthPrefixAfter j := by
  have hg :
      (∑ k : Fin (n + 1), if k.val ≤ i.val then H.ghostBirthValues k else 0) ≤
        ∑ k : Fin (n + 1), if k.val ≤ j.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hj : k.val ≤ j.val <;> by_cases hi : k.val ≤ i.val <;>
      simp [hi, hj] <;> omega
  have hf :
      (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
        ∑ e : Fin n, if e.val < j.val then H.freshBirthValues e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hj : e.val < j.val <;> by_cases hi : e.val < i.val <;>
      simp [hi, hj] <;> omega
  unfold birthPrefixAfter
  exact add_le_add (add_le_add (le_refl _) hg) hf

theorem birthPrefixAfter_castSucc_le_before_succ (i : Fin n) :
    H.birthPrefixAfter i.castSucc ≤ H.birthPrefixBefore i.succ := by
  have hg :
      (∑ k : Fin (n + 1), if k.val ≤ i.castSucc.val then H.ghostBirthValues k else 0) =
        ∑ k : Fin (n + 1), if k.val < i.succ.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.lt_succ_iff]
  have hf :
      (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
        ∑ e : Fin n, if e.val < i.succ.val then H.freshBirthValues e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hlt : e.val < i.val
    · simp [hlt, Nat.le_of_lt hlt]
    · simp [hlt]
  unfold birthPrefixAfter birthPrefixBefore
  rw [hg]
  exact add_le_add (add_le_add (le_refl _) le_rfl) hf


theorem birthPrefixAfter_le_before_of_lt (b j : Fin (n + 1)) (hbj : b < j) :
    H.birthPrefixAfter b ≤ H.birthPrefixBefore j := by
  have hg :
      (∑ k : Fin (n + 1), if k.val ≤ b.val then H.ghostBirthValues k else 0) ≤
        ∑ k : Fin (n + 1), if k.val < j.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hleft : k.val ≤ b.val
    · have hright : k.val < j.val := by
        exact lt_of_le_of_lt hleft (Fin.lt_iff_val_lt_val.mp hbj)
      simp [hleft, hright]
    · simp [hleft]
  have hf :
      (∑ e : Fin n, if e.val < b.val then H.freshBirthValues e else 0) ≤
        ∑ e : Fin n, if e.val < j.val then H.freshBirthValues e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hleft : e.val < b.val
    · have hright : e.val < j.val := lt_trans hleft (Fin.lt_iff_val_lt_val.mp hbj)
      simp [hleft, hright]
    · simp [hleft]
  unfold birthPrefixAfter birthPrefixBefore
  exact add_le_add (add_le_add (le_refl _) hg) hf

theorem no_ghost_birth_after_prefix_lt (hd : H.DistinctBirths)
    (b j : Fin (n + 1)) (hbj : b < j) {p : ℕ} (hp : p ∈ H.birthPrefixAfter b) :
    p ∉ H.ghostBirthValues j := by
  have hp' : p ∈ H.birthPrefixBefore j :=
    Multiset.mem_of_le (H.birthPrefixAfter_le_before_of_lt b j hbj) hp
  exact (Multiset.disjoint_left.mp (H.birthPrefixBefore_ghost_disjoint hd j)) hp'

theorem ghost_live_predecessor_lt (hH : H.Valid) (hd : H.DistinctBirths)
    (b j : Fin (n + 1)) (hbj : b < j) {p : ℕ}
    (hp : p ∈ H.birthPrefixAfter b) (hNext : p ∈ liveValues (H.after j)) :
    p ∈ liveValues (H.before j) := by
  have hnot := H.no_ghost_birth_after_prefix_lt hd b j hbj hp
  have hmem := Multiset.mem_of_le (H.ghost_liveValues_le hH j) hNext
  rcases Multiset.mem_add.mp hmem with hprev | hnew
  · exact hprev
  · exact (hnot hnew).elim

theorem activePrime_iff_visit (i : Fin (n + 1)) (g : P.BigGroup) (p : P.Prime g.val) :
    p ∈ activePrimes (H.before i).2.1 g.val ↔ i ∈ H.toResiduePath.activeVisits g p := by
  simp [activePrimes, ResiduePath.activeVisits, MemoryHistory.toResiduePath, eq_comm]

theorem no_fresh_after_prefix (hd : H.DistinctBirths) (b : Fin (n + 1)) (i : Fin n)
    (hbi : b ≤ i.castSucc) {p : ℕ} (hp : p ∈ H.birthPrefixAfter b) :
    p ∉ H.freshBirthValues i := by
  have hp' : p ∈ H.birthPrefixAfter i.castSucc :=
    Multiset.mem_of_le (H.birthPrefixAfter_mono b i.castSucc hbi) hp
  exact (Multiset.disjoint_left.mp (H.birthPrefixAfter_fresh_disjoint hd i)) hp'

theorem no_ghost_after_prefix (hd : H.DistinctBirths) (b : Fin (n + 1)) (i : Fin n)
    (hbi : b ≤ i.castSucc) {p : ℕ} (hp : p ∈ H.birthPrefixAfter b) :
    p ∉ H.ghostBirthValues i.succ := by
  have hp' : p ∈ H.birthPrefixBefore i.succ :=
    Multiset.mem_of_le
      ((H.birthPrefixAfter_mono b i.castSucc hbi).trans
        (H.birthPrefixAfter_castSucc_le_before_succ i)) hp
  exact (Multiset.disjoint_left.mp (H.birthPrefixBefore_ghost_disjoint hd i.succ)) hp'

theorem edge_live_predecessor (hH : H.Valid) (hd : H.DistinctBirths)
    (b : Fin (n + 1)) (i : Fin n) (hbi : b ≤ i.castSucc) {p : ℕ}
    (hp : p ∈ H.birthPrefixAfter b) (hNext : p ∈ liveValues (H.before i.succ)) :
    p ∈ liveValues (H.after i.castSucc) := by
  have hnot := H.no_fresh_after_prefix hd b i hbi hp
  have hmem := Multiset.mem_of_le (H.edge_liveValues_le EdgeLiveConservationTask_proof hH i) hNext
  rcases Multiset.mem_add.mp hmem with hprev | hnew
  · exact hprev
  · exact (hnot hnew).elim

theorem ghost_live_predecessor (hH : H.Valid) (hd : H.DistinctBirths)
    (b : Fin (n + 1)) (i : Fin n) (hbi : b ≤ i.castSucc) {p : ℕ}
    (hp : p ∈ H.birthPrefixAfter b) (hNext : p ∈ liveValues (H.after i.succ)) :
    p ∈ liveValues (H.before i.succ) := by
  have hnot := H.no_ghost_after_prefix hd b i hbi hp
  have hmem := Multiset.mem_of_le (H.ghost_liveValues_le hH i.succ) hNext
  rcases Multiset.mem_add.mp hmem with hprev | hnew
  · exact hprev
  · exact (hnot hnew).elim



theorem birthPrefixBefore_le_after (i : Fin (n + 1)) :
    H.birthPrefixBefore i ≤ H.birthPrefixAfter i := by
  have hg :
      (∑ k : Fin (n + 1), if k.val < i.val then H.ghostBirthValues k else 0) ≤
        ∑ k : Fin (n + 1), if k.val ≤ i.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hlt : k.val < i.val <;> by_cases hle : k.val ≤ i.val <;>
      simp [hlt, hle] <;> omega
  unfold birthPrefixBefore birthPrefixAfter
  exact add_le_add (add_le_add (le_refl _) hg) le_rfl

/-- The finite global live-prime multiset contains every prime in one group. -/
theorem groupLive_mem_liveValues {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    {p : P.Prime g.val} (hp : p ∈ groupLivePrimes s g) : p.val ∈ liveValues s := by
  have hle : (groupLivePrimes s g).map Subtype.val ≤ liveValues s := by
    unfold liveValues
    exact Finset.single_le_sum (f := fun h : P.BigGroup => (groupLivePrimes s h).map Subtype.val)
      (fun _ _ => Multiset.zero_le _) (Finset.mem_univ g)
  exact Multiset.mem_of_le hle (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)

/-- A numerical prime in the global live multiset belongs to its unique group. -/
theorem liveValues_mem_groupLive {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (p : P.Prime g.val) (hp : p.val ∈ liveValues s) : p ∈ groupLivePrimes s g := by
  simp only [liveValues, Multiset.mem_sum, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨h, hp⟩
  rcases Multiset.mem_map.mp hp with ⟨q, hq, hval⟩
  have hgroup : h.val = g.val := by
    by_contra hne
    have hqg : q.val ∈ P.primes g.val := by rw [hval]; exact p.property
    exact (Finset.disjoint_left.mp (P.disjoint h.val g.val hne)) q.property hqg
  have hh : h = g := Subtype.ext hgroup
  subst h
  have hqeq : q = p := Subtype.ext hval
  rw [hqeq] at hq
  exact hq

def liveVisits (g : P.BigGroup) (p : P.Prime g.val) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i =>
    p.val ∈ liveValues (H.before i) ∨ p.val ∈ liveValues (H.after i))

def lifeSpan (g : P.BigGroup) (p : P.Prime g.val) : PrimeSpan n := by
  classical
  let L := H.liveVisits g p
  exact if h : L.Nonempty then some (L.min' h, L.max' h) else none

def lifeAssignment : LifespanAssignment P n := fun g p => H.lifeSpan g p

theorem liveVisits_mem {g : P.BigGroup} {p : P.Prime g.val} {i : Fin (n + 1)}
    (hi : i ∈ H.liveVisits g p) :
    p.val ∈ liveValues (H.before i) ∨ p.val ∈ liveValues (H.after i) :=
  (Finset.mem_filter.mp hi).2

theorem activeVisits_subset_liveVisits {hH : H.Valid} (g : P.BigGroup) (p : P.Prime g.val) :
    (H.toResiduePath.activeVisits g p) ⊆ H.liveVisits g p := by
  intro i hi
  have hlabel : ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p := by
    change i ∈ Finset.univ.filter
      (fun i => ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p) at hi
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨j, hj⟩ := hlabel
  have hpAct : p ∈ activePrimes (H.before i).2.1 g.val := by
    unfold activePrimes
    simp only [Multiset.mem_sum]
    exact ⟨j, Finset.mem_univ j, Multiset.mem_singleton.mpr hj.symm⟩
  have hpLive : p ∈ groupLivePrimes (H.before i) g :=
    Multiset.mem_add.mpr (Or.inl hpAct)
  have hpGlobal := groupLive_mem_liveValues (H.before i) g hpLive
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hpGlobal⟩


theorem slotPrimes_mem_active {M : ℕ} (a : P.Labels M) (g : P.Group)
    (B : Finset (Fin M)) {p : P.Prime g} (hp : p ∈ slotPrimes (a g) B) :
    p ∈ activePrimes a g := by
  rw [slotPrimes_eq_val_map] at hp
  rcases Multiset.mem_map.mp hp with ⟨i, hi, hpi⟩
  unfold activePrimes
  simp only [Multiset.mem_sum]
  exact ⟨i, Finset.mem_univ i, Multiset.mem_singleton.mpr hpi.symm⟩

theorem edge_pending_live_backward (hH : H.Valid) (hd : H.DistinctBirths)
    (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val)
    (hp : p ∈ pendingPrimes ((H.before i.succ).2.2 g)) :
    p.val ∈ liveValues (H.after i.castSucc) := by
  let ss := permuteActive (H.edge i).1 (H.after i.castSucc)
  let tt := permuteActive (H.edge i).2.1 (H.before i.succ)
  let ν := A.pattern (H.edge i).2.2.1
  let u := (H.edge i).2.2.2.1
  let c := (H.edge i).2.2.2.2
  have hraw : rawEdgeValid A ν (edgeForward i) u ss tt c := (hH.2.2.2 i).1
  have hcons := EdgeLiveConservationTask_proof F P J m A ν (edgeForward i) u
    ss tt c hraw g
  have hpT : p ∈ pendingPrimes (tt.2.2 g) := by simpa [tt, permuteActive] using hp
  have hND := H.liveValues_nodup_of_distinct hH hd i.succ
  have hdisT0 := big_live_structure (H.before i.succ) hND.1 g
  have hdisT : Disjoint (activePrimes tt.2.1 g.val) (pendingPrimes (tt.2.2 g)) := by
    simpa [tt, permuteActive, activePrimes_act] using hdisT0.2.2
  have hL : p ∈ activePrimes tt.2.1 g.val + pendingPrimes (tt.2.2 g) +
      slotPrimes (ss.2.1 g.val) (unsharedDroppedSlots ν g.val (c.1 g)) := by
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hpT)))
  rw [hcons] at hL
  rcases Multiset.mem_add.mp hL with hS | hTD
  · rcases Multiset.mem_add.mp hS with hSA | hSP
    · have hgroup : p ∈ groupLivePrimes (H.after i.castSucc) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inl (by simpa [ss, permuteActive, activePrimes_act] using hSA))
      exact groupLive_mem_liveValues (H.after i.castSucc) g hgroup
    · have hgroup : p ∈ groupLivePrimes (H.after i.castSucc) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr (by simpa [ss, permuteActive] using hSP))
      exact groupLive_mem_liveValues (H.after i.castSucc) g hgroup
  · have hActive : p ∈ activePrimes tt.2.1 g.val :=
      slotPrimes_mem_active tt.2.1 g.val _ hTD
    exact False.elim ((Multiset.disjoint_left.mp hdisT) hActive hpT)

theorem edge_pending_live_forward (hH : H.Valid) (hd : H.DistinctBirths)
    (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val)
    (hp : p ∈ pendingPrimes ((H.after i.castSucc).2.2 g)) :
    p.val ∈ liveValues (H.before i.succ) := by
  let ss := permuteActive (H.edge i).1 (H.after i.castSucc)
  let tt := permuteActive (H.edge i).2.1 (H.before i.succ)
  let ν := A.pattern (H.edge i).2.2.1
  let u := (H.edge i).2.2.2.1
  let c := (H.edge i).2.2.2.2
  have hraw : rawEdgeValid A ν (edgeForward i) u ss tt c := (hH.2.2.2 i).1
  have hcons := EdgeLiveConservationTask_proof F P J m A ν (edgeForward i) u
    ss tt c hraw g
  have hpS : p ∈ pendingPrimes (ss.2.2 g) := by simpa [ss, permuteActive] using hp
  have hND := H.liveValues_nodup_of_distinct hH hd i.castSucc
  have hdisS0 := big_live_structure (H.after i.castSucc) hND.2 g
  have hdisS : Disjoint (activePrimes ss.2.1 g.val) (pendingPrimes (ss.2.2 g)) := by
    simpa [ss, permuteActive, activePrimes_act] using hdisS0.2.2
  have hR : p ∈ activePrimes ss.2.1 g.val + pendingPrimes (ss.2.2 g) +
      slotPrimes (tt.2.1 g.val) (unsharedDroppedSlots ν g.val (c.2.1 g)) := by
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hpS)))
  have hL : p ∈ activePrimes tt.2.1 g.val + pendingPrimes (tt.2.2 g) +
      slotPrimes (ss.2.1 g.val) (unsharedDroppedSlots ν g.val (c.1 g)) := by
    simpa only [hcons] using hR
  rcases Multiset.mem_add.mp hL with hT | hSD
  · rcases Multiset.mem_add.mp hT with hTA | hTP
    · have hgroup : p ∈ groupLivePrimes (H.before i.succ) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inl (by simpa [tt, permuteActive, activePrimes_act] using hTA))
      exact groupLive_mem_liveValues (H.before i.succ) g hgroup
    · have hgroup : p ∈ groupLivePrimes (H.before i.succ) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr (by simpa [tt, permuteActive] using hTP))
      exact groupLive_mem_liveValues (H.before i.succ) g hgroup
  · have hActive : p ∈ activePrimes ss.2.1 g.val := slotPrimes_mem_active ss.2.1 g.val _ hSD
    exact False.elim ((Multiset.disjoint_left.mp hdisS) hActive hpS)


theorem no_pendingBefore_min (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty) :
    p ∉ pendingPrimes ((H.before ((H.liveVisits g p).min' hL)).2.2 g) := by
  let b := (H.liveVisits g p).min' hL
  intro hp
  by_cases hb0 : b = 0
  · have hpB : p ∈ pendingPrimes ((H.before b).2.2 g) := by
      change p ∈ pendingPrimes ((H.before b).2.2 g)
      exact hp
    have hp0 : p ∈ pendingPrimes ((H.before 0).2.2 g) := by
      simpa only [hb0] using hpB
    have hzero := hH.1 g
    have hzeroP : pendingPrimes ((H.before 0).2.2 g) = 0 := by
      calc
        _ = pendingPrimes (0 : P.Memory g.val) := congrArg pendingPrimes hzero
        _ = 0 := by simp [pendingPrimes]
    have hp0 := Eq.mp (congrArg (fun z : Multiset (P.Prime g.val) => p ∈ z) hzeroP) hp0
    simpa using hp0
  · have hbpos : 0 < b.val := by
      by_contra h
      have heq : b.val = 0 := Nat.eq_zero_of_not_pos h
      exact hb0 (Fin.ext heq)
    let e : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
    have he : e.succ = b := by
      apply Fin.ext
      simp only [Fin.val_succ]
      dsimp [e]
      omega
    have hpE : p ∈ pendingPrimes ((H.before e.succ).2.2 g) := by rw [he]; exact hp
    have hprev := H.edge_pending_live_backward hH hd e g p hpE
    have hprevVisit : e.castSucc ∈ H.liveVisits g p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hprev⟩
    have hmin : b ≤ e.castSucc := Finset.min'_le _ _ hprevVisit
    have hltVal : e.castSucc.val < b.val := by
      simp only [Fin.val_castSucc]
      dsimp [e]
      omega
    have hlt : e.castSucc < b := Fin.lt_iff_val_lt_val.mpr hltVal
    exact (not_lt_of_ge hmin) hlt

theorem no_pendingAfter_max (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty) :
    p ∉ pendingPrimes ((H.after ((H.liveVisits g p).max' hL)).2.2 g) := by
  let s := (H.liveVisits g p).max' hL
  intro hp
  by_cases hlast : s = Fin.last n
  · have hpS : p ∈ pendingPrimes ((H.after s).2.2 g) := by
      change p ∈ pendingPrimes ((H.after s).2.2 g)
      exact hp
    have hpLast : p ∈ pendingPrimes ((H.after (Fin.last n)).2.2 g) := by
      simpa only [hlast] using hpS
    have hzero := hH.2.1 g
    have hzeroP : pendingPrimes ((H.after (Fin.last n)).2.2 g) = 0 := by
      calc
        _ = pendingPrimes (0 : P.Memory g.val) := congrArg pendingPrimes hzero
        _ = 0 := by simp [pendingPrimes]
    have hp0 := Eq.mp (congrArg (fun z : Multiset (P.Prime g.val) => p ∈ z) hzeroP) hpLast
    simpa using hp0
  · have hslt : s.val < n := by
      have hsle : s.val ≤ n := Nat.lt_succ_iff.mp s.isLt
      have hsne : s.val ≠ n := by
        intro heq
        apply hlast
        exact Fin.ext heq
      omega
    let e : Fin n := ⟨s.val, hslt⟩
    have he : e.castSucc = s := Fin.ext rfl
    have hpE : p ∈ pendingPrimes ((H.after e.castSucc).2.2 g) := by rw [he]; exact hp
    have hnext := H.edge_pending_live_forward hH hd e g p hpE
    have hnextVisit : e.succ ∈ H.liveVisits g p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hnext⟩
    have hmax : e.succ ≤ s := Finset.le_max' _ _ hnextVisit
    have hlt : s < e.succ := by
      apply Fin.lt_iff_val_lt_val.mpr
      dsimp [e]
      omega
    exact (not_lt_of_ge hmax) hlt

theorem first_noactive_pendingAfter (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).min' hL)).2.1 g.val) :
    p ∈ pendingPrimes ((H.after ((H.liveVisits g p).min' hL)).2.2 g) := by
  let b := (H.liveVisits g p).min' hL
  have hAt := H.liveVisits_mem (Finset.min'_mem (H.liveVisits g p) hL)
  have hActAfter : p ∉ activePrimes (H.after b).2.1 g.val := by
    have heq := (hH.2.2.1 b).2.1
    intro ha
    apply hAct
    simpa only [← heq] using ha
  have hBeforeNot : p ∉ pendingPrimes ((H.before b).2.2 g) := by
    simpa [b] using H.no_pendingBefore_min hH hd g p hL
  rcases hAt with hBefore | hAfter
  · have hgroup := liveValues_mem_groupLive (H.before b) g p hBefore
    rcases Multiset.mem_add.mp hgroup with hActive | hPending
    · exact (hAct hActive).elim
    · exact (hBeforeNot hPending).elim
  · have hgroup := liveValues_mem_groupLive (H.after b) g p hAfter
    rcases Multiset.mem_add.mp hgroup with hActive | hPending
    · exact (hActAfter hActive).elim
    · exact hPending

theorem last_noactive_pendingBefore (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).max' hL)).2.1 g.val) :
    p ∈ pendingPrimes ((H.before ((H.liveVisits g p).max' hL)).2.2 g) := by
  let s := (H.liveVisits g p).max' hL
  have hAt := H.liveVisits_mem (Finset.max'_mem (H.liveVisits g p) hL)
  have hActAfter : p ∉ activePrimes (H.after s).2.1 g.val := by
    have heq := (hH.2.2.1 s).2.1
    intro ha
    apply hAct
    simpa only [← heq] using ha
  have hAfterNot : p ∉ pendingPrimes ((H.after s).2.2 g) := by
    simpa [s] using H.no_pendingAfter_max hH hd g p hL
  rcases hAt with hBefore | hAfter
  · have hgroup := liveValues_mem_groupLive (H.before s) g p hBefore
    rcases Multiset.mem_add.mp hgroup with hActive | hPending
    · exact (hAct hActive).elim
    · exact hPending
  · have hgroup := liveValues_mem_groupLive (H.after s) g p hAfter
    rcases Multiset.mem_add.mp hgroup with hActive | hPending
    · exact (hActAfter hActive).elim
    · exact (hAfterNot hPending).elim

theorem ghostBirth_particle_zero_at_first (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).min' hL)).2.1 g.val) :
    ∃ z ∈ (H.after ((H.liveVisits g p).min' hL)).2.2 g,
      z.1 = p ∧ z.2 = 0 := by
  let b := (H.liveVisits g p).min' hL
  have hpAfter := H.first_noactive_pendingAfter hH hd g p hL hAct
  rcases Multiset.mem_map.mp hpAfter with ⟨z, hzAfter, hzPrime⟩
  have hGhost := (hH.2.2.1 b).2.2 g
  have hEq := hGhost.2
  have hzSum : z ∈ deleteMemoryIndices ((H.before b).2.2 g) ((H.ghost b).1 g) +
      zeroBirthBatch ((H.ghost b).2.2 g) :=
    Eq.mp (congrArg (fun m : P.Memory g.val => z ∈ m) hEq).symm hzAfter
  rcases Multiset.mem_add.mp hzSum with hzDel | hzBirth
  · have hpart := memory_indices_partition ((H.before b).2.2 g) ((H.ghost b).1 g)
    have hdelLe : deleteMemoryIndices ((H.before b).2.2 g) ((H.ghost b).1 g) ≤
        (H.before b).2.2 g := by
      have hle := Multiset.le_add_right
        (deleteMemoryIndices ((H.before b).2.2 g) ((H.ghost b).1 g))
        (((H.ghost b).1 g).val.map (memoryEntry ((H.before b).2.2 g)))
      rw [hpart] at hle
      exact hle
    have hzBefore := Multiset.mem_of_le hdelLe hzDel
    have hpBefore : p ∈ pendingPrimes ((H.before b).2.2 g) :=
      Multiset.mem_map.mpr ⟨z, hzBefore, hzPrime⟩
    have hnone := H.no_pendingBefore_min hH hd g p hL
    exact (hnone (by simpa [b] using hpBefore)).elim
  · obtain ⟨j, hzEq⟩ := (zeroBirthBatch_mem _ _).mp hzBirth
    have hBatchLe : zeroBirthBatch ((H.ghost b).2.2 g) ≤ (H.after b).2.2 g :=
      Eq.mp (congrArg (fun m : P.Memory g.val =>
        zeroBirthBatch ((H.ghost b).2.2 g) ≤ m) hEq) (Multiset.le_add_left _ _)
    have hzMem := Multiset.mem_of_le hBatchLe hzBirth
    have hz0 : z.2 = 0 := by rw [hzEq]
    exact ⟨z, hzMem, hzPrime, hz0⟩

theorem ghostStop_particle_zero_at_last (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).max' hL)).2.1 g.val) :
    ∃ z ∈ (H.before ((H.liveVisits g p).max' hL)).2.2 g,
      z.1 = p ∧ z.2 = 0 := by
  let s := (H.liveVisits g p).max' hL
  have hpBefore := H.last_noactive_pendingBefore hH hd g p hL hAct
  rcases Multiset.mem_map.mp hpBefore with ⟨z, hzBefore, hzPrime⟩
  have hGhost := (hH.2.2.1 s).2.2 g
  have hEq := hGhost.2
  have hzNotAfter : z ∉ (H.after s).2.2 g := by
    intro hz
    have hpAfter : p ∈ pendingPrimes ((H.after s).2.2 g) :=
      Multiset.mem_map.mpr ⟨z, hz, hzPrime⟩
    exact (H.no_pendingAfter_max hH hd g p hL) (by simpa [s] using hpAfter)
  have hPart : z ∈ deleteMemoryIndices ((H.before s).2.2 g) ((H.ghost s).1 g) +
      ((H.ghost s).1 g).val.map (memoryEntry ((H.before s).2.2 g)) := by
    rw [memory_indices_partition]
    exact hzBefore
  rcases Multiset.mem_add.mp hPart with hzDel | hzSelected
  · have hdelLe : deleteMemoryIndices ((H.before s).2.2 g) ((H.ghost s).1 g) ≤
        (H.after s).2.2 g :=
      Eq.mp (congrArg (fun m : P.Memory g.val =>
        deleteMemoryIndices ((H.before s).2.2 g) ((H.ghost s).1 g) ≤ m) hEq)
        (Multiset.le_add_right _ _)
    exact (hzNotAfter (Multiset.mem_of_le hdelLe hzDel)).elim
  · rcases Multiset.mem_map.mp hzSelected with ⟨j, hj, hzj⟩
    have hjB : j ∈ (H.ghost s).1 g := by simpa using hj
    have hjZero : (memoryEntry ((H.before s).2.2 g) j).2 = 0 := by
      have hsubset := hGhost.1
      have hmem := hsubset hjB
      simpa [zeroMemoryIndices] using (Finset.mem_filter.mp hmem).2
    have hzZero : z.2 = 0 := by rw [← hzj]; exact hjZero
    exact ⟨z, hzBefore, hzPrime, hzZero⟩

theorem active_anchor_hit (hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧
      H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1))
    (hi : i ∈ H.toResiduePath.activeVisits g p) :
    (H.toResiduePath.offset i : ZMod p.val) = (H.anchorOffset p.val : ZMod p.val) := by
  have hlabel : ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p := by
    change i ∈ Finset.univ.filter
      (fun i => ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p) at hi
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨j, hj⟩ := hlabel
  have h := (hAnch i).1.1 g j
  cases hj
  exact h

theorem birthAnchor_zero (hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧
      H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1))
    (z : P.Particle g.val) (hz : z ∈ (H.after i).2.2 g)
    (hp : z.1 = p) (hz0 : z.2 = 0) :
    ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) = 0 := by
  have hInv := (hAnch i).2.2 g z hz
  cases hp
  exact hInv.symm.trans hz0

theorem stopAnchor_zero (hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧
      H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1))
    (z : P.Particle g.val) (hz : z ∈ (H.before i).2.2 g)
    (hp : z.1 = p) (hz0 : z.2 = 0) :
    ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) = 0 := by
  have hInv := (hAnch i).1.2 g z hz
  cases hp
  exact hInv.symm.trans hz0

theorem birthPrefixAfter_at_first (hH : H.Valid) (g : P.BigGroup) (p : P.Prime g.val)
    (hL : (H.liveVisits g p).Nonempty) :
    p.val ∈ H.birthPrefixAfter ((H.liveVisits g p).min' hL) := by
  let b := (H.liveVisits g p).min' hL
  have hAt := H.liveVisits_mem (Finset.min'_mem (H.liveVisits g p) hL)
  rcases hAt with hBefore | hAfter
  · have hprefix := (H.liveValues_prefix hH b).1
    have hp := Multiset.mem_of_le hprefix hBefore
    exact Multiset.mem_of_le (H.birthPrefixBefore_le_after b) hp
  · exact Multiset.mem_of_le (H.liveValues_prefix hH b).2 hAfter

theorem firstOffset_eq_anchor (hH : H.Valid) (hd : H.DistinctBirths)
    (hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty) :
    (H.toResiduePath.offset ((H.liveVisits g p).min' hL) : ZMod p.val) =
      (H.anchorOffset p.val : ZMod p.val) := by
  let b := (H.liveVisits g p).min' hL
  by_cases hAct : p ∈ activePrimes (H.before b).2.1 g.val
  · have hVisit := (H.activePrime_iff_visit b g p).mp hAct
    exact H.active_anchor_hit hAnch g p b hVisit
  · obtain ⟨z, hz, hzp, hz0⟩ := H.ghostBirth_particle_zero_at_first hH hd g p hL (by simpa [b] using hAct)
    have hzero := H.birthAnchor_zero hAnch g p b z hz hzp hz0
    exact sub_eq_zero.mp (by simpa only [Int.cast_sub] using hzero)

theorem lastOffset_eq_anchor (hH : H.Valid) (hd : H.DistinctBirths)
    (hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i))
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty) :
    (H.toResiduePath.offset ((H.liveVisits g p).max' hL) : ZMod p.val) =
      (H.anchorOffset p.val : ZMod p.val) := by
  let s := (H.liveVisits g p).max' hL
  by_cases hAct : p ∈ activePrimes (H.before s).2.1 g.val
  · have hVisit := (H.activePrime_iff_visit s g p).mp hAct
    exact H.active_anchor_hit hAnch g p s hVisit
  · obtain ⟨z, hz, hzp, hz0⟩ := H.ghostStop_particle_zero_at_last hH hd g p hL (by simpa [s] using hAct)
    have hzero := H.stopAnchor_zero hAnch g p s z hz hzp hz0
    exact sub_eq_zero.mp (by simpa only [Int.cast_sub] using hzero)

theorem lifeAssignment_lifespanValid (hH : H.Valid) (hd : H.DistinctBirths)
    (hAnchor : HistoryAnchorTask) : H.toResiduePath.lifespanValid H.lifeAssignment := by
  let hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i) :=
    hAnchor F P J m n A H hH hd
  intro g p
  by_cases hL : (H.liveVisits g p).Nonempty
  · let L := H.liveVisits g p
    let birth := L.min' hL
    let stop := L.max' hL
    have hS : H.lifeAssignment g p = some (birth, stop) := by
      simp [lifeAssignment, lifeSpan, L, birth, stop, hL]
    rw [hS]
    unfold ResiduePath.spanValid
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.min'_le L stop (Finset.max'_mem L hL)
    · intro hEmpty
      by_contra hlt
      have hsb : stop ≤ birth := not_lt.mp hlt
      have hEq : birth = stop := le_antisymm (Finset.min'_le L stop (Finset.max'_mem L hL)) hsb
      have hNoAct : p ∉ activePrimes (H.before birth).2.1 g.val := by
        intro hAct
        have hVisit := (H.activePrime_iff_visit birth g p).mp hAct
        rw [hEmpty] at hVisit
        exact Finset.notMem_empty _ hVisit
      have hBirthPending := H.first_noactive_pendingAfter hH hd g p hL (by simpa [L, birth] using hNoAct)
      have hStopNoPending := H.no_pendingAfter_max hH hd g p hL
      exact hStopNoPending (by simpa [L, birth, stop, hEq] using hBirthPending)
    · intro i hi
      have hmem : i ∈ L := H.activeVisits_subset_liveVisits (hH := hH) g p hi
      exact ⟨Finset.min'_le L i hmem, Finset.le_max' L i hmem⟩
    · have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hL
      have hStop := H.lastOffset_eq_anchor hH hd hAnch g p hL
      rw [Int.cast_sub, hStop, hBirth]
      simp
    · intro i hi
      have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hL
      have hHit := H.active_anchor_hit hAnch g p i hi
      rw [Int.cast_sub, hHit, hBirth]
      simp
  · have hS : H.lifeAssignment g p = none := by
      simp [lifeAssignment, lifeSpan, hL]
    rw [hS]
    unfold ResiduePath.spanValid
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hL ⟨i, H.activeVisits_subset_liveVisits (hH := hH) g p hi⟩


theorem live_interval_global (hH : H.Valid) (hd : H.DistinctBirths) (p : ℕ) :
    ∀ j : Fin (n + 1), ∀ b : Fin (n + 1), b ≤ j →
      p ∈ H.birthPrefixAfter b →
      (p ∈ liveValues (H.before j) ∨ p ∈ liveValues (H.after j)) →
      ∀ k : Fin (n + 1), b ≤ k → k ≤ j →
        p ∈ liveValues (H.before k) ∨ p ∈ liveValues (H.after k) := by
  intro j
  induction j using Fin.induction with
  | zero =>
      intro b hb hp hEnd k hbk hkj
      have hb0 : b = 0 := le_antisymm hb (Fin.zero_le b)
      have hk0 : k = 0 := le_antisymm hkj (Fin.zero_le k)
      subst b
      subst k
      exact hEnd
  | succ j ih =>
      intro b hbj hp hEnd k hbk hkj
      by_cases hke : k = j.succ
      · subst k
        exact hEnd
      · have hkj' : k ≤ j.castSucc := by
          apply Fin.le_iff_val_le_val.mpr
          have hle := Fin.le_iff_val_le_val.mp hkj
          have hne : k.val ≠ j.val + 1 := by
            intro he
            apply hke
            apply Fin.ext
            simpa only [Fin.val_succ] using he
          have hbound : k.val ≤ j.val := by
            simp only [Fin.val_succ] at hle
            omega
          simpa only [Fin.val_castSucc] using hbound
        have hbj' : b ≤ j.castSucc := hbk.trans hkj'
        have hAfterPrev : p ∈ liveValues (H.after j.castSucc) := by
          rcases hEnd with hBefore | hAfter
          · exact H.edge_live_predecessor hH hd b j hbj' hp hBefore
          · have hBefore : p ∈ liveValues (H.before j.succ) :=
              H.ghost_live_predecessor hH hd b j hbj' hp hAfter
            exact H.edge_live_predecessor hH hd b j hbj' hp hBefore
        have hPrev := ih b hbj' hp (Or.inr hAfterPrev)
        exact hPrev k hbk hkj'


theorem live_before_between (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (i : Fin (n + 1))
    (hb : (H.liveVisits g p).min' hL ≤ i)
    (hi : i ≤ (H.liveVisits g p).max' hL)
    (hstrict : (H.liveVisits g p).min' hL < i) :
    p.val ∈ liveValues (H.before i) := by
  let b := (H.liveVisits g p).min' hL
  let s := (H.liveVisits g p).max' hL
  have hbs : b ≤ s := Finset.min'_le _ s (Finset.max'_mem _ hL)
  have hpref := H.birthPrefixAfter_at_first hH g p hL
  have hend := H.liveVisits_mem (Finset.max'_mem (H.liveVisits g p) hL)
  have hAt := H.live_interval_global hH hd p s b hbs hpref hend i (by simpa [b] using hb)
    (by simpa [s] using hi)
  rcases hAt with hBefore | hAfter
  · exact hBefore
  · exact H.ghost_live_predecessor_lt hH hd b i (by simpa [b] using hstrict) hpref hAfter

theorem live_after_before_stop (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
    (i : Fin n)
    (hb : (H.liveVisits g p).min' hL ≤ i.castSucc)
    (hi : i.castSucc < (H.liveVisits g p).max' hL) :
    p.val ∈ liveValues (H.after i.castSucc) := by
  let b := (H.liveVisits g p).min' hL
  let s := (H.liveVisits g p).max' hL
  have hbs : b ≤ s := Finset.min'_le _ s (Finset.max'_mem _ hL)
  have hpref := H.birthPrefixAfter_at_first hH g p hL
  have hend := H.liveVisits_mem (Finset.max'_mem (H.liveVisits g p) hL)
  have hnext : i.succ ≤ s := by
    apply Fin.le_iff_val_le_val.mpr
    have hlt0 := Fin.lt_iff_val_lt_val.mp (by simpa [s] using hi)
    have hlt : i.val < s.val := by simpa only [Fin.val_castSucc] using hlt0
    simpa only [Fin.val_succ] using (Nat.succ_le_of_lt hlt)
  have hAt := H.live_interval_global hH hd p s b hbs hpref hend i.succ
    (by simpa [b] using (hb.trans (Fin.castSucc_le_succ i))) (by simpa [s] using hnext)
  rcases hAt with hBefore | hAfter
  · exact H.edge_live_predecessor hH hd b i (by simpa [b] using hb) hpref hBefore
  · have hBefore : p.val ∈ liveValues (H.before i.succ) :=
      H.ghost_live_predecessor hH hd b i (by simpa [b] using hb) hpref hAfter
    exact H.edge_live_predecessor hH hd b i (by simpa [b] using hb) hpref hBefore


theorem pendingBefore_iff_memory (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1)) :
    H.toResiduePath.pendingBefore g p (H.lifeAssignment g p) i ↔
      p ∈ pendingPrimes ((H.before i).2.2 g) := by
  by_cases hL : (H.liveVisits g p).Nonempty
  · let birth := (H.liveVisits g p).min' hL
    let stop := (H.liveVisits g p).max' hL
    have hS : H.lifeAssignment g p = some (birth, stop) := by
      simp [lifeAssignment, lifeSpan, birth, stop, hL]
    rw [hS]
    simp only [ResiduePath.pendingBefore]
    constructor
    · rintro ⟨hbi, his, hnot⟩
      have hBefore := H.live_before_between hH hd g p hL i hbi.le his hbi
      have hAct : p ∉ activePrimes (H.before i).2.1 g.val := by
        intro ha
        exact hnot ((H.activePrime_iff_visit i g p).mp ha)
      have hgroup := liveValues_mem_groupLive (H.before i) g p hBefore
      rcases Multiset.mem_add.mp hgroup with ha | hpending
      · exact (hAct ha).elim
      · exact hpending
    · intro hpending
      have hgroup : p ∈ groupLivePrimes (H.before i) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr hpending)
      have hglobal := groupLive_mem_liveValues (H.before i) g hgroup
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hglobal⟩
      have hbi : birth ≤ i := by
        exact Finset.min'_le _ _ hiLive
      have his : i ≤ stop := Finset.le_max' _ _ hiLive
      have hstrict : birth < i := by
        by_contra hn
        have heq : i = birth := le_antisymm (not_lt.mp hn) hbi
        have hnone := H.no_pendingBefore_min hH hd g p hL
        exact hnone (by simpa [birth, heq] using hpending)
      have hnd := H.liveValues_nodup_of_distinct hH hd i
      have hstruct := big_live_structure (H.before i) hnd.1 g
      have hnot : i ∉ H.toResiduePath.activeVisits g p := by
        intro hv
        have ha := (H.activePrime_iff_visit i g p).mpr hv
        exact (Multiset.disjoint_left.mp hstruct.2.2) ha hpending
      exact ⟨hstrict, his, hnot⟩
  · have hS : H.lifeAssignment g p = none := by
      simp [lifeAssignment, lifeSpan, hL]
    rw [hS]
    simp only [ResiduePath.pendingBefore]
    constructor
    · intro hfalse
      exact hfalse.elim
    · intro hpending
      have hgroup : p ∈ groupLivePrimes (H.before i) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr hpending)
      have hglobal := groupLive_mem_liveValues (H.before i) g hgroup
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hglobal⟩
      exact hL ⟨i, hiLive⟩

theorem pendingAfter_iff_memory (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1)) :
    H.toResiduePath.pendingAfter g p (H.lifeAssignment g p) i ↔
      p ∈ pendingPrimes ((H.after i).2.2 g) := by
  by_cases hL : (H.liveVisits g p).Nonempty
  · let birth := (H.liveVisits g p).min' hL
    let stop := (H.liveVisits g p).max' hL
    have hS : H.lifeAssignment g p = some (birth, stop) := by
      simp [lifeAssignment, lifeSpan, birth, stop, hL]
    rw [hS]
    simp only [ResiduePath.pendingAfter]
    constructor
    · rintro ⟨hbi, his, hnot⟩
      have hilt : i.val < n := by
        have hlt := Fin.lt_iff_val_lt_val.mp his
        have hstop := stop.isLt
        omega
      let e : Fin n := ⟨i.val, hilt⟩
      have he : e.castSucc = i := Fin.ext rfl
      have hAfter := H.live_after_before_stop hH hd g p hL e
        (by simpa [birth, he] using hbi) (by simpa [stop, he] using his)
      have hActAfter : p ∉ activePrimes (H.after i).2.1 g.val := by
        intro ha
        have heq := (hH.2.2.1 i).2.1
        have hb : p ∈ activePrimes (H.before i).2.1 g.val := by
          simpa only [← heq] using ha
        exact hnot ((H.activePrime_iff_visit i g p).mp hb)
      have hgroup := liveValues_mem_groupLive (H.after i) g p hAfter
      rcases Multiset.mem_add.mp hgroup with ha | hpending
      · exact (hActAfter ha).elim
      · exact hpending
    · intro hpending
      have hgroup : p ∈ groupLivePrimes (H.after i) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr hpending)
      have hglobal := groupLive_mem_liveValues (H.after i) g hgroup
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hglobal⟩
      have hbi : birth ≤ i := Finset.min'_le _ _ hiLive
      have his : i ≤ stop := Finset.le_max' _ _ hiLive
      have hstrict : i < stop := by
        by_contra hn
        have heq : i = stop := le_antisymm his (not_lt.mp hn)
        have hnone := H.no_pendingAfter_max hH hd g p hL
        exact hnone (by simpa [stop, heq] using hpending)
      have hnd := H.liveValues_nodup_of_distinct hH hd i
      have hstruct := big_live_structure (H.after i) hnd.2 g
      have hnot : i ∉ H.toResiduePath.activeVisits g p := by
        intro hv
        have hb := (H.activePrime_iff_visit i g p).mpr hv
        have heq := (hH.2.2.1 i).2.1
        rw [heq] at hb
        exact (Multiset.disjoint_left.mp hstruct.2.2) hb hpending
      exact ⟨hbi, hstrict, hnot⟩
  · have hS : H.lifeAssignment g p = none := by
      simp [lifeAssignment, lifeSpan, hL]
    rw [hS]
    simp only [ResiduePath.pendingAfter]
    constructor
    · intro hfalse
      exact hfalse.elim
    · intro hpending
      have hgroup : p ∈ groupLivePrimes (H.after i) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr hpending)
      have hglobal := groupLive_mem_liveValues (H.after i) g hgroup
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hglobal⟩
      exact hL ⟨i, hiLive⟩




theorem memory_eq_anchor_map_before (i : Fin (n + 1)) (g : P.BigGroup)
    (hAnch : H.AnchorInvariant i (H.before i)) :
    (H.before i).2.2 g =
      (pendingPrimes ((H.before i).2.2 g)).map
        (fun p => (⟨p, ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  let z := (H.before i).2.2 g
  calc
    z = (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) :=
      (memoryEntry_enumeration z).symm
    _ = Finset.univ.val.map (fun k : Fin z.card =>
        (⟨(memoryEntry z k).1,
          ((H.toResiduePath.offset i - H.anchorOffset (memoryEntry z k).1.val : ℤ) :
            ZMod (memoryEntry z k).1.val)⟩ : P.Particle g.val)) := by
          apply Multiset.map_congr rfl
          intro k hk
          have he := hAnch.2 g (memoryEntry z k) (_root_.Erdos821.S2Core.memoryEntry_mem z k)
          exact Sigma.ext rfl (heq_of_eq he)
    _ = _ := by
      rw [_root_.Erdos821.S2Core.pendingPrimes_enumeration z, Multiset.map_map]
      rfl

theorem memory_eq_anchor_map_after (i : Fin (n + 1)) (g : P.BigGroup)
    (hAnch : H.AnchorInvariant i (H.after i)) :
    (H.after i).2.2 g =
      (pendingPrimes ((H.after i).2.2 g)).map
        (fun p => (⟨p, ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  let z := (H.after i).2.2 g
  calc
    z = (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) :=
      (memoryEntry_enumeration z).symm
    _ = Finset.univ.val.map (fun k : Fin z.card =>
        (⟨(memoryEntry z k).1,
          ((H.toResiduePath.offset i - H.anchorOffset (memoryEntry z k).1.val : ℤ) :
            ZMod (memoryEntry z k).1.val)⟩ : P.Particle g.val)) := by
          apply Multiset.map_congr rfl
          intro k hk
          have he := hAnch.2 g (memoryEntry z k) (_root_.Erdos821.S2Core.memoryEntry_mem z k)
          exact Sigma.ext rfl (heq_of_eq he)
    _ = _ := by
      rw [_root_.Erdos821.S2Core.pendingPrimes_enumeration z, Multiset.map_map]
      rfl

theorem pendingBeforePrimes_val_eq (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (i : Fin (n + 1)) :
    (H.toResiduePath.pendingBeforePrimes H.lifeAssignment i g).val =
      pendingPrimes ((H.before i).2.2 g) := by
  have hnd : (pendingPrimes ((H.before i).2.2 g)).Nodup :=
    (big_live_structure (H.before i) (H.liveValues_nodup_of_distinct hH hd i).1 g).2.1
  have hs : H.toResiduePath.pendingBeforePrimes H.lifeAssignment i g =
      (pendingPrimes ((H.before i).2.2 g)).toFinset := by
    ext p
    simp only [ResiduePath.pendingBeforePrimes, Finset.mem_filter, Finset.mem_univ,
      true_and, Multiset.mem_toFinset]
    exact H.pendingBefore_iff_memory hH hd g p i
  rw [hs, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

theorem pendingAfterPrimes_val_eq (hH : H.Valid) (hd : H.DistinctBirths)
    (g : P.BigGroup) (i : Fin (n + 1)) :
    (H.toResiduePath.pendingAfterPrimes H.lifeAssignment i g).val =
      pendingPrimes ((H.after i).2.2 g) := by
  have hnd : (pendingPrimes ((H.after i).2.2 g)).Nodup :=
    (big_live_structure (H.after i) (H.liveValues_nodup_of_distinct hH hd i).2 g).2.1
  have hs : H.toResiduePath.pendingAfterPrimes H.lifeAssignment i g =
      (pendingPrimes ((H.after i).2.2 g)).toFinset := by
    ext p
    simp only [ResiduePath.pendingAfterPrimes, Finset.mem_filter, Finset.mem_univ,
      true_and, Multiset.mem_toFinset]
    exact H.pendingAfter_iff_memory hH hd g p i
  rw [hs, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

theorem memoryBefore_lifecycle_eq (hH : H.Valid) (hd : H.DistinctBirths)
    (hAnchor : HistoryAnchorTask) (i : Fin (n + 1)) (g : P.BigGroup) :
    H.toResiduePath.memoryBefore H.lifeAssignment i g = (H.before i).2.2 g := by
  let hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i) :=
    hAnchor F P J m n A H hH hd
  calc
    H.toResiduePath.memoryBefore H.lifeAssignment i g =
        (H.toResiduePath.pendingBeforePrimes H.lifeAssignment i g).val.map
          (fun p => (⟨p, ((H.toResiduePath.offset i -
            H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) :=
      H.toResiduePath.memoryBefore_eq_map H.lifeAssignment i g
    _ = (pendingPrimes ((H.before i).2.2 g)).map
          (fun p => (⟨p, ((H.toResiduePath.offset i -
            H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
      rw [H.pendingBeforePrimes_val_eq hH hd g i]
    _ = (pendingPrimes ((H.before i).2.2 g)).map
          (fun p => (⟨p, ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
      apply Multiset.map_congr rfl
      intro p hp
      have hBefore := (H.pendingBefore_iff_memory hH hd g p i).2 hp
      have hnon : (H.liveVisits g p).Nonempty := by
        by_contra hnon
        have hnone : H.lifeAssignment g p = none := by
          simp [lifeAssignment, lifeSpan, hnon]
        simp [hnone, ResiduePath.pendingBefore] at hBefore
      have hLifeEq : H.lifeAssignment g p =
          some ((H.liveVisits g p).min' hnon, (H.liveVisits g p).max' hnon) := by
        simp [lifeAssignment, lifeSpan, hnon]
      have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hnon
      have hRes' :
          ((H.toResiduePath.offset i - H.toResiduePath.offset ((H.liveVisits g p).min' hnon) : ℤ) : ZMod p.val) =
            ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) := by
        rw [Int.cast_sub, Int.cast_sub, hBirth]
      have hRes :
          ((H.toResiduePath.offset i - H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val) =
            ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) := by
        simpa [ResiduePath.spanAnchor, hLifeEq] using hRes'
      exact Sigma.ext rfl (heq_of_eq hRes)
    _ = (H.before i).2.2 g := (H.memory_eq_anchor_map_before i g (hAnch i).1).symm

theorem memoryAfter_lifecycle_eq (hH : H.Valid) (hd : H.DistinctBirths)
    (hAnchor : HistoryAnchorTask) (i : Fin (n + 1)) (g : P.BigGroup) :
    H.toResiduePath.memoryAfter H.lifeAssignment i g = (H.after i).2.2 g := by
  let hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i) :=
    hAnchor F P J m n A H hH hd
  calc
    H.toResiduePath.memoryAfter H.lifeAssignment i g =
        (H.toResiduePath.pendingAfterPrimes H.lifeAssignment i g).val.map
          (fun p => (⟨p, ((H.toResiduePath.offset i -
            H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) :=
      H.toResiduePath.memoryAfter_eq_map H.lifeAssignment i g
    _ = (pendingPrimes ((H.after i).2.2 g)).map
          (fun p => (⟨p, ((H.toResiduePath.offset i -
            H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
      rw [H.pendingAfterPrimes_val_eq hH hd g i]
    _ = (pendingPrimes ((H.after i).2.2 g)).map
          (fun p => (⟨p, ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
      apply Multiset.map_congr rfl
      intro p hp
      have hAfter := (H.pendingAfter_iff_memory hH hd g p i).2 hp
      have hnon : (H.liveVisits g p).Nonempty := by
        by_contra hnon
        have hnone : H.lifeAssignment g p = none := by
          simp [lifeAssignment, lifeSpan, hnon]
        simp [hnone, ResiduePath.pendingAfter] at hAfter
      have hLifeEq : H.lifeAssignment g p =
          some ((H.liveVisits g p).min' hnon, (H.liveVisits g p).max' hnon) := by
        simp [lifeAssignment, lifeSpan, hnon]
      have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hnon
      have hRes' :
          ((H.toResiduePath.offset i - H.toResiduePath.offset ((H.liveVisits g p).min' hnon) : ℤ) : ZMod p.val) =
            ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) := by
        rw [Int.cast_sub, Int.cast_sub, hBirth]
      have hRes :
          ((H.toResiduePath.offset i - H.toResiduePath.spanAnchor (H.lifeAssignment g p) : ℤ) : ZMod p.val) =
            ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) := by
        simpa [ResiduePath.spanAnchor, hLifeEq] using hRes'
      exact Sigma.ext rfl (heq_of_eq hRes)
    _ = (H.after i).2.2 g := (H.memory_eq_anchor_map_after i g (hAnch i).2).symm

theorem lifespanClassificationTask_proof : LifespanClassificationTask := by
  intro hAnchor F P J m n A H hH hd
  refine ⟨H.lifeAssignment, H.lifeAssignment_lifespanValid hH hd hAnchor, ?_⟩
  intro i g
  exact ⟨H.memoryBefore_lifecycle_eq hH hd hAnchor i g,
    H.memoryAfter_lifecycle_eq hH hd hAnchor i g⟩

end MemoryHistory

theorem LifespanClassificationTask_proof : LifespanClassificationTask :=
  MemoryHistory.lifespanClassificationTask_proof


end Erdos821.S2Core

end
end

-- Source module Erdos821.P3Birth.SpanBirthTask
section
/-! Birth addresses in a reconstructed lifespan history are globally injective. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Birth

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}
variable {A : Model F P J m} {n : ℕ}

namespace MemoryHistory

variable (H : Erdos821.S2Core.MemoryHistory A n)

/-- A finite cutoff large enough for every memory and every ghost batch. -/
def birthCutoff : ℕ :=
  ∑ i : Fin (n + 1),
    (P.memorySize (H.before i) + P.memorySize (H.after i) +
      ∑ g : P.BigGroup, ((H.ghost i).2.1 g).val)

theorem birthCutoff_truncated : H.Truncated (birthCutoff H) := by
  intro i
  have hterm := Finset.single_le_sum
    (f := fun j : Fin (n + 1) =>
      P.memorySize (H.before j) + P.memorySize (H.after j) +
        ∑ g : P.BigGroup, ((H.ghost j).2.1 g).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hterm' :
      P.memorySize (H.before i) + P.memorySize (H.after i) +
        ∑ g : P.BigGroup, ((H.ghost i).2.1 g).val ≤ birthCutoff H := by
    simpa [birthCutoff] using hterm
  constructor <;> omega

theorem birthCutoff_batch_le (i : Fin (n + 1)) (g : P.BigGroup) :
    ((H.ghost i).2.1 g).val ≤ birthCutoff H := by
  have hgroup := Finset.single_le_sum
    (f := fun h : P.BigGroup => ((H.ghost i).2.1 h).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  have hterm := Finset.single_le_sum
    (f := fun j : Fin (n + 1) =>
      P.memorySize (H.before j) + P.memorySize (H.after j) +
        ∑ h : P.BigGroup, ((H.ghost j).2.1 h).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hterm' :
      P.memorySize (H.before i) + P.memorySize (H.after i) +
        ∑ h : P.BigGroup, ((H.ghost i).2.1 h).val ≤ birthCutoff H := by
    simpa [birthCutoff] using hterm
  omega

end MemoryHistory

/-- An initially active label has lifespan start zero. -/
theorem initial_birth_at_zero
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (g : P.BigGroup) (h : Fin (J + F.ell)) :
    ∃ stop, S g (Q.labels 0 g.val h) = some (0, stop) := by
  let p := Q.labels 0 g.val h
  have hactive : (0 : Fin (n + 1)) ∈ Q.activeVisits g p := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨h, rfl⟩⟩
  rcases hs : S g p with _ | ⟨birth, stop⟩
  · have hnone : Q.activeVisits g p = ∅ := by
      simpa [ResiduePath.spanValid, hs] using hS g p
    simp [hnone] at hactive
  · have hspan : Q.spanValid g p (some (birth, stop)) := by
      simpa [hs] using hS g p
    have hbirth := (hspan.2.2.1 0 hactive).1
    have hb0 : birth = 0 := by
      apply Fin.ext
      have hbirthVal : birth.val ≤ 0 := by
        simpa using (Fin.le_iff_val_le_val).mp hbirth
      simpa using Nat.le_antisymm hbirthVal (Nat.zero_le _)
    exact ⟨stop, by simpa [hb0]⟩

/-- A fresh active target can only occur at its assigned lifespan start. -/
theorem fresh_birth_at_target
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (i : Fin n) (g : P.BigGroup) (h : Fin (J + F.ell))
    (hfresh : h ∈ (Q.reconstructedHistory S hS y).freshTargetSlots i g) :
    ∃ stop, S g (Q.target i g.val h) = some (i.succ, stop) := by
  let p := Q.target i g.val h
  have hactiveTarget : i.succ ∈ Q.activeVisits g p :=
    Q.target_activeVisit i g h
  have hfreshParts :
      ¬ (A.pattern (Q.pattern i)).shared g.val h ∧ h ∉ Q.promotionSlots S i g := by
    have hparts := (Finset.mem_filter.mp hfresh).2
    simpa [ResiduePath.reconstructedHistory, ResiduePath.reconstructedTransferChoice] using hparts
  rcases hs : S g p with _ | ⟨birth, stop⟩
  · have hnone : Q.activeVisits g p = ∅ := by
      simpa [ResiduePath.spanValid, hs] using hS g p
    simp [hnone] at hactiveTarget
  · have hspan : Q.spanValid g p (some (birth, stop)) := by
      simpa [hs] using hS g p
    have hbirth_le := (hspan.2.2.1 i.succ hactiveTarget).1
    by_cases hb : birth = i.succ
    · exact ⟨stop, by simpa [hb]⟩
    · have hbirth_le_i : birth ≤ i.castSucc := by
        have hleVal : birth.val ≤ i.succ.val := Fin.le_iff_val_le_val.mp hbirth_le
        have hneVal : birth.val ≠ i.succ.val := fun he => hb (Fin.ext he)
        change birth.val ≤ i.val
        simp only [Fin.val_succ] at hleVal hneVal
        omega
      by_cases hactive : i.castSucc ∈ Q.activeVisits g p
      · obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hactive).2
        let j : Fin (J + F.ell) := (Q.sourcePerm i g.val).symm j₀
        have hsource : Q.source i g.val j = p := by
          dsimp [j]
          simp [ResiduePath.source, PrimeGroups.act, hj₀]
        let κ : ℤ := if edgeForward i then A.k else -A.k
        let D : ℕ := (A.pattern (Q.pattern i)).D (Q.source i) (Q.free i)
        have hstep : Q.step i = κ * (D : ℤ) := by
          dsimp [κ, D, ResiduePath.step, edgeDelta]
          split <;> ring
        have hkκ : ¬ (p.val : ℤ) ∣ κ := by
          dsimp [κ]
          by_cases hf : edgeForward i
          · simpa [hf] using hk g p
          · simpa [hf] using hk g p
        have hsource_hit := Q.span_active_hit S hS i.castSucc g p hactive
        have htarget_hit := Q.span_active_hit S hS i.succ g p hactiveTarget
        have hsource_dvd : (p.val : ℤ) ∣
            Q.offset i.castSucc - Q.spanAnchor (S g p) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsource_hit
        have htarget_dvd : (p.val : ℤ) ∣
            Q.offset i.succ - Q.spanAnchor (S g p) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp htarget_hit
        have hdisplacement :
            (Q.offset i.castSucc - Q.spanAnchor (S g p)) + κ * (D : ℤ) =
              Q.offset i.succ - Q.spanAnchor (S g p) := by
          rw [residuePath_offset_succ, hstep]
          ring
        have htarget_dvd' : (p.val : ℤ) ∣
            (Q.offset i.castSucc - Q.spanAnchor (S g p)) + κ * (D : ℤ) := by
          rw [hdisplacement]
          exact htarget_dvd
        have hsource_dvd' : ((Q.source i g.val j).val : ℤ) ∣
            Q.offset i.castSucc - Q.spanAnchor (S g p) := by
          simpa [hsource] using hsource_dvd
        have htarget_dvd'' : ((Q.source i g.val j).val : ℤ) ∣
            (Q.offset i.castSucc - Q.spanAnchor (S g p)) + κ * (D : ℤ) := by
          simpa [hsource] using htarget_dvd'
        have hkSource : ¬ ((Q.source i g.val j).val : ℤ) ∣ κ := by
          simpa [hsource] using hkκ
        have hshared := active_both_shared (A.pattern (Q.pattern i))
          (Q.source i) (Q.target i) (Q.free i)
          (fun g₀ => Q.source_injective hQ i g₀)
          (fun g₀ => Q.target_injective hQ i g₀)
          (hQ.2 i).1 (hQ.2 i).2 g.val j h (by simpa [p] using hsource)
          (Q.offset i.castSucc - Q.spanAnchor (S g p)) κ
          hsource_dvd' htarget_dvd'' hkSource
        exact (hfreshParts.1 hshared.2.1).elim
      · have hstop : i.castSucc < stop := by
          have hle : i.succ ≤ stop := (hspan.2.2.1 i.succ hactiveTarget).2
          change i.val < stop.val
          have hleVal : i.succ.val ≤ stop.val := Fin.le_iff_val_le_val.mp hle
          simp only [Fin.val_succ] at hleVal
          omega
        have hpendingSpan : Q.pendingAfter g p (S g p) i.castSucc := by
          rw [hs]
          exact ⟨hbirth_le_i, hstop, hactive⟩
        have hpending : p ∈ Q.pendingAfterPrimes S i.castSucc g := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpendingSpan⟩
        have hpromotion : h ∈ Q.promotionSlots S i g := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ h, hfreshParts.1, hpending⟩
        exact (hfreshParts.2 hpromotion).elim

/-- The ghost batch enumerates each selected prime at most once. -/
theorem ghostBatchLabels_injective
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective (Q.ghostBatchLabels S i g) := by
  let ps := Q.ghostBirthPrimes S i g
  let idx : Fin ps.card → Fin ps.toList.length := fun h =>
    ⟨h.val, by simpa using h.isLt⟩
  have hnodup : ps.toList.Nodup := Finset.nodup_toList ps
  intro h k he
  have hvalues : (ps.toList.get (idx h)).val = (ps.toList.get (idx k)).val :=
    congrArg Subtype.val he
  have hget : ps.toList.get (idx h) = ps.toList.get (idx k) := Subtype.ext hvalues
  have hidx : idx h = idx k := hnodup.get_inj_iff.mp hget
  apply Fin.ext
  simpa [idx] using congrArg Fin.val hidx

def ghostAddress (B : ℕ) : BirthAddress P (J + F.ell) n B → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr _) => True

def addressVisit (B : ℕ) : BirthAddress P (J + F.ell) n B → Fin (n + 1)
  | .inl _ => 0
  | .inr (.inl (i, _, _)) => i.succ
  | .inr (.inr (i, _, _)) => i

/-- The prime identity recorded by an address; ghost addresses are partial
outside the performed domain. -/
def addressPrime (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (B : ℕ) : BirthAddress P (J + F.ell) n B → Option (Σ g : P.BigGroup, P.Prime g.val)
  | .inl (g, h) => some ⟨g, Q.labels 0 g.val h⟩
  | .inr (.inl (i, g, h)) => some ⟨g, Q.target i g.val h⟩
  | .inr (.inr (i, g, h)) =>
      if hh : h.val < (Q.ghostBirthPrimes S i g).card then
        some ⟨g, Q.ghostBatchLabels S i g ⟨h.val, hh⟩⟩
      else none

/-- Every performed address records its prime's assigned start and whether
that start is active or ghosted. -/
theorem address_birth_classification
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (B : ℕ)
    (a : BirthAddress P (J + F.ell) n B)
    (ha : (Q.reconstructedHistory S hS y).addressPerformed B a) :
    ∃ g : P.BigGroup, ∃ p : P.Prime g.val, ∃ b : Fin (n + 1),
      addressPrime Q S B a = some ⟨g, p⟩ ∧
      (Q.reconstructedHistory S hS y).addressValue B a = p.val ∧
      (∃ stop, S g p = some (b, stop)) ∧
      b = addressVisit (P := P) (J := J) (F := F) (n := n) B a ∧
      (ghostAddress (P := P) (J := J) (F := F) (n := n) B a ↔
        b ∉ Q.activeVisits g p) := by
  cases a with
  | inl addr =>
      rcases addr with ⟨g, h⟩
      let p := Q.labels 0 g.val h
      have hactive : (0 : Fin (n + 1)) ∈ Q.activeVisits g p := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨h, rfl⟩⟩
      obtain ⟨stop, hspan⟩ := initial_birth_at_zero Q S hS g h
      refine ⟨g, p, 0, ?_, ?_, ⟨stop, hspan⟩, rfl, ?_⟩
      · rfl
      · rfl
      · simp [ghostAddress, hactive]
  | inr rest =>
      cases rest with
      | inl addr =>
          rcases addr with ⟨i, g, h⟩
          have hfresh : h ∈ (Q.reconstructedHistory S hS y).freshTargetSlots i g := by
            simpa [MemoryHistory.addressPerformed] using ha
          obtain ⟨stop, hspan⟩ := fresh_birth_at_target Q S hQ hS hk y i g h hfresh
          let p := Q.target i g.val h
          have hactive : i.succ ∈ Q.activeVisits g p := Q.target_activeVisit i g h
          refine ⟨g, p, i.succ, ?_, ?_, ⟨stop, hspan⟩, rfl, ?_⟩
          · rfl
          · simp [MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
              ResiduePath.target, ResiduePath.stateBefore, permuteActive,
              PrimeGroups.act, p]
          · simp [ghostAddress, hactive]
      | inr addr =>
          rcases addr with ⟨i, g, h⟩
          have hbatch : h.val <
              (((Q.reconstructedHistory S hS y).ghost i).2.1 g).val := by
            simpa [MemoryHistory.addressPerformed] using ha
          have hindex : h.val < (Q.ghostBirthPrimes S i g).card := by
            simpa [ResiduePath.reconstructedHistory,
              ResiduePath.reconstructedGhostChoice] using hbatch
          let p := Q.ghostBatchLabels S i g ⟨h.val, hindex⟩
          have hmem : p ∈ Q.ghostBirthPrimes S i g := by
            dsimp [p, ResiduePath.ghostBatchLabels]
            exact Finset.mem_toList.mp (List.get_mem _ _)
          have hborn : Q.ghostBirthAt g p (S g p) i := (Finset.mem_filter.mp hmem).2
          rcases hs : S g p with _ | ⟨birth, stop⟩
          · simp [ResiduePath.ghostBirthAt, hs] at hborn
          · have hborn' : birth = i ∧ i ∉ Q.activeVisits g p := by
              simpa [hs, ResiduePath.ghostBirthAt] using hborn
            rcases hborn' with ⟨hbirth, hnotactive⟩
            have hs' : S g p = some (i, stop) := by
              rw [hs, hbirth]
            have hvalue :
                (Q.reconstructedHistory S hS y).addressValue B
                  (.inr (.inr (i, g, h))) = p.val := by
              simp [MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
                ResiduePath.reconstructedGhostChoice, hindex, p,
                ResiduePath.ghostBatchLabels]
            exact ⟨g, p, i, by simp [addressPrime, hindex, p], hvalue,
              ⟨stop, hs'⟩, rfl, by simp [ghostAddress, hnotactive]⟩

/-- Equal numerical birth values come from the same performed address. -/
theorem performed_address_value_injective
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (B : ℕ) :
    Set.InjOn (fun a =>
      (Q.reconstructedHistory S hS y).addressValue B a)
      (Finset.univ.filter ((Q.reconstructedHistory S hS y).addressPerformed B)) := by
  let H := Q.reconstructedHistory S hS y
  intro a ha b hb hab
  have haPerf : H.addressPerformed B a := (Finset.mem_filter.mp ha).2
  have hbPerf : H.addressPerformed B b := (Finset.mem_filter.mp hb).2
  obtain ⟨ga, pa, ba, hprimeA, hvalA, hspanA, hvisitA, hghostA⟩ :=
    address_birth_classification Q S hQ hS hk y B a (by simpa [H] using haPerf)
  obtain ⟨gb, pb, bb, hprimeB, hvalB, hspanB, hvisitB, hghostB⟩ :=
    address_birth_classification Q S hQ hS hk y B b (by simpa [H] using hbPerf)
  have hval : pa.val = pb.val := by
    calc
      pa.val = H.addressValue B a := hvalA.symm
      _ = H.addressValue B b := hab
      _ = pb.val := hvalB
  have hgroups : ga = gb := by
    apply Subtype.ext
    exact prime_group_eq pa pb hval
  subst gb
  have hprimes : pa = pb := Subtype.ext hval
  subst pb
  have hspanA' := hspanA
  have hspanB' := hspanB
  rcases hspanA' with ⟨sa, hsa⟩
  rcases hspanB' with ⟨sb, hsb⟩
  have hpair : (ba, sa) = (bb, sb) := Option.some.inj (hsa.symm.trans hsb)
  have hbirth : ba = bb := congrArg Prod.fst hpair
  have hvisitEq : addressVisit (P := P) (J := J) (F := F) (n := n) B a =
      addressVisit (P := P) (J := J) (F := F) (n := n) B b := by
    calc
      _ = ba := hvisitA.symm
      _ = bb := hbirth
      _ = _ := hvisitB
  have hsameGhost : ghostAddress (P := P) (J := J) (F := F) (n := n) B a ↔
      ghostAddress (P := P) (J := J) (F := F) (n := n) B b := by
    calc
      _ ↔ ba ∉ Q.activeVisits ga pa := hghostA
      _ ↔ bb ∉ Q.activeVisits ga pa := by rw [hbirth]
      _ ↔ _ := hghostB.symm
  have hprimeAddress : addressPrime Q S B a = addressPrime Q S B b :=
    hprimeA.trans hprimeB.symm
  cases a with
  | inl xa =>
      rcases xa with ⟨ga', haSlot⟩
      cases b with
      | inl xb =>
          rcases xb with ⟨gb', hbSlot⟩
          have hraw : (Q.labels 0 ga'.val haSlot).val =
              (Q.labels 0 gb'.val hbSlot).val := by
            simpa [H, MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
              ResiduePath.stateBefore] using hab
          have hgroup : ga' = gb' := by
            apply Subtype.ext
            exact prime_group_eq (Q.labels 0 ga'.val haSlot)
              (Q.labels 0 gb'.val hbSlot) hraw
          subst gb'
          have hlabels : Q.labels 0 ga'.val haSlot = Q.labels 0 ga'.val hbSlot :=
            Subtype.ext hraw
          have hslot := (hQ.1 0 ga'.val) hlabels
          subst hbSlot
          rfl
      | inr rb =>
          cases rb with
          | inl xb =>
              rcases xb with ⟨i, gb', hbSlot⟩
              have htime := hvisitEq
              change (0 : Fin (n + 1)) = i.succ at htime
              have hfalse : False := by
                have hv := congrArg Fin.val htime
                simp only [Fin.val_zero, Fin.val_succ] at hv
                omega
              exact hfalse.elim
          | inr xb =>
              have hf : False := by simpa [ghostAddress] using hsameGhost
              exact hf.elim
  | inr ra =>
      cases ra with
      | inl xa =>
          rcases xa with ⟨i, ga', haSlot⟩
          cases b with
          | inl xb =>
              rcases xb with ⟨gb', hbSlot⟩
              have htime := hvisitEq
              change (i.succ : Fin (n + 1)) = 0 at htime
              have hfalse : False := by
                have hv := congrArg Fin.val htime
                simp only [Fin.val_zero, Fin.val_succ] at hv
                omega
              exact hfalse.elim
          | inr rb =>
              cases rb with
              | inl xb =>
                  rcases xb with ⟨j, gb', hbSlot⟩
                  have htime := hvisitEq
                  simp [addressVisit] at htime
                  have hij : i = j := by
                    apply Fin.ext
                    have hv := congrArg Fin.val htime
                    simpa only [Fin.val_succ] using hv
                  have hraw : (Q.target i ga'.val haSlot).val =
                      (Q.target j gb'.val hbSlot).val := by
                    simpa [H, MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
                      ResiduePath.stateBefore, ResiduePath.target, permuteActive,
                      PrimeGroups.act] using hab
                  have hgroup : ga' = gb' := by
                    apply Subtype.ext
                    exact prime_group_eq (Q.target i ga'.val haSlot)
                      (Q.target j gb'.val hbSlot) hraw
                  subst gb'
                  subst j
                  have hlabels : Q.target i ga'.val haSlot = Q.target i ga'.val hbSlot :=
                    Subtype.ext hraw
                  have hslot := Q.target_injective hQ i ga'.val hlabels
                  subst hbSlot
                  rfl
              | inr xb =>
                  have hf : False := by simpa [ghostAddress] using hsameGhost
                  exact hf.elim
      | inr xa =>
          rcases xa with ⟨i, ga', haSlot⟩
          cases b with
          | inl xb =>
              have hf : False := by simpa [ghostAddress] using hsameGhost.symm
              exact hf.elim
          | inr rb =>
              cases rb with
              | inl xb =>
                  have hf : False := by simpa [ghostAddress] using hsameGhost.symm
                  exact hf.elim
              | inr xb =>
                  rcases xb with ⟨j, gb', hbSlot⟩
                  have htime := hvisitEq
                  simp [addressVisit] at htime
                  have hij : i = j := htime
                  have hindexA : haSlot.val < (Q.ghostBirthPrimes S i ga').card := by
                    simpa [H, MemoryHistory.addressPerformed,
                      ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice]
                      using haPerf
                  have hindexB : hbSlot.val < (Q.ghostBirthPrimes S j gb').card := by
                    simpa [H, MemoryHistory.addressPerformed,
                      ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice]
                      using hbPerf
                  have hraw :
                      (Q.ghostBatchLabels S i ga' ⟨haSlot.val, hindexA⟩).val =
                        (Q.ghostBatchLabels S j gb' ⟨hbSlot.val, hindexB⟩).val := by
                    simpa [H, MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
                      ResiduePath.reconstructedGhostChoice, hindexA, hindexB,
                      ResiduePath.ghostBatchLabels] using hab
                  have hgroup : ga' = gb' := by
                    apply Subtype.ext
                    exact prime_group_eq
                      (Q.ghostBatchLabels S i ga' ⟨haSlot.val, hindexA⟩)
                      (Q.ghostBatchLabels S j gb' ⟨hbSlot.val, hindexB⟩) hraw
                  subst gb'
                  subst j
                  have hlabels : Q.ghostBatchLabels S i ga' ⟨haSlot.val, hindexA⟩ =
                      Q.ghostBatchLabels S i ga' ⟨hbSlot.val, hindexB⟩ := Subtype.ext hraw
                  have hslots := ghostBatchLabels_injective Q S i ga' hlabels
                  have hslot : haSlot = hbSlot := by
                    apply Fin.ext
                    simpa using congrArg Fin.val hslots
                  subst hbSlot
                  rfl

end Erdos821.P3Birth

namespace Erdos821.S2Core

theorem SpanBirthTask_proof : SpanBirthTask := by
  intro F P J m n A Q S hQ hS hk y
  let H := Q.reconstructedHistory S hS y
  let B := Erdos821.P3Birth.MemoryHistory.birthCutoff H
  have htruncated : H.Truncated B := by
    exact Erdos821.P3Birth.MemoryHistory.birthCutoff_truncated H
  rw [H.distinctBirths_iff_addresses B htruncated]
  exact Erdos821.P3Birth.performed_address_value_injective Q S hQ hS hk y B


end Erdos821.S2Core

end
end

-- Source module Erdos821.P3GW.SpanGhostWeight
section
/-! The factorial-normalized local ghost coefficient, factored by prime spans. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Gw

open Erdos821.S2Core
open Erdos821.S2Core.ResiduePath
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
variable {A : Model F P J m}

namespace ResiduePath

variable {Q : Erdos821.S2Core.ResiduePath A n}

def pendingZeroPrimes (S : LifespanAssignment P n) (i : Fin (n + 1))
    (g : P.BigGroup) : Finset (P.Prime g.val) :=
  Q.pendingBeforePrimes S i g |>.filter
    (fun p => ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0)

def survivingZeroHitPrimes (S : LifespanAssignment P n) (i : Fin (n + 1))
    (g : P.BigGroup) : Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p =>
    Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
      ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0)

theorem pendingBefore_stop_or_after (S : LifespanAssignment P n) (i : Fin (n + 1))
    (g : P.BigGroup) (p : P.Prime g.val)
    (h : Q.pendingBefore g p (S g p) i) :
    Q.ghostStopAt g p (S g p) i ∨ Q.pendingAfter g p (S g p) i := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at h
    have hf : False := by
      simpa only [Erdos821.S2Core.ResiduePath.pendingBefore] using h
    exact hf.elim
  · rw [he] at h
    simp only [Erdos821.S2Core.ResiduePath.pendingBefore] at h
    rcases h with ⟨hb, hs, ha⟩
    by_cases hstop : stop = i
    · left
      exact ⟨hstop, ha⟩
    · right
      refine ⟨le_of_lt hb, ?_, ha⟩
      have : i.val < stop.val := by omega
      exact Fin.lt_def.mpr this

theorem stop_hits_disjoint (S : LifespanAssignment P n) (i : Fin (n + 1))
    (g : P.BigGroup) :
    Disjoint (Q.ghostStopPrimes S i g)
      (survivingZeroHitPrimes (Q := Q) S i g) := by
  apply Finset.disjoint_left.mpr
  intro p hp hh
  have hs := (Finset.mem_filter.mp hp).2
  have hh' := (Finset.mem_filter.mp hh).2
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at hs
    have hf : False := by simpa only [ghostStopAt] using hs
    exact hf.elim
  · rw [he] at hs hh'
    simp only [ghostStopAt, pendingAfter] at hs hh'
    obtain ⟨rfl, _⟩ := hs
    omega

theorem pendingZeroPrimes_eq_stop_union_hits
    (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
      pendingZeroPrimes (Q := Q) S i g =
      Q.ghostStopPrimes S i g ∪ survivingZeroHitPrimes (Q := Q) S i g := by
  ext p
  constructor
  · intro hp
    simp only [pendingZeroPrimes, Finset.mem_filter] at hp
    have hbefore := hp.1
    have hzero := hp.2
    have hbefore' : Q.pendingBefore g p (S g p) i := by
      simpa only [pendingBeforePrimes, Finset.mem_filter, Finset.mem_univ, true_and] using hbefore
    rcases pendingBefore_stop_or_after (Q := Q) S i g p hbefore' with hs | ha
    · apply Finset.mem_union.mpr
      left
      change p ∈ Finset.univ.filter
        (fun q : P.Prime g.val => Q.ghostStopAt g q (S g q) i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hs⟩
    · apply Finset.mem_union.mpr
      right
      change p ∈ Finset.univ.filter
        (fun q : P.Prime g.val =>
          Q.pendingBefore g q (S g q) i ∧ Q.pendingAfter g q (S g q) i ∧
            ((Q.offset i - Q.spanAnchor (S g q) : ℤ) : ZMod q.val) = 0)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨hbefore', ha, hzero⟩⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hs | hh
    · have hs' : p ∈ Q.ghostStopPrimes S i g := hs
      have hbefore := Q.ghostStopPrimes_subset S hS i g hs'
      have hzero := Q.ghostStop_residue_zero S hS i g p hs'
      simp only [pendingZeroPrimes, Finset.mem_filter]
      exact ⟨hbefore, hzero⟩
    · have hh' := (Finset.mem_filter.mp hh).2
      simp only [pendingZeroPrimes, Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh'.1⟩, hh'.2.2⟩

theorem zeroMemoryIndices_card_eq_pendingZeroPrimes
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    (zeroMemoryIndices (Q.memoryBefore S i g)).card =
      (pendingZeroPrimes (Q := Q) S i g).card := by
  rw [zeroMemoryIndices_card, Q.memoryBefore_eq_map]
  simp only [Multiset.filter_map, Multiset.card_map]
  rfl

theorem ghostBatchLabels_prod (S : LifespanAssignment P n) (i : Fin (n + 1))
    (g : P.BigGroup) (f : P.Prime g.val → ℝ) :
    (∏ h : Fin (Q.ghostBirthPrimes S i g).card, f (Q.ghostBatchLabels S i g h)) =
      ∏ p ∈ Q.ghostBirthPrimes S i g, f p := by
  calc
    _ = ((List.ofFn (Q.ghostBatchLabels S i g)).map f).prod := by
      rw [List.map_ofFn, List.prod_ofFn]
      rfl
    _ = ((Q.ghostBirthPrimes S i g).toList.map f).prod := by
      rw [Q.ghostBatchLabels_enumeration]
    _ = ∏ p ∈ Q.ghostBirthPrimes S i g, f p :=
      Finset.prod_map_toList _ _

end ResiduePath

theorem mul_self_inv_factor (a b : ℝ) (ha : a ≠ 0) :
    a * (a * b)⁻¹ = b⁻¹ := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [ha, hb]

theorem value_mul_tiltedMu (F : FixedData) (P : PrimeGroups) (n : ℕ)
    (g : P.Group) (p : P.Prime g) (hV : P.V g ≠ 0) :
    P.V g * tiltedMu F P n g p = (p.val * baselinePrime F n p.val)⁻¹ := by
  unfold tiltedMu
  simpa only [mul_assoc] using
    mul_self_inv_factor (P.V g) (p.val * baselinePrime F n p.val) hV

theorem groupGhostWeight_factor
    (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)
    (hV : ∀ g, P.V g ≠ 0) (hS : Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    (-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
        visitQ F.q n i ^
          ((zeroMemoryIndices (Q.memoryBefore S i g)).card -
            (Q.ghostTerminationIndices S i g).card) *
        ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
        (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
        (∏ h : Fin (Q.ghostBirthPrimes S i g).card,
          tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) *
        (Q.ghostBirthPrimes S i g).card.factorial =
      ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p := by
  classical
  let B := Q.ghostBirthPrimes S i g
  let T := Q.ghostStopPrimes S i g
  let R := ResiduePath.survivingZeroHitPrimes (Q := Q) S i g
  have hpart := ResiduePath.pendingZeroPrimes_eq_stop_union_hits (Q := Q) S hS i g
  have hdis := ResiduePath.stop_hits_disjoint (Q := Q) S i g
  have hZcard :
      (zeroMemoryIndices (Q.memoryBefore S i g)).card = T.card + R.card := by
    rw [ResiduePath.zeroMemoryIndices_card_eq_pendingZeroPrimes (Q := Q) S i g, hpart]
    exact Finset.card_union_of_disjoint hdis
  have hterm : (Q.ghostTerminationIndices S i g).card = T.card := by
    have hdeleted := congrArg Multiset.card (Q.ghostDeleted_eq_map S i g)
    simp only [deleteMemoryIndices_eq_map, Multiset.card_map] at hdeleted
    change (Finset.univ \ Q.ghostTerminationIndices S i g).card =
      (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g).card at hdeleted
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Q.ghostStopPrimes_subset S hS i g)] at hdeleted
    have hUniv :
        (Finset.univ : Finset (Fin (Q.memoryBefore S i g).card)).card =
          (Q.memoryBefore S i g).card := by simp
    rw [hUniv] at hdeleted
    have hmem := Q.memoryBefore_card S i g
    have htermLE' :=
      Finset.card_le_card (Finset.subset_univ (Q.ghostTerminationIndices S i g))
    have htermLE :
        (Q.ghostTerminationIndices S i g).card ≤ (Q.memoryBefore S i g).card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using htermLE'
    have hstopLE :
        (Q.ghostStopPrimes S i g).card ≤ (Q.pendingBeforePrimes S i g).card :=
      Finset.card_le_card (Q.ghostStopPrimes_subset S hS i g)
    have hsub :
        (Q.pendingBeforePrimes S i g).card -
            (Q.ghostTerminationIndices S i g).card =
          (Q.pendingBeforePrimes S i g).card - T.card := by
      have hmemsub := congrArg
        (fun k : ℕ => k - (Q.ghostTerminationIndices S i g).card) hmem
      exact hmemsub.symm.trans hdeleted
    have htermLEBefore :
        (Q.ghostTerminationIndices S i g).card ≤ (Q.pendingBeforePrimes S i g).card := by
      omega
    let t : ℕ := (Q.ghostTerminationIndices S i g).card
    let s : ℕ := T.card
    have hsub' :
        (Q.pendingBeforePrimes S i g).card - t =
          (Q.pendingBeforePrimes S i g).card - s := by
      simpa [t, s] using hsub
    have ht' : t ≤ (Q.pendingBeforePrimes S i g).card := by
      simpa [t] using htermLEBefore
    have hs' : s ≤ (Q.pendingBeforePrimes S i g).card := by
      simpa [s] using hstopLE
    have hts : t = s := by omega
    simpa [t, s] using hts
  have hexponent :
      (zeroMemoryIndices (Q.memoryBefore S i g)).card -
          (Q.ghostTerminationIndices S i g).card = R.card := by
    rw [hZcard]
    rw [hterm]
    omega
  have hfact : (B.card.factorial : ℝ) ≠ 0 := by
    have hpNat : 0 < Nat.factorial B.card := Nat.factorial_pos _
    exact_mod_cast (Nat.ne_of_gt hpNat)
  have hbirth :
      (-eta F n i * P.V g.val) ^ B.card *
          (∏ h : Fin B.card, tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) =
        ∏ p ∈ B, (-eta F n i * (p.val * baselinePrime F n p.val)⁻¹) := by
    calc
      _ = ∏ h : Fin B.card,
            (-eta F n i * P.V g.val) *
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h) := by
        simpa [B] using
          (Finset.pow_card_mul_prod (s := Finset.univ)
            (b := -eta F n i * P.V g.val)
            (f := fun h : Fin B.card =>
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)))
      _ = ∏ h : Fin B.card,
            (-eta F n i *
              ((Q.ghostBatchLabels S i g h).val *
                baselinePrime F n (Q.ghostBatchLabels S i g h).val)⁻¹) := by
        apply Finset.prod_congr rfl
        intro h hh
        rw [show (-eta F n i * P.V g.val) *
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h) =
            (-eta F n i) *
              (P.V g.val * tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) by ring]
        rw [value_mul_tiltedMu F P n g.val (Q.ghostBatchLabels S i g h) (hV g)]
      _ = ∏ p ∈ B, (-eta F n i * (p.val * baselinePrime F n p.val)⁻¹) := by
        exact ResiduePath.ghostBatchLabels_prod (Q := Q) S i g
          (fun p => -eta F n i * (p.val * baselinePrime F n p.val)⁻¹)
  have hstop : ∏ p ∈ T, (-eta F n i) = (-eta F n i) ^ T.card := by
    rw [Finset.prod_const]
  have hhit : ∏ p ∈ R, visitQ F.q n i = visitQ F.q n i ^ R.card := by
    rw [Finset.prod_const]
  have hfactor :
      (∏ p : P.Prime g.val,
        Q.spanGhostFactor S i g p) =
        (∏ p ∈ B, (-eta F n i * (p.val * baselinePrime F n p.val)⁻¹)) *
          (∏ p ∈ T, (-eta F n i)) *
          (∏ p ∈ R, visitQ F.q n i) := by
    calc
      _ = ∏ p : P.Prime g.val,
          (if p ∈ B then -eta F n i * (p.val * baselinePrime F n p.val)⁻¹ else 1) *
          (if p ∈ T then -eta F n i else 1) *
          (if p ∈ R then visitQ F.q n i else 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hB : p ∈ B ↔ Q.ghostBirthAt g p (S g p) i := by
          change p ∈ Finset.univ.filter
            (fun q : P.Prime g.val => Q.ghostBirthAt g q (S g q) i) ↔ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hT : p ∈ T ↔ Q.ghostStopAt g p (S g p) i := by
          change p ∈ Finset.univ.filter
            (fun q : P.Prime g.val => Q.ghostStopAt g q (S g q) i) ↔ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hR :
            p ∈ R ↔ Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
              ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 := by
          change p ∈ Finset.univ.filter
            (fun q : P.Prime g.val =>
              Q.pendingBefore g q (S g q) i ∧ Q.pendingAfter g q (S g q) i ∧
                ((Q.offset i - Q.spanAnchor (S g q) : ℤ) : ZMod q.val) = 0) ↔ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Erdos821.S2Core.ResiduePath.spanGhostFactor, ← hB, ← hT, ← hR]
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq]
  calc
    _ = ((-eta F n i) ^ T.card * visitQ F.q n i ^ R.card) *
          (∏ p ∈ B, (-eta F n i * (p.val * baselinePrime F n p.val)⁻¹)) := by
      rw [hexponent, hterm]
      calc
        _ = ((-eta F n i) ^ T.card * visitQ F.q n i ^ R.card) *
              (((B.card.factorial : ℝ)⁻¹ * (B.card.factorial : ℝ)) *
                ((-eta F n i * P.V g.val) ^ B.card *
                  (∏ h : Fin B.card,
                    tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)))) := by
          ring
        _ = ((-eta F n i) ^ T.card * visitQ F.q n i ^ R.card) *
              ((-eta F n i * P.V g.val) ^ B.card *
                (∏ h : Fin B.card,
                  tiltedMu F P n g.val (Q.ghostBatchLabels S i g h))) := by
          rw [inv_mul_cancel₀ hfact, one_mul]
        _ = _ := by rw [hbirth]
    _ = ∏ p : P.Prime g.val,
          Q.spanGhostFactor S i g p := by
      rw [← hstop, ← hhit, hfactor]
      ring

theorem SpanGhostWeightTask_proof : Erdos821.S2Core.SpanGhostWeightTask := by
  intro F P J m n A Q S hV hS y i
  classical
  have hweight :
      ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i) =
        ∏ g : P.BigGroup,
          (-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
            visitQ F.q n i ^
              ((zeroMemoryIndices (Q.memoryBefore S i g)).card -
                (Q.ghostTerminationIndices S i g).card) *
            ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
            (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
            (∏ h : Fin (Q.ghostBirthPrimes S i g).card,
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h)) := by
    unfold ghostChoiceWeight
    apply Finset.prod_congr rfl
    intro g hg
    simp only [Erdos821.S2Core.ResiduePath.reconstructedGhostChoice,
      Erdos821.S2Core.ResiduePath.stateBefore, div_one, one_pow] <;> rfl
  calc
    _ = (∏ g : P.BigGroup,
          (-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
            visitQ F.q n i ^
              ((zeroMemoryIndices (Q.memoryBefore S i g)).card -
                (Q.ghostTerminationIndices S i g).card) *
            ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
            (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
            (∏ h : Fin (Q.ghostBirthPrimes S i g).card,
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h))) *
          ((∏ g : P.BigGroup,
            (Q.ghostBirthPrimes S i g).card.factorial) : ℝ) := by
      rw [hweight]
    _ = ∏ g : P.BigGroup,
          (((-eta F n i) ^ (Q.ghostTerminationIndices S i g).card *
            visitQ F.q n i ^
              ((zeroMemoryIndices (Q.memoryBefore S i g)).card -
                (Q.ghostTerminationIndices S i g).card) *
            ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)⁻¹ *
            (-eta F n i * P.V g.val) ^ (Q.ghostBirthPrimes S i g).card *
            (∏ h : Fin (Q.ghostBirthPrimes S i g).card,
              tiltedMu F P n g.val (Q.ghostBatchLabels S i g h))) *
            (Q.ghostBirthPrimes S i g).card.factorial) := by
      exact Finset.prod_mul_distrib.symm
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p := by
      apply Finset.prod_congr rfl
      intro g hg
      exact groupGhostWeight_factor F P J m n A Q S hV hS i g

end Erdos821.P3Gw

end
end

-- Source module Erdos821.P3Mark.SpanMarkWeight
section
/-! The original mark coefficient, separated into its V normalization and
the prime's single reciprocal baseline charge. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Mark

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target
open Erdos821.S2Core

theorem tiltedMu_eq_Vinv_mul_charge (F : FixedData) (P : PrimeGroups) (n : ℕ)
    (g : P.Group) (p : P.Prime g) :
    tiltedMu F P n g p = (P.V g)⁻¹ * ((p.val * baselinePrime F n p.val : ℝ)⁻¹) := by
  simp [tiltedMu, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

theorem unsharedTargetSlots_card {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (g : P.Group) :
    (Finset.univ.filter (fun j : Fin (J + ell) => ¬ν.shared g j)).card = ν.t g := by
  classical
  let U : Finset (Fin (J + ell)) := Finset.univ.filter (fun j => ¬ν.shared g j)
  let S : Finset (Fin (J + ell)) := Finset.univ.filter (fun j => ν.shared g j)
  let R : Finset (Fin J) := Finset.univ \ ν.changed g
  have hslot : Function.Injective ν.slot := by
    intro i j hij
    apply Fin.ext
    simpa [Pattern.slot] using congrArg Fin.val hij
  have hshared : S = R.image ν.slot := by
    ext j
    simp [S, R, Pattern.shared, and_comm, eq_comm]
  have hsharedCard : S.card = R.card := by
    rw [hshared]
    exact Finset.card_image_of_injective _ hslot
  have hpartition : S.card + U.card = J + ell := by
    dsimp [S, U]
    simpa using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (J + ell))))
      (p := fun j : Fin (J + ell) => ν.shared g j))
  have hR : R.card + (ν.changed g).card = J := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ν.changed g))
    simpa [R] using h
  rw [hsharedCard] at hpartition
  change U.card = ν.t g
  dsimp [Pattern.t]
  omega

def freshTargetSlots {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (i : Fin n) (g : P.BigGroup) : Finset (Fin (J + F.ell)) :=
  Finset.univ.filter (fun j => ¬(A.pattern (Q.pattern i)).shared g.val j ∧
    j ∉ Q.promotionSlots S i g)

theorem freshTargetSlots_card {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (i : Fin n) (g : P.BigGroup) :
    (freshTargetSlots Q S i g).card + (Q.promotionSlots S i g).card =
      (A.pattern (Q.pattern i)).t g.val := by
  classical
  let ν := A.pattern (Q.pattern i)
  let U : Finset (Fin (J + F.ell)) := Finset.univ.filter (fun j => ¬ν.shared g.val j)
  let B := Q.promotionSlots S i g
  have hset : freshTargetSlots Q S i g = U \ B := by
    ext j
    simp [freshTargetSlots, U, B, ν, Finset.mem_sdiff, Finset.mem_filter]
  have hsub : B ⊆ U := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
  have hU : U.card = ν.t g.val := by
    simpa [U, ν] using unsharedTargetSlots_card ν g.val
  calc
    _ = (U \ B).card + B.card := by rw [hset]
    _ = U.card := Finset.card_sdiff_add_card_eq_card hsub
    _ = ν.t g.val := hU
    _ = (A.pattern (Q.pattern i)).t g.val := by rfl

theorem initialMark_factorization {F : FixedData} {P : PrimeGroups} {M n : ℕ}
    (g : P.Group) (a : Fin M → P.Prime g) :
    (∏ j : Fin M, tiltedMu F P n g (a j)) =
      (P.V g) ^ (-(M : ℤ)) *
        (∏ j : Fin M, ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹) := by
  calc
    _ = ∏ j : Fin M, (P.V g)⁻¹ * ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro j hj
      exact tiltedMu_eq_Vinv_mul_charge F P n g (a j)
    _ = (P.V g)⁻¹ ^ M *
        (∏ j : Fin M, ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹) := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (P.V g) ^ (-(M : ℤ)) *
        (∏ j : Fin M, ((a j).val * baselinePrime F n (a j).val : ℝ)⁻¹) := by
      congr 1
      simp [zpow_neg, zpow_natCast, inv_pow]

theorem edgeFreshMark_factorization {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup)
    (hV : P.V g.val ≠ 0) :
    (∏ j : Fin (J + F.ell),
      if (A.pattern (Q.pattern i)).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
      else tiltedMu F P n g.val (Q.target i g.val j)) *
        (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ)) =
      (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) *
        (∏ j ∈ freshTargetSlots Q S i g,
          ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) := by
  classical
  let ν := A.pattern (Q.pattern i)
  let B := Q.promotionSlots S i g
  let U : Finset (Fin (J + F.ell)) := Finset.univ.filter (fun j => ¬ν.shared g.val j)
  let W := freshTargetSlots Q S i g
  have hset : W = U \ B := by
    ext j
    simp [freshTargetSlots, U, W, B, ν, Finset.mem_sdiff, Finset.mem_filter]
  have hprod :
      (∏ j : Fin (J + F.ell),
        if ν.shared g.val j ∨ j ∈ B then 1 else tiltedMu F P n g.val (Q.target i g.val j)) =
        ∏ j ∈ W, tiltedMu F P n g.val (Q.target i g.val j) := by
    calc
      _ = ∏ j : Fin (J + F.ell),
          if j ∈ W then tiltedMu F P n g.val (Q.target i g.val j) else 1 := by
        apply Finset.prod_congr rfl
        intro j hj
        by_cases hs : ν.shared g.val j <;> by_cases hb : j ∈ B <;>
          simp [freshTargetSlots, W, B, ν, hs, hb]
      _ = ∏ j ∈ W, tiltedMu F P n g.val (Q.target i g.val j) := by simp
  have htilt :
      (∏ j ∈ W, tiltedMu F P n g.val (Q.target i g.val j)) =
        (P.V g.val)⁻¹ ^ W.card *
          (∏ j ∈ W,
            ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) := by
    calc
      _ = ∏ j ∈ W,
          (P.V g.val)⁻¹ *
            ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹ := by
        apply Finset.prod_congr rfl
        intro j hj
        exact tiltedMu_eq_Vinv_mul_charge F P n g.val (Q.target i g.val j)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_const]
  have hcard : W.card + B.card = ν.t g.val := by
    simpa [W, B, ν] using freshTargetSlots_card Q S i g
  have hpow :
      (P.V g.val)⁻¹ ^ W.card * (P.V g.val) ^ (-((B.card : ℕ) : ℤ)) =
        (P.V g.val) ^ (-((ν.t g.val : ℕ) : ℤ)) := by
    rw [show (P.V g.val)⁻¹ ^ W.card =
      (P.V g.val) ^ (-((W.card : ℕ) : ℤ)) by simp [zpow_neg, zpow_natCast, inv_pow]]
    rw [← zpow_add₀ hV]
    congr 1
    have hc : (W.card : ℤ) + (B.card : ℤ) = (ν.t g.val : ℤ) := by exact_mod_cast hcard
    omega
  rw [hprod, htilt]
  calc
    _ = ((P.V g.val)⁻¹ ^ W.card * (P.V g.val) ^ (-((B.card : ℕ) : ℤ))) *
        (∏ j ∈ W,
          ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) := by ring
    _ = _ := by rw [hpow]

theorem spanGhost_product_some {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (g : P.BigGroup) (p : P.Prime g.val) (birth stop : Fin (n + 1))
    (hspan : S g p = some (birth, stop)) :
    (∏ i : Fin (n + 1), Q.spanGhostFactor S i g p) =
      (if birth ∈ Q.activeVisits g p then 1
        else -eta F n birth * ((p.val * baselinePrime F n p.val : ℝ)⁻¹)) *
      (if stop ∈ Q.activeVisits g p then 1 else -eta F n stop) *
      (∏ i ∈ Finset.univ.filter
          (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p),
        if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1) := by
  classical
  let active := Q.activeVisits g p
  let charge : ℝ := (p.val * baselinePrime F n p.val : ℝ)⁻¹
  have hbeforeafter (i : Fin (n + 1)) :
      (Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
        ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0) ↔
        birth < i ∧ i < stop ∧ i ∉ active ∧
          ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 := by
    simp only [ResiduePath.pendingBefore, ResiduePath.pendingAfter, hspan,
      ResiduePath.spanAnchor]
    constructor
    · rintro ⟨⟨hbi, _, hnot⟩, ⟨_, hiz, _⟩, hz⟩
      exact ⟨hbi, hiz, hnot, hz⟩
    · rintro ⟨hbi, hiz, hnot, hz⟩
      exact ⟨⟨hbi, le_of_lt hiz, hnot⟩, ⟨le_of_lt hbi, hiz, hnot⟩, hz⟩
  have hbirth (i : Fin (n + 1)) :
      Q.ghostBirthAt g p (S g p) i ↔ i = birth ∧ birth ∉ active := by
    simp only [ResiduePath.ghostBirthAt, hspan]
    constructor
    · rintro ⟨h, hnot⟩
      subst i
      exact ⟨rfl, hnot⟩
    · rintro ⟨h, hnot⟩
      subst i
      exact ⟨rfl, hnot⟩
  have hstop (i : Fin (n + 1)) :
      Q.ghostStopAt g p (S g p) i ↔ i = stop ∧ stop ∉ active := by
    simp only [ResiduePath.ghostStopAt, hspan]
    constructor
    · rintro ⟨h, hnot⟩
      subst i
      exact ⟨rfl, hnot⟩
    · rintro ⟨h, hnot⟩
      subst i
      exact ⟨rfl, hnot⟩
  have hpoint (i : Fin (n + 1)) :
      Q.spanGhostFactor S i g p =
        (if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) *
        (if i = stop ∧ stop ∉ active then -eta F n stop else 1) *
        (if birth < i ∧ i < stop ∧ i ∉ active ∧
            ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1) := by
    simp only [ResiduePath.spanGhostFactor, hbirth i, hstop i, hbeforeafter i]
    by_cases hb : i = birth
    · by_cases hs : i = stop
      · have hbs : birth = stop := hb.symm.trans hs
        simp [hb, hs, hbs, eq_comm, charge]
      · have hne : birth ≠ stop := by
          intro h
          exact hs (hb.trans h)
        simp [hb, hs, hne, charge]
    · by_cases hs : i = stop
      · have hne : birth ≠ stop := by
          intro h
          exact hb (hs.trans h.symm)
        have hne' : stop ≠ birth := Ne.symm hne
        simp [hb, hs, hne, hne', charge]
      · simp [hb, hs, charge]
  have hbprod :
      (∏ i : Fin (n + 1), if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) =
        if birth ∈ active then 1 else -eta F n birth * charge := by
    by_cases hb : birth ∈ active
    · simp [hb]
    · have hfac (i : Fin (n + 1)) :
          (if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) =
            if i = birth then -eta F n birth * charge else 1 := by
        by_cases hi : i = birth <;> simp [hi, hb]
      simp_rw [hfac]
      simp [Finset.prod_ite_eq', hb]
  have hsprod :
      (∏ i : Fin (n + 1), if i = stop ∧ stop ∉ active then -eta F n stop else 1) =
        if stop ∈ active then 1 else -eta F n stop := by
    by_cases hs : stop ∈ active
    · simp [hs]
    · have hfac (i : Fin (n + 1)) :
          (if i = stop ∧ stop ∉ active then -eta F n stop else 1) =
            if i = stop then -eta F n stop else 1 := by
        by_cases hi : i = stop <;> simp [hi, hs]
      simp_rw [hfac]
      simp [Finset.prod_ite_eq', hs]
  have hiprod :
      (∏ i : Fin (n + 1),
        if birth < i ∧ i < stop ∧ i ∉ active ∧
            ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1) =
      ∏ i ∈ Finset.univ.filter (fun i => birth < i ∧ i < stop ∧ i ∉ active),
        if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1 := by
    calc
      _ = ∏ i : Fin (n + 1),
          if birth < i ∧ i < stop ∧ i ∉ active then
            (if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
              then visitQ F.q n i else 1)
          else 1 := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases hbi : birth < i
        · by_cases hiz : i < stop
          · by_cases hnot : i ∉ active <;> by_cases hz :
                ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 <;>
              simp [hbi, hiz, hnot, hz]
          · simp [hiz]
        · simp [hbi]
      _ = _ := (Finset.prod_filter _ _).symm
  calc
    _ = ∏ i : Fin (n + 1),
        ((if i = birth ∧ birth ∉ active then -eta F n birth * charge else 1) *
          (if i = stop ∧ stop ∉ active then -eta F n stop else 1) *
          (if birth < i ∧ i < stop ∧ i ∉ active ∧
              ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
            then visitQ F.q n i else 1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hpoint i
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hbprod, hsprod, hiprod]

theorem spanWeight_some_ghost_scalar {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (g : P.BigGroup) (p : P.Prime g.val) (birth stop : Fin (n + 1))
    (hspan : S g p = some (birth, stop))
    (hvalid : Q.spanValid g p (some (birth, stop))) :
    (if birth ∈ Q.activeVisits g p then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
      (∏ i : Fin (n + 1), Q.spanGhostFactor S i g p) =
        Q.spanWeight g p (some (birth, stop)) := by
  classical
  have hghost := spanGhost_product_some Q S g p birth stop hspan
  let I : Finset (Fin (n + 1)) := Finset.univ.filter
    (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p)
  have hinterior :
      Finset.prod I (fun i =>
        if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
          then visitQ F.q n i else 1) =
      Finset.prod I (fun i =>
        1 - eta F n i *
          if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0) := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hz : ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0
    · have hz' :
          ((Q.offset i : ℤ) : ZMod p.val) - ((Q.offset birth : ℤ) : ZMod p.val) = 0 := by
        simpa only [Int.cast_sub] using hz
      simp [hz', eta] <;> ring_nf
    · have hz' :
          ¬(((Q.offset i : ℤ) : ZMod p.val) - ((Q.offset birth : ℤ) : ZMod p.val) = 0) := by
        simpa only [Int.cast_sub] using hz
      simp [hz']
  rw [hghost]
  unfold ResiduePath.spanWeight
  simp only [hvalid]
  rw [hinterior]
  let c : ℝ := (p.val * baselinePrime F n p.val : ℝ)⁻¹
  have hbirthFactor :
      (if birth ∈ Q.activeVisits g p then c else 1) *
        (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth * c) =
          c * (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth) := by
    by_cases hb : birth ∈ Q.activeVisits g p <;> simp [hb, c] <;> ring
  have hres (i : Fin (n + 1)) :
      ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) =
        ((-Q.offset birth + Q.offset i : ℤ) : ZMod p.val) := by
    congr 1
    ring
  have hprod :
      Finset.prod I (fun i => 1 - eta F n i *
        if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0) =
      Finset.prod (Finset.univ.filter
          (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p)) (fun i =>
        1 - eta F n i *
          if ((-Q.offset birth + Q.offset i : ℤ) : ZMod p.val) = 0 then 1 else 0) := by
    apply Finset.prod_congr
    · simp [I]
    · intro i hi
      simp [hres i]
  calc
    _ = ((if birth ∈ Q.activeVisits g p then c else 1) *
          (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth * c)) *
        ((if stop ∈ Q.activeVisits g p then 1 else -eta F n stop) *
          Finset.prod I (fun i => 1 - eta F n i *
            if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0)) := by ring
    _ = _ := by
      rw [hbirthFactor]
      simp only [ite_true]
      rw [show c = (p.val : ℝ)⁻¹ * (baselinePrime F n p.val)⁻¹ by
        dsimp [c]
        rw [mul_inv_rev]
        ring]
      rw [hprod]
      ring

theorem spanWeight_scalarFactor {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (g : P.BigGroup) (p : P.Prime g.val)
    (hvalid : Q.spanValid g p (S g p)) :
    (match S g p with
      | none => (1 : ℝ)
      | some (birth, _) => if birth ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
      (∏ i : Fin (n + 1), Q.spanGhostFactor S i g p) =
        Q.spanWeight g p (S g p) := by
  classical
  cases hspan : S g p with
  | none =>
      have hactive : Q.activeVisits g p = ∅ := by
        simpa [hspan, ResiduePath.spanValid] using hvalid
      simp [hspan, ResiduePath.spanWeight, ResiduePath.spanValid,
        ResiduePath.spanGhostFactor, ResiduePath.ghostBirthAt, ResiduePath.ghostStopAt,
        ResiduePath.pendingBefore, ResiduePath.pendingAfter, hactive]
  | some pair =>
      rcases pair with ⟨birth, stop⟩
      have hvalid' : Q.spanValid g p (some (birth, stop)) := by simpa [hspan] using hvalid
      simpa [hspan] using
        spanWeight_some_ghost_scalar Q S g p birth stop hspan hvalid'

theorem activeVisits_iff_label {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (g : P.BigGroup)
    (p : P.Prime g.val) (i : Fin (n + 1)) :
    i ∈ Q.activeVisits g p ↔ ∃ j : Fin (J + F.ell), Q.labels i g.val j = p := by
  simp [ResiduePath.activeVisits]

theorem freshTarget_birth_eq {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (i : Fin n) (g : P.BigGroup) (j : Fin (J + F.ell))
    (hj : j ∈ freshTargetSlots Q S i g) :
    ∃ stop, S g (Q.target i g.val j) = some (i.succ, stop) := by
  classical
  let ν := A.pattern (Q.pattern i)
  let p := Q.target i g.val j
  have hfresh := (Finset.mem_filter.mp hj).2
  have htarget : i.succ ∈ Q.activeVisits g p := Q.target_activeVisit i g j
  have hnotPrev : i.castSucc ∉ Q.activeVisits g p := by
    intro hprev
    obtain ⟨h, hlab⟩ := (activeVisits_iff_label Q g p i.castSucc).mp hprev
    let js := (Q.sourcePerm i g.val).symm h
    have hsource : Q.source i g.val js = Q.target i g.val j := by
      calc
        _ = Q.labels i.castSucc g.val h := by
          simp [ResiduePath.source, PrimeGroups.act, js]
        _ = p := hlab
        _ = _ := rfl
    have hhitA := Q.span_active_hit S hS i.castSucc g p hprev
    have hhitB := Q.span_active_hit S hS i.succ g p htarget
    have hdivA : (p.val : ℤ) ∣ Q.offset i.castSucc - Q.spanAnchor (S g p) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hhitA
    let kk : ℤ := if edgeForward i then A.k else -A.k
    have hstep : Q.step i = kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
      dsimp [ResiduePath.step, kk, edgeDelta]
      split_ifs <;> ring
    have hoff : Q.offset i.succ - Q.spanAnchor (S g p) =
        (Q.offset i.castSucc - Q.spanAnchor (S g p)) +
          kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
      rw [residuePath_offset_succ, hstep]
      ring
    have hdivB : (p.val : ℤ) ∣
        (Q.offset i.castSucc - Q.spanAnchor (S g p)) +
          kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hhitB
      rw [← hoff]
      exact h
    have hkk : ¬ (p.val : ℤ) ∣ kk := by
      dsimp [kk]
      by_cases hf : edgeForward i
      · simpa [hf] using hk g p
      · simpa [hf] using hk g p
    have hdivA' : ((Q.source i g.val js).val : ℤ) ∣
        Q.offset i.castSucc - Q.spanAnchor (S g p) := by
      rw [hsource]
      exact hdivA
    have hdivB' : ((Q.source i g.val js).val : ℤ) ∣
        (Q.offset i.castSucc - Q.spanAnchor (S g p)) +
          kk * (ν.D (Q.source i) (Q.free i) : ℤ) := by
      rw [hsource]
      exact hdivB
    have hkk' : ¬ ((Q.source i g.val js).val : ℤ) ∣ kk := by
      simpa [hsource] using hkk
    have hshared := Erdos821.S2Core.active_both_shared ν (Q.source i) (Q.target i)
      (Q.free i) (Q.source_injective hQ i) (Q.target_injective hQ i)
      (hQ.2 i).1 (hQ.2 i).2 g.val js j hsource
      (Q.offset i.castSucc - Q.spanAnchor (S g p)) kk
      hdivA' hdivB' hkk'
    exact hfresh.1 hshared.2.1
  rcases hspan : S g p with _ | ⟨birth, stop⟩
  · have hnone := hS g p
    rw [hspan] at hnone
    simp [ResiduePath.spanValid] at hnone
    exact False.elim ((Finset.ne_empty_of_mem htarget) hnone)
  · have hv := hS g p
    rw [hspan] at hv
    have hbounds := hv.2.2.1 i.succ htarget
    by_cases heq : birth = i.succ
    · exact ⟨stop, by simpa [hspan, heq]⟩
    · have hlt : birth < i.succ := lt_of_le_of_ne hbounds.1 heq
      have hltVal : birth.val < i.val + 1 := by
        have h := Fin.lt_iff_val_lt_val.mp hlt
        simpa using h
      have hlePrevVal : birth.val ≤ i.val := by omega
      have hstopLeVal : i.val + 1 ≤ stop.val := by
        have h := Fin.le_iff_val_le_val.mp hbounds.2
        simpa only [Fin.val_succ] using h
      have hltStopVal : i.val < stop.val := by omega
      have hlePrev : birth ≤ i.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        simpa using hlePrevVal
      have hltStop : i.castSucc < stop := by
        apply Fin.lt_iff_val_lt_val.mpr
        simpa using hltStopVal
      have hpending : Q.pendingAfter g p (some (birth, stop)) i.castSucc := by
        change birth ≤ i.castSucc ∧ i.castSucc < stop ∧ i.castSucc ∉ Q.activeVisits g p
        exact ⟨hlePrev, hltStop, hnotPrev⟩
      have hpendingPrime : p ∈ Q.pendingAfterPrimes S i.castSucc g := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hspan]
        exact hpending
      have hprom : j ∈ Q.promotionSlots S i g := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨hfresh.1, hpendingPrime⟩⟩
      exact False.elim (hfresh.2 hprom)

theorem active_birth_has_freshTarget {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val) (stop : Fin (n + 1))
    (hspan : S g p = some (i.succ, stop))
    (hactive : i.succ ∈ Q.activeVisits g p) :
    ∃ j, j ∈ freshTargetSlots Q S i g ∧ Q.target i g.val j = p := by
  classical
  let ν := A.pattern (Q.pattern i)
  obtain ⟨h, hlabel⟩ := (activeVisits_iff_label Q g p i.succ).mp hactive
  let j := (Q.targetPerm i g.val).symm h
  have htarget : Q.target i g.val j = p := by
    dsimp [j, ResiduePath.target, PrimeGroups.act]
    simpa using hlabel
  have hnotShared : ¬ν.shared g.val j := by
    intro hshared
    have hcompat := (hQ.2 i).1 g.val j hshared
    have hlabel' : Q.labels i.castSucc g.val (Q.sourcePerm i g.val j) = p := by
      simpa [ResiduePath.source, PrimeGroups.act] using hcompat.trans htarget
    have hp : i.castSucc ∈ Q.activeVisits g p :=
      (activeVisits_iff_label Q g p i.castSucc).2 ⟨Q.sourcePerm i g.val j, hlabel'⟩
    have hv := hS g p
    rw [hspan] at hv
    have hpos : i.castSucc < i.succ := by
      apply Fin.lt_iff_val_lt_val.mpr
      simp
    have hbound := (hv.2.2.1 i.castSucc hp).1
    exact (not_le_of_gt hpos) hbound
  have hnotPromotion : j ∉ Q.promotionSlots S i g := by
    intro hj
    have hpending := (Finset.mem_filter.mp hj).2.2
    have hmem := (Finset.mem_filter.mp hpending).2
    rw [htarget, hspan] at hmem
    simp [ResiduePath.pendingAfter] at hmem
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htarget⟩
  exact ⟨hnotShared, hnotPromotion⟩

theorem freshTargetSlots_image_eq {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (i : Fin n) (g : P.BigGroup) :
    ((freshTargetSlots Q S i g).image (Q.target i g.val)) =
      (Finset.univ.filter (fun p : P.Prime g.val =>
        (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p)) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj, htarget⟩ := Finset.mem_image.mp hp
    obtain ⟨stop, hborn⟩ := freshTarget_birth_eq Q S hQ hS hk i g j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
    · exact ⟨stop, by simpa [htarget] using hborn⟩
    · simpa [htarget] using Q.target_activeVisit i g j
  · intro hp
    obtain ⟨⟨stop, hborn⟩, hactive⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨j, hj, htarget⟩ :=
      active_birth_has_freshTarget Q S hQ hS i g p stop hborn hactive
    exact Finset.mem_image.mpr ⟨j, hj, htarget⟩

theorem freshCharge_product_eq {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (i : Fin n) (g : P.BigGroup) :
    (∏ j ∈ freshTargetSlots Q S i g,
      ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) =
    (∏ p : P.Prime g.val,
      if (∃ stop, S g p = some (i.succ, stop)) ∧
          i.succ ∈ Q.activeVisits g p then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
  classical
  calc
    _ = ∏ p ∈ (freshTargetSlots Q S i g).image (Q.target i g.val),
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ := by
      rw [Finset.prod_image (fun j hj k hk he => Q.target_injective hQ i g.val he)]
    _ = _ := by
      rw [freshTargetSlots_image_eq Q S hQ hS hk i g]
      symm
      simpa using (Fintype.prod_ite_mem
        (s := Finset.univ.filter (fun p : P.Prime g.val =>
          (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p))
        (f := fun p => (p.val * baselinePrime F n p.val : ℝ)⁻¹))

theorem initialCharge_product_eq {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (hQ : Q.Valid) (g : P.BigGroup) :
    (∏ j : Fin (J + F.ell),
      ((Q.labels 0 g.val j).val * baselinePrime F n (Q.labels 0 g.val j).val : ℝ)⁻¹) =
    (∏ p : P.Prime g.val,
      if 0 ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
  classical
  let f := fun j : Fin (J + F.ell) => Q.labels 0 g.val j
  have himage : (Finset.univ.image f) =
      (Finset.univ.filter (fun p : P.Prime g.val => 0 ∈ Q.activeVisits g p)) := by
    ext p
    simp [f, ResiduePath.activeVisits]
  calc
    _ = ∏ p ∈ Finset.univ.image f, (p.val * baselinePrime F n p.val : ℝ)⁻¹ := by
      rw [Finset.prod_image (fun j hj k hk he => hQ.1 0 g.val he)]
    _ = _ := by
      rw [himage]
      symm
      simpa using (Fintype.prod_ite_mem
        (s := Finset.univ.filter (fun p : P.Prime g.val => 0 ∈ Q.activeVisits g p))
        (f := fun p => (p.val * baselinePrime F n p.val : ℝ)⁻¹))

theorem exists_fin_succ_eq {n : ℕ} (b : Fin (n + 1)) (hb : b ≠ 0) :
    ∃ i : Fin n, i.succ = b := by
  have hbval : 0 < b.val := by
    by_contra h
    have hz : b.val = 0 := by omega
    apply hb
    apply Fin.ext
    exact hz
  let i : Fin n := ⟨b.val - 1, by omega⟩
  refine ⟨i, ?_⟩
  apply Fin.ext
  simp only [Fin.val_succ]
  simp [i]
  omega

theorem freshBirthIndicator_product {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (g : P.BigGroup) (p : P.Prime g.val) :
    (∏ i : Fin n,
      if (∃ stop, S g p = some (i.succ, stop) ∧ i.succ ∈ Q.activeVisits g p) then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) =
      if (∃ i : Fin n, ∃ stop, S g p = some (i.succ, stop) ∧
          i.succ ∈ Q.activeVisits g p) then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 := by
  classical
  have huniq (i j : Fin n)
      (hi : ∃ stop, S g p = some (i.succ, stop) ∧ i.succ ∈ Q.activeVisits g p)
      (hj : ∃ stop, S g p = some (j.succ, stop) ∧ j.succ ∈ Q.activeVisits g p) : i = j := by
    obtain ⟨s₁, hs₁, _⟩ := hi
    obtain ⟨s₂, hs₂, _⟩ := hj
    have hpair : (i.succ, s₁) = (j.succ, s₂) :=
      Option.some.inj (hs₁.symm.trans hs₂)
    have hs : i.succ = j.succ := congrArg Prod.fst hpair
    apply Fin.ext
    have hv := congrArg Fin.val hs
    simp only [Fin.val_succ] at hv
    omega
  simpa using Fintype.prod_ite_eq_ite_exists
    (fun i : Fin n => ∃ stop, S g p = some (i.succ, stop) ∧
      i.succ ∈ Q.activeVisits g p) huniq
    ((p.val * baselinePrime F n p.val : ℝ)⁻¹)

theorem initialFreshCharge_single_prime {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hS : Q.lifespanValid S) (g : P.BigGroup) (p : P.Prime g.val) :
    (if 0 ∈ Q.activeVisits g p then (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
      (∏ i : Fin n,
        if (∃ stop, S g p = some (i.succ, stop)) ∧
            i.succ ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) =
      (match S g p with
        | none => (1 : ℝ)
        | some (birth, _) => if birth ∈ Q.activeVisits g p then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
  classical
  have hprod := freshBirthIndicator_product Q S g p
  have hpred (i : Fin n) :
      (∃ stop, S g p = some (i.succ, stop) ∧ i.succ ∈ Q.activeVisits g p) ↔
      (∃ stop, S g p = some (i.succ, stop)) ∧ i.succ ∈ Q.activeVisits g p := by
    constructor
    · rintro ⟨stop, hs, ha⟩
      exact ⟨⟨stop, hs⟩, ha⟩
    · rintro ⟨⟨stop, hs⟩, ha⟩
      exact ⟨stop, hs, ha⟩
  have hprodOut :
      (∏ i : Fin n,
        if (∃ stop, S g p = some (i.succ, stop)) ∧
            i.succ ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) =
      if (∃ i : Fin n, (∃ stop, S g p = some (i.succ, stop)) ∧
          i.succ ∈ Q.activeVisits g p) then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 := by
    simpa only [hpred] using hprod
  cases hspan : S g p with
  | none =>
      have hactive : Q.activeVisits g p = ∅ := by
        simpa [hspan, ResiduePath.spanValid] using hS g p
      simp [hspan, hactive]
  | some pair =>
      rcases pair with ⟨birth, stop⟩
      have hprod' :
          (∏ i : Fin n,
            if (∃ stop', some (birth, stop) = some (i.succ, stop')) ∧
                i.succ ∈ Q.activeVisits g p then
              (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) =
          if (∃ i : Fin n, (∃ stop', some (birth, stop) = some (i.succ, stop')) ∧
              i.succ ∈ Q.activeVisits g p) then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1 := by
        simpa [hspan] using hprodOut
      have hvalid : Q.spanValid g p (some (birth, stop)) := by
        simpa [hspan] using hS g p
      have hborn :
          (∃ i : Fin n, ∃ stop', S g p = some (i.succ, stop') ∧
            i.succ ∈ Q.activeVisits g p) ↔
          birth ≠ 0 ∧ birth ∈ Q.activeVisits g p := by
        constructor
        · rintro ⟨i, stop', he, hi⟩
          have hpair : (birth, stop) = (i.succ, stop') :=
            Option.some.inj (hspan.symm.trans he)
          have hbirth : birth = i.succ := congrArg Prod.fst hpair
          refine ⟨?_, ?_⟩
          · intro hz
            have hv := congrArg Fin.val hbirth
            rw [hz] at hv
            simp only [Fin.val_zero, Fin.val_succ] at hv
            omega
          · simpa [hbirth] using hi
        · rintro ⟨hb, hbact⟩
          obtain ⟨i, hi⟩ := exists_fin_succ_eq birth hb
          refine ⟨i, stop, ?_, ?_⟩
          · exact hspan.trans (congrArg
              (fun b : Fin (n + 1) => some (b, stop)) hi.symm)
          · simpa [hi] using hbact
      have hborn' :
          (∃ i : Fin n, (∃ stop', some (birth, stop) = some (i.succ, stop')) ∧
            i.succ ∈ Q.activeVisits g p) ↔
          birth ≠ 0 ∧ birth ∈ Q.activeVisits g p := by
        simpa [hspan, exists_and_left] using hborn
      have hzero : 0 ∈ Q.activeVisits g p ↔ birth = 0 ∧ birth ∈ Q.activeVisits g p := by
        constructor
        · intro h0
          have hle : birth.val ≤ 0 :=
            Fin.le_iff_val_le_val.mp (hvalid.2.2.1 0 h0).1
          have hval : birth.val = 0 := Nat.eq_zero_of_le_zero hle
          have hb0 : birth = 0 := Fin.ext hval
          exact ⟨hb0, by simpa [hb0] using h0⟩
        · rintro ⟨hb, hbact⟩
          simpa [hb] using hbact
      rw [hprod']
      simp only [hzero, hborn']
      simp
      by_cases hb : birth ∈ Q.activeVisits g p <;>
        by_cases hz : birth = 0 <;> simp [hb, hz] <;> ring

theorem initialFreshCharge_product_eq {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    {A : Model F P J m} (Q : ResiduePath A n) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (g : P.BigGroup) :
    (∏ j : Fin (J + F.ell),
      ((Q.labels 0 g.val j).val * baselinePrime F n (Q.labels 0 g.val j).val : ℝ)⁻¹) *
      (∏ i : Fin n, ∏ j ∈ freshTargetSlots Q S i g,
        ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) =
    (∏ p : P.Prime g.val,
      match S g p with
      | none => (1 : ℝ)
      | some (birth, _) => if birth ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
  classical
  have hinit := initialCharge_product_eq Q hQ g
  have hfresh (i : Fin n) := freshCharge_product_eq Q S hQ hS hk i g
  have hfreshProd :
      (∏ i : Fin n, ∏ j ∈ freshTargetSlots Q S i g,
        ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹) =
      (∏ i : Fin n, ∏ p : P.Prime g.val,
        if (∃ stop, S g p = some (i.succ, stop)) ∧
            i.succ ∈ Q.activeVisits g p then
          (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact hfresh i
  calc
    _ = (∏ p : P.Prime g.val,
          if 0 ∈ Q.activeVisits g p then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
        (∏ p : P.Prime g.val, ∏ i : Fin n,
          if (∃ stop, S g p = some (i.succ, stop)) ∧
              i.succ ∈ Q.activeVisits g p then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
      rw [hinit, hfreshProd, Finset.prod_comm]
    _ = ∏ p : P.Prime g.val,
        ((if 0 ∈ Q.activeVisits g p then
            (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
          ∏ i : Fin n,
            if (∃ stop, S g p = some (i.succ, stop)) ∧
                i.succ ∈ Q.activeVisits g p then
              (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) := by
      rw [← Finset.prod_mul_distrib]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact initialFreshCharge_single_prime Q S hS g p

theorem SpanMarkWeightTask_proof : Erdos821.S2Core.SpanMarkWeightTask := by
  intro F P J m n A Q S hQ hS hk g hV
  classical
  let initialCharge :=
    (∏ j : Fin (J + F.ell),
      ((Q.labels 0 g.val j).val * baselinePrime F n (Q.labels 0 g.val j).val : ℝ)⁻¹)
  let freshCharge :=
    (∏ i : Fin n, ∏ j ∈ freshTargetSlots Q S i g,
      ((Q.target i g.val j).val * baselinePrime F n (Q.target i g.val j).val : ℝ)⁻¹)
  let ghostFactor :=
    (∏ i : Fin (n + 1), ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p)
  have hinitV :
      (∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)) =
        (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) * initialCharge := by
    calc
      _ = (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) *
          (∏ j : Fin (J + F.ell),
            ((Q.labels 0 g.val j).val * baselinePrime F n
              (Q.labels 0 g.val j).val : ℝ)⁻¹) :=
        initialMark_factorization (F := F) (P := P) (M := J + F.ell) (n := n)
          g.val (fun j => Q.labels 0 g.val j)
      _ = _ := by
        congr 1
  have hedge (i : Fin n) :
      ((∏ j : Fin (J + F.ell),
        if (A.pattern (Q.pattern i)).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
        else tiltedMu F P n g.val (Q.target i g.val j)) *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) =
        (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) *
          (∏ j ∈ freshTargetSlots Q S i g,
            ((Q.target i g.val j).val * baselinePrime F n
              (Q.target i g.val j).val : ℝ)⁻¹) :=
    edgeFreshMark_factorization A Q S i g hV
  have hedges :
      (∏ i : Fin n,
        (∏ j : Fin (J + F.ell),
          if (A.pattern (Q.pattern i)).shared g.val j ∨
              j ∈ Q.promotionSlots S i g then 1
          else tiltedMu F P n g.val (Q.target i g.val j)) *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) =
      (∏ i : Fin n,
        (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) * freshCharge := by
    calc
      _ = ∏ i : Fin n,
          (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) *
            (∏ j ∈ freshTargetSlots Q S i g,
              ((Q.target i g.val j).val * baselinePrime F n
                (Q.target i g.val j).val : ℝ)⁻¹) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hedge i
      _ = _ := by
        rw [Finset.prod_mul_distrib]
  have hcharge := initialFreshCharge_product_eq Q S hQ hS hk g
  have hscalar : initialCharge * freshCharge * ghostFactor =
      ∏ p : P.Prime g.val, Q.spanWeight g p (S g p) := by
    calc
      _ = (∏ p : P.Prime g.val,
          match S g p with
          | none => (1 : ℝ)
          | some (birth, _) => if birth ∈ Q.activeVisits g p then
              (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
          (∏ i : Fin (n + 1), ∏ p : P.Prime g.val,
            Q.spanGhostFactor S i g p) := by
        unfold initialCharge freshCharge ghostFactor
        rw [hcharge]
      _ = _ := by
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        exact spanWeight_scalarFactor Q S g p (hS g p)
  calc
    _ = ((P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) * initialCharge) *
        ((∏ i : Fin n,
          (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) * freshCharge) *
        ghostFactor := by rw [hinitV, hedges]
    _ = (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) *
        (∏ i : Fin n,
          (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) *
        (initialCharge * freshCharge * ghostFactor) := by ring
    _ = _ := by rw [hscalar]

example : Erdos821.S2Core.SpanMarkWeightTask :=
  Erdos821.P3Mark.SpanMarkWeightTask_proof



end Erdos821.P3Mark

end
end
