module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU046
public import XU047
public import XUCommon

@[expose] public section

-- Source module Erdos821.S2.ConfigurationSum
section
/-! The finite lifespan/history equivalence and its ordered factorial fibers. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

/-- The structural tasks are explicit proof inputs, never blueprint stubs. -/
structure HistoryStructureProofs : Prop where
  edgeMemory : SpanEdgeMemoryTask
  births : SpanBirthTask
  classification : LifespanClassificationTask
  anchors : HistoryAnchorTask
  reconstruction : HistoryReconstructionTask

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace SpanConfiguration

variable {A : Model F P J m} {n : ℕ}

def toValidHistory (h : HistoryStructureProofs)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (c : SpanConfiguration A n) : ValidDistinctHistory A n :=
  ⟨c.history, c.history_valid h.edgeMemory hk, c.history_distinct h.births hk⟩

theorem toValidHistory_injective (h : HistoryStructureProofs)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    Function.Injective (toValidHistory (n := n) h hk) := by
  intro c d he
  exact history_injective (A := A) (n := n)
    (congrArg (fun H : ValidDistinctHistory A n => H.val) he)

theorem toValidHistory_surjective (h : HistoryStructureProofs) (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    Function.Surjective (toValidHistory (n := n) h hk) := by
  intro H
  obtain ⟨S, hS, hy, sigma, he⟩ := h.reconstruction h.classification h.anchors
    F P J m n A H.val hn H.property.1 H.property.2 hk
  have hQ := H.val.toResiduePath_valid_of_distinct hn H.property.1 H.property.2
  let c : SpanConfiguration A n :=
    ⟨⟨H.val.toResiduePath, hQ⟩, ⟨S, hS⟩, ⟨(H.val.before 0).1, hy⟩, sigma⟩
  refine ⟨c, Subtype.ext ?_⟩
  exact he.symm

def historyEquiv (h : HistoryStructureProofs) (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    SpanConfiguration A n ≃ ValidDistinctHistory A n :=
  Equiv.ofBijective (toValidHistory h hk)
    ⟨toValidHistory_injective h hk, toValidHistory_surjective h hn hk⟩

end SpanConfiguration

theorem distinctMemoryExpression_eq_configurations (h : HistoryStructureProofs)
    (A : Model F P J m) (n : ℕ) (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (rho theta : ℝ) :
    distinctMemoryExpression A n rho theta =
      ∑ c : SpanConfiguration A n, c.history.Weight rho theta := by
  rw [distinctMemoryExpression_eq_finite_sum]
  exact (Fintype.sum_equiv (SpanConfiguration.historyEquiv h hn hk)
    (fun c => c.history.Weight rho theta) (fun H => H.val.Weight rho theta)
    (fun _ => rfl)).symm

theorem distinctMemoryExpression_eq_lifespans (h : HistoryStructureProofs)
    (A : Model F P J m) (n : ℕ) (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (rho theta : ℝ) :
    distinctMemoryExpression A n rho theta =
      ∑ Q : {Q : ResiduePath A n // Q.Valid},
        ∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S},
          ∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y},
            ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
              (Q.val.ghostBirthPrimes S.val i g).card.factorial : ℕ) : ℂ) *
              (Q.val.reconstructedHistory S.val S.property y.val).Weight rho theta := by
  rw [distinctMemoryExpression_eq_configurations h A n hn hk rho theta]
  simp only [SpanConfiguration, Fintype.sum_sigma, SpanConfiguration.history]
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro y _
  simpa only [ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice] using
    (Q.val.reconstructedHistory S.val S.property y.val).reorderBatches_weight_sum rho theta


end Erdos821.S2Core

end
end

-- Source module Erdos821.P3Live.Anchors
section
set_option autoImplicit false

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Permuting active slots reindexes the anchor condition bijectively; pending is unchanged. -/
theorem anchorInvariant_permute {n : ℕ} {A : Model F P J m} (H : MemoryHistory A n)
    (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)) (π : P.Permutations (J + F.ell)) :
    H.AnchorInvariant i s ↔ H.AnchorInvariant i (permuteActive π s) := by
  constructor
  · rintro ⟨hact, hpend⟩
    refine ⟨?_, ?_⟩
    · intro g j
      exact hact g ((π g.val) j)
    · intro g z hz
      exact hpend g z hz
  · rintro ⟨hact, hpend⟩
    refine ⟨?_, ?_⟩
    · intro g j
      have hj := hact g (((π g.val).symm) j)
      have he : (π g.val) (((π g.val).symm) j) = j := Equiv.apply_symm_apply (π g.val) j
      have hj2 :
          (H.toResiduePath.offset i : ZMod ((s.2.1 g.val ((π g.val) (((π g.val).symm) j))).val)) =
            (H.anchorOffset ((s.2.1 g.val ((π g.val) (((π g.val).symm) j))).val) :
              ZMod ((s.2.1 g.val ((π g.val) (((π g.val).symm) j))).val)) := hj
      rw [he] at hj2
      exact hj2
    · intro g z hz
      exact hpend g z hz

/-- Membership in a zero-residue birth batch is an explicit birth index. -/
theorem zeroBirthBatch_mem {g : P.Group} {b : ℕ} (p : Fin b → P.Prime g)
    (z : P.Particle g) : z ∈ zeroBirthBatch p ↔ ∃ h : Fin b, z = ⟨p h, 0⟩ := by
  constructor
  · intro hz
    simp only [zeroBirthBatch, Multiset.mem_coe, List.mem_ofFn] at hz
    obtain ⟨h, hh⟩ := hz
    exact ⟨h, hh.symm⟩
  · rintro ⟨h, rfl⟩
    simp only [zeroBirthBatch, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨h, rfl⟩

/-- Stored slots contribute exactly the zero-residue particles at those slots. -/
theorem storedMemory_mem {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) (z : P.Particle g) :
    z ∈ storedMemory a B ↔ ∃ k ∈ B, z = ⟨a k, 0⟩ := by
  constructor
  · intro hz
    simp only [storedMemory, Multiset.mem_coe, List.mem_map] at hz
    obtain ⟨k, hk, hkz⟩ := hz
    have hkB : k ∈ B := by
      have : k ∈ B.toList := by
        simpa using hk
      simpa [Finset.mem_toList] using this
    exact ⟨k, hkB, hkz.symm⟩
  · rintro ⟨k, hkB, rfl⟩
    simp only [storedMemory, Multiset.mem_coe, List.mem_map]
    exact ⟨k, by simpa [Finset.mem_toList] using hkB, rfl⟩

/-- Translation preserves the prime and adds `delta` to the residue. -/
theorem translateMemory_mem (delta : ℤ) {g : P.Group} (w : P.Memory g)
    (z : P.Particle g) : z ∈ translateMemory delta w ↔ ∃ w0 ∈ w, translateParticle delta w0 = z := by
  simp only [translateMemory, Multiset.mem_map]

/-- Every indexed particle occurs in its multiset. -/
theorem anchorsMemoryEntry_mem {g : P.Group} (z : P.Memory g) (k : Fin z.card) :
    memoryEntry z k ∈ z := by
  have hget : z.toList.get ⟨k.val, by simpa using k.isLt⟩ ∈ z.toList :=
    List.get_mem _ _
  have hmem : memoryEntry z k ∈ z.toList := hget
  have hcoe : memoryEntry z k ∈ ((z.toList : List (P.Particle g)) : Multiset (P.Particle g)) :=
    Multiset.mem_coe.mpr hmem
  have heq : ((z.toList : List (P.Particle g)) : Multiset (P.Particle g)) = z :=
    Multiset.coe_toList z
  rw [heq] at hcoe
  exact hcoe

/-- A shared prime divides `D`, so the edge displacement vanishes modulo that prime. -/
theorem edgeDelta_cast_zero (A : Model F P J m)
    (ν : Pattern P J F.ell m) (forward : Bool) (a : P.Labels (J + F.ell)) (u : P.Aux J)
    (p : ℕ) (hdvd : p ∣ ν.D a u) : ((edgeDelta A ν forward a u : ℤ) : ZMod p) = 0 := by
  have hD : ((ν.D a u : ℕ) : ZMod p) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hDz : (((ν.D a u : ℕ) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast, hD]
  unfold edgeDelta
  split
  · rw [Int.cast_mul, hDz, mul_zero]
  · rw [Int.cast_neg, Int.cast_mul, hDz, mul_zero, neg_zero]

/-- Permuting labels preserves injectivity. -/
theorem permute_labels_injective {M : ℕ} (a : P.Labels M) (π : P.Permutations M)
    (hinj : ∀ g : P.Group, Function.Injective (a g)) (g : P.Group) :
    Function.Injective ((P.act π a) g) :=
  (hinj g).comp (π g).injective

/-- The residue-path step equals the raw edge displacement on permuted labels. -/
theorem residue_step_eq_delta {n : ℕ} {A : Model F P J m} (H : MemoryHistory A n)
    (hH : H.Valid) (i : Fin n) :
    H.toResiduePath.step i =
      edgeDelta A (A.pattern (H.edge i).2.2.1) (edgeForward i)
        ((permuteActive (H.edge i).1 (H.after i.castSucc)).2.1) (H.edge i).2.2.2.1 := by
  simp only [ResiduePath.step, ResiduePath.source, MemoryHistory.toResiduePath,
    permuteActive]
  have hEq : (H.before i.castSucc).2.1 = (H.after i.castSucc).2.1 :=
    (hH.2.2.1 i.castSucc).2.1
  rw [hEq]

/-- Offset recurrence with the actual edge displacement. -/
theorem offset_succ_eq_delta {n : ℕ} {A : Model F P J m} (H : MemoryHistory A n)
    (hH : H.Valid) (i : Fin n) :
    H.toResiduePath.offset i.succ =
      H.toResiduePath.offset i.castSucc +
        edgeDelta A (A.pattern (H.edge i).2.2.1) (edgeForward i)
          ((permuteActive (H.edge i).1 (H.after i.castSucc)).2.1) (H.edge i).2.2.2.1 := by
  rw [← residue_step_eq_delta H hH i, residuePath_offset_succ]

/-- Edge carries the anchor forward: shared slots use vanishing displacement,
promotions use the zero-residue check, fresh slots are new births. -/
theorem anchor_edge_forward {n : ℕ} {A : Model F P J m} (H : MemoryHistory A n)
    (hH : H.Valid) (hd : H.DistinctBirths) (i : Fin n)
    (hInv : H.AnchorInvariant i.castSucc (H.after i.castSucc)) :
    H.AnchorInvariant i.succ (H.before i.succ) := by
  -- permuted source/target and raw validity
  let πs := (H.edge i).1
  let πt := (H.edge i).2.1
  let ν := A.pattern (H.edge i).2.2.1
  let u := (H.edge i).2.2.2.1
  let tr := (H.edge i).2.2.2.2
  let ss := permuteActive πs (H.after i.castSucc)
  let tt := permuteActive πt (H.before i.succ)
  have hInvSS : H.AnchorInvariant i.castSucc ss :=
    (anchorInvariant_permute H i.castSucc _ πs).mp hInv
  have hRaw : rawEdgeValid A ν (edgeForward i) u ss tt tr := (hH.2.2.2 i).1
  have hOffset : H.toResiduePath.offset i.succ =
      H.toResiduePath.offset i.castSucc +
        edgeDelta A ν (edgeForward i) ss.2.1 u :=
    offset_succ_eq_delta H hH i
  -- prove for permuted target, then transfer back
  have hTT : H.AnchorInvariant i.succ tt := by
    obtain ⟨hactS, hpendS⟩ := hInvSS
    obtain ⟨_, _, hCompat, hBan, _, hG⟩ := hRaw
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hPathValid := H.toResiduePath_valid_of_distinct hn hH hd
    -- target injectivity for D-divisibility
    have hinjT : ∀ g : P.Group, Function.Injective (tt.2.1 g) := by
      intro g
      have hBeforeInj : Function.Injective ((H.before i.succ).2.1 g) :=
        hPathValid.1 i.succ g
      -- tt.2.1 g = (before succ).2.1 g ∘ πt g
      have hEq : tt.2.1 g = (H.before i.succ).2.1 g ∘ (πt g) := rfl
      rw [hEq]
      exact hBeforeInj.comp (πt g).injective
    refine ⟨?_, ?_⟩
    · -- active: shared / promoted / fresh
      intro g j
      by_cases hShared : ν.shared g.val j
      · -- shared: same prime, displacement vanishes mod p
        have hEqPrime : ss.2.1 g.val j = tt.2.1 g.val j := hCompat g.val j hShared
        have hdvd : (tt.2.1 g.val j).val ∣ ν.D ss.2.1 u := by
          have hIff := target_label_dvd_D_iff ν ss.2.1 tt.2.1 u hinjT hCompat hBan g.val j
          exact hIff.mpr hShared
        have hDeltaZero : ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) :
            ZMod ((tt.2.1 g.val j).val)) = 0 := by
          have hDvd2 : ((tt.2.1 g.val j).val) ∣ ν.D ss.2.1 u := hdvd
          have hz := edgeDelta_cast_zero A ν (edgeForward i) ss.2.1 u
            ((tt.2.1 g.val j).val) hDvd2
          exact hz
        have hSrc := hactS g j
        -- transport source invariant to target prime
        rw [hEqPrime] at hSrc
        -- offset recurrence cast to ZMod p
        have hOff : (H.toResiduePath.offset i.succ : ZMod ((tt.2.1 g.val j).val)) =
            (H.toResiduePath.offset i.castSucc : ZMod ((tt.2.1 g.val j).val)) +
              ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((tt.2.1 g.val j).val)) := by
          have hInt : H.toResiduePath.offset i.succ =
              H.toResiduePath.offset i.castSucc +
                edgeDelta A ν (edgeForward i) ss.2.1 u := by
            have ho := hOffset
            -- hOffset uses ss.2.1 via let; unfold lets (defeq)
            exact ho
          rw [hInt, Int.cast_add]
        rw [hDeltaZero, add_zero] at hOff
        rw [hOff]
        exact hSrc
      · by_cases hProm : j ∈ tr.2.1 g
        · -- promoted: retrieved pending had zero translated residue
          have hgT := hG g
          obtain ⟨_, _, _, hRetFull, _⟩ := hgT
          have hRet := hRetFull ⟨j, hProm⟩
          obtain ⟨hPrimeEq, hZero, _⟩ := hRet
          -- z0 is the retrieved source pending particle
          set z0 := memoryEntry (ss.2.2 g) (tr.2.2 g ⟨j, hProm⟩) with hz0def
          have hzSS : z0 ∈ ss.2.2 g := anchorsMemoryEntry_mem _ _
          have hPend := hpendS g z0 hzSS
          -- arithmetic in ZMod (z0.1.val): offset succ = anchor
          have hGoalZ : (H.toResiduePath.offset i.succ : ZMod ((z0.1.val))) =
              (H.anchorOffset (z0.1.val) : ZMod ((z0.1.val))) := by
            have hOffZ : (H.toResiduePath.offset i.succ : ZMod ((z0.1.val))) =
                (H.toResiduePath.offset i.castSucc : ZMod ((z0.1.val))) +
                  ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((z0.1.val))) := by
              rw [hOffset, Int.cast_add]
            have hPendZ : z0.2 =
                (H.toResiduePath.offset i.castSucc : ZMod ((z0.1.val))) -
                  (H.anchorOffset (z0.1.val) : ZMod ((z0.1.val))) := by
              rw [hPend, Int.cast_sub]
            have hZeroZ : z0.2 +
                ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((z0.1.val))) = 0 := hZero
            linear_combination hOffZ - hPendZ + hZeroZ
          -- transport along prime equality to target slot
          rw [hPrimeEq] at hGoalZ
          exact hGoalZ
        · -- fresh: new birth at next offset
          have hFreshMem : j ∈ H.freshTargetSlots i g := by
            simp only [MemoryHistory.freshTargetSlots, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨hShared, hProm⟩
          let a : BirthAddress P (J + F.ell) n H.birthBound :=
            .inr (.inl (i, g, j))
          have haPerf : H.addressPerformed H.birthBound a := hFreshMem
          have haVal : H.addressValue H.birthBound a = ((tt.2.1 g.val j).val) := rfl
          have hEq2 := H.anchorOffset_eq_birth hH hd a _ haPerf haVal
          have hBirthOff : H.birthOffset a = H.toResiduePath.offset i.succ := rfl
          have hAnchor : H.anchorOffset ((tt.2.1 g.val j).val) =
              H.toResiduePath.offset i.succ := by
            rw [← hBirthOff, ← hEq2]
          -- goal is offset succ = anchor; symmetry of hAnchor cast
          have hGoal : (H.toResiduePath.offset i.succ : ZMod ((tt.2.1 g.val j).val)) =
              (H.anchorOffset ((tt.2.1 g.val j).val) : ZMod ((tt.2.1 g.val j).val)) := by
            rw [hAnchor]
          exact hGoal
    · -- pending: surviving translated + stored
      intro g z hz
      have hgT := hG g
      obtain ⟨_, _, _, _, hMemEq⟩ := hgT
      -- tt pending = translate (delete + stored)
      have hTTeq : tt.2.2 g = translateMemory (edgeDelta A ν (edgeForward i) ss.2.1 u)
          (deleteMemoryIndices (ss.2.2 g) (retrievedIndices tr g) +
            storedMemory (ss.2.1 g.val) (tr.1 g)) := hMemEq
      have hzmem : z ∈ translateMemory (edgeDelta A ν (edgeForward i) ss.2.1 u)
          (deleteMemoryIndices (ss.2.2 g) (retrievedIndices tr g) +
            storedMemory (ss.2.1 g.val) (tr.1 g)) := hTTeq ▸ hz
      obtain ⟨w, hwmem, hzEq⟩ := (translateMemory_mem _ _ _).mp hzmem
      rw [Multiset.mem_add] at hwmem
      rcases hwmem with hDel | hStore
      · -- surviving: translated survivor keeps anchor, offset shifts by delta
        have hPart := memory_indices_partition (ss.2.2 g) (retrievedIndices tr g)
        have hwSS : w ∈ ss.2.2 g := by
          rw [← hPart]
          exact Multiset.mem_add.mpr (Or.inl hDel)
        have hPendW := hpendS g w hwSS
        -- z = translate w, so primes equal and residues add delta
        subst hzEq
        -- after subst, z is (translateParticle delta w); show residue law
        show (translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).2 =
          (((H.toResiduePath.offset i.succ -
            H.anchorOffset ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val) : ℤ) :
            ZMod (((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val))))
        -- translate preserves prime, adds delta to residue (definitional)
        have hPrime : ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val) =
            (w.1.val) := rfl
        have hRes : ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).2) =
            w.2 + ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod (w.1.val)) := rfl
        -- rewrite goal using prime preservation (defeq, but make explicit)
        have hGoalEq : (((H.toResiduePath.offset i.succ -
            H.anchorOffset ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val) : ℤ) :
            ZMod (((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val)))) =
            (((H.toResiduePath.offset i.succ - H.anchorOffset (w.1.val) : ℤ) : ZMod (w.1.val))) := rfl
        rw [hGoalEq, hRes]
        -- arithmetic: (offset castSucc - anchor) + delta = offset succ - anchor
        have hOff : H.toResiduePath.offset i.succ =
            H.toResiduePath.offset i.castSucc +
              edgeDelta A ν (edgeForward i) ss.2.1 u := hOffset
        have hArith : (w.2 + ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod (w.1.val))) =
            (((H.toResiduePath.offset i.succ - H.anchorOffset (w.1.val) : ℤ) : ZMod (w.1.val))) := by
          have hOffZ : (H.toResiduePath.offset i.succ : ZMod (w.1.val)) =
              (H.toResiduePath.offset i.castSucc : ZMod (w.1.val)) +
                ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod (w.1.val)) := by
            rw [hOff, Int.cast_add]
          have hPendZ : w.2 =
              (H.toResiduePath.offset i.castSucc : ZMod (w.1.val)) -
                (H.anchorOffset (w.1.val) : ZMod (w.1.val)) := by
            rw [hPendW, Int.cast_sub]
          -- w.2 + delta = (offset castSucc - anchor) + delta = offset succ - anchor
          have hEq : w.2 + ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod (w.1.val)) =
              (H.toResiduePath.offset i.succ : ZMod (w.1.val)) -
                (H.anchorOffset (w.1.val) : ZMod (w.1.val)) := by
            linear_combination hPendZ - hOffZ
          rw [hEq, ← Int.cast_sub]
        exact hArith
      · -- stored: zero-residue store translated by delta, anchor from source active
        obtain ⟨k, hkMem, hwEq⟩ := (storedMemory_mem _ _ _).mp hStore
        subst hwEq
        -- w = ⟨ss active k, 0⟩, z = translate w
        subst hzEq
        show (translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).2 =
          (((H.toResiduePath.offset i.succ -
            H.anchorOffset ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
              (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val) : ℤ) :
            ZMod (((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
              (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val))))
        have hActK := hactS g k
        -- anchor of stored prime equals source offset
        have hPrimeStore : ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
            (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val) = ((ss.2.1 g.val k).val) := rfl
        have hResStore : (translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
            (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).2 =
            ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((ss.2.1 g.val k).val)) := by
          show (0 : ZMod ((ss.2.1 g.val k).val)) +
            ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((ss.2.1 g.val k).val)) = _
          rw [zero_add]
        -- rewrite goal to source prime (defeq)
        have hGoalStore : (((H.toResiduePath.offset i.succ -
            H.anchorOffset ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
              (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val) : ℤ) :
            ZMod (((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
              (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val)))) =
            (((H.toResiduePath.offset i.succ - H.anchorOffset ((ss.2.1 g.val k).val) : ℤ) :
              ZMod ((ss.2.1 g.val k).val))) := rfl
        rw [hGoalStore, hResStore]
        -- delta = offset succ - anchor since offset castSucc = anchor
        have hOff : H.toResiduePath.offset i.succ =
            H.toResiduePath.offset i.castSucc +
              edgeDelta A ν (edgeForward i) ss.2.1 u := hOffset
        have hOffZ : (H.toResiduePath.offset i.succ : ZMod ((ss.2.1 g.val k).val)) =
            (H.toResiduePath.offset i.castSucc : ZMod ((ss.2.1 g.val k).val)) +
              ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((ss.2.1 g.val k).val)) := by
          rw [hOff, Int.cast_add]
        -- hActK : offset castSucc = anchor (as ZMod)
        have hEq : ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((ss.2.1 g.val k).val)) =
            (((H.toResiduePath.offset i.succ - H.anchorOffset ((ss.2.1 g.val k).val) : ℤ) :
              ZMod ((ss.2.1 g.val k).val))) := by
          have hSub : (((H.toResiduePath.offset i.succ - H.anchorOffset ((ss.2.1 g.val k).val) : ℤ) :
              ZMod ((ss.2.1 g.val k).val))) =
              (H.toResiduePath.offset i.succ : ZMod ((ss.2.1 g.val k).val)) -
                (H.anchorOffset ((ss.2.1 g.val k).val) : ZMod ((ss.2.1 g.val k).val)) := by
            rw [Int.cast_sub]
          rw [hSub, hOffZ]
          linear_combination -hActK
        exact hEq
  exact (anchorInvariant_permute H i.succ _ πt).mpr hTT

/-- Ghost keeps active labels and offset; pending splits into survivors plus zero-residue births. -/
theorem anchor_ghost_forward {n : ℕ} {A : Model F P J m} (H : MemoryHistory A n)
    (hH : H.Valid) (hd : H.DistinctBirths) (i : Fin (n + 1))
    (hInv : H.AnchorInvariant i (H.before i)) : H.AnchorInvariant i (H.after i) := by
  obtain ⟨hactB, hpendB⟩ := hInv
  have hActEq : (H.before i).2.1 = (H.after i).2.1 := (hH.2.2.1 i).2.1
  have hGhost := (hH.2.2.1 i).2.2
  refine ⟨?_, ?_⟩
  · intro g j
    have h := hactB g j
    have heq : (H.before i).2.1 g.val j = (H.after i).2.1 g.val j := by rw [hActEq]
    rw [heq] at h
    exact h
  · intro g z hz
    have hg := hGhost g
    obtain ⟨_, hEq⟩ := hg
    -- after pending = delete + births
    have hAfter : (H.after i).2.2 g =
        deleteMemoryIndices ((H.before i).2.2 g) ((H.ghost i).1 g) +
          zeroBirthBatch ((H.ghost i).2.2 g) := hEq.symm
    -- case split on membership in sum
    have hzmem : z ∈ deleteMemoryIndices ((H.before i).2.2 g) ((H.ghost i).1 g) +
        zeroBirthBatch ((H.ghost i).2.2 g) := hAfter ▸ hz
    rw [Multiset.mem_add] at hzmem
    rcases hzmem with hDel | hBirth
    · -- surviving: in before, apply IH (same offset, same particle)
      have hPart := memory_indices_partition ((H.before i).2.2 g) ((H.ghost i).1 g)
      have hBefore : z ∈ (H.before i).2.2 g := by
        rw [← hPart]
        exact Multiset.mem_add.mpr (Or.inl hDel)
      exact hpendB g z hBefore
    · -- new birth: residue 0, anchor = offset i
      obtain ⟨h0, hz0⟩ := (zeroBirthBatch_mem _ _).mp hBirth
      subst hz0
      -- anchor of this birth prime equals offset i
      have hAnchor : H.anchorOffset ((((H.ghost i).2.2 g h0).val)) = H.toResiduePath.offset i := by
        have hTrunc : H.Truncated H.birthBound := H.distinct_truncated hH hd
        have hLe : (((H.ghost i).2.1 g).val) ≤ H.birthBound :=
          H.ghostBatch_le H.birthBound hTrunc i g
        have hltB : h0.val < H.birthBound := lt_of_lt_of_le h0.isLt hLe
        let a : BirthAddress P (J + F.ell) n H.birthBound :=
          .inr (.inr (i, g, ⟨h0.val, hltB⟩))
        have haPerf : H.addressPerformed H.birthBound a := h0.isLt
        have haVal : H.addressValue H.birthBound a = (((H.ghost i).2.2 g h0).val) := by
          show (if hh : (⟨h0.val, hltB⟩ : Fin H.birthBound).val < (((H.ghost i).2.1 g).val)
            then ((((H.ghost i).2.2 g ⟨(⟨h0.val, hltB⟩ : Fin H.birthBound).val, hh⟩).val)) else 0) =
            ((((H.ghost i).2.2 g h0).val))
          rw [dite_eq_left h0.isLt]
        have hEq2 := H.anchorOffset_eq_birth hH hd a _ haPerf haVal
        -- birthOffset for ghost address is offset i
        have hBirthOff : H.birthOffset a = H.toResiduePath.offset i := rfl
        rw [hEq2, hBirthOff]
      -- residue is 0 = offset - anchor
      show (0 : ZMod ((((H.ghost i).2.2 g h0).val))) =
        (((H.toResiduePath.offset i - H.anchorOffset ((((H.ghost i).2.2 g h0).val)) : ℤ) :
          ZMod ((((H.ghost i).2.2 g h0).val))))
      simp [hAnchor]

/-- Every valid distinct-birth history keeps all big anchors at their birth offsets. -/
theorem HistoryAnchorTask_proof : HistoryAnchorTask := by
  intro F P J m n A H hH hd i
  induction i using Fin.induction with
  | zero =>
    have hBefore0 : H.AnchorInvariant 0 (H.before 0) := H.anchorInvariant_initial hH hd
    exact ⟨hBefore0, anchor_ghost_forward H hH hd 0 hBefore0⟩
  | succ i ih =>
    have hBeforeSucc : H.AnchorInvariant i.succ (H.before i.succ) :=
      anchor_edge_forward H hH hd i ih.2
    exact ⟨hBeforeSucc, anchor_ghost_forward H hH hd i.succ hBeforeSucc⟩


end Erdos821.S2Core

end
end

-- Source module Erdos821.P3Live.SpanMemory
section
set_option autoImplicit false

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Stored memory as a finset map. -/
theorem storedMemory_eq_map {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) :
    storedMemory (P := P) a B =
      B.val.map (fun i => (⟨a i, 0⟩ : P.Particle g)) := by
  unfold storedMemory
  have h : ((B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g))) : Multiset (P.Particle g))
      = B.val.map (fun i => (⟨a i, 0⟩ : P.Particle g)) := by
    rw [← Multiset.map_coe, Finset.coe_toList]
  exact h

/-- Translation distributes over addition. -/
theorem translateMemory_add (delta : ℤ) {g : P.Group} (a b : P.Memory g) :
    translateMemory delta (a + b) = translateMemory delta a + translateMemory delta b := by
  unfold translateMemory
  rw [Multiset.map_add]

/-- Translation of a finset map. -/
theorem translateMemory_map (delta : ℤ) {g : P.Group} {α : Type*}
    (s : Finset α) (f : α → P.Particle g) :
    translateMemory delta (s.val.map f) = s.val.map (fun x => translateParticle delta (f x)) := by
  simp only [translateMemory, Multiset.map_map, Function.comp_def]

/-- The two cover conditions across one edge coincide. -/
theorem edge_cover_iff_aux {n : ℕ} (i : Fin n) (birth stop : Fin (n + 1)) :
    (birth ≤ i.castSucc ∧ i.castSucc < stop) ↔
      (birth < i.succ ∧ i.succ ≤ stop) := by
  simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

/-- Source labels cover exactly the active visit at `castSucc`. -/
theorem source_active_iff (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val) :
    (∃ j : Fin (J + F.ell), Q.source i g.val j = p) ↔
      i.castSucc ∈ Q.activeVisits g p := by
  simp only [activeVisits, ResiduePath.source, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(Q.sourcePerm i g.val) j, hj⟩
  · rintro ⟨j₀, hj₀⟩
    refine ⟨(Q.sourcePerm i g.val).symm j₀, ?_⟩
    have he : (Q.sourcePerm i g.val) ((Q.sourcePerm i g.val).symm j₀) = j₀ :=
      Equiv.apply_symm_apply _ _
    simp only [PrimeGroups.act] at hj₀ ⊢
    rw [he]
    exact hj₀

/-- Target labels cover exactly the active visit at `succ`. -/
theorem target_active_iff (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val) :
    (∃ j : Fin (J + F.ell), Q.target i g.val j = p) ↔
      i.succ ∈ Q.activeVisits g p := by
  simp only [activeVisits, ResiduePath.target, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(Q.targetPerm i g.val) j, hj⟩
  · rintro ⟨j₀, hj₀⟩
    refine ⟨(Q.targetPerm i g.val).symm j₀, ?_⟩
    have he : (Q.targetPerm i g.val) ((Q.targetPerm i g.val).symm j₀) = j₀ :=
      Equiv.apply_symm_apply _ _
    simp only [PrimeGroups.act] at hj₀ ⊢
    rw [he]
    exact hj₀

/-- Birth bound below `succ` is the same as below-or-equal `castSucc`. -/
theorem birth_lt_succ_iff (i : Fin n) (birth : Fin (n + 1)) :
    birth < i.succ ↔ birth ≤ i.castSucc := by
  rw [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  omega

/-- `castSucc` strictly below `stop` is the same as `succ` below-or-equal `stop`. -/
theorem castSucc_lt_stop_iff (i : Fin n) (stop : Fin (n + 1)) :
    i.castSucc < stop ↔ i.succ ≤ stop := by
  rw [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  omega

/-- The two cover conditions across one edge coincide. -/
theorem edge_cover_iff (i : Fin n) (birth stop : Fin (n + 1)) :
    (birth ≤ i.castSucc ∧ i.castSucc < stop) ↔
      (birth < i.succ ∧ i.succ ≤ stop) :=
  edge_cover_iff_aux i birth stop

/-- When neither endpoint is active, pending before/after coincide. -/
theorem pending_edge_iff_inactive (S : LifespanAssignment P n) (i : Fin n)
    (g : P.BigGroup) (p : P.Prime g.val)
    (h0 : i.castSucc ∉ Q.activeVisits g p) (h1 : i.succ ∉ Q.activeVisits g p) :
    Q.pendingAfter g p (S g p) i.castSucc ↔
      Q.pendingBefore g p (S g p) i.succ := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [pendingAfter, pendingBefore]
  · simp only [pendingAfter, pendingBefore, h0, h1, not_false_eq_true,
      and_true]
    exact edge_cover_iff_aux i birth stop

/-- Active at `castSucc` forbids pending-after there. -/
theorem not_pendingAfter_of_active (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val)
    (span : PrimeSpan n) (h : i.castSucc ∈ Q.activeVisits g p) :
    ¬ Q.pendingAfter g p span i.castSucc := by
  rcases span with _ | ⟨birth, stop⟩
  · exact not_false
  · simp only [pendingAfter]
    rintro ⟨_, _, hnot⟩
    exact hnot h

/-- Active at `succ` forbids pending-before there. -/
theorem not_pendingBefore_of_active (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val)
    (span : PrimeSpan n) (h : i.succ ∈ Q.activeVisits g p) :
    ¬ Q.pendingBefore g p span i.succ := by
  rcases span with _ | ⟨birth, stop⟩
  · exact not_false
  · simp only [pendingBefore]
    rintro ⟨_, _, hnot⟩
    exact hnot h

/-- Pending-after implies inactive at that visit. -/
theorem pendingAfter_not_active (S : LifespanAssignment P n) (i : Fin (n + 1))
    (g : P.BigGroup) (p : P.Prime g.val)
    (h : Q.pendingAfter g p (S g p) i) : i ∉ Q.activeVisits g p := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at h
    simp only [pendingAfter] at h
  · rw [he] at h
    simp only [pendingAfter] at h
    exact h.2.2

/-- Pending-before implies inactive at that visit. -/
theorem pendingBefore_not_active (S : LifespanAssignment P n) (i : Fin (n + 1))
    (g : P.BigGroup) (p : P.Prime g.val)
    (h : Q.pendingBefore g p (S g p) i) : i ∉ Q.activeVisits g p := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at h
    simp only [pendingBefore] at h
  · rw [he] at h
    simp only [pendingBefore] at h
    exact h.2.2

/-- A prime active at both endpoints occupies one shared canonical slot.
Uses `p ∤ k` to force `p ∣ D`. -/
theorem double_active_shared (S : LifespanAssignment P n)
    (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val)
    (h0 : i.castSucc ∈ Q.activeVisits g p) (h1 : i.succ ∈ Q.activeVisits g p) :
    ∃ j : Fin (J + F.ell),
      Q.source i g.val j = p ∧ Q.target i g.val j = p ∧
        (A.pattern (Q.pattern i)).shared g.val j := by
  -- unique source/target witnesses
  obtain ⟨js, hjs⟩ := (Q.source_active_iff i g p).mpr h0
  obtain ⟨jt, hjt⟩ := (Q.target_active_iff i g p).mpr h1
  -- span must be `some`, since `none` forces empty active visits
  have hSome : ∃ birth stop : Fin (n + 1), S g p = some (birth, stop) := by
    rcases he : S g p with _ | ⟨birth, stop⟩
    · exfalso
      have hAV := hS g p
      rw [he] at hAV
      simp only [spanValid] at hAV
      rw [hAV] at h0
      exact Finset.notMem_empty _ h0
    · exact ⟨_, _, rfl⟩
  obtain ⟨birth, stop, heSpan⟩ := hSome
  have hSpan := hS g p
  rw [heSpan] at hSpan
  obtain ⟨hle, _, hbound, hstop, hhit⟩ := hSpan
  have h0hit : ((Q.offset i.castSucc - Q.offset birth : ℤ) : ZMod p.val) = 0 :=
    hhit _ h0
  have h1hit : ((Q.offset i.succ - Q.offset birth : ℤ) : ZMod p.val) = 0 :=
    hhit _ h1
  have hOff : Q.offset i.succ = Q.offset i.castSucc + Q.step i :=
    residuePath_offset_succ Q i
  have hStepZero : ((Q.step i : ℤ) : ZMod p.val) = 0 := by
    have he : (Q.offset i.succ - Q.offset birth : ℤ) =
        (Q.offset i.castSucc - Q.offset birth : ℤ) + Q.step i := by
      rw [hOff]; ring
    have hcast : ((Q.offset i.succ - Q.offset birth : ℤ) : ZMod p.val) =
        ((Q.offset i.castSucc - Q.offset birth : ℤ) : ZMod p.val) +
          ((Q.step i : ℤ) : ZMod p.val) := by
      rw [he, Int.cast_add]
    rw [h0hit, h1hit] at hcast
    simpa using hcast.symm
  have hDvdStep : (p.val : ℤ) ∣ Q.step i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hStepZero
  -- unfold the step into `± k * D`
  set ν := A.pattern (Q.pattern i) with hν
  set Dnat := ν.D (Q.source i) (Q.free i) with hD
  have hStepEq : Q.step i =
      if edgeForward i then A.k * (Dnat : ℤ) else -(A.k * (Dnat : ℤ)) := by
    simp only [ResiduePath.step, edgeDelta, hν, hD]
  have hDvdKD : (p.val : ℤ) ∣ A.k * (Dnat : ℤ) := by
    rw [hStepEq] at hDvdStep
    by_cases hf : edgeForward i = true
    · simp only [hf] at hDvdStep
      exact hDvdStep
    · simp only [hf] at hDvdStep
      exact dvd_neg.mp hDvdStep
  have hPrimeNat : Nat.Prime p.val := P.prime g.val p.val p.property
  have hPrimeInt : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp hPrimeNat
  have hOr := (Prime.dvd_mul hPrimeInt).mp hDvdKD
  have hDvdDInt : (p.val : ℤ) ∣ (Dnat : ℤ) := by
    rcases hOr with h | h
    · exfalso
      exact hk g p h
    · exact h
  have hDvdD : p.val ∣ Dnat := (Int.natCast_dvd_natCast).mp hDvdDInt
  -- shared slot via physical compatibility
  have hSrcInj : ∀ gg : P.Group, Function.Injective (Q.source i gg) :=
    fun gg => Q.source_injective hq i gg
  have hCompat := (hq.2 i).1
  have hBan := (hq.2 i).2
  have heVal : (Q.source i g.val js).val = p.val := congrArg Subtype.val hjs
  have hDvdSrc : (Q.source i g.val js).val ∣ ν.D (Q.source i) (Q.free i) := by
    rw [heVal]
    exact hDvdD
  have hSharedS : ν.shared g.val js :=
    (source_label_dvd_D_iff ν (Q.source i) (Q.target i) (Q.free i)
      hSrcInj hBan g.val js).mp hDvdSrc
  have hEqS : Q.source i g.val js = Q.target i g.val js :=
    hCompat g.val js hSharedS
  have hTgtJs' : Q.target i g.val js = p := by rw [← hEqS, hjs]
  exact ⟨js, hjs, hTgtJs', hSharedS⟩

end ResiduePath

theorem SpanEdgeMemoryTask_proof : SpanEdgeMemoryTask := by
  intro F P J m n A Q S hValid hLife hk i g
  -- abbreviations
  set i0 : Fin (n + 1) := i.castSucc with hi0
  set i1 : Fin (n + 1) := i.succ with hi1
  set off0 : ℤ := Q.offset i0 with hoff0
  set off1 : ℤ := Q.offset i1 with hoff1
  set delta : ℤ := Q.step i with hdelta
  have hOff : off1 = off0 + delta := residuePath_offset_succ Q i
  have hSrcInj : Function.Injective (Q.source i g.val) :=
    Q.source_injective hValid i g.val
  have hTgtInj : Function.Injective (Q.target i g.val) :=
    Q.target_injective hValid i g.val
  have hCompat : (A.pattern (Q.pattern i)).compatible (Q.source i) (Q.target i) :=
    (hValid.2 i).1
  have hBan : (A.pattern (Q.pattern i)).ban (Q.source i) (Q.target i) (Q.free i) :=
    (hValid.2 i).2
  -- memories and slots
  set memAfter : P.Memory g.val := Q.memoryAfter S i0 g with hmemAfter
  set memBeforeNext : P.Memory g.val := Q.memoryBefore S i1 g with hmemBefore
  set store : Finset (Fin (J + F.ell)) := Q.storeSlots S i g with hstore
  set prom : Finset (Fin (J + F.ell)) := Q.promotionSlots S i g with hprom
  set Pafter : Finset (P.Prime g.val) := Q.pendingAfterPrimes S i0 g with hPafter
  set Pbefore : Finset (P.Prime g.val) := Q.pendingBeforePrimes S i1 g with hPbefore
  -- Nodup of pending primes
  have hAfterNodup : (pendingPrimes memAfter).Nodup := by
    rw [hmemAfter, Q.pendingPrimes_memoryAfter]
    exact Finset.nodup _
  have hPrimeInj : Function.Injective
      (fun k : Fin memAfter.card => (memoryEntry memAfter k).1) :=
    memoryEntry_prime_injective memAfter hAfterNodup
  -- embeddings for image finsets
  set srcEmb : Fin (J + F.ell) ↪ P.Prime g.val := ⟨Q.source i g.val, hSrcInj⟩ with hsrcEmb
  set tgtEmb : Fin (J + F.ell) ↪ P.Prime g.val := ⟨Q.target i g.val, hTgtInj⟩ with htgtEmb
  set StoreVals : Finset (P.Prime g.val) := store.map srcEmb with hStoreVals
  set PromVals : Finset (P.Prime g.val) := prom.map tgtEmb with hPromVals
  -- particle maps
  set f0 : P.Prime g.val → P.Particle g.val :=
    fun p => (⟨p, ((off0 - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) with hf0
  set f1 : P.Prime g.val → P.Particle g.val :=
    fun p => (⟨p, ((off1 - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) with hf1
  have hmemAfterEq : memAfter = Pafter.val.map f0 := Q.memoryAfter_eq_map S i0 g
  have hmemBeforeEq : memBeforeNext = Pbefore.val.map f1 := Q.memoryBefore_eq_map S i1 g
  -- retrieved indices
  set TR : TransferChoice (Q.stateAfter S (fun _ _ => 0) i0) :=
    Q.reconstructedTransferChoice S (fun _ _ => 0) i with hTR
  have hRdef : retrievedIndices TR g = Finset.univ.image (Q.promotionIndex S i g) := rfl
  -- promotion prime membership
  have hPromMem : ∀ j : {j : Fin (J + F.ell) // j ∈ prom},
      Q.target i g.val j.val ∈ pendingPrimes memAfter :=
    fun j => Q.promotion_prime_mem S i g j
  -- Step 1: PromVals ⊆ Pafter, StoreVals ⊆ Pbefore
  have hPromSub : PromVals ⊆ Pafter := by
    intro p hp
    obtain ⟨j, hjProm, heq⟩ := Finset.mem_map.mp hp
    have hTgtMem : Q.target i g.val j ∈ Pafter :=
      (Finset.mem_filter.mp hjProm).2.2
    -- heq : tgtEmb j = p, i.e. target j = p
    have heq' : Q.target i g.val j = p := heq
    rw [← heq']
    exact hTgtMem
  have hStoreSub : StoreVals ⊆ Pbefore := by
    intro p hp
    obtain ⟨j, hjStore, heq⟩ := Finset.mem_map.mp hp
    have hPend : Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i1 :=
      (Finset.mem_filter.mp hjStore).2.2
    have hMem : Q.source i g.val j ∈ Pbefore := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hPend⟩
    have heq' : Q.source i g.val j = p := heq
    rw [← heq']
    exact hMem
  -- Step 2: promotion/store values are exactly single-active pending primes
  -- If `p ∈ Pafter` and active next, then its target slot is unshared, hence in `prom`.
  have hPromOfActive : ∀ p : P.Prime g.val,
      p ∈ Pafter → i1 ∈ Q.activeVisits g p → p ∈ PromVals := by
    intro p hPafterMem hActive
    obtain ⟨j, hjt⟩ := (Q.target_active_iff i g p).mpr hActive
    have hTgtMem : Q.target i g.val j ∈ Pafter := hjt ▸ hPafterMem
    -- unshared: shared would force source active, contradicting `p ∈ Pafter`
    have hNotShared : ¬ (A.pattern (Q.pattern i)).shared g.val j := by
      intro hSh
      have hEq : Q.source i g.val j = Q.target i g.val j :=
        hCompat g.val j hSh
      rw [hjt] at hEq
      have hSrcActive : i0 ∈ Q.activeVisits g p := by
        rw [← hEq]
        exact Q.source_activeVisit i g j
      have hNot : i0 ∉ Q.activeVisits g p :=
        Q.pendingAfter_not_active S i0 g p (Finset.mem_filter.mp hPafterMem).2
      exact hNot hSrcActive
    have hjProm : j ∈ prom := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hNotShared, hTgtMem⟩
    apply Finset.mem_map.mpr
    exact ⟨j, hjProm, hjt⟩
  -- If `p ∈ Pbefore` and active before, then its source slot is unshared, hence in `store`.
  have hStoreOfActive : ∀ p : P.Prime g.val,
      p ∈ Pbefore → i0 ∈ Q.activeVisits g p → p ∈ StoreVals := by
    intro p hPbeforeMem hActive
    obtain ⟨j, hjs⟩ := (Q.source_active_iff i g p).mpr hActive
    have hPend : Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i1 := by
      rw [hjs]
      exact (Finset.mem_filter.mp hPbeforeMem).2
    have hNotShared : ¬ (A.pattern (Q.pattern i)).shared g.val j := by
      intro hSh
      have hEq : Q.source i g.val j = Q.target i g.val j :=
        hCompat g.val j hSh
      rw [hjs] at hEq
      have hTgtActive : i1 ∈ Q.activeVisits g p := by
        rw [hEq]
        exact Q.target_activeVisit i g j
      have hNot : i1 ∉ Q.activeVisits g p :=
        Q.pendingBefore_not_active S i1 g p (Finset.mem_filter.mp hPbeforeMem).2
      exact hNot hTgtActive
    have hjStore : j ∈ store := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hNotShared, hPend⟩
    apply Finset.mem_map.mpr
    exact ⟨j, hjStore, hjs⟩
  -- Step 3: characterizations via active visits
  have hPromIff : ∀ p : P.Prime g.val,
      p ∈ PromVals ↔ (p ∈ Pafter ∧ i1 ∈ Q.activeVisits g p) := by
    intro p
    constructor
    · intro hp
      obtain ⟨j, hjProm, heq⟩ := Finset.mem_map.mp hp
      have hTgtEq : Q.target i g.val j = p := heq
      have hPafterMem : Q.target i g.val j ∈ Pafter :=
        (Finset.mem_filter.mp hjProm).2.2
      have hP : p ∈ Pafter := hTgtEq ▸ hPafterMem
      have hAct : i1 ∈ Q.activeVisits g p := hTgtEq ▸ Q.target_activeVisit i g j
      exact ⟨hP, hAct⟩
    · rintro ⟨hP, hAct⟩
      exact hPromOfActive p hP hAct
  have hStoreIff : ∀ p : P.Prime g.val,
      p ∈ StoreVals ↔ (p ∈ Pbefore ∧ i0 ∈ Q.activeVisits g p) := by
    intro p
    constructor
    · intro hp
      obtain ⟨j, hjStore, heq⟩ := Finset.mem_map.mp hp
      have hSrcEq : Q.source i g.val j = p := heq
      have hPend : Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i1 :=
        (Finset.mem_filter.mp hjStore).2.2
      have hP : p ∈ Pbefore := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hSrcEq ▸ hPend⟩
      have hAct : i0 ∈ Q.activeVisits g p := hSrcEq ▸ Q.source_activeVisit i g j
      exact ⟨hP, hAct⟩
    · rintro ⟨hP, hAct⟩
      exact hStoreOfActive p hP hAct
  -- Step 4: pending-before splits into survivors plus stores
  have hPbeforeEq : Pbefore = (Pafter \ PromVals) ∪ StoreVals := by
    ext p
    constructor
    · intro hPmem
      have hPendBefore := (Finset.mem_filter.mp hPmem).2
      have hNot1 : i1 ∉ Q.activeVisits g p :=
        Q.pendingBefore_not_active S i1 g p hPendBefore
      by_cases h0 : i0 ∈ Q.activeVisits g p
      · -- active before: a store
        have hStoreMem := hStoreOfActive p hPmem h0
        exact Finset.mem_union.mpr (Or.inr hStoreMem)
      · -- inactive both: a survivor
        have hPendAfter : Q.pendingAfter g p (S g p) i0 :=
          (Q.pending_edge_iff_inactive S i g p h0 hNot1).mpr hPendBefore
        have hPafterMem : p ∈ Pafter := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hPendAfter⟩
        have hNotProm : p ∉ PromVals := by
          intro hProm
          obtain ⟨_, hAct⟩ := (hPromIff p).mp hProm
          exact hNot1 hAct
        have hSurv : p ∈ Pafter \ PromVals :=
          Finset.mem_sdiff.mpr ⟨hPafterMem, hNotProm⟩
        exact Finset.mem_union.mpr (Or.inl hSurv)
    · intro hMem
      rcases Finset.mem_union.mp hMem with hSurv | hStore
      · -- survivor: pending-after + inactive both gives pending-before
        have hPafterMem := (Finset.mem_sdiff.mp hSurv).1
        have hNotProm := (Finset.mem_sdiff.mp hSurv).2
        have hPendAfter := (Finset.mem_filter.mp hPafterMem).2
        have hNot0 : i0 ∉ Q.activeVisits g p :=
          Q.pendingAfter_not_active S i0 g p hPendAfter
        -- must be inactive next, else promotion
        have hNot1 : i1 ∉ Q.activeVisits g p := by
          by_contra hAct
          exact hNotProm (hPromOfActive p hPafterMem hAct)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Q.pending_edge_iff_inactive S i g p hNot0 hNot1).mp hPendAfter⟩
      · exact hStoreSub hStore
  have hDisj : Disjoint (Pafter \ PromVals) StoreVals := by
    apply Finset.disjoint_left.mpr
    intro p hSurv hStore
    have hPafterMem := (Finset.mem_sdiff.mp hSurv).1
    have hPendAfter := (Finset.mem_filter.mp hPafterMem).2
    have hNot0 : i0 ∉ Q.activeVisits g p :=
      Q.pendingAfter_not_active S i0 g p hPendAfter
    obtain ⟨_, hAct⟩ := (hStoreIff p).mp hStore
    exact hNot0 hAct
  -- Step 5: retrieved indices are exactly the promotion-prime indices
  have hRetFilter : retrievedIndices TR g =
      Finset.univ.filter (fun k : Fin memAfter.card =>
        (memoryEntry memAfter k).1 ∈ PromVals) := by
    ext k
    constructor
    · intro hkMem
      obtain ⟨a, _, haEq⟩ := Finset.mem_image.mp (hRdef ▸ hkMem)
      -- a : {j // j ∈ prom}, promotionIndex a = k
      have hPrimeEq : (memoryEntry memAfter k).1 = Q.target i g.val a.val := by
        rw [← haEq]
        exact Q.promotionIndex_spec S i g a
      have hProm : Q.target i g.val a.val ∈ PromVals := by
        apply Finset.mem_map.mpr
        exact ⟨a.val, a.property, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hPrimeEq ▸ hProm⟩
    · intro hkMem
      have hkPrime : (memoryEntry memAfter k).1 ∈ PromVals :=
        (Finset.mem_filter.mp hkMem).2
      obtain ⟨j, hjProm, heq⟩ := Finset.mem_map.mp hkPrime
      -- heq : target j = prime k
      have hi : (memoryEntry memAfter k).1 = Q.target i g.val j := heq.symm
      have hmemHp : Q.target i g.val j ∈ pendingPrimes memAfter :=
        Q.promotion_prime_mem S i g ⟨j, hjProm⟩
      have hUniq : Q.promotionIndex S i g ⟨j, hjProm⟩ = k :=
        primeIndex_unique memAfter hAfterNodup _ hmemHp k hi
      apply hRdef ▸ Finset.mem_image.mpr
      exact ⟨⟨j, hjProm⟩, Finset.mem_univ _, hUniq⟩
  -- Step 6: deletion keeps exactly the surviving pending primes (via index-prime bijection)
  -- Every old index particle equals `f0` of its prime.
  have hEntryEq : ∀ k : Fin memAfter.card,
      memoryEntry memAfter k = f0 ((memoryEntry memAfter k).1) := by
    intro k
    have hmem := memoryEntry_mem memAfter k
    obtain ⟨p, hpPafter, heq⟩ := Q.memoryAfter_member_form S i0 g _ hmem
    -- heq : memoryEntry k = ⟨p, ...⟩, which is `f0 p` up to `off0`/`f0` set equations.
    have heqF0 : memoryEntry memAfter k = f0 p := by
      rw [heq]
    have hPrime : p = (memoryEntry memAfter k).1 := by
      rw [heqF0]
    calc memoryEntry memAfter k = f0 p := heqF0
      _ = f0 ((memoryEntry memAfter k).1) := by rw [← hPrime]
  -- Prime projection is a bijection `univ → Pafter`.
  set primeEmb : Fin memAfter.card ↪ P.Prime g.val :=
    ⟨fun k => (memoryEntry memAfter k).1, hPrimeInj⟩ with hprimeEmb
  have hUnivMap : Finset.univ.map primeEmb = Pafter := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, heq⟩
      -- prime k = p, need p ∈ Pafter (since prime k ∈ Pafter via pendingPrimes)
      have hPrimeMem : (memoryEntry memAfter k).1 ∈ Pafter := by
        have hpend : (memoryEntry memAfter k).1 ∈ pendingPrimes memAfter := by
          apply Multiset.mem_map.mpr
          exact ⟨memoryEntry memAfter k, memoryEntry_mem memAfter k, rfl⟩
        rw [Q.pendingPrimes_memoryAfter] at hpend
        exact hpend
      exact heq ▸ hPrimeMem
    · intro hPafterMem
      -- p ∈ Pafter = pendingPrimes, so ∃ k with prime k = p
      have hpend : p ∈ pendingPrimes memAfter := by
        rw [Q.pendingPrimes_memoryAfter]
        exact Finset.mem_val.mpr hPafterMem
      obtain ⟨k, hk⟩ := (pendingPrime_mem_iff memAfter p).mp hpend
      exact ⟨k, hk⟩
  -- Retrieved image is exactly promotion values.
  have hRMap : (retrievedIndices TR g).map primeEmb = PromVals := by
    ext p
    constructor
    · intro hp
      obtain ⟨k, hkR, heq⟩ := Finset.mem_map.mp hp
      -- k ∈ R, prime k = p, need p ∈ PromVals (since k ∈ R → prime k ∈ PromVals via hRetFilter)
      have hPrimeProm : (memoryEntry memAfter k).1 ∈ PromVals := by
        have hkMem : k ∈ Finset.univ.filter
            (fun k : Fin memAfter.card => (memoryEntry memAfter k).1 ∈ PromVals) := by
          rw [← hRetFilter]
          exact hkR
        exact (Finset.mem_filter.mp hkMem).2
      exact heq ▸ hPrimeProm
    · intro hPromMem
      have hPromMem' : p ∈ prom.map tgtEmb := hPromVals ▸ hPromMem
      obtain ⟨j, hjProm, heqTgt⟩ := Finset.mem_map.mp hPromMem'
      -- j ∈ prom, target j = p, need k ∈ R with prime k = p
      -- Use promotionIndex for j: k = promotionIndex ⟨j, hjProm⟩ ∈ R with prime = target j = p.
      apply Finset.mem_map.mpr
      refine ⟨Q.promotionIndex S i g ⟨j, hjProm⟩, ?_, ?_⟩
      · -- promotionIndex ∈ R via image
        apply hRdef ▸ Finset.mem_image.mpr
        exact ⟨⟨j, hjProm⟩, Finset.mem_univ _, rfl⟩
      · -- prime of promotionIndex = target j = p
        have hSpec := Q.promotionIndex_spec S i g ⟨j, hjProm⟩
        have heqTgt' : Q.target i g.val j = p := heqTgt
        have hEq : (memoryEntry memAfter (Q.promotionIndex S i g ⟨j, hjProm⟩)).1 = p :=
          hSpec.trans heqTgt'
        exact hEq
  -- Survivors as a mapped image.
  have hMapSdiff : ((Finset.univ \ retrievedIndices TR g).map primeEmb) =
      ((Finset.univ.map primeEmb) \ ((retrievedIndices TR g).map primeEmb)) :=
    Finset.map_sdiff _ _
  have hSurvMap : (Finset.univ \ retrievedIndices TR g).map primeEmb =
      Pafter \ PromVals := by
    rw [hMapSdiff, hUnivMap, hRMap]
  -- Deletion in terms of surviving primes.
  have hEqMap : deleteMemoryIndices memAfter (retrievedIndices TR g) =
      ((Finset.univ \ retrievedIndices TR g).val.map (memoryEntry memAfter)) :=
    deleteMemoryIndices_eq_map _ _
  have hDeleteEq : deleteMemoryIndices memAfter (retrievedIndices TR g) =
      (Pafter \ PromVals).val.map f0 := by
    rw [hEqMap]
    -- `(univ \ R).val.map memoryEntry = ((univ \ R).map primeEmb).val.map f0`
    have hMapEntry : ((Finset.univ \ retrievedIndices TR g).val.map (memoryEntry memAfter)) =
        (((Finset.univ \ retrievedIndices TR g).map primeEmb).val.map f0) := by
      have hmv : ((((Finset.univ \ retrievedIndices TR g).map primeEmb).val)) =
          (((Finset.univ \ retrievedIndices TR g).val.map ⇑primeEmb)) :=
        Finset.map_val _ _
      have hmm : ((((Finset.univ \ retrievedIndices TR g).val.map ⇑primeEmb).map f0)) =
          (((Finset.univ \ retrievedIndices TR g).val.map (f0 ∘ ⇑primeEmb))) :=
        Multiset.map_map _ _ _
      rw [hmv, hmm]
      apply Multiset.map_congr rfl
      intro k _
      exact hEntryEq k
    rw [hMapEntry, hSurvMap]
  -- Translation of survivors: `f0 ↦ f1` via `delta`.
  have hTransSurv : translateMemory delta ((Pafter \ PromVals).val.map f0) =
      (Pafter \ PromVals).val.map f1 := by
    rw [translateMemory_map]
    apply Multiset.map_congr rfl
    intro p _
    have hZ : (((off0 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val) + ((delta : ℤ):ZMod p.val) =
        (((off1 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val) := by
      have e1 : off1 - Q.spanAnchor (S g p) = (off0 - Q.spanAnchor (S g p)) + delta := by
        linear_combination hOff
      rw [e1, Int.cast_add]
    show translateParticle delta (f0 p) = f1 p
    have e0 : f0 p = (⟨p, (((off0 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val)⟩ :
        P.Particle g.val) := rfl
    have e1' : f1 p = (⟨p, (((off1 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val)⟩ :
        P.Particle g.val) := rfl
    have et : translateParticle delta
        (⟨p, (((off0 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val)⟩ : P.Particle g.val) =
        (⟨p, (((off0 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val) + ((delta : ℤ):ZMod p.val)⟩ :
          P.Particle g.val) := rfl
    rw [e0, e1', et]
    exact congrArg (fun r : ZMod p.val => (⟨p, r⟩ : P.Particle g.val)) hZ
  -- Stored slots translate to `f1` of their source primes (source visit is a hit).
  have hStoreResidue : ∀ j : Fin (J + F.ell),
      ((((off0 - Q.spanAnchor (S g (Q.source i g.val j)) : ℤ)) :
        ZMod (Q.source i g.val j).val)) = 0 :=
    fun j => Q.span_active_hit S hLife i0 g _ (Q.source_activeVisit i g j)
  have hStorePt : ∀ j ∈ store,
      translateParticle delta (⟨Q.source i g.val j, 0⟩ : P.Particle g.val) =
        f1 (Q.source i g.val j) := by
    intro j _
    have hHit := hStoreResidue j
    have hZj : (0 : ZMod (Q.source i g.val j).val) + ((delta : ℤ):ZMod _) =
        (((off1 - Q.spanAnchor (S g (Q.source i g.val j)) : ℤ)) :
          ZMod (Q.source i g.val j).val) := by
      rw [← hHit, ← Int.cast_add]
      congr 1
      linear_combination -hOff
    have e1' : f1 (Q.source i g.val j) =
        (⟨Q.source i g.val j,
          (((off1 - Q.spanAnchor (S g (Q.source i g.val j)) : ℤ)) :
            ZMod (Q.source i g.val j).val)⟩ : P.Particle g.val) := rfl
    have et : translateParticle delta
        (⟨Q.source i g.val j, 0⟩ : P.Particle g.val) =
        (⟨Q.source i g.val j, (0 : ZMod (Q.source i g.val j).val) + ((delta : ℤ):ZMod _)⟩ :
          P.Particle g.val) := rfl
    rw [et, e1']
    exact congrArg (fun r : ZMod (Q.source i g.val j).val =>
      (⟨Q.source i g.val j, r⟩ : P.Particle g.val)) hZj
  have hStoreTrans : translateMemory delta (storedMemory (Q.source i g.val) store) =
      StoreVals.val.map f1 := by
    rw [storedMemory_eq_map, translateMemory_map]
    have hSV : StoreVals.val = store.val.map ⇑srcEmb := Finset.map_val _ _
    have hmmS : ((store.val.map ⇑srcEmb).map f1) =
        (store.val.map (f1 ∘ ⇑srcEmb)) :=
      Multiset.map_map _ _ _
    rw [hStoreVals] at hSV
    rw [hSV, hmmS]
    apply Multiset.map_congr rfl
    intro j hj
    exact hStorePt j (Finset.mem_val.mp hj)
  -- Finset union as multiset sum.
  have huVal : (Pafter \ PromVals).val + StoreVals.val = Pbefore.val := by
    rw [hPbeforeEq, Finset.union_val]
    apply Multiset.add_eq_union_iff_disjoint.mpr
    apply Multiset.disjoint_left.mpr
    intro p hp ht
    exact Finset.disjoint_left.mp hDisj hp ht
  rw [hmemBeforeEq, translateMemory_add, hDeleteEq, hTransSurv, hStoreTrans,
    ← Multiset.map_add, huVal]


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.ActualStructures
section
/-! Instantiate the accepted anchor and inverse edge-memory proofs. -/

noncomputable section
namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem historyStructureProofsOfTasks (hBirth : SpanBirthTask)
    (hClass : LifespanClassificationTask) (hReconstruct : HistoryReconstructionTask) :
    HistoryStructureProofs :=
  ⟨SpanEdgeMemoryTask_proof, hBirth, hClass, HistoryAnchorTask_proof, hReconstruct⟩

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

theorem reconstructedHistory_valid_of_lifespans (S : LifespanAssignment P n)
    (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (hy : Q.SmallCompatible y) :
    (Q.reconstructedHistory S hS y).Valid :=
  Q.reconstructedHistory_valid SpanEdgeMemoryTask_proof S hq hS hk y hy


end ResiduePath


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.HistoryDamping
section
/-! The inserted memory damping parameter cancels over every valid history. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def pendingZeroCount {M : ℕ} (s : P.MemoryState M) : ℕ :=
  ∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card

theorem rawEdgeWeight_rho_factor (A : Model F P J m) (n : ℕ) (rho : ℝ)
    (ν : Pattern P J F.ell m) (u : P.Aux J) (s t : P.MemoryState (J + F.ell))
    (c : TransferChoice s) :
    rawEdgeWeight A n rho ν u s t c =
      rho ^ (pendingZeroCount s + pendingZeroCount t) * rawEdgeWeight A n 1 ν u s t c := by
  simp only [rawEdgeWeight, pendingZeroCount, one_pow, mul_one]
  ring

theorem edgeChoiceCoefficient_rho_factor (A : Model F P J m) (n : ℕ)
    (rho theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    edgeChoiceCoefficient A n rho theta i s t c =
      (rho ^ (pendingZeroCount s + pendingZeroCount t) : ℝ) *
        edgeChoiceCoefficient A n 1 theta i s t c := by
  dsimp only [edgeChoiceCoefficient]
  have he := rawEdgeWeight_rho_factor A n rho (A.pattern c.2.2.1) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2
  rw [he]
  simp only [pendingZeroCount, permuteActive, Complex.ofReal_mul]
  ring

/-- The two empty boundary coordinates supply the missing endpoint factors. -/
theorem interleaved_product {R : Type*} [CommMonoid R] (n : ℕ)
    (u v g : Fin (n + 1) → R) (e : Fin n → R) (hu : u 0 = 1) (hv : v (Fin.last n) = 1) :
    (∏ i, g i) * (∏ i : Fin n, v i.castSucc * e i * u i.succ) =
      (∏ i, u i * g i * v i) * (∏ i, e i) := by
  have hU : (∏ i, u i) = ∏ i : Fin n, u i.succ := by
    rw [Fin.prod_univ_succ, hu, one_mul]
  have hV : (∏ i, v i) = ∏ i : Fin n, v i.castSucc := by
    rw [Fin.prod_univ_castSucc, hv, mul_one]
  simp only [Finset.prod_mul_distrib]
  rw [hU, hV]
  ac_rfl

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem weight_rho_independent (rho theta : ℝ) (hρ : rho ≠ 0) (hH : H.Valid) :
    H.Weight rho theta = H.Weight 1 theta := by
  let u (i : Fin (n + 1)) : ℂ := (rho ^ pendingZeroCount (H.before i) : ℝ)
  let v (i : Fin (n + 1)) : ℂ := (rho ^ pendingZeroCount (H.after i) : ℝ)
  let g (i : Fin (n + 1)) : ℂ := (ghostChoiceWeight F n rho i (H.ghost i) : ℝ)
  let e (i : Fin n) : ℂ := (edgeSymmetryFactor P (J + F.ell) : ℂ) *
    edgeChoiceCoefficient A n 1 theta i (H.after i.castSucc) (H.before i.succ) (H.edge i)
  have hU : u 0 = 1 := by
    simp [u, pendingZeroCount, zeroMemoryIndices_card, hH.1]
  have hV : v (Fin.last n) = 1 := by
    simp [v, pendingZeroCount, zeroMemoryIndices_card, hH.2.1]
  have hG (i : Fin (n + 1)) : u i * g i * v i = (ghostChoiceWeight F n 1 i (H.ghost i) : ℝ) := by
    have he := ghostChoiceWeight_rho_cancel F n rho hρ i (H.ghost i) (hH.2.2.1 i).2.2
    dsimp only [u, v, g, pendingZeroCount]
    exact_mod_cast he
  have hE (i : Fin n) :
      (edgeSymmetryFactor P (J + F.ell) : ℂ) *
        edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i) =
      v i.castSucc * e i * u i.succ := by
    rw [edgeChoiceCoefficient_rho_factor]
    dsimp only [u, v, e]
    simp only [pow_add, Complex.ofReal_mul]
    ring
  unfold Weight
  simp_rw [hE]
  rw [mul_assoc, interleaved_product n u v g e hU hV]
  simp_rw [hG]
  dsimp only [e]
  rw [mul_assoc]

end MemoryHistory

theorem distinctMemoryExpression_rho_independent (A : Model F P J m) (n : ℕ)
    (rho theta : ℝ) (hρ : rho ≠ 0) :
    distinctMemoryExpression A n rho theta = distinctMemoryExpression A n 1 theta := by
  apply tsum_congr
  intro H
  by_cases hh : H.Valid ∧ H.DistinctBirths
  · simp only [distinctMemoryExpression, ite_eq_left hh]
    exact H.weight_rho_independent rho theta hρ hh.1
  · simp only [ite_eq_right hh]


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.ComplexAssembly
section
/-! Exact complex history coefficients retain every signed factor and phase. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

theorem ghostFactorial_cast (S : LifespanAssignment P n) :
    (Q.ghostFactorial S : ℂ) =
      ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        (Q.ghostBirthPrimes S i g).card.factorial : ℕ) : ℂ) := by
  simp [ghostFactorial]

theorem reconstructed_weight_factorial (hGhost : SpanGhostWeightTask)
    (hMark : SpanMarkWeightTask) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) (hy : Q.SmallCompatible y)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    (Q.reconstructedHistory S hS y).Weight rho theta * (Q.ghostFactorial S : ℂ) =
      ((Fintype.card P.SmallResidues : ℝ)⁻¹ * P.markMass (J + F.ell) *
          (∏ i : Fin n, Q.smallEdgeDamping y i) *
          (∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p)) : ℝ) *
        ∏ i : Fin n, Q.edgeCoefficient theta i := by
  have hv := Q.reconstructedHistory_valid_of_lifespans S hQ hS hk y hy
  rw [(Q.reconstructedHistory S hS y).weight_rho_independent rho theta hrho hv,
    Q.reconstructed_weight_split S hS y 1 theta]
  have he : (Q.reconstructedScalarWeight S hS y 1 : ℂ) *
      (∏ i : Fin n, Q.edgeOscillation theta i) * (Q.ghostFactorial S : ℂ) =
      (Q.reconstructedScalarWeight S hS y 1 * Q.ghostFactorial S : ℝ) *
        ∏ i : Fin n, Q.edgeOscillation theta i := by
    simp only [Complex.ofReal_mul]
    ac_rfl
  rw [he, Q.reconstructedScalarWeight_factorial hGhost hMark S hQ hS hk hV y hy]
  simp_rw [Q.edgeCoefficient_split theta]
  simp only [scalarPathPrefactor, Complex.ofReal_mul, Complex.ofReal_prod,
    Finset.prod_mul_distrib]
  ac_rfl


end ResiduePath
end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.LifespanAlgebra
section
/-! Polynomial identities underlying the one-prime lifespan expansion. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2

lemma prefix_ghost_ordered {ι R : Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (1 - f i)) =
      1 - ∑ j ∈ s, f j * ∏ i ∈ s.filter (fun i => j < i), (1 - f i) := by
  classical
  exact Finset.prod_one_sub_ordered (ι := OrderDual ι) s f

theorem prefix_ghost {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    (∏ i ∈ Finset.range n, (1 - f i)) =
      1 - ∑ j ∈ Finset.range n, f j * ∏ i ∈ (Finset.range n).filter (fun i => j < i), (1 - f i) :=
  prefix_ghost_ordered (Finset.range n) f

theorem suffix_ghost {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    (∏ i ∈ Finset.range n, (1 - f i)) =
      1 - ∑ j ∈ Finset.range n, f j * ∏ i ∈ (Finset.range n).filter (fun i => i < j), (1 - f i) :=
  Finset.prod_one_sub_ordered (Finset.range n) f

/-- Group all terms of degree at least two by their first and last indices. -/
theorem orphan_polynomial_ordered {ι R : Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (1 - f i)) =
      1 - (∑ i ∈ s, f i) +
        ∑ j ∈ s, ∑ i ∈ s.filter (fun i => j < i),
          f j * f i * ∏ t ∈ s.filter (fun t => j < t ∧ t < i), (1 - f t) := by
  classical
  have hs (j : ι) :
      (∏ i ∈ s.filter (fun i => j < i), (1 - f i)) =
        1 - ∑ i ∈ s.filter (fun i => j < i),
          f i * ∏ t ∈ s.filter (fun t => j < t ∧ t < i), (1 - f t) := by
    simpa only [Finset.filter_filter] using
      Finset.prod_one_sub_ordered (s.filter (fun i => j < i)) f
  calc
    _ = 1 - ∑ j ∈ s, f j *
        (1 - ∑ i ∈ s.filter (fun i => j < i),
          f i * ∏ t ∈ s.filter (fun t => j < t ∧ t < i), (1 - f t)) := by
      rw [prefix_ghost_ordered]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hs]
    _ = _ := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      ring

theorem orphan_polynomial {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    (∏ i ∈ Finset.range n, (1 - f i)) =
      1 - (∑ i ∈ Finset.range n, f i) +
        ∑ j ∈ Finset.range n, ∑ i ∈ (Finset.range n).filter (fun i => j < i),
          f j * f i * ∏ t ∈ (Finset.range n).filter (fun t => j < t ∧ t < i), (1 - f t) :=
  orphan_polynomial_ordered (Finset.range n) f


end Erdos821.S2

end
end

-- Source module Erdos821.S2.PrimeLifespans
section
/-! The active-prime part of the exact lifespan expansion. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

/-- Independent-residue expectation for one prime and prescribed active visits. -/
def onePrimeExpectation (p n : ℕ) [NeZero p] (eta : Fin n → ℝ)
    (h : Fin n → ZMod p) (active : Finset (Fin n)) : ℝ :=
  (p : ℝ)⁻¹ * ∑ r : ZMod p, ∏ i : Fin n,
    if i ∈ active then (if r + h i = 0 then 1 else 0)
    else 1 - eta i * if r + h i = 0 then 1 else 0

/-- Any active visit pins the residue. Compatibility of all other active
 offsets is retained explicitly. No later hit pays a reciprocal prime. -/
theorem onePrimeExpectation_active (p n : ℕ) [NeZero p] (eta : Fin n → ℝ)
    (h : Fin n → ZMod p) (active : Finset (Fin n)) (a : Fin n) (ha : a ∈ active) :
    onePrimeExpectation p n eta h active = (p : ℝ)⁻¹ *
      (if ∀ i ∈ active, h i = h a then
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ active),
          (1 - eta i * if h i = h a then 1 else 0)
      else 0) := by
  have hh (i : Fin n) : -h a + h i = 0 ↔ h i = h a := by
    constructor
    · intro he
      have he' := congrArg (fun z => h a + z) he
      simpa only [add_assoc, add_neg_cancel_left, add_zero] using he'
    · rintro he
      simp [he]
  unfold onePrimeExpectation
  congr 1
  rw [Finset.sum_eq_single (-h a)]
  · simp only [hh]
    by_cases hc : ∀ i ∈ active, h i = h a
    · rw [ite_eq_left hc]
      calc
        _ = ∏ i : Fin n, if i ∉ active then (1 - eta i * if h i = h a then 1 else 0) else 1 := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ active
          · simp [hi, hc i hi]
          · simp [hi]
        _ = _ := (Finset.prod_filter _ _).symm
    · rw [ite_eq_right hc]
      obtain ⟨i, hi, he⟩ : ∃ i ∈ active, h i ≠ h a := by
        push Not at hc
        exact hc
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [ite_eq_left hi, ite_eq_right he]
  · intro r _ hr
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    have hn : ¬ r + h a = 0 := by
      intro he
      apply hr
      calc
        r = (r + h a) - h a := by abel
        _ = -h a := by rw [he]; simp
    simp only [ite_eq_left ha, ite_eq_right hn]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

/-- Split the unmarked product into a prefix, gaps within the active span,
and a suffix. This is the interval decomposition used by the memory identity. -/
theorem unmarked_product_split {R : Type*} [CommMonoid R] (n : ℕ)
    (f : Fin n → R) (active : Finset (Fin n)) (a z : Fin n)
    (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∏ i ∈ Finset.univ.filter (fun i => i ∉ active), f i) =
      (∏ i ∈ Finset.univ.filter (fun i => i < a), f i) *
      (∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), f i) *
      (∏ i ∈ Finset.univ.filter (fun i => z < i), f i) := by
  simp only [Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have haz := hfirst z hz
  by_cases hi : i ∈ active
  · have hlo := hfirst i hi
    have hhi := hlast i hi
    have hpre : ¬ i < a := not_lt.mpr hlo
    have hpost : ¬ z < i := not_lt.mpr hhi
    simp [hi, hpre, hpost]
  · have hia : i ≠ a := fun he => hi (he.symm ▸ ha)
    have hiz : i ≠ z := fun he => hi (he.symm ▸ hz)
    by_cases hpre : i < a
    · have hmid : ¬ a < i := not_lt.mpr (le_of_lt hpre)
      have hpost : ¬ z < i := not_lt.mpr (le_trans (le_of_lt hpre) haz)
      simp [hi, hpre, hmid, hpost]
    · by_cases hpost : z < i
      · have hmid : ¬ i < z := not_lt.mpr (le_of_lt hpost)
        simp [hi, hpre, hpost, hmid]
      · have hlo : a < i := lt_of_le_of_ne (le_of_not_gt hpre) (Ne.symm hia)
        have hhi : i < z := lt_of_le_of_ne (le_of_not_gt hpost) hiz
        simp [hi, hpre, hpost, hlo, hhi]

/-- Prefix/suffix ghost endpoints are charged only at their own visits.
The middle product records pending hits between the first and last activity. -/
theorem active_lifespan_expansion (n : ℕ) (f : Fin n → ℝ)
    (active : Finset (Fin n)) (a z : Fin n) (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∏ i ∈ Finset.univ.filter (fun i => i ∉ active), (1 - f i)) =
      (1 - ∑ j ∈ Finset.univ.filter (fun j => j < a),
        f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i)) *
      (∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (1 - f i)) *
      (1 - ∑ j ∈ Finset.univ.filter (fun j => z < j),
        f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i)) := by
  rw [unmarked_product_split n (fun i => 1 - f i) active a z ha hz hfirst hlast]
  have hp : (∏ i ∈ Finset.univ.filter (fun i => i < a), (1 - f i)) =
      1 - ∑ j ∈ Finset.univ.filter (fun j => j < a),
        f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i) := by
    simpa only [Finset.filter_filter, and_comm] using
      Erdos821.S2.prefix_ghost_ordered (Finset.univ.filter (fun i => i < a)) f
  have hs : (∏ i ∈ Finset.univ.filter (fun i => z < i), (1 - f i)) =
      1 - ∑ j ∈ Finset.univ.filter (fun j => z < j),
        f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i) := by
    simpa only [Finset.filter_filter] using
      Finset.prod_one_sub_ordered (Finset.univ.filter (fun i => z < i)) f
  rw [hp, hs]


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.LifespanEnds
section
/-! A finite enumeration of the possible ghost endpoints of an active prime. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

def prefixChoice {n : ℕ} (a : Fin n) (f : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1
  | some j => if j < a then -f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i) else 0

def suffixChoice {n : ℕ} (z : Fin n) (f : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1
  | some j => if z < j then -f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i) else 0

theorem prefixChoice_sum {n : ℕ} (a : Fin n) (f : Fin n → ℝ) :
    (∑ b : Option (Fin n), prefixChoice a f b) =
      1 - ∑ j ∈ Finset.univ.filter (fun j => j < a),
        f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i) := by
  rw [Fintype.sum_option]
  simp only [prefixChoice]
  rw [← Finset.sum_filter]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem suffixChoice_sum {n : ℕ} (z : Fin n) (f : Fin n → ℝ) :
    (∑ e : Option (Fin n), suffixChoice z f e) =
      1 - ∑ j ∈ Finset.univ.filter (fun j => z < j),
        f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i) := by
  rw [Fintype.sum_option]
  simp only [suffixChoice]
  rw [← Finset.sum_filter]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- `none` means the corresponding endpoint is the first/last active visit.
A selected earlier/later ghost endpoint supplies its own negative eta factor. -/
def activeSpanTerm (p n : ℕ) [NeZero p] (eta : Fin n → ℝ) (h : Fin n → ZMod p)
    (active : Finset (Fin n)) (a z : Fin n) (birth stop : Option (Fin n)) : ℝ :=
  let f i := eta i * if h i = h a then 1 else 0
  if ∀ i ∈ active, h i = h a then
    (p : ℝ)⁻¹ * prefixChoice a f birth *
      (∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (1 - f i)) *
      suffixChoice z f stop
  else 0

/-- One reciprocal-prime charge covers every active use and every later hit. -/
theorem active_span_sum (p n : ℕ) [NeZero p] (eta : Fin n → ℝ) (h : Fin n → ZMod p)
    (active : Finset (Fin n)) (a z : Fin n) (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∑ birth : Option (Fin n), ∑ stop : Option (Fin n), activeSpanTerm p n eta h active a z birth stop) =
      onePrimeExpectation p n eta h active := by
  let f (i : Fin n) := eta i * if h i = h a then (1 : ℝ) else 0
  let mid : ℝ := ∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (1 - f i)
  have he := active_lifespan_expansion n f active a z ha hz hfirst hlast
  rw [onePrimeExpectation_active p n eta h active a ha]
  by_cases hc : ∀ i ∈ active, h i = h a
  · simp only [activeSpanTerm, ite_eq_left hc]
    have hs :
        (∑ birth : Option (Fin n), ∑ stop : Option (Fin n),
          (p : ℝ)⁻¹ * prefixChoice a f birth * mid * suffixChoice z f stop) =
        (p : ℝ)⁻¹ * (∑ birth : Option (Fin n), prefixChoice a f birth) * mid *
          (∑ stop : Option (Fin n), suffixChoice z f stop) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    change (∑ birth : Option (Fin n), ∑ stop : Option (Fin n),
      (p : ℝ)⁻¹ * prefixChoice a f birth * mid * suffixChoice z f stop) =
        (p : ℝ)⁻¹ * ∏ i ∈ Finset.univ.filter (fun i => i ∉ active), (1 - f i)
    rw [hs, prefixChoice_sum, suffixChoice_sum]
    simpa only [mid, mul_assoc] using congrArg (fun v => (p : ℝ)⁻¹ * v) he.symm
  · simp only [activeSpanTerm, ite_eq_right hc, Finset.sum_const_zero, mul_zero]


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.OrphanResidues
section
/-! Exact averaging of the one-prime orphan polynomial over uniform residues. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

lemma uniform_residue_hit_sum (p : ℕ) [NeZero p] (h : ZMod p) :
    (∑ r : ZMod p, if r + h = 0 then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single (-h)]
  · simp
  · intro r _ hr
    apply if_neg
    intro he
    apply hr
    calc
      r = (r + h) - h := by abel
      _ = -h := by rw [he]; simp
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

lemma uniform_residue_pair_sum (p : ℕ) [NeZero p] (n : ℕ)
    (η : Fin n → ℝ) (h : Fin n → ZMod p) (j i : Fin n) :
    (∑ r : ZMod p,
      (η j * if r + h j = 0 then 1 else 0) *
      (η i * if r + h i = 0 then 1 else 0) *
      ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
        (1 - η t * if r + h t = 0 then 1 else 0)) =
    η j * η i * (if h j = h i then 1 else 0) *
      ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
        (1 - η t * if h t = h j then 1 else 0) := by
  have hz (u : ZMod p) : -h j + u = 0 ↔ u = h j := by
    constructor
    · intro he
      have he' := congrArg (fun z => h j + z) he
      simpa only [add_assoc, add_neg_cancel_left, add_zero] using he'
    · intro he
      rw [he]
      simp
  have hi : -h j + h i = 0 ↔ h j = h i := (hz (h i)).trans eq_comm
  rw [Finset.sum_eq_single (-h j)]
  · simp only [hi, hz, neg_add_cancel, if_true, mul_one]
    ring
  · intro r _ hr
    have hn : ¬ r + h j = 0 := by
      intro he
      apply hr
      calc
        r = (r + h j) - h j := by abel
        _ = -h j := by rw [he]; simp
    simp only [if_neg hn, mul_zero, zero_mul]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

/-- eq:orphan-expansion. No primality or size hypothesis is needed for this identity. -/
theorem orphan_expansion (p n : ℕ) [NeZero p] (η : Fin n → ℝ) (h : Fin n → ZMod p) :
    ((p : ℝ)⁻¹ * ∑ r : ZMod p, ∏ i, (1 - η i * if r + h i = 0 then 1 else 0)) =
      1 - (p : ℝ)⁻¹ * ∑ i, η i + (p : ℝ)⁻¹ *
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          η j * η i * (if h j = h i then 1 else 0) *
            ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
              (1 - η t * if h t = h j then 1 else 0) := by
  let f (r : ZMod p) (i : Fin n) : ℝ := η i * if r + h i = 0 then 1 else 0
  let pair (j i : Fin n) : ℝ := η j * η i * (if h j = h i then 1 else 0) *
    ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i),
      (1 - η t * if h t = h j then 1 else 0)
  have hsing : (∑ r : ZMod p, ∑ i : Fin n, f r i) = ∑ i, η i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ r : ZMod p, η i * if r + h i = 0 then 1 else 0) = η i
    rw [← Finset.mul_sum, uniform_residue_hit_sum]
    simp
  have hpairs :
      (∑ r : ZMod p, ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
        f r j * f r i * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i), (1 - f r t)) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), pair j i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact uniform_residue_pair_sum p n η h j i
  have hpoly (r : ZMod p) := orphan_polynomial_ordered (Finset.univ : Finset (Fin n)) (f r)
  have hsum : (∑ r : ZMod p, ∏ i : Fin n, (1 - f r i)) =
      (p : ℝ) - (∑ i, η i) +
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), pair j i := by
    calc
      _ = ∑ r : ZMod p, (1 - (∑ i : Fin n, f r i) +
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          f r j * f r i * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i), (1 - f r t)) :=
        Finset.sum_congr rfl (fun r _ => hpoly r)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsing, hpairs]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card, mul_one]
  change (p : ℝ)⁻¹ * (∑ r : ZMod p, ∏ i : Fin n, (1 - f r i)) =
    1 - (p : ℝ)⁻¹ * (∑ i, η i) + (p : ℝ)⁻¹ *
      (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), pair j i)
  rw [hsum]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp [hp]


end Erdos821.S2

end
end

-- Source module Erdos821.S2.SpanSumTask
section
/-! The finite one-prime lifespan sum, including the absent and orphan cases. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

def SpanSumTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (g : P.BigGroup) (p : P.Prime g.val),
    baselinePrime F n p.val ≠ 0 →
    (∑ span : PrimeSpan n, Q.spanWeight g p span) =
      (baselinePrime F n p.val)⁻¹ *
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p)


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.LifespanSums
section
/-! Sum independent finite prime lifespans and restore their baseline factors. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def spanProduct (S : LifespanAssignment P n) : ℝ :=
  ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p)

def bigResidueExpectation : ℝ :=
  ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
    onePrimeExpectation p.val (n + 1) (eta F n)
      (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p)

theorem spanWeight_zero_of_invalid (g : P.BigGroup) (p : P.Prime g.val)
    (span : PrimeSpan n) (hn : ¬ Q.spanValid g p span) : Q.spanWeight g p span = 0 := by
  cases span with
  | none => exact ite_eq_right hn
  | some be =>
    rcases be with ⟨b, e⟩
    exact ite_eq_right hn

theorem spanProduct_zero_of_invalid (S : LifespanAssignment P n)
    (hn : ¬ Q.lifespanValid S) : Q.spanProduct S = 0 := by
  change ¬ ∀ g p, Q.spanValid g p (S g p) at hn
  obtain ⟨g, hg⟩ := not_forall.mp hn
  obtain ⟨p, hp⟩ := not_forall.mp hg
  apply Finset.prod_eq_zero (Finset.mem_univ g)
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  exact Q.spanWeight_zero_of_invalid g p (S g p) hp

theorem spanProduct_sum :
    (∑ S : LifespanAssignment P n, Q.spanProduct S) =
      ∏ g : P.BigGroup, ∏ p : P.Prime g.val, ∑ span : PrimeSpan n, Q.spanWeight g p span := by
  unfold spanProduct
  have hOuter := Fintype.prod_sum (fun (g : P.BigGroup) (s : P.Prime g.val → PrimeSpan n) =>
    ∏ p : P.Prime g.val, Q.spanWeight g p (s p))
  rw [← hOuter]
  apply Finset.prod_congr rfl
  intro g _
  exact (Fintype.prod_sum (fun (p : P.Prime g.val) (span : PrimeSpan n) =>
    Q.spanWeight g p span)).symm

theorem valid_spanProduct_sum :
    (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) =
      ∏ g : P.BigGroup, ∏ p : P.Prime g.val, ∑ span : PrimeSpan n, Q.spanWeight g p span := by
  have hz : (∑ S : {S : LifespanAssignment P n // ¬ Q.lifespanValid S},
      Q.spanProduct S.val) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    exact Q.spanProduct_zero_of_invalid S.val S.property
  have he := Fintype.sum_subtype_add_sum_subtype (fun S : LifespanAssignment P n => Q.lifespanValid S)
    Q.spanProduct
  rw [hz, add_zero] at he
  exact he.trans Q.spanProduct_sum

theorem valid_spanProduct_sum_normalized (hSpan : SpanSumTask)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0) :
    (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) =
      (∏ g : P.BigGroup, ∏ p : P.Prime g.val, (baselinePrime F n p.val)⁻¹) *
        Q.bigResidueExpectation := by
  rw [Q.valid_spanProduct_sum]
  calc
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
        (baselinePrime F n p.val)⁻¹ *
          onePrimeExpectation p.val (n + 1) (eta F n)
            (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
      apply Finset.prod_congr rfl
      intro g _
      apply Finset.prod_congr rfl
      intro p _
      exact hSpan F P J m n A Q g p (hbp g p)
    _ = _ := by simp only [bigResidueExpectation, Finset.prod_mul_distrib]

end ResiduePath

theorem bigBaseline_eq_subtypes (F : FixedData) (P : PrimeGroups) (n : ℕ) :
    bigBaseline F P n = ∏ g : P.BigGroup, ∏ p : P.Prime g.val, baselinePrime F n p.val := by
  unfold bigBaseline
  rw [Finset.prod_subtype (p := fun g : P.Group => P.big g = true)
    P.bigGroups (by simp [PrimeGroups.bigGroups])]
  apply Finset.prod_congr rfl
  intro g _
  exact Finset.prod_subtype (P.primes g.val) (fun _ => Iff.rfl) (baselinePrime F n)

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

theorem baseline_mul_valid_spanProduct_sum (hSpan : SpanSumTask)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0) :
    bigBaseline F P n *
      (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) =
        Q.bigResidueExpectation := by
  rw [Q.valid_spanProduct_sum_normalized hSpan hbp, bigBaseline_eq_subtypes]
  have hc : (∏ g : P.BigGroup, ∏ p : P.Prime g.val, baselinePrime F n p.val) *
      (∏ g : P.BigGroup, ∏ p : P.Prime g.val, (baselinePrime F n p.val)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro g _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p _
    exact mul_inv_cancel₀ (hbp g p)
  rw [← mul_assoc, hc, one_mul]


end ResiduePath


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.ResidueFactorizationTask
section
/-! Separate small conditional damping from independent big-prime expectations. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def smallResidueExpression : ℝ :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ * ∑ y : P.SmallResidues,
    if Q.SmallCompatible y then
      ∏ i : Fin n, smallDamping (P := P) F J
          (translateSmallResidues (Q.offset i.castSucc) y) *
        smallDamping (P := P) F J (translateSmallResidues (Q.offset i.succ) y)
    else 0

end ResiduePath

def ResidueFactorizationTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n), 0 < n → Q.Valid →
      P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
        Q.smallResidueExpression *
          ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
            onePrimeExpectation p.val (n + 1) (eta F n)
              (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p)


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.MemoryIdentity
section
/-! Assemble the exact memory identity from explicit structural and local inputs. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem sum_pair_factor {α β : Type*} [Fintype α] [Fintype β]
    (c : ℂ) (f : α → ℂ) (g : β → ℂ) :
    (∑ a : α, ∑ b : β, c * f a * g b) = c * (∑ a : α, f a) * ∑ b : β, g b := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def coefficientPrefactor (theta : ℝ) : ℂ :=
  (P.markMass (J + F.ell) : ℂ) * ∏ i : Fin n, Q.edgeCoefficient theta i

theorem smallResidueExpression_eq_subtype :
    Q.smallResidueExpression = (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      ∑ y : {y : P.SmallResidues // Q.SmallCompatible y}, ∏ i : Fin n, Q.smallEdgeDamping y.val i := by
  change (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∑ y : P.SmallResidues, if Q.SmallCompatible y then ∏ i : Fin n, Q.smallEdgeDamping y i else 0) = _
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter Q.SmallCompatible) (by simp)
    (fun y => ∏ i : Fin n, Q.smallEdgeDamping y i)

theorem factorial_weight_separated (hGhost : SpanGhostWeightTask) (hMark : SpanMarkWeightTask)
    (S : LifespanAssignment P n) (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) (hy : Q.SmallCompatible y)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        (Q.ghostBirthPrimes S i g).card.factorial : ℕ) : ℂ) *
        (Q.reconstructedHistory S hS y).Weight rho theta =
      Q.coefficientPrefactor theta * (Q.spanProduct S : ℂ) *
        (Complex.ofReal ((Fintype.card P.SmallResidues : ℝ)⁻¹) *
          (∏ i : Fin n, Q.smallEdgeDamping y i : ℝ)) := by
  rw [← Q.ghostFactorial_cast]
  calc
    _ = (Q.reconstructedHistory S hS y).Weight rho theta * (Q.ghostFactorial S : ℂ) := mul_comm _ _
    _ = _ := by
      rw [Q.reconstructed_weight_factorial hGhost hMark S hQ hS hk hV y hy rho theta hrho]
      simp only [coefficientPrefactor, spanProduct, Complex.ofReal_mul]
      ac_rfl

theorem memory_fiber_sum (hGhost : SpanGhostWeightTask) (hMark : SpanMarkWeightTask)
    (hSpan : SpanSumTask) (hRes : ResidueFactorizationTask) (hn : 0 < n) (hQ : Q.Valid)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    (bigBaseline F P n : ℂ) *
      (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S},
        ∑ y : {y : P.SmallResidues // Q.SmallCompatible y},
          ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
            (Q.ghostBirthPrimes S.val i g).card.factorial : ℕ) : ℂ) *
            (Q.reconstructedHistory S.val S.property y.val).Weight rho theta) = Q.Weight theta := by
  have hY : (∑ y : {y : P.SmallResidues // Q.SmallCompatible y},
      Complex.ofReal ((Fintype.card P.SmallResidues : ℝ)⁻¹) *
        (∏ i : Fin n, Q.smallEdgeDamping y.val i : ℝ)) = (Q.smallResidueExpression : ℂ) := by
    rw [Q.smallResidueExpression_eq_subtype]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  have hB : (bigBaseline F P n : ℂ) *
      ((∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val : ℝ) : ℂ) =
        (Q.bigResidueExpectation : ℂ) := by
    simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal
      (Q.baseline_mul_valid_spanProduct_sum hSpan hbp)
  have hR := hRes F P J m n A Q hn hQ
  change P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
    Q.smallResidueExpression * Q.bigResidueExpectation at hR
  have hSep (S : {S : LifespanAssignment P n // Q.lifespanValid S})
      (y : {y : P.SmallResidues // Q.SmallCompatible y}) :=
    Q.factorial_weight_separated hGhost hMark S.val hQ S.property hk hV y.val y.property
      rho theta hrho
  simp_rw [hSep]
  rw [sum_pair_factor, hY]
  have hC : (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, (Q.spanProduct S.val : ℂ)) =
      ((∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val : ℝ) : ℂ) :=
    (Complex.ofReal_sum _ _).symm
  rw [hC]
  calc
    _ = Q.coefficientPrefactor theta * (Q.smallResidueExpression : ℂ) *
        ((bigBaseline F P n : ℂ) *
          ((∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val : ℝ) : ℂ)) := by
      ac_rfl
    _ = Q.coefficientPrefactor theta * (Q.smallResidueExpression * Q.bigResidueExpectation : ℝ) := by
      rw [hB, Complex.ofReal_mul, mul_assoc]
    _ = Q.Weight theta := by
      rw [← hR]
      rfl

end ResiduePath

theorem residueExpression_eq_valid_sum {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (n : ℕ) (theta : ℝ) :
    residueExpression A n theta = ∑ Q : {Q : ResiduePath A n // Q.Valid}, Q.val.Weight theta := by
  unfold residueExpression
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (fun Q : ResiduePath A n => Q.Valid)) (by simp)
    (fun Q => Q.Weight theta)

theorem memory_identity_of_tasks {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (hStructure : HistoryStructureProofs) (hGhost : SpanGhostWeightTask) (hMark : SpanMarkWeightTask)
    (hSpan : SpanSumTask) (hRes : ResidueFactorizationTask) (A : Model F P J m)
    (n : ℕ) (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    residueExpression A n theta = (bigBaseline F P n : ℂ) * distinctMemoryExpression A n rho theta := by
  rw [residueExpression_eq_valid_sum,
    distinctMemoryExpression_eq_lifespans hStructure A n hn hk rho theta, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  exact (Q.val.memory_fiber_sum hGhost hMark hSpan hRes hn Q.property hk hV hbp rho theta hrho).symm


end Erdos821.S2Core

end
end
