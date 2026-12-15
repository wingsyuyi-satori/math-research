module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU024
public import XU029
public import XUCommon

@[expose] public section

-- Source module Erdos821.P4Probe.InvarianceTasks
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

local instance invariantSiteDecidableEq (s M : ℕ) : DecidableEq (RowSite s M) := Classical.decEq _

/-- The remaining analytic-free row-symmetry fact: ANOVA component energy is
invariant under independent row permutations when the original vector is
symmetric. The row laws are identical at every coordinate. No positivity or
normalization is needed for this change-of-variables identity. -/
def RowAnovaInvariantTask : Prop :=
  ∀ (s M : ℕ) (α : Fin s → Type) [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (f : ProbeSample α M → ℂ),
    (∀ (π : Fin s → Equiv.Perm (Fin M)) x,
      f (fun g i => x g (π g i)) = f x) →
    ∀ (π : Fin s → Equiv.Perm (Fin M)) (S : Finset (RowSite s M)),
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ
          (S.map (rowPermutation s M π).toEmbedding) (fun y => f (flattenRows.symm y))) =
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ S (fun y => f (flattenRows.symm y)))

set_option maxHeartbeats 1000000 in
/-- Exact bridge: all averaging/decomposition algebra and row-space transport
are proved. Only cardinality counting and row-permutation invariance remain. -/
theorem symmetricFullComponentTask_of_counting (hcount : ProbeCountingTask)
    (hinv : RowAnovaInvariantTask) : SymmetricFullComponentTask := by
  intro s J ell m α _ w block f hw hsum hm hell hmJ hM hsym
  let E : Finset (RowSite s (J + ell)) → ℝ := fun S =>
    productSqNorm (flatWeight w)
      (productAnova (flatWeight w) Finset.univ S (fun y => f (flattenRows.symm y)))
  have hE : ∀ S, 0 ≤ E S := fun S =>
    productSqNorm_nonneg (flatWeight w) (fun z a => hw z.1 a) _
  have hEinv : ∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) S,
      E (S.map (rowPermutation s (J + ell) π).toEmbedding) = E S :=
    hinv s (J + ell) α w f hsym
  have hc := hcount s J ell m block E hm hell hmJ hM hE hEinv
  dsimp only at hc ⊢
  rw [flat_fullProbe_energy w hsum]
  have ht : (∑ S ∈ (Finset.univ : Finset (RowSite s (J + ell))).powerset, E S) =
      sampleSqNorm w f := by
    rw [show (∑ S ∈ (Finset.univ : Finset (RowSite s (J + ell))).powerset, E S) =
      productSqNorm (flatWeight w) (fun y => f (flattenRows.symm y)) from
        productAnova_energy (flatWeight w) (fun z => hsum z.1) Finset.univ _, flatSqNorm_eq]
  rw [ht] at hc
  convert hc using 1 <;> congr! 2

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Count.ProbeCounting
section
set_option autoImplicit false

open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Count

noncomputable section

abbrev RowFamily (s M : ℕ) := Fin s → Finset (Fin M)

def rowsToFinset {s M : ℕ} (A : RowFamily s M) : Finset (Fin s × Fin M) :=
  Finset.univ.filter (fun z => z.2 ∈ A z.1)

def finsetToRows {s M : ℕ} (S : Finset (Fin s × Fin M)) : RowFamily s M :=
  fun i => Finset.univ.filter (fun a => (i, a) ∈ S)

lemma mem_rowsToFinset {s M : ℕ} (A : RowFamily s M) (z : Fin s × Fin M) :
    z ∈ rowsToFinset A ↔ z.2 ∈ A z.1 := by
  simp [rowsToFinset]

lemma rowsToFinset_finsetToRows {s M : ℕ} (S : Finset (Fin s × Fin M)) :
    rowsToFinset (finsetToRows S) = S := by
  ext z
  simp [rowsToFinset, finsetToRows]

lemma finsetToRows_rowsToFinset {s M : ℕ} (A : RowFamily s M) :
    finsetToRows (rowsToFinset A) = A := by
  funext i
  ext a
  simp [finsetToRows, rowsToFinset]

lemma sum_powerset_eq_rows {s M : ℕ}
    (f : Finset (Fin s × Fin M) → ℝ) (g : RowFamily s M → ℝ)
    (hfg : ∀ S, S ⊆ (Finset.univ : Finset (Fin s × Fin M)) →
      f S = g (finsetToRows S)) :
    (∑ S ∈ (Finset.univ : Finset (Fin s × Fin M)).powerset, f S) =
      ∑ A ∈ (Finset.univ : Finset (RowFamily s M)), g A := by
  classical
  apply Finset.sum_bij (fun S _ => finsetToRows S)
  · intro S hS
    simp
  · intro S hS T hT hEq
    calc
      S = rowsToFinset (finsetToRows S) :=
        (rowsToFinset_finsetToRows S).symm
      _ = rowsToFinset (finsetToRows T) := congrArg rowsToFinset hEq
      _ = T := rowsToFinset_finsetToRows T
  · intro A hA
    refine ⟨rowsToFinset A, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    exact finsetToRows_rowsToFinset A
  · intro S hS
    exact hfg S (Finset.mem_powerset.mp hS)

noncomputable def permFinsetOfCardEq {M : ℕ} (A B : Finset (Fin M))
    (h : A.card = B.card) : Equiv.Perm (Fin M) := by
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  exact Equiv.extendSubtype e

lemma map_permFinsetOfCardEq {M : ℕ} (A B : Finset (Fin M))
    (h : A.card = B.card) :
    A.map (permFinsetOfCardEq A B h).toEmbedding = B := by
  classical
  unfold permFinsetOfCardEq
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  change A.map (Equiv.extendSubtype e).toEmbedding = B
  ext x
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact Equiv.extendSubtype_mem e a ha
  · intro hx
    let a : A := e.symm ⟨x, hx⟩
    refine ⟨a, a.2, ?_⟩
    change Equiv.extendSubtype e a = x
    rw [Equiv.extendSubtype_apply_of_mem]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

lemma rowsToFinset_map {s M : ℕ} (A : RowFamily s M)
    (π : Fin s → Equiv.Perm (Fin M)) :
    (rowsToFinset A).map
        (Erdos821.P4Probe.rowPermutation s M π).toEmbedding =
      rowsToFinset (fun i => (A i).map (π i).toEmbedding) := by
  classical
  ext z
  simp only [Finset.mem_map, mem_rowsToFinset,
    Erdos821.P4Probe.rowPermutation]
  constructor
  · rintro ⟨⟨i, a⟩, ha, hz⟩
    change (i, π i a) = z at hz
    cases z with
    | mk j b =>
      simp only [Prod.mk.injEq] at hz
      rcases hz with ⟨rfl, rfl⟩
      change ∃ a' ∈ A i, (π i).toEmbedding a' = π i a
      exact ⟨a, ha, rfl⟩
  · intro hb
    rcases hb with ⟨a, ha, hz⟩
    refine ⟨(z.1, a), ?_, ?_⟩
    · change a ∈ A z.1
      exact ha
    · change (z.1, π z.1 a) = z
      apply Prod.ext
      · rfl
      · exact hz

lemma energy_eq_of_rowCard_eq {s M : ℕ}
    (E : Finset (Fin s × Fin M) → ℝ)
    (hinv : ∀ (π : Fin s → Equiv.Perm (Fin M)) S,
      E (S.map (Erdos821.P4Probe.rowPermutation s M π).toEmbedding) = E S)
    (A B : RowFamily s M) (hcard : ∀ i, (A i).card = (B i).card) :
    E (rowsToFinset A) = E (rowsToFinset B) := by
  let π : Fin s → Equiv.Perm (Fin M) := fun i =>
    permFinsetOfCardEq (A i) (B i) (hcard i)
  have hmapi : ∀ i, (A i).map (π i).toEmbedding = B i := by
    intro i
    exact map_permFinsetOfCardEq (A i) (B i) (hcard i)
  calc
    E (rowsToFinset A) =
        E ((rowsToFinset A).map
          (Erdos821.P4Probe.rowPermutation s M π).toEmbedding) :=
            (hinv π (rowsToFinset A)).symm
    _ = E (rowsToFinset B) := by
      rw [rowsToFinset_map]
      exact congrArg E (congrArg rowsToFinset (funext hmapi))

def rowProfile {s M : ℕ} (A : RowFamily s M) : Fin s → Fin (M + 1) :=
  fun i => ⟨(A i).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (A i))⟩

abbrev FullFiber {s M : ℕ} (k : Fin s → Fin (M + 1)) :=
  {A : RowFamily s M // rowProfile A = k}

noncomputable def fullFiberEquiv {s M : ℕ} (k : Fin s → Fin (M + 1)) :
    FullFiber k ≃ ∀ i, {A : Finset (Fin M) //
      A ∈ (Finset.univ : Finset (Fin M)).powersetCard (k i).val} where
  toFun A i := ⟨A.val i, by
    have hcard := congrArg Fin.val (congrFun A.property i)
    change (A.val i).card = (k i).val at hcard
    simp [Finset.mem_powersetCard, hcard]
  ⟩
  invFun B := ⟨fun i => (B i).val, by
    funext i
    apply Fin.ext
    exact (Finset.mem_powersetCard.mp (B i).property).2
  ⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    rfl
  right_inv B := by
    funext i
    apply Subtype.ext
    rfl

lemma card_fullFiber {s M : ℕ} (k : Fin s → Fin (M + 1)) :
    Fintype.card (FullFiber k) = ∏ i, Nat.choose M (k i).val := by
  rw [Fintype.card_congr (fullFiberEquiv k)]
  simp [Fintype.card_pi, Finset.card_powersetCard]

def allowedCoords (J ell : ℕ) : Finset (Fin (J + ell)) :=
  (Finset.univ : Finset (Fin J)).map (Fin.castLEEmb (by omega))

def probeCoords (m J ell : ℕ) : Finset (Fin (J + ell)) :=
  Finset.univ.filter (fun a => a.val < m)

def probePoints {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ) :
    Finset (Fin s × Fin (J + ell)) :=
  Finset.univ.filter (fun z => z.1 ∈ block ∧ z.2.val < m)

def tailPoints {s ell : ℕ} (J : ℕ) : Finset (Fin s × Fin (J + ell)) :=
  Finset.univ.filter (fun z => J ≤ z.2.val)

def rowChoices {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (i : Fin s) (j : ℕ) : Finset (Finset (Fin (J + ell))) :=
  ((Finset.univ : Finset (Fin (J + ell))).powersetCard j).filter
    (fun A => A ⊆ allowedCoords J ell ∧ (i ∈ block → probeCoords m J ell ⊆ A))

def selectedRows {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (A : RowFamily s (J + ell)) : Prop :=
  ∀ i, A i ⊆ allowedCoords J ell ∧ (i ∈ block → probeCoords m J ell ⊆ A i)

lemma mem_allowedCoords {J ell : ℕ} (a : Fin (J + ell)) :
    a ∈ allowedCoords J ell ↔ a.val < J := by
  constructor
  · intro ha
    rcases Finset.mem_map.mp ha with ⟨b, _, hb⟩
    have : b.val = a.val := by simpa [Fin.castLEEmb_apply] using congrArg Fin.val hb
    omega
  · intro ha
    refine Finset.mem_map.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    rfl

lemma card_allowedCoords (J ell : ℕ) : (allowedCoords J ell).card = J := by
  simp [allowedCoords]

lemma mem_probeCoords {m J ell : ℕ} (a : Fin (J + ell)) :
    a ∈ probeCoords m J ell ↔ a.val < m := by
  simp [probeCoords]

lemma probeCoords_subset_allowedCoords {m J ell : ℕ} (hmJ : m ≤ J) :
    probeCoords m J ell ⊆ allowedCoords J ell := by
  intro a ha
  rw [mem_probeCoords] at ha
  rw [mem_allowedCoords]
  exact lt_of_lt_of_le ha hmJ

lemma selectedRows_iff {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (S : Finset (Fin s × Fin (J + ell))) :
    (probePoints block m ⊆ S ∧ Disjoint (tailPoints J) S) ↔
      selectedRows block m (finsetToRows S) := by
  classical
  constructor
  · rintro ⟨hprobe, htail⟩ i
    constructor
    · intro a ha
      have hS : (i, a) ∈ S := by simpa [finsetToRows] using ha
      have hnot : (i, a) ∉ tailPoints J :=
        (Finset.disjoint_right.mp htail) hS
      rw [mem_allowedCoords]
      by_contra hlt
      have hle : J ≤ a.val := Nat.le_of_not_gt hlt
      apply hnot
      simpa [tailPoints] using hle
    · intro hi a ha
      have hav : a.val < m :=
        (mem_probeCoords (m := m) (J := J) (ell := ell) a).mp ha
      have hp : (i, a) ∈ probePoints block m := by
        simp [probePoints, hi, hav]
      have hS := hprobe hp
      simpa [finsetToRows] using hS
  · intro h
    constructor
    · intro z hz
      rcases z with ⟨i, a⟩
      have hz' := Finset.mem_filter.mp hz
      have hi := hz'.2.1
      have ha : a.val < m := hz'.2.2
      have hrow := (h i).2 hi
      have hmem : a ∈ probeCoords m J ell := by
        rw [mem_probeCoords]
        exact ha
      have hS := hrow hmem
      simpa [finsetToRows] using hS
    · apply Finset.disjoint_right.mpr
      intro z hzS hzT
      rcases z with ⟨i, a⟩
      have hrow : a ∈ finsetToRows S i := by
        simpa [finsetToRows] using hzS
      have ha := (h i).1 hrow
      rw [mem_allowedCoords] at ha
      have hJ : J ≤ a.val := by simpa [tailPoints] using hzT
      omega

lemma probeCoords_eq_map {m J ell : ℕ} (hm : m ≤ J + ell) :
    probeCoords m J ell =
      (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
  ext a
  rw [mem_probeCoords, Finset.mem_map]
  constructor
  · intro ha
    refine ⟨⟨a.val, ha⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    rfl
  · rintro ⟨b, _, hb⟩
    have hval : b.val = a.val := by
      simpa [Fin.castLEEmb_apply] using congrArg Fin.val hb
    omega

lemma card_probeCoords {m J ell : ℕ} (hm : m ≤ J + ell) :
    (probeCoords m J ell).card = m := by
  rw [probeCoords_eq_map hm]
  simp

lemma rowChoices_eq_block {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (i : Fin s) (j : ℕ) (hi : i ∈ block) :
    rowChoices block m i j =
      ((allowedCoords J ell).powersetCard j).filter
        (fun A => probeCoords m J ell ⊆ A) := by
  ext A
  simp [rowChoices, Finset.mem_filter, Finset.mem_powersetCard, hi,
    and_comm, and_left_comm, and_assoc]

lemma rowChoices_eq_outside {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (i : Fin s) (j : ℕ) (hi : i ∉ block) :
    rowChoices block m i j = (allowedCoords J ell).powersetCard j := by
  ext A
  simp [rowChoices, Finset.mem_filter, Finset.mem_powersetCard, hi,
    and_comm]

lemma card_rowChoices_block {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (i : Fin s) (j : ℕ) (hi : i ∈ block) (hmJ : m ≤ J)
    (hmj : m ≤ j) :
    (rowChoices (s := s) (J := J) (ell := ell) block m i j).card =
      Nat.choose (J - m) (j - m) := by
  rw [rowChoices_eq_block block m i j hi]
  rw [Finset.card_filter_powersetCard_subset
    (probeCoords m J ell) (allowedCoords J ell) j
    (probeCoords_subset_allowedCoords hmJ) (by
      rw [card_probeCoords (by omega : m ≤ J + ell)]
      exact hmj)]
  rw [card_allowedCoords, card_probeCoords (by omega : m ≤ J + ell)]

lemma card_rowChoices_block_zero {s J ell : ℕ} (block : Finset (Fin s))
    (m : ℕ) (i : Fin s) (j : ℕ) (hi : i ∈ block) (hmJ : m ≤ J)
    (hm : m ≤ J + ell) (hjm : j < m) :
    (rowChoices (s := s) (J := J) (ell := ell) block m i j).card = 0 := by
  rw [rowChoices_eq_block block m i j hi]
  apply Finset.card_eq_zero.mpr
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨A, hA⟩
  have hparts := Finset.mem_filter.mp hA
  have hcard := (Finset.mem_powersetCard.mp hparts.1).2
  have hle := Finset.card_le_card hparts.2
  rw [card_probeCoords hm] at hle
  omega

lemma rowChoices_card_le {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (hm : 1 ≤ m) (he : 1 ≤ ell) (hmJ : m ≤ J)
    (hM : (m + ell) * (m + ell - 1) ≤ J + ell)
    (i : Fin s) (j : ℕ) (hj : j ≤ J + ell) :
    ((rowChoices (s := s) (J := J) (ell := ell) block m i j).card : ℝ) ≤
      (if i ∈ block then 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell else 1) *
        (Nat.choose (J + ell) j : ℝ) := by
  classical
  by_cases hi : i ∈ block
  · simp only [if_pos hi]
    by_cases hmj : m ≤ j
    · by_cases hjJ : j ≤ J
      · rw [card_rowChoices_block (s := s) (J := J) (ell := ell)
          block m i j hi hmJ hmj]
        have hml : m + ell ≤ J + ell := by omega
        have hje : j + ell ≤ J + ell := by omega
        have hf := Erdos821.S34.Proofs.hoeffding_fraction
          (J + ell) m ell j hml hmj hje
        have hnum : (J + ell) - m - ell = J - m := by omega
        rw [hnum] at hf
        have hb := Erdos821.S34.Proofs.hoeffding_fraction_bound
          (J + ell) m ell j hm he hM (by omega)
        have hratio :
            (Nat.choose (J - m) (j - m) : ℝ) /
              Nat.choose (J + ell) j ≤ 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell :=
          hf.trans_le hb
        have hden : 0 < (Nat.choose (J + ell) j : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        exact (div_le_iff₀ hden).mp hratio
      · rw [card_rowChoices_block (s := s) (J := J) (ell := ell)
          block m i j hi hmJ hmj]
        have hzero : Nat.choose (J - m) (j - m) = 0 := by
          apply Nat.choose_eq_zero_of_lt
          omega
        simp [hzero]
        positivity
    · have hzero := card_rowChoices_block_zero (s := s) (J := J) (ell := ell)
        block m i j hi hmJ (by omega) (by omega)
      rw [hzero]
      have hnum : (0 : ℝ) ≤ 2 * (ell : ℝ) ^ ell := by positivity
      have hden : (0 : ℝ) ≤ (m : ℝ) ^ ell := by positivity
      have hchoose : (0 : ℝ) ≤ (Nat.choose (J + ell) j : ℝ) := by positivity
      simpa using mul_nonneg (div_nonneg hnum hden) hchoose
  · simp only [if_neg hi, one_mul]
    rw [rowChoices_eq_outside (s := s) (J := J) (ell := ell) block m i j hi]
    have hsub :
        (allowedCoords J ell).powersetCard j ⊆
          (Finset.univ : Finset (Fin (J + ell))).powersetCard j :=
      Finset.powersetCard_mono (Finset.subset_univ _)
    have hcard := Finset.card_le_card hsub
    have hcard' :
        ((allowedCoords J ell).powersetCard j).card ≤
          ((Finset.univ : Finset (Fin (J + ell))).powersetCard j).card := hcard
    exact_mod_cast (by simpa [Finset.card_powersetCard, card_allowedCoords] using hcard')

abbrev SelectedFiber {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (k : Fin s → Fin (J + ell + 1)) :=
  {A : RowFamily s (J + ell) // rowProfile A = k ∧ selectedRows block m A}

noncomputable def selectedFiberEquiv {s J ell : ℕ} (block : Finset (Fin s))
    (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    SelectedFiber block m k ≃ ∀ i, {A : Finset (Fin (J + ell)) //
      A ∈ rowChoices block m i (k i).val} where
  toFun A i := ⟨A.val i, by
    have hcard := congrArg Fin.val (congrFun A.property.1 i)
    change (A.val i).card = (k i).val at hcard
    simp only [rowChoices, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hcard⟩, A.property.2 i⟩
  ⟩
  invFun B := ⟨fun i => (B i).val, by
    constructor
    · funext i
      apply Fin.ext
      exact (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp (B i).property).1).2
    · intro i
      exact (Finset.mem_filter.mp (B i).property).2
  ⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    rfl
  right_inv B := by
    funext i
    apply Subtype.ext
    rfl

lemma card_selectedFiber {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (k : Fin s → Fin (J + ell + 1)) :
    Fintype.card (SelectedFiber block m k) =
      ∏ i, (rowChoices (s := s) (J := J) (ell := ell) block m i (k i).val).card := by
  rw [Fintype.card_congr (selectedFiberEquiv block m k)]
  simp [Fintype.card_pi, Fintype.card_coe]

def canonicalRows {s M : ℕ} (k : Fin s → Fin (M + 1)) : RowFamily s M :=
  fun i => (Finset.univ : Finset (Fin (k i).val)).map
    (Fin.castLEEmb (by omega : (k i).val ≤ M))

lemma canonicalRows_card {s M : ℕ} (k : Fin s → Fin (M + 1)) (i : Fin s) :
    (canonicalRows k i).card = (k i).val := by
  simp [canonicalRows]

lemma rowProfile_canonicalRows {s M : ℕ} (k : Fin s → Fin (M + 1)) :
    rowProfile (canonicalRows k) = k := by
  funext i
  apply Fin.ext
  exact canonicalRows_card k i

def profileFinset {s M : ℕ} (k : Fin s → Fin (M + 1)) :
    Finset (RowFamily s M) :=
  Finset.univ.filter (fun A => rowProfile A = k)

def selectedProfileFinset {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (k : Fin s → Fin (J + ell + 1)) : Finset (RowFamily s (J + ell)) :=
  Finset.univ.filter (fun A => rowProfile A = k ∧ selectedRows block m A)

noncomputable def fullFiberFinsetEquiv {s M : ℕ} (k : Fin s → Fin (M + 1)) :
    FullFiber k ≃ ↥(profileFinset k) where
  toFun A := ⟨A.val, by simp [profileFinset, A.property]⟩
  invFun A := ⟨A.val, by simpa [profileFinset] using A.property⟩
  left_inv A := by apply Subtype.ext; rfl
  right_inv A := by apply Subtype.ext; rfl

lemma card_profileFinset {s M : ℕ} (k : Fin s → Fin (M + 1)) :
    (profileFinset k).card = Fintype.card (FullFiber k) := by
  calc
    (profileFinset k).card = Fintype.card ↥(profileFinset k) := by simp
    _ = Fintype.card (FullFiber k) :=
      (Fintype.card_congr (fullFiberFinsetEquiv k)).symm

noncomputable def selectedFiberFinsetEquiv {s J ell : ℕ}
    (block : Finset (Fin s)) (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    SelectedFiber block m k ≃ ↥(selectedProfileFinset block m k) where
  toFun A := ⟨A.val, by simp [selectedProfileFinset, A.property]⟩
  invFun A := ⟨A.val, by simpa [selectedProfileFinset] using A.property⟩
  left_inv A := by apply Subtype.ext; rfl
  right_inv A := by apply Subtype.ext; rfl

lemma card_selectedProfileFinset {s J ell : ℕ} (block : Finset (Fin s))
    (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    (selectedProfileFinset block m k).card =
      Fintype.card (SelectedFiber block m k) := by
  calc
    (selectedProfileFinset block m k).card =
        Fintype.card ↥(selectedProfileFinset block m k) := by simp
    _ = Fintype.card (SelectedFiber block m k) :=
      (Fintype.card_congr (selectedFiberFinsetEquiv block m k)).symm

lemma selectedFiber_card_le {s J ell : ℕ} (block : Finset (Fin s))
    (m : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell) (hmJ : m ≤ J)
    (hM : (m + ell) * (m + ell - 1) ≤ J + ell)
    (k : Fin s → Fin (J + ell + 1)) :
    (Fintype.card (SelectedFiber block m k) : ℝ) ≤
      (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
        (Fintype.card (FullFiber k) : ℝ) := by
  classical
  let β : ℝ := 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell
  have hprod :
      (∏ i : Fin s, (rowChoices (s := s) (J := J) (ell := ell)
          block m i (k i).val).card : ℝ) ≤
        ∏ i : Fin s,
          (if i ∈ block then β else 1) *
            (Nat.choose (J + ell) (k i).val : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      simpa [β] using rowChoices_card_le block m hm he hmJ hM i (k i).val
        (Nat.le_of_lt_succ (k i).isLt)
  have hsplit :
      (∏ i : Fin s,
        (if i ∈ block then β else 1) * (Nat.choose (J + ell) (k i).val : ℝ)) =
        (∏ i : Fin s, if i ∈ block then β else 1) *
          ∏ i : Fin s, (Nat.choose (J + ell) (k i).val : ℝ) :=
    Finset.prod_mul_distrib
  have hfactor :
      (∏ i : Fin s, if i ∈ block then β else (1 : ℝ)) = β ^ block.card := by
    rw [Finset.prod_ite]
    simp
  have hsel :
      (Fintype.card (SelectedFiber block m k) : ℝ) =
        ∏ i : Fin s,
          ((rowChoices (s := s) (J := J) (ell := ell)
            block m i (k i).val).card : ℝ) := by
    rw [card_selectedFiber]
    simp only [Nat.cast_prod]
  have hfull :
      (Fintype.card (FullFiber k) : ℝ) =
        ∏ i : Fin s, (Nat.choose (J + ell) (k i).val : ℝ) := by
    rw [card_fullFiber]
    simp
  calc
    (Fintype.card (SelectedFiber block m k) : ℝ) =
        ∏ i : Fin s,
          ((rowChoices (s := s) (J := J) (ell := ell)
            block m i (k i).val).card : ℝ) := hsel
    _ ≤ ∏ i : Fin s,
          (if i ∈ block then β else 1) *
            (Nat.choose (J + ell) (k i).val : ℝ) := hprod
    _ = β ^ block.card * (Fintype.card (FullFiber k) : ℝ) := by
      rw [hsplit, hfactor, hfull]

lemma selectedProfileFinset_eq_filter {s J ell : ℕ}
    (block : Finset (Fin s)) (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    selectedProfileFinset block m k =
      (profileFinset k).filter (selectedRows block m) := by
  ext A
  simp [selectedProfileFinset, profileFinset, and_assoc, and_left_comm, and_comm]

lemma profileSum_total {s M : ℕ}
    (E : Finset (Fin s × Fin M) → ℝ)
    (hinv : ∀ (π : Fin s → Equiv.Perm (Fin M)) S,
      E (S.map (Erdos821.P4Probe.rowPermutation s M π).toEmbedding) = E S)
    (k : Fin s → Fin (M + 1)) :
    (∑ A ∈ profileFinset k, E (rowsToFinset A)) =
      (profileFinset k).card • E (rowsToFinset (canonicalRows k)) := by
  apply Finset.sum_eq_card_nsmul
  intro A hA
  have hprof : rowProfile A = k := (Finset.mem_filter.mp hA).2
  apply energy_eq_of_rowCard_eq E hinv A (canonicalRows k)
  intro i
  have hcard := congrArg Fin.val (congrFun hprof i)
  change (A i).card = (k i).val at hcard
  rw [canonicalRows_card]
  exact hcard

lemma profileSum_selected {s J ell : ℕ}
    (E : Finset (Fin s × Fin (J + ell)) → ℝ)
    (hinv : ∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) S,
      E (S.map (Erdos821.P4Probe.rowPermutation s (J + ell) π).toEmbedding) = E S)
    (block : Finset (Fin s)) (m : ℕ) (k : Fin s → Fin (J + ell + 1)) :
    (∑ A ∈ profileFinset k,
      if selectedRows block m A then E (rowsToFinset A) else 0) =
      (selectedProfileFinset block m k).card •
        E (rowsToFinset (canonicalRows k)) := by
  calc
    (∑ A ∈ profileFinset k,
      if selectedRows block m A then E (rowsToFinset A) else 0) =
        ∑ A ∈ (profileFinset k).filter (selectedRows block m), E (rowsToFinset A) :=
          (Finset.sum_filter (s := profileFinset k)
            (p := selectedRows block m) (f := fun A => E (rowsToFinset A))).symm
    _ = ∑ A ∈ selectedProfileFinset block m k, E (rowsToFinset A) := by
      rw [selectedProfileFinset_eq_filter]
    _ = (selectedProfileFinset block m k).card •
          E (rowsToFinset (canonicalRows k)) := by
      apply Finset.sum_eq_card_nsmul
      intro A hA
      have hprof : rowProfile A = k := (Finset.mem_filter.mp hA).2.1
      apply energy_eq_of_rowCard_eq E hinv A (canonicalRows k)
      intro i
      have hcard := congrArg Fin.val (congrFun hprof i)
      change (A i).card = (k i).val at hcard
      rw [canonicalRows_card]
      exact hcard

lemma profileContribution_le {s J ell : ℕ}
    (E : Finset (Fin s × Fin (J + ell)) → ℝ)
    (hnonneg : ∀ S, 0 ≤ E S)
    (hinv : ∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) S,
      E (S.map (Erdos821.P4Probe.rowPermutation s (J + ell) π).toEmbedding) = E S)
    (block : Finset (Fin s)) (m : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell)
    (hmJ : m ≤ J) (hM : (m + ell) * (m + ell - 1) ≤ J + ell)
    (k : Fin s → Fin (J + ell + 1)) :
    (∑ A ∈ profileFinset k,
      if selectedRows block m A then E (rowsToFinset A) else 0) ≤
      (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
        ∑ A ∈ profileFinset k, E (rowsToFinset A) := by
  have hcount :
      ((selectedProfileFinset block m k).card : ℝ) ≤
        (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ((profileFinset k).card : ℝ) := by
    simpa [card_selectedProfileFinset, card_profileFinset] using
      selectedFiber_card_le block m hm he hmJ hM k
  let e : ℝ := E (rowsToFinset (canonicalRows k))
  have he0 : 0 ≤ e := by dsimp [e]; exact hnonneg _
  rw [profileSum_selected E hinv block m k, profileSum_total E hinv k]
  simp only [nsmul_eq_mul]
  calc
    ((selectedProfileFinset block m k).card : ℝ) * e =
        ((selectedProfileFinset block m k).card : ℝ) * e := rfl
    _ ≤ ((2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ((profileFinset k).card : ℝ)) * e :=
        mul_le_mul_of_nonneg_right hcount he0
    _ = (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          (((profileFinset k).card : ℝ) * e) := by ring

lemma sum_eq_profileFibers {s M : ℕ} (f : RowFamily s M → ℝ) :
    (∑ A ∈ (Finset.univ : Finset (RowFamily s M)), f A) =
      ∑ k : Fin s → Fin (M + 1), ∑ A ∈ profileFinset k, f A := by
  classical
  have h := Finset.sum_fiberwise
    (s := (Finset.univ : Finset (RowFamily s M))) (g := rowProfile) (f := f)
  simpa [profileFinset] using h.symm

end
end Erdos821.P4Count

theorem Erdos821.P4Probe.ProbeCountingTask_proof :
    Erdos821.P4Probe.ProbeCountingTask := by
  classical
  intro s J ell m block E hm he hmJ hM hnonneg hinv
  change
    (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset,
      if Erdos821.P4Count.probePoints block m ⊆ S ∧
          Disjoint (Erdos821.P4Count.tailPoints J) S then E S else 0) ≤
      (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
        ∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset, E S
  have hleft :
      (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset,
        if Erdos821.P4Count.probePoints block m ⊆ S ∧
            Disjoint (Erdos821.P4Count.tailPoints J) S then E S else 0) =
        ∑ A ∈ (Finset.univ : Finset
            (Erdos821.P4Count.RowFamily s (J + ell))),
          if Erdos821.P4Count.selectedRows block m A then
            E (Erdos821.P4Count.rowsToFinset A) else 0 := by
    apply Erdos821.P4Count.sum_powerset_eq_rows
    intro S hS
    rw [Erdos821.P4Count.rowsToFinset_finsetToRows]
    let hs := Erdos821.P4Count.selectedRows_iff block m S
    by_cases hp : Erdos821.P4Count.probePoints block m ⊆ S ∧
        Disjoint (Erdos821.P4Count.tailPoints J) S
    · have hq := hs.mp hp
      simp [hp, hq]
    · have hq : ¬ Erdos821.P4Count.selectedRows block m
          (Erdos821.P4Count.finsetToRows S) := by
        intro hq
        exact hp (hs.mpr hq)
      simp [hp, hq]
  have htotal :
      (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset, E S) =
        ∑ A ∈ (Finset.univ : Finset
            (Erdos821.P4Count.RowFamily s (J + ell))),
          E (Erdos821.P4Count.rowsToFinset A) := by
    apply Erdos821.P4Count.sum_powerset_eq_rows
    intro S hS
    exact congrArg E
      (Erdos821.P4Count.rowsToFinset_finsetToRows S).symm
  have hfamily :
      (∑ A ∈ (Finset.univ : Finset
          (Erdos821.P4Count.RowFamily s (J + ell))),
        if Erdos821.P4Count.selectedRows block m A then
          E (Erdos821.P4Count.rowsToFinset A) else 0) ≤
        (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ A ∈ (Finset.univ : Finset
              (Erdos821.P4Count.RowFamily s (J + ell))),
            E (Erdos821.P4Count.rowsToFinset A) := by
    let fsel : Erdos821.P4Count.RowFamily s (J + ell) → ℝ := fun A =>
      if Erdos821.P4Count.selectedRows block m A then
        E (Erdos821.P4Count.rowsToFinset A) else 0
    let ftotal : Erdos821.P4Count.RowFamily s (J + ell) → ℝ := fun A =>
      E (Erdos821.P4Count.rowsToFinset A)
    change (∑ A ∈ (Finset.univ : Finset
          (Erdos821.P4Count.RowFamily s (J + ell))), fsel A) ≤
        (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ A ∈ (Finset.univ : Finset
            (Erdos821.P4Count.RowFamily s (J + ell))), ftotal A
    calc
      (∑ A ∈ (Finset.univ : Finset
          (Erdos821.P4Count.RowFamily s (J + ell))), fsel A) =
        ∑ k : Fin s → Fin (J + ell + 1),
          ∑ A ∈ Erdos821.P4Count.profileFinset k, fsel A :=
            Erdos821.P4Count.sum_eq_profileFibers fsel
      _ ≤
        ∑ k : Fin s → Fin (J + ell + 1),
          (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
            ∑ A ∈ Erdos821.P4Count.profileFinset k, ftotal A := by
              apply Finset.sum_le_sum
              intro k hk
              simpa [fsel, ftotal] using
                Erdos821.P4Count.profileContribution_le E hnonneg hinv
                  block m hm he hmJ hM k
      _ = (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ k : Fin s → Fin (J + ell + 1),
            ∑ A ∈ Erdos821.P4Count.profileFinset k, ftotal A := by
              rw [Finset.mul_sum]
      _ = (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ A ∈ (Finset.univ : Finset
              (Erdos821.P4Count.RowFamily s (J + ell))), ftotal A := by
              rw [← Erdos821.P4Count.sum_eq_profileFibers ftotal]
  rw [hleft, htotal]
  exact hfamily

end

-- Source module Erdos821.P4Proj.Invariance
section
set_option autoImplicit false
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Proj
open Erdos821.P4Probe

noncomputable section

variable {s M : ℕ} {α : Fin s → Type} [∀ g, Fintype (α g)]

local instance rowSiteDecidableEq' (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _

/-- Pushforward action of a row permutation on flat samples. -/
def rowPush (π : Fin s → Equiv.Perm (Fin M))
    (y : ProductSample (FlatAlphabet α M)) : ProductSample (FlatAlphabet α M) :=
  fun z => y ((rowPermutation s M π).symm z)

/-- The pushforward action is bijective. -/
def rowSampleEquiv (π : Fin s → Equiv.Perm (Fin M)) :
    ProductSample (FlatAlphabet α M) ≃ ProductSample (FlatAlphabet α M) where
  toFun y := rowPush (s := s) (M := M) (α := α) π y
  invFun y := fun z => y ((rowPermutation s M π) z)
  left_inv y := by
    funext ⟨g, i⟩
    show y (g, (π g).symm ((π g) i)) = y (g, i)
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    funext ⟨g, i⟩
    show y (g, (π g) ((π g).symm i)) = y (g, i)
    rw [Equiv.apply_symm_apply]

/-- Flat weights are constant along row permutations. -/
lemma flatWeight_pushforward (w : ∀ g, α g → ℝ)
    (π : Fin s → Equiv.Perm (Fin M)) (y : ProductSample (FlatAlphabet α M)) :
    productWeight (flatWeight w) (rowPush (s := s) (M := M) (α := α) π y) =
      productWeight (flatWeight w) y := by
  exact Equiv.prod_comp (rowPermutation s M π).symm
    (fun j => (flatWeight w) j (y j))

/-- A symmetric source stays invariant under row-permutation pushforward. -/
lemma symmetric_pushforward_invariant
    (f : ProbeSample α M → ℂ)
    (hsym : ∀ (π : Fin s → Equiv.Perm (Fin M)) x,
      f (fun g i => x g (π g i)) = f x)
    (π : Fin s → Equiv.Perm (Fin M)) (y : ProductSample (FlatAlphabet α M)) :
    (fun y => f (flattenRows.symm y)) (rowPush (s := s) (M := M) (α := α) π y) =
      (fun y => f (flattenRows.symm y)) y := by
  show f (flattenRows.symm (rowPush (s := s) (M := M) (α := α) π y)) =
    f (flattenRows.symm y)
  have hx : flattenRows.symm (rowPush (s := s) (M := M) (α := α) π y) =
      fun g i => (flattenRows.symm y) g ((π g).symm i) := by
    funext g i
    rfl
  rw [hx]
  exact hsym (fun g => (π g).symm) _

/-- Membership in a row-permuted Finset unfolds through the inverse. -/
lemma mem_map_rowPerm (π : Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) (z : RowSite s M) :
    z ∈ S.map (rowPermutation s M π).toEmbedding ↔
      (rowPermutation s M π).symm z ∈ S := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨a, ha, heq⟩
    have hba : a = (rowPermutation s M π).symm z := by
      rw [← heq]
      exact (Equiv.symm_apply_apply _ _).symm
    rw [hba] at ha
    exact ha
  · intro h
    exact Finset.mem_map.mpr
      ⟨_, h, Equiv.apply_symm_apply _ _⟩

/-- Mixing commutes with row-permutation pushforward over mapped sets. -/
lemma mix_pushforward (π : Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M))
    (x y : ProductSample (FlatAlphabet α M)) :
    mixCoords (S.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y) =
      rowPush (s := s) (M := M) (α := α) π (mixCoords S x y) := by
  funext ⟨g, i⟩
  have hiff : ((g, i) ∈ S.map (rowPermutation s M π).toEmbedding) ↔
      ((rowPermutation s M π).symm (g, i) ∈ S) :=
    mem_map_rowPerm π S (g, i)
  by_cases hz : (g, i) ∈ S.map (rowPermutation s M π).toEmbedding
  · have hS : (rowPermutation s M π).symm (g, i) ∈ S := hiff.mp hz
    have h1 : mixCoords (S.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y) (g, i) =
        (rowPush (s := s) (M := M) (α := α) π y) (g, i) := by
      simp only [mixCoords]
      exact if_pos hz
    have h2 : (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) =
        y ((rowPermutation s M π).symm (g, i)) := by
      simp only [mixCoords]
      exact if_pos hS
    have h3 : (rowPush (s := s) (M := M) (α := α) π (mixCoords S x y)) (g, i) =
        (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) := rfl
    have h4 : (rowPush (s := s) (M := M) (α := α) π y) (g, i) =
        y ((rowPermutation s M π).symm (g, i)) := rfl
    rw [h1, h3, h2, ← h4]
  · have hS : (rowPermutation s M π).symm (g, i) ∉ S :=
      fun h => hz (hiff.mpr h)
    have h1 : mixCoords (S.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y) (g, i) =
        (rowPush (s := s) (M := M) (α := α) π x) (g, i) := by
      simp only [mixCoords]
      exact if_neg hz
    have h2 : (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) =
        x ((rowPermutation s M π).symm (g, i)) := by
      simp only [mixCoords]
      exact if_neg hS
    have h3 : (rowPush (s := s) (M := M) (α := α) π (mixCoords S x y)) (g, i) =
        (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) := rfl
    have h4 : (rowPush (s := s) (M := M) (α := α) π x) (g, i) =
        x ((rowPermutation s M π).symm (g, i)) := rfl
    rw [h1, h3, h2, ← h4]

/-- Averaging over a mapped set pulls back through row permutations. -/
lemma avg_pullback (w : ∀ g, α g → ℝ)
    (π : Fin s → Equiv.Perm (Fin M))
    (U : Finset (RowSite s M)) (G : ProductSample (FlatAlphabet α M) → ℂ)
    (x : ProductSample (FlatAlphabet α M)) :
    productAverage (flatWeight w) (U.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π x) =
      productAverage (flatWeight w) U
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) x := by
  unfold productAverage
  symm
  apply Fintype.sum_equiv (rowSampleEquiv (s := s) (M := M) (α := α) π)
  intro y'
  show (productWeight (flatWeight w) y' : ℂ) *
      (fun z => G (rowPush (s := s) (M := M) (α := α) π z))
        (mixCoords U x y') =
    (productWeight (flatWeight w)
        (rowPush (s := s) (M := M) (α := α) π y') : ℂ) *
      G (mixCoords (U.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y'))
  rw [flatWeight_pushforward, mix_pushforward]

/-- Mapping by `σ.symm` then `σ` is the identity on finsets. -/
lemma map_symm_map (π : Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) :
    (S.map (rowPermutation s M π).symm.toEmbedding).map
      (rowPermutation s M π).toEmbedding = S := by
  ext a
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨b, hb_mem, hb_eq⟩
    rcases Finset.mem_map.mp hb_mem with ⟨c, hc, hc_eq⟩
    have hb_eq' : (rowPermutation s M π) b = a := hb_eq
    have hc_eq' : (rowPermutation s M π).symm c = b := hc_eq
    rw [← hc_eq'] at hb_eq'
    have h0 : (rowPermutation s M π)
        ((rowPermutation s M π).symm c) = c :=
      Equiv.apply_symm_apply _ _
    have hca : c = a := h0.symm.trans hb_eq'
    rwa [hca] at hc
  · intro ha
    exact Finset.mem_map.mpr ⟨(rowPermutation s M π).symm a,
      Finset.mem_map.mpr ⟨a, ha, rfl⟩, Equiv.apply_symm_apply _ _⟩

/-- Mapping by `σ` then `σ.symm` is the identity on finsets. -/
lemma map_map_symm (π : Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) :
    (S.map (rowPermutation s M π).toEmbedding).map
      (rowPermutation s M π).symm.toEmbedding = S := by
  ext a
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨b, hb_mem, hb_eq⟩
    rcases Finset.mem_map.mp hb_mem with ⟨c, hc, hc_eq⟩
    have hb_eq' : (rowPermutation s M π).symm b = a := hb_eq
    have hc_eq' : (rowPermutation s M π) c = b := hc_eq
    rw [← hc_eq'] at hb_eq'
    have h0 : (rowPermutation s M π).symm
        ((rowPermutation s M π) c) = c :=
      Equiv.symm_apply_apply _ _
    have hca : c = a := h0.symm.trans hb_eq'
    rwa [hca] at hc
  · intro ha
    exact Finset.mem_map.mpr ⟨(rowPermutation s M π) a,
      Finset.mem_map.mpr ⟨a, ha, rfl⟩, Equiv.symm_apply_apply _ _⟩

/-- Full projection pulls back through row permutations. -/
lemma full_pullback (w : ∀ g, α g → ℝ)
    (π : Fin s → Equiv.Perm (Fin M))
    (I : Finset (RowSite s M)) (G : ProductSample (FlatAlphabet α M) → ℂ)
    (x : ProductSample (FlatAlphabet α M)) :
    productFull (flatWeight w) (I.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π x) =
      productFull (flatWeight w) I
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) x := by
  unfold productFull
  symm
  refine Finset.sum_bij (fun V _ => V.map (rowPermutation s M π).toEmbedding)
    ?_ ?_ ?_ ?_
  · intro V hV
    simp only [Finset.mem_powerset] at hV ⊢
    exact Finset.map_subset_map.mpr hV
  · intro V₁ _ V₂ _ hEq
    have hsub12 : V₁.map (rowPermutation s M π).toEmbedding ⊆
        V₂.map (rowPermutation s M π).toEmbedding := by
      rw [hEq]
    have h12 : V₁ ⊆ V₂ :=
      Finset.map_subset_map.mp hsub12
    have hsub21 : V₂.map (rowPermutation s M π).toEmbedding ⊆
        V₁.map (rowPermutation s M π).toEmbedding := by
      rw [← hEq]
    have h21 : V₂ ⊆ V₁ :=
      Finset.map_subset_map.mp hsub21
    exact Finset.Subset.antisymm h12 h21
  · intro U hU
    simp only [Finset.mem_powerset] at hU
    refine ⟨U.map (rowPermutation s M π).symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_powerset]
      have hsub : U.map (rowPermutation s M π).symm.toEmbedding ⊆
          (I.map (rowPermutation s M π).toEmbedding).map
            (rowPermutation s M π).symm.toEmbedding :=
        Finset.map_subset_map.mpr hU
      rwa [map_map_symm] at hsub
    · exact map_symm_map π U
  · intro V hV
    have hcard : (V.map (rowPermutation s M π).toEmbedding).card = V.card :=
      Finset.card_map _
    rw [hcard]
    congr 1
    exact (avg_pullback w π V G x).symm

/-- Complement of a mapped set is the mapped complement (relative to `univ`). -/
lemma univ_sdiff_map (π : Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) :
    (Finset.univ \ S.map (rowPermutation s M π).toEmbedding) =
      (Finset.univ \ S).map (rowPermutation s M π).toEmbedding := by
  ext z
  have h1 : z ∈ Finset.univ \ S.map (rowPermutation s M π).toEmbedding ↔
      z ∉ S.map (rowPermutation s M π).toEmbedding := by
    simp
  have h2 : z ∈ (Finset.univ \ S).map (rowPermutation s M π).toEmbedding ↔
      (rowPermutation s M π).symm z ∉ S := by
    rw [mem_map_rowPerm]
    simp
  exact h1.trans ((mem_map_rowPerm π S z).not.trans h2.symm)

/-- ANOVA components pull back through row permutations. -/
lemma anova_pullback (w : ∀ g, α g → ℝ)
    (π : Fin s → Equiv.Perm (Fin M))
    (S : Finset (RowSite s M)) (G : ProductSample (FlatAlphabet α M) → ℂ)
    (x : ProductSample (FlatAlphabet α M)) :
    productAnova (flatWeight w) Finset.univ
        (S.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π x) =
      productAnova (flatWeight w) Finset.univ S
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) x := by
  unfold productAnova
  have hcompl : (Finset.univ \ S.map (rowPermutation s M π).toEmbedding) =
      (Finset.univ \ S).map (rowPermutation s M π).toEmbedding :=
    univ_sdiff_map π S
  rw [hcompl]
  have hcomp : (fun z => productAverage (flatWeight w)
      ((Finset.univ \ S).map (rowPermutation s M π).toEmbedding) G
      (rowPush (s := s) (M := M) (α := α) π z)) =
      productAverage (flatWeight w) (Finset.univ \ S)
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) := by
    funext y
    exact avg_pullback w π (Finset.univ \ S) G y
  calc productFull (flatWeight w) (S.map (rowPermutation s M π).toEmbedding)
        (productAverage (flatWeight w)
          ((Finset.univ \ S).map (rowPermutation s M π).toEmbedding) G)
        (rowPush (s := s) (M := M) (α := α) π x)
      = productFull (flatWeight w) S
        (fun z => productAverage (flatWeight w)
          ((Finset.univ \ S).map (rowPermutation s M π).toEmbedding) G
          (rowPush (s := s) (M := M) (α := α) π z))
        x := full_pullback w π S _ _
    _ = productFull (flatWeight w) S
        (productAverage (flatWeight w) (Finset.univ \ S)
          (fun z => G (rowPush (s := s) (M := M) (α := α) π z))) x := by
        rw [hcomp]

/-- Symmetric ANOVA energies are invariant under row permutations. -/
lemma anova_energy_invariant (w : ∀ g, α g → ℝ)
    (f : ProbeSample α M → ℂ)
    (hsym : ∀ (π : Fin s → Equiv.Perm (Fin M)) x,
      f (fun g i => x g (π g i)) = f x)
    (π : Fin s → Equiv.Perm (Fin M)) (S : Finset (RowSite s M)) :
    productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ
          (S.map (rowPermutation s M π).toEmbedding)
          (fun y => f (flattenRows.symm y))) =
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ S
          (fun y => f (flattenRows.symm y))) := by
  let G : ProductSample (FlatAlphabet α M) → ℂ :=
    fun y => f (flattenRows.symm y)
  have hG : (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) = G := by
    funext y
    exact symmetric_pushforward_invariant f hsym π y
  have hpoint : ∀ y, productAnova (flatWeight w) Finset.univ
      (S.map (rowPermutation s M π).toEmbedding) G
      (rowPush (s := s) (M := M) (α := α) π y) =
      productAnova (flatWeight w) Finset.univ S G y := by
    intro y
    have h := anova_pullback (s := s) (M := M) (α := α) w π S G y
    rwa [hG] at h
  unfold productSqNorm
  symm
  apply Fintype.sum_equiv (rowSampleEquiv (s := s) (M := M) (α := α) π)
  intro y
  show productWeight (flatWeight w) y *
      ‖productAnova (flatWeight w) Finset.univ S G y‖ ^ 2 =
    productWeight (flatWeight w) (rowPush (s := s) (M := M) (α := α) π y) *
      ‖productAnova (flatWeight w) Finset.univ
        (S.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π y)‖ ^ 2
  rw [flatWeight_pushforward, hpoint]

end
end Erdos821.P4Proj

/-- The exclusive row-symmetry fact: ANOVA energies are invariant. -/
theorem Erdos821.P4Probe.RowAnovaInvariantTask_proof :
    Erdos821.P4Probe.RowAnovaInvariantTask := by
  intro s M α _ w f hsym π S
  exact Erdos821.P4Proj.anova_energy_invariant w f hsym π S

/-- The full symmetric component task follows from counting + invariance. -/
theorem Erdos821.P4Probe.SymmetricFullComponentTask_proof :
    Erdos821.P4Probe.SymmetricFullComponentTask :=
  Erdos821.P4Probe.symmetricFullComponentTask_of_counting
    Erdos821.P4Probe.ProbeCountingTask_proof
    Erdos821.P4Probe.RowAnovaInvariantTask_proof

end

-- Source module Erdos821.S34.IdealFiniteAssembly
section
set_option autoImplicit false

namespace Erdos821.S34Core

/-- The final package reduced to the three pure finite tasks, with all
analytic comparison input and construction parameter choices discharged. -/
theorem ideal_inputs_of_finite_tasks
    (hcount : P4Probe.ProbeCountingTask)
    (hinvariant : P4Probe.RowAnovaInvariantTask)
    (hcancel : P4Probe.FiniteProbeCancellationTask) : Blueprint.IdealInputs :=
  ideal_inputs_of_probe (P4Probe.symmetricProbeTask_of_finite
    (P4Probe.symmetricFullComponentTask_of_counting hcount hinvariant) hcancel)

theorem ideal_inputs_of_remaining_tasks
    (hinvariant : P4Probe.RowAnovaInvariantTask)
    (hcancel : P4Probe.FiniteProbeCancellationTask) : Blueprint.IdealInputs :=
  ideal_inputs_of_finite_tasks P4Probe.ProbeCountingTask_proof hinvariant hcancel

theorem ideal_inputs_of_cancellation_task
    (hcancel : P4Probe.FiniteProbeCancellationTask) : Blueprint.IdealInputs :=
  ideal_inputs_of_remaining_tasks P4Probe.RowAnovaInvariantTask_proof hcancel

end Erdos821.S34Core

end

-- Source module Erdos821.P4Probe.Probability
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

lemma graph_mu_pos (P : PrimeGroups) (g : P.Group) (hV : 0 < P.V g)
    (p : P.Prime g) : 0 < P.mu g p := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast (P.prime g p.val p.property).pos
  exact inv_pos.mpr (mul_pos hV hp)

lemma graph_mu_sum (P : PrimeGroups) (g : P.Group) (hV : 0 < P.V g) :
    ∑ p : P.Prime g, P.mu g p = 1 := by
  have hs : ∑ p : P.Prime g, (p.val : ℝ)⁻¹ = P.V g := by
    change (∑ p ∈ (P.primes g).attach, (p.val : ℝ)⁻¹) =
      ∑ p ∈ P.primes g, (p : ℝ)⁻¹
    exact Finset.sum_attach (P.primes g) (fun p : ℕ => (p : ℝ)⁻¹)
  simp only [PrimeGroups.mu, mul_inv_rev]
  rw [← Finset.sum_mul, hs, mul_inv_cancel₀ hV.ne']

lemma idealMass_pos (P : PrimeGroups) (M : ℕ) (hV : ∀ g, 0 < P.V g)
    (a : P.BigLabels M) : 0 < P.idealMass a := by
  apply Finset.prod_pos
  intro g _
  exact Finset.prod_pos (fun i _ => graph_mu_pos P g.val (hV g.val) (a g i))

lemma idealMass_sum (P : PrimeGroups) (M : ℕ) (hV : ∀ g, 0 < P.V g) :
    ∑ a : P.BigLabels M, P.idealMass a = 1 := by
  unfold PrimeGroups.idealMass
  trans ∏ g : P.BigGroup, ∑ a : Fin M → P.Prime g.val, ∏ i, P.mu g.val (a i)
  · exact (Fintype.prod_sum (fun (g : P.BigGroup) (a : Fin M → P.Prime g.val) =>
      ∏ i, P.mu g.val (a i))).symm
  apply Finset.prod_eq_one
  intro g _
  trans ∏ _i : Fin M, ∑ a : P.Prime g.val, P.mu g.val a
  · exact (Fintype.prod_sum (fun (_i : Fin M) (a : P.Prime g.val) => P.mu g.val a)).symm
  · simp only [graph_mu_sum P g.val (hV g.val), Finset.prod_const_one]

lemma bigAuxMass_sum {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (hV : ∀ g, 0 < P.V g) : ∑ u : P.BigAux J, ν.bigAuxMass u = 1 :=
  idealMass_sum P J hV

lemma idealMass_act (P : PrimeGroups) {M : ℕ} (π : P.BigPermutations M)
    (a : P.BigLabels M) : P.idealMass (P.actBig π a) = P.idealMass a := by
  unfold PrimeGroups.idealMass PrimeGroups.actBig
  apply Finset.prod_congr rfl
  intro g _
  exact Equiv.prod_comp (π g) (fun i => P.mu g.val (a g i))

/-- Weighted Cauchy–Schwarz for conditional L2 norms on shared labels. -/
lemma weighted_sqrt_cauchy {β : Type*} [Fintype β]
    (w a b : β → ℝ) (hw : ∀ z, 0 ≤ w z) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) :
    (∑ z, w z * Real.sqrt (a z) * Real.sqrt (b z)) ≤
      Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z) := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun z => w z * Real.sqrt (a z) * Real.sqrt (b z))
    (f := fun z => w z * a z) (g := fun z => w z * b z)
    (fun z _ => mul_nonneg (hw z) (ha z))
    (fun z _ => mul_nonneg (hw z) (hb z))
    (fun z _ => le_of_eq (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (ha z), Real.sq_sqrt (hb z)]
      ring))
  have hsa : 0 ≤ ∑ z, w z * a z := Finset.sum_nonneg (fun z _ => mul_nonneg (hw z) (ha z))
  have hsb : 0 ≤ ∑ z, w z * b z := Finset.sum_nonneg (fun z _ => mul_nonneg (hw z) (hb z))
  have hsq : (Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z)) ^ 2 =
      (∑ z, w z * a z) * (∑ z, w z * b z) := by
    rw [mul_pow, Real.sq_sqrt hsa, Real.sq_sqrt hsb]
  have hn : 0 ≤ Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z) := by positivity
  nlinarith

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.RawLabels
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

def splitBigLabels (P : PrimeGroups) (J ell : ℕ) :
    P.BigLabels (J + ell) ≃ P.BigLabels J × P.BigLabels ell where
  toFun a := (fun g i => a g (Fin.castAdd ell i), fun g i => a g (Fin.natAdd J i))
  invFun a := fun g => Fin.addCases (a.1 g) (a.2 g)
  left_inv a := by
    funext g i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv a := by
    apply Prod.ext <;> funext g i <;> simp

lemma idealMass_split (P : PrimeGroups) (J ell : ℕ) (a : P.BigLabels (J + ell)) :
    P.idealMass a = P.idealMass ((splitBigLabels P J ell a).1) *
      P.idealMass ((splitBigLabels P J ell a).2) := by
  unfold PrimeGroups.idealMass
  simp only [Fin.prod_univ_add]
  rw [Finset.prod_mul_distrib]
  rfl

lemma raw_shared_iff {P : PrimeGroups} {J ell m : ℕ} (g : P.Group) (i : Fin (J + ell)) :
    (rawPattern P J ell m).shared g i ↔ i.val < J := by
  constructor
  · rintro ⟨j, hj, _⟩
    have h := congrArg Fin.val hj
    exact h ▸ j.isLt
  · intro hi
    refine ⟨⟨i.val, hi⟩, ?_, ?_⟩
    · apply Fin.ext
      rfl
    · simp [rawPattern]

lemma raw_matches_prefix {P : PrimeGroups} {J ell m : ℕ}
    (a b : P.BigLabels (J + ell)) :
    (rawPattern P J ell m).matchesBig a b ↔
      (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1 := by
  constructor
  · intro h
    funext g j
    exact h g (Fin.castAdd ell j) ((raw_shared_iff g.val _).mpr j.isLt)
  · intro h g i hi
    have hj : i.val < J := (raw_shared_iff g.val i).mp hi
    let j : Fin J := ⟨i.val, hj⟩
    have he : Fin.castAdd ell j = i := by apply Fin.ext; rfl
    have hv := congrFun (congrFun h g) j
    change a g (Fin.castAdd ell j) = b g (Fin.castAdd ell j) at hv
    rwa [he] at hv

lemma raw_freshMass_tail {P : PrimeGroups} {J ell m : ℕ} (b : P.BigLabels (J + ell)) :
    (rawPattern P J ell m).freshMass b = P.idealMass ((splitBigLabels P J ell b).2) := by
  unfold Pattern.freshMass PrimeGroups.idealMass
  apply Finset.prod_congr rfl
  intro g _
  rw [Fin.prod_univ_add]
  have hp : (∏ i : Fin J, if (rawPattern P J ell m).shared g.val (Fin.castAdd ell i)
      then (1 : ℝ) else P.mu g.val (b g (Fin.castAdd ell i))) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [if_pos ((raw_shared_iff g.val _).mpr i.isLt)]
  rw [hp, one_mul]
  apply Finset.prod_congr rfl
  intro i _
  have hi : ¬(rawPattern P J ell m).shared g.val (Fin.natAdd J i) := by
    rw [raw_shared_iff]
    change ¬J + i.val < J
    omega
  rw [if_neg hi]
  rfl

def prefixProduct {P : PrimeGroups} {J : ℕ} (a : P.BigLabels J) : ℕ :=
  ∏ g, ∏ i, (a g i).val

lemma raw_DBig_prefix {P : PrimeGroups} {J ell m : ℕ}
    (a : P.BigLabels (J + ell)) (u : P.BigAux J) :
    (rawPattern P J ell m).DBig a u = prefixProduct ((splitBigLabels P J ell a).1) := by
  unfold Pattern.DBig prefixProduct
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  simp only [rawPattern, Finset.notMem_empty, ite_false]
  rfl

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.FinitePairing
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

lemma weighted_pair_le {β : Type*} [Fintype β]
    (w : β → ℝ) (hw : ∀ z, 0 ≤ w z) (f g multiplier : β → ℂ)
    (hm : ∀ z, ‖multiplier z‖ ≤ 1) :
    ‖∑ z, (w z : ℂ) * star (f z) * g z * multiplier z‖ ≤
      Real.sqrt (∑ z, w z * ‖f z‖ ^ 2) * Real.sqrt (∑ z, w z * ‖g z‖ ^ 2) := by
  have hcs := weighted_sqrt_cauchy w (fun z => ‖f z‖ ^ 2) (fun z => ‖g z‖ ^ 2)
    hw (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hc : (∑ z, w z * ‖f z‖ * ‖g z‖) ≤
      Real.sqrt (∑ z, w z * ‖f z‖ ^ 2) * Real.sqrt (∑ z, w z * ‖g z‖ ^ 2) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hcs
  calc
    _ ≤ ∑ z, ‖(w z : ℂ) * star (f z) * g z * multiplier z‖ := norm_sum_le _ _
    _ ≤ ∑ z, w z * ‖f z‖ * ‖g z‖ := by
      apply Finset.sum_le_sum
      intro z _
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw z)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hm z)
        (mul_nonneg (mul_nonneg (hw z) (norm_nonneg _)) (norm_nonneg _))
    _ ≤ _ := hc

def finiteRestrict {β : Type*} (s : Finset β) (f : β → ℂ) (z : β) : ℂ :=
  if z ∈ s then f z else 0

lemma finiteRestrict_sqNorm {β : Type*} [Fintype β] (w : β → ℝ)
    (s : Finset β) (f : β → ℂ) :
    (∑ z, w z * ‖finiteRestrict s f z‖ ^ 2) = ∑ z ∈ s, w z * ‖f z‖ ^ 2 := by
  simp only [finiteRestrict, apply_ite, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    mul_ite, mul_zero]
  simpa using Finset.sum_ite_mem (Finset.univ : Finset β) s (fun z => w z * ‖f z‖ ^ 2)

lemma normBound_of_full_pair {β : Type*} [Fintype β] (w : β → ℝ)
    (K : β → β → ℂ) (C : ℝ)
    (hK : ∀ f g : β → ℂ,
      ‖∑ a, ∑ b, (w a : ℂ) * star (f a) * K a b * g b‖ ≤
        C * Real.sqrt (∑ a, w a * ‖f a‖ ^ 2) * Real.sqrt (∑ b, w b * ‖g b‖ ^ 2)) :
    NormBound w K C := by
  intro s t f g
  have h := hK (finiteRestrict s f) (finiteRestrict t g)
  rw [finiteRestrict_sqNorm, finiteRestrict_sqNorm] at h
  have hp : (∑ a, ∑ b, (w a : ℂ) * star (finiteRestrict s f a) * K a b * finiteRestrict t g b) =
      ∑ a ∈ s, ∑ b ∈ t, (w a : ℂ) * star (f a) * K a b * g b := by
    simp only [finiteRestrict, apply_ite, star_zero, mul_ite, ite_mul, mul_zero, zero_mul]
    simp
  rw [hp] at h
  exact h

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.FiniteSchur
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

lemma finite_schur {β : Type*} [Fintype β] (mass : β → ℝ) (K : β → β → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hrow : ∀ a, ∑ b, ‖K a b‖ ≤ C)
    (hcol : ∀ b, ∑ a, mass a * ‖K a b‖ ≤ C * mass b) :
    NormBound mass K C := by
  apply normBound_of_full_pair
  intro f g
  let w : β × β → ℝ := fun z => mass z.1 * ‖K z.1 z.2‖
  have hw : ∀ z, 0 ≤ w z := fun z => mul_nonneg (hm z.1) (norm_nonneg _)
  have hu : (∑ z : β × β, w z * ‖f z.1‖ ^ 2) ≤ C * ∑ a, mass a * ‖f a‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    dsimp [w]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    calc
      (∑ b, mass a * ‖K a b‖ * ‖f a‖ ^ 2) =
          mass a * ‖f a‖ ^ 2 * ∑ b, ‖K a b‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ mass a * ‖f a‖ ^ 2 * C :=
        mul_le_mul_of_nonneg_left (hrow a) (mul_nonneg (hm a) (sq_nonneg _))
      _ = _ := by ring
  have hv : (∑ z : β × β, w z * ‖g z.2‖ ^ 2) ≤ C * ∑ b, mass b * ‖g b‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp [w]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    calc
      (∑ a, mass a * ‖K a b‖ * ‖g b‖ ^ 2) =
          (∑ a, mass a * ‖K a b‖) * ‖g b‖ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ (C * mass b) * ‖g b‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hcol b) (sq_nonneg _)
      _ = _ := by ring
  have hcs := weighted_sqrt_cauchy w (fun z => ‖f z.1‖ ^ 2) (fun z => ‖g z.2‖ ^ 2)
    hw (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hnorm : ‖∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
      ∑ z : β × β, w z * Real.sqrt (‖f z.1‖ ^ 2) * Real.sqrt (‖g z.2‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ ∑ a, ∑ b, ‖(mass a : ℂ) * star (f a) * K a b * g b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hm a), w]
        ring
  have hNF : 0 ≤ ∑ a, mass a * ‖f a‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _))
  have hNG : 0 ≤ ∑ b, mass b * ‖g b‖ ^ 2 :=
    Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _))
  calc
    _ ≤ Real.sqrt (∑ z : β × β, w z * ‖f z.1‖ ^ 2) *
        Real.sqrt (∑ z : β × β, w z * ‖g z.2‖ ^ 2) := hnorm.trans hcs
    _ ≤ Real.sqrt (C * ∑ a, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (C * ∑ b, mass b * ‖g b‖ ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hC]
      calc
        _ = (Real.sqrt C) ^ 2 * Real.sqrt (∑ a, mass a * ‖f a‖ ^ 2) *
            Real.sqrt (∑ b, mass b * ‖g b‖ ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt hC]

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.RawKernel
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

def rawTransition (P : PrimeGroups) (J ell : ℕ)
    (a b : P.BigLabels (J + ell)) : ℝ :=
  if (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1
    then P.idealMass ((splitBigLabels P J ell b).2) else 0

lemma rawTransition_nonneg (P : PrimeGroups) (J ell : ℕ) (hV : ∀ g, 0 < P.V g)
    (a b : P.BigLabels (J + ell)) : 0 ≤ rawTransition P J ell a b := by
  unfold rawTransition
  split_ifs
  · exact (idealMass_pos P ell hV _).le
  · exact le_rfl

lemma rawTransition_row (P : PrimeGroups) (J ell : ℕ) (hV : ∀ g, 0 < P.V g)
    (a : P.BigLabels (J + ell)) : ∑ b, rawTransition P J ell a b = 1 := by
  trans ∑ z : P.BigLabels J × P.BigLabels ell,
    if (splitBigLabels P J ell a).1 = z.1 then P.idealMass z.2 else 0
  · apply Fintype.sum_equiv (splitBigLabels P J ell)
    intro b
    rfl
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp
    exact idealMass_sum P ell hV

lemma rawTransition_column (P : PrimeGroups) (J ell : ℕ) (hV : ∀ g, 0 < P.V g)
    (b : P.BigLabels (J + ell)) :
    (∑ a, P.idealMass a * rawTransition P J ell a b) = P.idealMass b := by
  trans ∑ z : P.BigLabels J × P.BigLabels ell,
    P.idealMass z.1 * P.idealMass z.2 *
      (if z.1 = (splitBigLabels P J ell b).1 then P.idealMass ((splitBigLabels P J ell b).2) else 0)
  · apply Fintype.sum_equiv (splitBigLabels P J ell)
    intro a
    rw [idealMass_split P J ell a]
    rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [mul_ite, mul_zero]
    simp
    rw [← Finset.sum_mul, ← Finset.mul_sum, idealMass_sum P ell hV, mul_one]
    exact (idealMass_split P J ell b).symm

lemma imaginaryPower_norm (n : ℕ) (ζ : ℝ) : ‖imaginaryPower n ζ‖ = 1 := by
  unfold imaginaryPower
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add, mul_one, Real.exp_zero]

lemma phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

def rawPrefixKernel (P : PrimeGroups) (J ell : ℕ) (θ ζ : ℝ)
    (a b : P.BigLabels (J + ell)) : ℂ :=
  (rawTransition P J ell a b : ℂ) *
    imaginaryPower (prefixProduct ((splitBigLabels P J ell a).1)) ζ *
    phase (θ * prefixProduct ((splitBigLabels P J ell a).1))

lemma rawPrefixKernel_norm (P : PrimeGroups) (J ell : ℕ) (hV : ∀ g, 0 < P.V g)
    (θ ζ : ℝ) (a b : P.BigLabels (J + ell)) :
    ‖rawPrefixKernel P J ell θ ζ a b‖ = rawTransition P J ell a b := by
  simp only [rawPrefixKernel, norm_mul, imaginaryPower_norm, phase_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rawTransition_nonneg P J ell hV a b)]

lemma rawPrefixKernel_normBound (P : PrimeGroups) (J ell : ℕ) (hV : ∀ g, 0 < P.V g)
    (θ ζ : ℝ) :
    NormBound (P.idealMass (M := J + ell)) (rawPrefixKernel P J ell θ ζ) 1 := by
  apply finite_schur _ _ 1 (fun a => (idealMass_pos P (J + ell) hV a).le) (by norm_num)
  · intro a
    simp only [rawPrefixKernel_norm P J ell hV θ ζ]
    exact (rawTransition_row P J ell hV a).le
  · intro b
    simp only [rawPrefixKernel_norm P J ell hV θ ζ, one_mul]
    exact (rawTransition_column P J ell hV b).le

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.RawModel
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

def rawFamily (F : FixedData) (P : PrimeGroups) (J m : ℕ) : Family F P J m where
  count := 1
  pattern := fun _ => rawPattern P J F.ell m

lemma rawModel_idealRaw_eq (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ) (a b : P.BigLabels (J + F.ell)) :
    ((rawFamily F P J m).model 1 ζ).idealRaw θ a b = rawPrefixKernel P J F.ell θ ζ a b := by
  have hcoef (u : P.BigAux J) : (rawPattern P J F.ell m).coefficient a b u = 1 := rfl
  have hs : (∑ u : P.BigAux J, ((rawPattern P J F.ell m).bigAuxMass u : ℂ)) = 1 := by
    exact_mod_cast bigAuxMass_sum (rawPattern P J F.ell m) hV
  dsimp only [rawFamily, Family.model, Model.idealRaw]
  simp only [Fin.sum_univ_one, raw_matches_prefix, raw_freshMass_tail, raw_DBig_prefix, hcoef, mul_one]
  unfold rawPrefixKernel rawTransition
  by_cases hp : (splitBigLabels P J F.ell a).1 = (splitBigLabels P J F.ell b).1
  · simp only [hp, ite_true, Complex.ofReal_mul]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hs, one_mul]
  · simp [hp]

lemma rawModel_normBound (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ) :
    NormBound (P.idealMass (M := J + F.ell))
      (((rawFamily F P J m).model 1 ζ).idealRaw θ) 1 := by
  have hk : (((rawFamily F P J m).model 1 ζ).idealRaw θ) =
      rawPrefixKernel P J F.ell θ ζ := by
    funext a b
    exact rawModel_idealRaw_eq F P J m hV θ ζ a b
  rw [hk]
  exact rawPrefixKernel_normBound P J F.ell hV θ ζ

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.PatternBridgeTasks
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

def bigCoordinateAverage (P : PrimeGroups) (M : ℕ)
    (S : P.BigGroup → Finset (Fin M)) (f : P.BigLabels M → ℂ) (a : P.BigLabels M) : ℂ :=
  ∑ y, (P.idealMass y : ℂ) * f (fun g i => if i ∈ S g then y g i else a g i)

def patternSideCoordinates {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (g : P.BigGroup) : Finset (Fin (J + ell)) :=
  if block g = side then (ν.changed g.val).image ν.slot else ∅

def onePatternFamily (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (ν : Pattern P J F.ell m) : Family F P J m where
  count := 1
  pattern := fun _ => ν

def idealFullPair {P : PrimeGroups} {M : ℕ} (K : P.BigLabels M → P.BigLabels M → ℂ)
    (f g : P.BigLabels M → ℂ) : ℂ :=
  ∑ a, ∑ b, (P.idealMass a : ℂ) * star (f a) * K a b * g b

def idealVectorNorm (P : PrimeGroups) (M : ℕ) (f : P.BigLabels M → ℂ) : ℝ :=
  Real.sqrt (∑ a, P.idealMass a * ‖f a‖ ^ 2)

/-- Exact one-pattern conditional comparison bridge, before permutations.
The signed comparison has coefficient -sigma KA KB. Average the unused
source A coordinates and target B coordinates. Condition on all shared
first-J coordinates, whose positive product C changes frequency to theta*C
and contributes a unit Mellin factor. Identify selectedCellMass with the
analytic free-tuple cellMass by unused-coordinate integration; all required
side counts are positive and <=m. Apply LocalComparison, then weighted
Cauchy--Schwarz over shared labels. Generic marginal/CS helpers are already
proved in P4Probe; no projection/cardinality/symmetry proof is needed. -/
def PatternComparisonBridgeTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ ε : ℝ)
    (c : ProbeChoice P m block),
    (∀ g, 0 < P.V g) → 0 ≤ ε → LocalComparison P m Q h ξ ζ ε →
    ∀ f g : P.BigLabels (J + F.ell) → ℂ,
    let ν : Pattern P J F.ell m := signedPattern hj block Q h ξ c
    let sigma := (-1 : ℂ) ^ (∑ j, (ν.changed j).card)
    let fA := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block false) f
    let gB := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block true) g
    ‖idealFullPair (((onePatternFamily F P J m ν).model 1 ζ).idealRaw θ) f g +
      sigma * idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ) fA gB‖ ≤
      ε * idealVectorNorm P (J + F.ell) f * idealVectorNorm P (J + F.ell) g

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.RawAssembly
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

lemma probeFamily_idealRaw_eq (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ : ℝ)
    (a b : P.BigLabels (J + F.ell)) :
    ((probeFamily F P J m hj block Q h ξ).model 1 ζ).idealRaw θ a b =
      ((rawFamily F P J m).model 1 ζ).idealRaw θ a b +
      ∑ c : ProbeChoice P m block,
        ((onePatternFamily F P J m (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ a b := by
  let term : Pattern P J F.ell m → ℂ := fun ν =>
    ∑ u : P.BigAux J, if ν.matchesBig a b then
      ((ν.bigAuxMass u * ν.freshMass b : ℝ) : ℂ) * ν.coefficient a b u *
        imaginaryPower (ν.DBig a u) ζ * phase (θ * ν.DBig a u) else 0
  change (∑ v, term ((probeFamily F P J m hj block Q h ξ).pattern v)) = _
  calc
    _ = ∑ c : Option (ProbeChoice P m block), term (match c with
        | none => rawPattern P J F.ell m
        | some c => signedPattern hj block Q h ξ c) := by
      apply Fintype.sum_equiv (Fintype.equivFin (Option (ProbeChoice P m block))).symm
      intro v
      rfl
    _ = _ := by
      rw [Fintype.sum_option]
      change term (rawPattern P J F.ell m) + ∑ c, term (signedPattern hj block Q h ξ c) =
        (∑ _v : Fin 1, term (rawPattern P J F.ell m)) +
        ∑ c, ∑ _v : Fin 1, term (signedPattern hj block Q h ξ c)
      simp only [Fin.sum_univ_one]

lemma idealFullPair_add {P : PrimeGroups} {M : ℕ}
    (K H : P.BigLabels M → P.BigLabels M → ℂ) (f g : P.BigLabels M → ℂ) :
    idealFullPair (fun a b => K a b + H a b) f g =
      idealFullPair K f g + idealFullPair H f g := by
  simp [idealFullPair, mul_add, add_mul, Finset.sum_add_distrib]

lemma idealFullPair_sum {P : PrimeGroups} {M : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → P.BigLabels M → P.BigLabels M → ℂ) (f g : P.BigLabels M → ℂ) :
    idealFullPair (fun a b => ∑ i, K i a b) f g =
      ∑ i, idealFullPair (K i) f g := by
  simp only [idealFullPair, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ a, ∑ i, ∑ b, (P.idealMass a : ℂ) * star (f a) * K i a b * g b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma rawFullPair_bound (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hV : ∀ j, 0 < P.V j) (θ ζ : ℝ) (f g : P.BigLabels (J + F.ell) → ℂ) :
    ‖idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ) f g‖ ≤
      idealVectorNorm P (J + F.ell) f * idealVectorNorm P (J + F.ell) g := by
  simpa [idealFullPair, idealVectorNorm] using
    rawModel_normBound F P J m hV θ ζ Finset.univ Finset.univ f g

lemma probeFamily_fullPair_eq (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ : ℝ)
    (f g : P.BigLabels (J + F.ell) → ℂ) :
    idealFullPair (((probeFamily F P J m hj block Q h ξ).model 1 ζ).idealRaw θ) f g =
      idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ) f g +
      ∑ c : ProbeChoice P m block,
        idealFullPair (((onePatternFamily F P J m
          (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) f g := by
  have hk : ((probeFamily F P J m hj block Q h ξ).model 1 ζ).idealRaw θ =
      fun a b => ((rawFamily F P J m).model 1 ζ).idealRaw θ a b +
        ∑ c : ProbeChoice P m block, ((onePatternFamily F P J m
          (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ a b := by
    funext a b
    exact probeFamily_idealRaw_eq F P J m hj block Q h ξ θ ζ a b
  rw [hk, idealFullPair_add, idealFullPair_sum]

lemma probeFamily_comparison_bound (hbridge : PatternComparisonBridgeTask)
    (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ ε : ℝ)
    (hV : ∀ j, 0 < P.V j) (hε : 0 ≤ ε) (hLC : LocalComparison P m Q h ξ ζ ε)
    (f g : P.BigLabels (J + F.ell) → ℂ) :
    let R := ((rawFamily F P J m).model 1 ζ).idealRaw θ
    let correction := fun c : ProbeChoice P m block =>
      let ν : Pattern P J F.ell m := signedPattern hj block Q h ξ c
      (-1 : ℂ) ^ (∑ j, (ν.changed j).card) * idealFullPair R
        (bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block false) f)
        (bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block true) g)
    ‖idealFullPair (((probeFamily F P J m hj block Q h ξ).model 1 ζ).idealRaw θ) f g -
      idealFullPair R f g + ∑ c, correction c‖ ≤
      (Fintype.card (ProbeChoice P m block) : ℝ) * ε *
        idealVectorNorm P (J + F.ell) f * idealVectorNorm P (J + F.ell) g := by
  dsimp only
  rw [probeFamily_fullPair_eq]
  simp only [add_sub_cancel_left]
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ c : ProbeChoice P m block,
        ‖idealFullPair (((onePatternFamily F P J m
          (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) f g +
          (-1 : ℂ) ^ (∑ j, ((signedPattern hj block Q h ξ c : Pattern P J F.ell m).changed j).card) *
            idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ)
              (bigCoordinateAverage P (J + F.ell)
                (patternSideCoordinates (signedPattern hj block Q h ξ c) block false) f)
              (bigCoordinateAverage P (J + F.ell)
                (patternSideCoordinates (signedPattern hj block Q h ξ c) block true) g)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _c : ProbeChoice P m block,
        ε * idealVectorNorm P (J + F.ell) f * idealVectorNorm P (J + F.ell) g := by
      apply Finset.sum_le_sum
      intro c _
      exact hbridge F P J m hj block Q h ξ θ ζ ε c hV hε hLC f g
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Cancel.Symmetrize
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Cancel
open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups} {M : ℕ}

lemma actBig_inv_actBig (π : P.BigPermutations M) (a : P.BigLabels M) :
    P.actBig π⁻¹ (P.actBig π a) = a := by
  funext g i
  simp [PrimeGroups.actBig]

lemma actBig_actBig_inv (π : P.BigPermutations M) (a : P.BigLabels M) :
    P.actBig π (P.actBig π⁻¹ a) = a := by
  funext g i
  simp [PrimeGroups.actBig]

lemma actBig_actBig (π ρ : P.BigPermutations M) (a : P.BigLabels M) :
    P.actBig π (P.actBig ρ a) = P.actBig (ρ * π) a := by
  funext g i
  simp [PrimeGroups.actBig]

/-- The action of one permutation tuple, as an equivalence of label tuples. -/
def actEquiv (π : P.BigPermutations M) : P.BigLabels M ≃ P.BigLabels M where
  toFun := P.actBig π
  invFun := P.actBig π⁻¹
  left_inv a := actBig_inv_actBig π a
  right_inv a := actBig_actBig_inv π a

/-- Permutation average of a test. -/
def symTest (P : PrimeGroups) (M : ℕ) (f : P.BigLabels M → ℂ) (a : P.BigLabels M) : ℂ :=
  ((Fintype.card (P.BigPermutations M) : ℂ))⁻¹ * ∑ π : P.BigPermutations M, f (P.actBig π a)

lemma symTest_invariant (f : P.BigLabels M → ℂ) (ρ : P.BigPermutations M)
    (a : P.BigLabels M) : symTest P M f (P.actBig ρ a) = symTest P M f a := by
  unfold symTest
  congr 1
  simp_rw [actBig_actBig]
  exact Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ (fun π => rfl)

lemma pair_transport (K : P.BigLabels M → P.BigLabels M → ℂ)
    (f g : P.BigLabels M → ℂ) (π τ : P.BigPermutations M) :
    (∑ a, ∑ b, (P.idealMass a : ℂ) * star (f a) * K (P.actBig π a) (P.actBig τ b) * g b) =
      ∑ a, ∑ b, (P.idealMass a : ℂ) * star (f (P.actBig π⁻¹ a)) * K a b *
        g (P.actBig τ⁻¹ b) := by
  apply Fintype.sum_equiv (actEquiv π)
  intro a
  apply Fintype.sum_equiv (actEquiv τ)
  intro b
  simp only [actEquiv, Equiv.coe_fn_mk, idealMass_act, actBig_inv_actBig]

lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (φ : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ x, ∑ y, φ a b x y) = ∑ x, ∑ y, ∑ a, ∑ b, φ a b x y := by
  calc
    _ = ∑ a, ∑ x, ∑ b, ∑ y, φ a b x y :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ x, ∑ a, ∑ b, ∑ y, φ a b x y := Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ y, ∑ b, φ a b x y :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = _ := Finset.sum_congr rfl (fun x _ => Finset.sum_comm)

lemma star_symTest (f : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    star (symTest P M f a) =
      ((Fintype.card (P.BigPermutations M) : ℂ))⁻¹ *
        ∑ π : P.BigPermutations M, star (f (P.actBig π a)) := by
  unfold symTest
  rw [star_mul, star_sum, mul_comm]
  congr 1
  simp

lemma symmetrized_pair (K : P.BigLabels M → P.BigLabels M → ℂ)
    (f g : P.BigLabels M → ℂ) :
    idealFullPair (fun a b => ((Fintype.card (P.BigPermutations M) : ℂ) ^ 2)⁻¹ *
        ∑ π : P.BigPermutations M, ∑ τ : P.BigPermutations M,
          K (P.actBig π a) (P.actBig τ b)) f g =
      idealFullPair K (symTest P M f) (symTest P M g) := by
  have hc2 : ((Fintype.card (P.BigPermutations M) : ℂ) ^ 2)⁻¹ =
      ((Fintype.card (P.BigPermutations M) : ℂ))⁻¹ *
        ((Fintype.card (P.BigPermutations M) : ℂ))⁻¹ := by
    rw [sq, mul_inv]
  set c : ℂ := ((Fintype.card (P.BigPermutations M) : ℂ))⁻¹ with hc
  have hL : idealFullPair (fun a b => ((Fintype.card (P.BigPermutations M) : ℂ) ^ 2)⁻¹ *
        ∑ π : P.BigPermutations M, ∑ τ : P.BigPermutations M,
          K (P.actBig π a) (P.actBig τ b)) f g =
      ∑ a, ∑ b, ∑ π : P.BigPermutations M, ∑ τ : P.BigPermutations M,
        c * c * ((P.idealMass a : ℂ) * star (f a) * K (P.actBig π a) (P.actBig τ b) * g b) := by
    unfold idealFullPair
    rw [hc2]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro π _
    apply Finset.sum_congr rfl; intro τ _
    ring
  have hR : idealFullPair K (symTest P M f) (symTest P M g) =
      ∑ a, ∑ b, ∑ π : P.BigPermutations M, ∑ τ : P.BigPermutations M,
        c * c * ((P.idealMass a : ℂ) * star (f (P.actBig π a)) * K a b *
          g (P.actBig τ b)) := by
    unfold idealFullPair
    simp only [star_symTest]
    unfold symTest
    rw [← hc]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro π _
    apply Finset.sum_congr rfl; intro τ _
    ring
  rw [hL, hR]
  conv_lhs => rw [sum4_swap]
  conv_rhs => rw [sum4_swap]
  have hX : ∀ π τ : P.BigPermutations M,
      (∑ a, ∑ b, c * c * ((P.idealMass a : ℂ) * star (f a) *
        K (P.actBig π a) (P.actBig τ b) * g b)) =
      ∑ a, ∑ b, c * c * ((P.idealMass a : ℂ) * star (f (P.actBig π⁻¹ a)) * K a b *
          g (P.actBig τ⁻¹ b)) := by
    intro π τ
    have h := congrArg (fun z => c * c * z) (pair_transport K f g π τ)
    simpa only [Finset.mul_sum] using h
  refine (Finset.sum_congr rfl (fun π _ => Finset.sum_congr rfl (fun τ _ => hX π τ))).trans ?_
  apply Fintype.sum_equiv (Equiv.inv (P.BigPermutations M))
  intro π
  apply Fintype.sum_equiv (Equiv.inv (P.BigPermutations M))
  intro τ
  rfl

lemma symTest_sqNorm_le (hV : ∀ g, 0 < P.V g) (f : P.BigLabels M → ℂ) :
    (∑ a, P.idealMass a * ‖symTest P M f a‖ ^ 2) ≤ ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
  set N : ℕ := Fintype.card (P.BigPermutations M) with hN
  have hNpos : (0 : ℝ) < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  have hpt : ∀ a, ‖symTest P M f a‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ π : P.BigPermutations M, ‖f (P.actBig π a)‖ ^ 2 := by
    intro a
    have h1 : ‖symTest P M f a‖ ≤ (N : ℝ)⁻¹ * ∑ π : P.BigPermutations M, ‖f (P.actBig π a)‖ := by
      unfold symTest
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have h2 : (∑ π : P.BigPermutations M, ‖f (P.actBig π a)‖) ^ 2 ≤
        (N : ℝ) * ∑ π : P.BigPermutations M, ‖f (P.actBig π a)‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (P.BigPermutations M)))
        (f := fun π => ‖f (P.actBig π a)‖)
      simpa [hN] using this
    calc ‖symTest P M f a‖ ^ 2
        ≤ ((N : ℝ)⁻¹ * ∑ π : P.BigPermutations M, ‖f (P.actBig π a)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (N : ℝ)⁻¹ ^ 2 * (∑ π : P.BigPermutations M, ‖f (P.actBig π a)‖) ^ 2 := by ring
      _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ π : P.BigPermutations M, ‖f (P.actBig π a)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  have hmass : ∀ a, 0 ≤ P.idealMass a := fun a => (idealMass_pos P M hV a).le
  calc (∑ a, P.idealMass a * ‖symTest P M f a‖ ^ 2)
      ≤ ∑ a, P.idealMass a * ((N : ℝ)⁻¹ * ∑ π : P.BigPermutations M, ‖f (P.actBig π a)‖ ^ 2) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hmass a))
    _ = (N : ℝ)⁻¹ * ∑ π : P.BigPermutations M, ∑ a, P.idealMass a * ‖f (P.actBig π a)‖ ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro π _
        apply Finset.sum_congr rfl; intro a _
        ring
    _ = (N : ℝ)⁻¹ * ∑ _π : P.BigPermutations M, ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
        congr 1
        apply Finset.sum_congr rfl; intro π _
        apply Fintype.sum_equiv (actEquiv π)
        intro a
        simp only [actEquiv, Equiv.coe_fn_mk, idealMass_act]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
        field_simp

lemma symTest_norm_le (hV : ∀ g, 0 < P.V g) (f : P.BigLabels M → ℂ) :
    idealVectorNorm P M (symTest P M f) ≤ idealVectorNorm P M f :=
  Real.sqrt_le_sqrt (symTest_sqNorm_le hV f)

end
end Erdos821.P4Cancel

end

-- Source module Erdos821.P4Probe.ProbeContraction
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

lemma productProbeProjection_tail_fixed (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I : Finset ι) (f : ProductSample α → ℂ) :
    productAverage w tail (productProbeProjection w tail I f) = productProbeProjection w tail I f := by
  unfold productProbeProjection
  rw [← productFull_average_commute w hsum I tail, productAverage_idempotent w hsum tail]

lemma productProbeProjection_idempotent (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I : Finset ι) (f : ProductSample α → ℂ) :
    productProbeProjection w tail I (productProbeProjection w tail I f) =
      productProbeProjection w tail I f := by
  unfold productProbeProjection
  rw [← productFull_average_commute w hsum I tail,
    productAverage_idempotent w hsum tail, productFull_idempotent w hsum I]

lemma productProbeProjection_duality (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I : Finset ι) (f g : ProductSample α → ℂ) :
    productPair w f (productProbeProjection w tail I g) =
      productPair w (productProbeProjection w tail I f) g := by
  unfold productProbeProjection
  rw [productFull_duality]
  have h : productPair w (productFull w I f) (productAverage w tail g) =
      productPair w (productAverage w tail (productFull w I f)) g :=
    productAverage_duality w tail (productFull w I f) g
  rw [h, ← productFull_average_commute w hsum I tail]

lemma productProbeProjection_energy_split (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productProbeProjection w tail I f x) +
      productSqNorm w (productProbeProjection w tail I f) = productSqNorm w f := by
  have hfg := productProbeProjection_duality w hsum tail I f
    (productProbeProjection w tail I f)
  rw [productProbeProjection_idempotent w hsum tail I f] at hfg
  have hgf := (productProbeProjection_duality w hsum tail I f f).symm.trans hfg
  have h := productPair_sub_sub w f (productProbeProjection w tail I f)
  rw [hfg, hgf] at h
  have hre := congrArg Complex.re h
  simp only [productPair_self_re, Complex.sub_re, Complex.add_re] at hre
  linarith

lemma productProbeProjection_sqNorm_le (w : ∀ i, α i → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hsum : ∀ i, ∑ a, w i a = 1)
    (tail I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (productProbeProjection w tail I f) ≤ productSqNorm w f := by
  have he := productProbeProjection_energy_split w hsum tail I f
  have hn := productSqNorm_nonneg w hw (fun x => f x - productProbeProjection w tail I f x)
  linarith

lemma productProbeProjection_complement_sqNorm_le (w : ∀ i, α i → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hsum : ∀ i, ∑ a, w i a = 1)
    (tail I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productProbeProjection w tail I f x) ≤ productSqNorm w f := by
  have he := productProbeProjection_energy_split w hsum tail I f
  have hn := productSqNorm_nonneg w hw (productProbeProjection w tail I f)
  linarith

lemma productProbeProjection_average_complement_sqNorm_le (w : ∀ i, α i → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hsum : ∀ i, ∑ a, w i a = 1)
    (tail I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => productAverage w tail f x -
      productProbeProjection w tail I f x) ≤ productSqNorm w f := by
  have h := productProbeProjection_complement_sqNorm_le w hw hsum tail I
    (productAverage w tail f)
  have hid : productProbeProjection w tail I (productAverage w tail f) =
      productProbeProjection w tail I f := by
    unfold productProbeProjection
    rw [productAverage_idempotent w hsum tail]
  rw [hid] at h
  exact h.trans (productAverage_sqNorm_le w hw hsum tail f)

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.BigAveraging
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

abbrev BigSite (P : PrimeGroups) (M : ℕ) := P.BigGroup × Fin M
abbrev BigAlphabet (P : PrimeGroups) (M : ℕ) : BigSite P M → Type := fun z => P.Prime z.1.val

local instance bigSiteDecidableEq (P : PrimeGroups) (M : ℕ) : DecidableEq (BigSite P M) := Classical.decEq _

def flattenBig (P : PrimeGroups) (M : ℕ) : P.BigLabels M ≃ ProductSample (BigAlphabet P M) where
  toFun a := fun z => a z.1 z.2
  invFun a := fun g i => a (g, i)
  left_inv _ := rfl
  right_inv _ := rfl

def bigFlatWeight (P : PrimeGroups) (M : ℕ) : ∀ z : BigSite P M, BigAlphabet P M z → ℝ :=
  fun z p => P.mu z.1.val p

def bigFlatSet (P : PrimeGroups) (M : ℕ) (S : P.BigGroup → Finset (Fin M)) : Finset (BigSite P M) :=
  Finset.univ.filter (fun z => z.2 ∈ S z.1)

lemma bigFlatWeight_eq (P : PrimeGroups) (M : ℕ) (a : P.BigLabels M) :
    productWeight (bigFlatWeight P M) (flattenBig P M a) = P.idealMass a := by
  exact Fintype.prod_prod_type (fun z : BigSite P M => P.mu z.1.val (a z.1 z.2))

lemma bigFlat_sqNorm (P : PrimeGroups) (M : ℕ) (f : P.BigLabels M → ℂ) :
    productSqNorm (bigFlatWeight P M) (fun a => f ((flattenBig P M).symm a)) =
      ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
  unfold productSqNorm
  symm
  apply Fintype.sum_equiv (flattenBig P M)
  intro a
  rw [bigFlatWeight_eq]
  simp [flattenBig]

lemma bigFlat_average (P : PrimeGroups) (M : ℕ) (S : P.BigGroup → Finset (Fin M))
    (f : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    productAverage (bigFlatWeight P M) (bigFlatSet P M S)
      (fun y => f ((flattenBig P M).symm y)) (flattenBig P M a) =
      bigCoordinateAverage P M S f a := by
  unfold productAverage bigCoordinateAverage
  symm
  apply Fintype.sum_equiv (flattenBig P M)
  intro y
  rw [bigFlatWeight_eq]
  have he : (fun g i => if i ∈ S g then y g i else a g i) =
      (flattenBig P M).symm (mixCoords (bigFlatSet P M S) (flattenBig P M a) (flattenBig P M y)) := by
    funext g i
    by_cases hi : i ∈ S g <;> simp [flattenBig, mixCoords, bigFlatSet, hi]
  exact congrArg (fun z => (P.idealMass y : ℂ) * f z) he

lemma bigCoordinateAverage_sqNorm_le (P : PrimeGroups) (M : ℕ) (hV : ∀ g, 0 < P.V g)
    (S : P.BigGroup → Finset (Fin M)) (f : P.BigLabels M → ℂ) :
    (∑ a, P.idealMass a * ‖bigCoordinateAverage P M S f a‖ ^ 2) ≤
      ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
  have h := productAverage_sqNorm_le (bigFlatWeight P M)
    (fun z p => (graph_mu_pos P z.1.val (hV z.1.val) p).le)
    (fun z => graph_mu_sum P z.1.val (hV z.1.val)) (bigFlatSet P M S)
    (fun a => f ((flattenBig P M).symm a))
  rw [bigFlat_sqNorm] at h
  have hf : productAverage (bigFlatWeight P M) (bigFlatSet P M S)
      (fun y => f ((flattenBig P M).symm y)) =
      (fun y => bigCoordinateAverage P M S f ((flattenBig P M).symm y)) := by
    funext y
    have h' := bigFlat_average P M S f ((flattenBig P M).symm y)
    simpa only [Equiv.apply_symm_apply] using h'
  rw [hf, bigFlat_sqNorm] at h
  exact h

lemma bigCoordinateAverage_norm_le (P : PrimeGroups) (M : ℕ) (hV : ∀ g, 0 < P.V g)
    (S : P.BigGroup → Finset (Fin M)) (f : P.BigLabels M → ℂ) :
    idealVectorNorm P M (bigCoordinateAverage P M S f) ≤ idealVectorNorm P M f :=
  Real.sqrt_le_sqrt (bigCoordinateAverage_sqNorm_le P M hV S f)

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.BigDuality
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

local instance (P : PrimeGroups) (M : ℕ) : DecidableEq (BigSite P M) := Classical.decEq _

lemma bigCoordinateAverage_star (P : PrimeGroups) (M : ℕ)
    (S : P.BigGroup → Finset (Fin M)) (f : P.BigLabels M → ℂ) :
    bigCoordinateAverage P M S (fun x => star (f x)) =
      fun x => star (bigCoordinateAverage P M S f x) := by
  funext x
  simp only [bigCoordinateAverage, star_sum, star_mul, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

lemma bigCoordinateAverage_duality (P : PrimeGroups) (M : ℕ)
    (S : P.BigGroup → Finset (Fin M)) (f g : P.BigLabels M → ℂ) :
    (∑ a, (P.idealMass a : ℂ) * star (f a) * bigCoordinateAverage P M S g a) =
      ∑ a, (P.idealMass a : ℂ) * star (bigCoordinateAverage P M S f a) * g a := by
  let ff : ProductSample (BigAlphabet P M) → ℂ := fun x => f ((flattenBig P M).symm x)
  let gg : ProductSample (BigAlphabet P M) → ℂ := fun x => g ((flattenBig P M).symm x)
  have hl : (∑ a, (P.idealMass a : ℂ) * star (f a) * bigCoordinateAverage P M S g a) =
      ∑ x : ProductSample (BigAlphabet P M), (productWeight (bigFlatWeight P M) x : ℂ) *
        star (ff x) * productAverage (bigFlatWeight P M) (bigFlatSet P M S) gg x := by
    apply Fintype.sum_equiv (flattenBig P M)
    intro a
    rw [bigFlatWeight_eq, bigFlat_average]
    simp [ff, gg]
  have hr : (∑ a, (P.idealMass a : ℂ) * star (bigCoordinateAverage P M S f a) * g a) =
      ∑ x : ProductSample (BigAlphabet P M), (productWeight (bigFlatWeight P M) x : ℂ) *
        star (productAverage (bigFlatWeight P M) (bigFlatSet P M S) ff x) * gg x := by
    apply Fintype.sum_equiv (flattenBig P M)
    intro a
    rw [bigFlatWeight_eq, bigFlat_average]
    simp [ff, gg]
  rw [hl, hr]
  exact productAverage_duality (bigFlatWeight P M) (bigFlatSet P M S) ff gg

lemma idealFullPair_source_average (P : PrimeGroups) (M : ℕ)
    (S : P.BigGroup → Finset (Fin M)) (K : P.BigLabels M → P.BigLabels M → ℂ)
    (hK : ∀ b, bigCoordinateAverage P M S (fun a => K a b) = fun a => K a b)
    (f g : P.BigLabels M → ℂ) :
    idealFullPair K (bigCoordinateAverage P M S f) g = idealFullPair K f g := by
  unfold idealFullPair
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have h := bigCoordinateAverage_duality P M S f (fun a => K a b)
  rw [hK b] at h
  exact congrArg (fun z => z * g b) h.symm

lemma idealFullPair_target_average (P : PrimeGroups) (M : ℕ)
    (S : P.BigGroup → Finset (Fin M)) (H : P.BigLabels M → P.BigLabels M → ℂ)
    (hH : ∀ a, bigCoordinateAverage P M S (H a) = H a)
    (f g : P.BigLabels M → ℂ) :
    idealFullPair (fun a b => (P.idealMass b : ℂ) * H a b) f
      (bigCoordinateAverage P M S g) =
        idealFullPair (fun a b => (P.idealMass b : ℂ) * H a b) f g := by
  unfold idealFullPair
  apply Finset.sum_congr rfl
  intro a _
  have h := bigCoordinateAverage_duality P M S (fun b => star (H a b)) g
  rw [bigCoordinateAverage_star, hH a] at h
  simp only [star_star] at h
  simpa only [Finset.mul_sum, mul_assoc] using
    congrArg (fun z => (P.idealMass a : ℂ) * star (f a) * z) h

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.RawTailPairing
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

def tailCoordinates (P : PrimeGroups) (J ell : ℕ) : P.BigGroup → Finset (Fin (J + ell)) :=
  fun _ => Finset.univ.filter (fun i => J ≤ i.val)

lemma tailMix_prefix (P : PrimeGroups) (J ell : ℕ) (a y : P.BigLabels (J + ell)) :
    (splitBigLabels P J ell (fun g i =>
      if i ∈ tailCoordinates P J ell g then y g i else a g i)).1 =
        (splitBigLabels P J ell a).1 := by
  funext g i
  simp [splitBigLabels, tailCoordinates, not_le_of_gt i.isLt]

lemma tailAverage_prefix_function (P : PrimeGroups) (J ell : ℕ)
    (hV : ∀ g, 0 < P.V g) (F : P.BigLabels J → ℂ) :
    bigCoordinateAverage P (J + ell) (tailCoordinates P J ell)
      (fun a => F ((splitBigLabels P J ell a).1)) =
        fun a => F ((splitBigLabels P J ell a).1) := by
  funext a
  unfold bigCoordinateAverage
  simp_rw [tailMix_prefix]
  have ht : (∑ y : P.BigLabels (J + ell), (P.idealMass y : ℂ)) = 1 := by
    exact_mod_cast idealMass_sum P (J + ell) hV
  rw [← Finset.sum_mul, ht, one_mul]

def rawPrefixDensity (P : PrimeGroups) (J ell : ℕ) (θ ζ : ℝ)
    (a b : P.BigLabels (J + ell)) : ℂ :=
  if (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1 then
    (P.idealMass ((splitBigLabels P J ell a).1) : ℂ)⁻¹ *
      imaginaryPower (prefixProduct ((splitBigLabels P J ell a).1)) ζ *
      phase (θ * prefixProduct ((splitBigLabels P J ell a).1))
  else 0

lemma rawPrefixKernel_eq_targetMass (P : PrimeGroups) (J ell : ℕ)
    (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ) (a b : P.BigLabels (J + ell)) :
    rawPrefixKernel P J ell θ ζ a b = (P.idealMass b : ℂ) * rawPrefixDensity P J ell θ ζ a b := by
  by_cases hp : (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1
  · have hμ : (P.idealMass ((splitBigLabels P J ell a).1) : ℂ) ≠ 0 := by
      exact_mod_cast (idealMass_pos P J hV ((splitBigLabels P J ell a).1)).ne'
    simp only [rawPrefixKernel, rawTransition, rawPrefixDensity, hp, ite_true]
    rw [idealMass_split P J ell b, ← hp]
    simp only [Complex.ofReal_mul]
    field_simp
  · simp [rawPrefixKernel, rawTransition, rawPrefixDensity, hp]

lemma rawFullPair_tail_average (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ) (f g : P.BigLabels (J + F.ell) → ℂ) :
    idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ) f g =
      idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ)
        (bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell) f)
        (bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell) g) := by
  have hk : ((rawFamily F P J m).model 1 ζ).idealRaw θ = rawPrefixKernel P J F.ell θ ζ := by
    funext a b
    exact rawModel_idealRaw_eq F P J m hV θ ζ a b
  rw [hk]
  have hs : ∀ b, bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell)
      (fun a => rawPrefixKernel P J F.ell θ ζ a b) = fun a => rawPrefixKernel P J F.ell θ ζ a b := by
    intro b
    simpa [rawPrefixKernel, rawTransition, mul_ite, ite_mul] using
      tailAverage_prefix_function P J F.ell hV (fun p =>
        ((if p = (splitBigLabels P J F.ell b).1 then
          P.idealMass ((splitBigLabels P J F.ell b).2) else 0 : ℝ) : ℂ) *
          imaginaryPower (prefixProduct p) ζ * phase (θ * prefixProduct p))
  have ht : ∀ a, bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell)
      (rawPrefixDensity P J F.ell θ ζ a) = rawPrefixDensity P J F.ell θ ζ a := by
    intro a
    exact tailAverage_prefix_function P J F.ell hV (fun p =>
      if (splitBigLabels P J F.ell a).1 = p then
        (P.idealMass ((splitBigLabels P J F.ell a).1) : ℂ)⁻¹ *
          imaginaryPower (prefixProduct ((splitBigLabels P J F.ell a).1)) ζ *
          phase (θ * prefixProduct ((splitBigLabels P J F.ell a).1)) else 0)
  calc
    _ = idealFullPair (rawPrefixKernel P J F.ell θ ζ)
        (bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell) f) g :=
      (idealFullPair_source_average P (J + F.ell) (tailCoordinates P J F.ell) _ hs f g).symm
    _ = _ := by
      have hd : rawPrefixKernel P J F.ell θ ζ =
          fun a b => (P.idealMass b : ℂ) * rawPrefixDensity P J F.ell θ ζ a b := by
        funext a b
        exact rawPrefixKernel_eq_targetMass P J F.ell hV θ ζ a b
      rw [hd]
      exact (idealFullPair_target_average P (J + F.ell) (tailCoordinates P J F.ell)
        _ ht _ g).symm

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.PairingSums
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

lemma idealFullPair_sum_source {P : PrimeGroups} {M : ℕ} {ι : Type*}
    (K : P.BigLabels M → P.BigLabels M → ℂ) (V : Finset ι)
    (c : ι → ℂ) (f : ι → P.BigLabels M → ℂ) (g : P.BigLabels M → ℂ) :
    idealFullPair K (fun a => ∑ i ∈ V, c i * f i a) g =
      ∑ i ∈ V, star (c i) * idealFullPair K (f i) g := by
  unfold idealFullPair
  simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  let term := fun (a b : P.BigLabels M) (i : ι) =>
    (P.idealMass a : ℂ) * (star (f i a) * star (c i)) * K a b * g b
  change (∑ a, ∑ b, ∑ i ∈ V, term a b i) = _
  calc
    _ = ∑ a, ∑ i ∈ V, ∑ b, term a b i := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ i ∈ V, ∑ a, ∑ b, term a b i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp [term]
      ring

lemma idealFullPair_sum_target {P : PrimeGroups} {M : ℕ} {ι : Type*}
    (K : P.BigLabels M → P.BigLabels M → ℂ) (V : Finset ι)
    (c : ι → ℂ) (f : P.BigLabels M → ℂ) (g : ι → P.BigLabels M → ℂ) :
    idealFullPair K f (fun b => ∑ i ∈ V, c i * g i b) =
      ∑ i ∈ V, c i * idealFullPair K f (g i) := by
  unfold idealFullPair
  simp only [Finset.mul_sum]
  let term := fun (a b : P.BigLabels M) (i : ι) =>
    (P.idealMass a : ℂ) * star (f a) * K a b * (c i * g i b)
  change (∑ a, ∑ b, ∑ i ∈ V, term a b i) = _
  calc
    _ = ∑ a, ∑ i ∈ V, ∑ b, term a b i := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ i ∈ V, ∑ a, ∑ b, term a b i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp [term]
      ring

lemma idealFullPair_sub_source {P : PrimeGroups} {M : ℕ}
    (K : P.BigLabels M → P.BigLabels M → ℂ) (f h g : P.BigLabels M → ℂ) :
    idealFullPair K (fun a => f a - h a) g = idealFullPair K f g - idealFullPair K h g := by
  simp [idealFullPair, star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma idealFullPair_sum_both {P : PrimeGroups} {M : ℕ} {ι κ : Type*}
    (K : P.BigLabels M → P.BigLabels M → ℂ) (V : Finset ι) (W : Finset κ)
    (c : ι → ℂ) (d : κ → ℂ)
    (f : ι → P.BigLabels M → ℂ) (g : κ → P.BigLabels M → ℂ) :
    idealFullPair K (fun a => ∑ i ∈ V, c i * f i a) (fun b => ∑ j ∈ W, d j * g j b) =
      ∑ i ∈ V, ∑ j ∈ W, star (c i) * d j * idealFullPair K (f i) (g j) := by
  rw [idealFullPair_sum_source]
  apply Finset.sum_congr rfl
  intro i _
  rw [idealFullPair_sum_target, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma idealFullPair_sub_target {P : PrimeGroups} {M : ℕ}
    (K : P.BigLabels M → P.BigLabels M → ℂ) (f g h : P.BigLabels M → ℂ) :
    idealFullPair K f (fun b => g b - h b) = idealFullPair K f g - idealFullPair K f h := by
  simp [idealFullPair, mul_sub, Finset.sum_sub_distrib]

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Cancel.Flat
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Cancel
open Blueprint.Graph P4Probe

noncomputable section

/-! Transport of big label tuples to the flat row world `Fin s × Fin M`
used by `SymmetricFullComponentTask` and `RowBridge`. -/

local instance (priority := high) rowSiteDecEq (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _

variable (P : PrimeGroups) (M : ℕ)

abbrev rowCount : ℕ := Fintype.card P.BigGroup

def rowEquiv : Fin (rowCount P) ≃ P.BigGroup := (Fintype.equivFin P.BigGroup).symm
attribute [irreducible] rowEquiv

abbrev rowAlpha : Fin (rowCount P) → Type := fun g => P.Prime (rowEquiv P g).val

def rowW : ∀ g, rowAlpha P g → ℝ := fun g p => P.mu (rowEquiv P g).val p

abbrev FlatSample := ProductSample (FlatAlphabet (rowAlpha P) M)

abbrev flatW : ∀ z : RowSite (rowCount P) M, FlatAlphabet (rowAlpha P) M z → ℝ :=
  flatWeight (rowW P)

def toRows : P.BigLabels M ≃ ProbeSample (rowAlpha P) M :=
  (Equiv.piCongrLeft (fun h : P.BigGroup => Fin M → P.Prime h.val) (rowEquiv P)).symm

def toFlat : P.BigLabels M ≃ FlatSample P M := (toRows P M).trans flattenRows

variable {P M}

@[simp] lemma toRows_apply (a : P.BigLabels M) (g : Fin (rowCount P)) (i : Fin M) :
    toRows P M a g i = a (rowEquiv P g) i := by
  simp [toRows, Equiv.piCongrLeft_symm_apply]

@[simp] lemma toRows_symm_apply (x : ProbeSample (rowAlpha P) M) (g : Fin (rowCount P)) :
    (toRows P M).symm x (rowEquiv P g) = x g := by
  simp [toRows, Equiv.piCongrLeft_apply_apply]

@[simp] lemma toFlat_apply (a : P.BigLabels M) (z : RowSite (rowCount P) M) :
    toFlat P M a z = a (rowEquiv P z.1) z.2 := by
  simp [toFlat, flattenRows]

lemma rowW_nonneg (hV : ∀ g, 0 < P.V g) : ∀ g a, 0 ≤ rowW P g a :=
  fun g a => (graph_mu_pos P _ (hV _) a).le

lemma rowW_sum (hV : ∀ g, 0 < P.V g) : ∀ g, ∑ a, rowW P g a = 1 :=
  fun g => graph_mu_sum P _ (hV _)

lemma flatW_nonneg (hV : ∀ g, 0 < P.V g) : ∀ z a, 0 ≤ flatW P M z a :=
  fun z a => rowW_nonneg hV z.1 a

lemma flatW_sum (hV : ∀ g, 0 < P.V g) : ∀ z, ∑ a, flatW P M z a = 1 :=
  fun z => rowW_sum hV z.1

lemma rows_weight (a : P.BigLabels M) :
    sampleWeight (rowW P) (toRows P M a) = P.idealMass a := by
  unfold sampleWeight PrimeGroups.idealMass
  simp only [toRows_apply, rowW]
  exact Equiv.prod_comp (rowEquiv P) (fun g => ∏ i, P.mu g.val (a g i))

lemma flat_weight (a : P.BigLabels M) :
    productWeight (flatW P M) (toFlat P M a) = P.idealMass a := by
  rw [← rows_weight a, ← flatWeight_eq]
  rfl

/-- A test on big labels, viewed on the flat sample space. -/
def flatTest (F : P.BigLabels M → ℂ) : FlatSample P M → ℂ :=
  fun x => F ((toFlat P M).symm x)

@[simp] lemma flatTest_toFlat (F : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    flatTest F (toFlat P M a) = F a := by
  simp [flatTest]

lemma flatTest_of (H : FlatSample P M → ℂ) :
    flatTest (fun a => H (toFlat P M a)) = H := by
  funext x
  simp [flatTest]

lemma flat_sqNorm (F : P.BigLabels M → ℂ) :
    productSqNorm (flatW P M) (flatTest F) = ∑ a, P.idealMass a * ‖F a‖ ^ 2 := by
  unfold productSqNorm
  symm
  exact Fintype.sum_equiv (toFlat P M) (fun a => P.idealMass a * ‖F a‖ ^ 2)
    (fun x => productWeight (flatW P M) x * ‖flatTest F x‖ ^ 2)
    (fun a => by rw [flat_weight, flatTest_toFlat])

lemma idealVectorNorm_flat (F : P.BigLabels M → ℂ) :
    idealVectorNorm P M F = Real.sqrt (productSqNorm (flatW P M) (flatTest F)) := by
  rw [flat_sqNorm]
  rfl

/-- Mix the coordinates of a flat site set. -/
def siteMix (T : Finset (RowSite (rowCount P) M)) (a b : P.BigLabels M) : P.BigLabels M :=
  fun h i => if ((rowEquiv P).symm h, i) ∈ T then b h i else a h i

lemma toFlat_mix (T : Finset (RowSite (rowCount P) M)) (a b : P.BigLabels M) :
    mixCoords T (toFlat P M a) (toFlat P M b) = toFlat P M (siteMix T a b) := by
  funext z
  by_cases hz : z ∈ T
  · have hz' : ((rowEquiv P).symm (rowEquiv P z.1), z.2) ∈ T := by simpa using hz
    simp [mixCoords, siteMix, hz, hz']
  · have hz' : ((rowEquiv P).symm (rowEquiv P z.1), z.2) ∉ T := by simpa using hz
    simp [mixCoords, siteMix, hz, hz']

/-- Average over a flat site set, on big labels. -/
def siteAvg (T : Finset (RowSite (rowCount P) M)) (F : P.BigLabels M → ℂ)
    (a : P.BigLabels M) : ℂ :=
  ∑ b, (P.idealMass b : ℂ) * F (siteMix T a b)

lemma flat_average (T : Finset (RowSite (rowCount P) M)) (F : P.BigLabels M → ℂ)
    (a : P.BigLabels M) :
    productAverage (flatW P M) T (flatTest F) (toFlat P M a) = siteAvg T F a := by
  unfold productAverage siteAvg
  symm
  apply Fintype.sum_equiv (toFlat P M)
  intro b
  rw [flat_weight, toFlat_mix, flatTest_toFlat]

/-- Flat site set of a big-coordinate selection. -/
def siteSet (S : P.BigGroup → Finset (Fin M)) : Finset (RowSite (rowCount P) M) :=
  Finset.univ.filter (fun z => z.2 ∈ S (rowEquiv P z.1))

lemma siteAvg_siteSet (S : P.BigGroup → Finset (Fin M)) (F : P.BigLabels M → ℂ) :
    siteAvg (siteSet S) F = bigCoordinateAverage P M S F := by
  funext a
  unfold siteAvg bigCoordinateAverage
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  funext h i
  simp [siteMix, siteSet]

lemma siteAvg_empty (hV : ∀ g, 0 < P.V g) (F : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    siteAvg ∅ F a = F a := by
  unfold siteAvg
  have hm : ∀ b, siteMix (∅ : Finset (RowSite (rowCount P) M)) a b = a := by
    intro b; funext h i; simp [siteMix]
  simp only [hm]
  rw [← Finset.sum_mul]
  have ht : (∑ y : P.BigLabels M, (P.idealMass y : ℂ)) = 1 := by
    exact_mod_cast idealMass_sum P M hV
  rw [ht, one_mul]

/-- Row symmetry of a big test transports to the flat row world. -/
lemma rows_symmetric (F : P.BigLabels M → ℂ)
    (hF : ∀ (π : P.BigPermutations M) a, F (P.actBig π a) = F a)
    (π : Fin (rowCount P) → Equiv.Perm (Fin M)) (x : ProbeSample (rowAlpha P) M) :
    F ((toRows P M).symm (fun g i => x g (π g i))) = F ((toRows P M).symm x) := by
  have h : (toRows P M).symm (fun g i => x g (π g i)) =
      P.actBig (fun h => π ((rowEquiv P).symm h)) ((toRows P M).symm x) := by
    apply (toRows P M).injective
    rw [Equiv.apply_symm_apply]
    funext g i
    simp [PrimeGroups.actBig]
  rw [h, hF]

/-! The two side sets and the tail set, in the exact form of
`SymmetricFullComponentTask`. -/

def blockSet (block : P.BigGroup → Bool) (side : Bool) : Finset (Fin (rowCount P)) :=
  Finset.univ.filter (fun g => block (rowEquiv P g) = side)

def sideSites (m : ℕ) (block : P.BigGroup → Bool) (side : Bool) :
    Finset (RowSite (rowCount P) M) :=
  Finset.univ.filter (fun z : RowSite (rowCount P) M => z.1 ∈ blockSet block side ∧ z.2.val < m)

def tailSites (J ell : ℕ) : Finset (RowSite (rowCount P) (J + ell)) :=
  Finset.univ.filter (fun z : RowSite (rowCount P) (J + ell) => J ≤ z.2.val)

lemma blockSet_card (block : P.BigGroup → Bool) (side : Bool) :
    (blockSet (P := P) block side).card =
      (Finset.univ.filter (fun g : P.BigGroup => block g = side)).card := by
  unfold blockSet
  apply Finset.card_bij (fun g _ => rowEquiv P g)
  · intro g hg; simpa using hg
  · intro g _ h _ hgh; exact (rowEquiv P).injective hgh
  · intro g hg
    exact ⟨(rowEquiv P).symm g, by simpa using hg, by simp⟩

lemma siteSet_tail (J ell : ℕ) :
    siteSet (P := P) (tailCoordinates P J ell) = tailSites J ell := by
  ext z
  simp [siteSet, tailSites, tailCoordinates]

/-- Alternating full component on one side, as a big-label test. -/
def sideFull (I : Finset (RowSite (rowCount P) M)) (F : P.BigLabels M → ℂ)
    (a : P.BigLabels M) : ℂ :=
  productFull (flatW P M) I (flatTest F) (toFlat P M a)

lemma flatTest_sideFull (I : Finset (RowSite (rowCount P) M)) (F : P.BigLabels M → ℂ) :
    flatTest (sideFull I F) = productFull (flatW P M) I (flatTest F) := by
  unfold sideFull
  exact flatTest_of _

lemma sub_sideFull (hV : ∀ g, 0 < P.V g) (I : Finset (RowSite (rowCount P) M))
    (F : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    F a - sideFull I F a =
      ∑ U ∈ I.powerset.erase ∅, (-((-1 : ℂ) ^ U.card)) * siteAvg U F a := by
  unfold sideFull productFull
  simp_rw [flat_average]
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)]
  simp only [Finset.card_empty, pow_zero, one_mul, siteAvg_empty hV]
  rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

lemma sub_sideFull_norm_le (hV : ∀ g, 0 < P.V g) (I : Finset (RowSite (rowCount P) M))
    (F : P.BigLabels M → ℂ) :
    idealVectorNorm P M (fun a => F a - sideFull I F a) ≤ idealVectorNorm P M F := by
  rw [idealVectorNorm_flat, idealVectorNorm_flat]
  apply Real.sqrt_le_sqrt
  have h : flatTest (fun a => F a - sideFull I F a) =
      fun x => flatTest F x - productFull (flatW P M) I (flatTest F) x := by
    rw [← flatTest_sideFull]
    rfl
  rw [h]
  exact productFull_complement_sqNorm_le (flatW P M) (flatW_nonneg hV) (flatW_sum hV) I _

lemma tail_sideFull (hV : ∀ g, 0 < P.V g) (J ell : ℕ)
    (I : Finset (RowSite (rowCount P) (J + ell))) (F : P.BigLabels (J + ell) → ℂ) :
    bigCoordinateAverage P (J + ell) (tailCoordinates P J ell) (sideFull I F) =
      fun a => productProbeProjection (flatW P (J + ell)) (tailSites J ell) I
        (flatTest F) (toFlat P (J + ell) a) := by
  funext a
  rw [← siteAvg_siteSet, siteSet_tail, ← flat_average, flatTest_sideFull]
  unfold productProbeProjection
  rw [productFull_average_commute (flatW P (J + ell)) (flatW_sum hV)]

end
end Erdos821.P4Cancel

end
