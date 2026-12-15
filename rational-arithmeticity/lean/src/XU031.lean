module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU029
public import XU030
public import XUCommon

@[expose] public section

-- Source module Erdos821.P4Cancel.Reindex
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Cancel
open Blueprint.Graph P4Probe

noncomputable section

local instance (priority := high) rowSiteDecEq' (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _

variable {P : PrimeGroups} {J ell m : ℕ}

/-- Flat sites of one side of a probe choice. -/
def siteOf (hj : m ≤ J) (block : P.BigGroup → Bool) (c : P.BigGroup → Finset (Fin m))
    (side : Bool) : Finset (RowSite (rowCount P) (J + ell)) :=
  Finset.univ.filter (fun z : RowSite (rowCount P) (J + ell) =>
    block (rowEquiv P z.1) = side ∧
      z.2 ∈ (c (rowEquiv P z.1)).map (Fin.castLEEmb (hj.trans (Nat.le_add_right J ell))))

lemma mem_siteSet {M : ℕ} (S : P.BigGroup → Finset (Fin M)) (z : RowSite (rowCount P) M) :
    z ∈ siteSet (P := P) S ↔ z.2 ∈ S (rowEquiv P z.1) := by
  unfold siteSet
  rw [Finset.mem_filter]
  simp

lemma siteSet_patternSide (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (c : ProbeChoice P m block) (side : Bool) :
    siteSet (P := P) (M := J + ell)
      (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m) block side) =
      siteOf hj block c.val side := by
  ext z
  rw [mem_siteSet]
  simp only [siteOf, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold patternSideCoordinates
  by_cases hb : block (rowEquiv P z.1) = side
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    simp only [hb, true_and]
    show z.2 ∈ (liftChoice hj c.val (rowEquiv P z.1).val).image _ ↔ _
    rw [liftChoice_big]
    simp only [Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, hx, by rw [← hy]; rfl⟩
    · rintro ⟨x, hx, hxz⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [← hxz]; rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    simp [hb]

lemma card_filter_rows {s M : ℕ} (p : Fin s → Prop) (S : Fin s → Finset (Fin M))
    (q : RowSite s M → Prop) [DecidablePred q] (hq : ∀ z, q z ↔ p z.1 ∧ z.2 ∈ S z.1) :
    (Finset.univ.filter q).card = ∑ g, if p g then (S g).card else 0 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hp : p g
  · simp only [hq, hp, true_and, ite_true]
    rw [← Finset.card_filter, Finset.filter_univ_mem]
  · simp [hq, hp]

lemma sign_card (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (c : ProbeChoice P m block) :
    (∑ j, ((signedPattern hj block Q h ξ c : Pattern P J ell m).changed j).card) =
      (siteOf (ell := ell) hj block c.val false).card +
        (siteOf (ell := ell) hj block c.val true).card := by
  change (∑ j : P.Group, (liftChoice hj c.val j).card) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => P.big j = true)]
  have h0 : (∑ j : {j : P.Group // ¬ P.big j = true}, (liftChoice hj c.val j.val).card) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [liftChoice_small hj c.val j.val (by simpa using j.property)]
    rfl
  rw [h0, add_zero]
  have h1 : (∑ g : P.BigGroup, (liftChoice hj c.val g.val).card) =
      ∑ g : P.BigGroup, (c.val g).card := by
    apply Finset.sum_congr rfl
    intro g _
    rw [liftChoice_big, Finset.card_image_of_injective _ (Fin.castLE_injective hj)]
  refine h1.trans ?_
  unfold siteOf
  rw [card_filter_rows (fun g => block (rowEquiv P g) = false)
      (fun g => (c.val (rowEquiv P g)).map (Fin.castLEEmb (hj.trans (Nat.le_add_right J ell))))
      _ (fun z => Iff.rfl),
    card_filter_rows (fun g => block (rowEquiv P g) = true)
      (fun g => (c.val (rowEquiv P g)).map (Fin.castLEEmb (hj.trans (Nat.le_add_right J ell))))
      _ (fun z => Iff.rfl), ← Finset.sum_add_distrib]
  rw [← Equiv.sum_comp (rowEquiv P)]
  apply Finset.sum_congr rfl
  intro g _
  cases hb : block (rowEquiv P g) <;> simp

/-- Inverse of the site map: rebuild a choice from two site sets. -/
def choiceOf (hj : m ≤ J) (p : Finset (RowSite (rowCount P) (J + ell)) ×
    Finset (RowSite (rowCount P) (J + ell))) : P.BigGroup → Finset (Fin m) :=
  fun g => Finset.univ.filter (fun k : Fin m =>
    ((rowEquiv P).symm g, Fin.castLE (hj.trans (Nat.le_add_right J ell)) k) ∈ p.1 ∪ p.2)

lemma mem_siteOf (hj : m ≤ J) (block : P.BigGroup → Bool) (c : P.BigGroup → Finset (Fin m))
    (side : Bool) (z : RowSite (rowCount P) (J + ell)) :
    z ∈ siteOf hj block c side ↔ block (rowEquiv P z.1) = side ∧
      z.2 ∈ (c (rowEquiv P z.1)).map (Fin.castLEEmb (hj.trans (Nat.le_add_right J ell))) := by
  unfold siteOf
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

lemma mem_choiceOf (hj : m ≤ J) (p : Finset (RowSite (rowCount P) (J + ell)) ×
    Finset (RowSite (rowCount P) (J + ell))) (g : P.BigGroup) (k : Fin m) :
    k ∈ choiceOf hj p g ↔
      ((rowEquiv P).symm g, Fin.castLE (hj.trans (Nat.le_add_right J ell)) k) ∈ p.1 ∪ p.2 := by
  unfold choiceOf
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

lemma mem_sideSites {M : ℕ} (block : P.BigGroup → Bool) (side : Bool)
    (z : RowSite (rowCount P) M) :
    z ∈ sideSites (P := P) (M := M) m block side ↔
      block (rowEquiv P z.1) = side ∧ z.2.val < m := by
  unfold sideSites blockSet
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

lemma choice_sum (hj : m ≤ J) (block : P.BigGroup → Bool)
    (ψ : Finset (RowSite (rowCount P) (J + ell)) → Finset (RowSite (rowCount P) (J + ell)) → ℂ) :
    (∑ c : ProbeChoice P m block,
      ψ (siteOf hj block c.val false) (siteOf hj block c.val true)) =
      ∑ U ∈ (sideSites (P := P) (M := J + ell) m block false).powerset.erase ∅,
        ∑ V ∈ (sideSites (P := P) (M := J + ell) m block true).powerset.erase ∅, ψ U V := by
  have hmM : m ≤ J + ell := hj.trans (Nat.le_add_right J ell)
  rw [← Finset.sum_product']
  -- membership of the site sets
  have hsub : ∀ (c : ProbeChoice P m block) (side : Bool),
      siteOf (ell := ell) hj block c.val side ⊆ sideSites (P := P) (M := J + ell) m block side := by
    intro c side z hz
    rw [mem_siteOf, Finset.mem_map] at hz
    rw [mem_sideSites]
    obtain ⟨hb, x, _, hx⟩ := hz
    refine ⟨hb, ?_⟩
    rw [← hx]
    exact x.isLt
  have hne : ∀ (c : ProbeChoice P m block) (side : Bool),
      siteOf (ell := ell) hj block c.val side ≠ ∅ := by
    intro c side
    obtain ⟨g, hg, k, hk⟩ := c.property side
    apply Finset.nonempty_iff_ne_empty.mp
    refine ⟨((rowEquiv P).symm g, Fin.castLE hmM k), ?_⟩
    rw [mem_siteOf]
    simp only [Equiv.apply_symm_apply]
    exact ⟨hg, Finset.mem_map_of_mem _ hk⟩
  -- the inverse is a probe choice
  have hchoice : ∀ p ∈ ((sideSites (P := P) (M := J + ell) m block false).powerset.erase ∅) ×ˢ
      ((sideSites (P := P) (M := J + ell) m block true).powerset.erase ∅),
      ∀ side : Bool, ∃ g : P.BigGroup, block g = side ∧ (choiceOf hj p g).Nonempty := by
    intro p hp side
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset] at hp
    obtain ⟨⟨hU0, hU⟩, ⟨hV0, hV⟩⟩ := hp
    have key : ∀ (W : Finset (RowSite (rowCount P) (J + ell))), W ≠ ∅ →
        W ⊆ sideSites m block side → W ⊆ p.1 ∪ p.2 →
        ∃ g : P.BigGroup, block g = side ∧ (choiceOf hj p g).Nonempty := by
      intro W hW0 hW hWp
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
      have hz' := (mem_sideSites block side z).mp (hW hz)
      refine ⟨rowEquiv P z.1, hz'.1, ⟨⟨z.2.val, hz'.2⟩, ?_⟩⟩
      rw [mem_choiceOf, Equiv.symm_apply_apply]
      have : (z.1, Fin.castLE hmM ⟨z.2.val, hz'.2⟩) = z := Prod.ext rfl (Fin.ext rfl)
      rw [this]
      exact hWp hz
    cases side
    · exact key p.1 hU0 hU Finset.subset_union_left
    · exact key p.2 hV0 hV Finset.subset_union_right
  refine Finset.sum_bij'
    (fun c _ => (siteOf hj block c.val false, siteOf hj block c.val true))
    (fun p hp => ⟨choiceOf hj p, hchoice p hp⟩) ?_ ?_ ?_ ?_ ?_
  · intro c _
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset]
    exact ⟨⟨hne c false, hsub c false⟩, ⟨hne c true, hsub c true⟩⟩
  · intro p _
    exact Finset.mem_univ _
  · intro c _
    apply Subtype.ext
    funext g
    ext k
    change k ∈ choiceOf hj (siteOf hj block c.val false, siteOf hj block c.val true) g ↔ k ∈ c.val g
    rw [mem_choiceOf, Finset.mem_union, mem_siteOf, mem_siteOf]
    simp only [Equiv.apply_symm_apply]
    have hk : Fin.castLE hmM k ∈ (c.val g).map (Fin.castLEEmb hmM) ↔ k ∈ c.val g := by
      rw [← Fin.castLEEmb_apply hmM k, Finset.mem_map']
    rw [hk]
    cases block g <;> simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset] at hp
    obtain ⟨⟨_, hU⟩, ⟨_, hV⟩⟩ := hp
    have hside : ∀ (side : Bool) (W W' : Finset (RowSite (rowCount P) (J + ell))),
        W ⊆ sideSites m block side → W' ⊆ sideSites m block (!side) →
        ∀ z, (block (rowEquiv P z.1) = side ∧
          ∃ k : Fin m, ((rowEquiv P).symm (rowEquiv P z.1), Fin.castLE hmM k) ∈ W ∪ W' ∧
            Fin.castLE hmM k = z.2) ↔ z ∈ W := by
      intro side W W' hW hW' z
      simp only [Equiv.symm_apply_apply]
      constructor
      · rintro ⟨hb, k, hk, hkz⟩
        have hz : (z.1, Fin.castLE hmM k) = z := Prod.ext rfl hkz
        rw [hz] at hk
        rcases Finset.mem_union.mp hk with hk | hk
        · exact hk
        · have := (mem_sideSites block (!side) z).mp (hW' hk)
          rw [hb] at this
          cases side <;> simp at this
      · intro hz
        have hz' := (mem_sideSites block side z).mp (hW hz)
        refine ⟨hz'.1, ⟨z.2.val, hz'.2⟩, ?_, Fin.ext rfl⟩
        have : (z.1, Fin.castLE hmM ⟨z.2.val, hz'.2⟩) = z := Prod.ext rfl (Fin.ext rfl)
        rw [this]
        exact Finset.mem_union_left _ hz
    have hmem : ∀ side z, z ∈ siteOf (ell := ell) hj block (choiceOf hj p) side ↔
        (block (rowEquiv P z.1) = side ∧
          ∃ k : Fin m, ((rowEquiv P).symm (rowEquiv P z.1), Fin.castLE hmM k) ∈ p.1 ∪ p.2 ∧
            Fin.castLE hmM k = z.2) := by
      intro side z
      rw [mem_siteOf, Finset.mem_map]
      simp only [mem_choiceOf, Fin.castLEEmb_apply]
    apply Prod.ext
    · ext z
      change z ∈ siteOf (ell := ell) hj block (choiceOf hj p) false ↔ z ∈ p.1
      rw [hmem]
      exact hside false p.1 p.2 hU hV z
    · ext z
      change z ∈ siteOf (ell := ell) hj block (choiceOf hj p) true ↔ z ∈ p.2
      rw [hmem, Finset.union_comm]
      exact hside true p.2 p.1 hV hU z
  · intro c _
    rfl

/-- The signed all-choice correction is the pairing of the two side complements. -/
lemma correction_sum_eq (hV : ∀ g, 0 < P.V g) (hj : m ≤ J) (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ : ℝ) (K : P.BigLabels (J + ell) → P.BigLabels (J + ell) → ℂ)
    (F G : P.BigLabels (J + ell) → ℂ) :
    (∑ c : ProbeChoice P m block,
      (-1 : ℂ) ^ (∑ j, ((signedPattern hj block Q h ξ c : Pattern P J ell m).changed j).card) *
        idealFullPair K
          (bigCoordinateAverage P (J + ell)
            (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m)
              block false) F)
          (bigCoordinateAverage P (J + ell)
            (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m)
              block true) G)) =
      idealFullPair K
        (fun a => F a - sideFull (sideSites (P := P) (M := J + ell) m block false) F a)
        (fun b => G b - sideFull (sideSites (P := P) (M := J + ell) m block true) G b) := by
  have hl : ∀ c : ProbeChoice P m block,
      (-1 : ℂ) ^ (∑ j, ((signedPattern hj block Q h ξ c : Pattern P J ell m).changed j).card) *
        idealFullPair K
          (bigCoordinateAverage P (J + ell)
            (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m)
              block false) F)
          (bigCoordinateAverage P (J + ell)
            (patternSideCoordinates (signedPattern hj block Q h ξ c : Pattern P J ell m)
              block true) G) =
      (fun U V => (-1 : ℂ) ^ (U.card + V.card) * idealFullPair K (siteAvg U F) (siteAvg V G))
        (siteOf hj block c.val false) (siteOf hj block c.val true) := by
    intro c
    rw [sign_card, ← siteAvg_siteSet, ← siteAvg_siteSet, siteSet_patternSide,
      siteSet_patternSide]
  rw [Finset.sum_congr rfl (fun c _ => hl c)]
  refine (choice_sum hj block (fun U V =>
    (-1 : ℂ) ^ (U.card + V.card) * idealFullPair K (siteAvg U F) (siteAvg V G))).trans ?_
  have hF : (fun a => F a - sideFull (sideSites (P := P) (M := J + ell) m block false) F a) =
      fun a => ∑ U ∈ (sideSites (P := P) (M := J + ell) m block false).powerset.erase ∅,
        (-((-1 : ℂ) ^ U.card)) * siteAvg U F a := by
    funext a; exact sub_sideFull hV _ F a
  have hG : (fun b => G b - sideFull (sideSites (P := P) (M := J + ell) m block true) G b) =
      fun b => ∑ V ∈ (sideSites (P := P) (M := J + ell) m block true).powerset.erase ∅,
        (-((-1 : ℂ) ^ V.card)) * siteAvg V G b := by
    funext b; exact sub_sideFull hV _ G b
  rw [hF, hG, idealFullPair_sum_both]
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro V _
  simp only [star_neg, star_pow, star_one, pow_add]
  ring

end
end Erdos821.P4Cancel

end

-- Source module Erdos821.P4Probe.ProductMarginals
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

abbrev PartialSample (S : Finset ι) (α : ι → Type*) := ∀ i : {i // i ∈ S}, α i.val

def partialProductWeight (w : ∀ i, α i → ℝ) (S : Finset ι)
    (a : PartialSample S α) : ℝ := ∏ i, w i.val (a i)

def fillCoords (S : Finset ι) (x : ProductSample α) (a : PartialSample S α) :
    ProductSample α := fun i => if hi : i ∈ S then a ⟨i, hi⟩ else x i

lemma fillCoords_restrict (S : Finset ι) (x y : ProductSample α) :
    fillCoords S x (fun i => y i.val) = mixCoords S x y := by
  funext i
  by_cases hi : i ∈ S <;> simp [fillCoords, mixCoords, hi]

lemma productWeight_split (w : ∀ i, α i → ℝ) (S : Finset ι) (y : ProductSample α) :
    productWeight w y = partialProductWeight w S (fun i => y i.val) *
      productWeight (fun i : {i // i ∉ S} => w i.val) (fun i => y i.val) := by
  convert (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)
    (fun i => w i (y i))).symm using 1 <;> congr! 2
  unfold partialProductWeight
  congr!

lemma productAverage_marginal (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι)
    (f : ProductSample α → ℂ) (x : ProductSample α) :
    productAverage w S f x =
      ∑ a : PartialSample S α, (partialProductWeight w S a : ℂ) * f (fillCoords S x a) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) α
  let H : PartialSample S α × (∀ i : {i // i ∉ S}, α i.val) → ℂ := fun z =>
    (partialProductWeight w S z.1 : ℂ) *
      (productWeight (fun i : {i // i ∉ S} => w i.val) z.2 : ℂ) * f (fillCoords S x z.1)
  have hreindex : productAverage w S f x = ∑ z, H z := by
    unfold productAverage
    apply Fintype.sum_equiv e
    intro y
    dsimp [H, e, Equiv.piEquivPiSubtypeProd]
    rw [fillCoords_restrict, productWeight_split w S y, Complex.ofReal_mul]
  have htotal : (∑ b : ∀ i : {i // i ∉ S}, α i.val,
      (productWeight (fun i : {i // i ∉ S} => w i.val) b : ℂ)) = 1 := by
    have ht : (∑ b : ∀ i : {i // i ∉ S}, α i.val,
        productWeight (fun i : {i // i ∉ S} => w i.val) b) = 1 := by
      convert productWeight_total (fun i : {i // i ∉ S} => w i.val)
        (fun i => hsum i.val) using 1 <;> congr! 2
    exact_mod_cast ht
  rw [hreindex, Fintype.sum_prod_type H]
  apply Finset.sum_congr rfl
  intro a _
  dsimp [H]
  calc
    (∑ b : ∀ i : {i // i ∉ S}, α i.val,
        (partialProductWeight w S a : ℂ) *
          (productWeight (fun i : {i // i ∉ S} => w i.val) b : ℂ) * f (fillCoords S x a)) =
      (partialProductWeight w S a : ℂ) * f (fillCoords S x a) *
        ∑ b : ∀ i : {i // i ∉ S}, α i.val,
          (productWeight (fun i : {i // i ∉ S} => w i.val) b : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [htotal, mul_one]

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.SelectedTuples
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

variable {P : PrimeGroups} {J : ℕ}

abbrev BigRowPartial (S : P.BigGroup → Finset (Fin J)) :=
  ∀ g : P.BigGroup, {i // i ∈ S g} → P.Prime g.val

def selectedCounts (S : P.BigGroup → Finset (Fin J)) (g : P.Group) : ℕ :=
  if hg : P.big g = true then (S ⟨g, hg⟩).card else 0

def rowPartialTuple (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S) :
    Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S) := fun g i => by
  by_cases hg : P.big g = true
  · exact x ⟨g, hg⟩ ((S ⟨g, hg⟩).equivFin.symm (Fin.cast (by simp [selectedCounts, hg]) i))
  · have hi := i.isLt
    simp [selectedCounts, hg] at hi

def tupleRowPartial (S : P.BigGroup → Finset (Fin J))
    (x : Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S)) : BigRowPartial S :=
  fun g i => x g.val (Fin.cast (by simp [selectedCounts, g.property]) ((S g).equivFin i))

def rowPartialTupleEquiv (S : P.BigGroup → Finset (Fin J)) :
    BigRowPartial S ≃ Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S) where
  toFun := rowPartialTuple S
  invFun := tupleRowPartial S
  left_inv x := by
    funext g i
    simp [rowPartialTuple, tupleRowPartial, g.property]
  right_inv x := by
    funext g i
    by_cases hg : P.big g = true
    · simp [rowPartialTuple, tupleRowPartial, hg]
    · have hi := i.isLt
      simp [selectedCounts, hg] at hi

def selectedRowIndex (S : P.BigGroup → Finset (Fin J)) (g : P.BigGroup) :
    Fin (selectedCounts S g.val) ≃ {i // i ∈ S g} :=
  (finCongr (by simp [selectedCounts, g.property])).trans (S g).equivFin.symm

local instance selectedSiteDecidableEq : DecidableEq (BigSite P J) := Classical.decEq _

def flatPartialRows (S : P.BigGroup → Finset (Fin J)) :
    PartialSample (bigFlatSet P J S) (BigAlphabet P J) ≃ BigRowPartial S where
  toFun x g i := x ⟨(g, i.val), by simp [bigFlatSet, i.property]⟩
  invFun x z := x z.val.1 ⟨z.val.2, by simpa [bigFlatSet] using z.property⟩
  left_inv x := by funext z; rfl
  right_inv x := by funext g i; rfl

def flatSelectedSiteEquiv (S : P.BigGroup → Finset (Fin J)) :
    {z // z ∈ bigFlatSet P J S} ≃ (Σ g : P.BigGroup, {i // i ∈ S g}) where
  toFun z := ⟨z.val.1, ⟨z.val.2, by simpa [bigFlatSet] using z.property⟩⟩
  invFun z := ⟨(z.1, z.2.val), by simp [bigFlatSet, z.2.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma partialProductWeight_rows (S : P.BigGroup → Finset (Fin J))
    (x : PartialSample (bigFlatSet P J S) (BigAlphabet P J)) :
    partialProductWeight (bigFlatWeight P J) (bigFlatSet P J S) x =
      ∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, P.mu g.val (flatPartialRows S x g i) := by
  unfold partialProductWeight
  calc
    _ = ∏ z : (Σ g : P.BigGroup, {i // i ∈ S g}),
        P.mu z.1.val (flatPartialRows S x z.1 z.2) := by
      apply Fintype.prod_equiv (flatSelectedSiteEquiv S)
      intro z
      rfl
    _ = _ := Fintype.prod_sigma _

lemma rowPartialTuple_product (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S) :
    Blueprint.Analytic.product (analyticGroups P) (selectedCounts S) (rowPartialTuple S x) =
      ∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, (x g i).val := by
  unfold Blueprint.Analytic.product
  change (∏ g : P.Group, ∏ i : Fin (selectedCounts S g), (rowPartialTuple S x g i).val) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun g : P.Group => P.big g = true)]
  have hempty : (∏ g : {g : P.Group // ¬P.big g = true},
      ∏ i : Fin (selectedCounts S g.val), (rowPartialTuple S x g.val i).val) = 1 := by
    apply Finset.prod_eq_one
    intro g _
    have hk : selectedCounts S g.val = 0 := by simp [selectedCounts, g.property]
    haveI : IsEmpty (Fin (selectedCounts S g.val)) := ⟨fun i => by have hi := i.isLt; omega⟩
    exact Fintype.prod_empty _
  rw [hempty, mul_one]
  apply Finset.prod_congr rfl
  intro g _
  apply Fintype.prod_equiv (selectedRowIndex S g)
  intro i
  simp [rowPartialTuple, selectedRowIndex, g.property]

lemma rowPartialTuple_weight (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S) :
    Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S) (rowPartialTuple S x) =
      ∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, P.mu g.val (x g i) := by
  unfold Blueprint.Analytic.tupleWeight
  change (∏ g : P.Group, ∏ i : Fin (selectedCounts S g),
    Blueprint.Analytic.mu (analyticGroups P) g (rowPartialTuple S x g i).val) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun g : P.Group => P.big g = true)]
  have hempty : (∏ g : {g : P.Group // ¬P.big g = true},
      ∏ i : Fin (selectedCounts S g.val),
        Blueprint.Analytic.mu (analyticGroups P) g.val (rowPartialTuple S x g.val i).val) = 1 := by
    apply Finset.prod_eq_one
    intro g _
    have hk : selectedCounts S g.val = 0 := by simp [selectedCounts, g.property]
    haveI : IsEmpty (Fin (selectedCounts S g.val)) := ⟨fun i => by have hi := i.isLt; omega⟩
    exact Fintype.prod_empty _
  rw [hempty, mul_one]
  apply Finset.prod_congr rfl
  intro g _
  apply Fintype.prod_equiv (selectedRowIndex S g)
  intro i
  simp [rowPartialTuple, selectedRowIndex, g.property, Blueprint.Analytic.mu, PrimeGroups.mu, one_div]

lemma partial_expectation_real {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (H : PartialSample S α → ℝ) :
    (∑ y : ProductSample α, productWeight w y * H (fun i => y i.val)) =
      ∑ a : PartialSample S α, partialProductWeight w S a * H a := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) α
  let R : PartialSample S α × (∀ i : {i // i ∉ S}, α i.val) → ℝ := fun z =>
    partialProductWeight w S z.1 * H z.1 *
      productWeight (fun i : {i // i ∉ S} => w i.val) z.2
  have he : (∑ y : ProductSample α, productWeight w y * H (fun i => y i.val)) = ∑ z, R z := by
    apply Fintype.sum_equiv e
    intro y
    dsimp [e, R, Equiv.piEquivPiSubtypeProd]
    rw [productWeight_split w S y]
    ring
  have ht : (∑ b : ∀ i : {i // i ∉ S}, α i.val,
      productWeight (fun i : {i // i ∉ S} => w i.val) b) = 1 := by
    convert productWeight_total (fun i : {i // i ∉ S} => w i.val)
      (fun i => hsum i.val) using 1 <;> congr! 2
  rw [he, Fintype.sum_prod_type R]
  apply Finset.sum_congr rfl
  intro a _
  dsimp [R]
  rw [← Finset.mul_sum, ht, mul_one]

lemma partial_expectation_complex {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (H : PartialSample S α → ℂ) :
    (∑ y : ProductSample α, (productWeight w y : ℂ) * H (fun i => y i.val)) =
      ∑ a : PartialSample S α, (partialProductWeight w S a : ℂ) * H a := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) α
  let R : PartialSample S α × (∀ i : {i // i ∉ S}, α i.val) → ℂ := fun z =>
    (partialProductWeight w S z.1 : ℂ) * H z.1 *
      (productWeight (fun i : {i // i ∉ S} => w i.val) z.2 : ℂ)
  have he : (∑ y : ProductSample α, (productWeight w y : ℂ) * H (fun i => y i.val)) = ∑ z, R z := by
    apply Fintype.sum_equiv e
    intro y
    dsimp [e, R, Equiv.piEquivPiSubtypeProd]
    rw [productWeight_split w S y, Complex.ofReal_mul]
    ring
  have ht : (∑ b : ∀ i : {i // i ∉ S}, α i.val,
      (productWeight (fun i : {i // i ∉ S} => w i.val) b : ℂ)) = 1 := by
    have ht' : (∑ b : ∀ i : {i // i ∉ S}, α i.val,
        productWeight (fun i : {i // i ∉ S} => w i.val) b) = 1 := by
      convert productWeight_total (fun i : {i // i ∉ S} => w i.val)
        (fun i => hsum i.val) using 1 <;> congr! 2
    exact_mod_cast ht'
  rw [he, Fintype.sum_prod_type R]
  apply Finset.sum_congr rfl
  intro a _
  dsimp [R]
  rw [← Finset.mul_sum, ht, mul_one]

def patternAuxCoordinates {ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (g : P.BigGroup) : Finset (Fin J) :=
  if block g = side then ν.changed g.val else ∅

lemma selectedProduct_rows {ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (u : P.BigAux J) :
    selectedProduct ν block side u =
      ∏ g : P.BigGroup, ∏ i : {i // i ∈ patternAuxCoordinates ν block side g}, (u g i.val).val := by
  unfold selectedProduct
  apply Finset.prod_congr rfl
  intro g _
  rw [Finset.prod_coe_sort (patternAuxCoordinates ν block side g) (fun i => (u g i).val)]
  by_cases hg : block g = side
  · simp only [hg, true_and, patternAuxCoordinates, ite_true]
    exact (Finset.prod_filter (p := fun i => i ∈ ν.changed g.val)
      (f := fun i => (u g i).val)).symm.trans (by simp)
  · simp [patternAuxCoordinates, hg]

def selectedAuxTuple {ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (u : P.BigAux J) :
    Blueprint.Analytic.Tuple (analyticGroups P)
      (selectedCounts (patternAuxCoordinates ν block side)) :=
  rowPartialTuple (patternAuxCoordinates ν block side) (fun g i => u g i.val)

def selectedLabelTuple {ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (a : P.BigLabels (J + ell)) :
    Blueprint.Analytic.Tuple (analyticGroups P)
      (selectedCounts (patternAuxCoordinates ν block side)) :=
  rowPartialTuple (patternAuxCoordinates ν block side) (fun g i => a g (ν.slot i.val))

lemma selectedAuxTuple_product {ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (u : P.BigAux J) :
    Blueprint.Analytic.product (analyticGroups P)
      (selectedCounts (patternAuxCoordinates ν block side)) (selectedAuxTuple ν block side u) =
        selectedProduct ν block side u := by
  rw [selectedProduct_rows]
  exact rowPartialTuple_product _ _

lemma selectedLabelTuple_product {ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (a : P.BigLabels (J + ell)) :
    Blueprint.Analytic.product (analyticGroups P)
      (selectedCounts (patternAuxCoordinates ν block side)) (selectedLabelTuple ν block side a) =
        selectedEndpoint ν block side a := by
  change Blueprint.Analytic.product (analyticGroups P)
      (selectedCounts (patternAuxCoordinates ν block side))
      (selectedAuxTuple ν block side (fun g i => a g (ν.slot i))) = _
  exact selectedAuxTuple_product ν block side _

lemma selectedCellMass_eq {ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (hV : ∀ g, 0 < P.V g) (h : ℝ) (j : ℤ) :
    selectedCellMass ν block side h j =
      Blueprint.Analytic.cellMass (analyticGroups P)
        (selectedCounts (patternAuxCoordinates ν block side)) h j := by
  let S := patternAuxCoordinates ν block side
  let H : PartialSample (bigFlatSet P J S) (BigAlphabet P J) → ℝ := fun x =>
    if Blueprint.Analytic.cell h (∏ g : P.BigGroup,
      ∏ i : {i // i ∈ S g}, (flatPartialRows S x g i).val) = j then 1 else 0
  have hnorm := partial_expectation_real (bigFlatWeight P J)
    (fun z => graph_mu_sum P z.1.val (hV z.1.val)) (bigFlatSet P J S) H
  have hleft : selectedCellMass ν block side h j =
      ∑ y : ProductSample (BigAlphabet P J),
        productWeight (bigFlatWeight P J) y * H (fun i => y i.val) := by
    unfold selectedCellMass
    apply Fintype.sum_equiv (flattenBig P J)
    intro u
    rw [bigFlatWeight_eq, selectedProduct_rows]
    change (if Blueprint.Analytic.cell h
        (∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, (u g i.val).val) = j
        then P.idealMass u else 0) =
      P.idealMass u * (if Blueprint.Analytic.cell h
        (∏ g : P.BigGroup, ∏ i : {i // i ∈ S g}, (u g i.val).val) = j then 1 else 0)
    split_ifs <;> simp
  rw [hleft, hnorm]
  unfold Blueprint.Analytic.cellMass
  letI : Fintype (Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S)) :=
    inferInstanceAs (Fintype (∀ g : P.Group, Fin (selectedCounts S g) → P.Prime g))
  apply Fintype.sum_equiv ((flatPartialRows S).trans (rowPartialTupleEquiv S))
  intro x
  change partialProductWeight (bigFlatWeight P J) (bigFlatSet P J S) x * H x =
    if Blueprint.Analytic.cell h
      (Blueprint.Analytic.product (analyticGroups P) (selectedCounts S)
        (rowPartialTuple S (flatPartialRows S x))) = j then
      Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S)
        (rowPartialTuple S (flatPartialRows S x)) else 0
  rw [partialProductWeight_rows, rowPartialTuple_product, rowPartialTuple_weight]
  dsimp only [H]
  split_ifs <;> simp

lemma selectedKernel_eq {ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (hV : ∀ g, 0 < P.V g)
    (Q : ℕ) (h ξ : ℝ) (D X : ℕ) :
    selectedKernel ν block side Q h ξ D X =
      Blueprint.Analytic.cellKernel (analyticGroups P)
        (selectedCounts (patternAuxCoordinates ν block side)) Q h ξ D X := by
  unfold selectedKernel Blueprint.Analytic.cellKernel
  rw [selectedCellMass_eq ν block side hV]

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Bridge.Sites
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P : PrimeGroups} {J ell m : ℕ}

-- Slot counts for the two sides (generic ell).
def kFalse (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (g : Fin P.count) : ℕ :=
  if h : P.big g = true then
    if block ⟨g, h⟩ = false then (ν.changed g).card else 0
  else 0

def kTrue (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (g : Fin P.count) : ℕ :=
  if h : P.big g = true then
    if block ⟨g, h⟩ = true then (ν.changed g).card else 0
  else 0

lemma kFalse_le (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (g : Fin P.count) : kFalse ν block g ≤ m := by
  unfold kFalse
  split_ifs with h1 h2
  · exact (ν.bound g).trans (by omega)
  · omega
  · omega

lemma kTrue_le (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (g : Fin P.count) : kTrue ν block g ≤ m := by
  unfold kTrue
  split_ifs with h1 h2
  · exact (ν.bound g).trans (by omega)
  · omega
  · omega

lemma kFalse_small (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (g : Fin P.count) (hs : g ∈ (P4Probe.analyticGroups P).small) :
    kFalse ν block g = 0 := by
  have hb : P.big g = false := by
    have hmem : g ∈ P.smallGroups := hs
    simpa [PrimeGroups.smallGroups] using hmem
  unfold kFalse
  simp [hb]

lemma kTrue_small (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (g : Fin P.count) (hs : g ∈ (P4Probe.analyticGroups P).small) :
    kTrue ν block g = 0 := by
  have hb : P.big g = false := by
    have hmem : g ∈ P.smallGroups := hs
    simpa [PrimeGroups.smallGroups] using hmem
  unfold kTrue
  simp [hb]

-- Nonempty changed for ProbeChoice witnesses (generic ell).
lemma choiceBase_changed_nonempty (hj : m ≤ J)
    (c : P.BigGroup → Finset (Fin m)) (g : P.BigGroup)
    (hne : (c g).Nonempty) :
    (((choiceBase hj c : Pattern P J ell m).changed g.val).Nonempty) := by
  have himg : ((c g).image (Fin.castLE hj)).Nonempty :=
    hne.image _
  have heq : (choiceBase hj c : Pattern P J ell m).changed g.val =
      (c g).image (Fin.castLE hj) := by
    simp [choiceBase, liftChoice, g.property]
  rw [heq]
  exact himg

lemma kFalse_pos (hj : m ≤ J) (block : P.BigGroup → Bool)
    (c : ProbeChoice P m block) (g : P.BigGroup)
    (hg : block g = false) (hne : (c.val g).Nonempty) :
    0 < kFalse (choiceBase hj c.val : Pattern P J ell m) block g.val := by
  have hb : P.big g.val = true := g.property
  have hg' : block ⟨g.val, hb⟩ = false := hg
  have hne' : ((choiceBase hj c.val : Pattern P J ell m).changed g.val).Nonempty :=
    choiceBase_changed_nonempty hj c.val g hne
  have hcard : 0 < (((choiceBase hj c.val : Pattern P J ell m).changed g.val).card) :=
    Finset.card_pos.mpr hne'
  have hkeq : kFalse (choiceBase hj c.val : Pattern P J ell m) block g.val =
      (((choiceBase hj c.val : Pattern P J ell m).changed g.val).card) := by
    unfold kFalse
    simp [hb, hg']
  rw [hkeq]
  exact hcard

lemma kTrue_pos (hj : m ≤ J) (block : P.BigGroup → Bool)
    (c : ProbeChoice P m block) (g : P.BigGroup)
    (hg : block g = true) (hne : (c.val g).Nonempty) :
    0 < kTrue (choiceBase hj c.val : Pattern P J ell m) block g.val := by
  have hb : P.big g.val = true := g.property
  have hg' : block ⟨g.val, hb⟩ = true := hg
  have hne' : ((choiceBase hj c.val : Pattern P J ell m).changed g.val).Nonempty :=
    choiceBase_changed_nonempty hj c.val g hne
  have hcard : 0 < (((choiceBase hj c.val : Pattern P J ell m).changed g.val).card) :=
    Finset.card_pos.mpr hne'
  have hkeq : kTrue (choiceBase hj c.val : Pattern P J ell m) block g.val =
      (((choiceBase hj c.val : Pattern P J ell m).changed g.val).card) := by
    unfold kTrue
    simp [hb, hg']
  rw [hkeq]
  exact hcard

lemma kFalse_bigSlots (hj : m ≤ J) (block : P.BigGroup → Bool)
    (c : ProbeChoice P m block) (g : P.BigGroup)
    (hg : block g = false) (hne : (c.val g).Nonempty) :
    Blueprint.Analytic.bigSlots (P4Probe.analyticGroups P)
      (kFalse (choiceBase hj c.val : Pattern P J ell m) block) m := by
  refine ⟨?_, fun g => ⟨kFalse_le _ _ g, fun hs => kFalse_small _ _ g hs⟩⟩
  have hpos : 0 < kFalse (choiceBase hj c.val : Pattern P J ell m) block g.val :=
    kFalse_pos hj block c g hg hne
  have hle : kFalse (choiceBase hj c.val : Pattern P J ell m) block g.val ≤
      ∑ g, kFalse (choiceBase hj c.val : Pattern P J ell m) block g := by
    apply Finset.single_le_sum (fun i _ => Nat.zero_le _)
    exact Finset.mem_univ _
  exact lt_of_lt_of_le hpos hle

lemma kTrue_bigSlots (hj : m ≤ J) (block : P.BigGroup → Bool)
    (c : ProbeChoice P m block) (g : P.BigGroup)
    (hg : block g = true) (hne : (c.val g).Nonempty) :
    Blueprint.Analytic.bigSlots (P4Probe.analyticGroups P)
      (kTrue (choiceBase hj c.val : Pattern P J ell m) block) m := by
  refine ⟨?_, fun g => ⟨kTrue_le _ _ g, fun hs => kTrue_small _ _ g hs⟩⟩
  have hpos : 0 < kTrue (choiceBase hj c.val : Pattern P J ell m) block g.val :=
    kTrue_pos hj block c g hg hne
  have hle : kTrue (choiceBase hj c.val : Pattern P J ell m) block g.val ≤
      ∑ g, kTrue (choiceBase hj c.val : Pattern P J ell m) block g := by
    apply Finset.single_le_sum (fun i _ => Nat.zero_le _)
    exact Finset.mem_univ _
  exact lt_of_lt_of_le hpos hle

lemma sideCounts_false_eq (ν : Pattern P J ell m) (block : P.BigGroup → Bool) :
    selectedCounts (patternAuxCoordinates ν block false) = kFalse ν block := by
  funext g
  unfold selectedCounts kFalse patternAuxCoordinates
  split_ifs <;> simp

lemma sideCounts_true_eq (ν : Pattern P J ell m) (block : P.BigGroup → Bool) :
    selectedCounts (patternAuxCoordinates ν block true) = kTrue ν block := by
  funext g
  unfold selectedCounts kTrue patternAuxCoordinates
  split_ifs <;> simp

end
end Erdos821.P4Bridge

end

-- Source module Erdos821.P4Probe.SharedPairingTask
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} {α : ι → Type*}

abbrev FreshSample (S : Finset ι) (α : ι → Type*) := ∀ i : {i // i ∉ S}, α i.val

def joinSharedFresh (S : Finset ι) (s : PartialSample S α) (u : FreshSample S α) :
    ProductSample α := (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) α).symm (s, u)

def sameShared (S : Finset ι) (x y : ProductSample α) : Prop :=
  ∀ i, i ∈ S → x i = y i

def freshProductWeight [Fintype ι] (w : ∀ i, α i → ℝ) (S : Finset ι)
    (y : ProductSample α) : ℝ :=
  ∏ i, if i ∈ S then 1 else w i (y i)

/-- Exact finite conditioning on coordinates shared by two samples.
Split each sample with piEquivPiSubtypeProd, factor its product law,
and sum the equality constraint on the two shared samples. No positivity
or normalization is required; this is pure finite Fubini algebra. -/
def SharedPairingTask : Prop :=
  ∀ (ι : Type) [Fintype ι] (α : ι → Type) [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (S : Finset ι) (H : ProductSample α → ProductSample α → ℂ),
    (∑ x : ProductSample α, ∑ y : ProductSample α,
      if sameShared S x y then
        ((productWeight w x * freshProductWeight w S y : ℝ) : ℂ) * H x y else 0) =
      ∑ s : PartialSample S α, ∑ u : FreshSample S α, ∑ v : FreshSample S α,
        ((partialProductWeight w S s *
          productWeight (fun i : {i // i ∉ S} => w i.val) u *
          productWeight (fun i : {i // i ∉ S} => w i.val) v : ℝ) : ℂ) *
            H (joinSharedFresh S s u) (joinSharedFresh S s v)

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.PatternProducts
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

def sharedPrefixProduct (ν : Pattern P J ell m) (a : P.BigLabels (J + ell)) : ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g.val then 1 else (a g (ν.slot i)).val

lemma DBig_split (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (a : P.BigLabels (J + ell)) (u : P.BigAux J) :
    ν.DBig a u = sharedPrefixProduct ν a *
      selectedProduct ν block false u * selectedProduct ν block true u := by
  unfold Pattern.DBig sharedPrefixProduct selectedProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hb : block g <;> by_cases hi : i ∈ ν.changed g.val <;> simp [hb, hi]

lemma prefixProduct_split (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (a : P.BigLabels (J + ell)) :
    prefixProduct ((splitBigLabels P J ell a).1) = sharedPrefixProduct ν a *
      selectedEndpoint ν block false a * selectedEndpoint ν block true a := by
  unfold prefixProduct sharedPrefixProduct selectedEndpoint
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hs : ν.slot i = Fin.castAdd ell i := by apply Fin.ext; rfl
  cases hb : block g <;> by_cases hi : i ∈ ν.changed g.val <;>
    simp [hb, hi, splitBigLabels, hs]

lemma sharedPrefixProduct_matches (ν : Pattern P J ell m)
    {a b : P.BigLabels (J + ell)} (hab : ν.matchesBig a b) :
    sharedPrefixProduct ν a = sharedPrefixProduct ν b := by
  unfold sharedPrefixProduct
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ ν.changed g.val
  · simp [hi]
  · simp only [hi, ite_false]
    rw [hab g (ν.slot i) ⟨i, rfl, hi⟩]

lemma sharedPrefixProduct_pos (ν : Pattern P J ell m)
    (a : P.BigLabels (J + ell)) : 0 < sharedPrefixProduct ν a := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact Nat.zero_lt_one
  · exact (P.prime g.val _ (a g (ν.slot i)).property).pos

lemma selectedProduct_pos (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (side : Bool) (u : P.BigAux J) : 0 < selectedProduct ν block side u := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact (P.prime g.val _ (u g i).property).pos
  · exact Nat.zero_lt_one

lemma selectedEndpoint_pos (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (side : Bool) (a : P.BigLabels (J + ell)) : 0 < selectedEndpoint ν block side a := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact (P.prime g.val _ (a g (ν.slot i)).property).pos
  · exact Nat.zero_lt_one

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.PatternMasses
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

def sharedLabelMass (ν : Pattern P J ell m) (a : P.BigLabels (J + ell)) : ℝ :=
  ∏ g, ∏ i, if ν.shared g.val i then P.mu g.val (a g i) else 1

lemma sharedLabelMass_mul_freshMass (ν : Pattern P J ell m)
    (a : P.BigLabels (J + ell)) :
    sharedLabelMass ν a * ν.freshMass a = P.idealMass a := by
  unfold sharedLabelMass Pattern.freshMass PrimeGroups.idealMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

lemma sharedLabelMass_pos (ν : Pattern P J ell m) (hV : ∀ g, 0 < P.V g)
    (a : P.BigLabels (J + ell)) : 0 < sharedLabelMass ν a := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact graph_mu_pos P g.val (hV g.val) (a g i)
  · exact zero_lt_one

lemma sharedLabelMass_matches (ν : Pattern P J ell m)
    {a b : P.BigLabels (J + ell)} (hab : ν.matchesBig a b) :
    sharedLabelMass ν a = sharedLabelMass ν b := by
  unfold sharedLabelMass
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : ν.shared g.val i
  · rw [if_pos hi, if_pos hi, hab g i hi]
  · simp [hi]

lemma freshMass_eq_div_shared (ν : Pattern P J ell m) (hV : ∀ g, 0 < P.V g)
    {a b : P.BigLabels (J + ell)} (hab : ν.matchesBig a b) :
    ν.freshMass b = P.idealMass b / sharedLabelMass ν a := by
  apply (eq_div_iff (sharedLabelMass_pos ν hV a).ne').mpr
  rw [sharedLabelMass_matches ν hab]
  simpa [mul_comm] using sharedLabelMass_mul_freshMass ν b

lemma idealRaw_eq_targetMass {F : FixedData} (A : Model F P J m)
    (hV : ∀ g, 0 < P.V g) (θ : ℝ) (a b : P.BigLabels (J + F.ell)) :
    A.idealRaw θ a b = (P.idealMass b : ℂ) *
      ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
        if (A.pattern v).matchesBig a b then
          ((A.pattern v).bigAuxMass u / sharedLabelMass (A.pattern v) a : ℝ) *
            (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
            phase (θ * (A.pattern v).DBig a u)
        else 0 := by
  unfold Model.idealRaw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hab : (A.pattern v).matchesBig a b
  · rw [if_pos hab, if_pos hab, freshMass_eq_div_shared (A.pattern v) hV hab]
    simp only [Complex.ofReal_mul, Complex.ofReal_div]
    ring
  · simp [hab]

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.GraphSharedPairing
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

local instance graphSharedSiteDecidableEq (P : PrimeGroups) (M : ℕ) :
    DecidableEq (BigSite P M) := Classical.decEq _

def bigSharedSet (ν : Pattern P J ell m) : Finset (BigSite P (J + ell)) :=
  Finset.univ.filter (fun z => ν.shared z.1.val z.2)

lemma sameShared_flat_iff (ν : Pattern P J ell m) (a b : P.BigLabels (J + ell)) :
    sameShared (bigSharedSet ν) (flattenBig P (J + ell) a) (flattenBig P (J + ell) b) ↔
      ν.matchesBig a b := by
  simp [sameShared, bigSharedSet, Pattern.matchesBig, flattenBig, Prod.forall]

lemma freshProductWeight_flat_eq (ν : Pattern P J ell m) (b : P.BigLabels (J + ell)) :
    freshProductWeight (bigFlatWeight P (J + ell)) (bigSharedSet ν)
      (flattenBig P (J + ell) b) = ν.freshMass b := by
  unfold freshProductWeight bigSharedSet Pattern.freshMass
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Fintype.prod_prod_type _

lemma graph_shared_pairing_of_task (htask : SharedPairingTask)
    (ν : Pattern P J ell m) (H : P.BigLabels (J + ell) → P.BigLabels (J + ell) → ℂ) :
    (∑ a, ∑ b, if ν.matchesBig a b then
      ((P.idealMass a * ν.freshMass b : ℝ) : ℂ) * H a b else 0) =
      ∑ s : PartialSample (bigSharedSet ν) (BigAlphabet P (J + ell)),
        ∑ u : FreshSample (bigSharedSet ν) (BigAlphabet P (J + ell)),
          ∑ v : FreshSample (bigSharedSet ν) (BigAlphabet P (J + ell)),
            ((partialProductWeight (bigFlatWeight P (J + ell)) (bigSharedSet ν) s *
              productWeight (fun i : {i // i ∉ bigSharedSet ν} => bigFlatWeight P (J + ell) i.val) u *
              productWeight (fun i : {i // i ∉ bigSharedSet ν} => bigFlatWeight P (J + ell) i.val) v : ℝ) : ℂ) *
                H ((flattenBig P (J + ell)).symm (joinSharedFresh (bigSharedSet ν) s u))
                  ((flattenBig P (J + ell)).symm (joinSharedFresh (bigSharedSet ν) s v)) := by
  have ht := htask (BigSite P (J + ell)) (BigAlphabet P (J + ell))
    (bigFlatWeight P (J + ell)) (bigSharedSet ν)
    (fun x y => H ((flattenBig P (J + ell)).symm x) ((flattenBig P (J + ell)).symm y))
  rw [← ht]
  apply Fintype.sum_equiv (flattenBig P (J + ell))
  intro a
  apply Fintype.sum_equiv (flattenBig P (J + ell))
  intro b
  rw [sameShared_flat_iff, bigFlatWeight_eq, freshProductWeight_flat_eq]
  simp

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.SharedProducts
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

local instance sharedProductSiteDecidableEq (P : PrimeGroups) (M : ℕ) :
    DecidableEq (BigSite P M) := Classical.decEq _

lemma shared_slot_iff (ν : Pattern P J ell m) (g : P.Group) (i : Fin J) :
    ν.shared g (ν.slot i) ↔ i ∉ ν.changed g := by
  constructor
  · rintro ⟨j, hj, hn⟩
    have hv : (ν.slot j).val = (ν.slot i).val := congrArg Fin.val hj
    have he : j = i := Fin.ext hv
    simpa [he] using hn
  · intro hn
    exact ⟨i, rfl, hn⟩

lemma shared_castAdd_iff (ν : Pattern P J ell m) (g : P.Group) (i : Fin J) :
    ν.shared g (Fin.castAdd ell i) ↔ i ∉ ν.changed g := by
  have hs : ν.slot i = Fin.castAdd ell i := by apply Fin.ext; rfl
  rw [← hs, shared_slot_iff]

lemma not_shared_natAdd (ν : Pattern P J ell m) (g : P.Group) (i : Fin ell) :
    ¬ν.shared g (Fin.natAdd J i) := by
  rintro ⟨j, hj, _⟩
  have he := congrArg Fin.val hj
  change j.val = J + i.val at he
  have hi := j.isLt
  omega

def sharedNaturalProduct (ν : Pattern P J ell m)
    (s : PartialSample (bigSharedSet ν) (BigAlphabet P (J + ell))) : ℕ :=
  ∏ z, (s z).val

lemma sharedNaturalProduct_pos (ν : Pattern P J ell m)
    (s : PartialSample (bigSharedSet ν) (BigAlphabet P (J + ell))) :
    0 < sharedNaturalProduct ν s := by
  apply Finset.prod_pos
  intro z _
  exact (P.prime z.val.1.val _ (s z).property).pos

lemma sharedNaturalProduct_restrict (ν : Pattern P J ell m)
    (a : P.BigLabels (J + ell)) :
    sharedNaturalProduct ν (fun z => flattenBig P (J + ell) a z.val) = sharedPrefixProduct ν a := by
  let f := fun z : BigSite P (J + ell) => (a z.1 z.2).val
  change (∏ z : {z // z ∈ bigSharedSet ν}, f z.val) = _
  calc
    _ = ∏ z ∈ bigSharedSet ν, f z := Finset.prod_coe_sort _ _
    _ = ∏ z : BigSite P (J + ell), if ν.shared z.1.val z.2 then f z else 1 := by
      rw [bigSharedSet, Finset.prod_filter]
    _ = ∏ g : P.BigGroup, ∏ i : Fin (J + ell),
        if ν.shared g.val i then (a g i).val else 1 := Fintype.prod_prod_type _
    _ = _ := by
      unfold sharedPrefixProduct
      apply Finset.prod_congr rfl
      intro g _
      rw [Fin.prod_univ_add]
      have ht : (∏ i : Fin ell, if ν.shared g.val (Fin.natAdd J i)
          then (a g (Fin.natAdd J i)).val else 1) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        rw [if_neg (not_shared_natAdd ν g.val i)]
      rw [ht, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      rw [shared_castAdd_iff]
      have hs : ν.slot i = Fin.castAdd ell i := by apply Fin.ext; rfl
      by_cases hi : i ∈ ν.changed g.val <;> simp [hi, hs]

lemma sharedPrefixProduct_join (ν : Pattern P J ell m)
    (s : PartialSample (bigSharedSet ν) (BigAlphabet P (J + ell)))
    (u : FreshSample (bigSharedSet ν) (BigAlphabet P (J + ell))) :
    sharedPrefixProduct ν ((flattenBig P (J + ell)).symm (joinSharedFresh (bigSharedSet ν) s u)) =
      sharedNaturalProduct ν s := by
  rw [← sharedNaturalProduct_restrict]
  congr 1
  funext z
  simp [flattenBig, joinSharedFresh, Equiv.piEquivPiSubtypeProd, z.property]

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.PhaseProducts
section
set_option autoImplicit false

namespace Erdos821.P4Probe
open Blueprint.Graph

lemma imaginaryPower_eq_mellin (n : ℕ) (ζ : ℝ) :
    imaginaryPower n ζ = Blueprint.Analytic.mellin n ζ := by
  unfold imaginaryPower Blueprint.Analytic.mellin
  congr 1
  ring

lemma imaginaryPower_mul (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (ζ : ℝ) :
    imaginaryPower (n * k) ζ = imaginaryPower n ζ * imaginaryPower k ζ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold imaginaryPower
  rw [← Complex.exp_add]
  congr 1
  simp only [Nat.cast_mul, Real.log_mul hn' hk', Complex.ofReal_add]
  ring

lemma phase_mul_shift (θ C D : ℝ) :
    phase (θ * (C * D)) = Blueprint.Analytic.e ((θ * C) * D) := by
  unfold phase Blueprint.Analytic.e
  congr 1
  ring

end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.ConditionalBounds
section
set_option autoImplicit false
open scoped BigOperators

namespace Erdos821.P4Probe

lemma weighted_error_sum_bound {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) (unit error : ι → ℂ) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ i, ‖unit i‖ ≤ 1) (hε : 0 ≤ ε)
    (he : ∀ i, ‖error i‖ ≤ ε * Real.sqrt (a i) * Real.sqrt (b i)) :
    ‖∑ i, (w i : ℂ) * unit i * error i‖ ≤
      ε * Real.sqrt (∑ i, w i * a i) * Real.sqrt (∑ i, w i * b i) := by
  calc
    _ ≤ ∑ i, ‖(w i : ℂ) * unit i * error i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ε * (w i * Real.sqrt (a i) * Real.sqrt (b i)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      calc
        _ ≤ w i * ‖unit i‖ * (ε * Real.sqrt (a i) * Real.sqrt (b i)) :=
          mul_le_mul_of_nonneg_left (he i) (mul_nonneg (hw i) (norm_nonneg _))
        _ ≤ w i * 1 * (ε * Real.sqrt (a i) * Real.sqrt (b i)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu i) (hw i)) (by positivity)
        _ = _ := by ring
    _ = ε * ∑ i, w i * Real.sqrt (a i) * Real.sqrt (b i) := (Finset.mul_sum ..).symm
    _ ≤ ε * (Real.sqrt (∑ i, w i * a i) * Real.sqrt (∑ i, w i * b i)) :=
      mul_le_mul_of_nonneg_left (weighted_sqrt_cauchy w a b hw ha hb) hε
    _ = _ := (mul_assoc ..).symm

end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.PatternAveragingTask
section
set_option autoImplicit false

namespace Erdos821.P4Probe
open Blueprint.Graph

/-- The signed one-pattern pairing ignores its unused source-false and
target-true changed slots. Use freshMass = idealMass / sharedLabelMass on
compatible pairs, then source/target average duality for the relative
kernel. This is the finite marginal identity in the comparison bridge;
it assumes no analytic comparison estimate. -/
def PatternAveragingTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ : ℝ)
    (c : ProbeChoice P m block),
    (∀ g, 0 < P.V g) → ∀ f g : P.BigLabels (J + F.ell) → ℂ,
    let ν : Pattern P J F.ell m := signedPattern hj block Q h ξ c
    let K := ((onePatternFamily F P J m ν).model 1 ζ).idealRaw θ
    let fA := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block false) f
    let gB := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block true) g
    idealFullPair K f g = idealFullPair K fA gB

end Erdos821.P4Probe

end

-- Source module Erdos821.P4Marg.PatternAveraging
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Marg
open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

def replaceBigLabels {P : PrimeGroups} {M : ℕ}
    (S : P.BigGroup → Finset (Fin M)) (a y : P.BigLabels M) : P.BigLabels M :=
  fun g i => if i ∈ S g then y g i else a g i

lemma slot_injective (ν : Pattern P J ell m) : Function.Injective ν.slot := by
  intro i j hij
  apply Fin.ext
  simpa [Pattern.slot] using congrArg Fin.val hij

lemma slot_not_mem_patternSideCoordinates (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (g : P.BigGroup) (i : Fin J)
    (hi : i ∉ ν.changed g.val) :
    ν.slot i ∉ patternSideCoordinates ν block side g := by
  intro hmem
  by_cases hb : block g = side
  · simp only [patternSideCoordinates, hb, ite_true] at hmem
    obtain ⟨j, hj, hslot⟩ := Finset.mem_image.mp hmem
    have hji : j = i := slot_injective ν hslot
    exact hi (hji ▸ hj)
  · simp [patternSideCoordinates, hb] at hmem

lemma shared_not_mem_patternSideCoordinates (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (g : P.BigGroup)
    (i : Fin (J + ell)) (hi : ν.shared g.val i) :
    i ∉ patternSideCoordinates ν block side g := by
  intro hmem
  by_cases hb : block g = side
  · simp only [patternSideCoordinates, hb, ite_true] at hmem
    obtain ⟨j, hj, hslot⟩ := Finset.mem_image.mp hmem
    obtain ⟨j', hshared, hnot⟩ := hi
    have hji : j' = j := slot_injective ν (hshared.trans hslot.symm)
    exact hnot (hji ▸ hj)
  · simp [patternSideCoordinates, hb] at hmem

lemma sharedLabelMass_replace_eq (ν : Pattern P J ell m)
    (S : P.BigGroup → Finset (Fin (J + ell)))
    (hS : ∀ g i, ν.shared g.val i → i ∉ S g)
    (a y : P.BigLabels (J + ell)) :
    sharedLabelMass ν (replaceBigLabels S a y) = sharedLabelMass ν a := by
  unfold sharedLabelMass
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : ν.shared g.val i
  · simp [hi, replaceBigLabels, hS g i hi]
  · simp [hi]

lemma matchesBig_replace_left (ν : Pattern P J ell m)
    (S : P.BigGroup → Finset (Fin (J + ell)))
    (hS : ∀ g i, ν.shared g.val i → i ∉ S g)
    (a y b : P.BigLabels (J + ell)) :
    ν.matchesBig (replaceBigLabels S a y) b ↔ ν.matchesBig a b := by
  constructor
  · intro h g i hi
    have hnot := hS g i hi
    simpa [replaceBigLabels, hnot] using h g i hi
  · intro h g i hi
    have hnot := hS g i hi
    simpa [replaceBigLabels, hnot] using h g i hi

lemma matchesBig_replace_right (ν : Pattern P J ell m)
    (S : P.BigGroup → Finset (Fin (J + ell)))
    (hS : ∀ g i, ν.shared g.val i → i ∉ S g)
    (a b y : P.BigLabels (J + ell)) :
    ν.matchesBig a (replaceBigLabels S b y) ↔ ν.matchesBig a b := by
  constructor
  · intro h g i hi
    have hnot := hS g i hi
    simpa [replaceBigLabels, hnot] using h g i hi
  · intro h g i hi
    have hnot := hS g i hi
    simpa [replaceBigLabels, hnot] using h g i hi

lemma sharedPrefixProduct_replace_eq (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool)
    (a y : P.BigLabels (J + ell)) :
    sharedPrefixProduct ν (replaceBigLabels (patternSideCoordinates ν block side) a y) =
      sharedPrefixProduct ν a := by
  unfold sharedPrefixProduct
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ ν.changed g.val
  · simp [hi]
  · simp [hi, replaceBigLabels,
      slot_not_mem_patternSideCoordinates ν block side g i hi]

lemma DBig_replace_side_eq (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool)
    (a y : P.BigLabels (J + ell)) (u : P.BigAux J) :
    ν.DBig (replaceBigLabels (patternSideCoordinates ν block side) a y) u =
      ν.DBig a u := by
  rw [DBig_split ν block (replaceBigLabels (patternSideCoordinates ν block side) a y) u,
    DBig_split ν block a u,
    sharedPrefixProduct_replace_eq ν block side a y]

lemma selectedEndpoint_replace_other (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool)
    (a y : P.BigLabels (J + ell)) :
    selectedEndpoint ν block (!side)
      (replaceBigLabels (patternSideCoordinates ν block side) a y) =
    selectedEndpoint ν block (!side) a := by
  unfold selectedEndpoint
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : block g = !side ∧ i ∈ ν.changed g.val
  · have hb : block g ≠ side := by
      cases side <;> simp_all
    simp [h, replaceBigLabels, patternSideCoordinates]
  · simp [h]

def patternDensity (ν : Pattern P J ell m) (θ ζ : ℝ)
    (a b : P.BigLabels (J + ell)) : ℂ :=
  ∑ u : P.BigAux J,
    if ν.matchesBig a b then
      ((ν.bigAuxMass u / sharedLabelMass ν a : ℝ) * ν.coefficient a b u *
        imaginaryPower (ν.DBig a u) ζ * phase (θ * ν.DBig a u))
    else 0

def modelDensity {F : FixedData} (A : Model F P J m) (θ ζ : ℝ)
    (a b : P.BigLabels (J + F.ell)) : ℂ :=
  ∑ v, patternDensity (A.pattern v) θ ζ a b

lemma signedPattern_coefficient_source_mix (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (c : ProbeChoice P m block) (a y b : P.BigLabels (J + ell)) (u : P.BigAux J) :
    (signedPattern (ell := ell) hj block Q h ξ c).coefficient
        (replaceBigLabels
          (patternSideCoordinates (signedPattern (ell := ell) hj block Q h ξ c) block false) a y) b u =
      (signedPattern (ell := ell) hj block Q h ξ c).coefficient a b u := by
  have hcoords :
      patternSideCoordinates (signedPattern (ell := ell) hj block Q h ξ c) block false =
        patternSideCoordinates (choiceBase (ell := ell) hj c.val) block false := rfl
  rw [hcoords]
  simp only [signedPattern]
  have hendpoint :
      selectedEndpoint (choiceBase (ell := ell) hj c.val) block true
          (replaceBigLabels (patternSideCoordinates (choiceBase (ell := ell) hj c.val)
            block false) a y) =
        selectedEndpoint (choiceBase (ell := ell) hj c.val) block true a := by
    simpa using selectedEndpoint_replace_other
      (choiceBase (ell := ell) hj c.val) block false a y
  rw [hendpoint]

lemma signedPattern_coefficient_target_mix (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (c : ProbeChoice P m block) (a b y : P.BigLabels (J + ell)) (u : P.BigAux J) :
    (signedPattern (ell := ell) hj block Q h ξ c).coefficient a
        (replaceBigLabels
          (patternSideCoordinates (signedPattern (ell := ell) hj block Q h ξ c) block true) b y) u =
      (signedPattern (ell := ell) hj block Q h ξ c).coefficient a b u := by
  have hcoords :
      patternSideCoordinates (signedPattern (ell := ell) hj block Q h ξ c) block true =
        patternSideCoordinates (choiceBase (ell := ell) hj c.val) block true := rfl
  rw [hcoords]
  simp only [signedPattern]
  have hendpoint :
      selectedEndpoint (choiceBase (ell := ell) hj c.val) block false
          (replaceBigLabels (patternSideCoordinates (choiceBase (ell := ell) hj c.val)
            block true) b y) =
        selectedEndpoint (choiceBase (ell := ell) hj c.val) block false b := by
    simpa using selectedEndpoint_replace_other
      (choiceBase (ell := ell) hj c.val) block true b y
  rw [hendpoint]

lemma patternDensity_replace_left (ν : Pattern P J ell m)
    (S : P.BigGroup → Finset (Fin (J + ell)))
    (hS : ∀ g i, ν.shared g.val i → i ∉ S g)
    (θ ζ : ℝ) (a y b : P.BigLabels (J + ell))
    (hcoef : ∀ u, ν.coefficient (replaceBigLabels S a y) b u = ν.coefficient a b u)
    (hDBig : ∀ u, ν.DBig (replaceBigLabels S a y) u = ν.DBig a u) :
    patternDensity ν θ ζ (replaceBigLabels S a y) b = patternDensity ν θ ζ a b := by
  unfold patternDensity
  rw [matchesBig_replace_left ν S hS a y b]
  by_cases hm : ν.matchesBig a b
  · simp only [if_pos hm]
    rw [sharedLabelMass_replace_eq ν S hS a y]
    apply Finset.sum_congr rfl
    intro u _
    rw [hcoef u, hDBig u]
  · simp only [if_neg hm]

lemma patternDensity_replace_right (ν : Pattern P J ell m)
    (S : P.BigGroup → Finset (Fin (J + ell)))
    (hS : ∀ g i, ν.shared g.val i → i ∉ S g)
    (θ ζ : ℝ) (a b y : P.BigLabels (J + ell))
    (hcoef : ∀ u, ν.coefficient a (replaceBigLabels S b y) u = ν.coefficient a b u) :
    patternDensity ν θ ζ a (replaceBigLabels S b y) = patternDensity ν θ ζ a b := by
  unfold patternDensity
  rw [matchesBig_replace_right ν S hS a b y]
  by_cases hm : ν.matchesBig a b
  · simp only [if_pos hm]
    apply Finset.sum_congr rfl
    intro u _
    rw [hcoef u]
  · simp only [if_neg hm]

lemma onePattern_idealRaw_eq_density (F : FixedData)
    (ν : Pattern P J F.ell m) (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ)
    (a b : P.BigLabels (J + F.ell)) :
    ((onePatternFamily F P J m ν).model 1 ζ).idealRaw θ a b =
      (P.idealMass b : ℂ) *
        modelDensity ((onePatternFamily F P J m ν).model 1 ζ) θ ζ a b := by
  simpa [modelDensity, patternDensity, onePatternFamily, Family.model] using
    idealRaw_eq_targetMass
      (A := (onePatternFamily F P J m ν).model 1 ζ) hV θ a b

lemma modelDensity_replace_left {F : FixedData} (A : Model F P J m)
    (S : P.BigGroup → Finset (Fin (J + F.ell)))
    (hS : ∀ v g i, (A.pattern v).shared g.val i → i ∉ S g)
    (θ ζ : ℝ) (a y b : P.BigLabels (J + F.ell))
    (hcoef : ∀ v u,
      (A.pattern v).coefficient (replaceBigLabels S a y) b u =
        (A.pattern v).coefficient a b u)
    (hDBig : ∀ v u,
      (A.pattern v).DBig (replaceBigLabels S a y) u = (A.pattern v).DBig a u) :
    modelDensity A θ ζ (replaceBigLabels S a y) b = modelDensity A θ ζ a b := by
  unfold modelDensity
  apply Finset.sum_congr rfl
  intro v _
  exact patternDensity_replace_left (A.pattern v) S (hS v) θ ζ a y b (hcoef v) (hDBig v)

lemma modelDensity_replace_right {F : FixedData} (A : Model F P J m)
    (S : P.BigGroup → Finset (Fin (J + F.ell)))
    (hS : ∀ v g i, (A.pattern v).shared g.val i → i ∉ S g)
    (θ ζ : ℝ) (a b y : P.BigLabels (J + F.ell))
    (hcoef : ∀ v u,
      (A.pattern v).coefficient a (replaceBigLabels S b y) u =
        (A.pattern v).coefficient a b u) :
    modelDensity A θ ζ a (replaceBigLabels S b y) = modelDensity A θ ζ a b := by
  unfold modelDensity
  apply Finset.sum_congr rfl
  intro v _
  exact patternDensity_replace_right (A.pattern v) S (hS v) θ ζ a b y (hcoef v)

lemma bigCoordinateAverage_eq_self_of_replace_invariant (P : PrimeGroups) (M : ℕ)
    (hV : ∀ g, 0 < P.V g) (S : P.BigGroup → Finset (Fin M))
    (f : P.BigLabels M → ℂ)
    (hinv : ∀ a y, f (replaceBigLabels S a y) = f a) :
    bigCoordinateAverage P M S f = f := by
  funext a
  unfold bigCoordinateAverage
  have htotal : (∑ y : P.BigLabels M, (P.idealMass y : ℂ)) = 1 := by
    exact_mod_cast idealMass_sum P M hV
  calc
    (∑ y, (P.idealMass y : ℂ) * f (replaceBigLabels S a y)) =
        ∑ y, (P.idealMass y : ℂ) * f a := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hinv]
    _ = f a := by rw [← Finset.sum_mul, htotal]; simp

theorem PatternAveragingTask_proof : P4Probe.PatternAveragingTask := by
  intro F P J m hj block Q h ξ θ ζ c hV f g
  let ν : Pattern P J F.ell m := signedPattern hj block Q h ξ c
  let A : Model F P J m := (onePatternFamily F P J m ν).model 1 ζ
  let S₀ : P.BigGroup → Finset (Fin (J + F.ell)) :=
    patternSideCoordinates ν block false
  let S₁ : P.BigGroup → Finset (Fin (J + F.ell)) :=
    patternSideCoordinates ν block true
  let H : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ :=
    modelDensity A θ ζ
  let K : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ :=
    A.idealRaw θ
  let fA := bigCoordinateAverage P (J + F.ell) S₀ f
  let gB := bigCoordinateAverage P (J + F.ell) S₁ g
  change idealFullPair K f g = idealFullPair K fA gB
  have hK : K = fun a b => (P.idealMass b : ℂ) * H a b := by
    funext a b
    exact onePattern_idealRaw_eq_density F ν hV θ ζ a b
  have hS₀ : ∀ v g i, (A.pattern v).shared g.val i → i ∉ S₀ g := by
    intro v g i hi
    change ν.shared g.val i at hi
    change i ∉ patternSideCoordinates ν block false g
    exact shared_not_mem_patternSideCoordinates ν block false g i hi
  have hS₁ : ∀ v g i, (A.pattern v).shared g.val i → i ∉ S₁ g := by
    intro v g i hi
    change ν.shared g.val i at hi
    change i ∉ patternSideCoordinates ν block true g
    exact shared_not_mem_patternSideCoordinates ν block true g i hi
  have hKfixed : ∀ b,
      bigCoordinateAverage P (J + F.ell) S₀ (fun a => K a b) = fun a => K a b := by
    intro b
    apply bigCoordinateAverage_eq_self_of_replace_invariant P (J + F.ell) hV S₀
      (fun a => K a b)
    intro a y
    have hcoef : ∀ v u,
        (A.pattern v).coefficient (replaceBigLabels S₀ a y) b u =
          (A.pattern v).coefficient a b u := by
      intro v u
      change ν.coefficient (replaceBigLabels S₀ a y) b u = ν.coefficient a b u
      exact signedPattern_coefficient_source_mix (ell := F.ell) hj block Q h ξ c a y b u
    have hDBig : ∀ v u,
        (A.pattern v).DBig (replaceBigLabels S₀ a y) u = (A.pattern v).DBig a u := by
      intro v u
      change ν.DBig (replaceBigLabels S₀ a y) u = ν.DBig a u
      exact DBig_replace_side_eq ν block false a y u
    have hdensity := modelDensity_replace_left A S₀ hS₀ θ ζ a y b hcoef hDBig
    calc
      K (replaceBigLabels S₀ a y) b = (P.idealMass b : ℂ) * H (replaceBigLabels S₀ a y) b := by
        rw [hK]
      _ = (P.idealMass b : ℂ) * H a b := by
        exact congrArg (fun z => (P.idealMass b : ℂ) * z) hdensity
      _ = K a b := by rw [hK]
  have hHfixed : ∀ a,
      bigCoordinateAverage P (J + F.ell) S₁ (fun b => H a b) = fun b => H a b := by
    intro a
    apply bigCoordinateAverage_eq_self_of_replace_invariant P (J + F.ell) hV S₁
      (fun b => H a b)
    intro b y
    have hcoef : ∀ v u,
        (A.pattern v).coefficient a (replaceBigLabels S₁ b y) u =
          (A.pattern v).coefficient a b u := by
      intro v u
      change ν.coefficient a (replaceBigLabels S₁ b y) u = ν.coefficient a b u
      exact signedPattern_coefficient_target_mix (ell := F.ell) hj block Q h ξ c a b y u
    exact modelDensity_replace_right A S₁ hS₁ θ ζ a b y hcoef
  have hsource := idealFullPair_source_average
    P (J + F.ell) S₀ K hKfixed f g
  have hsource' :
      idealFullPair (fun a b => (P.idealMass b : ℂ) * H a b) fA g =
        idealFullPair (fun a b => (P.idealMass b : ℂ) * H a b) f g := by
    simpa only [hK] using hsource
  have htarget := idealFullPair_target_average
    P (J + F.ell) S₁ H hHfixed fA g
  calc
    idealFullPair K f g =
        idealFullPair (fun a b => (P.idealMass b : ℂ) * H a b) f g := by rw [hK]
    _ = idealFullPair (fun a b => (P.idealMass b : ℂ) * H a b) fA g := hsource'.symm
    _ = idealFullPair (fun a b => (P.idealMass b : ℂ) * H a b) fA gB := htarget.symm
    _ = idealFullPair K fA gB := by rw [hK]

end
end Erdos821.P4Marg

example : Erdos821.P4Probe.PatternAveragingTask :=
  Erdos821.P4Marg.PatternAveragingTask_proof

end

-- Source module Erdos821.P4Probe.DisjointMarginalTask
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

/-- Independence of two disjoint coordinate restrictions of a finite
product law. Integrate unused coordinates by their normalized mass, then
split the selected union into S and T. No positivity is needed. -/
def DisjointMarginalTask : Prop :=
  ∀ (ι : Type) [Fintype ι] (α : ι → Type) [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (S T : Finset ι),
    (∀ i, ∑ x, w i x = 1) → Disjoint S T →
    ∀ H : PartialSample S α → PartialSample T α → ℂ,
      (∑ y : ProductSample α, (productWeight w y : ℂ) *
        H (fun i => y i.val) (fun i => y i.val)) =
          ∑ a : PartialSample S α, ∑ b : PartialSample T α,
            ((partialProductWeight w S a * partialProductWeight w T b : ℝ) : ℂ) * H a b

end Erdos821.P4Probe

end

-- Source module Erdos821.P4Independent.DisjointMarginal
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Indep

open Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)]

def splitPartial (S T : Finset ι) (c : PartialSample (S ∪ T) α) :
    PartialSample S α × PartialSample T α :=
  (fun i => c ⟨i.val, Finset.mem_union.mpr (Or.inl i.property)⟩,
   fun i => c ⟨i.val, Finset.mem_union.mpr (Or.inr i.property)⟩)

def joinPartial (S T : Finset ι) (hST : Disjoint S T)
    (a : PartialSample S α) (b : PartialSample T α) : PartialSample (S ∪ T) α :=
  fun i => if hi : i.val ∈ S then a ⟨i.val, hi⟩ else
    b ⟨i.val, by
      rcases Finset.mem_union.mp i.property with hs | ht
      · exact False.elim (hi hs)
      · exact ht⟩

def partialUnionEquiv (S T : Finset ι) (hST : Disjoint S T) :
    PartialSample (S ∪ T) α ≃ PartialSample S α × PartialSample T α where
  toFun := splitPartial S T
  invFun := fun z => joinPartial S T hST z.1 z.2
  left_inv := by
    intro c
    funext i
    by_cases hi : i.val ∈ S
    · simp [splitPartial, joinPartial, hi]
    · have ht : i.val ∈ T := by
        rcases Finset.mem_union.mp i.property with hs | ht
        · exact False.elim (hi hs)
        · exact ht
      simp [splitPartial, joinPartial, hi, ht]
  right_inv := by
    intro z
    rcases z with ⟨a, b⟩
    apply Prod.ext
    · funext i
      simp [splitPartial, joinPartial, i.property]
    · funext i
      have hi : i.val ∉ S := by
        intro his
        exact (Finset.disjoint_left.mp hST) his i.property
      simp [splitPartial, joinPartial, hi]

lemma partialProductWeight_join (w : ∀ i, α i → ℝ)
    (S T : Finset ι) (hST : Disjoint S T)
    (a : PartialSample S α) (b : PartialSample T α) :
    partialProductWeight w (S ∪ T) (joinPartial S T hST a b) =
      partialProductWeight w S a * partialProductWeight w T b := by
  let eS : {i : {i // i ∈ S ∪ T} // i.val ∈ S} ≃ {i // i ∈ S} := {
    toFun := fun z => ⟨z.val.val, z.property⟩
    invFun := fun z => ⟨⟨z.val, Finset.mem_union.mpr (Or.inl z.property)⟩, z.property⟩
    left_inv := by intro z; rfl
    right_inv := by intro z; rfl
  }
  let eT : {i : {i // i ∈ S ∪ T} // i.val ∉ S} ≃ {i // i ∈ T} := {
    toFun := fun z => ⟨z.val.val, (Finset.mem_union.mp z.val.property).resolve_left z.property⟩
    invFun := fun z => ⟨⟨z.val, Finset.mem_union.mpr (Or.inr z.property)⟩, by
      intro hs
      exact (Finset.disjoint_left.mp hST) hs z.property⟩
    left_inv := by intro z; rfl
    right_inv := by intro z; rfl
  }
  have hs :
      (∏ z : {i : {i // i ∈ S ∪ T} // i.val ∈ S},
        w z.val.val (joinPartial S T hST a b z.val)) = partialProductWeight w S a := by
    unfold partialProductWeight
    apply Fintype.prod_equiv eS
    intro z
    simp [joinPartial, z.property, eS]
  have ht :
      (∏ z : {i : {i // i ∈ S ∪ T} // i.val ∉ S},
        w z.val.val (joinPartial S T hST a b z.val)) = partialProductWeight w T b := by
    unfold partialProductWeight
    apply Fintype.prod_equiv eT
    intro z
    simp [joinPartial, z.property, eT]
  unfold partialProductWeight
  rw [← Fintype.prod_subtype_mul_prod_subtype
    (fun i : {i // i ∈ S ∪ T} => i.val ∈ S)]
  rw [hs, ht]
  simp only [partialProductWeight]

end

end Erdos821.P4Indep

namespace Erdos821.P4Probe

open Erdos821.P4Indep

noncomputable section

theorem DisjointMarginalTask_proof : DisjointMarginalTask := by
  intro ι _ α _ w S T hsum hST H
  let U : Finset ι := S ∪ T
  let e : PartialSample U α ≃ PartialSample S α × PartialSample T α :=
    partialUnionEquiv S T hST
  let K : PartialSample U α → ℂ := fun c => H (e c).1 (e c).2
  have hnorm :
      (∑ y : ProductSample α, (productWeight w y : ℂ) *
        H (fun i => y i.val) (fun i => y i.val)) =
      ∑ c : PartialSample U α, (partialProductWeight w U c : ℂ) * K c := by
    simpa [K, e, U, partialUnionEquiv, splitPartial] using
      (partial_expectation_complex w hsum U K)
  calc
    (∑ y : ProductSample α, (productWeight w y : ℂ) *
        H (fun i => y i.val) (fun i => y i.val)) =
      ∑ c : PartialSample U α, (partialProductWeight w U c : ℂ) * K c := hnorm
    _ = ∑ a : PartialSample S α, ∑ b : PartialSample T α,
          ((partialProductWeight w S a * partialProductWeight w T b : ℝ) : ℂ) * H a b := by
      rw [← Fintype.sum_prod_type (fun z : PartialSample S α × PartialSample T α =>
        ((partialProductWeight w S z.1 * partialProductWeight w T z.2 : ℝ) : ℂ) *
          H z.1 z.2)]
      apply Fintype.sum_equiv e
      intro c
      dsimp [K]
      have hw := partialProductWeight_join w S T hST
        (e c).1 (e c).2
      have hc : joinPartial S T hST (e c).1 (e c).2 = c := by
        change (partialUnionEquiv S T hST).invFun
          ((partialUnionEquiv S T hST).toFun c) = c
        exact (partialUnionEquiv S T hST).left_inv c
      rw [hc] at hw
      rw [hw]

end

end Erdos821.P4Probe

end

-- Source module Erdos821.P4Shared.SharedPairing
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Shared

noncomputable section

open Erdos821.P4Probe

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

abbrev FreshSample (S : Finset ι) (α : ι → Type*) :=
  ∀ i : {i // i ∉ S}, α i.val

lemma freshProductWeight_eq_productWeight
    (w : ∀ i, α i → ℝ) (S : Finset ι) (y : ProductSample α) :
    freshProductWeight w S y =
      productWeight (fun i : {i // i ∉ S} => w i.val) (fun i => y i.val) := by
  classical
  unfold freshProductWeight productWeight
  change (∏ i ∈ Finset.univ, if i ∈ S then (1 : ℝ) else w i (y i)) =
    ∏ i : {i // i ∉ S}, w i.val (y i.val)
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul]
  exact Finset.prod_subtype (p := fun i : ι => i ∉ S)
    (Finset.univ.filter fun i : ι => i ∉ S)
    (by intro i; simp) (fun i => w i (y i))

lemma joinSharedFresh_shared (S : Finset ι) (s : PartialSample S α)
    (u : FreshSample S α) :
    (fun i : {i // i ∈ S} => joinSharedFresh S s u i.val) = s := by
  funext i
  simp [joinSharedFresh, Equiv.piEquivPiSubtypeProd, i.property]

lemma joinSharedFresh_fresh (S : Finset ι) (s : PartialSample S α)
    (u : FreshSample S α) :
    (fun i : {i // i ∉ S} => joinSharedFresh S s u i.val) = u := by
  funext i
  simp [joinSharedFresh, Equiv.piEquivPiSubtypeProd, i.property]

lemma productWeight_joinSharedFresh (w : ∀ i, α i → ℝ) (S : Finset ι)
    (s : PartialSample S α) (u : FreshSample S α) :
    productWeight w (joinSharedFresh S s u) =
      partialProductWeight w S s *
        productWeight (fun i : {i // i ∉ S} => w i.val) u := by
  rw [productWeight_split]
  rw [joinSharedFresh_shared, joinSharedFresh_fresh]

lemma freshProductWeight_joinSharedFresh (w : ∀ i, α i → ℝ) (S : Finset ι)
    (s : PartialSample S α) (u : FreshSample S α) :
    freshProductWeight w S (joinSharedFresh S s u) =
      productWeight (fun i : {i // i ∉ S} => w i.val) u := by
  rw [freshProductWeight_eq_productWeight, joinSharedFresh_fresh]

lemma sameShared_joinSharedFresh_iff (S : Finset ι)
    (s t : PartialSample S α) (u v : FreshSample S α) :
    sameShared S (joinSharedFresh S s u) (joinSharedFresh S t v) ↔ s = t := by
  constructor
  · intro h
    funext i
    have hi := h i.val i.property
    simpa [joinSharedFresh, Equiv.piEquivPiSubtypeProd] using hi
  · intro h i hi
    subst t
    simp [joinSharedFresh, Equiv.piEquivPiSubtypeProd, hi]

theorem SharedPairingTask_proof : P4Probe.SharedPairingTask := by
  intro ι _ α _ w S H
  let e : ProductSample α ≃ PartialSample S α × FreshSample S α :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) α
  let q : ProductSample α × ProductSample α ≃
      (PartialSample S α × FreshSample S α) × (PartialSample S α × FreshSample S α) :=
    e.prodCongr e
  let G : ((PartialSample S α × FreshSample S α) ×
      (PartialSample S α × FreshSample S α)) → ℂ := fun z =>
    if sameShared S (joinSharedFresh S z.1.1 z.1.2) (joinSharedFresh S z.2.1 z.2.2) then
      ((productWeight w (joinSharedFresh S z.1.1 z.1.2) *
        freshProductWeight w S (joinSharedFresh S z.2.1 z.2.2) : ℝ) : ℂ) *
        H (joinSharedFresh S z.1.1 z.1.2) (joinSharedFresh S z.2.1 z.2.2)
    else 0
  have hreindex :
      (∑ x : ProductSample α, ∑ y : ProductSample α,
        if sameShared S x y then
          ((productWeight w x * freshProductWeight w S y : ℝ) : ℂ) * H x y else 0) =
        ∑ z, G z := by
    calc
      _ = ∑ z : ProductSample α × ProductSample α,
          (if sameShared S z.1 z.2 then
            ((productWeight w z.1 * freshProductWeight w S z.2 : ℝ) : ℂ) *
              H z.1 z.2 else 0) := by
            rw [← Fintype.sum_prod_type (fun z : ProductSample α × ProductSample α =>
              if sameShared S z.1 z.2 then
                ((productWeight w z.1 * freshProductWeight w S z.2 : ℝ) : ℂ) * H z.1 z.2
              else 0)]
      _ = ∑ z, G z := by
            apply Fintype.sum_equiv q
            intro z
            simp [G, q, e, P4Probe.joinSharedFresh, Equiv.piEquivPiSubtypeProd]
  have hfactor :
      (∑ z : (PartialSample S α × FreshSample S α) ×
          (PartialSample S α × FreshSample S α), G z) =
        ∑ s : PartialSample S α, ∑ u : FreshSample S α,
          ∑ t : PartialSample S α, ∑ v : FreshSample S α,
            if s = t then
              ((partialProductWeight w S s *
                productWeight (fun i : {i // i ∉ S} => w i.val) u *
                productWeight (fun i : {i // i ∉ S} => w i.val) v : ℝ) : ℂ) *
                H (joinSharedFresh S s u) (joinSharedFresh S t v)
            else 0 := by
    calc
      _ = ∑ p : PartialSample S α × FreshSample S α,
          ∑ r : PartialSample S α × FreshSample S α, G (p, r) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ s : PartialSample S α, ∑ u : FreshSample S α,
          ∑ t : PartialSample S α, ∑ v : FreshSample S α, G ((s, u), (t, v)) := by
            simp only [Fintype.sum_prod_type]
      _ = _ := by
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro u _
            apply Finset.sum_congr rfl
            intro t _
            apply Finset.sum_congr rfl
            intro v _
            dsimp [G]
            rw [sameShared_joinSharedFresh_iff,
              productWeight_joinSharedFresh, freshProductWeight_joinSharedFresh]
            split_ifs <;> simp [mul_assoc]
  have hcollapse :
      (∑ s : PartialSample S α, ∑ u : FreshSample S α,
        ∑ t : PartialSample S α, ∑ v : FreshSample S α,
          if s = t then
            ((partialProductWeight w S s *
              productWeight (fun i : {i // i ∉ S} => w i.val) u *
              productWeight (fun i : {i // i ∉ S} => w i.val) v : ℝ) : ℂ) *
              H (joinSharedFresh S s u) (joinSharedFresh S t v)
          else 0) =
      ∑ s : PartialSample S α, ∑ u : FreshSample S α, ∑ v : FreshSample S α,
        ((partialProductWeight w S s *
          productWeight (fun i : {i // i ∉ S} => w i.val) u *
          productWeight (fun i : {i // i ∉ S} => w i.val) v : ℝ) : ℂ) *
          H (joinSharedFresh S s u) (joinSharedFresh S s v) := by
    classical
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    simp
  calc
    _ = ∑ z, G z := hreindex
    _ = ∑ s : PartialSample S α, ∑ u : FreshSample S α,
        ∑ t : PartialSample S α, ∑ v : FreshSample S α,
          if s = t then
            ((partialProductWeight w S s *
              productWeight (fun i : {i // i ∉ S} => w i.val) u *
              productWeight (fun i : {i // i ∉ S} => w i.val) v : ℝ) : ℂ) *
              H (joinSharedFresh S s u) (joinSharedFresh S t v)
          else 0 := hfactor
    _ = ∑ s : PartialSample S α, ∑ u : FreshSample S α, ∑ v : FreshSample S α,
        ((partialProductWeight w S s *
          productWeight (fun i : {i // i ∉ S} => w i.val) u *
          productWeight (fun i : {i // i ∉ S} => w i.val) v : ℝ) : ℂ) *
          H (joinSharedFresh S s u) (joinSharedFresh S s v) := hcollapse

end
end Erdos821.P4Shared

end

-- Source module Erdos821.P4Bridge.Support
section


end

-- Source module Erdos821.P4Bridge.Structure
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P : PrimeGroups} {J ell m : ℕ}

def sharedRows (ν : Pattern P J ell m) (g : P.BigGroup) : Finset (Fin J) :=
  Finset.univ \ ν.changed g.val

abbrev SharedRows (ν : Pattern P J ell m) := BigRowPartial (sharedRows ν)
abbrev SideRows (ν : Pattern P J ell m) (block : P.BigGroup → Bool) (side : Bool) :=
  BigRowPartial (patternAuxCoordinates ν block side)

lemma mem_sideRows (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (side : Bool) (g : P.BigGroup) (i : Fin J) :
    i ∈ patternAuxCoordinates ν block side g ↔ block g = side ∧ i ∈ ν.changed g.val := by
  unfold patternAuxCoordinates
  by_cases hb : block g = side <;> simp [hb]

def rowJoin (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideRows ν block false) (b : SideRows ν block true) :
    P.BigLabels J := fun g i =>
  if hi : i ∈ ν.changed g.val then
    if hb : block g = false then a g ⟨i, (mem_sideRows ν block false g i).mpr ⟨hb, hi⟩⟩
    else b g ⟨i, (mem_sideRows ν block true g i).mpr ⟨by cases h : block g <;> simp_all, hi⟩⟩
  else s g ⟨i, by simp [sharedRows, hi]⟩

@[simp] lemma rowJoin_shared (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideRows ν block false) (b : SideRows ν block true)
    (g : P.BigGroup) (i : {i // i ∈ sharedRows ν g}) :
    rowJoin ν block s a b g i.val = s g i := by
  have hi : i.val ∉ ν.changed g.val := by simpa [sharedRows] using i.property
  simp [rowJoin, hi]

@[simp] lemma rowJoin_false (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideRows ν block false) (b : SideRows ν block true)
    (g : P.BigGroup) (i : {i // i ∈ patternAuxCoordinates ν block false g}) :
    rowJoin ν block s a b g i.val = a g i := by
  have hi := (mem_sideRows ν block false g i.val).mp i.property
  simp [rowJoin, hi.1, hi.2]

@[simp] lemma rowJoin_true (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideRows ν block false) (b : SideRows ν block true)
    (g : P.BigGroup) (i : {i // i ∈ patternAuxCoordinates ν block true g}) :
    rowJoin ν block s a b g i.val = b g i := by
  have hi := (mem_sideRows ν block true g i.val).mp i.property
  simp [rowJoin, hi.1, hi.2]

def rowSplit (ν : Pattern P J ell m) (block : P.BigGroup → Bool) :
    P.BigLabels J ≃ SharedRows ν × SideRows ν block false × SideRows ν block true where
  toFun u := (fun g i => u g i.val, (fun g i => u g i.val), fun g i => u g i.val)
  invFun z := rowJoin ν block z.1 z.2.1 z.2.2
  left_inv u := by
    funext g i
    dsimp only
    unfold rowJoin
    dsimp only
    split_ifs <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext g i
      exact rowJoin_shared ν block z.1 z.2.1 z.2.2 g i
    · apply Prod.ext
      · funext g i
        exact rowJoin_false ν block z.1 z.2.1 z.2.2 g i
      · funext g i
        exact rowJoin_true ν block z.1 z.2.1 z.2.2 g i

def rowWeight (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S) : ℝ :=
  ∏ g, ∏ i, P.mu g.val (x g i)

def rowProduct (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S) : ℕ :=
  ∏ g, ∏ i, (x g i).val

lemma rowWeight_sum (hV : ∀ g, 0 < P.V g) (S : P.BigGroup → Finset (Fin J)) :
    ∑ x : BigRowPartial S, rowWeight S x = 1 := by
  unfold rowWeight
  trans ∏ g : P.BigGroup, ∑ x : {i // i ∈ S g} → P.Prime g.val,
    ∏ i, P.mu g.val (x i)
  · exact (Fintype.prod_sum (fun (g : P.BigGroup)
      (x : {i // i ∈ S g} → P.Prime g.val) => ∏ i, P.mu g.val (x i))).symm
  apply Finset.prod_eq_one
  intro g _
  trans ∏ _i : {i // i ∈ S g}, ∑ x : P.Prime g.val, P.mu g.val x
  · exact (Fintype.prod_sum (fun (_i : {i // i ∈ S g}) (x : P.Prime g.val) =>
      P.mu g.val x)).symm
  · simp only [graph_mu_sum P g.val (hV g.val), Finset.prod_const_one]

lemma rowWeight_pos (hV : ∀ g, 0 < P.V g) (S : P.BigGroup → Finset (Fin J))
    (x : BigRowPartial S) : 0 < rowWeight S x := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact graph_mu_pos P g.val (hV g.val) _

lemma rowProduct_pos (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S) :
    0 < rowProduct S x := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact (P.prime g.val _ (x g i).property).pos

lemma row_split_product {R : Type*} [CommMonoid R] (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (v : ∀ g : P.BigGroup, Fin J → R) :
    (∏ g, ∏ i, v g i) =
      (∏ g, ∏ i : {i // i ∈ sharedRows ν g}, v g i.val) *
      (∏ g, ∏ i : {i // i ∈ patternAuxCoordinates ν block false g}, v g i.val) *
      (∏ g, ∏ i : {i // i ∈ patternAuxCoordinates ν block true g}, v g i.val) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  simp only [Finset.prod_coe_sort]
  unfold sharedRows patternAuxCoordinates
  cases hb : block g <;> simp only [hb, ite_true, Bool.false_eq_true,
    Bool.true_eq_false, ite_false, Finset.prod_empty, mul_one, one_mul]
  all_goals
    rw [← Finset.prod_union (Finset.sdiff_disjoint), Finset.sdiff_union_of_subset (Finset.subset_univ _)]

def sideCounts (ν : Pattern P J ell m) (block : P.BigGroup → Bool) (side : Bool) :=
  selectedCounts (patternAuxCoordinates ν block side)
abbrev SideTuple (ν : Pattern P J ell m) (block : P.BigGroup → Bool) (side : Bool) :=
  Blueprint.Analytic.Tuple (analyticGroups P) (sideCounts ν block side)

instance analyticTupleFintype (P : PrimeGroups) (k : P.Group → ℕ) :
    Fintype (Blueprint.Analytic.Tuple (analyticGroups P) k) :=
  inferInstanceAs (Fintype (∀ g : P.Group, Fin (k g) → P.Prime g))

def prefixSplit (ν : Pattern P J ell m) (block : P.BigGroup → Bool) :
    P.BigLabels J ≃ SharedRows ν × SideTuple ν block false × SideTuple ν block true :=
  (rowSplit ν block).trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (rowPartialTupleEquiv _) (rowPartialTupleEquiv _)))

def labelSplit (ν : Pattern P J ell m) (block : P.BigGroup → Bool) :
    P.BigLabels (J + ell) ≃
      (SharedRows ν × SideTuple ν block false × SideTuple ν block true) × P.BigLabels ell :=
  (splitBigLabels P J ell).trans (Equiv.prodCongr (prefixSplit ν block) (Equiv.refl _))

def labelJoin (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) : P.BigLabels (J + ell) :=
  (labelSplit ν block).symm ((s, a, b), t)

lemma idealMass_rowSplit (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (u : P.BigLabels J) :
    P.idealMass u = rowWeight (sharedRows ν) ((rowSplit ν block u).1) *
      rowWeight (patternAuxCoordinates ν block false) ((rowSplit ν block u).2.1) *
      rowWeight (patternAuxCoordinates ν block true) ((rowSplit ν block u).2.2) :=
  row_split_product ν block (fun g i => P.mu g.val (u g i))

lemma idealMass_prefixSplit (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (u : P.BigLabels J) :
    P.idealMass u = rowWeight (sharedRows ν) ((prefixSplit ν block u).1) *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false)
        ((prefixSplit ν block u).2.1) *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true)
        ((prefixSplit ν block u).2.2) := by
  rw [idealMass_rowSplit ν block u]
  change _ = rowWeight (sharedRows ν) ((rowSplit ν block u).1) *
    Blueprint.Analytic.tupleWeight (analyticGroups P) _
      (rowPartialTuple _ ((rowSplit ν block u).2.1)) *
    Blueprint.Analytic.tupleWeight (analyticGroups P) _
      (rowPartialTuple _ ((rowSplit ν block u).2.2))
  rw [rowPartialTuple_weight, rowPartialTuple_weight]
  rfl

lemma idealMass_labelJoin (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) :
    P.idealMass (labelJoin ν block s a b t) = rowWeight (sharedRows ν) s *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b * P.idealMass t := by
  rw [idealMass_split, idealMass_prefixSplit ν block]
  have he := (labelSplit ν block).apply_symm_apply ((s, a, b), t)
  change ((prefixSplit ν block) ((splitBigLabels P J ell (labelJoin ν block s a b t)).1),
    (splitBigLabels P J ell (labelJoin ν block s a b t)).2) = ((s, a, b), t) at he
  have hp : (prefixSplit ν block) ((splitBigLabels P J ell
      (labelJoin ν block s a b t)).1) = (s, a, b) := congrArg Prod.fst he
  have ht : (splitBigLabels P J ell (labelJoin ν block s a b t)).2 = t :=
    congrArg Prod.snd he
  rw [hp, ht]

end
end Erdos821.P4Bridge

end

-- Source module Erdos821.P4Bridge.Properties
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P : PrimeGroups} {J ell m : ℕ}

@[simp] lemma prefixSplit_apply (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (u : P.BigLabels J) :
    prefixSplit ν block u = ((fun g i => u g i.val),
      selectedAuxTuple ν block false u, selectedAuxTuple ν block true u) := rfl

@[simp] lemma labelSplit_apply (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (u : P.BigLabels (J + ell)) :
    labelSplit ν block u = ((fun g i => u g (ν.slot i.val),
      selectedLabelTuple ν block false u, selectedLabelTuple ν block true u),
      (splitBigLabels P J ell u).2) := rfl

@[simp] lemma labelSplit_join (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) : labelSplit ν block (labelJoin ν block s a b t) = ((s, a, b), t) :=
  (labelSplit ν block).apply_symm_apply _

@[simp] lemma selectedLabelTuple_join_false (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) : selectedLabelTuple ν block false (labelJoin ν block s a b t) = a :=
  congrArg (fun z => z.1.2.1) (labelSplit_join ν block s a b t)

@[simp] lemma selectedLabelTuple_join_true (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) : selectedLabelTuple ν block true (labelJoin ν block s a b t) = b :=
  congrArg (fun z => z.1.2.2) (labelSplit_join ν block s a b t)

lemma sideWeight_sum (hV : ∀ g, 0 < P.V g) (S : P.BigGroup → Finset (Fin J)) :
    (∑ a : Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S),
      Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S) a) = 1 := by
  have he : (∑ x : BigRowPartial S, rowWeight S x) =
      ∑ a : Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S),
        Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S) a := by
    apply Fintype.sum_equiv (rowPartialTupleEquiv S)
    intro x
    exact (rowPartialTuple_weight S x).symm
  rw [← he, rowWeight_sum hV S]

lemma sideWeight_pos (hV : ∀ g, 0 < P.V g) (S : P.BigGroup → Finset (Fin J))
    (a : Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S)) :
    0 < Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S) a := by
  rw [← (rowPartialTupleEquiv S).apply_symm_apply a]
  change 0 < Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts S)
    (rowPartialTuple S ((rowPartialTupleEquiv S).symm a))
  rw [rowPartialTuple_weight]
  exact rowWeight_pos hV S _

lemma sideProduct_pos (S : P.BigGroup → Finset (Fin J))
    (a : Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts S)) :
    0 < Blueprint.Analytic.product (analyticGroups P) (selectedCounts S) a := by
  rw [← (rowPartialTupleEquiv S).apply_symm_apply a]
  change 0 < Blueprint.Analytic.product (analyticGroups P) (selectedCounts S)
    (rowPartialTuple S ((rowPartialTupleEquiv S).symm a))
  rw [rowPartialTuple_product]
  exact rowProduct_pos S _

lemma prod_sharedRows {R : Type*} [CommMonoid R] (ν : Pattern P J ell m)
    (g : P.BigGroup) (v : Fin J → R) :
    (∏ i : {i // i ∈ sharedRows ν g}, v i.val) =
      ∏ i : Fin J, if i ∈ ν.changed g.val then 1 else v i := by
  rw [Finset.prod_coe_sort]
  have hs : sharedRows ν g = Finset.univ.filter (fun i => i ∉ ν.changed g.val) := by
    ext i
    simp [sharedRows]
  rw [hs, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ ν.changed g.val <;> simp [hi]

lemma sharedPrefixProduct_rows (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (a : P.BigLabels (J + ell)) :
    sharedPrefixProduct ν a = rowProduct (sharedRows ν) ((labelSplit ν block a).1.1) := by
  unfold sharedPrefixProduct rowProduct
  apply Finset.prod_congr rfl
  intro g _
  exact (prod_sharedRows ν g (fun i => (a g (ν.slot i)).val)).symm

lemma sharedLabelMass_rows (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (a : P.BigLabels (J + ell)) :
    sharedLabelMass ν a = rowWeight (sharedRows ν) ((labelSplit ν block a).1.1) := by
  unfold sharedLabelMass rowWeight
  apply Finset.prod_congr rfl
  intro g _
  rw [Fin.prod_univ_add]
  have ht : (∏ i : Fin ell, if ν.shared g.val (Fin.natAdd J i)
      then P.mu g.val (a g (Fin.natAdd J i)) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [if_neg (not_shared_natAdd ν g.val i)]
  rw [ht, mul_one]
  change _ = ∏ i : {i // i ∈ sharedRows ν g}, P.mu g.val (a g (ν.slot i.val))
  rw [prod_sharedRows ν g (fun i => P.mu g.val (a g (ν.slot i)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [shared_castAdd_iff]
  by_cases hi : i ∈ ν.changed g.val <;> simp [hi] <;> rfl

lemma matchesBig_rows (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (a b : P.BigLabels (J + ell)) :
    ν.matchesBig a b ↔ (labelSplit ν block a).1.1 = (labelSplit ν block b).1.1 := by
  constructor
  · intro hab
    funext g i
    have hi : i.val ∉ ν.changed g.val := by simpa [sharedRows] using i.property
    exact hab g (ν.slot i.val) ⟨i.val, rfl, hi⟩
  · intro hab g i hi
    obtain ⟨j, rfl, hj⟩ := hi
    have hz : j ∈ sharedRows ν g := by simp [sharedRows, hj]
    exact congrFun (congrFun hab g) ⟨j, hz⟩

@[simp] lemma matchesBig_join (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s s' : SharedRows ν) (a a' : SideTuple ν block false)
    (b b' : SideTuple ν block true) (t t' : P.BigLabels ell) :
    ν.matchesBig (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') ↔ s = s' := by
  rw [matchesBig_rows ν block]
  simp only [labelSplit_join]

lemma freshMass_join (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (s : SharedRows ν) (a : SideTuple ν block false)
    (b : SideTuple ν block true) (t : P.BigLabels ell) :
    ν.freshMass (labelJoin ν block s a b t) =
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b * P.idealMass t := by
  rw [freshMass_eq_div_shared ν hV (fun _ _ _ => rfl), idealMass_labelJoin,
    sharedLabelMass_rows ν block, labelSplit_join]
  have hn := (rowWeight_pos hV (sharedRows ν) s).ne'
  field_simp [hn]

lemma selectedEndpoint_join_false (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) : selectedEndpoint ν block false (labelJoin ν block s a b t) =
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a := by
  rw [← selectedLabelTuple_product, selectedLabelTuple_join_false]
  rfl

lemma selectedEndpoint_join_true (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) : selectedEndpoint ν block true (labelJoin ν block s a b t) =
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b := by
  rw [← selectedLabelTuple_product, selectedLabelTuple_join_true]
  rfl

lemma sharedPrefixProduct_join_rows (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) : sharedPrefixProduct ν (labelJoin ν block s a b t) =
      rowProduct (sharedRows ν) s := by
  rw [sharedPrefixProduct_rows ν block, labelSplit_join]

lemma selectedAuxTuple_prefixJoin_false (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) :
    selectedAuxTuple ν block false ((prefixSplit ν block).symm (s, a, b)) = a :=
  congrArg (fun z => z.2.1) ((prefixSplit ν block).apply_symm_apply (s, a, b))

lemma selectedAuxTuple_prefixJoin_true (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) :
    selectedAuxTuple ν block true ((prefixSplit ν block).symm (s, a, b)) = b :=
  congrArg (fun z => z.2.2) ((prefixSplit ν block).apply_symm_apply (s, a, b))

lemma idealMass_prefixJoin (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) :
    P.idealMass ((prefixSplit ν block).symm (s, a, b)) = rowWeight (sharedRows ν) s *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b := by
  rw [idealMass_prefixSplit ν block, Equiv.apply_symm_apply]

lemma prefixProduct_labelJoin (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) :
    prefixProduct ((splitBigLabels P J ell (labelJoin ν block s a b t)).1) =
      rowProduct (sharedRows ν) s *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b := by
  rw [prefixProduct_split ν block, sharedPrefixProduct_join_rows,
    selectedEndpoint_join_false, selectedEndpoint_join_true]

lemma DBig_labelJoin (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s s' : SharedRows ν) (a a' : SideTuple ν block false) (b b' : SideTuple ν block true)
    (t : P.BigLabels ell) :
    ν.DBig (labelJoin ν block s a b t) ((prefixSplit ν block).symm (s', a', b')) =
      rowProduct (sharedRows ν) s *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a' *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b' := by
  rw [DBig_split ν block, sharedPrefixProduct_join_rows, ← selectedAuxTuple_product,
    ← selectedAuxTuple_product, selectedAuxTuple_prefixJoin_false, selectedAuxTuple_prefixJoin_true]
  rfl

lemma splitBigLabels_labelJoin (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) : splitBigLabels P J ell (labelJoin ν block s a b t) =
      ((prefixSplit ν block).symm (s, a, b), t) := by
  change splitBigLabels P J ell ((splitBigLabels P J ell).symm
    ((prefixSplit ν block).symm (s, a, b), t)) = _
  exact (splitBigLabels P J ell).apply_symm_apply _

lemma multiplier_factor (C D E : ℕ) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E)
    (θ ζ : ℝ) :
    imaginaryPower (C * D * E) ζ * phase (θ * (C * D * E)) =
      Blueprint.Analytic.mellin C ζ *
        (Blueprint.Analytic.mellin ((D : ℝ) * E) ζ *
          Blueprint.Analytic.e ((θ * C) * D * E)) := by
  rw [Nat.mul_assoc, imaginaryPower_mul C (D * E) hC (Nat.mul_pos hD hE)]
  simp only [imaginaryPower_eq_mellin, Nat.cast_mul, phase_mul_shift, mul_assoc]

end
end Erdos821.P4Bridge

end

-- Source module Erdos821.P4Bridge.FiniteComparison
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open P4Probe
noncomputable section

lemma weighted_mean_sq_le {A : Type*} [Fintype A] (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) (f : A → ℂ) :
    ‖∑ a, (w a : ℂ) * f a‖ ^ 2 ≤ ∑ a, w a * ‖f a‖ ^ 2 := by
  have h := weighted_pair_le w hw (fun _ => 1) f (fun _ => 1) (by simp)
  simp only [star_one, mul_one, norm_one, one_pow] at h
  rw [hsum, Real.sqrt_one, one_mul] at h
  have he : 0 ≤ ∑ a, w a * ‖f a‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hw a) (sq_nonneg _))
  have hh := Real.sq_sqrt he
  nlinarith [norm_nonneg (∑ a, (w a : ℂ) * f a), Real.sqrt_nonneg (∑ a, w a * ‖f a‖ ^ 2)]

lemma sum_pair_factor {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (f : A → ℂ) (g : B → ℂ) (K : ℂ) :
    (∑ a, ∑ b, ((w a * v b : ℝ) : ℂ) * star (f a) * g b * K) =
      star (∑ a, (w a : ℂ) * f a) * (∑ b, (v b : ℂ) * g b) * K := by
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma sum_four_factor {A T B U : Type*} [Fintype A] [Fintype T] [Fintype B] [Fintype U]
    (w : A → ℝ) (wt : T → ℝ) (v : B → ℝ) (vu : U → ℝ)
    (f : A → T → ℂ) (g : B → U → ℂ) (K : ℂ) :
    (∑ a, ∑ t, ∑ b, ∑ u,
      ((w a * wt t * v b * vu u : ℝ) : ℂ) * star (f a t) * g b u * K) =
      star (∑ a, ∑ t, ((w a * wt t : ℝ) : ℂ) * f a t) *
        (∑ b, ∑ u, ((v b * vu u : ℝ) : ℂ) * g b u) * K := by
  have hh := sum_pair_factor (fun x : A × T => w x.1 * wt x.2)
    (fun x : B × U => v x.1 * vu x.2) (fun x => f x.1 x.2) (fun x => g x.1 x.2) K
  simpa only [Fintype.sum_prod_type, mul_assoc] using hh

lemma sum_seven_permute {A B C D E F G : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
    (H : A → B → C → D → E → F → G → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, H a b c d e f g) =
      ∑ b, ∑ d, ∑ f, ∑ g, ∑ a, ∑ c, ∑ e, H a b c d e f g := by
  let e : (A × B × C × D × E × F × G) ≃ (B × D × F × G × A × C × E) :=
    { toFun := fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2,
        x.1, x.2.2.1, x.2.2.2.2.1)
      invFun := fun x => (x.2.2.2.2.1, x.1, x.2.2.2.2.2.1, x.2.1,
        x.2.2.2.2.2.2, x.2.2.1, x.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hh : (∑ x : A × B × C × D × E × F × G,
      H x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) =
      ∑ x : B × D × F × G × A × C × E,
        H x.2.2.2.2.1 x.1 x.2.2.2.2.2.1 x.2.1 x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1 := by
    apply Fintype.sum_equiv e
    intro x
    rfl
  simpa only [Fintype.sum_prod_type] using hh

lemma mean_product_sq_le {A T : Type*} [Fintype A] [Fintype T]
    (w : A → ℝ) (v : T → ℝ) (hw : ∀ a, 0 ≤ w a) (hv : ∀ t, 0 ≤ v t)
    (hsw : ∑ a, w a = 1) (hsv : ∑ t, v t = 1) (f : A → T → ℂ) :
    ‖∑ a, ∑ t, ((w a * v t : ℝ) : ℂ) * f a t‖ ^ 2 ≤
      ∑ a, ∑ t, w a * v t * ‖f a t‖ ^ 2 := by
  have h := weighted_mean_sq_le (fun x : A × T => w x.1 * v x.2)
    (fun x => mul_nonneg (hw x.1) (hv x.2))
    (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hsv, mul_one]; exact hsw)
    (fun x => f x.1 x.2)
  simpa only [Fintype.sum_prod_type] using h

lemma sum_six_permute {A B C D E F : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    (H : A → B → C → D → E → F → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, H a b c d e f) =
      ∑ b, ∑ d, ∑ a, ∑ c, ∑ e, ∑ f, H a b c d e f := by
  let e : (A × B × C × D × E × F) ≃ (B × D × A × C × E × F) :=
    { toFun := fun x => (x.2.1, x.2.2.2.1, x.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)
      invFun := fun x => (x.2.2.1, x.1, x.2.2.2.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hh : (∑ x : A × B × C × D × E × F,
      H x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) =
      ∑ x : B × D × A × C × E × F,
        H x.2.2.1 x.1 x.2.2.2.1 x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
    apply Fintype.sum_equiv e
    intro x
    rfl
  simpa only [Fintype.sum_prod_type] using hh

end
end Erdos821.P4Bridge

end

-- Source module Erdos821.P4Bridge.ConditionalTests
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P : PrimeGroups} {J ell m : ℕ}

lemma sum_labels {R : Type*} [AddCommMonoid R] (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (H : P.BigLabels (J + ell) → R) :
    (∑ a, H a) = ∑ s : SharedRows ν, ∑ x : SideTuple ν block false,
      ∑ y : SideTuple ν block true, ∑ t : P.BigLabels ell, H (labelJoin ν block s x y t) := by
  calc
    _ = ∑ z, H ((labelSplit ν block).symm z) := by
      apply Fintype.sum_equiv (labelSplit ν block)
      intro a
      simp only [Equiv.symm_apply_apply]
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl

lemma sum_prefix {R : Type*} [AddCommMonoid R] (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (H : P.BigLabels J → R) :
    (∑ a, H a) = ∑ s : SharedRows ν, ∑ x : SideTuple ν block false,
      ∑ y : SideTuple ν block true, H ((prefixSplit ν block).symm (s, x, y)) := by
  calc
    _ = ∑ z, H ((prefixSplit ν block).symm z) := by
      apply Fintype.sum_equiv (prefixSplit ν block)
      intro a
      simp only [Equiv.symm_apply_apply]
    _ = _ := by simp only [Fintype.sum_prod_type]

def conditionalF (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (f : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν) (y : SideTuple ν block true) : ℂ :=
  ∑ x : SideTuple ν block false, ∑ t : P.BigLabels ell,
    ((Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x *
      P.idealMass t : ℝ) : ℂ) * f (labelJoin ν block s x y t)

def conditionalG (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (g : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν) (x : SideTuple ν block false) : ℂ :=
  ∑ y : SideTuple ν block true, ∑ t : P.BigLabels ell,
    ((Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y *
      P.idealMass t : ℝ) : ℂ) * g (labelJoin ν block s x y t)

lemma conditionalF_energy_le (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (f : P.BigLabels (J + ell) → ℂ) :
    (∑ s, rowWeight (sharedRows ν) s *
      ∑ y, Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y *
        ‖conditionalF ν block f s y‖ ^ 2) ≤ ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
  let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false)
  let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true)
  have hmean (s : SharedRows ν) (y : SideTuple ν block true) :
      ‖conditionalF ν block f s y‖ ^ 2 ≤
        ∑ x, ∑ t : P.BigLabels ell, wx x * P.idealMass t * ‖f (labelJoin ν block s x y t)‖ ^ 2 :=
    mean_product_sq_le wx (P.idealMass (M := ell))
      (fun x => (sideWeight_pos hV _ x).le) (fun t => (idealMass_pos P ell hV t).le)
      (sideWeight_sum hV _) (idealMass_sum P ell hV) (fun x t => f (labelJoin ν block s x y t))
  calc
    _ ≤ ∑ s, rowWeight (sharedRows ν) s * ∑ y, wy y *
        (∑ x, ∑ t : P.BigLabels ell, wx x * P.idealMass t * ‖f (labelJoin ν block s x y t)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (rowWeight_pos hV _ s).le
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hmean s y) (sideWeight_pos hV _ y).le
    _ = ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
      rw [sum_labels ν block]
      simp only [idealMass_labelJoin]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [wx, wy]
      ring

lemma conditionalG_energy_le (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (g : P.BigLabels (J + ell) → ℂ) :
    (∑ s, rowWeight (sharedRows ν) s *
      ∑ x, Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x *
        ‖conditionalG ν block g s x‖ ^ 2) ≤ ∑ a, P.idealMass a * ‖g a‖ ^ 2 := by
  let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false)
  let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true)
  have hmean (s : SharedRows ν) (x : SideTuple ν block false) :
      ‖conditionalG ν block g s x‖ ^ 2 ≤
        ∑ y, ∑ t : P.BigLabels ell, wy y * P.idealMass t * ‖g (labelJoin ν block s x y t)‖ ^ 2 :=
    mean_product_sq_le wy (P.idealMass (M := ell))
      (fun y => (sideWeight_pos hV _ y).le) (fun t => (idealMass_pos P ell hV t).le)
      (sideWeight_sum hV _) (idealMass_sum P ell hV) (fun y t => g (labelJoin ν block s x y t))
  calc
    _ ≤ ∑ s, rowWeight (sharedRows ν) s * ∑ x, wx x *
        (∑ y, ∑ t : P.BigLabels ell, wy y * P.idealMass t * ‖g (labelJoin ν block s x y t)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (rowWeight_pos hV _ s).le
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hmean s x) (sideWeight_pos hV _ x).le
    _ = ∑ a, P.idealMass a * ‖g a‖ ^ 2 := by
      rw [sum_labels ν block]
      simp only [idealMass_labelJoin]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [wx, wy]
      ring

end
end Erdos821.P4Bridge

end

-- Source module Erdos821.P4Bridge.AveragedTests
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P : PrimeGroups} {J ell m : ℕ}

lemma bigAverage_congr_outside (M : ℕ) (S : P.BigGroup → Finset (Fin M))
    (f : P.BigLabels M → ℂ) (a b : P.BigLabels M)
    (hab : ∀ g i, i ∉ S g → a g i = b g i) :
    bigCoordinateAverage P M S f a = bigCoordinateAverage P M S f b := by
  unfold bigCoordinateAverage
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  funext g i
  by_cases hi : i ∈ S g
  · simp [hi]
  · simp [hi, hab g i hi]

@[simp] lemma labelJoin_slot (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) (g : P.BigGroup) (i : Fin J) :
    labelJoin ν block s a b t g (ν.slot i) =
      rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g i := by
  change Fin.addCases (motive := fun _ => P.Prime g.val) (rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g)
    (t g) (Fin.castAdd ell i) = _
  simp

@[simp] lemma labelJoin_tail (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) (g : P.BigGroup) (i : Fin ell) :
    labelJoin ν block s a b t g (Fin.natAdd J i) = t g i := by
  change Fin.addCases (motive := fun _ => P.Prime g.val) (rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g)
    (t g) (Fin.natAdd J i) = _
  simp

lemma bigAverage_join_false (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (f : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν)
    (a a' : SideTuple ν block false) (b : SideTuple ν block true) (t : P.BigLabels ell) :
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block false) f
      (labelJoin ν block s a b t) =
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block false) f
      (labelJoin ν block s a' b t) := by
  apply bigAverage_congr_outside
  intro g i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro hnot
    have hs : Fin.castAdd ell j = ν.slot j := rfl
    rw [hs] at hnot ⊢
    rw [labelJoin_slot, labelJoin_slot]
    by_cases hi : j ∈ ν.changed g.val
    · by_cases hb : block g = false
      · have hmem : ν.slot j ∈ patternSideCoordinates ν block false g := by
          simp only [patternSideCoordinates, hb, ite_true]
          exact Finset.mem_image.mpr ⟨j, hi, rfl⟩
        exact False.elim (hnot hmem)
      · simp [rowJoin, hi, hb]
    · simp only [rowJoin, hi, dite_false]
  · intro _
    simp only [labelJoin_tail]

lemma bigAverage_join_true (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (f : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν)
    (a : SideTuple ν block false) (b b' : SideTuple ν block true) (t : P.BigLabels ell) :
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block true) f
      (labelJoin ν block s a b t) =
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block true) f
      (labelJoin ν block s a b' t) := by
  apply bigAverage_congr_outside
  intro g i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro hnot
    have hs : Fin.castAdd ell j = ν.slot j := rfl
    rw [hs] at hnot ⊢
    rw [labelJoin_slot, labelJoin_slot]
    by_cases hi : j ∈ ν.changed g.val
    · by_cases hb : block g = false
      · simp only [rowJoin, hi, hb, dite_true]
      · have htrue : block g = true := by cases h : block g <;> simp_all
        have hmem : ν.slot j ∈ patternSideCoordinates ν block true g := by
          simp only [patternSideCoordinates, htrue, ite_true]
          exact Finset.mem_image.mpr ⟨j, hi, rfl⟩
        exact False.elim (hnot hmem)
    · simp only [rowJoin, hi, dite_false]
  · intro _
    simp only [labelJoin_tail]

end
end Erdos821.P4Bridge

end

-- Source module Erdos821.P4Bridge.RawPairing
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P : PrimeGroups} {J ell m : ℕ}

lemma rawPrefixKernel_join (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s s' : SharedRows ν) (a a' : SideTuple ν block false) (b b' : SideTuple ν block true)
    (t t' : P.BigLabels ell) (θ ζ : ℝ) :
    rawPrefixKernel P J ell θ ζ (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') =
      if (s, a, b) = (s', a', b') then
        (P.idealMass t' : ℂ) * imaginaryPower
          (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
          phase (θ * (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))
      else 0 := by
  unfold rawPrefixKernel rawTransition
  rw [splitBigLabels_labelJoin, splitBigLabels_labelJoin]
  have hp : (prefixSplit ν block).symm (s, a, b) = (prefixSplit ν block).symm (s', a', b') ↔
      (s, a, b) = (s', a', b') := (prefixSplit ν block).symm.injective.eq_iff
  simp only [hp]
  have hprod := prefixProduct_labelJoin ν block s a b t
  rw [splitBigLabels_labelJoin] at hprod
  simp only at hprod
  rw [hprod]
  split_ifs <;> simp

lemma rawFullPair_states (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (θ ζ : ℝ) (f g : P.BigLabels (J + ell) → ℂ) :
    idealFullPair (rawPrefixKernel P J ell θ ζ) f g =
      ∑ s : SharedRows ν, ∑ a : SideTuple ν block false, ∑ b : SideTuple ν block true,
        ∑ t : P.BigLabels ell, ∑ t' : P.BigLabels ell,
          ((rowWeight (sharedRows ν) s *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b *
            P.idealMass t * P.idealMass t' : ℝ) : ℂ) *
          star (f (labelJoin ν block s a b t)) * g (labelJoin ν block s a b t') *
          (imaginaryPower (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
          phase (θ * (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))) := by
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
  simp only [rawPrefixKernel_join, idealMass_labelJoin, Prod.mk.injEq, ite_and,
    mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  apply Finset.sum_congr rfl
  intro t' _
  simp only [Complex.ofReal_mul]
  ring

lemma conditionalF_eq_tail (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (f : P.BigLabels (J + ell) → ℂ)
    (hf : ∀ s a a' b t, f (labelJoin ν block s a b t) = f (labelJoin ν block s a' b t))
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) :
    conditionalF ν block f s b = ∑ t : P.BigLabels ell,
      (P.idealMass t : ℂ) * f (labelJoin ν block s a b t) := by
  have hs : (∑ x : SideTuple ν block false,
      (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x : ℂ)) = 1 := by
    exact_mod_cast sideWeight_sum hV (patternAuxCoordinates ν block false)
  unfold conditionalF
  simp_rw [hf s _ a b, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hs, one_mul]

lemma conditionalG_eq_tail (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (g : P.BigLabels (J + ell) → ℂ)
    (hg : ∀ s a b b' t, g (labelJoin ν block s a b t) = g (labelJoin ν block s a b' t))
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) :
    conditionalG ν block g s a = ∑ t : P.BigLabels ell,
      (P.idealMass t : ℂ) * g (labelJoin ν block s a b t) := by
  have hs : (∑ y : SideTuple ν block true,
      (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y : ℂ)) = 1 := by
    exact_mod_cast sideWeight_sum hV (patternAuxCoordinates ν block true)
  unfold conditionalG
  simp_rw [hg s a _ b, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hs, one_mul]

def rawConditional (ν : Pattern P J ell m) (block : P.BigGroup → Bool) (C : ℕ) (θ ζ : ℝ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) : ℂ :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun b =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun a =>
      star (f b) * g a *
      (Blueprint.Analytic.mellin
        ((Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a : ℝ) *
          Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
      Blueprint.Analytic.e ((θ * C) *
        Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
        Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))

lemma rawFullPair_conditional (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ) (f g : P.BigLabels (J + ell) → ℂ)
    (hf : ∀ s a a' b t, f (labelJoin ν block s a b t) = f (labelJoin ν block s a' b t))
    (hg : ∀ s a b b' t, g (labelJoin ν block s a b t) = g (labelJoin ν block s a b' t)) :
    idealFullPair (rawPrefixKernel P J ell θ ζ) f g =
      ∑ s : SharedRows ν, (rowWeight (sharedRows ν) s : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        rawConditional ν block (rowProduct (sharedRows ν) s) θ ζ
          (conditionalF ν block f s) (conditionalG ν block g s) := by
  rw [rawFullPair_states]
  apply Finset.sum_congr rfl
  intro s _
  unfold rawConditional Blueprint.Analytic.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [conditionalF_eq_tail ν block hV f hf s a b, conditionalG_eq_tail ν block hV g hg s a b]
  dsimp only [sideCounts]
  rw [multiplier_factor _ _ _ (rowProduct_pos _ s)
    (sideProduct_pos _ a) (sideProduct_pos _ b) θ ζ]
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t' _
  apply Finset.sum_congr rfl
  intro t _
  ring

end
end Erdos821.P4Bridge

end
