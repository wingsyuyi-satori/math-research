module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU028
public import XU067
public import XU068
public import XUCommon

@[expose] public section

-- Source module Erdos821.P5.ComparisonFactors
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The free product in one comparison block, with no shared coordinates. -/
def comparisonFreeProduct {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (u : FreeDraw ν) : ℕ :=
  ∏ g : G.BigGroup, ∏ i : Fin J,
    if hi : block g = side ∧ i ∈ ν.changed g.val then
      (u ⟨g.val, ⟨i, hi.2⟩⟩).val else 1

/-- Only the specified big unshared marks occur in this endpoint product. -/
def comparisonMarkProduct {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (r : UnsharedDraw ν) : ℕ :=
  ∏ g : G.BigGroup, ∏ i : Fin J,
    if hi : block g = side ∧ i ∈ ν.changed g.val then
      (r g.val ⟨ν.slot i, changed_slot_unshared ν g.val i hi.2⟩).val else 1

theorem selectedProduct_assembleAux {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (u : FreeDraw ν) (z : SharedDraw ν) :
    selectedProduct ν block side (fun g => assembleAux ν u z g.val) =
      comparisonFreeProduct ν block side u := by
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hc : block g = side ∧ i ∈ ν.changed g.val
  · rw [ite_eq_left hc, dite_eq_left hc]
    exact congrArg Subtype.val (assembleAux_free ν u z g.val ⟨i, hc.2⟩)
  · rw [ite_eq_right hc, dite_eq_right hc]

theorem selectedEndpoint_assembleLabels {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (r : UnsharedDraw ν) (z : SharedDraw ν) :
    selectedEndpoint ν block side (G.restrictBig (assembleLabels ν z r)) =
      comparisonMarkProduct ν block side r := by
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hc : block g = side ∧ i ∈ ν.changed g.val
  · rw [ite_eq_left hc, dite_eq_left hc]
    change (assembleLabels ν z r g.val (ν.slot i)).val = _
    exact congrArg Subtype.val
      (assembleLabels_unshared ν z r g.val
        ⟨ν.slot i, changed_slot_unshared ν g.val i hc.2⟩)
  · rw [ite_eq_right hc, dite_eq_right hc]

theorem comparisonMarkProduct_big_ext {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (r s : UnsharedDraw ν) (hrs : ∀ g : G.BigGroup, r g.val = s g.val) :
    comparisonMarkProduct ν block side r = comparisonMarkProduct ν block side s := by
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> simp only [hrs g]

theorem freeProduct_eq_selectedProducts {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (u : G.Aux J) :
    freeProduct ν u = selectedProduct ν block false (fun g => u g.val) *
      selectedProduct ν block true (fun g => u g.val) := by
  let f : G.Group → ℕ := fun g =>
    ∏ i : Fin J, if i ∈ ν.changed g then (u g i).val else 1
  have hall : freeProduct ν u = ∏ g, f g := by
    unfold freeProduct f
    apply Finset.prod_congr rfl
    intro g hg
    rw [← Finset.prod_filter]
    simp
  have hbig : (∏ g, f g) = ∏ g : G.BigGroup, f g.val := by
    calc
      _ = ∏ g ∈ G.bigGroups, f g := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro g hg hgb
        have hfalse : G.big g = false := by
          simpa [Blueprint.Graph.PrimeGroups.bigGroups] using hgb
        simp [f, ν.small g hfalse]
      _ = _ := Finset.prod_subtype G.bigGroups
        (fun g => by simp [Blueprint.Graph.PrimeGroups.bigGroups]) f
  rw [hall, hbig]
  unfold selectedProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g hg
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  dsimp only [f]
  cases block g <;> by_cases hc : i ∈ ν.changed g.val <;> simp [hc]

/-- The actual stripped displacement is the product of the two blocks. -/
theorem freeDrawProduct_eq_comparisonProducts {G : Blueprint.Graph.PrimeGroups}
    {J ell m : ℕ} (ν : Pattern G J ell m) (block : G.BigGroup → Bool)
    (u : FreeDraw ν) (z : SharedDraw ν) :
    freeDrawProduct ν u = comparisonFreeProduct ν block false u *
      comparisonFreeProduct ν block true u := by
  rw [← freeProduct_assembleAux ν u z, freeProduct_eq_selectedProducts,
    selectedProduct_assembleAux, selectedProduct_assembleAux]

def comparisonCellCharacter {Q : ℕ} (h : ℝ) (j : ℤ)
    (χ : CharacterIndex Q) (n : ℕ) : ℂ :=
  if cell h n = j then charValue χ n else 0

theorem comparisonCellCharacter_norm_le {Q : ℕ} (h : ℝ) (j : ℤ)
    (χ : CharacterIndex Q) (n : ℕ) : ‖comparisonCellCharacter h j χ n‖ ≤ 1 := by
  unfold comparisonCellCharacter
  split_ifs
  · exact P4Char.norm_part Q χ n
  · simp

/-- Retained-cell normalization. It is zero on discarded cells. -/
def comparisonCellInverse {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (h ξ : ℝ) (j : ℤ) : ℂ :=
  if ξ ≤ selectedCellMass ν block side h j then
    (selectedCellMass ν block side h j : ℂ)⁻¹ else 0

theorem comparisonCellInverse_norm_le {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (h ξ : ℝ) (j : ℤ) (hξ : 0 < ξ) :
    ‖comparisonCellInverse ν block side h ξ j‖ ≤ ξ⁻¹ := by
  unfold comparisonCellInverse
  split_ifs with hv
  · have hpos : 0 < selectedCellMass ν block side h j := hξ.trans_le hv
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact inv_le_inv₀ hpos hξ |>.mpr hv
  · simp only [norm_zero]
    positivity

/-- Fixing the free cell separates the kernel into a free character value
and an endpoint mark function. This includes zero-mass and discarded cells. -/
theorem selectedKernel_cell_expansion {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (Q : ℕ) (h ξ : ℝ) (j : ℤ) (D X : ℕ) (hD : cell h D = j) :
    selectedKernel ν block side Q h ξ D X =
      comparisonCellInverse ν block side h ξ j *
        ∑ χ ∈ primitiveCharacters Q,
          star (charValue χ D) * comparisonCellCharacter h j χ X := by
  by_cases hX : cell h X = j
  · simp only [selectedKernel, hD, hX, comparisonCellInverse,
      comparisonCellCharacter, ite_true, true_and]
    split_ifs <;> simp
  · have hDX : ¬cell h D = cell h X := by simpa only [hD, eq_comm] using hX
    simp [selectedKernel, hDX, comparisonCellCharacter, hX]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonProductBounds
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem comparisonFreeProduct_pos {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (u : FreeDraw ν) : 0 < comparisonFreeProduct ν block side u := by
  apply Finset.prod_pos
  intro g hg
  apply Finset.prod_pos
  intro i hi
  split_ifs
  · exact (G.prime g.val _ (u _).property).pos
  · exact Nat.zero_lt_one

theorem comparisonFreeProduct_log_le {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (u : FreeDraw ν) (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ g : G.BigGroup, ∀ i : {i : Fin J // i ∈ ν.changed g.val},
      Real.log ((u ⟨g.val, i⟩).val : ℝ) ≤ R) :
    Real.log (comparisonFreeProduct ν block side u) ≤
      (m : ℝ) * Fintype.card G.BigGroup * R := by
  let f (g : G.BigGroup) (i : Fin J) : ℕ :=
    if hi : block g = side ∧ i ∈ ν.changed g.val then
      (u ⟨g.val, ⟨i, hi.2⟩⟩).val else 1
  have hf (g : G.BigGroup) (i : Fin J) : 0 < (f g i : ℝ) := by
    dsimp only [f]
    split_ifs
    · exact_mod_cast (G.prime g.val _ (u _).property).pos
    · norm_num
  change Real.log ((∏ g : G.BigGroup, ∏ i : Fin J, f g i : ℕ) : ℝ) ≤ _
  simp only [Nat.cast_prod]
  rw [Real.log_prod (fun g hg => (Finset.prod_pos (fun i hi => hf g i)).ne')]
  simp_rw [Real.log_prod (fun i hi => (hf _ i).ne')]
  have hterm (g : G.BigGroup) (i : Fin J) :
      Real.log (f g i : ℝ) ≤ if i ∈ ν.changed g.val then R else 0 := by
    dsimp only [f]
    by_cases hsel : block g = side ∧ i ∈ ν.changed g.val
    · rw [dite_eq_left hsel, ite_eq_left hsel.2]
      exact hp g ⟨i, hsel.2⟩
    · rw [dite_eq_right hsel, Nat.cast_one, Real.log_one]
      split_ifs
      · exact hR
      · rfl
  have hg (g : G.BigGroup) : (∑ i : Fin J, Real.log (f g i : ℝ)) ≤ (m : ℝ) * R := by
    calc
      _ ≤ ∑ i : Fin J, if i ∈ ν.changed g.val then R else 0 :=
        Finset.sum_le_sum (fun i hi => hterm g i)
      _ = ((ν.changed g.val).card : ℝ) * R := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ν.bound g.val) hR
  calc
    _ ≤ ∑ _g : G.BigGroup, (m : ℝ) * R := Finset.sum_le_sum (fun g h => hg g)
    _ = _ := by simp; ring

theorem admissible_comparisonFreeProduct_log_le (P : Geometry) (G : PrimeGroups) (x : ℝ)
    {J ell m : ℕ} (ν : Pattern G.graph J ell m) (block : G.graph.BigGroup → Bool)
    (side : Bool) (u : FreeDraw ν) (hL : 1 ≤ L x) (hG : Admissible P x G) :
    Real.log (comparisonFreeProduct ν block side u) ≤
      2 * (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
  have hLpos : 0 < L x := by linarith
  have hb := comparisonFreeProduct_log_le ν block side u (L x ^ P.d)
    (Real.rpow_nonneg hLpos.le _) (by
      intro g i
      have hpos : (0 : ℝ) < (u ⟨g.val, i⟩).val := by
        exact_mod_cast (G.prime g.val _ (u _).property).pos
      exact (Real.log_le_log hpos
        (admissible_prime_upper P G x hL hG g.val _ (u _).property)).trans_eq
          (Real.log_exp _))
  have hcard : (Fintype.card G.graph.BigGroup : ℝ) ≤ 2 * P.C₀ * T x := by
    have hc : Fintype.card G.graph.BigGroup ≤ G.size := by
      simpa only [Fintype.card_fin] using
        Fintype.card_subtype_le (fun g : Fin G.size => G.graph.big g = true)
    exact (Nat.cast_le.mpr hc).trans (admissible_count_le P G x hG)
  calc
    _ ≤ (m : ℝ) * Fintype.card G.graph.BigGroup * L x ^ P.d := hb
    _ ≤ (m : ℝ) * (2 * P.C₀ * T x) * L x ^ P.d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg m))
        (Real.rpow_nonneg hLpos.le _)
    _ = _ := by ring

theorem comparisonFreeProduct_selected_prime_dvd {G : Blueprint.Graph.PrimeGroups}
    {J ell m : ℕ} (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (u : FreeDraw ν) (g : G.BigGroup) (i : Fin J)
    (hg : block g = side) (hi : i ∈ ν.changed g.val) :
    (u ⟨g.val, ⟨i, hi⟩⟩).val ∣ comparisonFreeProduct ν block side u := by
  let f (g : G.BigGroup) (i : Fin J) : ℕ :=
    if hc : block g = side ∧ i ∈ ν.changed g.val then
      (u ⟨g.val, ⟨i, hc.2⟩⟩).val else 1
  have hinner := Finset.dvd_prod_of_mem (fun j : Fin J => f g j) (Finset.mem_univ i)
  have houter := Finset.dvd_prod_of_mem (fun g : G.BigGroup => ∏ j : Fin J, f g j)
    (Finset.mem_univ g)
  have he : f g i = (u ⟨g.val, ⟨i, hi⟩⟩).val := by simp [f, hg, hi]
  rw [he] at hinner
  exact hinner.trans houter

theorem admissible_comparisonFreeProduct_lower (P : Geometry) (G : PrimeGroups) (x : ℝ)
    {J ell m : ℕ} (ν : Pattern G.graph J ell m) (block : G.graph.BigGroup → Bool)
    (side : Bool) (u : FreeDraw ν) (hG : Admissible P x G)
    (hne : ∃ g : G.graph.BigGroup, block g = side ∧ (ν.changed g.val).Nonempty) :
    Real.exp (L x ^ P.c) ≤ (comparisonFreeProduct ν block side u : ℝ) := by
  obtain ⟨g, hg, i, hi⟩ := hne
  have hsmall : g.val ∉ G.small := by
    simpa only [PrimeGroups.graph, decide_eq_true_eq] using g.property
  have hp := hG.2.2.2.1 g.val _ (u ⟨g.val, ⟨i, hi⟩⟩).property
  simp only [hsmall, ite_false] at hp
  have hdiv := comparisonFreeProduct_selected_prime_dvd ν block side u g i hg hi
  exact hp.1.trans (Nat.cast_le.mpr
    (Nat.le_of_dvd (comparisonFreeProduct_pos ν block side u) hdiv))

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonMarkedSeparation
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- A single endpoint's actual unshared marked weight. -/
def unsharedMarkedFunction {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (ν : Pattern G.graph J P.ell m) (b : UnsharedDraw ν → ℂ) (n : ℕ) : ℂ :=
  ((strippedDamping P ν n * ν.physicalTargetMass : ℝ) : ℂ) *
    ∑ r : UnsharedDraw ν, if UnsharedPhysical ν n r then b r else 0

theorem unsharedMarkedFunction_eq_weightedMarks {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (ν : Pattern G.graph J P.ell m) (b : UnsharedDraw ν → ℂ) (n : ℕ) :
    unsharedMarkedFunction ν b n =
      weightedMarks G P.q ν.t (fun z => b ((unsharedTupleEquiv ν).symm z)) n := by
  have hm : ν.physicalTargetMass = ∏ g, (mass G g)⁻¹ ^ ν.t g := by
    unfold Pattern.physicalTargetMass
    simp only [graph_mass, zpow_neg, zpow_natCast, inv_pow]
  unfold unsharedMarkedFunction strippedDamping weightedMarks
  rw [hm]
  congr 1
  rw [← (unsharedTupleEquiv ν).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro z hz
  have hp := unsharedPhysical_tuple_iff ν n ((unsharedTupleEquiv ν).symm z)
  rw [(unsharedTupleEquiv ν).apply_symm_apply] at hp
  rw [hp]

/-- Independent endpoint coefficients factor exactly, including empty
sets of physical lists at either endpoint. -/
theorem strippedMarkedRow_mul {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (ν : Pattern G.graph J P.ell m) (n n' : ℕ)
    (b c : UnsharedDraw ν → ℂ) :
    strippedMarkedRow ν n n' (fun r s => b r * c s) =
      unsharedMarkedFunction ν b n * unsharedMarkedFunction ν c n' := by
  have hs : (∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
      if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s then b r * c s else 0) =
      (∑ r : UnsharedDraw ν, if UnsharedPhysical ν n r then b r else 0) *
        ∑ s : UnsharedDraw ν, if UnsharedPhysical ν n' s then c s else 0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases hp : UnsharedPhysical ν n r <;>
      by_cases hp' : UnsharedPhysical ν n' s <;> simp [hp, hp']
  unfold strippedMarkedRow unsharedMarkedFunction
  rw [hs]
  push_cast
  ring

theorem strippedMarkedRow_smul {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (ν : Pattern G.graph J P.ell m) (n n' : ℕ) (a : ℂ)
    (b : UnsharedDraw ν → UnsharedDraw ν → ℂ) :
    strippedMarkedRow ν n n' (fun r s => a * b r s) =
      a * strippedMarkedRow ν n n' b := by
  have he (r s : UnsharedDraw ν) :
      (if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s then a * b r s else 0) =
        a * (if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s then b r s else 0) := by
    split_ifs <;> simp
  unfold strippedMarkedRow
  simp_rw [he, ← Finset.mul_sum]
  ring

theorem strippedMarkedRow_sum {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    {ι : Type*} (ν : Pattern G.graph J P.ell m) (n n' : ℕ) (s : Finset ι)
    (b : ι → UnsharedDraw ν → UnsharedDraw ν → ℂ) :
    strippedMarkedRow ν n n' (fun r t => ∑ i ∈ s, b i r t) =
      ∑ i ∈ s, strippedMarkedRow ν n n' (b i) := by
  unfold strippedMarkedRow
  simp_rw [Finset.ite_sum_zero]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  rw [Finset.mul_sum]

def comparisonMarkTest {G : Blueprint.Graph.PrimeGroups} {J ell m Q : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (r : UnsharedDraw ν) : ℂ :=
  comparisonCellCharacter h j χ (comparisonMarkProduct ν block side r)

theorem comparisonMarkTest_norm_le {G : Blueprint.Graph.PrimeGroups} {J ell m Q : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (r : UnsharedDraw ν) :
    ‖comparisonMarkTest ν block side h j χ r‖ ≤ 1 :=
  comparisonCellCharacter_norm_le h j χ _

theorem comparisonMarkTest_big_ext {G : Blueprint.Graph.PrimeGroups} {J ell m Q : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (r s : UnsharedDraw ν)
    (hrs : ∀ g : G.BigGroup, r g.val = s g.val) :
    comparisonMarkTest ν block side h j χ r = comparisonMarkTest ν block side h j χ s := by
  unfold comparisonMarkTest
  rw [comparisonMarkProduct_big_ext ν block side r s hrs]

/-- The marked endpoint sequence is fixed by its cell and character;
neither a free draw nor a shared reference draw is an argument. -/
def comparisonMarkedEndpoint {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool) (side : Bool)
    (h : ℝ) (j : ℤ) (χ : CharacterIndex Q) (n : ℕ) : ℂ :=
  unsharedMarkedFunction ν (comparisonMarkTest ν block side h j χ) n

theorem eventual_comparisonMarkedEndpoint_bound (P : Geometry) (m : ℕ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (J Q : ℕ) (ν : Pattern G.graph J P.ell m)
        (block : G.graph.BigGroup → Bool) (side : Bool) (h : ℝ) (j : ℤ)
        (χ : CharacterIndex Q) (n : ℕ),
        Admissible P x G → ‖comparisonMarkedEndpoint ν block side h j χ n‖ ≤ L x ^ C := by
  obtain ⟨C, hC⟩ := mark_sup P (P.ell + m)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  intro G J Q ν block side h j χ n hG
  unfold comparisonMarkedEndpoint
  rw [unsharedMarkedFunction_eq_weightedMarks]
  simpa only [one_mul] using hx G hG ν.t
    (fun z => comparisonMarkTest ν block side h j χ ((unsharedTupleEquiv ν).symm z)) 1
    (fun g => by dsimp [Pattern.t]; exact Nat.add_le_add_left (ν.bound g) P.ell)
    (by norm_num) (fun z => comparisonMarkTest_norm_le ν block side h j χ _) n

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonRowExpansion
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

def comparisonSign {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) : ℂ := -((-1 : ℂ) ^ (∑ g, (ν.changed g).card))

theorem comparisonSign_norm {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) : ‖comparisonSign ν‖ = 1 := by
  simp [comparisonSign, norm_pow]

/-- The literal comparison coefficient, with the two block roles retained. -/
def HasComparisonCoefficient {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) : Prop :=
  ∀ a b u, ν.coefficient a b u = comparisonSign ν *
    selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
      (selectedEndpoint ν block false b) *
    selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
      (selectedEndpoint ν block true a)

theorem residual_comparison_coefficients {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m Q : ℕ} {h ξ : ℝ} (B : Family F G J m) (hB : B.Residual Q h ξ) :
    ∃ raw : Fin B.count, ∃ block : G.BigGroup → Bool,
      (∀ g, (B.pattern raw).changed g = ∅) ∧
      (∀ a b u, (B.pattern raw).coefficient a b u = 1) ∧
      ∀ v, v ≠ raw →
        (∀ g i, i ∈ (B.pattern v).changed g → i.val < m) ∧
        (∀ side : Bool, ∃ g : G.BigGroup,
          block g = side ∧ ((B.pattern v).changed g.val).Nonempty) ∧
        HasComparisonCoefficient (B.pattern v) block Q h ξ := by
  obtain ⟨raw, block, he, hc, hv⟩ := hB
  exact ⟨raw, block, he, hc, fun v hvr => hv v hvr⟩

theorem residualUnsharedCoefficient_cell_expansion {F : FixedData}
    {G : Blueprint.Graph.PrimeGroups} {J m : ℕ}
    (B : Family F G J m) (v : Fin B.count) (block : G.BigGroup → Bool)
    (Q : ℕ) (h ξ : ℝ) (hc : HasComparisonCoefficient (B.pattern v) block Q h ξ)
    (z : SharedDraw (B.pattern v)) (u : FreeDraw (B.pattern v))
    (jA jB : ℤ)
    (hA : cell h (comparisonFreeProduct (B.pattern v) block false u) = jA)
    (hB : cell h (comparisonFreeProduct (B.pattern v) block true u) = jB)
    (r s : UnsharedDraw (B.pattern v)) :
    residualUnsharedCoefficient B v z u r s =
      ∑ χA ∈ primitiveCharacters Q, ∑ χB ∈ primitiveCharacters Q,
        (comparisonSign (B.pattern v) *
          comparisonCellInverse (B.pattern v) block false h ξ jA *
          comparisonCellInverse (B.pattern v) block true h ξ jB *
          star (charValue χA (comparisonFreeProduct (B.pattern v) block false u)) *
          star (charValue χB (comparisonFreeProduct (B.pattern v) block true u))) *
        (comparisonMarkTest (B.pattern v) block true h jB χB r *
          comparisonMarkTest (B.pattern v) block false h jA χA s) := by
  unfold residualUnsharedCoefficient
  rw [hc]
  simp_rw [selectedProduct_assembleAux, selectedEndpoint_assembleLabels]
  rw [selectedKernel_cell_expansion _ block false Q h ξ jA _ _ hA,
    selectedKernel_cell_expansion _ block true Q h ξ jB _ _ hB]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χA hχA
  apply Finset.sum_congr rfl
  intro χB hχB
  dsimp only [comparisonMarkTest]
  ring

/-- Exact cell/character separation of the actual stripped row. The two
marked endpoint functions no longer have any free-label argument. -/
theorem strippedMarkedRow_comparison_expansion {P : Geometry} {G : PrimeGroups}
    {J m : ℕ} (B : Family P.graph G.graph J m) (v : Fin B.count)
    (block : G.graph.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (hc : HasComparisonCoefficient (B.pattern v) block Q h ξ)
    (z : SharedDraw (B.pattern v)) (u : FreeDraw (B.pattern v))
    (jA jB : ℤ)
    (hA : cell h (comparisonFreeProduct (B.pattern v) block false u) = jA)
    (hB : cell h (comparisonFreeProduct (B.pattern v) block true u) = jB)
    (n n' : ℕ) :
    strippedMarkedRow (B.pattern v) n n' (residualUnsharedCoefficient B v z u) =
      ∑ χA ∈ primitiveCharacters Q, ∑ χB ∈ primitiveCharacters Q,
        (comparisonSign (B.pattern v) *
          comparisonCellInverse (B.pattern v) block false h ξ jA *
          comparisonCellInverse (B.pattern v) block true h ξ jB *
          star (charValue χA (comparisonFreeProduct (B.pattern v) block false u)) *
          star (charValue χB (comparisonFreeProduct (B.pattern v) block true u))) *
        (comparisonMarkedEndpoint (B.pattern v) block true h jB χB n *
          comparisonMarkedEndpoint (B.pattern v) block false h jA χA n') := by
  have he := funext fun r => funext fun s =>
    residualUnsharedCoefficient_cell_expansion B v block Q h ξ hc z u jA jB hA hB r s
  rw [he, strippedMarkedRow_sum]
  apply Finset.sum_congr rfl
  intro χA hχA
  rw [strippedMarkedRow_sum]
  apply Finset.sum_congr rfl
  intro χB hχB
  rw [strippedMarkedRow_smul, strippedMarkedRow_mul]
  rfl

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FreeMarkedExclusion
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

def unsharedBanRow {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (u : FreeDraw ν)
    (n n' : ℕ) (c : UnsharedDraw ν → UnsharedDraw ν → ℂ) : ℂ :=
  ((strippedDamping P ν n * strippedDamping P ν n' * ν.physicalTargetMass ^ 2 : ℝ) : ℂ) *
    ∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
      if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s ∧ ¬UnsharedBan ν r s u
      then c r s else 0

theorem unsharedBanRow_norm_le {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (u : FreeDraw ν)
    (n n' : ℕ) (c : UnsharedDraw ν → UnsharedDraw ν → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ r s, ‖c r s‖ ≤ B) (hV : ∀ g, 0 ≤ G.graph.V g) :
    ‖unsharedBanRow P ν u n n' c‖ ≤ B * unsharedWeight P ν n * unsharedWeight P ν n' := by
  let f := fun r s : UnsharedDraw ν =>
    if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s ∧ ¬UnsharedBan ν r s u
    then c r s else 0
  have hpoint (r s : UnsharedDraw ν) : ‖f r s‖ ≤
      B * (if UnsharedPhysical ν n r then (1 : ℝ) else 0) *
        (if UnsharedPhysical ν n' s then (1 : ℝ) else 0) := by
    by_cases h : UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s ∧ ¬UnsharedBan ν r s u
    · simpa only [f, h, h.1, h.2.1, true_and, not_false_eq_true, if_true, mul_one] using hc r s
    · simp only [f, h, if_false, norm_zero]
      apply mul_nonneg
      · exact mul_nonneg hB (by split_ifs <;> norm_num)
      · split_ifs <;> norm_num
  have hsum : ‖∑ r, ∑ s, f r s‖ ≤ B * unsharedCount ν n * unsharedCount ν n' := by
    calc
      _ ≤ ∑ r, ∑ s, ‖f r s‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => norm_sum_le _ _))
      _ ≤ ∑ r, ∑ s, B * (if UnsharedPhysical ν n r then (1 : ℝ) else 0) *
          (if UnsharedPhysical ν n' s then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun s hs => hpoint r s))
      _ = _ := by
        unfold unsharedCount
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hd : 0 ≤ strippedDamping P ν n := zpow_nonneg P.damping.1.le _
  have hd' : 0 ≤ strippedDamping P ν n' := zpow_nonneg P.damping.1.le _
  unfold unsharedBanRow
  change ‖((_ : ℝ) : ℂ) * (∑ r, ∑ s, f r s)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (strippedDamping P ν n * strippedDamping P ν n' * ν.physicalTargetMass ^ 2) *
        (B * unsharedCount ν n * unsharedCount ν n') := by gcongr
    _ = _ := by unfold unsharedWeight; ring

theorem unsharedBanRow_eq_zero_of_no_collision {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (u : FreeDraw ν)
    (n n' : ℕ) (k : ℤ) (c : UnsharedDraw ν → UnsharedDraw ν → ℂ)
    (hshift : (n' : ℤ) = (n : ℤ) + k * (freeDrawProduct ν u : ℤ))
    (hn : ¬FreeCollisionEvent ν u n) : unsharedBanRow P ν u n n' c = 0 := by
  unfold unsharedBanRow
  have hzero : (∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
      if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s ∧ ¬UnsharedBan ν r s u
      then c r s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    apply Finset.sum_eq_zero
    intro s hs
    by_cases h : UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s ∧ ¬UnsharedBan ν r s u
    · exact False.elim (hn (unshared_ban_violation_free_divisor ν r s u n n' k
        h.1 h.2.1 hshift h.2.2))
    · rw [if_neg h]
  rw [hzero, mul_zero]

def weightedFreeBanError {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (x : ℝ)
    (E H : Endpoint) (k : ℤ) (s : FreeDraw ν → Finset ℕ)
    (c : FreeDraw ν → ℕ → UnsharedDraw ν → UnsharedDraw ν → ℂ) : ℝ :=
  ∑ u : FreeDraw ν, freeDrawLaw ν u *
    ∑ n ∈ s u, ‖endpoint G x E n‖ *
      ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ) *
      ‖unsharedBanRow P ν u n ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (c u n)‖

/-- The full marked free/endpoint ban error, averaged over the actual free
harmonic laws, has arbitrary log saving with unrestricted endpoint sequences. -/
theorem weighted_free_ban_error_negligible (P : Geometry) (J ell m : ℕ)
    (A C τ η R B : ℝ) (hR : 0 < R) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (ν : Blueprint.Graph.Pattern G.graph J ell m)
        (E H : Endpoint) (k : ℤ) (X Y : FreeDraw ν → ℝ) (s : FreeDraw ν → Finset ℕ)
        (c : FreeDraw ν → ℕ → UnsharedDraw ν → UnsharedDraw ν → ℂ),
        Admissible P x G → EndpointBound x C τ η E → EndpointBound x C τ η H →
        (∀ u, 0 < X u ∧ Y u ≤ x ^ (2 : ℕ) ∧ Y u ≤ R * X u ∧
          (∀ n ∈ s u, X u ≤ (n : ℝ)) ∧
          (∀ n ∈ s u, 1 ≤ n ∧ (n : ℝ) ≤ Y u ∧
            0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ) ∧
            ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat ≤ Y u)) →
        (∀ u n, n ∈ s u → ∀ r t, ‖c u n r t‖ ≤ L x ^ B) →
        weightedFreeBanError P ν x E H k s c ≤ L x ^ (-A) := by
  obtain ⟨Cm, hm⟩ := eventual_unsharedWeight_bound P ell m
  let cost : ℝ := B + 2 * Cm
  filter_upwards [hm, free_slot_average_negligible P J ell m A C τ η R cost 1 hR
    (by norm_num), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx havg hL
  change 1 ≤ L x at hL
  have hLpos : 0 < L x := by linarith
  intro G ν E H k X Y s c hG hE hH hs hc
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  have hpoint (u : FreeDraw ν) (n : ℕ) (hn : n ∈ s u) :
      ‖unsharedBanRow P ν u n ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (c u n)‖ ≤
        if FreeCollisionEvent ν u n then L x ^ cost else 0 := by
    by_cases h : FreeCollisionEvent ν u n
    · rw [if_pos h]
      calc
        _ ≤ L x ^ B * unsharedWeight P ν n *
            unsharedWeight P ν ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat :=
          unsharedBanRow_norm_le P ν u n _ (c u n) (L x ^ B)
            (Real.rpow_nonneg hLpos.le _) (hc u n hn) (fun g => (hV g).le)
        _ ≤ L x ^ B * L x ^ Cm * L x ^ Cm := by
          have hn0 := unsharedWeight_nonneg P ν n (fun g => (hV g).le)
          have hn'0 := unsharedWeight_nonneg P ν ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
            (fun g => (hV g).le)
          gcongr
          · exact hx G J ν n hG
          · exact hx G J ν _ hG
        _ = _ := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          congr 1
          dsimp [cost]
          ring
    · rw [if_neg h, unsharedBanRow_eq_zero_of_no_collision P ν u n _ k (c u n)
        (Int.toNat_of_nonneg ((hs u).2.2.2.2 n hn).2.2.1.le) h, norm_zero]
  unfold weightedFreeBanError
  calc
    _ ≤ ∑ u : FreeDraw ν, freeDrawLaw ν u *
        ∑ n ∈ s u, ‖endpoint G x E n‖ *
          ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ) *
          (if FreeCollisionEvent ν u n then L x ^ cost else 0) := by
      apply Finset.sum_le_sum
      intro u hu
      apply mul_le_mul_of_nonneg_left _ (freeDrawLaw_nonneg ν u (fun g => (hV g).le))
      exact Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hpoint u n hn) (by positivity))
    _ = ∑ u : FreeDraw ν, freeDrawLaw ν u *
        (1 * L x ^ cost * freeCollisionError ν u x E H k (s u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      congr 1
      unfold freeCollisionError
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs <;> ring
    _ ≤ _ := havg G ν E H k X Y s hG hE hH hs

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.StrippedRowAlgebra
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

/-- The retained free-label ban and its excluded row partition the full
unshared marked row, including endpoints with no admissible lists. -/
theorem strippedMarkedRow_ban_split {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m : ℕ} (ν : Pattern G.graph J P.ell m) (u : FreeDraw ν) (n n' : ℕ)
    (c : UnsharedDraw ν → UnsharedDraw ν → ℂ) :
    strippedMarkedRow ν n n' (fun r s => if UnsharedBan ν r s u then c r s else 0) +
      unsharedBanRow P ν u n n' c = strippedMarkedRow ν n n' c := by
  unfold strippedMarkedRow unsharedBanRow
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hp : UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s
  · by_cases hb : UnsharedBan ν r s u <;> simp [hp, hb]
  · have hn : ¬(UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s ∧ ¬UnsharedBan ν r s u) :=
      fun h => hp ⟨h.1, h.2.1⟩
    simp only [hp, hn, if_false, add_zero]

theorem strippedMarkedRow_norm_le {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m : ℕ} (ν : Pattern G.graph J P.ell m) (n n' : ℕ)
    (c : UnsharedDraw ν → UnsharedDraw ν → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ r s, ‖c r s‖ ≤ B) (hV : ∀ g, 0 ≤ G.graph.V g) :
    ‖strippedMarkedRow ν n n' c‖ ≤ B * unsharedWeight P ν n * unsharedWeight P ν n' := by
  let f := fun r s : UnsharedDraw ν =>
    if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s then c r s else 0
  have hp (r s : UnsharedDraw ν) : ‖f r s‖ ≤
      B * (if UnsharedPhysical ν n r then (1 : ℝ) else 0) *
        (if UnsharedPhysical ν n' s then (1 : ℝ) else 0) := by
    by_cases hr : UnsharedPhysical ν n r <;> by_cases hs : UnsharedPhysical ν n' s
    · simpa only [f, hr, hs, and_self, if_true, mul_one] using hc r s
    · simp [f, hr, hs]
    · simp [f, hr, hs]
    · simp [f, hr, hs]
  have hsum : ‖∑ r, ∑ s, f r s‖ ≤ B * unsharedCount ν n * unsharedCount ν n' := by
    calc
      _ ≤ ∑ r, ∑ s, ‖f r s‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => norm_sum_le _ _))
      _ ≤ ∑ r, ∑ s, B * (if UnsharedPhysical ν n r then (1 : ℝ) else 0) *
          (if UnsharedPhysical ν n' s then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun s hs => hp r s))
      _ = _ := by
        unfold unsharedCount
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hd : 0 ≤ strippedDamping P ν n := zpow_nonneg P.damping.1.le _
  have hd' : 0 ≤ strippedDamping P ν n' := zpow_nonneg P.damping.1.le _
  have hmass : 0 ≤ ν.physicalTargetMass := physicalTargetMass_nonneg ν hV
  unfold strippedMarkedRow
  change ‖((_ : ℝ) : ℂ) * (∑ r, ∑ s, f r s)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (strippedDamping P ν n * strippedDamping P ν n' * ν.physicalTargetMass ^ 2) *
        (B * unsharedCount ν n * unsharedCount ν n') := by gcongr
    _ = _ := by unfold unsharedWeight; ring

theorem shared_good_average_eq {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (n n' D : ℕ) (hV : ∀ g, G.V g ≠ 0) (c : ℂ) :
    (∑ z : SharedDraw ν, if GoodSharedDraw ν n n' D z then (sharedDrawLaw ν z : ℂ) * c else 0) =
      ((1 - sharedExclusionMass ν n n' D : ℝ) : ℂ) * c := by
  rw [← sharedDrawLaw_good_mass ν n n' D hV, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : GoodSharedDraw ν n n' D z <;> simp only [h, if_true, if_false,
    Complex.ofReal_zero, zero_mul]

theorem sharedExclusionMass_le_one {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (n n' D : ℕ) (hV : ∀ g, 0 < G.V g) :
    sharedExclusionMass ν n n' D ≤ 1 := by
  have hg : 0 ≤ ∑ z : SharedDraw ν,
      if GoodSharedDraw ν n n' D z then sharedDrawLaw ν z else 0 := by
    apply Finset.sum_nonneg
    intro z hz
    split_ifs
    · exact sharedDrawLaw_nonneg ν z (fun g => (hV g).le)
    · rfl
  rw [sharedDrawLaw_good_mass ν n n' D (fun g => (hV g).ne')] at hg
  linarith

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.PhysicalSharedExclusion
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

def physicalSharedExclusion {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (n n' D : ℕ)
    (c : SharedDraw ν → UnsharedDraw ν → UnsharedDraw ν → ℂ) : ℂ :=
  ∑ z : SharedDraw ν, if ¬GoodSharedDraw ν n n' D z
    then (sharedDrawLaw ν z : ℂ) * physicalSharedRow A ν z n n' (c z) else 0

/-- The bad-draw probability controls the actual weighted physical row even
when its coefficients depend on the shared draw. -/
theorem physicalSharedExclusion_norm_le {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (n n' D : ℕ)
    (c : SharedDraw ν → UnsharedDraw ν → UnsharedDraw ν → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ z r s, ‖c z r s‖ ≤ B) (hV : ∀ g, 0 ≤ G.graph.V g) :
    ‖physicalSharedExclusion A ν n n' D c‖ ≤
      B * sharedDampingLoss P G J ^ 2 * unsharedWeight P ν n * unsharedWeight P ν n' *
        sharedExclusionMass ν n n' D := by
  let K := B * sharedDampingLoss P G J ^ 2 * unsharedWeight P ν n * unsharedWeight P ν n'
  have hb (z : SharedDraw ν) : ‖physicalSharedRow A ν z n n' (c z)‖ ≤ K :=
    physicalSharedRow_norm_le A ν z n n' (c z) B hB (hc z) hV
  unfold physicalSharedExclusion
  calc
    _ ≤ ∑ z : SharedDraw ν, if ¬GoodSharedDraw ν n n' D z
        then sharedDrawLaw ν z * K else 0 := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro z hz
      by_cases h : GoodSharedDraw ν n n' D z
      · simp only [h, not_true_eq_false, if_false, norm_zero, le_refl]
      · simp only [h, not_false_eq_true, if_true, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sharedDrawLaw_nonneg ν z hV)]
        exact mul_le_mul_of_nonneg_left (hb z) (sharedDrawLaw_nonneg ν z hV)
    _ = K * sharedExclusionMass ν n n' D := by
      rw [sharedExclusionMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      have he : (¬GoodSharedDraw ν n n' D z) ↔ ∃ i : SharedIndex ν,
          (z i).val ∈ sharedForbidden ν n n' D i (fun j => z j.val) := by
        simp only [GoodSharedDraw, not_forall, not_not]
      simp only [he, mul_ite, mul_zero]
      split_ifs <;> ring

theorem eventual_physicalSharedExclusion_bound (P : Geometry) (J m : ℕ)
    (r C A : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (M : Blueprint.Graph.Model P.graph G.graph J m)
        (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (n n' D : ℕ)
        (c : SharedDraw ν → UnsharedDraw ν → UnsharedDraw ν → ℂ),
        Admissible P x G → 0 < n → 0 < n' → 0 < D →
        (n : ℝ) ≤ x ^ r → (n' : ℝ) ≤ x ^ r → (D : ℝ) ≤ x ^ r →
        (∀ z a b, ‖c z a b‖ ≤ L x ^ C) →
        ‖physicalSharedExclusion M ν n n' D c‖ ≤ L x ^ (-A) := by
  obtain ⟨Cm, hm⟩ := eventual_unsharedWeight_bound P P.ell m
  let Cd : ℝ := (-2 * Real.log P.q) * (J + P.ell : ℕ) * P.C₀
  filter_upwards [hm, shared_exclusion_mass_fixed_cost P J P.ell m r A
    (C + 2 * Cd + 2 * Cm) 1 hr (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx hprob hL
  change 1 ≤ L x at hL
  have hLpos : 0 < L x := by linarith
  intro G M ν n n' D c hG hn hn' hD hnx hn'x hDx hc
  have hV (g : Fin G.size) : 0 ≤ G.graph.V g := by
    rw [graph_mass]
    exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).le
  have hW := unsharedWeight_nonneg P ν n hV
  have hW' := unsharedWeight_nonneg P ν n' hV
  have hloss : 0 ≤ sharedDampingLoss P G J := zpow_nonneg P.damping.1.le _
  have hd : sharedDampingLoss P G J ≤ L x ^ Cd := sharedDampingLoss_le_log_power P G J x hL hG
  have hmass := sharedExclusionMass_nonneg ν n n' D hV
  calc
    _ ≤ L x ^ C * sharedDampingLoss P G J ^ 2 * unsharedWeight P ν n *
        unsharedWeight P ν n' * sharedExclusionMass ν n n' D :=
      physicalSharedExclusion_norm_le M ν n n' D c (L x ^ C)
        (Real.rpow_nonneg hLpos.le C) hc hV
    _ ≤ L x ^ C * (L x ^ Cd) ^ 2 * L x ^ Cm * L x ^ Cm *
        sharedExclusionMass ν n n' D := by
      gcongr
      · exact hx G J ν n hG
      · exact hx G J ν n' hG
    _ = L x ^ (C + 2 * Cd + 2 * Cm) * sharedExclusionMass ν n n' D := by
      rw [← Real.rpow_mul_natCast hLpos.le Cd 2]
      simp only [Nat.cast_ofNat]
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      congr 2
      ring
    _ ≤ _ := by simpa only [one_mul] using hprob G ν n n' D hG hn hn' hD hnx hn'x hDx

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ResidualRowIdentity
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

def residualSharedAverage {P : Geometry} {G : Blueprint.Analytic.PrimeGroups} {J m : ℕ}
    (B : Family P.graph G.graph J m) (v : Fin B.count) (k : ℤ) (ζ : ℝ)
    (u : FreeDraw (B.pattern v)) (unused : SharedDraw (B.pattern v)) (n n' : ℕ) : ℂ :=
  ∑ z : SharedDraw (B.pattern v), (sharedDrawLaw (B.pattern v) z : ℂ) *
    physicalSharedRow (B.model k ζ) (B.pattern v) z n n'
      (bannedPatternCoefficient (B.model k ζ) (B.pattern v)
        (assembleAux (B.pattern v) u unused) z)

theorem residual_good_row_eq {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m Q : ℕ} {h ξ : ℝ} (B : Family P.graph G.graph J m) (hB : B.Residual Q h ξ)
    (v : Fin B.count) (k : ℤ) (ζ : ℝ) (z z₀ unused : SharedDraw (B.pattern v))
    (u : FreeDraw (B.pattern v)) (n n' : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hD : freeDrawProduct (B.pattern v) u ≠ 0)
    (hz : GoodSharedDraw (B.pattern v) n n' (freeDrawProduct (B.pattern v) u) z) :
    physicalSharedRow (B.model k ζ) (B.pattern v) z n n'
      (bannedPatternCoefficient (B.model k ζ) (B.pattern v)
        (assembleAux (B.pattern v) u unused) z) =
      strippedMarkedRow (B.pattern v) n n' (residualUnsharedCoefficient B v z₀ u) -
        unsharedBanRow P (B.pattern v) u n n' (residualUnsharedCoefficient B v z₀ u) := by
  rw [physicalSharedRow_good_eq_stripped (B.model k ζ) (B.pattern v) z n n' _ hn hn' hD hz]
  have hc : bannedPatternCoefficient (B.model k ζ) (B.pattern v)
      (assembleAux (B.pattern v) u unused) z =
      (fun r s => if UnsharedBan (B.pattern v) r s u
        then residualUnsharedCoefficient B v z₀ u r s else 0) := by
    funext r s
    exact banned_residual_coefficient_good B hB v k ζ z z₀ unused u n n' hn hn' hD hz r s
  rw [hc]
  exact eq_sub_iff_add_eq.mpr (strippedMarkedRow_ban_split (B.pattern v) u n n'
    (residualUnsharedCoefficient B v z₀ u))

/-- Exact decomposition of the actual residual shared average. The two
exclusions are the already-proved physicalSharedExclusion and unsharedBanRow;
the missing mass of good draws remains explicit. -/
theorem residual_shared_average_eq {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m Q : ℕ} {h ξ : ℝ} (B : Family P.graph G.graph J m) (hB : B.Residual Q h ξ)
    (v : Fin B.count) (k : ℤ) (ζ : ℝ) (z₀ unused : SharedDraw (B.pattern v))
    (u : FreeDraw (B.pattern v)) (n n' : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hD : freeDrawProduct (B.pattern v) u ≠ 0) (hV : ∀ g, G.graph.V g ≠ 0) :
    residualSharedAverage B v k ζ u unused n n' =
      physicalSharedExclusion (B.model k ζ) (B.pattern v) n n' (freeDrawProduct (B.pattern v) u)
        (fun z => bannedPatternCoefficient (B.model k ζ) (B.pattern v)
          (assembleAux (B.pattern v) u unused) z) +
      ((1 - sharedExclusionMass (B.pattern v) n n' (freeDrawProduct (B.pattern v) u) : ℝ) : ℂ) *
        (strippedMarkedRow (B.pattern v) n n' (residualUnsharedCoefficient B v z₀ u) -
          unsharedBanRow P (B.pattern v) u n n' (residualUnsharedCoefficient B v z₀ u)) := by
  let R := strippedMarkedRow (B.pattern v) n n' (residualUnsharedCoefficient B v z₀ u) -
    unsharedBanRow P (B.pattern v) u n n' (residualUnsharedCoefficient B v z₀ u)
  calc
    _ = physicalSharedExclusion (B.model k ζ) (B.pattern v) n n'
        (freeDrawProduct (B.pattern v) u)
        (fun z => bannedPatternCoefficient (B.model k ζ) (B.pattern v)
          (assembleAux (B.pattern v) u unused) z) +
        ∑ z : SharedDraw (B.pattern v),
          if GoodSharedDraw (B.pattern v) n n' (freeDrawProduct (B.pattern v) u) z
          then (sharedDrawLaw (B.pattern v) z : ℂ) * R else 0 := by
      unfold residualSharedAverage physicalSharedExclusion
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hg : GoodSharedDraw (B.pattern v) n n' (freeDrawProduct (B.pattern v) u) z
      · simp only [hg, not_true_eq_false, if_false, if_true, zero_add]
        congr 1
        exact residual_good_row_eq B hB v k ζ z z₀ unused u n n' hn hn' hD hg
      · simp only [hg, not_false_eq_true, if_true, if_false, add_zero]
    _ = _ := by rw [shared_good_average_eq (B.pattern v) n n' _ hV R]

theorem residual_shared_row_error_norm_le {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m Q : ℕ} {h ξ : ℝ} (B : Family P.graph G.graph J m) (hB : B.Residual Q h ξ)
    (v : Fin B.count) (k : ℤ) (ζ : ℝ) (z₀ unused : SharedDraw (B.pattern v))
    (u : FreeDraw (B.pattern v)) (n n' : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hD : freeDrawProduct (B.pattern v) u ≠ 0) (hV : ∀ g, 0 < G.graph.V g) :
    ‖residualSharedAverage B v k ζ u unused n n' -
        strippedMarkedRow (B.pattern v) n n' (residualUnsharedCoefficient B v z₀ u)‖ ≤
      ‖physicalSharedExclusion (B.model k ζ) (B.pattern v) n n' (freeDrawProduct (B.pattern v) u)
        (fun z => bannedPatternCoefficient (B.model k ζ) (B.pattern v)
          (assembleAux (B.pattern v) u unused) z)‖ +
      sharedExclusionMass (B.pattern v) n n' (freeDrawProduct (B.pattern v) u) *
        ‖strippedMarkedRow (B.pattern v) n n' (residualUnsharedCoefficient B v z₀ u)‖ +
      ‖unsharedBanRow P (B.pattern v) u n n' (residualUnsharedCoefficient B v z₀ u)‖ := by
  let M := sharedExclusionMass (B.pattern v) n n' (freeDrawProduct (B.pattern v) u)
  let S := strippedMarkedRow (B.pattern v) n n' (residualUnsharedCoefficient B v z₀ u)
  let U := unsharedBanRow P (B.pattern v) u n n' (residualUnsharedCoefficient B v z₀ u)
  let E := physicalSharedExclusion (B.model k ζ) (B.pattern v) n n' (freeDrawProduct (B.pattern v) u)
    (fun z => bannedPatternCoefficient (B.model k ζ) (B.pattern v)
      (assembleAux (B.pattern v) u unused) z)
  have hM0 : 0 ≤ M := sharedExclusionMass_nonneg (B.pattern v) n n' _ (fun g => (hV g).le)
  have hM1 : M ≤ 1 := sharedExclusionMass_le_one (B.pattern v) n n' _ hV
  have hid : residualSharedAverage B v k ζ u unused n n' - S =
      E - (M : ℂ) * S - ((1 - M : ℝ) : ℂ) * U := by
    rw [residual_shared_average_eq B hB v k ζ z₀ unused u n n' hn hn' hD (fun g => (hV g).ne')]
    change E + ((1 - M : ℝ) : ℂ) * (S - U) - S = _
    push_cast
    ring
  change ‖residualSharedAverage B v k ζ u unused n n' - S‖ ≤ ‖E‖ + M * ‖S‖ + ‖U‖
  rw [hid]
  calc
    _ ≤ ‖E - (M : ℂ) * S‖ + ‖((1 - M : ℝ) : ℂ) * U‖ := norm_sub_le _ _
    _ ≤ (‖E‖ + ‖(M : ℂ) * S‖) + ‖((1 - M : ℝ) : ℂ) * U‖ := by
      exact add_le_add (norm_sub_le E ((M : ℂ) * S)) (le_refl _)
    _ = ‖E‖ + M * ‖S‖ + (1 - M) * ‖U‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hM0, Real.norm_of_nonneg (sub_nonneg.mpr hM1)]
    _ ≤ _ := by nlinarith [norm_nonneg U]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.PatternCosts
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L

def patternCost {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) : ℝ :=
  sSup (Set.range (fun z : G.BigLabels (J + ell) × G.BigLabels (J + ell) × G.BigAux J =>
    ‖ν.coefficient z.1 z.2.1 z.2.2‖))

theorem patternCost_nonneg {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) : 0 ≤ patternCost ν := by
  apply Real.sSup_nonneg
  rintro r ⟨z, rfl⟩
  exact norm_nonneg _

theorem coefficient_norm_le_patternCost {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (a b : G.BigLabels (J + ell)) (u : G.BigAux J) :
    ‖ν.coefficient a b u‖ ≤ patternCost ν := by
  exact le_csSup (Set.finite_range _).bddAbove ⟨(a, b, u), rfl⟩

theorem residualUnsharedCoefficient_norm_le {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (v : Fin B.count) (z₀ : SharedDraw (B.pattern v))
    (u : FreeDraw (B.pattern v)) (r s : UnsharedDraw (B.pattern v)) :
    ‖residualUnsharedCoefficient B v z₀ u r s‖ ≤ patternCost (B.pattern v) :=
  coefficient_norm_le_patternCost (B.pattern v) _ _ _

theorem bannedPatternCoefficient_norm_le {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (ν : Pattern G J F.ell m) (u : G.Aux J)
    (z : SharedDraw ν) (r s : UnsharedDraw ν) :
    ‖bannedPatternCoefficient A ν u z r s‖ ≤ patternCost ν := by
  unfold bannedPatternCoefficient
  split_ifs
  · exact coefficient_norm_le_patternCost ν _ _ _
  · simpa only [norm_zero] using patternCost_nonneg ν

theorem sum_patternCost_eq_patternMass {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ : ℝ) :
    (∑ v : Fin B.count, patternCost (B.pattern v)) = (B.model k ζ).patternMass := rfl

/-- Family errors are paid linearly by their actual coefficient suprema;
no factor depending on the number of patterns is introduced. -/
theorem norm_sum_pattern_errors_le {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ K : ℝ)
    (e : Fin B.count → ℂ) (he : ∀ v, ‖e v‖ ≤ K * patternCost (B.pattern v)) :
    ‖∑ v, e v‖ ≤ K * (B.model k ζ).patternMass := by
  calc
    _ ≤ ∑ v, ‖e v‖ := norm_sum_le _ _
    _ ≤ ∑ v, K * patternCost (B.pattern v) := Finset.sum_le_sum (fun v hv => he v)
    _ = _ := by rw [← Finset.mul_sum, sum_patternCost_eq_patternMass B k ζ]

theorem norm_sum_pattern_errors_log_le {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ x A C₁ : ℝ) (hL : 0 < L x)
    (e : Fin B.count → ℂ) (he : ∀ v, ‖e v‖ ≤ L x ^ (-A) * patternCost (B.pattern v))
    (hB : (B.model k ζ).patternMass ≤ L x ^ C₁) :
    ‖∑ v, e v‖ ≤ L x ^ (-A + C₁) := by
  calc
    _ ≤ L x ^ (-A) * (B.model k ζ).patternMass := norm_sum_pattern_errors_le B k ζ _ e he
    _ ≤ L x ^ (-A) * L x ^ C₁ := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hL.le _)
    _ = _ := (Real.rpow_add hL _ _).symm

/-- The shared-draw portion of the actual residual error keeps its linear
pattern cost. The free-ban row is left for its averaged collision estimate. -/
theorem residual_shared_error_le_cost {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m Q : ℕ} {h ξ : ℝ} (B : Family P.graph G.graph J m) (hB : B.Residual Q h ξ)
    (v : Fin B.count) (k : ℤ) (ζ : ℝ) (z₀ unused : SharedDraw (B.pattern v))
    (u : FreeDraw (B.pattern v)) (n n' : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hD : freeDrawProduct (B.pattern v) u ≠ 0) (hV : ∀ g, 0 < G.graph.V g) :
    ‖residualSharedAverage B v k ζ u unused n n' -
        strippedMarkedRow (B.pattern v) n n' (residualUnsharedCoefficient B v z₀ u)‖ ≤
      patternCost (B.pattern v) * (sharedDampingLoss P G J ^ 2 + 1) *
        unsharedWeight P (B.pattern v) n * unsharedWeight P (B.pattern v) n' *
        sharedExclusionMass (B.pattern v) n n' (freeDrawProduct (B.pattern v) u) +
      ‖unsharedBanRow P (B.pattern v) u n n' (residualUnsharedCoefficient B v z₀ u)‖ := by
  have hM : 0 ≤ sharedExclusionMass (B.pattern v) n n' (freeDrawProduct (B.pattern v) u) :=
    sharedExclusionMass_nonneg (B.pattern v) n n' _ (fun g => (hV g).le)
  have hbad := physicalSharedExclusion_norm_le (B.model k ζ) (B.pattern v) n n'
    (freeDrawProduct (B.pattern v) u)
    (fun z => bannedPatternCoefficient (B.model k ζ) (B.pattern v)
      (assembleAux (B.pattern v) u unused) z) (patternCost (B.pattern v))
    (patternCost_nonneg _) (fun z r s => bannedPatternCoefficient_norm_le _ _ _ z r s)
    (fun g => (hV g).le)
  have hstrip := strippedMarkedRow_norm_le (B.pattern v) n n'
    (residualUnsharedCoefficient B v z₀ u) (patternCost (B.pattern v))
    (patternCost_nonneg _) (residualUnsharedCoefficient_norm_le B v z₀ u)
    (fun g => (hV g).le)
  calc
    _ ≤ _ := residual_shared_row_error_norm_le B hB v k ζ z₀ unused u n n' hn hn' hD hV
    _ ≤ (patternCost (B.pattern v) * sharedDampingLoss P G J ^ 2 *
          unsharedWeight P (B.pattern v) n * unsharedWeight P (B.pattern v) n' *
          sharedExclusionMass (B.pattern v) n n' (freeDrawProduct (B.pattern v) u)) +
        sharedExclusionMass (B.pattern v) n n' (freeDrawProduct (B.pattern v) u) *
          (patternCost (B.pattern v) * unsharedWeight P (B.pattern v) n *
            unsharedWeight P (B.pattern v) n') +
        ‖unsharedBanRow P (B.pattern v) u n n' (residualUnsharedCoefficient B v z₀ u)‖ := by
      exact add_le_add (add_le_add hbad (mul_le_mul_of_nonneg_left hstrip hM)) (le_refl _)
    _ = _ := by ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LinearFreeBan
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem unsharedBanRow_mul {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (u : FreeDraw ν)
    (n n' : ℕ) (z : ℂ) (c : UnsharedDraw ν → UnsharedDraw ν → ℂ) :
    unsharedBanRow P ν u n n' (fun r s => z * c r s) =
      z * unsharedBanRow P ν u n n' c := by
  unfold unsharedBanRow
  have hsum : (∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
      if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s ∧ ¬UnsharedBan ν r s u
      then z * c r s else 0) = z *
      ∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
        if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s ∧ ¬UnsharedBan ν r s u
        then c r s else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    split_ifs <;> simp
  rw [hsum]
  ring

theorem weightedFreeBanError_mul {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (x : ℝ)
    (E H : Endpoint) (k : ℤ) (s : FreeDraw ν → Finset ℕ) (K : ℝ) (hK : 0 ≤ K)
    (c : FreeDraw ν → ℕ → UnsharedDraw ν → UnsharedDraw ν → ℂ) :
    weightedFreeBanError P ν x E H k s (fun u n r t => (K : ℂ) * c u n r t) =
      K * weightedFreeBanError P ν x E H k s c := by
  unfold weightedFreeBanError
  simp_rw [unsharedBanRow_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [show K * (freeDrawLaw ν u *
    ∑ n ∈ s u, ‖endpoint G x E n‖ *
      ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ) *
      ‖unsharedBanRow P ν u n ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (c u n)‖) =
    freeDrawLaw ν u * (K *
      ∑ n ∈ s u, ‖endpoint G x E n‖ *
        ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ) *
        ‖unsharedBanRow P ν u n ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (c u n)‖) by ring]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- Normalize by the actual coefficient bound, including its zero case.
The threshold is independent of that bound and of the coefficient array. -/
theorem weighted_free_ban_error_linear (P : Geometry) (J ell m : ℕ)
    (A C τ η R : ℝ) (hR : 0 < R) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (ν : Blueprint.Graph.Pattern G.graph J ell m)
        (E H : Endpoint) (k : ℤ) (X Y : FreeDraw ν → ℝ) (s : FreeDraw ν → Finset ℕ)
        (K : ℝ) (c : FreeDraw ν → ℕ → UnsharedDraw ν → UnsharedDraw ν → ℂ),
        Admissible P x G → EndpointBound x C τ η E → EndpointBound x C τ η H →
        (∀ u, 0 < X u ∧ Y u ≤ x ^ (2 : ℕ) ∧ Y u ≤ R * X u ∧
          (∀ n ∈ s u, X u ≤ (n : ℝ)) ∧
          (∀ n ∈ s u, 1 ≤ n ∧ (n : ℝ) ≤ Y u ∧
            0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ) ∧
            ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat ≤ Y u)) →
        0 ≤ K → (∀ u n, n ∈ s u → ∀ r t, ‖c u n r t‖ ≤ K) →
        weightedFreeBanError P ν x E H k s c ≤ K * L x ^ (-A) := by
  filter_upwards [weighted_free_ban_error_negligible P J ell m A C τ η R 0 hR]
    with x hx
  intro G ν E H k X Y s K c hG hE hH hs hK hc
  by_cases hK0 : K = 0
  · have hz (u : FreeDraw ν) (n : ℕ) (hn : n ∈ s u) : c u n = 0 := by
      funext r t
      apply norm_eq_zero.mp
      exact le_antisymm (hK0 ▸ hc u n hn r t) (norm_nonneg _)
    have hzero : weightedFreeBanError P ν x E H k s c = 0 := by
      unfold weightedFreeBanError
      apply Finset.sum_eq_zero
      intro u hu
      have hsum : (∑ n ∈ s u, ‖endpoint G x E n‖ *
          ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ) *
          ‖unsharedBanRow P ν u n ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
            (c u n)‖) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        rw [hz u n hn]
        simp [unsharedBanRow]
      rw [hsum, mul_zero]
    simp [hzero, hK0]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    let d := fun u n r t => c u n r t / (K : ℂ)
    have hd (u : FreeDraw ν) (n : ℕ) (hn : n ∈ s u) (r t : UnsharedDraw ν) :
        ‖d u n r t‖ ≤ L x ^ (0 : ℝ) := by
      dsimp [d]
      rw [Real.rpow_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hK]
      exact (div_le_one hKpos).mpr (hc u n hn r t)
    have hcd : c = fun u n r t => (K : ℂ) * d u n r t := by
      funext u n r t
      dsimp [d]
      have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0
      field_simp
    rw [hcd, weightedFreeBanError_mul P ν x E H k s K hK d]
    exact mul_le_mul_of_nonneg_left (hx G ν E H k X Y s d hG hE hH hs hd) hK

/-- The residual family's actual unshared coefficient pays its own pattern
cost, uniformly over the free draws and endpoint positions. -/
theorem residual_free_ban_error_linear (P : Geometry) (J m : ℕ)
    (A C τ η R : ℝ) (hR : 0 < R) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (B : Blueprint.Graph.Family P.graph G.graph J m)
        (v : Fin B.count) (z₀ : SharedDraw (B.pattern v)) (E H : Endpoint) (k : ℤ)
        (X Y : FreeDraw (B.pattern v) → ℝ) (s : FreeDraw (B.pattern v) → Finset ℕ),
        Admissible P x G → EndpointBound x C τ η E → EndpointBound x C τ η H →
        (∀ u, 0 < X u ∧ Y u ≤ x ^ (2 : ℕ) ∧ Y u ≤ R * X u ∧
          (∀ n ∈ s u, X u ≤ (n : ℝ)) ∧
          (∀ n ∈ s u, 1 ≤ n ∧ (n : ℝ) ≤ Y u ∧
            0 < (n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ) ∧
            ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat ≤ Y u)) →
        weightedFreeBanError P (B.pattern v) x E H k s
          (fun u _ => residualUnsharedCoefficient B v z₀ u) ≤
          patternCost (B.pattern v) * L x ^ (-A) := by
  filter_upwards [weighted_free_ban_error_linear P J P.ell m A C τ η R hR] with x hx
  intro G B v z₀ E H k X Y s hG hE hH hs
  exact hx G (B.pattern v) E H k X Y s (patternCost (B.pattern v))
    (fun u _ => residualUnsharedCoefficient B v z₀ u) hG hE hH hs
    (patternCost_nonneg _) (fun u n hn r t => residualUnsharedCoefficient_norm_le B v z₀ u r t)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ResidualRowSaving
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L

/-- Every fixed logarithmic row cost is absorbed by the shared-draw
exclusion mass, uniformly over all endpoint positions of bounded size. -/
theorem shared_row_cost_factor_negligible (P : Geometry) (J m : ℕ) (r A : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∀ (G : Blueprint.Analytic.PrimeGroups)
      (ν : Pattern G.graph J P.ell m) (n n' D : ℕ),
      Admissible P x G → 0 < n → 0 < n' → 0 < D →
      (n : ℝ) ≤ x ^ r → (n' : ℝ) ≤ x ^ r → (D : ℝ) ≤ x ^ r →
      (sharedDampingLoss P G J ^ 2 + 1) * unsharedWeight P ν n * unsharedWeight P ν n' *
        sharedExclusionMass ν n n' D ≤ L x ^ (-A) := by
  obtain ⟨Cm, hm⟩ := eventual_unsharedWeight_bound P P.ell m
  let Cd : ℝ := (-2 * Real.log P.q) * (J + P.ell : ℕ) * P.C₀
  have hCd : 0 ≤ Cd := by
    have hlog : Real.log P.q < 0 := Real.log_neg P.damping.1 P.damping.2
    dsimp [Cd]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) P.positive.2.1.le
  filter_upwards [hm, shared_exclusion_mass_fixed_cost P J P.ell m r A
    (2 * Cd + 2 * Cm) 2 hr (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx hprob hL
  change 1 ≤ L x at hL
  have hLpos : 0 < L x := by linarith
  intro G ν n n' D hG hn hn' hD hnx hn'x hDx
  have hV (g : Fin G.size) : 0 ≤ G.graph.V g := by
    rw [graph_mass]
    exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).le
  have hM := sharedExclusionMass_nonneg ν n n' D hV
  have hW := unsharedWeight_nonneg P ν n hV
  have hW' := unsharedWeight_nonneg P ν n' hV
  have hd : sharedDampingLoss P G J ≤ L x ^ Cd := sharedDampingLoss_le_log_power P G J x hL hG
  have hd0 : 0 ≤ sharedDampingLoss P G J := zpow_nonneg P.damping.1.le _
  have hpow : 1 ≤ L x ^ Cd := Real.one_le_rpow hL hCd
  have hcost : sharedDampingLoss P G J ^ 2 + 1 ≤ 2 * (L x ^ Cd) ^ 2 := by
    nlinarith [sq_nonneg (sharedDampingLoss P G J - L x ^ Cd)]
  calc
    _ ≤ (2 * (L x ^ Cd) ^ 2) * L x ^ Cm * L x ^ Cm * sharedExclusionMass ν n n' D := by
      gcongr
      · exact hx G J ν n hG
      · exact hx G J ν n' hG
    _ = 2 * L x ^ (2 * Cd + 2 * Cm) * sharedExclusionMass ν n n' D := by
      rw [← Real.rpow_mul_natCast hLpos.le Cd 2]
      simp only [Nat.cast_ofNat]
      rw [mul_assoc (2 : ℝ), ← Real.rpow_add hLpos,
        mul_assoc (2 : ℝ), ← Real.rpow_add hLpos]
      congr 2
      ring
    _ ≤ _ := hprob G ν n n' D hG hn hn' hD hnx hn'x hDx

/-- The full actual residual shared-row error has arbitrary log saving with
its linear pattern cost; only the separately controlled free-ban row remains. -/
theorem eventual_residual_shared_error_le (P : Geometry) (J m : ℕ) (r A : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∀ (G : Blueprint.Analytic.PrimeGroups) (Q : ℕ) (h ξ : ℝ)
      (B : Family P.graph G.graph J m) (v : Fin B.count) (k : ℤ) (ζ : ℝ)
      (z₀ unused : SharedDraw (B.pattern v)) (u : FreeDraw (B.pattern v)) (n n' : ℕ),
      Admissible P x G → B.Residual Q h ξ → 0 < n → 0 < n' →
      (n : ℝ) ≤ x ^ r → (n' : ℝ) ≤ x ^ r → (freeDrawProduct (B.pattern v) u : ℝ) ≤ x ^ r →
      ‖residualSharedAverage B v k ζ u unused n n' -
        strippedMarkedRow (B.pattern v) n n' (residualUnsharedCoefficient B v z₀ u)‖ ≤
      patternCost (B.pattern v) * L x ^ (-A) +
        ‖unsharedBanRow P (B.pattern v) u n n' (residualUnsharedCoefficient B v z₀ u)‖ := by
  filter_upwards [shared_row_cost_factor_negligible P J m r A hr] with x hx
  intro G Q h ξ B v k ζ z₀ unused u n n' hG hB hn hn' hnx hn'x hDx
  have hD : 0 < freeDrawProduct (B.pattern v) u :=
    Finset.prod_pos (fun i hi => (G.graph.prime i.1 _ (u i).property).pos)
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  have hs := hx G (B.pattern v) n n' _ hG hn hn' hD hnx hn'x hDx
  have hp := mul_le_mul_of_nonneg_left hs (patternCost_nonneg (B.pattern v))
  calc
    _ ≤ _ := residual_shared_error_le_cost B hB v k ζ z₀ unused u n n' hn.ne' hn'.ne' hD.ne' hV
    _ = patternCost (B.pattern v) *
        ((sharedDampingLoss P G J ^ 2 + 1) * unsharedWeight P (B.pattern v) n *
          unsharedWeight P (B.pattern v) n' *
          sharedExclusionMass (B.pattern v) n n' (freeDrawProduct (B.pattern v) u)) +
        ‖unsharedBanRow P (B.pattern v) u n n' (residualUnsharedCoefficient B v z₀ u)‖ := by ring
    _ ≤ _ := add_le_add hp (le_refl _)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ResidualAverage
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

def weightedResidualRowError {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (v : Fin B.count)
    (x : ℝ) (E H : Endpoint) (k : ℤ) (ζ : ℝ) (z₀ unused : SharedDraw (B.pattern v))
    (s : FreeDraw (B.pattern v) → Finset ℕ) : ℝ :=
  ∑ u : FreeDraw (B.pattern v), freeDrawLaw (B.pattern v) u *
    ∑ n ∈ s u, ‖endpoint G x E n‖ *
      ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat‖ /
      (n : ℝ) *
      ‖residualSharedAverage B v k ζ u unused n
          ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat -
        strippedMarkedRow (B.pattern v) n
          ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
          (residualUnsharedCoefficient B v z₀ u)‖

/-- Shared overlaps, missing shared mass, and all free bans have arbitrary
log saving after the endpoint and free harmonic averages. The error stays
linear in the actual coefficient cost of the pattern. Range hypotheses are
retained for the later cutoff and finite-root support argument. -/
theorem weighted_residual_row_error_negligible (P : Geometry) (J m : ℕ)
    (A C τ η R : ℝ) (hR : 0 < R) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (Q : ℕ) (h ξ : ℝ)
        (B : Blueprint.Graph.Family P.graph G.graph J m) (v : Fin B.count)
        (E H : Endpoint) (k : ℤ) (ζ : ℝ) (z₀ unused : SharedDraw (B.pattern v))
        (X Y : FreeDraw (B.pattern v) → ℝ) (s : FreeDraw (B.pattern v) → Finset ℕ),
        Admissible P x G → B.Residual Q h ξ →
        EndpointBound x C τ η E → EndpointBound x C τ η H →
        (∀ u, (freeDrawProduct (B.pattern v) u : ℝ) ≤ x ^ (2 : ℕ)) →
        (∀ u, 0 < X u ∧ 1 ≤ Y u ∧ Y u ≤ x ^ (2 : ℕ) ∧ Y u ≤ R * X u ∧
          (∀ n ∈ s u, X u ≤ (n : ℝ)) ∧
          (∀ n ∈ s u, 1 ≤ n ∧ (n : ℝ) ≤ Y u ∧
            0 < (n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ) ∧
            ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat ≤ Y u)) →
        weightedResidualRowError B v x E H k ζ z₀ unused s ≤
          patternCost (B.pattern v) * L x ^ (-A) := by
  obtain ⟨d, K, hd, hK, hm⟩ := endpoint_shift_sum_free_multiples_log
  let F : ℝ := 4 * C + d
  let precision : ℝ := A + F + 2
  filter_upwards [hm, eventual_residual_shared_error_le P J m 2 precision (by norm_num),
    residual_free_ban_error_linear P J m (A + 1) C τ η R hR,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (K * R))]
    with x hx hrow hfree hL
  change max 2 (K * R) ≤ L x at hL
  have hL2 : 2 ≤ L x := (le_max_left _ _).trans hL
  have hLpos : 0 < L x := by linarith
  intro G Q h ξ B v E H k ζ z₀ unused X Y s hG hB hE hH hD hs
  let ν := B.pattern v
  let cost := patternCost ν
  let W := fun (u : FreeDraw ν) (n : ℕ) => ‖endpoint G x E n‖ *
    ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ)
  have hcost : 0 ≤ cost := patternCost_nonneg ν
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  have hsfree : ∀ u, 0 < X u ∧ Y u ≤ x ^ (2 : ℕ) ∧ Y u ≤ R * X u ∧
      (∀ n ∈ s u, X u ≤ (n : ℝ)) ∧
      (∀ n ∈ s u, 1 ≤ n ∧ (n : ℝ) ≤ Y u ∧
        0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ) ∧
        ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat ≤ Y u) :=
    fun u => ⟨(hs u).1, (hs u).2.2⟩
  have hsum (u : FreeDraw ν) : (∑ n ∈ s u, W u n) ≤ K * R * L x ^ F := by
    have hprimes : (1 : ℕ).primeFactors ⊆ Finset.univ.biUnion G.primes := by simp
    simpa only [W, Nat.cast_one, div_one] using
      hx G C τ η (X u) (Y u) R E H 1 (freeDrawProduct ν u) k hE hH
        (hs u).1 hR (by norm_num) (by simpa only [Nat.cast_one] using (hs u).2.1)
        (one_dvd _) hprimes (hs u).2.2.1 (hs u).2.2.2.1 (s u)
        (hs u).2.2.2.2.1 (fun n hn => ⟨((hs u).2.2.2.2.2 n hn).1,
          ((hs u).2.2.2.2.2 n hn).2.1, one_dvd n,
          ((hs u).2.2.2.2.2 n hn).2.2⟩)
  have hpoint (u : FreeDraw ν) (n : ℕ) (hn : n ∈ s u) :
      ‖residualSharedAverage B v k ζ u unused n
          ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat -
        strippedMarkedRow ν n ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
          (residualUnsharedCoefficient B v z₀ u)‖ ≤
      cost * L x ^ (-precision) +
        ‖unsharedBanRow P ν u n ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
          (residualUnsharedCoefficient B v z₀ u)‖ := by
    obtain ⟨hn1, hnY, hn'pos, hn'Y⟩ := (hs u).2.2.2.2.2 n hn
    have hnpos : 0 < n := by omega
    have hn'nat : 0 < ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat := by
      change 0 < ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
      omega
    apply hrow G Q h ξ B v k ζ z₀ unused u n _ hG hB hnpos hn'nat
    · simpa only [Real.rpow_two] using hnY.trans (hs u).2.2.1
    · simpa only [Real.rpow_two] using hn'Y.trans (hs u).2.2.1
    · simpa only [Real.rpow_two] using hD u
  have hshared (u : FreeDraw ν) :
      (∑ n ∈ s u, W u n * (cost * L x ^ (-precision))) ≤ cost * L x ^ (-A - 1) := by
    calc
      _ = (∑ n ∈ s u, W u n) * (cost * L x ^ (-precision)) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (K * R * L x ^ F) * (cost * L x ^ (-precision)) :=
        mul_le_mul_of_nonneg_right (hsum u) (by positivity)
      _ = cost * (K * R) * L x ^ (-A - 2) := by
        rw [show (K * R * L x ^ F) * (cost * L x ^ (-precision)) =
          cost * (K * R) * (L x ^ F * L x ^ (-precision)) by ring,
          ← Real.rpow_add hLpos]
        congr 2
        dsimp [precision]
        ring
      _ ≤ cost * L x * L x ^ (-A - 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hL) hcost)
          (Real.rpow_nonneg hLpos.le _)
      _ = cost * L x ^ (-A - 1) := by
        have hp : L x * L x ^ (-A - 2) = L x ^ (1 + (-A - 2)) := by
          rw [Real.rpow_add hLpos, Real.rpow_one]
        rw [mul_assoc, hp]
        congr 2
        ring
  have hsharedAvg : (∑ u : FreeDraw ν, freeDrawLaw ν u *
      ∑ n ∈ s u, W u n * (cost * L x ^ (-precision))) ≤ cost * L x ^ (-A - 1) := by
    calc
      _ ≤ ∑ u : FreeDraw ν, freeDrawLaw ν u * (cost * L x ^ (-A - 1)) :=
        Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (hshared u)
          (freeDrawLaw_nonneg ν u (fun g => (hV g).le)))
      _ = _ := by rw [← Finset.sum_mul, freeDrawLaw_sum ν (fun g => (hV g).ne'), one_mul]
  have hban := hfree G B v z₀ E H k X Y s hG hE hH hsfree
  have hban' : weightedFreeBanError P ν x E H k s
      (fun u _ => residualUnsharedCoefficient B v z₀ u) ≤ cost * L x ^ (-A - 1) := by
    simpa only [show -(A + 1) = -A - 1 by ring] using hban
  change (∑ u : FreeDraw ν, freeDrawLaw ν u *
    ∑ n ∈ s u, W u n * ‖_‖) ≤ cost * L x ^ (-A)
  calc
    _ ≤ ∑ u : FreeDraw ν, freeDrawLaw ν u *
        ∑ n ∈ s u, W u n * (cost * L x ^ (-precision) +
          ‖unsharedBanRow P ν u n ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
            (residualUnsharedCoefficient B v z₀ u)‖) := by
      apply Finset.sum_le_sum
      intro u hu
      apply mul_le_mul_of_nonneg_left _ (freeDrawLaw_nonneg ν u (fun g => (hV g).le))
      exact Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hpoint u n hn)
        (by dsimp [W]; positivity))
    _ = (∑ u : FreeDraw ν, freeDrawLaw ν u *
        ∑ n ∈ s u, W u n * (cost * L x ^ (-precision))) +
        weightedFreeBanError P ν x E H k s (fun u _ => residualUnsharedCoefficient B v z₀ u) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    _ ≤ cost * L x ^ (-A - 1) + cost * L x ^ (-A - 1) := add_le_add hsharedAvg hban'
    _ = cost * 2 * L x ^ (-A - 1) := by ring
    _ ≤ cost * L x * L x ^ (-A - 1) := by gcongr
    _ = cost * L x ^ (-A) := by
      have hp : L x * L x ^ (-A - 1) = L x ^ (1 + (-A - 1)) := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
      rw [mul_assoc, hp]
      congr 2
      ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ResidualStripping
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem strippedLiftScalar_norm (G : PrimeGroups) (x Z a₁ a₂ : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (n n' D : ℕ) :
    ‖strippedLiftScalar G x Z a₁ a₂ E H Ψ n n' D‖ =
      ‖Ψ ((n : ℝ) / (Z * D))‖ * ‖endpoint G x E n‖ * ‖endpoint G x H n'‖ / (n : ℝ) := by
  unfold strippedLiftScalar harmonicCutoff
  simp only [norm_mul, norm_div, norm_mellin, norm_star, Int.cast_natCast,
    Complex.norm_natCast, mul_one]
  ring

/-- The shared average before replacing its actual row by the unshared row.
The finite support is independent of shared draws; the earlier finite-root
identity still needs its support gates discharged before using this sum. -/
def residualAveragedLift {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (v : Fin B.count)
    (x Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
    (unused : SharedDraw (B.pattern v)) (s : FreeDraw (B.pattern v) → Finset ℕ) : ℂ :=
  ∑ u : FreeDraw (B.pattern v), (freeDrawLaw (B.pattern v) u : ℂ) *
    ∑ n ∈ s u, strippedLiftScalar G x Z a₁ a₂ E H Ψ n
      ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
      (freeDrawProduct (B.pattern v) u) *
      residualSharedAverage B v k ζ u unused n
        ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat

def residualStrippedLift {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (v : Fin B.count)
    (x Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (z₀ : SharedDraw (B.pattern v)) (s : FreeDraw (B.pattern v) → Finset ℕ) : ℂ :=
  ∑ u : FreeDraw (B.pattern v), (freeDrawLaw (B.pattern v) u : ℂ) *
    ∑ n ∈ s u, strippedLiftScalar G x Z a₁ a₂ E H Ψ n
      ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
      (freeDrawProduct (B.pattern v) u) *
      strippedMarkedRow (B.pattern v) n
        ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
        (residualUnsharedCoefficient B v z₀ u)

theorem residual_lift_difference_norm_le {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (v : Fin B.count)
    (x Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
    (z₀ unused : SharedDraw (B.pattern v)) (s : FreeDraw (B.pattern v) → Finset ℕ)
    (K : ℝ) (hK : 0 ≤ K) (hV : ∀ g, 0 ≤ G.graph.V g)
    (hΨ : ∀ u n, n ∈ s u → ‖Ψ ((n : ℝ) / (Z * freeDrawProduct (B.pattern v) u))‖ ≤ K) :
    ‖residualAveragedLift B v x Z a₁ a₂ E H Ψ k ζ unused s -
      residualStrippedLift B v x Z a₁ a₂ E H Ψ k z₀ s‖ ≤
      K * weightedResidualRowError B v x E H k ζ z₀ unused s := by
  unfold residualAveragedLift residualStrippedLift
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ u : FreeDraw (B.pattern v), freeDrawLaw (B.pattern v) u *
        ∑ n ∈ s u, ‖strippedLiftScalar G x Z a₁ a₂ E H Ψ n
          ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
          (freeDrawProduct (B.pattern v) u)‖ *
          ‖residualSharedAverage B v k ζ u unused n
              ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat -
            strippedMarkedRow (B.pattern v) n
              ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
              (residualUnsharedCoefficient B v z₀ u)‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro u hu
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (freeDrawLaw_nonneg _ _ hV)]
      apply mul_le_mul_of_nonneg_left _ (freeDrawLaw_nonneg _ _ hV)
      exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
    _ ≤ ∑ u : FreeDraw (B.pattern v), freeDrawLaw (B.pattern v) u *
        ∑ n ∈ s u, (K * (‖endpoint G x E n‖ *
          ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat‖ /
          (n : ℝ))) *
          ‖residualSharedAverage B v k ζ u unused n
              ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat -
            strippedMarkedRow (B.pattern v) n
              ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
              (residualUnsharedCoefficient B v z₀ u)‖ := by
      apply Finset.sum_le_sum
      intro u hu
      apply mul_le_mul_of_nonneg_left _ (freeDrawLaw_nonneg _ _ hV)
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [strippedLiftScalar_norm]
      calc
        _ = ‖Ψ ((n : ℝ) / (Z * freeDrawProduct (B.pattern v) u))‖ *
            (‖endpoint G x E n‖ *
              ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat‖ /
              (n : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hΨ u n hn) (by positivity)
    _ = _ := by
      unfold weightedResidualRowError
      simp_rw [mul_assoc K, ← Finset.mul_sum]
      simp_rw [← mul_assoc, mul_comm (freeDrawLaw _ _) K, mul_assoc K]
      rw [← Finset.mul_sum]

/-- Replacement of the actual residual shared row by the stripped row,
with its cutoff and Mellin phases and arbitrary endpoint sequences. -/
theorem residual_lift_stripping_negligible (P : Geometry) (J m : ℕ)
    (A C CΨ τ η R : ℝ) (hR : 0 < R) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (Q : ℕ) (h ξ : ℝ)
        (B : Blueprint.Graph.Family P.graph G.graph J m) (v : Fin B.count)
        (Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
        (z₀ unused : SharedDraw (B.pattern v))
        (X Y : FreeDraw (B.pattern v) → ℝ) (s : FreeDraw (B.pattern v) → Finset ℕ),
        Admissible P x G → B.Residual Q h ξ →
        EndpointBound x C τ η E → EndpointBound x C τ η H →
        (∀ u, (freeDrawProduct (B.pattern v) u : ℝ) ≤ x ^ (2 : ℕ)) →
        (∀ u, 0 < X u ∧ 1 ≤ Y u ∧ Y u ≤ x ^ (2 : ℕ) ∧ Y u ≤ R * X u ∧
          (∀ n ∈ s u, X u ≤ (n : ℝ)) ∧
          (∀ n ∈ s u, 1 ≤ n ∧ (n : ℝ) ≤ Y u ∧
            0 < (n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ) ∧
            ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat ≤ Y u)) →
        (∀ u n, n ∈ s u → ‖Ψ ((n : ℝ) / (Z * freeDrawProduct (B.pattern v) u))‖ ≤ L x ^ CΨ) →
        ‖residualAveragedLift B v x Z a₁ a₂ E H Ψ k ζ unused s -
          residualStrippedLift B v x Z a₁ a₂ E H Ψ k z₀ s‖ ≤
          L x ^ (-A) * patternCost (B.pattern v) := by
  filter_upwards [weighted_residual_row_error_negligible P J m (A + CΨ) C τ η R hR,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx hL
  change 1 ≤ L x at hL
  have hLpos : 0 < L x := by linarith
  intro G Q h ξ B v Z a₁ a₂ E H Ψ k ζ z₀ unused X Y s hG hB hE hH hD hs hΨ
  have hV (g : Fin G.size) : 0 ≤ G.graph.V g := by
    rw [graph_mass]
    exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).le
  calc
    _ ≤ L x ^ CΨ * weightedResidualRowError B v x E H k ζ z₀ unused s :=
      residual_lift_difference_norm_le B v x Z a₁ a₂ E H Ψ k ζ z₀ unused s
        (L x ^ CΨ) (Real.rpow_nonneg hLpos.le _) hV hΨ
    _ ≤ L x ^ CΨ * (patternCost (B.pattern v) * L x ^ (-(A + CΨ))) :=
      mul_le_mul_of_nonneg_left (hx G Q h ξ B v E H k ζ z₀ unused X Y s hG hB hE hH hD hs)
        (Real.rpow_nonneg hLpos.le _)
    _ = _ := by
      rw [show L x ^ CΨ * (patternCost (B.pattern v) * L x ^ (-(A + CΨ))) =
        (L x ^ CΨ * L x ^ (-(A + CΨ))) * patternCost (B.pattern v) by ring,
        ← Real.rpow_add hLpos]
      congr 2
      ring

/-- Summing the signed residual family uses its actual pattern mass, with
no dependence on the number of comparison patterns. -/
theorem residual_family_stripping_negligible (P : Geometry) (J m : ℕ)
    (A C CΨ C₁ τ η R : ℝ) (hR : 0 < R) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (Q : ℕ) (h ξ : ℝ)
        (B : Blueprint.Graph.Family P.graph G.graph J m)
        (Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
        (z₀ unused : (v : Fin B.count) → SharedDraw (B.pattern v))
        (X Y : (v : Fin B.count) → FreeDraw (B.pattern v) → ℝ)
        (s : (v : Fin B.count) → FreeDraw (B.pattern v) → Finset ℕ),
        Admissible P x G → B.Residual Q h ξ →
        EndpointBound x C τ η E → EndpointBound x C τ η H →
        (B.model k ζ).patternMass ≤ L x ^ C₁ →
        (∀ v u, (freeDrawProduct (B.pattern v) u : ℝ) ≤ x ^ (2 : ℕ)) →
        (∀ v u, 0 < X v u ∧ 1 ≤ Y v u ∧ Y v u ≤ x ^ (2 : ℕ) ∧ Y v u ≤ R * X v u ∧
          (∀ n ∈ s v u, X v u ≤ (n : ℝ)) ∧
          (∀ n ∈ s v u, 1 ≤ n ∧ (n : ℝ) ≤ Y v u ∧
            0 < (n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ) ∧
            ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat ≤ Y v u)) →
        (∀ v u n, n ∈ s v u →
          ‖Ψ ((n : ℝ) / (Z * freeDrawProduct (B.pattern v) u))‖ ≤ L x ^ CΨ) →
        ‖(∑ v : Fin B.count, residualAveragedLift B v x Z a₁ a₂ E H Ψ k ζ (unused v) (s v)) -
          ∑ v : Fin B.count, residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v) (s v)‖ ≤
          L x ^ (-A) := by
  filter_upwards [residual_lift_stripping_negligible P J m (A + C₁) C CΨ τ η R hR,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx hL
  change 1 ≤ L x at hL
  have hLpos : 0 < L x := by linarith
  intro G Q h ξ B Z a₁ a₂ E H Ψ k ζ z₀ unused X Y s hG hB hE hH hmass hD hs hΨ
  rw [← Finset.sum_sub_distrib]
  have he (v : Fin B.count) :
      ‖residualAveragedLift B v x Z a₁ a₂ E H Ψ k ζ (unused v) (s v) -
        residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v) (s v)‖ ≤
        L x ^ (-(A + C₁)) * patternCost (B.pattern v) :=
    hx G Q h ξ B v Z a₁ a₂ E H Ψ k ζ (z₀ v) (unused v) (X v) (Y v) (s v)
      hG hB hE hH (hD v) (hs v) (hΨ v)
  calc
    _ ≤ L x ^ (-(A + C₁) + C₁) :=
      norm_sum_pattern_errors_log_le B k ζ x (A + C₁) C₁ hLpos
        (fun v => residualAveragedLift B v x Z a₁ a₂ E H Ψ k ζ (unused v) (s v) -
          residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v) (s v)) he hmass
    _ = _ := by congr 1; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonCellPartition
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

def comparisonCellPair {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (h : ℝ)
    (u : FreeDraw ν) : ℤ × ℤ :=
  (cell h (comparisonFreeProduct ν block false u),
    cell h (comparisonFreeProduct ν block true u))

def comparisonCells {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (h : ℝ) : Finset (ℤ × ℤ) :=
  Finset.univ.image (comparisonCellPair ν block h)

theorem sum_freeDraw_by_comparisonCells {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (h : ℝ)
    (f : FreeDraw ν → ℂ) :
    (∑ u : FreeDraw ν, f u) = ∑ j ∈ comparisonCells ν block h,
      ∑ u : FreeDraw ν with comparisonCellPair ν block h u = j, f u := by
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩) f

/-- One fixed cell/character correlation, with its original finite root
support and cutoff. Its two mark functions are independent of the free draw. -/
def comparisonCellCorrelation {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (j : ℤ × ℤ) (χA χB : CharacterIndex Q)
    (x Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (s : FreeDraw ν → Finset ℕ) : ℂ :=
  ∑ u : FreeDraw ν with comparisonCellPair ν block h u = j,
    (freeDrawLaw ν u : ℂ) *
      star (charValue χA (comparisonFreeProduct ν block false u)) *
      star (charValue χB (comparisonFreeProduct ν block true u)) *
      ∑ n ∈ s u, strippedLiftScalar G x Z a₁ a₂ E H Ψ n
        ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
        (comparisonMarkedEndpoint ν block true h j.2 χB n *
          comparisonMarkedEndpoint ν block false h j.1 χA
            ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat)

/-- The complete stripped comparison, separated into its actual finite
cell pairs and characters. No bound on the number of family patterns is used. -/
theorem residualStrippedLift_comparison_cell_expansion {P : Geometry} {G : PrimeGroups}
    {J m : ℕ} (B : Family P.graph G.graph J m) (v : Fin B.count)
    (block : G.graph.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (hc : HasComparisonCoefficient (B.pattern v) block Q h ξ)
    (x Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (z : SharedDraw (B.pattern v)) (s : FreeDraw (B.pattern v) → Finset ℕ) :
    residualStrippedLift B v x Z a₁ a₂ E H Ψ k z s =
      ∑ j ∈ comparisonCells (B.pattern v) block h,
        ∑ χA ∈ primitiveCharacters Q, ∑ χB ∈ primitiveCharacters Q,
          (comparisonSign (B.pattern v) *
            comparisonCellInverse (B.pattern v) block false h ξ j.1 *
            comparisonCellInverse (B.pattern v) block true h ξ j.2) *
          comparisonCellCorrelation (B.pattern v) block h j χA χB
            x Z a₁ a₂ E H Ψ k s := by
  unfold residualStrippedLift
  rw [sum_freeDraw_by_comparisonCells (B.pattern v) block h]
  apply Finset.sum_congr rfl
  intro j hj
  let U := Finset.univ.filter (fun u : FreeDraw (B.pattern v) =>
    comparisonCellPair (B.pattern v) block h u = j)
  have he : (∑ u ∈ U, (freeDrawLaw (B.pattern v) u : ℂ) *
      ∑ n ∈ s u, strippedLiftScalar G x Z a₁ a₂ E H Ψ n
        ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
        (freeDrawProduct (B.pattern v) u) *
        strippedMarkedRow (B.pattern v) n
          ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
          (residualUnsharedCoefficient B v z u)) =
      ∑ u ∈ U, ∑ χA ∈ primitiveCharacters Q, ∑ χB ∈ primitiveCharacters Q,
        (comparisonSign (B.pattern v) *
          comparisonCellInverse (B.pattern v) block false h ξ j.1 *
          comparisonCellInverse (B.pattern v) block true h ξ j.2) *
        ((freeDrawLaw (B.pattern v) u : ℂ) *
          star (charValue χA (comparisonFreeProduct (B.pattern v) block false u)) *
          star (charValue χB (comparisonFreeProduct (B.pattern v) block true u)) *
          ∑ n ∈ s u, strippedLiftScalar G x Z a₁ a₂ E H Ψ n
            ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat
            (freeDrawProduct (B.pattern v) u) *
            (comparisonMarkedEndpoint (B.pattern v) block true h j.2 χB n *
              comparisonMarkedEndpoint (B.pattern v) block false h j.1 χA
                ((n : ℤ) + k * (freeDrawProduct (B.pattern v) u : ℤ)).toNat)) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hp := (Finset.mem_filter.mp hu).2
    have hA := congrArg Prod.fst hp
    have hB := congrArg Prod.snd hp
    dsimp only [comparisonCellPair] at hA hB
    simp_rw [strippedMarkedRow_comparison_expansion B v block Q h ξ hc z u j.1 j.2 hA hB]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χA hχA
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χB hχB
    apply Finset.sum_congr rfl
    intro n hn
    ring
  change (∑ u ∈ U, _) = _
  rw [he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χA hχA
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χB hχB
  rw [← Finset.mul_sum]
  rfl

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonCellScales
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

def comparisonCellScale (h : ℝ) (j : ℤ) : ℝ := Real.exp (h * j)
def comparisonJointScale (h : ℝ) (j : ℤ × ℤ) : ℝ :=
  comparisonCellScale h j.1 * comparisonCellScale h j.2

theorem comparisonCellScale_pos (h : ℝ) (j : ℤ) : 0 < comparisonCellScale h j :=
  Real.exp_pos _

theorem comparisonJointScale_pos (h : ℝ) (j : ℤ × ℤ) : 0 < comparisonJointScale h j :=
  mul_pos (comparisonCellScale_pos h j.1) (comparisonCellScale_pos h j.2)

theorem comparisonCell_log_bounds (h : ℝ) (hh : 0 < h) (n : ℕ) :
    h * (cell h n : ℝ) ≤ Real.log n ∧ Real.log n < h * (cell h n : ℝ) + h := by
  have hlo := (le_div_iff₀ hh).mp (Int.floor_le (Real.log n / h))
  have hhi := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (Real.log n / h))
  change h * (⌊Real.log n / h⌋ : ℝ) ≤ Real.log n ∧
    Real.log n < h * (⌊Real.log n / h⌋ : ℝ) + h
  constructor <;> nlinarith

/-- The lower endpoint of a logarithmic cell and its exact multiplicative width. -/
theorem comparisonCellScale_bounds (h : ℝ) (hh : 0 < h) (n : ℕ) (hn : 0 < n) :
    comparisonCellScale h (cell h n) ≤ n ∧
      (n : ℝ) < Real.exp h * comparisonCellScale h (cell h n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hlo, hhi⟩ := comparisonCell_log_bounds h hh n
  constructor
  · simpa only [comparisonCellScale, Real.exp_log hnR] using Real.exp_le_exp.mpr hlo
  · simpa only [Real.exp_add, Real.exp_log hnR, comparisonCellScale, mul_comm] using
      Real.exp_lt_exp.mpr hhi

theorem comparisonJointScale_product_bounds {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (h : ℝ) (hh : 0 < h)
    (u : FreeDraw ν) :
    comparisonJointScale h (comparisonCellPair ν block h u) ≤
        (comparisonFreeProduct ν block false u : ℝ) * comparisonFreeProduct ν block true u ∧
      (comparisonFreeProduct ν block false u : ℝ) * comparisonFreeProduct ν block true u <
        Real.exp (2 * h) * comparisonJointScale h (comparisonCellPair ν block h u) := by
  obtain ⟨hA, hA'⟩ := comparisonCellScale_bounds h hh _
    (comparisonFreeProduct_pos ν block false u)
  obtain ⟨hB, hB'⟩ := comparisonCellScale_bounds h hh _
    (comparisonFreeProduct_pos ν block true u)
  dsimp only [comparisonJointScale, comparisonCellPair]
  constructor
  · exact mul_le_mul hA hB (comparisonCellScale_pos _ _).le (Nat.cast_nonneg _)
  · calc
      _ < (Real.exp h * comparisonCellScale h (cell h (comparisonFreeProduct ν block false u))) *
          (comparisonFreeProduct ν block true u : ℝ) :=
        mul_lt_mul_of_pos_right hA' (by exact_mod_cast comparisonFreeProduct_pos ν block true u)
      _ < (Real.exp h * comparisonCellScale h (cell h (comparisonFreeProduct ν block false u))) *
          (Real.exp h * comparisonCellScale h (cell h (comparisonFreeProduct ν block true u))) :=
        mul_lt_mul_of_pos_left hB' (mul_pos (Real.exp_pos _) (comparisonCellScale_pos _ _))
      _ = _ := by rw [show 2 * h = h + h by ring, Real.exp_add]; ring

theorem admissible_comparisonCellScale_lower (P : Geometry) (G : PrimeGroups) (x : ℝ)
    {J ell m : ℕ} (ν : Pattern G.graph J ell m) (block : G.graph.BigGroup → Bool)
    (side : Bool) (u : FreeDraw ν) (h : ℝ) (hh : 0 < h) (hG : Admissible P x G)
    (hne : ∃ g : G.graph.BigGroup, block g = side ∧ (ν.changed g.val).Nonempty) :
    Real.exp (L x ^ P.c - h) ≤
      comparisonCellScale h (cell h (comparisonFreeProduct ν block side u)) := by
  have hp := admissible_comparisonFreeProduct_lower P G x ν block side u hG hne
  have hlog := Real.log_le_log (Real.exp_pos _) hp
  rw [Real.log_exp] at hlog
  have hcell := (comparisonCell_log_bounds h hh (comparisonFreeProduct ν block side u)).2
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Both occupied cell endpoints have big-prime scale. The upper exponent
depends on m, never on the full lift depth J. -/
theorem admissible_comparisonJointScale_bounds (P : Geometry) (G : PrimeGroups) (x : ℝ)
    {J ell m : ℕ} (ν : Pattern G.graph J ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hL : 1 ≤ L x) (hG : Admissible P x G)
    (hne : ∀ side : Bool, ∃ g : G.graph.BigGroup,
      block g = side ∧ (ν.changed g.val).Nonempty)
    (j : ℤ × ℤ) (hj : j ∈ comparisonCells ν block h) :
    Real.exp (2 * L x ^ P.c - 2 * h) ≤ comparisonJointScale h j ∧
      comparisonJointScale h j ≤ Real.exp (4 * (m : ℝ) * P.C₀ * T x * L x ^ P.d) := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
  constructor
  · have hs := fun side => admissible_comparisonCellScale_lower P G x ν block side u h hh hG (hne side)
    dsimp only [comparisonJointScale, comparisonCellPair]
    calc
      _ = Real.exp (L x ^ P.c - h) * Real.exp (L x ^ P.c - h) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul (hs false) (hs true) (Real.exp_pos _).le
        (comparisonCellScale_pos _ _).le
  · let K := 2 * (m : ℝ) * P.C₀ * T x * L x ^ P.d
    have hs (side : Bool) : comparisonCellScale h (cell h (comparisonFreeProduct ν block side u)) ≤
        Real.exp K := by
      apply (comparisonCellScale_bounds h hh _ (comparisonFreeProduct_pos ν block side u)).1.trans
      have he := Real.exp_le_exp.mpr
        (admissible_comparisonFreeProduct_log_le P G x ν block side u hL hG)
      simpa only [Real.exp_log (by exact_mod_cast comparisonFreeProduct_pos ν block side u :
        (0 : ℝ) < comparisonFreeProduct ν block side u)] using he
    dsimp only [comparisonJointScale, comparisonCellPair]
    calc
      _ ≤ Real.exp K * Real.exp K :=
        mul_le_mul (hs false) (hs true) (comparisonCellScale_pos _ _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [K]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.DrawProductScales
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Shared and free auxiliary coordinates partition the full J-slot list.
The identity allows repeated labels in both parts. -/
theorem auxProduct_assemble {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (u : FreeDraw ν) (z : SharedDraw ν) :
    listProduct G (assembleAux ν u z) = freeDrawProduct ν u * sharedDrawProduct ν z := by
  unfold listProduct freeDrawProduct sharedDrawProduct
  rw [Fintype.prod_sigma, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g hg
  have hc : (∏ i ∈ ν.changed g, (assembleAux ν u z g i).val) =
      ∏ i : {i : Fin J // i ∈ ν.changed g}, (u ⟨g, i⟩).val := by
    rw [Finset.prod_subtype (ν.changed g) (fun i => Iff.rfl)
      (fun i => (assembleAux ν u z g i).val)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [assembleAux_free]
  have hs : (∏ i ∈ sharedSlots ν g, (assembleAux ν u z g i).val) =
      ∏ i : {i : Fin J // i ∈ sharedSlots ν g}, (z ⟨g, i⟩).val := by
    rw [Finset.prod_subtype (sharedSlots ν g) (fun i => Iff.rfl)
      (fun i => (assembleAux ν u z g i).val)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [assembleAux_unused]
  rw [← hc, ← hs, mul_comm]
  exact (Finset.prod_sdiff (Finset.subset_univ (ν.changed g))).symm

theorem freeDrawProduct_pos {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (u : FreeDraw ν) : 0 < freeDrawProduct ν u :=
  Finset.prod_pos (fun i hi => (G.prime i.1 _ (u i).property).pos)

/-- The total edge product is subpower, uniformly over shared and free
draws and over every pattern with fixed J. -/
theorem eventual_joint_draw_product_le (P : Geometry) (J ell m : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ L x ∧
      ∀ (G : PrimeGroups) (ν : Blueprint.Graph.Pattern G.graph J ell m)
        (u : FreeDraw ν) (z : SharedDraw ν), Admissible P x G →
        (freeDrawProduct ν u : ℝ) * sharedDrawProduct ν z ≤ x ^ γ := by
  filter_upwards [eventual_listProduct_le P J γ hγ] with x hx
  refine ⟨hx.1, ?_⟩
  intro G ν u z hG
  simpa only [auxProduct_assemble, Nat.cast_mul] using hx.2 G hG (assembleAux ν u z)

theorem eventual_constant_log_power_le_power (a A K : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ L x ∧ K * L x ^ A ≤ x ^ a := by
  filter_upwards [eventual_log_power_le_power a (A + 1) ha,
    Real.tendsto_log_atTop.eventually_ge_atTop K] with x hx hK
  change K ≤ L x at hK
  refine ⟨hx.1, hx.2.1, ?_⟩
  have hLpos : 0 < L x := by linarith [hx.2.1]
  calc
    _ ≤ L x * L x ^ A := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hLpos.le _)
    _ = L x ^ (A + 1) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]
      ring
    _ ≤ _ := hx.2.2

/-- The original and stripped endpoint ranges lie below x² on the fixed
cutoff support. The signed shift is smaller than half the lower endpoint.
Every bound is uniform over the actual shared and free draws. -/
theorem eventual_cutoff_draw_ranges (P : Geometry) (J ell m : ℕ)
    (C lo hi : ℝ) (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (ν : Blueprint.Graph.Pattern G.graph J ell m)
        (u : FreeDraw ν) (Z : ℝ) (k : ℤ),
        Admissible P x G → |(k : ℝ)| ≤ L x ^ C →
        x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
        0 < Z ∧ 1 ≤ lo * Z * freeDrawProduct ν u ∧ |(k : ℝ)| ≤ lo * Z / 2 ∧
        (freeDrawProduct ν u : ℝ) ≤ x ^ (2 : ℕ) ∧
        (hi + lo) * Z * freeDrawProduct ν u ≤ x ^ (2 : ℕ) ∧
        ∀ z : SharedDraw ν,
          (sharedDrawProduct ν z : ℝ) * ((hi + lo) * Z * freeDrawProduct ν u) ≤ x ^ (2 : ℕ) := by
  filter_upwards [eventual_joint_draw_product_le P J ell m (1 / 4) (by norm_num),
    eventual_constant_log_power_le_power (1 / 4) C (hi + lo) (by norm_num),
    eventual_constant_log_power_le_power (1 / 2) (2 * C) (2 / lo) (by norm_num)]
    with x hprod hup hlow
  have hx1 : 1 ≤ x := hup.1
  have hxpos : 0 < x := by linarith
  have hL1 : 1 ≤ L x := hup.2.1
  have hLpos : 0 < L x := by linarith
  intro G ν u Z k hG hk hZlo hZhi
  have hZpos : 0 < Z := (mul_pos hxpos (Real.rpow_pos_of_pos hLpos (-C))).trans_le hZlo
  have hDC : 1 ≤ (freeDrawProduct ν u : ℝ) := by exact_mod_cast freeDrawProduct_pos ν u
  have hV (g : Fin G.size) : G.graph.V g ≠ 0 := by
    rw [graph_mass]
    exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).ne'
  let z₀ := unusedAuxDraw ν hV
  have hDR (z : SharedDraw ν) : 1 ≤ (sharedDrawProduct ν z : ℝ) := by
    exact_mod_cast sharedDrawProduct_pos ν z
  have hDCbound : (freeDrawProduct ν u : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (hDR z₀)).trans (hprod.2 G ν u z₀ hG)
  have hhalf : x ^ (1 / 2 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hsmall : (2 / lo) * L x ^ (2 * C) ≤ x := hlow.2.2.trans hhalf
  have hsmall' : 2 * L x ^ (2 * C) ≤ lo * x := by
    have ht := mul_le_mul_of_nonneg_left hsmall hlo.le
    have heq : lo * ((2 / lo) * L x ^ (2 * C)) = 2 * L x ^ (2 * C) := by
      field_simp
    rwa [heq] at ht
  have hscale : 2 * L x ^ C ≤ lo * Z := by
    have ht := mul_le_mul_of_nonneg_right hsmall' (Real.rpow_nonneg hLpos.le (-C))
    have heq : L x ^ (2 * C) * L x ^ (-C) = L x ^ C := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring
    rw [mul_assoc, heq] at ht
    exact ht.trans (by nlinarith [mul_le_mul_of_nonneg_left hZlo hlo.le])
  have hlog1 : 1 ≤ L x ^ C := Real.one_le_rpow hL1 hC.le
  have hX1 : 1 ≤ lo * Z * freeDrawProduct ν u := by
    have hbase : 1 ≤ lo * Z := by linarith
    nlinarith
  have hshift : |(k : ℝ)| ≤ lo * Z / 2 := by linarith
  have hDCx : (freeDrawProduct ν u : ℝ) ≤ x ^ (2 : ℕ) := by
    apply hDCbound.trans
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 2)
  have hY (z : SharedDraw ν) :
      (sharedDrawProduct ν z : ℝ) * ((hi + lo) * Z * freeDrawProduct ν u) ≤ x ^ (2 : ℕ) := by
    have hI : 0 < hi + lo := by linarith
    calc
      _ = (hi + lo) * Z * ((freeDrawProduct ν u : ℝ) * sharedDrawProduct ν z) := by ring
      _ ≤ (hi + lo) * (x * L x ^ C) * x ^ (1 / 4 : ℝ) := by
        gcongr
        exact hprod.2 G ν u z hG
      _ = x * ((hi + lo) * L x ^ C) * x ^ (1 / 4 : ℝ) := by ring
      _ ≤ x * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
        gcongr
        exact hup.2.2
      _ = x ^ (3 / 2 : ℝ) := by
        calc
          _ = (x ^ (1 : ℝ) * x ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) := by
            rw [Real.rpow_one]
          _ = x ^ (1 + 1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
            congrArg (fun y : ℝ => y * x ^ (1 / 4 : ℝ)) (Real.rpow_add hxpos 1 (1 / 4)).symm
          _ = x ^ ((1 + 1 / 4) + 1 / 4 : ℝ) := (Real.rpow_add hxpos (1 + 1 / 4) (1 / 4)).symm
          _ = _ := by congr 1; norm_num
      _ ≤ _ := by
        simpa only [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
  refine ⟨hZpos, hX1, hshift, hDCx, ?_, hY⟩
  have hIpos : 0 < hi + lo := by linarith
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ (hi + lo) * Z * freeDrawProduct ν u)
    (hDR z₀)).trans (hY z₀)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.CutoffSupport
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

def positiveRoots (Y : ℝ) : Finset ℤ := Finset.Icc 1 ⌊Y⌋

theorem mem_positiveRoots (Y : ℝ) (n : ℤ) :
    n ∈ positiveRoots Y ↔ 0 < n ∧ (n : ℝ) ≤ Y := by
  simp only [positiveRoots, Finset.mem_Icc, Int.le_floor]
  constructor <;> intro h <;> exact ⟨by omega, h.2⟩

def cutoffRoots (lo hi Z : ℝ) (D : ℕ) : Finset ℕ :=
  Finset.Icc ⌈lo * Z * D⌉₊ ⌊hi * Z * D⌋₊

theorem mem_cutoffRoots (lo hi Z : ℝ) (D n : ℕ) (hhi : 0 ≤ hi * Z * D) :
    n ∈ cutoffRoots lo hi Z D ↔ lo * Z * D ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi * Z * D :=
  nat_interval_mem_iff _ _ _ hhi

theorem cutoffRoots_ranges (lo hi Z : ℝ) (D : ℕ) (k : ℤ)
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z) (hD : 0 < D)
    (hX : 1 ≤ lo * Z * D) (hk : |(k : ℝ)| ≤ lo * Z / 2)
    (n : ℕ) (hn : n ∈ cutoffRoots lo hi Z D) :
    1 ≤ n ∧ lo * Z * D ≤ (n : ℝ) ∧ (n : ℝ) ≤ (hi + lo) * Z * D ∧
      0 < (n : ℤ) + k * (D : ℤ) ∧
      (((n : ℤ) + k * (D : ℤ)).toNat : ℝ) ≤ (hi + lo) * Z * D := by
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hhipos : 0 < hi := hlo.trans hhi
  obtain ⟨hnlo, hnhi⟩ := (mem_cutoffRoots lo hi Z D n (by positivity)).mp hn
  have hn1 : 1 ≤ n := by exact_mod_cast hX.trans hnlo
  have hkD := mul_le_mul_of_nonneg_right hk hDR.le
  have hneg := neg_abs_le (k : ℝ)
  have hposR : 0 < (n : ℝ) + (k : ℝ) * D := by
    have hnegD := mul_le_mul_of_nonneg_right hneg hDR.le
    nlinarith [mul_pos (mul_pos hlo hZ) hDR]
  have hpos : 0 < (n : ℤ) + k * (D : ℤ) := by exact_mod_cast hposR
  have hshiftR : (((n : ℤ) + k * (D : ℤ)).toNat : ℝ) =
      (n : ℝ) + (k : ℝ) * D := by
    exact_mod_cast Int.toNat_of_nonneg hpos.le
  refine ⟨hn1, hnlo, ?_, hpos, ?_⟩
  · nlinarith [mul_pos (mul_pos hlo hZ) hDR]
  · rw [hshiftR]
    have hposD := mul_le_mul_of_nonneg_right (le_abs_self (k : ℝ)) hDR.le
    nlinarith [mul_pos (mul_pos hlo hZ) hDR]

theorem cutoffRoots_of_nonzero (lo hi Z : ℝ) (D n : ℕ) (Ψ : ℝ → ℂ)
    (hZ : 0 < Z) (hD : 0 < D) (hhi : 0 < hi)
    (hs : Function.support Ψ ⊆ Set.Icc lo hi) (hΨ : Ψ ((n : ℝ) / (Z * D)) ≠ 0) :
    n ∈ cutoffRoots lo hi Z D := by
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have harg : (n : ℝ) / (Z * D) ∈ Set.Icc lo hi := hs (Function.mem_support.mpr hΨ)
  apply (mem_cutoffRoots lo hi Z D n (by positivity)).mpr
  constructor
  · simpa only [mul_assoc] using (le_div_iff₀ (mul_pos hZ hDR)).mp harg.1
  · simpa only [mul_assoc] using (div_le_iff₀ (mul_pos hZ hDR)).mp harg.2

theorem strippedLiftScalar_zero_outside (G : PrimeGroups) (x lo hi Z a₁ a₂ : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (D n n' : ℕ)
    (hZ : 0 < Z) (hD : 0 < D) (hhi : 0 < hi)
    (hs : Function.support Ψ ⊆ Set.Icc lo hi) (hn : n ∉ cutoffRoots lo hi Z D) :
    strippedLiftScalar G x Z a₁ a₂ E H Ψ n n' D = 0 := by
  have hΨ : Ψ ((n : ℝ) / (Z * D)) = 0 := by
    by_contra h
    exact hn (cutoffRoots_of_nonzero lo hi Z D n Ψ hZ hD hhi hs h)
  simp [strippedLiftScalar, harmonicCutoff, hΨ]

theorem eventual_cutoff_sup (C lo hi : ℝ) (bounds : ℕ → ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (Ψ : ℝ → ℂ), CutoffBound x C lo hi Ψ bounds →
      ∀ y : ℝ, ‖Ψ y‖ ≤ L x ^ (C + 1) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (bounds 0))]
    with x hx
  change max 1 (bounds 0) ≤ L x at hx
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  intro Ψ hΨ y
  have hzero : ‖Ψ y‖ ≤ bounds 0 * L x ^ C := by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, zero_add, mul_one] using hΨ.2.2 0 y
  calc
    _ ≤ bounds 0 * L x ^ C := hzero
    _ ≤ L x * L x ^ C := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hx)
      (Real.rpow_nonneg hLpos.le _)
    _ = _ := by rw [Real.rpow_add hLpos, Real.rpow_one]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonSupport
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem comparison_cell_free_product_bounds
    {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (u : FreeDraw ν) (z : SharedDraw ν) (hu : comparisonCellPair ν block h u = j) :
    comparisonJointScale h j ≤ (freeDrawProduct ν u : ℝ) ∧
      (freeDrawProduct ν u : ℝ) ≤ 2 * comparisonJointScale h j := by
  have hp := comparisonJointScale_product_bounds ν block h hh u
  rw [hu] at hp
  rw [freeDrawProduct_eq_comparisonProducts ν block u z, Nat.cast_mul]
  exact ⟨hp.1, hp.2.le.trans (mul_le_mul_of_nonneg_right hwidth
    (comparisonJointScale_pos h j).le)⟩

/-- Both endpoint locations lie in fixed positive intervals at the occupied
cell scale Y=Z*H'. The intervals do not depend on the free draw. -/
theorem comparison_cutoff_source_target_ranges
    {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (u : FreeDraw ν) (z : SharedDraw ν) (hu : comparisonCellPair ν block h u = j)
    (lo hi Z : ℝ) (k : ℤ) (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hk : |(k : ℝ)| ≤ lo * Z / 2) (n : ℕ)
    (hn : n ∈ cutoffRoots lo hi Z (freeDrawProduct ν u)) :
    lo * (Z * comparisonJointScale h j) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ 2 * hi * (Z * comparisonJointScale h j) ∧
      0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ) ∧
      lo / 2 * (Z * comparisonJointScale h j) ≤
        (((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat : ℝ) ∧
      (((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat : ℝ) ≤
        (2 * hi + lo) * (Z * comparisonJointScale h j) := by
  have hhi0 : 0 < hi := hlo.trans hhi
  have hD : (0 : ℝ) < freeDrawProduct ν u := by exact_mod_cast freeDrawProduct_pos ν u
  have hS := comparisonJointScale_pos h j
  obtain ⟨hDlo, hDhi⟩ := comparison_cell_free_product_bounds ν block h hh hwidth j u z hu
  obtain ⟨hnlo, hnhi⟩ := (mem_cutoffRoots lo hi Z _ n (by positivity)).mp hn
  have hkD := mul_le_mul_of_nonneg_right hk hD.le
  have hklo := mul_le_mul_of_nonneg_right (neg_abs_le (k : ℝ)) hD.le
  have hkhi := mul_le_mul_of_nonneg_right (le_abs_self (k : ℝ)) hD.le
  have hn'lo : lo / 2 * Z * freeDrawProduct ν u ≤
      (n : ℝ) + (k : ℝ) * freeDrawProduct ν u := by nlinarith
  have hn'hi : (n : ℝ) + (k : ℝ) * freeDrawProduct ν u ≤
      (hi + lo / 2) * Z * freeDrawProduct ν u := by nlinarith
  have hn'R : 0 < (n : ℝ) + (k : ℝ) * freeDrawProduct ν u :=
    (by positivity : 0 < lo / 2 * Z * freeDrawProduct ν u).trans_le hn'lo
  have hn' : 0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ) := by exact_mod_cast hn'R
  have hcast : (((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat : ℝ) =
      (n : ℝ) + (k : ℝ) * freeDrawProduct ν u := by
    exact_mod_cast Int.toNat_of_nonneg hn'.le
  refine ⟨?_, ?_, hn', ?_, ?_⟩
  · calc
      _ = lo * Z * comparisonJointScale h j := by ring
      _ ≤ lo * Z * freeDrawProduct ν u :=
        mul_le_mul_of_nonneg_left hDlo (mul_pos hlo hZ).le
      _ ≤ _ := hnlo
  · calc
      _ ≤ hi * Z * freeDrawProduct ν u := hnhi
      _ ≤ hi * Z * (2 * comparisonJointScale h j) :=
        mul_le_mul_of_nonneg_left hDhi (mul_pos hhi0 hZ).le
      _ = _ := by ring
  · rw [hcast]
    calc
      _ = lo / 2 * Z * comparisonJointScale h j := by ring
      _ ≤ lo / 2 * Z * freeDrawProduct ν u :=
        mul_le_mul_of_nonneg_left hDlo (by positivity)
      _ ≤ _ := hn'lo
  · rw [hcast]
    calc
      _ ≤ (hi + lo / 2) * Z * freeDrawProduct ν u := hn'hi
      _ ≤ (hi + lo / 2) * Z * (2 * comparisonJointScale h j) :=
        mul_le_mul_of_nonneg_left hDhi (by positivity)
      _ = _ := by ring

def comparisonCommonRoots (lo hi Y : ℝ) : Finset ℕ :=
  Finset.Icc ⌈lo / 2 * Y⌉₊ ⌊(2 * hi + lo) * Y⌋₊

theorem comparison_cutoffRoots_subset_common
    {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (u : FreeDraw ν) (z : SharedDraw ν) (hu : comparisonCellPair ν block h u = j)
    (lo hi Z : ℝ) (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z) :
    cutoffRoots lo hi Z (freeDrawProduct ν u) ⊆
      comparisonCommonRoots lo hi (Z * comparisonJointScale h j) := by
  intro n hn
  have hr := comparison_cutoff_source_target_ranges ν block h hh hwidth j u z hu
    lo hi Z 0 hlo hhi hZ (by simp; positivity) n hn
  apply Finset.mem_Icc.mpr
  constructor
  · apply Nat.ceil_le.mpr
    nlinarith [mul_pos hZ (comparisonJointScale_pos h j)]
  · apply Nat.le_floor
    nlinarith [mul_pos hZ (comparisonJointScale_pos h j)]

/-- The coupled root interval is replaced by one fixed interval, using the
original cutoff's zero values. No cancellation estimate is used. -/
theorem comparison_sum_extend_common_roots
    {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (u : FreeDraw ν) (z : SharedDraw ν) (hu : comparisonCellPair ν block h u = j)
    (lo hi Z : ℝ) (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (Ψ : ℝ → ℂ) (hs : Function.support Ψ ⊆ Set.Icc lo hi)
    (f : ℕ → ℂ) :
    (∑ n ∈ cutoffRoots lo hi Z (freeDrawProduct ν u),
      Ψ ((n : ℝ) / (Z * freeDrawProduct ν u)) * f n) =
    ∑ n ∈ comparisonCommonRoots lo hi (Z * comparisonJointScale h j),
      Ψ ((n : ℝ) / (Z * freeDrawProduct ν u)) * f n := by
  apply Finset.sum_subset (comparison_cutoffRoots_subset_common ν block h hh hwidth j u z hu
    lo hi Z hlo hhi hZ)
  intro n hn hnot
  have hz : Ψ ((n : ℝ) / (Z * freeDrawProduct ν u)) = 0 := by
    by_contra hne
    exact hnot (cutoffRoots_of_nonzero lo hi Z _ n Ψ hZ (freeDrawProduct_pos ν u)
      (hlo.trans hhi) hs hne)
  rw [hz, zero_mul]

theorem strippedLiftScalar_cutoff_factor (G : PrimeGroups) (x Z a₁ a₂ : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (w w' D : ℕ) :
    strippedLiftScalar G x Z a₁ a₂ E H Ψ w w' D =
      Ψ ((w : ℝ) / (Z * D)) * strippedLiftScalar G x Z a₁ a₂ E H (fun _ => 1) w w' D := by
  unfold strippedLiftScalar harmonicCutoff
  simp only [Int.cast_natCast]
  ring

/-- The actual cell correlation has one root interval independent of the
two free products. Zero values of the original cutoff justify extension. -/
theorem comparisonCellCorrelation_eq_common_roots
    {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (χA χB : CharacterIndex Q) (z : SharedDraw ν)
    (x Z a₁ a₂ lo hi : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hs : Function.support Ψ ⊆ Set.Icc lo hi) :
    comparisonCellCorrelation ν block h j χA χB x Z a₁ a₂ E H Ψ k
      (fun u => cutoffRoots lo hi Z (freeDrawProduct ν u)) =
    comparisonCellCorrelation ν block h j χA χB x Z a₁ a₂ E H Ψ k
      (fun _ => comparisonCommonRoots lo hi (Z * comparisonJointScale h j)) := by
  unfold comparisonCellCorrelation
  apply Finset.sum_congr rfl
  intro u hu
  simp_rw [strippedLiftScalar_cutoff_factor G x Z a₁ a₂ E H Ψ]
  congr 1
  have he := comparison_sum_extend_common_roots ν block h hh hwidth j u z
    (Finset.mem_filter.mp hu).2 lo hi Z hlo hhi hZ Ψ hs
    (fun n => strippedLiftScalar G x Z a₁ a₂ E H (fun _ => 1) n
      ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
      (comparisonMarkedEndpoint ν block true h j.2 χB n *
        comparisonMarkedEndpoint ν block false h j.1 χA
          ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat))
  simpa only [mul_assoc] using he

theorem comparison_common_root_positivity
    {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool)
    (h : ℝ) (hh : 0 < h) (hwidth : Real.exp (2 * h) ≤ 2)
    (j : ℤ × ℤ) (u : FreeDraw ν) (z : SharedDraw ν)
    (hu : comparisonCellPair ν block h u = j) (lo hi Z : ℝ) (k : ℤ)
    (hlo : 0 < lo) (hZ : 0 < Z) (hk : |(k : ℝ)| ≤ lo * Z / 8)
    (n : ℕ) (hn : n ∈ comparisonCommonRoots lo hi (Z * comparisonJointScale h j)) :
    0 < n ∧ 0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ) := by
  have hY := mul_pos hZ (comparisonJointScale_pos h j)
  have hnlo : lo / 2 * (Z * comparisonJointScale h j) ≤ (n : ℝ) :=
    Nat.le_of_ceil_le (Finset.mem_Icc.mp hn).1
  have hnpos : (0 : ℝ) < n := (by positivity : 0 < lo / 2 *
    (Z * comparisonJointScale h j)).trans_le hnlo
  have hD : (0 : ℝ) ≤ freeDrawProduct ν u := Nat.cast_nonneg _
  have hDhi := (comparison_cell_free_product_bounds ν block h hh hwidth j u z hu).2
  have hshift := mul_le_mul hk hDhi hD (by positivity : 0 ≤ lo * Z / 8)
  have hklo := mul_le_mul_of_nonneg_right (neg_abs_le (k : ℝ)) hD
  have hp : 0 < (n : ℝ) + (k : ℝ) * freeDrawProduct ν u := by
    nlinarith [mul_pos hlo hY]
  exact ⟨by exact_mod_cast hnpos, by exact_mod_cast hp⟩

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.PositiveSizeCutoffs
section
noncomputable section
open scoped BigOperators Classical ContDiff Topology
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

def comparisonSourceSizeBump (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) :
    ContDiffBump (hi + 3 * lo / 4) where
  rIn := hi
  rOut := hi + lo / 4
  rIn_pos := hlo.trans hhi
  rIn_lt_rOut := by linarith

def comparisonTargetSizeBump (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) :
    ContDiffBump (hi + 3 * lo / 4) where
  rIn := hi + lo / 4
  rOut := hi + lo / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

def comparisonSourceSizeCutoff (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) (y : ℝ) : ℝ :=
  comparisonSourceSizeBump lo hi hlo hhi y

def comparisonTargetSizeCutoff (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) (y : ℝ) : ℝ :=
  comparisonTargetSizeBump lo hi hlo hhi y

theorem comparisonSourceSizeCutoff_one (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi)
    (y : ℝ) (hy : y ∈ Set.Icc lo (2 * hi)) :
    comparisonSourceSizeCutoff lo hi hlo hhi y = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp [comparisonSourceSizeBump]
  constructor <;> linarith [hy.1, hy.2]

theorem comparisonTargetSizeCutoff_one (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi)
    (y : ℝ) (hy : y ∈ Set.Icc (lo / 2) (2 * hi + lo)) :
    comparisonTargetSizeCutoff lo hi hlo hhi y = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp [comparisonTargetSizeBump]
  constructor <;> linarith [hy.1, hy.2]

theorem comparisonSourceSizeCutoff_support (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) :
    Function.support (comparisonSourceSizeCutoff lo hi hlo hhi) ⊆
      Set.Icc (lo / 2) (2 * hi + lo) := by
  intro y hy
  have hb : y ∈ Metric.ball (hi + 3 * lo / 4) (hi + lo / 4) := by
    change y ∈ Function.support (comparisonSourceSizeBump lo hi hlo hhi) at hy
    rw [ContDiffBump.support_eq] at hy
    exact hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
  constructor <;> linarith [hb.1, hb.2]

theorem comparisonTargetSizeCutoff_support (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) :
    Function.support (comparisonTargetSizeCutoff lo hi hlo hhi) ⊆
      Set.Icc (lo / 4) (2 * hi + 5 * lo / 4) := by
  intro y hy
  have hb : y ∈ Metric.ball (hi + 3 * lo / 4) (hi + lo / 2) := by
    change y ∈ Function.support (comparisonTargetSizeBump lo hi hlo hhi) at hy
    rw [ContDiffBump.support_eq] at hy
    exact hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
  constructor <;> linarith [hb.1, hb.2]

theorem comparisonSourceSizeCutoff_norm_le (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi)
    (y : ℝ) : ‖comparisonSourceSizeCutoff lo hi hlo hhi y‖ ≤ 1 := by
  rw [comparisonSourceSizeCutoff, Real.norm_eq_abs,
    abs_of_nonneg (ContDiffBump.nonneg _)]
  exact ContDiffBump.le_one _

theorem comparisonTargetSizeCutoff_norm_le (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi)
    (y : ℝ) : ‖comparisonTargetSizeCutoff lo hi hlo hhi y‖ ≤ 1 := by
  rw [comparisonTargetSizeCutoff, Real.norm_eq_abs,
    abs_of_nonneg (ContDiffBump.nonneg _)]
  exact ContDiffBump.le_one _

def comparisonHarmonicSizeCutoff (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) (y : ℝ) : ℂ :=
  (comparisonSourceSizeCutoff lo hi hlo hhi y : ℂ) / (y : ℂ)

theorem comparisonHarmonicSizeCutoff_support (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) :
    Function.support (comparisonHarmonicSizeCutoff lo hi hlo hhi) ⊆
      Set.Icc (lo / 2) (2 * hi + lo) := by
  intro y hy
  apply comparisonSourceSizeCutoff_support lo hi hlo hhi
  apply Function.mem_support.mpr
  intro hz
  have hne := Function.mem_support.mp hy
  exact hne (by simp [comparisonHarmonicSizeCutoff, hz])

theorem comparisonHarmonicSizeCutoff_contDiff (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) :
    ContDiff ℝ ∞ (comparisonHarmonicSizeCutoff lo hi hlo hhi) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y = 0
  · subst y
    have hz : comparisonHarmonicSizeCutoff lo hi hlo hhi =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds (by linarith : (0 : ℝ) < lo / 2)] with y hy
      have hs : comparisonSourceSizeCutoff lo hi hlo hhi y = 0 := by
        by_contra hne
        have hp := comparisonSourceSizeCutoff_support lo hi hlo hhi (Function.mem_support.mpr hne)
        linarith [hp.1]
      simp [comparisonHarmonicSizeCutoff, hs]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hr : ContDiffAt ℝ ∞
        (fun y => comparisonSourceSizeCutoff lo hi hlo hhi y / y) y :=
      (comparisonSourceSizeBump lo hi hlo hhi).contDiffAt.div contDiffAt_id hy
    change ContDiffAt ℝ ∞ (fun y : ℝ =>
      (comparisonSourceSizeCutoff lo hi hlo hhi y : ℂ) / (y : ℂ)) y
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_div] using
      Complex.ofRealCLM.contDiff.contDiffAt.comp y hr


/-- A fixed smooth positive-interval cutoff has fixed derivative constants.
These constants are independent of x, the lift depth and all free draws. -/
theorem fixed_positive_cutoff_bounds (f : ℝ → ℂ) (lo hi : ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : Function.support f ⊆ Set.Icc lo hi) :
    ∃ bounds : ℕ → ℝ, (∀ j, 0 ≤ bounds j) ∧
      ∀ x C : ℝ, 1 ≤ L x → 0 ≤ C → CutoffBound x C lo hi f bounds := by
  have hc : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)
  have hder : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedDeriv j f y‖ ≤ C := by
    intro j
    obtain ⟨C, hC, hd⟩ := hc.exists_bound_iteratedFDeriv hf j
    refine ⟨C, hC, ?_⟩
    intro y
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hd j le_rfl y
  choose bounds hb hd using hder
  refine ⟨bounds, hb, ?_⟩
  intro x C hL hC
  refine ⟨hf, hs, ?_⟩
  intro j y
  exact (hd j y).trans (le_mul_of_one_le_right (hb j)
    (Real.one_le_rpow hL (by positivity)))

theorem comparisonHarmonicSizeCutoff_bounds (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) :
    ∃ bounds : ℕ → ℝ, (∀ j, 0 ≤ bounds j) ∧
      ∀ x C : ℝ, 1 ≤ L x → 0 ≤ C →
        CutoffBound x C (lo / 2) (2 * hi + lo)
          (comparisonHarmonicSizeCutoff lo hi hlo hhi) bounds :=
  fixed_positive_cutoff_bounds _ _ _ (comparisonHarmonicSizeCutoff_contDiff lo hi hlo hhi)
    (comparisonHarmonicSizeCutoff_support lo hi hlo hhi)

theorem comparisonTargetSizeCutoff_bounds (lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi) :
    ∃ bounds : ℕ → ℝ, (∀ j, 0 ≤ bounds j) ∧
      ∀ x C : ℝ, 1 ≤ L x → 0 ≤ C →
        CutoffBound x C (lo / 4) (2 * hi + 5 * lo / 4)
          (fun y => (comparisonTargetSizeCutoff lo hi hlo hhi y : ℂ)) bounds :=
  fixed_positive_cutoff_bounds _ _ _
    (Complex.ofRealCLM.contDiff.comp (comparisonTargetSizeBump lo hi hlo hhi).contDiff)
    (by
      intro y hy
      apply comparisonTargetSizeCutoff_support lo hi hlo hhi
      simpa only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using hy)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FullRootGates
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- On cutoff support, both original roots are in the full positive range.
This applies to every shared draw, including repetitions and overlaps. -/
theorem cutoffRoots_shared_gates {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (u : FreeDraw ν) (z : SharedDraw ν)
    (lo hi Z Y : ℝ) (k : ℤ) (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hX : 1 ≤ lo * Z * freeDrawProduct ν u) (hk : |(k : ℝ)| ≤ lo * Z / 2)
    (hY : (sharedDrawProduct ν z : ℝ) * ((hi + lo) * Z * freeDrawProduct ν u) ≤ Y)
    (n : ℕ) (hn : n ∈ cutoffRoots lo hi Z (freeDrawProduct ν u)) :
    (n : ℤ) ∈ strippedRoots (positiveRoots Y) (sharedDrawProduct ν z) ∧
      0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ) ∧
      (sharedDrawProduct ν z : ℤ) * ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)) ∈
        positiveRoots Y := by
  obtain ⟨hn1, hnlo, hnhi, hn'pos, hn'hi⟩ :=
    cutoffRoots_ranges lo hi Z _ k hlo hhi hZ (freeDrawProduct_pos ν u) hX hk n hn
  have hDR : (0 : ℤ) < sharedDrawProduct ν z := by
    exact_mod_cast sharedDrawProduct_pos ν z
  have hnpos : (0 : ℤ) < n := by omega
  have hRnonneg : 0 ≤ (sharedDrawProduct ν z : ℝ) := Nat.cast_nonneg _
  have hnY : (sharedDrawProduct ν z : ℝ) * (n : ℝ) ≤ Y :=
    (mul_le_mul_of_nonneg_left hnhi hRnonneg).trans hY
  have hshiftR : (((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat : ℝ) =
      ((n : ℤ) + k * (freeDrawProduct ν u : ℤ) : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg hn'pos.le
  push_cast at hshiftR
  have hn'Y : ((sharedDrawProduct ν z : ℤ) *
      ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)) : ℤ) ≤ (Y : ℝ) := by
    push_cast
    rw [← hshiftR]
    exact (mul_le_mul_of_nonneg_left hn'hi hRnonneg).trans hY
  refine ⟨(mem_strippedRoots (sharedDrawProduct_pos ν z).ne' _).mpr ?_, hn'pos, ?_⟩
  · apply (mem_positiveRoots Y _).mpr
    exact ⟨mul_pos hDR hnpos, by simpa only [Int.cast_mul, Int.cast_natCast] using hnY⟩
  · exact (mem_positiveRoots Y _).mpr ⟨mul_pos hDR hn'pos, hn'Y⟩

/-- Exact extension to the common natural-number cutoff interval. The
source and target gates disappear only after their membership is proved. -/
theorem sum_full_shared_roots {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (u : FreeDraw ν)
    (unused z : SharedDraw ν) (x lo hi Z Y a₁ a₂ : ℝ) (E H : Endpoint)
    (Ψ : ℝ → ℂ) (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hs : Function.support Ψ ⊆ Set.Icc lo hi)
    (hX : 1 ≤ lo * Z * freeDrawProduct ν u) (hk : |(A.k : ℝ)| ≤ lo * Z / 2)
    (hY : (sharedDrawProduct ν z : ℝ) * ((hi + lo) * Z * freeDrawProduct ν u) ≤ Y) :
    (∑ w ∈ strippedRoots (positiveRoots Y) (sharedDrawProduct ν z),
      if 0 < w + A.k * (freeDrawProduct ν u : ℤ) then
        if (sharedDrawProduct ν z : ℤ) * (w + A.k * (freeDrawProduct ν u : ℤ)) ∈ positiveRoots Y then
          (sharedDrawLaw ν z : ℂ) *
            strippedLiftScalar G x Z a₁ a₂ E H Ψ w.toNat
              (w + A.k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
            physicalSharedRow A ν z w.toNat (w + A.k * (freeDrawProduct ν u : ℤ)).toNat
              (bannedPatternCoefficient A ν (assembleAux ν u unused) z)
        else 0
      else 0) =
    ∑ n ∈ cutoffRoots lo hi Z (freeDrawProduct ν u),
      (sharedDrawLaw ν z : ℂ) *
        strippedLiftScalar G x Z a₁ a₂ E H Ψ n
          ((n : ℤ) + A.k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
        physicalSharedRow A ν z n ((n : ℤ) + A.k * (freeDrawProduct ν u : ℤ)).toNat
          (bannedPatternCoefficient A ν (assembleAux ν u unused) z) := by
  let S := cutoffRoots lo hi Z (freeDrawProduct ν u)
  let f := fun w : ℤ =>
    if 0 < w + A.k * (freeDrawProduct ν u : ℤ) then
      if (sharedDrawProduct ν z : ℤ) * (w + A.k * (freeDrawProduct ν u : ℤ)) ∈ positiveRoots Y then
        (sharedDrawLaw ν z : ℂ) *
          strippedLiftScalar G x Z a₁ a₂ E H Ψ w.toNat
            (w + A.k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
          physicalSharedRow A ν z w.toNat (w + A.k * (freeDrawProduct ν u : ℤ)).toNat
            (bannedPatternCoefficient A ν (assembleAux ν u unused) z)
      else 0
    else 0
  have hsub : S.image (fun n : ℕ => (n : ℤ)) ⊆
      strippedRoots (positiveRoots Y) (sharedDrawProduct ν z) := by
    intro w hw
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
    exact (cutoffRoots_shared_gates ν u z lo hi Z Y A.k hlo hhi hZ hX hk hY n hn).1
  have hzero (w : ℤ) (hw : w ∈ strippedRoots (positiveRoots Y) (sharedDrawProduct ν z))
      (hnot : w ∉ S.image (fun n : ℕ => (n : ℤ))) : f w = 0 := by
    have hwpos := strippedRoots_positive (sharedDrawProduct_pos ν z)
      (fun n hn => ((mem_positiveRoots Y n).mp hn).1) hw
    have hwnot : w.toNat ∉ S := by
      intro hn
      apply hnot
      exact Finset.mem_image.mpr ⟨w.toNat, hn, Int.toNat_of_nonneg hwpos.le⟩
    have hscalar := strippedLiftScalar_zero_outside G x lo hi Z a₁ a₂ E H Ψ
      (freeDrawProduct ν u) w.toNat (w + A.k * (freeDrawProduct ν u : ℤ)).toNat
      hZ (freeDrawProduct_pos ν u) (hlo.trans hhi) hs hwnot
    simp only [f, hscalar, mul_zero, zero_mul, ite_self]
  change (∑ w ∈ strippedRoots (positiveRoots Y) (sharedDrawProduct ν z), f w) = _
  rw [← Finset.sum_subset hsub hzero]
  rw [Finset.sum_image (fun n hn r hr heq => by exact_mod_cast heq)]
  apply Finset.sum_congr rfl
  intro n hn
  have hg := cutoffRoots_shared_gates ν u z lo hi Z Y A.k hlo hhi hZ hX hk hY n hn
  simp only [f, hg.2.1, hg.2.2, if_true, Int.toNat_natCast]

/-- A full positive-root physical pattern equals its unrestricted shared
harmonic average on the common cutoff interval. No draws are discarded. -/
theorem lifted_pattern_full_roots {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (u : FreeDraw ν) (unused : SharedDraw ν)
    (hV : ∀ g, G.graph.V g ≠ 0) (x lo hi Z Y a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ)
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z) (hs : Function.support Ψ ⊆ Set.Icc lo hi)
    (hX : 1 ≤ lo * Z * freeDrawProduct ν u) (hk : |(A.k : ℝ)| ≤ lo * Z / 2)
    (hY : ∀ z : SharedDraw ν,
      (sharedDrawProduct ν z : ℝ) * ((hi + lo) * Z * freeDrawProduct ν u) ≤ Y)
    (hζ : A.zeta = -a₁ - a₂) :
    (∑ n ∈ positiveRoots Y, ∑ a : A.Labels, ∑ b : A.Labels,
      gatedPatternTerm A ν (assembleAux ν u unused) (positiveRoots Y)
        (liftedEndpoint A x E (-a₁)) (liftedEndpoint A x H a₂) (harmonicCutoff Ψ Z) n a b) =
    ∑ n ∈ cutoffRoots lo hi Z (freeDrawProduct ν u),
      strippedLiftScalar G x Z a₁ a₂ E H Ψ n
        ((n : ℤ) + A.k * (freeDrawProduct ν u : ℤ)).toNat (freeDrawProduct ν u) *
        ∑ z : SharedDraw ν, (sharedDrawLaw ν z : ℂ) *
          physicalSharedRow A ν z n ((n : ℤ) + A.k * (freeDrawProduct ν u : ℤ)).toNat
            (bannedPatternCoefficient A ν (assembleAux ν u unused) z) := by
  rw [lifted_pattern_root_identity A ν (assembleAux ν u unused) hV
    (positiveRoots Y) (positiveRoots Y)
    (fun n hn => ((mem_positiveRoots Y n).mp hn).1)
    (fun n hn => ((mem_positiveRoots Y n).mp hn).1) x Z a₁ a₂ E H Ψ hζ]
  simp_rw [freeProduct_assembleAux]
  have hrows (z : SharedDraw ν) := sum_full_shared_roots A ν u unused z x lo hi Z Y a₁ a₂
    E H Ψ hlo hhi hZ hs hX hk (hY z)
  simp_rw [hrows]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FullResidualStripping
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- The actual residual family on full finite positive root ranges, with
the cutoff inserted before any transference or Fourier separation. -/
def fullResidualLift {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (x Y Z a₁ a₂ : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v)) : ℂ :=
  ∑ v : Fin B.count, ∑ u : FreeDraw (B.pattern v), (freeDrawLaw (B.pattern v) u : ℂ) *
    ∑ n ∈ positiveRoots Y, ∑ a : (B.model k ζ).Labels, ∑ b : (B.model k ζ).Labels,
      gatedPatternTerm (B.model k ζ) (B.pattern v) (assembleAux (B.pattern v) u (unused v))
        (positiveRoots Y) (liftedEndpoint (B.model k ζ) x E (-a₁))
        (liftedEndpoint (B.model k ζ) x H a₂) (harmonicCutoff Ψ Z) n a b

theorem full_residual_lift_eq_averaged {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (x Y Z a₁ a₂ : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v)) (lo hi : ℝ)
    (hV : ∀ g, G.graph.V g ≠ 0) (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hΨ : Function.support Ψ ⊆ Set.Icc lo hi)
    (hX : ∀ v u, 1 ≤ lo * Z * freeDrawProduct (B.pattern v) u)
    (hk : ∀ v (u : FreeDraw (B.pattern v)), |(k : ℝ)| ≤ lo * Z / 2)
    (hY : ∀ v u z, (sharedDrawProduct (B.pattern v) z : ℝ) *
      ((hi + lo) * Z * freeDrawProduct (B.pattern v) u) ≤ Y)
    (hζ : ζ = -a₁ - a₂) :
    fullResidualLift B x Y Z a₁ a₂ E H Ψ k ζ unused =
      ∑ v : Fin B.count, residualAveragedLift B v x Z a₁ a₂ E H Ψ k ζ (unused v)
        (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u)) := by
  unfold fullResidualLift residualAveragedLift
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  exact lifted_pattern_full_roots (B.model k ζ) (B.pattern v) u (unused v) hV
    x lo hi Z Y a₁ a₂ E H Ψ hlo hhi hZ hΨ (hX v u) (hk v u) (hY v u) hζ

/-- The hypotheses for eliminating the actual finite source/target gates
follow uniformly from the given Z/k bounds and fixed cutoff support. -/
theorem eventual_full_residual_lift_eq_averaged (P : Geometry) (J m : ℕ)
    (C lo hi : ℝ) (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (B : Blueprint.Graph.Family P.graph G.graph J m)
        (Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
        (unused : (v : Fin B.count) → SharedDraw (B.pattern v)),
        Admissible P x G → |(k : ℝ)| ≤ L x ^ C →
        x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
        Function.support Ψ ⊆ Set.Icc lo hi → ζ = -a₁ - a₂ →
        fullResidualLift B x (x ^ (2 : ℕ)) Z a₁ a₂ E H Ψ k ζ unused =
          ∑ v : Fin B.count, residualAveragedLift B v x Z a₁ a₂ E H Ψ k ζ (unused v)
            (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u)) := by
  filter_upwards [eventual_cutoff_draw_ranges P J P.ell m C lo hi hC hlo hhi,
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hx hxx hL
  change 1 ≤ L x at hL
  have hLpos : 0 < L x := by linarith
  have hxpos : 0 < x := by linarith
  intro G B Z a₁ a₂ E H Ψ k ζ unused hG hk hZlo hZhi hΨ hζ
  have hZpos : 0 < Z := (mul_pos hxpos (Real.rpow_pos_of_pos hLpos (-C))).trans_le hZlo
  have hV (g : Fin G.size) : G.graph.V g ≠ 0 := by
    rw [graph_mass]
    exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).ne'
  apply full_residual_lift_eq_averaged B x (x ^ (2 : ℕ)) Z a₁ a₂ E H Ψ k ζ unused
    lo hi hV hlo hhi hZpos hΨ
  · intro v u
    exact (hx G (B.pattern v) u Z k hG hk hZlo hZhi).2.1
  · intro v u
    exact (hx G (B.pattern v) u Z k hG hk hZlo hZhi).2.2.1
  · intro v u z
    exact (hx G (B.pattern v) u Z k hG hk hZlo hZhi).2.2.2.2.2 z
  · exact hζ

/-- The full physical residual family differs from its stripped form by
arbitrary log saving. All support and range obligations are discharged;
only residual-family structure and its actual mass bound are assumed. -/
theorem full_residual_stripping_negligible (P : Geometry) (J m : ℕ)
    (A C C₁ τ η lo hi : ℝ) (bounds : ℕ → ℝ)
    (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (Q : ℕ) (h ξ : ℝ)
        (B : Blueprint.Graph.Family P.graph G.graph J m)
        (Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
        (z₀ unused : (v : Fin B.count) → SharedDraw (B.pattern v)),
        Admissible P x G → B.Residual Q h ξ →
        EndpointBound x C τ η E → EndpointBound x C τ η H →
        (B.model k ζ).patternMass ≤ L x ^ C₁ →
        |(k : ℝ)| ≤ L x ^ C → x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
        CutoffBound x C lo hi Ψ bounds → ζ = -a₁ - a₂ →
        ‖fullResidualLift B x (x ^ (2 : ℕ)) Z a₁ a₂ E H Ψ k ζ unused -
          ∑ v : Fin B.count, residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
            (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))‖ ≤ L x ^ (-A) := by
  let R := (hi + lo) / lo
  have hR : 0 < R := div_pos (by linarith) hlo
  filter_upwards [eventual_full_residual_lift_eq_averaged P J m C lo hi hC hlo hhi,
    eventual_cutoff_draw_ranges P J P.ell m C lo hi hC hlo hhi,
    eventual_cutoff_sup C lo hi bounds,
    residual_family_stripping_negligible P J m A C (C + 1) C₁ τ η R hR]
    with x hfull hrange hsup hstrip
  intro G Q h ξ B Z a₁ a₂ E H Ψ k ζ z₀ unused hG hB hE hH hmass hk hZlo hZhi hΨ hζ
  rw [hfull G B Z a₁ a₂ E H Ψ k ζ unused hG hk hZlo hZhi hΨ.2.1 hζ]
  let X := fun (v : Fin B.count) (u : FreeDraw (B.pattern v)) =>
    lo * Z * freeDrawProduct (B.pattern v) u
  let Y := fun (v : Fin B.count) (u : FreeDraw (B.pattern v)) =>
    (hi + lo) * Z * freeDrawProduct (B.pattern v) u
  let s := fun (v : Fin B.count) (u : FreeDraw (B.pattern v)) =>
    cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u)
  apply hstrip G Q h ξ B Z a₁ a₂ E H Ψ k ζ z₀ unused X Y s hG hB hE hH hmass
  · intro v u
    exact (hrange G (B.pattern v) u Z k hG hk hZlo hZhi).2.2.2.1
  · intro v u
    obtain ⟨hZpos, hX1, hkhalf, hDCx, hYx, hshared⟩ :=
      hrange G (B.pattern v) u Z k hG hk hZlo hZhi
    have hDpos : 0 < (freeDrawProduct (B.pattern v) u : ℝ) := by
      exact_mod_cast freeDrawProduct_pos (B.pattern v) u
    have hhiPos : 0 < hi := hlo.trans hhi
    have hXpos : 0 < X v u := lt_of_lt_of_le zero_lt_one hX1
    have hY1 : 1 ≤ Y v u := by
      dsimp [Y]
      nlinarith [mul_pos (mul_pos hhiPos hZpos) hDpos]
    have hYX : Y v u = R * X v u := by
      dsimp [X, Y, R]
      field_simp
    refine ⟨hXpos, hY1, hYx, hYX.le, ?_, ?_⟩
    · intro n hn
      exact (cutoffRoots_ranges lo hi Z _ k hlo hhi hZpos (freeDrawProduct_pos _ u)
        hX1 hkhalf n hn).2.1
    · intro n hn
      obtain ⟨hn1, hnlo, hnhi, hn'pos, hn'hi⟩ :=
        cutoffRoots_ranges lo hi Z _ k hlo hhi hZpos (freeDrawProduct_pos _ u)
          hX1 hkhalf n hn
      exact ⟨hn1, hnhi, hn'pos, hn'hi⟩
  · intro v u n hn
    exact hsup Ψ hΨ _

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MellinCutoffTask
section
noncomputable section
open scoped BigOperators
open MeasureTheory Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Logarithmic Fourier inversion of a fixed positive-interval cutoff.
The cutoff frequency is chosen before the requested tail saving. Keeping
Fin 1 coordinates avoids an unnecessary measure-transport interface. -/
def MellinCutoffTask : Prop :=
  Blueprint.FourierSeparation →
  ∀ (C lo hi : ℝ) (bounds : ℕ → ℝ),
    0 < C → 0 < lo → lo < hi → (∀ j, 0 ≤ bounds j) →
    ∃ Cf K : ℝ, 0 < Cf ∧ 0 < K ∧
      ∀ A : ℝ, 0 < A → ∃ KA : ℝ, 0 < KA ∧
        ∀ᶠ x : ℝ in atTop, ∀ Ψ : ℝ → ℂ,
          CutoffBound x C lo hi Ψ bounds →
          ∃ a : (Fin 1 → ℝ) → ℂ,
            Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ L x ^ K ∧
            (∀ y : ℝ, 0 < y →
              Ψ y = ∫ ξ, a ξ * mellin y (2 * Real.pi * ξ 0)) ∧
            (∫ ξ in {ξ : Fin 1 → ℝ | L x ^ Cf < ‖ξ‖}, ‖a ξ‖) ≤
              KA * L x ^ (-A)

end Erdos821.P5Core

end
end
