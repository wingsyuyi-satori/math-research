module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU020
public import XU021
public import XUCommon

@[expose] public section

-- Source module Erdos821.P7.HarmonicMass
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem psi_zero_of_product_gt (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2)
    (x : ℝ) (hx : 0 < x) (v r : ℕ) (hlarge : ⌊2 * x⌋₊ < v * r) :
    C.psi ((v * r : ℕ) / x) = 0 := by
  by_contra hne
  have hupper := (hpsi hne).2
  have hreal : 2 * x < (v * r : ℕ) := Nat.lt_of_floor_lt hlarge
  have hbound := (div_le_iff₀ hx).mp hupper
  linarith

/-- Multiply the two harmonic measures by the full product to recover the
ordinary candidate mass. Compact support makes the inner sum finite. -/
theorem candidate_mass_harmonic (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2)
    (x : ℝ) (hx : 0 < x) (jstar : ℕ)
    (hfree : ∀ z : C.bands.Lists x jstar,
      Erdos821.S56Core.GroupFree (C.bands.groups x) (C.bands.listProduct z)) :
    C.mass x jstar =
      ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        ∑ z : C.bands.Lists x jstar, (C.bands.listProduct z : ℝ)⁻¹ *
          ∑' r : ℕ,
            groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
              ((C.bands.listProduct z : ℝ) * r) *
                C.psi (((C.bands.listProduct z : ℝ) * r) / x) := by
  rw [candidate_mass_product C x jstar hfree]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  let v := C.bands.listProduct z
  have hv : 0 < v := listProduct_pos C.bands z
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hvne : (C.bands.listProduct z : ℝ) ≠ 0 := hvR.ne'
  have htsum : (∑' r : ℕ,
      groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
        ((v : ℝ) * r) * C.psi (((v : ℝ) * r) / x)) =
      ∑ r ∈ Finset.Icc 1 ⌊2 * x⌋₊,
        groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
          ((v : ℝ) * r) * C.psi (((v : ℝ) * r) / x) := by
    apply tsum_eq_sum
    intro r hr
    by_cases hr0 : r = 0
    · simp [hr0, groupHarmonicTerm]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hrlarge : ⌊2 * x⌋₊ < r := by
        have hi : ¬(1 ≤ r ∧ r ≤ ⌊2 * x⌋₊) := by simpa only [Finset.mem_Icc] using hr
        omega
      have hlarge : ⌊2 * x⌋₊ < v * r :=
        hrlarge.trans_le (Nat.le_mul_of_pos_left r hv)
      have hp := psi_zero_of_product_gt C hpsi x hx v r hlarge
      simp only [Nat.cast_mul] at hp
      rw [hp, mul_zero]
  change _ = (v : ℝ)⁻¹ * _
  rw [htsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  by_cases hpure : groupFreePart (C.bands.groups x) r = 1
  · by_cases hsize : v * r ≤ ⌊2 * x⌋₊
    · simp only [v, hpure, hsize, and_self, ite_true, groupHarmonicTerm, hrpos,
        Nat.cast_mul]
      field_simp [hvne, hrR.ne'] <;> ring
    · have hp := psi_zero_of_product_gt C hpsi x hx v r (Nat.lt_of_not_ge hsize)
      simp only [Nat.cast_mul] at hp
      simp only [v, hpure, hsize, and_false, ite_false, groupHarmonicTerm, hrpos,
        and_self, ite_true, Nat.cast_mul]
      simpa only [v, hp, mul_zero]
  · simp [hpure, groupHarmonicTerm]

theorem eventually_candidate_mass_harmonic (C : CandidateData) (δ : ℝ)
    (hC : C.Geometry δ) :
    ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ,
      C.mass x jstar =
        ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
          ∑ z : C.bands.Lists x jstar, (C.bands.listProduct z : ℝ)⁻¹ *
            ∑' r : ℕ,
              groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
                ((C.bands.listProduct z : ℝ) * r) *
                  C.psi (((C.bands.listProduct z : ℝ) * r) / x) := by
  rcases hC with ⟨hD, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hpsi, _, _⟩
  filter_upwards [eventually_listProduct_groupFree C.bands hD, eventually_gt_atTop 0]
    with x hx hx0
  exact fun jstar => candidate_mass_harmonic C hpsi x hx0 jstar (hx jstar)

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.PlacementTask
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def outsideSlotProduct (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (s : D.Slot x) : ℕ :=
  ∏ t ∈ Finset.univ.erase s, (z t).val

def prefixMidpointEvent (C : CandidateData) (epsilon : ℝ) {x : ℝ} {jstar : ℕ}
    (s : C.bands.Slot x) (z : C.bands.Lists x jstar) : Prop :=
  ∀ t : C.bands.Slot x, t ≠ s → t.1.val ≤ C.prefixLen →
    |Real.log (z t).val - (C.bands.c₁ + C.bands.c₂) / 2 * C.bands.scale x t.1.val| ≤
      epsilon * C.bands.scale x t.1.val

/-- The deterministic placement step in the lower candidate-mass comparison.
Its output fixes the prefix neighborhoods and P truncation before choosing
the positivity interval or the exceptional slot. No proof is assumed here.

Proof outline: remove one coordinate s in band zero and write the logarithm
of its complementary product as a sum over slots. The infinite midpoint sum
is L because `s'=1/(r₀*(c₁+c₂))` and the dyadic ratio is two. Within the
prefix, the displayed event gives total error at most
`2*r₀*epsilon*s'*L`. The full tail and omitted bands are bounded by the
geometry's strict prefix inequality, independently of the tail distribution
and of jstar. Choose, for example, epsilon sufficiently below
`(c₂-c₁)/(96*r₀)` and sigma below `(c₂-c₁)*s'/12`. Then log(r) contributes
at most sigma*L. The target window `[a*x,b*x]` differs from log(x) by the
fixed constants log(a),log(b), eventually smaller than the remaining free
slot margin. `jstar ≥ j₀ > prefixLen` keeps the exceptional coordinate out
of the prefix; its range still obeys the same deterministic tail bound.

The task contains no PNT, reciprocal sums, probability bounds, prime-group
construction, or mass assembly. Use the already proved slot bounds and
geometric-scale sums from `Erdos821/S56/` where their statements match. -/
def CandidatePlacementTask : Prop :=
  ∀ (δ : ℝ) (C : CandidateData), C.Geometry δ →
    ∃ epsilon sigma : ℝ, 0 < epsilon ∧
      epsilon < (C.bands.c₂ - C.bands.c₁) / 4 ∧ 0 < sigma ∧
      ∀ a b : ℝ, 1 < a → a < b → b < 2 →
        ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
          ∀ s : C.bands.Slot x, s.1.val = 0 → s.2.val = 0 →
            ∀ z : C.bands.Lists x jstar, prefixMidpointEvent C epsilon s z →
              ∀ r : ℕ, 0 < r → (r : ℝ) ≤ x ^ sigma →
                Real.exp (C.bands.c₁ * C.bands.scale x 0) ≤
                    a * x / ((r : ℝ) * outsideSlotProduct C.bands z s) ∧
                b * x / ((r : ℝ) * outsideSlotProduct C.bands z s) ≤
                    Real.exp (C.bands.c₂ * C.bands.scale x 0)

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.FreeCoordinate
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

abbrev RestLists (D : BandData) (x : ℝ) (jstar : ℕ) (s : D.Slot x) :=
  (t : {t : D.Slot x // t ≠ s}) → D.SlotValue x jstar t.val

def restoreList (D : BandData) {x : ℝ} {jstar : ℕ} (s : D.Slot x)
    (v : D.SlotValue x jstar s) (z : RestLists D x jstar s) : D.Lists x jstar :=
  (Equiv.piSplitAt s (D.SlotValue x jstar)).symm (v, z)

def restProduct (D : BandData) {x : ℝ} {jstar : ℕ} {s : D.Slot x}
    (z : RestLists D x jstar s) : ℕ := ∏ t, (z t).val

def restHarmonic (D : BandData) (x : ℝ) (jstar : ℕ) (s : D.Slot x) : ℝ :=
  ∑ z : RestLists D x jstar s, (restProduct D z : ℝ)⁻¹

def slotHarmonic (D : BandData) (x : ℝ) (jstar : ℕ) (s : D.Slot x) : ℝ :=
  ∑ v ∈ D.slotValues x jstar s, (v : ℝ)⁻¹

theorem restoreList_at (D : BandData) {x : ℝ} {jstar : ℕ} (s : D.Slot x)
    (v : D.SlotValue x jstar s) (z : RestLists D x jstar s) :
    restoreList D s v z s = v := by
  simp [restoreList, Equiv.piSplitAt]

theorem restoreList_off (D : BandData) {x : ℝ} {jstar : ℕ} (s : D.Slot x)
    (v : D.SlotValue x jstar s) (z : RestLists D x jstar s)
    (t : {t : D.Slot x // t ≠ s}) :
    restoreList D s v z t.val = z t := by
  simp [restoreList, Equiv.piSplitAt, t.property]

theorem slotValue_pos (D : BandData) {x : ℝ} {jstar : ℕ} {s : D.Slot x}
    (v : D.SlotValue x jstar s) : 0 < v.val := by
  have hm := v.property
  change v.val ∈ D.slotValues x jstar s at hm
  unfold BandData.slotValues at hm
  have hlo : ⌈Real.exp (D.c₁ * D.scale x s.1.val)⌉₊ ≤ v.val := by
    split_ifs at hm <;> exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hvR : (0 : ℝ) < v.val := (Real.exp_pos _).trans_le (Nat.ceil_le.mp hlo)
  exact_mod_cast hvR

theorem restProduct_pos (D : BandData) {x : ℝ} {jstar : ℕ} {s : D.Slot x}
    (z : RestLists D x jstar s) : 0 < restProduct D z :=
  Finset.prod_pos (fun t _ => slotValue_pos D (z t))

theorem outsideSlotProduct_restoreList (D : BandData) {x : ℝ} {jstar : ℕ}
    (s : D.Slot x) (v : D.SlotValue x jstar s) (z : RestLists D x jstar s) :
    outsideSlotProduct D (restoreList D s v z) s = restProduct D z := by
  unfold outsideSlotProduct restProduct
  rw [Finset.prod_subtype (p := fun t : D.Slot x => t ≠ s)
    (Finset.univ.erase s) (fun t => by simp)]
  apply Finset.prod_congr rfl
  intro t _
  rw [restoreList_off]

theorem listProduct_restoreList (D : BandData) {x : ℝ} {jstar : ℕ}
    (s : D.Slot x) (v : D.SlotValue x jstar s) (z : RestLists D x jstar s) :
    D.listProduct (restoreList D s v z) = v.val * restProduct D z := by
  rw [BandData.listProduct, Fintype.prod_eq_mul_prod_subtype_ne
    (fun t => (restoreList D s v z t).val) s]
  simp only [restoreList_at, restoreList_off, restProduct]

/-- Exact finite change of variables into a free coordinate and its complement. -/
theorem sum_lists_split (D : BandData) (x : ℝ) (jstar : ℕ) (s : D.Slot x)
    (f : D.Lists x jstar → ℝ) :
    (∑ z : D.Lists x jstar, f z) =
      ∑ z : RestLists D x jstar s, ∑ v : D.SlotValue x jstar s,
        f (restoreList D s v z) := by
  calc
    _ = ∑ p : D.SlotValue x jstar s × RestLists D x jstar s,
        f (restoreList D s p.1 p.2) :=
      ((Equiv.piSplitAt s (D.SlotValue x jstar)).symm.sum_comp f).symm
    _ = ∑ v : D.SlotValue x jstar s, ∑ z : RestLists D x jstar s,
        f (restoreList D s v z) := Fintype.sum_prod_type _
    _ = _ := Finset.sum_comm

theorem harmonic_test_split (D : BandData) (x : ℝ) (jstar : ℕ) (s : D.Slot x)
    (f : D.Lists x jstar → ℝ) :
    (∑ z : D.Lists x jstar, (D.listProduct z : ℝ)⁻¹ * f z) =
      ∑ z : RestLists D x jstar s, (restProduct D z : ℝ)⁻¹ *
        ∑ v : D.SlotValue x jstar s, (v.val : ℝ)⁻¹ * f (restoreList D s v z) := by
  rw [sum_lists_split D x jstar s]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [listProduct_restoreList]
  simp only [Nat.cast_mul, mul_inv_rev]
  ring

theorem slotHarmonic_eq_subtype_sum (D : BandData) (x : ℝ) (jstar : ℕ) (s : D.Slot x) :
    slotHarmonic D x jstar s = ∑ v : D.SlotValue x jstar s, (v.val : ℝ)⁻¹ := by
  exact (Finset.sum_coe_sort (D.slotValues x jstar s) (fun v : ℕ => (v : ℝ)⁻¹)).symm

theorem harmonicQ_free_split (D : BandData) (x : ℝ) (jstar : ℕ) (s : D.Slot x) :
    D.harmonicQ x jstar =
      ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ *
        restHarmonic D x jstar s * slotHarmonic D x jstar s := by
  rw [BandData.harmonicQ, ← Erdos821.S56Core.tuple_harmonic_factorization]
  have hs := harmonic_test_split D x jstar s (fun _ => 1)
  simp only [mul_one, ← Finset.sum_mul, ← slotHarmonic_eq_subtype_sum] at hs
  rw [hs]
  simp only [restHarmonic, mul_assoc]

def restPrefixEvent (C : CandidateData) (epsilon : ℝ) {x : ℝ} {jstar : ℕ}
    (s : C.bands.Slot x) (z : RestLists C.bands x jstar s) : Prop :=
  ∀ t : {t : C.bands.Slot x // t ≠ s}, t.val.1.val ≤ C.prefixLen →
    |Real.log (z t).val - (C.bands.c₁ + C.bands.c₂) / 2 * C.bands.scale x t.val.1.val| ≤
      epsilon * C.bands.scale x t.val.1.val

theorem prefixMidpointEvent_restoreList (C : CandidateData) (epsilon : ℝ)
    {x : ℝ} {jstar : ℕ} (s : C.bands.Slot x)
    (v : C.bands.SlotValue x jstar s) (z : RestLists C.bands x jstar s) :
    prefixMidpointEvent C epsilon s (restoreList C.bands s v z) ↔
      restPrefixEvent C epsilon s z := by
  constructor
  · intro h t ht
    simpa only [restoreList_off] using h t.val t.property ht
  · intro h t hts ht
    have hoff : restoreList C.bands s v z t = z ⟨t, hts⟩ :=
      restoreList_off C.bands s v z ⟨t, hts⟩
    simpa only [hoff] using h ⟨t, hts⟩ ht

/-- The prefix event ignores the free coordinate, so its harmonic sum factors
with the same full free-slot mass. -/
theorem prefix_harmonic_free_split (C : CandidateData) (epsilon : ℝ)
    (x : ℝ) (jstar : ℕ) (s : C.bands.Slot x) :
    (∑ z : C.bands.Lists x jstar, if prefixMidpointEvent C epsilon s z then
      (C.bands.listProduct z : ℝ)⁻¹ else 0) =
      (∑ z : RestLists C.bands x jstar s,
        if restPrefixEvent C epsilon s z then (restProduct C.bands z : ℝ)⁻¹ else 0) *
          slotHarmonic C.bands x jstar s := by
  have hs := harmonic_test_split C.bands x jstar s
    (fun z => if prefixMidpointEvent C epsilon s z then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, prefixMidpointEvent_restoreList,
    slotHarmonic_eq_subtype_sum] at hs ⊢
  rw [hs]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp [slotHarmonic_eq_subtype_sum, mul_assoc]

end Erdos821.P7Core

end
end

-- Source module Erdos821.S56.PrimeHarmonicBand
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint

def reciprocalMass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (p : ℝ)⁻¹

/-- Mertens on two prefixes bounds every finite prime interval; using lo/2
keeps the inclusive lower endpoint out of the lower prefix. -/
theorem prime_harmonic_interval (K lo hi : ℝ)
    (hM : ∀ y : ℝ, 2 ≤ y → |reciprocalMass (primesUpTo y) - Real.log (Real.log y)| ≤ K)
    (hlo : 4 ≤ lo) (hhi : lo ≤ hi) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi) :
    reciprocalMass s ≤ Real.log (Real.log hi) - Real.log (Real.log (lo / 2)) + 2 * K := by
  have hlo0 : 0 < lo := by linarith
  have hmid0 : 0 ≤ lo / 2 := by linarith
  have hhi0 : 0 ≤ hi := by linarith
  have hprefix : primesUpTo (lo / 2) ⊆ primesUpTo hi := by
    intro p hp
    obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hph⟩ := Finset.mem_Icc.mp hpI
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hp1, hph.trans (Nat.floor_mono (by linarith : lo / 2 ≤ hi))⟩, hprime⟩
  have hsubset : s ⊆ primesUpTo hi := by
    intro p hp
    obtain ⟨hprime, hpl, hph⟩ := hs p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.succ_le_of_lt hprime.pos, Nat.le_floor hph⟩, hprime⟩
  have hdisjoint : Disjoint (primesUpTo (lo / 2)) s := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have hmid := (Nat.le_floor_iff hmid0).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hpl := (hs p hp').2.1
    linarith
  have hunion : reciprocalMass (primesUpTo (lo / 2)) + reciprocalMass s ≤
      reciprocalMass (primesUpTo hi) := by
    unfold reciprocalMass
    rw [← Finset.sum_union hdisjoint]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hprefix hsubset)
      (fun p _ _ => by positivity)
  have hlower := (abs_le.mp (hM (lo / 2) (by linarith))).1
  have hupper := (abs_le.mp (hM hi (by linarith))).2
  linarith

theorem prime_harmonic_band (K c1 c2 sscale : ℝ)
    (hM : ∀ y : ℝ, 2 ≤ y → |reciprocalMass (primesUpTo y) - Real.log (Real.log y)| ≤ K)
    (hc1 : 0 < c1) (hc12 : c1 < c2) (hs : 0 < sscale) (hlarge : Real.log 4 ≤ c1 * sscale)
    (s : Finset ℕ)
    (hpr : ∀ p ∈ s, p.Prime ∧ Real.exp (c1 * sscale) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (c2 * sscale)) :
    reciprocalMass s ≤ Real.log (2 * c2 / c1) + 2 * K := by
  have hc2 : 0 < c2 := hc1.trans hc12
  have hlo : 4 ≤ Real.exp (c1 * sscale) := by
    have h := Real.exp_le_exp.mpr hlarge
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using h
  have hhi := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc12.le hs.le)
  have hraw := prime_harmonic_interval K _ _ hM hlo hhi s hpr
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  have hlogmid : Real.log (Real.exp (c1 * sscale) / 2) = c1 * sscale - Real.log 2 := by
    rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp]
  have hmid : 0 < c1 * sscale / 2 := by positivity
  have hcompare : c1 * sscale / 2 ≤ c1 * sscale - Real.log 2 := by rw [hlog4] at hlarge; linarith
  have hlogcompare := Real.log_le_log hmid hcompare
  have hratio : c2 * sscale / (c1 * sscale / 2) = 2 * c2 / c1 := by
    field_simp [hc1.ne', hs.ne']
  have hlogratio : Real.log (c2 * sscale) - Real.log (c1 * sscale / 2) =
      Real.log (2 * c2 / c1) := by
    rw [← Real.log_div (mul_pos hc2 hs).ne' hmid.ne', hratio]
  rw [Real.log_exp, hlogmid] at hraw
  linarith


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.ProductError
section
noncomputable section
open scoped BigOperators

namespace Erdos821.S56Core

theorem product_norm_bound {ι : Type*} (s : Finset ι) (f : ι → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∏ i ∈ s, f i‖ ≤ M ^ s.card := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _i ∈ s, M := Finset.prod_le_prod₀ (fun i _ => norm_nonneg (f i)) hf
    _ = _ := by simp

/-- A uniform one-variable Fourier error may be summed over all slots
before Cauchy. The fixed M costs only a fixed power per slot. -/
theorem product_error_bound {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (M eps : ℝ) (hM : 1 ≤ M) (heps : 0 ≤ eps)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M)
    (hdiff : ∀ i ∈ s, ‖f i - g i‖ ≤ eps) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * eps * M ^ s.card := by
  classical
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  revert hf hg hdiff
  induction s using Finset.induction_on with
  | empty => intro hf hg hdiff; simp
  | @insert i s hi ih =>
    intro hf hg hdiff
    have hf' := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hg' := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hd' := fun j hj => hdiff j (Finset.mem_insert_of_mem hj)
    have hinner := ih hf' hg' hd'
    have hgnorm := product_norm_bound s g M hM0 hg'
    have hi1 := Finset.mem_insert_self i s
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    calc
      _ = ‖f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) +
          (f i - g i) * ∏ j ∈ s, g j‖ := by congr 1; ring
      _ ≤ ‖f i‖ * ‖(∏ j ∈ s, f j) - ∏ j ∈ s, g j‖ +
          ‖f i - g i‖ * ‖∏ j ∈ s, g j‖ := by
        simpa only [norm_mul] using norm_add_le
          (f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)) ((f i - g i) * ∏ j ∈ s, g j)
      _ ≤ M * ((s.card : ℝ) * eps * M ^ s.card) + eps * M ^ s.card := by
        exact add_le_add
          (mul_le_mul (hf i hi1) hinner (norm_nonneg _) hM0)
          (mul_le_mul (hdiff i hi1) hgnorm (norm_nonneg _) heps)
      _ ≤ ((insert i s).card : ℝ) * eps * M ^ (insert i s).card := by
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_succ]
        have hstep : eps * M ^ s.card ≤ (eps * M ^ s.card) * M := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hM
            (mul_nonneg heps (pow_nonneg hM0 _))
        nlinarith


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.CoefficientSplit
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core

def productCoefficient {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*) [∀ i, Fintype (A i)]
    (val : ∀ i, A i → ℕ) (weight : ∀ i, A i → ℂ) (v : ℕ) : ℂ :=
  ∑ z : ∀ i, A i, if (∏ i, val i (z i)) = v then ∏ i, weight i (z i) else 0

theorem select_divisor_pair (v a b : ℕ) (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    (∑ pr ∈ v.divisorsAntidiagonal, if pr.1 = a ∧ pr.2 = b then w else 0) =
      if a * b = v then w else 0 := by
  have hiff (pr : ℕ × ℕ) : (pr.1 = a ∧ pr.2 = b) ↔ pr = (a, b) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  by_cases hp : a * b = v
  · have hv : v ≠ 0 := by rw [← hp]; exact (mul_pos ha hb).ne'
    have hmem : (a, b) ∈ v.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hp, hv⟩
    rw [ite_eq_left hmem, ite_eq_left hp]
  · have hmem : (a, b) ∉ v.divisorsAntidiagonal :=
      fun h => hp (Nat.mem_divisorsAntidiagonal.mp h).1
    rw [ite_eq_right hmem, ite_eq_right hp]

/-- Splitting labelled coordinates gives exact multiplicative convolution.
All factorial normalizations can be retained in either coefficient afterwards. -/
theorem product_coefficient_split {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*) [∀ i, Fintype (A i)]
    (val : ∀ i, A i → ℕ) (weight : ∀ i, A i → ℂ) (p : ι → Prop) [DecidablePred p]
    (hval : ∀ i a, 0 < val i a) (v : ℕ) :
    productCoefficient A val weight v =
      ∑ pr ∈ v.divisorsAntidiagonal,
        productCoefficient (fun i : {i // p i} => A i.val)
          (fun i => val i.val) (fun i => weight i.val) pr.1 *
        productCoefficient (fun i : {i // ¬p i} => A i.val)
          (fun i => val i.val) (fun i => weight i.val) pr.2 := by
  let e := Equiv.piEquivPiSubtypeProd p A
  have he_pos (zz : (∀ i : {i // p i}, A i.val) × (∀ i : {i // ¬p i}, A i.val))
      (i : {i // p i}) : e.symm zz i.val = zz.1 i :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply zz)) i
  have he_neg (zz : (∀ i : {i // p i}, A i.val) × (∀ i : {i // ¬p i}, A i.val))
      (i : {i // ¬p i}) : e.symm zz i.val = zz.2 i :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply zz)) i
  have hprod (z : ∀ i, A i) : (∏ i, val i (z i)) =
      (∏ i : {i // p i}, val i.val (z i.val)) * ∏ i : {i // ¬p i}, val i.val (z i.val) :=
    (Fintype.prod_subtype_mul_prod_subtype p (fun i => val i (z i))).symm
  have hweight (z : ∀ i, A i) : (∏ i, weight i (z i)) =
      (∏ i : {i // p i}, weight i.val (z i.val)) * ∏ i : {i // ¬p i}, weight i.val (z i.val) :=
    (Fintype.prod_subtype_mul_prod_subtype p (fun i => weight i (z i))).symm
  unfold productCoefficient
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  simp_rw [hprod, hweight]
  simp only [he_pos, he_neg]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr (by ext z; simp)
  intro z _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr (by ext z; simp)
  intro z' _
  have ha : 0 < ∏ i : {i // p i}, val i.val (z i) := Finset.prod_pos (fun i _ => hval _ _)
  have hb : 0 < ∏ i : {i // ¬p i}, val i.val (z' i) := Finset.prod_pos (fun i _ => hval _ _)
  have hselect := select_divisor_pair v _ _ ha hb
    ((∏ i : {i // p i}, weight i.val (z i)) * ∏ i : {i // ¬p i}, weight i.val (z' i))
  rw [← hselect]
  apply Finset.sum_congr rfl
  intro pr _
  have hrev1 : (pr.1 = ∏ i : {i // p i}, val i.val (z i)) ↔
      (∏ i : {i // p i}, val i.val (z i)) = pr.1 := eq_comm
  have hrev2 : (pr.2 = ∏ i : {i // ¬p i}, val i.val (z' i)) ↔
      (∏ i : {i // ¬p i}, val i.val (z' i)) = pr.2 := eq_comm
  by_cases h1 : (∏ i : {i // p i}, val i.val (z i)) = pr.1 <;>
    by_cases h2 : (∏ i : {i // ¬p i}, val i.val (z' i)) = pr.2 <;>
      simp only [hrev1, hrev2, h1, h2, true_and, false_and, and_false,
        ite_true, ite_false, zero_mul, mul_zero]


theorem product_coefficient_norm_count {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, Fintype (A i)] (val : ∀ i, A i → ℕ) (weight : ∀ i, A i → ℂ)
    (hw : ∀ i a, ‖weight i a‖ ≤ 1) (v : ℕ) :
    ‖productCoefficient A val weight v‖ ≤
      ((Finset.univ.filter (fun z : ∀ i, A i => (∏ i, val i (z i)) = v)).card : ℝ) := by
  unfold productCoefficient
  calc
    _ ≤ ∑ z : ∀ i, A i,
        ‖if (∏ i, val i (z i)) = v then ∏ i, weight i (z i) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ z : ∀ i, A i, if (∏ i, val i (z i)) = v then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro z _
      split_ifs
      · simpa using product_norm_bound Finset.univ (fun i => weight i (z i)) 1 (by norm_num)
          (fun i _ => hw i (z i))
      · simp
    _ = _ := by simp


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.MultiplicityTasks
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint

abbrev PureLists (D : BandData) (x : ℝ) (S : Finset (D.Slot x)) :=
  (s : S) → {p : ℕ // p ∈ D.band x s.val.1.val}

def pureListProduct (D : BandData) (x : ℝ) (S : Finset (D.Slot x))
    (z : PureLists D x S) : ℕ := ∏ s : S, (z s).val

/-- The same prime multiplicity/permutation argument needed for aQ also
bounds every partial pure-prime coefficient after a fixed allocation pattern.
The subset S carries labelled slots and may omit any number from each band.
This is §5, typeii-separated-coefficients, a_e and c_r. -/
def PureSlotMultiplicityTask : Prop :=
  ∀ D : BandData, D.Valid → ∀ᶠ x : ℝ in atTop,
    ∀ (S : Finset (D.Slot x)) (v : ℕ),
      ((Finset.univ.filter (fun z : PureLists D x S => pureListProduct D x S z = v)).card : ℝ) ≤
        (D.r₀.factorial : ℝ) ^ (D.last x + 1)

end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.Separated
section
noncomputable section
open scoped BigOperators ContDiff
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def dyad (U : ℝ) : Finset ℕ := Finset.Ico ⌈U⌉₊ ⌈2 * U⌉₊

def roughCore (x lo hi sigma : ℝ) (c : ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ pr ∈ t.divisorsAntidiagonal,
    if lo ≤ (pr.1 : ℝ) ∧ (pr.1 : ℝ) ≤ hi ∧ rough (W x) pr.1 then
      mellin pr.1 sigma * c pr.2 else 0

def hCoefficient (P : Geometry) (G : PrimeGroups) (x lo hi rho sigma : ℝ)
    (c : ℕ → ℂ) (h : ℕ) : ℂ :=
  mellin h rho * markWeight G P.q (fun _ => P.ell) h *
    roughCore x lo hi sigma c (groupFreePart G h)

def separatedSum (emin E U V : ℝ) (ae ah alpha beta : ℕ → ℂ) : ℂ :=
  ∑ e ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊, ∑ n ∈ dyad V, ae e * beta n *
    ∑ m ∈ dyad U,
      if 0 < e ∧ 1 < m * n ∧ 2 * e ∣ m * n - 1 then
        alpha m * ah ((m * n - 1) / (2 * e)) else 0

def offDiagonalSum (E U V : ℝ) (etae etan : ℝ → ℝ)
    (ah alpha : ℕ → ℂ) : ℂ :=
  ∑ e ∈ Finset.Icc 1 ⌊2 * E⌋₊, ∑ n ∈ Finset.Icc 1 ⌊4 * V⌋₊,
    (etae (e / E) * etan (n / V) : ℝ) *
      ∑ m ∈ dyad U, ∑ m' ∈ dyad U,
        if m ≠ m' ∧ 1 < m * n ∧ 1 < m' * n ∧
            2 * e ∣ m * n - 1 ∧ 2 * e ∣ m' * n - 1 then
          alpha m * ah ((m * n - 1) / (2 * e)) *
            star (alpha m' * ah ((m' * n - 1) / (2 * e)))
        else 0

/-- The post-Cauchy half of §5. K₀ is fixed data here. Exact signed determinant
reconstruction, character congruence, and Fourier separation in log m, log m',
log z turn this literal off-diagonal sum into ShiftEstimate correlations.
All cutoff derivative constants and powers are fixed before B. -/
def OffDiagonalShiftTask : Prop :=
  ClassicalInputs → ShiftEstimate →
  ∀ (P : Geometry) (A b C Cs K0 tau eta : ℝ) (bounds : ℕ → ℝ),
    0 < A → 0 < b → 0 < C → 0 < Cs → 0 < K0 →
    0 < tau → tau < eta → eta < 1 / 4 → eta < b / 4 →
    (∀ j, 0 ≤ bounds j) →
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (U V lo hi rho sigma : ℝ)
        (c alpha : ℕ → ℂ) (etae etan : ℝ → ℝ),
        Admissible P x G → x / 8 ≤ U * V → U * V ≤ 8 * x →
        x ^ b ≤ U → U ≤ x ^ (1 - b) → x ^ b ≤ V → V ≤ x ^ (1 - b) →
        x ^ tau ≤ lo → lo ≤ hi → hi ≤ x ^ eta →
        |rho| ≤ L x ^ C → |sigma| ≤ L x ^ C →
        (∀ n, ‖alpha n‖ ≤ L x ^ C ∧ ‖c n‖ ≤ L x ^ C) →
        (∀ n, alpha n ≠ 0 → rough (W x) n) →
        discrepancy x B (restricted U alpha) →
        ContDiff ℝ ∞ etae → ContDiff ℝ ∞ etan →
        Function.support etae ⊆ Set.Icc (L x ^ (-Cs) / 2) 2 →
        Function.support etan ⊆ Set.Icc (1 / 2) 4 →
        (∀ j y, ‖iteratedDeriv j etae y‖ ≤ bounds j * L x ^ (C * (j + 1)) ∧
          ‖iteratedDeriv j etan y‖ ≤ bounds j * L x ^ (C * (j + 1))) →
        ‖offDiagonalSum (U * L x ^ (-K0)) U V etae etan
          (hCoefficient P G x lo hi rho sigma c) alpha‖ ≤ K * x * L x ^ (-A)

end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.CoreBound
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem norm_mellin (n sigma : ℝ) : ‖mellin n sigma‖ = 1 := by
  unfold Erdos821.Blueprint.Analytic.mellin
  simp [Complex.norm_exp]

theorem card_divisors_antidiagonal (t : ℕ) : t.divisorsAntidiagonal.card = t.divisors.card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

theorem roughCore_norm_bound (x lo hi sigma M : ℝ) (c : ℕ → ℂ) (hM : 0 ≤ M)
    (hc : ∀ r, ‖c r‖ ≤ M) (t : ℕ) :
    ‖roughCore x lo hi sigma c t‖ ≤ (t.divisors.card : ℝ) * M := by
  unfold roughCore
  calc
    _ ≤ ∑ pr ∈ t.divisorsAntidiagonal,
        ‖if lo ≤ (pr.1 : ℝ) ∧ (pr.1 : ℝ) ≤ hi ∧ rough (W x) pr.1 then
          mellin pr.1 sigma * c pr.2 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _pr ∈ t.divisorsAntidiagonal, M := by
      apply Finset.sum_le_sum
      intro pr _
      split_ifs
      · simpa only [norm_mul, norm_mellin, one_mul] using hc pr.2
      · simpa only [norm_zero] using hM
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, card_divisors_antidiagonal]

theorem hCoefficient_norm_bound (P : Geometry) (G : PrimeGroups)
    (x lo hi rho sigma M R : ℝ) (c : ℕ → ℂ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hc : ∀ r, ‖c r‖ ≤ M)
    (hw : ∀ h, markWeight G P.q (fun _ => P.ell) h ≤ R)
    (h : ℕ) (hh : 0 < h) :
    ‖hCoefficient P G x lo hi rho sigma c h‖ ≤ R * M * (h.divisors.card : ℝ) := by
  have hmark0 := markWeight_nonneg G P.q P.damping.1.le (fun _ => P.ell) h
  have hcard : ((groupFreePart G h).divisors.card : ℝ) ≤ h.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hh.ne' (groupFreePart_dvd G h hh))
  simp only [hCoefficient, norm_mul, norm_mellin, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hmark0]
  calc
    _ ≤ R * (((groupFreePart G h).divisors.card : ℝ) * M) :=
      mul_le_mul (hw h) (roughCore_norm_bound x lo hi sigma M c hM hc _)
        (norm_nonneg _) hR
    _ ≤ R * M * (h.divisors.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hcard (mul_nonneg hR hM)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.PureCoefficients
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def pureCoefficient (D : BandData) (x : ℝ) (S : Finset (D.Slot x))
    (xi : S → ℝ) (v : ℕ) : ℂ :=
  productCoefficient (fun s : S => {p : ℕ // p ∈ D.band x s.val.1.val})
    (fun _ p => p.val) (fun s p => Erdos821.Blueprint.Analytic.mellin p.val (xi s)) v

theorem pure_coefficient_norm_count (D : BandData) (x : ℝ) (S : Finset (D.Slot x))
    (xi : S → ℝ) (v : ℕ) :
    ‖pureCoefficient D x S xi v‖ ≤
      ((Finset.univ.filter (fun z : PureLists D x S => pureListProduct D x S z = v)).card : ℝ) := by
  exact product_coefficient_norm_count
    (fun s : S => {p : ℕ // p ∈ D.band x s.val.1.val}) (fun _ p => p.val)
    (fun s p => Erdos821.Blueprint.Analytic.mellin p.val (xi s))
    (fun s p => (norm_mellin p.val (xi s)).le) v

/-- Every partial prime-slot coefficient has a fixed logarithmic bound,
uniform in its slot subset, product and all phase frequencies. -/
theorem pure_coefficients_polylog (hCount : PureSlotMultiplicityTask)
    (D : BandData) (hD : D.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (S : Finset (D.Slot x)) (xi : S → ℝ) (v : ℕ),
        ‖pureCoefficient D x S xi v‖ ≤ L x ^ C := by
  obtain ⟨Cf, hfact⟩ := band_factorial_bound D hD
  let C := max Cf 0 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hCount D hD, hfact, tendsto_L.eventually (eventually_ge_atTop 1)] with x hx hf hL
  intro S xi v
  have hC : Cf ≤ C := by dsimp [C]; linarith [le_max_left Cf 0]
  exact (pure_coefficient_norm_count D x S xi v).trans
    ((hx S v).trans (hf.trans (Real.rpow_le_rpow_of_exponent_le hL hC)))

theorem factorial_normalization_le_one (D : BandData) (x : ℝ) :
    0 ≤ ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ ∧
      ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ ≤ 1 := by
  have hbase : 1 ≤ (D.r₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D.r₀
  have hp : 1 ≤ (D.r₀.factorial : ℝ) ^ (D.last x + 1) := one_le_pow₀ hbase
  exact ⟨inv_nonneg.mpr (zero_le_one.trans hp), (inv_le_one₀ (zero_lt_one.trans_le hp)).mpr hp⟩

theorem normalized_pure_coefficient_bound (D : BandData) (x : ℝ) (S : Finset (D.Slot x))
    (xi : S → ℝ) (v : ℕ) :
    ‖(((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ : ℂ) * pureCoefficient D x S xi v‖ ≤
      ‖pureCoefficient D x S xi v‖ := by
  obtain ⟨hnonneg, hle⟩ := factorial_normalization_le_one D x
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg D.r₀.factorial : (0 : ℝ) ≤ D.r₀.factorial)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (norm_nonneg _)


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.HarmonicQBound
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem integer_interval_harmonic_le (lo hi : ℝ) (hlo : 0 < lo) (hhi : 1 ≤ hi)
    (P : ℕ → Prop) [DecidablePred P] :
    reciprocalMass ((Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter P) ≤ 1 + Real.log hi := by
  have hN : 1 ≤ ⌊hi⌋₊ := (Nat.one_le_floor_iff hi).mpr hhi
  have hsub : (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter P ⊆ Finset.Icc 1 ⌊hi⌋₊ := by
    intro v hv
    obtain ⟨hvlo, hvhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1
    have hp : (0 : ℝ) < v := hlo.trans_le (Nat.ceil_le.mp hvlo)
    have hv1 : 1 ≤ v := by exact_mod_cast hp
    exact Finset.mem_Icc.mpr ⟨hv1, hvhi⟩
  have hlog : Real.log (⌊hi⌋₊ : ℝ) ≤ Real.log hi :=
    Real.log_le_log (by exact_mod_cast (zero_lt_one.trans_le hN))
      (Nat.floor_le (zero_le_one.trans hhi))
  calc
    _ ≤ ∑ v ∈ Finset.Icc 1 ⌊hi⌋₊, (v : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => by positivity)
    _ ≤ 1 + Real.log (⌊hi⌋₊ : ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log ⌊hi⌋₊
    _ ≤ _ := add_le_add le_rfl hlog

theorem band_harmonic_uniform (hc : ClassicalInputs) (D : BandData) (hD : D.Valid) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ x : ℝ in atTop, ∀ j ≤ D.last x,
      reciprocalMass (D.band x j) ≤ M := by
  obtain ⟨K, hK⟩ := hc.mertens.1
  have hm : ∀ y : ℝ, 2 ≤ y → |reciprocalMass (primesUpTo y) - Real.log (Real.log y)| ≤ K := hK
  let M := max 1 (Real.log (2 * D.c₂ / D.c₁) + 2 * K)
  have hdata := hD
  obtain ⟨_, hc1, hc12, _, _, _, _, _, cmin, cmax, hcmin, hcmax, hevent⟩ := hdata
  refine ⟨M, le_max_left _ _, ?_⟩
  filter_upwards [hevent, tendsto_T.eventually (eventually_ge_atTop ((Real.log 4 / D.c₁) / cmin)),
    tendsto_L.eventually (eventually_gt_atTop 0)] with x hx hT hL
  intro j hj
  have hscale : Real.log 4 / D.c₁ ≤ D.scale x j := by
    have hbound : Real.log 4 / D.c₁ ≤ cmin * T x := by
      have h := (div_le_iff₀ hcmin).mp hT
      simpa only [mul_comm] using h
    exact (hbound.trans hx.2.1).trans (scale_antitone D hD x hL j (D.last x) hj)
  have hlarge : Real.log 4 ≤ D.c₁ * D.scale x j := by
    simpa only [mul_comm] using (div_le_iff₀ hc1).mp hscale
  have hpr (p : ℕ) (hp : p ∈ D.band x j) :
      p.Prime ∧ Real.exp (D.c₁ * D.scale x j) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (D.c₂ * D.scale x j) := by
    obtain ⟨hI, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    exact ⟨hprime, Nat.ceil_le.mp hlo, (Nat.le_floor_iff (Real.exp_pos _).le).mp hhi⟩
  exact (prime_harmonic_band K D.c₁ D.c₂ (D.scale x j) hm hc1 hc12
    (scale_pos D hD x hL j) hlarge (D.band x j) hpr).trans (le_max_right _ _)

theorem rough_band_harmonic_le (D : BandData) (hD : D.Valid) (x : ℝ) (hL : 1 ≤ L x) (j : ℕ) :
    reciprocalMass ((Finset.Icc ⌈Real.exp (D.c₁ * D.scale x j)⌉₊
      ⌊Real.exp (D.c₂ * D.scale x j)⌋₊).filter (rough (W x))) ≤ 2 * L x := by
  have hc2 : 0 < D.c₂ := hD.2.1.trans hD.2.2.1
  have hs : 0 < D.scale x j := scale_pos D hD x (zero_lt_one.trans_le hL) j
  have hhi : 1 ≤ Real.exp (D.c₂ * D.scale x j) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_pos hc2 hs).le
  have hpow : 1 ≤ D.ratio ^ j := one_le_pow₀ hD.2.2.2.2.1.le
  have hsize : D.c₂ * D.scale x j ≤ L x / 4 := by
    have hc := hD.2.2.2.2.2.1
    have hnum0 : 0 ≤ D.c₂ * D.s' := mul_nonneg hc2.le hD.2.2.2.1.le
    have hdiv : D.c₂ * D.s' / D.ratio ^ j ≤ D.c₂ * D.s' :=
      (div_le_self hnum0 hpow)
    have h := mul_le_mul_of_nonneg_right (hdiv.trans hc.le) (zero_le_one.trans hL)
    convert h using 1
    · unfold BandData.scale; ring
    · ring
  have h := integer_interval_harmonic_le (Real.exp (D.c₁ * D.scale x j))
    (Real.exp (D.c₂ * D.scale x j)) (Real.exp_pos _) hhi (rough (W x))
  rw [Real.log_exp] at h
  linarith


/-- The harmonic cost of all labelled slots is polynomial in L, uniformly
in the exceptional band. At most one slot contributes the extra O(L). -/
theorem harmonicQ_polylog (hc : ClassicalInputs) (D : BandData) (hD : D.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ,
      D.harmonicQ x jstar ≤ L x ^ C := by
  obtain ⟨M, hM, hband⟩ := band_harmonic_uniform hc D hD
  obtain ⟨Cb, hCb, hcount⟩ := band_count_bound D hD
  let Cf := Cb * D.r₀ * Real.log M
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  refine ⟨Cf + 2, by dsimp [Cf]; positivity, ?_⟩
  filter_upwards [hband, hcount, tendsto_L.eventually (eventually_ge_atTop 2)] with x hx hb hL
  intro jstar
  let ms : D.Slot x → ℝ := fun s => reciprocalMass (D.slotValues x jstar s)
  let ex : D.Slot x → Prop := fun s => s.1.val = jstar ∧ s.2.val = 0
  have hslot (s : D.Slot x) : ms s ≤ M * (if ex s then 2 * L x else 1) := by
    by_cases he : ex s
    · have hmass := rough_band_harmonic_le D hD x (by linarith) s.1.val
      change s.1.val = jstar ∧ s.2.val = 0 at he
      have hbound := hmass.trans (by
        have h := mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ 2 * L x)
        simpa only [one_mul] using h)
      simpa only [ms, BandData.slotValues, ex, he, true_and, ite_true] using hbound
    · have hmass := hx s.1.val (Nat.le_of_lt_succ s.1.isLt)
      change ¬(s.1.val = jstar ∧ s.2.val = 0) at he
      simpa only [ms, BandData.slotValues, ex, he, ite_false, mul_one] using hmass
  have hm0 (s : D.Slot x) : 0 ≤ ms s := Finset.sum_nonneg (fun v _ => by positivity)
  have hbranches : (Finset.univ.filter ex).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
    apply Prod.ext <;> apply Fin.ext
    · exact ha1.trans hb1.symm
    · exact ha2.trans hb2.symm
  have hproduct : (∏ s, ms s) ≤ M ^ Fintype.card (D.Slot x) * (2 * L x) := by
    calc
      _ ≤ ∏ s : D.Slot x, M * (if ex s then 2 * L x else 1) :=
        Finset.prod_le_prod₀ (fun s _ => hm0 s) (fun s _ => hslot s)
      _ = M ^ Fintype.card (D.Slot x) * (2 * L x) ^ (Finset.univ.filter ex).card := by
        rw [Finset.prod_mul_distrib]
        rw [Finset.prod_ite (s := Finset.univ) (p := ex)
          (fun _ : D.Slot x => 2 * L x) (fun _ => 1)]
        simp only [Finset.prod_const, Finset.card_univ, one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 2 * L x) hbranches)
        (pow_nonneg (zero_le_one.trans hM) _)
  have hslots : ((Fintype.card (D.Slot x) : ℕ) : ℝ) ≤ (Cb * D.r₀) * T x := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have h := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg D.r₀ : (0 : ℝ) ≤ D.r₀)
    simpa [Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using h
  have hcost := polylog_of_loglog_count x (Cb * D.r₀) M _ (by linarith) hM hslots
  obtain ⟨hmu0, hmu⟩ := factorial_normalization_le_one D x
  have hms0 : 0 ≤ ∏ s, ms s := Finset.prod_nonneg (fun s _ => hm0 s)
  change ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ * (∏ s, ms s) ≤ _
  calc
    _ ≤ ∏ s, ms s := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmu hms0
    _ ≤ M ^ Fintype.card (D.Slot x) * (2 * L x) := hproduct
    _ ≤ L x ^ Cf * (2 * L x) := mul_le_mul_of_nonneg_right hcost (by linarith)
    _ ≤ L x ^ Cf * (L x) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left (by nlinarith : 2 * L x ≤ L x ^ 2) (Real.rpow_nonneg (by linarith) _)
    _ = L x ^ (Cf + 2) := by rw [Real.rpow_add (by linarith : 0 < L x), Real.rpow_two]


end Erdos821.S56Core

end
end

-- Source module Erdos821.P7.FreeSlotMass
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem zero_slotValues_eq_band (C : CandidateData) (δ : ℝ) (hC : C.Geometry δ)
    (x : ℝ) (jstar : ℕ) (hj : C.j₀ ≤ jstar) (s : C.bands.Slot x)
    (hs : s.1.val = 0) : C.bands.slotValues x jstar s = C.bands.band x 0 := by
  have hprefix := hC.2.2.2.2.2.2.2.1
  have hjpos : 0 < jstar := by omega
  have he : ¬(s.1.val = jstar ∧ s.2.val = 0) := by omega
  unfold BandData.slotValues
  rw [ite_eq_right he, hs]

/-- A fixed positive lower and upper mass for every band-zero slot. Since
the exceptional band is beyond the prefix, every such slot is pure. -/
theorem free_slot_harmonic_bounds (hc : ClassicalInputs) (C : CandidateData)
    (δ : ℝ) (hC : C.Geometry δ) :
    ∃ k M : ℝ, 0 < k ∧ 1 ≤ M ∧ ∀ᶠ x : ℝ in atTop,
      ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ s : C.bands.Slot x, s.1.val = 0 →
        k ≤ slotHarmonic C.bands x jstar s ∧ slotHarmonic C.bands x jstar s ≤ M := by
  obtain ⟨Y, hY⟩ := Erdos821.P7Band.grp_mass_eventually
  obtain ⟨M, hM, hu⟩ := Erdos821.S56Core.band_harmonic_uniform hc C.bands hC.1
  have hc1 : C.bands.c₁ = 1 := hC.2.1
  have hc2 : C.bands.c₂ = 6 / 5 := hC.2.2.1
  have hs : 0 < C.bands.s' := hC.1.2.2.2.1
  refine ⟨Real.log (6 / 5) / 2, M, by
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num), hM, ?_⟩
  filter_upwards [hu, Erdos821.S56Core.tendsto_L.eventually
    (eventually_ge_atTop (max 1 (Y / C.bands.s')))] with x hupper hL
  have hL1 : 1 ≤ L x := (le_max_left _ _).trans hL
  have hscale : 0 < C.bands.scale x 0 := by
    simpa only [BandData.scale, pow_zero, div_one] using
      mul_pos hs (zero_lt_one.trans_le hL1)
  have hYscale : Y ≤ C.bands.scale x 0 := by
    have h := (div_le_iff₀ hs).mp ((le_max_right _ _).trans hL)
    simpa only [BandData.scale, pow_zero, div_one, mul_comm] using h
  have hYexp : Y ≤ Real.exp (3 / 2 * (2 / 3 * C.bands.scale x 0)) := by
    have heq : (3 / 2 : ℝ) * (2 / 3 * C.bands.scale x 0) = C.bands.scale x 0 := by ring
    rw [heq]
    linarith [Real.add_one_le_exp (C.bands.scale x 0)]
  have hlower := (hY (2 / 3 * C.bands.scale x 0) (by positivity) hYexp).1
  have hsub : Erdos821.P7Band.grp (2 / 3 * C.bands.scale x 0) ⊆
      C.bands.band x 0 := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := Erdos821.P7Band.mem_grp.mp hp
    have hlo' : Real.exp (C.bands.scale x 0) ≤ (p : ℝ) := by
      have heq : (3 / 2 : ℝ) * (2 / 3 * C.bands.scale x 0) = C.bands.scale x 0 := by ring
      rw [heq] at hlo
      exact hlo.le
    have hhi' : (p : ℝ) ≤ Real.exp (6 / 5 * C.bands.scale x 0) := by
      have heq : (9 / 5 : ℝ) * (2 / 3 * C.bands.scale x 0) =
          6 / 5 * C.bands.scale x 0 := by ring
      rwa [heq] at hhi
    simp only [BandData.band, hc1, hc2, one_mul, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.ceil_le.mpr hlo', (Nat.le_floor_iff (Real.exp_pos _).le).mpr hhi'⟩, hpp⟩
  intro jstar hj s hs0
  rw [slotHarmonic, zero_slotValues_eq_band C δ hC x jstar hj s hs0]
  constructor
  · have he : Real.log (6 / 5) / 2 ≤
        ∑ p ∈ Erdos821.P7Band.grp (2 / 3 * C.bands.scale x 0), (p : ℝ)⁻¹ := by
      simpa only [one_div] using hlower
    exact he.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity))
  · exact hupper 0 (Nat.zero_le _)

theorem slotValue_nonempty_of_harmonic_pos (D : BandData) (x : ℝ) (jstar : ℕ)
    (s : D.Slot x) (hp : 0 < slotHarmonic D x jstar s) :
    Nonempty (D.SlotValue x jstar s) := by
  have hne : D.slotValues x jstar s ≠ ∅ := by
    intro he
    simp only [slotHarmonic, he, Finset.sum_empty, lt_self_iff_false] at hp
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact ⟨⟨v, hv⟩⟩

/-- Transport the prefix fraction to the complementary coordinates by
cancelling their common positive free-slot mass. -/
theorem prefix_fraction_rest (C : CandidateData) (epsilon c x : ℝ) (jstar : ℕ)
    (s : C.bands.Slot x) (hslot : 0 < slotHarmonic C.bands x jstar s)
    (hfull : c * (∑ z : C.bands.Lists x jstar, (C.bands.listProduct z : ℝ)⁻¹) ≤
      ∑ z : C.bands.Lists x jstar, if prefixMidpointEvent C epsilon s z then
        (C.bands.listProduct z : ℝ)⁻¹ else 0) :
    c * restHarmonic C.bands x jstar s ≤
      ∑ z : RestLists C.bands x jstar s,
        if restPrefixEvent C epsilon s z then (restProduct C.bands z : ℝ)⁻¹ else 0 := by
  have ht := harmonic_test_split C.bands x jstar s (fun _ => 1)
  simp only [mul_one, ← Finset.sum_mul, ← slotHarmonic_eq_subtype_sum] at ht
  change (∑ z : C.bands.Lists x jstar, (C.bands.listProduct z : ℝ)⁻¹) =
    restHarmonic C.bands x jstar s * slotHarmonic C.bands x jstar s at ht
  rw [ht, prefix_harmonic_free_split] at hfull
  exact (mul_le_mul_iff_right₀ hslot).mp
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hfull)

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.PrimeWindowTask
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint

/-- The free Q₀ prime must hit a fixed multiplicative window. This is the
PNT input to the upper and lower local candidate mass comparisons.

Proof outline: specialize `PrimeProgressions` to `A=3`, `C=1`, modulus
`r=1`, residue `0`. For the lower count use primes in `(a*y,b*y]`, a
subset of the displayed closed interval. The difference of the two
logarithmic integrals is at least `(b-a)*y/log(b*y)` once `a*y >= 2`;
the logarithmic errors are eventually less than half this main term.
Divide that count by `b*y` for a lower reciprocal mass. For the upper
mass divide the total prime count up to `b*y` by `a*y`, using PNT and
an upper bound for `li`. Fixed endpoint logarithms are comparable to
`log y`. No prime groups, candidate weights, or smooth cutoffs enter
this task. Its constants and threshold may depend on `a,b`. -/
def PrimeWindowHarmonicTask : Prop :=
  ClassicalInputs → ∀ a b : ℝ, 0 < a → a < b →
    ∃ cmin cmax : ℝ, 0 < cmin ∧ 0 < cmax ∧ ∀ᶠ y : ℝ in atTop,
      cmin / Real.log y ≤
        (∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) ∧
      (∑ p ∈ (Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) ≤
        cmax / Real.log y

end Erdos821.P7Core

end
end

-- Source module Erdos821.S56.NextBand
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def nextBandSlot (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar)
    (hnext : (processedSlot D x jstar i).1.val < D.last x)
    (k : Fin (D.r₀ - 1)) : D.Slot x :=
  (⟨(processedSlot D x jstar i).1.val + 1, by omega⟩, ⟨k.val + 1, by omega⟩)

def nextBandPosition (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar)
    (hnext : (processedSlot D x jstar i).1.val < D.last x)
    (k : Fin (D.r₀ - 1)) : ProcessedIndex D x jstar := by
  let q := (decodeSlot D x).symm (nextBandSlot D x jstar i hnext k)
  have hq : q ∈ pureIndices D x jstar := by
    simp only [pureIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [q, nextBandSlot]
  exact ((pureIndices D x jstar).orderIsoOfFin rfl).symm ⟨q, hq⟩

theorem processed_nextBandPosition (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar)
    (hnext : (processedSlot D x jstar i).1.val < D.last x)
    (k : Fin (D.r₀ - 1)) :
    processedSlot D x jstar (nextBandPosition D x jstar i hnext k) =
      nextBandSlot D x jstar i hnext k := by
  simp [processedSlot, nextBandPosition]

theorem nextBandPosition_injective (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar)
    (hnext : (processedSlot D x jstar i).1.val < D.last x) :
    Function.Injective (nextBandPosition D x jstar i hnext) := by
  intro k k' h
  have hs := congrArg (processedSlot D x jstar) h
  rw [processed_nextBandPosition, processed_nextBandPosition] at hs
  have hv := congrArg (fun s : D.Slot x => s.2.val) hs
  apply Fin.ext
  dsimp [nextBandSlot] at hv
  omega

theorem processed_encoding (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar) :
    (((pureIndices D x jstar).orderIsoOfFin rfl i).val).val =
      (processedSlot D x jstar i).2.val + D.r₀ * (processedSlot D x jstar i).1.val := by
  have h := congrArg Fin.val ((decodeSlot D x).symm_apply_apply
    (((pureIndices D x jstar).orderIsoOfFin rfl i).val))
  exact h.symm

theorem nextBandPosition_gt (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar)
    (hnext : (processedSlot D x jstar i).1.val < D.last x)
    (k : Fin (D.r₀ - 1)) : i < nextBandPosition D x jstar i hnext k := by
  apply ((pureIndices D x jstar).orderIsoOfFin rfl).lt_iff_lt.mp
  change (((pureIndices D x jstar).orderIsoOfFin rfl i).val).val <
    (((pureIndices D x jstar).orderIsoOfFin rfl
      (nextBandPosition D x jstar i hnext k)).val).val
  rw [processed_encoding, processed_encoding, processed_nextBandPosition]
  have hi := (processedSlot D x jstar i).2.isLt
  dsimp [nextBandSlot]
  simp only [Nat.mul_add, Nat.mul_one]
  omega

theorem next_band_log_sum (D : BandData) (hD : D.Valid) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (hL : 0 < L x) (i : ProcessedIndex D x jstar)
    (hnext : (processedSlot D x jstar i).1.val < D.last x) :
    ((D.r₀ : ℝ) - 1) * D.c₁ * D.scale x ((processedSlot D x jstar i).1.val + 1) ≤
      ∑ t ∈ Finset.univ.filter (fun t : ProcessedIndex D x jstar => i.val < t.val),
        processedLog D z t := by
  let f := nextBandPosition D x jstar i hnext
  let s := Finset.univ.image f
  have hsub : s ⊆ Finset.univ.filter (fun t : ProcessedIndex D x jstar => i.val < t.val) := by
    intro t ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, nextBandPosition_gt D x jstar i hnext k⟩
  have hr : ((D.r₀ - 1 : ℕ) : ℝ) = (D.r₀ : ℝ) - 1 :=
    by simpa only [Nat.cast_one] using (Nat.cast_sub hD.1 : ((D.r₀ - 1 : ℕ) : ℝ) = _)
  calc
    _ = ∑ _k : Fin (D.r₀ - 1),
        D.c₁ * D.scale x ((processedSlot D x jstar i).1.val + 1) := by simp [hr]; ring
    _ ≤ ∑ k : Fin (D.r₀ - 1), processedLog D z (f k) := by
      apply Finset.sum_le_sum
      intro k _
      have h := (processed_log_bounds D z (f k)).1
      simpa [f, processedScale, processed_nextBandPosition, nextBandSlot] using h
    _ = ∑ t ∈ s, processedLog D z t := by
      rw [Finset.sum_image]
      exact fun a _ b _ h => nextBandPosition_injective D x jstar i hnext h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun t _ _ => (processed_log_pos D hD z hL t).1.le)


theorem scale_succ (D : BandData) (x : ℝ) (j : ℕ) :
    D.scale x (j + 1) = D.scale x j / D.ratio := by
  simp only [BandData.scale, pow_succ, div_div]

/-- After a possible skip, the next band has r₀−1 nonexceptional slots.
In the last band the terminal allowance supplies the required room. -/
theorem processed_room (D : BandData) (hD : D.Valid) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (hL : 0 < L x) (i : ProcessedIndex D x jstar) :
    processedLog D z i + processedScale D x jstar i ≤
      (∑ t ∈ Finset.univ.filter (fun t : ProcessedIndex D x jstar => i.val < t.val),
        processedLog D z t) + (D.c₂ + 1) * D.scale x (D.last x) := by
  have htpos : 0 ≤ (D.c₂ + 1) * D.scale x (D.last x) := by
    have hc2 : 0 < D.c₂ := hD.2.1.trans hD.2.2.1
    exact mul_nonneg (by linarith) (scale_pos D hD x hL _).le
  have hupper := (processed_log_bounds D z i).2
  have hi := (processedSlot D x jstar i).1.isLt
  by_cases hnext : (processedSlot D x jstar i).1.val < D.last x
  · have hsum := next_band_log_sum D hD z hL i hnext
    have hdata := hD
    obtain ⟨_, _, _, _, _, _, hroom, _⟩ := hdata
    have hroommul := mul_le_mul_of_nonneg_right hroom
      (scale_pos D hD x hL (processedSlot D x jstar i).1.val).le
    have hnextscale := scale_succ D x (processedSlot D x jstar i).1.val
    have hroom' : (D.c₂ + 1) * processedScale D x jstar i ≤
        ((D.r₀ : ℝ) - 1) * D.c₁ *
          D.scale x ((processedSlot D x jstar i).1.val + 1) := by
      rw [hnextscale]
      convert hroommul using 1 <;> simp only [processedScale, div_eq_mul_inv] <;> ring
    linarith
  · have hlast : (processedSlot D x jstar i).1.val = D.last x := by omega
    have hsum0 : 0 ≤ ∑ t ∈ Finset.univ.filter
        (fun t : ProcessedIndex D x jstar => i.val < t.val), processedLog D z t :=
      Finset.sum_nonneg (fun t _ => (processed_log_pos D hD z hL t).1.le)
    have heq : processedScale D x jstar i = D.scale x (D.last x) := by
      simp only [processedScale, hlast]
    rw [heq] at hupper ⊢
    linarith


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.FixedFourier
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators FourierTransform SchwartzMap ContDiff

namespace Erdos821.S56Core
open Erdos821.Blueprint.Analytic

/-- A fixed compact smooth function has one Fourier coefficient function
with finite mass and every polynomial moment. These constants are fixed
before the number of slots, so multiplying O(T) transitions costs L^O(1). -/
theorem fixed_fourier (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ a : ℝ → ℂ, Integrable a ∧
      (∀ n : ℕ, Integrable (fun xi => ‖xi‖ ^ n * ‖a xi‖)) ∧
      ∀ t, f t = ∫ xi, a xi * e (xi * t) := by
  let phi : 𝓢(ℝ, ℂ) := hc.toSchwartzMap (hf.of_le (by simp))
  let a : 𝓢(ℝ, ℂ) := 𝓕 phi
  refine ⟨a, a.integrable, fun n => a.integrable_pow_mul volume n, ?_⟩
  intro t
  have hinv : (𝓕⁻ (𝓕 phi : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = phi :=
    FourierTransform.fourierInv_fourier_eq phi
  have heval := congrArg (fun g : 𝓢(ℝ, ℂ) => g t) hinv
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul] at heval
  change phi t = _
  rw [← heval]
  apply integral_congr_ae
  filter_upwards with xi
  simp [a, e, real_inner_comm, mul_comm, mul_left_comm, mul_assoc]

/-- Moment domination makes every transition's Fourier truncation error
arbitrarily small without changing the fixed coefficient mass. -/
theorem fourier_tail_le_moment (a : ℝ → ℂ) (ha : Integrable a)
    (n : ℕ) (hm : Integrable (fun xi => ‖xi‖ ^ n * ‖a xi‖))
    (R : ℝ) (hR : 0 < R) :
    (∫ xi in {xi : ℝ | R < ‖xi‖}, ‖a xi‖) ≤
      (R ^ n)⁻¹ * ∫ xi, ‖xi‖ ^ n * ‖a xi‖ := by
  let s : Set ℝ := {xi : ℝ | R < ‖xi‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_norm.measurable
  have hpoint : (fun xi => ‖a xi‖) ≤ᵐ[volume.restrict s]
      fun xi => (R ^ n)⁻¹ * (‖xi‖ ^ n * ‖a xi‖) := by
    filter_upwards [ae_restrict_mem hs] with xi hxi
    have hp := pow_le_pow_left₀ hR.le hxi.le n
    have hmul := mul_le_mul_of_nonneg_right hp (norm_nonneg (a xi))
    have hdiv : ‖a xi‖ ≤ (‖xi‖ ^ n * ‖a xi‖) / R ^ n :=
      (le_div_iff₀ (pow_pos hR n)).mpr (by simpa [mul_comm] using hmul)
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  calc
    _ ≤ ∫ xi in s, (R ^ n)⁻¹ * (‖xi‖ ^ n * ‖a xi‖) :=
      integral_mono_ae ha.norm.restrict (hm.const_mul _).restrict hpoint
    _ ≤ ∫ xi, (R ^ n)⁻¹ * (‖xi‖ ^ n * ‖a xi‖) := by
      apply setIntegral_le_integral (hm.const_mul _)
      filter_upwards with xi
      positivity
    _ = _ := integral_const_mul _ _


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.Definitions
section
/-! Concrete, proof-safe definitions for §§5–6. No planning theorem is imported. -/

noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory

namespace Erdos821.S56

attribute [local instance] Classical.propDecidable

def L (x : ℝ) : ℝ := Real.log x

def T (x : ℝ) : ℝ := Real.log (L x)

def W (x : ℝ) : ℝ := Real.exp (Real.sqrt (L x))

def N (u : ℕ) : ℕ := 2 * u + 1

def Rough (y : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → y < (p : ℝ)

def Smooth (y : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y

def τ (n : ℕ) : ℝ := n.divisors.card

def ω (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter (· ∣ n)).card

def natCell (a b : ℝ) : Finset ℕ :=
  (Finset.range (⌊b⌋₊ + 1)).filter fun n => a < (n : ℝ) ∧ (n : ℝ) ≤ b

def dyad (U : ℝ) : Finset ℕ :=
  (Finset.range (⌊2 * U⌋₊ + 1)).filter fun n => U ≤ (n : ℝ) ∧ (n : ℝ) < 2 * U

def primesLE (y : ℝ) : Finset ℕ := (natCell 0 y).filter Nat.Prime

def V (y : ℝ) : ℝ := ∏ p ∈ primesLE y, (1 - 1 / (p : ℝ))

def V₁ (y : ℝ) : ℝ := ∏ p ∈ (primesLE y).filter (3 ≤ ·), (1 - 1 / ((p : ℝ) - 1))

def singularSeries : ℝ :=
  2 * ∏' p : ℕ, if p.Prime ∧ 3 ≤ p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def Li (y : ℝ) : ℝ := ∫ t in 2..y, 1 / Real.log t

def twist (t : ℝ) (n : ℕ) : ℂ := Complex.exp (Complex.I * (t * Real.log n : ℝ))

def indicator (P : ℕ → Prop) (m : ℕ) : ℝ := if P m then 1 else 0

def harmonic (f : ℕ → ℝ) : ℝ := ∑' n : ℕ, f n / (n : ℝ)

def restricted (a : ℕ → ℂ) (K : Finset ℕ) (n : ℕ) : ℂ := if n ∈ K then a n else 0

def Discrepancy (x B : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ r : ℕ, 0 < r → (r : ℝ) ≤ (L x) ^ B →
    ∀ χ : DirichletCharacter ℂ r, ∀ t : ℝ, |t| ≤ (L x) ^ B →
    ∀ a₀ b₀ : ℝ, 1 ≤ a₀ → a₀ ≤ b₀ → b₀ ≤ x ^ (2 : ℕ) →
      ‖∑ m ∈ Finset.Icc ⌈a₀⌉₊ ⌊b₀⌋₊, a m * χ (m : ZMod r) * twist t m / (m : ℂ)‖
        ≤ (L x) ^ (-B)

/- §1 inputs actually used by §§5–6. -/

def primitiveMean (r : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  if hr : 0 < r then
    letI : NeZero r := ⟨hr.ne'⟩
    (r : ℝ) / (r.totient : ℝ) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖∑ n ∈ s, a n * χ (n : ZMod r)‖ ^ (2 : ℕ)
  else 0

def factorConvolution (b : ℕ) (a : Fin b → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ f : Fin b → Fin (n + 1),
    if (∀ i, 0 < (f i).val) ∧ ∏ i, (f i).val = n then ∏ i, a i (f i).val else 0

def fourierPhase {b : ℕ} (ξ t : Fin b → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, ξ i * t i) : ℝ))

def fourierHat {b : ℕ} (F : (Fin b → ℝ) → ℂ) (ξ : Fin b → ℝ) : ℂ :=
  ∫ t, F t * fourierPhase (fun i => -ξ i) t

structure SieveProblem (Ω : Type*) where
  objects : Finset Ω
  weight : Ω → ℝ
  primes : Finset ℕ
  bad : ℕ → Ω → Prop
  base : ℝ
  density : ℕ → ℝ

def sieveMass {Ω : Type*} (S : SieveProblem Ω) : ℝ :=
  ∑ o ∈ S.objects.filter (fun o => ∀ p ∈ S.primes, ¬S.bad p o), S.weight o

def sieveRemainder {Ω : Type*} (S : SieveProblem Ω) (d : ℕ) : ℝ :=
  (∑ o ∈ S.objects.filter (fun o => ∀ p ∈ d.primeFactors, S.bad p o), S.weight o) -
    S.base * ∏ p ∈ d.primeFactors, S.density p

def sieveProduct {Ω : Type*} (S : SieveProblem Ω) : ℝ := ∏ p ∈ S.primes, (1 - S.density p)

def SieveHypotheses {Ω : Type*} (S : SieveProblem Ω) (z η C : ℝ) : Prop :=
  1 < z ∧ 0 < η ∧ 0 ≤ C ∧ 0 ≤ S.base ∧ (∀ o ∈ S.objects, 0 ≤ S.weight o) ∧
  (∀ p ∈ S.primes, p.Prime ∧ (p : ℝ) ≤ z ∧ 0 ≤ S.density p ∧ S.density p ≤ 1 - η) ∧
  ∀ w : ℝ, 1 < w → (∑ p ∈ S.primes.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w ^ (2 : ℕ)),
    S.density p) ≤ C

def sieveErrors {Ω : Type*} (S : SieveProblem Ω) (D : ℝ) : ℝ :=
  ∑ d ∈ (natCell 0 D).filter (fun d => Squarefree d ∧ d.primeFactors ⊆ S.primes),
    |sieveRemainder S d|

def evalSieveCoeff {Ω : Type*} (S : SieveProblem Ω) (coeff : Finset ℕ → ℝ) (o : Ω) : ℝ :=
  ∑ A ∈ S.primes.powerset, coeff A * if ∀ p ∈ A, S.bad p o then 1 else 0

def sievePolynomial (z : ℝ) (h : ℕ) (coeff : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ (natCell 0 (z ^ (4 * h + 2))).filter (· ∣ n), coeff d

structure Geometry where
  q : ℝ
  ell : ℕ
  r₀ : ℕ
  jExceptional : ℕ
  slotExceptional : ℕ
  c₁ : ℝ
  c₂ : ℝ
  s' : ℝ
  ratio : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  vMinus : ℝ
  vPlus : ℝ
  cMinus : ℝ
  cPlus : ℝ
  groupMinus : ℝ
  groupPlus : ℝ
  jMax : ℝ → ℕ
  groups : ℝ → Finset ℕ
  P : ℝ → ℕ → Finset ℕ
  big : ℝ → ℕ → Bool

def bandScale (G : Geometry) (x : ℝ) (j : ℕ) : ℝ := G.s' * L x * G.ratio ^ (-(j : ℝ))

def Q (G : Geometry) (x : ℝ) (j : ℕ) : Finset ℕ :=
  (primesLE (Real.exp (G.c₂ * bandScale G x j))).filter fun p =>
    G.c₁ * bandScale G x j ≤ Real.log p

def groupMass (G : Geometry) (x : ℝ) (g : ℕ) : ℝ :=
  ∑ p ∈ G.P x g, 1 / (p : ℝ)

def allP (G : Geometry) (x : ℝ) : Finset ℕ := (G.groups x).biUnion (G.P x)

def groupPart (G : Geometry) (x : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ allP G x, p ^ n.factorization p

def outsidePart (G : Geometry) (x : ℝ) (n : ℕ) : ℕ := n / groupPart G x n

def markedWeight (G : Geometry) (x : ℝ) (n : ℕ) : ℝ :=
  ∏ g ∈ G.groups x,
    G.q ^ ((ω (G.P x g) n : ℝ) - (G.ell : ℝ)) *
      ((ω (G.P x g) n).descFactorial G.ell : ℝ) / groupMass G x g ^ G.ell

abbrev Slots (G : Geometry) (x : ℝ) := Fin (G.jMax x + 1) × Fin G.r₀

def exceptional (G : Geometry) {x : ℝ} (i : Slots G x) : Prop :=
  i.1.val = G.jExceptional ∧ i.2.val = G.slotExceptional

def admissibleSlot (G : Geometry) (x : ℝ) (i : Slots G x) (n : ℕ) : Prop :=
  if exceptional G i then
    Real.exp (G.c₁ * bandScale G x i.1) ≤ (n : ℝ) ∧
    (n : ℝ) ≤ Real.exp (G.c₂ * bandScale G x i.1) ∧ Rough (W x) n
  else n ∈ Q G x i.1

def slotLists (G : Geometry) (x : ℝ) (n : ℕ) : Finset (Slots G x → Fin (n + 1)) :=
  Finset.univ.filter fun f =>
    (∀ i, admissibleSlot G x i (f i).val) ∧ ∏ i, (f i).val = n

def aQ (G : Geometry) (x : ℝ) (n : ℕ) : ℝ :=
  (slotLists G x n).card / ((G.r₀.factorial : ℝ) ^ (G.jMax x + 1))

def candidate (G : Geometry) (x : ℝ) (u : ℕ) : ℝ :=
  aQ G x (outsidePart G x u) * markedWeight G x u

def X_A (G : Geometry) (Ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ u ∈ natCell 0 (2 * x), candidate G x u * Ψ ((u : ℝ) / x)

def H_Q (G : Geometry) (x : ℝ) : ℝ := harmonic (aQ G x)

def H_P (G : Geometry) (x : ℝ) : ℝ :=
  harmonic fun r => if 0 < r ∧ outsidePart G x r = 1 then markedWeight G x r else 0

def ValidGeometry (G : Geometry) : Prop :=
  0 < G.q ∧ G.q < 1 ∧ 1 ≤ G.ell ∧ 1 ≤ G.r₀ ∧ G.slotExceptional < G.r₀ ∧
  0 < G.c₁ ∧ G.c₁ < G.c₂ ∧ 0 < G.s' ∧ 1 < G.ratio ∧ G.c₂ * G.s' < 1 / 4 ∧
  0 < G.a ∧ G.a < G.b ∧ G.b < G.c ∧ G.c < G.d ∧ G.d < 0.47 ∧
  0 < G.vMinus ∧ G.vMinus ≤ G.vPlus ∧ 0 < G.cMinus ∧ G.cMinus ≤ G.cPlus ∧
  0 < G.groupMinus ∧ G.groupMinus ≤ G.groupPlus ∧
  ((G.r₀ : ℝ) - 1) * G.c₁ / G.ratio ≥ G.c₂ + 1 ∧
  ∀ᶠ x : ℝ in atTop,
    G.jExceptional ≤ G.jMax x ∧
    G.cMinus * T x ≤ bandScale G x (G.jMax x) ∧
    bandScale G x (G.jMax x) ≤ G.cPlus * T x ∧
    (∀ g ∈ G.groups x, G.vMinus ≤ groupMass G x g ∧ groupMass G x g ≤ G.vPlus) ∧
    (∀ g ∈ G.groups x, ∀ p ∈ G.P x g, p.Prime ∧
      (if G.big x g then (L x) ^ G.c ≤ Real.log p ∧ Real.log p ≤ (L x) ^ G.d
       else (L x) ^ G.a ≤ Real.log p ∧ Real.log p ≤ (L x) ^ G.b)) ∧
    (∀ g ∈ G.groups x, G.big x g = true → ∃ A B : ℝ,
      1 < A ∧ A < B ∧ G.P x g = (natCell A B).filter Nat.Prime) ∧
    (∀ g ∈ G.groups x, ∀ h ∈ G.groups x, g ≠ h → Disjoint (G.P x g) (G.P x h)) ∧
    (∀ j ≤ G.jMax x, Disjoint (Q G x j) (allP G x)) ∧
    (∀ j ≤ G.jMax x, ∀ k ≤ G.jMax x, j ≠ k → Disjoint (Q G x j) (Q G x k)) ∧
    (∀ b : Bool, G.groupMinus * T x ≤ ((G.groups x).filter (G.big x · = b)).card ∧
      (((G.groups x).filter (G.big x · = b)).card : ℝ) ≤ G.groupPlus * T x)

def Cutoff (Ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ Ψ ∧ ∃ a b : ℝ, 0 < a ∧ a < b ∧ Function.support Ψ ⊆ Set.Icc a b

def PositiveCutoff (Ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ Ψ ∧ (∀ t, 0 ≤ Ψ t) ∧ Function.support Ψ ⊆ Set.Icc 1 2 ∧
    ∃ a b c : ℝ, 1 < a ∧ a < b ∧ b < 2 ∧ 0 < c ∧ ∀ t ∈ Set.Icc a b, c ≤ Ψ t

def typeIISum (G : Geometry) (Ψ : ℝ → ℝ) (x U V' : ℝ) (α β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ dyad U, ∑ n ∈ dyad V',
    if Odd (m * n) ∧ 1 < m * n then
      let u := (m * n - 1) / 2
      (candidate G x u * Ψ ((u : ℝ) / x) : ℝ) * α m * β n
    else 0

def TypeIIEstimate (G : Geometry) (Ψ : ℝ → ℝ) (b D C Cuv : ℝ) : Prop :=
  ∃ B C₀ : ℝ, 0 < B ∧ 0 < C₀ ∧ ∀ᶠ x : ℝ in atTop,
    ∀ U V' : ℝ, x ^ b ≤ U → U ≤ x ^ (1 - b) → x ^ b ≤ V' → V' ≤ x ^ (1 - b) →
    x / Cuv ≤ U * V' → U * V' ≤ Cuv * x → ∀ α β : ℕ → ℂ,
    (∀ m, ‖α m‖ ≤ (L x) ^ C ∧ (α m ≠ 0 → Rough (W x) m)) →
    (∀ n, ‖β n‖ ≤ (L x) ^ C) → Discrepancy x B (restricted α (dyad U)) →
    ‖typeIISum G Ψ x U V' α β‖ ≤ C₀ * x * (L x) ^ (-D)

/- §5 theorem and its independent arithmetic leaves. -/

def residual {n : ℕ} (target : ℝ) (v : Fin n → ℝ) (δ : Fin n → Bool) (i : ℕ) : ℝ :=
  target - ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i), if δ t then v t else 0

def branchMass {n : ℕ} (target : ℝ) (v s : Fin n → ℝ) (γ : ℝ → ℝ) (δ : Fin n → Bool) : ℝ :=
  ∏ i, if δ i then γ ((residual target v δ i.val - v i) / s i)
    else 1 - γ ((residual target v δ i.val - v i) / s i)

def takeTransition (ρ γ : ℝ → ℝ) (t : ℝ) : ℝ := ρ t * γ t

def skipTransition (ρ γ : ℝ → ℝ) (t : ℝ) : ℝ := ρ t * (1 - γ t)

def slotFrequency {n : ℕ} (s ξ : Fin n → ℝ) (δ : Fin n → Bool) (t : Fin n) : ℝ :=
  -ξ t / s t - (if δ t then 1 else 0) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => t.val < i.val), ξ i / s i

def roughConvolution (G : Geometry) (x σ : ℝ) (c : ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ pr ∈ t.divisorsAntidiagonal,
    if Real.exp (G.c₁ * bandScale G x G.jExceptional) ≤ (pr.1 : ℝ) ∧
      (pr.1 : ℝ) ≤ Real.exp (G.c₂ * bandScale G x G.jExceptional) ∧ Rough (W x) pr.1
    then twist σ pr.1 * c pr.2 else 0

def hCoefficient (G : Geometry) (x ρ σ : ℝ) (c : ℕ → ℂ) (h : ℕ) : ℂ :=
  twist ρ h * (markedWeight G x h : ℂ) * roughConvolution G x σ c (outsidePart G x h)

def separatedB (eMin eMax U V' : ℝ) (ae ah α β : ℕ → ℂ) : ℂ :=
  ∑ e ∈ Finset.Icc ⌈eMin⌉₊ ⌊eMax⌋₊, ∑ n ∈ dyad V', ae e * β n *
    ∑ m ∈ dyad U, if 0 < e ∧ 1 < m * n ∧ 2 * e ∣ m * n - 1 then
      α m * ah ((m * n - 1) / (2 * e)) else 0

def pulledE (m m' k : ℝ) : ℝ := (m' - m) / (2 * k)

def pulledN (m m' z k : ℝ) : ℝ := (m' - m) * z / (k * m * m') + 1 / m

def endpointCore (G : Geometry) (x ρ σ : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r)
    (α c : ℕ → ℂ) (v : ℕ) : ℂ :=
  ∑ mh ∈ (outsidePart G x v).divisorsAntidiagonal,
    α mh.1 * χ (mh.1 : ZMod r) * twist ρ mh.1 *
      roughConvolution G x (-σ) (fun n => star (c n)) mh.2

def firstEndpoint (G : Geometry) (x ρ σ ξ₂ : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r)
    (α c : ℕ → ℂ) : ℕ → ℂ := endpointCore G x (ρ - ξ₂) σ r χ α c

def secondEndpoint (G : Geometry) (x ρ σ ξ₁ : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r)
    (α c : ℕ → ℂ) : ℕ → ℂ := endpointCore G x (ξ₁ + ρ) σ r χ α c

def candidateS' (r₀ : ℕ) : ℝ := 1 / ((r₀ : ℝ) * (1 + 6 / 5))

def candidateJMax (r₀ : ℕ) (x : ℝ) : ℕ :=
  ⌊Real.log (candidateS' r₀ * L x / (20 * T x)) / Real.log 2⌋₊

def candidateBandScale (r₀ : ℕ) (x : ℝ) (j : ℕ) : ℝ := candidateS' r₀ * L x * (2 : ℝ) ^ (-(j : ℝ))

def isPBand (r₀ : ℕ) (x : ℝ) (j : ℕ) : Prop :=
  ((L x) ^ (1 / 10 : ℝ) ≤ (3 / 2 : ℝ) * candidateBandScale r₀ x j ∧
    (9 / 5 : ℝ) * candidateBandScale r₀ x j ≤ (L x) ^ (1 / 5 : ℝ)) ∨
  ((L x) ^ (3 / 10 : ℝ) ≤ (3 / 2 : ℝ) * candidateBandScale r₀ x j ∧
    (9 / 5 : ℝ) * candidateBandScale r₀ x j ≤ (L x) ^ (2 / 5 : ℝ))

def candidateGeometry (r₀ jExceptional : ℕ) : Geometry where
  q := 1 / 2
  ell := 1
  r₀ := r₀
  jExceptional := jExceptional
  slotExceptional := 0
  c₁ := 1
  c₂ := 6 / 5
  s' := candidateS' r₀
  ratio := 2
  a := 1 / 10
  b := 1 / 5
  c := 3 / 10
  d := 2 / 5
  vMinus := Real.log (6 / 5) / 2
  vPlus := 2 * Real.log (6 / 5)
  cMinus := 20
  cPlus := 40
  groupMinus := 1 / (40 * Real.log 2)
  groupPlus := 1 / Real.log 2
  jMax := candidateJMax r₀
  groups := fun x => (Finset.range (candidateJMax r₀ x + 1)).filter (isPBand r₀ x)
  P := fun x j => (primesLE (Real.exp ((9 / 5 : ℝ) * candidateBandScale r₀ x j))).filter
    fun p => (3 / 2 : ℝ) * candidateBandScale r₀ x j ≤ Real.log p
  big := fun x j => decide ((L x) ^ (3 / 10 : ℝ) ≤ (3 / 2 : ℝ) * candidateBandScale r₀ x j)

def CandidateGeometryCondition (δ : ℝ) (r₀ : ℕ) : Prop :=
  1 ≤ r₀ ∧ (6 / 5 : ℝ) * candidateS' r₀ < δ ∧ ((r₀ : ℝ) - 1) / 2 ≥ 6 / 5 + 1

def groupEuler (P : Finset ℕ) (q : ℝ) : ℝ := ∏ p ∈ P, (1 + q / ((p : ℝ) - 1))

def markedEuler (P : Finset ℕ) (q : ℝ) : ℝ :=
  groupEuler P q * (∑ p ∈ P, 1 / ((p : ℝ) - 1 + q)) / (∑ p ∈ P, 1 / (p : ℝ))

def remainder (G : Geometry) (Ψ : ℝ → ℝ) (x : ℝ) (d : ℕ) : ℝ :=
  (∑ u ∈ natCell 0 (2 * x), if d ∣ N u then candidate G x u * Ψ ((u : ℝ) / x) else 0) -
    X_A G Ψ x / (d.totient : ℝ)

def TypeIEstimate (G : Geometry) (Ψ : ℝ → ℝ) : Prop :=
  ∀ ϑ D : ℝ, ϑ < 1 / 2 → 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    (∑ d ∈ (natCell 0 (x ^ ϑ)).filter (fun d => Odd d ∧ Squarefree d), |remainder G Ψ x d|) ≤
      C * (x * (L x) ^ (-D) + X_A G Ψ x * (L x) ^ (-18 : ℝ))

def weightedMass (G : Geometry) (Ψ : ℝ → ℝ) (x : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ u ∈ (natCell 0 (2 * x)).filter fun u => P (N u), candidate G x u * Ψ ((u : ℝ) / x)

def cellWidth (x S : ℝ) : ℝ := (L x) ^ (-S)

def logCellIndex (x S : ℝ) (m : ℕ) : ℤ := ⌈Real.log m / cellWidth x S⌉ - 1

def cellLower (x S : ℝ) (i : ℤ) : ℝ := Real.exp ((i : ℝ) * cellWidth x S)

def logCell (x S : ℝ) (i : ℤ) : Finset ℕ :=
  natCell (cellLower x S i) (Real.exp (cellWidth x S) * cellLower x S i)

def cellCoefficient (x S : ℝ) (I : ℕ → Prop) (i : ℤ) : ℝ :=
  ((logCell x S i).filter I).card / (((logCell x S i).filter (Rough (W x))).card : ℝ)

def proxy (x S : ℝ) (I : ℕ → Prop) (m : ℕ) : ℝ :=
  cellCoefficient x S I (logCellIndex x S m) * indicator (Rough (W x)) m

def Test (x b₁ : ℝ) (I : ℕ → Prop) : Prop :=
  I = Nat.Prime ∨ ∃ γ : ℝ, b₁ ≤ γ ∧ γ < 1 / 2 ∧ I = Rough (x ^ γ)

def AmbientCell (x S b₁ : ℝ) (i : ℤ) : Prop :=
  ∃ m ∈ logCell x S i, x ^ (b₁ / 4) ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ (1 - b₁ / 4)

def densityDomain (γ w : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, γ ≤ t i) ∧ ∑ i, t i ≤ w - γ}

def densityTerm (γ w : ℝ) (k : ℕ) : ℝ :=
  (∫ t in densityDomain γ w k, (1 / (w - ∑ i, t i)) * ∏ i, 1 / t i) /
    ((k + 1).factorial : ℝ)

def roughDensity (γ w : ℝ) : ℝ :=
  if 0 < γ ∧ γ ≤ w then 1 / w + ∑ k ∈ Finset.Icc 1 ⌊w / γ⌋₊, densityTerm γ w k else 0

def unbalancedBin (G : Geometry) (Ψ : ℝ → ℝ) (x γ γ' : ℝ) : ℝ :=
  ∑ u ∈ natCell 0 (2 * x), candidate G x u * Ψ ((u : ℝ) / x) *
    (∑ p ∈ (N u).divisors,
      if p.Prime ∧ x ^ γ < (p : ℝ) ∧ (p : ℝ) ≤ x ^ γ' ∧ Rough (x ^ γ) (N u / p) then (1 : ℝ) else 0)

def ν (p : ℕ) (belowW banned : Bool) : ℕ :=
  (if belowW then 2 * p - 1 else 0) + (if banned then p - 1 else 0)

def pairDensity (p : ℕ) (belowW banned : Bool) : ℝ := ν p belowW banned / (p : ℝ) ^ (2 : ℕ)

def slotValues (G : Geometry) (x : ℝ) (i : Slots G x) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp (G.c₂ * bandScale G x i.1)⌋₊).filter (admissibleSlot G x i)

abbrev MicroSlots (G : Geometry) (x : ℝ) (j' : ℕ) := {i : Slots G x // j' ≤ i.1.val}

abbrev PGroup (G : Geometry) (x : ℝ) := {g : ℕ // g ∈ G.groups x}

abbrev Assignment (G : Geometry) (x : ℝ) (j' : ℕ) :=
  (∀ i : MicroSlots G x j', {v : ℕ // v ∈ slotValues G x i.val}) ×
  (∀ g : PGroup G x, {p : ℕ // p ∈ G.P x g.val})

def assignmentProduct (G : Geometry) (x : ℝ) (j' : ℕ) (a : Assignment G x j') : ℕ :=
  (∏ i, (a.1 i).val) * ∏ g, (a.2 g).val

def assignmentWeight (G : Geometry) (x : ℝ) (j' : ℕ) : ℝ :=
  ((G.r₀.factorial : ℝ) ^ (G.jMax x + 1 - j'))⁻¹ * ∏ g ∈ G.groups x, (groupMass G x g)⁻¹

def microH_Q (G : Geometry) (x : ℝ) (j' : ℕ) : ℝ :=
  ((G.r₀.factorial : ℝ) ^ (G.jMax x + 1 - j'))⁻¹ *
    ∏ i : MicroSlots G x j', ∑ v ∈ slotValues G x i.val, (v : ℝ)⁻¹

def maskAverage (G : Geometry) (x θ : ℝ) (D u : ℕ) : ℝ :=
  let P := allP G x \ D.primeFactors
  ∑ A ∈ P.powerset, G.q ^ A.card * (1 - G.q) ^ (P.card - A.card) *
    if ∀ p ∈ (primesLE (x ^ θ)).filter (fun p => 3 ≤ p ∧ ¬p ∣ D),
      (p ∉ allP G x ∨ p ∉ A) → ¬p ∣ u then 1 else 0

def pairSieveProduct (z W' : ℝ) (D : ℕ) (P A : Finset ℕ) : ℝ :=
  ∏ p ∈ (primesLE z).filter (fun p => 3 ≤ p ∧ ¬p ∣ D),
    (1 - pairDensity p (decide ((p : ℝ) ≤ W')) (decide (p ∉ P ∨ p ∉ A)))

def balancedMass (G : Geometry) (Ψ : ℝ → ℝ) (x κ : ℝ) : ℝ :=
  weightedMass G Ψ x fun n => 1 < n ∧ ¬n.Prime ∧ Rough (x ^ (1 / 2 - κ)) n

def balancedDyad (G : Geometry) (Ψ : ℝ → ℝ) (x M₁ M₂ : ℝ) : ℝ :=
  ∑ m ∈ dyad M₁, ∑ n ∈ dyad M₂,
    if Rough (W x) m ∧ Rough (W x) n ∧ Odd (m * n) ∧ 1 < m * n then
      let u := (m * n - 1) / 2
      candidate G x u * Ψ ((u : ℝ) / x)
    else 0


end Erdos821.S56

end
end

-- Source module Erdos821.S56.BranchPartition
section
namespace Erdos821.S56
open scoped BigOperators

private theorem residual_snoc (n : ℕ) (target : ℝ) (v : Fin (n + 1) → ℝ)
    (δ : Fin n → Bool) (b : Bool) (i : ℕ) (hi : i ≤ n) :
    residual target v (Fin.snoc δ b) i =
      residual target (fun j => v j.castSucc) δ i := by
  classical
  simp only [residual, Finset.sum_filter, Fin.sum_univ_castSucc, Fin.val_last,
    if_neg (Nat.not_lt.mpr hi), add_zero, Fin.val_castSucc, Fin.snoc_castSucc]

private theorem branchMass_snoc (n : ℕ) (target : ℝ) (v s : Fin (n + 1) → ℝ)
    (γ : ℝ → ℝ) (δ : Fin n → Bool) (b : Bool) :
    branchMass target v s γ (Fin.snoc δ b) =
      branchMass target (fun i => v i.castSucc) (fun i => s i.castSucc) γ δ *
        (if b then γ ((residual target (fun i => v i.castSucc) δ n - v (Fin.last n)) / s (Fin.last n))
         else 1 - γ ((residual target (fun i => v i.castSucc) δ n - v (Fin.last n)) / s (Fin.last n))) := by
  classical
  unfold branchMass
  rw [Fin.prod_univ_castSucc]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.snoc_castSucc, Fin.val_castSucc,
      residual_snoc n target v δ b i.val i.isLt.le]
  · simp only [Fin.snoc_last, Fin.val_last, residual_snoc n target v δ b n le_rfl]

/-- The sequential binary allocation preserves total mass exactly, before Fourier separation. -/
theorem branch_partition_proved (n : ℕ) (target : ℝ) (v s : Fin n → ℝ) (γ : ℝ → ℝ) :
    (∑ δ : Fin n → Bool, branchMass target v s γ δ) = 1 := by
  classical
  induction n with
  | zero => simp [branchMass]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp
      (fun δ => branchMass target v s γ δ)]
    simp only [Fintype.sum_prod_type]
    change (∑ b : Bool, ∑ δ : Fin n → Bool, branchMass target v s γ (Fin.snoc δ b)) = 1
    simp_rw [branchMass_snoc]
    rw [Finset.sum_comm]
    have hbool : ∀ δ : Fin n → Bool,
        (∑ b : Bool,
          branchMass target (fun i => v i.castSucc) (fun i => s i.castSucc) γ δ *
            (if b then γ ((residual target (fun i => v i.castSucc) δ n - v (Fin.last n)) / s (Fin.last n))
             else 1 - γ ((residual target (fun i => v i.castSucc) δ n - v (Fin.last n)) / s (Fin.last n)))) =
          branchMass target (fun i => v i.castSucc) (fun i => s i.castSucc) γ δ := by
      intro δ
      simp
      ring
    simp_rw [hbool]
    exact ih (fun i => v i.castSucc) (fun i => s i.castSucc)


end Erdos821.S56

end

-- Source module Erdos821.S56.BranchRange
section
namespace Erdos821.S56
open scoped BigOperators

private def remaining {n : ℕ} (v : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin n => i ≤ t.val), v t

private theorem residual_step {n : ℕ} (target : ℝ) (v : Fin n → ℝ)
    (δ : Fin n → Bool) (i : ℕ) (hi : i < n) :
    residual target v δ (i + 1) = residual target v δ i -
      (if δ ⟨i, hi⟩ then v ⟨i, hi⟩ else 0) := by
  classical
  have hset : Finset.univ.filter (fun t : Fin n => t.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun t : Fin n => t.val < i)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro ht
      by_cases hti : t.val = i
      · exact Or.inl (Fin.ext hti)
      · exact Or.inr (by omega)
    · rintro (rfl | ht)
      · exact Nat.lt_succ_self i
      · omega
  have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun t : Fin n => t.val < i) := by simp
  simp only [residual, hset, Finset.sum_insert hnot]
  ring

private theorem remaining_step {n : ℕ} (v : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    remaining v i = v ⟨i, hi⟩ + remaining v (i + 1) := by
  classical
  have hset : Finset.univ.filter (fun t : Fin n => i ≤ t.val) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun t : Fin n => i + 1 ≤ t.val)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro ht
      by_cases hti : t.val = i
      · exact Or.inl (Fin.ext hti)
      · exact Or.inr (by omega)
    · rintro (rfl | ht)
      · exact le_rfl
      · omega
  have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun t : Fin n => i + 1 ≤ t.val) := by simp
  simp only [remaining, hset, Finset.sum_insert hnot]

/-- Every positive branch retains the logarithmic residual invariant at each prefix. -/
theorem _root_.Erdos821.S56Core.branch_prefix_bounds (n : ℕ) (target terminal : ℝ) (v s : Fin n → ℝ) (γ : ℝ → ℝ)
    (ht : 0 ≤ target) (hterm : 0 ≤ terminal) (hinit : target ≤ (∑ i, v i) + terminal)
    (hv : ∀ i, 0 < v i ∧ 0 < s i)
    (hγ : ∀ t, 0 ≤ γ t ∧ γ t ≤ 1 ∧ (t ≤ 0 → γ t = 0) ∧ (1 ≤ t → γ t = 1))
    (hroom : ∀ i, v i + s i ≤
      (∑ t ∈ Finset.univ.filter (fun t : Fin n => i.val < t.val), v t) + terminal) :
    ∀ δ : Fin n → Bool, 0 < branchMass target v s γ δ →
      ∀ i : ℕ, i ≤ n → 0 ≤ residual target v δ i ∧
        residual target v δ i ≤
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => i ≤ t.val), v t) + terminal := by
  classical
  intro δ hmass
  let prob : Fin n → ℝ := fun i =>
    if δ i then γ ((residual target v δ i.val - v i) / s i)
    else 1 - γ ((residual target v δ i.val - v i) / s i)
  have hnonneg (i : Fin n) : 0 ≤ prob i := by
    dsimp [prob]
    split
    · exact (hγ _).1
    · linarith [(hγ ((residual target v δ i.val - v i) / s i)).2.1]
  have hne : ∀ i : Fin n, prob i ≠ 0 := by
    have hp : (∏ i, prob i) ≠ 0 := hmass.ne'
    exact fun i => (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
  have hpos (i : Fin n) : 0 < prob i := lt_of_le_of_ne (hnonneg i) (hne i).symm
  have hinvariant : ∀ i : ℕ, i ≤ n →
      0 ≤ residual target v δ i ∧ residual target v δ i ≤ remaining v i + terminal := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa [residual, remaining] using And.intro ht hinit
    | succ i ih =>
      intro hi
      have hin : i < n := by omega
      let j : Fin n := ⟨i, hin⟩
      obtain ⟨hR0, hRmax⟩ := ih (by omega)
      have hstep := residual_step target v δ i hin
      have hrem := remaining_step v i hin
      have hs : 0 < s j := (hv j).2
      by_cases hd : δ j = true
      · have hp : 0 < γ ((residual target v δ i - v j) / s j) := by
          simpa [prob, hd, j] using hpos j
        have hRv : v j < residual target v δ i := by
          by_contra hh
          have harg : (residual target v δ i - v j) / s j ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hh)) hs.le
          have hz := (hγ _).2.2.1 harg
          linarith
        have hnew : residual target v δ (i + 1) = residual target v δ i - v j := by
          simpa [j, hd] using hstep
        rw [hnew]
        constructor
        · linarith
        · dsimp [j] at hRv ⊢
          linarith
      · have hfalse : δ j = false := Bool.eq_false_iff.mpr hd
        have hp : 0 < 1 - γ ((residual target v δ i - v j) / s j) := by
          simpa [prob, hfalse, j] using hpos j
        have harg : (residual target v δ i - v j) / s j < 1 := by
          by_contra hh
          have hz := (hγ _).2.2.2 (le_of_not_gt hh)
          linarith
        have hskip : residual target v δ i < v j + s j := by
          have hh := (div_lt_iff₀ hs).mp harg
          linarith
        have hroomj : v j + s j ≤ remaining v (i + 1) + terminal := by
          convert hroom j using 1
          congr 2
        have hnew : residual target v δ (i + 1) = residual target v δ i := by
          simpa [j, hfalse] using hstep
        rw [hnew]
        exact ⟨hR0, le_trans hskip.le hroomj⟩
  simpa [remaining] using hinvariant

/-- Every branch of positive mass ends within the terminal logarithmic allowance. -/
theorem branch_range_proved (n : ℕ) (target terminal : ℝ) (v s : Fin n → ℝ) (γ : ℝ → ℝ)
    (ht : 0 ≤ target) (hterm : 0 ≤ terminal) (hinit : target ≤ (∑ i, v i) + terminal)
    (hv : ∀ i, 0 < v i ∧ 0 < s i)
    (hγ : ∀ t, 0 ≤ γ t ∧ γ t ≤ 1 ∧ (t ≤ 0 → γ t = 0) ∧ (1 ≤ t → γ t = 1))
    (hroom : ∀ i, v i + s i ≤
      (∑ t ∈ Finset.univ.filter (fun t : Fin n => i.val < t.val), v t) + terminal) :
    ∀ δ : Fin n → Bool, 0 < branchMass target v s γ δ →
      0 ≤ residual target v δ n ∧ residual target v δ n ≤ terminal := by
  intro δ hmass
  have h := Erdos821.S56Core.branch_prefix_bounds n target terminal v s γ
    ht hterm hinit hv hγ hroom δ hmass n le_rfl
  have hz : (∑ t ∈ Finset.univ.filter (fun t : Fin n => n ≤ t.val), v t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    exact False.elim (Nat.not_le_of_gt t.isLt (Finset.mem_filter.mp ht).2)
  simpa [hz] using h


end Erdos821.S56

end

-- Source module Erdos821.S56.Transitions
section
noncomputable section
open scoped BigOperators ContDiff
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core

def transitionWindow (R t : ℝ) : ℝ :=
  Real.smoothTransition (t + R + 1) * Real.smoothTransition (R + 1 - t)

def transition (R : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  transitionWindow R t *
    if b then Real.smoothTransition t else 1 - Real.smoothTransition t

theorem window_bounds (R t : ℝ) :
    0 ≤ transitionWindow R t ∧ transitionWindow R t ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

theorem window_eq_one (R t : ℝ) (ht : |t| ≤ R) : transitionWindow R t = 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  unfold transitionWindow
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem transition_bounds (R t : ℝ) (b : Bool) :
    0 ≤ transition R b t ∧ transition R b t ≤ 1 := by
  obtain ⟨hρ, hρ1⟩ := window_bounds R t
  have hγ := Real.smoothTransition.nonneg t
  have hγ1 := Real.smoothTransition.le_one t
  cases b <;> simp only [transition, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · exact mul_nonneg hρ (by linarith)
    · exact mul_le_one₀ hρ1 (by linarith) (by linarith)
  · exact ⟨mul_nonneg hρ hγ, mul_le_one₀ hρ1 hγ hγ1⟩

theorem transition_sum (R t : ℝ) :
    transition R false t + transition R true t = transitionWindow R t := by
  simp only [transition, Bool.false_eq_true, ↓reduceIte]
  ring

theorem transition_smooth (R : ℝ) (b : Bool) : ContDiff ℝ ∞ (transition R b) := by
  have hρ : ContDiff ℝ ∞ (transitionWindow R) := by
    unfold transitionWindow
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  cases b
  · exact hρ.mul (contDiff_const.sub Real.smoothTransition.contDiff)
  · exact hρ.mul Real.smoothTransition.contDiff

theorem transition_support (R : ℝ) (b : Bool) :
    Function.support (transition R b) ⊆ Set.Icc (-R - 1) (R + 1) := by
  intro t ht
  have hnonzero : transition R b t ≠ 0 := ht
  have hleft : 0 < t + R + 1 := by
    by_contra h
    have hz := Real.smoothTransition.zero_of_nonpos (le_of_not_gt h)
    simp [transition, transitionWindow, hz] at hnonzero
  have hright : 0 < R + 1 - t := by
    by_contra h
    have hz := Real.smoothTransition.zero_of_nonpos (le_of_not_gt h)
    simp [transition, transitionWindow, hz] at hnonzero
  constructor <;> linarith

theorem transition_compact (R : ℝ) (b : Bool) : HasCompactSupport (transition R b) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (transition_support R b)

def clippedBranchMass (n : ℕ) (target : ℝ) (v s : Fin n → ℝ)
    (R : ℝ) (delta : Fin n → Bool) : ℝ :=
  ∏ i, transition R (delta i)
    ((Erdos821.S56.residual target v delta i.val - v i) / s i)

theorem clipped_branch_factorization (n : ℕ) (target : ℝ) (v s : Fin n → ℝ)
    (R : ℝ) (delta : Fin n → Bool) :
    clippedBranchMass n target v s R delta =
      (∏ i, transitionWindow R
        ((Erdos821.S56.residual target v delta i.val - v i) / s i)) *
        Erdos821.S56.branchMass target v s Real.smoothTransition delta := by
  simp only [clippedBranchMass, transition, Finset.prod_mul_distrib,
    Erdos821.S56.branchMass]

theorem clipped_branch_eq (n : ℕ) (target : ℝ) (v s : Fin n → ℝ) (R : ℝ)
    (delta : Fin n → Bool)
    (hrange : 0 < Erdos821.S56.branchMass target v s Real.smoothTransition delta →
      ∀ i, |(Erdos821.S56.residual target v delta i.val - v i) / s i| ≤ R) :
    clippedBranchMass n target v s R delta =
      Erdos821.S56.branchMass target v s Real.smoothTransition delta := by
  have hnonneg : 0 ≤ Erdos821.S56.branchMass target v s Real.smoothTransition delta := by
    unfold Erdos821.S56.branchMass
    apply Finset.prod_nonneg
    intro i _
    by_cases hd : delta i = true
    · simp only [hd, ↓reduceIte]
      exact Real.smoothTransition.nonneg _
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      linarith [Real.smoothTransition.le_one
        ((Erdos821.S56.residual target v delta i.val - v i) / s i)]
  rw [clipped_branch_factorization]
  by_cases hpos : 0 < Erdos821.S56.branchMass target v s Real.smoothTransition delta
  · have hprod : (∏ i, transitionWindow R
        ((Erdos821.S56.residual target v delta i.val - v i) / s i)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      exact window_eq_one R _ (hrange hpos i)
    rw [hprod, one_mul]
  · have hz := le_antisymm (le_of_not_gt hpos) hnonneg
    rw [hz, mul_zero]

theorem clipped_branch_partition (n : ℕ) (target : ℝ) (v s : Fin n → ℝ) (R : ℝ)
    (hrange : ∀ delta, 0 < Erdos821.S56.branchMass target v s Real.smoothTransition delta →
      ∀ i, |(Erdos821.S56.residual target v delta i.val - v i) / s i| ≤ R) :
    (∑ delta : Fin n → Bool, clippedBranchMass n target v s R delta) = 1 := by
  simp_rw [clipped_branch_eq n target v s R _ (hrange _)]
  exact Erdos821.S56.branch_partition_proved n target v s Real.smoothTransition

/-- The same invariant controlling the terminal factor also bounds every
transition argument in a fixed compact interval. -/
theorem branch_argument_bound (n : ℕ) (target terminal R : ℝ) (v s : Fin n → ℝ)
    (ht : 0 ≤ target) (hterm : 0 ≤ terminal)
    (hinit : target ≤ (∑ i, v i) + terminal)
    (hv : ∀ i, 0 < v i ∧ 0 < s i)
    (hroom : ∀ i, v i + s i ≤
      (∑ t ∈ Finset.univ.filter (fun t : Fin n => i.val < t.val), v t) + terminal)
    (hcap : ∀ i, (∑ t ∈ Finset.univ.filter (fun t : Fin n => i.val ≤ t.val), v t) +
      terminal ≤ R * s i) :
    ∀ delta, 0 < Erdos821.S56.branchMass target v s Real.smoothTransition delta →
      ∀ i, |(Erdos821.S56.residual target v delta i.val - v i) / s i| ≤ R := by
  have hgamma : ∀ t, 0 ≤ Real.smoothTransition t ∧ Real.smoothTransition t ≤ 1 ∧
      (t ≤ 0 → Real.smoothTransition t = 0) ∧ (1 ≤ t → Real.smoothTransition t = 1) :=
    fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t,
      Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le⟩
  intro delta hmass i
  obtain ⟨hR0, hRhi⟩ := branch_prefix_bounds n target terminal v s Real.smoothTransition
    ht hterm hinit hv hgamma hroom delta hmass i.val i.isLt.le
  have hvi : v i ≤ (∑ t ∈ Finset.univ.filter (fun t : Fin n => i.val ≤ t.val), v t) :=
    Finset.single_le_sum (fun j _ => (hv j).1.le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
  have hvmax : v i ≤ R * s i := by linarith [hcap i]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (hv i).2).mpr
    linarith
  · apply (div_le_iff₀ (hv i).2).mpr
    linarith [(hRhi.trans (hcap i)), (hv i).1]


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.AllocationRange
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def processedFactor (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : ProcessedIndex D x jstar → Bool) : ℕ :=
  ∏ i, if delta i then (z (processedSlot D x jstar i)).val else 1

theorem processed_factor_pos (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : ProcessedIndex D x jstar → Bool) :
    0 < processedFactor D z delta := by
  apply Finset.prod_pos
  intro i _
  cases delta i <;> simp [slot_value_pos D z (processedSlot D x jstar i)]

theorem log_processed_factor (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : ProcessedIndex D x jstar → Bool) :
    Real.log (processedFactor D z delta) =
      ∑ i, if delta i then processedLog D z i else 0 := by
  have hp (i : ProcessedIndex D x jstar) : (0 : ℝ) < (z (processedSlot D x jstar i)).val := by
    exact_mod_cast slot_value_pos D z (processedSlot D x jstar i)
  simp only [processedFactor, Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    cases delta i <;> simp [processedLog]
  · intro i _
    cases delta i <;> simp [(hp i).ne']

theorem processed_factor_residual (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (target : ℝ) (delta : ProcessedIndex D x jstar → Bool) :
    Erdos821.S56.residual target (processedLog D z) delta (pureIndices D x jstar).card =
      target - Real.log (processedFactor D z delta) := by
  simp only [Erdos821.S56.residual, log_processed_factor]
  have heq : Finset.univ.filter (fun t : ProcessedIndex D x jstar =>
      t.val < (pureIndices D x jstar).card) = Finset.univ :=
    Finset.filter_eq_self.mpr (fun t _ => t.isLt)
  rw [heq]

theorem literal_clipped_partition (D : BandData) (hD : D.Valid) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (hL : 0 < L x) (target : ℝ) (ht : 0 ≤ target)
    (hinit : target ≤ (∑ i, processedLog D z i) + (D.c₂ + 1) * D.scale x (D.last x)) :
    (∑ delta : ProcessedIndex D x jstar → Bool,
      clippedBranchMass (pureIndices D x jstar).card target
        (processedLog D z) (processedScale D x jstar) (argumentRadius D) delta) = 1 := by
  have hc2 : 0 < D.c₂ := hD.2.1.trans hD.2.2.1
  have hterm : 0 ≤ (D.c₂ + 1) * D.scale x (D.last x) :=
    mul_nonneg (by linarith) (scale_pos D hD x hL _).le
  apply clipped_branch_partition
  exact branch_argument_bound _ target _ _ _ _ ht hterm hinit
    (processed_log_pos D hD z hL) (processed_room D hD z hL) (processed_argument_cap D hD z hL)

/-- Every retained factor lies within the terminal logarithmic allowance of
the requested size. The allowance and transition radius contain no K₀. -/
theorem literal_allocation_range (D : BandData) (hD : D.Valid) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (hL : 0 < L x) (target : ℝ) (ht : 0 ≤ target)
    (hinit : target ≤ (∑ i, processedLog D z i) + (D.c₂ + 1) * D.scale x (D.last x))
    (delta : ProcessedIndex D x jstar → Bool)
    (hmass : 0 < clippedBranchMass (pureIndices D x jstar).card target
      (processedLog D z) (processedScale D x jstar) (argumentRadius D) delta) :
    Real.exp (target - (D.c₂ + 1) * D.scale x (D.last x)) ≤ (processedFactor D z delta : ℝ) ∧
      (processedFactor D z delta : ℝ) ≤ Real.exp target := by
  have hc2 : 0 < D.c₂ := hD.2.1.trans hD.2.2.1
  have hterm : 0 ≤ (D.c₂ + 1) * D.scale x (D.last x) :=
    mul_nonneg (by linarith) (scale_pos D hD x hL _).le
  have hv := processed_log_pos D hD z hL
  have hroom := processed_room D hD z hL
  have harg := branch_argument_bound _ target _ _ _ _ ht hterm hinit hv hroom
    (processed_argument_cap D hD z hL)
  rw [clipped_branch_eq _ _ _ _ _ _ (harg delta)] at hmass
  have hgamma : ∀ t, 0 ≤ Real.smoothTransition t ∧ Real.smoothTransition t ≤ 1 ∧
      (t ≤ 0 → Real.smoothTransition t = 0) ∧ (1 ≤ t → Real.smoothTransition t = 1) :=
    fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t,
      Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le⟩
  obtain ⟨hlo, hhi⟩ := Erdos821.S56.branch_range_proved _ target _ _ _ Real.smoothTransition
    ht hterm hinit hv hgamma hroom delta hmass
  rw [processed_factor_residual] at hlo hhi
  have hp : (0 : ℝ) < processedFactor D z delta := by exact_mod_cast processed_factor_pos D z delta
  constructor
  · calc
      _ ≤ Real.exp (Real.log (processedFactor D z delta)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log hp
  · calc
      _ = Real.exp (Real.log (processedFactor D z delta)) := (Real.exp_log hp).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.SlotProduct
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def exceptionalSlot (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀) : D.Slot x :=
  (⟨jstar, by omega⟩, ⟨0, by omega⟩)

def pureProduct (D : BandData) {x : ℝ} {jstar : ℕ} (z : D.Lists x jstar) : ℕ :=
  ∏ i : ProcessedIndex D x jstar, (z (processedSlot D x jstar i)).val

theorem pure_indices_erase (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀) :
    pureIndices D x jstar = Finset.univ.erase
      ((decodeSlot D x).symm (exceptionalSlot D x jstar hj hr)) := by
  ext q
  simp only [pureIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  constructor
  · intro hn heq
    subst q
    simp [exceptionalSlot] at hn
  · intro hn heq
    apply hn
    apply (decodeSlot D x).injective
    simp only [Equiv.apply_symm_apply]
    apply Prod.ext <;> apply Fin.ext
    · exact heq.1
    · exact heq.2

theorem pure_product_index (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) :
    pureProduct D z = ∏ q ∈ pureIndices D x jstar, (z (decodeSlot D x q)).val := by
  calc
    _ = ∏ q : pureIndices D x jstar, (z (decodeSlot D x q.val)).val :=
      ((pureIndices D x jstar).orderIsoOfFin rfl).toEquiv.prod_comp _
    _ = _ := Finset.prod_coe_sort (pureIndices D x jstar)
      (fun q : AllSlotIndex D x => (z (decodeSlot D x q)).val)

theorem pure_product_exceptional (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀) :
    pureProduct D z * (z (exceptionalSlot D x jstar hj hr)).val = D.listProduct z := by
  rw [pure_product_index, pure_indices_erase D x jstar hj hr]
  have hmem : (decodeSlot D x).symm (exceptionalSlot D x jstar hj hr) ∈ Finset.univ :=
    Finset.mem_univ _
  have hprod := Finset.prod_erase_mul Finset.univ (fun q => (z (decodeSlot D x q)).val) hmem
  have hvalue : (z (decodeSlot D x ((decodeSlot D x).symm
      (exceptionalSlot D x jstar hj hr)))).val = (z (exceptionalSlot D x jstar hj hr)).val :=
    congrArg (fun s : D.Slot x => (z s).val) ((decodeSlot D x).apply_symm_apply _)
  rw [hvalue] at hprod
  rw [hprod]
  exact (decodeSlot D x).prod_comp (fun s : D.Slot x => (z s).val)

theorem log_pure_product (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) :
    Real.log (pureProduct D z) = ∑ i, processedLog D z i := by
  simp only [pureProduct, Nat.cast_prod]
  apply Real.log_prod
  intro i _
  have hp : (0 : ℝ) < (z (processedSlot D x jstar i)).val := by
    exact_mod_cast slot_value_pos D z (processedSlot D x jstar i)
  exact hp.ne'

theorem pure_product_pos (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) : 0 < pureProduct D z :=
  Finset.prod_pos (fun i _ => slot_value_pos D z (processedSlot D x jstar i))


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.AllocatedFactors
section
noncomputable section
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem processed_factor_product (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (delta : ProcessedIndex D x jstar → Bool) :
    processedFactor D z delta * processedFactor D z (fun i => !delta i) = pureProduct D z := by
  rw [processedFactor, processedFactor, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases delta i <;> simp

theorem groupFree_of_dvd (G : PrimeGroups) (e h : ℕ) (hfree : GroupFree G h) (hdvd : e ∣ h) :
    GroupFree G e := fun p hp hpe => hfree p hp (hpe.trans hdvd)

def allocatedH (D : BandData) {x : ℝ} {jstar : ℕ} (z : D.Lists x jstar)
    (u : ℕ) (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : ProcessedIndex D x jstar → Bool) : ℕ :=
  groupPart (D.groups x) u * (z (exceptionalSlot D x jstar hj hr)).val *
    processedFactor D z (fun i => !delta i)

theorem allocated_factors (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (u : ℕ) (hu : 0 < u)
    (hz : D.listProduct z = groupFreePart (D.groups x) u)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : ProcessedIndex D x jstar → Bool) :
    processedFactor D z delta * allocatedH D z u hj hr delta = u ∧
      GroupFree (D.groups x) (processedFactor D z delta) ∧
      groupFreePart (D.groups x) (allocatedH D z u hj hr delta) =
        (z (exceptionalSlot D x jstar hj hr)).val * processedFactor D z (fun i => !delta i) ∧
      markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u =
        markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell)
          (allocatedH D z u hj hr delta) := by
  let e := processedFactor D z delta
  let h := allocatedH D z u hj hr delta
  let p := (z (exceptionalSlot D x jstar hj hr)).val
  let r := processedFactor D z (fun i => !delta i)
  have he : 0 < e := processed_factor_pos D z delta
  have hp : 0 < p := slot_value_pos D z _
  have hrpos : 0 < r := processed_factor_pos D z _
  have hh : 0 < h := mul_pos (mul_pos (groupPart_pos (D.groups x) u) hp) hrpos
  have hq : e * r * p = groupFreePart (D.groups x) u :=
    (congrArg (fun v : ℕ => v * p) (processed_factor_product D z delta)).trans
      ((pure_product_exceptional D z hj hr).trans hz)
  have hprod : e * h = u := by
    calc
      _ = groupPart (D.groups x) u * (e * r * p) := by dsimp [h, allocatedH, e, r, p]; ring
      _ = _ := by rw [hq]; exact groupPart_mul_freePart (D.groups x) u hu
  have hdvd : e ∣ groupFreePart (D.groups x) u := ⟨r * p, by rw [← hq]; ring⟩
  have hfree : GroupFree (D.groups x) e :=
    groupFree_of_dvd _ _ _ (groupFreePart_groupFree (D.groups x) u) hdvd
  have hpart := groupFreePart_mul (D.groups x) e h he hh hfree
  rw [hprod] at hpart
  have hpart' : groupFreePart (D.groups x) h = p * r := by
    apply Nat.eq_of_mul_eq_mul_left he
    rw [← hpart, ← hq]
    ring
  have hweight := markWeight_mul (D.groups x) e h hfree D.geometry.q (fun _ => D.geometry.ell)
  rw [hprod] at hweight
  exact ⟨hprod, hfree, hpart', hweight⟩


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.SlotSplitTasks
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

abbrev ProcessedValue (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : ProcessedIndex D x jstar) :=
  {p : ℕ // p ∈ D.band x (processedSlot D x jstar i).1.val}

def processedCoefficient (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : ProcessedIndex D x jstar → Bool) (take : Bool)
    (nu : ProcessedIndex D x jstar → ℝ) (v : ℕ) : ℂ :=
  productCoefficient (fun i : {i // delta i = take} => ProcessedValue D x jstar i.val)
    (fun _ p => p.val) (fun i p => Erdos821.Blueprint.Analytic.mellin p.val (nu i.val)) v

/-- Transport each selected processed-coordinate family to the subset of
literal slots in its image; PureSlotMultiplicityTask then supplies its bound. -/
def ProcessedCoefficientBoundTask : Prop :=
  PureSlotMultiplicityTask → ∀ D : BandData, D.Valid →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ,
      ∀ (delta : ProcessedIndex D x jstar → Bool) (take : Bool)
        (nu : ProcessedIndex D x jstar → ℝ) (v : ℕ),
        ‖processedCoefficient D x jstar delta take nu v‖ ≤ L x ^ C

/-- The finite, exact pre-Cauchy weight split. Coordinate restriction splits
the full slot list into the exceptional integer and two partial prime lists.
The product equation recovers the residual outside part, and the group-free
e factor preserves markWeight. No Fourier or asymptotic estimate is requested. -/
def SlotCoefficientSplitTask : Prop :=
  ∀ (D : BandData) (x : ℝ) (jstar : ℕ),
    jstar ≤ D.last x → 1 ≤ D.r₀ →
    (∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g)) →
    (∀ p : ℕ, rough (W x) p → GroupFree (D.groups x) p) →
    ∀ (delta : ProcessedIndex D x jstar → Bool) (nu : ProcessedIndex D x jstar → ℝ)
      (u e : ℕ), 0 < u → 0 < e →
      (∑ z : D.Lists x jstar,
        if D.listProduct z = groupFreePart (D.groups x) u ∧ processedFactor D z delta = e then
          (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℂ) *
            ∏ i, Erdos821.Blueprint.Analytic.mellin (z (processedSlot D x jstar i)).val (nu i)
        else 0) =
      if e ∣ u then
        processedCoefficient D x jstar delta true nu e *
          (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) (u / e) : ℂ) *
            roughCore x (Real.exp (D.c₁ * D.scale x jstar))
              (Real.exp (D.c₂ * D.scale x jstar)) 0
              (processedCoefficient D x jstar delta false nu)
              (groupFreePart (D.groups x) (u / e))
      else 0

end Erdos821.S56Core

end
end
