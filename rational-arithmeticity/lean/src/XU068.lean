module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU019
public import XU023
public import XU067
public import XUCommon

@[expose] public section

-- Source module Erdos821.P5.PatternPairing
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

def physicalPatternBody {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (n n' : ℤ) (a b : A.Labels) : ℂ :=
  if (P.physical (J + F.ell) n a ∧ P.physical (J + F.ell) n' b) ∧
      ν.compatible a b ∧ ν.ban a b u ∧ n' = n + A.k * (ν.D a u : ℤ) then
    ((ν.physicalTargetMass * A.damping n * A.damping n' : ℝ) : ℂ) *
      ν.coefficient (P.restrictBig a) (P.restrictBig b) (fun g => u g.val) *
      imaginaryPower (ν.D a u) A.zeta
  else 0

theorem physicalRaw_false_eq_patterns {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (n n' : ℤ) (a b : A.Labels) :
    A.physicalRaw false (n, a) (n', b) =
      ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
        ((A.pattern v).auxMass u : ℂ) * physicalPatternBody A (A.pattern v) u n n' a b := by
  by_cases hp : P.physical (J + F.ell) n a ∧ P.physical (J + F.ell) n' b
  · simp only [Model.physicalRaw, hp, true_and, if_true, Bool.false_eq_true, if_false]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro u hu
    unfold physicalPatternBody
    simp only [hp, true_and]
    split_ifs <;> simp only [mul_zero, Complex.ofReal_mul] <;> ring
  · simp only [Model.physicalRaw, hp, if_false, physicalPatternBody, false_and,
      mul_zero, Finset.sum_const_zero]

/-- The actual symmetrized graph pairing is an exact sum of its physical
patterns and auxiliary harmonic laws when both endpoints depend only on roots. -/
theorem pairing_pattern_expansion {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (X : ℝ) (T : Finset ℤ) (f g : ℤ → ℂ) :
    A.pairing X (T.product Finset.univ) f (fun z => g z.1) =
      ∑ n ∈ dyad X, ∑ n' ∈ T,
        star (f n) * g n' * (P.markMass (J + F.ell) : ℂ) *
          ∑ v : Fin A.patternCount, ∑ u : P.Aux J, ∑ a : A.Labels, ∑ b : A.Labels,
            ((A.pattern v).auxMass u : ℂ) * physicalPatternBody A (A.pattern v) u n n' a b := by
  rw [pairing_root_raw]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro n' hn'
  simp_rw [physicalRaw_false_eq_patterns]
  rw [sum_four_swap_blocks]

theorem freeProduct_aux_ext {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (u v : P.Aux J)
    (hu : ∀ g i, i ∈ ν.changed g → u g i = v g i) : freeProduct ν u = freeProduct ν v := by
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  rw [hu g i hi]

theorem pattern_D_aux_ext {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u v : P.Aux J)
    (hu : ∀ g i, i ∈ ν.changed g → u g i = v g i) : ν.D a u = ν.D a v := by
  rw [pattern_D_split, pattern_D_split, freeProduct_aux_ext ν u v hu]

theorem pattern_ban_aux_ext {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a b : P.Labels (J + ell)) (u v : P.Aux J)
    (hu : ∀ g i, i ∈ ν.changed g → u g i = v g i) : ν.ban a b u ↔ ν.ban a b v := by
  unfold Pattern.ban
  constructor <;> intro h g i hi j
  · rw [← hu g i hi]
    exact h g i hi j
  · rw [hu g i hi]
    exact h g i hi j

theorem physicalPatternBody_aux_ext {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u v : P.Aux J)
    (n n' : ℤ) (a b : A.Labels) (hu : ∀ g i, i ∈ ν.changed g → u g i = v g i) :
    physicalPatternBody A ν u n n' a b = physicalPatternBody A ν v n n' a b := by
  have hc := ν.coefficient_aux_ext (P.restrictBig a) (P.restrictBig b)
    (fun g => u g.val) (fun g => v g.val) (fun g i hi => hu g.val i hi)
  simp only [physicalPatternBody, pattern_ban_aux_ext ν a b u v hu,
    pattern_D_aux_ext ν a u v hu, hc]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.CompressedPairing
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

theorem sharedDraw_nonempty {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (hV : ∀ g, P.V g ≠ 0) : Nonempty (SharedDraw ν) := by
  have hsum := sharedDrawLaw_sum ν hV
  have hs : (Finset.univ : Finset (SharedDraw ν)).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨z, hz⟩ := hs
  exact ⟨z⟩

def unusedAuxDraw {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (hV : ∀ g, P.V g ≠ 0) : SharedDraw ν :=
  Classical.choice (sharedDraw_nonempty ν hV)

theorem physicalPatternBody_restrict {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J) (unused : SharedDraw ν)
    (n n' : ℤ) (a b : A.Labels) :
    physicalPatternBody A ν u n n' a b =
      physicalPatternBody A ν (assembleAux ν (freeRestriction ν u) unused) n n' a b := by
  apply physicalPatternBody_aux_ext
  intro g i hi
  rw [assembleAux_free ν (freeRestriction ν u) unused g ⟨i, hi⟩]
  rfl

theorem sum_pattern_aux_free {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (hV : ∀ g, P.V g ≠ 0)
    (unused : SharedDraw ν) (n n' : ℤ) (a b : A.Labels) :
    (∑ u : P.Aux J, (ν.auxMass u : ℂ) * physicalPatternBody A ν u n n' a b) =
      ∑ u : FreeDraw ν, (freeDrawLaw ν u : ℂ) *
        physicalPatternBody A ν (assembleAux ν u unused) n n' a b := by
  calc
    _ = ∑ u : P.Aux J, (ν.auxMass u : ℂ) *
        physicalPatternBody A ν (assembleAux ν (freeRestriction ν u) unused) n n' a b :=
      Finset.sum_congr rfl (fun u hu => congrArg (fun c => (ν.auxMass u : ℂ) * c)
        (physicalPatternBody_restrict A ν u unused n n' a b))
    _ = _ := sum_auxMass_free ν hV
      (fun u => physicalPatternBody A ν (assembleAux ν u unused) n n' a b)

theorem sum_pattern_labels_aux_free {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (hV : ∀ g, P.V g ≠ 0)
    (unused : SharedDraw ν) (n n' : ℤ) :
    (∑ u : P.Aux J, ∑ a : A.Labels, ∑ b : A.Labels,
      (ν.auxMass u : ℂ) * physicalPatternBody A ν u n n' a b) =
      ∑ u : FreeDraw ν, ∑ a : A.Labels, ∑ b : A.Labels,
        (freeDrawLaw ν u : ℂ) * physicalPatternBody A ν (assembleAux ν u unused) n n' a b := by
  calc
    _ = ∑ a : A.Labels, ∑ b : A.Labels, ∑ u : P.Aux J,
        (ν.auxMass u : ℂ) * physicalPatternBody A ν u n n' a b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ a : A.Labels, ∑ b : A.Labels, ∑ u : FreeDraw ν,
        (freeDrawLaw ν u : ℂ) * physicalPatternBody A ν (assembleAux ν u unused) n n' a b := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact sum_pattern_aux_free A ν hV unused n n' a b
    _ = _ := by
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]

/-- Exact raw graph pairing with only the designated free-label harmonic
laws. Its ban and signed displacement are preserved by the compression. -/
theorem pairing_free_expansion {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (hV : ∀ g, P.V g ≠ 0)
    (X : ℝ) (T : Finset ℤ) (f g : ℤ → ℂ) :
    A.pairing X (T.product Finset.univ) f (fun z => g z.1) =
      ∑ n ∈ dyad X, ∑ n' ∈ T,
        star (f n) * g n' * (P.markMass (J + F.ell) : ℂ) *
          ∑ v : Fin A.patternCount, ∑ u : FreeDraw (A.pattern v), ∑ a : A.Labels, ∑ b : A.Labels,
            (freeDrawLaw (A.pattern v) u : ℂ) *
              physicalPatternBody A (A.pattern v)
                (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) n n' a b := by
  rw [pairing_pattern_expansion]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro n' hn'
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  exact sum_pattern_labels_aux_free A (A.pattern v) hV
    (unusedAuxDraw (A.pattern v) hV) n n'

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.RootShift
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

def patternTarget {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (n : ℤ) (a : A.Labels) : ℤ := n + A.k * (ν.D a u : ℤ)

theorem physicalPatternBody_zero_off_shift {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (n n' : ℤ) (a b : A.Labels) (h : n' ≠ patternTarget A ν u n a) :
    physicalPatternBody A ν u n n' a b = 0 := by
  simp only [physicalPatternBody, patternTarget] at *
  simp [h]

/-- The displacement gate eliminates the target-root sum, keeping its exact
finite support as a gate on the signed shifted root. -/
theorem sum_target_pattern {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (T : Finset ℤ) (g : ℤ → ℂ) (n : ℤ) (a b : A.Labels) :
    (∑ n' ∈ T, g n' * physicalPatternBody A ν u n n' a b) =
      if patternTarget A ν u n a ∈ T then
        g (patternTarget A ν u n a) *
          physicalPatternBody A ν u n (patternTarget A ν u n a) a b else 0 := by
  classical
  by_cases ht : patternTarget A ν u n a ∈ T
  · rw [if_pos ht]
    apply Finset.sum_eq_single_of_mem _ ht
    intro n' hn' hne
    rw [physicalPatternBody_zero_off_shift A ν u n n' a b hne, mul_zero]
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro n' hn'
    rw [physicalPatternBody_zero_off_shift A ν u n n' a b (fun h => ht (h ▸ hn')),
      mul_zero]

/-- Actual root-only graph pairing with the target root removed. Free laws,
physical lists, the ban and the signed displacement are all unchanged. -/
theorem pairing_shift_expansion {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (hV : ∀ g, P.V g ≠ 0)
    (X : ℝ) (T : Finset ℤ) (f g : ℤ → ℂ) :
    A.pairing X (T.product Finset.univ) f (fun z => g z.1) =
      ∑ n ∈ dyad X, ∑ v : Fin A.patternCount, ∑ u : FreeDraw (A.pattern v),
        ∑ a : A.Labels, ∑ b : A.Labels,
          (freeDrawLaw (A.pattern v) u : ℂ) * star (f n) *
            (P.markMass (J + F.ell) : ℂ) *
              (if patternTarget A (A.pattern v)
                (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) n a ∈ T
              then g (patternTarget A (A.pattern v)
                  (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) n a) *
                physicalPatternBody A (A.pattern v)
                  (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) n
                  (patternTarget A (A.pattern v)
                    (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) n a) a b
              else 0) := by
  rw [pairing_free_expansion A hV X T f g]
  apply Finset.sum_congr rfl
  intro n hn
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← sum_target_pattern A (A.pattern v)
    (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) T g n a b,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n' hn'
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SharedReindex
section
noncomputable section

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem shared_shift_factor (DR DC : ℕ) (w k : ℤ) :
    (DR : ℤ) * w + k * ((DR * DC : ℕ) : ℤ) =
      (DR : ℤ) * (w + k * (DC : ℤ)) := by
  push_cast
  ring

theorem shared_shift_positive (DR DC : ℕ) (hD : 0 < DR) (w k : ℤ) :
    0 < (DR : ℤ) * w + k * ((DR * DC : ℕ) : ℤ) ↔ 0 < w + k * (DC : ℤ) := by
  rw [shared_shift_factor]
  have hDZ : (0 : ℤ) < DR := by exact_mod_cast hD
  exact mul_pos_iff_of_pos_left hDZ

/-- Removing the shared product leaves only the free-product Mellin ratios. -/
theorem shared_mellin_cancellation (DR DC w w' a₁ a₂ : ℝ)
    (hDR : 0 < DR) (hDC : 0 < DC) (hw : 0 < w) (hw' : 0 < w') :
    mellin (DR * w) a₁ * mellin (DR * w') a₂ * mellin (DR * DC) (-a₁ - a₂) =
      mellin (w / DC) a₁ * mellin (w' / DC) a₂ := by
  unfold Blueprint.Analytic.mellin
  simp only [Real.log_mul hDR.ne' hw.ne', Real.log_mul hDR.ne' hw'.ne',
    Real.log_mul hDR.ne' hDC.ne', Real.log_div hw.ne' hDC.ne',
    Real.log_div hw'.ne' hDC.ne']
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Both the cutoff argument and its harmonic weight reindex exactly.
Only the removed shared factor must be nonzero; the field identities also
cover a vanishing remaining denominator. -/
theorem shared_cutoff_reindex (Ψ : ℝ → ℂ) (DR DC Z w : ℝ) (hDR : DR ≠ 0) :
    Ψ ((DR * w) / (Z * (DR * DC))) / ((DR * w : ℝ) : ℂ) =
      (DR : ℂ)⁻¹ * (Ψ (w / (Z * DC)) / (w : ℂ)) := by
  have harg : (DR * w) / (Z * (DR * DC)) = w / (Z * DC) := by
    calc
      _ = (DR * w) / (DR * (Z * DC)) := by congr 1; ring
      _ = (DR * DR⁻¹) * (w / (Z * DC)) := by simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by rw [mul_inv_cancel₀ hDR, one_mul]
  rw [harg]
  simp only [Complex.ofReal_mul, div_eq_mul_inv, mul_inv]
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.RootMultiples
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core

/-- Exact source-root set after dividing the roots divisible by D. -/
def strippedRoots (S : Finset ℤ) (D : ℕ) : Finset ℤ :=
  (S.filter (fun n => (D : ℤ) ∣ n)).image (fun n => n / (D : ℤ))

theorem mem_strippedRoots {S : Finset ℤ} {D : ℕ} (hD : D ≠ 0) (w : ℤ) :
    w ∈ strippedRoots S D ↔ (D : ℤ) * w ∈ S := by
  have hDZ : (D : ℤ) ≠ 0 := by exact_mod_cast hD
  constructor
  · intro hw
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hnS, hnD⟩ := Finset.mem_filter.mp hn
    simpa only [Int.mul_ediv_cancel' hnD] using hnS
  · intro hw
    apply Finset.mem_image.mpr
    refine ⟨(D : ℤ) * w, Finset.mem_filter.mpr ⟨hw, dvd_mul_right _ _⟩, ?_⟩
    exact Int.mul_ediv_cancel_left w hDZ

theorem strippedRoots_positive {S : Finset ℤ} {D : ℕ} (hD : 0 < D)
    (hS : ∀ n ∈ S, 0 < n) {w : ℤ} (hw : w ∈ strippedRoots S D) : 0 < w := by
  have hDZ : (0 : ℤ) < D := by exact_mod_cast hD
  exact (mul_pos_iff_of_pos_left hDZ).mp (hS _ ((mem_strippedRoots hD.ne' w).mp hw))

/-- A summand supported on multiples of D reindexes without any endpoint
rounding or extension of the finite source range. -/
theorem sum_strip_multiples {R : Type*} [AddCommMonoid R]
    (S : Finset ℤ) (D : ℕ) (hD : D ≠ 0) (f : ℤ → R)
    (hf : ∀ n ∈ S, ¬(D : ℤ) ∣ n → f n = 0) :
    (∑ n ∈ S, f n) = ∑ w ∈ strippedRoots S D, f ((D : ℤ) * w) := by
  have hDZ : (D : ℤ) ≠ 0 := by exact_mod_cast hD
  calc
    _ = ∑ n ∈ S.filter (fun n => (D : ℤ) ∣ n), f n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hd : (D : ℤ) ∣ n
      · simp only [hd, if_true]
      · simp only [hd, if_false, hf n hn hd]
    _ = _ := by
      symm
      unfold strippedRoots
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro n hn
        rw [Int.mul_ediv_cancel' (Finset.mem_filter.mp hn).2]
      · intro n hn m hm hnm
        have hnD := (Finset.mem_filter.mp hn).2
        have hmD := (Finset.mem_filter.mp hm).2
        have h := congrArg (fun w => (D : ℤ) * w) hnm
        simpa only [Int.mul_ediv_cancel' hnD, Int.mul_ediv_cancel' hmD] using h

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LabelSplit
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

abbrev UnsharedDraw {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) :=
  (g : P.Group) → {i : Fin (J + ell) // i ∈ unsharedSlots ν g} → P.Prime g

def sharedSource {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (g : P.Group) (i : Fin (J + ell)) (hi : ν.shared g i) :
    {j : Fin J // j ∈ sharedSlots ν g} :=
  ⟨Classical.choose hi, by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Classical.choose_spec hi).2⟩⟩

theorem slot_sharedSource {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (g : P.Group) (i : Fin (J + ell)) (hi : ν.shared g i) :
    ν.slot (sharedSource ν g i hi).val = i := (Classical.choose_spec hi).1

theorem sharedSource_slot {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (g : P.Group) (j : {j : Fin J // j ∈ sharedSlots ν g})
    (hi : ν.shared g (ν.slot j.val)) : sharedSource ν g (ν.slot j.val) hi = j := by
  apply Subtype.ext
  exact shared_slot_injective ν (slot_sharedSource ν g _ hi)

def assembleLabels {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (z : SharedDraw ν) (r : UnsharedDraw ν) : P.Labels (J + ell) := fun g i =>
  if hi : ν.shared g i then z ⟨g, sharedSource ν g i hi⟩
  else r g ⟨i, (mem_unsharedSlots ν g i).mpr hi⟩

theorem assembleLabels_shared {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (z : SharedDraw ν) (r : UnsharedDraw ν) (g : P.Group)
    (i : {i : Fin J // i ∈ sharedSlots ν g}) :
    assembleLabels ν z r g (ν.slot i.val) = z ⟨g, i⟩ := by
  have hi : ν.shared g (ν.slot i.val) := ⟨i.val, rfl, (Finset.mem_sdiff.mp i.property).2⟩
  rw [assembleLabels, dif_pos hi, sharedSource_slot]

theorem assembleLabels_unshared {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (z : SharedDraw ν) (r : UnsharedDraw ν) (g : P.Group)
    (i : {i : Fin (J + ell) // i ∈ unsharedSlots ν g}) :
    assembleLabels ν z r g i.val = r g i := by
  rw [assembleLabels, dif_neg ((mem_unsharedSlots ν g i.val).mp i.property)]

def labelSplit {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) :
    P.Labels (J + ell) ≃ SharedDraw ν × UnsharedDraw ν where
  toFun a := (sharedRestriction ν a, fun g i => a g i.val)
  invFun zr := assembleLabels ν zr.1 zr.2
  left_inv a := by
    funext g i
    dsimp [assembleLabels]
    split_ifs with hi
    · change a g (ν.slot (sharedSource ν g i hi).val) = a g i
      rw [slot_sharedSource]
    · rfl
  right_inv zr := by
    apply Prod.ext
    · funext j
      exact assembleLabels_shared ν zr.1 zr.2 j.1 j.2
    · funext g i
      exact assembleLabels_unshared ν zr.1 zr.2 g i

theorem sharedRestriction_assemble {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) (r : UnsharedDraw ν) :
    sharedRestriction ν (assembleLabels ν z r) = z := by
  funext j
  exact assembleLabels_shared ν z r j.1 j.2

theorem compatible_iff_sharedRestriction {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a b : P.Labels (J + ell)) :
    ν.compatible a b ↔ sharedRestriction ν a = sharedRestriction ν b := by
  constructor
  · intro hab
    funext j
    exact hab j.1 (ν.slot j.2.val)
      ⟨j.2.val, rfl, (Finset.mem_sdiff.mp j.2.property).2⟩
  · intro hab g i hi
    have h := congrFun hab ⟨g, sharedSource ν g i hi⟩
    change a g (ν.slot (sharedSource ν g i hi).val) =
      b g (ν.slot (sharedSource ν g i hi).val) at h
    simpa only [slot_sharedSource] using h

theorem compatible_assemble_iff {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z z' : SharedDraw ν) (r s : UnsharedDraw ν) :
    ν.compatible (assembleLabels ν z r) (assembleLabels ν z' s) ↔ z = z' := by
  rw [compatible_iff_sharedRestriction, sharedRestriction_assemble, sharedRestriction_assemble]

/-- Compatible endpoint lists share precisely one draw of every selected
shared coordinate; their remaining coordinates are independent. -/
theorem sum_compatible_labels {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) {R : Type*} [AddCommMonoid R]
    (f : P.Labels (J + ell) → P.Labels (J + ell) → R) :
    (∑ a, ∑ b, if ν.compatible a b then f a b else 0) =
      ∑ z : SharedDraw ν, ∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
        f (assembleLabels ν z r) (assembleLabels ν z s) := by
  rw [← (labelSplit ν).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro r hr
  rw [← (labelSplit ν).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ z' : SharedDraw ν, ∑ s : UnsharedDraw ν,
    if ν.compatible (assembleLabels ν z r) (assembleLabels ν z' s)
    then f (assembleLabels ν z r) (assembleLabels ν z' s) else 0) = _
  simp_rw [compatible_assemble_iff]
  rw [Finset.sum_comm]
  simp

theorem sum_compatible_labels_harmonic {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m)
    (f : P.Labels (J + ell) → P.Labels (J + ell) → ℂ) :
    (∑ a, ∑ b, if ν.compatible a b then (sharedLaw ν a : ℂ) * f a b else 0) =
      ∑ z : SharedDraw ν, (sharedDrawLaw ν z : ℂ) *
        ∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
          f (assembleLabels ν z r) (assembleLabels ν z s) := by
  rw [sum_compatible_labels]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← sharedDrawLaw_restriction, sharedRestriction_assemble]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.GoodSharedDraws
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

def GoodSharedDraw {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (n n' D : ℕ) (z : SharedDraw ν) : Prop :=
  ∀ i : SharedIndex ν, (z i).val ∉ sharedForbidden ν n n' D i (fun j => z j.val)

def sharedDrawProduct {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (z : SharedDraw ν) : ℕ := ∏ i : SharedIndex ν, (z i).val

theorem sharedDrawProduct_restriction {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) :
    sharedDrawProduct ν (sharedRestriction ν a) = sharedProduct ν a := by
  unfold sharedDrawProduct sharedRestriction sharedProduct
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro g hg
  exact (Finset.prod_subtype (sharedSlots ν g) (fun i => Iff.rfl)
    (fun i => (a g (ν.slot i)).val)).symm

theorem sharedProduct_assemble {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) (r : UnsharedDraw ν) :
    sharedProduct ν (assembleLabels ν z r) = sharedDrawProduct ν z := by
  rw [← sharedDrawProduct_restriction, sharedRestriction_assemble]

theorem goodSharedDraw_iff {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (n n' D : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0) (hD : D ≠ 0)
    (z : SharedDraw ν) :
    GoodSharedDraw ν n n' D z ↔
      (∀ i : SharedIndex ν, ¬(z i).val ∣ n ∧ ¬(z i).val ∣ n' ∧ ¬(z i).val ∣ D) ∧
        Function.Injective (fun i : SharedIndex ν => (z i).val) := by
  have hprime (i : SharedIndex ν) : (z i).val.Prime := P.prime i.1 _ (z i).property
  constructor
  · intro hz
    refine ⟨?_, ?_⟩
    · intro i
      have hi := hz i
      simp only [sharedForbidden, Finset.mem_union, not_or] at hi
      exact ⟨fun hd => hi.1.1.1 ((hprime i).mem_primeFactors hd hn),
        fun hd => hi.1.1.2 ((hprime i).mem_primeFactors hd hn'),
        fun hd => hi.1.2 ((hprime i).mem_primeFactors hd hD)⟩
    · intro i j hij
      by_contra hne
      apply hz i
      unfold sharedForbidden
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨⟨j, Ne.symm hne⟩, Finset.mem_univ _, hij.symm⟩
  · rintro ⟨hdiv, hinj⟩ i
    simp only [sharedForbidden, Finset.mem_union, not_or]
    refine ⟨⟨⟨fun hp => (hdiv i).1 (Nat.dvd_of_mem_primeFactors hp),
      fun hp => (hdiv i).2.1 (Nat.dvd_of_mem_primeFactors hp)⟩,
      fun hp => (hdiv i).2.2 (Nat.dvd_of_mem_primeFactors hp)⟩, ?_⟩
    rintro hp
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hp
    exact j.property (hinj heq)

theorem sharedDrawProduct_pos {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) : 0 < sharedDrawProduct ν z :=
  Finset.prod_pos (fun i hi => (P.prime i.1 _ (z i).property).pos)

theorem sharedDrawProduct_coprime {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) (n : ℕ)
    (hn : ∀ i : SharedIndex ν, ¬(z i).val ∣ n) : Nat.Coprime (sharedDrawProduct ν z) n := by
  apply Nat.Coprime.prod_left
  intro i hi
  exact (P.prime i.1 _ (z i).property).coprime_iff_not_dvd.mpr (hn i)

theorem goodSharedDraw_coprime {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (n n' D : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0) (hD : D ≠ 0)
    (z : SharedDraw ν) (hz : GoodSharedDraw ν n n' D z) :
    Nat.Coprime (sharedDrawProduct ν z) n ∧ Nat.Coprime (sharedDrawProduct ν z) n' ∧
      Nat.Coprime (sharedDrawProduct ν z) D := by
  have h := ((goodSharedDraw_iff ν n n' D hn hn' hD z).mp hz).1
  exact ⟨sharedDrawProduct_coprime ν z n (fun i => (h i).1),
    sharedDrawProduct_coprime ν z n' (fun i => (h i).2.1),
    sharedDrawProduct_coprime ν z D (fun i => (h i).2.2)⟩

theorem sharedProduct_counts_of_draw_injective (G : Blueprint.Analytic.PrimeGroups)
    {J ell m : ℕ} (ν : Pattern G.graph J ell m) (z : SharedDraw ν)
    (hz : Function.Injective (fun i : SharedIndex ν => (z i).val))
    (r : UnsharedDraw ν) (g : Fin G.size) :
    Blueprint.Analytic.omegaGroup G g (sharedDrawProduct ν z) = (sharedSlots ν g).card := by
  rw [← sharedProduct_assemble ν z r]
  unfold Blueprint.Analytic.omegaGroup
  rw [show G.primes g = G.graph.primes g from rfl, sharedProduct_group_filter]
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  dsimp only at hij
  rw [assembleLabels_shared ν z r g ⟨i, hi⟩,
    assembleLabels_shared ν z r g ⟨j, hj⟩] at hij
  have heq : (z ⟨g, ⟨i, hi⟩⟩).val = (z ⟨g, ⟨j, hj⟩⟩).val := by
    exact hij
  have h := hz heq
  exact congrArg (fun k : SharedIndex ν => k.2.val) h

theorem damping_sq_good_shared (P : Blueprint.Analytic.Geometry)
    (G : Blueprint.Analytic.PrimeGroups) (J m : ℕ)
    (A : Model P.graph G.graph J m) (ν : Pattern G.graph J P.ell m)
    (z : SharedDraw ν) (r : UnsharedDraw ν) (n n' D : ℕ)
    (hn : n ≠ 0) (hn' : n' ≠ 0) (hD : D ≠ 0)
    (hz : GoodSharedDraw ν n n' D z) :
    A.damping ((sharedDrawProduct ν z * n : ℕ) : ℤ) ^ 2 =
      P.q ^ ((Blueprint.Analytic.omega G n : ℤ) - ∑ g, (ν.t g : ℤ)) := by
  have hgood := (goodSharedDraw_iff ν n n' D hn hn' hD z).mp hz
  exact damping_sq_strip_of_counts P G J m A ν _ n
    (sharedDrawProduct_coprime ν z n (fun i => (hgood.1 i).1))
    (sharedProduct_counts_of_draw_injective G ν z hgood.2 r)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.StrippedPhysicalLists
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

def UnsharedPhysical {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (n : ℕ) (r : UnsharedDraw ν) : Prop :=
  ∀ g, Function.Injective (r g) ∧ ∀ i, (r g i).val ∣ n

/-- Once the shared primes avoid n, distinctness of the full list is exactly
distinctness of the remaining list. Shared primes already divide its root. -/
theorem physical_assemble_iff {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) (r : UnsharedDraw ν) (n : ℕ)
    (hz : Function.Injective (fun i : SharedIndex ν => (z i).val))
    (hn : ∀ i : SharedIndex ν, ¬(z i).val ∣ n) :
    P.physical (J + ell) ((sharedDrawProduct ν z * n : ℕ) : ℤ)
      (assembleLabels ν z r) ↔ UnsharedPhysical ν n r := by
  constructor
  · intro ha g
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply Subtype.ext
      apply (ha g).1
      simpa only [assembleLabels_unshared] using hij
    · intro i
      have ha' : P.physical (J + ell)
          ((sharedProduct ν (assembleLabels ν z r) * n : ℕ) : ℤ)
          (assembleLabels ν z r) := by
        simpa only [sharedProduct_assemble] using ha
      simpa only [assembleLabels_unshared] using
        unshared_label_dvd_strip ν (assembleLabels ν z r) n ha' g i.val
          ((mem_unsharedSlots ν g i.val).mp i.property)
  · intro hr g
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_cases hi : ν.shared g i <;> by_cases hj : ν.shared g j
      · rw [assembleLabels, dif_pos hi, assembleLabels, dif_pos hj] at hij
        have heq := hz (congrArg (fun p : P.Prime g => p.val) hij)
        have hslot := congrArg (fun k : SharedIndex ν => ν.slot k.2.val) heq
        simpa only [slot_sharedSource] using hslot
      · rw [assembleLabels, dif_pos hi, assembleLabels, dif_neg hj] at hij
        have hd := (hr g).2 ⟨j, (mem_unsharedSlots ν g j).mpr hj⟩
        rw [← hij] at hd
        exact False.elim (hn ⟨g, sharedSource ν g i hi⟩ hd)
      · rw [assembleLabels, dif_neg hi, assembleLabels, dif_pos hj] at hij
        have hd := (hr g).2 ⟨i, (mem_unsharedSlots ν g i).mpr hi⟩
        rw [hij] at hd
        exact False.elim (hn ⟨g, sharedSource ν g j hj⟩ hd)
      · rw [assembleLabels, dif_neg hi, assembleLabels, dif_neg hj] at hij
        exact congrArg Subtype.val ((hr g).1 hij)
    · intro i
      apply Int.natCast_dvd_natCast.mpr
      by_cases hi : ν.shared g i
      · rw [assembleLabels, dif_pos hi]
        apply dvd_mul_of_dvd_left
        exact Finset.dvd_prod_of_mem (fun k : SharedIndex ν => (z k).val)
          (Finset.mem_univ (⟨g, sharedSource ν g i hi⟩ : SharedIndex ν))
      · rw [assembleLabels, dif_neg hi]
        exact dvd_mul_of_dvd_right ((hr g).2 ⟨i, (mem_unsharedSlots ν g i).mpr hi⟩) _

theorem physical_assemble_good_iff {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) (r : UnsharedDraw ν) (n n' D : ℕ)
    (hn : n ≠ 0) (hn' : n' ≠ 0) (hD : D ≠ 0) (hz : GoodSharedDraw ν n n' D z) :
    P.physical (J + ell) ((sharedDrawProduct ν z * n : ℕ) : ℤ)
      (assembleLabels ν z r) ↔ UnsharedPhysical ν n r := by
  have h := (goodSharedDraw_iff ν n n' D hn hn' hD z).mp hz
  exact physical_assemble_iff ν z r n h.2 (fun i => (h.1 i).1)

theorem physical_assemble_good_right_iff {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) (r : UnsharedDraw ν) (n n' D : ℕ)
    (hn : n ≠ 0) (hn' : n' ≠ 0) (hD : D ≠ 0) (hz : GoodSharedDraw ν n n' D z) :
    P.physical (J + ell) ((sharedDrawProduct ν z * n' : ℕ) : ℤ)
      (assembleLabels ν z r) ↔ UnsharedPhysical ν n' r := by
  have h := (goodSharedDraw_iff ν n n' D hn hn' hD z).mp hz
  exact physical_assemble_iff ν z r n' h.2 (fun i => (h.1 i).2.1)

/-- Exact finite row identity after removing bad shared draws. The harmonic
factor is the one supplied by stripping the root's shared product. -/
theorem good_physical_row_sum {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (n n' D : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0) (hD : D ≠ 0)
    (f : P.Labels (J + ell) → P.Labels (J + ell) → ℂ) :
    (∑ a, ∑ b, if ν.compatible a b ∧
      GoodSharedDraw ν n n' D (sharedRestriction ν a) ∧
      P.physical (J + ell) ((sharedProduct ν a * n : ℕ) : ℤ) a ∧
      P.physical (J + ell) ((sharedProduct ν a * n' : ℕ) : ℤ) b
      then (sharedLaw ν a : ℂ) * f a b else 0) =
      ∑ z : SharedDraw ν, (sharedDrawLaw ν z : ℂ) *
        ∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
          if GoodSharedDraw ν n n' D z ∧ UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s
          then f (assembleLabels ν z r) (assembleLabels ν z s) else 0 := by
  have hnest : (∑ a, ∑ b, if ν.compatible a b ∧
      GoodSharedDraw ν n n' D (sharedRestriction ν a) ∧
      P.physical (J + ell) ((sharedProduct ν a * n : ℕ) : ℤ) a ∧
      P.physical (J + ell) ((sharedProduct ν a * n' : ℕ) : ℤ) b
      then (sharedLaw ν a : ℂ) * f a b else 0) =
    ∑ a, ∑ b, if ν.compatible a b then (sharedLaw ν a : ℂ) *
      (if GoodSharedDraw ν n n' D (sharedRestriction ν a) ∧
        P.physical (J + ell) ((sharedProduct ν a * n : ℕ) : ℤ) a ∧
        P.physical (J + ell) ((sharedProduct ν a * n' : ℕ) : ℤ) b
        then f a b else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases h : ν.compatible a b <;> simp [h]
  rw [hnest, sum_compatible_labels_harmonic]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  simp only [sharedRestriction_assemble, sharedProduct_assemble]
  by_cases hgood : GoodSharedDraw ν n n' D z
  · rw [physical_assemble_good_iff ν z r n n' D hn hn' hD hgood,
      physical_assemble_good_right_iff ν z s n n' D hn hn' hD hgood]
  · simp only [hgood, false_and, if_false]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.UnsharedMarks
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

def unsharedSlotEquiv {G : PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G.graph J ell m) (g : Fin G.size) :
    {i : Fin (J + ell) // i ∈ unsharedSlots ν g} ≃ Fin (ν.t g) :=
  Finset.equivFinOfCardEq (unshared_slot_count ν g)

def unsharedTupleEquiv {G : PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G.graph J ell m) : UnsharedDraw ν ≃ Tuple G ν.t where
  toFun r g j := r g ((unsharedSlotEquiv ν g).symm j)
  invFun z g i := z g (unsharedSlotEquiv ν g i)
  left_inv r := by funext g i; simp
  right_inv z := by funext g i; simp

theorem unsharedPhysical_tuple_iff {G : PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G.graph J ell m) (n : ℕ) (r : UnsharedDraw ν) :
    admissibleMarks G ν.t n (unsharedTupleEquiv ν r) ↔ UnsharedPhysical ν n r := by
  constructor
  · intro hr g
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply (unsharedSlotEquiv ν g).injective
      apply (hr g).1
      simpa only [unsharedTupleEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply] using hij
    · intro i
      simpa only [unsharedTupleEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply] using
        (hr g).2 (unsharedSlotEquiv ν g i)
  · intro hr g
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply (unsharedSlotEquiv ν g).symm.injective
      exact (hr g).1 hij
    · intro i
      exact (hr g).2 ((unsharedSlotEquiv ν g).symm i)

def unsharedCount {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (n : ℕ) : ℝ :=
  ∑ r : UnsharedDraw ν, if UnsharedPhysical ν n r then 1 else 0

def strippedDamping {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (n : ℕ) : ℝ :=
  P.q ^ ((omega G n : ℤ) - ∑ g, (ν.t g : ℤ))

def unsharedWeight {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (n : ℕ) : ℝ :=
  strippedDamping P ν n * ν.physicalTargetMass * unsharedCount ν n

theorem unsharedCount_nonneg {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (n : ℕ) : 0 ≤ unsharedCount ν n := by
  apply Finset.sum_nonneg
  intro r hr
  split_ifs <;> norm_num

theorem physicalTargetMass_nonneg {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (hV : ∀ g, 0 ≤ G.V g) :
    0 ≤ ν.physicalTargetMass :=
  Finset.prod_nonneg (fun g hg => zpow_nonneg (hV g) _)

theorem unsharedWeight_nonneg {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (n : ℕ)
    (hV : ∀ g, 0 ≤ G.graph.V g) : 0 ≤ unsharedWeight P ν n :=
  mul_nonneg (mul_nonneg (zpow_nonneg P.damping.1.le _) (physicalTargetMass_nonneg ν hV))
    (unsharedCount_nonneg ν n)

theorem unsharedWeight_eq_weightedMarks {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (n : ℕ) :
    (unsharedWeight P ν n : ℂ) = weightedMarks G P.q ν.t (fun _ => 1) n := by
  have hm : ν.physicalTargetMass = ∏ g, (mass G g)⁻¹ ^ ν.t g := by
    unfold Blueprint.Graph.Pattern.physicalTargetMass
    simp only [graph_mass, zpow_neg, zpow_natCast, inv_pow]
  have hc : (unsharedCount ν n : ℂ) =
      ∑ z : Tuple G ν.t, if admissibleMarks G ν.t n z then (1 : ℂ) else 0 := by
    unfold unsharedCount
    rw [Complex.ofReal_sum, ← (unsharedTupleEquiv ν).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro z hz
    have h := unsharedPhysical_tuple_iff ν n ((unsharedTupleEquiv ν).symm z)
    rw [(unsharedTupleEquiv ν).apply_symm_apply] at h
    by_cases hz : admissibleMarks G ν.t n z <;> simp [← h, hz]
  unfold unsharedWeight strippedDamping weightedMarks
  rw [hm, Complex.ofReal_mul, hc]

/-- The marked unshared-list weight has a fixed log-power bound. Its exponent
depends on the probe bound m and ell, and is independent of the lift depth J. -/
theorem eventual_unsharedWeight_bound (P : Geometry) (ell m : ℕ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (J : ℕ) (ν : Blueprint.Graph.Pattern G.graph J ell m) (n : ℕ),
        Admissible P x G → unsharedWeight P ν n ≤ L x ^ C := by
  obtain ⟨C, hC⟩ := mark_sup P (ell + m)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  intro G J ν n hG
  have hV (g : Fin G.size) : 0 ≤ G.graph.V g := by
    rw [graph_mass]
    exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).le
  have hb := hx G hG ν.t (fun _ => 1) 1
    (fun g => by dsimp [Blueprint.Graph.Pattern.t]; exact Nat.add_le_add_left (ν.bound g) ell)
    (by norm_num) (by intro z; simp) n
  rw [← unsharedWeight_eq_weightedMarks P ν n, Complex.norm_real,
    Real.norm_of_nonneg (unsharedWeight_nonneg P ν n hV)] at hb
  simpa using hb

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ListScales
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem admissible_count_le (P : Geometry) (G : PrimeGroups) (x : ℝ)
    (hG : Admissible P x G) : (G.size : ℝ) ≤ 2 * P.C₀ * T x := by
  have hcard : G.big.card + G.small.card = G.size := by
    simpa only [PrimeGroups.big, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G.small)
  have hR : (G.big.card : ℝ) + G.small.card = G.size := by exact_mod_cast hcard
  linarith [hG.1.2, hG.2.1.2]

theorem admissible_prime_upper (P : Geometry) (G : PrimeGroups) (x : ℝ)
    (hL : 1 ≤ L x) (hG : Admissible P x G) (g : Fin G.size) (p : ℕ)
    (hp : p ∈ G.primes g) : (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
  have h := hG.2.2.2.1 g p hp
  split_ifs at h with hs
  · exact h.2.trans (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le hL
        (le_of_lt (lt_trans P.ordered.2.2.1 P.ordered.2.2.2.1))))
  · exact h.2

theorem listProduct_log_le (P : Geometry) (G : PrimeGroups) (x : ℝ) (M : ℕ)
    (a : G.graph.Labels M) (hL : 1 ≤ L x) (hG : Admissible P x G) :
    Real.log (listProduct G.graph a) ≤ (M : ℝ) * G.size * L x ^ P.d := by
  have hp (g : Fin G.size) (i : Fin M) : 0 < ((a g i).val : ℝ) := by
    exact_mod_cast (G.prime g _ (a g i).property).pos
  have hlog (g : Fin G.size) (i : Fin M) : Real.log ((a g i).val : ℝ) ≤ L x ^ P.d := by
    apply (Real.log_le_log (hp g i) (admissible_prime_upper P G x hL hG g _ (a g i).property)).trans
    exact (Real.log_exp _).le
  unfold listProduct
  simp only [Nat.cast_prod]
  rw [Real.log_prod (fun g hg => (Finset.prod_pos (fun i hi => hp g i)).ne')]
  simp_rw [Real.log_prod (fun i hi => (hp _ i).ne')]
  calc
    _ ≤ ∑ g : Fin G.size, ∑ i : Fin M, L x ^ P.d :=
      Finset.sum_le_sum (fun g hg => Finset.sum_le_sum (fun i hi => hlog g i))
    _ = _ := by simp; ring

/-- Fixed list length only affects the threshold; every label product is subpower. -/
theorem eventual_listProduct_le (P : Geometry) (M : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ L x ∧
      ∀ (G : PrimeGroups), Admissible P x G →
        ∀ a : G.graph.Labels M, (listProduct G.graph a : ℝ) ≤ x ^ γ := by
  let β := 2 * (M : ℝ) * P.C₀
  have hβ : 0 ≤ β := by
    have hC₀ := P.positive.2.1
    dsimp [β]
    positivity
  have hβ1 : 0 < β + 1 := by linarith
  have hr : 0 < 1 - P.d := by linarith [P.ordered.2.2.2.2]
  have he := (Real.tendsto_log_atTop.eventually
    (eventual_log_le_rpow_mul (1 - P.d) (γ / (β + 1)) hr (div_pos hγ hβ1)))
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with x hx hxx
  refine ⟨hx.1, ?_⟩
  intro G hG a
  have hL : 0 < L x := lt_of_lt_of_le zero_lt_one hx.1
  have hT : 0 ≤ T x := Real.log_nonneg hx.1
  have hβc : β * (γ / (β + 1)) ≤ γ := by
    calc
      _ ≤ (β + 1) * (γ / (β + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hγ hβ1).le
      _ = γ := by field_simp
  have hpow : L x ^ (1 - P.d) * L x ^ P.d = L x := by
    rw [← Real.rpow_add hL]
    simp
  have hlog : Real.log (listProduct G.graph a) ≤ γ * L x := by
    calc
      _ ≤ (M : ℝ) * G.size * L x ^ P.d := listProduct_log_le P G x M a hx.1 hG
      _ ≤ β * T x * L x ^ P.d := by
        have hs := mul_le_mul_of_nonneg_left (admissible_count_le P G x hG) (Nat.cast_nonneg M : 0 ≤ (M : ℝ))
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
        simpa only [β, mul_assoc, mul_left_comm, mul_comm] using hs
      _ ≤ β * (γ / (β + 1) * L x ^ (1 - P.d)) * L x ^ P.d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hβ)
          (Real.rpow_nonneg hL.le _)
      _ = (β * (γ / (β + 1))) * (L x ^ (1 - P.d) * L x ^ P.d) := by ring
      _ = (β * (γ / (β + 1))) * L x := by rw [hpow]
      _ ≤ γ * L x := mul_le_mul_of_nonneg_right hβc hL.le
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hxx
  rw [Real.rpow_def_of_pos hxpos]
  have hdpos : 0 < (listProduct G.graph a : ℝ) := by exact_mod_cast listProduct_pos G.graph a
  calc
    _ = Real.exp (Real.log (listProduct G.graph a)) := (Real.exp_log hdpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [L, mul_comm] using hlog)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SharedRowBound
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic

def sharedDampingLoss (P : Geometry) (G : PrimeGroups) (J : ℕ) : ℝ :=
  P.q ^ (-((((J + P.ell) * G.size : ℕ) : ℤ)))

theorem omega_le_mul_right (G : PrimeGroups) (D n : ℕ) : omega G n ≤ omega G (D * n) := by
  apply Finset.sum_le_sum
  intro g hg
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
    dvd_mul_of_dvd_right (Finset.mem_filter.mp hp).2 D⟩

/-- This loss bound permits repeated or overlapping shared labels, so it
also controls all excluded draws before imposing physical distinctness. -/
theorem damping_sq_le_stripped (P : Geometry) (G : PrimeGroups) (J m : ℕ)
    (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (D n : ℕ) :
    A.damping ((D * n : ℕ) : ℤ) ^ 2 ≤ sharedDampingLoss P G J * strippedDamping P ν n := by
  rw [damping_sq_int]
  unfold sharedDampingLoss strippedDamping
  rw [← zpow_add₀ P.damping.1.ne']
  apply zpow_le_zpow_right_of_le_one₀ P.damping.1 P.damping.2.le
  have hω : (omega G n : ℤ) ≤ omega G (D * n) := by exact_mod_cast omega_le_mul_right G D n
  have ht : (0 : ℤ) ≤ ∑ g, (ν.t g : ℤ) := Finset.sum_nonneg (fun g hg => Int.natCast_nonneg _)
  omega

theorem sharedDampingLoss_le_log_power (P : Geometry) (G : PrimeGroups) (J : ℕ)
    (x : ℝ) (hL : 1 ≤ L x) (hG : Admissible P x G) :
    sharedDampingLoss P G J ≤ L x ^ ((-2 * Real.log P.q) * (J + P.ell : ℕ) * P.C₀) := by
  have hLpos : 0 < L x := by linarith
  have hlogq : Real.log P.q < 0 := Real.log_neg P.damping.1 P.damping.2
  have hβ : 0 ≤ (-Real.log P.q) * (J + P.ell : ℕ) :=
    mul_nonneg (neg_nonneg.mpr hlogq.le) (Nat.cast_nonneg _)
  have hs := mul_le_mul_of_nonneg_left (admissible_count_le P G x hG) hβ
  unfold sharedDampingLoss
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos P.damping.1, Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  push_cast
  change _ ≤ Real.log (L x) * _
  unfold T at hs
  convert hs using 1 <;> push_cast <;> ring

theorem unsharedPhysical_of_physical_assemble {G : PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G.graph J ell m) (z : SharedDraw ν) (r : UnsharedDraw ν)
    (n : ℕ) (ha : G.graph.physical (J + ell) ((sharedDrawProduct ν z * n : ℕ) : ℤ)
      (assembleLabels ν z r)) : UnsharedPhysical ν n r := by
  intro g
  refine ⟨?_, ?_⟩
  · intro i j hij
    apply Subtype.ext
    apply (ha g).1
    simpa only [assembleLabels_unshared] using hij
  · intro i
    have ha' : G.graph.physical (J + ell)
        ((sharedProduct ν (assembleLabels ν z r) * n : ℕ) : ℤ) (assembleLabels ν z r) := by
      simpa only [sharedProduct_assemble] using ha
    simpa only [assembleLabels_unshared] using
      unshared_label_dvd_strip ν (assembleLabels ν z r) n ha' g i.val
        ((mem_unsharedSlots ν g i.val).mp i.property)

/-- Actual physical endpoint row after removing the shared product. The
coefficient may depend on both unshared lists and on the fixed shared draw. -/
def physicalSharedRow {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (z : SharedDraw ν) (n n' : ℕ)
    (c : UnsharedDraw ν → UnsharedDraw ν → ℂ) : ℂ :=
  ((ν.physicalTargetMass ^ 2 * A.damping ((sharedDrawProduct ν z * n : ℕ) : ℤ) ^ 2 *
    A.damping ((sharedDrawProduct ν z * n' : ℕ) : ℤ) ^ 2 : ℝ) : ℂ) *
      ∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
        if G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * n : ℕ) : ℤ)
            (assembleLabels ν z r) ∧
          G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * n' : ℕ) : ℤ)
            (assembleLabels ν z s) then c r s else 0

theorem physicalSharedRow_norm_le {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (z : SharedDraw ν) (n n' : ℕ)
    (c : UnsharedDraw ν → UnsharedDraw ν → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ r s, ‖c r s‖ ≤ B) (hV : ∀ g, 0 ≤ G.graph.V g) :
    ‖physicalSharedRow A ν z n n' c‖ ≤
      B * sharedDampingLoss P G J ^ 2 * unsharedWeight P ν n * unsharedWeight P ν n' := by
  let f := fun r s =>
    if G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * n : ℕ) : ℤ)
        (assembleLabels ν z r) ∧
      G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * n' : ℕ) : ℤ)
        (assembleLabels ν z s) then c r s else 0
  have hpoint (r s : UnsharedDraw ν) : ‖f r s‖ ≤
      B * (if UnsharedPhysical ν n r then (1 : ℝ) else 0) *
        (if UnsharedPhysical ν n' s then (1 : ℝ) else 0) := by
    dsimp [f]
    by_cases hp : G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * n : ℕ) : ℤ)
        (assembleLabels ν z r) ∧
      G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * n' : ℕ) : ℤ)
        (assembleLabels ν z s)
    · have hr := unsharedPhysical_of_physical_assemble ν z r n hp.1
      have hs := unsharedPhysical_of_physical_assemble ν z s n' hp.2
      simpa only [← Nat.cast_mul, hp, hr, hs, true_and, if_true, mul_one] using hc r s
    · simp only [← Nat.cast_mul, hp, if_false, norm_zero]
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
  have hmass := physicalTargetMass_nonneg ν hV
  have hcount := unsharedCount_nonneg ν n
  have hcount' := unsharedCount_nonneg ν n'
  have hloss : 0 ≤ sharedDampingLoss P G J := zpow_nonneg P.damping.1.le _
  have hd : 0 ≤ strippedDamping P ν n := zpow_nonneg P.damping.1.le _
  have hd' : 0 ≤ strippedDamping P ν n' := zpow_nonneg P.damping.1.le _
  unfold physicalSharedRow
  change ‖((_ : ℝ) : ℂ) * (∑ r, ∑ s, f r s)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (ν.physicalTargetMass ^ 2 * A.damping ((sharedDrawProduct ν z * n : ℕ) : ℤ) ^ 2 *
        A.damping ((sharedDrawProduct ν z * n' : ℕ) : ℤ) ^ 2) *
          (B * unsharedCount ν n * unsharedCount ν n') := by gcongr
    _ ≤ (ν.physicalTargetMass ^ 2 * (sharedDampingLoss P G J * strippedDamping P ν n) *
        (sharedDampingLoss P G J * strippedDamping P ν n')) *
          (B * unsharedCount ν n * unsharedCount ν n') := by
      gcongr <;> apply damping_sq_le_stripped
    _ = _ := by unfold unsharedWeight; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointLists
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Sum physical-list endpoint moments using their harmonic mass. Repeated
products of different lists are retained; no injectivity of D is needed. -/
theorem endpoint_square_sum_lists :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
      ∀ (G : PrimeGroups) (x C τ η X : ℝ) (E : Endpoint),
        1 ≤ L x → EndpointBound x C τ η E → 1 ≤ X →
        ∀ {ι : Type*} (s : Finset ι) (D : ι → ℕ) (w : ι → ℝ),
          (∀ i ∈ s, 1 ≤ D i ∧ (D i : ℝ) ≤ X ∧
            (D i).primeFactors ⊆ Finset.univ.biUnion G.primes) →
          (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i / D i) ≤ 1 →
          (∑ i ∈ s, w i * ∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => D i ∣ n),
            ‖endpoint G x E n‖ ^ 2) ≤
              K * X * L x ^ (4 * C) * Real.log (4 * X) ^ c := by
  classical
  obtain ⟨c, K, hc, hK, hm⟩ := endpoint_square_sum_multiples
  refine ⟨c, K, hc, hK, ?_⟩
  intro G x C τ η X E hL hE hX ι s D w hD hw hmass
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < L x := by linarith
  have hlogX : 0 < Real.log (4 * X) := Real.log_pos (by linarith)
  have hrow (i : ι) (hi : i ∈ s) :
      (∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => D i ∣ n),
        ‖endpoint G x E n‖ ^ 2) ≤
          K * (X / D i) * L x ^ (4 * C) * Real.log (4 * X) ^ c := by
    obtain ⟨hDi, hDiX, hpr⟩ := hD i hi
    have hDR : 1 ≤ (D i : ℝ) := by exact_mod_cast hDi
    have hDpos : 0 < (D i : ℝ) := by linarith
    have harg : 1 < 4 * X / D i := (lt_div_iff₀ hDpos).mpr (by nlinarith)
    have hlogpos : 0 < Real.log (4 * X / D i) := Real.log_pos harg
    have hlogle : Real.log (4 * X / D i) ≤ Real.log (4 * X) :=
      Real.log_le_log (by positivity) (div_le_self (by positivity : 0 ≤ 4 * X) hDR)
    have hpow := Real.rpow_le_rpow hlogpos.le hlogle hc
    apply (hm G x C τ η X E (D i) hL hE hDi hDiX hpr).trans
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  let R := K * X * L x ^ (4 * C) * Real.log (4 * X) ^ c
  have hR : 0 ≤ R := by dsimp [R]; positivity
  calc
    _ ≤ ∑ i ∈ s, w i * (K * (X / D i) * L x ^ (4 * C) * Real.log (4 * X) ^ c) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (hw i hi))
    _ = R * ∑ i ∈ s, w i / D i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [R]
      ring
    _ ≤ R * 1 := mul_le_mul_of_nonneg_left hmass hR
    _ = _ := mul_one _

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.PhysicalNorms
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem graph_dyad_positive {X : ℝ} (hX : 1 ≤ X) {n : ℤ}
    (hn : n ∈ Blueprint.Graph.dyad X) : 0 < n := by
  have hlo : X ≤ (n : ℝ) := Int.ceil_le.mp (Finset.mem_Ico.mp hn).1
  have hnR : (0 : ℝ) < n := by linarith
  exact_mod_cast hnR

theorem graph_dyad_nat_mem {X : ℝ} (hX : 1 ≤ X) {n : ℤ}
    (hn : n ∈ Blueprint.Graph.dyad X) : n.toNat ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ := by
  have hn0 := (graph_dyad_positive hX hn).le
  have hcast : (n.toNat : ℝ) = n := by
    exact_mod_cast Int.toNat_of_nonneg hn0
  have hlo : X ≤ (n : ℝ) := Int.ceil_le.mp (Finset.mem_Ico.mp hn).1
  have hhi : (n : ℝ) < 2 * X := Int.lt_ceil.mp (Finset.mem_Ico.mp hn).2
  exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by rwa [hcast]),
    Nat.le_floor (by rw [hcast]; exact hhi.le)⟩

theorem physical_dyad_square_sum (G : PrimeGroups) (M : ℕ) (X : ℝ)
    (a : G.graph.Labels M) (hX : 1 ≤ X) (f : ℕ → ℂ) :
    (∑ n ∈ (Blueprint.Graph.dyad X).filter (fun n => G.graph.physical M n a),
      ‖f n.toNat‖ ^ 2) ≤
      ∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => listProduct G.graph a ∣ n),
        ‖f n‖ ^ 2 := by
  classical
  let I := (Blueprint.Graph.dyad X).filter (fun n => G.graph.physical M n a)
  have hinj : Set.InjOn Int.toNat (I : Set ℤ) := by
    intro n hn m hm heq
    have hn0 := (graph_dyad_positive hX (Finset.mem_filter.mp hn).1).le
    have hm0 := (graph_dyad_positive hX (Finset.mem_filter.mp hm).1).le
    have h := congrArg (fun v : ℕ => (v : ℤ)) heq
    simpa only [Int.toNat_of_nonneg hn0, Int.toNat_of_nonneg hm0] using h
  have hsub : I.image Int.toNat ⊆
      (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => listProduct G.graph a ∣ n) := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hnd, hnp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨graph_dyad_nat_mem hX hnd,
      physical_listProduct_dvd G.graph a (graph_dyad_positive hX hnd).le hnp⟩
  calc
    _ = ∑ v ∈ I.image Int.toNat, ‖f v‖ ^ 2 := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v hv hnot => sq_nonneg _)

/-- Endpoint moment bound in the actual graph state measure. The moment constants
do not depend on the number of marks, probes, or groups. -/
theorem physical_endpoint_square_sum :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
      ∀ (G : PrimeGroups) (x C τ η X : ℝ) (E : Endpoint),
        1 ≤ L x → EndpointBound x C τ η E → 1 ≤ X →
        (∀ g, 0 < mass G g) →
        ∀ (F : Blueprint.Graph.FixedData) (J m : ℕ)
          (A : Blueprint.Graph.Model F G.graph J m),
          (∀ a : A.Labels, (listProduct G.graph a : ℝ) ≤ X) →
          (∑ z ∈ (Blueprint.Graph.dyad X).product Finset.univ,
            A.stateMass z * ‖endpoint G x E z.1.toNat‖ ^ 2) ≤
              K * X * L x ^ (4 * C) * Real.log (4 * X) ^ c := by
  obtain ⟨c, K, hc, hK, hm⟩ := endpoint_square_sum_lists
  refine ⟨c, K, hc, hK, ?_⟩
  intro G x C τ η X E hL hE hX hV F J m A hD
  have hVG (g : G.graph.Group) : 0 < G.graph.V g := by
    simpa only [graph_mass] using hV g
  let s := (Finset.univ : Finset A.Labels).filter (fun a => ∀ g, Function.Injective (a g))
  have hbound := hm G x C τ η X E hL hE hX s
    (fun a => listProduct G.graph a) (fun _ => G.graph.markMass (J + F.ell))
    (fun a ha => ⟨listProduct_pos G.graph a,
      hD a, listProduct_primeFactors G.graph a (Finset.mem_filter.mp ha).2⟩)
    (fun a ha => markMass_nonneg G.graph _ hVG)
    (physical_list_harmonic_mass G.graph _ hVG)
  apply le_trans ?_ hbound
  simp only [Finset.product_eq_sprod]
  rw [Finset.sum_product (Blueprint.Graph.dyad X) (Finset.univ : Finset A.Labels)
    (fun z : ℤ × A.Labels => A.stateMass z * ‖endpoint G x E z.1.toNat‖ ^ 2),
    Finset.sum_comm]
  dsimp only [s]
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hinj : ∀ g, Function.Injective (a g)
  · rw [if_pos hinj]
    calc
      _ = G.graph.markMass (J + F.ell) *
          ∑ n ∈ (Blueprint.Graph.dyad X).filter (fun n => G.graph.physical (J + F.ell) n a),
            ‖endpoint G x E n.toNat‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        simp only [Blueprint.Graph.Model.stateMass]
        split_ifs <;> simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (physical_dyad_square_sum G _ X a hX (endpoint G x E))
        (markMass_nonneg G.graph _ hVG)
  · rw [if_neg hinj]
    have hnot (n : ℤ) : ¬ G.graph.physical (J + F.ell) n a := by
      intro hp
      exact hinj (fun g => (hp g).1)
    simp only [Blueprint.Graph.Model.stateMass, hnot, if_false, zero_mul, Finset.sum_const_zero,
      le_refl]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.PhysicalNormTheorem
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem physical_group_count_ge (G : Blueprint.Graph.PrimeGroups) {M : ℕ}
    {n : ℤ} (a : G.Labels M) (ha : G.physical M n a) (g : G.Group) :
    M ≤ G.omegaGroup g n := by
  classical
  let s := (G.primes g).filter (fun p : ℕ => (p : ℤ) ∣ n)
  let f (i : Fin M) : {p : ℕ // p ∈ s} :=
    ⟨(a g i).val, Finset.mem_filter.mpr ⟨(a g i).property, (ha g).2 i⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hval : (a g i).val = (a g j).val :=
      congrArg (fun p : {p : ℕ // p ∈ s} => p.val) hij
    exact (ha g).1 (Subtype.ext hval)
  simpa only [Fintype.card_fin, Fintype.card_coe, s,
    Blueprint.Graph.PrimeGroups.omegaGroup] using Fintype.card_le_of_injective f hf

theorem physical_omega_ge (G : Blueprint.Graph.PrimeGroups) {M : ℕ}
    {n : ℤ} (a : G.Labels M) (ha : G.physical M n a) : M * G.count ≤ G.omega n := by
  have h := Finset.sum_le_sum (fun g (hg : g ∈ Finset.univ) => physical_group_count_ge G a ha g)
  simpa only [Blueprint.Graph.PrimeGroups.omega, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm] using h

theorem physical_damping_le_one {F : Blueprint.Graph.FixedData}
    {G : Blueprint.Graph.PrimeGroups} {J m : ℕ} (A : Blueprint.Graph.Model F G J m)
    {n : ℤ} (a : A.Labels) (ha : G.physical (J + F.ell) n a) : A.damping n ≤ 1 := by
  have h := physical_omega_ge G a ha
  have hR : ((J + F.ell : ℕ) : ℝ) * G.count ≤ (G.omega n : ℝ) := by exact_mod_cast h
  apply Real.rpow_le_one F.q_pos.le F.q_lt.le
  push_cast at hR ⊢
  linarith

def liftedEndpoint {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m) (x : ℝ) (E : Endpoint) (t : ℝ)
    (n : ℤ) : ℂ := mellin n t * endpoint G x E n.toNat * (A.damping n : ℂ)

theorem liftedEndpoint_norm_le {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m) (x : ℝ) (E : Endpoint) (t : ℝ)
    {n : ℤ} (a : A.Labels) (ha : G.graph.physical (J + P.ell) n a) :
    ‖liftedEndpoint A x E t n‖ ≤ ‖endpoint G x E n.toNat‖ := by
  have hd : 0 ≤ A.damping n := Real.rpow_nonneg P.damping.1.le _
  simp only [liftedEndpoint, norm_mul, norm_mellin, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hd]
  exact mul_le_of_le_one_right (norm_nonneg _) (physical_damping_le_one A a ha)

/-- The physical endpoint norm exponent is chosen before J and the probe bound. -/
theorem eventual_physical_endpoint_norm (P : Geometry) (C : ℝ) :
    ∃ C₃ : ℝ, ∀ (J m : ℕ) (γ : ℝ), 0 < γ →
      ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups)
        (A : Blueprint.Graph.Model P.graph G.graph J m) (X τ η : ℝ) (E : Endpoint)
        (f : A.State → ℂ),
        Admissible P x G → EndpointBound x C τ η E →
        x ^ γ ≤ X → X ≤ x ^ (2 : ℕ) →
        (∀ n ∈ Blueprint.Graph.dyad X, ∀ a : A.Labels,
          G.graph.physical (J + P.ell) n a → ‖f (n, a)‖ ≤ ‖endpoint G x E n.toNat‖) →
        A.normOn ((Blueprint.Graph.dyad X).product Finset.univ) f ≤
          Real.sqrt X * L x ^ C₃ := by
  obtain ⟨c, K, hc, hK, hm⟩ := physical_endpoint_square_sum
  let R := Real.log 4 + 2
  have hR : 0 < R := by dsimp [R]; positivity
  let K₀ := K * R ^ c
  have hK₀ : 0 < K₀ := mul_pos hK (Real.rpow_pos_of_pos hR c)
  refine ⟨2 * C + c / 2 + 1, ?_⟩
  intro J m γ hγ
  filter_upwards [eventual_listProduct_le P (J + P.ell) γ hγ,
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop K₀] with x hx hxx hKx
  intro G A X τ η E f hG hE hXlo hXhi hf
  have hL : 0 < L x := by linarith [hx.1]
  have hxpos : 0 < x := by linarith
  have hX : 1 ≤ X := (Real.one_le_rpow hxx hγ.le).trans hXlo
  have hXpos : 0 < X := by linarith
  have hsum := hm G x C τ η X E hx.1 hE hX
    (fun g => lt_of_lt_of_le P.positive.2.2.1 (hG.2.2.1 g).1)
    P.graph J m A (fun a => (hx.2 G hG a).trans hXlo)
  have hdom : (∑ z ∈ (Blueprint.Graph.dyad X).product Finset.univ,
      A.stateMass z * ‖f z‖ ^ 2) ≤
      ∑ z ∈ (Blueprint.Graph.dyad X).product Finset.univ,
        A.stateMass z * ‖endpoint G x E z.1.toNat‖ ^ 2 := by
    apply Finset.sum_le_sum
    rintro ⟨n, a⟩ hz
    have hn := (Finset.mem_product.mp hz).1
    by_cases hp : G.graph.physical (J + P.ell) n a
    · apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf n hn a hp) 2)
      simpa only [Blueprint.Graph.Model.stateMass, if_pos hp] using
        markMass_nonneg G.graph (J + P.ell)
          (fun g => by rw [graph_mass]; exact lt_of_lt_of_le P.positive.2.2.1 (hG.2.2.1 g).1)
    · simp only [Blueprint.Graph.Model.stateMass, if_neg hp, zero_mul, le_refl]
  have hlogX : Real.log X ≤ 2 * L x := by
    apply (Real.log_le_log hXpos hXhi).trans
    simp [L, Real.log_pow]
  have hlog : Real.log (4 * X) ≤ R * L x := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hXpos.ne']
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h := mul_le_mul_of_nonneg_left hx.1 hlog4
    dsimp [R]
    nlinarith
  have hlogpow : Real.log (4 * X) ^ c ≤ R ^ c * L x ^ c := by
    calc
      _ ≤ (R * L x) ^ c := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hc
      _ = _ := Real.mul_rpow hR.le hL.le
  have hKpow : K₀ ≤ L x ^ (2 : ℕ) := by
    have hKx' : K₀ ≤ L x := hKx
    nlinarith [hx.1, hKx']
  have hmain : K * X * L x ^ (4 * C) * Real.log (4 * X) ^ c ≤
      X * L x ^ (4 * C + c + 2) := by
    calc
      _ ≤ K * X * L x ^ (4 * C) * (R ^ c * L x ^ c) :=
        mul_le_mul_of_nonneg_left hlogpow (by positivity)
      _ = K₀ * X * L x ^ (4 * C + c) := by
        rw [Real.rpow_add hL]; dsimp [K₀]; ring
      _ ≤ L x ^ (2 : ℕ) * X * L x ^ (4 * C + c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKpow hXpos.le) (by positivity)
      _ = _ := by rw [Real.rpow_add hL (4 * C + c) 2, Real.rpow_two]; ring
  change Real.sqrt _ ≤ _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hexp : (2 * C + c / 2 + 1) * (2 : ℝ) = 4 * C + c + 2 := by ring
  rw [mul_pow, Real.sq_sqrt hXpos.le,
    ← Real.rpow_mul_natCast hL.le (2 * C + c / 2 + 1) 2]
  simp only [Nat.cast_ofNat]
  rw [hexp]
  exact hdom.trans (hsum.trans hmain)

theorem eventual_liftedEndpoint_norm (P : Geometry) (C : ℝ) :
    ∃ C₃ : ℝ, ∀ (J m : ℕ) (γ : ℝ), 0 < γ →
      ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups)
        (A : Blueprint.Graph.Model P.graph G.graph J m) (X τ η : ℝ) (E : Endpoint) (t : ℝ),
        Admissible P x G → EndpointBound x C τ η E →
        x ^ γ ≤ X → X ≤ x ^ (2 : ℕ) →
        A.normOn ((Blueprint.Graph.dyad X).product Finset.univ)
          (fun z => liftedEndpoint A x E t z.1) ≤ Real.sqrt X * L x ^ C₃ := by
  obtain ⟨C₃, hC₃⟩ := eventual_physical_endpoint_norm P C
  refine ⟨C₃, ?_⟩
  intro J m γ hγ
  filter_upwards [hC₃ J m γ hγ] with x hx
  intro G A X τ η E t hG hE hXlo hXhi
  exact hx G A X τ η E _ hG hE hXlo hXhi
    (fun n hn a ha => liftedEndpoint_norm_le A x E t a ha)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SharedRootPairing
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

/-- A scalar may still depend on the original source root and full edge
product. The cutoff will only be separated after this exact reindexing. -/
def gatedPatternTerm {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (T : Finset ℤ) (f g : ℤ → ℂ) (weight : ℤ → ℕ → ℂ)
    (n : ℤ) (a b : A.Labels) : ℂ :=
  weight n (ν.D a u) * star (f n) * (P.markMass (J + F.ell) : ℂ) *
    (if patternTarget A ν u n a ∈ T then
      g (patternTarget A ν u n a) *
        physicalPatternBody A ν u n (patternTarget A ν u n a) a b else 0)

theorem gatedPatternTerm_zero_incompatible {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (T : Finset ℤ) (f g : ℤ → ℂ) (weight : ℤ → ℕ → ℂ)
    (n : ℤ) (a b : A.Labels) (h : ¬ν.compatible a b) :
    gatedPatternTerm A ν u T f g weight n a b = 0 := by
  simp [gatedPatternTerm, physicalPatternBody, h]

theorem sum_gatedPatternTerm_labels {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (T : Finset ℤ) (f g : ℤ → ℂ) (weight : ℤ → ℕ → ℂ) (n : ℤ) :
    (∑ a : A.Labels, ∑ b : A.Labels, gatedPatternTerm A ν u T f g weight n a b) =
      ∑ z : SharedDraw ν, ∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
        gatedPatternTerm A ν u T f g weight n
          (assembleLabels ν z r) (assembleLabels ν z s) := by
  rw [← sum_compatible_labels]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hc : ν.compatible a b
  · simp only [hc, if_true]
  · simp only [hc, if_false, gatedPatternTerm_zero_incompatible A ν u T f g weight n a b hc]

theorem gatedPatternTerm_zero_not_shared_multiple {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (T : Finset ℤ) (f g : ℤ → ℂ) (weight : ℤ → ℕ → ℂ)
    (n : ℤ) (hn : 0 ≤ n) (z : SharedDraw ν) (r s : UnsharedDraw ν)
    (hd : ¬(sharedDrawProduct ν z : ℤ) ∣ n) :
    gatedPatternTerm A ν u T f g weight n
      (assembleLabels ν z r) (assembleLabels ν z s) = 0 := by
  have hp : ¬P.physical (J + F.ell) n (assembleLabels ν z r) := by
    intro hp
    have hdiv := physical_sharedProduct_dvd ν (assembleLabels ν z r) hn hp
    rw [sharedProduct_assemble] at hdiv
    apply hd
    have hdivZ := Int.natCast_dvd_natCast.mpr hdiv
    simpa only [Int.toNat_of_nonneg hn] using hdivZ
  simp [gatedPatternTerm, physicalPatternBody, hp]

/-- Compatible lists force the source root to be divisible by their shared
product. This is an exact finite sum, with no discarded configurations. -/
theorem sum_shared_pattern_roots {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (S T : Finset ℤ) (hS : ∀ n ∈ S, 0 ≤ n)
    (f g : ℤ → ℂ) (weight : ℤ → ℕ → ℂ) :
    (∑ n ∈ S, ∑ a : A.Labels, ∑ b : A.Labels,
      gatedPatternTerm A ν u T f g weight n a b) =
      ∑ z : SharedDraw ν, ∑ w ∈ strippedRoots S (sharedDrawProduct ν z),
        ∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
          gatedPatternTerm A ν u T f g weight ((sharedDrawProduct ν z : ℤ) * w)
            (assembleLabels ν z r) (assembleLabels ν z s) := by
  simp_rw [sum_gatedPatternTerm_labels]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  apply sum_strip_multiples S (sharedDrawProduct ν z) (sharedDrawProduct_pos ν z).ne'
  intro n hn hnd
  apply Finset.sum_eq_zero
  intro r hr
  apply Finset.sum_eq_zero
  intro s hs
  exact gatedPatternTerm_zero_not_shared_multiple A ν u T f g weight n (hS n hn) z r s hnd

/-- The actual graph pairing has now been reindexed by the shared harmonic
coordinates and exact divided source roots. A scalar cutoff can be inserted
in gatedPatternTerm before its logarithmic Fourier separation. -/
theorem pairing_shared_root_expansion {P : Blueprint.Analytic.Geometry}
    {G : Blueprint.Analytic.PrimeGroups} {J m : ℕ}
    (A : Model P.graph G.graph J m) (hV : ∀ g, G.graph.V g ≠ 0)
    (X : ℝ) (hX : 1 ≤ X) (T : Finset ℤ) (f g : ℤ → ℂ) :
    A.pairing X (T.product Finset.univ) f (fun z => g z.1) =
      ∑ v : Fin A.patternCount, ∑ u : FreeDraw (A.pattern v),
        (freeDrawLaw (A.pattern v) u : ℂ) *
          ∑ z : SharedDraw (A.pattern v),
            ∑ w ∈ strippedRoots (dyad X) (sharedDrawProduct (A.pattern v) z),
              ∑ r : UnsharedDraw (A.pattern v), ∑ s : UnsharedDraw (A.pattern v),
                gatedPatternTerm A (A.pattern v)
                  (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV))
                  T f g (fun _ _ => 1) ((sharedDrawProduct (A.pattern v) z : ℤ) * w)
                  (assembleLabels (A.pattern v) z r) (assembleLabels (A.pattern v) z s) := by
  rw [pairing_shift_expansion A hV X T f g]
  have hraw : (∑ n ∈ dyad X, ∑ v : Fin A.patternCount,
      ∑ u : FreeDraw (A.pattern v), ∑ a : A.Labels, ∑ b : A.Labels,
        (freeDrawLaw (A.pattern v) u : ℂ) * star (f n) *
          (G.graph.markMass (J + P.ell) : ℂ) *
            (if patternTarget A (A.pattern v)
              (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) n a ∈ T
            then g (patternTarget A (A.pattern v)
              (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) n a) *
              physicalPatternBody A (A.pattern v)
                (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) n
                (patternTarget A (A.pattern v)
                  (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) n a) a b
            else 0)) =
        ∑ n ∈ dyad X, ∑ v : Fin A.patternCount, ∑ u : FreeDraw (A.pattern v),
          (freeDrawLaw (A.pattern v) u : ℂ) *
            ∑ a : A.Labels, ∑ b : A.Labels,
              gatedPatternTerm A (A.pattern v)
                (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV))
                T f g (fun _ _ => 1) n a b := by
    simp only [gatedPatternTerm, one_mul, Finset.mul_sum, mul_assoc]
  rw [hraw, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.mul_sum]
  congr 1
  exact sum_shared_pattern_roots A (A.pattern v)
    (assembleAux (A.pattern v) u (unusedAuxDraw (A.pattern v) hV)) (dyad X) T
    (fun n hn => (graph_dyad_positive hX hn).le) f g (fun _ _ => 1)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.Schur
section
noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Erdos821.P5Core

/-- The elementary real Schur estimate for a symmetric nonnegative finite kernel. -/
theorem symmetric_row_quadratic_bound {ι : Type*} (s : Finset ι)
    (w : ι → ι → ℝ) (a : ι → ℝ) (R : ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, w i j = w j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, w i j ≤ R) :
    ∑ i ∈ s, ∑ j ∈ s, w i j * a i * a j ≤ R * ∑ i ∈ s, a i ^ 2 := by
  have hswap : ∑ i ∈ s, ∑ j ∈ s, w i j * a j ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, w i j * a i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j hj i hi]
  calc
    _ ≤ (∑ i ∈ s, ∑ j ∈ s, w i j * (a i ^ 2 + a j ^ 2)) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro j hj
      have hab : a i * a j ≤ (a i ^ 2 + a j ^ 2) / 2 := by
        nlinarith only [sq_nonneg (a i - a j)]
      have h := mul_le_mul_of_nonneg_left hab (hw i hi j hj)
      nlinarith only [h]
    _ = ∑ i ∈ s, (∑ j ∈ s, w i j) * a i ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hswap]
      simp_rw [← Finset.sum_mul]
      ring
    _ ≤ ∑ i ∈ s, R * a i ^ 2 := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A Gram row bound controls every finite linear combination. -/
theorem norm_linear_combination_sq_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (f : ι → H) (a : ι → ℂ) (R : ℝ)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, ‖⟪f i, f j⟫_ℂ‖ ≤ R) :
    ‖∑ i ∈ s, a i • f i‖ ^ 2 ≤ R * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have hexpand : ‖∑ i ∈ s, a i • f i‖ ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, star (a i) * a j * ⟪f i, f j⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, mul_assoc]
    rfl
  have hschur := symmetric_row_quadratic_bound s (fun i j => ‖⟪f i, f j⟫_ℂ‖)
    (fun i => ‖a i‖) R (fun _ _ _ _ => norm_nonneg _)
    (fun i _ j _ => norm_inner_symm _ _) hrow
  calc
    _ = _ := hexpand
    _ ≤ ‖∑ i ∈ s, ∑ j ∈ s, star (a i) * a j * ⟪f i, f j⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖star (a i) * a j * ⟪f i, f j⟫_ℂ‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ = ∑ i ∈ s, ∑ j ∈ s, ‖⟪f i, f j⟫_ℂ‖ * ‖a i‖ * ‖a j‖ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [norm_mul, norm_star]
      ring
    _ ≤ _ := hschur

/-- Duality turns the Gram row estimate into a bound for all sampled inner products. -/
theorem gram_bessel_bound {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (f : ι → H) (x : H) (R : ℝ)
    (hR : 0 ≤ R) (hrow : ∀ i ∈ s, ∑ j ∈ s, ‖⟪f i, f j⟫_ℂ‖ ≤ R) :
    ∑ i ∈ s, ‖⟪f i, x⟫_ℂ‖ ^ 2 ≤ R * ‖x‖ ^ 2 := by
  let a := fun i => ⟪f i, x⟫_ℂ
  let g := ∑ i ∈ s, a i • f i
  let S := ∑ i ∈ s, ‖a i‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsquare (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    have h : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.star_def, mul_comm, Complex.ofReal_pow] using Complex.mul_conj' z
    rw [h, Complex.ofReal_re]
  have hinner : (⟪g, x⟫_ℂ).re = S := by
    simp only [g, S, sum_inner, inner_smul_left]
    change (∑ i ∈ s, star (a i) * a i).re = ∑ i ∈ s, ‖a i‖ ^ 2
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => hsquare (a i))
  have hnorm : ‖g‖ ^ 2 ≤ R * S := norm_linear_combination_sq_le s f a R hrow
  have hcs : S ≤ ‖g‖ * ‖x‖ := by
    rw [← hinner]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hcs2 : S ^ 2 ≤ ‖g‖ ^ 2 * ‖x‖ ^ 2 := by
    have h := pow_le_pow_left₀ hS hcs 2
    simpa only [mul_pow] using h
  have hsq : S ^ 2 ≤ (R * S) * ‖x‖ ^ 2 := hcs2.trans
    (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
  by_cases hzero : S = 0
  · change S ≤ R * ‖x‖ ^ 2
    rw [hzero]
    positivity
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    change S ≤ R * ‖x‖ ^ 2
    nlinarith only [hsq, hpos]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MellinVectors
section
noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem mellin_add (n t u : ℝ) : mellin n (t + u) = mellin n t * mellin n u := by
  simp [Blueprint.Analytic.mellin, add_mul, mul_add, Complex.exp_add]

@[simp] theorem star_mellin (n t : ℝ) : star (mellin n t) = mellin n (-t) := by
  simp [Blueprint.Analytic.mellin, Complex.star_def, ← Complex.exp_conj]

theorem mellin_sub (n t u : ℝ) : mellin n (t - u) = mellin n t * star (mellin n u) := by
  rw [sub_eq_add_neg, mellin_add, star_mellin]

def dpVector (I : Finset ℕ) (c : ℕ → ℂ) : EuclideanSpace ℂ ↥I :=
  WithLp.toLp 2 (fun n : ↥I => c n.val)

def mellinVector (I : Finset ℕ) (t : ℝ) : EuclideanSpace ℂ ↥I :=
  dpVector I (fun n => star (Blueprint.Analytic.mellin n t))

theorem dpVector_norm_sq (I : Finset ℕ) (c : ℕ → ℂ) :
    ‖dpVector I c‖ ^ 2 = sqNorm I c := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ n : ↥I, ‖c n.val‖ ^ 2) = ∑ n ∈ I, ‖c n‖ ^ 2
  exact (Finset.sum_subtype I (by simp) (fun n => ‖c n‖ ^ 2)).symm

theorem dpVector_inner (I : Finset ℕ) (c d : ℕ → ℂ) :
    ⟪dpVector I c, dpVector I d⟫_ℂ = ∑ n ∈ I, d n * star (c n) := by
  change (∑ n : ↥I, d n.val * star (c n.val)) = ∑ n ∈ I, d n * star (c n)
  exact (Finset.sum_subtype I (by simp) (fun n => d n * star (c n))).symm

theorem mellinVector_sample (I : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ⟪mellinVector I t, dpVector I c⟫_ℂ = dp I c t := by
  rw [mellinVector, dpVector_inner]
  simp only [star_star, dp]

theorem mellinVector_gram (I : Finset ℕ) (t u : ℝ) :
    ⟪mellinVector I t, mellinVector I u⟫_ℂ = dp I (fun _ => 1) (t - u) := by
  rw [mellinVector, mellinVector, dpVector_inner]
  simp only [star_star, dp, one_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [mellin_sub]
  ring

def extendCoefficients (s : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ s then c n else 0

theorem dp_extend (s I : Finset ℕ) (c : ℕ → ℂ) (hSI : s ⊆ I) (t : ℝ) :
    dp I (extendCoefficients s c) t = dp s c t := by
  classical
  unfold dp
  calc
    _ = ∑ n ∈ s, extendCoefficients s c n * mellin n t :=
      (Finset.sum_subset hSI (fun n _ hn => by simp [extendCoefficients, hn])).symm
    _ = _ := Finset.sum_congr rfl (fun n hn => by simp [extendCoefficients, hn])

theorem sqNorm_extend (s I : Finset ℕ) (c : ℕ → ℂ) (hSI : s ⊆ I) :
    sqNorm I (extendCoefficients s c) = sqNorm s c := by
  classical
  unfold sqNorm
  calc
    _ = ∑ n ∈ s, ‖extendCoefficients s c n‖ ^ 2 :=
      (Finset.sum_subset hSI (fun n _ hn => by simp [extendCoefficients, hn])).symm
    _ = _ := Finset.sum_congr rfl (fun n hn => by simp [extendCoefficients, hn])

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LiftedSharedRow
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

def harmonicCutoff (Ψ : ℝ → ℂ) (Z : ℝ) (n : ℤ) (D : ℕ) : ℂ :=
  Ψ ((n : ℝ) / (Z * (D : ℝ))) / (n : ℂ)

def strippedLiftScalar (G : Blueprint.Analytic.PrimeGroups) (x Z a₁ a₂ : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (w w' D : ℕ) : ℂ :=
  harmonicCutoff Ψ Z (w : ℤ) D * mellin ((w : ℝ) / D) a₁ *
    mellin ((w' : ℝ) / D) a₂ * star (endpoint G x E w) * endpoint G x H w'

theorem sharedDrawProduct_primeFactors {P : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) :
    (sharedDrawProduct ν z).primeFactors ⊆ P.allPrimes := by
  apply primeFactors_prod_supported
  · intro i hi
    exact (P.prime i.1 _ (z i).property).pos
  · intro i hi
    rw [(P.prime i.1 _ (z i).property).primeFactors, Finset.singleton_subset_iff]
    exact Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (z i).property⟩

theorem endpoint_sharedDrawProduct {G : Blueprint.Analytic.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G.graph J ell m) (z : SharedDraw ν) (x : ℝ) (E : Endpoint) (n : ℕ) :
    endpoint G x E (sharedDrawProduct ν z * n) = endpoint G x E n :=
  endpoint_mul_supported G x E _ n (sharedDrawProduct_pos ν z).ne'
    (sharedDrawProduct_primeFactors ν z)

theorem harmonicCutoff_shared (Ψ : ℝ → ℂ) (Z : ℝ) (DR DC w : ℕ) (hDR : DR ≠ 0) :
    harmonicCutoff Ψ Z ((DR * w : ℕ) : ℤ) (DR * DC) =
      (DR : ℂ)⁻¹ * harmonicCutoff Ψ Z (w : ℤ) DC := by
  have hDRR : (DR : ℝ) ≠ 0 := by exact_mod_cast hDR
  simpa only [harmonicCutoff, Int.cast_natCast, Nat.cast_mul, Int.cast_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast] using
    shared_cutoff_reindex Ψ DR DC Z w hDRR

theorem patternTarget_shared {F : FixedData} {P : Blueprint.Graph.PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (z : SharedDraw ν)
    (r : UnsharedDraw ν) (u : P.Aux J) (w w' : ℕ)
    (hshift : (w' : ℤ) = (w : ℤ) + A.k * (freeProduct ν u : ℤ)) :
    patternTarget A ν u ((sharedDrawProduct ν z * w : ℕ) : ℤ) (assembleLabels ν z r) =
      ((sharedDrawProduct ν z * w' : ℕ) : ℤ) := by
  rw [patternTarget, pattern_D_split, sharedProduct_assemble]
  push_cast
  rw [hshift]
  ring

theorem sharedDraw_harmonic_normalization {P : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) (r : UnsharedDraw ν)
    (hV : ∀ g, P.V g ≠ 0) :
    (P.markMass (J + ell) : ℂ) * (ν.physicalTargetMass : ℂ) / (sharedDrawProduct ν z : ℂ) =
      (sharedDrawLaw ν z : ℂ) * (ν.physicalTargetMass : ℂ) ^ 2 := by
  have h := shared_harmonic_normalization ν (assembleLabels ν z r) hV
  rw [sharedProduct_assemble, ← sharedDrawLaw_restriction, sharedRestriction_assemble] at h
  exact_mod_cast h

/-- The actual lifted integrand has the full damping squares. Removing its
shared product converts the mark mass exactly to the shared harmonic law. -/
theorem lifted_shared_integrand {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m : ℕ} (A : Model P.graph G.graph J m) (ν : Pattern G.graph J P.ell m)
    (z : SharedDraw ν) (r : UnsharedDraw ν) (u : G.graph.Aux J)
    (hV : ∀ g, G.graph.V g ≠ 0) (x Z a₁ a₂ : ℝ) (E H : Endpoint)
    (Ψ : ℝ → ℂ) (w w' : ℕ) (hw : 0 < w) (hw' : 0 < w')
    (hζ : A.zeta = -a₁ - a₂) :
    harmonicCutoff Ψ Z ((sharedDrawProduct ν z * w : ℕ) : ℤ)
        (sharedDrawProduct ν z * freeProduct ν u) *
      star (liftedEndpoint A x E (-a₁) ((sharedDrawProduct ν z * w : ℕ) : ℤ)) *
      liftedEndpoint A x H a₂ ((sharedDrawProduct ν z * w' : ℕ) : ℤ) *
      (G.graph.markMass (J + P.ell) : ℂ) *
      ((ν.physicalTargetMass * A.damping ((sharedDrawProduct ν z * w : ℕ) : ℤ) *
        A.damping ((sharedDrawProduct ν z * w' : ℕ) : ℤ) : ℝ) : ℂ) *
      imaginaryPower (sharedDrawProduct ν z * freeProduct ν u) A.zeta =
        (sharedDrawLaw ν z : ℂ) * strippedLiftScalar G x Z a₁ a₂ E H Ψ w w'
          (freeProduct ν u) *
          ((ν.physicalTargetMass ^ 2 * A.damping ((sharedDrawProduct ν z * w : ℕ) : ℤ) ^ 2 *
            A.damping ((sharedDrawProduct ν z * w' : ℕ) : ℤ) ^ 2 : ℝ) : ℂ) := by
  have hDR : 0 < (sharedDrawProduct ν z : ℝ) := by exact_mod_cast sharedDrawProduct_pos ν z
  have hDC : 0 < (freeProduct ν u : ℝ) := by exact_mod_cast freeProduct_pos ν u
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hw'R : (0 : ℝ) < w' := by exact_mod_cast hw'
  have hphase := shared_mellin_cancellation (sharedDrawProduct ν z) (freeProduct ν u)
    w w' a₁ a₂ hDR hDC hwR hw'R
  have hnorm := sharedDraw_harmonic_normalization ν z r hV
  rw [div_eq_mul_inv] at hnorm
  have hstar (d : ℝ) : star (d : ℂ) = (d : ℂ) := by simp
  have hip (D : ℕ) : imaginaryPower D A.zeta = mellin D (-a₁ - a₂) := by
    rw [hζ]
    simp only [imaginaryPower, Blueprint.Analytic.mellin]
    congr 1
    ring
  simp only [liftedEndpoint, star_mul, star_mellin, neg_neg, hstar,
    Int.toNat_natCast, endpoint_sharedDrawProduct, hip,
    harmonicCutoff_shared Ψ Z _ _ _ (sharedDrawProduct_pos ν z).ne',
    Complex.ofReal_mul, Complex.ofReal_pow, strippedLiftScalar]
  have hphase' : mellin ((sharedDrawProduct ν z * w : ℕ) : ℤ) a₁ *
      mellin ((sharedDrawProduct ν z * w' : ℕ) : ℤ) a₂ *
      mellin (sharedDrawProduct ν z * freeProduct ν u : ℕ) (-a₁ - a₂) =
        mellin ((w : ℝ) / freeProduct ν u) a₁ * mellin ((w' : ℝ) / freeProduct ν u) a₂ := by
    simpa only [Int.cast_natCast, Nat.cast_mul, Int.cast_mul] using hphase
  calc
    _ = harmonicCutoff Ψ Z (w : ℤ) (freeProduct ν u) *
        (mellin ((sharedDrawProduct ν z * w : ℕ) : ℤ) a₁ *
          mellin ((sharedDrawProduct ν z * w' : ℕ) : ℤ) a₂ *
          mellin (sharedDrawProduct ν z * freeProduct ν u : ℕ) (-a₁ - a₂)) *
        star (endpoint G x E w) * endpoint G x H w' *
        ((G.graph.markMass (J + P.ell) : ℂ) * (ν.physicalTargetMass : ℂ) *
          (sharedDrawProduct ν z : ℂ)⁻¹) *
        (A.damping ((sharedDrawProduct ν z * w : ℕ) : ℤ) : ℂ) ^ 2 *
        (A.damping ((sharedDrawProduct ν z * w' : ℕ) : ℤ) : ℂ) ^ 2 := by ring
    _ = _ := by rw [hphase', hnorm]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LiftedPatternRow
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

def bannedPatternCoefficient {F : FixedData} {G : Blueprint.Graph.PrimeGroups} {J m : ℕ}
    (A : Model F G J m) (ν : Pattern G J F.ell m) (u : G.Aux J)
    (z : SharedDraw ν) (r s : UnsharedDraw ν) : ℂ :=
  if ν.ban (assembleLabels ν z r) (assembleLabels ν z s) u then
    ν.coefficient (G.restrictBig (assembleLabels ν z r))
      (G.restrictBig (assembleLabels ν z s)) (fun g => u g.val) else 0

theorem gated_lifted_shared_term {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m : ℕ} (A : Model P.graph G.graph J m) (ν : Pattern G.graph J P.ell m)
    (z : SharedDraw ν) (r s : UnsharedDraw ν) (u : G.graph.Aux J)
    (hV : ∀ g, G.graph.V g ≠ 0) (T : Finset ℤ) (x Z a₁ a₂ : ℝ) (E H : Endpoint)
    (Ψ : ℝ → ℂ) (w w' : ℕ) (hw : 0 < w) (hw' : 0 < w')
    (hshift : (w' : ℤ) = (w : ℤ) + A.k * (freeProduct ν u : ℤ))
    (hζ : A.zeta = -a₁ - a₂) :
    gatedPatternTerm A ν u T (liftedEndpoint A x E (-a₁)) (liftedEndpoint A x H a₂)
        (harmonicCutoff Ψ Z) ((sharedDrawProduct ν z * w : ℕ) : ℤ)
        (assembleLabels ν z r) (assembleLabels ν z s) =
      if ((sharedDrawProduct ν z * w' : ℕ) : ℤ) ∈ T then
        (sharedDrawLaw ν z : ℂ) * strippedLiftScalar G x Z a₁ a₂ E H Ψ w w'
          (freeProduct ν u) *
          ((ν.physicalTargetMass ^ 2 * A.damping ((sharedDrawProduct ν z * w : ℕ) : ℤ) ^ 2 *
            A.damping ((sharedDrawProduct ν z * w' : ℕ) : ℤ) ^ 2 : ℝ) : ℂ) *
          (if G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * w : ℕ) : ℤ)
              (assembleLabels ν z r) ∧
            G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * w' : ℕ) : ℤ)
              (assembleLabels ν z s)
          then bannedPatternCoefficient A ν u z r s else 0)
      else 0 := by
  have hD : ν.D (assembleLabels ν z r) u = sharedDrawProduct ν z * freeProduct ν u := by
    rw [pattern_D_split, sharedProduct_assemble]
  have ht := patternTarget_shared A ν z r u w w' hshift
  have hcomp : ν.compatible (assembleLabels ν z r) (assembleLabels ν z s) :=
    (compatible_assemble_iff ν z z r s).mpr rfl
  have hfull : ((sharedDrawProduct ν z * w' : ℕ) : ℤ) =
      ((sharedDrawProduct ν z * w : ℕ) : ℤ) +
        A.k * ((sharedDrawProduct ν z * freeProduct ν u : ℕ) : ℤ) := by
    simpa only [patternTarget, hD] using ht.symm
  unfold gatedPatternTerm
  rw [hD, ht]
  by_cases hT : ((sharedDrawProduct ν z * w' : ℕ) : ℤ) ∈ T
  · simp only [hT, if_true]
    by_cases hp : G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * w : ℕ) : ℤ)
        (assembleLabels ν z r) ∧
      G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * w' : ℕ) : ℤ)
        (assembleLabels ν z s)
    · by_cases hb : ν.ban (assembleLabels ν z r) (assembleLabels ν z s) u
      · have hcond : (G.graph.physical (J + P.ell)
              ((sharedDrawProduct ν z * w : ℕ) : ℤ) (assembleLabels ν z r) ∧
            G.graph.physical (J + P.ell) ((sharedDrawProduct ν z * w' : ℕ) : ℤ)
              (assembleLabels ν z s)) ∧
            ν.compatible (assembleLabels ν z r) (assembleLabels ν z s) ∧
            ν.ban (assembleLabels ν z r) (assembleLabels ν z s) u ∧
            ((sharedDrawProduct ν z * w' : ℕ) : ℤ) =
              ((sharedDrawProduct ν z * w : ℕ) : ℤ) +
                A.k * (ν.D (assembleLabels ν z r) u : ℤ) :=
          ⟨hp, hcomp, hb, by rwa [hD]⟩
        rw [physicalPatternBody, if_pos hcond, if_pos hp,
          bannedPatternCoefficient, if_pos hb, hD]
        have hi := lifted_shared_integrand A ν z r u hV x Z a₁ a₂ E H Ψ w w' hw hw' hζ
        calc
          _ = (harmonicCutoff Ψ Z ((sharedDrawProduct ν z * w : ℕ) : ℤ)
              (sharedDrawProduct ν z * freeProduct ν u) *
            star (liftedEndpoint A x E (-a₁) ((sharedDrawProduct ν z * w : ℕ) : ℤ)) *
            liftedEndpoint A x H a₂ ((sharedDrawProduct ν z * w' : ℕ) : ℤ) *
            (G.graph.markMass (J + P.ell) : ℂ) *
            ((ν.physicalTargetMass * A.damping ((sharedDrawProduct ν z * w : ℕ) : ℤ) *
              A.damping ((sharedDrawProduct ν z * w' : ℕ) : ℤ) : ℝ) : ℂ) *
            imaginaryPower (sharedDrawProduct ν z * freeProduct ν u) A.zeta) *
              ν.coefficient (G.graph.restrictBig (assembleLabels ν z r))
                (G.graph.restrictBig (assembleLabels ν z s)) (fun g => u g.val) := by ring
          _ = _ := by rw [hi]
      · have hbody : physicalPatternBody A ν u ((sharedDrawProduct ν z * w : ℕ) : ℤ)
            ((sharedDrawProduct ν z * w' : ℕ) : ℤ)
            (assembleLabels ν z r) (assembleLabels ν z s) = 0 := by
          unfold physicalPatternBody
          exact if_neg (fun h => hb h.2.2.1)
        simp only [hbody, mul_zero, hp, if_true, bannedPatternCoefficient, hb, if_false, ite_self]
    · have hbody : physicalPatternBody A ν u ((sharedDrawProduct ν z * w : ℕ) : ℤ)
          ((sharedDrawProduct ν z * w' : ℕ) : ℤ)
          (assembleLabels ν z r) (assembleLabels ν z s) = 0 := by
        unfold physicalPatternBody
        exact if_neg (fun h => hp h.1)
      simp only [hbody, mul_zero, hp, if_false]
  · simp only [hT, if_false, mul_zero]

/-- The reindexed actual lift is the existing physicalSharedRow times its
harmonic law and stripped scalar. This includes bad draws and the full ban. -/
theorem sum_lifted_shared_row {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m : ℕ} (A : Model P.graph G.graph J m) (ν : Pattern G.graph J P.ell m)
    (z : SharedDraw ν) (u : G.graph.Aux J) (hV : ∀ g, G.graph.V g ≠ 0)
    (T : Finset ℤ) (x Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ)
    (w w' : ℕ) (hw : 0 < w) (hw' : 0 < w')
    (hshift : (w' : ℤ) = (w : ℤ) + A.k * (freeProduct ν u : ℤ))
    (hζ : A.zeta = -a₁ - a₂) :
    (∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
      gatedPatternTerm A ν u T (liftedEndpoint A x E (-a₁)) (liftedEndpoint A x H a₂)
        (harmonicCutoff Ψ Z) ((sharedDrawProduct ν z * w : ℕ) : ℤ)
        (assembleLabels ν z r) (assembleLabels ν z s)) =
      if ((sharedDrawProduct ν z * w' : ℕ) : ℤ) ∈ T then
        (sharedDrawLaw ν z : ℂ) * strippedLiftScalar G x Z a₁ a₂ E H Ψ w w'
          (freeProduct ν u) *
          physicalSharedRow A ν z w w' (bannedPatternCoefficient A ν u z) else 0 := by
  simp_rw [gated_lifted_shared_term A ν z _ _ u hV T x Z a₁ a₂ E H Ψ w w' hw hw' hshift hζ]
  by_cases hT : ((sharedDrawProduct ν z * w' : ℕ) : ℤ) ∈ T
  · simp only [hT, if_true, physicalSharedRow, Finset.mul_sum, mul_assoc]
  · simp only [hT, if_false, Finset.sum_const_zero]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LiftedRootIdentity
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

theorem patternTarget_shared_int {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (ν : Pattern G J F.ell m)
    (z : SharedDraw ν) (r : UnsharedDraw ν) (u : G.Aux J) (w : ℤ) :
    patternTarget A ν u ((sharedDrawProduct ν z : ℤ) * w) (assembleLabels ν z r) =
      (sharedDrawProduct ν z : ℤ) * (w + A.k * (freeProduct ν u : ℤ)) := by
  rw [patternTarget, pattern_D_split, sharedProduct_assemble, Nat.cast_mul]
  ring

/-- Exact finite-root identity for an actual physical pattern with the
harmonic cutoff inserted. Every source/target support condition remains;
no shared or free overlap is discarded. -/
theorem lifted_pattern_root_identity {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m : ℕ} (A : Model P.graph G.graph J m) (ν : Pattern G.graph J P.ell m)
    (u : G.graph.Aux J) (hV : ∀ g, G.graph.V g ≠ 0) (S T : Finset ℤ)
    (hS : ∀ n ∈ S, 0 < n) (hT : ∀ n ∈ T, 0 < n)
    (x Z a₁ a₂ : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (hζ : A.zeta = -a₁ - a₂) :
    (∑ n ∈ S, ∑ a : A.Labels, ∑ b : A.Labels,
      gatedPatternTerm A ν u T (liftedEndpoint A x E (-a₁)) (liftedEndpoint A x H a₂)
        (harmonicCutoff Ψ Z) n a b) =
      ∑ z : SharedDraw ν, ∑ w ∈ strippedRoots S (sharedDrawProduct ν z),
        if 0 < w + A.k * (freeProduct ν u : ℤ) then
          if (sharedDrawProduct ν z : ℤ) * (w + A.k * (freeProduct ν u : ℤ)) ∈ T then
            (sharedDrawLaw ν z : ℂ) *
              strippedLiftScalar G x Z a₁ a₂ E H Ψ w.toNat
                (w + A.k * (freeProduct ν u : ℤ)).toNat (freeProduct ν u) *
              physicalSharedRow A ν z w.toNat (w + A.k * (freeProduct ν u : ℤ)).toNat
                (bannedPatternCoefficient A ν u z)
          else 0
        else 0 := by
  rw [sum_shared_pattern_roots A ν u S T (fun n hn => (hS n hn).le)]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro w hwS
  have hw := strippedRoots_positive (sharedDrawProduct_pos ν z) hS hwS
  by_cases hw' : 0 < w + A.k * (freeProduct ν u : ℤ)
  · rw [if_pos hw']
    have hwn : 0 < w.toNat := by omega
    have hw'n : 0 < (w + A.k * (freeProduct ν u : ℤ)).toNat := by omega
    have hshift : ((w + A.k * (freeProduct ν u : ℤ)).toNat : ℤ) =
        (w.toNat : ℤ) + A.k * (freeProduct ν u : ℤ) := by
      simp only [Int.toNat_of_nonneg hw.le, Int.toNat_of_nonneg hw'.le]
    simpa only [Nat.cast_mul, Int.toNat_of_nonneg hw.le, Int.toNat_of_nonneg hw'.le] using
      sum_lifted_shared_row A ν z u hV T x Z a₁ a₂ E H Ψ
        w.toNat (w + A.k * (freeProduct ν u : ℤ)).toNat hwn hw'n hshift hζ
  · rw [if_neg hw']
    have hnotT : (sharedDrawProduct ν z : ℤ) * (w + A.k * (freeProduct ν u : ℤ)) ∉ T := by
      intro ht
      have hp := hT _ ht
      have hDR : (0 : ℤ) < sharedDrawProduct ν z := by exact_mod_cast sharedDrawProduct_pos ν z
      exact hw' ((mul_pos_iff_of_pos_left hDR).mp hp)
    apply Finset.sum_eq_zero
    intro r hr
    apply Finset.sum_eq_zero
    intro s hs
    simp only [gatedPatternTerm, patternTarget_shared_int, hnotT, if_false, mul_zero]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MarkCountIdentity
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic

abbrev DividingLabel (G : PrimeGroups) (g : Fin G.size) (n : ℕ) :=
  {p : Label G g // p.val ∣ n}

def physicalTupleEquiv (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ) :
    {z : Tuple G t // admissibleMarks G t n z} ≃
      ((g : Fin G.size) → Fin (t g) ↪ DividingLabel G g n) where
  toFun z g := ⟨fun i => ⟨z.val g i, (z.property g).2 i⟩, by
    intro i j hij
    exact (z.property g).1 (congrArg Subtype.val hij)⟩
  invFun z := ⟨fun g i => (z g i).val, by
    intro g
    refine ⟨?_, fun i => (z g i).property⟩
    intro i j hij
    exact (z g).injective (Subtype.ext hij)⟩
  left_inv z := rfl
  right_inv z := rfl

/-- Exact cardinality of distinct ordered prime lists dividing n. -/
theorem physicalTuple_card (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ) :
    Fintype.card {z : Tuple G t // admissibleMarks G t n z} =
      ∏ g, Nat.descFactorial (omegaGroup G g n) (t g) := by
  rw [Fintype.card_congr (physicalTupleEquiv G t n), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro g hg
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  rw [show Fintype.card (DividingLabel G g n) = omegaGroup G g n from
    GraphLemmas.card_div_label2 G n g]

theorem physicalTuple_count (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ) :
    (∑ z : Tuple G t, if admissibleMarks G t n z then (1 : ℝ) else 0) =
      ∏ g, (Nat.descFactorial (omegaGroup G g n) (t g) : ℝ) := by
  rw [← Nat.cast_prod, ← physicalTuple_card G t n]
  have hc : Fintype.card {z : Tuple G t // admissibleMarks G t n z} =
      (Finset.univ.filter (fun z : Tuple G t => admissibleMarks G t n z)).card :=
    Fintype.card_subtype _
  rw [hc, Finset.sum_boole]

theorem weightedMarks_one (G : PrimeGroups) (q : ℝ) (t : Fin G.size → ℕ) (n : ℕ) :
    weightedMarks G q t (fun _ => 1) n = (markWeight G q t n : ℂ) := by
  have hs : (∑ z : Tuple G t, if admissibleMarks G t n z then (1 : ℂ) else 0) =
      Complex.ofReal (∏ g, (Nat.descFactorial (omegaGroup G g n) (t g) : ℝ)) := by
    rw [← physicalTuple_count G t n, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro z hz
    split_ifs <;> simp
  unfold weightedMarks markWeight
  rw [hs]
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [Finset.prod_div_distrib]
  simp only [div_eq_mul_inv, inv_pow, Finset.prod_inv_distrib, Complex.ofReal_inv,
    Complex.ofReal_pow]
  ring

theorem unsharedCount_eq_descFactorial {G : PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G.graph J ell m) (n : ℕ) :
    unsharedCount ν n = ∏ g, (Nat.descFactorial (omegaGroup G g n) (ν.t g) : ℝ) := by
  unfold unsharedCount
  rw [← (unsharedTupleEquiv ν).symm.sum_comp]
  change (∑ z : Tuple G ν.t, if UnsharedPhysical ν n ((unsharedTupleEquiv ν).symm z)
    then (1 : ℝ) else 0) = _
  have hp (z : Tuple G ν.t) : UnsharedPhysical ν n ((unsharedTupleEquiv ν).symm z) ↔
      admissibleMarks G ν.t n z := by
    have h := unsharedPhysical_tuple_iff ν n ((unsharedTupleEquiv ν).symm z)
    rw [(unsharedTupleEquiv ν).apply_symm_apply] at h
    exact h.symm
  simp_rw [hp]
  exact physicalTuple_count G ν.t n

theorem unsharedWeight_eq_markWeight {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (n : ℕ) :
    unsharedWeight P ν n = markWeight G P.q ν.t n := by
  have h := unsharedWeight_eq_weightedMarks P ν n
  rw [weightedMarks_one] at h
  exact Complex.ofReal_injective h

/-- A constant raw-pattern coefficient yields precisely the two markWeight
factors in shiftCorrelation, including endpoints with no physical lists. -/
theorem unshared_marked_constant_row {G : PrimeGroups} {J ell m : ℕ}
    (P : Geometry) (ν : Blueprint.Graph.Pattern G.graph J ell m) (n n' : ℕ) (c : ℂ) :
    ((strippedDamping P ν n * strippedDamping P ν n' * ν.physicalTargetMass ^ 2 : ℝ) : ℂ) *
      (∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
        if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s then c else 0) =
      ((markWeight G P.q ν.t n * markWeight G P.q ν.t n' : ℝ) : ℂ) * c := by
  have hsum : (∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
      if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s then c else 0) =
      (unsharedCount ν n : ℂ) * (unsharedCount ν n' : ℂ) * c := by
    unfold unsharedCount
    simp_rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases h : UnsharedPhysical ν n r <;> by_cases h' : UnsharedPhysical ν n' s <;> simp [h, h']
  rw [hsum, ← unsharedWeight_eq_markWeight P ν n, ← unsharedWeight_eq_markWeight P ν n']
  unfold unsharedWeight
  push_cast
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.GoodLiftedRow
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

def strippedMarkedRow {P : Geometry} {G : Blueprint.Analytic.PrimeGroups} {J m : ℕ}
    (ν : Pattern G.graph J P.ell m) (n n' : ℕ)
    (c : UnsharedDraw ν → UnsharedDraw ν → ℂ) : ℂ :=
  ((strippedDamping P ν n * strippedDamping P ν n' * ν.physicalTargetMass ^ 2 : ℝ) : ℂ) *
    ∑ r : UnsharedDraw ν, ∑ s : UnsharedDraw ν,
      if UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s then c r s else 0

/-- On good shared draws the full physical lift is the stripped marked row,
for arbitrary coefficients on the two independent unshared lists. -/
theorem physicalSharedRow_good_eq_stripped {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m : ℕ} (A : Model P.graph G.graph J m) (ν : Pattern G.graph J P.ell m)
    (z : SharedDraw ν) (n n' D : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0) (hD : D ≠ 0)
    (hz : GoodSharedDraw ν n n' D z) (c : UnsharedDraw ν → UnsharedDraw ν → ℂ) :
    physicalSharedRow A ν z n n' c = strippedMarkedRow ν n n' c := by
  have hgood := (goodSharedDraw_iff ν n n' D hn hn' hD z).mp hz
  have hcop := goodSharedDraw_coprime ν n n' D hn hn' hD z hz
  unfold physicalSharedRow strippedMarkedRow
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  rw [physical_assemble_good_iff ν z r n n' D hn hn' hD hz,
    physical_assemble_good_right_iff ν z s n n' D hn hn' hD hz]
  by_cases hp : UnsharedPhysical ν n r ∧ UnsharedPhysical ν n' s
  · simp only [hp, if_true]
    rw [damping_sq_good_shared P G J m A ν z r n n' D hn hn' hD hz,
      damping_sq_strip_of_counts P G J m A ν (sharedDrawProduct ν z) n' hcop.2.1
        (sharedProduct_counts_of_draw_injective G ν z hgood.2 r)]
    unfold strippedDamping
    push_cast
    ring
  · simp only [hp, if_false, mul_zero]

theorem strippedMarkedRow_const {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m : ℕ} (ν : Pattern G.graph J P.ell m) (n n' : ℕ) (c : ℂ) :
    strippedMarkedRow ν n n' (fun _ _ => c) =
      ((markWeight G P.q ν.t n * markWeight G P.q ν.t n' : ℝ) : ℂ) * c :=
  unshared_marked_constant_row P ν n n' c

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FreeSlotExclusion
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

def FreeCollisionEvent {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (u : FreeDraw ν) (n : ℕ) : Prop :=
  ∃ i : FreeIndex ν, (u i).val ∣ n

def freeCollisionError {G : PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G.graph J ell m) (u : FreeDraw ν)
    (x : ℝ) (E H : Endpoint) (k : ℤ) (s : Finset ℕ) : ℝ :=
  ∑ n ∈ s, if FreeCollisionEvent ν u n then
    ‖endpoint G x E n‖ *
      ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ) else 0

theorem free_prime_dvd_freeDrawProduct {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (u : FreeDraw ν) (i : FreeIndex ν) :
    (u i).val ∣ freeDrawProduct ν u := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem freeCollisionError_union_le {G : PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G.graph J ell m) (u : FreeDraw ν)
    (x : ℝ) (E H : Endpoint) (k : ℤ) (s : Finset ℕ) :
    freeCollisionError ν u x E H k s ≤
      ∑ i : FreeIndex ν, ∑ n ∈ s.filter (fun n => (u i).val ∣ n),
        ‖endpoint G x E n‖ *
          ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ) := by
  let f := fun n : ℕ => ‖endpoint G x E n‖ *
    ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ)
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hp (n : ℕ) : (if FreeCollisionEvent ν u n then f n else 0) ≤
      ∑ i : FreeIndex ν, if (u i).val ∣ n then f n else 0 := by
    by_cases h : FreeCollisionEvent ν u n
    · rw [if_pos h]
      obtain ⟨i, hi⟩ := h
      apply (show f n ≤ if (u i).val ∣ n then f n else 0 by rw [if_pos hi]).trans
      exact Finset.single_le_sum
        (f := fun j : FreeIndex ν => if (u j).val ∣ n then f n else 0)
        (fun j hj => by split_ifs <;> first | exact hf n | rfl)
        (Finset.mem_univ i)
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun i hi => by split_ifs <;> first | exact hf n | rfl)
  unfold freeCollisionError
  calc
    _ ≤ ∑ n ∈ s, ∑ i : FreeIndex ν, if (u i).val ∣ n then f n else 0 :=
      Finset.sum_le_sum (fun n hn => hp n)
    _ = ∑ i : FreeIndex ν, ∑ n ∈ s, if (u i).val ∣ n then f n else 0 := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_filter]; rfl

/-- The sum of all free-slot endpoint collisions remains negligible after
any fixed pattern, cutoff and mark log costs. Free labels may repeat. -/
theorem free_slot_collision_error_negligible (P : Geometry) (J ell m : ℕ)
    (A C τ η R B K : ℝ) (hR : 0 < R) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (ν : Blueprint.Graph.Pattern G.graph J ell m) (u : FreeDraw ν)
        (E H : Endpoint) (k : ℤ) (X Y : ℝ) (s : Finset ℕ),
        Admissible P x G → EndpointBound x C τ η E → EndpointBound x C τ η H →
        0 < X → Y ≤ x ^ (2 : ℕ) → Y ≤ R * X → (∀ n ∈ s, X ≤ (n : ℝ)) →
        (∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ Y ∧
          0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ) ∧
          ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat ≤ Y) →
        K * L x ^ B * freeCollisionError ν u x E H k s ≤ L x ^ (-A) := by
  let Q : ℝ := 2 * m * P.C₀
  have hC₀ : 0 ≤ P.C₀ := P.positive.2.1.le
  have hQ : 0 ≤ Q := by dsimp [Q]; exact mul_nonneg (by positivity) P.positive.2.1.le
  filter_upwards [endpoint_free_prime_error_negligible P (A + B + 2) C τ η R hR,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K * Q))] with x hx hL
  change max 1 (K * Q) ≤ L x at hL
  have hL1 : 1 ≤ L x := (le_max_left _ _).trans hL
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  intro G ν u E H k X Y s hG hE hH hX hYx hYRX hlo hs
  have hslot (i : FreeIndex ν) :
      (∑ n ∈ s.filter (fun n => (u i).val ∣ n), ‖endpoint G x E n‖ *
        ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ)) ≤
          L x ^ (-(A + B + 2)) := by
    let S := s.filter (fun n => (u i).val ∣ n)
    by_cases hS : S.Nonempty
    · obtain ⟨n, hn⟩ := hS
      have hns : n ∈ s := (Finset.mem_filter.mp hn).1
      have hnpos : 0 < n := by have := (hs n hns).1; omega
      have hpn : ((u i).val : ℝ) ≤ n := by
        exact_mod_cast Nat.le_of_dvd hnpos (Finset.mem_filter.mp hn).2
      have hpY : ((u i).val : ℝ) ≤ Y := hpn.trans (hs n hns).2.1
      apply hx G E H i.1 (u i).val (freeDrawProduct ν u) k X Y S hG hE hH
        (u i).property hX hpY (free_prime_dvd_freeDrawProduct ν u i) hYx hYRX
      · intro n hn
        exact hlo n (Finset.mem_filter.mp hn).1
      · intro n hn
        have hns := (Finset.mem_filter.mp hn).1
        exact ⟨(hs n hns).1, (hs n hns).2.1, (Finset.mem_filter.mp hn).2,
          (hs n hns).2.2.1, (hs n hns).2.2.2⟩
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      change (∑ n ∈ S, _) ≤ _
      rw [hSempty, Finset.sum_empty]
      exact Real.rpow_nonneg hLpos.le _
  have hcard : (Fintype.card (FreeIndex ν) : ℝ) ≤ Q * L x := by
    have hc : (Fintype.card (FreeIndex ν) : ℝ) ≤ (m : ℝ) * G.size := by
      exact_mod_cast freeIndex_card_le ν
    have hTL : T x ≤ L x := by
      change Real.log (L x) ≤ L x
      linarith [Real.log_le_sub_one_of_pos hLpos]
    calc
      _ ≤ (m : ℝ) * G.size := hc
      _ ≤ (m : ℝ) * (2 * P.C₀ * T x) :=
        mul_le_mul_of_nonneg_left (admissible_count_le P G x hG) (Nat.cast_nonneg _)
      _ ≤ (m : ℝ) * (2 * P.C₀ * L x) := by gcongr <;> positivity
      _ = _ := by dsimp [Q]; ring
  have hsum : freeCollisionError ν u x E H k s ≤ Q * L x * L x ^ (-(A + B + 2)) := by
    calc
      _ ≤ ∑ i : FreeIndex ν, ∑ n ∈ s.filter (fun n => (u i).val ∣ n),
          ‖endpoint G x E n‖ *
            ‖endpoint G x H ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat‖ / (n : ℝ) :=
        freeCollisionError_union_le ν u x E H k s
      _ ≤ ∑ i : FreeIndex ν, L x ^ (-(A + B + 2)) := Finset.sum_le_sum (fun i hi => hslot i)
      _ = (Fintype.card (FreeIndex ν) : ℝ) * L x ^ (-(A + B + 2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hLpos.le _)
  calc
    _ ≤ K * L x ^ B * (Q * L x * L x ^ (-(A + B + 2))) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hK (Real.rpow_nonneg hLpos.le _))
    _ = (K * Q) * L x ^ (-A - 1) := by
      have heq : L x ^ B * L x * L x ^ (-(A + B + 2)) = L x ^ (-A - 1) := by
        have hB : L x ^ B * L x = L x ^ (B + 1) := by
          rw [Real.rpow_add hLpos, Real.rpow_one]
        rw [hB, ← Real.rpow_add hLpos]
        congr 1
        ring
      calc
        _ = (K * Q) * (L x ^ B * L x * L x ^ (-(A + B + 2))) := by ring
        _ = _ := by rw [heq]
    _ ≤ L x * L x ^ (-A - 1) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) (Real.rpow_nonneg hLpos.le _)
    _ = L x ^ (-A) := by
      have heq : L x * L x ^ (-A - 1) = L x ^ (1 + (-A - 1)) := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
      rw [heq]
      congr 1
      ring

theorem freeDrawLaw_nonneg {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (u : FreeDraw ν)
    (hV : ∀ g, 0 ≤ G.V g) : 0 ≤ freeDrawLaw ν u := by
  apply productLaw_nonneg
  intro i p
  exact inv_nonneg.mpr (mul_nonneg (hV i.1) (Nat.cast_nonneg p.val))

/-- Integrating the free labels keeps the same saving, even when the root
dyad and its finite support depend on those labels. -/
theorem free_slot_average_negligible (P : Geometry) (J ell m : ℕ)
    (A C τ η R B K : ℝ) (hR : 0 < R) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (ν : Blueprint.Graph.Pattern G.graph J ell m)
        (E H : Endpoint) (k : ℤ) (X Y : FreeDraw ν → ℝ) (s : FreeDraw ν → Finset ℕ),
        Admissible P x G → EndpointBound x C τ η E → EndpointBound x C τ η H →
        (∀ u, 0 < X u ∧ Y u ≤ x ^ (2 : ℕ) ∧ Y u ≤ R * X u ∧
          (∀ n ∈ s u, X u ≤ (n : ℝ)) ∧
          (∀ n ∈ s u, 1 ≤ n ∧ (n : ℝ) ≤ Y u ∧
            0 < (n : ℤ) + k * (freeDrawProduct ν u : ℤ) ∧
            ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat ≤ Y u)) →
        (∑ u : FreeDraw ν, freeDrawLaw ν u *
          (K * L x ^ B * freeCollisionError ν u x E H k (s u))) ≤ L x ^ (-A) := by
  filter_upwards [free_slot_collision_error_negligible P J ell m A C τ η R B K hR hK]
    with x hx
  intro G ν E H k X Y s hG hE hH hs
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  calc
    _ ≤ ∑ u : FreeDraw ν, freeDrawLaw ν u * L x ^ (-A) := by
      apply Finset.sum_le_sum
      intro u hu
      exact mul_le_mul_of_nonneg_left
        (hx G ν u E H k (X u) (Y u) (s u) hG hE hH (hs u).1 (hs u).2.1
          (hs u).2.2.1 (hs u).2.2.2.1 (hs u).2.2.2.2)
        (freeDrawLaw_nonneg ν u (fun g => (hV g).le))
    _ = _ := by rw [← Finset.sum_mul, freeDrawLaw_sum ν (fun g => (hV g).ne'), one_mul]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.UnsharedBan
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic

def UnsharedBan {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (r s : UnsharedDraw ν) (u : FreeDraw ν) : Prop :=
  ∀ i : FreeIndex ν, ∀ j : {j : Fin (J + ell) // j ∈ unsharedSlots ν i.1},
    u i ≠ r i.1 j ∧ u i ≠ s i.1 j

theorem unshared_ban_violation_free_divisor {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (r s : UnsharedDraw ν) (u : FreeDraw ν)
    (n n' : ℕ) (k : ℤ) (hr : UnsharedPhysical ν n r) (hs : UnsharedPhysical ν n' s)
    (hshift : (n' : ℤ) = (n : ℤ) + k * (freeDrawProduct ν u : ℤ))
    (hban : ¬UnsharedBan ν r s u) : FreeCollisionEvent ν u n := by
  unfold UnsharedBan at hban
  push Not at hban
  obtain ⟨i, j, hneq⟩ := hban
  have heq : u i = r i.1 j ∨ u i = s i.1 j := by
    by_cases h : u i = r i.1 j
    · exact Or.inl h
    · exact Or.inr (hneq h)
  refine ⟨i, ?_⟩
  rcases heq with heq | heq
  · rw [heq]
    exact (hr i.1).2 j
  · have hp : (u i).val ∣ n' := by rw [heq]; exact (hs i.1).2 j
    exact (dvd_shift_iff (u i).val (freeDrawProduct ν u) n n' k
      (free_prime_dvd_freeDrawProduct ν u i) hshift).mpr hp

/-- Once free/shared coincidences have been excluded, the graph ban is
exactly the ban between free labels and the two unshared endpoint lists. -/
theorem pattern_ban_assemble_iff {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (z : SharedDraw ν) (r s : UnsharedDraw ν)
    (u : FreeDraw ν) (unused : SharedDraw ν)
    (hzD : ∀ j : SharedIndex ν, ¬(z j).val ∣ freeDrawProduct ν u) :
    ν.ban (assembleLabels ν z r) (assembleLabels ν z s) (assembleAux ν u unused) ↔
      UnsharedBan ν r s u := by
  constructor
  · intro h i j
    have hi := h i.1 i.2.val i.2.property j.val
    simpa only [assembleAux_free, assembleLabels_unshared] using hi
  · intro h g i hi j
    rw [assembleAux_free ν u unused g ⟨i, hi⟩]
    by_cases hj : ν.shared g j
    · have hne : u ⟨g, ⟨i, hi⟩⟩ ≠ z ⟨g, sharedSource ν g j hj⟩ := by
        intro heq
        apply hzD ⟨g, sharedSource ν g j hj⟩
        rw [← heq]
        exact free_prime_dvd_freeDrawProduct ν u ⟨g, ⟨i, hi⟩⟩
      simp only [assembleLabels, dif_pos hj]
      exact ⟨hne, hne⟩
    · have hj' := (mem_unsharedSlots ν g j).mpr hj
      have hjs := h ⟨g, ⟨i, hi⟩⟩ ⟨j, hj'⟩
      simpa only [assembleLabels_unshared ν z r g ⟨j, hj'⟩,
        assembleLabels_unshared ν z s g ⟨j, hj'⟩] using hjs

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.PrimeFactorCount
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem two_pow_primeFactors_card_le (n : ℕ) (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n := by
  calc
    _ = ∏ p ∈ n.primeFactors, (2 : ℕ) := by simp only [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem primeFactors_card_log (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by
    exact_mod_cast two_pow_primeFactors_card_le n hn
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
  simpa only [Real.log_pow, mul_comm] using hlog

theorem primeFactors_card_le_log_scale (x r : ℝ) (hx : 0 < x)
    (n : ℕ) (hn : 0 < n) (hnx : (n : ℝ) ≤ x ^ r) :
    (n.primeFactors.card : ℝ) ≤ (r / Real.log 2) * L x := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log hnR hnx
  rw [Real.log_rpow hx r] at hlog
  have h := (primeFactors_card_log n hn).trans hlog
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  simpa only [L] using h

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SharedExclusionTheorem
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

def sharedExclusionMass {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (n n' D : ℕ) : ℝ :=
  ∑ z : SharedDraw ν,
    if ∃ i : SharedIndex ν, (z i).val ∈ sharedForbidden ν n n' D i (fun j => z j.val)
    then sharedDrawLaw ν z else 0

/-- The harmonic exclusions of shared draws have arbitrary logarithmic
saving. J is fixed before this error precision and the eventual threshold. -/
theorem shared_exclusion_mass_negligible (P : Geometry) (J ell m : ℕ) (r A : ℝ)
    (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (ν : Blueprint.Graph.Pattern G.graph J ell m) (n n' D : ℕ),
        Admissible P x G → 0 < n → 0 < n' → 0 < D →
        (n : ℝ) ≤ x ^ r → (n' : ℝ) ≤ x ^ r → (D : ℝ) ≤ x ^ r →
        sharedExclusionMass ν n n' D ≤ L x ^ (-A) := by
  let u : ℝ := 2 * J * P.C₀
  let v : ℝ := r / Real.log 2
  let K : ℝ := u * (3 * v + u) * P.vmin⁻¹
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hu : 0 ≤ u := by dsimp [u]; exact mul_nonneg (by positivity) P.positive.2.1.le
  have hv : 0 < v := div_pos hr (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  filter_upwards [eventual_constant_log_power_mul_exp_neg P.a A 2 K P.ordered.1,
    eventually_ge_atTop (1 : ℝ)] with x hx hxx
  intro G ν n n' D hG hn hn' hD hnx hn'x hDx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith [hx.1]
  have hcount := admissible_count_le P G x hG
  have hTL : T x ≤ L x := by
    change Real.log (L x) ≤ L x
    linarith [Real.log_le_sub_one_of_pos hLpos]
  have hMc : (Fintype.card (SharedIndex ν) : ℝ) ≤ (J : ℝ) * G.size := by
    exact_mod_cast sharedIndex_card_le ν
  have hM : (Fintype.card (SharedIndex ν) : ℝ) ≤ u * L x := by
    calc
      _ ≤ (J : ℝ) * G.size := hMc
      _ ≤ (J : ℝ) * (2 * P.C₀ * T x) :=
        mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg J)
      _ ≤ (J : ℝ) * (2 * P.C₀ * L x) := by gcongr
      _ = u * L x := by dsimp [u]; ring
  have hncount := primeFactors_card_le_log_scale x r hxpos n hn hnx
  have hn'count := primeFactors_card_le_log_scale x r hxpos n' hn' hn'x
  have hDcount := primeFactors_card_le_log_scale x r hxpos D hD hDx
  have hN : ((n.primeFactors.card + n'.primeFactors.card + D.primeFactors.card +
      Fintype.card (SharedIndex ν) : ℕ) : ℝ) ≤ (3 * v + u) * L x := by
    push_cast
    dsimp [v] at *
    linarith
  have hprob := shared_draw_exclusion_probability P G x hx.1 hG ν n n' D
  change sharedExclusionMass ν n n' D ≤ _ at hprob
  calc
    _ ≤ (Fintype.card (SharedIndex ν) : ℝ) *
        (n.primeFactors.card + n'.primeFactors.card + D.primeFactors.card +
          Fintype.card (SharedIndex ν) : ℕ) * (P.vmin⁻¹ * Real.exp (-(L x ^ P.a))) := hprob
    _ ≤ (u * L x) * ((3 * v + u) * L x) * (P.vmin⁻¹ * Real.exp (-(L x ^ P.a))) := by
      have hvmin : 0 < P.vmin := P.positive.2.2.1
      gcongr
    _ = K * L x ^ (2 : ℝ) * Real.exp (-(L x ^ P.a)) := by
      rw [Real.rpow_two]
      dsimp [K]
      ring
    _ ≤ _ := hx.2

theorem shared_exclusion_mass_fixed_cost (P : Geometry) (J ell m : ℕ) (r A B K : ℝ)
    (hr : 0 < r) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (ν : Blueprint.Graph.Pattern G.graph J ell m) (n n' D : ℕ),
        Admissible P x G → 0 < n → 0 < n' → 0 < D →
        (n : ℝ) ≤ x ^ r → (n' : ℝ) ≤ x ^ r → (D : ℝ) ≤ x ^ r →
        K * L x ^ B * sharedExclusionMass ν n n' D ≤ L x ^ (-A) := by
  filter_upwards [shared_exclusion_mass_negligible P J ell m r (A + B + 1) hr,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 K)] with x hx hL
  change max 1 K ≤ L x at hL
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
  have hKL : K ≤ L x := (le_max_right _ _).trans hL
  intro G ν n n' D hG hn hn' hD hnx hn'x hDx
  calc
    _ ≤ K * L x ^ B * L x ^ (-(A + B + 1)) :=
      mul_le_mul_of_nonneg_left (hx G ν n n' D hG hn hn' hD hnx hn'x hDx)
        (mul_nonneg hK (Real.rpow_nonneg hLpos.le B))
    _ ≤ L x * L x ^ B * L x ^ (-(A + B + 1)) := by gcongr
    _ = L x ^ (-A) := by
      have hprod : L x * L x ^ B = L x ^ (1 + B) := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
      rw [hprod, ← Real.rpow_add hLpos]
      congr 1
      ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ResidualExt
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Graph

theorem selectedEndpoint_ext {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (a a' : P.BigLabels (J + ell))
    (ha : ∀ g i, i ∈ ν.changed g.val → a g (ν.slot i) = a' g (ν.slot i)) :
    selectedEndpoint ν block side a = selectedEndpoint ν block side a' := by
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs with h
  · rw [ha g i h.2]
  · rfl

theorem selectedProduct_ext {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (u u' : P.BigAux J)
    (hu : ∀ g i, i ∈ ν.changed g.val → u g i = u' g i) :
    selectedProduct ν block side u = selectedProduct ν block side u' := by
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs with h
  · rw [hu g i h.2]
  · rfl

/-- In an actual residual family, coefficients use only changed designated
endpoint slots and free auxiliary labels. Shared endpoint labels are absent. -/
theorem residual_coefficient_changed_ext {F : FixedData} {P : PrimeGroups} {J m Q : ℕ}
    {h ξ : ℝ} (B : Family F P J m) (hB : B.Residual Q h ξ) (v : Fin B.count)
    (a a' b b' : P.BigLabels (J + F.ell)) (u u' : P.BigAux J)
    (ha : ∀ g i, i ∈ (B.pattern v).changed g.val →
      a g ((B.pattern v).slot i) = a' g ((B.pattern v).slot i))
    (hb : ∀ g i, i ∈ (B.pattern v).changed g.val →
      b g ((B.pattern v).slot i) = b' g ((B.pattern v).slot i))
    (hu : ∀ g i, i ∈ (B.pattern v).changed g.val → u g i = u' g i) :
    (B.pattern v).coefficient a b u = (B.pattern v).coefficient a' b' u' := by
  obtain ⟨raw, block, hrawchanged, hraw, hcomp⟩ := hB
  by_cases hv : v = raw
  · subst v
    rw [hraw, hraw]
  · have hc := (hcomp v hv).2.2
    rw [hc, hc]
    rw [selectedProduct_ext (B.pattern v) block false u u' hu,
      selectedProduct_ext (B.pattern v) block true u u' hu,
      selectedEndpoint_ext (B.pattern v) block false b b' hb,
      selectedEndpoint_ext (B.pattern v) block true a a' ha]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SharedRemoval
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

theorem changed_slot_unshared {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (g : P.Group) (i : Fin J) (hi : i ∈ ν.changed g) :
    ν.slot i ∈ unsharedSlots ν g := by
  rw [mem_unsharedSlots]
  rintro ⟨j, heq, hj⟩
  exact hj ((shared_slot_injective ν heq) ▸ hi)

theorem residual_coefficient_assemble_shared_ext {F : FixedData} {P : PrimeGroups}
    {J m Q : ℕ} {h ξ : ℝ} (B : Family F P J m) (hB : B.Residual Q h ξ)
    (v : Fin B.count) (z z' : SharedDraw (B.pattern v))
    (r s : UnsharedDraw (B.pattern v)) (u : P.Aux J) :
    (B.pattern v).coefficient (P.restrictBig (assembleLabels (B.pattern v) z r))
      (P.restrictBig (assembleLabels (B.pattern v) z s)) (fun g => u g.val) =
    (B.pattern v).coefficient (P.restrictBig (assembleLabels (B.pattern v) z' r))
      (P.restrictBig (assembleLabels (B.pattern v) z' s)) (fun g => u g.val) := by
  apply residual_coefficient_changed_ext B hB v
  · intro g i hi
    change assembleLabels (B.pattern v) z r g.val ((B.pattern v).slot i) =
      assembleLabels (B.pattern v) z' r g.val ((B.pattern v).slot i)
    have hm := changed_slot_unshared (B.pattern v) g.val i hi
    rw [show (B.pattern v).slot i =
      (⟨(B.pattern v).slot i, hm⟩ : {i // i ∈ unsharedSlots (B.pattern v) g.val}).val from rfl,
      assembleLabels_unshared, assembleLabels_unshared]
  · intro g i hi
    change assembleLabels (B.pattern v) z s g.val ((B.pattern v).slot i) =
      assembleLabels (B.pattern v) z' s g.val ((B.pattern v).slot i)
    have hm := changed_slot_unshared (B.pattern v) g.val i hi
    rw [show (B.pattern v).slot i =
      (⟨(B.pattern v).slot i, hm⟩ : {i // i ∈ unsharedSlots (B.pattern v) g.val}).val from rfl,
      assembleLabels_unshared, assembleLabels_unshared]
  · intro g i hi
    rfl

theorem sharedDrawLaw_nonneg {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (z : SharedDraw ν) (hV : ∀ g, 0 ≤ P.V g) :
    0 ≤ sharedDrawLaw ν z := by
  apply productLaw_nonneg
  intro i p
  exact inv_nonneg.mpr (mul_nonneg (hV i.1) (Nat.cast_nonneg p.val))

theorem sharedExclusionMass_nonneg {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (n n' D : ℕ) (hV : ∀ g, 0 ≤ P.V g) :
    0 ≤ sharedExclusionMass ν n n' D := by
  apply Finset.sum_nonneg
  intro z hz
  split_ifs
  · exact sharedDrawLaw_nonneg ν z hV
  · rfl

theorem sharedDrawLaw_good_mass {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (n n' D : ℕ) (hV : ∀ g, P.V g ≠ 0) :
    (∑ z : SharedDraw ν, if GoodSharedDraw ν n n' D z then sharedDrawLaw ν z else 0) =
      1 - sharedExclusionMass ν n n' D := by
  have heq : (∑ z : SharedDraw ν,
      if GoodSharedDraw ν n n' D z then sharedDrawLaw ν z else 0) +
      sharedExclusionMass ν n n' D = 1 := by
    rw [sharedExclusionMass, ← Finset.sum_add_distrib, ← sharedDrawLaw_sum ν hV]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h : GoodSharedDraw ν n n' D z
    · have he : ¬∃ i : SharedIndex ν,
          (z i).val ∈ sharedForbidden ν n n' D i (fun j => z j.val) := by
        simpa only [GoodSharedDraw, not_exists] using h
      simp only [h, he, if_true, if_false, add_zero]
    · have he : ∃ i : SharedIndex ν,
          (z i).val ∈ sharedForbidden ν n n' D i (fun j => z j.val) := by
        simpa only [GoodSharedDraw, not_forall, not_not] using h
      simp only [h, he, if_true, if_false, zero_add]
  linarith

/-- Discarding shared draws has exactly their harmonic mass as cost when the
remaining row is independent of those draws. -/
theorem shared_constant_removal_norm {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (n n' D : ℕ) (hV : ∀ g, 0 < P.V g) (c : ℂ) :
    ‖(∑ z : SharedDraw ν, if GoodSharedDraw ν n n' D z
      then (sharedDrawLaw ν z : ℂ) * c else 0) - c‖ =
        sharedExclusionMass ν n n' D * ‖c‖ := by
  have hsum : (∑ z : SharedDraw ν, if GoodSharedDraw ν n n' D z
      then (sharedDrawLaw ν z : ℂ) * c else 0) =
        ((1 - sharedExclusionMass ν n n' D : ℝ) : ℂ) * c := by
    rw [← sharedDrawLaw_good_mass ν n n' D (fun g => (hV g).ne'), Complex.ofReal_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h : GoodSharedDraw ν n n' D z <;> simp only [h, if_true, if_false,
      Complex.ofReal_zero, zero_mul]
  rw [hsum]
  have heq : ((1 - sharedExclusionMass ν n n' D : ℝ) : ℂ) * c - c =
      -(sharedExclusionMass ν n n' D : ℂ) * c := by
    push_cast
    ring
  rw [heq, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sharedExclusionMass_nonneg ν n n' D (fun g => (hV g).le))]

theorem shared_constant_removal_negligible (P : Blueprint.Analytic.Geometry)
    (J ell m : ℕ) (r A B K : ℝ) (hr : 0 < r) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (G : Blueprint.Analytic.PrimeGroups) (ν : Pattern G.graph J ell m)
        (n n' D : ℕ) (c : ℂ),
        Blueprint.Analytic.Admissible P x G → 0 < n → 0 < n' → 0 < D →
        (n : ℝ) ≤ x ^ r → (n' : ℝ) ≤ x ^ r → (D : ℝ) ≤ x ^ r →
        ‖c‖ ≤ K * Blueprint.Analytic.L x ^ B →
        ‖(∑ z : SharedDraw ν, if GoodSharedDraw ν n n' D z
          then (sharedDrawLaw ν z : ℂ) * c else 0) - c‖ ≤
            Blueprint.Analytic.L x ^ (-A) := by
  filter_upwards [shared_exclusion_mass_fixed_cost P J ell m r A B K hr hK]
    with x hx
  intro G ν n n' D c hG hn hn' hD hnx hn'x hDx hc
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [Blueprint.Analytic.graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  rw [shared_constant_removal_norm ν n n' D hV c]
  calc
    _ ≤ sharedExclusionMass ν n n' D * (K * Blueprint.Analytic.L x ^ B) :=
      mul_le_mul_of_nonneg_left hc (sharedExclusionMass_nonneg ν n n' D (fun g => (hV g).le))
    _ = K * Blueprint.Analytic.L x ^ B * sharedExclusionMass ν n n' D := mul_comm _ _
    _ ≤ _ := hx G ν n n' D hG hn hn' hD hnx hn'x hDx

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ResidualCoefficient
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

/-- A fixed reference shared draw realizes the residual coefficient as a
function of only the designated free draw and two unshared endpoint lists. -/
def residualUnsharedCoefficient {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (v : Fin B.count)
    (z₀ : SharedDraw (B.pattern v)) (u : FreeDraw (B.pattern v))
    (r s : UnsharedDraw (B.pattern v)) : ℂ :=
  (B.pattern v).coefficient (G.restrictBig (assembleLabels (B.pattern v) z₀ r))
    (G.restrictBig (assembleLabels (B.pattern v) z₀ s))
    (fun g => assembleAux (B.pattern v) u z₀ g.val)

theorem residualUnsharedCoefficient_eq {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m Q : ℕ} {h ξ : ℝ} (B : Family F G J m) (hB : B.Residual Q h ξ)
    (v : Fin B.count) (z z₀ unused : SharedDraw (B.pattern v))
    (u : FreeDraw (B.pattern v)) (r s : UnsharedDraw (B.pattern v)) :
    (B.pattern v).coefficient (G.restrictBig (assembleLabels (B.pattern v) z r))
      (G.restrictBig (assembleLabels (B.pattern v) z s))
      (fun g => assembleAux (B.pattern v) u unused g.val) =
      residualUnsharedCoefficient B v z₀ u r s := by
  rw [residual_coefficient_assemble_shared_ext B hB v z z₀ r s]
  exact coefficient_assembleAux_unused_ext (B.pattern v) _ _ u unused z₀

theorem banned_residual_coefficient_good {P : Geometry} {G : Blueprint.Analytic.PrimeGroups}
    {J m Q : ℕ} {h ξ : ℝ} (B : Family P.graph G.graph J m) (hB : B.Residual Q h ξ)
    (v : Fin B.count) (k : ℤ) (ζ : ℝ)
    (z z₀ unused : SharedDraw (B.pattern v)) (u : FreeDraw (B.pattern v))
    (n n' : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0) (hD : freeDrawProduct (B.pattern v) u ≠ 0)
    (hz : GoodSharedDraw (B.pattern v) n n' (freeDrawProduct (B.pattern v) u) z)
    (r s : UnsharedDraw (B.pattern v)) :
    bannedPatternCoefficient (B.model k ζ) (B.pattern v)
      (assembleAux (B.pattern v) u unused) z r s =
      if UnsharedBan (B.pattern v) r s u then residualUnsharedCoefficient B v z₀ u r s else 0 := by
  have hgood := (goodSharedDraw_iff (B.pattern v) n n' _ hn hn' hD z).mp hz
  unfold bannedPatternCoefficient
  rw [pattern_ban_assemble_iff (B.pattern v) z r s u unused (fun i => (hgood.1 i).2.2),
    residualUnsharedCoefficient_eq B hB v z z₀ unused u r s]

end Erdos821.P5Core

end
end
