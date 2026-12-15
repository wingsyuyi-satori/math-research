module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU050
public import XU057
public import XU058
public import XU060
public import XUCommon

@[expose] public section

-- Source module Erdos821.P3High.EdgeRelabel
section
/-! Conditional edge rows: constraining fresh target slots to prescribed values costs one
tilted point mass (times two, for the free-label ban) per slot.  The constrained slots are
filled after stores, promotions and the step are fixed; the coefficient is replaced by its
pattern supremum (the majorant model has the same pattern mass). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.S2High Erdos821.P3Lowrank

attribute [local instance] bmsFintype

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Tilted point mass of a natural value in a big group; zero outside the group. -/
def muHat (F : FixedData) (P : PrimeGroups) (n : ℕ) (g : P.BigGroup) (v : ℕ) : ℝ :=
  if hv : v ∈ P.primes g.val then tiltedMu F P n g.val ⟨v, hv⟩ else 0

theorem muHat_nonneg (F : FixedData) (P : PrimeGroups) (n : ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (g : P.BigGroup) (v : ℕ) : 0 ≤ muHat F P n g v := by
  unfold muHat
  split_ifs with hv
  · exact (hμ g ⟨v, hv⟩).le
  · exact le_rfl

theorem muHat_of_mem (F : FixedData) (P : PrimeGroups) (n : ℕ) (g : P.BigGroup)
    (p : P.Prime g.val) : muHat F P n g p.val = tiltedMu F P n g.val p := by
  unfold muHat
  rw [dif_pos p.property]

def edgeFresh (A : Model F P J m) {s : P.MemoryState (J + F.ell)} (c : EdgeChoice A s)
    (x : P.BigGroup × Fin (J + F.ell)) : Prop :=
  ¬ (A.pattern c.2.2.1).shared x.1.val x.2 ∧ x.2 ∉ c.2.2.2.2.2.1 x.1

def edgeSlotCond (A : Model F P J m) {s : P.MemoryState (J + F.ell)}
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) (t : P.MemoryState (J + F.ell))
    (c : EdgeChoice A s) (x : P.BigGroup × Fin (J + F.ell)) : Prop :=
  edgeFresh A c x ∧ ((permuteActive c.2.1 t).2.1 x.1.val x.2).val = vals x

/-- Indicator multiplier constraining the fresh slots `Sl` of one edge. -/
def edgeMult (A : Model F P J m) (Sl : Finset (P.BigGroup × Fin (J + F.ell)))
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ :=
  fun _ t c => if ∀ x ∈ Sl, edgeSlotCond A vals t c x then 1 else 0

theorem norm_imaginaryPower (k : ℕ) (ζ : ℝ) : ‖imaginaryPower k ζ‖ = 1 := by
  unfold imaginaryPower
  rw [show (ζ : ℂ) * (Real.log k : ℂ) * Complex.I = ((ζ * Real.log k : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem coefficient_le_sup {ell : ℕ} (ν : Pattern P J ell m) (a b : P.BigLabels (J + ell))
    (u : P.BigAux J) : ‖ν.coefficient a b u‖ ≤ coefficientSup ν := by
  unfold coefficientSup
  exact le_csSup (Set.finite_range _).bddAbove ⟨(a, b, u), rfl⟩

theorem norm_coef_major (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ =
      |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s)
        (permuteActive c.2.1 t) c.2.2.2.2| * coefficientSup (A.pattern c.2.2.1) := by
  have hsup := coefficientSup_nonneg (A.pattern c.2.2.1)
  simp only [edgeChoiceCoefficient]
  rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  split_ifs
  · rw [norm_mul, norm_imaginaryPower, mul_one]
    change ‖((coefficientSup (A.pattern c.2.2.1) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsup]
  · rw [norm_star, norm_mul, norm_imaginaryPower, mul_one]
    change ‖((coefficientSup (A.pattern c.2.2.1) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsup]

theorem norm_coef_le_major (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    ‖edgeChoiceCoefficient A n rho theta i s t c‖ ≤
      ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ := by
  rw [norm_coef_major]
  simp only [edgeChoiceCoefficient]
  rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split_ifs
  · rw [norm_mul, norm_imaginaryPower, mul_one]
    exact coefficient_le_sup _ _ _ _
  · rw [norm_star, norm_mul, norm_imaginaryPower, mul_one]
    exact coefficient_le_sup _ _ _ _

/-- Replacing a fresh target label by a label outside the ban keeps the raw edge valid. -/
theorem rawEdgeValid_relabel (A : Model F P J m) (ν : Pattern P J F.ell m) (fwd : Bool)
    (u : P.Aux J) (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss)
    (g : P.BigGroup) (h : Fin (J + F.ell)) (p : P.Prime g.val)
    (hv : rawEdgeValid A ν fwd u ss tt tr) (hsh : ¬ ν.shared g.val h) (hpr : h ∉ tr.2.1 g)
    (hban : ∀ i ∈ ν.changed g.val, u g.val i ≠ p) :
    rawEdgeValid A ν fwd u ss (relabelState g h p tt) tr := by
  dsimp only [rawEdgeValid] at hv ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  refine ⟨h1, ?_, ?_, ?_, h5, ?_⟩
  · intro g'
    have hne : g'.val ≠ g.val := by
      intro he
      have h1' := g'.property
      have h2' := g.property
      rw [he] at h1'
      rw [h1'] at h2'
      exact Bool.false_ne_true h2'
    change Function.Injective (relabelLabels tt.2.1 g h p g'.val) ∧
      ∀ i, tt.1 g' (relabelLabels tt.2.1 g h p g'.val i) = 0
    rw [relabelLabels_ne_group _ g h p _ hne]
    exact h2 g'
  · intro g' i hsh'
    change ss.2.1 g' i = relabelLabels tt.2.1 g h p g' i
    by_cases hg : g' = g.val
    · subst hg
      have hi : i ≠ h := fun hi => hsh (hi ▸ hsh')
      rw [relabelLabels_ne_slot _ g h p i hi]
      exact h3 _ i hsh'
    · rw [relabelLabels_ne_group _ g h p g' hg]
      exact h3 g' i hsh'
  · intro g' i hi j
    refine ⟨(h4 g' i hi j).1, ?_⟩
    change u g' i ≠ relabelLabels tt.2.1 g h p g' j
    by_cases hg : g' = g.val
    · subst hg
      by_cases hj : j = h
      · subst hj
        rw [relabelLabels_self]
        exact hban i hi
      · rw [relabelLabels_ne_slot _ g h p j hj]
        exact (h4 _ i hi j).2
    · rw [relabelLabels_ne_group _ g h p g' hg]
      exact (h4 g' i hi j).2
  · intro g'
    obtain ⟨a1, a2, a3, a4, a5⟩ := h6 g'
    refine ⟨a1, a2, a3, ?_, a5⟩
    intro i
    obtain ⟨b1, b2, b3⟩ := a4 i
    refine ⟨?_, b2, b3⟩
    change _ = relabelLabels tt.2.1 g h p g'.val i.val
    have hx : (g', i.val) ≠ (g, h) := by
      intro he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hih⟩ := he
      exact hpr (hih ▸ i.property)
    rw [relabelLabels_of_ne _ g h p g' i.val hx]
    exact b1

/-- The edge weight apart from its fresh tilted masses. -/
def edgeRest (n : ℕ) (rho : ℝ) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss) : ℝ :=
  ν.auxMass u * (∏ g : P.BigGroup, (P.V g.val) ^ (-((tr.2.1 g).card : ℤ))) *
    smallTargetFactor (P := P) F * smallDamping F J ss.1 * smallDamping F J tt.1 *
    rho ^ ((∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card) +
      (∑ g : P.BigGroup, (zeroMemoryIndices (tt.2.2 g)).card))

theorem rawEdgeWeight_eq (A : Model F P J m) (n : ℕ) (rho : ℝ) (ν : Pattern P J F.ell m)
    (u : P.Aux J) (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss) :
    rawEdgeWeight A n rho ν u ss tt tr =
      freshBigFactor F n ν tr.2.1 tt.2.1 * edgeRest n rho ν u ss tt tr := by
  unfold rawEdgeWeight edgeRest
  ring

theorem freshBigFactor_relabel (n : ℕ) (ν : Pattern P J F.ell m)
    (prom : P.BigGroup → Finset (Fin (J + F.ell))) (a : P.Labels (J + F.ell))
    (g : P.BigGroup) (h : Fin (J + F.ell)) (p : P.Prime g.val)
    (hsh : ¬ ν.shared g.val h) (hpr : h ∉ prom g) :
    freshBigFactor F n ν prom (relabelLabels a g h p) * tiltedMu F P n g.val (a g.val h) =
      freshBigFactor F n ν prom a * tiltedMu F P n g.val p := by
  have key := tilted_prod_relabel F n
    (fun x : P.BigGroup × Fin (J + F.ell) => ν.shared x.1.val x.2 ∨ x.2 ∈ prom x.1)
    a g h p (by simp only [not_or]; exact ⟨hsh, hpr⟩)
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
  unfold freshBigFactor
  convert key

theorem rawEdgeWeight_relabel (A : Model F P J m) (n : ℕ) (rho : ℝ) (ν : Pattern P J F.ell m)
    (u : P.Aux J) (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss)
    (g : P.BigGroup) (h : Fin (J + F.ell)) (p : P.Prime g.val)
    (hsh : ¬ ν.shared g.val h) (hpr : h ∉ tr.2.1 g) :
    rawEdgeWeight A n rho ν u ss (relabelState g h p tt) tr *
        tiltedMu F P n g.val (tt.2.1 g.val h) =
      rawEdgeWeight A n rho ν u ss tt tr * tiltedMu F P n g.val p := by
  rw [rawEdgeWeight_eq, rawEdgeWeight_eq]
  have hR : edgeRest n rho ν u ss (relabelState g h p tt) tr = edgeRest n rho ν u ss tt tr := rfl
  have hF := freshBigFactor_relabel n ν tr.2.1 tt.2.1 g h p hsh hpr
  change freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
      edgeRest n rho ν u ss (relabelState g h p tt) tr * tiltedMu F P n g.val (tt.2.1 g.val h) = _
  rw [hR]
  calc freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
        edgeRest n rho ν u ss tt tr * tiltedMu F P n g.val (tt.2.1 g.val h)
      = (freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
          tiltedMu F P n g.val (tt.2.1 g.val h)) * edgeRest n rho ν u ss tt tr := by ring
    _ = (freshBigFactor F n ν tr.2.1 tt.2.1 * tiltedMu F P n g.val p) *
          edgeRest n rho ν u ss tt tr := by rw [hF]
    _ = _ := by ring

/-- One literal choice term of the majorant absolute edge kernel. -/
def eterm (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) (t : P.MemoryState (J + F.ell)) : ℝ :=
  if edgeChoiceValid (majorantModel A) .all i s t c then
    ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ else 0

theorem eterm_nonneg (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) (t : P.MemoryState (J + F.ell)) :
    0 ≤ eterm A n rho theta i s c t := by
  unfold eterm
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

theorem eterm_relabel (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) (t : P.MemoryState (J + F.ell))
    (x : P.BigGroup × Fin (J + F.ell)) (p : P.Prime x.1.val) (hfr : edgeFresh A c x)
    (hval : edgeChoiceValid (majorantModel A) .all i s t c)
    (hban : ∀ j ∈ (A.pattern c.2.2.1).changed x.1.val, c.2.2.2.1 x.1.val j ≠ p) :
    edgeChoiceValid (majorantModel A) .all i s (relabelState x.1 (c.2.1 x.1.val x.2) p t) c ∧
    eterm A n rho theta i s c t * tiltedMu F P n x.1.val p =
      eterm A n rho theta i s c (relabelState x.1 (c.2.1 x.1.val x.2) p t) *
        tiltedMu F P n x.1.val (t.2.1 x.1.val (c.2.1 x.1.val x.2)) := by
  have hval' : edgeChoiceValid (majorantModel A) .all i s
      (relabelState x.1 (c.2.1 x.1.val x.2) p t) c := by
    refine ⟨?_, trivial⟩
    have hv1 := hval.1
    change rawEdgeValid (majorantModel A) ((majorantModel A).pattern c.2.2.1) (edgeForward i)
      c.2.2.2.1 (permuteActive c.1 s)
      (permuteActive c.2.1 (relabelState x.1 (c.2.1 x.1.val x.2) p t)) c.2.2.2.2
    rw [permuteActive_relabel]
    exact rawEdgeValid_relabel _ _ _ _ _ _ _ x.1 x.2 p hv1 hfr.1 hfr.2 hban
  refine ⟨hval', ?_⟩
  unfold eterm
  rw [if_pos hval, if_pos hval', norm_coef_major, norm_coef_major, permuteActive_relabel]
  have hW := rawEdgeWeight_relabel A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s)
    (permuteActive c.2.1 t) c.2.2.2.2 x.1 x.2 p hfr.1 hfr.2
  have hW' := congrArg abs hW
  rw [abs_mul, abs_mul, abs_of_pos (hμ _ _), abs_of_pos (hμ _ _)] at hW'
  change _ * tiltedMu F P n x.1.val (t.2.1 x.1.val (c.2.1 x.1.val x.2)) = _ at hW'
  calc |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s)
          (permuteActive c.2.1 t) c.2.2.2.2| * coefficientSup (A.pattern c.2.2.1) *
        tiltedMu F P n x.1.val p
      = (|rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s)
          (permuteActive c.2.1 t) c.2.2.2.2| * tiltedMu F P n x.1.val p) *
          coefficientSup (A.pattern c.2.2.1) := by ring
    _ = _ := by rw [← hW']; ring

/-- Constraining one more fresh slot, uniformly in a relabelling-invariant constraint `Q`. -/
theorem edge_single (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (B : ℕ) (v : ℝ)
    (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (Q : P.MemoryState (J + F.ell) → Prop) (x : P.BigGroup × Fin (J + F.ell))
    (hQ : ∀ p t, Q (relabelState x.1 (c.2.1 x.1.val x.2) p t) ↔ Q t) (vx : ℕ) :
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if Q t.val ∧ (edgeFresh A c x ∧ ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).val = vx)
          then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) ≤
      2 * muHat F P n x.1 vx * ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
  have hf0 : ∀ t : BoundedMemoryState P (J + F.ell) B,
      0 ≤ eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
    fun t => mul_nonneg (eterm_nonneg _ _ _ _ _ _ _ _) (pow_nonneg hv _)
  have hR0 : 0 ≤ ∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) :=
    Finset.sum_nonneg fun t _ => by
      split_ifs
      · exact hf0 t
      · exact le_rfl
  have hRHS0 : 0 ≤ 2 * muHat F P n x.1 vx * ∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) :=
    mul_nonneg (mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _)) hR0
  by_cases hfr : edgeFresh A c x
  swap
  · rw [Finset.sum_eq_zero fun t _ => if_neg (fun h => hfr h.2.1)]
    exact hRHS0
  by_cases hvx : vx ∈ P.primes x.1.val
  swap
  · have hz : ∀ t : BoundedMemoryState P (J + F.ell) B, ¬ (Q t.val ∧ (edgeFresh A c x ∧
        ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).val = vx)) := by
      intro t h
      apply hvx
      rw [← h.2.2]
      exact ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).property
    rw [Finset.sum_eq_zero fun t _ => if_neg (hz t)]
    exact hRHS0
  let α : P.Prime x.1.val := ⟨vx, hvx⟩
  have hmu : muHat F P n x.1 vx = tiltedMu F P n x.1.val α := muHat_of_mem F P n x.1 α
  let k := c.2.1 x.1.val x.2
  let T := Finset.univ.filter (fun t : BoundedMemoryState P (J + F.ell) B =>
    Q t.val ∧ edgeChoiceValid (majorantModel A) .all i s t.val c ∧ t.val.2.1 x.1.val k = α)
  let S := Finset.univ.filter (fun t : BoundedMemoryState P (J + F.ell) B => Q t.val)
  let forb : Finset (P.Prime x.1.val) :=
    ((A.pattern c.2.2.1).changed x.1.val).image (c.2.2.2.1 x.1.val)
  let Q' := Finset.univ.filter (fun p : P.Prime x.1.val => p ∉ forb)
  have hforb : forb.card ≤ J := Finset.card_image_le.trans
    ((Finset.card_le_univ _).trans (Fintype.card_fin J).le)
  have hLHS : (∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val ∧ (edgeFresh A c x ∧ ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).val = vx)
        then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0)) =
      ∑ t ∈ T, eterm A n rho theta i s c t.val * P.memoryWeight v t.val := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hval : edgeChoiceValid (majorantModel A) .all i s t.val c
    · by_cases hc : Q t.val ∧ t.val.2.1 x.1.val k = α
      · rw [if_pos ⟨hc.1, hfr, congrArg Subtype.val hc.2⟩, if_pos ⟨hc.1, hval, hc.2⟩]
      · rw [if_neg, if_neg]
        · exact fun h => hc ⟨h.1, h.2.2⟩
        · exact fun h => hc ⟨h.1, Subtype.ext h.2.2⟩
    · have hf : eterm A n rho theta i s c t.val = 0 := by
        unfold eterm
        rw [if_neg hval]
      rw [hf, zero_mul]
      split_ifs <;> rfl
  have hS : (∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0)) =
      ∑ t ∈ S, eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
    (Finset.sum_filter _ _).symm
  have key := relabel_sum_le
    (fun t : BoundedMemoryState P (J + F.ell) B =>
      eterm A n rho theta i s c t.val * P.memoryWeight v t.val) T S Q'
    (fun t p => relabelB x.1 k p t) (tiltedMu F P n x.1.val) (tiltedMu F P n x.1.val α) (1 / 2)
    (fun t _ => hf0 t) (fun t _ => hf0 t) (hμ _ _).le (by norm_num) (hmassJ x.1 forb hforb)
    (by
      intro t ht p _
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, (hQ p t.val).mpr ht.2.1⟩)
    (by
      intro t1 ht1 p1 _ t2 ht2 p2 _ he
      have he' : relabelState x.1 k p1 t1.val = relabelState x.1 k p2 t2.val :=
        congrArg Subtype.val he
      have hp : p1 = p2 := by
        have h3 := congrArg (fun z : P.MemoryState (J + F.ell) => z.2.1 x.1.val k) he'
        change relabelLabels t1.val.2.1 x.1 k p1 x.1.val k =
          relabelLabels t2.val.2.1 x.1 k p2 x.1.val k at h3
        rwa [relabelLabels_self, relabelLabels_self] at h3
      refine ⟨?_, hp⟩
      apply Subtype.ext
      have h1 : t1.val.2.1 x.1.val k = α := (Finset.mem_filter.1 ht1).2.2.2
      have h2 : t2.val.2.1 x.1.val k = α := (Finset.mem_filter.1 ht2).2.2.2
      calc t1.val = relabelState x.1 k α (relabelState x.1 k p1 t1.val) := by
            rw [relabelState_relabel, ← h1, relabelState_eq_self]
        _ = relabelState x.1 k α (relabelState x.1 k p2 t2.val) := by rw [he']
        _ = t2.val := by rw [relabelState_relabel, ← h2, relabelState_eq_self])
    (by
      intro t ht p hp
      obtain ⟨-, -, hval, hlab⟩ := Finset.mem_filter.1 ht
      have hpf : p ∉ forb := (Finset.mem_filter.1 hp).2
      have hban : ∀ j ∈ (A.pattern c.2.2.1).changed x.1.val, c.2.2.2.1 x.1.val j ≠ p :=
        fun j hj he => hpf (Finset.mem_image.2 ⟨j, hj, he⟩)
      have hr := (eterm_relabel A n rho theta i hμ s c t.val x p hfr hval hban).2
      change eterm A n rho theta i s c t.val * P.memoryWeight v t.val * tiltedMu F P n x.1.val p =
        eterm A n rho theta i s c (relabelState x.1 k p t.val) *
          P.memoryWeight v (relabelState x.1 k p t.val) * tiltedMu F P n x.1.val α
      rw [memoryWeight_relabelState, ← hlab]
      calc eterm A n rho theta i s c t.val * P.memoryWeight v t.val * tiltedMu F P n x.1.val p
          = (eterm A n rho theta i s c t.val * tiltedMu F P n x.1.val p) *
              P.memoryWeight v t.val := by ring
        _ = _ := by rw [hr]; ring)
  rw [hLHS, hS, hmu]
  calc _ ≤ tiltedMu F P n x.1.val α / (1 / 2) *
        ∑ t ∈ S, eterm A n rho theta i s c t.val * P.memoryWeight v t.val := key
    _ = _ := by ring

/-- All constrained fresh slots of one edge choice. -/
theorem edge_slots (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (B : ℕ) (v : ℝ)
    (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    ∀ Sl : Finset (P.BigGroup × Fin (J + F.ell)),
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x
          then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) ≤
      (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
        eterm A n rho theta i s c t.val * P.memoryWeight v t.val := by
  intro Sl
  induction Sl using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
      have hrw : ∀ t : BoundedMemoryState P (J + F.ell) B,
          (if ∀ x ∈ insert y S, edgeSlotCond A vals t.val c x
            then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) =
          (if (∀ x ∈ S, edgeSlotCond A vals t.val c x) ∧ (edgeFresh A c y ∧
              ((permuteActive c.2.1 t.val).2.1 y.1.val y.2).val = vals y)
            then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
        intro t
        by_cases h1 : ∀ x ∈ insert y S, edgeSlotCond A vals t.val c x
        · rw [if_pos h1, if_pos ⟨fun x hx => h1 x (Finset.mem_insert_of_mem hx),
            h1 y (Finset.mem_insert_self y S)⟩]
        · rw [if_neg h1, if_neg]
          rintro ⟨h2, h3⟩
          apply h1
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h3
          · exact h2 x hx
      rw [Finset.sum_congr rfl (fun t _ => hrw t)]
      have hQ : ∀ (p : P.Prime y.1.val) (t : P.MemoryState (J + F.ell)),
          (∀ x ∈ S, edgeSlotCond A vals (relabelState y.1 (c.2.1 y.1.val y.2) p t) c x) ↔
            (∀ x ∈ S, edgeSlotCond A vals t c x) := by
        intro p t
        have hx : ∀ x ∈ S, edgeSlotCond A vals (relabelState y.1 (c.2.1 y.1.val y.2) p t) c x ↔
            edgeSlotCond A vals t c x := by
          intro x hxS
          have hne : (x.1, x.2) ≠ (y.1, y.2) := by
            rw [Prod.mk.eta, Prod.mk.eta]
            rintro rfl
            exact hy hxS
          unfold edgeSlotCond
          rw [permuteActive_relabel]
          change edgeFresh A c x ∧
              (relabelLabels (permuteActive c.2.1 t).2.1 y.1 y.2 p x.1.val x.2).val = vals x ↔ _
          rw [relabelLabels_of_ne _ y.1 y.2 p x.1 x.2 hne]
        exact ⟨fun h x hxS => (hx x hxS).mp (h x hxS), fun h x hxS => (hx x hxS).mpr (h x hxS)⟩
      have hstep := edge_single A n rho theta i B v hv hμ hmassJ s c
        (fun t => ∀ x ∈ S, edgeSlotCond A vals t c x) y hQ (vals y)
      have hm0 : 0 ≤ 2 * muHat F P n y.1 (vals y) :=
        mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _)
      calc _ ≤ 2 * muHat F P n y.1 (vals y) * ∑ t : BoundedMemoryState P (J + F.ell) B,
              (if ∀ x ∈ S, edgeSlotCond A vals t.val c x
                then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
            convert hstep
        _ ≤ 2 * muHat F P n y.1 (vals y) * ((∏ x ∈ S, 2 * muHat F P n x.1 (vals x)) *
              ∑ t : BoundedMemoryState P (J + F.ell) B,
                eterm A n rho theta i s c t.val * P.memoryWeight v t.val) :=
            mul_le_mul_of_nonneg_left ih hm0
        _ = _ := by rw [Finset.prod_insert hy]; ring

theorem absEdge_eq_eterm (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t =
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s, eterm A n rho theta i s c t :=
  rfl

/-- The conditional weighted edge row: the constrained slots each cost a tilted point mass. -/
theorem edge_row_constrained (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (B : ℕ)
    (v : ℝ) (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p)
    (Sl : Finset (P.BigGroup × Fin (J + F.ell))) (vals : P.BigGroup × Fin (J + F.ell) → ℕ)
    (s : P.MemoryState (J + F.ell)) :
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        edgeK A n rho theta i (edgeMult A Sl vals) s t.val * P.memoryWeight v t.val ≤
      (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
        absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t.val *
          P.memoryWeight v t.val := by
  have hsym := edgeSymmetryFactor_nonneg P (J + F.ell)
  have hw : ∀ t : P.MemoryState (J + F.ell), 0 ≤ P.memoryWeight v t := fun t => pow_nonneg hv _
  have hle : ∀ t, edgeK A n rho theta i (edgeMult A Sl vals) s t ≤
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
        (if ∀ x ∈ Sl, edgeSlotCond A vals t c x then eterm A n rho theta i s c t else 0) := by
    intro t
    unfold edgeK
    apply mul_le_mul_of_nonneg_left _ hsym
    apply Finset.sum_le_sum
    intro c _
    unfold edgeMult
    by_cases hval : edgeChoiceValid A .all i s t c
    · have hval' : edgeChoiceValid (majorantModel A) .all i s t c := hval
      rw [if_pos hval]
      by_cases hS : ∀ x ∈ Sl, edgeSlotCond A vals t c x
      · rw [if_pos hS, if_pos hS, mul_one]
        unfold eterm
        rw [if_pos hval']
        exact norm_coef_le_major A n rho theta i s t c
      · rw [if_neg hS, if_neg hS, mul_zero]
    · rw [if_neg hval]
      split_ifs
      · exact eterm_nonneg _ _ _ _ _ _ _ _
      · exact le_rfl
  calc ∑ t : BoundedMemoryState P (J + F.ell) B,
        edgeK A n rho theta i (edgeMult A Sl vals) s t.val * P.memoryWeight v t.val
      ≤ ∑ t : BoundedMemoryState P (J + F.ell) B,
          (edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
            (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x then eterm A n rho theta i s c t.val
              else 0)) * P.memoryWeight v t.val :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hle t.val) (hw t.val)
    _ = edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
          ∑ t : BoundedMemoryState P (J + F.ell) B,
            (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x
              then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro t _
        split_ifs <;> ring
    _ ≤ edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
          (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
            eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
          edge_slots A n rho theta i B v hv hμ hmassJ s c vals Sl) hsym
    _ = _ := by
        simp_rw [absEdge_eq_eterm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro c _
        ring

end Erdos821.P3High

end
end

-- Source module Erdos821.P3High.GhostRelabel
section
/-! Conditional ghost rows.  A valid ghost choice into a bounded target is the same as its
deleted index sets and ordered birth batches (`GT`); constraining an ordered batch label to a
prescribed value keeps the factorial divisor and replaces its tilted mass by a point mass. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank

attribute [local instance] bmsFintype

variable {F : FixedData} {P : PrimeGroups}

/-- Deleted indices and an ordered batch of at most `B` labels in every big group. -/
abbrev GT (P : PrimeGroups) {M : ℕ} (s : P.MemoryState M) (B : ℕ) :=
  (g : P.BigGroup) → Finset (Fin (s.2.2 g).card) × (Σ b : Fin (B + 1), Fin b.val → P.Prime g.val)

def gtTarget {M B : ℕ} (s : P.MemoryState M) (tr : GT P s B) : P.MemoryState M :=
  (s.1, s.2.1, fun g => deleteMemoryIndices (s.2.2 g) (tr g).1 + zeroBirthBatch (tr g).2.2)

def gtValid {M B : ℕ} {s : P.MemoryState M} (tr : GT P s B) : Prop :=
  ∀ g, (tr g).1 ⊆ zeroMemoryIndices (s.2.2 g)

def gtGroupWeight (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1)) {M B : ℕ}
    (s : P.MemoryState M) (g : P.BigGroup)
    (y : Finset (Fin (s.2.2 g).card) × (Σ b : Fin (B + 1), Fin b.val → P.Prime g.val)) : ℝ :=
  (-eta F n i / rho) ^ y.1.card *
    (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices (s.2.2 g)).card - y.1.card) *
    ((y.2.1.val.factorial : ℝ))⁻¹ *
    (-eta F n i * P.V g.val / rho) ^ y.2.1.val *
    ∏ h : Fin y.2.1.val, tiltedMu F P n g.val (y.2.2 h)

def gtWeight (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1)) {M B : ℕ}
    {s : P.MemoryState M} (tr : GT P s B) : ℝ :=
  ∏ g : P.BigGroup, gtGroupWeight F n rho i s g (tr g)

theorem card_le_memorySize {M : ℕ} (t : P.MemoryState M) (g : P.BigGroup) :
    (t.2.2 g).card ≤ P.memorySize t := by
  unfold PrimeGroups.memorySize
  exact Finset.single_le_sum (f := fun h => (t.2.2 h).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ g)

/-- Encode a ghost choice into a bounded target. -/
def gtEnc {M B : ℕ} (s t : P.MemoryState M) (ht : P.memorySize t ≤ B) (c : GhostChoice s t) :
    GT P s B :=
  fun g => (c.1 g, ⟨⟨(c.2.1 g).val, Nat.lt_succ_of_le
    ((Nat.le_of_lt_succ (c.2.1 g).isLt).trans ((card_le_memorySize t g).trans ht))⟩, c.2.2 g⟩)

theorem zeroBirthBatch_card' {g : P.Group} {b : ℕ} (p : Fin b → P.Prime g) :
    (zeroBirthBatch p).card = b := by
  simp [zeroBirthBatch]

theorem gtTarget_card {M B : ℕ} (s : P.MemoryState M) (tr : GT P s B) (g : P.BigGroup) :
    ((gtTarget s tr).2.2 g).card = (s.2.2 g).card - (tr g).1.card + (tr g).2.1.val := by
  simp only [gtTarget, Multiset.card_add, deleteMemoryIndices_card, zeroBirthBatch_card']

/-- Decode a bounded transition into a target and a literal ghost choice. -/
def gtDec {M B : ℕ} (s : P.MemoryState M) (tr : GT P s B)
    (hb : P.memorySize (gtTarget s tr) ≤ B) :
    Σ t : BoundedMemoryState P M B, GhostChoice s t.val :=
  ⟨⟨gtTarget s tr, hb⟩, (fun g => (tr g).1, ⟨fun g => ⟨(tr g).2.1.val, by
    rw [gtTarget_card]; omega⟩, fun g => (tr g).2.2⟩)⟩

theorem ghost_sigma_ext {M B : ℕ} (s : P.MemoryState M) (t1 t2 : BoundedMemoryState P M B)
    (c1 : GhostChoice s t1.val) (c2 : GhostChoice s t2.val) (ht : t1 = t2)
    (h1 : c1.1 = c2.1) (h2 : ∀ g, (c1.2.1 g).val = (c2.2.1 g).val)
    (h3 : ∀ g, HEq (c1.2.2 g) (c2.2.2 g)) :
    (⟨t1, c1⟩ : Σ t : BoundedMemoryState P M B, GhostChoice s t.val) = ⟨t2, c2⟩ := by
  subst ht
  obtain ⟨A1, b1, l1⟩ := c1
  obtain ⟨A2, b2, l2⟩ := c2
  simp only at h1 h2 h3
  subst h1
  have hb : b1 = b2 := funext fun g => Fin.ext (h2 g)
  subst hb
  have hl : l1 = l2 := funext fun g => eq_of_heq (h3 g)
  subst hl
  rfl

/-- Valid bounded ghost row terms are exactly the valid bounded transitions. -/
theorem ghost_transfer {M B : ℕ} (s : P.MemoryState M) (H : GT P s B → ℝ) :
    ∑ t : BoundedMemoryState P M B, ∑ c : GhostChoice s t.val,
        (if (s.1 = t.val.1 ∧ s.2.1 = t.val.2.1) ∧ ghostChoiceValid c
          then H (gtEnc s t.val t.property c) else 0) =
      ∑ tr : GT P s B,
        (if gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B then H tr else 0) := by
  rw [← Fintype.sum_sigma (fun x : Σ t : BoundedMemoryState P M B, GhostChoice s t.val =>
    if (s.1 = x.1.val.1 ∧ s.2.1 = x.1.val.2.1) ∧ ghostChoiceValid x.2
      then H (gtEnc s x.1.val x.1.property x.2) else 0)]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have htarget : ∀ x : Σ t : BoundedMemoryState P M B, GhostChoice s t.val,
      (s.1 = x.1.val.1 ∧ s.2.1 = x.1.val.2.1) ∧ ghostChoiceValid x.2 →
        gtTarget s (gtEnc s x.1.val x.1.property x.2) = x.1.val := by
    intro x hx
    exact Prod.ext hx.1.1 (Prod.ext hx.1.2 (funext fun g => (hx.2 g).2))
  refine Finset.sum_bij' (fun x _ => gtEnc s x.1.val x.1.property x.2)
    (fun tr htr => gtDec s tr (Finset.mem_filter.1 htr).2.2) ?hi ?hj ?li ?ri ?hh
  case hi =>
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun g => (hx'.2 g).1, ?_⟩
    rw [htarget x hx']
    exact x.1.property
  case hj =>
    intro tr htr
    have htr' := (Finset.mem_filter.1 htr).2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨rfl, rfl⟩, fun g => ⟨htr'.1 g, rfl⟩⟩
  case li =>
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    obtain ⟨t, c⟩ := x
    refine ghost_sigma_ext s _ t _ c ?_ rfl (fun _ => rfl) (fun _ => HEq.rfl)
    exact Subtype.ext (htarget ⟨t, c⟩ hx')
  case ri =>
    intro tr _
    rfl
  case hh =>
    intro x _
    rfl

/-- The constraint at batch address `(g, h)`. -/
def gtValAt {M B : ℕ} {s : P.MemoryState M} (tr : GT P s B) (x : P.BigGroup × Fin B) : ℕ :=
  if hh : x.2.val < (tr x.1).2.1.val then ((tr x.1).2.2 ⟨x.2.val, hh⟩).val else 0

def gtSlotCond {M B : ℕ} {s : P.MemoryState M} (vals : P.BigGroup × Fin B → ℕ)
    (tr : GT P s B) (x : P.BigGroup × Fin B) : Prop :=
  x.2.val < (tr x.1).2.1.val ∧ gtValAt tr x = vals x

def ghostValAt {M B : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
    (x : P.BigGroup × Fin B) : ℕ :=
  if hh : x.2.val < (c.2.1 x.1).val then ((c.2.2 x.1 ⟨x.2.val, hh⟩)).val else 0

def ghostSlotCond {M B : ℕ} {s t : P.MemoryState M} (vals : P.BigGroup × Fin B → ℕ)
    (c : GhostChoice s t) (x : P.BigGroup × Fin B) : Prop :=
  x.2.val < (c.2.1 x.1).val ∧ ghostValAt c x = vals x

/-- Indicator multiplier constraining the ordered ghost batch addresses `Sl` at one visit. -/
def ghostMult {M B : ℕ} (Sl : Finset (P.BigGroup × Fin B)) (vals : P.BigGroup × Fin B → ℕ) :
    (s t : P.MemoryState M) → GhostChoice s t → ℝ :=
  fun _ _ c => if ∀ x ∈ Sl, ghostSlotCond vals c x then 1 else 0

/-- Replace the batch label of group `g` at ordered index `h` (if that index is born). -/
def gtRelabel {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (p : P.Prime g.val) (tr : GT P s B) : GT P s B :=
  Function.update tr g ((tr g).1, ⟨(tr g).2.1,
    if hh : h.val < (tr g).2.1.val then Function.update (tr g).2.2 ⟨h.val, hh⟩ p
    else (tr g).2.2⟩)

theorem gtRelabel_apply_self {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (p : P.Prime g.val) (tr : GT P s B) :
    gtRelabel g h p tr g = ((tr g).1, ⟨(tr g).2.1,
      if hh : h.val < (tr g).2.1.val then Function.update (tr g).2.2 ⟨h.val, hh⟩ p
      else (tr g).2.2⟩) := by
  simp only [gtRelabel, Function.update_self]

theorem gtRelabel_apply_ne {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (g' : P.BigGroup) (hg : g' ≠ g) :
    gtRelabel g h p tr g' = tr g' := by
  simp only [gtRelabel, Function.update_of_ne hg]

theorem gtRelabel_fst {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (g' : P.BigGroup) :
    (gtRelabel g h p tr g').1 = (tr g').1 := by
  by_cases hg : g' = g
  · subst hg
    rw [gtRelabel_apply_self]
  · rw [gtRelabel_apply_ne g h p tr g' hg]

theorem gtRelabel_batch {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (g' : P.BigGroup) :
    (gtRelabel g h p tr g').2.1 = (tr g').2.1 := by
  by_cases hg : g' = g
  · subst hg
    rw [gtRelabel_apply_self]
  · rw [gtRelabel_apply_ne g h p tr g' hg]

theorem gtValid_relabel {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (p : P.Prime g.val) (tr : GT P s B) : gtValid (gtRelabel g h p tr) ↔ gtValid tr := by
  unfold gtValid
  simp only [gtRelabel_fst]

theorem memorySize_gtTarget_relabel {M B : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (h : Fin B) (p : P.Prime g.val) (tr : GT P s B) :
    P.memorySize (gtTarget s (gtRelabel g h p tr)) = P.memorySize (gtTarget s tr) := by
  unfold PrimeGroups.memorySize
  apply Finset.sum_congr rfl
  intro g' _
  rw [gtTarget_card, gtTarget_card, gtRelabel_fst, gtRelabel_batch]

def valOf {B : ℕ} {g : P.BigGroup} {k : ℕ}
    (y : Finset (Fin k) × (Σ b : Fin (B + 1), Fin b.val → P.Prime g.val)) (h : Fin B) : ℕ :=
  if hh : h.val < y.2.1.val then (y.2.2 ⟨h.val, hh⟩).val else 0

theorem gtValAt_eq {M B : ℕ} {s : P.MemoryState M} (tr : GT P s B) (x : P.BigGroup × Fin B) :
    gtValAt tr x = valOf (tr x.1) x.2 := rfl

theorem gtValAt_relabel_self {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (hh : h.val < (tr g).2.1.val) :
    gtValAt (gtRelabel g h p tr) (g, h) = p.val := by
  rw [gtValAt_eq]
  show valOf (gtRelabel g h p tr g) h = p.val
  rw [gtRelabel_apply_self]
  simp only [valOf, dif_pos hh, Function.update_self]

theorem gtValAt_relabel_ne {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (x : P.BigGroup × Fin B) (hx : x ≠ (g, h)) :
    gtValAt (gtRelabel g h p tr) x = gtValAt tr x := by
  rcases x with ⟨g', h'⟩
  rw [gtValAt_eq, gtValAt_eq]
  show valOf (gtRelabel g h p tr g') h' = valOf (tr g') h'
  by_cases hg : g' = g
  · subst hg
    have hh' : h' ≠ h := fun he => hx (by rw [he])
    rw [gtRelabel_apply_self]
    unfold valOf
    by_cases hb : h'.val < (tr g').2.1.val
    · simp only [dif_pos hb]
      by_cases hh : h.val < (tr g').2.1.val
      · simp only [dif_pos hh]
        rw [Function.update_of_ne]
        intro he
        apply hh'
        exact Fin.ext (Fin.mk.inj he)
      · simp only [dif_neg hh]
    · simp only [dif_neg hb]
  · rw [gtRelabel_apply_ne g h p tr g' hg]

theorem gtRelabel_relabel {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (p q : P.Prime g.val) (tr : GT P s B) :
    gtRelabel g h p (gtRelabel g h q tr) = gtRelabel g h p tr := by
  funext g'
  by_cases hg : g' = g
  · subst hg
    rw [gtRelabel_apply_self, gtRelabel_apply_self, gtRelabel_apply_self]
    by_cases hh : h.val < (tr g').2.1.val
    · simp only [dif_pos hh, Function.update_idem]
    · simp only [dif_neg hh]
  · rw [gtRelabel_apply_ne g h p _ g' hg, gtRelabel_apply_ne g h q _ g' hg,
      gtRelabel_apply_ne g h p _ g' hg]

theorem gtRelabel_eq_self {M B : ℕ} {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B)
    (tr : GT P s B) (hh : h.val < (tr g).2.1.val) :
    gtRelabel g h ((tr g).2.2 ⟨h.val, hh⟩) tr = tr := by
  funext g'
  by_cases hg : g' = g
  · subst hg
    rw [gtRelabel_apply_self]
    simp only [dif_pos hh, Function.update_eq_self]
  · rw [gtRelabel_apply_ne g h _ tr g' hg]

theorem prod_update_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (x : ι)
    (a c d : ℝ) (h : a * c = f x * d) :
    (∏ y, Function.update f x a y) * c = (∏ y, f y) * d := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ x),
    Finset.prod_eq_mul_prod_diff_singleton x f (fun hx => (hx (Finset.mem_univ x)).elim)]
  calc a * (∏ y ∈ Finset.univ \ {x}, f y) * c = (a * c) * ∏ y ∈ Finset.univ \ {x}, f y := by
        ring
    _ = _ := by rw [h]; ring

theorem gtWeight_relabel (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1)) {M B : ℕ}
    {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B) (p : P.Prime g.val) (tr : GT P s B)
    (hh : h.val < (tr g).2.1.val) :
    gtWeight F n rho i (gtRelabel g h p tr) * tiltedMu F P n g.val ((tr g).2.2 ⟨h.val, hh⟩) =
      gtWeight F n rho i tr * tiltedMu F P n g.val p := by
  unfold gtWeight
  have hpt : (fun g' => gtGroupWeight F n rho i s g' (gtRelabel g h p tr g')) =
      Function.update (fun g' => gtGroupWeight F n rho i s g' (tr g')) g
        (gtGroupWeight F n rho i s g (gtRelabel g h p tr g)) := by
    funext g'
    by_cases hg : g' = g
    · subst hg
      rw [Function.update_self]
    · rw [Function.update_of_ne hg, gtRelabel_apply_ne g h p tr g' hg]
  rw [show (∏ g', gtGroupWeight F n rho i s g' (gtRelabel g h p tr g')) =
    ∏ g', (fun g' => gtGroupWeight F n rho i s g' (gtRelabel g h p tr g')) g' from rfl, hpt]
  apply prod_update_scale
  rw [gtRelabel_apply_self]
  unfold gtGroupWeight
  simp only [dif_pos hh]
  have hin : (fun h' => tiltedMu F P n g.val (Function.update (tr g).2.2 ⟨h.val, hh⟩ p h')) =
      Function.update (fun h' => tiltedMu F P n g.val ((tr g).2.2 h')) ⟨h.val, hh⟩
        (tiltedMu F P n g.val p) := by
    funext h'
    by_cases he : h' = ⟨h.val, hh⟩
    · subst he
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne he, Function.update_of_ne he]
  have key := prod_update_scale (fun h' => tiltedMu F P n g.val ((tr g).2.2 h')) ⟨h.val, hh⟩
    (tiltedMu F P n g.val p) (tiltedMu F P n g.val ((tr g).2.2 ⟨h.val, hh⟩))
    (tiltedMu F P n g.val p) (mul_comm _ _)
  rw [← hin] at key
  calc _ = ((-eta F n i / rho) ^ (tr g).1.card *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices (s.2.2 g)).card - (tr g).1.card) *
        (((tr g).2.1.val.factorial : ℝ))⁻¹ *
        (-eta F n i * P.V g.val / rho) ^ (tr g).2.1.val) *
        ((∏ h', tiltedMu F P n g.val (Function.update (tr g).2.2 ⟨h.val, hh⟩ p h')) *
          tiltedMu F P n g.val ((tr g).2.2 ⟨h.val, hh⟩)) := by ring
    _ = _ := by rw [key]; ring

/-- One absolute ghost transition term with its target weight. -/
def gtTerm (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1)) {M B : ℕ} (v : ℝ)
    (s : P.MemoryState M) (tr : GT P s B) : ℝ :=
  if gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B then
    |gtWeight F n rho i tr| * P.memoryWeight v (gtTarget s tr) else 0

theorem gtTerm_nonneg (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1)) {M B : ℕ} (v : ℝ)
    (hv : 0 ≤ v) (s : P.MemoryState M) (tr : GT P s B) : 0 ≤ gtTerm F n rho i v s tr := by
  unfold gtTerm
  split_ifs
  · exact mul_nonneg (abs_nonneg _) (pow_nonneg hv _)
  · exact le_rfl

theorem ghost_single (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1)) {M B : ℕ} (v : ℝ)
    (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (s : P.MemoryState M) (Q : GT P s B → Prop) (x : P.BigGroup × Fin B)
    (hQ : ∀ p tr, Q (gtRelabel x.1 x.2 p tr) ↔ Q tr) (vx : ℕ) :
    ∑ tr : GT P s B, (if Q tr ∧ (x.2.val < (tr x.1).2.1.val ∧ gtValAt tr x = vx)
        then gtTerm F n rho i v s tr else 0) ≤
      muHat F P n x.1 vx * ∑ tr : GT P s B, (if Q tr then gtTerm F n rho i v s tr else 0) := by
  rcases x with ⟨g, h⟩
  dsimp only at hQ ⊢
  have hf0 := gtTerm_nonneg F n rho i v hv s (B := B)
  have hR0 : 0 ≤ ∑ tr : GT P s B, (if Q tr then gtTerm F n rho i v s tr else 0) :=
    Finset.sum_nonneg fun tr _ => by
      split_ifs
      · exact hf0 tr
      · exact le_rfl
  have hRHS0 := mul_nonneg (muHat_nonneg F P n hμ g vx) hR0
  by_cases hvx : vx ∈ P.primes g.val
  swap
  · have hz : ∀ tr : GT P s B, ¬ (Q tr ∧ (h.val < (tr g).2.1.val ∧ gtValAt tr (g, h) = vx)) := by
      rintro tr ⟨-, hb, he⟩
      apply hvx
      rw [← he]
      unfold gtValAt
      rw [dif_pos hb]
      exact ((tr g).2.2 _).property
    rw [Finset.sum_eq_zero fun tr _ => if_neg (hz tr)]
    exact hRHS0
  let α : P.Prime g.val := ⟨vx, hvx⟩
  have hmu : muHat F P n g vx = tiltedMu F P n g.val α := muHat_of_mem F P n g α
  let T := Finset.univ.filter (fun tr : GT P s B => Q tr ∧
    (gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B) ∧
      (h.val < (tr g).2.1.val ∧ gtValAt tr (g, h) = vx))
  let S := Finset.univ.filter Q
  have hlab : ∀ tr : GT P s B, ∀ hb : h.val < (tr g).2.1.val, gtValAt tr (g, h) = vx →
      (tr g).2.2 ⟨h.val, hb⟩ = α := by
    intro tr hb he
    apply Subtype.ext
    unfold gtValAt at he
    rw [dif_pos hb] at he
    exact he
  have hLHS : (∑ tr : GT P s B, (if Q tr ∧ (h.val < (tr g).2.1.val ∧ gtValAt tr (g, h) = vx)
      then gtTerm F n rho i v s tr else 0)) = ∑ tr ∈ T, gtTerm F n rho i v s tr := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro tr _
    by_cases hvb : gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B
    · by_cases hc : Q tr ∧ (h.val < (tr g).2.1.val ∧ gtValAt tr (g, h) = vx)
      · rw [if_pos hc, if_pos ⟨hc.1, hvb, hc.2⟩]
      · rw [if_neg hc, if_neg (fun h' => hc ⟨h'.1, h'.2.2⟩)]
    · have hz : gtTerm F n rho i v s tr = 0 := by unfold gtTerm; rw [if_neg hvb]
      rw [hz]
      split_ifs <;> rfl
  have hS : (∑ tr : GT P s B, (if Q tr then gtTerm F n rho i v s tr else 0)) =
      ∑ tr ∈ S, gtTerm F n rho i v s tr := (Finset.sum_filter _ _).symm
  have key := relabel_sum_le (gtTerm F n rho i v s) T S Finset.univ
    (fun tr p => gtRelabel g h p tr) (tiltedMu F P n g.val) (tiltedMu F P n g.val α) 1
    (fun tr _ => hf0 tr) (fun tr _ => hf0 tr) (hμ _ _).le one_pos (hmass1 g)
    (by
      intro tr htr p _
      rw [Finset.mem_filter] at htr ⊢
      exact ⟨Finset.mem_univ _, (hQ p tr).mpr htr.2.1⟩)
    (by
      intro tr1 htr1 p1 _ tr2 htr2 p2 _ he
      obtain ⟨-, -, -, hb1, hv1⟩ := Finset.mem_filter.1 htr1
      obtain ⟨-, -, -, hb2, hv2⟩ := Finset.mem_filter.1 htr2
      have hp : p1 = p2 := by
        have h3 : gtValAt (gtRelabel g h p1 tr1) (g, h) = gtValAt (gtRelabel g h p2 tr2) (g, h) :=
          congrArg (fun tr => gtValAt tr (g, h)) he
        rw [gtValAt_relabel_self g h p1 tr1 hb1, gtValAt_relabel_self g h p2 tr2 hb2] at h3
        exact Subtype.ext h3
      refine ⟨?_, hp⟩
      have hα1 := hlab tr1 hb1 hv1
      have hα2 := hlab tr2 hb2 hv2
      calc tr1 = gtRelabel g h ((tr1 g).2.2 ⟨h.val, hb1⟩) tr1 := (gtRelabel_eq_self g h tr1 hb1).symm
        _ = gtRelabel g h α tr1 := by rw [hα1]
        _ = gtRelabel g h α (gtRelabel g h p1 tr1) := (gtRelabel_relabel g h α p1 tr1).symm
        _ = gtRelabel g h α (gtRelabel g h p2 tr2) := by rw [he]
        _ = gtRelabel g h α tr2 := gtRelabel_relabel g h α p2 tr2
        _ = gtRelabel g h ((tr2 g).2.2 ⟨h.val, hb2⟩) tr2 := by rw [hα2]
        _ = tr2 := gtRelabel_eq_self g h tr2 hb2)
    (by
      intro tr htr p _
      obtain ⟨-, -, hvb, hb, hv⟩ := Finset.mem_filter.1 htr
      have hα := hlab tr hb hv
      have hvb' : gtValid (gtRelabel g h p tr) ∧
          P.memorySize (gtTarget s (gtRelabel g h p tr)) ≤ B :=
        ⟨(gtValid_relabel g h p tr).mpr hvb.1, by rw [memorySize_gtTarget_relabel]; exact hvb.2⟩
      have hW := gtWeight_relabel F n rho i g h p tr hb
      have hW' := congrArg abs hW
      rw [abs_mul, abs_mul, abs_of_pos (hμ _ _), abs_of_pos (hμ _ _), hα] at hW'
      have hw : P.memoryWeight v (gtTarget s (gtRelabel g h p tr)) =
          P.memoryWeight v (gtTarget s tr) := by
        unfold PrimeGroups.memoryWeight
        rw [memorySize_gtTarget_relabel]
      unfold gtTerm
      rw [if_pos hvb, if_pos hvb', hw]
      calc |gtWeight F n rho i tr| * P.memoryWeight v (gtTarget s tr) * tiltedMu F P n g.val p
          = (|gtWeight F n rho i tr| * tiltedMu F P n g.val p) *
              P.memoryWeight v (gtTarget s tr) := by ring
        _ = _ := by rw [← hW']; ring)
  rw [hLHS, hS, hmu]
  calc _ ≤ tiltedMu F P n g.val α / 1 * ∑ tr ∈ S, gtTerm F n rho i v s tr := key
    _ = _ := by ring

theorem ghost_slots (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1)) {M B : ℕ} (v : ℝ)
    (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (s : P.MemoryState M) (vals : P.BigGroup × Fin B → ℕ) :
    ∀ Sl : Finset (P.BigGroup × Fin B),
    ∑ tr : GT P s B, (if ∀ x ∈ Sl, gtSlotCond vals tr x then gtTerm F n rho i v s tr else 0) ≤
      (∏ x ∈ Sl, muHat F P n x.1 (vals x)) * ∑ tr : GT P s B, gtTerm F n rho i v s tr := by
  intro Sl
  induction Sl using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
      have hrw : ∀ tr : GT P s B,
          (if ∀ x ∈ insert y S, gtSlotCond vals tr x then gtTerm F n rho i v s tr else 0) =
          (if (∀ x ∈ S, gtSlotCond vals tr x) ∧
              (y.2.val < (tr y.1).2.1.val ∧ gtValAt tr y = vals y)
            then gtTerm F n rho i v s tr else 0) := by
        intro tr
        by_cases h1 : ∀ x ∈ insert y S, gtSlotCond vals tr x
        · rw [if_pos h1, if_pos ⟨fun x hx => h1 x (Finset.mem_insert_of_mem hx),
            h1 y (Finset.mem_insert_self y S)⟩]
        · rw [if_neg h1, if_neg]
          rintro ⟨h2, h3⟩
          apply h1
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h3
          · exact h2 x hx
      rw [Finset.sum_congr rfl (fun tr _ => hrw tr)]
      have hQ : ∀ (p : P.Prime y.1.val) (tr : GT P s B),
          (∀ x ∈ S, gtSlotCond vals (gtRelabel y.1 y.2 p tr) x) ↔
            (∀ x ∈ S, gtSlotCond vals tr x) := by
        intro p tr
        have hx : ∀ x ∈ S, gtSlotCond vals (gtRelabel y.1 y.2 p tr) x ↔ gtSlotCond vals tr x := by
          intro x hxS
          have hne : x ≠ (y.1, y.2) := by
            rw [Prod.mk.eta]
            rintro rfl
            exact hy hxS
          unfold gtSlotCond
          rw [gtRelabel_batch, gtValAt_relabel_ne _ _ _ _ x hne]
        exact ⟨fun h x hxS => (hx x hxS).mp (h x hxS), fun h x hxS => (hx x hxS).mpr (h x hxS)⟩
      have hstep := ghost_single F n rho i v hv hμ hmass1 s
        (fun tr => ∀ x ∈ S, gtSlotCond vals tr x) y hQ (vals y)
      have hm0 : 0 ≤ muHat F P n y.1 (vals y) := muHat_nonneg F P n hμ _ _
      calc _ ≤ muHat F P n y.1 (vals y) * ∑ tr : GT P s B,
              (if ∀ x ∈ S, gtSlotCond vals tr x then gtTerm F n rho i v s tr else 0) := by
            convert hstep
        _ ≤ muHat F P n y.1 (vals y) * ((∏ x ∈ S, muHat F P n x.1 (vals x)) *
              ∑ tr : GT P s B, gtTerm F n rho i v s tr) :=
            mul_le_mul_of_nonneg_left ih hm0
        _ = _ := by rw [Finset.prod_insert hy]; ring

theorem gtTarget_enc {M B : ℕ} (s t : P.MemoryState M) (ht : P.memorySize t ≤ B)
    (c : GhostChoice s t) (hsd : s.1 = t.1 ∧ s.2.1 = t.2.1) (hc : ghostChoiceValid c) :
    gtTarget s (gtEnc s t ht c) = t :=
  Prod.ext hsd.1 (Prod.ext hsd.2 (funext fun g => (hc g).2))

theorem gtTerm_enc (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1)) {M B : ℕ} (v : ℝ)
    (s t : P.MemoryState M) (ht : P.memorySize t ≤ B)
    (c : GhostChoice s t) (hsd : s.1 = t.1 ∧ s.2.1 = t.2.1) (hc : ghostChoiceValid c) :
    gtTerm F n rho i v s (gtEnc s t ht c) = |ghostChoiceWeight F n rho i c| * P.memoryWeight v t := by
  have htg := gtTarget_enc s t ht c hsd hc
  unfold gtTerm
  rw [if_pos ⟨fun g => (hc g).1, by rw [htg]; exact ht⟩, htg]
  rfl

/-- The conditional weighted ghost row: constrained batch addresses cost a point mass each. -/
theorem ghost_row_constrained (F : FixedData) (J n : ℕ) (rho : ℝ) (i : Fin (n + 1)) (B : ℕ)
    (v : ℝ) (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (Sl : Finset (P.BigGroup × Fin B)) (vals : P.BigGroup × Fin B → ℕ)
    (s : P.MemoryState (J + F.ell)) :
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        ghostK F J n rho i (ghostMult Sl vals) s t.val * P.memoryWeight v t.val ≤
      (∏ x ∈ Sl, muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
        absoluteScaledMemoryGhostKernel F J n rho 1 i s t.val * P.memoryWeight v t.val := by
  let mult : GT P s B → ℝ := fun tr => if ∀ x ∈ Sl, gtSlotCond vals tr x then 1 else 0
  have step1 : ∀ t : BoundedMemoryState P (J + F.ell) B,
      ghostK F J n rho i (ghostMult Sl vals) s t.val * P.memoryWeight v t.val =
        ∑ c : GhostChoice s t.val,
          (if (s.1 = t.val.1 ∧ s.2.1 = t.val.2.1) ∧ ghostChoiceValid c then
            gtTerm F n rho i v s (gtEnc s t.val t.property c) *
              mult (gtEnc s t.val t.property c) else 0) := by
    intro t
    unfold ghostK
    by_cases hsd : s.1 = t.val.1 ∧ s.2.1 = t.val.2.1
    · rw [if_pos hsd, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : ghostChoiceValid c
      · rw [if_pos hc, if_pos ⟨hsd, hc⟩, gtTerm_enc F n rho i v s t.val t.property c hsd hc]
        unfold ghostMult
        by_cases hS : ∀ x ∈ Sl, ghostSlotCond vals c x
        · have hS' : ∀ x ∈ Sl, gtSlotCond vals (gtEnc s t.val t.property c) x := hS
          simp only [mult, if_pos hS, if_pos hS']
          ring
        · have hS' : ¬ ∀ x ∈ Sl, gtSlotCond vals (gtEnc s t.val t.property c) x := hS
          simp only [mult, if_neg hS, if_neg hS']
          ring
      · rw [if_neg hc, if_neg (fun h => hc h.2), zero_mul]
    · rw [if_neg hsd, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg (fun h => hsd h.1)]
  have step6 : ∀ t : BoundedMemoryState P (J + F.ell) B,
      absoluteScaledMemoryGhostKernel F J n rho 1 i s t.val * P.memoryWeight v t.val =
        ∑ c : GhostChoice s t.val,
          (if (s.1 = t.val.1 ∧ s.2.1 = t.val.2.1) ∧ ghostChoiceValid c then
            gtTerm F n rho i v s (gtEnc s t.val t.property c) else 0) := by
    intro t
    unfold absoluteScaledMemoryGhostKernel
    by_cases hsd : s.1 = t.val.1 ∧ s.2.1 = t.val.2.1
    · rw [if_pos hsd, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : ghostChoiceValid c
      · rw [if_pos hc, if_pos ⟨hsd, hc⟩, gtTerm_enc F n rho i v s t.val t.property c hsd hc,
          one_pow, mul_one]
      · rw [if_neg hc, if_neg (fun h => hc h.2), zero_mul]
    · rw [if_neg hsd, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg (fun h => hsd h.1)]
  have hT0 := gtTerm_nonneg F n rho i v hv s (B := B)
  calc ∑ t : BoundedMemoryState P (J + F.ell) B,
        ghostK F J n rho i (ghostMult Sl vals) s t.val * P.memoryWeight v t.val
      = ∑ tr : GT P s B, (if gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B then
          gtTerm F n rho i v s tr * mult tr else 0) := by
        rw [Finset.sum_congr rfl (fun t _ => step1 t)]
        exact ghost_transfer s (fun tr => gtTerm F n rho i v s tr * mult tr)
    _ = ∑ tr : GT P s B,
          (if ∀ x ∈ Sl, gtSlotCond vals tr x then gtTerm F n rho i v s tr else 0) := by
        apply Finset.sum_congr rfl
        intro tr _
        by_cases hvb : gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B
        · rw [if_pos hvb]
          by_cases hS : ∀ x ∈ Sl, gtSlotCond vals tr x
          · simp only [mult, if_pos hS, mul_one]
          · simp only [mult, if_neg hS, mul_zero]
        · have hz : gtTerm F n rho i v s tr = 0 := by unfold gtTerm; rw [if_neg hvb]
          rw [if_neg hvb, hz]
          split_ifs <;> rfl
    _ ≤ (∏ x ∈ Sl, muHat F P n x.1 (vals x)) * ∑ tr : GT P s B, gtTerm F n rho i v s tr :=
        ghost_slots F n rho i v hv hμ hmass1 s vals Sl
    _ = _ := by
        congr 1
        rw [Finset.sum_congr rfl (fun t _ => step6 t), ghost_transfer s (gtTerm F n rho i v s)]
        apply Finset.sum_congr rfl
        intro tr _
        by_cases hvb : gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B
        · rw [if_pos hvb]
        · have hz : gtTerm F n rho i v s tr = 0 := by unfold gtTerm; rw [if_neg hvb]
          rw [if_neg hvb, hz]

end Erdos821.P3High

end
end

-- Source module Erdos821.P3High.Initial
section
/-! The initial boundary with prescribed initial big labels: each prescribed slot replaces
its total tilted mass by a point mass. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank

attribute [local instance] bmsFintype

variable {F : FixedData} {P : PrimeGroups}

theorem smallPhysical_relabel {M : ℕ} (y : P.SmallResidues) (a : P.Labels M) (g : P.BigGroup)
    (h : Fin M) (p : P.Prime g.val) :
    P.smallPhysical y (relabelLabels a g h p) ↔ P.smallPhysical y a := by
  unfold PrimeGroups.smallPhysical
  apply forall_congr'
  intro g'
  have hne : g'.val ≠ g.val := by
    intro he
    have h1' := g'.property
    have h2' := g.property
    rw [he] at h1'
    rw [h1'] at h2'
    exact Bool.false_ne_true h2'
  rw [relabelLabels_ne_group a g h p g'.val hne]

theorem tilted_prod_relabel_all (F : FixedData) (n : ℕ) {M : ℕ} (a : P.Labels M)
    (g : P.BigGroup) (h : Fin M) (p : P.Prime g.val) :
    (∏ g' : P.BigGroup, ∏ i : Fin M, tiltedMu F P n g'.val (relabelLabels a g h p g'.val i)) *
      tiltedMu F P n g.val (a g.val h) =
    (∏ g' : P.BigGroup, ∏ i : Fin M, tiltedMu F P n g'.val (a g'.val i)) *
      tiltedMu F P n g.val p := by
  let f : P.BigGroup × Fin M → ℝ := fun x => tiltedMu F P n x.1.val (a x.1.val x.2)
  have hpt : (fun x : P.BigGroup × Fin M =>
      tiltedMu F P n x.1.val (relabelLabels a g h p x.1.val x.2)) =
      Function.update f (g, h) (tiltedMu F P n g.val p) := by
    funext x
    by_cases hx : x = (g, h)
    · subst hx
      simp only [Function.update_self, relabelLabels_self]
    · rw [Function.update_of_ne hx]
      rcases x with ⟨g', i⟩
      simp only [f]
      rw [relabelLabels_of_ne a g h p g' i hx]
  have key := prod_update_mul f (g, h) (tiltedMu F P n g.val p)
  rw [← hpt] at key
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
  exact key

theorem memoryMass_relabel (F : FixedData) (J n : ℕ) (z : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (h : Fin (J + F.ell)) (p : P.Prime g.val) :
    P.memoryMass F J n (relabelState g h p z) * tiltedMu F P n g.val (z.2.1 g.val h) =
      P.memoryMass F J n z * tiltedMu F P n g.val p := by
  have hiff : P.smallPhysical (relabelState g h p z).1 (relabelState g h p z).2.1 ↔
      P.smallPhysical z.1 z.2.1 := smallPhysical_relabel z.1 z.2.1 g h p
  unfold PrimeGroups.memoryMass
  split_ifs with h1 h2 h2
  · simp only [relabelState]
    have key := tilted_prod_relabel_all F n z.2.1 g h p
    calc (Fintype.card P.SmallResidues : ℝ)⁻¹ *
          (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
          (∏ g' : P.BigGroup, ∏ i, tiltedMu F P n g'.val (relabelLabels z.2.1 g h p g'.val i)) *
          (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (z.2.2 g)) *
          tiltedMu F P n g.val (z.2.1 g.val h)
        = ((∏ g' : P.BigGroup, ∏ i, tiltedMu F P n g'.val (relabelLabels z.2.1 g h p g'.val i)) *
            tiltedMu F P n g.val (z.2.1 g.val h)) *
          ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
            (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
            (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (z.2.2 g))) := by ring
      _ = _ := by rw [key]; ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rw [zero_mul, zero_mul]

/-- Initial boundary term: empty memory and absolute mass. -/
def initTerm (F : FixedData) (J n : ℕ) (z : P.MemoryState (J + F.ell)) : ℝ :=
  if ∀ g, z.2.2 g = 0 then |P.memoryMass F J n z| else 0

theorem initTerm_nonneg (F : FixedData) (J n : ℕ) (z : P.MemoryState (J + F.ell)) :
    0 ≤ initTerm F J n z := by
  unfold initTerm
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem init_single (F : FixedData) (J n B : ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (Q : P.MemoryState (J + F.ell) → Prop) (x : P.BigGroup × Fin (J + F.ell))
    (hQ : ∀ p z, Q (relabelState x.1 x.2 p z) ↔ Q z) (vx : ℕ) :
    ∑ z : BoundedMemoryState P (J + F.ell) B,
        (if Q z.val ∧ (z.val.2.1 x.1.val x.2).val = vx then initTerm F J n z.val else 0) ≤
      muHat F P n x.1 vx * ∑ z : BoundedMemoryState P (J + F.ell) B,
        (if Q z.val then initTerm F J n z.val else 0) := by
  rcases x with ⟨g, h⟩
  dsimp only at hQ ⊢
  have hf0 : ∀ z : BoundedMemoryState P (J + F.ell) B, 0 ≤ initTerm F J n z.val :=
    fun z => initTerm_nonneg F J n z.val
  have hR0 : 0 ≤ ∑ z : BoundedMemoryState P (J + F.ell) B,
      (if Q z.val then initTerm F J n z.val else 0) :=
    Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact hf0 z
      · exact le_rfl
  have hRHS0 := mul_nonneg (muHat_nonneg F P n hμ g vx) hR0
  by_cases hvx : vx ∈ P.primes g.val
  swap
  · have hz : ∀ z : BoundedMemoryState P (J + F.ell) B,
        ¬ (Q z.val ∧ (z.val.2.1 g.val h).val = vx) := by
      rintro z ⟨-, he⟩
      exact hvx (he ▸ (z.val.2.1 g.val h).property)
    rw [Finset.sum_eq_zero fun z _ => if_neg (hz z)]
    exact hRHS0
  let α : P.Prime g.val := ⟨vx, hvx⟩
  have hmu : muHat F P n g vx = tiltedMu F P n g.val α := muHat_of_mem F P n g α
  let T := Finset.univ.filter (fun z : BoundedMemoryState P (J + F.ell) B =>
    Q z.val ∧ z.val.2.1 g.val h = α)
  let S := Finset.univ.filter (fun z : BoundedMemoryState P (J + F.ell) B => Q z.val)
  have hLHS : (∑ z : BoundedMemoryState P (J + F.ell) B,
      (if Q z.val ∧ (z.val.2.1 g.val h).val = vx then initTerm F J n z.val else 0)) =
      ∑ z ∈ T, initTerm F J n z.val := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hc : Q z.val ∧ z.val.2.1 g.val h = α
    · rw [if_pos ⟨hc.1, congrArg Subtype.val hc.2⟩, if_pos hc]
    · rw [if_neg (fun h' => hc ⟨h'.1, Subtype.ext h'.2⟩), if_neg hc]
  have hS : (∑ z : BoundedMemoryState P (J + F.ell) B,
      (if Q z.val then initTerm F J n z.val else 0)) = ∑ z ∈ S, initTerm F J n z.val :=
    (Finset.sum_filter _ _).symm
  have key := relabel_sum_le (fun z : BoundedMemoryState P (J + F.ell) B => initTerm F J n z.val)
    T S Finset.univ (fun z p => relabelB g h p z) (tiltedMu F P n g.val)
    (tiltedMu F P n g.val α) 1
    (fun z _ => hf0 z) (fun z _ => hf0 z) (hμ _ _).le one_pos (hmass1 g)
    (by
      intro z hz p _
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, (hQ p z.val).mpr hz.2.1⟩)
    (by
      intro z1 hz1 p1 _ z2 hz2 p2 _ he
      have he' : relabelState g h p1 z1.val = relabelState g h p2 z2.val :=
        congrArg Subtype.val he
      have hp : p1 = p2 := by
        have h3 := congrArg (fun z : P.MemoryState (J + F.ell) => z.2.1 g.val h) he'
        change relabelLabels z1.val.2.1 g h p1 g.val h =
          relabelLabels z2.val.2.1 g h p2 g.val h at h3
        rwa [relabelLabels_self, relabelLabels_self] at h3
      refine ⟨?_, hp⟩
      apply Subtype.ext
      have h1 : z1.val.2.1 g.val h = α := (Finset.mem_filter.1 hz1).2.2
      have h2 : z2.val.2.1 g.val h = α := (Finset.mem_filter.1 hz2).2.2
      calc z1.val = relabelState g h α (relabelState g h p1 z1.val) := by
            rw [relabelState_relabel, ← h1, relabelState_eq_self]
        _ = relabelState g h α (relabelState g h p2 z2.val) := by rw [he']
        _ = z2.val := by rw [relabelState_relabel, ← h2, relabelState_eq_self])
    (by
      intro z hz p _
      have hlab : z.val.2.1 g.val h = α := (Finset.mem_filter.1 hz).2.2
      change initTerm F J n z.val * tiltedMu F P n g.val p =
        initTerm F J n (relabelState g h p z.val) * tiltedMu F P n g.val α
      unfold initTerm
      by_cases hem : ∀ g', z.val.2.2 g' = 0
      · have hem' : ∀ g', (relabelState g h p z.val).2.2 g' = 0 := hem
        rw [if_pos hem, if_pos hem']
        have hM := congrArg abs (memoryMass_relabel F J n z.val g h p)
        rw [abs_mul, abs_mul, abs_of_pos (hμ _ _), abs_of_pos (hμ _ _), hlab] at hM
        exact hM.symm
      · have hem' : ¬ ∀ g', (relabelState g h p z.val).2.2 g' = 0 := hem
        rw [if_neg hem, if_neg hem', zero_mul, zero_mul])
  rw [hLHS, hS, hmu]
  calc _ ≤ tiltedMu F P n g.val α / 1 * ∑ z ∈ S, initTerm F J n z.val := key
    _ = _ := by ring

theorem init_slots (F : FixedData) (J n B : ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    ∀ Sl : Finset (P.BigGroup × Fin (J + F.ell)),
    ∑ z : BoundedMemoryState P (J + F.ell) B,
        (if ∀ x ∈ Sl, (z.val.2.1 x.1.val x.2).val = vals x then initTerm F J n z.val else 0) ≤
      (∏ x ∈ Sl, muHat F P n x.1 (vals x)) *
        ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val := by
  intro Sl
  induction Sl using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
      have hrw : ∀ z : BoundedMemoryState P (J + F.ell) B,
          (if ∀ x ∈ insert y S, (z.val.2.1 x.1.val x.2).val = vals x
            then initTerm F J n z.val else 0) =
          (if (∀ x ∈ S, (z.val.2.1 x.1.val x.2).val = vals x) ∧
              (z.val.2.1 y.1.val y.2).val = vals y
            then initTerm F J n z.val else 0) := by
        intro z
        by_cases h1 : ∀ x ∈ insert y S, (z.val.2.1 x.1.val x.2).val = vals x
        · rw [if_pos h1, if_pos ⟨fun x hx => h1 x (Finset.mem_insert_of_mem hx),
            h1 y (Finset.mem_insert_self y S)⟩]
        · rw [if_neg h1, if_neg]
          rintro ⟨h2, h3⟩
          apply h1
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h3
          · exact h2 x hx
      rw [Finset.sum_congr rfl (fun z _ => hrw z)]
      have hQ : ∀ (p : P.Prime y.1.val) (z : P.MemoryState (J + F.ell)),
          (∀ x ∈ S, ((relabelState y.1 y.2 p z).2.1 x.1.val x.2).val = vals x) ↔
            (∀ x ∈ S, (z.2.1 x.1.val x.2).val = vals x) := by
        intro p z
        have hx : ∀ x ∈ S, ((relabelState y.1 y.2 p z).2.1 x.1.val x.2).val = vals x ↔
            (z.2.1 x.1.val x.2).val = vals x := by
          intro x hxS
          have hne : (x.1, x.2) ≠ (y.1, y.2) := by
            rw [Prod.mk.eta, Prod.mk.eta]
            rintro rfl
            exact hy hxS
          change (relabelLabels z.2.1 y.1 y.2 p x.1.val x.2).val = vals x ↔ _
          rw [relabelLabels_of_ne _ y.1 y.2 p x.1 x.2 hne]
        exact ⟨fun h x hxS => (hx x hxS).mp (h x hxS), fun h x hxS => (hx x hxS).mpr (h x hxS)⟩
      have hstep := init_single F J n B hμ hmass1
        (fun z => ∀ x ∈ S, (z.2.1 x.1.val x.2).val = vals x) y hQ (vals y)
      have hm0 : 0 ≤ muHat F P n y.1 (vals y) := muHat_nonneg F P n hμ _ _
      calc _ ≤ muHat F P n y.1 (vals y) * ∑ z : BoundedMemoryState P (J + F.ell) B,
              (if ∀ x ∈ S, (z.val.2.1 x.1.val x.2).val = vals x
                then initTerm F J n z.val else 0) := by
            convert hstep
        _ ≤ muHat F P n y.1 (vals y) * ((∏ x ∈ S, muHat F P n x.1 (vals x)) *
              ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val) :=
            mul_le_mul_of_nonneg_left ih hm0
        _ = _ := by rw [Finset.prod_insert hy]; ring

theorem initTerm_sum_le {J m : ℕ} (A : Model F P J m) (n B : ℕ) :
    ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val ≤
      initialMemoryBoundaryMass A n := by
  let T := (Finset.univ.filter (fun s : BoundedMemoryState P (J + F.ell) B =>
    ∀ g, s.val.2.2 g = 0)).map (Function.Embedding.subtype _)
  calc ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val
      = ∑ s ∈ Finset.univ.filter (fun s : BoundedMemoryState P (J + F.ell) B =>
          ∀ g, s.val.2.2 g = 0), |P.memoryMass F J n s.val| := by
        rw [Finset.sum_filter]
        rfl
    _ = ∑ x ∈ T, |P.memoryMass F J n x| := by
        simp only [T, Finset.sum_map, Function.Embedding.coe_subtype]
    _ ≤ _ := by
        apply Erdos821.P3Tail.start_sum_le A n T
        intro x hx
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        exact hs

end Erdos821.P3High

end
end

-- Source module Erdos821.S2High.AddressHelpers
section
noncomputable section

namespace Erdos821.S2High

open Erdos821.Blueprint.Graph

def birthAddressGroup {P : PrimeGroups} {M n B : ℕ} :
    Erdos821.S2Core.BirthAddress P M n B → P.BigGroup
  | .inl (g, _) => g
  | .inr (.inl (_, g, _)) => g
  | .inr (.inr (_, g, _)) => g

theorem addressValue_mem_group {F : FixedData} {P : PrimeGroups} {J m n B : ℕ}
    {A : Model F P J m} (H : Erdos821.S2Core.MemoryHistory A n)
    (a : Erdos821.S2Core.BirthAddress P (J + F.ell) n B)
    (hperf : H.addressPerformed B a) :
    H.addressValue B a ∈ P.primes (birthAddressGroup a).val := by
  cases a with
  | inl gh =>
      rcases gh with ⟨g, h⟩
      exact (H.before 0).2.1 g.val h |>.property
  | inr tail =>
      cases tail with
      | inl igh =>
          rcases igh with ⟨i, g, h⟩
          exact ((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).property
      | inr igh =>
          rcases igh with ⟨i, g, h⟩
          have hh : h.val < ((H.ghost i).2.1 g).val := hperf
          simp [Erdos821.S2Core.MemoryHistory.addressValue, hh, birthAddressGroup]

theorem big_groups_eq_of_common_prime {P : PrimeGroups} (g h : P.BigGroup) (p : ℕ)
    (hg : p ∈ P.primes g.val) (hh : p ∈ P.primes h.val) : g = h := by
  by_contra hne
  have hval : g.val ≠ h.val := by
    intro he
    apply hne
    exact Subtype.ext he
  exact (Finset.disjoint_left.mp (P.disjoint g.val h.val hval) hg) hh


end Erdos821.S2High

end
end

-- Source module Erdos821.S2High.PivotAddresses
section
noncomputable section
open scoped BigOperators

namespace Erdos821.S2High

open Erdos821.Blueprint.Graph

def birthBlockPivot {a : ℕ} (B : Finset (Fin a)) (hB : B.Nonempty) : Fin a :=
  Classical.choose hB

theorem birthBlockPivot_mem {a : ℕ} (B : Finset (Fin a)) (hB : B.Nonempty) :
    birthBlockPivot B hB ∈ B := Classical.choose_spec hB

theorem birthEvent_groupHomogeneous {F : FixedData} {P : PrimeGroups} {J m n B : ℕ}
    {A : Model F P J m}
    (H : Erdos821.S2Core.MemoryHistory A n)
    (pi : Finset (Finset (Fin (Fintype.card
      (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)))))
    (hpi : BirthCollection pi)
    (hEvent : birthEvent (H.performedFin B) (H.valueFin B) pi)
    (C : Finset (Fin (Fintype.card
      (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)))) (hC : C ∈ pi)
    (j : Fin (Fintype.card (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)))
    (hj : j ∈ C) :
    birthAddressGroup ((Fintype.equivFin
      (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) =
      birthAddressGroup ((Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm
          (birthBlockPivot C (Finset.card_pos.mp (by
            have hcard := hpi.1 C hC
            omega)))) := by
  have hCcard : 2 ≤ C.card := hpi.1 C hC
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  let pivot : Fin (Fintype.card
      (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)) :=
    birthBlockPivot C hCne
  have hpivotMem : pivot ∈ C := birthBlockPivot_mem _ _
  have hperfJ : j ∈ H.performedFin B := (hEvent C hC).1 hj
  have hperfPivot : pivot ∈ H.performedFin B := (hEvent C hC).1 hpivotMem
  have haddrJ : H.addressPerformed B
      ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) := by
    simpa [Erdos821.S2Core.MemoryHistory.performedFin] using hperfJ
  have haddrPivot : H.addressPerformed B
      ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm pivot) := by
    simpa [Erdos821.S2Core.MemoryHistory.performedFin] using hperfPivot
  have hval : H.valueFin B j = H.valueFin B pivot :=
    (hEvent C hC).2 j hj pivot hpivotMem
  have hmemJ : H.addressValue B
      ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) ∈
        P.primes (birthAddressGroup
          ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j)).val :=
    addressValue_mem_group H _ haddrJ
  have hmemPivot : H.addressValue B
      ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm pivot) ∈
        P.primes (birthAddressGroup
          ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm pivot)).val :=
    addressValue_mem_group H _ haddrPivot
  have hval' : H.addressValue B
      ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) =
    H.addressValue B
      ((Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm pivot) := hval
  rw [hval'] at hmemJ
  exact big_groups_eq_of_common_prime _ _ _ hmemJ hmemPivot


end Erdos821.S2High

end
end

-- Source module Erdos821.S2High.PivotAssignments
section
noncomputable section

namespace Erdos821.S2High

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m n B : ℕ} {A : Model F P J m}

abbrev BirthAddressFin (P : PrimeGroups) (M n B : ℕ) :=
  Fin (Fintype.card (Erdos821.S2Core.BirthAddress P M n B))

def blockPivotIndex (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}) :
    BirthAddressFin P (J + F.ell) n B :=
  birthBlockPivot C.val (Finset.card_pos.mp (by
    have hcard := hpi.1 C.val C.property
    omega))

def blockPivotGroup (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}) :
    P.BigGroup :=
  birthAddressGroup ((Fintype.equivFin
    (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm (blockPivotIndex pi hpi C))

def PivotAssignment (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) :=
  (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}) →
    P.Prime (blockPivotGroup pi hpi C)

def PivotCompatible (H : Erdos821.S2Core.MemoryHistory A n)
    (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (values : PivotAssignment pi hpi) : Prop :=
  ∀ C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi},
    ∀ j ∈ C.val,
      H.addressPerformed B ((Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) ∧
      H.addressValue B ((Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) = (values C).val

theorem birthEvent_iff_exists_pivotAssignment
    (H : Erdos821.S2Core.MemoryHistory A n)
    (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) :
    birthEvent (H.performedFin B) (H.valueFin B) pi ↔
      ∃ values : PivotAssignment pi hpi, PivotCompatible H pi hpi values := by
  classical
  constructor
  · intro he
    let values : PivotAssignment pi hpi := fun C =>
      ⟨H.valueFin B (blockPivotIndex pi hpi C), by
        have hpivotMem : blockPivotIndex pi hpi C ∈ C.val := by
          exact birthBlockPivot_mem _ _
        have hperf : blockPivotIndex pi hpi C ∈ H.performedFin B :=
          (he C.val C.property).1 hpivotMem
        have haddr : H.addressPerformed B ((Fintype.equivFin
            (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm
              (blockPivotIndex pi hpi C)) := by
          simpa [Erdos821.S2Core.MemoryHistory.performedFin] using hperf
        change H.addressValue B ((Fintype.equivFin
          (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm
            (blockPivotIndex pi hpi C)) ∈ P.primes (blockPivotGroup pi hpi C).val
        exact addressValue_mem_group H _ haddr⟩
    refine ⟨values, ?_⟩
    intro C j hj
    have hpivotMem : blockPivotIndex pi hpi C ∈ C.val := birthBlockPivot_mem _ _
    have hperf : j ∈ H.performedFin B := (he C.val C.property).1 hj
    have haddr : H.addressPerformed B ((Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) := by
      simpa [Erdos821.S2Core.MemoryHistory.performedFin] using hperf
    have hEq : H.valueFin B j = H.valueFin B (blockPivotIndex pi hpi C) :=
      (he C.val C.property).2 j hj (blockPivotIndex pi hpi C) hpivotMem
    refine ⟨haddr, ?_⟩
    change H.valueFin B j = H.valueFin B (blockPivotIndex pi hpi C)
    exact hEq
  · rintro ⟨values, hv⟩
    intro C hC
    constructor
    · intro j hj
      simpa [Erdos821.S2Core.MemoryHistory.performedFin] using (hv ⟨C, hC⟩ j hj).1
    · intro i hi j hj
      have hiEq : H.valueFin B i = (values ⟨C, hC⟩).val := by
        simpa [Erdos821.S2Core.MemoryHistory.valueFin] using (hv ⟨C, hC⟩ i hi).2
      have hjEq : H.valueFin B j = (values ⟨C, hC⟩).val := by
        simpa [Erdos821.S2Core.MemoryHistory.valueFin] using (hv ⟨C, hC⟩ j hj).2
      exact hiEq.trans hjEq.symm


end Erdos821.S2High

end
end

-- Source module Erdos821.S2High.MarkedAddresses
section
noncomputable section
open scoped BigOperators

namespace Erdos821.S2High

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m n B : ℕ} {A : Model F P J m}

local notation "PivotAddrFin" => BirthAddressFin P (J + F.ell) n B
local notation "PivotAddr" => Erdos821.S2Core.BirthAddress P (J + F.ell) n B
abbrev PivotBlocks (pi : Finset (Finset PivotAddrFin)) := {C : Finset PivotAddrFin // C ∈ pi}

def performedAddressSet (pi : Finset (Finset PivotAddrFin)) : Finset PivotAddrFin :=
  pi.biUnion id

def blockContaining (pi : Finset (Finset PivotAddrFin)) (hpi : BirthCollection pi)
    (j : PivotAddrFin) (hj : j ∈ performedAddressSet pi) : PivotBlocks pi := by
  classical
  let h := Finset.mem_biUnion.mp hj
  exact ⟨Classical.choose h, (Classical.choose_spec h).1⟩

theorem blockContaining_mem (pi : Finset (Finset PivotAddrFin)) (hpi : BirthCollection pi)
    (j : PivotAddrFin) (hj : j ∈ performedAddressSet pi) :
    j ∈ (blockContaining pi hpi j hj).val := by
  classical
  exact (Classical.choose_spec (Finset.mem_biUnion.mp hj)).2

theorem blockContaining_eq (pi : Finset (Finset PivotAddrFin)) (hpi : BirthCollection pi)
    (j : PivotAddrFin) (hj : j ∈ performedAddressSet pi)
    (C : Finset PivotAddrFin) (hC : C ∈ pi) (hjC : j ∈ C) :
    blockContaining pi hpi j hj = ⟨C, hC⟩ := by
  apply Subtype.ext
  by_contra hne
  have hdis := hpi.2 (blockContaining pi hpi j hj).property hC hne
  exact (Finset.disjoint_left.mp hdis (blockContaining_mem pi hpi j hj)) hjC

def pivotValueAtAddress (pi : Finset (Finset PivotAddrFin)) (hpi : BirthCollection pi)
    (values : PivotAssignment pi hpi) (j : PivotAddrFin)
    (hj : j ∈ performedAddressSet pi) : ℕ :=
  (values (blockContaining pi hpi j hj)).val

theorem pivotValueAtAddress_eq (pi : Finset (Finset PivotAddrFin)) (hpi : BirthCollection pi)
    (values : PivotAssignment pi hpi) (j : PivotAddrFin)
    (hj : j ∈ performedAddressSet pi) (C : Finset PivotAddrFin)
    (hC : C ∈ pi) (hjC : j ∈ C) :
    pivotValueAtAddress pi hpi values j hj = (values ⟨C, hC⟩).val := by
  unfold pivotValueAtAddress
  rw [blockContaining_eq pi hpi j hj C hC hjC]

def addressIndex (a : PivotAddr) : PivotAddrFin := Fintype.equivFin PivotAddr a

def edgeAddress (i : Fin n) (g : P.BigGroup) (h : Fin (J + F.ell)) : PivotAddr :=
  .inr (.inl (i, g, h))

def ghostAddress (i : Fin (n + 1)) (g : P.BigGroup) (h : Fin B) : PivotAddr :=
  .inr (.inr (i, g, h))

def initialAddress (g : P.BigGroup) (h : Fin (J + F.ell)) : PivotAddr := .inl (g, h)

def markedEdgeSlots (pi : Finset (Finset PivotAddrFin)) (i : Fin n) :
    Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter (fun gh => addressIndex (edgeAddress i gh.1 gh.2) ∈ performedAddressSet pi)

def markedGhostSlots (pi : Finset (Finset PivotAddrFin)) (i : Fin (n + 1)) :
    Finset (P.BigGroup × Fin B) :=
  Finset.univ.filter (fun gh => addressIndex (ghostAddress i gh.1 gh.2) ∈ performedAddressSet pi)

def markedInitialSlots (pi : Finset (Finset PivotAddrFin)) :
    Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter (fun gh => addressIndex (initialAddress gh.1 gh.2) ∈ performedAddressSet pi)

def markedEdgeValue (pi : Finset (Finset PivotAddrFin)) (hpi : BirthCollection pi)
    (values : PivotAssignment pi hpi) (i : Fin n) (g : P.BigGroup)
    (h : Fin (J + F.ell))
    (hm : (g, h) ∈ markedEdgeSlots pi i) : ℕ :=
  pivotValueAtAddress pi hpi values (addressIndex (edgeAddress i g h))
    (Finset.mem_filter.mp hm).2

def markedGhostValue (pi : Finset (Finset PivotAddrFin)) (hpi : BirthCollection pi)
    (values : PivotAssignment pi hpi) (i : Fin (n + 1)) (g : P.BigGroup)
    (h : Fin B) (hm : (g, h) ∈ markedGhostSlots pi i) : ℕ :=
  pivotValueAtAddress pi hpi values (addressIndex (ghostAddress i g h))
    (Finset.mem_filter.mp hm).2

def markedInitialValue (pi : Finset (Finset PivotAddrFin)) (hpi : BirthCollection pi)
    (values : PivotAssignment pi hpi) (g : P.BigGroup)
    (h : Fin (J + F.ell)) (hm : (g, h) ∈ markedInitialSlots pi) : ℕ :=
  pivotValueAtAddress pi hpi values (addressIndex (initialAddress g h))
    (Finset.mem_filter.mp hm).2


end Erdos821.S2High

end
end

-- Source module Erdos821.P3High.PerAssignment
section
/-! Prescribing the values of a finite set `U` of potential birth addresses: the literal
truncated absolute history sum is controlled by the per-operation conditional rows, with one
tilted point mass for every prescribed address. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High

attribute [local instance] bmsFintype ghostChoiceFintype edgeChoiceFintype

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section Slots

variable (F) (J) {n B : ℕ}

abbrev AddrIdx (P : PrimeGroups) (M n B : ℕ) := Fin (Fintype.card (BirthAddress P M n B))

def aIdx (a : BirthAddress P (J + F.ell) n B) : AddrIdx P (J + F.ell) n B :=
  Fintype.equivFin _ a

def slI (U : Finset (AddrIdx P (J + F.ell) n B)) : Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter (fun x => aIdx F J (n := n) (B := B) (.inl x) ∈ U)

def valsI (tgt : AddrIdx P (J + F.ell) n B → ℕ) (x : P.BigGroup × Fin (J + F.ell)) : ℕ :=
  tgt (aIdx F J (n := n) (B := B) (.inl x))

def slE (U : Finset (AddrIdx P (J + F.ell) n B)) (i : Fin n) :
    Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter (fun x => aIdx F J (n := n) (B := B) (.inr (.inl (i, x.1, x.2))) ∈ U)

def valsE (tgt : AddrIdx P (J + F.ell) n B → ℕ) (i : Fin n)
    (x : P.BigGroup × Fin (J + F.ell)) : ℕ :=
  tgt (aIdx F J (n := n) (B := B) (.inr (.inl (i, x.1, x.2))))

def slG (U : Finset (AddrIdx P (J + F.ell) n B)) (i : Fin (n + 1)) :
    Finset (P.BigGroup × Fin B) :=
  Finset.univ.filter (fun x => aIdx F J (n := n) (B := B) (.inr (.inr (i, x.1, x.2))) ∈ U)

def valsG (tgt : AddrIdx P (J + F.ell) n B → ℕ) (i : Fin (n + 1))
    (x : P.BigGroup × Fin B) : ℕ :=
  tgt (aIdx F J (n := n) (B := B) (.inr (.inr (i, x.1, x.2))))

end Slots

/-- Every address of `U` is performed with its prescribed value. -/
def Prescribed {A : Model F P J m} {n : ℕ} (B : ℕ) (H : MemoryHistory A n)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ) : Prop :=
  ∀ j ∈ U, H.addressPerformed B ((Fintype.equivFin _).symm j) ∧
    H.addressValue B ((Fintype.equivFin _).symm j) = tgt j

def initMult {n B : ℕ} (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ)
    (s : P.MemoryState (J + F.ell)) : ℝ :=
  if ∀ x ∈ slI F J U, (s.2.1 x.1.val x.2).val = valsI F J tgt x then 1 else 0

theorem prescribed_local {A : Model F P J m} {n B : ℕ} (H : MemoryHistory A n)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ)
    (hH : Prescribed B H U tgt) :
    localFactorR A n (initMult U tgt) (fun i => ghostMult (slG F J U i) (valsG F J tgt i))
      (fun i => edgeMult A (slE F J U i) (valsE F J tgt i)) H = 1 := by
  have hI : initMult U tgt (H.before 0) = 1 := by
    unfold initMult
    rw [if_pos]
    intro x hx
    have hj := hH _ (Finset.mem_filter.1 hx).2
    simp only [aIdx, Equiv.symm_apply_apply] at hj
    exact hj.2
  have hG : ∀ i, ghostMult (slG F J U i) (valsG F J tgt i) (H.before i) (H.after i)
      (H.ghost i) = 1 := by
    intro i
    unfold ghostMult
    rw [if_pos]
    intro x hx
    have hj := hH _ (Finset.mem_filter.1 hx).2
    simp only [aIdx, Equiv.symm_apply_apply] at hj
    exact ⟨hj.1, hj.2⟩
  have hE : ∀ i, edgeMult A (slE F J U i) (valsE F J tgt i) (H.after i.castSucc)
      (H.before i.succ) (H.edge i) = 1 := by
    intro i
    unfold edgeMult
    rw [if_pos]
    intro x hx
    have hj := hH _ (Finset.mem_filter.1 hx).2
    simp only [aIdx, Equiv.symm_apply_apply] at hj
    obtain ⟨h1, h2⟩ := hj
    have h1' : x.2 ∈ H.freshTargetSlots i x.1 := h1
    simp only [S2Core.MemoryHistory.freshTargetSlots, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1'
    exact ⟨h1', h2⟩
  unfold localFactorR
  rw [hI, Finset.prod_eq_one (fun i _ => hG i), Finset.prod_eq_one (fun i _ => hE i)]
  ring

theorem localFactor_nonneg {A : Model F P J m} {n B : ℕ} (H : MemoryHistory A n)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ) :
    0 ≤ localFactorR A n (initMult U tgt) (fun i => ghostMult (slG F J U i) (valsG F J tgt i))
      (fun i => edgeMult A (slE F J U i) (valsE F J tgt i)) H := by
  unfold localFactorR initMult ghostMult edgeMult
  apply mul_nonneg (mul_nonneg _ _) _
  · split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun i _ => by dsimp only; split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun i _ => by dsimp only; split_ifs <;> norm_num

theorem bms_sum_le_tsum {M B : ℕ} (f : P.MemoryState M → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hs : Summable f) :
    ∑ t : BoundedMemoryState P M B, f t.val ≤ ∑' t, f t := by
  have h1 : ∑ t : BoundedMemoryState P M B, f t.val =
      ∑ x ∈ (Finset.univ : Finset (BoundedMemoryState P M B)).map
        (Function.Embedding.subtype _), f x := by
    rw [Finset.sum_map]
    rfl
  rw [h1]
  exact hs.sum_le_tsum _ (fun t _ => hf t)

theorem prod_slots_le (n B : ℕ) (U : Finset (AddrIdx P (J + F.ell) n B))
    (tgt : AddrIdx P (J + F.ell) n B → ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p) :
    (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) *
      (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
      (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) ≤
    ∏ j ∈ U, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) (tgt j) := by
  have h0 := muHat_nonneg F P n hμ
  let ψ : BirthAddress P (J + F.ell) n B → ℝ := fun a =>
    if aIdx F J a ∈ U then 2 * muHat F P n (birthAddressGroup a) (tgt (aIdx F J a)) else 1
  have hU : (∏ j ∈ U, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j))
      (tgt j)) = ∏ a, ψ a := by
    rw [← Finset.univ_inter U, ← Finset.prod_ite_mem,
      ← (Fintype.equivFin (BirthAddress P (J + F.ell) n B)).prod_comp]
    apply Finset.prod_congr rfl
    intro a _
    rw [Equiv.symm_apply_apply]
    rfl
  have hI : (∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inl x)) =
      ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) := by
    unfold slI
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    rcases x with ⟨g, h⟩
    rfl
  have hG : ∀ i : Fin (n + 1), (∏ x : P.BigGroup × Fin B, ψ (.inr (.inr (i, x)))) =
      ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x) := by
    intro i
    unfold slG
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    rcases x with ⟨g, h⟩
    rfl
  have hE : ∀ i : Fin n, (∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inr (.inl (i, x)))) =
      ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) := by
    intro i
    unfold slE
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    rcases x with ⟨g, h⟩
    rfl
  have hsplit : (∏ a, ψ a) =
      (∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inl x)) *
        ((∏ i : Fin n, ∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inr (.inl (i, x)))) *
          ∏ i : Fin (n + 1), ∏ x : P.BigGroup × Fin B, ψ (.inr (.inr (i, x)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    congr 2
    · exact Fintype.prod_prod_type (fun y => ψ (.inr (.inl y)))
    · exact Fintype.prod_prod_type (fun z => ψ (.inr (.inr z)))
  rw [hU, hsplit, hI]
  simp only [hG, hE]
  have hle1 : (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) ≤
      ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) :=
    Finset.prod_le_prod₀ (fun x _ => h0 _ _) (fun x _ => by linarith [h0 x.1 (valsI F J tgt x)])
  have hle2 : (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) ≤
      ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x) :=
    Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun x _ => h0 _ _)
      (fun i _ => Finset.prod_le_prod₀ (fun x _ => h0 _ _)
        (fun x _ => by linarith [h0 x.1 (valsG F J tgt i x)]))
  have hn1 : 0 ≤ ∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x) :=
    Finset.prod_nonneg fun x _ => h0 _ _
  have hn2 : 0 ≤ ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ => h0 _ _
  have hn3 : 0 ≤ ∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ =>
      mul_nonneg two_pos.le (h0 _ _)
  have hn1' : 0 ≤ ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) := hn1.trans hle1
  calc _ ≤ (∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x)) *
        (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x)) *
        (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 hn2 hn1') hn3
    _ = _ := by ring

/-- The prescribed truncated absolute history sum, for fixed prescribed values. -/
theorem prescribed_sum_le (A : Model F P J m) (n B : ℕ) (rho theta v CG CE : ℝ)
    (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p)
    (hG : ∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 1 i s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 1 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t *
        P.memoryWeight v t) ≤ CE * P.memoryWeight v s)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ) :
    ∑' H : MemoryHistory A n,
        (if H.Valid ∧ H.Truncated B ∧ Prescribed B H U tgt then ‖H.Weight rho theta‖ else 0) ≤
      CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n *
        ∏ j ∈ U, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) (tgt j) := by
  have hv0 : 0 ≤ v := le_trans zero_le_one hv
  have hw0 : ∀ t : P.MemoryState (J + F.ell), 0 ≤ P.memoryWeight v t := fun t => pow_nonneg hv0 _
  have hw1 : ∀ t : P.MemoryState (J + F.ell), 1 ≤ P.memoryWeight v t := fun t => one_le_pow₀ hv
  have h0 := muHat_nonneg F P n hμ
  let Φ0 := initMult (F := F) (J := J) U tgt
  let φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ :=
    fun i => ghostMult (slG F J U i) (valsG F J tgt i)
  let φE : Fin n → (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ :=
    fun i => edgeMult A (slE F J U i) (valsE F J tgt i)
  let cG : Fin (n + 1) → ℝ := fun i =>
    (∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) * CG
  let cE : Fin n → ℝ := fun i =>
    (∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) * CE
  have hcG : ∀ i, 0 ≤ cG i := fun i =>
    mul_nonneg (Finset.prod_nonneg fun x _ => h0 _ _) hCG
  have hcE : ∀ i, 0 ≤ cE i := fun i =>
    mul_nonneg (Finset.prod_nonneg fun x _ => mul_nonneg two_pos.le (h0 _ _)) hCE
  have step1 : ∑' H : MemoryHistory A n,
      (if H.Valid ∧ H.Truncated B ∧ Prescribed B H U tgt then ‖H.Weight rho theta‖ else 0) ≤
      ∑ d : BoundedHistoryData A n B,
        (if (mkH d).Valid then ‖(mkH d).Weight rho theta‖ * localFactorR A n Φ0 φG φE (mkH d)
          else 0) := by
    rw [tsum_truncR A n B _ (fun H hH => if_neg (fun h => hH h.2.1))]
    apply Finset.sum_le_sum
    intro d _
    by_cases hc : (mkH d).Valid ∧ (mkH d).Truncated B ∧ Prescribed B (mkH d) U tgt
    · rw [if_pos hc, if_pos hc.1, prescribed_local (mkH d) U tgt hc.2.2, mul_one]
    · rw [if_neg hc]
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (localFactor_nonneg (mkH d) U tgt)
      · exact le_rfl
  rw [history_sum_eq] at step1
  have hrowG : ∀ (i : Fin (n + 1)) (s : BoundedMemoryState P (J + F.ell) B),
      ∑ t : BoundedMemoryState P (J + F.ell) B,
        ghostK F J n rho i (φG i) s.val t.val * P.memoryWeight v t.val ≤
          cG i * P.memoryWeight v s.val := by
    intro i s
    have h1 := ghost_row_constrained F J n rho i B v hv0 hμ hmass1 (slG F J U i)
      (valsG F J tgt i) s.val
    have h2 := bms_sum_le_tsum (B := B)
      (fun t => absoluteScaledMemoryGhostKernel F J n rho 1 i s.val t * P.memoryWeight v t)
      (fun t => mul_nonneg (by
        unfold absoluteScaledMemoryGhostKernel
        split_ifs
        · exact Finset.sum_nonneg fun c _ => by split_ifs <;> positivity
        · exact le_rfl) (hw0 t)) (hG i s.val).1
    have hP : 0 ≤ ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
      Finset.prod_nonneg fun x _ => h0 _ _
    calc _ ≤ _ := h1
      _ ≤ (∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
            (CG * P.memoryWeight v s.val) :=
          mul_le_mul_of_nonneg_left (h2.trans (hG i s.val).2) hP
      _ = _ := by simp only [cG]; ring
  have hrowE : ∀ (i : Fin n) (s : BoundedMemoryState P (J + F.ell) B),
      ∑ t : BoundedMemoryState P (J + F.ell) B,
        edgeK A n rho theta i (φE i) s.val t.val * P.memoryWeight v t.val ≤
          cE i * P.memoryWeight v s.val := by
    intro i s
    have h1 := edge_row_constrained A n rho theta i B v hv0 hμ hmassJ (slE F J U i)
      (valsE F J tgt i) s.val
    have h2 := bms_sum_le_tsum (B := B)
      (fun t => absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s.val t *
        P.memoryWeight v t)
      (fun t => mul_nonneg (Erdos821.P3Tail.edgeKernel_nonneg _ n rho theta i _ _) (hw0 t))
      (hE i s.val).1
    have hP : 0 ≤ ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) :=
      Finset.prod_nonneg fun x _ => mul_nonneg two_pos.le (h0 _ _)
    calc _ ≤ _ := h1
      _ ≤ (∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) *
            (CE * P.memoryWeight v s.val) :=
          mul_le_mul_of_nonneg_left (h2.trans (hE i s.val).2) hP
      _ = _ := by simp only [cE]; ring
  have hpath := pathSumR_le (fun s : BoundedMemoryState P (J + F.ell) B => P.memoryWeight v s.val)
    (fun s => hw0 s.val) n
    (fun i (s t : BoundedMemoryState P (J + F.ell) B) => ghostK F J n rho i (φG i) s.val t.val)
    (fun i (s t : BoundedMemoryState P (J + F.ell) B) => edgeK A n rho theta i (φE i) s.val t.val)
    cG cE
    (fun i s t => ghostK_nonneg F J n rho i _ (fun s t c => by
      simp only [φG, ghostMult]; split_ifs <;> norm_num) _ _)
    (fun i s t => edgeK_nonneg A n rho theta i _ (fun s t c => by
      simp only [φE, edgeMult]; split_ifs <;> norm_num) _ _)
    hcG hcE hrowG hrowE
    (fun s => if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0)
    (fun s => if ∀ g, s.val.2.2 g = 0 then 1 else 0)
    (fun s => by
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (by simp only [Φ0, initMult]; split_ifs <;> norm_num)
      · exact le_rfl)
    (fun s => by split_ifs <;> norm_num)
    (fun s => by
      split_ifs
      · exact hw1 s.val
      · exact hw0 s.val)
  have hstart : ∑ s : BoundedMemoryState P (J + F.ell) B,
      (if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0) *
        P.memoryWeight v s.val ≤
      (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) * initialMemoryBoundaryMass A n := by
    have hrw : ∀ s : BoundedMemoryState P (J + F.ell) B,
        (if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0) *
          P.memoryWeight v s.val =
        (if ∀ x ∈ slI F J U, (s.val.2.1 x.1.val x.2).val = valsI F J tgt x
          then initTerm F J n s.val else 0) := by
      intro s
      by_cases hem : ∀ g, s.val.2.2 g = 0
      · have hsz : P.memorySize s.val = 0 := by
          simp [PrimeGroups.memorySize, hem]
        have hw : P.memoryWeight v s.val = 1 := by
          simp [PrimeGroups.memoryWeight, hsz]
        rw [if_pos hem, hw, mul_one]
        simp only [Φ0, initMult, initTerm, if_pos hem]
        split_ifs <;> ring
      · rw [if_neg hem, zero_mul]
        simp only [initTerm, if_neg hem]
        split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun s _ => hrw s)]
    have hI0 : 0 ≤ ∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x) :=
      Finset.prod_nonneg fun x _ => h0 _ _
    exact (init_slots F J n B hμ hmass1 (valsI F J tgt) (slI F J U)).trans
      (mul_le_mul_of_nonneg_left (initTerm_sum_le A n B) hI0)
  have hIBM : 0 ≤ initialMemoryBoundaryMass A n :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprodG : (∏ i, cG i) = (∏ i : Fin (n + 1),
      ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) * CG ^ (n + 1) := by
    simp only [cG, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprodE : (∏ i, cE i) = (∏ i : Fin n,
      ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) * CE ^ n := by
    simp only [cE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hslots := prod_slots_le n B U tgt hμ
  have hK : 0 ≤ CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n :=
    mul_nonneg (mul_nonneg (pow_nonneg hCG _) (pow_nonneg hCE _)) hIBM
  have hn2 : 0 ≤ ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ => h0 _ _
  have hn3 : 0 ≤ ∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ =>
      mul_nonneg two_pos.le (h0 _ _)
  have hcGE : 0 ≤ (∏ i, cG i) * (∏ i, cE i) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hcG i) (Finset.prod_nonneg fun i _ => hcE i)
  calc _ ≤ _ := step1
    _ ≤ _ := hpath
    _ ≤ (∏ i, cG i) * (∏ i, cE i) *
          ((∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) *
            initialMemoryBoundaryMass A n) := mul_le_mul_of_nonneg_left hstart hcGE
    _ = (CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n) *
          ((∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) *
            (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
            (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x))) := by
        rw [hprodG, hprodE]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hslots hK

end Erdos821.P3High

end
end

-- Source module Erdos821.P3High.Assignments
section
/-! A birth event is covered by the prescriptions of block values (one value per block, in
its pivot's group); summing the prescription bounds over the block values gives one tilted
moment per block, hence `(C / Pstar) ^ rank`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High

attribute [local instance] bmsFintype ghostChoiceFintype edgeChoiceFintype

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

instance pivotAssignmentFintype {n B : ℕ} (pi : Finset (Finset (AddrIdx P (J + F.ell) n B)))
    (hpi : BirthCollection pi) : Fintype (PivotAssignment pi hpi) := by
  unfold PivotAssignment
  infer_instance

/-- The prescribed value of an address of the collection: its block's value. -/
def blockTarget {n B : ℕ} (pi : Finset (Finset (AddrIdx P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (values : PivotAssignment pi hpi)
    (j : AddrIdx P (J + F.ell) n B) : ℕ :=
  if hj : j ∈ performedAddressSet pi then (values (blockContaining pi hpi j hj)).val else 0

theorem prescribed_of_compatible {A : Model F P J m} {n B : ℕ} (H : MemoryHistory A n)
    (pi : Finset (Finset (AddrIdx P (J + F.ell) n B))) (hpi : BirthCollection pi)
    (values : PivotAssignment pi hpi) (hc : PivotCompatible H pi hpi values) :
    Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values) := by
  intro j hj
  have hmem := blockContaining_mem pi hpi j hj
  have h := hc (blockContaining pi hpi j hj) j hmem
  refine ⟨h.1, ?_⟩
  rw [h.2]
  unfold blockTarget
  rw [dif_pos hj]

/-- The literal high-rank expression is covered by the prescriptions of block values. -/
theorem highRank_le_assign (A : Model F P J m) (n B : ℕ) (rho theta : ℝ)
    (pi : Finset (Finset (AddrIdx P (J + F.ell) n B))) (hpi : BirthCollection pi) :
    highRankHistoryExpression A n B rho theta pi ≤
      ∑ values : PivotAssignment pi hpi, ∑' H : MemoryHistory A n,
        (if H.Valid ∧ H.Truncated B ∧
            Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖H.Weight rho theta‖ else 0) := by
  unfold highRankHistoryExpression
  rw [tsum_truncR A n B _ (fun H hH => if_neg (fun h => hH h.2.1))]
  have htr : ∀ values : PivotAssignment pi hpi, (∑' H : MemoryHistory A n,
      (if H.Valid ∧ H.Truncated B ∧
          Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values)
        then ‖H.Weight rho theta‖ else 0)) =
      ∑ d : BoundedHistoryData A n B,
        (if (mkH d).Valid ∧ (mkH d).Truncated B ∧
            Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖(mkH d).Weight rho theta‖ else 0) :=
    fun values => tsum_truncR A n B _ (fun H hH => if_neg (fun h => hH h.2.1))
  rw [Finset.sum_congr rfl (fun v _ => htr v), Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  by_cases hc : (mkH d).Valid ∧ (mkH d).Truncated B ∧
      birthEvent ((mkH d).performedFin B) ((mkH d).valueFin B) pi
  · rw [if_pos hc]
    obtain ⟨values, hv⟩ := (birthEvent_iff_exists_pivotAssignment (mkH d) pi hpi).mp hc.2.2
    have hpre := prescribed_of_compatible (mkH d) pi hpi values hv
    calc ‖(mkH d).Weight rho theta‖
        = (if (mkH d).Valid ∧ (mkH d).Truncated B ∧
            Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖(mkH d).Weight rho theta‖ else 0) := by rw [if_pos ⟨hc.1, hc.2.1, hpre⟩]
      _ ≤ _ := Finset.single_le_sum (f := fun values : PivotAssignment pi hpi =>
            if (mkH d).Valid ∧ (mkH d).Truncated B ∧
              Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
            then ‖(mkH d).Weight rho theta‖ else 0)
          (fun v _ => by split_ifs <;> simp) (Finset.mem_univ values)
  · rw [if_neg hc]
    exact Finset.sum_nonneg fun v _ => by split_ifs <;> simp

theorem muHat_le_block {n B : ℕ} (pi : Finset (Finset (AddrIdx P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (C : {C // C ∈ pi}) (p : P.Prime (blockPivotGroup pi hpi C).val)
    (hμ : ∀ (g : P.BigGroup) (q : P.Prime g.val), 0 < tiltedMu F P n g.val q)
    (j : AddrIdx P (J + F.ell) n B) :
    muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) p.val ≤
      tiltedMu F P n (blockPivotGroup pi hpi C).val p := by
  by_cases hg : birthAddressGroup ((Fintype.equivFin (BirthAddress P (J + F.ell) n B)).symm j) =
      blockPivotGroup pi hpi C
  · rw [hg, muHat_of_mem]
  · have h0 : muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) p.val = 0 := by
      unfold muHat
      rw [dif_neg]
      intro hmem
      exact hg (big_groups_eq_of_common_prime _ _ p.val hmem p.property)
    rw [h0]
    exact (hμ _ _).le

/-- Summing the prescription products over the block values: one tilted moment per block. -/
theorem assign_sum_le {n B : ℕ} (x : ℝ) (hP : P.Admissible F x)
    (hcut : (n + 1 : ℝ) ≤ Real.exp ((L x) ^ F.c) / 2)
    (pi : Finset (Finset (AddrIdx P (J + F.ell) n B))) (hpi : BirthCollection pi) :
    ∑ values : PivotAssignment pi hpi, ∏ j ∈ performedAddressSet pi,
        2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j))
          (blockTarget pi hpi values j) ≤
      (16 / (F.vMin * Real.exp ((L x) ^ F.c))) ^ birthRank pi := by
  have hmb := tiltedMu_group_mass_bounds F P x n hP hcut
  have hμ : ∀ (g : P.BigGroup) (q : P.Prime g.val), 0 < tiltedMu F P n g.val q :=
    fun g q => ((hmb g).1 q).1
  set X : ℝ := 2 / (F.vMin * Real.exp ((L x) ^ F.c)) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact div_nonneg (by norm_num) (mul_nonneg F.vMin_pos.le (Real.exp_pos _).le)
  have hY : 16 / (F.vMin * Real.exp ((L x) ^ F.c)) = 8 * X := by rw [hX]; ring
  let H : (C : {C // C ∈ pi}) → P.Prime (blockPivotGroup pi hpi C).val → ℝ := fun C p =>
    ∏ j ∈ C.val, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) p.val
  have hstep1 : ∀ values : PivotAssignment pi hpi,
      (∏ j ∈ performedAddressSet pi,
        2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j))
          (blockTarget pi hpi values j)) = ∏ C : {C // C ∈ pi}, H C (values C) := by
    intro values
    unfold performedAddressSet
    rw [Finset.prod_biUnion (s := pi) (t := id) (by exact hpi.2), ← Finset.prod_coe_sort pi]
    apply Finset.prod_congr rfl
    intro C _
    apply Finset.prod_congr rfl
    intro j hj
    have hjU : j ∈ performedAddressSet pi := Finset.mem_biUnion.2 ⟨C.val, C.property, hj⟩
    have hb : blockTarget pi hpi values j = (values C).val := by
      unfold blockTarget
      rw [dif_pos hjU, blockContaining_eq pi hpi j hjU C.val C.property hj]
    rw [hb]
  rw [Finset.sum_congr rfl (fun v _ => hstep1 v)]
  have hstep2 : (∑ values : PivotAssignment pi hpi, ∏ C : {C // C ∈ pi}, H C (values C)) =
      ∏ C : {C // C ∈ pi}, ∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [hstep2, hY]
  have hblock : ∀ C : {C // C ∈ pi},
      (∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p) ≤ (8 * X) ^ (C.val.card - 1) := by
    intro C
    have hk : 2 ≤ C.val.card := hpi.1 C.val C.property
    have hle : ∀ p, H C p ≤ (2 * tiltedMu F P n (blockPivotGroup pi hpi C).val p) ^ C.val.card := by
      intro p
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod₀
      · intro j _
        exact mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _)
      · intro j _
        exact mul_le_mul_of_nonneg_left (muHat_le_block pi hpi C p hμ j) two_pos.le
    have hmom := tiltedMu_power_sum_bound F P x n hP hcut (blockPivotGroup pi hpi C)
      C.val.card (by omega)
    obtain ⟨r, hr⟩ : ∃ r, C.val.card = r + 1 := ⟨C.val.card - 1, by omega⟩
    have hr1 : 1 ≤ r := by omega
    calc (∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p)
        ≤ ∑ p : P.Prime (blockPivotGroup pi hpi C).val,
            (2 * tiltedMu F P n (blockPivotGroup pi hpi C).val p) ^ C.val.card :=
          Finset.sum_le_sum fun p _ => hle p
      _ = 2 ^ C.val.card * ∑ p : P.Prime (blockPivotGroup pi hpi C).val,
            (tiltedMu F P n (blockPivotGroup pi hpi C).val p) ^ C.val.card := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => mul_pow _ _ _
      _ ≤ 2 ^ C.val.card * (2 * X ^ (C.val.card - 1)) :=
          mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = 4 * (2 * X) ^ r := by rw [hr, Nat.add_sub_cancel, pow_succ, mul_pow]; ring
      _ ≤ 4 ^ r * (2 * X) ^ r := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
          calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
            _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hr1
      _ = (8 * X) ^ (C.val.card - 1) := by rw [hr, Nat.add_sub_cancel, ← mul_pow]; ring
  calc (∏ C : {C // C ∈ pi}, ∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p)
      ≤ ∏ C : {C // C ∈ pi}, (8 * X) ^ (C.val.card - 1) :=
        Finset.prod_le_prod₀ (fun C _ => Finset.sum_nonneg fun p _ =>
          Finset.prod_nonneg fun j _ => mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _))
          (fun C _ => hblock C)
    _ = (8 * X) ^ birthRank pi := by
        rw [Finset.prod_pow_eq_pow_sum, birthRank]
        congr 1
        exact Finset.sum_coe_sort pi (fun C => C.card - 1)

end Erdos821.P3High

end
end

-- Source module Erdos821.P3High.Proof
section
/-! Assembly of the high-rank equality contribution: conditional rows from the literal
ghost/edge choices, the analytic ghost parameters, and the empty boundary mass. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High

/-- The scalar absorption into `L ^ (Ch * (N + 1))`. -/
theorem scalar_absorb (ℓ CG Cv Ca IBM X : ℝ) (N : ℕ) (hℓ : 2 ≤ ℓ) (hCG : 0 ≤ CG)
    (hCGle : CG ≤ ℓ ^ Cv) (hIBM0 : 0 ≤ IBM) (hIBM : IBM ≤ 2) (hX : 0 ≤ X) :
    CG ^ (N + 1) * (ℓ ^ Ca) ^ N * IBM * X ≤
      ℓ ^ ((Cv + max Ca 0 + 1) * ((N + 1 : ℕ) : ℝ)) * X := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  apply mul_le_mul_of_nonneg_right _ hX
  have h1 : CG ^ (N + 1) ≤ (ℓ ^ Cv) ^ (N + 1) := pow_le_pow_left₀ hCG hCGle _
  have hCa' : 1 ≤ ℓ ^ (max Ca 0) := Real.one_le_rpow hℓ1 (le_max_right _ _)
  have h2 : (ℓ ^ Ca) ^ N ≤ (ℓ ^ (max Ca 0)) ^ (N + 1) :=
    calc (ℓ ^ Ca) ^ N ≤ (ℓ ^ (max Ca 0)) ^ N :=
          pow_le_pow_left₀ (Real.rpow_nonneg hℓ0.le _)
            (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_left _ _)) _
      _ ≤ (ℓ ^ (max Ca 0)) ^ (N + 1) := pow_le_pow_right₀ hCa' (Nat.le_succ N)
  have h3 : IBM ≤ ℓ ^ (N + 1) :=
    calc IBM ≤ 2 := hIBM
      _ ≤ ℓ := hℓ
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ (N + 1) := pow_le_pow_right₀ hℓ1 (by omega)
  have hpowexp : ℓ ^ ((Cv + max Ca 0 + 1) * ((N + 1 : ℕ) : ℝ)) =
      (ℓ ^ Cv) ^ (N + 1) * (ℓ ^ (max Ca 0)) ^ (N + 1) * ℓ ^ (N + 1) := by
    rw [Real.rpow_mul hℓ0.le, Real.rpow_natCast, Real.rpow_add hℓ0, Real.rpow_add hℓ0,
      Real.rpow_one, mul_pow, mul_pow]
  rw [hpowexp]
  have hA0 : 0 ≤ (ℓ ^ Cv) ^ (N + 1) := pow_nonneg (Real.rpow_nonneg hℓ0.le _) _
  have hB0 : 0 ≤ (ℓ ^ Ca) ^ N := pow_nonneg (Real.rpow_nonneg hℓ0.le _) _
  calc CG ^ (N + 1) * (ℓ ^ Ca) ^ N * IBM
      ≤ (ℓ ^ Cv) ^ (N + 1) * (ℓ ^ (max Ca 0)) ^ (N + 1) * ℓ ^ (N + 1) := by
        apply mul_le_mul (mul_le_mul h1 h2 hB0 hA0) h3 hIBM0
        exact mul_nonneg hA0 (pow_nonneg (Real.rpow_nonneg hℓ0.le _) _)

/-- The high-rank task, given the empty-boundary mass estimate. -/
theorem highRank_of_boundary (F : FixedData) (r : MemoryParameters F)
    (hBd : EmptyBoundaryMassTask) : HighRankMemoryTask F r := by
  intro hGR hEA m C₁
  obtain ⟨Cv, hCv0, xG, hxG⟩ := Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r
  obtain ⟨Ca, hCa⟩ := hEA m C₁
  refine ⟨Cv + max Ca 0 + 1, by positivity, ?_⟩
  intro J
  obtain ⟨xE, hxE⟩ := hCa J
  obtain ⟨xB, hxB⟩ := hBd F J
  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
  have hvmin := F.vMin_pos
  have ev1 := Erdos821.S2Gpar.eventually_N_plus_one_le_half_exp F
  have hε : 0 < F.vMin / (4 * (J : ℝ) + 4) := by positivity
  have ev2 := Erdos821.S34Core.eventually_power_le_label_scale 0 F.c
    (F.vMin / (4 * (J : ℝ) + 4)) hc hε
  have ev3 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨16 / F.vMin, div_pos (by norm_num) hvmin, max (max xG xE) (max xB x₁), ?_⟩
  intro x hx P hP A hA theta pi hpi
  have hxG' : x ≥ xG := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxE' : x ≥ xE := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxB' : x ≥ xB := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1' : x ≥ x₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hN, h2, hL2⟩ := hx₁ x hx1'
  have hL2' : (2 : ℝ) ≤ L x := hL2
  set E : ℝ := Real.exp ((L x) ^ F.c) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hcut : ((N x : ℕ) + 1 : ℝ) ≤ E / 2 := by
    have : ((N x : ℕ) : ℝ) + 1 ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := hN
    rw [hEdef]
    linarith
  have h1E : (1 : ℝ) ≤ F.vMin / (4 * (J : ℝ) + 4) * E := by
    have h2' := h2
    simp only [Real.rpow_zero] at h2'
    simpa [Erdos821.Blueprint.Analytic.L, Erdos821.Blueprint.Graph.L, hEdef] using h2'
  have h4J : 4 * (J : ℝ) + 4 ≤ F.vMin * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1E
    linarith
  have hsmall : (J : ℝ) * (2 / (F.vMin * E)) ≤ 1 / 2 := by
    rw [show (J : ℝ) * (2 / (F.vMin * E)) = 2 * J / (F.vMin * E) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hV, hbase, hsum2, hCvb⟩ := hxG x hxG' P hP
  have hmb := tiltedMu_group_mass_bounds F P x (N x) hP hcut
  have hμ : ∀ (g : P.BigGroup) (q : P.Prime g.val), 0 < tiltedMu F P (N x) g.val q :=
    fun g q => ((hmb g).1 q).1
  have hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ q : P.Prime g.val, tiltedMu F P (N x) g.val q :=
    fun g => (hmb g).2.1
  have hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ q ∈ Finset.univ.filter (fun q => q ∉ forb), tiltedMu F P (N x) g.val q :=
    fun g forb hcard => tiltedMass_avoiding_finite_set_ge_half F P x (N x) hP hcut g forb J
      hcard hsmall
  set CG : ℝ := (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card with hCGdef
  have hCG0 : 0 ≤ CG := pow_nonneg (Real.exp_pos _).le _
  have hL0 : 0 < L x := by linarith
  have hCE0 : 0 ≤ (L x) ^ Ca := Real.rpow_nonneg hL0.le _
  have hG : ∀ (i : Fin (N x + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J (N x) r.rho 1 i s t *
        P.memoryWeight r.v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J (N x) r.rho 1 i s t * P.memoryWeight r.v t) ≤
        CG * P.memoryWeight r.v s := by
    intro i s
    have h := hGR F P J (N x) r hV hbase hsum2 1 (Or.inl rfl) i s
    exact ⟨h.1, h.2.1⟩
  have hEw := hxE x hxE' P hP (majorantModel A)
    (by rw [majorantModel_patternMass]; exact hA) theta
  have hE : ∀ (i : Fin (N x)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel (majorantModel A) (N x) r.rho theta i .all s t *
        P.memoryWeight r.v t) ∧
      (∑' t, absoluteMemoryEdgeKernel (majorantModel A) (N x) r.rho theta i .all s t *
        P.memoryWeight r.v t) ≤ (L x) ^ Ca * P.memoryWeight r.v s := by
    intro i s
    have h := (hEw i).1 s
    have heq : (fun t => ‖((absoluteMemoryEdgeKernel (majorantModel A) (N x) r.rho theta i .all
        s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t) =
        (fun t => absoluteMemoryEdgeKernel (majorantModel A) (N x) r.rho theta i .all s t *
          P.memoryWeight r.v t) := by
      funext t
      rw [Complex.norm_real, Real.norm_of_nonneg
        (Erdos821.P3Tail.edgeKernel_nonneg _ _ _ _ _ _ _)]
    rw [heq] at h
    exact h
  have hIBM := hxB x hxB' P hP m A
  have hIBM0 : 0 ≤ initialMemoryBoundaryMass A (N x) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv : 1 ≤ r.v := r.v_gt.le
  have hY0 : 0 ≤ (16 / (F.vMin * E)) ^ birthRank pi := by positivity
  calc highRankHistoryExpression A (N x) (memoryCutoff x) r.rho theta pi
      ≤ ∑ values : PivotAssignment pi hpi, ∑' H : MemoryHistory A (N x),
          (if H.Valid ∧ H.Truncated (memoryCutoff x) ∧
              Prescribed (memoryCutoff x) H (performedAddressSet pi) (blockTarget pi hpi values)
            then ‖H.Weight r.rho theta‖ else 0) :=
        highRank_le_assign A (N x) (memoryCutoff x) r.rho theta pi hpi
    _ ≤ ∑ values : PivotAssignment pi hpi,
          CG ^ (N x + 1) * ((L x) ^ Ca) ^ (N x) * initialMemoryBoundaryMass A (N x) *
            ∏ j ∈ performedAddressSet pi, 2 * muHat F P (N x)
              (birthAddressGroup ((Fintype.equivFin _).symm j)) (blockTarget pi hpi values j) :=
        Finset.sum_le_sum fun values _ => prescribed_sum_le A (N x) (memoryCutoff x) r.rho theta
          r.v CG ((L x) ^ Ca) hv hCG0 hCE0 hμ hmass1 hmassJ hG hE (performedAddressSet pi)
          (blockTarget pi hpi values)
    _ = CG ^ (N x + 1) * ((L x) ^ Ca) ^ (N x) * initialMemoryBoundaryMass A (N x) *
          ∑ values : PivotAssignment pi hpi, ∏ j ∈ performedAddressSet pi, 2 * muHat F P (N x)
              (birthAddressGroup ((Fintype.equivFin _).symm j)) (blockTarget pi hpi values j) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ CG ^ (N x + 1) * ((L x) ^ Ca) ^ (N x) * initialMemoryBoundaryMass A (N x) *
          (16 / (F.vMin * E)) ^ birthRank pi :=
        mul_le_mul_of_nonneg_left (assign_sum_le x hP hcut pi hpi)
          (mul_nonneg (mul_nonneg (pow_nonneg hCG0 _) (pow_nonneg hCE0 _)) hIBM0)
    _ ≤ (L x) ^ ((Cv + max Ca 0 + 1) * ((N x + 1 : ℕ) : ℝ)) *
          (16 / (F.vMin * E)) ^ birthRank pi :=
        scalar_absorb (L x) CG Cv Ca (initialMemoryBoundaryMass A (N x)) _ (N x) hL2' hCG0 hCvb
          hIBM0 hIBM hY0
    _ = _ := by rw [div_div]

end Erdos821.P3High

end
end

-- Source module Erdos821.P3High.Final
section
/-! The exact frozen high-rank task. -/

set_option autoImplicit false

open Erdos821.Blueprint.Graph

theorem Erdos821.S2Core.HighRankMemoryTask_proof (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.HighRankMemoryTask F r :=
  Erdos821.P3High.highRank_of_boundary F r Erdos821.S2Empty.EmptyBoundaryMassTask_proof

example : ∀ (F : FixedData) (r : MemoryParameters F), Erdos821.S2Core.HighRankMemoryTask F r :=
  Erdos821.S2Core.HighRankMemoryTask_proof

end

-- Source module Erdos821.S2.MemorySplit
section
/-! Exact cutoff decomposition with finite-support convergence and the concrete tail bound. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem distinct_history_guard_hasFiniteSupport {β : Type*} [Zero β]
    (A : Model F P J m) (n : ℕ) (guard : MemoryHistory A n → Prop)
    (f : MemoryHistory A n → β) :
    Function.HasFiniteSupport (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ guard H then f H else 0) := by
  have hf : Set.Finite {H : MemoryHistory A n | H.Valid ∧ H.DistinctBirths} :=
    @Set.toFinite (MemoryHistory A n) {H | H.Valid ∧ H.DistinctBirths}
      (MemoryHistory.valid_distinct_finite A n)
  apply hf.subset
  intro H hH
  change (if H.Valid ∧ H.DistinctBirths ∧ guard H then f H else 0) ≠ 0 at hH
  by_contra hn
  exact hH (ite_eq_right (fun hp => hn ⟨hp.1, hp.2.1⟩))

def memoryTailExpression (A : Model F P J m) (n B : ℕ) (rho theta : ℝ) : ℂ :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0

theorem memoryTailExpression_summable (A : Model F P J m) (n B : ℕ) (rho theta : ℝ) :
    Summable (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0) := by
  apply summable_of_hasFiniteSupport
  convert distinct_history_guard_hasFiniteSupport A n (fun H => ¬ H.Truncated B)
    (fun H => H.Weight rho theta) using 1
  ext H
  by_cases h : H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B <;> simp [h]

theorem memoryTailExpression_abs_summable (A : Model F P J m) (n B : ℕ) (rho theta : ℝ) :
    Summable (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0) := by
  apply summable_of_hasFiniteSupport
  convert distinct_history_guard_hasFiniteSupport A n (fun H => ¬ H.Truncated B)
    (fun H => ‖H.Weight rho theta‖) using 1
  ext H
  by_cases h : H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B <;> simp [h]

theorem truncatedDistinctMemoryExpression_summable (A : Model F P J m) (n B : ℕ)
    (rho theta : ℝ) :
    Summable (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.Truncated B ∧ H.DistinctBirths then H.Weight rho theta else 0) := by
  apply summable_of_hasFiniteSupport
  convert distinct_history_guard_hasFiniteSupport A n (fun H => H.Truncated B)
    (fun H => H.Weight rho theta) using 1
  ext H
  by_cases hv : H.Valid <;> by_cases hd : H.DistinctBirths <;> by_cases ht : H.Truncated B <;>
    simp [hv, hd, ht]

theorem distinctMemoryExpression_split (A : Model F P J m) (n B : ℕ) (rho theta : ℝ) :
    distinctMemoryExpression A n rho theta =
      truncatedDistinctMemoryExpression A n B rho theta + memoryTailExpression A n B rho theta := by
  unfold distinctMemoryExpression truncatedDistinctMemoryExpression memoryTailExpression
  rw [← (truncatedDistinctMemoryExpression_summable A n B rho theta).tsum_add
    (memoryTailExpression_summable A n B rho theta)]
  apply tsum_congr
  intro H
  by_cases hv : H.Valid <;> by_cases hd : H.DistinctBirths <;> by_cases ht : H.Truncated B <;>
    simp [hv, hd, ht]

theorem memoryTailExpression_norm_le (A : Model F P J m) (n B : ℕ) (rho theta : ℝ) :
    ‖memoryTailExpression A n B rho theta‖ ≤
      ∑' H : MemoryHistory A n,
        if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0 := by
  let f (H : MemoryHistory A n) : ℂ :=
    if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0
  have hs : Summable (fun H => ‖f H‖) := by
    simpa only [f, apply_ite norm, norm_zero] using memoryTailExpression_abs_summable A n B rho theta
  simpa only [memoryTailExpression, f, apply_ite norm, norm_zero] using norm_tsum_le_tsum_norm hs

theorem distinctMemoryExpression_norm_le_cutoff (A : Model F P J m) (n B : ℕ)
    (rho v theta CG CE : ℝ) (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ≤
        CE * P.memoryWeight v s) :
    ‖distinctMemoryExpression A n rho theta‖ ≤
      ‖truncatedDistinctMemoryExpression A n B rho theta‖ +
        (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
          CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n := by
  rw [distinctMemoryExpression_split A n B rho theta]
  apply (norm_add_le _ _).trans
  exact add_le_add le_rfl ((memoryTailExpression_norm_le A n B rho theta).trans
    (MemoryTailTask_proof F P J m n A rho v theta CG CE hv hCG hCE hG hE B))


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.MomentCRT
section
/-! The physical expansion and relative CRT error give a root-moment comparison. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)

theorem averagedMoment_eq_closed (hPath : PhysicalPathExpansionTask)
    (r : ℕ) (hr : 0 < r) (X : ℝ) :
    A.averagedMoment r X =
      (Complex.ofReal (((dyad X).card : ℝ)⁻¹) *
        ∑ z ∈ dyad X, closedPhysicalExpression A (2 * r) z).re := by
  unfold Model.averagedMoment
  simp_rw [hPath F P J m r A hr]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp [dyad, div_eq_mul_inv, mul_comm]

theorem averagedMoment_replacement_bound (hPath : PhysicalPathExpansionTask)
    (r : ℕ) (hr : 0 < r) (X epsilon : ℝ)
    (hreplace : ∀ Q : ResiduePath A (2 * r), Q.Valid →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active z -
        P.residueExpectation (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active| ≤
      epsilon * P.residueExpectation (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active) :
    |A.averagedMoment r X - (closedResidueExpression A (2 * r)).re| ≤
      epsilon * closedAbsoluteResidueExpression A (2 * r) := by
  rw [averagedMoment_eq_closed A hPath r hr X]
  have hn := closed_replacement_bound A (2 * r) X epsilon hreplace
  have hreal := Complex.abs_re_le_norm
    (Complex.ofReal (((dyad X).card : ℝ)⁻¹) *
      (∑ z ∈ dyad X, closedPhysicalExpression A (2 * r) z) -
      closedResidueExpression A (2 * r))
  simpa only [Complex.sub_re] using hreal.trans hn


end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.NormTailAssembly
section
/-! Pointwise scalar assembly of cutoff, tail and physical CRT estimates. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem full_memory_norm_le_two (A : Model F P J m) (n B : ℕ)
    (rho v theta CG CE U V : ℝ) (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ≤
        CE * P.memoryWeight v s)
    (hTrunc : ‖truncatedDistinctMemoryExpression A n B rho theta‖ ≤ U)
    (hCost : CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n ≤ V)
    (hGain : (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) * V ≤ U) :
    ‖distinctMemoryExpression A n rho theta‖ ≤ 2 * U := by
  have hpow : 0 ≤ (2 : ℝ) ^
      (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) :=
    zpow_nonneg (by norm_num) _
  have ht : (2 : ℝ) ^
        (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
        CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n ≤ U := by
    calc
      _ = (2 : ℝ) ^
          (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
          (CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n) := by ring
      _ ≤ (2 : ℝ) ^
          (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) * V :=
        mul_le_mul_of_nonneg_left hCost hpow
      _ ≤ U := hGain
  exact (distinctMemoryExpression_norm_le_cutoff A n B rho v theta CG CE hv hCG hCE hG hE).trans
    ((add_le_add hTrunc ht).trans_eq (by ring))

theorem averagedMoment_le_of_bounds (hPath : PhysicalPathExpansionTask)
    (A : Model F P J m) (r : ℕ) (hr : 0 < r) (X epsilon C D : ℝ) (heps : 0 ≤ epsilon)
    (hreplace : ∀ Q : ResiduePath A (2 * r), Q.Valid →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active z -
        P.residueExpectation (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active| ≤
      epsilon * P.residueExpectation (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active)
    (hClosed : ‖closedResidueExpression A (2 * r)‖ ≤ C)
    (hAbs : closedAbsoluteResidueExpression A (2 * r) ≤ D) :
    A.averagedMoment r X ≤ C + epsilon * D := by
  have hdiff := averagedMoment_replacement_bound A hPath r hr X epsilon hreplace
  have hreal := Complex.re_le_norm (closedResidueExpression A (2 * r))
  have habs := le_abs_self (A.averagedMoment r X - (closedResidueExpression A (2 * r)).re)
  have he : A.averagedMoment r X ≤ ‖closedResidueExpression A (2 * r)‖ +
      |A.averagedMoment r X - (closedResidueExpression A (2 * r)).re| := by linarith
  exact he.trans (add_le_add hClosed (hdiff.trans (mul_le_mul_of_nonneg_left hAbs heps)))


end Erdos821.S2Core

end
end
