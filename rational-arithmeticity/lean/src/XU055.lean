module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU050
public import XU053
public import XU054
public import XUCommon

@[expose] public section

-- Source module Erdos821.P3Edge.ColumnBound
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-! ### Invariance and factorization of `memoryMass` and `edgeDelta` -/

lemma smallPhysical_permuteActive_iff {M : ℕ} (π : P.Permutations M)
    (y : P.SmallResidues) (a : P.Labels M) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  unfold PrimeGroups.smallPhysical PrimeGroups.act
  refine forall_congr' (fun g => and_congr ?_ ?_)
  · constructor
    · intro h i j hij
      have h' : (π g.val).symm i = (π g.val).symm j := by
        apply h
        dsimp
        rw [(π g.val).apply_symm_apply, (π g.val).apply_symm_apply]
        exact hij
      exact (π g.val).symm.injective h'
    · intro h i j hij
      exact (π g.val).injective (h hij)
  · constructor
    · intro h i
      have h' := h ((π g.val).symm i)
      rwa [(π g.val).apply_symm_apply] at h'
    · intro h i
      exact h (π g.val i)

/-- Small-group baseline factor in `memoryMass`. -/
def smallBaseMass (F : FixedData) (P : PrimeGroups) (J : ℕ) : ℝ :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ *
    (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ))

lemma smallBaseMass_nonneg (F : FixedData) (P : PrimeGroups) (J : ℕ)
    (hV : ∀ g : P.Group, 0 < P.V g) :
    0 ≤ smallBaseMass F P J := by
  unfold smallBaseMass
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)

lemma memoryMass_eq_of_smallPhysical (F : FixedData) (J n : ℕ)
    (π : P.Permutations (J + F.ell)) (z : P.MemoryState (J + F.ell))
    (hphys : P.smallPhysical z.1 (P.act π z.2.1)) :
    P.memoryMass F J n z =
      smallBaseMass F P J *
        ∏ g : P.BigGroup,
          ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val ((P.act π z.2.1) g.val idx)) *
            P.groupMemoryMass F n g.val (z.2.2 g)) := by
  have hphys0 : P.smallPhysical z.1 z.2.1 :=
    (smallPhysical_permuteActive_iff π z.1 z.2.1).mp hphys
  unfold PrimeGroups.memoryMass smallBaseMass
  rw [if_pos hphys0, Finset.prod_mul_distrib, ← mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro g _
  symm
  exact Equiv.prod_comp (π g.val) (fun idx => tiltedMu F P n g.val (z.2.1 g.val idx))

lemma memoryMass_nonneg (F : FixedData) (J n : ℕ)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (z : P.MemoryState (J + F.ell)) :
    0 ≤ P.memoryMass F J n z := by
  unfold PrimeGroups.memoryMass
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
      · exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ => htilted g _))
    · exact Finset.prod_nonneg (fun g _ => groupMemoryMass_nonneg F n (htilted g) (z.2.2 g))
  · exact le_refl 0

lemma edgeDelta_eq_of_compatible (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (a b : P.Labels (J + F.ell)) (u : P.Aux J)
    (hcomp : ν.compatible a b) :
    edgeDelta A ν forward a u = edgeDelta A ν forward b u := by
  have hD : ν.D a u = ν.D b u := by
    unfold Pattern.D
    apply Finset.prod_congr rfl
    intro g _
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ ν.changed g
    · simp [hi]
    · have hsh : ν.shared g (ν.slot i) := ⟨i, rfl, hi⟩
      rw [if_neg hi, if_neg hi, hcomp g (ν.slot i) hsh]
  unfold edgeDelta
  rw [hD]

lemma translateSmallResidues_neg_cancel (d : ℤ) (y : P.SmallResidues) :
    translateSmallResidues (-d) (translateSmallResidues d y) = y := by
  funext g p
  unfold translateSmallResidues
  push_cast
  exact add_neg_cancel_right (y g p) (d : ZMod p.val)

lemma edgeChoiceCoefficient_indep_f (A : Model F P J m) (n : ℕ) (rho theta : ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell))
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (f₁ f₂ : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card) :
    edgeChoiceCoefficient A n rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f₁⟩)) =
      edgeChoiceCoefficient A n rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f₂⟩)) := rfl

/-! ### Column fiber definitions and label sum bound -/

/-- Sum over reversed retrieval maps `f'_g` for a single big group in the column bound. -/
def colBigMapSum (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (B'_g A'_g : Finset (Fin (J + F.ell)))
    (a_g : Fin (J + F.ell) → P.Prime g.val) : ℝ :=
  ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ A'_g} → Fin (tt.2.2 g).card,
    if bigGroupValid ν delta' g (tt.2.1 g.val) (tt.2.2 g) B'_g A'_g f'_g a_g then
      bigGroupWeight F r n ν delta' g (tt.2.1 g.val) (tt.2.2 g) B'_g A'_g f'_g a_g
    else 0

lemma colBigMapSum_nonneg (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (hV : 0 < P.V g.val)
    (htilted : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (B'_g A'_g : Finset (Fin (J + F.ell)))
    (a_g : Fin (J + F.ell) → P.Prime g.val) :
    0 ≤ colBigMapSum F r n ν delta' tt g B'_g A'_g a_g := by
  unfold colBigMapSum
  apply Finset.sum_nonneg
  intro f'_g _
  split_ifs
  · exact bigGroupWeight_nonneg F r n ν delta' g hV htilted _ _ _ _ _ _
  · exact le_refl 0

/-- Product of `colBigMapSum` over big groups and `smallPrefixFibre` indicator over small groups. -/
def colLabelTerm (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell))
    (B' A' : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (a : P.Labels (J + F.ell)) : ℝ :=
  (∏ g : P.BigGroup, colBigMapSum F r n ν delta' tt g (B' g) (A' g) (a g.val)) *
  (∏ g : P.SmallGroup,
    if a g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues delta' tt.1 g)
        (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
      smallGroupWeight F J g (translateSmallResidues delta' tt.1 g)
    else 0)

lemma colLabelTerm_nonneg (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell))
    (B' A' : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (a : P.Labels (J + F.ell)) :
    0 ≤ colLabelTerm F r n ν delta' tt B' A' a := by
  unfold colLabelTerm
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun g _ =>
      colBigMapSum_nonneg F r n ν delta' tt g (hV g.val) (htilted g) (B' g) (A' g) (a g.val))
  · apply Finset.prod_nonneg (fun g _ => ?_)
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hV g.val) _
    · exact le_refl 0

/-- Summing `colLabelTerm` over `(B, A_retr, a)` is bounded by the product of big and small group constants. -/
lemma sum_colLabelTerm_le (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (Cprom Csmall0 : ℝ) (hCsmall0_pos : 0 < Csmall0)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell)) :
    (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∑ a : P.Labels (J + F.ell),
          colLabelTerm F r n ν delta' tt A_retr B a) ≤
      (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup := by
  classical
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let F_small : (g : P.SmallGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ :=
    fun g a_g =>
      if a_g ∈ smallPrefixFibre J F.ell
          (translateSmallResidues delta' tt.1 g)
          (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (translateSmallResidues delta' tt.1 g)
      else 0
  have hmap_eq : ∀ (g : P.BigGroup) (B'_g A'_g : Finset (Fin (J + F.ell))),
      (∑ a_g : Fin (J + F.ell) → P.Prime g.val,
        colBigMapSum F r n ν delta' tt g B'_g A'_g a_g) =
      bigChoiceMapSum F r n ν delta' tt g B'_g A'_g := by
    intro g B'_g A'_g
    unfold colBigMapSum bigChoiceMapSum bigChoiceLabelSum
    exact Finset.sum_comm
  have ha_sum : ∀ (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell))),
      (∑ a : P.Labels (J + F.ell), colLabelTerm F r n ν delta' tt A_retr B a) =
      (∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta' tt g (A_retr g) (B g)) *
      (∏ g : P.SmallGroup, ∑ a_g : Fin (J + F.ell) → P.Prime g.val, F_small g a_g) := by
    intro B A_retr
    unfold colLabelTerm
    rw [sum_labels_split (fun g a_g => colBigMapSum F r n ν delta' tt g (A_retr g) (B g) a_g) F_small]
    congr 1
    apply Finset.prod_congr rfl
    intro g _
    exact hmap_eq g (A_retr g) (B g)
  simp_rw [ha_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  have hB_sum : ∀ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta' tt g (A_retr g) (B g)) =
      ∏ g : P.BigGroup, bigChoiceRetrSum F r n ν delta' tt g (A_retr g) := by
    intro A_retr
    exact sum_pi_prod (fun g B_g => bigChoiceMapSum F r n ν delta' tt g (A_retr g) B_g)
  have hAB_sum : (∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta' tt g (A_retr g) (B g)) =
      ∏ g : P.BigGroup, ∑ A_g : Finset (Fin (J + F.ell)),
        bigChoiceRetrSum F r n ν delta' tt g A_g := by
    rw [Finset.sum_congr rfl (fun A_retr _ => hB_sum A_retr)]
    exact sum_pi_prod (fun g A_g => bigChoiceRetrSum F r n ν delta' tt g A_g)
  rw [hAB_sum]
  have hbig_prod_le : (∏ g : P.BigGroup,
      ∑ A_g : Finset (Fin (J + F.ell)), bigChoiceRetrSum F r n ν delta' tt g A_g) ≤
      (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup := by
    apply prod_le_const_pow
    · intro g
      unfold bigChoiceRetrSum bigChoiceMapSum bigChoiceLabelSum
      refine Finset.sum_nonneg (fun B_g _ => Finset.sum_nonneg (fun A_g _ =>
        Finset.sum_nonneg (fun f_g _ => Finset.sum_nonneg (fun b_g _ => ?_))))
      split_ifs
      · exact bigGroupWeight_nonneg F r n ν delta' g (hVpos g.val) (htilted_nn g) _ _ _ _ _ _
      · exact le_refl 0
    · intro g
      unfold bigChoiceRetrSum bigChoiceMapSum bigChoiceLabelSum
      exact bigGroup_sum_le F r n Cprom hCprom ν delta' g (hVlo g.val)
        (htilted_nn g) (htilted_sum g) (tt.2.1 g.val) (tt.2.2 g)
  have hsmall_prod_le : (∏ g : P.SmallGroup,
      ∑ a_g : Fin (J + F.ell) → P.Prime g.val, F_small g a_g) ≤
      (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup := by
    apply prod_le_const_pow
    · intro g
      refine Finset.sum_nonneg (fun a_g _ => ?_)
      dsimp [F_small]
      split_ifs
      · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
      · exact le_refl 0
    · intro g
      exact smallPrefixFibre_sum_le F J m Csmall0 hCsmall0_pos hCsmall0 g (hVlo g.val) _ _
  apply mul_le_mul hbig_prod_le hsmall_prod_le
  · refine Finset.prod_nonneg (fun g _ => Finset.sum_nonneg (fun a_g _ => ?_))
    dsimp [F_small]
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
    · exact le_refl 0
  · exact pow_nonneg (bigGroupConst_pos F r m Cprom).le _

/-! ### Reversal bound at a single source `s` -/

/-- Inner sum over retrieval maps `f` for fixed `(π, τ, v, u, B, A_retr)` and source `s`. -/
def colSourceMapSum (F : FixedData) (r : MemoryParameters F) (n : ℕ) (theta : ℝ)
    (i : Fin n) (A : Model F P J m) (t : P.MemoryState (J + F.ell))
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s : P.MemoryState (J + F.ell)) : ℝ :=
  ∑ f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card,
    if edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)) then
      P.memoryMass F J n s *
        ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))‖ *
        P.memoryWeight r.v s
    else 0

lemma colSourceMapSum_nonneg (F : FixedData) (r : MemoryParameters F) (n : ℕ) (theta : ℝ)
    (i : Fin n) (A : Model F P J m) (t : P.MemoryState (J + F.ell))
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s : P.MemoryState (J + F.ell)) :
    0 ≤ colSourceMapSum F r n theta i A t π τ v u B A_retr s := by
  unfold colSourceMapSum
  apply Finset.sum_nonneg
  intro f _
  split_ifs
  · exact mul_nonneg (mul_nonneg (memoryMass_nonneg F J n hV htilted s) (norm_nonneg _))
      (memoryWeight_nonneg r s)
  · exact le_refl 0

/-- Expands `P.memoryMass * absoluteMemoryEdgeKernel * P.memoryWeight` at a single `s`
into the outer choice sums of `colSourceMapSum`. -/
lemma source_choice_sum_eq_colSourceMapSum (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (theta : ℝ) (i : Fin n) (A : Model F P J m)
    (s t : P.MemoryState (J + F.ell)) :
    P.memoryMass F J n s *
      absoluteMemoryEdgeKernel A n r.rho theta i .all s t *
      P.memoryWeight r.v s =
    edgeSymmetryFactor P (J + F.ell) *
      ∑ π : P.Permutations (J + F.ell),
        ∑ τ : P.Permutations (J + F.ell),
          ∑ v : Fin A.patternCount,
            ∑ u : P.Aux J,
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  colSourceMapSum F r n theta i A t π τ v u B A_retr s := by
  classical
  have h1 : P.memoryMass F J n s *
        absoluteMemoryEdgeKernel A n r.rho theta i .all s t *
        P.memoryWeight r.v s =
      edgeSymmetryFactor P (J + F.ell) *
        ∑ c : EdgeChoice A s,
          if edgeChoiceValid A .all i s t c then
            P.memoryMass F J n s *
              ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ *
              P.memoryWeight r.v s
          else 0 := by
    unfold absoluteMemoryEdgeKernel
    rw [mul_left_comm (P.memoryMass F J n s) (edgeSymmetryFactor P (J + F.ell)),
      mul_assoc (edgeSymmetryFactor P (J + F.ell)),
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> ring
  rw [h1]
  congr 1
  unfold EdgeChoice TransferChoice colSourceMapSum
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun π _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun v _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun u _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun B _ => ?_)
  rw [Fintype.sum_sigma]

/-- Pointwise reversal inequality combining all big and small groups at a valid choice `f₀`. -/
lemma col_rawEdge_reversal_le (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (i : Fin n) (A : Model F P J m)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s t : P.MemoryState (J + F.ell))
    (f₀ : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card)
    (hval₀ : edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f₀⟩))) :
    let ν := A.pattern v
    let ss := permuteActive π s
    let tt := permuteActive τ t
    let delta := edgeDelta A ν (edgeForward i) tt.2.1 u
    (∏ g : P.BigGroup,
      ((retrievalFibre (s.2.2 g) (A_retr g)
        (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
      (P.memoryMass F J n s *
        |rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)| *
        P.memoryWeight r.v s) ≤
    ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
      (colRevConst F m ^ Fintype.card P.BigGroup) *
      colLabelTerm F r n ν (-delta) tt A_retr B ss.2.1 := by
  classical
  intro ν ss tt delta
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  obtain ⟨hs_phys, ht_phys, hcomp, _, ht_small_raw, hg_raw⟩ := hval₀.1
  have hdelta_eq : edgeDelta A ν (edgeForward i) ss.2.1 u = delta :=
    edgeDelta_eq_of_compatible A ν (edgeForward i) ss.2.1 tt.2.1 u hcomp
  have ht_small : t.1 = translateSmallResidues delta s.1 := by
    have h1 : t.1 = translateSmallResidues (edgeDelta A ν (edgeForward i) ss.2.1 u) s.1 :=
      ht_small_raw
    rwa [hdelta_eq] at h1
  have hs_small : s.1 = translateSmallResidues (-delta) t.1 := by
    rw [ht_small, translateSmallResidues_neg_cancel]
  have hsg_mem : ∀ g : P.SmallGroup,
      ss.2.1 g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues (-delta) t.1 g)
        (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) := by
    intro g
    simp only [smallPrefixFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(hs_phys g).1, ?_, ?_⟩
    · intro idx
      rw [← hs_small]
      exact (hs_phys g).2 idx
    · intro j
      have hch : j ∉ ν.changed g.val := by
        rw [ν.small g.val g.property]
        exact Finset.notMem_empty j
      exact hcomp g.val (ν.slot j) ⟨j, rfl, hch⟩
  set S_prod := ∏ g : P.SmallGroup,
    if ss.2.1 g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues (-delta) tt.1 g)
        (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
      smallGroupWeight F J g (translateSmallResidues (-delta) tt.1 g)
    else 0
  have hsmall_prod : smallTargetFactor (P := P) F * smallDamping F J s.1 = S_prod := by
    have h1 : S_prod = ∏ g : P.SmallGroup, smallGroupWeight F J g (s.1 g) := by
      apply Finset.prod_congr rfl
      intro g _
      change (if ss.2.1 g.val ∈ smallPrefixFibre J F.ell
          (translateSmallResidues (-delta) t.1 g)
          (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (translateSmallResidues (-delta) t.1 g) else 0) = _
      rw [if_pos (hsg_mem g), ← hs_small]
    rw [h1, prod_smallGroupWeight_eq]
  have hw_eq : P.memoryWeight r.v s =
      P.memoryWeight r.v t * ∏ g : P.BigGroup, (r.v ^ (A_retr g).card / r.v ^ (B g).card) := by
    unfold PrimeGroups.memoryWeight PrimeGroups.memorySize
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    have hcard := rawEdgeValid_memory_card A ν (edgeForward i) u ss tt (B, ⟨A_retr, f₀⟩) hval₀.1 g
    have hinj : Function.Injective (f₀ g) := (hg_raw g).2.2.1
    have hle : (A_retr g).card ≤ (s.2.2 g).card := by
      have hc := Fintype.card_le_of_injective (f₀ g) hinj
      simpa using hc
    have hvne : r.v ≠ 0 := ne_of_gt (lt_trans zero_lt_one r.v_gt)
    change r.v ^ (s.2.2 g).card =
      r.v ^ (t.2.2 g).card * (r.v ^ (A_retr g).card / r.v ^ (B g).card)
    have hcard' : (t.2.2 g).card = (s.2.2 g).card - (A_retr g).card + (B g).card := hcard
    rw [hcard', pow_add]
    have hsub : r.v ^ ((s.2.2 g).card - (A_retr g).card) =
        r.v ^ (s.2.2 g).card / r.v ^ (A_retr g).card := by
      rw [eq_div_iff (pow_ne_zero _ hvne), ← pow_add, Nat.sub_add_cancel hle]
    have hA_ne : r.v ^ (A_retr g).card ≠ 0 := pow_ne_zero _ hvne
    have hB_ne : r.v ^ (B g).card ≠ 0 := pow_ne_zero _ hvne
    rw [hsub]
    calc r.v ^ (s.2.2 g).card
        = (r.v ^ (s.2.2 g).card / r.v ^ (A_retr g).card * r.v ^ (A_retr g).card) *
            (r.v ^ (B g).card / r.v ^ (B g).card) := by
          rw [div_mul_cancel₀ _ hA_ne, div_self hB_ne, mul_one]
      _ = r.v ^ (s.2.2 g).card / r.v ^ (A_retr g).card * r.v ^ (B g).card *
            (r.v ^ (A_retr g).card / r.v ^ (B g).card) := by ring
  have hmass_s := memoryMass_eq_of_smallPhysical F J n π s hs_phys
  have hmass_t := memoryMass_eq_of_smallPhysical F J n τ t ht_phys
  let LHS_g (g : P.BigGroup) : ℝ :=
    ((retrievalFibre (s.2.2 g) (A_retr g)
      (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ) *
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (ss.2.1 g.val idx)) *
    P.groupMemoryMass F n g.val (s.2.2 g) *
    (∏ idx : Fin (J + F.ell),
      if ν.shared g.val idx ∨ idx ∈ A_retr g then 1 else tiltedMu F P n g.val (tt.2.1 g.val idx)) *
    (P.V g.val) ^ (-((A_retr g).card : ℤ)) *
    r.rho ^ (zeroMemoryIndices (s.2.2 g)).card *
    (r.v ^ (A_retr g).card / r.v ^ (B g).card)
  let RHS_g (g : P.BigGroup) : ℝ :=
    colRevConst F m *
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (tt.2.1 g.val idx)) *
    P.groupMemoryMass F n g.val (t.2.2 g) *
    colBigMapSum F r n ν (-delta) tt g (A_retr g) (B g) (ss.2.1 g.val)
  have hg_le : ∀ g : P.BigGroup, LHS_g g ≤ RHS_g g := by
    intro g
    obtain ⟨hB_g, hA_g, hinj_g, hprom_g, hmem_g⟩ := hg_raw g
    have hret_g : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_retr g},
        (memoryEntry (s.2.2 g) (f₀ g idx)).1 = tt.2.1 g.val idx.val ∧
        (memoryEntry (s.2.2 g) (f₀ g idx)).2 +
          (delta : ZMod (memoryEntry (s.2.2 g) (f₀ g idx)).1.val) = 0 := by
      intro idx
      refine ⟨(hprom_g idx).1, ?_⟩
      have h2 : (memoryEntry (s.2.2 g) (f₀ g idx)).2 +
          (edgeDelta A ν (edgeForward i) ss.2.1 u : ZMod (memoryEntry (s.2.2 g) (f₀ g idx)).1.val) = 0 :=
        (hprom_g idx).2.1
      rwa [hdelta_eq] at h2
    have ht_eq_g : t.2.2 g = translateMemory delta
        (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f₀ g)) +
          storedMemory (ss.2.1 g.val) (B g)) := by
      have hm : t.2.2 g = translateMemory (edgeDelta A ν (edgeForward i) ss.2.1 u)
          (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f₀ g)) +
            storedMemory (ss.2.1 g.val) (B g)) := hmem_g
      rwa [hdelta_eq] at hm
    exact col_bigGroup_reversal_le F r n ν delta g (hVlo g.val) (hVhi g.val)
      (htilted_nn g) (ss.2.1 g.val) (tt.2.1 g.val) (s.2.2 g) (t.2.2 g)
      (B g) (A_retr g) (f₀ g)
      (fun idx hidx => (hB_g idx hidx).1) hA_g (fun idx hsh => hcomp g.val idx hsh)
      hinj_g hret_g ht_eq_g
  have hLHS_g_nn : ∀ g : P.BigGroup, 0 ≤ LHS_g g := by
    intro g
    dsimp [LHS_g]
    have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
    have hfresh_nn : 0 ≤ ∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_retr g then 1 else tiltedMu F P n g.val (tt.2.1 g.val idx) := by
      apply Finset.prod_nonneg (fun idx _ => ?_)
      split_ifs
      · exact zero_le_one
      · exact htilted_nn g _
    have hact_nn : 0 ≤ ∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (ss.2.1 g.val idx) :=
      Finset.prod_nonneg (fun idx _ => htilted_nn g _)
    have hgm_nn : 0 ≤ P.groupMemoryMass F n g.val (s.2.2 g) :=
      groupMemoryMass_nonneg F n (htilted_nn g) (s.2.2 g)
    have hV_nn : 0 ≤ (P.V g.val) ^ (-((A_retr g).card : ℤ)) := zpow_nonneg (hVpos g.val).le _
    have hrho_nn : 0 ≤ r.rho ^ (zeroMemoryIndices (s.2.2 g)).card := pow_nonneg r.rho_pos.le _
    have hv_nn : 0 ≤ r.v ^ (A_retr g).card / r.v ^ (B g).card :=
      div_nonneg (pow_nonneg hvpos.le _) (pow_nonneg hvpos.le _)
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (Nat.cast_nonneg _) hact_nn)
              hgm_nn)
            hfresh_nn)
          hV_nn)
        hrho_nn)
      hv_nn
  have hprod_le : (∏ g : P.BigGroup, LHS_g g) ≤ ∏ g : P.BigGroup, RHS_g g := by
    have hind : ∀ s : Finset P.BigGroup, (∏ g ∈ s, LHS_g g) ≤ ∏ g ∈ s, RHS_g g := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hg_le a) ih (Finset.prod_nonneg (fun x _ => hLHS_g_nn x))
          (le_trans (hLHS_g_nn a) (hg_le a))
    exact hind Finset.univ
  have hprod_LHS_eq : (∏ g : P.BigGroup,
      ((retrievalFibre (s.2.2 g) (A_retr g)
        (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
      (∏ g : P.BigGroup,
        ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (ss.2.1 g.val idx)) *
          P.groupMemoryMass F n g.val (s.2.2 g))) *
      freshBigFactor F n ν A_retr tt.2.1 *
      (∏ g : P.BigGroup, (P.V g.val) ^ (-((A_retr g).card : ℤ))) *
      r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card) *
      (∏ g : P.BigGroup, (r.v ^ (A_retr g).card / r.v ^ (B g).card)) =
      ∏ g : P.BigGroup, LHS_g g := by
    unfold freshBigFactor
    rw [← Finset.prod_pow_eq_pow_sum]
    simp only [LHS_g, Finset.prod_mul_distrib]
    ring
  have hprod_RHS_eq : (∏ g : P.BigGroup, RHS_g g) =
      (colRevConst F m ^ Fintype.card P.BigGroup) *
      (∏ g : P.BigGroup,
        ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (tt.2.1 g.val idx)) *
          P.groupMemoryMass F n g.val (t.2.2 g))) *
      (∏ g : P.BigGroup, colBigMapSum F r n ν (-delta) tt g (A_retr g) (B g) (ss.2.1 g.val)) := by
    simp only [RHS_g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have hdamp_t : smallDamping F J t.1 *
      r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card) ≤ 1 :=
    source_damp_le_one F r J t.1 tt.2.1 ht_phys _
  have haux_nn : 0 ≤ ν.auxMass u := by
    unfold Pattern.auxMass
    exact Finset.prod_nonneg (fun g _ =>
      Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))
  have hS_nn : 0 ≤ S_prod := by
    apply Finset.prod_nonneg (fun g _ => ?_)
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
    · exact le_refl 0
  have hbase_nn : 0 ≤ smallBaseMass F P J := smallBaseMass_nonneg F P J hVpos
  have hwt_t_nn : 0 ≤ P.memoryWeight r.v t := memoryWeight_nonneg r t
  have hfactor_lhs :
      (∏ g : P.BigGroup,
        ((retrievalFibre (s.2.2 g) (A_retr g)
          (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
        (P.memoryMass F J n s *
          |rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)| *
          P.memoryWeight r.v s) =
      (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
        (∏ g : P.BigGroup, LHS_g g)) *
        (smallDamping F J t.1 *
          r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card)) := by
    rw [abs_of_nonneg (rawEdgeWeight_nonneg r n A ν u ss tt (B, ⟨A_retr, f₀⟩) hVpos htilted_nn),
      hmass_s, hw_eq]
    unfold rawEdgeWeight
    have htd : smallDamping F J tt.1 = smallDamping F J t.1 := rfl
    have hsd : smallDamping F J ss.1 = smallDamping F J s.1 := rfl
    have htz : (∑ g : P.BigGroup, (zeroMemoryIndices (tt.2.2 g)).card) =
        ∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card := rfl
    have hsz : (∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card) =
        ∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card := rfl
    rw [htd, hsd, htz, hsz, pow_add, ← hprod_LHS_eq, ← hsmall_prod]
    dsimp [ss, tt, permuteActive]
    ring
  rw [hfactor_lhs]
  calc (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
          (∏ g : P.BigGroup, LHS_g g)) *
          (smallDamping F J t.1 *
            r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card))
      ≤ (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
          (∏ g : P.BigGroup, LHS_g g)) * 1 := by
        apply mul_le_mul_of_nonneg_left hdamp_t
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg haux_nn hbase_nn) hwt_t_nn) hS_nn)
          (Finset.prod_nonneg (fun g _ => hLHS_g_nn g))
    _ = (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod) *
          (∏ g : P.BigGroup, LHS_g g) := mul_one _
    _ ≤ (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod) *
          (∏ g : P.BigGroup, RHS_g g) := by
        apply mul_le_mul_of_nonneg_left hprod_le
        exact mul_nonneg (mul_nonneg (mul_nonneg haux_nn hbase_nn) hwt_t_nn) hS_nn
    _ = ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
          (colRevConst F m ^ Fintype.card P.BigGroup) *
          colLabelTerm F r n ν (-delta) tt A_retr B ss.2.1 := by
        rw [hprod_RHS_eq, hmass_t]
        unfold colLabelTerm
        dsimp [S_prod, tt, ss, permuteActive]
        ring

/-- Pointwise bound on `colSourceMapSum` at a valid source `s`. -/
lemma colSourceMapSum_le_of_valid (F : FixedData) (r : MemoryParameters F) (n : ℕ) (theta : ℝ)
    (i : Fin n) (A : Model F P J m)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s t : P.MemoryState (J + F.ell))
    (f₀ : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card)
    (hval₀ : edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f₀⟩))) :
    colSourceMapSum F r n theta i A t π τ v u B A_retr s ≤
      patternSup A v * (A.pattern v).auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
        (colRevConst F m ^ Fintype.card P.BigGroup) *
        colLabelTerm F r n (A.pattern v)
          (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
          (permuteActive τ t) A_retr B (P.act π s.2.1) := by
  classical
  let ν := A.pattern v
  let ss := permuteActive π s
  let tt := permuteActive τ t
  let delta := edgeDelta A ν (edgeForward i) tt.2.1 u
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let FibSet : Finset ((g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card) :=
    Fintype.piFinset (fun g : P.BigGroup =>
      retrievalFibre (s.2.2 g) (A_retr g)
        (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩))
  have hsub : Finset.univ.filter (fun f => edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))) ⊆
      FibSet := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [FibSet, Fintype.mem_piFinset]
    intro g
    obtain ⟨_, _, hcomp, _, _, hg⟩ := hf.1
    obtain ⟨_, _, hinj, hprom, hmem⟩ := hg g
    have hdelta_eq : edgeDelta A ν (edgeForward i) ss.2.1 u = delta :=
      edgeDelta_eq_of_compatible A ν (edgeForward i) ss.2.1 tt.2.1 u hcomp
    have hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_retr g},
        (memoryEntry (s.2.2 g) (f g idx)).1 = tt.2.1 g.val idx.val ∧
        (memoryEntry (s.2.2 g) (f g idx)).2 +
          (delta : ZMod (memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 := by
      intro idx
      refine ⟨(hprom idx).1, ?_⟩
      have h2 : (memoryEntry (s.2.2 g) (f g idx)).2 +
          (edgeDelta A ν (edgeForward i) ss.2.1 u : ZMod (memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 :=
        (hprom idx).2.1
      rwa [hdelta_eq] at h2
    have ht_eq : t.2.2 g = translateMemory delta
        (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
          storedMemory (ss.2.1 g.val) (B g)) := by
      have hm : t.2.2 g = translateMemory (edgeDelta A ν (edgeForward i) ss.2.1 u)
          (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
            storedMemory (ss.2.1 g.val) (B g)) := hmem
      rwa [hdelta_eq] at hm
    exact (valid_bigGroup_decomp delta g (ss.2.1 g.val) (tt.2.1 g.val)
      (s.2.2 g) (t.2.2 g) (B g) (A_retr g) (f g) hinj hret ht_eq).1
  have hcard_le : ((Finset.univ.filter (fun f =>
        edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card : ℝ) ≤
      ∏ g : P.BigGroup,
        ((retrievalFibre (s.2.2 g) (A_retr g)
          (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ) := by
    have hc : (Finset.univ.filter (fun f =>
        edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card ≤
        ∏ g : P.BigGroup,
          (retrievalFibre (s.2.2 g) (A_retr g)
            (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card := by
      calc (Finset.univ.filter (fun f =>
            edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card
          ≤ FibSet.card := Finset.card_le_card hsub
        _ = ∏ g : P.BigGroup,
              (retrievalFibre (s.2.2 g) (A_retr g)
                (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card :=
            Fintype.card_piFinset _
    exact_mod_cast hc
  let K₀ : ℝ := P.memoryMass F J n s *
    |rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)| *
    P.memoryWeight r.v s
  have hK₀_nn : 0 ≤ K₀ :=
    mul_nonneg (mul_nonneg (memoryMass_nonneg F J n hVpos htilted_nn s) (abs_nonneg _))
      (memoryWeight_nonneg r s)
  have hterm_le : ∀ f ∈ Finset.univ.filter (fun f =>
        edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))),
      P.memoryMass F J n s *
        ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))‖ *
        P.memoryWeight r.v s ≤
      patternSup A v * K₀ := by
    intro f _
    rw [edgeChoiceCoefficient_indep_f A n r.rho theta i s t π τ v u B A_retr f f₀]
    have hcoeff := edgeChoiceCoefficient_norm_le_patternSup A n r.rho theta i s t
      (π, τ, v, u, (B, ⟨A_retr, f₀⟩))
    calc P.memoryMass F J n s *
          ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f₀⟩))‖ *
          P.memoryWeight r.v s
        ≤ P.memoryMass F J n s *
            (patternSup A v * |rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)|) *
            P.memoryWeight r.v s := by
          apply mul_le_mul_of_nonneg_right _ (memoryWeight_nonneg r s)
          exact mul_le_mul_of_nonneg_left hcoeff (memoryMass_nonneg F J n hVpos htilted_nn s)
      _ = patternSup A v * K₀ := by
          dsimp [K₀]
          ring
  have hrev := col_rawEdge_reversal_le F r n i A hVlo hVhi htilted_nn π τ v u B A_retr s t f₀ hval₀
  calc colSourceMapSum F r n theta i A t π τ v u B A_retr s
      = ∑ f ∈ Finset.univ.filter (fun f =>
          edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))),
          P.memoryMass F J n s *
            ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))‖ *
            P.memoryWeight r.v s := by
        unfold colSourceMapSum
        rw [← Finset.sum_filter]
    _ ≤ ∑ _f ∈ Finset.univ.filter (fun f =>
          edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))),
          (patternSup A v * K₀) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.univ.filter (fun f =>
          edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card : ℝ) *
          (patternSup A v * K₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ g : P.BigGroup,
          ((retrievalFibre (s.2.2 g) (A_retr g)
            (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
          (patternSup A v * K₀) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (patternSup_nonneg A v) hK₀_nn)
    _ = patternSup A v *
          ((∏ g : P.BigGroup,
            ((retrievalFibre (s.2.2 g) (A_retr g)
              (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
            K₀) := by ring
    _ ≤ patternSup A v *
          (ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
            (colRevConst F m ^ Fintype.card P.BigGroup) *
            colLabelTerm F r n ν (-delta) tt A_retr B ss.2.1) :=
        mul_le_mul_of_nonneg_left hrev (patternSup_nonneg A v)
    _ = patternSup A v * ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
          (colRevConst F m ^ Fintype.card P.BigGroup) *
          colLabelTerm F r n ν (-delta) tt A_retr B (P.act π s.2.1) := by
        dsimp [ss, permuteActive]
        ring

/-! ### Source sum bound via injectivity of `s ↦ P.act π s.2.1` -/

lemma valid_source_small_and_mem (A : Model F P J m) {n : ℕ} (i : Fin n)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s t : P.MemoryState (J + F.ell))
    (f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card)
    (hv : edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))) :
    let ν := A.pattern v
    let tt := permuteActive τ t
    let delta := edgeDelta A ν (edgeForward i) tt.2.1 u
    s.1 = translateSmallResidues (-delta) t.1 ∧
    ∀ g : P.BigGroup,
      s.2.2 g = (translateMemory (-delta) (t.2.2 g) - storedMemory ((P.act π s.2.1) g.val) (B g)) +
        (A_retr g).val.map (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩) := by
  intro ν tt delta
  let ss := permuteActive π s
  obtain ⟨_, _, hcomp, _, ht_small_raw, hg⟩ := hv.1
  have hd : edgeDelta A ν (edgeForward i) ss.2.1 u = delta :=
    edgeDelta_eq_of_compatible A ν (edgeForward i) ss.2.1 tt.2.1 u hcomp
  have ht_small : t.1 = translateSmallResidues delta s.1 := by
    have h1 : t.1 = translateSmallResidues (edgeDelta A ν (edgeForward i) ss.2.1 u) s.1 :=
      ht_small_raw
    rwa [hd] at h1
  refine ⟨by rw [ht_small, translateSmallResidues_neg_cancel], fun g => ?_⟩
  obtain ⟨_, _, hinj, hprom, hmem⟩ := hg g
  have hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_retr g},
      (memoryEntry (s.2.2 g) (f g idx)).1 = tt.2.1 g.val idx.val ∧
      (memoryEntry (s.2.2 g) (f g idx)).2 +
        (delta : ZMod (memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 := by
    intro idx
    refine ⟨(hprom idx).1, ?_⟩
    have h2 : (memoryEntry (s.2.2 g) (f g idx)).2 +
        (edgeDelta A ν (edgeForward i) ss.2.1 u : ZMod (memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 :=
      (hprom idx).2.1
    rwa [hd] at h2
  have ht_eq : t.2.2 g = translateMemory delta
      (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
        storedMemory (ss.2.1 g.val) (B g)) := by
    have hm : t.2.2 g = translateMemory (edgeDelta A ν (edgeForward i) ss.2.1 u)
        (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
          storedMemory (ss.2.1 g.val) (B g)) := hmem
    rwa [hd] at hm
  exact (valid_bigGroup_decomp delta g (ss.2.1 g.val) (tt.2.1 g.val)
    (s.2.2 g) (t.2.2 g) (B g) (A_retr g) (f g) hinj hret ht_eq).2.2.2.2

/-- Summing `colSourceMapSum` over `s ∈ S` is bounded by the sum of `colLabelTerm` over `a : P.Labels (J + F.ell)`. -/
lemma sum_source_colSourceMapSum_le (F : FixedData) (r : MemoryParameters F) (n : ℕ) (theta : ℝ)
    (i : Fin n) (A : Model F P J m)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (t : P.MemoryState (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell))) :
    (∑ s ∈ S, colSourceMapSum F r n theta i A t π τ v u B A_retr s) ≤
      patternSup A v * (A.pattern v).auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
        (colRevConst F m ^ Fintype.card P.BigGroup) *
        ∑ a : P.Labels (J + F.ell),
          colLabelTerm F r n (A.pattern v)
            (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
            (permuteActive τ t) A_retr B a := by
  classical
  set ν := A.pattern v
  set tt := permuteActive τ t
  set delta := edgeDelta A ν (edgeForward i) tt.2.1 u
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let S_val := S.filter (fun s =>
    ∃ f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card,
      edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))
  have hsum_filter : (∑ s ∈ S, colSourceMapSum F r n theta i A t π τ v u B A_retr s) =
      ∑ s ∈ S_val, colSourceMapSum F r n theta i A t π τ v u B A_retr s := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ S)
    intro s hs hnot
    simp only [S_val, Finset.mem_filter, hs, true_and, not_exists] at hnot
    unfold colSourceMapSum
    apply Finset.sum_eq_zero
    intro f _
    rw [if_neg (hnot f)]
  have hinj : Set.InjOn (fun s : P.MemoryState (J + F.ell) => P.act π s.2.1) S_val := by
    intro s₁ hs₁ s₂ hs₂ heq
    simp only [] at heq
    obtain ⟨f₁, hv₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2
    obtain ⟨f₂, hv₂⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2
    obtain ⟨hs₁_sm, hs₁_mem⟩ := valid_source_small_and_mem A i π τ v u B A_retr s₁ t f₁ hv₁
    obtain ⟨hs₂_sm, hs₂_mem⟩ := valid_source_small_and_mem A i π τ v u B A_retr s₂ t f₂ hv₂
    have h1 : s₁.1 = s₂.1 := hs₁_sm.trans hs₂_sm.symm
    have h2 : s₁.2.1 = s₂.2.1 := by
      funext g j
      have hj := congrArg (fun a : P.Labels (J + F.ell) => a g ((π g).symm j)) heq
      simpa [PrimeGroups.act] using hj
    have h3 : s₁.2.2 = s₂.2.2 := by
      funext g
      have hm₁ := hs₁_mem g
      have hm₂ := hs₂_mem g
      rw [heq] at hm₁
      exact hm₁.trans hm₂.symm
    cases s₁ with
    | mk y₁ p₁ =>
      cases p₁ with
      | mk a₁ m₁ =>
        cases s₂ with
        | mk y₂ p₂ =>
          cases p₂ with
          | mk a₂ m₂ =>
            dsimp at h1 h2 h3
            subst h1 h2 h3
            rfl
  let C_pref : ℝ := patternSup A v * ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
    (colRevConst F m ^ Fintype.card P.BigGroup)
  have hC_pref_nn : 0 ≤ C_pref := by
    dsimp [C_pref]
    have haux_nn : 0 ≤ ν.auxMass u := by
      unfold Pattern.auxMass
      exact Finset.prod_nonneg (fun g _ =>
        Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (patternSup_nonneg A v) haux_nn)
      (memoryMass_nonneg F J n hVpos htilted_nn t)) (memoryWeight_nonneg r t))
      (pow_nonneg (colRevConst_pos F m).le _)
  have hsum_img : (∑ s ∈ S_val, colLabelTerm F r n ν (-delta) tt A_retr B (P.act π s.2.1)) ≤
      ∑ a : P.Labels (J + F.ell), colLabelTerm F r n ν (-delta) tt A_retr B a := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_univ_sum_of_nonneg (colLabelTerm_nonneg F r n hVpos htilted_nn ν (-delta) tt A_retr B)
  rw [hsum_filter]
  calc (∑ s ∈ S_val, colSourceMapSum F r n theta i A t π τ v u B A_retr s)
      ≤ ∑ s ∈ S_val, C_pref * colLabelTerm F r n ν (-delta) tt A_retr B (P.act π s.2.1) := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨f₀, hv₀⟩ := (Finset.mem_filter.mp hs).2
        exact colSourceMapSum_le_of_valid F r n theta i A hVlo hVhi htilted_nn
          π τ v u B A_retr s t f₀ hv₀
    _ = C_pref * ∑ s ∈ S_val, colLabelTerm F r n ν (-delta) tt A_retr B (P.act π s.2.1) := by
        rw [← Finset.mul_sum]
    _ ≤ C_pref * ∑ a : P.Labels (J + F.ell), colLabelTerm F r n ν (-delta) tt A_retr B a :=
        mul_le_mul_of_nonneg_left hsum_img hC_pref_nn

/-! ### Main column bound theorem `col_tsum_le` -/

/-- Column bound: absolute column tsum dominated by `L^Ca` times target mass and weight. -/
theorem col_tsum_le (F : FixedData) (r : MemoryParameters F) (m : ℕ) (C₁ : ℝ) :
    ∃ Ca : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x : ℝ, x ≥ x₀ → ∀ P : PrimeGroups,
      P.Admissible F x → ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      ∀ (theta : ℝ) (i : Fin (N x)) (t : P.MemoryState (J + F.ell)),
        ∑' s, P.memoryMass F J (N x) s *
          ‖((absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
          P.memoryWeight r.v s ≤
          (L x) ^ Ca * P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
  classical
  obtain ⟨Cprom, hCprom_pos, hCprom⟩ :=
    promo_allmaps_bound r.rho r.rho_pos r.rho_lt (F.ell + m)
  obtain ⟨Csmall0, hCsmall0_pos, hCsmall0⟩ :=
    small_count_damp F.q F.q_pos F.q_lt F.ell
  let Cbig := colRevConst F m * bigGroupConst F r m Cprom
  have hCbig_ge : 1 ≤ Cbig := by
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ colRevConst F m * bigGroupConst F r m Cprom :=
        mul_le_mul (colRevConst_ge_one F m) (bigGroupConst_ge_one F r m Cprom)
          zero_le_one (colRevConst_pos F m).le
  have hCbig_pos : 0 < Cbig := lt_of_lt_of_le zero_lt_one hCbig_ge
  let Csmall := max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)
  have hCsmall_ge : 1 ≤ Csmall := le_max_left _ _
  have hCsmall_pos : 0 < Csmall := lt_of_lt_of_le zero_lt_one hCsmall_ge
  let Kbig : ℝ := F.C₀ * Real.log Cbig
  let Ksmall : ℝ := F.C₀ * Real.log Csmall
  have hKbig_nn : 0 ≤ Kbig := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCbig_ge)
  have hKsmall_nn : 0 ≤ Ksmall := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCsmall_ge)
  refine ⟨C₁ + Kbig + Ksmall, fun J => ?_⟩
  let xfact : ℝ := 10 * ((taylorTerms F).factorial : ℝ)
  refine ⟨max 3 (Real.exp xfact), fun x hx P hP A hA theta i t => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxexp : Real.exp xfact ≤ x := le_trans (le_max_right _ _) hx
  have hL1 : 1 < L x := one_lt_L hx3
  have hLpos : 0 < L x := lt_trans zero_lt_one hL1
  have hLfact : xfact ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos _) hxexp
    rwa [Real.log_exp] at hlog
  have hx1 : 1 ≤ L x := hL1.le
  have hL10 : 10 * ((taylorTerms F).factorial : ℝ) ≤ L x := hLfact
  have hVlo : ∀ g : P.Group, F.vMin ≤ P.V g := fun g => (hP.2.2.2.2.1 g).1
  have hVhi : ∀ g : P.Group, P.V g ≤ F.vMax := fun g => (hP.2.2.2.2.1 g).2
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => V_pos_of_adm hP g
  have hVne : ∀ g : P.Group, P.V g ≠ 0 := fun g => ne_of_gt (hVpos g)
  have htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P (N x) g.val p :=
    fun g p => (tiltedMu_pos hx1 hP (N x) rfl hL10 g p).le
  have htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p ≤ 2 :=
    fun g => tiltedMu_sum_le_two hx1 hP (N x) rfl hL10 g
  have hcard_big : ((Fintype.card P.BigGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (L x) := by
    have hle : (P.bigGroups.card : ℝ) ≤ F.C₀ * T x := hP.2.2.2.1
    have hcard_eq : (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) := by
      rw [PrimeGroups.bigGroups]
      simp [Fintype.card_subtype]
    rw [hcard_eq]
    exact hle
  have hcard_small : ((Fintype.card P.SmallGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (L x) := by
    have hle : (P.smallGroups.card : ℝ) ≤ F.C₀ * T x := hP.2.1
    have hcard_eq : (Fintype.card P.SmallGroup : ℝ) = (P.smallGroups.card : ℝ) := by
      rw [PrimeGroups.smallGroups]
      simp [Fintype.card_subtype]
    rw [hcard_eq]
    exact hle
  have hbig_pow : Cbig ^ Fintype.card P.BigGroup ≤ (L x) ^ Kbig :=
    pow_groups_le_rpow Cbig hCbig_pos _ F.C₀ (L x) Kbig
      F.C₀_pos hL1 hKbig_nn (le_refl _) hcard_big
  have hsmall_pow : Csmall ^ Fintype.card P.SmallGroup ≤ (L x) ^ Ksmall :=
    pow_groups_le_rpow Csmall hCsmall_pos _ F.C₀ (L x) Ksmall
      F.C₀_pos hL1 hKsmall_nn (le_refl _) hcard_small
  have hfin : Set.Finite {s : P.MemoryState (J + F.ell) |
      absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t ≠ 0} :=
    col_kernel_set_finite A r.rho theta i t
  have htsum_eq : (∑' s, P.memoryMass F J (N x) s *
        ‖((absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
        P.memoryWeight r.v s) =
      ∑ s ∈ hfin.toFinset,
        P.memoryMass F J (N x) s *
          absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
          P.memoryWeight r.v s := by
    rw [tsum_eq_sum]
    · apply Finset.sum_congr rfl
      intro s _
      rw [norm_cast_absolute]
    · intro s hs
      have hnot : s ∉ {s : P.MemoryState (J + F.ell) |
          absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t ≠ 0} :=
        fun hcon => hs (hfin.mem_toFinset.mpr hcon)
      simp only [Set.mem_setOf_eq, ne_eq, not_not] at hnot
      rw [norm_cast_absolute, hnot, mul_zero, zero_mul]
  let P_base : ℝ := (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
    Csmall ^ Fintype.card P.SmallGroup
  let MW_t : ℝ := P.memoryMass F J (N x) t * P.memoryWeight r.v t *
    (colRevConst F m ^ Fintype.card P.BigGroup)
  have hMW_t_nn : 0 ≤ MW_t :=
    mul_nonneg (mul_nonneg (memoryMass_nonneg F J (N x) hVpos htilted_nn t) (memoryWeight_nonneg r t))
      (pow_nonneg (colRevConst_pos F m).le _)
  have hcol_fin_le : ∑ s ∈ hfin.toFinset,
        P.memoryMass F J (N x) s *
          absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
          P.memoryWeight r.v s ≤
      A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
        (Csmall ^ Fintype.card P.SmallGroup) *
        P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
    have hswap : (∑ s ∈ hfin.toFinset,
          P.memoryMass F J (N x) s *
            absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
            P.memoryWeight r.v s) =
        edgeSymmetryFactor P (J + F.ell) *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τ : P.Permutations (J + F.ell),
              ∑ v : Fin A.patternCount,
                ∑ u : P.Aux J,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ s ∈ hfin.toFinset,
                        colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s := by
      simp_rw [source_choice_sum_eq_colSourceMapSum F r (N x) theta i A _ t, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun π _ => ?_)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun τ _ => ?_)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun B _ => Finset.sum_comm)
    rw [hswap]
    have hBA_le : ∀ (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J),
        (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            ∑ s ∈ hfin.toFinset,
              colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s) ≤
        (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base := by
      intro π τ v u
      have haux_nn : 0 ≤ (A.pattern v).auxMass u := by
        unfold Pattern.auxMass
        exact Finset.prod_nonneg (fun g _ =>
          Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))
      calc (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              ∑ s ∈ hfin.toFinset,
                colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s)
          ≤ ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                (patternSup A v * (A.pattern v).auxMass u * MW_t) *
                  ∑ a : P.Labels (J + F.ell),
                    colLabelTerm F r (N x) (A.pattern v)
                      (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
                      (permuteActive τ t) A_retr B a := by
            apply Finset.sum_le_sum (fun B _ => Finset.sum_le_sum (fun A_retr _ => ?_))
            have h := sum_source_colSourceMapSum_le F r (N x) theta i A hVlo hVhi htilted_nn
              π τ v u B A_retr t hfin.toFinset
            dsimp [MW_t]
            linarith [h]
        _ = (patternSup A v * (A.pattern v).auxMass u * MW_t) *
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ a : P.Labels (J + F.ell),
                    colLabelTerm F r (N x) (A.pattern v)
                      (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
                      (permuteActive τ t) A_retr B a := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base := by
            apply mul_le_mul_of_nonneg_left
              (sum_colLabelTerm_le F r (N x) Cprom Csmall0 hCsmall0_pos hCprom hCsmall0
                hVlo htilted_nn htilted_sum (A.pattern v)
                (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
                (permuteActive τ t))
            exact mul_nonneg (mul_nonneg (patternSup_nonneg A v) haux_nn) hMW_t_nn
    have hc_sum : (∑ π : P.Permutations (J + F.ell),
          ∑ τ : P.Permutations (J + F.ell),
            ∑ v : Fin A.patternCount,
              ∑ u : P.Aux J,
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ s ∈ hfin.toFinset,
                      colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s) ≤
        ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
          (A.patternMass * MW_t * P_base) := by
      calc (∑ π : P.Permutations (J + F.ell),
            ∑ τ : P.Permutations (J + F.ell),
              ∑ v : Fin A.patternCount,
                ∑ u : P.Aux J,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ s ∈ hfin.toFinset,
                        colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s)
          ≤ ∑ _π : P.Permutations (J + F.ell),
              ∑ _τ : P.Permutations (J + F.ell),
                ∑ v : Fin A.patternCount,
                  ∑ u : P.Aux J,
                    (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base :=
            Finset.sum_le_sum (fun π _ => Finset.sum_le_sum (fun τ _ =>
              Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun u _ => hBA_le π τ v u))))
        _ = ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
              (A.patternMass * MW_t * P_base) := by
            have hu : ∀ v : Fin A.patternCount,
                (∑ u : P.Aux J, (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base) =
                patternSup A v * (MW_t * P_base) := by
              intro v
              have h1 : (∑ u : P.Aux J, (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base) =
                  patternSup A v * (∑ u : P.Aux J, (A.pattern v).auxMass u) * (MW_t * P_base) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl (fun u _ => by ring)
              rw [h1, auxMass_sum_eq_one (A.pattern v) hVne, mul_one]
            simp_rw [hu, ← Finset.sum_mul, sum_patternSup_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    calc edgeSymmetryFactor P (J + F.ell) *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τ : P.Permutations (J + F.ell),
              ∑ v : Fin A.patternCount,
                ∑ u : P.Aux J,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ s ∈ hfin.toFinset,
                        colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s
        ≤ edgeSymmetryFactor P (J + F.ell) *
            (((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
              (A.patternMass * MW_t * P_base)) :=
          mul_le_mul_of_nonneg_left hc_sum (edgeSymmetryFactor_nonneg P (J + F.ell))
      _ = A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
            (Csmall ^ Fintype.card P.SmallGroup) *
            P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
          unfold edgeSymmetryFactor
          have hcard_pos : (0 : ℝ) < (Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ) := by
            positivity
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_mul]
          dsimp [MW_t, P_base, Cbig]
          rw [mul_pow]
          ring
  rw [htsum_eq]
  calc ∑ s ∈ hfin.toFinset,
        P.memoryMass F J (N x) s *
          absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
          P.memoryWeight r.v s
      ≤ A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
          (Csmall ^ Fintype.card P.SmallGroup) *
          P.memoryMass F J (N x) t * P.memoryWeight r.v t := hcol_fin_le
    _ ≤ ((L x) ^ C₁) * ((L x) ^ Kbig) * ((L x) ^ Ksmall) *
          P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
        have hCb0 : 0 ≤ Cbig ^ Fintype.card P.BigGroup := pow_nonneg hCbig_pos.le _
        have hCs0 : 0 ≤ Csmall ^ Fintype.card P.SmallGroup := pow_nonneg hCsmall_pos.le _
        have hL10' : 0 ≤ (L x) ^ C₁ := Real.rpow_nonneg hLpos.le _
        have hL20 : 0 ≤ (L x) ^ Kbig := Real.rpow_nonneg hLpos.le _
        have hL30 : 0 ≤ (L x) ^ Ksmall := Real.rpow_nonneg hLpos.le _
        have hmid : A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
            (Csmall ^ Fintype.card P.SmallGroup) ≤
            ((L x) ^ C₁) * ((L x) ^ Kbig) * ((L x) ^ Ksmall) := by
          apply mul_le_mul _ hsmall_pow hCs0 (mul_nonneg hL10' hL20)
          exact mul_le_mul hA hbig_pow hCb0 hL10'
        have hmw_nn : 0 ≤ P.memoryMass F J (N x) t * P.memoryWeight r.v t :=
          mul_nonneg (memoryMass_nonneg F J (N x) hVpos htilted_nn t) (memoryWeight_nonneg r t)
        have h1 := mul_le_mul_of_nonneg_right hmid hmw_nn
        linarith [h1]
    _ = (L x) ^ (C₁ + Kbig + Ksmall) * P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.Proof
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel
open Erdos821.S2Core

theorem memoryEdgeAbsoluteTask_holds (F : FixedData) (r : MemoryParameters F) :
    MemoryEdgeAbsoluteTask F r := by
  intro m C₁
  obtain ⟨Ca_row, hrow⟩ := row_tsum_le F r m C₁
  obtain ⟨Ca_col, hcol⟩ := col_tsum_le F r m C₁
  let Ca : ℝ := max Ca_row Ca_col
  refine ⟨Ca, fun J => ?_⟩
  obtain ⟨x₀_row, hrow_J⟩ := hrow J
  obtain ⟨x₀_col, hcol_J⟩ := hcol J
  let xfact : ℝ := 10 * ((taylorTerms F).factorial : ℝ)
  let x₀ : ℝ := max (max 3 (Real.exp xfact)) (max x₀_row x₀_col)
  refine ⟨x₀, fun x hx P hP A hA theta i => ?_⟩
  have hx_base : max 3 (Real.exp xfact) ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx_base
  have hxexp : Real.exp xfact ≤ x := le_trans (le_max_right _ _) hx_base
  have hx_rc : max x₀_row x₀_col ≤ x := le_trans (le_max_right _ _) hx
  have hx_row : x ≥ x₀_row := le_trans (le_max_left _ _) hx_rc
  have hx_col : x ≥ x₀_col := le_trans (le_max_right _ _) hx_rc
  have hL1 : 1 ≤ L x := (one_lt_L hx3).le
  have hL10 : 10 * ((taylorTerms F).factorial : ℝ) ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos _) hxexp
    rwa [Real.log_exp] at hlog
  have hCa_row : (L x) ^ Ca_row ≤ (L x) ^ Ca :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hCa_col : (L x) ^ Ca_col ≤ (L x) ^ Ca :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => V_pos_of_adm hP g
  have htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P (N x) g.val p :=
    fun g p => (tiltedMu_pos hL1 hP (N x) rfl hL10 g p).le
  refine ⟨fun s => ⟨row_summable F r A (N x) theta i s, ?_⟩,
    fun t => ⟨col_summable F r A (N x) theta i t, ?_⟩⟩
  · calc ∑' t, ‖((absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
          P.memoryWeight r.v t
        ≤ (L x) ^ Ca_row * P.memoryWeight r.v s := hrow_J x hx_row P hP A hA theta i s
      _ ≤ (L x) ^ Ca * P.memoryWeight r.v s :=
          mul_le_mul_of_nonneg_right hCa_row (memoryWeight_nonneg r s)
  · have hmass_nn : 0 ≤ P.memoryMass F J (N x) t :=
      memoryMass_nonneg F J (N x) hVpos htilted_nn t
    have hw_nn : 0 ≤ P.memoryWeight r.v t := memoryWeight_nonneg r t
    calc ∑' s, P.memoryMass F J (N x) s *
          ‖((absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
          P.memoryWeight r.v s
        ≤ (L x) ^ Ca_col * P.memoryMass F J (N x) t * P.memoryWeight r.v t :=
          hcol_J x hx_col P hP A hA theta i t
      _ ≤ (L x) ^ Ca * P.memoryMass F J (N x) t * P.memoryWeight r.v t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa_col hmass_nn) hw_nn

end Erdos821.P3Edge

open Erdos821.S2Core Erdos821.P3Edge in
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel in
theorem Erdos821.S2Core.MemoryEdgeAbsoluteTask_proof (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.MemoryEdgeAbsoluteTask F r :=
  memoryEdgeAbsoluteTask_holds F r

end
end

-- Source module Erdos821.P3Clean.Structure
section
/-! The literal clean mask and the diagonal memory translation. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups} {F : FixedData} {J m : ℕ}

def emptyTransfer {M : ℕ} (s : P.MemoryState M) : TransferChoice s :=
  ⟨fun _ => ∅, ⟨fun _ => ∅,
    fun _ (i : {i : Fin M // i ∈ (∅ : Finset (Fin M))}) =>
      False.elim (Finset.notMem_empty i.val i.property)⟩⟩

theorem clean_transfer_iff {M : ℕ} {s : P.MemoryState M} (c : TransferChoice s) :
    transferModeAccept .clean c ↔ c = emptyTransfer s := by
  constructor
  · intro h
    rcases c with ⟨B, A, f⟩
    have hB : B = fun _ => ∅ := funext (fun g => (h g).1)
    have hA : A = fun _ => ∅ := funext (fun g => (h g).2)
    subst B A
    congr 2
    funext g i
    exact False.elim (Finset.notMem_empty i.val i.property)
  · rintro rfl
    exact fun _ => ⟨rfl, rfl⟩

theorem sum_clean_transfer {M : ℕ} (s : P.MemoryState M)
    (h : TransferChoice s → Prop) (f : TransferChoice s → ℂ) :
    (∑ c : TransferChoice s, if h c ∧ transferModeAccept .clean c then f c else 0) =
      if h (emptyTransfer s) then f (emptyTransfer s) else 0 := by
  classical
  simp_rw [clean_transfer_iff]
  rw [Finset.sum_eq_single (emptyTransfer s)]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

def cleanEdgeKernel (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  (edgeSymmetryFactor P (J + F.ell) : ℂ) *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
        if rawEdgeValid A (A.pattern v) (edgeForward i) u
            (permuteActive π s) (permuteActive τ t) (emptyTransfer s) then
          edgeChoiceCoefficient A n rho theta i s t ⟨π, τ, v, u, emptyTransfer s⟩
        else 0

theorem memoryEdgeKernel_clean (A : Model F P J m) (n : ℕ) (rho theta : ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell)) :
    memoryEdgeKernel A n rho theta i .clean (fun _ _ _ => 1) s t =
      cleanEdgeKernel A n rho theta i s t := by
  classical
  unfold memoryEdgeKernel cleanEdgeKernel
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro π _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [edgeChoiceValid, mul_one]
  exact sum_clean_transfer s _ _

theorem deleteMemoryIndices_empty {g : P.Group} (z : P.Memory g) :
    deleteMemoryIndices z ∅ = z := by
  classical
  simp only [deleteMemoryIndices, Finset.sdiff_empty]
  rw [← Multiset.map_coe, Finset.coe_toList, Fin.univ_val_map]
  unfold memoryEntry
  have h (l : List (P.Particle g)) (n : ℕ) (hn : l.length = n) :
      List.ofFn (fun i : Fin n => l.get ⟨i.val, by omega⟩) = l := by
    subst n
    exact List.ofFn_get l
  rw [h z.toList z.card (Multiset.length_toList z), Multiset.coe_toList]

theorem retrievedIndices_empty {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup) :
    retrievedIndices (emptyTransfer s) g = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨j, _, _⟩ := Finset.mem_image.mp hi
  exact False.elim (Finset.notMem_empty j.val j.property)

theorem storedMemory_empty {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g) :
    storedMemory a ∅ = 0 := by simp [storedMemory]

theorem rawEdgeValid_empty (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) :
    rawEdgeValid A ν forward u s t (emptyTransfer s) ↔
      P.smallPhysical s.1 s.2.1 ∧ P.smallPhysical t.1 t.2.1 ∧
      ν.compatible s.2.1 t.2.1 ∧ ν.ban s.2.1 t.2.1 u ∧
      t.1 = translateSmallResidues (edgeDelta A ν forward s.2.1 u) s.1 ∧
      ∀ g : P.BigGroup,
        t.2.2 g = translateMemory (edgeDelta A ν forward s.2.1 u) (s.2.2 g) := by
  classical
  unfold rawEdgeValid
  have hr (g : P.BigGroup) : retrievedIndices (emptyTransfer s) g = ∅ :=
    retrievedIndices_empty s g
  simp only [hr]
  simp [emptyTransfer, storedMemory_empty, deleteMemoryIndices_empty, Function.Injective]

theorem clean_memory_card (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (u : P.Aux J) (s t : P.MemoryState (J + F.ell))
    (c : TransferChoice s) (hv : rawEdgeValid A ν forward u s t c)
    (hc : transferModeAccept .clean c) (g : P.BigGroup) :
    (t.2.2 g).card = (s.2.2 g).card := by
  rw [rawEdgeValid_memory_card A ν forward u s t c hv g, (hc g).1, (hc g).2]
  simp

theorem clean_memory_size (A : Model F P J m) (n : ℕ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (hc : edgeChoiceValid A .clean i s t c) : P.memorySize t = P.memorySize s := by
  apply Finset.sum_congr rfl
  intro g _
  exact clean_memory_card A _ _ _ (permuteActive c.1 s) (permuteActive c.2.1 t)
    c.2.2.2.2 hc.1 hc.2 g

theorem clean_kernel_eq_zero_of_memory_size_ne (A : Model F P J m)
    (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (s t : P.MemoryState (J + F.ell)) (h : P.memorySize t ≠ P.memorySize s) :
    memoryEdgeKernel A n rho theta i .clean phi s t = 0 := by
  classical
  unfold memoryEdgeKernel
  have hzero : (∑ c : EdgeChoice A s,
      if edgeChoiceValid A .clean i s t c then
        edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    exact if_neg (fun hc => h (clean_memory_size A n i s t c hc))
  rw [hzero, mul_zero]

def particleTranslation (delta : ℤ) (g : P.Group) : P.Particle g ≃ P.Particle g where
  toFun := translateParticle delta
  invFun := translateParticle (-delta)
  left_inv := by
    intro z
    rcases z with ⟨p, r⟩
    simp only [translateParticle]
    congr 1
    change r + (delta : ZMod p.val) + ((-delta : ℤ) : ZMod p.val) = r
    simp
  right_inv := by
    intro z
    rcases z with ⟨p, r⟩
    simp only [translateParticle]
    congr 1
    change r + ((-delta : ℤ) : ZMod p.val) + (delta : ZMod p.val) = r
    simp

theorem translateMemory_groupMass (F : FixedData) (n : ℕ) (delta : ℤ)
    (g : P.Group) (z : P.Memory g) :
    P.groupMemoryMass F n g (translateMemory delta z) = P.groupMemoryMass F n g z := by
  classical
  have hinj : Function.Injective (translateParticle (P := P) delta (g := g)) :=
    (particleTranslation delta g).injective
  unfold PrimeGroups.groupMemoryMass translateMemory
  simp only [Multiset.map_map]
  congr 1
  rw [Multiset.toFinset_map, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro u _
    rw [Multiset.count_map_eq_count' _ _ hinj]
  · intro a _ b _ h
    exact hinj h


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Contractions
section
/-! Contractions in the finite-support formulation of the clean norm. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem normBound_mono {α : Type*} {mass : α → ℝ} {K : α → α → ℂ}
    {C D : ℝ} (hK : NormBound mass K C) (hCD : C ≤ D) : NormBound mass K D := by
  intro s t f g
  exact (hK s t f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem normBound_mul_endpoints {α : Type*} {mass : α → ℝ} {K : α → α → ℂ}
    {C : ℝ} (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C) (hK : NormBound mass K C)
    (u v : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1) :
    NormBound mass (fun a b => u a * K a b * v b) C := by
  intro s t f g
  have hf : (∑ a ∈ s, mass a * ‖star (u a) * f a‖ ^ 2) ≤
      ∑ a ∈ s, mass a * ‖f a‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (hm a)
    apply pow_le_pow_left₀ (norm_nonneg _) _
    simpa only [norm_mul, norm_star, one_mul] using
      mul_le_mul_of_nonneg_right (hu a) (norm_nonneg (f a))
  have hg : (∑ b ∈ t, mass b * ‖v b * g b‖ ^ 2) ≤
      ∑ b ∈ t, mass b * ‖g b‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro b _
    apply mul_le_mul_of_nonneg_left _ (hm b)
    apply pow_le_pow_left₀ (norm_nonneg _) _
    simpa only [norm_mul, one_mul] using
      mul_le_mul_of_nonneg_right (hv b) (norm_nonneg (g b))
  have h := hK s t (fun a => star (u a) * f a) (fun b => v b * g b)
  simp only [star_mul, star_star] at h
  have heq : (∑ a ∈ s, ∑ b ∈ t,
      (mass a : ℂ) * (star (f a) * u a) * K a b * (v b * g b)) =
      ∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * (u a * K a b * v b) * g b := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [heq] at h
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf) hC)
    (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)
    (mul_nonneg hC (Real.sqrt_nonneg _)))

theorem normBound_project {α : Type*} {mass : α → ℝ} {K : α → α → ℂ}
    {C : ℝ} (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C) (hK : NormBound mass K C)
    (keep : α → Prop) : NormBound mass (projectKernel keep K) C := by
  classical
  have h := normBound_mul_endpoints hm hC hK
    (fun a => if keep a then 1 else 0) (fun a => if keep a then 1 else 0)
    (by intro a; split_ifs <;> simp) (by intro a; split_ifs <;> simp)
  have heq : (fun a b => (if keep a then (1 : ℂ) else 0) * K a b *
      (if keep b then (1 : ℂ) else 0)) = projectKernel keep K := by
    funext a b
    by_cases ha : keep a <;> by_cases hb : keep b <;> simp [projectKernel, ha, hb]
  rw [heq] at h
  exact h

theorem normBound_iff_univ {α : Type*} [Fintype α] (mass : α → ℝ)
    (K : α → α → ℂ) (C : ℝ) : NormBound mass K C ↔
      ∀ f g : α → ℂ,
        ‖∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
          C * Real.sqrt (∑ a, mass a * ‖f a‖ ^ 2) *
            Real.sqrt (∑ b, mass b * ‖g b‖ ^ 2) := by
  classical
  constructor
  · intro h f g
    exact h Finset.univ Finset.univ f g
  · intro h s t f g
    have hh := h (fun a => if a ∈ s then f a else 0)
      (fun b => if b ∈ t then g b else 0)
    simpa [apply_ite, ite_pow, mul_ite, ite_mul, Finset.sum_ite_mem] using hh

theorem sum_fibre_forms_bound {α β : Type*} [Fintype α] [Fintype β]
    (mass : α → ℝ) (K : β → α → α → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hK : ∀ j, NormBound mass (K j) C) (f g : β → α → ℂ) :
    ‖∑ j, ∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ ≤
      C * Real.sqrt (∑ j, ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ j, ∑ b, mass b * ‖g j b‖ ^ 2) := by
  have hf (j : β) : 0 ≤ ∑ a, mass a * ‖f j a‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _))
  have hg (j : β) : 0 ≤ ∑ b, mass b * ‖g j b‖ ^ 2 :=
    Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _))
  calc
    _ ≤ ∑ j, ‖∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, C * Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact hK j Finset.univ Finset.univ (f j) (g j)
    _ = C * ∑ j, Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg) hC


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Damping
section
/-! The damping factors of a literal clean edge. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups} {F : FixedData}

theorem small_zero_count_ge {M : ℕ} (y : P.SmallResidues) (a : P.Labels M)
    (h : P.smallPhysical y a) (g : P.SmallGroup) :
    M ≤ (Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card := by
  classical
  have hcard : (Finset.univ.image (a g.val)).card = M := by
    rw [Finset.card_image_of_injective _ (h g).1]
    simp
  rw [← hcard]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h g).2 i⟩

theorem smallOmega_ge {M : ℕ} (y : P.SmallResidues) (a : P.Labels M)
    (h : P.smallPhysical y a) : M * Fintype.card P.SmallGroup ≤ smallOmega y := by
  calc
    _ = ∑ g : P.SmallGroup, M := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun g _ => small_zero_count_ge y a h g)

theorem smallDamping_le_one (J : ℕ) (y : P.SmallResidues) (a : P.Labels (J + F.ell))
    (h : P.smallPhysical y a) : smallDamping F J y ≤ 1 := by
  have hcount : ((J + F.ell : ℕ) : ℝ) * Fintype.card P.SmallGroup ≤
      (smallOmega y : ℝ) := by exact_mod_cast smallOmega_ge y a h
  unfold smallDamping
  apply Real.rpow_le_one F.q_pos.le F.q_lt.le
  exact div_nonneg (sub_nonneg.mpr (by simpa only [Nat.cast_add] using hcount))
    (by norm_num)

theorem smallDamping_pos (J : ℕ) (y : P.SmallResidues) : 0 < smallDamping F J y :=
  Real.rpow_pos_of_pos F.q_pos _

def pendingDamping {M : ℕ} (rho : ℝ) (s : P.MemoryState M) : ℝ :=
  rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card)

theorem pendingDamping_nonneg {M : ℕ} (r : MemoryParameters F) (s : P.MemoryState M) :
    0 ≤ pendingDamping r.rho s := pow_nonneg r.rho_pos.le _

theorem pendingDamping_le_one {M : ℕ} (r : MemoryParameters F) (s : P.MemoryState M) :
    pendingDamping r.rho s ≤ 1 := pow_le_one₀ r.rho_pos.le r.rho_lt.le

theorem rawEdgeWeight_rho {J m : ℕ} (A : Model F P J m) (n : ℕ) (rho : ℝ)
    (ν : Pattern P J F.ell m) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s) :
    rawEdgeWeight A n rho ν u s t c =
      pendingDamping rho s * rawEdgeWeight A n 1 ν u s t c * pendingDamping rho t := by
  simp only [rawEdgeWeight, one_pow, mul_one, pendingDamping, pow_add]
  ring

theorem edgeChoiceCoefficient_rho {J m : ℕ} (A : Model F P J m) (n : ℕ)
    (rho theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    edgeChoiceCoefficient A n rho theta i s t c =
      (pendingDamping rho s : ℂ) * edgeChoiceCoefficient A n 1 theta i s t c *
        (pendingDamping rho t : ℂ) := by
  simp only [edgeChoiceCoefficient]
  rw [rawEdgeWeight_rho A n rho (A.pattern c.2.2.1) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2]
  simp only [Complex.ofReal_mul]
  change ((pendingDamping rho s : ℂ) * _ * (pendingDamping rho t : ℂ)) * _ * _ = _
  ring

theorem memoryEdgeKernel_rho {J m : ℕ} (A : Model F P J m) (n : ℕ)
    (rho theta : ℝ) (i : Fin n) (mode : TransferMode)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (s t : P.MemoryState (J + F.ell)) :
    memoryEdgeKernel A n rho theta i mode phi s t =
      (pendingDamping rho s : ℂ) * memoryEdgeKernel A n 1 theta i mode phi s t *
        (pendingDamping rho t : ℂ) := by
  classical
  have hc (c : EdgeChoice A s) :
      (if edgeChoiceValid A mode i s t c then
        edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0) =
      (pendingDamping rho s : ℂ) *
        (if edgeChoiceValid A mode i s t c then
          edgeChoiceCoefficient A n 1 theta i s t c * phi s t c else 0) *
        (pendingDamping rho t : ℂ) := by
    by_cases h : edgeChoiceValid A mode i s t c
    · rw [if_pos h, if_pos h, edgeChoiceCoefficient_rho]
      ring
    · simp only [if_neg h, mul_zero, zero_mul]
  simp only [memoryEdgeKernel]
  simp_rw [hc]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem normBound_memoryEdge_damping {J m n : ℕ} (A : Model F P J m)
    (r : MemoryParameters F) (theta : ℝ) (i : Fin n) (mode : TransferMode)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (mass : P.MemoryState (J + F.ell) → ℝ) (hm : ∀ s, 0 ≤ mass s)
    (C : ℝ) (hC : 0 ≤ C)
    (hK : NormBound mass (memoryEdgeKernel A n 1 theta i mode phi) C) :
    NormBound mass (memoryEdgeKernel A n r.rho theta i mode phi) C := by
  have h := normBound_mul_endpoints hm hC hK
    (fun s => (pendingDamping r.rho s : ℂ)) (fun s => (pendingDamping r.rho s : ℂ))
    (by intro s; simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pendingDamping_nonneg r s)] using pendingDamping_le_one r s)
    (by intro s; simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pendingDamping_nonneg r s)] using pendingDamping_le_one r s)
  simpa only [← memoryEdgeKernel_rho] using h

theorem memoryMass_nonneg (J n : ℕ)
    (hV : ∀ g, 0 < P.V g)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (s : P.MemoryState (J + F.ell)) : 0 ≤ P.memoryMass F J n s := by
  classical
  have ht (g : P.BigGroup) (p : P.Prime g.val) : 0 ≤ tiltedMu F P n g.val p := by
    unfold tiltedMu
    apply inv_nonneg.mpr
    exact (mul_pos (mul_pos (hV g.val)
      (by exact_mod_cast (P.prime g.val p.val p.property).pos)) (hb g p)).le
  have hg (g : P.BigGroup) : 0 ≤ P.groupMemoryMass F n g.val (s.2.2 g) := by
    unfold PrimeGroups.groupMemoryMass
    apply div_nonneg
    · apply Multiset.prod_nonneg
      intro z hz
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hz
      exact ht g p.1
    · positivity
  unfold PrimeGroups.memoryMass
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · exact Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
      · exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ => ht g _))
    · exact Finset.prod_nonneg (fun g _ => hg g)
  · exact le_refl 0


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.SmallFibres
section
/-! Counting the ell-slot extensions of a fixed ordered small prefix. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups} {g : P.Group}

def smallPrefixFibre (J ell : ℕ) (y : (p : P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) : Finset (Fin (J + ell) → P.Prime g) :=
  Finset.univ.filter (fun a => Function.Injective a ∧ (∀ i, y (a i) = 0) ∧
    ∀ j : Fin J, a (Fin.castAdd ell j) = d j)

theorem smallPrefixFibre_nonempty (J ell : ℕ) (y : (p : P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) (h : (smallPrefixFibre J ell y d).Nonempty) :
    Function.Injective d ∧ (∀ j, y (d j) = 0) ∧
      J + ell ≤ (Finset.univ.filter (fun p : P.Prime g => y p = 0)).card := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨hinj, hzero, hprefix⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hh := congrArg Fin.val (hinj ((hprefix i).trans (hij.trans (hprefix j).symm)))
    exact hh
  · intro j
    rw [← hprefix j]
    exact hzero _
  · have hcard : (Finset.univ.image a).card = J + ell := by
      rw [Finset.card_image_of_injective _ hinj]
      simp
    rw [← hcard]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩

theorem smallPrefixFibre_card (J ell : ℕ) (y : (p : P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) (hd : Function.Injective d) (hy : ∀ j, y (d j) = 0) :
    (smallPrefixFibre J ell y d).card ≤
      ((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card - J).descFactorial ell := by
  classical
  let Z := Finset.univ.filter (fun p : P.Prime g => y p = 0)
  let D := Finset.univ.image d
  let B := Z \ D
  have hDZ : D ⊆ Z := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy j⟩
  have hD : D.card = J := by
    rw [Finset.card_image_of_injective _ hd]
    simp
  have hB : B.card = Z.card - J := by
    rw [Finset.card_sdiff_of_subset hDZ, hD]
  let suffix : {a // a ∈ smallPrefixFibre J ell y d} → (Fin ell ↪ {p // p ∈ B}) :=
    fun a => {
      toFun := fun i => ⟨a.val (Fin.natAdd J i), by
        obtain ⟨ha, hzero, hprefix⟩ := (Finset.mem_filter.mp a.property).2
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩, ?_⟩
        intro hp
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
        have heq : Fin.castAdd ell j = Fin.natAdd J i := ha ((hprefix j).trans hj)
        have hv := congrArg Fin.val heq
        simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hv
        omega⟩
      inj' := by
        intro i j hij
        obtain ⟨ha, _, _⟩ := (Finset.mem_filter.mp a.property).2
        have hh := ha (congrArg Subtype.val hij)
        apply Fin.ext
        have hv := congrArg Fin.val hh
        simp only [Fin.coe_natAdd] at hv
        omega
    }
  have hinj : Function.Injective suffix := by
    intro a b hab
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have ha := ((Finset.mem_filter.mp a.property).2).2.2 j
      have hb := ((Finset.mem_filter.mp b.property).2).2.2 j
      exact ha.trans hb.symm
    · exact congrArg Subtype.val (congrArg (fun f : Fin ell ↪ {p // p ∈ B} => f j) hab)
  have hc := Fintype.card_le_of_injective suffix hinj
  simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, hB] using hc


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Conditioning
section
/-! The Cauchy estimate for a small-conditioning map, with its fibre count explicit. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem norm_sum_sq_le_card {α : Type*} (s : Finset α) (f : α → ℂ) :
    ‖∑ a ∈ s, f a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  calc
    _ ≤ (∑ a ∈ s, ‖f a‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr (norm_sum_le _ _)
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun a => ‖f a‖)

theorem conditioning_normSq_bound {α β : Type*} [Fintype β]
    (s : Finset α) (projection : α → β) (u : β → ℂ) (C : ℝ)
    (hC : ∀ d, ‖u d‖ ^ 2 * ((s.filter (fun a => projection a = d)).card : ℝ) ≤ C)
    (f : α → ℂ) :
    (∑ d : β, ‖u d * ∑ a ∈ s.filter (fun a => projection a = d), f a‖ ^ 2) ≤
      C * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  classical
  calc
    _ ≤ ∑ d : β, C * ∑ a ∈ s.filter (fun a => projection a = d), ‖f a‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_mul, mul_pow]
      calc
        _ ≤ ‖u d‖ ^ 2 *
            (((s.filter (fun a => projection a = d)).card : ℝ) *
              ∑ a ∈ s.filter (fun a => projection a = d), ‖f a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_sum_sq_le_card _ f) (sq_nonneg _)
        _ = (‖u d‖ ^ 2 * ((s.filter (fun a => projection a = d)).card : ℝ)) *
            ∑ a ∈ s.filter (fun a => projection a = d), ‖f a‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hC d)
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_fiberwise s projection (fun a => ‖f a‖ ^ 2)

/-- The only factorial exponent in the small-conditioning map is ell. -/
theorem small_conditioning_multiplier_uniform (F : FixedData) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M z : ℕ) (V : ℝ), M ≤ z → F.vMin ≤ V →
      V ^ (-(F.ell : ℤ)) * ((z - M + F.ell).descFactorial F.ell : ℝ) *
        F.q ^ ((z : ℝ) - (M : ℝ)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    damped_factorial_bound F.q F.vMin F.q_pos F.q_lt F.vMin_pos F.ell
  refine ⟨C, hC, ?_⟩
  intro M z V hMz hV
  have hq : F.q ^ ((z - M : ℕ) : ℝ) ≤ F.q ^ (((z - M : ℕ) : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge F.q_pos F.q_lt.le
    have hh : (0 : ℝ) ≤ ((z - M : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hVpos : 0 < V := F.vMin_pos.trans_le hV
  rw [← Nat.cast_sub hMz]
  exact (mul_le_mul_of_nonneg_left hq
    (mul_nonneg (zpow_nonneg hVpos.le _) (Nat.cast_nonneg _))).trans
    (hbound F.ell (z - M) V le_rfl hV)

theorem small_prefix_multiplier_uniform (F : FixedData) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeGroups) (g : P.Group) (J : ℕ)
      (y : (p : P.Prime g) → ZMod p.val) (d : Fin J → P.Prime g),
      F.vMin ≤ P.V g →
        (P.V g) ^ (-(F.ell : ℤ)) * ((smallPrefixFibre J F.ell y d).card : ℝ) *
          F.q ^ (((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card : ℝ) -
            ((J + F.ell : ℕ) : ℝ)) ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := small_conditioning_multiplier_uniform F
  refine ⟨C, hC, ?_⟩
  intro P g J y d hV
  by_cases hs : (smallPrefixFibre J F.ell y d).Nonempty
  · obtain ⟨hd, hy, hz⟩ := smallPrefixFibre_nonempty J F.ell y d hs
    have hc := smallPrefixFibre_card J F.ell y d hd hy
    have heq : (Finset.univ.filter (fun p : P.Prime g => y p = 0)).card - J =
        (Finset.univ.filter (fun p : P.Prime g => y p = 0)).card - (J + F.ell) + F.ell := by
      omega
    rw [heq] at hc
    have hcast : ((smallPrefixFibre J F.ell y d).card : ℝ) ≤
        (((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card -
          (J + F.ell) + F.ell).descFactorial F.ell : ℝ) := by exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcast (zpow_nonneg (F.vMin_pos.trans_le hV).le _))
      (Real.rpow_nonneg F.q_pos.le _)).trans (hbound _ _ _ hz hV)
  · have hzero := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa only [hzero, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] using hC.le

def normalizedSmallCoefficient (F : FixedData) (J : ℕ) (V : ℝ) (z : ℕ) : ℝ :=
  Real.sqrt (V ^ (-(F.ell : ℤ)) * F.q ^ ((z : ℝ) - ((J + F.ell : ℕ) : ℝ)))

/-- The normalized one-group small-conditioning map has a norm independent of J.
This is the one-group aggregate estimate, before tensoring over small groups. -/
theorem small_conditioning_normSq_uniform (F : FixedData) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeGroups) (g : P.Group) (J : ℕ)
      (y : (p : P.Prime g) → ZMod p.val), F.vMin ≤ P.V g →
      ∀ f : (Fin (J + F.ell) → P.Prime g) → ℂ,
        (∑ d : Fin J → P.Prime g,
          ‖(normalizedSmallCoefficient F J (P.V g)
              ((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card) : ℂ) *
            ∑ a ∈ smallPrefixFibre J F.ell y d, f a‖ ^ 2) ≤
          C * ∑ a ∈ Finset.univ.filter
            (fun a : Fin (J + F.ell) → P.Prime g =>
              Function.Injective a ∧ ∀ i, y (a i) = 0), ‖f a‖ ^ 2 := by
  classical
  obtain ⟨C, hC, hbound⟩ := small_prefix_multiplier_uniform F
  refine ⟨C, hC, ?_⟩
  intro P g J y hV f
  let s := Finset.univ.filter (fun a : Fin (J + F.ell) → P.Prime g =>
    Function.Injective a ∧ ∀ i, y (a i) = 0)
  let projection (a : Fin (J + F.ell) → P.Prime g) : Fin J → P.Prime g :=
    fun j => a (Fin.castAdd F.ell j)
  have hfilter (d : Fin J → P.Prime g)
      (dec : DecidablePred (fun a => projection a = d)) :
      @Finset.filter _ (fun a => projection a = d) dec s =
        smallPrefixFibre J F.ell y d := by
    ext a
    simp only [s, projection, smallPrefixFibre, Finset.mem_filter, Finset.mem_univ,
      true_and, funext_iff]
    tauto
  have hsq : ‖(normalizedSmallCoefficient F J (P.V g)
      ((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card) : ℂ)‖ ^ 2 =
      (P.V g) ^ (-(F.ell : ℤ)) * F.q ^
        (((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card : ℝ) -
          ((J + F.ell : ℕ) : ℝ)) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, normalizedSmallCoefficient]
    apply Real.sq_sqrt
    exact mul_nonneg (zpow_nonneg (F.vMin_pos.trans_le hV).le _)
      (Real.rpow_nonneg F.q_pos.le _)
  have hh := conditioning_normSq_bound s projection
    (fun _ => (normalizedSmallCoefficient F J (P.V g)
      ((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card) : ℂ)) C
    (by
      intro d
      rw [hfilter d, hsq]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hbound P g J y d hV) f
  convert hh using 1
  apply Finset.sum_congr rfl
  intro d _
  rw [hfilter d]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.GroupGain
section
/-! Converting a constant per small group into the fixed logarithmic exponent. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem smallGroup_card (P : PrimeGroups) :
    Fintype.card P.SmallGroup = P.smallGroups.card := by
  rw [Fintype.card_subtype]
  rfl

theorem small_group_gain (F : FixedData) (C : ℝ) (hC : 1 ≤ C)
    (x : ℝ) (P : PrimeGroups) (hP : P.Admissible F x) (hL : 0 < L x) :
    C ^ Fintype.card P.SmallGroup ≤ (L x) ^ (F.C₀ * Real.log C) := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have hs : (Fintype.card P.SmallGroup : ℝ) ≤ F.C₀ * T x := by
    rw [smallGroup_card]
    exact hP.2.1
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hCp, Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  simpa only [T, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right hs hlog

/-- One fixed exponent works for every J in the small-conditioning gain. -/
theorem small_conditioning_fixed_exponent (F : FixedData) :
    ∃ (C Cs : ℝ), 1 ≤ C ∧
      (∀ (P : PrimeGroups) (g : P.Group) (J : ℕ)
        (y : (p : P.Prime g) → ZMod p.val), F.vMin ≤ P.V g →
        ∀ f : (Fin (J + F.ell) → P.Prime g) → ℂ,
          (∑ d : Fin J → P.Prime g,
            ‖(normalizedSmallCoefficient F J (P.V g)
                ((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card) : ℂ) *
              ∑ a ∈ smallPrefixFibre J F.ell y d, f a‖ ^ 2) ≤
            C * ∑ a ∈ Finset.univ.filter
              (fun a : Fin (J + F.ell) → P.Prime g =>
                Function.Injective a ∧ ∀ i, y (a i) = 0), ‖f a‖ ^ 2) ∧
      ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
        C ^ Fintype.card P.SmallGroup ≤ (L x) ^ Cs := by
  obtain ⟨C, _, hbound⟩ := small_conditioning_normSq_uniform F
  refine ⟨max 1 C, F.C₀ * Real.log (max 1 C), le_max_left _ _, ?_, ?_⟩
  · intro P g J y hV f
    exact (hbound P g J y hV f).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  · intro x P hP hL
    exact small_group_gain F _ (le_max_left _ _) x P hP hL


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.SplitGroups
section
/-! Splitting the fixed small labels from the variable big labels. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {P : PrimeGroups}

abbrev SmallLabels (P : PrimeGroups) (M : ℕ) :=
  (g : P.SmallGroup) → Fin M → P.Prime g.val

def restrictSmall {M : ℕ} (a : P.Labels M) : SmallLabels P M := fun g => a g.val

def joinLabels {M : ℕ} (a : SmallLabels P M) (b : P.BigLabels M) : P.Labels M :=
  fun g => if hg : P.big g = true then b ⟨g, hg⟩ else a ⟨g, by
    cases h : P.big g <;> simp_all⟩

theorem joinLabels_small {M : ℕ} (a : SmallLabels P M) (b : P.BigLabels M)
    (g : P.SmallGroup) : joinLabels a b g.val = a g := by
  simp [joinLabels, g.property]

theorem joinLabels_big {M : ℕ} (a : SmallLabels P M) (b : P.BigLabels M)
    (g : P.BigGroup) : joinLabels a b g.val = b g := by
  simp [joinLabels, g.property]

def splitLabels (P : PrimeGroups) (M : ℕ) : P.Labels M ≃ SmallLabels P M × P.BigLabels M where
  toFun a := (restrictSmall a, P.restrictBig a)
  invFun a := joinLabels a.1 a.2
  left_inv := by
    intro a
    funext g
    simp only [joinLabels, restrictSmall, PrimeGroups.restrictBig]
    split_ifs <;> rfl
  right_inv := by
    intro a
    apply Prod.ext
    · funext g
      exact joinLabels_small a.1 a.2 g
    · funext g
      exact joinLabels_big a.1 a.2 g

theorem prod_group_split {R : Type*} [CommMonoid R] (f : P.Group → R) :
    (∏ g : P.Group, f g) =
      (∏ g : P.SmallGroup, f g.val) * ∏ g : P.BigGroup, f g.val := by
  classical
  have h (g : P.Group) : ¬ P.big g = false ↔ P.big g = true := by
    cases P.big g <;> simp
  let e : {g : P.Group // ¬ P.big g = false} ≃ P.BigGroup :=
    Equiv.subtypeEquivRight h
  have he : (∏ g : {g : P.Group // ¬ P.big g = false}, f g.val) =
      ∏ g : P.BigGroup, f g.val := Fintype.prod_equiv e _ _ (fun _ => rfl)
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun g => P.big g = false) f, he]

def smallPrefixProduct {M : ℕ} (J : ℕ) (hJM : J ≤ M) (a : SmallLabels P M) : ℕ :=
  ∏ g : P.SmallGroup, ∏ j : Fin J, (a g ⟨j.val, lt_of_lt_of_le j.isLt hJM⟩).val

theorem D_split {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) (u : P.Aux J) :
    ν.D a u = smallPrefixProduct J (Nat.le_add_right J ell) (restrictSmall a) *
      ν.DBig (P.restrictBig a) (fun g => u g.val) := by
  unfold Pattern.D Pattern.DBig smallPrefixProduct
  rw [prod_group_split]
  congr 1
  apply Finset.prod_congr rfl
  intro g _
  have hs := ν.small g.val g.property
  simp [hs, Pattern.slot, restrictSmall]

theorem compatible_split {J ell m : ℕ} (ν : Pattern P J ell m)
    (a b : P.Labels (J + ell)) :
    ν.compatible a b ↔
      (∀ g : P.SmallGroup, ∀ j : Fin J, a g.val (ν.slot j) = b g.val (ν.slot j)) ∧
        ν.matchesBig (P.restrictBig a) (P.restrictBig b) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro g j
      apply h g.val (ν.slot j)
      exact ⟨j, rfl, by simp [ν.small g.val g.property]⟩
    · intro g i hi
      exact h g.val i hi
  · rintro ⟨hs, hb⟩ g i hi
    by_cases hg : P.big g = true
    · exact hb ⟨g, hg⟩ i hi
    · have hsmall : P.big g = false := by cases h : P.big g <;> simp_all
      obtain ⟨j, rfl, _⟩ := hi
      exact hs ⟨g, hsmall⟩ j

theorem ban_split {J ell m : ℕ} (ν : Pattern P J ell m)
    (a b : P.Labels (J + ell)) (u : P.Aux J) :
    ν.ban a b u ↔ ∀ g : P.BigGroup, ∀ i ∈ ν.changed g.val,
      ∀ j, u g.val i ≠ a g.val j ∧ u g.val i ≠ b g.val j := by
  constructor
  · intro h g i hi j
    exact h g.val i hi j
  · intro h g i hi j
    by_cases hg : P.big g = true
    · exact h ⟨g, hg⟩ i hi j
    · have hsmall : P.big g = false := by cases hh : P.big g <;> simp_all
      rw [ν.small g hsmall] at hi
      exact False.elim (Finset.notMem_empty i hi)

theorem D_eq_of_compatible {J ell m : ℕ} (ν : Pattern P J ell m)
    (a b : P.Labels (J + ell)) (u : P.Aux J) (h : ν.compatible a b) :
    ν.D a u = ν.D b u := by
  unfold Pattern.D
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ ν.changed g
  · simp only [if_pos hi]
  · simp only [if_neg hi, h g (ν.slot i) ⟨i, rfl, hi⟩]

theorem D_aux_ext {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) (u v : P.Aux J)
    (h : ∀ g i, i ∈ ν.changed g → u g i = v g i) : ν.D a u = ν.D a v := by
  unfold Pattern.D
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ ν.changed g
  · simp only [if_pos hi, h g i hi]
  · simp only [if_neg hi]


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.ProductConditioning
section
/-! The aggregate conditioning map over all small groups. -/

noncomputable section
open scoped BigOperators
attribute [local instance 10000] Classical.propDecidable

namespace Erdos821.P3Clean


open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

local instance (priority := 11000) boolEqDecidable (b c : Bool) : Decidable (b = c) :=
  instDecidableEqBool b c

local instance smallLabelsDecidableEq (P : PrimeGroups) (M : ℕ) :
    DecidableEq (SmallLabels P M) := Classical.decEq _

theorem conditioning_pi_normSq_bound {I : Type*} [Fintype I] [DecidableEq I]
    {α β : I → Type*} [∀ i, Fintype (β i)]
    (s : ∀ i, Finset (α i)) (projection : ∀ i, α i → β i) (u : I → ℂ)
    (C : ℝ) (hC : ∀ i d, ‖u i‖ ^ 2 * ((s i |>.filter
      (fun a => projection i a = d)).card : ℝ) ≤ C) (f : (∀ i, α i) → ℂ) :
    (∑ d : ∀ i, β i,
      ‖(∏ i, u i) * ∑ a ∈ (Fintype.piFinset s).filter
        (fun a => (fun i => projection i (a i)) = d), f a‖ ^ 2) ≤
      C ^ Fintype.card I * ∑ a ∈ Fintype.piFinset s, ‖f a‖ ^ 2 := by
  have hfilter (d : ∀ i, β i)
      (dec : DecidablePred (fun (a : ∀ i, α i) => (fun i => projection i (a i)) = d)) :
      @Finset.filter _ (fun (a : ∀ i, α i) => (fun i => projection i (a i)) = d) dec (Fintype.piFinset s) =
        Fintype.piFinset (fun i => (s i).filter (fun a => projection i a = d i)) := by
    ext a
    simp only [Finset.mem_filter, Fintype.mem_piFinset, funext_iff, forall_and]
  apply conditioning_normSq_bound (Fintype.piFinset s)
    (fun a i => projection i (a i)) (fun _ => ∏ i, u i)
  intro d
  rw [hfilter d]
  simp only [norm_prod, ← Finset.prod_pow, Fintype.card_piFinset, Nat.cast_prod]
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _ : I, C := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      · intro i _
        exact hC i (d i)
    _ = _ := by simp

def smallArrayStates (P : PrimeGroups) (M : ℕ) (y : P.SmallResidues) :
    Finset (SmallLabels P M) :=
  Fintype.piFinset (fun g => Finset.univ.filter
    (fun a : Fin M → P.Prime g.val => Function.Injective a ∧ ∀ i, y g (a i) = 0))

def smallArrayPrefix {P : PrimeGroups} (J ell : ℕ) (a : SmallLabels P (J + ell)) :
    SmallLabels P J := fun g j => a g (Fin.castAdd ell j)

def smallArrayCoefficient (F : FixedData) (P : PrimeGroups) (J : ℕ) (y : P.SmallResidues) : ℂ :=
  ∏ g : P.SmallGroup, (normalizedSmallCoefficient F J (P.V g.val)
    ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) : ℂ)

theorem small_array_conditioning_uniform (F : FixedData) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeGroups) (J : ℕ) (y : P.SmallResidues),
      (∀ g : P.SmallGroup, F.vMin ≤ P.V g.val) →
      ∀ f : SmallLabels P (J + F.ell) → ℂ,
        (∑ d : SmallLabels P J,
          ‖smallArrayCoefficient F P J y *
            ∑ a ∈ (smallArrayStates P (J + F.ell) y).filter
              (fun a => smallArrayPrefix J F.ell a = d), f a‖ ^ 2) ≤
          C ^ Fintype.card P.SmallGroup *
            ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := small_prefix_multiplier_uniform F
  refine ⟨C, hC, ?_⟩
  intro P J y hV f
  unfold smallArrayCoefficient smallArrayStates smallArrayPrefix
  refine conditioning_pi_normSq_bound
    (I := P.SmallGroup)
    (α := fun g => Fin (J + F.ell) → P.Prime g.val)
    (β := fun g => Fin J → P.Prime g.val)
    (fun g : P.SmallGroup => Finset.univ.filter
      (fun a : Fin (J + F.ell) → P.Prime g.val => Function.Injective a ∧ ∀ i, y g (a i) = 0))
    (fun _ a j => a (Fin.castAdd F.ell j))
    (fun g => (normalizedSmallCoefficient F J (P.V g.val)
      ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) : ℂ)) C ?_ f
  intro g d
  have hfilter (dec : DecidablePred (fun a : Fin (J + F.ell) → P.Prime g.val =>
      (fun j => a (Fin.castAdd F.ell j)) = d)) :
      @Finset.filter _ (fun a => (fun j => a (Fin.castAdd F.ell j)) = d) dec
        (Finset.univ.filter (fun a => Function.Injective a ∧ ∀ i, y g (a i) = 0)) =
          smallPrefixFibre J F.ell (y g) d := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, smallPrefixFibre, funext_iff]
    tauto
  rw [hfilter]
  have hsq : ‖(normalizedSmallCoefficient F J (P.V g.val)
      ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) : ℂ)‖ ^ 2 =
      (P.V g.val) ^ (-(F.ell : ℤ)) * F.q ^
        (((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ) -
          ((J + F.ell : ℕ) : ℝ)) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, normalizedSmallCoefficient]
    apply Real.sq_sqrt
    exact mul_nonneg (zpow_nonneg (F.vMin_pos.trans_le (hV g)).le _)
      (Real.rpow_nonneg F.q_pos.le _)
  rw [hsq]
  have hb := hbound P g.val J (y g) d (hV g)
  simp only [mul_assoc, mul_left_comm, mul_comm] at hb ⊢
  convert hb using 1
  congr 6
  ext p
  simp


theorem small_array_conditioning_log_gain (F : FixedData) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J : ℕ) (y : P.SmallResidues) (f : SmallLabels P (J + F.ell) → ℂ),
        (∑ d : SmallLabels P J,
          ‖smallArrayCoefficient F P J y *
            ∑ a ∈ (smallArrayStates P (J + F.ell) y).filter
              (fun a => smallArrayPrefix J F.ell a = d), f a‖ ^ 2) ≤
          (L x) ^ Cs * ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := small_array_conditioning_uniform F
  refine ⟨F.C₀ * Real.log (max 1 C), ?_⟩
  intro x P hP hL J y f
  have hV (g : P.SmallGroup) : F.vMin ≤ P.V g.val := (hP.2.2.2.2.1 g.val).1
  have hpow : C ^ Fintype.card P.SmallGroup ≤ (max 1 C) ^ Fintype.card P.SmallGroup :=
    pow_le_pow_left₀ hC.le (le_max_right _ _) _
  have hg : (max 1 C) ^ Fintype.card P.SmallGroup ≤ (L x) ^ (F.C₀ * Real.log (max 1 C)) := by
    exact small_group_gain F (max 1 C) (le_max_left _ _) x P hP hL
  exact (hbound P J y hV f).trans (mul_le_mul_of_nonneg_right
    (hpow.trans hg)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.SmallNormalization
section
/-! The normalized small-conditioning coefficient has exactly the literal edge normalization. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.S2Core
open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem normalizedSmallCoefficient_factor (F : FixedData) (J : ℕ) (V : ℝ) (z : ℕ)
    (hV : 0 ≤ V) :
    normalizedSmallCoefficient F J V z =
      Real.sqrt (V ^ (-(F.ell : ℤ))) * F.q ^ (((z : ℝ) - ((J + F.ell : ℕ) : ℝ)) / 2) := by
  unfold normalizedSmallCoefficient
  rw [Real.sqrt_mul (zpow_nonneg hV _)]
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul F.q_pos.le]
  congr 2
  ring

theorem productSmallCoefficient_factor (F : FixedData) (P : PrimeGroups) (J : ℕ)
    (z : P.SmallGroup → ℕ) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    (∏ g : P.SmallGroup, normalizedSmallCoefficient F J (P.V g.val) (z g)) =
      Real.sqrt (smallTargetFactor (P := P) F) *
        F.q ^ (((∑ g : P.SmallGroup, (z g : ℝ)) -
          ((J + F.ell : ℕ) : ℝ) * Fintype.card P.SmallGroup) / 2) := by
  simp only [normalizedSmallCoefficient_factor F J _ _ (hV _)]
  rw [Finset.prod_mul_distrib, ← Real.sqrt_prod Finset.univ
    (fun g _ => zpow_nonneg (hV g) _), ← Real.rpow_sum_of_pos F.q_pos]
  have he : (∑ g : P.SmallGroup, ((z g : ℝ) - ((J + F.ell : ℕ) : ℝ)) / 2) =
      ((∑ g : P.SmallGroup, (z g : ℝ)) - ((J + F.ell : ℕ) : ℝ) *
        Fintype.card P.SmallGroup) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [he]
  rfl

theorem smallArrayCoefficient_factor (F : FixedData) (P : PrimeGroups) (J : ℕ)
    (y : P.SmallResidues) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    smallArrayCoefficient F P J y =
      (Real.sqrt (smallTargetFactor (P := P) F) : ℂ) * (smallDamping F J y : ℂ) := by
  have hcoef : smallArrayCoefficient F P J y =
      ((∏ g : P.SmallGroup, normalizedSmallCoefficient F J (P.V g.val)
        ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) : ℝ) : ℂ) := by
    unfold smallArrayCoefficient
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro g _
    congr 3
    ext p
    simp
  rw [hcoef, productSmallCoefficient_factor F P J _ hV, Complex.ofReal_mul]
  congr 1
  congr 1
  unfold smallDamping smallOmega
  simp only [Nat.cast_sum, Nat.cast_add]

def smallMarkMass (P : PrimeGroups) (M : ℕ) : ℝ :=
  ∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℤ))

def physicalSmallCoefficient (F : FixedData) (P : PrimeGroups) (J : ℕ)
    (y : P.SmallResidues) : ℂ :=
  (Real.sqrt (smallMarkMass P (J + F.ell)) : ℂ) * smallArrayCoefficient F P J y

theorem physicalSmallCoefficient_joint (F : FixedData) (P : PrimeGroups) (J : ℕ)
    (y z : P.SmallResidues) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    star (physicalSmallCoefficient F P J y) * physicalSmallCoefficient F P J z =
      (smallMarkMass P (J + F.ell) * smallTargetFactor (P := P) F *
        smallDamping F J y * smallDamping F J z : ℝ) := by
  have hm : 0 ≤ smallMarkMass P (J + F.ell) :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g) _)
  have ht : 0 ≤ smallTargetFactor (P := P) F :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g) _)
  simp only [physicalSmallCoefficient, smallArrayCoefficient_factor F P J _ hV,
    star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have heq : Real.sqrt (smallMarkMass P (J + F.ell)) *
      (Real.sqrt (smallTargetFactor (P := P) F) * smallDamping F J y) *
      (Real.sqrt (smallMarkMass P (J + F.ell)) *
        (Real.sqrt (smallTargetFactor (P := P) F) * smallDamping F J z)) =
        smallMarkMass P (J + F.ell) * smallTargetFactor (P := P) F *
          smallDamping F J y * smallDamping F J z := by
    calc
      _ = (Real.sqrt (smallMarkMass P (J + F.ell))) ^ 2 *
          (Real.sqrt (smallTargetFactor (P := P) F)) ^ 2 *
          smallDamping F J y * smallDamping F J z := by ring
      _ = _ := by rw [Real.sq_sqrt hm, Real.sq_sqrt ht]
  exact congrArg Complex.ofReal heq


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.FiniteFourier
section
/-! Finite Fourier identities for the residue translations of a clean edge. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

variable {G : Type*} [AddCommGroup G] [Fintype G]

def finiteFourier (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ r : G, star (ψ r) * f r

theorem character_orthogonality (r s : G) :
    (∑ ψ : AddChar G ℂ, ψ r * star (ψ s)) =
      if r = s then (Fintype.card G : ℂ) else 0 := by
  classical
  simp_rw [Complex.star_def, ← AddChar.inv_apply_eq_conj,
    ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
  simpa only [← sub_eq_add_neg, sub_eq_zero] using AddChar.sum_apply_eq_ite (r - s)

theorem finiteFourier_inner (f g : G → ℂ) :
    (∑ ψ : AddChar G ℂ, star (finiteFourier f ψ) * finiteFourier g ψ) =
      (Fintype.card G : ℂ) * ∑ r : G, star (f r) * g r := by
  classical
  simp only [finiteFourier, star_sum, star_mul, star_star]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    (∑ ψ : AddChar G ℂ, ∑ r : G, ∑ s : G,
        (star (f r) * ψ r) * (star (ψ s) * g s)) =
        ∑ r : G, ∑ s : G, (star (f r) * g s) *
          ∑ ψ : AddChar G ℂ, ψ r * star (ψ s) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      ring
    _ = _ := by
      simp only [character_orthogonality, mul_ite, mul_zero]
      simp [Finset.mul_sum, mul_comm, mul_left_comm]

theorem finiteFourier_parseval (f : G → ℂ) :
    (∑ ψ : AddChar G ℂ, ‖finiteFourier f ψ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ r : G, ‖f r‖ ^ 2 := by
  have h := finiteFourier_inner f f
  simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul] at h
  exact_mod_cast h

theorem finiteFourier_translate (f : G → ℂ) (d : G) (ψ : AddChar G ℂ) :
    finiteFourier (fun r => f (r + d)) ψ = ψ d * finiteFourier f ψ := by
  classical
  unfold finiteFourier
  have h (r : G) : star (ψ r) * f (r + d) =
      ψ d * (star (ψ (r + d)) * f (r + d)) := by
    rw [AddChar.map_add_eq_mul, star_mul]
    have hψ : ψ d * star (ψ d) = 1 := by
      simp [Complex.star_def, Complex.mul_conj', ψ.norm_apply]
    calc
      _ = (ψ d * star (ψ d)) * (star (ψ r) * f (r + d)) := by rw [hψ, one_mul]
      _ = _ := by ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight d)
    (fun r => star (ψ (r + d)) * f (r + d))
    (fun r => star (ψ r) * f r) (fun _ => rfl)

theorem finiteFourier_convolution (H g : G → ℂ) (ψ : AddChar G ℂ) :
    finiteFourier (fun r => ∑ d : G, H d * g (r + d)) ψ =
      (∑ d : G, H d * ψ d) * finiteFourier g ψ := by
  classical
  change (∑ r : G, star (ψ r) * ∑ d : G, H d * g (r + d)) = _
  rw [Finset.sum_mul]
  conv_lhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  have h : (∑ r : G, star (ψ r) * (H d * g (r + d))) =
      H d * finiteFourier (fun r => g (r + d)) ψ := by
    simp only [finiteFourier, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [h, finiteFourier_translate]
  ring

theorem finiteFourier_convolution_form (H f g : G → ℂ) :
    (∑ ψ : AddChar G ℂ,
      star (finiteFourier f ψ) * (∑ d : G, H d * ψ d) * finiteFourier g ψ) =
      (Fintype.card G : ℂ) *
        ∑ r : G, ∑ d : G, star (f r) * H d * g (r + d) := by
  have h := finiteFourier_inner f (fun r => ∑ d : G, H d * g (r + d))
  simp only [finiteFourier_convolution, Finset.mul_sum] at h
  simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc] using h



end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.FourierLifting
section
/-! A finite residue translation lift preserves a uniform Fourier-fibre norm. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

variable {α G : Type*} [Fintype α] [AddCommGroup G] [Fintype G]

def fourierFibre (H : α → α → G → ℂ) (ψ : AddChar G ℂ) (a b : α) : ℂ :=
  ∑ d : G, H a b d * ψ d

def translationLift (H : α → α → G → ℂ) (a b : α × G) : ℂ :=
  H a.1 b.1 (b.2 - a.2)

theorem weighted_fourier_parseval (mass : α → ℝ) (f : α × G → ℂ) :
    (∑ ψ : AddChar G ℂ, ∑ a : α,
      mass a * ‖finiteFourier (fun r => f (a, r)) ψ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ a : α, ∑ r : G, mass a * ‖f (a, r)‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, finiteFourier_parseval, ← Finset.mul_sum]
  ring

theorem weighted_fourier_form (mass : α → ℝ) (H : α → α → G → ℂ)
    (f g : α × G → ℂ) :
    (∑ ψ : AddChar G ℂ, ∑ a : α, ∑ b : α,
      (mass a : ℂ) * star (finiteFourier (fun r => f (a, r)) ψ) *
        fourierFibre H ψ a b * finiteFourier (fun r => g (b, r)) ψ) =
      (Fintype.card G : ℂ) * ∑ a : α, ∑ b : α, ∑ r : G, ∑ d : G,
        (mass a : ℂ) * star (f (a, r)) * H a b d * g (b, r + d) := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (mass a : ℂ) * ∑ ψ : AddChar G ℂ,
        star (finiteFourier (fun r => f (a, r)) ψ) *
          (∑ d : G, H a b d * ψ d) * finiteFourier (fun r => g (b, r)) ψ := by
      simp only [fourierFibre, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (mass a : ℂ) * ((Fintype.card G : ℂ) * ∑ r : G, ∑ d : G,
        star (f (a, r)) * H a b d * g (b, r + d)) := by
      rw [finiteFourier_convolution_form]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro d _
      ring

theorem translationLift_form (mass : α → ℝ) (H : α → α → G → ℂ)
    (f g : α × G → ℂ) :
    (∑ a : α × G, ∑ b : α × G,
      (mass a.1 : ℂ) * star (f a) * translationLift H a b * g b) =
      ∑ a : α, ∑ b : α, ∑ r : G, ∑ d : G,
        (mass a : ℂ) * star (f (a, r)) * H a b d * g (b, r + d) := by
  classical
  simp only [Fintype.sum_prod_type, translationLift]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft r)
  intro d
  simp

theorem normBound_translationLift (mass : α → ℝ) (H : α → α → G → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hH : ∀ ψ : AddChar G ℂ, NormBound mass (fourierFibre H ψ) C) :
    NormBound (fun a : α × G => mass a.1) (translationLift H) C := by
  classical
  apply (normBound_iff_univ _ _ _).mpr
  intro f g
  have h := sum_fibre_forms_bound mass (fourierFibre H) C hm hC hH
    (fun ψ a => finiteFourier (fun r => f (a, r)) ψ)
    (fun ψ a => finiteFourier (fun r => g (a, r)) ψ)
  rw [weighted_fourier_form, weighted_fourier_parseval, weighted_fourier_parseval] at h
  simp only [norm_mul, Complex.norm_natCast] at h
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Real.sqrt_mul hn.le, Real.sqrt_mul hn.le] at h
  have hr : (Real.sqrt (Fintype.card G : ℝ)) ^ 2 = (Fintype.card G : ℝ) :=
    Real.sq_sqrt hn.le
  have heq (U V : ℝ) : C * (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt U) *
      (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt V) =
      (Fintype.card G : ℝ) * (C * Real.sqrt U * Real.sqrt V) := by
    calc
      _ = (Real.sqrt (Fintype.card G : ℝ)) ^ 2 *
          (C * Real.sqrt U * Real.sqrt V) := by ring
      _ = _ := by rw [hr]
  rw [heq] at h
  have hh := le_of_mul_le_mul_left h hn
  rw [translationLift_form]
  simpa only [Fintype.sum_prod_type] using hh


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.ActionLifting
section
/-! Transferring from the regular translation representation to finite weighted orbits. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem weighted_fibre_forms_bound {α β : Type*} [Fintype α] [Fintype β]
    (mass : α → ℝ) (weight : β → ℝ) (K : β → α → α → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ j, 0 ≤ weight j) (hC : 0 ≤ C)
    (hK : ∀ j, NormBound mass (K j) C) (f g : β → α → ℂ) :
    ‖∑ j, (weight j : ℂ) *
      ∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ ≤
      C * Real.sqrt (∑ j, weight j * ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ j, weight j * ∑ b, mass b * ‖g j b‖ ^ 2) := by
  have hf (j : β) : 0 ≤ weight j * ∑ a, mass a * ‖f j a‖ ^ 2 :=
    mul_nonneg (hw j) (Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _)))
  have hg (j : β) : 0 ≤ weight j * ∑ b, mass b * ‖g j b‖ ^ 2 :=
    mul_nonneg (hw j) (Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _)))
  have hscale (j : β) (U V : ℝ) : weight j * (C * Real.sqrt U * Real.sqrt V) =
      C * (Real.sqrt (weight j * U) * Real.sqrt (weight j * V)) := by
    rw [Real.sqrt_mul (hw j), Real.sqrt_mul (hw j)]
    have he := Real.sq_sqrt (hw j)
    calc
      _ = C * ((Real.sqrt (weight j)) ^ 2 * (Real.sqrt U * Real.sqrt V)) := by rw [he]; ring
      _ = _ := by ring
  calc
    _ ≤ ∑ j, ‖(weight j : ℂ) *
        ∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ := norm_sum_le _ _
    _ = ∑ j, weight j *
        ‖∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
    _ ≤ ∑ j, weight j * (C * Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hK j Finset.univ Finset.univ (f j) (g j)) (hw j)
    _ = C * ∑ j, Real.sqrt (weight j * ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (weight j * ∑ b, mass b * ‖g j b‖ ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact hscale j _ _
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg) hC

theorem weighted_orbit_sum_real {G V : Type*} [Fintype G] [Fintype V]
    (act : G → V ≃ V) (weight : V → ℝ)
    (hw : ∀ r v, weight (act r v) = weight v) (f : V → ℝ) :
    (∑ v : V, ∑ r : G, weight v * f (act r v)) =
      (Fintype.card G : ℝ) * ∑ v : V, weight v * f v := by
  rw [Finset.sum_comm]
  have h (r : G) : (∑ v : V, weight v * f (act r v)) = ∑ v : V, weight v * f v := by
    have hh := Equiv.sum_comp (act r) (fun v => weight v * f v)
    simpa only [hw] using hh
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem weighted_orbit_sum_complex {G V : Type*} [Fintype G] [Fintype V]
    (act : G → V ≃ V) (weight : V → ℝ)
    (hw : ∀ r v, weight (act r v) = weight v) (f : V → ℂ) :
    (∑ v : V, ∑ r : G, (weight v : ℂ) * f (act r v)) =
      (Fintype.card G : ℂ) * ∑ v : V, (weight v : ℂ) * f v := by
  rw [Finset.sum_comm]
  have h (r : G) : (∑ v : V, (weight v : ℂ) * f (act r v)) =
      ∑ v : V, (weight v : ℂ) * f v := by
    have hh := Equiv.sum_comp (act r) (fun v => (weight v : ℂ) * f v)
    simpa only [hw] using hh
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem orbit_energy {α G V : Type*} [Fintype α] [Fintype G] [Fintype V]
    (mass : α → ℝ) (weight : V → ℝ) (act : G → V ≃ V)
    (hw : ∀ r v, weight (act r v) = weight v) (f : α × V → ℂ) :
    (∑ v : V, weight v * ∑ p : α × G, mass p.1 * ‖f (p.1, act p.2 v)‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ p : α × V, mass p.1 * weight p.2 * ‖f p‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ a : α, ∑ v : V, ∑ r : G, weight v * (mass a * ‖f (a, act r v)‖ ^ 2)) =
        ∑ a : α, (Fintype.card G : ℝ) * ∑ v : V, weight v * (mass a * ‖f (a, v)‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro a _
      exact weighted_orbit_sum_real act weight hw (fun v => mass a * ‖f (a, v)‖ ^ 2)
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem orbit_regular_form {α G V : Type*} [Fintype α] [AddCommGroup G]
    [Fintype G] [Fintype V] (mass : α → ℝ) (weight : V → ℝ)
    (act : G → V ≃ V) (hw : ∀ r v, weight (act r v) = weight v)
    (hact : ∀ r d v, act (r + d) v = act d (act r v))
    (H : α → α → G → ℂ) (f g : α × V → ℂ) :
    (∑ v : V, (weight v : ℂ) *
      ∑ p : α × G, ∑ q : α × G,
        (mass p.1 : ℂ) * star (f (p.1, act p.2 v)) * translationLift H p q *
          g (q.1, act q.2 v)) =
      (Fintype.card G : ℂ) * ∑ a : α, ∑ b : α, ∑ d : G, ∑ v : V,
        (weight v : ℂ) * ((mass a : ℂ) * star (f (a, v)) * H a b d * g (b, act d v)) := by
  classical
  simp only [translationLift_form, hact, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  conv_lhs =>
    arg 2
    ext v
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simpa only [Finset.mul_sum] using weighted_orbit_sum_complex act weight hw
    (fun v => (mass a : ℂ) * star (f (a, v)) * H a b d * g (b, act d v))

theorem controlled_translation_form_bound {α G V : Type*} [Fintype α] [AddCommGroup G]
    [Fintype G] [Fintype V] (mass : α → ℝ) (weight : V → ℝ)
    (act : G → V ≃ V) (hw : ∀ r v, weight (act r v) = weight v)
    (hact : ∀ r d v, act (r + d) v = act d (act r v))
    (H : α → α → G → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw0 : ∀ v, 0 ≤ weight v) (hC : 0 ≤ C)
    (hH : ∀ ψ : AddChar G ℂ, NormBound mass (fourierFibre H ψ) C)
    (f g : α × V → ℂ) :
    ‖∑ a : α, ∑ b : α, ∑ d : G, ∑ v : V,
      (weight v : ℂ) * ((mass a : ℂ) * star (f (a, v)) * H a b d * g (b, act d v))‖ ≤
      C * Real.sqrt (∑ p : α × V, mass p.1 * weight p.2 * ‖f p‖ ^ 2) *
        Real.sqrt (∑ p : α × V, mass p.1 * weight p.2 * ‖g p‖ ^ 2) := by
  have hreg := normBound_translationLift mass H C hm hC hH
  have h := weighted_fibre_forms_bound (fun p : α × G => mass p.1) weight
    (fun _ => translationLift H) C (fun p => hm p.1) hw0 hC (fun _ => hreg)
    (fun v p => f (p.1, act p.2 v)) (fun v p => g (p.1, act p.2 v))
  rw [orbit_regular_form mass weight act hw hact H f g,
    orbit_energy mass weight act hw f, orbit_energy mass weight act hw g] at h
  simp only [norm_mul, Complex.norm_natCast] at h
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Real.sqrt_mul hn.le, Real.sqrt_mul hn.le] at h
  have heq (U V : ℝ) : C * (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt U) *
      (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt V) =
      (Fintype.card G : ℝ) * (C * Real.sqrt U * Real.sqrt V) := by
    calc
      _ = (Real.sqrt (Fintype.card G : ℝ)) ^ 2 *
          (C * Real.sqrt U * Real.sqrt V) := by ring
      _ = _ := by rw [Real.sq_sqrt hn.le]
  rw [heq] at h
  exact le_of_mul_le_mul_left h hn


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Phases
section
/-! Unit character factors can be absorbed into the ideal frequency. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

theorem phase_nat_mul (theta : ℝ) (n : ℕ) :
    phase (theta * n) = phase theta ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exists_phase_of_norm_one (z : ℂ) (h : ‖z‖ = 1) :
    ∃ theta : ℝ, phase theta = z := by
  refine ⟨z.arg / (2 * Real.pi), ?_⟩
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (mul_pos two_pos Real.pi_pos)
  have he : (2 : ℝ) * Real.pi * (z.arg / (2 * Real.pi)) = z.arg :=
    mul_div_cancel₀ _ hpi
  unfold phase
  have hc : (2 : ℂ) * (Real.pi : ℂ) * ((z.arg / (2 * Real.pi) : ℝ) : ℂ) = (z.arg : ℂ) := by
    exact_mod_cast he
  rw [hc]
  simpa only [h, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem character_nsmul_phase {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (d : G) :
    ∃ theta : ℝ, ∀ n : ℕ, ψ (n • d) = phase (theta * n) := by
  obtain ⟨theta, ht⟩ := exists_phase_of_norm_one (ψ d) (ψ.norm_apply d)
  refine ⟨theta, ?_⟩
  intro n
  rw [AddChar.map_nsmul_eq_pow, ← ht, phase_nat_mul]

theorem imaginaryPower_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (zeta : ℝ) :
    imaginaryPower (a * b) zeta = imaginaryPower a zeta * imaginaryPower b zeta := by
  unfold imaginaryPower
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (ne_of_gt ha))
    (by exact_mod_cast (ne_of_gt hb)), ← Complex.exp_add]
  congr 1
  push_cast
  ring


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.CyclicAction
section
/-! A finite permutation generates a cyclic residue-translation action. -/

noncomputable section

namespace Erdos821.P3Clean

variable {V : Type*}

abbrev TranslationCycle (e : Equiv.Perm V) := Additive (Subgroup.zpowers e)

instance translationCycleAddCommGroup (e : Equiv.Perm V) : AddCommGroup (TranslationCycle e) := by
  letI : CommGroup (Subgroup.zpowers e) := IsCyclic.commGroup
  infer_instance

def cycleAct (e : Equiv.Perm V) (r : TranslationCycle e) : V ≃ V := r.toMul.val

def cycleStep (e : Equiv.Perm V) : TranslationCycle e :=
  Additive.ofMul ⟨e, Subgroup.mem_zpowers e⟩

theorem cycleAct_add (e : Equiv.Perm V) (r d : TranslationCycle e) (v : V) :
    cycleAct e (r + d) v = cycleAct e d (cycleAct e r v) := by
  have h : r + d = d + r := add_comm _ _
  rw [h]
  rfl

theorem cycleAct_step_nsmul (e : Equiv.Perm V) (n : ℕ) :
    cycleAct e (n • cycleStep e) = e ^ n := by
  change ((Additive.toMul (n • cycleStep e)).val : Equiv.Perm V) = e ^ n
  simp [cycleStep, toMul_nsmul, Subgroup.coe_pow]

theorem cycleAct_step_zsmul (e : Equiv.Perm V) (n : ℤ) :
    cycleAct e (n • cycleStep e) = e ^ n := by
  change ((Additive.toMul (n • cycleStep e)).val : Equiv.Perm V) = e ^ n
  simp [cycleStep, toMul_zsmul, Subgroup.coe_zpow]

theorem weight_perm_zpow (e : Equiv.Perm V) (weight : V → ℝ)
    (h : ∀ v, weight (e v) = weight v) (n : ℤ) (v : V) : weight ((e ^ n) v) = weight v := by
  have hp (n : ℕ) (v : V) : weight ((e ^ n) v) = weight v := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ']
      exact (h _).trans hn
  have hi (v : V) : weight (e.symm v) = weight v := by
    simpa only [Equiv.apply_symm_apply] using (h (e.symm v)).symm
  have hpi (n : ℕ) (v : V) : weight ((e.symm ^ n) v) = weight v := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ']
      exact (hi _).trans hn
  cases n with
  | ofNat n => change weight ((e ^ n) v) = weight v; exact hp n v
  | negSucc n => simpa only [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def] using hpi (n + 1) v

theorem cycleAct_preserves_weight (e : Equiv.Perm V) (weight : V → ℝ)
    (h : ∀ v, weight (e v) = weight v) (r : TranslationCycle e) (v : V) :
    weight (cycleAct e r v) = weight v := by
  obtain ⟨n, hn⟩ := r.toMul.property
  change weight (r.toMul.val v) = weight v
  rw [← hn]
  exact weight_perm_zpow e weight h n v


end Erdos821.P3Clean

end
end

-- Source module Erdos821.P3Clean.Truncation
section
/-! The cutoff leaves a finite memory state space, without choosing ordered representatives. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor transferModeAccept memoryEdgeKernel

instance finite_bounded_multiset {α : Type*} [Finite α] (B : ℕ) :
    Finite {z : Multiset α // z.card ≤ B} := by
  let encode (z : {z : Multiset α // z.card ≤ B}) :
      (j : Fin (B + 1)) × Sym α j.val :=
    ⟨⟨z.val.card, Nat.lt_succ_of_le z.property⟩, ⟨z.val, rfl⟩⟩
  apply Finite.of_injective encode
  intro z w h
  apply Subtype.ext
  exact congrArg (fun c : (j : Fin (B + 1)) × Sym α j.val => c.2.val) h

instance finite_truncated_memory (P : PrimeGroups) (M B : ℕ) :
    Finite {s : P.MemoryState M // P.memorySize s ≤ B} := by
  let encode (s : {s : P.MemoryState M // P.memorySize s ≤ B}) :
      P.SmallResidues × P.Labels M × ((g : P.BigGroup) → {z : P.Memory g.val // z.card ≤ B}) :=
    (s.val.1, s.val.2.1, fun g => ⟨s.val.2.2 g, by
      apply le_trans _ s.property
      exact Finset.single_le_sum (fun h _ => Nat.zero_le ((s.val.2.2 h).card)) (Finset.mem_univ g)⟩)
  apply Finite.of_injective encode
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun c => c.1) h
  · apply Prod.ext
    · exact congrArg (fun c => c.2.1) h
    · funext g
      exact congrArg (fun c => (c.2.2 g).val) h


end Erdos821.P3Clean

end
end
