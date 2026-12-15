module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU053
public import XUCommon

@[expose] public section

-- Source module Erdos821.P3Edge.RowBound
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Per-pattern supremum of coefficient norms. -/
def patternSup (A : Model F P J m) (v : Fin A.patternCount) : ℝ :=
  sSup (Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
    ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))

lemma patternSup_nonneg (A : Model F P J m) (v : Fin A.patternCount) :
    0 ≤ patternSup A v := by
  classical
  unfold patternSup
  rcases Set.eq_empty_or_nonempty (Set.range (fun z : P.BigLabels (J + F.ell) ×
      P.BigLabels (J + F.ell) × P.BigAux J =>
      ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) with h | h
  · rw [h]
    simp [csSup_empty]
  · obtain ⟨y, hy⟩ := h
    obtain ⟨z, rfl⟩ := Set.mem_range.mp hy
    exact le_trans (norm_nonneg _) (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self z))

lemma sum_patternSup_eq (A : Model F P J m) :
    ∑ v : Fin A.patternCount, patternSup A v = A.patternMass := rfl

lemma patternMass_nonneg (A : Model F P J m) : 0 ≤ A.patternMass := by
  rw [← sum_patternSup_eq]
  exact Finset.sum_nonneg (fun v _ => patternSup_nonneg A v)

lemma coeff_le_patternSup (A : Model F P J m) (v : Fin A.patternCount)
    (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
    ‖(A.pattern v).coefficient a b u‖ ≤ patternSup A v := by
  classical
  unfold patternSup
  exact le_csSup (Set.finite_range _).bddAbove
    (Set.mem_range_self (⟨a, b, u⟩ : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J))

lemma edgeChoiceCoefficient_norm_le_patternSup (A : Model F P J m) (n : ℕ) (rho theta : ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    ‖edgeChoiceCoefficient A n rho theta i s t c‖ ≤
      patternSup A c.2.2.1 * |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1
        (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2| := by
  classical
  unfold edgeChoiceCoefficient
  simp only []
  have hphase : ‖phase (theta * ((edgeDelta A (A.pattern c.2.2.1) (edgeForward i)
      (permuteActive c.1 s).2.1 c.2.2.2.1 : ℤ) : ℝ))‖ = 1 :=
    norm_phase _
  have hcoeff : ∀ (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J),
      ‖(A.pattern c.2.2.1).coefficient a b u * imaginaryPower
        ((A.pattern c.2.2.1).D (permuteActive c.1 s).2.1 c.2.2.2.1) A.zeta‖ ≤
        patternSup A c.2.2.1 := by
    intro a b u
    calc ‖(A.pattern c.2.2.1).coefficient a b u * imaginaryPower _ _‖
        = ‖(A.pattern c.2.2.1).coefficient a b u‖ * 1 := by
          rw [norm_mul, norm_imaginaryPower, mul_one]
      _ ≤ patternSup A c.2.2.1 := by
          rw [mul_one]
          exact coeff_le_patternSup A c.2.2.1 a b u
  by_cases hf : edgeForward i = true
  · simp only [hf, ite_true] at ⊢
    rw [hf] at hphase
    have hz := hcoeff (P.restrictBig (permuteActive c.1 s).2.1)
      (P.restrictBig (permuteActive c.2.1 t).2.1) (fun g => c.2.2.2.1 g.val)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase, mul_one,
      mul_comm (patternSup A c.2.2.1) _]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  · rw [if_neg hf] at ⊢
    have hz := hcoeff (P.restrictBig (permuteActive c.2.1 t).2.1)
      (P.restrictBig (permuteActive c.1 s).2.1) (fun g => c.2.2.2.1 g.val)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      hphase, mul_one, mul_comm (patternSup A c.2.2.1) _]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

/-- Source dampings ≤ 1 for physical states. -/
lemma source_damp_le_one (F : FixedData) (r : MemoryParameters F)
    (J : ℕ) (y : P.SmallResidues) (a : P.Labels (J + F.ell))
    (hphys : P.smallPhysical y a) (Zs : ℕ) :
    smallDamping F J y * r.rho ^ Zs ≤ 1 := by
  have h1 : smallDamping F J y ≤ 1 := smallDamping_le_one y a hphys
  have h2 : r.rho ^ Zs ≤ 1 := pow_le_one₀ r.rho_pos.le r.rho_lt.le
  have hnn2 : 0 ≤ r.rho ^ Zs := pow_nonneg r.rho_pos.le _
  calc smallDamping F J y * r.rho ^ Zs ≤ 1 * 1 :=
        mul_le_mul h1 h2 hnn2 zero_le_one
    _ = 1 := mul_one 1

/-- Sum-product interchange over a finite dependent Pi type. -/
lemma sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ g, Fintype (α g)] [∀ g, DecidableEq (α g)]
    (h : (g : ι) → α g → ℝ) :
    (∑ x : (g : ι) → α g, ∏ g : ι, h g (x g)) = ∏ g : ι, ∑ x_g : α g, h g x_g := by
  classical
  have h1 := Finset.prod_univ_sum (fun g : ι => (Finset.univ : Finset (α g)))
    (fun g : ι => fun x_g : α g => h g x_g)
  rw [Fintype.piFinset_univ] at h1
  exact h1.symm

/-- Product over all groups splits into big groups and small groups. -/
lemma prod_group_split (H : P.Group → ℝ) :
    (∏ g : P.Group, H g) = (∏ g : P.BigGroup, H g.val) * (∏ g : P.SmallGroup, H g.val) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun g : P.Group => P.big g = true)]
  congr 1
  · symm
    apply Finset.prod_bij (fun (g : P.BigGroup) _ => g.val)
    · intro g _
      simp [g.property]
    · intro g₁ _ g₂ _ h
      exact Subtype.ext h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
    · intro g _
      rfl
  · symm
    apply Finset.prod_bij (fun (g : P.SmallGroup) _ => g.val)
    · intro g _
      simp [g.property]
    · intro g₁ _ g₂ _ h
      exact Subtype.ext h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hg
      exact ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
    · intro g _
      rfl

/-- Sum over `b : P.Labels (J + F.ell)` of a product over big and small groups factorizes. -/
lemma sum_labels_split
    (F_big : (g : P.BigGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ)
    (F_small : (g : P.SmallGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ) :
    (∑ b : P.Labels (J + F.ell),
      (∏ g : P.BigGroup, F_big g (b g.val)) * (∏ g : P.SmallGroup, F_small g (b g.val))) =
    (∏ g : P.BigGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_big g b_g) *
    (∏ g : P.SmallGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g) := by
  classical
  let F_all : (g : P.Group) → (Fin (J + F.ell) → P.Prime g) → ℝ :=
    fun g b_g => if h : P.big g = true then F_big ⟨g, h⟩ b_g
      else F_small ⟨g, Bool.eq_false_iff.mpr h⟩ b_g
  have hbig : ∀ (g : P.BigGroup) (b_g : Fin (J + F.ell) → P.Prime g.val),
      F_all g.val b_g = F_big g b_g := by
    intro g b_g
    dsimp [F_all]
    rw [dif_pos g.property]
  have hsmall : ∀ (g : P.SmallGroup) (b_g : Fin (J + F.ell) → P.Prime g.val),
      F_all g.val b_g = F_small g b_g := by
    intro g b_g
    dsimp [F_all]
    have hnot : ¬ P.big g.val = true := by rw [g.property]; decide
    rw [dif_neg hnot]
  have hterm : ∀ b : P.Labels (J + F.ell),
      (∏ g : P.BigGroup, F_big g (b g.val)) * (∏ g : P.SmallGroup, F_small g (b g.val)) =
      ∏ g : P.Group, F_all g (b g) := by
    intro b
    rw [prod_group_split (fun g => F_all g (b g))]
    congr 1
    · apply Finset.prod_congr rfl (fun g _ => (hbig g (b g.val)).symm)
    · apply Finset.prod_congr rfl (fun g _ => (hsmall g (b g.val)).symm)
  simp_rw [hterm]
  rw [sum_pi_prod F_all, prod_group_split (fun g => ∑ b_g, F_all g b_g)]
  congr 1
  · apply Finset.prod_congr rfl
    intro g _
    exact Finset.sum_congr rfl (fun b_g _ => hbig g b_g)
  · apply Finset.prod_congr rfl
    intro g _
    exact Finset.sum_congr rfl (fun b_g _ => hsmall g b_g)

/-- `rawEdgeWeight` is nonnegative when `V > 0` and `tiltedMu ≥ 0`. -/
lemma rawEdgeWeight_nonneg (r : MemoryParameters F) (n : ℕ)
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p) :
    0 ≤ rawEdgeWeight A n r.rho ν u ss tt tr := by
  unfold rawEdgeWeight
  have haux : 0 ≤ ν.auxMass u := by
    unfold Pattern.auxMass
    exact Finset.prod_nonneg (fun g _ =>
      Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hV g) (u g j)).le))
  have hfresh : 0 ≤ freshBigFactor F n ν tr.2.1 tt.2.1 := by
    unfold freshBigFactor
    apply Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun idx _ => ?_))
    split_ifs
    · exact zero_le_one
    · exact htilted g _
  have hVbig : 0 ≤ ∏ g : P.BigGroup, (P.V g.val) ^ (-((tr.2.1 g).card : ℤ)) :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
  have hVsmall : 0 ≤ smallTargetFactor (P := P) F :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
  have hd1 : 0 ≤ smallDamping F J ss.1 := Real.rpow_nonneg F.q_pos.le _
  have hd2 : 0 ≤ smallDamping F J tt.1 := Real.rpow_nonneg F.q_pos.le _
  have hrho : 0 ≤ r.rho ^ ((∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card) +
      (∑ g : P.BigGroup, (zeroMemoryIndices (tt.2.2 g)).card)) :=
    pow_nonneg r.rho_pos.le _
  positivity

/-- Pointwise factorization and upper bound of `|rawEdgeWeight| * memoryWeight` on a valid raw edge. -/
lemma rawEdgeWeight_mul_weight_le (r : MemoryParameters F) (n : ℕ)
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (hvalid : rawEdgeValid A ν forward u ss tt tr) :
    |rawEdgeWeight A n r.rho ν u ss tt tr| * P.memoryWeight r.v tt ≤
      ν.auxMass u * P.memoryWeight r.v ss *
        ((∏ g : P.BigGroup,
          if bigGroupValid ν (edgeDelta A ν forward ss.2.1 u) g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) then
            bigGroupWeight F r n ν (edgeDelta A ν forward ss.2.1 u) g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val)
          else 0) *
        (∏ g : P.SmallGroup,
          if tt.2.1 g.val ∈ smallPrefixFibre J F.ell
              (translateSmallResidues (edgeDelta A ν forward ss.2.1 u) ss.1 g)
              (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (translateSmallResidues (edgeDelta A ν forward ss.2.1 u) ss.1 g)
          else 0)) := by
  classical
  set delta := edgeDelta A ν forward ss.2.1 u
  have hbg : ∀ g : P.BigGroup,
      bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) := by
    intro g
    obtain ⟨hphys_s, hphys_t, hcomp, hban, hsmall_eq, hg⟩ := hvalid
    obtain ⟨hB, hA, hinj, hprom, hmem⟩ := hg g
    refine ⟨fun idx hidx => (hB idx hidx).1, hA, ?_, ?_⟩
    · intro j hj
      exact (hcomp g.val (ν.slot j) ⟨j, rfl, hj⟩).symm
    · intro idx
      exact ⟨(hprom idx).1, (hprom idx).2.1⟩
  have hsg : ∀ g : P.SmallGroup,
      tt.2.1 g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues delta ss.1 g)
        (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) := by
    intro g
    obtain ⟨hphys_s, hphys_t, hcomp, hban, hsmall_eq, hg⟩ := hvalid
    simp only [smallPrefixFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(hphys_t g).1, ?_, ?_⟩
    · intro idx
      have h0 := (hphys_t g).2 idx
      rwa [hsmall_eq] at h0
    · intro j
      have hch : j ∉ ν.changed g.val := by
        rw [ν.small g.val g.property]
        exact Finset.notMem_empty j
      exact (hcomp g.val (ν.slot j) ⟨j, rfl, hch⟩).symm
  set B_prod := ∏ g : P.BigGroup,
    if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) then
      bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val)
    else 0
  set S_prod := ∏ g : P.SmallGroup,
    if tt.2.1 g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues delta ss.1 g)
        (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
      smallGroupWeight F J g (translateSmallResidues delta ss.1 g)
    else 0
  have hbig_prod : B_prod =
      freshBigFactor F n ν tr.2.1 tt.2.1 *
        (∏ g : P.BigGroup, (P.V g.val) ^ (-((tr.2.1 g).card : ℤ))) *
        r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (tt.2.2 g)).card) *
        (∏ g : P.BigGroup, (r.v ^ (tr.1 g).card / r.v ^ (tr.2.1 g).card)) := by
    have h1 : B_prod =
        ∏ g : P.BigGroup,
          bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
            (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) := by
      apply Finset.prod_congr rfl
      intro g _
      rw [if_pos (hbg g)]
    rw [h1]
    unfold bigGroupWeight freshBigFactor
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Finset.prod_pow_eq_pow_sum]
    congr 1
    congr 1
    apply Finset.prod_congr rfl
    intro g _
    have hmem : tt.2.2 g = translateMemory delta
        (deleteMemoryIndices (ss.2.2 g) (retrievedIndices tr g) +
          storedMemory (ss.2.1 g.val) (tr.1 g)) :=
      (hvalid.2.2.2.2.2 g).2.2.2.2
    rw [hmem]
    rfl
  have hsmall_prod : S_prod =
      smallTargetFactor (P := P) F * smallDamping F J tt.1 := by
    have h1 : S_prod = ∏ g : P.SmallGroup, smallGroupWeight F J g (tt.1 g) := by
      apply Finset.prod_congr rfl
      intro g _
      rw [if_pos (hsg g), hvalid.2.2.2.2.1]
    rw [h1, prod_smallGroupWeight_eq]
  have hw_eq : P.memoryWeight r.v tt =
      P.memoryWeight r.v ss * ∏ g : P.BigGroup, (r.v ^ (tr.1 g).card / r.v ^ (tr.2.1 g).card) := by
    unfold PrimeGroups.memoryWeight PrimeGroups.memorySize
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    have hcard := rawEdgeValid_memory_card A ν forward u ss tt tr hvalid g
    have hinj : Function.Injective (tr.2.2 g) := (hvalid.2.2.2.2.2 g).2.2.1
    have hle : (tr.2.1 g).card ≤ (ss.2.2 g).card := by
      have hc := Fintype.card_le_of_injective (tr.2.2 g) hinj
      simpa using hc
    have hvne : r.v ≠ 0 := ne_of_gt (lt_trans zero_lt_one r.v_gt)
    rw [hcard, pow_add]
    have hsub : r.v ^ ((ss.2.2 g).card - (tr.2.1 g).card) =
        r.v ^ (ss.2.2 g).card / r.v ^ (tr.2.1 g).card := by
      rw [eq_div_iff (pow_ne_zero _ hvne), ← pow_add, Nat.sub_add_cancel hle]
    rw [hsub]
    ring
  have hB_nn : 0 ≤ B_prod := by
    apply Finset.prod_nonneg (fun g _ => ?_)
    rw [if_pos (hbg g)]
    exact bigGroupWeight_nonneg F r n ν delta g (hV g.val) (htilted g) _ _ _ _ _ _
  have hS_nn : 0 ≤ S_prod := by
    apply Finset.prod_nonneg (fun g _ => ?_)
    rw [if_pos (hsg g)]
    exact smallGroupWeight_nonneg F J g (hV g.val) _
  have haux_nn : 0 ≤ ν.auxMass u := by
    unfold Pattern.auxMass
    exact Finset.prod_nonneg (fun g _ =>
      Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hV g) (u g j)).le))
  have hdamp := source_damp_le_one F r J ss.1 ss.2.1 hvalid.1
    (∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card)
  have hlhs_eq : |rawEdgeWeight A n r.rho ν u ss tt tr| * P.memoryWeight r.v tt =
      (ν.auxMass u * P.memoryWeight r.v ss * (B_prod * S_prod)) *
        (smallDamping F J ss.1 *
          r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card)) := by
    rw [abs_of_nonneg (rawEdgeWeight_nonneg r n A ν u ss tt tr hV htilted), hw_eq,
      hbig_prod, hsmall_prod]
    unfold rawEdgeWeight
    rw [pow_add]
    ring
  rw [hlhs_eq]
  calc (ν.auxMass u * P.memoryWeight r.v ss * (B_prod * S_prod)) *
        (smallDamping F J ss.1 *
          r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card))
      ≤ (ν.auxMass u * P.memoryWeight r.v ss * (B_prod * S_prod)) * 1 := by
        apply mul_le_mul_of_nonneg_left hdamp
        exact mul_nonneg (mul_nonneg haux_nn (memoryWeight_nonneg r ss)) (mul_nonneg hB_nn hS_nn)
    _ = ν.auxMass u * P.memoryWeight r.v ss * (B_prod * S_prod) := mul_one _

/-- Inner sum over target labels `b_g` for a single big group. -/
def bigChoiceLabelSum (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (ss : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin (ss.2.2 g).card) : ℝ :=
  ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
    if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g) B_g A_g f_g b_g then
      bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g) B_g A_g f_g b_g
    else 0

/-- Sum over retrieval maps `f_g` and target labels `b_g` for a single big group. -/
def bigChoiceMapSum (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (ss : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (B_g A_g : Finset (Fin (J + F.ell))) : ℝ :=
  ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin (ss.2.2 g).card,
    bigChoiceLabelSum F r n ν delta ss g B_g A_g f_g

/-- Sum over retrieved sets `A_g`, retrieval maps `f_g`, and target labels `b_g` for a single big group. -/
def bigChoiceRetrSum (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (ss : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (B_g : Finset (Fin (J + F.ell))) : ℝ :=
  ∑ A_g : Finset (Fin (J + F.ell)),
    bigChoiceMapSum F r n ν delta ss g B_g A_g

lemma prod_le_const_pow {α : Type*} [Fintype α] (f : α → ℝ) (C : ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hfC : ∀ a, f a ≤ C) :
    ∏ a : α, f a ≤ C ^ Fintype.card α := by
  classical
  rw [← Finset.card_univ]
  have h : ∀ s : Finset α, ∏ a ∈ s, f a ≤ C ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hfC a) ih (Finset.prod_nonneg (fun x _ => hf0 x))
        (le_trans (hf0 a) (hfC a))
  exact h Finset.univ

/-- Sum over `(tr, b)` of the factorized group products is bounded by
`Cbig ^ card BigGroup * Csmall ^ card SmallGroup`. -/
lemma sum_transfer_labels_le (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (Cprom Csmall0 : ℝ) (hCsmall0_pos : 0 < Csmall0)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (ν : Pattern P J F.ell m) (delta : ℤ) (ss : P.MemoryState (J + F.ell)) :
    (∑ tr : TransferChoice ss,
      ∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup,
          if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
            bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
          else 0) *
        (∏ g : P.SmallGroup,
          if b g.val ∈ smallPrefixFibre J F.ell
              (translateSmallResidues delta ss.1 g)
              (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (translateSmallResidues delta ss.1 g)
          else 0)) ≤
      (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup := by
  classical
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let F_small : (g : P.SmallGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ :=
    fun g b_g =>
      if b_g ∈ smallPrefixFibre J F.ell
          (translateSmallResidues delta ss.1 g)
          (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (translateSmallResidues delta ss.1 g)
      else 0
  let F_big : TransferChoice ss → (g : P.BigGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ :=
    fun tr g b_g =>
      if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) b_g then
        bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) b_g
      else 0
  have hinner : (∑ tr : TransferChoice ss,
      ∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup, F_big tr g (b g.val)) *
        (∏ g : P.SmallGroup, F_small g (b g.val))) =
      (∑ tr : TransferChoice ss,
        ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (tr.1 g) (tr.2.1 g) (tr.2.2 g)) *
      (∏ g : P.SmallGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun tr _ => sum_labels_split (F_big tr) F_small)
  have hgoal_eq : (∑ tr : TransferChoice ss,
      ∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup,
          if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
            bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
          else 0) *
        (∏ g : P.SmallGroup,
          if b g.val ∈ smallPrefixFibre J F.ell
              (translateSmallResidues delta ss.1 g)
              (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (translateSmallResidues delta ss.1 g)
          else 0)) =
      (∑ tr : TransferChoice ss,
        ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (tr.1 g) (tr.2.1 g) (tr.2.2 g)) *
      (∏ g : P.SmallGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g) := hinner
  rw [hgoal_eq]
  have htr_eq : (∑ tr : TransferChoice ss,
      ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (tr.1 g) (tr.2.1 g) (tr.2.2 g)) =
      ∏ g : P.BigGroup, ∑ B_g : Finset (Fin (J + F.ell)),
        bigChoiceRetrSum F r n ν delta ss g B_g := by
    unfold TransferChoice
    rw [Fintype.sum_prod_type]
    have hstep1 : ∀ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        (∑ p : (A : (g : P.BigGroup) → Finset (Fin (J + F.ell))) ×
            ((g : P.BigGroup) → (i : {i : Fin (J + F.ell) // i ∈ A g}) → Fin (ss.2.2 g).card),
          ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (B g) (p.1 g) (p.2 g)) =
        ∏ g : P.BigGroup, bigChoiceRetrSum F r n ν delta ss g (B g) := by
      intro B
      rw [Fintype.sum_sigma]
      have hstep_f : (∑ a : P.BigGroup → Finset (Fin (J + F.ell)),
          ∑ f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ a g} → Fin (ss.2.2 g).card,
            ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (B g) (a g) (f g)) =
          ∑ a : P.BigGroup → Finset (Fin (J + F.ell)),
            ∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta ss g (B g) (a g) :=
        Finset.sum_congr rfl (fun a _ =>
          sum_pi_prod (fun g f_g => bigChoiceLabelSum F r n ν delta ss g (B g) (a g) f_g))
      rw [hstep_f]
      exact sum_pi_prod (fun g A_g => bigChoiceMapSum F r n ν delta ss g (B g) A_g)
    have hstep2 : (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∑ p : (A : (g : P.BigGroup) → Finset (Fin (J + F.ell))) ×
            ((g : P.BigGroup) → (i : {i : Fin (J + F.ell) // i ∈ A g}) → Fin (ss.2.2 g).card),
          ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (B g) (p.1 g) (p.2 g)) =
        ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∏ g : P.BigGroup, bigChoiceRetrSum F r n ν delta ss g (B g) :=
      Finset.sum_congr rfl (fun B _ => hstep1 B)
    rw [hstep2]
    exact sum_pi_prod (fun g B_g => bigChoiceRetrSum F r n ν delta ss g B_g)
  rw [htr_eq]
  have hbig_prod_le : (∏ g : P.BigGroup,
      ∑ B_g : Finset (Fin (J + F.ell)), bigChoiceRetrSum F r n ν delta ss g B_g) ≤
      (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup := by
    apply prod_le_const_pow
    · intro g
      unfold bigChoiceRetrSum bigChoiceMapSum bigChoiceLabelSum
      refine Finset.sum_nonneg (fun B_g _ => Finset.sum_nonneg (fun A_g _ =>
        Finset.sum_nonneg (fun f_g _ => Finset.sum_nonneg (fun b_g _ => ?_))))
      split_ifs
      · exact bigGroupWeight_nonneg F r n ν delta g (hVpos g.val) (htilted_nn g) _ _ _ _ _ _
      · exact le_refl 0
    · intro g
      unfold bigChoiceRetrSum bigChoiceMapSum bigChoiceLabelSum
      exact bigGroup_sum_le F r n Cprom hCprom ν delta g (hVlo g.val)
        (htilted_nn g) (htilted_sum g) (ss.2.1 g.val) (ss.2.2 g)
  have hsmall_prod_le : (∏ g : P.SmallGroup,
      ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g) ≤
      (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup := by
    apply prod_le_const_pow
    · intro g
      refine Finset.sum_nonneg (fun b_g _ => ?_)
      dsimp [F_small]
      split_ifs
      · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
      · exact le_refl 0
    · intro g
      exact smallPrefixFibre_sum_le F J m Csmall0 hCsmall0_pos hCsmall0 g (hVlo g.val) _ _
  apply mul_le_mul hbig_prod_le hsmall_prod_le
  · refine Finset.prod_nonneg (fun g _ => Finset.sum_nonneg (fun b_g _ => ?_))
    dsimp [F_small]
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
    · exact le_refl 0
  · exact pow_nonneg (bigGroupConst_pos F r m Cprom).le _

/-- For a fixed choice `c : EdgeChoice A s`, summing over `t ∈ S` is bounded by the
sum over target labels `b : P.Labels (J + F.ell)`. -/
lemma sum_target_for_choice_le (r : MemoryParameters F) (n : ℕ) (theta : ℝ) (i : Fin n)
    (A : Model F P J m) (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (S : Finset (P.MemoryState (J + F.ell)))
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p) :
    (∑ t ∈ S,
      if edgeChoiceValid A .all i s t c then
        ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t
      else 0) ≤
    patternSup A c.2.2.1 * (A.pattern c.2.2.1).auxMass c.2.2.2.1 * P.memoryWeight r.v s *
      (∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup,
          if bigGroupValid (A.pattern c.2.2.1)
              (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
              g ((permuteActive c.1 s).2.1 g.val) (s.2.2 g)
              (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val) then
            bigGroupWeight F r n (A.pattern c.2.2.1)
              (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
              g ((permuteActive c.1 s).2.1 g.val) (s.2.2 g)
              (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val)
          else 0) *
        (∏ g : P.SmallGroup,
          if b g.val ∈ smallPrefixFibre J F.ell
              (translateSmallResidues
                (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
                s.1 g)
              (fun j => (permuteActive c.1 s).2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (translateSmallResidues
              (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
              s.1 g)
          else 0)) := by
  classical
  set ss := permuteActive c.1 s
  set ν := A.pattern c.2.2.1
  set u := c.2.2.2.1
  set tr := c.2.2.2.2
  set delta := edgeDelta A ν (edgeForward i) ss.2.1 u
  let Term : P.Labels (J + F.ell) → ℝ := fun b =>
    (∏ g : P.BigGroup,
      if bigGroupValid ν delta g (ss.2.1 g.val) (s.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
        bigGroupWeight F r n ν delta g (ss.2.1 g.val) (s.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
      else 0) *
    (∏ g : P.SmallGroup,
      if b g.val ∈ smallPrefixFibre J F.ell
          (translateSmallResidues delta s.1 g)
          (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (translateSmallResidues delta s.1 g)
      else 0)
  have hTerm_nn : ∀ b : P.Labels (J + F.ell), 0 ≤ Term b := by
    intro b
    apply mul_nonneg
    · apply Finset.prod_nonneg (fun g _ => ?_)
      split_ifs
      · exact bigGroupWeight_nonneg F r n ν delta g (hV g.val) (htilted g) _ _ _ _ _ _
      · exact le_refl 0
    · apply Finset.prod_nonneg (fun g _ => ?_)
      split_ifs
      · exact smallGroupWeight_nonneg F J g (hV g.val) _
      · exact le_refl 0
  have hpt : ∀ t ∈ S.filter (fun t => edgeChoiceValid A .all i s t c),
      ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t ≤
        patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s * Term (P.act c.2.1 t.2.1) := by
    intro t ht
    have hval : edgeChoiceValid A .all i s t c := (Finset.mem_filter.mp ht).2
    have hcoeff := edgeChoiceCoefficient_norm_le_patternSup A n r.rho theta i s t c
    have hraw := rawEdgeWeight_mul_weight_le r n A ν (edgeForward i) u ss (permuteActive c.2.1 t)
      tr hV htilted hval.1
    have hwt_t : P.memoryWeight r.v (permuteActive c.2.1 t) = P.memoryWeight r.v t := rfl
    have hwt_s : P.memoryWeight r.v ss = P.memoryWeight r.v s := rfl
    rw [hwt_t, hwt_s] at hraw
    calc ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t
        ≤ (patternSup A c.2.2.1 *
            |rawEdgeWeight A n r.rho ν u ss (permuteActive c.2.1 t) tr|) *
            P.memoryWeight r.v t :=
          mul_le_mul_of_nonneg_right hcoeff (memoryWeight_nonneg r t)
      _ = patternSup A c.2.2.1 *
          (|rawEdgeWeight A n r.rho ν u ss (permuteActive c.2.1 t) tr| *
            P.memoryWeight r.v t) := by ring
      _ ≤ patternSup A c.2.2.1 *
          (ν.auxMass u * P.memoryWeight r.v s * Term (P.act c.2.1 t.2.1)) :=
          mul_le_mul_of_nonneg_left hraw (patternSup_nonneg A c.2.2.1)
      _ = patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
          Term (P.act c.2.1 t.2.1) := by ring
  have hinj : Set.InjOn (fun t : P.MemoryState (J + F.ell) => P.act c.2.1 t.2.1)
      (S.filter (fun t => edgeChoiceValid A .all i s t c)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hv₁ : edgeChoiceValid A .all i s t₁ c := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    have hv₂ : edgeChoiceValid A .all i s t₂ c := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    have h1 : t₁.1 = t₂.1 := (valid_target_small A i s t₁ c hv₁).trans
      (valid_target_small A i s t₂ c hv₂).symm
    have h2 : t₁.2.1 = t₂.2.1 := by
      funext g j
      have hj := congrArg (fun b : P.Labels (J + F.ell) => b g ((c.2.1 g).symm j)) heq
      simpa [PrimeGroups.act] using hj
    have h3 : t₁.2.2 = t₂.2.2 := by
      funext g
      exact (valid_target_mem A i s t₁ c hv₁ g).trans (valid_target_mem A i s t₂ c hv₂ g).symm
    cases t₁ with
    | mk y₁ p₁ =>
      cases p₁ with
      | mk a₁ m₁ =>
        cases t₂ with
        | mk y₂ p₂ =>
          cases p₂ with
          | mk a₂ m₂ =>
            dsimp at h1 h2 h3
            subst h1 h2 h3
            rfl
  have hsum_img : (∑ t ∈ S.filter (fun t => edgeChoiceValid A .all i s t c),
      Term (P.act c.2.1 t.2.1)) ≤ ∑ b : P.Labels (J + F.ell), Term b := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_univ_sum_of_nonneg hTerm_nn
  have hC_nn : 0 ≤ patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s := by
    apply mul_nonneg
    · apply mul_nonneg (patternSup_nonneg A c.2.2.1)
      unfold Pattern.auxMass
      exact Finset.prod_nonneg (fun g _ =>
        Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hV g) (u g j)).le))
    · exact memoryWeight_nonneg r s
  calc (∑ t ∈ S,
        if edgeChoiceValid A .all i s t c then
          ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t
        else 0)
      = ∑ t ∈ S.filter (fun t => edgeChoiceValid A .all i s t c),
          ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t := by
        rw [← Finset.sum_filter]
    _ ≤ ∑ t ∈ S.filter (fun t => edgeChoiceValid A .all i s t c),
          patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
            Term (P.act c.2.1 t.2.1) :=
        Finset.sum_le_sum hpt
    _ = patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
          ∑ t ∈ S.filter (fun t => edgeChoiceValid A .all i s t c),
            Term (P.act c.2.1 t.2.1) := by
        rw [← Finset.mul_sum]
    _ ≤ patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
          ∑ b : P.Labels (J + F.ell), Term b :=
        mul_le_mul_of_nonneg_left hsum_img hC_nn

/-- Row bound: absolute row tsum dominated by `L^Ca` times weight. -/
theorem row_tsum_le (F : FixedData) (r : MemoryParameters F) (m : ℕ) (C₁ : ℝ) :
    ∃ Ca : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x : ℝ, x ≥ x₀ → ∀ P : PrimeGroups,
      P.Admissible F x → ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      ∀ (theta : ℝ) (i : Fin (N x)) (s : P.MemoryState (J + F.ell)),
        ∑' t, ‖((absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
          P.memoryWeight r.v t ≤
          (L x) ^ Ca * P.memoryWeight r.v s := by
  classical
  obtain ⟨Cprom, hCprom_pos, hCprom⟩ :=
    promo_allmaps_bound r.rho r.rho_pos r.rho_lt (F.ell + m)
  obtain ⟨Csmall0, hCsmall0_pos, hCsmall0⟩ :=
    small_count_damp F.q F.q_pos F.q_lt F.ell
  let Cbig := bigGroupConst F r m Cprom
  have hCbig_ge : 1 ≤ Cbig := bigGroupConst_ge_one F r m Cprom
  have hCbig_pos : 0 < Cbig := bigGroupConst_pos F r m Cprom
  let Csmall := max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)
  have hCsmall_ge : 1 ≤ Csmall := le_max_left _ _
  have hCsmall_pos : 0 < Csmall := lt_of_lt_of_le zero_lt_one hCsmall_ge
  let Kbig : ℝ := F.C₀ * Real.log Cbig
  let Ksmall : ℝ := F.C₀ * Real.log Csmall
  have hKbig_nn : 0 ≤ Kbig := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCbig_ge)
  have hKsmall_nn : 0 ≤ Ksmall := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCsmall_ge)
  refine ⟨C₁ + Kbig + Ksmall, fun J => ?_⟩
  let xfact : ℝ := 10 * ((taylorTerms F).factorial : ℝ)
  refine ⟨max 3 (Real.exp xfact), fun x hx P hP A hA theta i s => ?_⟩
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
  have hwpos : 0 < P.memoryWeight r.v s := memoryWeight_pos r s
  have hfin : Set.Finite {t : P.MemoryState (J + F.ell) |
      absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t ≠ 0} :=
    row_kernel_set_finite A r.rho theta i s
  have htsum_eq : (∑' t, ‖((absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
        P.memoryWeight r.v t) =
      ∑ t ∈ hfin.toFinset,
        absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t * P.memoryWeight r.v t := by
    rw [tsum_eq_sum]
    · apply Finset.sum_congr rfl
      intro t _
      rw [norm_cast_absolute]
    · intro b hb
      have hnot : b ∉ {t : P.MemoryState (J + F.ell) |
          absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t ≠ 0} :=
        fun hcon => hb (hfin.mem_toFinset.mpr hcon)
      simp only [Set.mem_setOf_eq, ne_eq, not_not] at hnot
      rw [norm_cast_absolute, hnot, zero_mul]
  let P_all : ℝ := Cbig ^ Fintype.card P.BigGroup * Csmall ^ Fintype.card P.SmallGroup
  have hP_all_nn : 0 ≤ P_all :=
    mul_nonneg (pow_nonneg hCbig_pos.le _) (pow_nonneg hCsmall_pos.le _)
  have hrow_fin_le : ∑ t ∈ hfin.toFinset,
        absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t * P.memoryWeight r.v t ≤
      A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
        (Csmall ^ Fintype.card P.SmallGroup) * P.memoryWeight r.v s := by
    have hswap : (∑ t ∈ hfin.toFinset,
          absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t * P.memoryWeight r.v t) =
        edgeSymmetryFactor P (J + F.ell) *
          ∑ c : EdgeChoice A s,
            ∑ t ∈ hfin.toFinset,
              if edgeChoiceValid A .all i s t c then
                ‖edgeChoiceCoefficient A (N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
              else 0 := by
      unfold absoluteMemoryEdgeKernel
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
    rw [hswap]
    have hc_sum : (∑ c : EdgeChoice A s,
          ∑ t ∈ hfin.toFinset,
            if edgeChoiceValid A .all i s t c then
              ‖edgeChoiceCoefficient A (N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
            else 0) ≤
        ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
          (A.patternMass * P_all * P.memoryWeight r.v s) := by
      calc (∑ c : EdgeChoice A s,
            ∑ t ∈ hfin.toFinset,
              if edgeChoiceValid A .all i s t c then
                ‖edgeChoiceCoefficient A (N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
              else 0)
          ≤ ∑ c : EdgeChoice A s,
              patternSup A c.2.2.1 * (A.pattern c.2.2.1).auxMass c.2.2.2.1 * P.memoryWeight r.v s *
                (∑ b : P.Labels (J + F.ell),
                  (∏ g : P.BigGroup,
                    if bigGroupValid (A.pattern c.2.2.1)
                        (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
                        g ((permuteActive c.1 s).2.1 g.val) (s.2.2 g)
                        (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val) then
                      bigGroupWeight F r (N x) (A.pattern c.2.2.1)
                        (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
                        g ((permuteActive c.1 s).2.1 g.val) (s.2.2 g)
                        (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val)
                    else 0) *
                  (∏ g : P.SmallGroup,
                    if b g.val ∈ smallPrefixFibre J F.ell
                        (translateSmallResidues
                          (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
                          s.1 g)
                        (fun j => (permuteActive c.1 s).2.1 g.val (Fin.castAdd F.ell j)) then
                      smallGroupWeight F J g (translateSmallResidues
                        (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
                        s.1 g)
                    else 0)) :=
            Finset.sum_le_sum (fun c _ => sum_target_for_choice_le r (N x) theta i A s c hfin.toFinset hVpos htilted_nn)
        _ = ∑ π : P.Permutations (J + F.ell),
              ∑ τ : P.Permutations (J + F.ell),
                ∑ v : Fin A.patternCount,
                  ∑ u : P.Aux J,
                    (patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s) *
                      ∑ tr : TransferChoice s,
                        ∑ b : P.Labels (J + F.ell),
                          (∏ g : P.BigGroup,
                            if bigGroupValid (A.pattern v)
                                (edgeDelta A (A.pattern v) (edgeForward i) (permuteActive π s).2.1 u)
                                g ((permuteActive π s).2.1 g.val) (s.2.2 g)
                                (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
                              bigGroupWeight F r (N x) (A.pattern v)
                                (edgeDelta A (A.pattern v) (edgeForward i) (permuteActive π s).2.1 u)
                                g ((permuteActive π s).2.1 g.val) (s.2.2 g)
                                (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
                            else 0) *
                          (∏ g : P.SmallGroup,
                            if b g.val ∈ smallPrefixFibre J F.ell
                                (translateSmallResidues
                                  (edgeDelta A (A.pattern v) (edgeForward i) (permuteActive π s).2.1 u)
                                  s.1 g)
                                (fun j => (permuteActive π s).2.1 g.val (Fin.castAdd F.ell j)) then
                              smallGroupWeight F J g (translateSmallResidues
                                (edgeDelta A (A.pattern v) (edgeForward i) (permuteActive π s).2.1 u)
                                s.1 g)
                            else 0) := by
            unfold EdgeChoice
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl (fun π _ => ?_)
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl (fun τ _ => ?_)
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl (fun v _ => ?_)
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl (fun u _ => ?_)
            dsimp only []
            rw [← Finset.mul_sum]
        _ ≤ ∑ _π : P.Permutations (J + F.ell),
              ∑ _τ : P.Permutations (J + F.ell),
                ∑ v : Fin A.patternCount,
                  ∑ u : P.Aux J,
                    (patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s) * P_all := by
            apply Finset.sum_le_sum (fun π _ => Finset.sum_le_sum (fun τ _ =>
              Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun u _ => ?_))))
            apply mul_le_mul_of_nonneg_left
              (sum_transfer_labels_le F r (N x) Cprom Csmall0 hCsmall0_pos hCprom hCsmall0
                hVlo htilted_nn htilted_sum (A.pattern v)
                (edgeDelta A (A.pattern v) (edgeForward i) (permuteActive π s).2.1 u)
                (permuteActive π s))
            apply mul_nonneg
            · apply mul_nonneg (patternSup_nonneg A v)
              unfold Pattern.auxMass
              exact Finset.prod_nonneg (fun g _ =>
                Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))
            · exact memoryWeight_nonneg r s
        _ = ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
              (A.patternMass * P_all * P.memoryWeight r.v s) := by
            have hu : ∀ v : Fin A.patternCount,
                (∑ u : P.Aux J, (patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s) * P_all) =
                patternSup A v * (P.memoryWeight r.v s * P_all) := by
              intro v
              have h1 : (∑ u : P.Aux J, (patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s) * P_all) =
                  patternSup A v * (∑ u : P.Aux J, (A.pattern v).auxMass u) * (P.memoryWeight r.v s * P_all) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl (fun u _ => by ring)
              rw [h1, auxMass_sum_eq_one (A.pattern v) hVne, mul_one]
            simp_rw [hu, ← Finset.sum_mul, sum_patternSup_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    calc (edgeSymmetryFactor P (J + F.ell) *
          ∑ c : EdgeChoice A s,
            ∑ t ∈ hfin.toFinset,
              if edgeChoiceValid A .all i s t c then
                ‖edgeChoiceCoefficient A (N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
              else 0)
        ≤ edgeSymmetryFactor P (J + F.ell) *
            (((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
              (A.patternMass * P_all * P.memoryWeight r.v s)) :=
          mul_le_mul_of_nonneg_left hc_sum (edgeSymmetryFactor_nonneg P (J + F.ell))
      _ = A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
            (Csmall ^ Fintype.card P.SmallGroup) * P.memoryWeight r.v s := by
          unfold edgeSymmetryFactor
          have hcard_pos : (0 : ℝ) < (Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ) := by
            positivity
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_mul]
          dsimp [P_all]
          ring
  rw [htsum_eq]
  calc ∑ t ∈ hfin.toFinset,
        absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t * P.memoryWeight r.v t
      ≤ A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
          (Csmall ^ Fintype.card P.SmallGroup) * P.memoryWeight r.v s := hrow_fin_le
    _ ≤ ((L x) ^ C₁) * ((L x) ^ Kbig) * ((L x) ^ Ksmall) * P.memoryWeight r.v s := by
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
        exact mul_le_mul hmid (le_refl _) hwpos.le (mul_nonneg (mul_nonneg hL10' hL20) hL30)
    _ = (L x) ^ (C₁ + Kbig + Ksmall) * P.memoryWeight r.v s := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.BoundedMem
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

-- Finite set of multisets with bounded card over a finite alphabet.
lemma finite_multiset_bounded (α : Type*) [Fintype α] [DecidableEq α] (N : ℕ) :
    Set.Finite {z : Multiset α | z.card ≤ N} := by
  classical
  -- Work with subtype
  let S : Set (Multiset α) := {z | z.card ≤ N}
  suffices h : Finite S by exact h
  -- Inject counts into finite pi type
  let F := (a : α) → Fin (N + 1)
  have hF : Fintype F := inferInstance
  have hFinF : Finite F := inferInstance
  let f : S → F := fun z a =>
    ⟨z.val.count a, Nat.lt_succ_of_le (le_trans (Multiset.count_le_card a z.val) z.property)⟩
  have hfinj : Function.Injective f := by
    intro ⟨z1, h1⟩ ⟨z2, h2⟩ heq
    simp only [S, Set.mem_setOf_eq] at h1 h2
    -- heq : f ⟨z1,h1'⟩ = f ⟨z2,h2'⟩, need counts equal
    have hcount : ∀ a : α, z1.count a = z2.count a := by
      intro a
      have h : f ⟨z1, h1⟩ a = f ⟨z2, h2⟩ a := by rw [heq]
      simp only [f] at h
      exact congrArg Fin.val h
    -- Multisets determined by counts
    have heqz : z1 = z2 := by
      ext a
      exact hcount a
    simp [heqz]
  exact Finite.of_injective f hfinj

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.MultisetSum
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

variable {α : Type*} [Fintype α] [DecidableEq α]

-- Finite set of multisets of fixed card over a finite alphabet.
lemma multiset_fixed_card_finite (N : ℕ) :
    Set.Finite {z : Multiset α | z.card = N} := by
  classical
  have hle : {z : Multiset α | z.card = N} ⊆ {z : Multiset α | z.card ≤ N} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    omega
  exact (finite_multiset_bounded α N).subset hle

-- Multiset factorial denominator.
def multFact (z : Multiset α) : ℝ :=
  ∏ u ∈ z.toFinset, ((z.count u).factorial : ℝ)

lemma multFact_pos (z : Multiset α) : 0 < multFact z := by
  unfold multFact
  apply Finset.prod_pos
  intro u _
  positivity

-- Sum over multisets of fixed size with factorial denominators.
-- This is the exponential generating function identity needed for
-- column source-memory sums: weighted multiset sums collapse to
-- (sum w)^N / N!.
--
-- Proof by induction on the alphabet (Finset.univ), splitting
-- multisets by the count of a distinguished element and using
-- the binomial theorem. Each step is J- and x-independent.
lemma multiset_sum_eq
    (w : α → ℝ) (N : ℕ) :
    ∑ z ∈ (multiset_fixed_card_finite (α := α) N).toFinset,
      ((z.map w).prod / multFact z) =
      (∑ a, w a) ^ N / (N.factorial : ℝ) := by
  classical
  -- Induct on univ.
  have key : ∀ (s : Finset α), ∀ (N : ℕ),
      ∑ z ∈ ((multiset_fixed_card_finite N).toFinset.filter
        (fun z => ∀ a ∈ z, a ∈ s)),
        ((z.map w).prod / multFact z) =
        (∑ a ∈ s, w a) ^ N / (N.factorial : ℝ) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro N
      by_cases hN : N = 0
      · subst hN
        have hset : ((multiset_fixed_card_finite 0).toFinset.filter
            (fun z : Multiset α => ∀ a ∈ z, a ∈ (∅ : Finset α))) = {0} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro hz
            have hcard : z.card = 0 := by
              have h1 := (multiset_fixed_card_finite 0).mem_toFinset.mp hz.1
              simpa using h1
            have hz0 : z = 0 := Multiset.card_eq_zero.mp hcard
            exact hz0
          · intro hz
            subst hz
            constructor
            · apply (multiset_fixed_card_finite 0).mem_toFinset.mpr
              simp
            · intro a ha
              simpa using ha
        rw [hset]
        simp [multFact]
      · have hset : ((multiset_fixed_card_finite N).toFinset.filter
            (fun z : Multiset α => ∀ a ∈ z, a ∈ (∅ : Finset α))) = ∅ := by
          ext z
          simp only [Finset.mem_filter, Finset.notMem_empty]
          constructor
          · intro hz
            have hmem : ∃ a, a ∈ z := by
              have hcard : z.card = N := by
                have h1 := (multiset_fixed_card_finite N).mem_toFinset.mp hz.1
                simpa using h1
              have hpos : 0 < z.card := by omega
              exact Multiset.card_pos_iff_exists_mem.mp hpos
            obtain ⟨a, ha⟩ := hmem
            have hcon := hz.2 a ha
            simpa using hcon
          · intro hz
            simpa using hz
        rw [hset]
        simp only [Finset.sum_empty]
        rw [zero_pow hN, zero_div]
    | @insert a s has ih =>
      intro N
      -- Split by count of a.
      have hsplit : ((multiset_fixed_card_finite N).toFinset.filter
          (fun z : Multiset α => ∀ b ∈ z, b ∈ insert a s)) =
          Finset.biUnion (Finset.range (N + 1)) (fun k =>
            ((multiset_fixed_card_finite N).toFinset.filter
              (fun z : Multiset α => z.count a = k ∧ ∀ b ∈ z, b ∈ insert a s))) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro hz
          have hcard : z.card = N := by
            have h1 := (multiset_fixed_card_finite N).mem_toFinset.mp hz.1
            simpa using h1
          have hk : z.count a ≤ N := le_trans (Multiset.count_le_card a z) (le_of_eq hcard)
          exact ⟨z.count a, Nat.lt_succ_of_le hk, hz.1, rfl, hz.2⟩
        · intro hz
          obtain ⟨k, _, hmem, _, hcond⟩ := hz
          exact ⟨hmem, hcond⟩
      -- Disjointness for biUnion sum.
      have hdisj : ∀ k ∈ Finset.range (N + 1), ∀ l ∈ Finset.range (N + 1), k ≠ l →
          Disjoint (((multiset_fixed_card_finite N).toFinset.filter
            (fun z : Multiset α => z.count a = k ∧ ∀ b ∈ z, b ∈ insert a s)))
            (((multiset_fixed_card_finite N).toFinset.filter
            (fun z : Multiset α => z.count a = l ∧ ∀ b ∈ z, b ∈ insert a s))) := by
        intro k _ l _ hkl
        apply Finset.disjoint_filter.mpr
        intro z _ hk hl
        exact hkl (hk.1.symm.trans hl.1)
      have hdisj' : Set.PairwiseDisjoint (↑(Finset.range (N + 1)))
          (fun k => ((multiset_fixed_card_finite N).toFinset.filter
            (fun z : Multiset α => z.count a = k ∧ ∀ b ∈ z, b ∈ insert a s))) := by
        intro k hk l hl hkl
        exact hdisj k (Finset.mem_coe.mp hk) l (Finset.mem_coe.mp hl) hkl
      rw [hsplit, Finset.sum_biUnion hdisj']
      -- Each k-piece: w(a)^k/k! times rest sum over s.
      have hpiece : ∀ k ∈ Finset.range (N + 1),
          ∑ z ∈ ((multiset_fixed_card_finite N).toFinset.filter
            (fun z : Multiset α => z.count a = k ∧ ∀ b ∈ z, b ∈ insert a s)),
            ((z.map w).prod / multFact z) =
          (w a ^ k / (k.factorial : ℝ)) *
            ((∑ b ∈ s, w b) ^ (N - k) / (((N - k).factorial : ℕ) : ℝ)) := by
        intro k hk
        have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        -- Bijection: z ↦ z.filter (· ≠ a), inverse rest ↦ rest + k•a.
        -- Both preserve products/factorials with split k! factor.
        have hbij : ((multiset_fixed_card_finite N).toFinset.filter
            (fun z : Multiset α => z.count a = k ∧ ∀ b ∈ z, b ∈ insert a s)) =
            ((multiset_fixed_card_finite (N - k)).toFinset.filter
              (fun y : Multiset α => ∀ b ∈ y, b ∈ s)).image
              (fun y => y + Multiset.replicate k a) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · intro hz
            have hcard : z.card = N := by
              have h1 := (multiset_fixed_card_finite N).mem_toFinset.mp hz.1
              simpa using h1
            have hcount : z.count a = k := hz.2.1
            let y := z.filter (fun b => b ≠ a)
            have hy_card : y.card = N - k := by
              have h1 : (z.filter (fun b => b = a)).card = k := by
                rw [Multiset.filter_eq']
                simp [hcount]
              have h2 : z.filter (fun b => b ≠ a) + z.filter (fun b => b = a) = z := by
                have h := Multiset.filter_add_not (p := fun b => b = a) z
                rwa [add_comm] at h
              have h3 : y.card + (z.filter (fun b => b = a)).card = z.card := by
                rw [← Multiset.card_add, h2]
              omega
            have hy_mem : ∀ b ∈ y, b ∈ s := by
              intro b hb
              have hbz : b ∈ z := Multiset.mem_of_mem_filter hb
              have hbne : b ≠ a := (Multiset.mem_filter.mp hb).2
              have hins := hz.2.2 b hbz
              simp only [Finset.mem_insert] at hins
              rcases hins with rfl | hs
              · exact absurd rfl hbne
              · exact hs
            have hy_fin : y ∈ (multiset_fixed_card_finite (N - k)).toFinset := by
              apply (multiset_fixed_card_finite (N - k)).mem_toFinset.mpr
              simpa [hy_card] using hy_card
            refine ⟨y, ⟨hy_fin, hy_mem⟩, ?_⟩
            -- z = y + k•a
            have hz_eq : z = y + Multiset.replicate k a := by
              have h1 : z.filter (fun b => b = a) = Multiset.replicate k a := by
                rw [Multiset.filter_eq']
                simp [hcount]
              have h2 : z.filter (fun b => b ≠ a) + z.filter (fun b => b = a) = z := by
                have h := Multiset.filter_add_not (p := fun b => b = a) z
                rwa [add_comm] at h
              rw [← h2, h1]
            exact hz_eq.symm
          · intro hz
            obtain ⟨y, ⟨hy_fin, hy_mem⟩, rfl⟩ := hz
            have hy_card : y.card = N - k := by
              have h1 := (multiset_fixed_card_finite (N - k)).mem_toFinset.mp hy_fin
              simpa using h1
            have hcount_y : y.count a = 0 := by
              by_contra hne
              have hpos : 0 < y.count a := Nat.pos_of_ne_zero hne
              have ha_mem : a ∈ y := Multiset.count_pos.mp hpos
              have hs := hy_mem a ha_mem
              exact has hs
            constructor
            · apply (multiset_fixed_card_finite N).mem_toFinset.mpr
              simp [hy_card, hkN]
            · constructor
              · simp [Multiset.count_add, hcount_y, Multiset.count_replicate_self]
              · intro b hb
                simp only [Finset.mem_insert]
                have hmem : b ∈ y ∨ b ∈ Multiset.replicate k a := by
                  simpa [Multiset.mem_add] using hb
                rcases hmem with hy | hr
                · exact Or.inr (hy_mem b hy)
                · have hba : b = a := Multiset.mem_replicate.mp hr |>.2
                  exact Or.inl hba
        rw [hbij]
        -- Image sum: injectivity of rest ↦ rest + k•a on rest set.
        have hinj : Set.InjOn (fun y : Multiset α => y + Multiset.replicate k a)
            ((multiset_fixed_card_finite (N - k)).toFinset.filter
              (fun y : Multiset α => ∀ b ∈ y, b ∈ s)) := by
          intro y1 h1 y2 h2 heq
          simp only [] at heq
          have h1' : y1 ∈ ((multiset_fixed_card_finite (N - k)).toFinset.filter
              (fun y : Multiset α => ∀ b ∈ y, b ∈ s)) := Finset.mem_coe.mp h1
          have h2' : y2 ∈ ((multiset_fixed_card_finite (N - k)).toFinset.filter
              (fun y : Multiset α => ∀ b ∈ y, b ∈ s)) := Finset.mem_coe.mp h2
          have hy1_mem : ∀ b ∈ y1, b ∈ s := (Finset.mem_filter.mp h1').2
          have hy2_mem : ∀ b ∈ y2, b ∈ s := (Finset.mem_filter.mp h2').2
          have h1f : (y1 + Multiset.replicate k a).filter (fun b => b ≠ a) = y1 := by
            have hf : (Multiset.replicate k a).filter (fun b => b ≠ a) = 0 := by
              apply Multiset.filter_eq_nil.mpr
              intro x hx
              have hxeq : x = a := (Multiset.mem_replicate.mp hx).2
              simp [hxeq]
            have hy1 : y1.filter (fun b => b ≠ a) = y1 := by
              apply Multiset.filter_eq_self.mpr
              intro b hb
              have hs := hy1_mem b hb
              intro hba
              subst hba
              exact has hs
            simp [Multiset.filter_add, hf, hy1]
          have h2f : (y2 + Multiset.replicate k a).filter (fun b => b ≠ a) = y2 := by
            have hf : (Multiset.replicate k a).filter (fun b => b ≠ a) = 0 := by
              apply Multiset.filter_eq_nil.mpr
              intro x hx
              have hxeq : x = a := (Multiset.mem_replicate.mp hx).2
              simp [hxeq]
            have hy2 : y2.filter (fun b => b ≠ a) = y2 := by
              apply Multiset.filter_eq_self.mpr
              intro b hb
              have hs := hy2_mem b hb
              intro hba
              subst hba
              exact has hs
            simp [Multiset.filter_add, hf, hy2]
          have heq2 := congrArg (Multiset.filter (fun b => b ≠ a)) heq
          rw [h1f, h2f] at heq2
          exact heq2
        -- Convert image sum to sum over rest.
        have hsum_eq : ∑ z ∈ (((multiset_fixed_card_finite (N - k)).toFinset.filter
              (fun y : Multiset α => ∀ b ∈ y, b ∈ s)).image
              (fun y => y + Multiset.replicate k a)),
            ((z.map w).prod / multFact z) =
            ∑ y ∈ ((multiset_fixed_card_finite (N - k)).toFinset.filter
              (fun y : Multiset α => ∀ b ∈ y, b ∈ s)),
            (((y + Multiset.replicate k a).map w).prod / multFact (y + Multiset.replicate k a)) := by
          exact Finset.sum_image hinj
        rw [hsum_eq]
        -- Split products: (rest + k•a).map w prod = rest.prod * w(a)^k.
        have hsplit_prod : ∀ y : Multiset α,
            ((y + Multiset.replicate k a).map w).prod =
              (y.map w).prod * w a ^ k := by
          intro y
          rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
        -- Split multFact: multFact(rest + k•a) = multFact(rest) * k! (since a∉rest).
        have hsplit_fact : ∀ y ∈ ((multiset_fixed_card_finite (N - k)).toFinset.filter
            (fun y : Multiset α => ∀ b ∈ y, b ∈ s)),
            multFact (y + Multiset.replicate k a) = multFact y * (k.factorial : ℝ) := by
          intro y hy
          have hy_mem : ∀ b ∈ y, b ∈ s := (Finset.mem_filter.mp hy).2
          have hcount_y : y.count a = 0 := by
            by_contra hne
            have hpos : 0 < y.count a := Nat.pos_of_ne_zero hne
            have ha_mem : a ∈ y := Multiset.count_pos.mp hpos
            exact has (hy_mem a ha_mem)
          unfold multFact
          -- toFinset splits: a is new element (count k>0? if k=0, no new? careful).
          by_cases hk0 : k = 0
          · subst hk0
            simp
          · have hfin_eq : (y + Multiset.replicate k a).toFinset = insert a y.toFinset := by
              ext b
              simp only [Multiset.mem_toFinset]
              simp only [Finset.mem_insert, Multiset.mem_add,
                Multiset.mem_replicate]
              constructor
              · intro hb
                rcases hb with hyb | ⟨_, rfl⟩
                · exact Or.inr (Multiset.mem_toFinset.mpr hyb)
                · exact Or.inl rfl
              · intro hb
                rcases hb with rfl | hyb
                · exact Or.inr ⟨hk0, rfl⟩
                · exact Or.inl (Multiset.mem_toFinset.mp hyb)
            rw [hfin_eq]
            have ha_not : a ∉ y.toFinset := by
              intro hmem
              have ha_y : a ∈ y := Multiset.mem_toFinset.mp hmem
              have hpos : 0 < y.count a := Multiset.count_pos.mpr ha_y
              omega
            rw [Finset.prod_insert ha_not]
            have hcount_add : ∀ b ∈ y.toFinset, (y + Multiset.replicate k a).count b = y.count b := by
              intro b hb
              have hb_mem : b ∈ y := Multiset.mem_toFinset.mp hb
              have hba : b ≠ a := by
                intro hba
                have hs := hy_mem b hb_mem
                rw [hba] at hs
                exact has hs
              rw [Multiset.count_add]
              have hrep : (Multiset.replicate k a).count b = 0 := by
                rw [Multiset.count_replicate, if_neg (Ne.symm hba)]
              omega
            have hcount_a : (y + Multiset.replicate k a).count a = k := by
              rw [Multiset.count_add, hcount_y]
              simp
            rw [hcount_a]
            -- Remaining products equal.
            have hrest : ∏ u ∈ y.toFinset, ((((y + Multiset.replicate k a).count u).factorial : ℕ) : ℝ) =
                ∏ u ∈ y.toFinset, (((y.count u).factorial : ℕ) : ℝ) := by
              apply Finset.prod_congr rfl
              intro b hb
              rw [hcount_add b hb]
            rw [hrest]
            ring
        -- Combine via factoring + induction hypothesis.
        have hsum_rest : ∑ y ∈ ((multiset_fixed_card_finite (N - k)).toFinset.filter
            (fun y : Multiset α => ∀ b ∈ y, b ∈ s)),
            ((y.map w).prod / multFact y) =
            (∑ b ∈ s, w b) ^ (N - k) / (((N - k).factorial : ℕ) : ℝ) := ih (N - k)
        have hterm_eq : ∀ y ∈ ((multiset_fixed_card_finite (N - k)).toFinset.filter
            (fun y : Multiset α => ∀ b ∈ y, b ∈ s)),
            (((y + Multiset.replicate k a).map w).prod / multFact (y + Multiset.replicate k a)) =
            ((y.map w).prod / multFact y) * (w a ^ k / (k.factorial : ℝ)) := by
          intro y hy
          rw [hsplit_prod, hsplit_fact y hy]
          ring
        calc ∑ y ∈ ((multiset_fixed_card_finite (N - k)).toFinset.filter
            (fun y : Multiset α => ∀ b ∈ y, b ∈ s)),
            (((y + Multiset.replicate k a).map w).prod / multFact (y + Multiset.replicate k a))
            = ∑ y ∈ ((multiset_fixed_card_finite (N - k)).toFinset.filter
              (fun y : Multiset α => ∀ b ∈ y, b ∈ s)),
              (((y.map w).prod / multFact y) * (w a ^ k / (k.factorial : ℝ))) := by
              apply Finset.sum_congr rfl
              intro y hy
              exact hterm_eq y hy
          _ = (∑ y ∈ ((multiset_fixed_card_finite (N - k)).toFinset.filter
              (fun y : Multiset α => ∀ b ∈ y, b ∈ s)),
              ((y.map w).prod / multFact y)) * (w a ^ k / (k.factorial : ℝ)) := by
              rw [Finset.sum_mul]
          _ = _ := by
              rw [hsum_rest]
              ring
      -- Sum over k via binomial theorem.
      calc ∑ k ∈ Finset.range (N + 1),
            ∑ z ∈ ((multiset_fixed_card_finite N).toFinset.filter
              (fun z : Multiset α => z.count a = k ∧ ∀ b ∈ z, b ∈ insert a s)),
              ((z.map w).prod / multFact z)
          = ∑ k ∈ Finset.range (N + 1),
              (w a ^ k / (k.factorial : ℝ)) *
                ((∑ b ∈ s, w b) ^ (N - k) / (((N - k).factorial : ℕ) : ℝ)) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hpiece k hk
        _ = ∑ k ∈ Finset.range (N + 1),
              ((N.choose k : ℝ) * w a ^ k * (∑ b ∈ s, w b) ^ (N - k) / (N.factorial : ℝ)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
            have hfact : ((N.choose k : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ) * (((N - k).factorial : ℕ) : ℝ)
                = (N.factorial : ℝ) := by
              have h2 : N.choose k * k.factorial * (N - k).factorial = N.factorial :=
                Nat.choose_mul_factorial_mul_factorial hkN
              exact_mod_cast h2
            have hk0 : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hNk0 : ((((N - k).factorial : ℕ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hN0 : ((N.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have h1 : (w a ^ k / (k.factorial : ℝ)) *
                ((∑ b ∈ s, w b) ^ (N - k) / (((N - k).factorial : ℕ) : ℝ)) =
                (w a ^ k * (∑ b ∈ s, w b) ^ (N - k)) / (((k.factorial : ℕ) : ℝ) * (((N - k).factorial : ℕ) : ℝ)) := by
              ring
            have h2 : ((N.choose k : ℝ) * w a ^ k * (∑ b ∈ s, w b) ^ (N - k) / (N.factorial : ℝ)) =
                (w a ^ k * (∑ b ∈ s, w b) ^ (N - k)) * ((N.choose k : ℝ) / (N.factorial : ℝ)) := by
              ring
            rw [h1, h2]
            have hAB : (1 : ℝ) / (((k.factorial : ℕ) : ℝ) * (((N - k).factorial : ℕ) : ℝ)) =
                ((N.choose k : ℝ) / (N.factorial : ℝ)) := by
              rw [div_eq_div_iff (mul_ne_zero hk0 hNk0) hN0]
              linarith [hfact]
            have hF : (w a ^ k * (∑ b ∈ s, w b) ^ (N - k)) /
                (((k.factorial : ℕ) : ℝ) * (((N - k).factorial : ℕ) : ℝ)) =
                (w a ^ k * (∑ b ∈ s, w b) ^ (N - k)) *
                  (1 / (((k.factorial : ℕ) : ℝ) * (((N - k).factorial : ℕ) : ℝ))) := by
              ring
            rw [hF, hAB]
        _ = (∑ b ∈ insert a s, w b) ^ N / (N.factorial : ℝ) := by
            have hbin : (∑ b ∈ insert a s, w b) ^ N =
                ∑ k ∈ Finset.range (N + 1),
                  ((N.choose k : ℝ) * w a ^ k * (∑ b ∈ s, w b) ^ (N - k)) := by
              rw [Finset.sum_insert has, add_pow]
              apply Finset.sum_congr rfl
              intro k _
              ring
            rw [hbin, Finset.sum_div]
  -- Apply with s = univ.
  have hfull := key Finset.univ N
  have hfilter_eq : ((multiset_fixed_card_finite N).toFinset.filter
      (fun z : Multiset α => ∀ a_1 ∈ z, a_1 ∈ Finset.univ)) =
      (multiset_fixed_card_finite N).toFinset := by
    apply Finset.filter_true_of_mem
    intro z _
    intro a _
    exact Finset.mem_univ a
  rw [hfilter_eq] at hfull
  simpa using hfull

-- Bounded version: with sums ≤ 2, multiset sums ≤ 2^N/N!.
lemma multiset_sum_le
    (w : α → ℝ) (hwnn : ∀ a, 0 ≤ w a) (hw2 : ∑ a, w a ≤ 2) (N : ℕ) :
    ∑ z ∈ (multiset_fixed_card_finite N).toFinset,
      ((z.map w).prod / multFact z) ≤ (2 : ℝ) ^ N / (N.factorial : ℝ) := by
  rw [multiset_sum_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc (∑ a, w a) ^ N ≤ (2 : ℝ) ^ N := by
        apply pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => hwnn a)) hw2 N

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.ColReversal
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-! ### Particle and memory translation lemmas -/

lemma translateParticle_add (d₁ d₂ : ℤ) {g : P.Group} (z : P.Particle g) :
    translateParticle d₁ (translateParticle d₂ z) = translateParticle (d₁ + d₂) z := by
  cases z with
  | mk p r =>
    unfold translateParticle
    dsimp only []
    congr 1
    push_cast
    ring

lemma translateParticle_zero {g : P.Group} (z : P.Particle g) :
    translateParticle 0 z = z := by
  cases z with
  | mk p r =>
    unfold translateParticle
    dsimp only []
    congr 1
    simp

lemma translateParticle_neg_cancel (d : ℤ) {g : P.Group} (z : P.Particle g) :
    translateParticle (-d) (translateParticle d z) = z := by
  rw [translateParticle_add, neg_add_cancel, translateParticle_zero]

lemma translateParticle_cancel_neg (d : ℤ) {g : P.Group} (z : P.Particle g) :
    translateParticle d (translateParticle (-d) z) = z := by
  rw [translateParticle_add, add_neg_cancel, translateParticle_zero]

def translateParticle_equiv (d : ℤ) {g : P.Group} :
    P.Particle g ≃ P.Particle g where
  toFun := translateParticle d
  invFun := translateParticle (-d)
  left_inv := translateParticle_neg_cancel d
  right_inv := translateParticle_cancel_neg d

lemma translateParticle_injective (d : ℤ) {g : P.Group} :
    Function.Injective (translateParticle (P := P) (g := g) d) :=
  (translateParticle_equiv d).injective

lemma translateMemory_neg_cancel (d : ℤ) {g : P.Group} (z : P.Memory g) :
    translateMemory (-d) (translateMemory d z) = z := by
  unfold translateMemory
  rw [Multiset.map_map]
  have hcomp : (translateParticle (-d) ∘ translateParticle d) =
      (id : P.Particle g → P.Particle g) := by
    funext x
    exact translateParticle_neg_cancel d x
  rw [hcomp, Multiset.map_id]

lemma translateMemory_cancel_neg (d : ℤ) {g : P.Group} (z : P.Memory g) :
    translateMemory d (translateMemory (-d) z) = z := by
  unfold translateMemory
  rw [Multiset.map_map]
  have hcomp : (translateParticle d ∘ translateParticle (-d)) =
      (id : P.Particle g → P.Particle g) := by
    funext x
    exact translateParticle_cancel_neg d x
  rw [hcomp, Multiset.map_id]

lemma translateMemory_add (d : ℤ) {g : P.Group} (z₁ z₂ : P.Memory g) :
    translateMemory d (z₁ + z₂) = translateMemory d z₁ + translateMemory d z₂ := by
  unfold translateMemory
  exact Multiset.map_add _ z₁ z₂

lemma translateMemory_count (d : ℤ) {g : P.Group} (z : P.Memory g) (v : P.Particle g) :
    (translateMemory d z).count (translateParticle d v) = z.count v := by
  unfold translateMemory
  exact Multiset.count_map_eq_count' (translateParticle d) z (translateParticle_injective d) v

lemma multFact_eq_prod_univ {α : Type*} [Fintype α] [DecidableEq α] (z : Multiset α) :
    multFact z = ∏ u : α, ((z.count u).factorial : ℝ) := by
  unfold multFact
  apply Finset.prod_subset (Finset.subset_univ z.toFinset)
  intro u _ hu
  have hc : z.count u = 0 := Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hu)
  simp [hc]

lemma multFact_translateMemory (d : ℤ) {g : P.Group} (z : P.Memory g) :
    multFact (translateMemory d z) = multFact z := by
  rw [multFact_eq_prod_univ, multFact_eq_prod_univ]
  rw [← Equiv.prod_comp (translateParticle_equiv (P := P) (g := g) d)]
  apply Finset.prod_congr rfl
  intro v _
  change (((translateMemory d z).count (translateParticle d v)).factorial : ℝ) = _
  rw [translateMemory_count]

lemma groupMemoryMass_eq_div_multFact (F : FixedData) (n : ℕ) (g : P.Group) (z : P.Memory g) :
    P.groupMemoryMass F n g z =
      (z.map (fun u => tiltedMu F P n g u.1)).prod / multFact z := rfl

lemma groupMemoryMass_translateMemory (F : FixedData) (n : ℕ) (d : ℤ) (g : P.Group)
    (z : P.Memory g) :
    P.groupMemoryMass F n g (translateMemory d z) = P.groupMemoryMass F n g z := by
  rw [groupMemoryMass_eq_div_multFact, groupMemoryMass_eq_div_multFact,
    multFact_translateMemory]
  congr 1
  unfold translateMemory
  rw [Multiset.map_map]
  rfl

/-! ### Multiset factorial under cons -/

lemma multFact_cons {α : Type*} [Fintype α] [DecidableEq α] (a : α) (u : Multiset α) :
    multFact (a ::ₘ u) = ((u.count a + 1 : ℕ) : ℝ) * multFact u := by
  rw [multFact_eq_prod_univ, multFact_eq_prod_univ]
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset α)
    (fun x => (((a ::ₘ u).count x).factorial : ℝ)) (Finset.mem_univ a)
  have h2 := Finset.mul_prod_erase (Finset.univ : Finset α)
    (fun x => ((u.count x).factorial : ℝ)) (Finset.mem_univ a)
  rw [← h1, ← h2]
  have hca : (((a ::ₘ u).count a).factorial : ℝ) =
      ((u.count a + 1 : ℕ) : ℝ) * ((u.count a).factorial : ℝ) := by
    rw [Multiset.count_cons_self, Nat.factorial_succ, Nat.cast_mul]
  have hrest : (∏ x ∈ Finset.univ.erase a, (((a ::ₘ u).count x).factorial : ℝ)) =
      ∏ x ∈ Finset.univ.erase a, ((u.count x).factorial : ℝ) := by
    apply Finset.prod_congr rfl
    intro x hx
    have hne : x ≠ a := Finset.ne_of_mem_erase hx
    rw [Multiset.count_cons_of_ne hne]
  rw [hca, hrest]
  ring

/-! ### Index filter count and retrieval fibres -/

lemma count_eq_card_filter {g : P.Group} (z : P.Memory g) (v : P.Particle g) :
    z.count v = (Finset.univ.filter (fun i : Fin z.card => memoryEntry z i = v)).card := by
  conv_lhs => rw [← memoryEntry_enumeration z]
  rw [Multiset.count_map]
  have hflt : ((Finset.univ : Finset (Fin z.card)).val.filter (fun i => v = memoryEntry z i)) =
      (Finset.univ.filter (fun i : Fin z.card => memoryEntry z i = v)).val := by
    rw [Finset.filter_val]
    apply Multiset.filter_congr
    intro i _
    exact eq_comm
  rw [hflt, Finset.card_def]

/-- Injective index selections matching prescribed particles on `S`. -/
def retrievalFibre {M : ℕ} {g : P.Group} (z : P.Memory g)
    (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    Finset ({idx : Fin M // idx ∈ S} → Fin z.card) :=
  Finset.univ.filter (fun f =>
    Function.Injective f ∧ ∀ idx : {idx : Fin M // idx ∈ S}, memoryEntry z (f idx) = w idx.val)

lemma retrievalFibre_empty_card {M : ℕ} {g : P.Group} (z : P.Memory g)
    (w : Fin M → P.Particle g) :
    (retrievalFibre z (∅ : Finset (Fin M)) w).card = 1 := by
  have heq : retrievalFibre z (∅ : Finset (Fin M)) w = Finset.univ := by
    ext f
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨fun idx _ _ => False.elim (Finset.notMem_empty idx.1 idx.2),
      fun idx => False.elim (Finset.notMem_empty idx.1 idx.2)⟩
  have hempty : Fintype.card {idx : Fin M // idx ∈ (∅ : Finset (Fin M))} = 0 := by simp
  rw [heq, Finset.card_univ, Fintype.card_fun, hempty, Nat.pow_zero]

lemma finset_filter_card_eq_map_count {M : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset (Fin M)) (w : Fin M → α) (v : α) :
    (Finset.univ.filter (fun idx : {idx : Fin M // idx ∈ S} => w idx.val = v)).card =
      (S.val.map w).count v := by
  rw [Multiset.count_map]
  have h1 : ((S.val.filter (fun idx => v = w idx)).card) =
      (S.filter (fun idx => w idx = v)).card := by
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro idx _
    exact eq_comm
  rw [h1]
  apply Finset.card_bij (fun (idx : {idx : Fin M // idx ∈ S}) _ => idx.val)
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    exact ⟨idx.2, hidx⟩
  · intro i₁ _ i₂ _ h
    exact Subtype.ext h
  · intro idx hidx
    simp only [Finset.mem_filter] at hidx
    exact ⟨⟨idx, hidx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.2⟩, rfl⟩

lemma retrievalFibre_insert_card {M : ℕ} {g : P.Group} (z : P.Memory g)
    (S : Finset (Fin M)) (a : Fin M) (ha : a ∉ S) (w : Fin M → P.Particle g) :
    (retrievalFibre z (insert a S) w).card =
      (retrievalFibre z S w).card * (z.count (w a) - (S.val.map w).count (w a)) := by
  classical
  let restrict (f : {idx : Fin M // idx ∈ insert a S} → Fin z.card) :
      {idx : Fin M // idx ∈ S} → Fin z.card :=
    fun idx => f ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩
  let extFibre (f' : {idx : Fin M // idx ∈ S} → Fin z.card) :
      Finset ({idx : Fin M // idx ∈ insert a S} → Fin z.card) :=
    (retrievalFibre z (insert a S) w).filter (fun f => restrict f = f')
  have hrestrict_mem : ∀ f ∈ retrievalFibre z (insert a S) w,
      restrict f ∈ retrievalFibre z S w := by
    intro f hf
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    refine ⟨fun i₁ i₂ heq => ?_, fun idx => hf.2 ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩⟩
    have hinj := hf.1 heq
    exact Subtype.ext (Subtype.mk.inj hinj)
  have hbiUnion : retrievalFibre z (insert a S) w =
      (retrievalFibre z S w).biUnion extFibre := by
    ext f
    simp only [Finset.mem_biUnion, extFibre, Finset.mem_filter]
    constructor
    · intro hf
      exact ⟨restrict f, hrestrict_mem f hf, hf, rfl⟩
    · rintro ⟨_, _, hf, _⟩
      exact hf
  have hdisj : Set.PairwiseDisjoint (↑(retrievalFibre z S w)) extFibre := by
    intro f₁ _ f₂ _ hne
    apply Finset.disjoint_filter.mpr
    intro f _ h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  let Z_a : Finset (Fin z.card) := Finset.univ.filter (fun j => memoryEntry z j = w a)
  have hZa_card : Z_a.card = z.count (w a) := (count_eq_card_filter z (w a)).symm
  have hfibre_card : ∀ f' ∈ retrievalFibre z S w,
      (extFibre f').card = z.count (w a) - (S.val.map w).count (w a) := by
    intro f' hf'
    have hf'_prop : Function.Injective f' ∧
        ∀ idx : {idx : Fin M // idx ∈ S}, memoryEntry z (f' idx) = w idx.val := by
      simpa only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] using hf'
    let I_f' : Finset (Fin z.card) := Finset.univ.image f'
    let avail : Finset (Fin z.card) := Z_a \ I_f'
    have hbij : (extFibre f').card = avail.card := by
      apply Finset.card_bij (fun f _ => f ⟨a, Finset.mem_insert_self a S⟩)
      · intro f hf
        simp only [extFibre, retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        obtain ⟨⟨hfinj, hfval⟩, hres⟩ := hf
        simp only [avail, Z_a, I_f', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, not_exists]
        refine ⟨hfval ⟨a, Finset.mem_insert_self a S⟩, fun idx hcon => ?_⟩
        have hres_idx : f ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩ = f' idx :=
          congrFun hres idx
        rw [← hres_idx] at hcon
        have heq := hfinj hcon
        have hval_eq : idx.1 = a := Subtype.mk.inj heq
        exact ha (hval_eq ▸ idx.2)
      · intro f₁ hf₁ f₂ hf₂ heq_a
        simp only [extFibre, Finset.mem_filter] at hf₁ hf₂
        funext idx
        by_cases hia : idx.1 = a
        · have hidx_eq : idx = ⟨a, Finset.mem_insert_self a S⟩ := Subtype.ext hia
          rw [hidx_eq, heq_a]
        · have his : idx.1 ∈ S := Finset.mem_of_mem_insert_of_ne idx.2 hia
          have hidx_eq : idx = ⟨idx.1, Finset.mem_insert_of_mem his⟩ := Subtype.ext rfl
          rw [hidx_eq]
          have h1 : restrict f₁ ⟨idx.1, his⟩ = f' ⟨idx.1, his⟩ := congrFun hf₁.2 ⟨idx.1, his⟩
          have h2 : restrict f₂ ⟨idx.1, his⟩ = f' ⟨idx.1, his⟩ := congrFun hf₂.2 ⟨idx.1, his⟩
          exact h1.trans h2.symm
      · intro j₀ hj₀
        simp only [avail, Z_a, I_f', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, not_exists] at hj₀
        let f : {idx : Fin M // idx ∈ insert a S} → Fin z.card :=
          fun idx => if h : idx.1 = a then j₀
            else f' ⟨idx.1, Finset.mem_of_mem_insert_of_ne idx.2 h⟩
        have hfa : f ⟨a, Finset.mem_insert_self a S⟩ = j₀ := dif_pos rfl
        have hres : restrict f = f' := by
          funext idx
          have hne : idx.1 ≠ a := fun h => ha (h ▸ idx.2)
          exact dif_neg hne
        have hfval : ∀ idx : {idx : Fin M // idx ∈ insert a S},
            memoryEntry z (f idx) = w idx.val := by
          intro idx
          by_cases h : idx.1 = a
          · dsimp [f]
            rw [dif_pos h, hj₀.1, h]
          · dsimp [f]
            rw [dif_neg h]
            exact hf'_prop.2 ⟨idx.1, Finset.mem_of_mem_insert_of_ne idx.2 h⟩
        have hfinj : Function.Injective f := by
          intro i₁ i₂ heq
          dsimp [f] at heq
          by_cases h₁ : i₁.1 = a <;> by_cases h₂ : i₂.1 = a
          · exact Subtype.ext (h₁.trans h₂.symm)
          · rw [dif_pos h₁, dif_neg h₂] at heq
            exact False.elim (hj₀.2 _ heq.symm)
          · rw [dif_neg h₁, dif_pos h₂] at heq
            exact False.elim (hj₀.2 _ heq)
          · rw [dif_neg h₁, dif_neg h₂] at heq
            have hinj := hf'_prop.1 heq
            exact Subtype.ext (Subtype.mk.inj hinj)
        refine ⟨f, ?_, hfa⟩
        simp only [extFibre, retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hfinj, hfval⟩, hres⟩
    rw [hbij]
    have hinter_eq : I_f' ∩ Z_a =
        (Finset.univ.filter (fun idx : {idx : Fin M // idx ∈ S} => w idx.val = w a)).image f' := by
      ext j
      simp only [I_f', Z_a, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨idx, rfl⟩, hj⟩
        exact ⟨idx, (hf'_prop.2 idx).symm.trans hj, rfl⟩
      · rintro ⟨idx, hidx, rfl⟩
        exact ⟨⟨idx, rfl⟩, (hf'_prop.2 idx).trans hidx⟩
    have hinter_card : (I_f' ∩ Z_a).card = (S.val.map w).count (w a) := by
      rw [hinter_eq, Finset.card_image_of_injective _ hf'_prop.1]
      exact finset_filter_card_eq_map_count S w (w a)
    dsimp [avail]
    rw [Finset.card_sdiff, hinter_card, hZa_card]
  rw [Finset.sum_congr rfl hfibre_card, Finset.sum_const, smul_eq_mul]

/-- Fundamental factorial identity for `retrievalFibre`:
`card (retrievalFibre (u + S.map w) S w) * multFact u = multFact (u + S.map w)`. -/
lemma retrievalFibre_card_mul_multFact {M : ℕ} {g : P.Group}
    (u : P.Memory g) (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    ((retrievalFibre (u + S.val.map w) S w).card : ℝ) * multFact u =
      multFact (u + S.val.map w) := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty =>
    have hmap : (∅ : Finset (Fin M)).val.map w = 0 := rfl
    have hcard : (retrievalFibre (u + (∅ : Finset (Fin M)).val.map w) ∅ w).card = 1 :=
      retrievalFibre_empty_card _ w
    rw [hcard, hmap, add_zero, Nat.cast_one, one_mul]
  | @insert a S ha ih =>
    set z := u + (insert a S).val.map w
    have hcard := retrievalFibre_insert_card z S a ha w
    have hz_eq : z = (w a ::ₘ u) + S.val.map w := by
      change u + (insert a S).val.map w = (w a ::ₘ u) + S.val.map w
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, add_comm u _,
        Multiset.cons_add, add_comm (S.val.map w) u, ← Multiset.cons_add]
    have hcount : z.count (w a) - (S.val.map w).count (w a) = u.count (w a) + 1 := by
      rw [hz_eq, Multiset.count_add, Multiset.count_cons_self, Nat.add_sub_cancel]
    have hcard_z : (retrievalFibre z S w).card =
        (retrievalFibre ((w a ::ₘ u) + S.val.map w) S w).card :=
      congrArg (fun m => (retrievalFibre m S w).card) hz_eq
    rw [hcount, hcard_z] at hcard
    have hcast : ((retrievalFibre z (insert a S) w).card : ℝ) =
        ((retrievalFibre ((w a ::ₘ u) + S.val.map w) S w).card : ℝ) *
          ((u.count (w a) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [hcast, mul_assoc, ← multFact_cons (w a) u, ih (w a ::ₘ u), ← hz_eq]

lemma groupMemoryMass_add_map (F : FixedData) (n : ℕ) {M : ℕ} {g : P.Group}
    (u : P.Memory g) (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    ((u + S.val.map w).map (fun p => tiltedMu F P n g p.1)).prod =
      (u.map (fun p => tiltedMu F P n g p.1)).prod *
        ∏ idx ∈ S, tiltedMu F P n g (w idx).1 := by
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map]
  congr 1

/-- Weighted factorial identity: multiplying `retrievalFibre.card` by `groupMemoryMass`
extracts the product of `tiltedMu` over `S` and leaves `groupMemoryMass u`. -/
lemma retrievalFibre_card_mul_groupMemoryMass (F : FixedData) (n : ℕ)
    {M : ℕ} {g : P.Group} (u : P.Memory g)
    (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    ((retrievalFibre (u + S.val.map w) S w).card : ℝ) *
      P.groupMemoryMass F n g (u + S.val.map w) =
    P.groupMemoryMass F n g u *
      ∏ idx ∈ S, tiltedMu F P n g (w idx).1 := by
  set z := u + S.val.map w
  rw [groupMemoryMass_eq_div_multFact, groupMemoryMass_eq_div_multFact]
  have hprod := groupMemoryMass_add_map F n u S w
  have hfact := retrievalFibre_card_mul_multFact u S w
  have hfu : multFact u ≠ 0 := ne_of_gt (multFact_pos u)
  have hfz : multFact z ≠ 0 := ne_of_gt (multFact_pos z)
  change ((retrievalFibre z S w).card : ℝ) *
      ((z.map (fun p => tiltedMu F P n g p.1)).prod / multFact z) =
    ((u.map (fun p => tiltedMu F P n g p.1)).prod / multFact u) *
      ∏ idx ∈ S, tiltedMu F P n g (w idx).1
  rw [hprod, mul_div_assoc', div_mul_eq_mul_div, div_eq_div_iff hfz hfu]
  calc ((retrievalFibre z S w).card : ℝ) *
        ((u.map (fun p => tiltedMu F P n g p.1)).prod *
          ∏ idx ∈ S, tiltedMu F P n g (w idx).1) * multFact u
      = (((retrievalFibre z S w).card : ℝ) * multFact u) *
          ((u.map (fun p => tiltedMu F P n g p.1)).prod *
            ∏ idx ∈ S, tiltedMu F P n g (w idx).1) := by ring
    _ = (u.map (fun p => tiltedMu F P n g p.1)).prod *
          (∏ idx ∈ S, tiltedMu F P n g (w idx).1) * multFact z := by
        rw [hfact]
        ring

/-! ### Per-big-group reversal and active-label swap -/

lemma storedMemory_eq_val_map {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) :
    storedMemory a B = B.val.map (fun i => (⟨a i, 0⟩ : P.Particle g)) := by
  unfold storedMemory
  rw [← Multiset.map_coe, Finset.coe_toList]

lemma translateMemory_storedMemory (delta : ℤ) {M : ℕ} {g : P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) :
    translateMemory delta (storedMemory a B) =
      B.val.map (fun i => (⟨a i, (delta : ZMod (a i).val)⟩ : P.Particle g)) := by
  rw [storedMemory_eq_val_map]
  unfold translateMemory
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  dsimp [translateParticle]
  rw [zero_add]

lemma subtype_univ_map_eq {M : ℕ} {α : Type*} (S : Finset (Fin M)) (w : Fin M → α) :
    (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map (fun idx => w idx.val) =
      S.val.map w := by
  have h := congrArg (fun t : Finset (Fin M) => t.val.map w) (Finset.attach_map_val (s := S))
  simpa [Finset.map_val, Multiset.map_map] using h

lemma sdiff_val_add_val {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) :
    (Finset.univ \ B).val + B.val = (Finset.univ : Finset α).val := by
  ext x
  rw [Multiset.count_add,
    Multiset.count_eq_one_of_mem (Finset.univ : Finset α).nodup (Finset.mem_univ x)]
  by_cases hx : x ∈ B
  · have hnot : x ∉ Finset.univ \ B := by simp [hx]
    rw [Multiset.count_eq_zero.mpr hnot, Multiset.count_eq_one_of_mem B.nodup hx]
  · have hmem : x ∈ Finset.univ \ B := by simp [hx]
    rw [Multiset.count_eq_one_of_mem (Finset.univ \ B).nodup hmem,
      Multiset.count_eq_zero.mpr hx]

lemma deleteMemoryIndices_add_selected {M : ℕ} {g : P.Group} (z : P.Memory g)
    (S : Finset (Fin M)) (f : {idx : Fin M // idx ∈ S} → Fin z.card)
    (hf : Function.Injective f) :
    deleteMemoryIndices z (Finset.univ.image f) +
      (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map
        (fun idx => memoryEntry z (f idx)) = z := by
  rw [deleteMemoryIndices_eq_map]
  have himg : (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map f =
      (Finset.univ.image f).val := by
    symm
    exact Finset.image_val_of_injOn hf.injOn
  have hmap : (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map
      (fun idx => memoryEntry z (f idx)) =
      (Finset.univ.image f).val.map (memoryEntry z) := by
    rw [← himg, Multiset.map_map]
    rfl
  rw [hmap, ← Multiset.map_add, sdiff_val_add_val, memoryEntry_enumeration]

/-- If a valid retrieval map `f_g` exists for `(s_g, t_g)`, then `s_g` and `t_g` decompose
over the surviving multiset `u_g = deleteMemoryIndices s_g (image f_g)` and `s_g` is
uniquely determined by `(t_g, delta, a_g, b_g, B_g, A_g)`. -/
lemma valid_bigGroup_decomp (delta : ℤ) (g : P.BigGroup)
    (a_g b_g : Fin (J + F.ell) → P.Prime g.val)
    (s_g t_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin s_g.card)
    (hinj : Function.Injective f_g)
    (hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
      (memoryEntry s_g (f_g idx)).1 = b_g idx.val ∧
      (memoryEntry s_g (f_g idx)).2 + (delta : ZMod (memoryEntry s_g (f_g idx)).1.val) = 0)
    (ht_eq : t_g = translateMemory delta
      (deleteMemoryIndices s_g (Finset.univ.image f_g) + storedMemory a_g B_g)) :
    let u_g := deleteMemoryIndices s_g (Finset.univ.image f_g)
    let w_A : Fin (J + F.ell) → P.Particle g.val :=
      fun idx => ⟨b_g idx, -(delta : ZMod (b_g idx).val)⟩
    let w_B : Fin (J + F.ell) → P.Particle g.val :=
      fun idx => ⟨a_g idx, (delta : ZMod (a_g idx).val)⟩
    f_g ∈ retrievalFibre s_g A_g w_A ∧
    s_g = u_g + A_g.val.map w_A ∧
    t_g = translateMemory delta u_g + B_g.val.map w_B ∧
    u_g = translateMemory (-delta) t_g - storedMemory a_g B_g ∧
    s_g = (translateMemory (-delta) t_g - storedMemory a_g B_g) + A_g.val.map w_A := by
  intro u_g w_A w_B
  have hentry : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
      memoryEntry s_g (f_g idx) = w_A idx.val := by
    intro idx
    rcases hret idx with ⟨h1, h2⟩
    rcases hp : memoryEntry s_g (f_g idx) with ⟨p, r⟩
    rw [hp] at h1 h2
    dsimp only [] at h1 h2
    subst h1
    have hr : r = -(delta : ZMod (b_g idx.val).val) := eq_neg_of_add_eq_zero_left h2
    subst hr
    rfl
  have hf_mem : f_g ∈ retrievalFibre s_g A_g w_A := by
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hinj, hentry⟩
  have hs_eq : s_g = u_g + A_g.val.map w_A := by
    have hdel := deleteMemoryIndices_add_selected s_g A_g f_g hinj
    have hmap : (Finset.univ : Finset {idx : Fin (J + F.ell) // idx ∈ A_g}).val.map
        (fun idx => memoryEntry s_g (f_g idx)) = A_g.val.map w_A := by
      rw [Multiset.map_congr rfl (fun idx _ => hentry idx)]
      exact subtype_univ_map_eq A_g w_A
    rw [hmap] at hdel
    exact hdel.symm
  have ht_decomp : t_g = translateMemory delta u_g + B_g.val.map w_B := by
    rw [ht_eq, translateMemory_add, translateMemory_storedMemory]
  have hu_eq : u_g = translateMemory (-delta) t_g - storedMemory a_g B_g := by
    have h1 := congrArg (translateMemory (-delta)) ht_eq
    rw [translateMemory_neg_cancel] at h1
    rw [h1, Multiset.add_sub_cancel_right]
  refine ⟨hf_mem, hs_eq, ht_decomp, hu_eq, ?_⟩
  rw [← hu_eq, hs_eq]

/-- Active-label product identity when `a_g` and `b_g` agree on shared slots and
`A_g, B_g` avoid shared slots. -/
lemma active_fresh_prod_swap (F : FixedData) (n : ℕ)
    (ν : Pattern P J F.ell m) (g : P.BigGroup)
    (a_g b_g : Fin (J + F.ell) → P.Prime g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (hB : ∀ idx ∈ B_g, ¬ ν.shared g.val idx)
    (hA : ∀ idx ∈ A_g, ¬ ν.shared g.val idx)
    (hsh : ∀ idx : Fin (J + F.ell), ν.shared g.val idx → a_g idx = b_g idx) :
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
      (∏ idx ∈ A_g, tiltedMu F P n g.val (b_g idx)) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) =
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      (∏ idx ∈ B_g, tiltedMu F P n g.val (a_g idx)) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
  have hcombine : ∀ (c_g : Fin (J + F.ell) → P.Prime g.val) (S_g : Finset (Fin (J + F.ell))),
      (∀ idx ∈ S_g, ¬ ν.shared g.val idx) →
      (∏ idx ∈ S_g, tiltedMu F P n g.val (c_g idx)) *
        (∏ idx : Fin (J + F.ell),
          if ν.shared g.val idx ∨ idx ∈ S_g then 1 else tiltedMu F P n g.val (c_g idx)) =
      ∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx then 1 else tiltedMu F P n g.val (c_g idx) := by
    intro c_g S_g hS
    have hprod_S : (∏ idx ∈ S_g, tiltedMu F P n g.val (c_g idx)) =
        ∏ idx : Fin (J + F.ell), if idx ∈ S_g then tiltedMu F P n g.val (c_g idx) else 1 := by
      rw [← Finset.prod_filter, Finset.filter_univ_mem]
    rw [hprod_S, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro idx _
    by_cases hm : idx ∈ S_g
    · have hnsh : ¬ ν.shared g.val idx := hS idx hm
      simp [hm, hnsh]
    · by_cases hsh_idx : ν.shared g.val idx <;> simp [hm, hsh_idx]
  rw [mul_assoc, hcombine b_g A_g hA, mul_assoc, hcombine a_g B_g hB,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro idx _
  by_cases hsh_idx : ν.shared g.val idx
  · simp [hsh_idx, hsh idx hsh_idx]
  · simp [hsh_idx, mul_comm]

/-- Ratio bound between `(P.V g.val) ^ (-(A_g.card : ℤ))` and `(P.V g.val) ^ (-(B_g.card : ℤ))`. -/
def colRevConst (F : FixedData) (m : ℕ) : ℝ :=
  max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * max 1 ((F.vMax) ^ (F.ell + m))

lemma colRevConst_ge_one (F : FixedData) (m : ℕ) : 1 ≤ colRevConst F m := by
  unfold colRevConst
  have h1 : 1 ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) := le_max_left _ _
  have h2 : 1 ≤ max 1 ((F.vMax) ^ (F.ell + m)) := le_max_left _ _
  calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * max 1 ((F.vMax) ^ (F.ell + m)) :=
      mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)

lemma colRevConst_pos (F : FixedData) (m : ℕ) : 0 < colRevConst F m :=
  lt_of_lt_of_le zero_lt_one (colRevConst_ge_one F m)

lemma groupMemoryMass_nonneg (F : FixedData) (n : ℕ) {g : P.Group}
    (htilted : ∀ p : P.Prime g, 0 ≤ tiltedMu F P n g p) (z : P.Memory g) :
    0 ≤ P.groupMemoryMass F n g z := by
  rw [groupMemoryMass_eq_div_multFact]
  apply div_nonneg _ (multFact_pos z).le
  refine Multiset.prod_nonneg ?_
  intro r hr
  rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩
  exact htilted p.1

lemma V_zpow_swap_le (ν : Pattern P J F.ell m) (g : P.BigGroup)
    (hVlo : F.vMin ≤ P.V g.val) (hVhi : P.V g.val ≤ F.vMax)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (hB : ∀ idx ∈ B_g, ¬ ν.shared g.val idx)
    (hA : ∀ idx ∈ A_g, ¬ ν.shared g.val idx) :
    (P.V g.val) ^ (-(A_g.card : ℤ)) ≤
      colRevConst F m * (P.V g.val) ^ (-(B_g.card : ℤ)) := by
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
  have hB_card : B_g.card ≤ F.ell + m := prom_card_le ν g B_g hB
  have hA_card : A_g.card ≤ F.ell + m := prom_card_le ν g A_g hA
  have hA_le : (P.V g.val) ^ (-(A_g.card : ℤ)) ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) := by
    calc (P.V g.val) ^ (-(A_g.card : ℤ))
        ≤ ((P.V g.val)⁻¹) ^ A_g.card := by rw [zpow_neg, zpow_natCast, inv_pow]
      _ ≤ (F.vMin⁻¹) ^ A_g.card :=
          pow_le_pow_left₀ (inv_nonneg.mpr hVpos.le) (inv_anti₀ F.vMin_pos hVlo) _
      _ ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) := by
          rcases le_or_gt (F.vMin⁻¹) 1 with hle1 | hgt1
          · exact le_trans (pow_le_one₀ (inv_nonneg.mpr F.vMin_pos.le) hle1) (le_max_left _ _)
          · exact le_trans (pow_le_pow_right₀ hgt1.le hA_card) (le_max_right _ _)
  have hB_le : (P.V g.val) ^ (B_g.card : ℤ) ≤ max 1 ((F.vMax) ^ (F.ell + m)) := by
    rw [zpow_natCast]
    calc (P.V g.val) ^ B_g.card
        ≤ (F.vMax) ^ B_g.card := pow_le_pow_left₀ hVpos.le hVhi _
      _ ≤ max 1 ((F.vMax) ^ (F.ell + m)) := by
          rcases le_or_gt F.vMax 1 with hle1 | hgt1
          · exact le_trans (pow_le_one₀ (le_trans hVpos.le hVhi) hle1) (le_max_left _ _)
          · exact le_trans (pow_le_pow_right₀ hgt1.le hB_card) (le_max_right _ _)
  have hB_pos : 0 < (P.V g.val) ^ (-(B_g.card : ℤ)) := zpow_pos hVpos _
  have hB_cancel : (P.V g.val) ^ (B_g.card : ℤ) * (P.V g.val) ^ (-(B_g.card : ℤ)) = 1 := by
    rw [← zpow_add₀ (ne_of_gt hVpos), add_neg_cancel, zpow_zero]
  calc (P.V g.val) ^ (-(A_g.card : ℤ))
      = (P.V g.val) ^ (-(A_g.card : ℤ)) *
          ((P.V g.val) ^ (B_g.card : ℤ) * (P.V g.val) ^ (-(B_g.card : ℤ))) := by
        rw [hB_cancel, mul_one]
    _ = ((P.V g.val) ^ (-(A_g.card : ℤ)) * (P.V g.val) ^ (B_g.card : ℤ)) *
          (P.V g.val) ^ (-(B_g.card : ℤ)) := by ring
    _ ≤ colRevConst F m * (P.V g.val) ^ (-(B_g.card : ℤ)) := by
        apply mul_le_mul_of_nonneg_right _ hB_pos.le
        unfold colRevConst
        exact mul_le_mul hA_le hB_le (zpow_nonneg hVpos.le _)
          (le_trans zero_le_one (le_max_left _ _))

/-- Per-big-group factorial reversal inequality:
when a valid retrieval map `f₀` exists for `(s_g, t_g)`, multiplying `(retrievalFibre s_g A_g w_A).card`
by the source big-group mass and forward big-group edge weight is bounded by `colRevConst F m`
times the target big-group mass times the sum over reversed retrieval maps `f'_g` of
`bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g`. -/
lemma col_bigGroup_reversal_le (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (hVlo : F.vMin ≤ P.V g.val) (hVhi : P.V g.val ≤ F.vMax)
    (htilted_nn : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (a_g b_g : Fin (J + F.ell) → P.Prime g.val)
    (s_g t_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f₀ : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin s_g.card)
    (hB : ∀ idx ∈ B_g, ¬ ν.shared g.val idx)
    (hA : ∀ idx ∈ A_g, ¬ ν.shared g.val idx)
    (hsh : ∀ idx : Fin (J + F.ell), ν.shared g.val idx → a_g idx = b_g idx)
    (hinj : Function.Injective f₀)
    (hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
      (memoryEntry s_g (f₀ idx)).1 = b_g idx.val ∧
      (memoryEntry s_g (f₀ idx)).2 + (delta : ZMod (memoryEntry s_g (f₀ idx)).1.val) = 0)
    (ht_eq : t_g = translateMemory delta
      (deleteMemoryIndices s_g (Finset.univ.image f₀) + storedMemory a_g B_g)) :
    let w_A : Fin (J + F.ell) → P.Particle g.val :=
      fun idx => ⟨b_g idx, -(delta : ZMod (b_g idx).val)⟩
    ((retrievalFibre s_g A_g w_A).card : ℝ) *
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
      P.groupMemoryMass F n g.val s_g *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) *
      (P.V g.val) ^ (-(A_g.card : ℤ)) *
      r.rho ^ (zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card) ≤
    colRevConst F m *
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      P.groupMemoryMass F n g.val t_g *
      ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ B_g} → Fin t_g.card,
        if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then
          bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g
        else 0 := by
  intro w_A
  set u_g := deleteMemoryIndices s_g (Finset.univ.image f₀)
  let w_B : Fin (J + F.ell) → P.Particle g.val :=
    fun idx => ⟨a_g idx, (delta : ZMod (a_g idx).val)⟩
  obtain ⟨_, hs_eq, ht_decomp, _, _⟩ :=
    valid_bigGroup_decomp delta g a_g b_g s_g t_g B_g A_g f₀ hinj hret ht_eq
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
  have hrev_s : ((retrievalFibre s_g A_g w_A).card : ℝ) * P.groupMemoryMass F n g.val s_g =
      P.groupMemoryMass F n g.val u_g * ∏ idx ∈ A_g, tiltedMu F P n g.val (b_g idx) := by
    have h := retrievalFibre_card_mul_groupMemoryMass F n u_g A_g w_A
    have h1 : (retrievalFibre s_g A_g w_A).card =
        (retrievalFibre (u_g + A_g.val.map w_A) A_g w_A).card :=
      congrArg (fun m => (retrievalFibre m A_g w_A).card) hs_eq
    rw [h1]
    conv_lhs => rw [hs_eq]
    exact h
  have hrev_t : ((retrievalFibre t_g B_g w_B).card : ℝ) * P.groupMemoryMass F n g.val t_g =
      P.groupMemoryMass F n g.val u_g * ∏ idx ∈ B_g, tiltedMu F P n g.val (a_g idx) := by
    have h := retrievalFibre_card_mul_groupMemoryMass F n (translateMemory delta u_g) B_g w_B
    have h1 : (retrievalFibre t_g B_g w_B).card =
        (retrievalFibre (translateMemory delta u_g + B_g.val.map w_B) B_g w_B).card :=
      congrArg (fun m => (retrievalFibre m B_g w_B).card) ht_decomp
    rw [h1]
    conv_lhs => rw [ht_decomp]
    rw [h, groupMemoryMass_translateMemory]
  have hswap := active_fresh_prod_swap F n ν g a_g b_g B_g A_g hB hA hsh
  have hmass_eq : ((retrievalFibre s_g A_g w_A).card : ℝ) *
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
      P.groupMemoryMass F n g.val s_g *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) =
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      P.groupMemoryMass F n g.val t_g *
      ((retrievalFibre t_g B_g w_B).card : ℝ) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
    calc ((retrievalFibre s_g A_g w_A).card : ℝ) *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
          P.groupMemoryMass F n g.val s_g *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
        = (((retrievalFibre s_g A_g w_A).card : ℝ) * P.groupMemoryMass F n g.val s_g) *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) := by ring
      _ = P.groupMemoryMass F n g.val u_g *
          ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
            (∏ idx ∈ A_g, tiltedMu F P n g.val (b_g idx)) *
            (∏ idx : Fin (J + F.ell),
              if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))) := by
        rw [hrev_s]
        ring
      _ = (P.groupMemoryMass F n g.val u_g * ∏ idx ∈ B_g, tiltedMu F P n g.val (a_g idx)) *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
        rw [hswap]
        ring
      _ = (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g *
          ((retrievalFibre t_g B_g w_B).card : ℝ) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
        rw [← hrev_t]
        ring
  have hV_swap := V_zpow_swap_le ν g hVlo hVhi B_g A_g hB hA
  have hfibre_term : ∀ f'_g ∈ retrievalFibre t_g B_g w_B,
      bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g ∧
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
      (P.V g.val) ^ (-(B_g.card : ℤ)) *
      r.rho ^ (zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card) =
      bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g := by
    intro f'_g hf'_g
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hf'_g
    obtain ⟨hf'_inj, hf'_val⟩ := hf'_g
    have hval : bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g := by
      refine ⟨hA, hB, fun j hj => hsh (ν.slot j) ⟨j, rfl, hj⟩, fun idx => ?_⟩
      have he := hf'_val idx
      rw [he]
      dsimp [w_B]
      refine ⟨rfl, ?_⟩
      push_cast
      exact add_neg_cancel _
    have hdel_t : deleteMemoryIndices t_g (Finset.univ.image f'_g) =
        translateMemory delta u_g := by
      have h1 := deleteMemoryIndices_add_selected t_g B_g f'_g hf'_inj
      have hmap : (Finset.univ : Finset {idx : Fin (J + F.ell) // idx ∈ B_g}).val.map
          (fun idx => memoryEntry t_g (f'_g idx)) = B_g.val.map w_B := by
        rw [Multiset.map_congr rfl (fun idx _ => hf'_val idx)]
        exact subtype_univ_map_eq B_g w_B
      rw [hmap] at h1
      exact add_right_cancel (h1.trans ht_decomp)
    have hmem_s : translateMemory (-delta)
        (deleteMemoryIndices t_g (Finset.univ.image f'_g) + storedMemory b_g A_g) = s_g := by
      rw [hdel_t, translateMemory_add, translateMemory_neg_cancel,
        translateMemory_storedMemory]
      simp only [Int.cast_neg]
      exact hs_eq.symm
    refine ⟨hval, ?_⟩
    unfold bigGroupWeight
    rw [hmem_s]
  have hfibre_sum_le : ((retrievalFibre t_g B_g w_B).card : ℝ) *
      ((∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
      (P.V g.val) ^ (-(B_g.card : ℤ)) *
      r.rho ^ (zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card)) ≤
      ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ B_g} → Fin t_g.card,
        if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then
          bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g
        else 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    have hsub_eq : (∑ f'_g ∈ retrievalFibre t_g B_g w_B,
        ((∏ idx : Fin (J + F.ell),
          if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
        (P.V g.val) ^ (-(B_g.card : ℤ)) *
        r.rho ^ (zeroMemoryIndices s_g).card *
        (r.v ^ A_g.card / r.v ^ B_g.card))) =
        ∑ f'_g ∈ retrievalFibre t_g B_g w_B,
          if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then
            bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g
          else 0 := by
      apply Finset.sum_congr rfl
      intro f'_g hf'_g
      obtain ⟨hval, hwt⟩ := hfibre_term f'_g hf'_g
      rw [if_pos hval, hwt]
    rw [hsub_eq]
    apply Finset.sum_le_univ_sum_of_nonneg
    intro f'_g
    split_ifs
    · exact bigGroupWeight_nonneg F r n ν (-delta) g hVpos htilted_nn _ _ _ _ _ _
    · exact le_refl 0
  have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
  have hP_t_nn : 0 ≤ (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      P.groupMemoryMass F n g.val t_g :=
    mul_nonneg (Finset.prod_nonneg (fun idx _ => htilted_nn _))
      (groupMemoryMass_nonneg F n htilted_nn t_g)
  have hrest_nn : 0 ≤ ((retrievalFibre t_g B_g w_B).card : ℝ) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
      r.rho ^ (zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card) := by
    apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg (Nat.cast_nonneg _)
        apply Finset.prod_nonneg (fun idx _ => ?_)
        split_ifs
        · exact zero_le_one
        · exact htilted_nn _
      · exact pow_nonneg r.rho_pos.le _
    · exact div_nonneg (pow_nonneg hvpos.le _) (pow_nonneg hvpos.le _)
  calc ((retrievalFibre s_g A_g w_A).card : ℝ) *
        (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
        P.groupMemoryMass F n g.val s_g *
        (∏ idx : Fin (J + F.ell),
          if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) *
        (P.V g.val) ^ (-(A_g.card : ℤ)) *
        r.rho ^ (zeroMemoryIndices s_g).card *
        (r.v ^ A_g.card / r.v ^ B_g.card)
      = ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g) *
        ((((retrievalFibre t_g B_g w_B).card : ℝ) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
          r.rho ^ (zeroMemoryIndices s_g).card *
          (r.v ^ A_g.card / r.v ^ B_g.card)) *
          (P.V g.val) ^ (-(A_g.card : ℤ))) := by
        rw [hmass_eq]
        ring
    _ ≤ ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g) *
        ((((retrievalFibre t_g B_g w_B).card : ℝ) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
          r.rho ^ (zeroMemoryIndices s_g).card *
          (r.v ^ A_g.card / r.v ^ B_g.card)) *
          (colRevConst F m * (P.V g.val) ^ (-(B_g.card : ℤ)))) := by
        apply mul_le_mul_of_nonneg_left _ hP_t_nn
        exact mul_le_mul_of_nonneg_left hV_swap hrest_nn
    _ = colRevConst F m *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g *
          (((retrievalFibre t_g B_g w_B).card : ℝ) *
            ((∏ idx : Fin (J + F.ell),
              if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
            (P.V g.val) ^ (-(B_g.card : ℤ)) *
            r.rho ^ (zeroMemoryIndices s_g).card *
            (r.v ^ A_g.card / r.v ^ B_g.card))) := by ring
    _ ≤ colRevConst F m *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g *
          ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ B_g} → Fin t_g.card,
            if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then
              bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g
            else 0 := by
        apply mul_le_mul_of_nonneg_left hfibre_sum_le
        have h1 : colRevConst F m *
            (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
            P.groupMemoryMass F n g.val t_g =
            colRevConst F m *
            ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
              P.groupMemoryMass F n g.val t_g) := by ring
        rw [h1]
        exact mul_nonneg (colRevConst_pos F m).le hP_t_nn

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.ColBound
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

lemma card_le_of_valid (s t b c : ℕ) (M : ℕ) (hb : b ≤ M) (hc : c ≤ M)
    (h : t = s - b + c) : s ≤ t + M := by
  omega

lemma source_card_bound (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (h : edgeChoiceValid A .all i s t c) (g : P.BigGroup) :
    (s.2.2 g).card ≤ (t.2.2 g).card + (J + F.ell) := by
  have h2 : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
      (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 := by
    simpa [edgeChoiceValid] using h.1
  have hcard := rawEdgeValid_memory_card A (A.pattern c.2.2.1) (edgeForward i)
    c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 h2 g
  -- hcard : (permute t).2.2 g card = (permute s).2.2 g card - ... + ...
  -- permute preserves memories definitionally
  have ht : ((permuteActive c.2.1 t).2.2 g).card = (t.2.2 g).card := rfl
  have hs : ((permuteActive c.1 s).2.2 g).card = (s.2.2 g).card := rfl
  rw [ht, hs] at hcard
  -- B, C cards ≤ J+ell
  have hb : (c.2.2.2.2.2.1 g).card ≤ J + F.ell := by
    calc (c.2.2.2.2.2.1 g).card ≤ Fintype.card (Fin (J + F.ell)) := Finset.card_le_univ _
      _ = J + F.ell := Fintype.card_fin _
  have hc : (c.2.2.2.2.1 g).card ≤ J + F.ell := by
    calc (c.2.2.2.2.1 g).card ≤ Fintype.card (Fin (J + F.ell)) := Finset.card_le_univ _
      _ = J + F.ell := Fintype.card_fin _
  -- hcard : tcard = scard - bcard + ccard
  exact card_le_of_valid _ _ _ _ _ hb hc hcard

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.ColFinite
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

-- Column valid set is finite via bounded memories.
lemma col_valid_set_finite (A : Model F P J m) {n : ℕ} (i : Fin n)
    (t : P.MemoryState (J + F.ell)) :
    Set.Finite {s : P.MemoryState (J + F.ell) | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} := by
  classical
  let bound : (g : P.BigGroup) → ℕ := fun g => (t.2.2 g).card + (J + F.ell)
  have hmem_fin : ∀ g : P.BigGroup, Set.Finite {z : P.Memory (g : P.Group) | z.card ≤ bound g} := by
    intro g
    exact finite_multiset_bounded (P.Particle (g : P.Group)) (bound g)
  have hpi : Set.Finite (Set.univ.pi (fun g : P.BigGroup => {z : P.Memory (g : P.Group) | z.card ≤ bound g})) :=
    Set.Finite.pi (fun g => hmem_fin g)
  have hsmall : Set.Finite (Set.univ : Set P.SmallResidues) := Set.finite_univ
  have hlabels : Set.Finite (Set.univ : Set (P.Labels (J + F.ell))) := Set.finite_univ
  have hprod_labels : Set.Finite ((Set.univ : Set (P.Labels (J + F.ell))) ×ˢ (Set.univ.pi (fun g : P.BigGroup => {z : P.Memory (g : P.Group) | z.card ≤ bound g}))) :=
    hlabels.prod hpi
  have hprod : Set.Finite ((Set.univ : Set P.SmallResidues) ×ˢ ((Set.univ : Set (P.Labels (J + F.ell))) ×ˢ (Set.univ.pi (fun g : P.BigGroup => {z : P.Memory (g : P.Group) | z.card ≤ bound g})))) :=
    hsmall.prod hprod_labels
  have hsub : {s : P.MemoryState (J + F.ell) | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} ⊆
      (Set.univ : Set P.SmallResidues) ×ˢ ((Set.univ : Set (P.Labels (J + F.ell))) ×ˢ (Set.univ.pi (fun g : P.BigGroup => {z : P.Memory (g : P.Group) | z.card ≤ bound g}))) := by
    intro s hs
    obtain ⟨c, hc⟩ := hs
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_pi, Set.mem_setOf_eq, true_and] at ⊢
    intro g _
    have hb := source_card_bound A i s t c hc g
    simp only [bound] at hb ⊢
    exact hb
  exact hprod.subset hsub

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.ColSummable
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
 TransferChoice freshBigFactor
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

lemma col_kernel_support_subset (A : Model F P J m) {n : ℕ} (rho theta : ℝ) (i : Fin n)
    (t : P.MemoryState (J + F.ell)) :
    {s | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} ⊆
      {s | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} := by
  intro s hs
  simp only [Set.mem_setOf_eq] at hs ⊢
  rw [absKernel_eq] at hs
  have hfac := edgeSymmetryFactor_ne_zero P (J + F.ell)
  have hsum : (∑ c : EdgeChoice A s, if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) ≠ 0 := by
    intro h0
    apply hs
    rw [h0, mul_zero]
  by_contra hnone
  push Not at hnone
  have hall : ∀ c : EdgeChoice A s, (if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    intro c
    have hn := hnone c
    simp [hn]
  have hsum0 : (∑ c : EdgeChoice A s, if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    simp [hall]
  exact hsum hsum0

lemma col_kernel_set_finite (A : Model F P J m) {n : ℕ} (rho theta : ℝ) (i : Fin n)
    (t : P.MemoryState (J + F.ell)) :
    Set.Finite {s | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} := by
  exact (col_valid_set_finite A i t).subset (col_kernel_support_subset A rho theta i t)

lemma col_summable (F : FixedData) (r : MemoryParameters F)
    (A : Model F P J m) (n : ℕ) (theta : ℝ) (i : Fin n)
    (t : P.MemoryState (J + F.ell)) :
    Summable (fun s => P.memoryMass F J n s * ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s) := by
  classical
  have hfin := col_kernel_set_finite A r.rho theta i t
  have hsup : Function.support (fun s => P.memoryMass F J n s * ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s) ⊆
      {s | absoluteMemoryEdgeKernel A n r.rho theta i .all s t ≠ 0} := by
    intro s hs
    simp only [Function.support, Set.mem_setOf_eq] at hs ⊢
    intro h0
    apply hs
    rw [h0]
    simp
  have hfin2 : Function.HasFiniteSupport (fun s => P.memoryMass F J n s * ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s) :=
    hfin.subset hsup
  exact summable_of_hasFiniteSupport hfin2

end Erdos821.P3Edge

end
end
