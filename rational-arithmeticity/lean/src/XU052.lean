module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import Mathlib.Algebra.Order.Field.GeomSum
public import XU012
public import XU046
public import XU050
public import XU051
public import XUCommon

@[expose] public section

-- Source module Erdos821.P3Rows.GhostRows
section
noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

universe u v

private def PiProdSummableProp (ι : Type u) [Fintype ι] : Prop :=
  ∀ (β : ι → Type v) (f : (i : ι) → β i → ℝ),
    (∀ i x, 0 ≤ f i x) → (∀ i, Summable (f i)) →
      Summable (fun x : (i : ι) → β i => ∏ i, f i (x i))

set_option maxHeartbeats 1000000 in
private theorem piProdSummable {ι : Type u} [Fintype ι]
    (β : ι → Type v) (f : (i : ι) → β i → ℝ)
    (h0 : ∀ i x, 0 ≤ f i x) (hs : ∀ i, Summable (f i)) :
    Summable (fun x : (i : ι) → β i => ∏ i, f i (x i)) := by
  classical
  refine Fintype.induction_empty_option
    (P := PiProdSummableProp) ?_ ?_ ?_ ι β f h0 hs
  · intro α γ _ e h γfam g hg0 hgs
    letI : Fintype α := Fintype.ofEquiv γ e.symm
    let αfam : α → Type v := fun a => γfam (e a)
    let g' : (a : α) → αfam a → ℝ := fun a x => g (e a) x
    have hα := h αfam g' (by intro a x; exact hg0 (e a) x)
      (by intro a; exact hgs (e a))
    let E : ((b : γ) → γfam b) ≃ ((a : α) → αfam a) :=
      Equiv.piCongrLeft' γfam e.symm
    have hcomp : Summable (fun x : (b : γ) → γfam b =>
        ∏ a : α, g' a (E x a)) := (E.summable_iff).2 hα
    have hterm (x : (b : γ) → γfam b) :
        (∏ a : α, g' a (E x a)) = ∏ b : γ, g b (x b) := by
      apply Fintype.prod_equiv e
      intro a
      simp [g', E, Equiv.piCongrLeft']
    convert hcomp using 1
    funext x
    exact (hterm x).symm
  · intro β f h0 hs
    exact summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  · intro α _ ih β f h0 hs
    let β' : α → Type v := fun a => β (some a)
    let f' : (a : α) → β' a → ℝ := fun a x => f (some a) x
    have hrest : Summable (fun y : (a : α) → β' a => ∏ a, f' a (y a)) :=
      ih β' f' (by intro a x; exact h0 (some a) x)
        (by intro a; exact hs (some a))
    let E : ((o : Option α) → β o) ≃ β none × ((a : α) → β (some a)) :=
      Equiv.piOptionEquivProd
    have hnonneg : ∀ p : β none × ((a : α) → β (some a)),
        0 ≤ f none p.1 * ∏ a, f' a (p.2 a) := by
      intro p
      exact mul_nonneg (h0 none p.1)
        (Finset.prod_nonneg fun a _ => h0 (some a) (p.2 a))
    have hrows : ∀ x : β none, Summable (fun y : (a : α) → β (some a) =>
        f none x * ∏ a, f' a (y a)) := by
      intro x
      exact hrest.mul_left (f none x)
    have houter : Summable (fun x : β none =>
        ∑' y : (a : α) → β (some a), f none x * ∏ a, f' a (y a)) := by
      have heq (x : β none) :
          (∑' y : (a : α) → β (some a), f none x * ∏ a, f' a (y a)) =
            f none x * ∑' y : (a : α) → β (some a), ∏ a, f' a (y a) :=
        hrest.tsum_mul_left (f none x)
      simpa only [heq] using
        (hs none).mul_right (∑' y : (a : α) → β (some a), ∏ a, f' a (y a))
    have hprod : Summable (fun p : β none × ((a : α) → β (some a)) =>
        f none p.1 * ∏ a, f' a (p.2 a)) :=
      (summable_prod_of_nonneg hnonneg).2 ⟨hrows, houter⟩
    have hcomp : Summable (fun x : (o : Option α) → β o =>
        f none (x none) * ∏ a, f' a (x (some a))) := (E.summable_iff).2 hprod
    have hterm (x : (o : Option α) → β o) :
        (∏ o : Option α, f o (x o)) = f none (x none) * ∏ a : α, f' a (x (some a)) := by
      simp [f']
    convert hcomp using 1
    funext x
    exact hterm x

private def PiProdTsumProp (ι : Type u) [Fintype ι] : Prop :=
  ∀ (β : ι → Type v) (f : (i : ι) → β i → ℝ),
    (∀ i x, 0 ≤ f i x) → (∀ i, Summable (f i)) →
      Summable (fun x : (i : ι) → β i => ∏ i, f i (x i)) ∧
        (∑' x : (i : ι) → β i, ∏ i, f i (x i)) = ∏ i, ∑' x, f i x

set_option maxHeartbeats 1000000 in
private theorem piProdTsum {ι : Type u} [Fintype ι]
    (β : ι → Type v) (f : (i : ι) → β i → ℝ)
    (h0 : ∀ i x, 0 ≤ f i x) (hs : ∀ i, Summable (f i)) :
    Summable (fun x : (i : ι) → β i => ∏ i, f i (x i)) ∧
      (∑' x : (i : ι) → β i, ∏ i, f i (x i)) = ∏ i, ∑' x, f i x := by
  classical
  refine Fintype.induction_empty_option
    (P := PiProdTsumProp) ?_ ?_ ?_ ι β f h0 hs
  · intro α γ _ e h γfam g hg0 hgs
    letI : Fintype α := Fintype.ofEquiv γ e.symm
    let αfam : α → Type v := fun a => γfam (e a)
    let g' : (a : α) → αfam a → ℝ := fun a x => g (e a) x
    have hα := h αfam g' (by intro a x; exact hg0 (e a) x)
      (by intro a; exact hgs (e a))
    let E : ((b : γ) → γfam b) ≃ ((a : α) → αfam a) :=
      Equiv.piCongrLeft' γfam e.symm
    have hcomp : Summable (fun x : (b : γ) → γfam b =>
        ∏ a : α, g' a (E x a)) := (E.summable_iff).2 hα.1
    have hterm (x : (b : γ) → γfam b) :
        (∏ a : α, g' a (E x a)) = ∏ b : γ, g b (x b) := by
      apply Fintype.prod_equiv e
      intro a
      simp [g', E, Equiv.piCongrLeft']
    constructor
    · convert hcomp using 1
      funext x
      exact (hterm x).symm
    · calc
        (∑' x : (b : γ) → γfam b, ∏ b : γ, g b (x b)) =
            ∑' x : (b : γ) → γfam b, ∏ a : α, g' a (E x a) := by
              apply tsum_congr
              intro x
              exact (hterm x).symm
        _ = ∑' y : (a : α) → αfam a, ∏ a : α, g' a (y a) :=
              E.tsum_eq (fun y : (a : α) → αfam a => ∏ a : α, g' a (y a))
        _ = ∏ a : α, ∑' x : αfam a, g' a x := hα.2
        _ = ∏ b : γ, ∑' x : γfam b, g b x := by
              apply Fintype.prod_equiv e
              intro a
              rfl
  · intro β f h0 hs
    have hfin : Summable (fun x : (i : PEmpty) → β i => ∏ i, f i (x i)) :=
      summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
    constructor
    · exact hfin
    · simp [tsum_fintype]
  · intro α _ ih β f h0 hs
    let β' : α → Type v := fun a => β (some a)
    let f' : (a : α) → β' a → ℝ := fun a x => f (some a) x
    have hrest := ih β' f' (by intro a x; exact h0 (some a) x)
      (by intro a; exact hs (some a))
    let rest : ((a : α) → β (some a)) → ℝ := fun y => ∏ a, f' a (y a)
    let E : ((o : Option α) → β o) ≃ β none × ((a : α) → β (some a)) :=
      Equiv.piOptionEquivProd
    have hnonneg : ∀ p : β none × ((a : α) → β (some a)),
        0 ≤ f none p.1 * rest p.2 := by
      intro p
      exact mul_nonneg (h0 none p.1)
        (Finset.prod_nonneg fun a _ => h0 (some a) (p.2 a))
    have hrows : ∀ x : β none, Summable (fun y : (a : α) → β (some a) => f none x * rest y) := by
      intro x
      exact hrest.1.mul_left (f none x)
    have houter : Summable (fun x : β none => ∑' y : (a : α) → β (some a), f none x * rest y) := by
      have heq (x : β none) :
          (∑' y : (a : α) → β (some a), f none x * rest y) =
            f none x * ∑' y : (a : α) → β (some a), rest y :=
        hrest.1.tsum_mul_left (f none x)
      simpa only [heq] using
        (hs none).mul_right (∑' y : (a : α) → β (some a), rest y)
    have hprod : Summable (fun p : β none × ((a : α) → β (some a)) =>
        f none p.1 * rest p.2) :=
      (summable_prod_of_nonneg hnonneg).2 ⟨hrows, houter⟩
    have hcomp : Summable (fun x : (o : Option α) → β o =>
        f none (x none) * rest (fun a => x (some a))) := (E.summable_iff).2 hprod
    have hterm (x : (o : Option α) → β o) :
        (∏ o : Option α, f o (x o)) = f none (x none) * rest (fun a => x (some a)) := by
      simp [rest, f']
    constructor
    · convert hcomp using 1
      funext x
      exact hterm x
    · calc
        (∑' x : (o : Option α) → β o, ∏ o, f o (x o)) =
            ∑' x : (o : Option α) → β o, f none (x none) * rest (fun a => x (some a)) := by
              apply tsum_congr
              intro x
              exact hterm x
        _ = ∑' p : β none × ((a : α) → β (some a)), f none p.1 * rest p.2 :=
              E.tsum_eq (fun p : β none × ((a : α) → β (some a)) => f none p.1 * rest p.2)
        _ = ∑' x : β none, ∑' y : (a : α) → β (some a), f none x * rest y :=
              hprod.tsum_prod
        _ = (∑' x : β none, f none x) * (∑' y : (a : α) → β (some a), rest y) := by
              calc
                _ = ∑' x : β none, f none x * ∑' y : (a : α) → β (some a), rest y := by
                      apply tsum_congr
                      intro x
                      exact hrest.1.tsum_mul_left (f none x)
                _ = _ := (hs none).tsum_mul_right _
        _ = ∏ o : Option α, ∑' y, f o y := by
              have hrest' :
                  (∑' y : (a : α) → β (some a), rest y) =
                    ∏ a : α, ∑' y : β (some a), f (some a) y := by
                simpa [rest, f'] using hrest.2
              rw [hrest']
              simp

private theorem ghostBirthSeries_bound {α : Type*} [Fintype α]
    (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hμsum : (∑ a, μ a) ≤ 2)
    (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun c : Σ b : ℕ, Fin b → α =>
        x ^ c.1 / (c.1.factorial : ℝ) * ∏ i, μ (c.2 i)) ∧
      (∑' c : Σ b : ℕ, Fin b → α,
        x ^ c.1 / (c.1.factorial : ℝ) * ∏ i, μ (c.2 i)) ≤ Real.exp (2 * x) := by
  classical
  let f : (c : Σ b : ℕ, Fin b → α) → ℝ := fun c =>
    x ^ c.1 / (c.1.factorial : ℝ) * ∏ i, μ (c.2 i)
  have hf0 : ∀ c, 0 ≤ f c := by
    intro c
    apply mul_nonneg
    · exact div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun i _ => hμ (c.2 i)
  have hfiber (b : ℕ) : Summable (fun p : Fin b → α => f ⟨b, p⟩) :=
    summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  let S : ℝ := ∑ a, μ a
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => hμ a
  have hS : S ≤ 2 := hμsum
  have hsum (b : ℕ) :
      (∑' p : Fin b → α, f ⟨b, p⟩) = (x * S) ^ b / (b.factorial : ℝ) := by
    rw [tsum_fintype]
    simp only [f]
    calc
      (∑ p : Fin b → α, x ^ b / (b.factorial : ℝ) * ∏ i, μ (p i)) =
          (x ^ b / (b.factorial : ℝ)) * ∑ p : Fin b → α, ∏ i, μ (p i) := by
            rw [Finset.mul_sum]
      _ = (x * S) ^ b / (b.factorial : ℝ) := by
            rw [← Fintype.sum_pow μ b]
            dsimp [S]
            ring
  have houter : Summable (fun b : ℕ => ∑' p : Fin b → α, f ⟨b, p⟩) := by
    simpa only [hsum] using Real.summable_pow_div_factorial (x * S)
  have hsumma : Summable f :=
    (summable_sigma_of_nonneg hf0).2 ⟨hfiber, houter⟩
  have htotal :
      (∑' c : Σ b : ℕ, Fin b → α, f c) = Real.exp (x * S) := by
    calc
      (∑' c : Σ b : ℕ, Fin b → α, f c) =
          ∑' b : ℕ, ∑' p : Fin b → α, f ⟨b, p⟩ :=
            Summable.tsum_sigma' hfiber hsumma
      _ = ∑' b : ℕ, (x * S) ^ b / (b.factorial : ℝ) := by
            apply tsum_congr
            exact hsum
      _ = Real.exp (x * S) := by
            rw [Real.exp_eq_exp_ℝ]
            exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (x * S)).symm
  refine ⟨hsumma, ?_⟩
  rw [htotal]
  apply Real.exp_le_exp.mpr
  calc
    x * S ≤ x * 2 := mul_le_mul_of_nonneg_left hS hx
    _ = 2 * x := by ring

private theorem ghostDeletedPowerSum {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (a b : ℝ) :
    (∑ A : {A : Finset α // A ⊆ Z},
      b ^ A.1.card * a ^ (Z.card - A.1.card)) = (a + b) ^ Z.card := by
  classical
  let e : {A : Finset α // A ⊆ Z} ≃ {A : Finset α // A ∈ Z.powerset} :=
    Equiv.subtypeEquivRight (fun A => (Finset.mem_powerset (s := A) (t := Z)).symm)

  calc
    _ = ∑ A : {A : Finset α // A ∈ Z.powerset},
        b ^ A.1.card * a ^ (Z.card - A.1.card) := by
          apply Fintype.sum_equiv e
          intro A
          rfl
    _ = ∑ A ∈ Z.powerset, b ^ A.card * a ^ (Z.card - A.card) := by
          simpa using Finset.sum_attach Z.powerset
            (fun A : Finset α => b ^ A.card * a ^ (Z.card - A.card))
    _ = (a + b) ^ Z.card := by
          simpa [add_comm] using Finset.sum_pow_mul_eq_add_pow b a Z

private theorem ghostDeletionFactor_bound {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (N : ℕ) (hZN : Z.card ≤ N) (a b v : ℝ)
    (hv : 0 < v) (hx0 : 0 ≤ a + b / v) (hx1 : a + b / v ≤ 1) :
    (∑' A : {A : Finset α // A ⊆ Z},
      a ^ (Z.card - A.1.card) * b ^ A.1.card * v ^ (N - A.1.card)) ≤ v ^ N := by
  classical
  have hsum : Summable (fun A : {A : Finset α // A ⊆ Z} =>
      a ^ (Z.card - A.1.card) * b ^ A.1.card * v ^ (N - A.1.card)) :=
    summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  rw [tsum_fintype]
  calc
    (∑ A : {A : Finset α // A ⊆ Z},
        a ^ (Z.card - A.1.card) * b ^ A.1.card * v ^ (N - A.1.card)) =
        v ^ N * ∑ A : {A : Finset α // A ⊆ Z},
          (b / v) ^ A.1.card * a ^ (Z.card - A.1.card) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro A hA
            have hAle : A.1.card ≤ N := (Finset.card_le_card A.2).trans hZN
            have hvpow : v ^ (N - A.1.card) = v ^ N * (v ^ A.1.card)⁻¹ :=
              pow_sub₀ v (ne_of_gt hv) hAle
            rw [hvpow]
            ring_nf
    _ = v ^ N * (a + b / v) ^ Z.card := by
          rw [ghostDeletedPowerSum]
    _ ≤ v ^ N * 1 := by
          have hpown : ∀ n : ℕ, (a + b / v) ^ n ≤ 1 := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
                rw [pow_succ]
                calc
                  (a + b / v) ^ n * (a + b / v) ≤
                      (a + b / v) ^ n * 1 :=
                        mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 n)
                  _ ≤ 1 := by simpa using ih
          exact mul_le_mul_of_nonneg_left (hpown Z.card) (pow_nonneg hv.le N)
    _ = v ^ N := by ring

lemma visitQ_eq_q_or_sqrt (F : FixedData) (n : ℕ) (i : Fin (n + 1)) :
    visitQ F.q n i = F.q ∨ visitQ F.q n i = Real.sqrt F.q := by
  unfold visitQ
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma visitQ_pos (F : FixedData) (n : ℕ) (i : Fin (n + 1)) :
    0 < visitQ F.q n i := by
  rcases visitQ_eq_q_or_sqrt F n i with h | h
  · rw [h]; exact F.q_pos
  · rw [h]; exact Real.sqrt_pos.2 F.q_pos

lemma visitQ_lt_one (F : FixedData) (n : ℕ) (i : Fin (n + 1)) :
    visitQ F.q n i < 1 := by
  rcases visitQ_eq_q_or_sqrt F n i with h | h
  · rw [h]; exact F.q_lt
  · rw [h]
    by_contra hnot
    have hge : (1 : ℝ) ≤ Real.sqrt F.q := le_of_not_gt hnot
    have hs := Real.sq_sqrt (le_of_lt F.q_pos)
    have hp := mul_nonneg (Real.sqrt_nonneg F.q) (sub_nonneg.mpr hge)
    nlinarith [F.q_lt]

lemma eta_pos (F : FixedData) (n : ℕ) (i : Fin (n + 1)) :
    0 < eta F n i := by
  unfold eta
  linarith [visitQ_lt_one F n i]

lemma visitQ_memory_damping (F : FixedData) (r : MemoryParameters F)
    (n : ℕ) (i : Fin (n + 1)) :
    visitQ F.q n i / r.rho ^ (2 : ℕ) +
      2 * max 1 F.vMax * eta F n i / (r.rho * r.v) < 1 := by
  rcases visitQ_eq_q_or_sqrt F n i with h | h
  · simpa [eta, h] using r.damping F.q (Or.inl rfl)
  · simpa [eta, h] using r.damping (Real.sqrt F.q) (Or.inr rfl)

lemma rowsDeleteMemoryIndices_card {P : PrimeGroups} {g : P.Group}
    (z : P.Memory g) (A : Finset (Fin z.card)) :
    (deleteMemoryIndices z A).card = z.card - A.card := by
  classical
  unfold deleteMemoryIndices
  rw [Multiset.coe_card, List.length_map, Finset.length_toList]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
  simp

lemma rowsZeroBirthBatch_card {P : PrimeGroups} {g : P.Group} {b : ℕ}
    (p : Fin b → P.Prime g) : (zeroBirthBatch p).card = b := by
  simp [zeroBirthBatch]


variable {P : PrimeGroups}

abbrev GhostBirthBatch (g : P.BigGroup) := Σ b : ℕ, Fin b → P.Prime g.val

abbrev GhostDeletedChoice {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup) :=
  {A : Finset (Fin ((s.2.2 g).card)) // A ⊆ zeroMemoryIndices (s.2.2 g)}

abbrev GhostGroupTransition {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup) :=
  GhostDeletedChoice s g × GhostBirthBatch g

/-- A row transition before its target memory is grouped with other choices. -/
abbrev GhostTransition {M : ℕ} (s : P.MemoryState M) :=
  (g : P.BigGroup) → GhostGroupTransition s g

def ghostTransitionDeleted {M : ℕ} {s : P.MemoryState M}
    (c : GhostTransition s) (g : P.BigGroup) := (c g).1.1

def ghostTransitionBirths {M : ℕ} {s : P.MemoryState M}
    (c : GhostTransition s) (g : P.BigGroup) := (c g).2

def ghostTransitionTarget {M : ℕ} (s : P.MemoryState M)
    (c : GhostTransition s) : P.MemoryState M :=
  (s.1, s.2.1, fun g =>
    deleteMemoryIndices (s.2.2 g) (ghostTransitionDeleted c g) +
      zeroBirthBatch (ghostTransitionBirths c g).2)

lemma ghostTransitionTarget_card {M : ℕ} (s : P.MemoryState M)
    (c : GhostTransition s) (g : P.BigGroup) :
    ((ghostTransitionTarget s c).2.2 g).card =
      (s.2.2 g).card - (ghostTransitionDeleted c g).card +
        (ghostTransitionBirths c g).1 := by
  simp [ghostTransitionTarget, ghostTransitionDeleted, ghostTransitionBirths,
    rowsDeleteMemoryIndices_card, rowsZeroBirthBatch_card, Multiset.card_add]

def ghostTransitionAsChoice {M : ℕ} (s : P.MemoryState M)
    (c : GhostTransition s) : GhostChoice s (ghostTransitionTarget s c) := by
  classical
  refine Prod.mk (fun g : P.BigGroup => ghostTransitionDeleted c g)
    (Sigma.mk (fun g : P.BigGroup =>
      (⟨(ghostTransitionBirths c g).1, ?_⟩ :
        Fin (((ghostTransitionTarget s c).2.2 g).card + 1)))
      (fun g : P.BigGroup => (ghostTransitionBirths c g).2))
  have hc := ghostTransitionTarget_card s c g
  have hdel : (ghostTransitionDeleted c g).card ≤ (s.2.2 g).card := by
    simpa using Finset.card_le_card (Finset.subset_univ (ghostTransitionDeleted c g))
  omega

lemma ghostTransitionAsChoice_valid {M : ℕ} (s : P.MemoryState M)
    (c : GhostTransition s) :
    ghostChoiceValid (ghostTransitionAsChoice s c) := by
  intro g
  change ghostTransitionDeleted c g ⊆ zeroMemoryIndices (s.2.2 g) ∧
    deleteMemoryIndices (s.2.2 g) (ghostTransitionDeleted c g) +
      zeroBirthBatch (ghostTransitionBirths c g).2 =
        (ghostTransitionTarget s c).2.2 g
  constructor
  · exact (c g).1.2
  · rfl

def ghostGroupRowFactor (F : FixedData) (n : ℕ) (rho d v : ℝ)
    (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (c : GhostGroupTransition s g) : ℝ :=
  let A := c.1.1
  let b := (c.2).1
  ((visitQ F.q n i / rho ^ (2 : ℕ)) ^
      ((zeroMemoryIndices (s.2.2 g)).card - A.card) *
    (eta F n i / rho) ^ A.card *
    v ^ ((s.2.2 g).card - A.card)) *
    (((d * eta F n i * P.V g.val * v / rho) ^ b /
        (b.factorial : ℝ)) *
      ∏ j : Fin b, tiltedMu F P n g.val ((c.2).2 j))

def ghostGroupRevFactor (F : FixedData) (n : ℕ) (rho d v : ℝ)
    (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (c : GhostGroupTransition s g) : ℝ :=
  let A := c.1.1
  let b := (c.2).1
  ((visitQ F.q n i / rho ^ (2 : ℕ)) ^
      ((zeroMemoryIndices (s.2.2 g)).card - A.card) *
    (eta F n i / rho) ^ A.card *
    (d * P.V g.val) ^ A.card *
    v ^ ((s.2.2 g).card - A.card)) *
    (((eta F n i * v / rho) ^ b /
        (b.factorial : ℝ)) *
      ∏ j : Fin b, tiltedMu F P n g.val ((c.2).2 j))

private theorem ghostGroupRowFactor_summable_bound
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (hV : 0 < P.V g.val ∧ P.V g.val ≤ F.vMax)
    (hbase : ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2) :
    Summable (fun c : GhostGroupTransition s g =>
      ghostGroupRowFactor F n r.rho d r.v i s g c) ∧
    (∑' c : GhostGroupTransition s g,
      ghostGroupRowFactor F n r.rho d r.v i s g c) ≤
      r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
  classical
  let Z := zeroMemoryIndices (s.2.2 g)
  let α : ℝ := visitQ F.q n i / r.rho ^ (2 : ℕ)
  let δ : ℝ := eta F n i / r.rho
  let X : ℝ := d * eta F n i * P.V g.val * r.v / r.rho
  let D : GhostDeletedChoice s g → ℝ := fun A =>
    α ^ (Z.card - A.1.card) * δ ^ A.1.card * r.v ^ ((s.2.2 g).card - A.1.card)
  let B : GhostBirthBatch g → ℝ := fun b =>
    X ^ b.1 / (b.1.factorial : ℝ) * ∏ j : Fin b.1, tiltedMu F P n g.val (b.2 j)
  have hEta : 0 < eta F n i := eta_pos F n i
  have hEta1 : eta F n i ≤ 1 := by
    unfold eta
    linarith [visitQ_pos F n i]
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hdle : d ≤ 2 := by rcases hd with rfl | rfl <;> norm_num
  have hmu0 : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p := by
    intro p
    have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property))
    unfold tiltedMu
    exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV.1 hp) (hbase p)))
  have hXpos : 0 < X := by
    dsimp [X]
    positivity [hEta, hV.1, r.v_gt, r.rho_pos, hdpos]
  have hbirth := ghostBirthSeries_bound (fun p : P.Prime g.val =>
      tiltedMu F P n g.val p) hmu0 hmu X hXpos.le
  have hD_nonneg : ∀ A : GhostDeletedChoice s g, 0 ≤ D A := by
    intro A
    dsimp [D, α, δ]
    positivity [visitQ_pos F n i, hEta, r.rho_pos, r.v_gt]
  have hB_nonneg : ∀ b : GhostBirthBatch g, 0 ≤ B b := by
    intro b
    dsimp [B]
    apply mul_nonneg
    · exact div_nonneg (pow_nonneg hXpos.le _) (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun j _ => hmu0 (b.2 j)
  have hnonneg : ∀ c : GhostGroupTransition s g, 0 ≤ D c.1 * B c.2 := by
    intro c
    exact mul_nonneg (hD_nonneg c.1) (hB_nonneg c.2)
  have hrows : ∀ A : GhostDeletedChoice s g,
      Summable (fun b : GhostBirthBatch g => D A * B b) := by
    intro A
    exact hbirth.1.mul_left (D A)
  have houter : Summable (fun A : GhostDeletedChoice s g =>
      ∑' b : GhostBirthBatch g, D A * B b) :=
    summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  have hlocal : Summable (fun c : GhostGroupTransition s g => D c.1 * B c.2) :=
    (summable_prod_of_nonneg hnonneg).2 ⟨hrows, houter⟩
  have hlocal_eq :
      (∑' c : GhostGroupTransition s g, D c.1 * B c.2) =
        (∑' A : GhostDeletedChoice s g, D A) *
          (∑' b : GhostBirthBatch g, B b) := by
    rw [hlocal.tsum_prod]
    calc
      (∑' A : GhostDeletedChoice s g, ∑' b : GhostBirthBatch g, D A * B b) =
          ∑' A : GhostDeletedChoice s g, D A * ∑' b : GhostBirthBatch g, B b := by
            apply tsum_congr
            intro A
            exact hbirth.1.tsum_mul_left (D A)
      _ = (∑' A : GhostDeletedChoice s g, D A) *
            (∑' b : GhostBirthBatch g, B b) := by
              simpa only [tsum_fintype] using
                (Finset.sum_mul (Finset.univ : Finset (GhostDeletedChoice s g)) D
                  (∑' b : GhostBirthBatch g, B b)).symm
  have hZle : Z.card ≤ (s.2.2 g).card := by
    have hcard := Finset.card_le_card (Finset.subset_univ Z)
    simpa [Z] using hcard
  have hdiv : (eta F n i / r.rho) / r.v = eta F n i / (r.rho * r.v) := by
    field_simp
  have hfactor : 1 ≤ 2 * max 1 F.vMax := by
    have := le_max_left (1 : ℝ) F.vMax
    nlinarith
  have hdelrate :
      0 ≤ α + δ / r.v ∧ α + δ / r.v ≤ 1 := by
    constructor
    · dsimp [α, δ]
      positivity [visitQ_pos F n i, hEta, r.rho_pos, r.v_gt]
    · rw [hdiv]
      have hle : eta F n i / (r.rho * r.v) ≤
          2 * max 1 F.vMax * eta F n i / (r.rho * r.v) := by
        calc
          eta F n i / (r.rho * r.v) =
              1 * (eta F n i / (r.rho * r.v)) := by ring
          _ ≤ 2 * max 1 F.vMax * (eta F n i / (r.rho * r.v)) :=
            mul_le_mul_of_nonneg_right hfactor (by positivity [hEta, r.rho_pos, r.v_gt])
          _ = 2 * max 1 F.vMax * eta F n i / (r.rho * r.v) := by ring
      have hdam := visitQ_memory_damping F r n i
      dsimp [α, δ] at *
      nlinarith
  have hrv : 0 < r.v := by linarith [r.v_gt]
  have hdel := ghostDeletionFactor_bound Z (s.2.2 g).card hZle α δ r.v
    hrv hdelrate.1 hdelrate.2
  have hdel_nonneg : 0 ≤ ∑' A : GhostDeletedChoice s g, D A := by
    apply tsum_nonneg
    exact hD_nonneg
  have hBtsum : (∑' b : GhostBirthBatch g, B b) ≤ Real.exp (2 * X) := by
    exact hbirth.2
  have hBnonneg : 0 ≤ ∑' b : GhostBirthBatch g, B b := by
    apply tsum_nonneg
    exact hB_nonneg
  have hVmax : P.V g.val ≤ max 1 F.vMax :=
    hV.2.trans (le_max_right 1 F.vMax)
  have hsmall : d * eta F n i * P.V g.val ≤ 2 * max 1 F.vMax := by
    calc
      d * eta F n i * P.V g.val ≤ d * P.V g.val := by
        have hde : d * eta F n i ≤ d := by
          calc
            d * eta F n i ≤ d * 1 := mul_le_mul_of_nonneg_left hEta1 hdpos.le
            _ = d := by ring
        exact mul_le_mul_of_nonneg_right hde hV.1.le
      _ ≤ 2 * P.V g.val := mul_le_mul_of_nonneg_right hdle hV.1.le
      _ ≤ 2 * max 1 F.vMax := by
        exact mul_le_mul_of_nonneg_left hVmax (by norm_num)
  have hXle : X ≤ 2 * max 1 F.vMax * r.v / r.rho := by
    dsimp [X]
    calc
      d * eta F n i * P.V g.val * r.v / r.rho ≤
          (2 * max 1 F.vMax) * r.v / r.rho := by
            apply div_le_div_of_nonneg_right _ r.rho_pos.le
            exact mul_le_mul_of_nonneg_right hsmall (le_trans (by norm_num) r.v_gt.le)
      _ = 2 * max 1 F.vMax * r.v / r.rho := by ring
  have hExp : Real.exp (2 * X) ≤ Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
    apply Real.exp_le_exp.mpr
    calc
      2 * X ≤ 2 * (2 * max 1 F.vMax * r.v / r.rho) :=
        mul_le_mul_of_nonneg_left hXle (by norm_num)
      _ = 4 * max 1 F.vMax * r.v / r.rho := by ring
  have hbound : (∑' c : GhostGroupTransition s g, D c.1 * B c.2) ≤
      r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
    rw [hlocal_eq]
    calc
      (∑' A : GhostDeletedChoice s g, D A) *
          (∑' b : GhostBirthBatch g, B b) ≤
        r.v ^ (s.2.2 g).card * Real.exp (2 * X) := by
          calc
            _ ≤ r.v ^ (s.2.2 g).card * (∑' b : GhostBirthBatch g, B b) :=
              mul_le_mul_of_nonneg_right hdel hBnonneg
            _ ≤ _ := mul_le_mul_of_nonneg_left hBtsum
              (pow_nonneg (le_trans (by norm_num) r.v_gt.le) _)
      _ ≤ r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) :=
          mul_le_mul_of_nonneg_left hExp
            (pow_nonneg (le_trans (by norm_num) r.v_gt.le) _)
  refine ⟨?_, hbound⟩
  simpa [ghostGroupRowFactor, D, B, X, δ, α] using hlocal

private theorem ghostGroupRevFactor_summable_bound
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (hV : 0 < P.V g.val ∧ P.V g.val ≤ F.vMax)
    (hbase : ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2) :
    Summable (fun c : GhostGroupTransition s g =>
      ghostGroupRevFactor F n r.rho d r.v i s g c) ∧
    (∑' c : GhostGroupTransition s g,
      ghostGroupRevFactor F n r.rho d r.v i s g c) ≤
      r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
  classical
  let Z := zeroMemoryIndices (s.2.2 g)
  let α : ℝ := visitQ F.q n i / r.rho ^ (2 : ℕ)
  let δ : ℝ := eta F n i / r.rho * (d * P.V g.val)
  let X : ℝ := eta F n i * r.v / r.rho
  let D : GhostDeletedChoice s g → ℝ := fun A =>
    α ^ (Z.card - A.1.card) * δ ^ A.1.card * r.v ^ ((s.2.2 g).card - A.1.card)
  let B : GhostBirthBatch g → ℝ := fun b =>
    X ^ b.1 / (b.1.factorial : ℝ) * ∏ j : Fin b.1, tiltedMu F P n g.val (b.2 j)
  have hEta : 0 < eta F n i := eta_pos F n i
  have hEta1 : eta F n i ≤ 1 := by
    unfold eta
    linarith [visitQ_pos F n i]
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hdle : d ≤ 2 := by rcases hd with rfl | rfl <;> norm_num
  have hmu0 : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p := by
    intro p
    have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property))
    unfold tiltedMu
    exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV.1 hp) (hbase p)))
  have hXpos : 0 < X := by
    dsimp [X]
    positivity [eta_pos F n i, r.v_gt, r.rho_pos]
  have hbirth := ghostBirthSeries_bound (fun p : P.Prime g.val =>
      tiltedMu F P n g.val p) hmu0 hmu X hXpos.le
  have hD_nonneg : ∀ A : GhostDeletedChoice s g, 0 ≤ D A := by
    intro A
    dsimp [D, α, δ]
    positivity [visitQ_pos F n i, hEta, hV.1, hdpos, r.rho_pos, r.v_gt]
  have hB_nonneg : ∀ b : GhostBirthBatch g, 0 ≤ B b := by
    intro b
    dsimp [B]
    apply mul_nonneg
    · exact div_nonneg (pow_nonneg hXpos.le _) (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun j _ => hmu0 (b.2 j)
  have hnonneg : ∀ c : GhostGroupTransition s g, 0 ≤ D c.1 * B c.2 := by
    intro c
    exact mul_nonneg (hD_nonneg c.1) (hB_nonneg c.2)
  have hrows : ∀ A : GhostDeletedChoice s g,
      Summable (fun b : GhostBirthBatch g => D A * B b) := by
    intro A
    exact hbirth.1.mul_left (D A)
  have houter : Summable (fun A : GhostDeletedChoice s g =>
      ∑' b : GhostBirthBatch g, D A * B b) :=
    summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
  have hlocal : Summable (fun c : GhostGroupTransition s g => D c.1 * B c.2) :=
    (summable_prod_of_nonneg hnonneg).2 ⟨hrows, houter⟩
  have hlocal_eq :
      (∑' c : GhostGroupTransition s g, D c.1 * B c.2) =
        (∑' A : GhostDeletedChoice s g, D A) *
          (∑' b : GhostBirthBatch g, B b) := by
    rw [hlocal.tsum_prod]
    calc
      (∑' A : GhostDeletedChoice s g, ∑' b : GhostBirthBatch g, D A * B b) =
          ∑' A : GhostDeletedChoice s g, D A * ∑' b : GhostBirthBatch g, B b := by
            apply tsum_congr
            intro A
            exact hbirth.1.tsum_mul_left (D A)
      _ = (∑' A : GhostDeletedChoice s g, D A) *
            (∑' b : GhostBirthBatch g, B b) := by
              simpa only [tsum_fintype] using
                (Finset.sum_mul (Finset.univ : Finset (GhostDeletedChoice s g)) D
                  (∑' b : GhostBirthBatch g, B b)).symm
  have hZle : Z.card ≤ (s.2.2 g).card := by
    have hcard := Finset.card_le_card (Finset.subset_univ Z)
    simpa [Z] using hcard
  have hrv : 0 < r.v := by linarith [r.v_gt]
  have hdiv : (eta F n i / r.rho * (d * P.V g.val)) / r.v =
      (d * P.V g.val) * (eta F n i / (r.rho * r.v)) := by
    field_simp
  have hfactor : 1 ≤ 2 * max 1 F.vMax := by
    have := le_max_left (1 : ℝ) F.vMax
    nlinarith
  have hdelrate :
      0 ≤ α + δ / r.v ∧ α + δ / r.v ≤ 1 := by
    constructor
    · dsimp [α, δ]
      positivity [visitQ_pos F n i, hEta, hV.1, hdpos, r.rho_pos, hrv]
    · rw [hdiv]
      have hDV : d * P.V g.val ≤ 2 * max 1 F.vMax := by
        calc
          d * P.V g.val ≤ 2 * P.V g.val := mul_le_mul_of_nonneg_right hdle hV.1.le
          _ ≤ 2 * max 1 F.vMax :=
            mul_le_mul_of_nonneg_left (hV.2.trans (le_max_right 1 F.vMax)) (by norm_num)
      have hle : (d * P.V g.val) * (eta F n i / (r.rho * r.v)) ≤
          2 * max 1 F.vMax * eta F n i / (r.rho * r.v) := by
        calc
          (d * P.V g.val) * (eta F n i / (r.rho * r.v)) ≤
              (2 * max 1 F.vMax) * (eta F n i / (r.rho * r.v)) :=
            mul_le_mul_of_nonneg_right hDV (by positivity [hEta, r.rho_pos, hrv])
          _ = 2 * max 1 F.vMax * eta F n i / (r.rho * r.v) := by ring
      have hdam := visitQ_memory_damping F r n i
      dsimp [α, δ] at *
      nlinarith
  have hdel := ghostDeletionFactor_bound Z (s.2.2 g).card hZle α δ r.v
    hrv hdelrate.1 hdelrate.2
  have hBtsum : (∑' b : GhostBirthBatch g, B b) ≤ Real.exp (2 * X) := hbirth.2
  have hBnonneg : 0 ≤ ∑' b : GhostBirthBatch g, B b := by
    apply tsum_nonneg
    exact hB_nonneg
  have hXle : X ≤ max 1 F.vMax * r.v / r.rho := by
    dsimp [X]
    calc
      eta F n i * r.v / r.rho ≤ r.v / r.rho := by
        apply div_le_div_of_nonneg_right _ r.rho_pos.le
        simpa using mul_le_mul_of_nonneg_right hEta1 hrv.le
      _ ≤ max 1 F.vMax * r.v / r.rho := by
        apply div_le_div_of_nonneg_right _ r.rho_pos.le
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left 1 F.vMax) hrv.le
  have hExp : Real.exp (2 * X) ≤ Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
    apply Real.exp_le_exp.mpr
    calc
      2 * X ≤ 2 * (max 1 F.vMax * r.v / r.rho) :=
        mul_le_mul_of_nonneg_left hXle (by norm_num)
      _ ≤ 4 * max 1 F.vMax * r.v / r.rho := by
        let K := max 1 F.vMax
        have hcoef : 2 * K ≤ 4 * K := by
          have hK : 0 ≤ K := le_max_of_le_left (by norm_num)
          nlinarith [hK]
        have hvR : 0 ≤ r.v / r.rho := div_nonneg hrv.le r.rho_pos.le
        calc
          2 * (K * r.v / r.rho) = (2 * K) * (r.v / r.rho) := by ring
          _ ≤ (4 * K) * (r.v / r.rho) := mul_le_mul_of_nonneg_right hcoef hvR
          _ = 4 * max 1 F.vMax * r.v / r.rho := by dsimp [K]; ring
  have hbound : (∑' c : GhostGroupTransition s g, D c.1 * B c.2) ≤
      r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) := by
    rw [hlocal_eq]
    calc
      (∑' A : GhostDeletedChoice s g, D A) *
          (∑' b : GhostBirthBatch g, B b) ≤
        r.v ^ (s.2.2 g).card * Real.exp (2 * X) := by
          calc
            _ ≤ r.v ^ (s.2.2 g).card * (∑' b : GhostBirthBatch g, B b) :=
              mul_le_mul_of_nonneg_right hdel hBnonneg
            _ ≤ _ := mul_le_mul_of_nonneg_left hBtsum
              (pow_nonneg (le_trans (by norm_num) r.v_gt.le) _)
      _ ≤ r.v ^ (s.2.2 g).card * Real.exp (4 * max 1 F.vMax * r.v / r.rho) :=
          mul_le_mul_of_nonneg_left hExp
            (pow_nonneg (le_trans (by norm_num) r.v_gt.le) _)
  have heq (c : GhostGroupTransition s g) :
      ghostGroupRevFactor F n r.rho d r.v i s g c = D c.1 * B c.2 := by
    dsimp [ghostGroupRevFactor, D, B, X, δ, α, Z]
    rw [mul_pow]
    ring
  have hfun : (fun c : GhostGroupTransition s g =>
      ghostGroupRevFactor F n r.rho d r.v i s g c) = (fun c => D c.1 * B c.2) :=
    funext heq
  constructor
  · simpa only [hfun] using hlocal
  · rw [hfun]
    exact hbound

def ghostTransitionRowFactor (F : FixedData) (n : ℕ) (rho d v : ℝ)
    (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M)
    (c : GhostTransition s) : ℝ :=
  ∏ g : P.BigGroup, ghostGroupRowFactor F n rho d v i s g (c g)

def ghostTransitionRevFactor (F : FixedData) (n : ℕ) (rho d v : ℝ)
    (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M)
    (c : GhostTransition s) : ℝ :=
  ∏ g : P.BigGroup, ghostGroupRevFactor F n rho d v i s g (c g)

def ghostTransitionGroupRawWeight (F : FixedData) (n : ℕ) (rho : ℝ)
    (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (c : GhostGroupTransition s g) : ℝ :=
  let A := c.1.1
  let b := c.2.1
  (-(eta F n i / rho)) ^ A.card *
    (visitQ F.q n i / rho ^ (2 : ℕ)) ^
      ((zeroMemoryIndices (s.2.2 g)).card - A.card) *
    ((b.factorial : ℝ)⁻¹) *
    (-(eta F n i * P.V g.val / rho)) ^ b *
    ∏ j : Fin b, tiltedMu F P n g.val (c.2.2 j)

private theorem ghostTransitionGroupRawWeight_abs
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (c : GhostGroupTransition s g)
    (hV : 0 < P.V g.val)
    (hbase : ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    |ghostTransitionGroupRawWeight F n r.rho i s g c| =
      (eta F n i / r.rho) ^ c.1.1.card *
      (visitQ F.q n i / r.rho ^ (2 : ℕ)) ^
        ((zeroMemoryIndices (s.2.2 g)).card - c.1.1.card) *
      ((c.2.1.factorial : ℝ)⁻¹) *
      (eta F n i * P.V g.val / r.rho) ^ c.2.1 *
      ∏ j : Fin c.2.1, tiltedMu F P n g.val (c.2.2 j) := by
  classical
  have hμ : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p := by
    intro p
    have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property))
    unfold tiltedMu
    exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV hp) (hbase p)))
  have heta : 0 ≤ eta F n i / r.rho := div_nonneg (eta_pos F n i).le r.rho_pos.le
  have hq : 0 ≤ visitQ F.q n i / r.rho ^ (2 : ℕ) :=
    div_nonneg (visitQ_pos F n i).le (pow_nonneg r.rho_pos.le _)
  have hb : 0 ≤ eta F n i * P.V g.val / r.rho :=
    div_nonneg (mul_nonneg (eta_pos F n i).le hV.le) r.rho_pos.le
  have hf : 0 ≤ ((c.2.1.factorial : ℝ)⁻¹) := by positivity
  have hμp : 0 ≤ ∏ j : Fin c.2.1, tiltedMu F P n g.val (c.2.2 j) :=
    Finset.prod_nonneg fun j _ => hμ _
  have hnegA : |(-(eta F n i / r.rho))| = eta F n i / r.rho := by
    rw [abs_neg, abs_of_nonneg heta]
  have hnegB : |(-(eta F n i * P.V g.val / r.rho))| =
      eta F n i * P.V g.val / r.rho := by
    rw [abs_neg, abs_of_nonneg hb]
  simp [ghostTransitionGroupRawWeight, abs_mul, abs_pow, hnegA, hnegB,
    abs_of_nonneg hq, abs_of_nonneg hf, abs_of_nonneg hμp]

private theorem ghostChoiceWeight_transition_eq_prod
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (rho : ℝ)
    (i : Fin (n + 1)) {M : ℕ} (s : P.MemoryState M)
    (c : GhostTransition s) :
    ghostChoiceWeight F n rho i (ghostTransitionAsChoice s c) =
      ∏ g : P.BigGroup, ghostTransitionGroupRawWeight F n rho i s g (c g) := by
  classical
  simp [ghostChoiceWeight, ghostTransitionAsChoice, ghostTransitionGroupRawWeight,
    ghostTransitionDeleted, ghostTransitionBirths, div_neg, neg_div]
  rfl

private theorem ghostTransitionRowFactor_eq_kernelWeight
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (c : GhostTransition s) :
    ghostTransitionRowFactor F n r.rho d r.v i s c =
      |ghostChoiceWeight F n r.rho i (ghostTransitionAsChoice s c)| *
        d ^ ghostBirthCount (ghostTransitionAsChoice s c) *
          P.memoryWeight r.v (ghostTransitionTarget s c) := by
  classical
  let t := ghostTransitionTarget s c
  let ch := ghostTransitionAsChoice s c
  have hraw := ghostChoiceWeight_transition_eq_prod F P n r.rho i s c
  have habs : |ghostChoiceWeight F n r.rho i ch| =
      ∏ g : P.BigGroup, |ghostTransitionGroupRawWeight F n r.rho i s g (c g)| := by
    change |ghostChoiceWeight F n r.rho i (ghostTransitionAsChoice s c)| = _
    rw [hraw, Finset.abs_prod]
  have hgroup : ∀ g : P.BigGroup,
      ghostGroupRowFactor F n r.rho d r.v i s g (c g) =
        |ghostTransitionGroupRawWeight F n r.rho i s g (c g)| *
          d ^ (ghostTransitionBirths c g).1 * r.v ^ (t.2.2 g).card := by
    intro g
    have hrawg := ghostTransitionGroupRawWeight_abs F P n r i s g (c g)
      (hV g.val) (hbase g)
    rw [ghostGroupRowFactor, hrawg, ghostTransitionTarget_card]
    have hbpow :
        (d * eta F n i * P.V g.val * r.v / r.rho) ^ (c g).2.1 =
          (eta F n i * P.V g.val / r.rho) ^ (c g).2.1 *
            d ^ (c g).2.1 * r.v ^ (c g).2.1 := by
      rw [show d * eta F n i * P.V g.val * r.v / r.rho =
        (eta F n i * P.V g.val / r.rho) * d * r.v by ring, mul_pow, mul_pow]
    rw [ghostTransitionBirths, ghostTransitionDeleted]
    rw [pow_add]
    rw [hbpow]
    ring_nf
  have hBcount : ghostBirthCount ch = ∑ g : P.BigGroup, (ghostTransitionBirths c g).1 := by
    simp [ghostBirthCount, ch, ghostTransitionAsChoice, ghostTransitionBirths]
  have hdPow : d ^ ghostBirthCount ch =
      ∏ g : P.BigGroup, d ^ (ghostTransitionBirths c g).1 := by
    rw [hBcount]
    exact (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun g : P.BigGroup => (ghostTransitionBirths c g).1) d).symm
  have hvPow : P.memoryWeight r.v t =
      ∏ g : P.BigGroup, r.v ^ (t.2.2 g).card := by
    change r.v ^ (∑ g : P.BigGroup, (t.2.2 g).card) = _
    exact (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun g : P.BigGroup => (t.2.2 g).card) r.v).symm
  calc
    ghostTransitionRowFactor F n r.rho d r.v i s c =
        ∏ g : P.BigGroup,
          (|ghostTransitionGroupRawWeight F n r.rho i s g (c g)| *
            d ^ (ghostTransitionBirths c g).1 * r.v ^ (t.2.2 g).card) := by
          unfold ghostTransitionRowFactor
          exact Finset.prod_congr rfl (fun g _ => hgroup g)
    _ = (∏ g : P.BigGroup, |ghostTransitionGroupRawWeight F n r.rho i s g (c g)|) *
          (∏ g : P.BigGroup, d ^ (ghostTransitionBirths c g).1) *
          (∏ g : P.BigGroup, r.v ^ (t.2.2 g).card) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = |ghostChoiceWeight F n r.rho i ch| * d ^ ghostBirthCount ch *
          P.memoryWeight r.v t := by
            rw [← habs, ← hdPow, ← hvPow]

private theorem ghostGroupRevFactor_eq_reversal_mul_row
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M) (c : GhostTransition s) (g : P.BigGroup)
    (hV : 0 < P.V g.val) :
    ghostGroupRevFactor F n r.rho d r.v i s g (c g) =
      (d * P.V g.val) ^ (((s.2.2 g).card : ℤ) -
        (((ghostTransitionTarget s c).2.2 g).card : ℤ)) *
        ghostGroupRowFactor F n r.rho d r.v i s g (c g) := by
  classical
  let a := (c g).1.1.card
  let b := (c g).2.1
  let V := P.V g.val
  let qpart := visitQ F.q n i / r.rho ^ (2 : ℕ)
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hDV : 0 < d * V := mul_pos hdpos hV
  have htarget : ((ghostTransitionTarget s c).2.2 g).card =
      (s.2.2 g).card - a + b := by
    simpa [ghostTransitionTarget, ghostTransitionDeleted, ghostTransitionBirths, a, b,
      rowsDeleteMemoryIndices_card, rowsZeroBirthBatch_card, Multiset.card_add]
  have hExp : ((s.2.2 g).card : ℤ) -
      (((ghostTransitionTarget s c).2.2 g).card : ℤ) = (a : ℤ) - (b : ℤ) := by
    rw [htarget]
    have hZle : (zeroMemoryIndices (s.2.2 g)).card ≤ (s.2.2 g).card := by
      simpa using Finset.card_le_card
        (Finset.subset_univ (zeroMemoryIndices (s.2.2 g)))
    have hdel : a ≤ (s.2.2 g).card := by
      dsimp [a]
      exact (Finset.card_le_card (c g).1.2).trans hZle
    omega
  have hpow :
      (d * V) ^ (((s.2.2 g).card : ℤ) -
        (((ghostTransitionTarget s c).2.2 g).card : ℤ)) *
        (d * V) ^ b = (d * V) ^ a := by
    rw [hExp, zpow_sub₀ (ne_of_gt hDV)]
    simp only [zpow_natCast]
    field_simp [ne_of_gt hDV]
  have hbirth : d * eta F n i * V * r.v / r.rho =
      (d * V) * (eta F n i * r.v / r.rho) := by ring
  have hbirthpow : ((d * V) * (eta F n i * r.v / r.rho)) ^ b =
      (d * V) ^ b * (eta F n i * r.v / r.rho) ^ b := mul_pow _ _ _
  let hμprod : ℝ := ∏ j : Fin b, tiltedMu F P n g.val ((c g).2.2 j)
  have hrowFac :
      ghostGroupRowFactor F n r.rho d r.v i s g (c g) =
        qpart ^ ((zeroMemoryIndices (s.2.2 g)).card - a) *
          (eta F n i / r.rho) ^ a * r.v ^ ((s.2.2 g).card - a) *
            ((d * eta F n i * V * r.v / r.rho) ^ b /
              (b.factorial : ℝ) * hμprod) := by
    simp [ghostGroupRowFactor, ghostTransitionDeleted, ghostTransitionBirths,
      a, b, V, qpart, hμprod]
  have hrevFac :
      ghostGroupRevFactor F n r.rho d r.v i s g (c g) =
        qpart ^ ((zeroMemoryIndices (s.2.2 g)).card - a) *
          (eta F n i / r.rho) ^ a * (d * V) ^ a *
            r.v ^ ((s.2.2 g).card - a) *
              ((eta F n i * r.v / r.rho) ^ b /
                (b.factorial : ℝ) * hμprod) := by
    simp [ghostGroupRevFactor, ghostTransitionDeleted, ghostTransitionBirths,
      a, b, V, qpart, hμprod]
  have hbirthEq :
      (d * eta F n i * V * r.v / r.rho) ^ b / (b.factorial : ℝ) * hμprod =
        (d * V) ^ b *
          ((eta F n i * r.v / r.rho) ^ b / (b.factorial : ℝ) * hμprod) := by
    rw [hbirth, hbirthpow]
    ring
  have hrowToRev :
      ghostGroupRowFactor F n r.rho d r.v i s g (c g) =
        qpart ^ ((zeroMemoryIndices (s.2.2 g)).card - a) *
          (eta F n i / r.rho) ^ a * r.v ^ ((s.2.2 g).card - a) *
            ((d * V) ^ b *
              ((eta F n i * r.v / r.rho) ^ b / (b.factorial : ℝ) * hμprod)) := by
    rw [hrowFac, hbirthEq]
  calc
    ghostGroupRevFactor F n r.rho d r.v i s g (c g) =
        qpart ^ ((zeroMemoryIndices (s.2.2 g)).card - a) *
          (eta F n i / r.rho) ^ a * (d * V) ^ a *
            r.v ^ ((s.2.2 g).card - a) *
              ((eta F n i * r.v / r.rho) ^ b / (b.factorial : ℝ) * hμprod) := hrevFac
    _ = (d * V) ^ (((s.2.2 g).card : ℤ) -
          (((ghostTransitionTarget s c).2.2 g).card : ℤ)) *
        (qpart ^ ((zeroMemoryIndices (s.2.2 g)).card - a) *
          (eta F n i / r.rho) ^ a * r.v ^ ((s.2.2 g).card - a) *
            ((d * V) ^ b *
              ((eta F n i * r.v / r.rho) ^ b / (b.factorial : ℝ) * hμprod))) := by
          rw [← hpow]
          ring
    _ = (d * V) ^ (((s.2.2 g).card : ℤ) -
          (((ghostTransitionTarget s c).2.2 g).card : ℤ)) *
          ghostGroupRowFactor F n r.rho d r.v i s g (c g) := by
            rw [hrowToRev]

private theorem ghostTransitionRevFactor_eq_reversal_kernelWeight
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (c : GhostTransition s) :
    ghostTransitionRevFactor F n r.rho d r.v i s c =
      ghostReversalFactor d s (ghostTransitionTarget s c) *
        |ghostChoiceWeight F n r.rho i (ghostTransitionAsChoice s c)| *
        d ^ ghostBirthCount (ghostTransitionAsChoice s c) *
        P.memoryWeight r.v (ghostTransitionTarget s c) := by
  classical
  calc
    ghostTransitionRevFactor F n r.rho d r.v i s c =
        ∏ g : P.BigGroup,
          ((d * P.V g.val) ^ (((s.2.2 g).card : ℤ) -
              (((ghostTransitionTarget s c).2.2 g).card : ℤ)) *
            ghostGroupRowFactor F n r.rho d r.v i s g (c g)) := by
          unfold ghostTransitionRevFactor
          apply Finset.prod_congr rfl
          intro g hg
          exact ghostGroupRevFactor_eq_reversal_mul_row F P n r d hd i s c g
            (hV g.val)
    _ = (∏ g : P.BigGroup, (d * P.V g.val) ^
            (((s.2.2 g).card : ℤ) -
              (((ghostTransitionTarget s c).2.2 g).card : ℤ))) *
          ghostTransitionRowFactor F n r.rho d r.v i s c := by
          rw [Finset.prod_mul_distrib]
          rfl
    _ = ghostReversalFactor d s (ghostTransitionTarget s c) *
          ghostTransitionRowFactor F n r.rho d r.v i s c := rfl
    _ = ghostReversalFactor d s (ghostTransitionTarget s c) *
          (|ghostChoiceWeight F n r.rho i (ghostTransitionAsChoice s c)| *
            d ^ ghostBirthCount (ghostTransitionAsChoice s c) *
            P.memoryWeight r.v (ghostTransitionTarget s c)) := by
          exact congrArg (fun x : ℝ => ghostReversalFactor d s
            (ghostTransitionTarget s c) * x)
            (ghostTransitionRowFactor_eq_kernelWeight F P n r d hd i s hV hbase c)
    _ = ghostReversalFactor d s (ghostTransitionTarget s c) *
          |ghostChoiceWeight F n r.rho i (ghostTransitionAsChoice s c)| *
            d ^ ghostBirthCount (ghostTransitionAsChoice s c) *
            P.memoryWeight r.v (ghostTransitionTarget s c) := by ring

/-- Reconstruct the unrestricted per-group transition from a valid literal choice. -/
def ghostTransitionOfChoice {M : ℕ} (s t : P.MemoryState M)
    (c : GhostChoice s t) (hc : ghostChoiceValid c) : GhostTransition s :=
  fun g => (⟨c.1 g, (hc g).1⟩,
    ⟨(c.2.1 g).val, c.2.2 g⟩)

lemma ghostTransitionOfChoice_target {M : ℕ} (s t : P.MemoryState M)
    (hsides : s.1 = t.1 ∧ s.2.1 = t.2.1)
    (c : GhostChoice s t) (hc : ghostChoiceValid c) :
    ghostTransitionTarget s (ghostTransitionOfChoice s t c hc) = t := by
  apply Prod.ext
  · exact hsides.1
  · apply Prod.ext
    · exact hsides.2
    · funext g
      exact (hc g).2

private theorem ghostChoiceWeight_ofChoice
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    {M : ℕ} (s t : P.MemoryState M) (c : GhostChoice s t)
    (hc : ghostChoiceValid c) :
    ghostChoiceWeight F n rho i c =
      ghostChoiceWeight F n rho i
        (ghostTransitionAsChoice s (ghostTransitionOfChoice s t c hc)) := by
  classical
  unfold ghostChoiceWeight
  apply Finset.prod_congr rfl
  intro g hg
  dsimp [ghostTransitionAsChoice, ghostTransitionOfChoice,
    ghostTransitionDeleted, ghostTransitionBirths]
  rfl

private theorem ghostBirthCount_ofChoice
    {P : PrimeGroups} {M : ℕ} (s t : P.MemoryState M) (c : GhostChoice s t)
    (hc : ghostChoiceValid c) :
    ghostBirthCount c = ghostBirthCount
      (ghostTransitionAsChoice s (ghostTransitionOfChoice s t c hc)) := by
  classical
  simp [ghostBirthCount, ghostTransitionAsChoice, ghostTransitionOfChoice,
    ghostTransitionDeleted, ghostTransitionBirths]

structure GhostSupportedChoice {M : ℕ} (s : P.MemoryState M) where
  target : P.MemoryState M
  choice : GhostChoice s target
  valid : ghostChoiceValid choice
  sides : s.1 = target.1 ∧ s.2.1 = target.2.1

abbrev GhostSupportedChoiceAt {M : ℕ} (s t : P.MemoryState M) :=
  {c : GhostChoice s t // ghostChoiceValid c ∧
    s.1 = t.1 ∧ s.2.1 = t.2.1}

def ghostRowsChoiceTerm (F : FixedData) (n : ℕ) (rho d v : ℝ)
    (i : Fin (n + 1)) {M : ℕ} (s t : P.MemoryState M)
    (c : GhostChoice s t) : ℝ :=
  |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c * P.memoryWeight v t

private theorem sum_ite_eq_subtype_sum {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    (∑ x : α, if p x then f x else 0) = ∑ x : {x // p x}, f x.1 := by
  classical
  calc
    (∑ x : α, if p x then f x else 0) =
        ∑ x ∈ Finset.univ with p x, f x := by
          symm
          rw [Finset.sum_filter]
    _ = ∑ x : {x // p x}, f x.1 :=
      Finset.sum_subtype (Finset.univ.filter p) (by intro x; simp) f

lemma ghostRowTerm_eq_supportedChoiceSum
    (F : FixedData) (P : PrimeGroups) (J n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (i : Fin (n + 1)) (s t : P.MemoryState (J + F.ell)) :
    absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t =
      ∑ c : GhostSupportedChoiceAt s t,
        ghostRowsChoiceTerm F n r.rho d r.v i s t c.1 := by
  classical
  by_cases hside : s.1 = t.1 ∧ s.2.1 = t.2.1
  · simp only [absoluteScaledMemoryGhostKernel, if_pos hside]
    have hmul :
        (∑ c : GhostChoice s t,
          if ghostChoiceValid c then
            |ghostChoiceWeight F n r.rho i c| * d ^ ghostBirthCount c else 0) *
            P.memoryWeight r.v t =
          ∑ c : GhostChoice s t,
            if ghostChoiceValid c then
              (|ghostChoiceWeight F n r.rho i c| * d ^ ghostBirthCount c) *
                P.memoryWeight r.v t else 0 := by
      calc
        _ = ∑ c : GhostChoice s t,
            (if ghostChoiceValid c then
              |ghostChoiceWeight F n r.rho i c| * d ^ ghostBirthCount c else 0) *
              P.memoryWeight r.v t :=
                Finset.sum_mul Finset.univ
                  (fun c : GhostChoice s t =>
                    if ghostChoiceValid c then
                      |ghostChoiceWeight F n r.rho i c| * d ^ ghostBirthCount c else 0)
                  (P.memoryWeight r.v t)
        _ = _ := by simp
    rw [hmul]
    calc
      _ = ∑ c : {c : GhostChoice s t // ghostChoiceValid c},
          (|ghostChoiceWeight F n r.rho i c.1| * d ^ ghostBirthCount c.1) *
            P.memoryWeight r.v t :=
          sum_ite_eq_subtype_sum (ghostChoiceValid (s := s) (t := t))
            (fun c => (|ghostChoiceWeight F n r.rho i c| * d ^ ghostBirthCount c) *
              P.memoryWeight r.v t)
      _ = ∑ c : GhostSupportedChoiceAt s t,
          ghostRowsChoiceTerm F n r.rho d r.v i s t c.1 := by
          let e : {c : GhostChoice s t // ghostChoiceValid c} ≃ GhostSupportedChoiceAt s t :=
            Equiv.subtypeEquivRight (fun c => by simp [GhostSupportedChoiceAt, hside])
          simpa [e, GhostSupportedChoiceAt, ghostRowsChoiceTerm] using
            (Fintype.sum_equiv e
              (fun c : {c : GhostChoice s t // ghostChoiceValid c} =>
                (|ghostChoiceWeight F n r.rho i c.1| * d ^ ghostBirthCount c.1) *
                  P.memoryWeight r.v t)
              (fun c : GhostSupportedChoiceAt s t =>
                ghostRowsChoiceTerm F n r.rho d r.v i s t c.1)
              (by intro c; rfl))
  · have hempty : IsEmpty (GhostSupportedChoiceAt s t) :=
      ⟨fun c => hside c.2.2⟩
    letI := hempty
    simp [absoluteScaledMemoryGhostKernel, hside, ghostRowsChoiceTerm]

def ghostSupportedChoiceTransition {M : ℕ} {s : P.MemoryState M}
    (e : GhostSupportedChoice s) : GhostTransition s :=
  ghostTransitionOfChoice s e.target e.choice e.valid

def ghostSupportedChoiceAtPackage {M : ℕ} {s t : P.MemoryState M}
    (c : GhostSupportedChoiceAt s t) : GhostSupportedChoice s :=
  ⟨t, c.1, c.2.1, c.2.2⟩

def ghostSupportedChoiceAtTransition {M : ℕ} {s t : P.MemoryState M}
    (c : GhostSupportedChoiceAt s t) : GhostTransition s :=
  ghostSupportedChoiceTransition (ghostSupportedChoiceAtPackage c)

private theorem ghostRowsChoiceTerm_eq_transitionRowFactor
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s t : P.MemoryState M)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (c : GhostSupportedChoiceAt s t) :
    ghostRowsChoiceTerm F n r.rho d r.v i s t c.1 =
      ghostTransitionRowFactor F n r.rho d r.v i s
        (ghostSupportedChoiceAtTransition c) := by
  classical
  have hc := c.2.1
  have hs := c.2.2
  have htarget := ghostTransitionOfChoice_target s t hs c.1 hc
  have hweight := ghostChoiceWeight_ofChoice F P n r.rho i s t c.1 hc
  have hcount := ghostBirthCount_ofChoice s t c.1 hc
  change ghostRowsChoiceTerm F n r.rho d r.v i s t c.1 =
    ghostTransitionRowFactor F n r.rho d r.v i s
      (ghostTransitionOfChoice s t c.1 hc)
  rw [ghostTransitionRowFactor_eq_kernelWeight F P n r d hd i s hV hbase]
  unfold ghostRowsChoiceTerm
  rw [← hweight, ← hcount, htarget]

private theorem ghostRowsPartial_eq_transitionPartial
    (F : FixedData) (P : PrimeGroups) (J n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell)))
    (hV : ∀ g : P.Group, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    (∑ t ∈ S,
      absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) =
      ∑ x ∈ S.attach.sigma (fun t : {t : P.MemoryState (J + F.ell) // t ∈ S} =>
        (Finset.univ : Finset (GhostSupportedChoiceAt s t.val))),
        ghostTransitionRowFactor F n r.rho d r.v i s
          (ghostSupportedChoiceAtTransition x.2) := by
  classical
  let τ : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) →
      Finset (GhostSupportedChoiceAt s t.val) := fun _ => Finset.univ
  calc
    (∑ t ∈ S,
        absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) =
        ∑ t ∈ S.attach,
          absoluteScaledMemoryGhostKernel F J n r.rho d i s t.val * P.memoryWeight r.v t.val :=
      (Finset.sum_attach S
        (fun t : P.MemoryState (J + F.ell) =>
          absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t)).symm
    _ = ∑ t ∈ S.attach, ∑ c : GhostSupportedChoiceAt s t.val,
          ghostRowsChoiceTerm F n r.rho d r.v i s t.val c.1 := by
      apply Finset.sum_congr rfl
      intro t ht
      exact ghostRowTerm_eq_supportedChoiceSum F P J n r d i s t.val
    _ = ∑ x ∈ S.attach.sigma τ,
          ghostRowsChoiceTerm F n r.rho d r.v i s x.1.val x.2.1 := by
      simpa [τ] using
        (Finset.sum_sigma' S.attach τ
          (fun t c => ghostRowsChoiceTerm F n r.rho d r.v i s t.val c.1))
    _ = ∑ x ∈ S.attach.sigma τ,
          ghostTransitionRowFactor F n r.rho d r.v i s
            (ghostSupportedChoiceAtTransition x.2) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact ghostRowsChoiceTerm_eq_transitionRowFactor F P n r d hd i s x.1.val
        hV hbase x.2

private theorem ghostReverseSupportedChoiceTerm_eq_transitionRevFactor
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s t : P.MemoryState M)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (c : GhostSupportedChoiceAt s t) :
    ghostReversalFactor d s t *
      ghostRowsChoiceTerm F n r.rho d r.v i s t c.1 =
    ghostTransitionRevFactor F n r.rho d r.v i s
      (ghostSupportedChoiceAtTransition c) := by
  classical
  have hc := c.2.1
  have hs := c.2.2
  have htarget := ghostTransitionOfChoice_target s t hs c.1 hc
  have hweight := ghostChoiceWeight_ofChoice F P n r.rho i s t c.1 hc
  have hcount := ghostBirthCount_ofChoice s t c.1 hc
  change ghostReversalFactor d s t *
      (|ghostChoiceWeight F n r.rho i c.1| * d ^ ghostBirthCount c.1 *
        P.memoryWeight r.v t) =
    ghostTransitionRevFactor F n r.rho d r.v i s
      (ghostTransitionOfChoice s t c.1 hc)
  rw [ghostTransitionRevFactor_eq_reversal_kernelWeight F P n r d hd i s
    (fun g => hV g) hbase (ghostTransitionOfChoice s t c.1 hc)]
  rw [← hweight, ← hcount, htarget]
  ring

private theorem ghostTransitionOfChoice_injective_on_fixed_target
    {M : ℕ} (s t : P.MemoryState M)
    (c₁ c₂ : GhostChoice s t) (hc₁ : ghostChoiceValid c₁) (hc₂ : ghostChoiceValid c₂)
    (h : ghostTransitionOfChoice s t c₁ hc₁ = ghostTransitionOfChoice s t c₂ hc₂) :
    c₁ = c₂ := by
  classical
  rcases c₁ with ⟨del₁, ⟨b₁, p₁⟩⟩
  rcases c₂ with ⟨del₂, ⟨b₂, p₂⟩⟩
  have hfun : (fun g : P.BigGroup =>
      ((⟨del₁ g, (hc₁ g).1⟩,
        (⟨(b₁ g).val, p₁ g⟩ : GhostBirthBatch g)) : GhostGroupTransition s g)) =
      (fun g : P.BigGroup =>
      ((⟨del₂ g, (hc₂ g).1⟩,
        (⟨(b₂ g).val, p₂ g⟩ : GhostBirthBatch g)) : GhostGroupTransition s g)) := by
    change (fun g : P.BigGroup => (ghostTransitionOfChoice s t (del₁, ⟨b₁, p₁⟩) hc₁) g) =
      (fun g : P.BigGroup => (ghostTransitionOfChoice s t (del₂, ⟨b₂, p₂⟩) hc₂) g)
    exact h
  have hpoint (g : P.BigGroup) := congrFun hfun g
  have hdel : del₁ = del₂ := by
    funext g
    exact congrArg (fun q : GhostGroupTransition s g => q.1.1) (hpoint g)
  have hbatch (g : P.BigGroup) :
      (⟨(b₁ g).val, p₁ g⟩ : GhostBirthBatch g) =
        (⟨(b₂ g).val, p₂ g⟩ : GhostBirthBatch g) := by
    exact congrArg (fun q : GhostGroupTransition s g => q.2) (hpoint g)
  have hb : b₁ = b₂ := by
    funext g
    apply Fin.ext
    exact congrArg Sigma.fst (hbatch g)
  cases hb
  have hp : p₁ = p₂ := by
    funext g j
    have hseq := (Sigma.mk.inj_iff.mp (hbatch g)).2
    exact congrFun (eq_of_heq hseq) j
  cases hdel
  cases hp
  rfl

private theorem ghostSupportedChoiceTransition_injective
    {M : ℕ} (s : P.MemoryState M) :
    Function.Injective (ghostSupportedChoiceTransition (s := s)) := by
  classical
  intro e₁ e₂ h
  cases e₁ with
  | mk t c hc hs =>
    cases e₂ with
    | mk u c' hc' hs' =>
      have htu : t = u := by
        calc
          t = ghostTransitionTarget s (ghostTransitionOfChoice s t c hc) :=
            (ghostTransitionOfChoice_target s t hs c hc).symm
          _ = ghostTransitionTarget s (ghostTransitionOfChoice s u c' hc') :=
            congrArg (ghostTransitionTarget s) h
          _ = u := ghostTransitionOfChoice_target s u hs' c' hc'
      subst u
      have hcc := ghostTransitionOfChoice_injective_on_fixed_target s t c c' hc hc' h
      subst c'
      have hproof : hc = hc' := Subsingleton.elim _ _
      subst hc'
      have hsproof : hs = hs' := Subsingleton.elim _ _
      subst hs'
      rfl

private theorem ghostSupportedChoiceAtTransition_injective_on_sigma
    {M : ℕ} (S : Finset (P.MemoryState M)) (s : P.MemoryState M) :
    Function.Injective (fun e : Σ t : (↑S : Type), GhostSupportedChoiceAt s t.val =>
      ghostSupportedChoiceAtTransition e.2) := by
  classical
  intro x y h
  rcases x with ⟨tx, cx⟩
  rcases y with ⟨ty, cy⟩
  change ghostSupportedChoiceAtTransition cx = ghostSupportedChoiceAtTransition cy at h
  have htx : tx.val =
      ghostTransitionTarget s (ghostSupportedChoiceAtTransition cx) := by
    exact (ghostTransitionOfChoice_target s tx.val cx.2.2 cx.1 cx.2.1).symm
  have hty : ghostTransitionTarget s (ghostSupportedChoiceAtTransition cy) = ty.val :=
    ghostTransitionOfChoice_target s ty.val cy.2.2 cy.1 cy.2.1
  have hval : tx.val = ty.val := htx.trans ((congrArg (ghostTransitionTarget s) h).trans hty)
  have hsub : tx = ty := Subtype.ext hval
  cases hsub
  have hchoice : cx.1 = cy.1 := by
    apply ghostTransitionOfChoice_injective_on_fixed_target s tx.val cx.1 cy.1
      cx.2.1 cy.2.1
    simpa [ghostSupportedChoiceAtTransition, ghostSupportedChoiceAtPackage,
      ghostSupportedChoiceTransition] using h
  have hcx : cx = cy := Subtype.ext hchoice
  cases hcx
  rfl

private theorem ghostGroupRowFactor_nonneg
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (hV : 0 < P.V g.val ∧ P.V g.val ≤ F.vMax)
    (hbase : ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    ∀ c : GhostGroupTransition s g,
      0 ≤ ghostGroupRowFactor F n r.rho d r.v i s g c := by
  classical
  intro c
  have hEta : 0 < eta F n i := eta_pos F n i
  have hμ : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p := by
    intro p
    have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property))
    unfold tiltedMu
    exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV.1 hp) (hbase p)))
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  unfold ghostGroupRowFactor
  dsimp
  apply mul_nonneg
  · positivity [visitQ_pos F n i, eta_pos F n i, r.rho_pos, r.v_gt]
  · apply mul_nonneg
    · exact div_nonneg (pow_nonneg (by positivity [eta_pos F n i, hV.1, hdpos, r.v_gt, r.rho_pos]) _)
        (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun j _ => hμ _

private theorem ghostGroupRevFactor_nonneg
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)
    (hV : 0 < P.V g.val ∧ P.V g.val ≤ F.vMax)
    (hbase : ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    ∀ c : GhostGroupTransition s g,
      0 ≤ ghostGroupRevFactor F n r.rho d r.v i s g c := by
  classical
  intro c
  have hEta : 0 < eta F n i := eta_pos F n i
  have hμ : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p := by
    intro p
    have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos (P.prime g.val p.val p.property))
    unfold tiltedMu
    exact le_of_lt (inv_pos.mpr (mul_pos (mul_pos hV.1 hp) (hbase p)))
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  unfold ghostGroupRevFactor
  dsimp
  apply mul_nonneg
  · positivity [visitQ_pos F n i, eta_pos F n i, r.rho_pos, r.v_gt, hV.1, hdpos]
  · apply mul_nonneg
    · exact div_nonneg (pow_nonneg (by positivity [eta_pos F n i, r.v_gt, r.rho_pos]) _)
        (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun j _ => hμ _

private theorem ghostTransitionRowFactor_summable_bound
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M)
    (hV : ∀ g : P.Group, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup,
      (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2) :
    Summable (fun c : GhostTransition s => ghostTransitionRowFactor F n r.rho d r.v i s c) ∧
    (∑' c : GhostTransition s, ghostTransitionRowFactor F n r.rho d r.v i s c) ≤
      (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card *
        P.memoryWeight r.v s := by
  classical
  let E : ℝ := Real.exp (4 * max 1 F.vMax * r.v / r.rho)
  have hlocalSummable : ∀ g : P.BigGroup,
      Summable (fun c : GhostGroupTransition s g =>
        ghostGroupRowFactor F n r.rho d r.v i s g c) := by
    intro g
    exact (ghostGroupRowFactor_summable_bound F P n r d hd i s g
      (hV g.val) (hbase g) (hmu g)).1
  have hlocalBound : ∀ g : P.BigGroup,
      (∑' c : GhostGroupTransition s g,
        ghostGroupRowFactor F n r.rho d r.v i s g c) ≤
        r.v ^ (s.2.2 g).card * E := by
    intro g
    simpa [E] using (ghostGroupRowFactor_summable_bound F P n r d hd i s g
      (hV g.val) (hbase g) (hmu g)).2
  have hnonneg : ∀ g : P.BigGroup, ∀ c : GhostGroupTransition s g,
      0 ≤ ghostGroupRowFactor F n r.rho d r.v i s g c := by
    intro g c
    exact ghostGroupRowFactor_nonneg F P n r d hd i s g
      (hV g.val) (hbase g) c
  have hPi := piProdTsum (fun g : P.BigGroup => GhostGroupTransition s g)
    (fun g c => ghostGroupRowFactor F n r.rho d r.v i s g c) hnonneg hlocalSummable
  have hprod :
      (∏ g : P.BigGroup,
        ∑' c : GhostGroupTransition s g, ghostGroupRowFactor F n r.rho d r.v i s g c) ≤
      ∏ g : P.BigGroup, (r.v ^ (s.2.2 g).card * E) := by
    apply Finset.prod_le_prod₀
    · intro g hg
      apply tsum_nonneg
      exact hnonneg g
    · intro g hg
      exact hlocalBound g
  have hcard : Fintype.card P.BigGroup = P.bigGroups.card := by
    let e : P.BigGroup ≃ (↑P.bigGroups : Type) :=
      Equiv.subtypeEquivRight (fun g : P.Group => by
        simp [PrimeGroups.bigGroups, PrimeGroups.BigGroup])
    calc
      Fintype.card P.BigGroup = Fintype.card (↑P.bigGroups : Type) := Fintype.card_congr e
      _ = P.bigGroups.card := Fintype.card_coe P.bigGroups
  have hprodEq :
      (∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E) =
        E ^ P.bigGroups.card * P.memoryWeight r.v s := by
    calc
      (∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E) =
          (∏ g : P.BigGroup, r.v ^ (s.2.2 g).card) *
            (∏ g : P.BigGroup, E) := Finset.prod_mul_distrib
      _ = r.v ^ (∑ g : P.BigGroup, (s.2.2 g).card) *
            E ^ Fintype.card P.BigGroup := by
              rw [Finset.prod_pow_eq_pow_sum]
              simp
      _ = E ^ P.bigGroups.card * P.memoryWeight r.v s := by
              rw [hcard]
              simp [PrimeGroups.memoryWeight, PrimeGroups.memorySize]
              ring
  constructor
  · simpa [ghostTransitionRowFactor] using hPi.1
  · have hsum :
        (∑' c : GhostTransition s, ghostTransitionRowFactor F n r.rho d r.v i s c) =
          ∏ g : P.BigGroup, ∑' c : GhostGroupTransition s g,
            ghostGroupRowFactor F n r.rho d r.v i s g c := by
      simpa [ghostTransitionRowFactor] using hPi.2
    rw [hsum]
    exact hprod.trans hprodEq.le

private theorem ghostTransitionRevFactor_summable_bound
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M)
    (hV : ∀ g : P.Group, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup,
      (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2) :
    Summable (fun c : GhostTransition s => ghostTransitionRevFactor F n r.rho d r.v i s c) ∧
    (∑' c : GhostTransition s, ghostTransitionRevFactor F n r.rho d r.v i s c) ≤
      (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card *
        P.memoryWeight r.v s := by
  classical
  let E : ℝ := Real.exp (4 * max 1 F.vMax * r.v / r.rho)
  have hlocalSummable : ∀ g : P.BigGroup,
      Summable (fun c : GhostGroupTransition s g =>
        ghostGroupRevFactor F n r.rho d r.v i s g c) := by
    intro g
    exact (ghostGroupRevFactor_summable_bound F P n r d hd i s g
      (hV g.val) (hbase g) (hmu g)).1
  have hlocalBound : ∀ g : P.BigGroup,
      (∑' c : GhostGroupTransition s g,
        ghostGroupRevFactor F n r.rho d r.v i s g c) ≤
        r.v ^ (s.2.2 g).card * E := by
    intro g
    simpa [E] using (ghostGroupRevFactor_summable_bound F P n r d hd i s g
      (hV g.val) (hbase g) (hmu g)).2
  have hnonneg : ∀ g : P.BigGroup, ∀ c : GhostGroupTransition s g,
      0 ≤ ghostGroupRevFactor F n r.rho d r.v i s g c := by
    intro g c
    exact ghostGroupRevFactor_nonneg F P n r d hd i s g
      (hV g.val) (hbase g) c
  have hPi := piProdTsum (fun g : P.BigGroup => GhostGroupTransition s g)
    (fun g c => ghostGroupRevFactor F n r.rho d r.v i s g c) hnonneg hlocalSummable
  have hprod :
      (∏ g : P.BigGroup,
        ∑' c : GhostGroupTransition s g, ghostGroupRevFactor F n r.rho d r.v i s g c) ≤
      ∏ g : P.BigGroup, (r.v ^ (s.2.2 g).card * E) := by
    apply Finset.prod_le_prod₀
    · intro g hg
      apply tsum_nonneg
      exact hnonneg g
    · intro g hg
      exact hlocalBound g
  have hcard : Fintype.card P.BigGroup = P.bigGroups.card := by
    let e : P.BigGroup ≃ (↑P.bigGroups : Type) :=
      Equiv.subtypeEquivRight (fun g : P.Group => by
        simp [PrimeGroups.bigGroups, PrimeGroups.BigGroup])
    calc
      Fintype.card P.BigGroup = Fintype.card (↑P.bigGroups : Type) := Fintype.card_congr e
      _ = P.bigGroups.card := Fintype.card_coe P.bigGroups
  have hprodEq :
      (∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E) =
        E ^ P.bigGroups.card * P.memoryWeight r.v s := by
    calc
      (∏ g : P.BigGroup, r.v ^ (s.2.2 g).card * E) =
          (∏ g : P.BigGroup, r.v ^ (s.2.2 g).card) *
            (∏ g : P.BigGroup, E) := Finset.prod_mul_distrib
      _ = r.v ^ (∑ g : P.BigGroup, (s.2.2 g).card) *
            E ^ Fintype.card P.BigGroup := by
              rw [Finset.prod_pow_eq_pow_sum]
              simp
      _ = E ^ P.bigGroups.card * P.memoryWeight r.v s := by
              rw [hcard]
              simp [PrimeGroups.memoryWeight, PrimeGroups.memorySize]
              ring
  constructor
  · simpa [ghostTransitionRevFactor] using hPi.1
  · have hsum :
        (∑' c : GhostTransition s, ghostTransitionRevFactor F n r.rho d r.v i s c) =
          ∏ g : P.BigGroup, ∑' c : GhostGroupTransition s g,
            ghostGroupRevFactor F n r.rho d r.v i s g c := by
      simpa [ghostTransitionRevFactor] using hPi.2
    rw [hsum]
    exact hprod.trans hprodEq.le

private theorem ghostTransitionRowFactor_nonneg
    (F : FixedData) (P : PrimeGroups) (n : ℕ) (r : MemoryParameters F)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    {M : ℕ} (s : P.MemoryState M)
    (hV : ∀ g : P.Group, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (c : GhostTransition s) :
    0 ≤ ghostTransitionRowFactor F n r.rho d r.v i s c := by
  classical
  unfold ghostTransitionRowFactor
  apply Finset.prod_nonneg
  intro g hg
  exact ghostGroupRowFactor_nonneg F P n r d hd i s g (hV g.val) (hbase g) (c g)

private theorem ghostRows_forward_bound
    (F : FixedData) (P : PrimeGroups) (J n : ℕ) (r : MemoryParameters F)
    (hV : ∀ g : P.Group, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup,
      (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    (s : P.MemoryState (J + F.ell)) :
    Summable (fun t => absoluteScaledMemoryGhostKernel F J n r.rho d i s t *
      P.memoryWeight r.v t) ∧
    (∑' t, absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ≤
      (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card *
        P.memoryWeight r.v s := by
  classical
  have hglobal := ghostTransitionRowFactor_summable_bound F P n r d hd i s hV hbase hmu
  have htrans0 : ∀ c : GhostTransition s,
      0 ≤ ghostTransitionRowFactor F n r.rho d r.v i s c := by
    intro c
    exact ghostTransitionRowFactor_nonneg F P n r d hd i s hV hbase c
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hrow0 : ∀ t : P.MemoryState (J + F.ell),
      0 ≤ absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t := by
    intro t
    by_cases hsides : s.1 = t.1 ∧ s.2.1 = t.2.1
    · simp only [absoluteScaledMemoryGhostKernel, if_pos hsides]
      apply mul_nonneg
      · apply Finset.sum_nonneg
        intro c hc
        split_ifs with hvalid
        · exact mul_nonneg (abs_nonneg _) (pow_nonneg hdpos.le _)
        · simp
      · exact pow_nonneg (le_trans (by norm_num) r.v_gt.le) _
    · simp [absoluteScaledMemoryGhostKernel, hsides]
  have hpartial : ∀ S : Finset (P.MemoryState (J + F.ell)),
      (∑ t ∈ S, absoluteScaledMemoryGhostKernel F J n r.rho d i s t *
        P.memoryWeight r.v t) ≤
        (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card *
          P.memoryWeight r.v s := by
    intro S
    let τ : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) →
        Finset (GhostSupportedChoiceAt s t.val) := fun _ => Finset.univ
    let U := S.attach.sigma τ
    let mapRaw : (x : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) ×
        GhostSupportedChoiceAt s t.val) → GhostTransition s :=
      fun x => ghostSupportedChoiceAtTransition x.2
    let mapU : (x : U) → GhostTransition s := fun x => mapRaw x.1
    have hsum :
        (∑ t ∈ S, absoluteScaledMemoryGhostKernel F J n r.rho d i s t *
          P.memoryWeight r.v t) =
        ∑ x ∈ U, ghostTransitionRowFactor F n r.rho d r.v i s (mapRaw x) := by
      simpa [U, τ, mapRaw, mapU] using
        ghostRowsPartial_eq_transitionPartial F P J n r d hd i s S
          (fun g => (hV g).1) (fun g p => hbase g p)
    have hinjRaw := ghostSupportedChoiceAtTransition_injective_on_sigma S s
    have hinjU : Function.Injective mapU := by
      intro x y h
      apply Subtype.ext
      exact hinjRaw h
    have hsource : Summable (fun x : U =>
        ghostTransitionRowFactor F n r.rho d r.v i s (mapU x)) :=
      summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
    have hle :
        (∑' x : U, ghostTransitionRowFactor F n r.rho d r.v i s (mapU x)) ≤
          ∑' c : GhostTransition s, ghostTransitionRowFactor F n r.rho d r.v i s c := by
      exact hsource.tsum_le_tsum_of_inj (fun x : U => mapU x) hinjU
        (fun c hc => htrans0 c) (fun x => le_rfl) hglobal.1
    calc
      (∑ t ∈ S, absoluteScaledMemoryGhostKernel F J n r.rho d i s t *
          P.memoryWeight r.v t) =
        ∑ x ∈ U, ghostTransitionRowFactor F n r.rho d r.v i s (mapRaw x) := hsum
      _ = ∑' x : U, ghostTransitionRowFactor F n r.rho d r.v i s (mapU x) := by
        simpa [mapU] using (Finset.tsum_subtype U (fun x =>
          ghostTransitionRowFactor F n r.rho d r.v i s (mapRaw x))).symm
      _ ≤ ∑' c : GhostTransition s, ghostTransitionRowFactor F n r.rho d r.v i s c := hle
      _ ≤ _ := hglobal.2
  exact ⟨summable_of_sum_le hrow0 hpartial,
    Real.tsum_le_of_sum_le hrow0 hpartial⟩

private theorem ghostRows_reversed_bound
    (F : FixedData) (P : PrimeGroups) (J n : ℕ) (r : MemoryParameters F)
    (hV : ∀ g : P.Group, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup,
      (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2)
    (d : ℝ) (hd : d = 1 ∨ d = 2) (i : Fin (n + 1))
    (s : P.MemoryState (J + F.ell)) :
    Summable (fun t => ghostReversalFactor d s t *
      absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ∧
    (∑' t, ghostReversalFactor d s t *
      absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ≤
      (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card *
        P.memoryWeight r.v s := by
  classical
  have hglobal := ghostTransitionRevFactor_summable_bound F P n r d hd i s hV hbase hmu
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have htrans0 : ∀ c : GhostTransition s,
      0 ≤ ghostTransitionRevFactor F n r.rho d r.v i s c := by
    intro c
    unfold ghostTransitionRevFactor
    apply Finset.prod_nonneg
    intro g hg
    exact ghostGroupRevFactor_nonneg F P n r d hd i s g
      (hV g.val) (hbase g) (c g)
  have hkernel0 : ∀ t : P.MemoryState (J + F.ell),
      0 ≤ absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t := by
    intro t
    by_cases hsides : s.1 = t.1 ∧ s.2.1 = t.2.1
    · simp only [absoluteScaledMemoryGhostKernel, if_pos hsides]
      apply mul_nonneg
      · apply Finset.sum_nonneg
        intro c hc
        split_ifs with hvalid
        · exact mul_nonneg (abs_nonneg _) (pow_nonneg hdpos.le _)
        · simp
      · exact pow_nonneg (le_trans (by norm_num) r.v_gt.le) _
    · simp [absoluteScaledMemoryGhostKernel, hsides]
  have hrow0 : ∀ t : P.MemoryState (J + F.ell),
      0 ≤ ghostReversalFactor d s t *
        absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t := by
    intro t
    have hfactor : 0 ≤ ghostReversalFactor d s t := by
      unfold ghostReversalFactor
      apply Finset.prod_nonneg
      intro g hg
      have hbasePos : 0 < d * P.V g.val := mul_pos hdpos (hV g.val).1
      exact zpow_nonneg hbasePos.le _
    calc
      0 ≤ ghostReversalFactor d s t *
          (absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) :=
        mul_nonneg hfactor (hkernel0 t)
      _ = _ := by ring
  have hpartial : ∀ S : Finset (P.MemoryState (J + F.ell)),
      (∑ t ∈ S, ghostReversalFactor d s t *
        absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ≤
        (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card *
          P.memoryWeight r.v s := by
    intro S
    let τ : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) →
        Finset (GhostSupportedChoiceAt s t.val) := fun _ => Finset.univ
    let U := S.attach.sigma τ
    let mapRaw : (x : (t : {t : P.MemoryState (J + F.ell) // t ∈ S}) ×
        GhostSupportedChoiceAt s t.val) → GhostTransition s :=
      fun x => ghostSupportedChoiceAtTransition x.2
    let mapU : (x : U) → GhostTransition s := fun x => mapRaw x.1
    have hsum :
        (∑ t ∈ S, ghostReversalFactor d s t *
          absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) =
        ∑ x ∈ U, ghostTransitionRevFactor F n r.rho d r.v i s (mapRaw x) := by
      calc
        (∑ t ∈ S, ghostReversalFactor d s t *
            absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) =
            ∑ t ∈ S, ghostReversalFactor d s t *
              (absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) := by
                apply Finset.sum_congr rfl
                intro t ht
                ring
        _ = ∑ t ∈ S, ∑ c : GhostSupportedChoiceAt s t,
              ghostReversalFactor d s t *
                ghostRowsChoiceTerm F n r.rho d r.v i s t c.1 := by
                apply Finset.sum_congr rfl
                intro t ht
                rw [ghostRowTerm_eq_supportedChoiceSum F P J n r d i s t]
                exact Finset.mul_sum Finset.univ
                  (fun c : GhostSupportedChoiceAt s t =>
                    ghostRowsChoiceTerm F n r.rho d r.v i s t c.1)
                  (ghostReversalFactor d s t)
        _ = ∑ t ∈ S.attach, ∑ c : GhostSupportedChoiceAt s t.val,
              ghostReversalFactor d s t.val *
                ghostRowsChoiceTerm F n r.rho d r.v i s t.val c.1 := by
                exact (Finset.sum_attach S (fun t =>
                  ∑ c : GhostSupportedChoiceAt s t,
                    ghostReversalFactor d s t *
                      ghostRowsChoiceTerm F n r.rho d r.v i s t c.1)).symm
        _ = ∑ x ∈ U, ghostReversalFactor d s x.1.val *
              ghostRowsChoiceTerm F n r.rho d r.v i s x.1.val x.2.1 := by
                simpa [U, τ] using
                  (Finset.sum_sigma' S.attach τ
                    (fun t c => ghostReversalFactor d s t.val *
                      ghostRowsChoiceTerm F n r.rho d r.v i s t.val c.1))
        _ = ∑ x ∈ U, ghostTransitionRevFactor F n r.rho d r.v i s (mapRaw x) := by
                apply Finset.sum_congr rfl
                intro x hx
                exact (ghostReverseSupportedChoiceTerm_eq_transitionRevFactor
                  F P n r d hd i s x.1.val (fun g : P.Group => (hV g).1) hbase x.2)
    have hinjRaw := ghostSupportedChoiceAtTransition_injective_on_sigma S s
    have hinjU : Function.Injective mapU := by
      intro x y h
      apply Subtype.ext
      exact hinjRaw h
    have hsource : Summable (fun x : U =>
        ghostTransitionRevFactor F n r.rho d r.v i s (mapU x)) :=
      summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
    have hle :
        (∑' x : U, ghostTransitionRevFactor F n r.rho d r.v i s (mapU x)) ≤
          ∑' c : GhostTransition s, ghostTransitionRevFactor F n r.rho d r.v i s c := by
      exact hsource.tsum_le_tsum_of_inj (fun x : U => mapU x) hinjU
        (fun c hc => htrans0 c) (fun x => le_rfl) hglobal.1
    calc
      (∑ t ∈ S, ghostReversalFactor d s t *
          absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) =
        ∑ x ∈ U, ghostTransitionRevFactor F n r.rho d r.v i s (mapRaw x) := hsum
      _ = ∑' x : U, ghostTransitionRevFactor F n r.rho d r.v i s (mapU x) := by
        simpa [mapU] using (Finset.tsum_subtype U (fun x =>
          ghostTransitionRevFactor F n r.rho d r.v i s (mapRaw x))).symm
      _ ≤ ∑' c : GhostTransition s, ghostTransitionRevFactor F n r.rho d r.v i s c := hle
      _ ≤ _ := hglobal.2
  exact ⟨summable_of_sum_le hrow0 hpartial,
    Real.tsum_le_of_sum_le hrow0 hpartial⟩

theorem GhostRowsTask_proof : GhostRowsTask := by
  intro F P J n r hV hbase hmu d hd i s
  have hforward := ghostRows_forward_bound F P J n r hV hbase hmu d hd i s
  have hreverse := ghostRows_reversed_bound F P J n r hV hbase hmu d hd i s
  exact ⟨hforward.1, hforward.2, hreverse.1, hreverse.2⟩


instance ghostGroupTransition_countable {M : ℕ} (s : P.MemoryState M)
    (g : P.BigGroup) : Countable (GhostGroupTransition s g) := by
  classical
  infer_instance

instance ghostTransition_countable {M : ℕ} (s : P.MemoryState M) :
    Countable (GhostTransition s) := by
  classical
  infer_instance

end Erdos821.S2Core

end
end

-- Source module Erdos821.S2.ActualGhostNorms
section
/-! Concrete absolute ghost norm bounds, including local birth phases and cutoffs. -/

noncomputable section
open scoped BigOperators

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

theorem actual_scaled_ghost_norm (F : FixedData) (J n : ℕ) (r : MemoryParameters F)
    (hV : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (i : Fin (n + 1)) (d : ℝ) (hd : d = 1 ∨ d = 2)
    (K : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ)
    (hbound : ∀ s t, ‖K s t‖ ≤ absoluteScaledMemoryGhostKernel F J n r.rho d i s t) :
    NormBound (P.memoryMass F J n) K
      ((Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card) :=
  scaled_ghost_domination_of_tasks GhostAdjointTask_proof GhostRowsTask_proof
    F J n r hV hb hmu i d hd K hbound

theorem actual_projected_ghost_norm (F : FixedData) (J n B : ℕ) (r : MemoryParameters F)
    (hV : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (i : Fin (n + 1))
    (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) :
    NormBound (P.memoryMass F J n)
      (projectKernel (fun s => P.memorySize s ≤ B) (memoryGhostKernel F J n r.rho i phi))
      ((Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card) := by
  apply normBound_project
  · exact (pow_pos (Real.exp_pos _) _).le
  · exact memoryMass_nonneg F J n (fun g => (hV g).1) hb
  · exact ghost_norm_of_tasks GhostAdjointTask_proof GhostRowsTask_proof F J n r hV hb hmu i phi hphi


end Erdos821.S2Core

end
end

-- Source module Erdos821.P3Restore.RankSum
section
/-! Finite equality-rank summation: low ranks by a polynomial bound, high ranks by a
geometric tail. Purely finite; no analytic input. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Restore

open Erdos821.Blueprint.Graph

/-- The rank-r absolute Möbius count, in the blueprint names and as a real bound. -/
theorem rank_coefficient_real (a r : ℕ) :
    (∑ π ∈ (Finset.univ.powerset.powerset.filter
        (fun π : Finset (Finset (Fin a)) => BirthCollection π)).filter
          (fun π => birthRank π = r),
      ((birthMobius π).natAbs : ℝ)) ≤ (a : ℝ) ^ (2 * r) := by
  rw [Finset.filter_filter]
  have h := Erdos821.S2.rank_coefficient_count a r
  have h' : (∑ π ∈ Finset.univ.powerset.powerset.filter
      (fun π : Finset (Finset (Fin a)) => BirthCollection π ∧ birthRank π = r),
        (birthMobius π).natAbs) ≤ a ^ (2 * r) := h
  exact_mod_cast h'

theorem norm_birthMobius {a : ℕ} (π : Finset (Finset (Fin a))) :
    ‖(birthMobius π : ℂ)‖ = ((birthMobius π).natAbs : ℝ) := by
  rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

/-- Split the Möbius-weighted rank expansion at rank `r0`. -/
theorem rank_sum_bound {a : ℕ} (low : Finset (Finset (Fin a)) → ℂ) (X Y Z q : ℝ) (r0 : ℕ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hq : 0 ≤ q) (hV : (a : ℝ) ^ 2 * q < 1)
    (hlow : ∀ π : Finset (Finset (Fin a)), BirthCollection π → birthRank π < r0 →
      ‖low π‖ ≤ X * Y ^ birthRank π)
    (hhigh : ∀ π : Finset (Finset (Fin a)), BirthCollection π →
      ‖low π‖ ≤ Z * q ^ birthRank π) :
    ‖∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        (birthMobius π : ℂ) * low π‖ ≤
      r0 * X * (max 1 ((a : ℝ) ^ 2 * Y)) ^ r0 +
        Z * ((a : ℝ) ^ 2 * q) ^ r0 / (1 - (a : ℝ) ^ 2 * q) := by
  set 𝒞 := Finset.univ.powerset.powerset.filter
    (fun π : Finset (Finset (Fin a)) => BirthCollection π) with h𝒞
  set M := max 1 ((a : ℝ) ^ 2 * Y) with hM
  set V := (a : ℝ) ^ 2 * q with hVdef
  let f : ℕ → ℝ := fun r => if r < r0 then X * Y ^ r else Z * q ^ r
  have hf0 : ∀ r, 0 ≤ f r := by
    intro r
    simp only [f]
    split_ifs
    · exact mul_nonneg hX (pow_nonneg hY _)
    · exact mul_nonneg hZ (pow_nonneg hq _)
  have hterm : ∀ π ∈ 𝒞, ‖(birthMobius π : ℂ) * low π‖ ≤
      ((birthMobius π).natAbs : ℝ) * f (birthRank π) := by
    intro π hπ
    have hbc : BirthCollection π := (Finset.mem_filter.mp hπ).2
    rw [norm_mul, norm_birthMobius]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simp only [f]
    split_ifs with h
    · exact hlow π hbc h
    · exact hhigh π hbc
  set t := 𝒞.image birthRank with ht
  have hfib : ∑ π ∈ 𝒞, ((birthMobius π).natAbs : ℝ) * f (birthRank π) =
      ∑ r ∈ t, (∑ π ∈ 𝒞.filter (fun π => birthRank π = r),
        ((birthMobius π).natAbs : ℝ)) * f r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := 𝒞) (t := t) (g := birthRank)
      (fun π hπ => Finset.mem_image_of_mem _ hπ)]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π hπ
    rw [(Finset.mem_filter.mp hπ).2]
  have hcount : ∀ r, ∑ π ∈ 𝒞.filter (fun π => birthRank π = r),
      ((birthMobius π).natAbs : ℝ) ≤ (a : ℝ) ^ (2 * r) := fun r => rank_coefficient_real a r
  have hM1 : 1 ≤ M := le_max_left _ _
  have hlowsum : ∑ r ∈ t.filter (· < r0), (a : ℝ) ^ (2 * r) * f r ≤ r0 * X * M ^ r0 := by
    have hle : ∀ r ∈ t.filter (· < r0), (a : ℝ) ^ (2 * r) * f r ≤ X * M ^ r0 := by
      intro r hr
      have hr0 : r < r0 := (Finset.mem_filter.mp hr).2
      have hfr : f r = X * Y ^ r := if_pos hr0
      rw [hfr]
      calc (a : ℝ) ^ (2 * r) * (X * Y ^ r) = X * ((a : ℝ) ^ 2 * Y) ^ r := by
            rw [pow_mul, mul_pow]; ring
        _ ≤ X * M ^ r := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)
              (le_max_right _ _) r) hX
        _ ≤ X * M ^ r0 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hr0.le) hX
    have hcard : (t.filter (· < r0)).card ≤ r0 := by
      calc (t.filter (· < r0)).card ≤ (Finset.range r0).card := by
            apply Finset.card_le_card
            intro r hr
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        _ = r0 := Finset.card_range r0
    calc ∑ r ∈ t.filter (· < r0), (a : ℝ) ^ (2 * r) * f r
        ≤ (t.filter (· < r0)).card • (X * M ^ r0) := Finset.sum_le_card_nsmul _ _ _ hle
      _ = ((t.filter (· < r0)).card : ℝ) * (X * M ^ r0) := nsmul_eq_mul _ _
      _ ≤ (r0 : ℝ) * (X * M ^ r0) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg hX (pow_nonneg (by linarith) _))
      _ = r0 * X * M ^ r0 := by ring
  have hV0 : 0 ≤ V := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hq
  have hhighsum : ∑ r ∈ t.filter (fun r => ¬ r < r0), (a : ℝ) ^ (2 * r) * f r ≤
      Z * V ^ r0 / (1 - V) := by
    have heq : ∀ r ∈ t.filter (fun r => ¬ r < r0), (a : ℝ) ^ (2 * r) * f r = Z * V ^ r := by
      intro r hr
      have hr0 : ¬ r < r0 := (Finset.mem_filter.mp hr).2
      have hfr : f r = Z * q ^ r := if_neg hr0
      rw [hfr, hVdef, pow_mul, mul_pow]
      ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hZ
    calc ∑ r ∈ t.filter (fun r => ¬ r < r0), V ^ r
        ≤ ∑ r ∈ Finset.Ico r0 (t.sup id + 1), V ^ r := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro r hr
            have hr' := Finset.mem_filter.mp hr
            apply Finset.mem_Ico.mpr
            refine ⟨Nat.le_of_not_lt hr'.2, Nat.lt_succ_of_le ?_⟩
            exact Finset.le_sup (f := id) hr'.1
          · intro r _ _
            exact pow_nonneg hV0 r
      _ ≤ V ^ r0 / (1 - V) := geom_sum_Ico_le_of_lt_one hV0 hV
  calc ‖∑ π ∈ 𝒞, (birthMobius π : ℂ) * low π‖
      ≤ ∑ π ∈ 𝒞, ‖(birthMobius π : ℂ) * low π‖ := norm_sum_le _ _
    _ ≤ ∑ π ∈ 𝒞, ((birthMobius π).natAbs : ℝ) * f (birthRank π) := Finset.sum_le_sum hterm
    _ = _ := hfib
    _ ≤ ∑ r ∈ t, (a : ℝ) ^ (2 * r) * f r :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hcount r) (hf0 r))
    _ = ∑ r ∈ t.filter (· < r0), (a : ℝ) ^ (2 * r) * f r +
          ∑ r ∈ t.filter (fun r => ¬ r < r0), (a : ℝ) ^ (2 * r) * f r :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := add_le_add hlowsum hhighsum


end Erdos821.P3Restore

end
end

-- Source module Erdos821.P3Restore.Scalar
section
/-! Scalar asymptotic absorption for the restored memory norm: the low-rank margin,
the high-rank geometric tail, the rank cutoff `r0`, and eventual facts in `L x`. -/

noncomputable section

namespace Erdos821.P3Restore

open Filter

theorem npow_eq_exp {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) :
    ℓ ^ k = Real.exp (k * Real.log ℓ) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hℓ, mul_comm]

theorem rpow_eq_exp {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) :
    ℓ ^ y = Real.exp (Real.log ℓ * y) :=
  Real.rpow_def_of_pos hℓ y

theorem exp_pow' (y : ℝ) (k : ℕ) : Real.exp y ^ k = Real.exp (k * y) :=
  (Real.exp_nat_mul y k).symm

theorem sq_le_exp_eight {ℓ : ℝ} {a : ℕ} (hℓ : 0 < ℓ) (ha : (a : ℝ) ≤ ℓ ^ (4 : ℕ)) :
    (a : ℝ) ^ 2 ≤ Real.exp (8 * Real.log ℓ) := by
  calc (a : ℝ) ^ 2 ≤ (ℓ ^ (4 : ℕ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2
    _ = ℓ ^ (8 : ℕ) := by rw [← pow_mul]
    _ = Real.exp (8 * Real.log ℓ) := by rw [npow_eq_exp hℓ]; norm_num

theorem smallV_le {ℓ C c : ℝ} {a : ℕ} (hℓ : 0 < ℓ) (hC : 0 < C)
    (ha : (a : ℝ) ≤ ℓ ^ (4 : ℕ)) (h5 : 8 * Real.log ℓ + Real.log C ≤ ℓ ^ c / 2) :
    (a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c)) ≤ Real.exp (-(ℓ ^ c / 2)) := by
  calc (a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c))
      ≤ Real.exp (8 * Real.log ℓ) * (C / Real.exp (ℓ ^ c)) :=
        mul_le_mul_of_nonneg_right (sq_le_exp_eight hℓ ha)
          (div_nonneg hC.le (Real.exp_pos _).le)
    _ = Real.exp (8 * Real.log ℓ + Real.log C - ℓ ^ c) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log hC]; ring
    _ ≤ Real.exp (-(ℓ ^ c / 2)) := Real.exp_le_exp.mpr (by linarith)

theorem exp_neg_half_le {y : ℝ} (h6 : 2 * Real.log 2 ≤ y) :
    Real.exp (-(y / 2)) ≤ 1 / 2 := by
  have h2 : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [h2]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Low ranks against the margin `G - E - Cv = 5`, high ranks against the geometric tail. -/
theorem scalar_bound (ℓ E Cv Ca Ch C c CG G K : ℝ) (n a r0 : ℕ)
    (hG : G = E + Cv + 5) (hK : K = 8 + 2 * (Ca + G))
    (hℓ : 4 ≤ ℓ) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (hE : 0 ≤ E) (hC : 0 < C)
    (hCG0 : 0 ≤ CG) (hCG : CG ≤ ℓ ^ Cv) (ha : (a : ℝ) ≤ ℓ ^ (4 : ℕ))
    (hr0 : (r0 : ℝ) * (K + 1) + 1 + Cv ≤ 5 * n)
    (hr0' : 2 * (Ch + E + 2) * n * Real.log ℓ ≤ ℓ ^ c * r0)
    (h5 : 8 * Real.log ℓ + Real.log C ≤ ℓ ^ c / 2)
    (h6 : 2 * Real.log 2 ≤ ℓ ^ c)
    (h7 : Real.log 4 + Ch * Real.log ℓ ≤ 2 * n * Real.log ℓ) :
    r0 * (2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n) *
        (max 1 ((a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2)) ^ r0 +
      ℓ ^ (Ch * ((n + 1 : ℕ) : ℝ)) * ((a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c))) ^ r0 /
        (1 - (a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c))) ≤
      ℓ ^ (-E * (n : ℝ)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hT0 : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1
  have hG5 : 5 ≤ G := by rw [hG]; linarith
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hfin : ℓ ^ (-E * (n : ℝ)) = Real.exp (Real.log ℓ * (-E * n)) := rpow_eq_exp hℓ0 _
  -- low ranks
  have hCGp : CG ^ (n + 1) ≤ Real.exp (((n : ℝ) + 1) * (Real.log ℓ * Cv)) := by
    calc CG ^ (n + 1) ≤ (ℓ ^ Cv) ^ (n + 1) := pow_le_pow_left₀ hCG0 hCG _
      _ = _ := by rw [rpow_eq_exp hℓ0, exp_pow']; push_cast; ring_nf
  have hCEp : (ℓ ^ (-G)) ^ n = Real.exp (n * (Real.log ℓ * (-G))) := by
    rw [rpow_eq_exp hℓ0, exp_pow']
  have hY : (a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2 ≤ Real.exp (Real.log ℓ * K) := by
    have hr : (ℓ ^ Ca / ℓ ^ (-G)) ^ 2 =
        Real.exp (2 * (Real.log ℓ * Ca - Real.log ℓ * (-G))) := by
      rw [rpow_eq_exp hℓ0, rpow_eq_exp hℓ0, ← Real.exp_sub, exp_pow']; norm_num
    rw [hr]
    calc _ ≤ Real.exp (8 * Real.log ℓ) * Real.exp (2 * (Real.log ℓ * Ca - Real.log ℓ * (-G))) :=
          mul_le_mul_of_nonneg_right (sq_le_exp_eight hℓ0 ha) (Real.exp_pos _).le
      _ = Real.exp (Real.log ℓ * K) := by rw [← Real.exp_add, hK]; ring_nf
  have hMax : max 1 ((a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) ≤ Real.exp (Real.log ℓ * K) :=
    max_le (Real.one_le_exp (mul_nonneg hT0 hK0)) hY
  have hM0 : 0 ≤ max 1 ((a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) :=
    le_trans zero_le_one (le_max_left _ _)
  have hMaxp : (max 1 ((a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2)) ^ r0 ≤
      Real.exp (r0 * (Real.log ℓ * K)) := by
    rw [← exp_pow']
    exact pow_le_pow_left₀ hM0 hMax r0
  have hr0e : (r0 : ℝ) ≤ Real.exp (((r0 : ℝ) + 1) * Real.log ℓ) / 4 := by
    have h1 : (r0 : ℝ) ≤ 4 ^ r0 := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) r0
      norm_num at this
      linarith
    have h2 : (4 : ℝ) ^ (r0 + 1) ≤ ℓ ^ (r0 + 1) := pow_le_pow_left₀ (by norm_num) hℓ _
    have h3 : ℓ ^ (r0 + 1) = Real.exp (((r0 : ℝ) + 1) * Real.log ℓ) := by
      rw [npow_eq_exp hℓ0]; push_cast; ring_nf
    rw [pow_succ] at h2
    rw [← h3]
    linarith
  have hlow : r0 * (2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n) *
      (max 1 ((a : ℝ) ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2)) ^ r0 ≤
      1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by
    have hinner : 2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n ≤
        2 * Real.exp (((n : ℝ) + 1) * (Real.log ℓ * Cv)) *
          Real.exp (n * (Real.log ℓ * (-G))) := by
      rw [hCEp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCGp (by norm_num))
        (Real.exp_pos _).le
    have hinner0 : 0 ≤ 2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCG0 _))
        (pow_nonneg (Real.rpow_nonneg hℓ0.le _) _)
    calc _ ≤ (Real.exp (((r0 : ℝ) + 1) * Real.log ℓ) / 4) *
          (2 * Real.exp (((n : ℝ) + 1) * (Real.log ℓ * Cv)) *
            Real.exp (n * (Real.log ℓ * (-G)))) * Real.exp (r0 * (Real.log ℓ * K)) := by
          apply mul_le_mul (mul_le_mul hr0e hinner hinner0 (by positivity)) hMaxp
            (pow_nonneg hM0 _) (by positivity)
      _ = 1 / 2 * Real.exp (((r0 : ℝ) + 1) * Real.log ℓ +
            ((n : ℝ) + 1) * (Real.log ℓ * Cv) + n * (Real.log ℓ * (-G)) +
              r0 * (Real.log ℓ * K)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ 1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          have he : ((r0 : ℝ) + 1) * Real.log ℓ +
              ((n : ℝ) + 1) * (Real.log ℓ * Cv) + n * (Real.log ℓ * (-G)) +
                r0 * (Real.log ℓ * K) =
              Real.log ℓ * (-E * n) -
                Real.log ℓ * (5 * n - ((r0 : ℝ) * (K + 1) + 1 + Cv)) := by
            rw [hG]; ring
          rw [he]
          have := mul_nonneg hT0 (sub_nonneg.mpr hr0)
          linarith
  -- high ranks
  set V := (a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c)) with hV
  have hV0 : 0 ≤ V := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (div_nonneg hC.le (Real.exp_pos _).le)
  have hVle : V ≤ Real.exp (-(ℓ ^ c / 2)) := smallV_le hℓ0 hC ha h5
  have hhalf : Real.exp (-(ℓ ^ c / 2)) ≤ 1 / 2 := exp_neg_half_le h6
  have h1V : 0 < 1 - V := by linarith
  have hVp : V ^ r0 ≤ Real.exp (r0 * (-(ℓ ^ c / 2))) := by
    rw [← exp_pow']
    exact pow_le_pow_left₀ hV0 hVle r0
  have hZ : ℓ ^ (Ch * ((n + 1 : ℕ) : ℝ)) =
      Real.exp (Real.log ℓ * (Ch * ((n : ℝ) + 1))) := by
    rw [rpow_eq_exp hℓ0]; push_cast; ring_nf
  have hhigh : ℓ ^ (Ch * ((n + 1 : ℕ) : ℝ)) * V ^ r0 / (1 - V) ≤
      1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by
    rw [div_le_iff₀ h1V, hZ]
    have hZ0 : 0 ≤ Real.exp (Real.log ℓ * (Ch * ((n : ℝ) + 1))) * V ^ r0 :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hV0 _)
    calc Real.exp (Real.log ℓ * (Ch * ((n : ℝ) + 1))) * V ^ r0
        ≤ Real.exp (Real.log ℓ * (Ch * ((n : ℝ) + 1))) * Real.exp (r0 * (-(ℓ ^ c / 2))) :=
          mul_le_mul_of_nonneg_left hVp (Real.exp_pos _).le
      _ = Real.exp (Real.log ℓ * (Ch * ((n : ℝ) + 1)) + r0 * (-(ℓ ^ c / 2))) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (Real.log (1 / 4) + Real.log ℓ * (-E * n)) := by
          apply Real.exp_le_exp.mpr
          have h14 : Real.log (1 / 4) = - Real.log 4 := by
            rw [one_div, Real.log_inv]
          rw [h14]
          have he : (2 * (Ch + E + 2) * n * Real.log ℓ) / 2 =
              (Ch + E + 2) * n * Real.log ℓ := by ring
          have hr : (r0 : ℝ) * (-(ℓ ^ c / 2)) = -((ℓ ^ c * r0) / 2) := by ring
          rw [hr]
          have hlin : Real.log ℓ * (Ch * ((n : ℝ) + 1)) =
              Ch * Real.log ℓ + Ch * n * Real.log ℓ := by ring
          have hlin2 : Real.log ℓ * (-E * n) = -(E * n * Real.log ℓ) := by ring
          rw [hlin, hlin2]
          have hexp : (Ch + E + 2) * n * Real.log ℓ =
              Ch * n * Real.log ℓ + E * n * Real.log ℓ + 2 * n * Real.log ℓ := by ring
          have hq : (Ch + E + 2) * n * Real.log ℓ ≤ (ℓ ^ c * r0) / 2 := by linarith
          linarith
      _ = 1 / 4 * Real.exp (Real.log ℓ * (-E * n)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1 / 2 * Real.exp (Real.log ℓ * (-E * n)) * (1 - V) := by
          have hE0 : 0 ≤ 1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by positivity
          have hh : (1 : ℝ) / 2 ≤ 1 - V := by linarith
          have := mul_le_mul_of_nonneg_left hh hE0
          linarith
  rw [hfin]
  linarith

theorem r0_bounds (ℓ c K C'' Cv : ℝ) (n : ℕ) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hC'' : 0 ≤ C'')
    (hA3 : (K + 1) * C'' * Real.log ℓ ≤ ℓ ^ c) (hA4 : K + 2 + Cv ≤ 4 * n) :
    (⌈C'' * n * Real.log ℓ / ℓ ^ c⌉₊ : ℝ) * (K + 1) + 1 + Cv ≤ 5 * n ∧
      C'' * n * Real.log ℓ ≤ ℓ ^ c * ⌈C'' * n * Real.log ℓ / ℓ ^ c⌉₊ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hc : 0 < ℓ ^ c := Real.rpow_pos_of_pos hℓ0 c
  have hT : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  set y := C'' * n * Real.log ℓ / ℓ ^ c with hy
  have hy0 : 0 ≤ y :=
    div_nonneg (mul_nonneg (mul_nonneg hC'' (Nat.cast_nonneg _)) hT) hc.le
  have hup := Nat.ceil_lt_add_one hy0
  have hdn := Nat.le_ceil y
  constructor
  · have h1 : y * (K + 1) ≤ n := by
      rw [hy, div_mul_eq_mul_div, div_le_iff₀ hc]
      have : C'' * n * Real.log ℓ * (K + 1) = n * ((K + 1) * C'' * Real.log ℓ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hA3 (Nat.cast_nonneg _)
    have h2 : (⌈y⌉₊ : ℝ) * (K + 1) ≤ (y + 1) * (K + 1) :=
      mul_le_mul_of_nonneg_right hup.le (by linarith)
    calc (⌈y⌉₊ : ℝ) * (K + 1) + 1 + Cv ≤ (y + 1) * (K + 1) + 1 + Cv := by linarith
      _ = y * (K + 1) + (K + 2 + Cv) := by ring
      _ ≤ n + 4 * n := by linarith
      _ = 5 * n := by ring
  · have := (div_le_iff₀ hc).mp hdn
    linarith [mul_comm (⌈y⌉₊ : ℝ) (ℓ ^ c)]

theorem ev_log_le {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, D * Real.log ℓ ≤ ℓ ^ c := by
  have hD : 0 < |D| + 1 := by positivity
  have hε : (0 : ℝ) < 1 / (|D| + 1) := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hc).bound hε, eventually_ge_atTop (1 : ℝ)]
    with ℓ h hℓ
  have hT : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have hp : 0 ≤ ℓ ^ c := Real.rpow_nonneg (by linarith) c
  rw [Real.norm_of_nonneg hT, Real.norm_of_nonneg hp] at h
  have h' : (|D| + 1) * Real.log ℓ ≤ ℓ ^ c := by
    calc (|D| + 1) * Real.log ℓ ≤ (|D| + 1) * (1 / (|D| + 1) * ℓ ^ c) :=
          mul_le_mul_of_nonneg_left h hD.le
      _ = ℓ ^ c := by rw [← mul_assoc, mul_one_div_cancel hD.ne', one_mul]
  calc D * Real.log ℓ ≤ (|D| + 1) * Real.log ℓ :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) hT
    _ ≤ ℓ ^ c := h'

theorem ev_rpow_ge {c : ℝ} (hc : 0 < c) (M : ℝ) : ∀ᶠ ℓ : ℝ in atTop, M ≤ ℓ ^ c :=
  (tendsto_rpow_atTop hc).eventually (eventually_ge_atTop M)

theorem ev_N_ge (M : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, M ≤ ((2 * ⌈ℓ ^ ((52 : ℝ) / 100)⌉₊ : ℕ) : ℝ) := by
  filter_upwards [ev_rpow_ge (by norm_num : (0 : ℝ) < 52 / 100) M,
    eventually_ge_atTop (0 : ℝ)] with ℓ h h0
  have h1 := Nat.le_ceil (ℓ ^ ((52 : ℝ) / 100))
  have h2 : 0 ≤ ℓ ^ ((52 : ℝ) / 100) := Real.rpow_nonneg h0 _
  push_cast
  linarith

theorem eventually_log {Q : ℝ → Prop} (h : ∀ᶠ ℓ : ℝ in atTop, Q ℓ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, Q (Real.log x) :=
  Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually h)


end Erdos821.P3Restore

end
end

-- Source module Erdos821.P3Restore.Restoration
section
/-! The restored memory norm: the exact truncated distinct expression is the finite
equality-rank sum of low-rank expressions; low ranks use `LowRankMemoryTask`, high ranks
`HighRankMemoryTask`, and the scalar margin absorbs both. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Restore

open Erdos821.Blueprint.Graph

theorem normBound_mono {α : Type*} {mass : α → ℝ} {K : α → α → ℂ} {C C' : ℝ}
    (hK : NormBound mass K C) (hCC : C ≤ C') : NormBound mass K C' := by
  intro s t f g
  refine (hK s t f g).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem birthAddress_card_le (P : PrimeGroups) (J ell n B : ℕ) (ℓ C0 : ℝ)
    (hℓ : 4 ≤ ℓ) (hJ : (J : ℝ) + ell + 1 ≤ ℓ) (hC0 : 0 < C0)
    (hb : (Fintype.card P.BigGroup : ℝ) ≤ C0 * Real.log ℓ)
    (hn : (n : ℝ) + 1 ≤ 3 * ℓ) (hB : (B : ℝ) ≤ ℓ ^ 2 + 1)
    (h6 : 6 * C0 * Real.log ℓ ≤ ℓ) :
    (Fintype.card (Erdos821.S2Core.BirthAddress P (J + ell) n B) : ℝ) ≤ ℓ ^ (4 : ℕ) := by
  rw [Erdos821.S2Core.birthAddress_card]
  push_cast
  have hT : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
  have hb0 : (0 : ℝ) ≤ (Fintype.card P.BigGroup : ℝ) := Nat.cast_nonneg _
  have hℓsq : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hJB : ((J : ℝ) + ell) + B ≤ 2 * ℓ ^ 2 := by linarith
  have heq : ((J : ℝ) + ell) * (Fintype.card P.BigGroup : ℝ) * ((n : ℝ) + 1) +
      ((n : ℝ) + 1) * (Fintype.card P.BigGroup : ℝ) * B =
      ((n : ℝ) + 1) * (Fintype.card P.BigGroup : ℝ) * (((J : ℝ) + ell) + B) := by ring
  rw [heq]
  calc ((n : ℝ) + 1) * (Fintype.card P.BigGroup : ℝ) * (((J : ℝ) + ell) + B)
      ≤ (3 * ℓ) * (C0 * Real.log ℓ) * (2 * ℓ ^ 2) := by
        apply mul_le_mul (mul_le_mul hn hb hb0 (by linarith)) hJB (by positivity)
          (mul_nonneg (by linarith) (mul_nonneg hC0.le hT))
    _ = (6 * C0 * Real.log ℓ) * ℓ ^ 3 := by ring
    _ ≤ ℓ * ℓ ^ 3 := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = ℓ ^ (4 : ℕ) := by ring


end Erdos821.P3Restore

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph
open Erdos821.P3Restore

theorem RestoredMemoryNormTask_proof (F : FixedData) (r : MemoryParameters F) :
    RestoredMemoryNormTask F r := by
  intro hGA hBd hAbs hRare hClean hContr hLR hHR E hE
  obtain ⟨Cv, hCv, xg, hGx⟩ := hGA
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = E + Cv + 5 := ⟨_, rfl⟩
  have hGpos : 0 < G := by rw [hG]; linarith
  obtain ⟨Eid, hEid, hCtr⟩ := hContr hRare hClean G hGpos
  refine ⟨Eid, hEid, fun m C₁ => ?_⟩
  obtain ⟨Ca, hCa⟩ := hAbs m C₁
  obtain ⟨Ch, hCh0, hCh⟩ := hHR GhostRowsTask_proof hAbs m C₁
  obtain ⟨J₀, hJ₀⟩ := hCtr m C₁
  refine ⟨J₀, fun J hJ C₂ => ?_⟩
  obtain ⟨C, hCpos, xh, hHx⟩ := hCh J
  obtain ⟨xa, hAx⟩ := hCa J
  obtain ⟨xb, hBx⟩ := hBd F J
  obtain ⟨xc, hCx⟩ := hJ₀ J hJ C₂
  have hc : 0 < F.c := lt_trans (lt_trans F.a_pos F.ab) F.bc
  obtain ⟨Ca', hCa'⟩ : ∃ Ca' : ℝ, Ca' = max 0 Ca := ⟨_, rfl⟩
  have hCa'0 : 0 ≤ Ca' := by rw [hCa']; exact le_max_left _ _
  have hCaCa' : Ca ≤ Ca' := by rw [hCa']; exact le_max_right _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 + 2 * (Ca' + G) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  obtain ⟨C'', hC''⟩ : ∃ C'' : ℝ, C'' = 2 * (Ch + E + 2) := ⟨_, rfl⟩
  have hC''0 : 0 ≤ C'' := by rw [hC'']; linarith
  have hev : ∀ᶠ ℓ : ℝ in Filter.atTop,
      4 ≤ ℓ ∧ (J : ℝ) + F.ell + 1 ≤ ℓ ∧ 6 * F.C₀ * Real.log ℓ ≤ ℓ ^ (1 : ℝ) ∧
      (K + 1) * C'' * Real.log ℓ ≤ ℓ ^ F.c ∧ 32 * Real.log ℓ ≤ ℓ ^ F.c ∧
      4 * Real.log C ≤ ℓ ^ F.c ∧ 2 * Real.log 2 ≤ ℓ ^ F.c ∧
      max ((K + 2 + Cv) / 4) (Ch + 1) ≤
        ((2 * ⌈ℓ ^ ((52 : ℝ) / 100)⌉₊ : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ),
      Filter.eventually_ge_atTop ((J : ℝ) + F.ell + 1),
      ev_log_le one_pos (6 * F.C₀), ev_log_le hc ((K + 1) * C''), ev_log_le hc 32,
      ev_rpow_ge hc (4 * Real.log C), ev_rpow_ge hc (2 * Real.log 2),
      ev_N_ge (max ((K + 2 + Cv) / 4) (Ch + 1))] with ℓ h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨xs, hxs⟩ := eventually_log hev
  refine ⟨max (max xg xh) (max (max xa xb) (max xc xs)), ?_⟩
  intro x hx P hP A hA hk0 hk hId theta
  have hxg : x ≥ xg := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxh : x ≥ xh := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxa : x ≥ xa := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hx
  have hxb : x ≥ xb := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hx
  have hxc : x ≥ xc := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hx
  have hxs' : x ≥ xs := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hx
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hxs x hxs'
  have q1 : 4 ≤ L x := q1
  have q2 : (J : ℝ) + F.ell + 1 ≤ L x := q2
  have q3 : 6 * F.C₀ * Real.log (L x) ≤ L x := by
    have h : 6 * F.C₀ * Real.log (L x) ≤ (L x) ^ (1 : ℝ) := q3
    rwa [Real.rpow_one] at h
  have q4 : (K + 1) * C'' * Real.log (L x) ≤ (L x) ^ F.c := q4
  have q5 : 32 * Real.log (L x) ≤ (L x) ^ F.c := q5
  have q6 : 4 * Real.log C ≤ (L x) ^ F.c := q6
  have q7 : 2 * Real.log 2 ≤ (L x) ^ F.c := q7
  have q8 : max ((K + 2 + Cv) / 4) (Ch + 1) ≤ (N x : ℝ) := q8
  obtain ⟨hV, hb, hmu, hCGle⟩ := hGx x hxg P hP
  set CG := (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card with hCGdef
  have hℓ0 : 0 < L x := by linarith
  have hℓ1 : 1 ≤ L x := by linarith
  have hT0 : 0 ≤ Real.log (L x) := Real.log_nonneg hℓ1
  -- the number of potential birth addresses
  have hcard : (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) := by
    congr 1
    simp only [PrimeGroups.bigGroups, Fintype.card_subtype]
  have hbig : (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * Real.log (L x) := by
    rw [hcard]; exact hP.2.2.2.1
  have hn : (N x : ℝ) + 1 ≤ 3 * L x := by
    have hR : (⌈(L x) ^ ((52 : ℝ) / 100)⌉₊ : ℝ) < (L x) ^ ((52 : ℝ) / 100) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hℓ0.le _)
    have hrp : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by
      have h := Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num : (52 : ℝ) / 100 ≤ 1)
      rwa [Real.rpow_one] at h
    have hN : (N x : ℝ) = 2 * (⌈(L x) ^ ((52 : ℝ) / 100)⌉₊ : ℝ) := by
      simp only [N, R, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hBc : (memoryCutoff x : ℝ) ≤ (L x) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (sq_nonneg (L x))).le
  have ha : (Fintype.card (BirthAddress P (J + F.ell) (N x) (memoryCutoff x)) : ℝ) ≤
      (L x) ^ (4 : ℕ) :=
    birthAddress_card_le P J F.ell (N x) (memoryCutoff x) (L x) F.C₀ q1 q2 F.C₀_pos
      hbig hn hBc q3
  -- the rank cutoff
  have hA4 : K + 2 + Cv ≤ 4 * (N x : ℝ) := by
    have := le_trans (le_max_left _ _) q8; linarith
  obtain ⟨hr0, hr0'⟩ := r0_bounds (L x) F.c K C'' Cv (N x) hℓ1 hK0 hC''0 q4 hA4
  have h5 : 8 * Real.log (L x) + Real.log C ≤ (L x) ^ F.c / 2 := by linarith only [q5, q6]
  have h7 : Real.log 4 + Ch * Real.log (L x) ≤ 2 * (N x : ℝ) * Real.log (L x) := by
    have hn1 : Ch + 1 ≤ (N x : ℝ) := le_trans (le_max_right _ _) q8
    have hl4 : Real.log 4 ≤ Real.log (L x) := Real.log_le_log (by norm_num) q1
    have h1 := mul_le_mul_of_nonneg_right hn1 hT0
    have h2 := mul_nonneg hCh0 hT0
    have h3 : (Ch + 1) * Real.log (L x) = Ch * Real.log (L x) + Real.log (L x) := by ring
    linarith only [h1, h2, h3, hl4, hT0]
  -- local norm inputs for the low-rank task
  have hmass : ∀ s : P.MemoryState (J + F.ell), 0 ≤ P.memoryMass F J (N x) s :=
    memoryMass_nonneg F J (N x) (fun g => (hV g).1) hb
  have hw : ∀ s : P.MemoryState (J + F.ell), 0 < P.memoryWeight r.v s := by
    intro s
    unfold PrimeGroups.memoryWeight
    exact pow_pos (by linarith [r.v_gt]) _
  have hCG0 : 0 ≤ CG :=
    pow_nonneg (Real.exp_pos _).le _
  have hCEpos : 0 < (L x) ^ (-G) := Real.rpow_pos_of_pos hℓ0 _
  have hCECA : (L x) ^ (-G) ≤ (L x) ^ Ca' :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hedge : ∀ (i : Fin (N x))
      (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ),
      (∀ s t c, ‖phi s t c‖ ≤ 1) →
      NormBound (P.memoryMass F J (N x))
        (projectKernel (fun s => P.memorySize s ≤ memoryCutoff x)
          (memoryEdgeKernel A (N x) r.rho theta i .all phi)) ((L x) ^ Ca') := by
    intro i phi hphi
    have hW := hAx x hxa P hP A hA theta i
    have h1 : NormBound (P.memoryMass F J (N x))
        (memoryEdgeKernel A (N x) r.rho theta i .all phi) ((L x) ^ Ca) :=
      weightedBounds_domination _ _ _ _ _ hmass hw (Real.rpow_nonneg hℓ0.le _) hW
        (fun s t => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (memoryEdgeKernel_norm_le A (N x) r.rho theta i .all phi hphi s t).trans
            (le_abs_self _))
    have h2 := normBound_project _ _ _ (Real.rpow_nonneg hℓ0.le _) hmass h1
      (fun s => P.memorySize s ≤ memoryCutoff x)
    exact normBound_mono h2 (Real.rpow_le_rpow_of_exponent_le hℓ1 hCaCa')
  have hbd : initialMemoryBoundaryMass A (N x) ≤ 2 := hBx x hxb P hP m A
  -- the finite rank expansion and the two rank ranges
  rw [truncatedDistinctMemoryExpression_rank_expansion]
  have hVle := smallV_le hℓ0 hCpos ha h5
  have hhalf := exp_neg_half_le q7
  refine le_trans (rank_sum_bound
    (lowRankHistoryExpression A (N x) (memoryCutoff x) r.rho theta)
    (2 * CG ^ (N x + 1) *
      ((L x) ^ (-G)) ^ (N x))
    (((L x) ^ Ca' / (L x) ^ (-G)) ^ 2)
    ((L x) ^ (Ch * ((N x + 1 : ℕ) : ℝ)))
    (C / Real.exp ((L x) ^ F.c))
    ⌈C'' * (N x : ℝ) * Real.log (L x) / (L x) ^ F.c⌉₊
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCG0 _)) (pow_nonneg hCEpos.le _))
    (sq_nonneg _) (Real.rpow_nonneg hℓ0.le _)
    (div_nonneg hCpos.le (Real.exp_pos _).le) (by linarith) ?_ ?_) ?_
  · intro π hπ _
    have h := hLR F P J m (N x) (memoryCutoff x) A r.rho theta
      CG ((L x) ^ (-G)) ((L x) ^ Ca') hCG0 hCEpos hCECA hmass
      (fun i phi hphi => actual_projected_ghost_norm F J (N x) (memoryCutoff x) r hV hb hmu
        i phi hphi)
      hedge (fun i => hCx x hxc P hP A hA hk0 hk hId theta i) π hπ
    have hQ : 0 ≤ CG ^ (N x + 1) *
        ((L x) ^ (-G)) ^ (N x) * ((L x) ^ Ca' / (L x) ^ (-G)) ^ (2 * birthRank π) :=
      mul_nonneg (mul_nonneg (pow_nonneg hCG0 _) (pow_nonneg hCEpos.le _))
        (pow_nonneg (div_nonneg (Real.rpow_nonneg hℓ0.le _) hCEpos.le) _)
    calc _ ≤ _ := h
      _ = initialMemoryBoundaryMass A (N x) *
          (CG ^ (N x + 1) *
            ((L x) ^ (-G)) ^ (N x) * ((L x) ^ Ca' / (L x) ^ (-G)) ^ (2 * birthRank π)) := by
          ring
      _ ≤ 2 * (CG ^ (N x + 1) *
            ((L x) ^ (-G)) ^ (N x) * ((L x) ^ Ca' / (L x) ^ (-G)) ^ (2 * birthRank π)) :=
          mul_le_mul_of_nonneg_right hbd hQ
      _ = _ := by rw [pow_mul]; ring
  · intro π hπ
    exact (lowRankHistoryExpression_norm_le A (N x) (memoryCutoff x) r.rho theta π).trans
      (hHx x hxh P hP A hA theta π hπ)
  · exact scalar_bound (L x) E Cv Ca' Ch C F.c
      CG G K (N x)
      (Fintype.card (BirthAddress P (J + F.ell) (N x) (memoryCutoff x)))
      ⌈C'' * (N x : ℝ) * Real.log (L x) / (L x) ^ F.c⌉₊
      hG hK q1 hCv hCa'0 hE.le hCpos hCG0 hCGle ha hr0 (by rw [← hC'']; exact hr0') h5 q7 h7


example : type_of% @RestoredMemoryNormTask_proof =
    ∀ (F : FixedData) (r : MemoryParameters F), RestoredMemoryNormTask F r := rfl

end Erdos821.S2Core

end
end

-- Source module Erdos821.P3Edge.CoeffBound
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Every pattern coefficient is bounded by the model pattern mass. -/
lemma coeff_le_patternMass (A : Model F P J m) (v : Fin A.patternCount)
    (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
    ‖(A.pattern v).coefficient a b u‖ ≤ A.patternMass := by
  classical
  have hmem : ‖(A.pattern v).coefficient a b u‖ ∈
      Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
        ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖) :=
    Set.mem_range_self (⟨a, b, u⟩ : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) ×
      P.BigAux J)
  have hbdd : BddAbove
      (Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
        ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) :=
    (Set.finite_range _).bddAbove
  have hnn : ∀ v' : Fin A.patternCount, 0 ≤ sSup
      (Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
        ‖(A.pattern v').coefficient z.1 z.2.1 z.2.2‖)) := by
    intro v'
    rcases Set.eq_empty_or_nonempty (Set.range (fun z : P.BigLabels (J + F.ell) ×
        P.BigLabels (J + F.ell) × P.BigAux J =>
        ‖(A.pattern v').coefficient z.1 z.2.1 z.2.2‖)) with h | h
    · simp [h]
    · obtain ⟨y, hy⟩ := h
      obtain ⟨z, rfl⟩ := Set.mem_range.mp hy
      exact le_trans (norm_nonneg _) (le_csSup (Set.finite_range _).bddAbove
        (Set.mem_range_self z))
  calc ‖(A.pattern v).coefficient a b u‖
      ≤ sSup (Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) ×
          P.BigAux J => ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) :=
        le_csSup hbdd hmem
    _ ≤ A.patternMass := by
        unfold Model.patternMass
        exact Finset.single_le_sum (fun v' _ => hnn v') (Finset.mem_univ v)

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.NormOsc
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph
open Erdos821.S2Core

lemma norm_imaginaryPower (n : ℕ) (ζ : ℝ) : ‖imaginaryPower n ζ‖ = 1 := by
  unfold imaginaryPower
  rw [Complex.norm_exp]
  have h0 : (ζ * Real.log (↑n : ℝ) * Complex.I).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [h0, Real.exp_zero]

lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  have h0 : (2 * Real.pi * t * Complex.I).re = 0 := by
    simp
  rw [h0, Real.exp_zero]

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.FreshBound
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph
open Erdos821.S2Core

lemma fresh_sum_eq {α : Type*} [Fintype α] [DecidableEq α] (mu : α → ℝ) (k : ℕ) :
    ∑ p : Fin k → α, ∏ i, mu (p i) = (∑ a, mu a) ^ k := by
  classical
  have h1 := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset α))
    (fun _ : Fin k => fun a : α => mu a)
  have lhs : (∏ _i : Fin k, ∑ _j : α, mu _j) = (∑ a, mu a) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have rhs : (∑ x ∈ Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset α)), ∏ i, mu (x i))
      = ∑ p : Fin k → α, ∏ i, mu (p i) := by
    rw [Fintype.piFinset_univ]
  -- h1 : ∏ i, ∑ j∈univ, mu j = ∑ x∈piFinset, ...
  -- lhs/rhs convert to match h1 (up to ∑ j∈univ vs ∑ j, which are defeq as both sum over univ)
  have h1' : (∏ _i : Fin k, ∑ _j : α, mu _j)
      = (∑ x ∈ Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset α)), ∏ i, mu (x i)) := h1
  rw [lhs, rhs] at h1'
  exact h1'.symm

lemma fresh_sum_bound {α : Type*} [Fintype α] [DecidableEq α] (mu : α → ℝ)
    (hmu_nonneg : ∀ a, 0 ≤ mu a) (hmu_sum : ∑ a, mu a ≤ 2) (k : ℕ) :
    ∑ p : Fin k → α, ∏ i, mu (p i) ≤ (2 : ℝ) ^ k := by
  rw [fresh_sum_eq]
  apply pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => hmu_nonneg a)) hmu_sum k

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.AuxSum
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

lemma mu_pos_of_V_pos (g : P.Group) (hV : 0 < P.V g) (p : P.Prime g) :
    0 < P.mu g p := by
  unfold PrimeGroups.mu
  have hp : 0 < (p.val : ℝ) := by
    have h := (P.prime g p.val p.property).pos
    exact_mod_cast h
  exact inv_pos.mpr (mul_pos hV hp)

lemma mu_sum_eq_one (g : P.Group) (hV : P.V g ≠ 0) :
    ∑ p : P.Prime g, P.mu g p = 1 := by
  have h1 : ∑ p : P.Prime g, P.mu g p
      = ∑ p ∈ P.primes g, (P.V g * (p : ℝ))⁻¹ := by
    apply Finset.sum_bij (fun p _ => p.val)
    · intro p _
      exact p.property
    · intro p _ q _ h
      exact Subtype.ext h
    · intro n hn
      exact ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩
    · intro p _
      rfl
  rw [h1]
  simp_rw [mul_inv, ← Finset.mul_sum]
  have hV' : (∑ p ∈ P.primes g, (p : ℝ)⁻¹) ≠ 0 := by
    have : P.V g = ∑ p ∈ P.primes g, (p : ℝ)⁻¹ := rfl
    rwa [this] at hV
  exact inv_mul_cancel₀ hV'

/-- Free-label integrations collapse to one, uniformly in J. -/
lemma auxMass_sum_eq_one (ν : Pattern P J F.ell m) (hV : ∀ g, P.V g ≠ 0) :
    ∑ u : P.Aux J, ν.auxMass u = 1 := by
  classical
  simp only [Pattern.auxMass]
  -- Do it in two stages: groups outer, slots inner via fresh_sum_eq.
  have hstep : ∀ g : P.Group, ∑ w : Fin J → P.Prime g, ∏ i, P.mu g (w i)
      = (∑ p : P.Prime g, P.mu g p) ^ J := fun g =>
    fresh_sum_eq (fun p : P.Prime g => P.mu g p) J
  have h2 : (∑ u : P.Aux J, ∏ g : P.Group, ∏ i : Fin J, P.mu g (u g i))
      = ∏ g : P.Group, ∑ w : Fin J → P.Prime g, ∏ i : Fin J, P.mu g (w i) := by
    have h3 := Finset.prod_univ_sum (fun g : P.Group => (Finset.univ : Finset (Fin J → P.Prime g)))
      (fun (g : P.Group) => fun w : Fin J → P.Prime g => ∏ i : Fin J, P.mu g (w i))
    have lhs : (∏ _g : P.Group, ∑ _w : Fin J → P.Prime _, ∏ _i : Fin J, P.mu _ _) =
        ∏ g : P.Group, ∑ w : Fin J → P.Prime g, ∏ i : Fin J, P.mu g (w i) := rfl
    have rhs : (∑ x ∈ Fintype.piFinset (fun _ : P.Group => (Finset.univ : Finset (Fin J → P.Prime _))),
        ∏ g : P.Group, ∏ i : Fin J, P.mu g (x g i))
        = ∑ u : P.Aux J, ∏ g : P.Group, ∏ i : Fin J, P.mu g (u g i) := by
      rw [Fintype.piFinset_univ]
    have h3' : (∏ _g : P.Group, ∑ _w : Fin J → P.Prime _, ∏ _i : Fin J, P.mu _ _) =
        (∑ x ∈ Fintype.piFinset (fun _ : P.Group => (Finset.univ : Finset (Fin J → P.Prime _))),
          ∏ g : P.Group, ∏ i : Fin J, P.mu g (x g i)) := h3
    rw [lhs, rhs] at h3'
    exact h3'.symm
  rw [h2]
  simp_rw [hstep, mu_sum_eq_one _ (hV _), one_pow, Finset.prod_const_one]

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.Analytic
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph
open Erdos821.S2Core

lemma visitQ_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (i : Fin (n + 1)) :
    0 < visitQ q n i := by
  unfold visitQ
  split
  · exact Real.sqrt_pos.mpr hq0
  · exact hq0

lemma visitQ_lt_one (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (i : Fin (n + 1)) :
    visitQ q n i < 1 := by
  unfold visitQ
  split
  · have h := Real.sqrt_lt_sqrt hq0.le hq1
    simpa using h
  · exact hq1

lemma eta_pos (F : FixedData) (n : ℕ) (i : Fin (n + 1)) : 0 < eta F n i := by
  unfold eta
  have h := visitQ_lt_one F.q F.q_pos F.q_lt n i
  linarith

lemma eta_lt_one (F : FixedData) (n : ℕ) (i : Fin (n + 1)) : eta F n i < 1 := by
  unfold eta
  have h := visitQ_pos F.q F.q_pos F.q_lt n i
  linarith

lemma L_pos_of_large (x : ℝ) (hx : 3 < x) : 0 < L x := by
  unfold L
  have h : Real.log 3 < Real.log x := Real.log_lt_log (by norm_num) hx
  have h3 : (0 : ℝ) < Real.log 3 := by
    have h1 : Real.log 1 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    simp at h1
    linarith
  linarith

lemma L_gt_one_of_large (x : ℝ) (hx : Real.exp 1 < x) : 1 < L x := by
  unfold L
  have h : Real.log (Real.exp 1) < Real.log x := Real.log_lt_log (Real.exp_pos _) hx
  simp at h
  linarith

end Erdos821.P3Edge

end
end
