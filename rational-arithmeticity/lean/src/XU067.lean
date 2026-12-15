module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU014
public import XU019
public import XU053
public import XU066
public import XUCommon

@[expose] public section

-- Source module Erdos821.P3Rare.Sectors
section
set_option autoImplicit false

/-! Final assembly of the rare-transfer estimate `MemoryRareTask`
(source §2, `lem:memory-rare`): the promotion sector is sparse in source
omissions and the store-only sector is sparse in target omissions; each is
bounded by contextwise weighted Schur, and the context constants sum to the
pattern mass times a `J`-independent power of `L(x)`. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Rare

open Erdos821.Blueprint.Graph
open Erdos821.S2Core


/-- Projected sparse-row context Schur bound; the zero-support hypothesis is
only required on retained sources. -/
theorem normBound_sum_projected_contexts_sparseRows'
    {α Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (mass w : α → ℝ) (keep : α → Prop)
    (K : κ → Ω → α → α → ℝ) (bad : κ → α → Ω → Prop)
    (R C : κ → ℝ) (B : ℕ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ j ω a b, 0 ≤ K j ω a b)
    (hR : ∀ j, 0 ≤ R j) (hC : ∀ j, 0 ≤ C j)
    (hD : 0 < (Fintype.card Ω : ℝ))
    (hrow : ∀ j a ω t, ∑ b ∈ t, K j ω a b * w b ≤ R j * w a)
    (hcol : ∀ j b ω s, ∑ a ∈ s, mass a * K j ω a b * w a ≤ C j * mass b * w b)
    (hbad : ∀ j a, (Finset.univ.filter (fun ω => keep a ∧ bad j a ω)).card ≤ B)
    (hzero : ∀ j a ω, keep a → ¬ bad j a ω → ∀ b, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω,
          (if keep a ∧ keep b then K j ω a b else 0) : ℝ) : ℂ))
      (∑ j, Real.sqrt ((R j * ((B : ℝ) / (Fintype.card Ω : ℝ))) * C j)) := by
  classical
  let K' : κ → Ω → α → α → ℝ := fun j ω a b =>
    if keep a ∧ keep b then K j ω a b else 0
  let bad' : κ → α → Ω → Prop := fun j a ω => keep a ∧ bad j a ω
  have hK' : ∀ j ω a b, 0 ≤ K' j ω a b := by
    intro j ω a b
    by_cases h : keep a ∧ keep b <;> simp [K', h, hK]
  have hrow' : ∀ j a ω t, ∑ b ∈ t, K' j ω a b * w b ≤ R j * w a := by
    intro j a ω t
    by_cases ha : keep a
    · simpa [K', ha, Finset.sum_filter] using hrow j a ω (t.filter keep)
    · simpa [K', ha] using mul_nonneg (hR j) (hw a).le
  have hcol' : ∀ j b ω s,
      ∑ a ∈ s, mass a * K' j ω a b * w a ≤ C j * mass b * w b := by
    intro j b ω s
    by_cases hb : keep b
    · simpa [K', hb, Finset.sum_filter] using hcol j b ω (s.filter keep)
    · simpa [K', hb] using mul_nonneg (mul_nonneg (hC j) (hm b)) (hw b).le
  have hbadConverted : ∀ j a,
      (@Finset.filter Ω (fun ω => bad' j a ω)
        (fun ω => Classical.propDecidable (bad' j a ω)) Finset.univ).card ≤ B := by
    intro j a
    have hf : (@Finset.filter Ω (fun ω => bad' j a ω)
        (fun ω => Classical.propDecidable (bad' j a ω)) Finset.univ) =
        Finset.univ.filter (fun ω => keep a ∧ bad j a ω) := by
      ext ω
      simp [bad']
    rw [hf]
    exact hbad j a
  have hzero' : ∀ j a ω, ¬ bad' j a ω → ∀ b, K' j ω a b = 0 := by
    intro j a ω hnot b
    by_cases ha : keep a
    · have hnb : ¬ bad j a ω := fun h => hnot (show keep a ∧ bad j a ω from ⟨ha, h⟩)
      by_cases hb : keep b
      · simp [K', ha, hb, hzero j a ω ha hnb b]
      · simp [K', ha, hb]
    · simp [K', ha]
  simpa [K'] using normBound_sum_contexts_sparseRows mass w K' bad' R C B
    hm hw hK' hR hC hD hrow' hcol' hbadConverted hzero'

/-- Projected sparse-column context Schur bound; the zero-support hypothesis
is only required on retained targets. -/
theorem normBound_sum_projected_contexts_sparseCols'
    {α Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (mass w : α → ℝ) (keep : α → Prop)
    (K : κ → Ω → α → α → ℝ) (bad : κ → α → Ω → Prop)
    (R C : κ → ℝ) (B : ℕ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ j ω a b, 0 ≤ K j ω a b)
    (hR : ∀ j, 0 ≤ R j) (hC : ∀ j, 0 ≤ C j)
    (hD : 0 < (Fintype.card Ω : ℝ))
    (hrow : ∀ j a ω t, ∑ b ∈ t, K j ω a b * w b ≤ R j * w a)
    (hcol : ∀ j b ω s, ∑ a ∈ s, mass a * K j ω a b * w a ≤ C j * mass b * w b)
    (hbad : ∀ j b, (Finset.univ.filter (fun ω => keep b ∧ bad j b ω)).card ≤ B)
    (hzero : ∀ j b ω, keep b → ¬ bad j b ω → ∀ a, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω,
          (if keep a ∧ keep b then K j ω a b else 0) : ℝ) : ℂ))
      (∑ j, Real.sqrt (R j * (C j * ((B : ℝ) / (Fintype.card Ω : ℝ))))) := by
  classical
  let K' : κ → Ω → α → α → ℝ := fun j ω a b =>
    if keep a ∧ keep b then K j ω a b else 0
  let bad' : κ → α → Ω → Prop := fun j b ω => keep b ∧ bad j b ω
  have hK' : ∀ j ω a b, 0 ≤ K' j ω a b := by
    intro j ω a b
    by_cases h : keep a ∧ keep b <;> simp [K', h, hK]
  have hrow' : ∀ j a ω t, ∑ b ∈ t, K' j ω a b * w b ≤ R j * w a := by
    intro j a ω t
    by_cases ha : keep a
    · simpa [K', ha, Finset.sum_filter] using hrow j a ω (t.filter keep)
    · simpa [K', ha] using mul_nonneg (hR j) (hw a).le
  have hcol' : ∀ j b ω s,
      ∑ a ∈ s, mass a * K' j ω a b * w a ≤ C j * mass b * w b := by
    intro j b ω s
    by_cases hb : keep b
    · simpa [K', hb, Finset.sum_filter] using hcol j b ω (s.filter keep)
    · simpa [K', hb] using mul_nonneg (mul_nonneg (hC j) (hm b)) (hw b).le
  have hbadConverted : ∀ j b,
      (@Finset.filter Ω (fun ω => bad' j b ω)
        (fun ω => Classical.propDecidable (bad' j b ω)) Finset.univ).card ≤ B := by
    intro j b
    have hf : (@Finset.filter Ω (fun ω => bad' j b ω)
        (fun ω => Classical.propDecidable (bad' j b ω)) Finset.univ) =
        Finset.univ.filter (fun ω => keep b ∧ bad j b ω) := by
      ext ω
      simp [bad']
    rw [hf]
    exact hbad j b
  have hzero' : ∀ j b ω, ¬ bad' j b ω → ∀ a, K' j ω a b = 0 := by
    intro j b ω hnot a
    by_cases hb : keep b
    · have hnb : ¬ bad j b ω := fun h => hnot (show keep b ∧ bad j b ω from ⟨hb, h⟩)
      by_cases ha : keep a
      · simp [K', ha, hb, hzero j b ω hb hnb a]
      · simp [K', ha, hb]
    · simp [K', hb]
  simpa [K'] using normBound_sum_contexts_sparseCols mass w K' bad' R C B
    hm hw hK' hR hC hD hrow' hcol' hbadConverted hzero'

theorem promotionContextKernel_nonneg {F : FixedData} {P : PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ promotionContextKernel A r theta i ctx O s t := by
  unfold promotionContextKernel
  apply mul_nonneg
  · exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  · apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    apply Finset.sum_nonneg
    intro c _
    dsimp only
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl

theorem storeOnlyContextKernel_nonneg {F : FixedData} {P : PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ storeOnlyContextKernel A r theta i ctx O s t := by
  unfold storeOnlyContextKernel
  apply mul_nonneg
  · exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  · apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    apply Finset.sum_nonneg
    intro c _
    dsimp only
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl

theorem promotionOmissionAverage_projectedNormBound'
    {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (keep : P.MemoryState (J + F.ell) → Prop)
    (mass w : P.MemoryState (J + F.ell) → ℝ)
    (R C : EdgeTransferContext A → ℝ) (B : ℕ)
    (hm : ∀ s, 0 ≤ mass s) (hw : ∀ s, 0 < w s)
    (hD : 0 < (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ))
    (hR : ∀ ctx, 0 ≤ R ctx) (hC : ∀ ctx, 0 ≤ C ctx)
    (hrow : ∀ ctx O s T,
      ∑ t ∈ T, promotionContextKernel A r theta i ctx O s t * w t ≤ R ctx * w s)
    (hcol : ∀ ctx O t S,
      ∑ s ∈ S, mass s * promotionContextKernel A r theta i ctx O s t * w s ≤
        C ctx * mass t * w t)
    (hbad : ∀ ctx s,
      (Finset.univ.filter (fun O => keep s ∧ promotionContextBadOmission A i ctx s O)).card ≤ B) :
    NormBound mass
      (projectKernel keep (fun s t =>
        (promotionOmissionAverageKernel A r.rho theta i s t : ℂ)))
      (∑ ctx : EdgeTransferContext A,
        Real.sqrt ((R ctx * ((B : ℝ) /
          (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ))) * C ctx)) := by
  classical
  let Ω := OmissionChoices P (J + F.ell) F.ell
  let K : EdgeTransferContext A → Ω → P.MemoryState (J + F.ell) →
      P.MemoryState (J + F.ell) → ℝ := fun ctx O s t =>
    promotionContextKernel A r theta i ctx O s t
  let bad : EdgeTransferContext A → P.MemoryState (J + F.ell) → Ω → Prop :=
    fun ctx s O => promotionContextBadOmission A i ctx s O
  have hK' : ∀ ctx O s t, 0 ≤ K ctx O s t := by
    intro ctx O s t
    exact promotionContextKernel_nonneg A r theta i ctx O s t
  have hrow' : ∀ ctx s O T, ∑ t ∈ T, K ctx O s t * w t ≤ R ctx * w s := by
    intro ctx s O T
    simpa [K] using hrow ctx O s T
  have hcol' : ∀ ctx t O S,
      ∑ s ∈ S, mass s * K ctx O s t * w s ≤ C ctx * mass t * w t := by
    intro ctx t O S
    simpa [K] using hcol ctx O t S
  have hbad' : ∀ ctx s,
      (Finset.univ.filter (fun O : Ω => keep s ∧ bad ctx s O)).card ≤ B := by
    intro ctx s
    simpa [bad] using hbad ctx s
  have hzero' : ∀ ctx s O, keep s → ¬ bad ctx s O → ∀ t, K ctx O s t = 0 := by
    intro ctx s O _ hnot t
    exact promotionContextKernel_zero_of_not_bad A r theta i ctx O s t hnot
  have hbase := normBound_sum_projected_contexts_sparseRows' mass w keep K bad R C B
    hm hw hK' hR hC hD hrow' hcol' hbad' hzero'
  have hEq (s t : P.MemoryState (J + F.ell)) :
      projectKernel keep (fun s t =>
        (promotionOmissionAverageKernel A r.rho theta i s t : ℂ)) s t =
      ∑ ctx : EdgeTransferContext A,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ O : Ω,
          (if keep s ∧ keep t then K ctx O s t else 0) : ℝ) : ℂ) := by
    by_cases hs : keep s <;> by_cases ht : keep t
    · simp only [projectKernel, hs, ht, and_self, ite_true]
      rw [promotionOmissionAverageKernel_context_sum]
      simp [K, Ω, Finset.mul_sum]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
  intro S T f g
  simpa only [hEq] using hbase S T f g

theorem storeOnlyOmissionAverage_projectedNormBound'
    {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
    (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (keep : P.MemoryState (J + F.ell) → Prop)
    (mass w : P.MemoryState (J + F.ell) → ℝ)
    (R C : EdgeTransferContext A → ℝ) (B : ℕ)
    (hm : ∀ s, 0 ≤ mass s) (hw : ∀ s, 0 < w s)
    (hD : 0 < (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ))
    (hR : ∀ ctx, 0 ≤ R ctx) (hC : ∀ ctx, 0 ≤ C ctx)
    (hrow : ∀ ctx O s T,
      ∑ t ∈ T, storeOnlyContextKernel A r theta i ctx O s t * w t ≤ R ctx * w s)
    (hcol : ∀ ctx O t S,
      ∑ s ∈ S, mass s * storeOnlyContextKernel A r theta i ctx O s t * w s ≤
        C ctx * mass t * w t)
    (hbad : ∀ ctx t,
      (Finset.univ.filter (fun O => keep t ∧ storeOnlyContextBadOmission A i ctx t O)).card ≤ B) :
    NormBound mass
      (projectKernel keep (fun s t =>
        (storeOnlyOmissionAverageKernel A r.rho theta i s t : ℂ)))
      (∑ ctx : EdgeTransferContext A,
        Real.sqrt (R ctx * (C ctx * ((B : ℝ) /
          (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ))))) := by
  classical
  let Ω := OmissionChoices P (J + F.ell) F.ell
  let K : EdgeTransferContext A → Ω → P.MemoryState (J + F.ell) →
      P.MemoryState (J + F.ell) → ℝ := fun ctx O s t =>
    storeOnlyContextKernel A r theta i ctx O s t
  let bad : EdgeTransferContext A → P.MemoryState (J + F.ell) → Ω → Prop :=
    fun ctx t O => storeOnlyContextBadOmission A i ctx t O
  have hK' : ∀ ctx O s t, 0 ≤ K ctx O s t := by
    intro ctx O s t
    exact storeOnlyContextKernel_nonneg A r theta i ctx O s t
  have hrow' : ∀ ctx s O T, ∑ t ∈ T, K ctx O s t * w t ≤ R ctx * w s := by
    intro ctx s O T
    simpa [K] using hrow ctx O s T
  have hcol' : ∀ ctx t O S,
      ∑ s ∈ S, mass s * K ctx O s t * w s ≤ C ctx * mass t * w t := by
    intro ctx t O S
    simpa [K] using hcol ctx O t S
  have hbad' : ∀ ctx t,
      (Finset.univ.filter (fun O : Ω => keep t ∧ bad ctx t O)).card ≤ B := by
    intro ctx t
    simpa [bad] using hbad ctx t
  have hzero' : ∀ ctx t O, keep t → ¬ bad ctx t O → ∀ s, K ctx O s t = 0 := by
    intro ctx t O _ hnot s
    exact storeOnlyContextKernel_zero_of_not_bad A r theta i ctx O s t hnot
  have hbase := normBound_sum_projected_contexts_sparseCols' mass w keep K bad R C B
    hm hw hK' hR hC hD hrow' hcol' hbad' hzero'
  have hEq (s t : P.MemoryState (J + F.ell)) :
      projectKernel keep (fun s t =>
        (storeOnlyOmissionAverageKernel A r.rho theta i s t : ℂ)) s t =
      ∑ ctx : EdgeTransferContext A,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ O : Ω,
          (if keep s ∧ keep t then K ctx O s t else 0) : ℝ) : ℂ) := by
    by_cases hs : keep s <;> by_cases ht : keep t
    · simp only [projectKernel, hs, ht, and_self, ite_true]
      rw [storeOnlyOmissionAverageKernel_context_sum]
      simp [K, Ω, Finset.mul_sum]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
  intro S T f g
  simpa only [hEq] using hbase S T f g

/-- Projected dirty edge kernel from projected sector bounds. -/
theorem normBound_projected_dirty_of_sectorBounds {F : FixedData}
    {P : PrimeGroups} {J m n : ℕ} (A : Model F P J m) (rho theta : ℝ)
    (i : Fin n) (phi : (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1)
    (mass : P.MemoryState (J + F.ell) → ℝ) (keep : P.MemoryState (J + F.ell) → Prop)
    (c₁ c₂ : ℝ) (hmass : ∀ s, 0 ≤ mass s)
    (hprom : NormBound mass
      (projectKernel keep (fun s t => (promotionOmissionAverageKernel A rho theta i s t : ℂ))) c₁)
    (hstore : NormBound mass
      (projectKernel keep (fun s t => (storeOnlyOmissionAverageKernel A rho theta i s t : ℂ))) c₂) :
    NormBound mass (projectKernel keep (memoryEdgeKernel A n rho theta i .dirty phi))
      (c₁ + c₂) := by
  classical
  let K₁ : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ := fun s t =>
    if keep s ∧ keep t then promotionOmissionAverageKernel A rho theta i s t else 0
  let K₂ : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ := fun s t =>
    if keep s ∧ keep t then storeOnlyOmissionAverageKernel A rho theta i s t else 0
  have e₁ : (fun s t => ((K₁ s t : ℝ) : ℂ)) =
      projectKernel keep (fun s t => (promotionOmissionAverageKernel A rho theta i s t : ℂ)) := by
    funext s t
    simp only [K₁, projectKernel]
    split_ifs <;> simp
  have e₂ : (fun s t => ((K₂ s t : ℝ) : ℂ)) =
      projectKernel keep (fun s t => (storeOnlyOmissionAverageKernel A rho theta i s t : ℂ)) := by
    funext s t
    simp only [K₂, projectKernel]
    split_ifs <;> simp
  apply normBound_of_two_positive_dominations mass _ K₁ K₂ c₁ c₂ hmass
  · intro s t
    simp only [K₁]
    split_ifs
    · exact promotionOmissionAverageKernel_nonneg A rho theta i s t
    · exact le_rfl
  · intro s t
    simp only [K₂]
    split_ifs
    · exact storeOnlyOmissionAverageKernel_nonneg A rho theta i s t
    · exact le_rfl
  · intro s t
    simp only [K₁, K₂, projectKernel]
    split_ifs
    · simpa [promotionOmissionAverageKernel, storeOnlyOmissionAverageKernel] using
        memoryEdgeKernel_dirty_omission_domination A rho theta i phi hphi s t
    · simp
  · rw [e₁]
    exact hprom
  · rw [e₂]
    exact hstore

theorem normBound_mono' {α : Type*} {mass : α → ℝ} {K : α → α → ℂ} {c c' : ℝ}
    (h : NormBound mass K c) (hc : c ≤ c') : NormBound mass K c' := by
  intro S T f g
  refine le_trans (h S T f g) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end Erdos821.P3Rare

end
end

-- Source module Erdos821.P3Rare.Proof
section
set_option autoImplicit false

/-! The exact rare-transfer task `Erdos821.S2Core.MemoryRareTask`. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Rare

open Erdos821.Blueprint.Graph
open Erdos821.S2Core

theorem memoryRareTask_holds (F : FixedData) (r : MemoryParameters F) :
    MemoryRareTask F r := by
  classical
  intro m C₁
  obtain ⟨Cprom, _hCprom_pos, hCprom⟩ :=
    Erdos821.P3Edge.promo_allmaps_bound r.rho r.rho_pos r.rho_lt (F.ell + m)
  obtain ⟨Csmall0, hCsmall0_pos, hCsmall0⟩ :=
    Erdos821.P3Edge.small_count_damp F.q F.q_pos F.q_lt F.ell
  have hCb_ge : 1 ≤ Erdos821.P3Edge.bigGroupConst F r m Cprom :=
    Erdos821.P3Edge.bigGroupConst_ge_one F r m Cprom
  have hCcol_ge : 1 ≤ Erdos821.P3Edge.colRevConst F m :=
    Erdos821.P3Edge.colRevConst_ge_one F m
  have hCs_ge : 1 ≤ max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) := le_max_left _ _
  -- Group constants of the product of the row and column constants.
  let CB2 : ℝ := Erdos821.P3Edge.colRevConst F m *
    Erdos821.P3Edge.bigGroupConst F r m Cprom *
    Erdos821.P3Edge.bigGroupConst F r m Cprom
  let CS2 : ℝ := max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) *
    max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)
  have hCB2_ge : 1 ≤ CB2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCcol_ge hCb_ge) hCb_ge
  have hCS2_ge : 1 ≤ CS2 := one_le_mul_of_one_le_of_one_le hCs_ge hCs_ge
  let Kbig : ℝ := F.C₀ * Real.log CB2
  let Ksmall : ℝ := F.C₀ * Real.log CS2
  have hKbig_nn : 0 ≤ Kbig := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCB2_ge)
  have hKsmall_nn : 0 ≤ Ksmall := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCS2_ge)
  refine ⟨C₁ + Kbig + Ksmall, fun J C₂ => ?_⟩
  obtain ⟨xp, hxp⟩ := promotionContextBadOmission_card_le_eventually F C₂ J m
  obtain ⟨xs, hxs⟩ := storeOnlyContextBadOmission_card_le_eventually F C₂ J m
  let xfact : ℝ := 10 * ((Erdos821.P3Edge.taylorTerms F).factorial : ℝ)
  refine ⟨max (max 3 (Real.exp xfact)) (max xp xs), ?_⟩
  intro x hx P hP A hA hk0 hk theta i phi hphi
  have hx_base : max 3 (Real.exp xfact) ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx_base
  have hxexp : Real.exp xfact ≤ x := le_trans (le_max_right _ _) hx_base
  have hxps : max xp xs ≤ x := le_trans (le_max_right _ _) hx
  have hxp' : x ≥ xp := le_trans (le_max_left _ _) hxps
  have hxs' : x ≥ xs := le_trans (le_max_right _ _) hxps
  have hL1 : 1 < L x := Erdos821.P3Edge.one_lt_L hx3
  have hLpos : 0 < L x := lt_trans zero_lt_one hL1
  have hx1 : 1 ≤ L x := hL1.le
  have hL10 : 10 * ((Erdos821.P3Edge.taylorTerms F).factorial : ℝ) ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos _) hxexp
    rwa [Real.log_exp] at hlog
  have hVlo : ∀ g : P.Group, F.vMin ≤ P.V g := fun g => (hP.2.2.2.2.1 g).1
  have hVhi : ∀ g : P.Group, P.V g ≤ F.vMax := fun g => (hP.2.2.2.2.1 g).2
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => Erdos821.P3Edge.V_pos_of_adm hP g
  have hVne : ∀ g : P.Group, P.V g ≠ 0 := fun g => ne_of_gt (hVpos g)
  have htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 ≤ tiltedMu F P (N x) g.val p :=
    fun g p => (Erdos821.P3Edge.tiltedMu_pos hx1 hP (N x) rfl hL10 g p).le
  have htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p ≤ 2 :=
    fun g => Erdos821.P3Edge.tiltedMu_sum_le_two hx1 hP (N x) rfl hL10 g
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
  have hbig_pow : CB2 ^ Fintype.card P.BigGroup ≤ (L x) ^ Kbig :=
    Erdos821.P3Edge.pow_groups_le_rpow CB2 (lt_of_lt_of_le zero_lt_one hCB2_ge) _
      F.C₀ (L x) Kbig F.C₀_pos hL1 hKbig_nn (le_refl _) hcard_big
  have hsmall_pow : CS2 ^ Fintype.card P.SmallGroup ≤ (L x) ^ Ksmall :=
    Erdos821.P3Edge.pow_groups_le_rpow CS2 (lt_of_lt_of_le zero_lt_one hCS2_ge) _
      F.C₀ (L x) Ksmall F.C₀_pos hL1 hKsmall_nn (le_refl _) hcard_small
  -- Context constants.
  let Gr : ℝ := Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
    (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup
  let Gc : ℝ := Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup *
    Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
    (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup
  have hGr : 1 ≤ Gr :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCb_ge) (one_le_pow₀ hCs_ge)
  have hGc : 1 ≤ Gc :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCcol_ge) (one_le_pow₀ hCb_ge))
      (one_le_pow₀ hCs_ge)
  have hGG : Gr * Gc = CB2 ^ Fintype.card P.BigGroup * CS2 ^ Fintype.card P.SmallGroup := by
    simp only [Gr, Gc, CB2, CS2, mul_pow]
    ring
  let BP : ℝ := (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ)
  have hBP : 0 < BP := by
    have : Nonempty (P.BigPermutations (J + F.ell)) := ⟨fun _ => Equiv.refl _⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have haux : ∀ (v : Fin A.patternCount) (u : P.Aux J), 0 ≤ (A.pattern v).auxMass u := by
    intro v u
    unfold Pattern.auxMass
    apply Finset.prod_nonneg
    intro g _
    apply Finset.prod_nonneg
    intro j _
    exact (Erdos821.P3Edge.mu_pos_of_V_pos g (hVpos g) (u g j)).le
  let a : EdgeTransferContext A → ℝ := fun ctx =>
    Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 / BP
  have ha : ∀ ctx, 0 ≤ a ctx := fun ctx =>
    div_nonneg (mul_nonneg (Erdos821.P3Edge.patternSup_nonneg A ctx.1)
      (haux ctx.1 ctx.2.1)) hBP.le
  let R : EdgeTransferContext A → ℝ := fun ctx => a ctx * Gr
  let C : EdgeTransferContext A → ℝ := fun ctx => a ctx * Gc
  have hR : ∀ ctx, 0 ≤ R ctx := fun ctx => mul_nonneg (ha ctx) (by linarith)
  have hC : ∀ ctx, 0 ≤ C ctx := fun ctx => mul_nonneg (ha ctx) (by linarith)
  let keep : P.MemoryState (J + F.ell) → Prop := fun s => P.memorySize s ≤ memoryCutoff x
  have hm : ∀ s : P.MemoryState (J + F.ell), 0 ≤ P.memoryMass F J (N x) s := fun s =>
    Erdos821.P3Edge.memoryMass_nonneg F J (N x) hVpos htilted_nn s
  have hw : ∀ s : P.MemoryState (J + F.ell), 0 < P.memoryWeight r.v s := fun s => Erdos821.P3Edge.memoryWeight_pos r s
  let Ωc : ℝ := (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)
  have hΩ : Ωc = (omissionNumber F P J : ℝ) := by
    simp only [Ωc]
    rw [omissionChoices_card_eq_number]
  have hΩpos : 0 < Ωc := by
    rw [hΩ]
    unfold omissionNumber
    exact_mod_cast pow_pos (Nat.choose_pos (Nat.le_add_left _ _)) _
  -- Promotion sector.
  have hprom := promotionOmissionAverage_projectedNormBound' A r theta i keep
    (P.memoryMass F J (N x)) (P.memoryWeight r.v) R C (memoryCutoff x) hm hw hΩpos hR hC
    (by
      intro ctx O s T
      have h := promotionContextKernel_rowCost_le A r theta i ctx O s T hVlo hVpos
        htilted_nn htilted_sum Cprom Csmall0 hCsmall0_pos hCprom hCsmall0
      refine le_trans h (le_of_eq ?_)
      simp only [R, a, Gr, BP]
      ring)
    (by
      intro ctx O t S
      have h := promotionContextKernel_columnCost_le A r theta i ctx O t S hVlo hVhi
        htilted_nn htilted_sum Cprom Csmall0 hCsmall0_pos hCprom hCsmall0
      refine le_trans h (le_of_eq ?_)
      simp only [C, a, Gc, BP]
      ring)
    (by
      intro ctx s
      by_cases hs : keep s
      · refine le_trans (Finset.card_le_card ?_) (hxp x hxp' P hP A hk0 hk (N x) i ctx s hs)
        intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
        exact hO.2
      · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
        refine Finset.card_eq_zero.mpr ?_
        ext O
        simp [hs])
  -- Store-only sector.
  have hstore := storeOnlyOmissionAverage_projectedNormBound' A r theta i keep
    (P.memoryMass F J (N x)) (P.memoryWeight r.v) R C (memoryCutoff x) hm hw hΩpos hR hC
    (by
      intro ctx O s T
      have h := storeOnlyContextKernel_rowCost_le A r theta i ctx O s T hVlo hVpos
        htilted_nn htilted_sum Cprom Csmall0 hCsmall0_pos hCprom hCsmall0
      refine le_trans h (le_of_eq ?_)
      simp only [R, a, Gr, BP]
      ring)
    (by
      intro ctx O t S
      have h := storeOnlyContextKernel_columnCost_le A r theta i ctx O t S hVlo hVhi
        htilted_nn htilted_sum Cprom Csmall0 hCsmall0_pos hCprom hCsmall0
      refine le_trans h (le_of_eq ?_)
      simp only [C, a, Gc, BP]
      ring)
    (by
      intro ctx t
      by_cases ht : keep t
      · refine le_trans (Finset.card_le_card ?_) (hxs x hxs' P hP A hk0 hk (N x) i ctx t ht)
        intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
        exact hO.2
      · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
        refine Finset.card_eq_zero.mpr ?_
        ext O
        simp [ht])
  have hdirty := normBound_projected_dirty_of_sectorBounds A r.rho theta i phi hphi
    (P.memoryMass F J (N x)) keep _ _ hm hprom hstore
  -- Evaluate the context constants.
  let X : ℝ := Real.sqrt (Gr * Gc * ((memoryCutoff x : ℝ) / Ωc))
  have hsqrtP : ∀ ctx, Real.sqrt ((R ctx * ((memoryCutoff x : ℝ) / Ωc)) * C ctx) =
      a ctx * X := by
    intro ctx
    have e : (R ctx * ((memoryCutoff x : ℝ) / Ωc)) * C ctx =
        (a ctx) ^ 2 * (Gr * Gc * ((memoryCutoff x : ℝ) / Ωc)) := by
      simp only [R, C]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha ctx)]
  have hsqrtS : ∀ ctx, Real.sqrt (R ctx * (C ctx * ((memoryCutoff x : ℝ) / Ωc))) =
      a ctx * X := by
    intro ctx
    have e : R ctx * (C ctx * ((memoryCutoff x : ℝ) / Ωc)) =
        (a ctx) ^ 2 * (Gr * Gc * ((memoryCutoff x : ℝ) / Ωc)) := by
      simp only [R, C]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha ctx)]
  have hsum_a : ∑ ctx, a ctx = A.patternMass := by
    rw [← Erdos821.P3Edge.sum_patternSup_eq]
    change ∑ ctx : Fin A.patternCount × P.Aux J × P.BigPermutations (J + F.ell),
        Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 / BP = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e : ∀ u : P.Aux J,
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) *
          (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u / BP) =
        Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u := by
      intro u
      change BP * (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u / BP) = _
      field_simp
    simp_rw [e]
    rw [← Finset.mul_sum, Erdos821.P3Edge.auxMass_sum_eq_one (A.pattern v) hVne, mul_one]
  have hconstP : (∑ ctx : EdgeTransferContext A,
      Real.sqrt ((R ctx * ((memoryCutoff x : ℝ) / Ωc)) * C ctx)) = A.patternMass * X := by
    simp_rw [hsqrtP]
    rw [← Finset.sum_mul, hsum_a]
  have hconstS : (∑ ctx : EdgeTransferContext A,
      Real.sqrt (R ctx * (C ctx * ((memoryCutoff x : ℝ) / Ωc)))) = A.patternMass * X := by
    simp_rw [hsqrtS]
    rw [← Finset.sum_mul, hsum_a]
  -- The power of `L(x)`.
  have hGG1 : 1 ≤ Gr * Gc := one_le_mul_of_one_le_of_one_le hGr hGc
  have hsqrtGG : Real.sqrt (Gr * Gc) ≤ (L x) ^ Kbig * (L x) ^ Ksmall := by
    have h1 : Real.sqrt (Gr * Gc) ≤ Gr * Gc := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    calc Real.sqrt (Gr * Gc) ≤ Gr * Gc := h1
      _ = CB2 ^ Fintype.card P.BigGroup * CS2 ^ Fintype.card P.SmallGroup := hGG
      _ ≤ (L x) ^ Kbig * (L x) ^ Ksmall :=
        mul_le_mul hbig_pow hsmall_pow (pow_nonneg (by linarith) _)
          (Real.rpow_nonneg hLpos.le _)
  have hX : X = Real.sqrt (Gr * Gc) * Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := by
    simp only [X]
    rw [Real.sqrt_mul (by linarith)]
  have hpm0 : 0 ≤ A.patternMass := Erdos821.P3Edge.patternMass_nonneg A
  have hmain : A.patternMass * X ≤
      (L x) ^ (C₁ + Kbig + Ksmall) *
        Real.sqrt ((memoryCutoff x : ℝ) / (omissionNumber F P J : ℝ)) := by
    rw [hX, ← hΩ, Real.rpow_add hLpos, Real.rpow_add hLpos]
    have hs0 : 0 ≤ Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := Real.sqrt_nonneg _
    have hq0 : 0 ≤ Real.sqrt (Gr * Gc) := Real.sqrt_nonneg _
    calc A.patternMass * (Real.sqrt (Gr * Gc) * Real.sqrt ((memoryCutoff x : ℝ) / Ωc))
        = (A.patternMass * Real.sqrt (Gr * Gc)) * Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := by
          ring
      _ ≤ ((L x) ^ C₁ * ((L x) ^ Kbig * (L x) ^ Ksmall)) *
            Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := by
          apply mul_le_mul_of_nonneg_right _ hs0
          exact mul_le_mul hA hsqrtGG hq0 (Real.rpow_nonneg hLpos.le _)
      _ = (L x) ^ C₁ * (L x) ^ Kbig * (L x) ^ Ksmall *
            Real.sqrt ((memoryCutoff x : ℝ) / Ωc) := by ring
  rw [hconstP, hconstS] at hdirty
  refine normBound_mono' hdirty ?_
  linarith

end Erdos821.P3Rare

open Erdos821.Blueprint.Graph Erdos821.S2Core in
theorem Erdos821.S2Core.MemoryRareTask_proof (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.MemoryRareTask F r :=
  Erdos821.P3Rare.memoryRareTask_holds F r

open Erdos821.Blueprint.Graph in
example (F : FixedData) (r : MemoryParameters F) : Erdos821.S2Core.MemoryRareTask F r :=
  Erdos821.S2Core.MemoryRareTask_proof F r

end
end

-- Source module Erdos821.P5.LabelActions
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

def labelsActionEquiv (P : PrimeGroups) {M : ℕ} (π : P.Permutations M) :
    P.Labels M ≃ P.Labels M where
  toFun := P.act π
  invFun := P.act (fun g => (π g).symm)
  left_inv a := by funext g i; simp [PrimeGroups.act]
  right_inv a := by funext g i; simp [PrimeGroups.act]

theorem physical_act_iff (P : PrimeGroups) {M : ℕ} (π : P.Permutations M)
    (n : ℤ) (a : P.Labels M) : P.physical M n (P.act π a) ↔ P.physical M n a := by
  constructor
  · intro ha g
    refine ⟨?_, ?_⟩
    · intro i j hij
      have h : (P.act π a) g ((π g).symm i) = (P.act π a) g ((π g).symm j) := by
        simpa only [PrimeGroups.act, Equiv.apply_symm_apply] using hij
      exact (π g).symm.injective ((ha g).1 h)
    · intro i
      simpa only [PrimeGroups.act, Equiv.apply_symm_apply] using (ha g).2 ((π g).symm i)
  · intro ha g
    exact ⟨(ha g).1.comp (π g).injective, fun i => (ha g).2 (π g i)⟩

theorem stateMass_act {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (π : P.Permutations (J + F.ell)) (n : ℤ) (a : A.Labels) :
    A.stateMass (n, P.act π a) = A.stateMass (n, a) := by
  unfold Model.stateMass
  rw [physical_act_iff]

theorem sum_labels_act (P : PrimeGroups) {M : ℕ} (π : P.Permutations M)
    {R : Type*} [AddCommMonoid R] (f : P.Labels M → R) :
    (∑ a : P.Labels M, f (P.act π a)) = ∑ a : P.Labels M, f a :=
  (labelsActionEquiv P π).sum_comp f

theorem sum_four_swap_blocks {α β γ δ R : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [AddCommMonoid R] (f : α → β → γ → δ → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (α × β)))
    (t := (Finset.univ : Finset (γ × δ))) (f := fun ab cd => f ab.1 ab.2 cd.1 cd.2)
  simpa only [Fintype.sum_prod_type] using h

theorem stateMass_mul_physicalRaw {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (absolute : Bool) (z z' : A.State) :
    (A.stateMass z : ℂ) * A.physicalRaw absolute z z' =
      (P.markMass (J + F.ell) : ℂ) * A.physicalRaw absolute z z' := by
  by_cases hz : P.physical (J + F.ell) z.1 z.2
  · simp only [Model.stateMass, hz, if_true]
  · have hraw : A.physicalRaw absolute z z' = 0 := by
      simp only [Model.physicalRaw, hz, false_and, if_false]
    rw [hraw, mul_zero, mul_zero]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.RootPairing
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

def physicalRootBlock {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (absolute : Bool) (n n' : ℤ) : ℂ :=
  ∑ a : A.Labels, ∑ b : A.Labels,
    (A.stateMass (n, a) : ℂ) * A.physicalKernel absolute (n, a) (n', b)

def rawRootBlock {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (absolute : Bool) (n n' : ℤ) : ℂ :=
  ∑ a : A.Labels, ∑ b : A.Labels,
    (A.stateMass (n, a) : ℂ) * A.physicalRaw absolute (n, a) (n', b)

theorem rawRootBlock_act {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (absolute : Bool) (n n' : ℤ)
    (π τ : P.Permutations (J + F.ell)) :
    (∑ a : A.Labels, ∑ b : A.Labels, (A.stateMass (n, a) : ℂ) *
      A.physicalRaw absolute (n, P.act π a) (n', P.act τ b)) =
        rawRootBlock A absolute n n' := by
  calc
    _ = ∑ a : A.Labels, ∑ b : A.Labels, (A.stateMass (n, P.act π a) : ℂ) *
        A.physicalRaw absolute (n, P.act π a) (n', P.act τ b) := by
      simp_rw [stateMass_act]
    _ = ∑ a : A.Labels, ∑ b : A.Labels, (A.stateMass (n, a) : ℂ) *
        A.physicalRaw absolute (n, a) (n', P.act τ b) :=
      sum_labels_act P π (fun a : A.Labels => ∑ b : A.Labels,
        (A.stateMass (n, a) : ℂ) * A.physicalRaw absolute (n, a) (n', P.act τ b))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      exact sum_labels_act P τ (fun b : A.Labels =>
        (A.stateMass (n, a) : ℂ) * A.physicalRaw absolute (n, a) (n', b))

/-- Summing every endpoint list removes the two independent permutation
projections, with their exact normalization. -/
theorem physicalRootBlock_eq_raw {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (absolute : Bool) (n n' : ℤ) :
    physicalRootBlock A absolute n n' = rawRootBlock A absolute n n' := by
  let N : ℂ := Fintype.card (P.Permutations (J + F.ell))
  have hN : N ≠ 0 := by
    have hcard : 0 < Fintype.card (P.Permutations (J + F.ell)) :=
      Fintype.card_pos_iff.mpr ⟨fun g => Equiv.refl _⟩
    dsimp [N]
    exact_mod_cast Nat.ne_of_gt hcard
  have hexpand : physicalRootBlock A absolute n n' = (N ^ 2)⁻¹ *
      ∑ a : A.Labels, ∑ b : A.Labels,
        ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
          (A.stateMass (n, a) : ℂ) * A.physicalRaw absolute (n, P.act π a) (n', P.act τ b) := by
    unfold physicalRootBlock Model.physicalKernel
    change (∑ a : A.Labels, ∑ b : A.Labels, (A.stateMass (n, a) : ℂ) *
      ((N ^ 2)⁻¹ * ∑ π, ∑ τ, A.physicalRaw absolute (n, P.act π a) (n', P.act τ b))) = _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro π hπ
    apply Finset.sum_congr rfl
    intro τ hτ
    ring
  rw [hexpand, sum_four_swap_blocks]
  simp_rw [rawRootBlock_act]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (N ^ 2)⁻¹ * (N * (N * rawRootBlock A absolute n n')) = _
  field_simp [hN] <;> ring

theorem rawRootBlock_eq_markMass {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (absolute : Bool) (n n' : ℤ) :
    rawRootBlock A absolute n n' = (P.markMass (J + F.ell) : ℂ) *
      ∑ a : A.Labels, ∑ b : A.Labels, A.physicalRaw absolute (n, a) (n', b) := by
  unfold rawRootBlock
  simp_rw [stateMass_mul_physicalRaw, ← Finset.mul_sum]

/-- Exact finite pairing expansion for endpoint vectors depending only on
the integer root, before any transference or analytic estimate. -/
theorem pairing_root_raw {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (X : ℝ) (T : Finset ℤ) (f g : ℤ → ℂ) :
    A.pairing X (T.product Finset.univ) f (fun z => g z.1) =
      ∑ n ∈ dyad X, ∑ n' ∈ T,
        star (f n) * g n' * (P.markMass (J + F.ell) : ℂ) *
          ∑ a : A.Labels, ∑ b : A.Labels, A.physicalRaw false (n, a) (n', b) := by
  unfold Model.pairing
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_comm]
  change (∑ z ∈ T.product (Finset.univ : Finset A.Labels), ∑ a : A.Labels,
    (A.stateMass (n, a) : ℂ) * star (f n) * A.physicalKernel false (n, a) z * g z.1) = _
  simp only [Finset.product_eq_sprod]
  rw [Finset.sum_product T (Finset.univ : Finset A.Labels)
    (fun z : A.State => ∑ a : A.Labels,
      (A.stateMass (n, a) : ℂ) * star (f n) * A.physicalKernel false (n, a) z * g z.1)]
  apply Finset.sum_congr rfl
  intro n' hn'
  rw [Finset.sum_comm]
  have hblock : (∑ a : A.Labels, ∑ b : A.Labels,
      (A.stateMass (n, a) : ℂ) * star (f n) * A.physicalKernel false (n, a) (n', b) * g n') =
        (star (f n) * g n') * physicalRootBlock A false n n' := by
    unfold physicalRootBlock
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [hblock, physicalRootBlock_eq_raw, rawRootBlock_eq_markMass]
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.HarmonicLists
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Graph

/-- All slots, including small groups, enter the physical list product. -/
def listProduct (P : PrimeGroups) {M : ℕ} (a : P.Labels M) : ℕ :=
  ∏ g, ∏ i, (a g i).val

def listLaw (P : PrimeGroups) {M : ℕ} (a : P.Labels M) : ℝ :=
  ∏ g, ∏ i, P.mu g (a g i)

theorem listProduct_pos (P : PrimeGroups) {M : ℕ} (a : P.Labels M) :
    0 < listProduct P a := by
  apply Finset.prod_pos
  intro g hg
  apply Finset.prod_pos
  intro i hi
  exact (P.prime g _ (a g i).property).pos

theorem list_values_injective (P : PrimeGroups) {M : ℕ} (a : P.Labels M)
    (ha : ∀ g, Function.Injective (a g)) :
    Function.Injective (fun j : P.Group × Fin M => (a j.1 j.2).val) := by
  rintro ⟨g, i⟩ ⟨h, j⟩ heq
  have hgh : g = h := by
    by_contra hne
    apply Finset.disjoint_left.mp (P.disjoint g h hne) (a g i).property
    simpa only [heq] using (a h j).property
  subst h
  have hij : i = j := ha g (Subtype.ext heq)
  subst j
  rfl

theorem listProduct_eq_image (P : PrimeGroups) {M : ℕ} (a : P.Labels M)
    (ha : ∀ g, Function.Injective (a g)) :
    listProduct P a = ∏ p ∈ Finset.univ.image (fun j : P.Group × Fin M => (a j.1 j.2).val), p := by
  rw [Finset.prod_image (fun u hu v hv h => list_values_injective P a ha h)]
  exact (Fintype.prod_prod_type (fun j : P.Group × Fin M => (a j.1 j.2).val)).symm

theorem listProduct_primeFactors (P : PrimeGroups) {M : ℕ} (a : P.Labels M)
    (ha : ∀ g, Function.Injective (a g)) :
    (listProduct P a).primeFactors ⊆ P.allPrimes := by
  rw [listProduct_eq_image P a ha, Nat.primeFactors_prod]
  · intro p hp
    obtain ⟨⟨g, i⟩, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, (a g i).property⟩
  · intro p hp
    obtain ⟨⟨g, i⟩, hi, rfl⟩ := Finset.mem_image.mp hp
    exact P.prime g _ (a g i).property

/-- Distinct labels in disjoint prime groups form a square-free divisor of the root. -/
theorem listProduct_dvd (P : PrimeGroups) {M n : ℕ} (a : P.Labels M)
    (ha : ∀ g, Function.Injective (a g)) (hd : ∀ g i, (a g i).val ∣ n) :
    listProduct P a ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [listProduct_eq_image P a ha]
  apply dvd_trans (Finset.prod_dvd_prod_of_subset _ n.primeFactors id ?_)
    (Nat.prod_primeFactors_dvd n)
  intro p hp
  obtain ⟨⟨g, i⟩, hi, rfl⟩ := Finset.mem_image.mp hp
  exact Nat.mem_primeFactors.mpr ⟨P.prime g _ (a g i).property, hd g i, hn⟩

theorem physical_listProduct_dvd (P : PrimeGroups) {M : ℕ} {n : ℤ} (a : P.Labels M)
    (hn : 0 ≤ n) (ha : P.physical M n a) : listProduct P a ∣ n.toNat := by
  apply listProduct_dvd P a (fun g => (ha g).1)
  intro g i
  apply Int.natCast_dvd_natCast.mp
  simpa only [Int.toNat_of_nonneg hn] using (ha g).2 i

theorem markMass_nonneg (P : PrimeGroups) (M : ℕ) (hV : ∀ g, 0 < P.V g) :
    0 ≤ P.markMass M := by
  unfold PrimeGroups.markMass
  exact Finset.prod_nonneg (fun g hg => zpow_nonneg (hV g).le _)

theorem listLaw_nonneg (P : PrimeGroups) {M : ℕ} (a : P.Labels M)
    (hV : ∀ g, 0 ≤ P.V g) : 0 ≤ listLaw P a := by
  apply Finset.prod_nonneg
  intro g hg
  apply Finset.prod_nonneg
  intro i hi
  exact inv_nonneg.mpr (mul_nonneg (hV g) (Nat.cast_nonneg _))

theorem group_law_sum (P : PrimeGroups) (g : P.Group) (hV : P.V g ≠ 0) :
    (∑ p : P.Prime g, P.mu g p) = 1 := by
  simp only [PrimeGroups.mu, mul_inv_rev]
  rw [← Finset.sum_mul]
  have hs : (∑ p : P.Prime g, (p.val : ℝ)⁻¹) = P.V g := by
    exact Finset.sum_attach (P.primes g) (fun p : ℕ => (p : ℝ)⁻¹)
  rw [hs, mul_inv_cancel₀ hV]

theorem listLaw_sum (P : PrimeGroups) (M : ℕ) (hV : ∀ g, P.V g ≠ 0) :
    (∑ a : P.Labels M, listLaw P a) = 1 := by
  unfold listLaw
  change (∑ a : ∀ g : P.Group, Fin M → P.Prime g, ∏ g, ∏ i, P.mu g (a g i)) = 1
  rw [← Fintype.prod_sum
    (fun g : P.Group => fun a : Fin M → P.Prime g => ∏ i, P.mu g (a i))]
  have hs (g : P.Group) : (∑ a : Fin M → P.Prime g, ∏ i, P.mu g (a i)) = 1 := by
    rw [← Fintype.sum_pow, group_law_sum P g (hV g), one_pow]
  simp_rw [hs]
  exact Finset.prod_const_one

theorem listLaw_eq_harmonic (P : PrimeGroups) {M : ℕ} (a : P.Labels M) :
    listLaw P a = P.markMass M / (listProduct P a : ℝ) := by
  unfold listLaw listProduct PrimeGroups.markMass PrimeGroups.mu
  simp only [Nat.cast_prod, mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [div_eq_mul_inv, zpow_neg, zpow_natCast, Finset.prod_inv_distrib]

/-- Restricting the full independent harmonic law to injective lists costs at most one. -/
theorem physical_list_harmonic_mass (P : PrimeGroups) (M : ℕ)
    (hV : ∀ g, 0 < P.V g) :
    (∑ a ∈ (Finset.univ : Finset (P.Labels M)).filter (fun a => ∀ g, Function.Injective (a g)),
      P.markMass M / (listProduct P a : ℝ)) ≤ 1 := by
  simp_rw [← listLaw_eq_harmonic]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun a ha hnot => listLaw_nonneg P a (fun g => (hV g).le))).trans
  exact (listLaw_sum P M (fun g => (hV g).ne')).le

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ProductProbability
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core

def productLaw {ι : Type*} [Fintype ι] {α : ι → Type*}
    (w : ∀ i, α i → ℝ) (z : ∀ i, α i) : ℝ := ∏ i, w i (z i)

theorem productLaw_nonneg {ι : Type*} [Fintype ι] {α : ι → Type*}
    (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a) (z : ∀ i, α i) :
    0 ≤ productLaw w z := Finset.prod_nonneg (fun i hi => hw i (z i))

theorem productLaw_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (hs : ∀ i, (∑ a, w i a) = 1) :
    (∑ z : ∀ i, α i, productLaw w z) = 1 := by
  unfold productLaw
  rw [← Fintype.prod_sum]
  simp only [hs, Finset.prod_const_one]

theorem productLaw_splitAt {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (w : ∀ i, α i → ℝ) (i : ι) (z : ∀ i, α i) :
    productLaw w z = w i (z i) *
      productLaw (fun j : {j : ι // j ≠ i} => w j.val) (fun j => z j.val) := by
  exact Fintype.prod_eq_mul_prod_subtype_ne (fun j => w j (z j)) i

/-- Exact conditional summation over one independent coordinate. The test
may depend on every other coordinate. -/
theorem productLaw_sum_splitAt {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (w : ∀ i, α i → ℝ) (i : ι) (f : (∀ i, α i) → ℝ) :
    (∑ z, productLaw w z * f z) =
      ∑ r : ∀ j : {j : ι // j ≠ i}, α j.val,
        productLaw (fun j : {j : ι // j ≠ i} => w j.val) r *
          ∑ a : α i, w i a * f ((Equiv.piSplitAt i α).symm (a, r)) := by
  have heq := Fintype.sum_equiv (Equiv.piSplitAt i α)
    (fun z => productLaw w z * f z)
    (fun z : α i × (∀ j : {j : ι // j ≠ i}, α j.val) =>
      w i z.1 * productLaw (fun j : {j : ι // j ≠ i} => w j.val) z.2 *
        f ((Equiv.piSplitAt i α).symm z)) ?_
  · rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  · intro z
    have hz : (Equiv.piSplitAt i α).symm (z i, fun j => z j.val) = z :=
      (Equiv.piSplitAt i α).symm_apply_apply z
    rw [productLaw_splitAt w i z]
    simp only [Equiv.piSplitAt_apply]
    rw [hz]

theorem productLaw_conditional_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hs : ∀ i, (∑ a, w i a) = 1) (i : ι) (f : (∀ i, α i) → ℝ) (B : ℝ)
    (hb : ∀ r : ∀ j : {j : ι // j ≠ i}, α j.val,
      (∑ a : α i, w i a * f ((Equiv.piSplitAt i α).symm (a, r))) ≤ B) :
    (∑ z, productLaw w z * f z) ≤ B := by
  rw [productLaw_sum_splitAt]
  calc
    _ ≤ ∑ r : ∀ j : {j : ι // j ≠ i}, α j.val,
        productLaw (fun j : {j : ι // j ≠ i} => w j.val) r * B :=
      Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (hb r)
        (productLaw_nonneg _ (fun j a => hw j.val a) r))
    _ = B := by
      have hrest : (∑ r : ∀ j : {j : ι // j ≠ i}, α j.val,
          productLaw (fun j : {j : ι // j ≠ i} => w j.val) r) = 1 :=
        productLaw_sum (α := fun j : {j : ι // j ≠ i} => α j.val) _ (fun j => hs j.val)
      rw [← Finset.sum_mul, hrest, one_mul]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ForbiddenProbability
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core

theorem weighted_forbidden_values {α : Type*} [Fintype α] (w : α → ℝ)
    (value : α → ℕ) (hv : Function.Injective value) (F : Finset ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ a, w a ≤ ε) :
    (∑ a, if value a ∈ F then w a else 0) ≤ (F.card : ℝ) * ε := by
  let s := Finset.univ.filter (fun a => value a ∈ F)
  have hsub : s.image value ⊆ F := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp ha).2
  have hcard : s.card ≤ F.card := by
    rw [← Finset.card_image_of_injective s hv]
    exact Finset.card_le_card hsub
  have hcardR : (s.card : ℝ) ≤ F.card := by exact_mod_cast hcard
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ a ∈ s, ε := Finset.sum_le_sum (fun a ha => hw a)
    _ = (s.card : ℝ) * ε := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardR hε

/-- The forbidden values for a coordinate may be chosen from all the other
draws. A bound on their cardinality still gives the usual atom union bound. -/
theorem productLaw_forbidden_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hs : ∀ i, (∑ a, w i a) = 1) (i : ι) (value : α i → ℕ)
    (hv : Function.Injective value)
    (F : (∀ j : {j : ι // j ≠ i}, α j.val) → Finset ℕ) (N : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hatom : ∀ a, w i a ≤ ε) (hN : ∀ r, (F r).card ≤ N) :
    (∑ z : ∀ i, α i,
      if value (z i) ∈ F (fun j => z j.val) then productLaw w z else 0) ≤ (N : ℝ) * ε := by
  let f : (∀ i, α i) → ℝ := fun z => if value (z i) ∈ F (fun j => z j.val) then 1 else 0
  have hb (r : ∀ j : {j : ι // j ≠ i}, α j.val) :
      (∑ a : α i, w i a * f ((Equiv.piSplitAt i α).symm (a, r))) ≤ (N : ℝ) * ε := by
    have hterm (a : α i) : w i a * f ((Equiv.piSplitAt i α).symm (a, r)) =
        if value a ∈ F r then w i a else 0 := by
      have heq : (((Equiv.piSplitAt i α).symm (a, r)) i,
          fun j : {j : ι // j ≠ i} => ((Equiv.piSplitAt i α).symm (a, r)) j.val) = (a, r) :=
        (Equiv.piSplitAt i α).apply_symm_apply (a, r)
      have hown : ((Equiv.piSplitAt i α).symm (a, r)) i = a := congrArg Prod.fst heq
      have hrest : (fun j : {j : ι // j ≠ i} =>
          ((Equiv.piSplitAt i α).symm (a, r)) j.val) = r := congrArg Prod.snd heq
      simp only [f, hown, hrest, mul_ite, mul_one, mul_zero]
    simp_rw [hterm]
    exact (weighted_forbidden_values (w i) value hv (F r) ε hε hatom).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hN r) hε)
  simpa only [f, mul_ite, mul_one, mul_zero] using
    productLaw_conditional_bound w hw hs i f ((N : ℝ) * ε) hb

theorem productLaw_union_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (event : κ → (∀ i, α i) → Prop) (B : κ → ℝ)
    (hb : ∀ k, (∑ z, if event k z then productLaw w z else 0) ≤ B k) :
    (∑ z, if ∃ k, event k z then productLaw w z else 0) ≤ ∑ k, B k := by
  have hpoint (z : ∀ i, α i) :
      (if ∃ k, event k z then productLaw w z else 0) ≤
        ∑ k, if event k z then productLaw w z else 0 := by
    by_cases hz : ∃ k, event k z
    · rw [if_pos hz]
      obtain ⟨k, hk⟩ := hz
      have h := Finset.single_le_sum
        (f := fun k => if event k z then productLaw w z else 0)
        (fun k hk => by split_ifs <;> first | exact productLaw_nonneg w hw z | exact le_rfl)
        (Finset.mem_univ k)
      simpa only [if_pos hk] using h
    · have hnone : ∀ k, ¬event k z := not_exists.mp hz
      rw [if_neg hz]
      simp only [hnone, if_false, Finset.sum_const_zero, le_refl]
  calc
    _ ≤ ∑ z : ∀ i, α i, ∑ k, if event k z then productLaw w z else 0 :=
      Finset.sum_le_sum (fun z hz => hpoint z)
    _ = ∑ k, ∑ z : ∀ i, α i, if event k z then productLaw w z else 0 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun k hk => hb k)

theorem productLaw_any_forbidden {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hs : ∀ i, (∑ a, w i a) = 1) (value : ∀ i, α i → ℕ)
    (hv : ∀ i, Function.Injective (value i))
    (F : ∀ i, (∀ j : {j : ι // j ≠ i}, α j.val) → Finset ℕ)
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hatom : ∀ i a, w i a ≤ ε)
    (hN : ∀ i r, (F i r).card ≤ N) :
    (∑ z : ∀ i, α i,
      if ∃ i, value i (z i) ∈ F i (fun j => z j.val) then productLaw w z else 0) ≤
        (Fintype.card ι : ℝ) * N * ε := by
  have h := productLaw_union_bound w hw
    (fun i z => value i (z i) ∈ F i (fun j => z j.val))
    (fun _ => (N : ℝ) * ε) (fun i => by
      have hi := productLaw_forbidden_coordinate w hw hs i (value i) (hv i) (F i) N ε hε
        (hatom i) (hN i)
      convert hi using 1
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hp : value i (z i) ∈ F i (fun j => z j.val) <;> simp only [hp, if_true, if_false])
  have h' : (∑ z : ∀ i, α i,
      if ∃ i, value i (z i) ∈ F i (fun j => z j.val) then productLaw w z else 0) ≤
        ∑ i : ι, (N : ℝ) * ε := by
    convert h using 1
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hp : ∃ i, value i (z i) ∈ F i (fun j => z j.val) <;> simp only [hp, if_true, if_false]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using h'

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointBounds
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

def factorTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 N).product ((Finset.Icc 1 N).product (Finset.Icc 1 N))).filter
    (fun u => u.1 * u.2.1 * u.2.2 = N)

theorem factorTriples_info (N : ℕ) (u : ℕ × ℕ × ℕ) (hu : u ∈ factorTriples N) :
    0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 ∧ u.1 * u.2.1 * u.2.2 = N := by
  obtain ⟨huI, hfact⟩ := Finset.mem_filter.mp hu
  obtain ⟨hm, hpr⟩ := Finset.mem_product.mp huI
  obtain ⟨hp, hr⟩ := Finset.mem_product.mp hpr
  exact ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hp).1,
    (Finset.mem_Icc.mp hr).1, hfact⟩

/-- The residual factor is determined by its divisor pair. -/
theorem factorTriples_card_le (N : ℕ) : (factorTriples N).card ≤ N.divisors.card ^ 2 := by
  classical
  have hmap (u : ℕ × ℕ × ℕ) (hu : u ∈ factorTriples N) :
      (u.1, u.2.1) ∈ N.divisors.product N.divisors := by
    obtain ⟨hm, hp, hr, hfact⟩ := factorTriples_info N u hu
    have hN : N ≠ 0 := by
      have h : 0 < N := by rw [← hfact]; positivity
      omega
    apply Finset.mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨⟨u.2.1 * u.2.2, by rw [← hfact]; ring⟩, hN⟩
    · exact Nat.mem_divisors.mpr ⟨⟨u.1 * u.2.2, by rw [← hfact]; ring⟩, hN⟩
  have hinj : (factorTriples N : Set (ℕ × ℕ × ℕ)).InjOn (fun u => (u.1, u.2.1)) := by
    intro u hu v hv heq
    obtain ⟨hm, hp, _hr, hfact⟩ := factorTriples_info N u hu
    have hfactv := (factorTriples_info N v hv).2.2.2
    have hmEq : u.1 = v.1 := congrArg (fun w : ℕ × ℕ => w.1) heq
    have hpEq : u.2.1 = v.2.1 := congrArg (fun w : ℕ × ℕ => w.2) heq
    have hfactv' : u.1 * u.2.1 * v.2.2 = N := by simpa only [hmEq, hpEq] using hfactv
    have hrEq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hp) (hfact.trans hfactv'.symm)
    exact Prod.ext hmEq (Prod.ext hpEq hrEq)
  have hcard := Finset.card_le_card_of_injOn (fun u : ℕ × ℕ × ℕ => (u.1, u.2.1)) hmap hinj
  simpa only [Finset.product_eq_sprod, Finset.card_product, pow_two] using hcard

theorem endpoint_factorization (G : PrimeGroups) (x : ℝ) (E : Endpoint) (n : ℕ) :
    endpoint G x E n = ∑ u ∈ factorTriples (groupFreePart G n),
      if E.lo ≤ (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ E.hi ∧ rough (W x) u.2.1 then
        E.alpha u.1 * E.chi (u.1 : ZMod E.modulus) * mellin u.1 E.sigma₀ *
          mellin u.2.1 E.sigma₁ * E.residual u.2.2 else 0 := by
  simp only [endpoint, factorTriples, Finset.sum_filter, Finset.product_eq_sprod,
    Finset.sum_product, ite_and]

/-- §4 endpoint bound independent of the graph depth and probe count. -/
theorem endpoint_norm_le (G : PrimeGroups) (x C τ η : ℝ) (E : Endpoint)
    (hL : 1 ≤ L x) (hE : EndpointBound x C τ η E) (n : ℕ) :
    ‖endpoint G x E n‖ ≤ L x ^ (2 * C) * ((groupFreePart G n).divisors.card : ℝ) ^ 2 := by
  classical
  have hLpos : 0 < L x := by linarith
  have hcoeff := hE.2.2.2.1
  have hterm (m p r : ℕ) :
      ‖E.alpha m * E.chi (m : ZMod E.modulus) * mellin m E.sigma₀ *
        mellin p E.sigma₁ * E.residual r‖ ≤ L x ^ (2 * C) := by
    simp only [norm_mul, norm_mellin, mul_one]
    calc
      _ ≤ L x ^ C * 1 * L x ^ C :=
        mul_le_mul (mul_le_mul (hcoeff m).1 (E.chi.norm_le_one _) (norm_nonneg _)
          (Real.rpow_nonneg hLpos.le C)) (hcoeff r).2 (norm_nonneg _) (by positivity)
      _ = _ := by simp only [mul_one]; rw [← Real.rpow_add hLpos]; congr 1; ring
  rw [endpoint_factorization]
  calc
    _ ≤ ∑ u ∈ factorTriples (groupFreePart G n),
        ‖if E.lo ≤ (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ E.hi ∧ rough (W x) u.2.1 then
          E.alpha u.1 * E.chi (u.1 : ZMod E.modulus) * mellin u.1 E.sigma₀ *
            mellin u.2.1 E.sigma₁ * E.residual u.2.2 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ factorTriples (groupFreePart G n), L x ^ (2 * C) := by
      apply Finset.sum_le_sum
      intro u hu
      split_ifs
      · exact hterm _ _ _
      · simp only [norm_zero]; positivity
    _ = ((factorTriples (groupFreePart G n)).card : ℝ) * L x ^ (2 * C) := by simp
    _ ≤ ((groupFreePart G n).divisors.card : ℝ) ^ 2 * L x ^ (2 * C) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLpos.le _)
      exact_mod_cast factorTriples_card_le (groupFreePart G n)
    _ = _ := mul_comm _ _

theorem endpoint_norm_sq_le (G : PrimeGroups) (x C τ η : ℝ) (E : Endpoint)
    (hL : 1 ≤ L x) (hE : EndpointBound x C τ η E) (n : ℕ) :
    ‖endpoint G x E n‖ ^ 2 ≤ L x ^ (4 * C) * ((groupFreePart G n).divisors.card : ℝ) ^ 4 := by
  have hLpos : 0 < L x := by linarith
  have hbound := endpoint_norm_le G x C τ η E hL hE n
  have hsq := mul_self_le_mul_self (norm_nonneg _) hbound
  have hpow : (L x ^ (2 * C)) ^ 2 = L x ^ (4 * C) := by
    rw [pow_two, ← Real.rpow_add hLpos]
    congr 1
    ring
  calc
    _ ≤ (L x ^ (2 * C) * ((groupFreePart G n).divisors.card : ℝ) ^ 2) ^ 2 := by
      simpa only [pow_two] using hsq
    _ = _ := by rw [mul_pow, hpow]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.GroupFreeBounds
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem groupFreePart_pos (G : PrimeGroups) (n : ℕ) : 0 < groupFreePart G n := by
  unfold groupFreePart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _

theorem groupFreePart_dvd (G : PrimeGroups) (n : ℕ) : groupFreePart G n ∣ n := by
  by_cases hn : n = 0
  · subst n
    exact dvd_zero _
  have h := Finset.prod_dvd_prod_of_subset
    (n.primeFactors \ Finset.univ.biUnion G.primes) n.primeFactors
    (fun p => p ^ n.factorization p) Finset.sdiff_subset
  rw [← Nat.prod_primeFactors_pow_factorization hn] at h
  exact h

/-- Removing the complete group-prime part leaves a factor coprime to every
positive integer supported on group primes. -/
theorem groupFreePart_coprime (G : PrimeGroups) (n D : ℕ) (hD : D ≠ 0)
    (hprime : D.primeFactors ⊆ Finset.univ.biUnion G.primes) :
    Nat.Coprime (groupFreePart G n) D := by
  unfold groupFreePart
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  have hpf := (Finset.mem_sdiff.mp hp).1
  have hpprime := Nat.prime_of_mem_primeFactors hpf
  apply (Nat.Coprime.pow_left _)
  apply hpprime.coprime_iff_not_dvd.mpr
  intro hpd
  exact (Finset.mem_sdiff.mp hp).2 (hprime (Nat.mem_primeFactors.mpr ⟨hpprime, hpd, hD⟩))

theorem groupFreePart_dvd_residual (G : PrimeGroups) (D v : ℕ) (hD : D ≠ 0)
    (hprime : D.primeFactors ⊆ Finset.univ.biUnion G.primes) :
    groupFreePart G (D * v) ∣ v :=
  (groupFreePart_coprime G (D * v) D hD hprime).dvd_mul_left.mp (groupFreePart_dvd G (D * v))

theorem groupFreePart_divisors_card_le (G : PrimeGroups) (D v : ℕ) (hD : D ≠ 0)
    (hv : v ≠ 0) (hprime : D.primeFactors ⊆ Finset.univ.biUnion G.primes) :
    (groupFreePart G (D * v)).divisors.card ≤ v.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hv (groupFreePart_dvd_residual G D v hD hprime))

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ProgressionIntervals
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core

theorem nat_interval_mem_iff (lo hi : ℝ) (n : ℕ) (hhi : 0 ≤ hi) :
    n ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ ↔ lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi := by
  simp only [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hhi]

/-- Reindex multiples by their quotient, retaining the real interval endpoints. -/
theorem sum_interval_multiples {α : Type*} [AddCommMonoid α]
    (lo hi : ℝ) (d : ℕ) (f : ℕ → α)
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hd : 0 < d) :
    (∑ n ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun n => d ∣ n), f n) =
      ∑ v ∈ Finset.Icc ⌈lo / (d : ℝ)⌉₊ ⌊hi / (d : ℝ)⌋₊, f (d * v) := by
  classical
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hhi : 0 ≤ hi := hlo.trans hlohi
  have hhid : 0 ≤ hi / (d : ℝ) := div_nonneg hhi hdR.le
  have hmul (n : ℕ) (hn : d ∣ n) : d * (n / d) = n := Nat.mul_div_cancel' hn
  refine Finset.sum_nbij' (fun n => n / d) (fun v => d * v) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := (nat_interval_mem_iff lo hi n hhi).mp hnI
    have heq : (d : ℝ) * (n / d : ℕ) = (n : ℝ) := by exact_mod_cast hmul n hdn
    apply (nat_interval_mem_iff _ _ _ hhid).mpr
    constructor
    · apply (div_le_iff₀ hdR).mpr
      nlinarith
    · apply (le_div_iff₀ hdR).mpr
      nlinarith
  · intro v hv
    obtain ⟨hvlo, hvhi⟩ := (nat_interval_mem_iff _ _ _ hhid).mp hv
    apply Finset.mem_filter.mpr
    refine ⟨(nat_interval_mem_iff lo hi (d * v) hhi).mpr ?_, dvd_mul_right _ _⟩
    constructor <;> push_cast
    · have := (div_le_iff₀ hdR).mp hvlo
      nlinarith
    · have := (le_div_iff₀ hdR).mp hvhi
      nlinarith
  · intro n hn
    exact hmul n (Finset.mem_filter.mp hn).2
  · intro v hv
    simp [hd.ne']
  · intro n hn
    rw [hmul n (Finset.mem_filter.mp hn).2]

/-- A single residue class is exactly an integer interval in the quotient
variable. The lower bound ensures that `Int.toNat` preserves every endpoint. -/
theorem sum_interval_residue (lo hi : ℝ) (q a : ℕ) (f : ℕ → ℂ)
    (hq : 0 < q) (haq : a < q) (hlo : (q : ℝ) ≤ lo) (hlohi : lo ≤ hi) :
    (∑ v ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun v => v % q = a), f v) =
      ∑ y ∈ Finset.Icc ⌈(lo - a) / (q : ℝ)⌉ ⌊(hi - a) / (q : ℝ)⌋,
        f (q * y.toNat + a) := by
  classical
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have haR : (a : ℝ) < q := by exact_mod_cast haq
  have hhi : 0 ≤ hi := hqR.le.trans (hlo.trans hlohi)
  have hdecomp (v : ℕ) (hv : v % q = a) : v = q * (v / q) + a := by
    have h := Nat.mod_add_div v q
    rw [hv] at h
    omega
  have hnonneg (y : ℤ)
      (hy : y ∈ Finset.Icc ⌈(lo - a) / (q : ℝ)⌉ ⌊(hi - a) / (q : ℝ)⌋) : 0 ≤ y := by
    have hylo := Int.ceil_le.mp (Finset.mem_Icc.mp hy).1
    have hstart : 0 < (lo - a) / (q : ℝ) := by apply div_pos <;> linarith
    have : 0 ≤ (y : ℝ) := (hstart.trans_le hylo).le
    exact_mod_cast this
  have hreal (y : ℤ) (hy : 0 ≤ y) : (q * y.toNat + a : ℕ) = (q : ℤ) * y + a := by
    push_cast
    rw [Int.toNat_of_nonneg hy]
  have hdiv (y : ℤ) : (q * y.toNat + a) / q = y.toNat := by
    have hmod : (q * y.toNat + a) % q = a := by simp [Nat.add_mod, Nat.mod_eq_of_lt haq]
    have h := hdecomp (q * y.toNat + a) hmod
    have hm : q * ((q * y.toNat + a) / q) = q * y.toNat := by omega
    exact Nat.eq_of_mul_eq_mul_left hq hm
  refine Finset.sum_nbij' (fun v => ((v / q : ℕ) : ℤ))
    (fun y => q * y.toNat + a) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvI, hmod⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvlo, hvhi⟩ := (nat_interval_mem_iff lo hi v hhi).mp hvI
    have heq : (v : ℝ) = (q : ℝ) * (v / q : ℕ) + a := by exact_mod_cast hdecomp v hmod
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      apply (div_le_iff₀ hqR).mpr
      simp only [Int.cast_natCast]
      nlinarith
    · apply Int.le_floor.mpr
      apply (le_div_iff₀ hqR).mpr
      simp only [Int.cast_natCast]
      nlinarith
  · intro y hy
    have hy0 := hnonneg y hy
    have heq : (q * y.toNat + a : ℕ) = (q : ℤ) * y + a := hreal y hy0
    have heqR : (q * y.toNat + a : ℕ) = (q : ℝ) * (y : ℝ) + a := by exact_mod_cast heq
    have hylo := (div_le_iff₀ hqR).mp (Int.ceil_le.mp (Finset.mem_Icc.mp hy).1)
    have hyhi := (le_div_iff₀ hqR).mp (Int.le_floor.mp (Finset.mem_Icc.mp hy).2)
    refine Finset.mem_filter.mpr ⟨(nat_interval_mem_iff lo hi _ hhi).mpr ?_, ?_⟩
    · constructor <;> nlinarith
    · simp [Nat.add_mod, Nat.mod_eq_of_lt haq]
  · intro v hv
    simp only [Int.toNat_natCast]
    exact (hdecomp v (Finset.mem_filter.mp hv).2).symm
  · intro y hy
    rw [hdiv, Int.toNat_of_nonneg (hnonneg y hy)]
  · intro v hv
    simp only [Int.toNat_natCast]
    rw [← hdecomp v (Finset.mem_filter.mp hv).2]

/-- Sum every residue class before invoking its analytic cancellation bound. -/
theorem sum_interval_residues (lo hi : ℝ) (q : ℕ) (f : ℕ → ℂ)
    (hq : 0 < q) (hlo : (q : ℝ) ≤ lo) (hlohi : lo ≤ hi) :
    (∑ v ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊, f v) =
      ∑ a ∈ Finset.range q,
        ∑ y ∈ Finset.Icc ⌈(lo - a) / (q : ℝ)⌉ ⌊(hi - a) / (q : ℝ)⌋,
          f (q * y.toNat + a) := by
  classical
  calc
    _ = ∑ a ∈ Finset.range q,
        ∑ v ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun v => v % q = a), f v := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_range.mpr (Nat.mod_lt v hq)) f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      exact sum_interval_residue lo hi q a f hq (Finset.mem_range.mp ha) hlo hlohi

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointMean
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem divisor_fourth_count_nonneg_exponent :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ 4) ≤
        K * Y * Real.log (2 * Y) ^ c := by
  obtain ⟨c₀, K, hK, hm⟩ := Blueprint.DivisorMoments_proof 4
  let c := max c₀ 0
  let M := max 1 (Real.log 2 ^ c₀)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := by linarith
  refine ⟨c, K * M, le_max_right _ _, mul_pos hK hMpos, ?_⟩
  intro Y hY
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2 * Y) := Real.log_le_log (by norm_num) (by linarith)
  have hlogpos : 0 < Real.log (2 * Y) := hlog2.trans_le hlog
  have hpow : Real.log (2 * Y) ^ c₀ ≤ M * Real.log (2 * Y) ^ c := by
    by_cases hc : 0 ≤ c₀
    · have heq : c = c₀ := max_eq_left hc
      rw [heq]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hlogpos.le _) hM1
    · have hc₀ : c₀ ≤ 0 := le_of_not_ge hc
      have heq : c = 0 := max_eq_right hc₀
      rw [heq, Real.rpow_zero, mul_one]
      exact (Real.rpow_le_rpow_of_nonpos hlog2 hlog hc₀).trans (le_max_right _ _)
  calc
    _ ≤ K * Y * Real.log (2 * Y) ^ c₀ := (hm Y hY).2
    _ ≤ K * Y * (M * Real.log (2 * Y) ^ c) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- The endpoint square sum on multiples of a supported physical-list product.
Both the logarithmic exponent and constant are independent of that product. -/
theorem endpoint_square_sum_multiples :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
      ∀ (G : PrimeGroups) (x C τ η X : ℝ) (E : Endpoint) (D : ℕ),
        1 ≤ L x → EndpointBound x C τ η E → 1 ≤ D → (D : ℝ) ≤ X →
        D.primeFactors ⊆ Finset.univ.biUnion G.primes →
        (∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => D ∣ n),
          ‖endpoint G x E n‖ ^ 2) ≤
            K * (X / D) * L x ^ (4 * C) * Real.log (4 * X / D) ^ c := by
  classical
  obtain ⟨c, K, hc, hK, hm⟩ := divisor_fourth_count_nonneg_exponent
  refine ⟨c, 2 * K, hc, by positivity, ?_⟩
  intro G x C τ η X E D hL hE hD hDX hprimes
  have hDpos : 0 < D := by omega
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hXpos : 0 < X := hDR.trans_le hDX
  have hU1 : 1 ≤ X / (D : ℝ) := (le_div_iff₀ hDR).mpr (by simpa using hDX)
  let Y := 2 * X / D
  let I := Finset.Icc ⌈X / (D : ℝ)⌉₊ ⌊Y⌋₊
  have hY1 : 1 ≤ Y := by dsimp [Y]; rw [mul_div_assoc]; linarith
  have hv1 (v : ℕ) (hv : v ∈ I) : 1 ≤ v := by
    have h := hU1.trans (Nat.le_of_ceil_le (Finset.mem_Icc.mp hv).1)
    exact_mod_cast h
  have hI : I ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro v hv
    exact Finset.mem_Icc.mpr ⟨hv1 v hv, (Finset.mem_Icc.mp hv).2⟩
  rw [sum_interval_multiples X (2 * X) D _ hXpos.le (by linarith) hDpos]
  calc
    _ ≤ ∑ v ∈ I, L x ^ (4 * C) * (v.divisors.card : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro v hv
      apply (endpoint_norm_sq_le G x C τ η E hL hE (D * v)).trans
      have hcard := groupFreePart_divisors_card_le G D v hDpos.ne' (by have := hv1 v hv; omega) hprimes
      gcongr
    _ = L x ^ (4 * C) * ∑ v ∈ I, (v.divisors.card : ℝ) ^ 4 := by rw [Finset.mul_sum]
    _ ≤ L x ^ (4 * C) * ∑ v ∈ Finset.Icc 1 ⌊Y⌋₊, (v.divisors.card : ℝ) ^ 4 := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith : 0 ≤ L x) _)
      exact Finset.sum_le_sum_of_subset_of_nonneg hI (by intros; positivity)
    _ ≤ L x ^ (4 * C) * (K * Y * Real.log (2 * Y) ^ c) :=
      mul_le_mul_of_nonneg_left (hm Y hY1) (Real.rpow_nonneg (by linarith : 0 ≤ L x) _)
    _ = _ := by
      have hlog : 2 * Y = 4 * X / D := by dsimp [Y]; ring
      rw [hlog]
      dsimp [Y]
      ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointPrefix
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Prefix version of the supported-multiples moment bound. It also covers
the positive shifted endpoint, whose range need not be one dyad. -/
theorem endpoint_square_sum_prefix_multiples :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
      ∀ (G : PrimeGroups) (x C τ η Y : ℝ) (E : Endpoint) (D : ℕ),
        1 ≤ L x → EndpointBound x C τ η E → 1 ≤ D → (D : ℝ) ≤ Y →
        D.primeFactors ⊆ Finset.univ.biUnion G.primes →
        (∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => D ∣ n),
          ‖endpoint G x E n‖ ^ 2) ≤
            K * (Y / D) * L x ^ (4 * C) * Real.log (2 * Y / D) ^ c := by
  classical
  obtain ⟨c, K, hc, hK, hm⟩ := divisor_fourth_count_nonneg_exponent
  refine ⟨c, K, hc, hK, ?_⟩
  intro G x C τ η Y E D hL hE hD hDY hprimes
  have hDpos : 0 < D := by omega
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hDR1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hY1 : 1 ≤ Y := hDR1.trans hDY
  have hU1 : 1 ≤ Y / (D : ℝ) := (le_div_iff₀ hDR).mpr (by simpa using hDY)
  let I := Finset.Icc ⌈1 / (D : ℝ)⌉₊ ⌊Y / (D : ℝ)⌋₊
  have hv1 (v : ℕ) (hv : v ∈ I) : 1 ≤ v := by
    have h : (0 : ℝ) < v := (div_pos (by norm_num : (0 : ℝ) < 1) hDR).trans_le
      (Nat.le_of_ceil_le (Finset.mem_Icc.mp hv).1)
    have : 0 < v := by exact_mod_cast h
    omega
  have hI : I ⊆ Finset.Icc 1 ⌊Y / (D : ℝ)⌋₊ := by
    intro v hv
    exact Finset.mem_Icc.mpr ⟨hv1 v hv, (Finset.mem_Icc.mp hv).2⟩
  have hreindex := sum_interval_multiples 1 Y D (fun n => ‖endpoint G x E n‖ ^ 2)
    (by norm_num) hY1 hDpos
  simp only [Nat.ceil_one] at hreindex
  rw [hreindex]
  calc
    _ ≤ ∑ v ∈ I, L x ^ (4 * C) * (v.divisors.card : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro v hv
      apply (endpoint_norm_sq_le G x C τ η E hL hE (D * v)).trans
      have hcard := groupFreePart_divisors_card_le G D v hDpos.ne'
        (by have := hv1 v hv; omega) hprimes
      gcongr
    _ = L x ^ (4 * C) * ∑ v ∈ I, (v.divisors.card : ℝ) ^ 4 := by
      rw [Finset.mul_sum]
    _ ≤ L x ^ (4 * C) * ∑ v ∈ Finset.Icc 1 ⌊Y / (D : ℝ)⌋₊,
        (v.divisors.card : ℝ) ^ 4 := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith : 0 ≤ L x) _)
      exact Finset.sum_le_sum_of_subset_of_nonneg hI (by intros; positivity)
    _ ≤ L x ^ (4 * C) * (K * (Y / D) * Real.log (2 * (Y / D)) ^ c) :=
      mul_le_mul_of_nonneg_left (hm (Y / D) hU1)
        (Real.rpow_nonneg (by linarith : 0 ≤ L x) _)
    _ = _ := by rw [mul_div_assoc]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointInvariance
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem primeFactors_prod_supported {ι : Type*} (s : Finset ι) (f : ι → ℕ) (Q : Finset ℕ) :
    (∀ i ∈ s, 0 < f i) → (∀ i ∈ s, (f i).primeFactors ⊆ Q) →
      (∏ i ∈ s, f i).primeFactors ⊆ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hp hf
    have hsp (j : ι) (hj : j ∈ s) := hp j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Nat.primeFactors_mul
      (hp i (Finset.mem_insert_self _ _)).ne' (Finset.prod_pos hsp).ne']
    exact Finset.union_subset (hf i (Finset.mem_insert_self _ _))
      (ih hsp (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Multiplication by a positive integer supported on group primes leaves the
complete outside-group prime-power part unchanged. No square-freeness is needed. -/
theorem groupFreePart_mul_supported (G : PrimeGroups) (D n : ℕ) (hD : D ≠ 0)
    (hprime : D.primeFactors ⊆ Finset.univ.biUnion G.primes) :
    groupFreePart G (D * n) = groupFreePart G n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  let Q := Finset.univ.biUnion G.primes
  have hset : (D * n).primeFactors \ Q = n.primeFactors \ Q := by
    rw [Nat.primeFactors_mul hD hn]
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hpD | hpn, hpQ⟩
      · exact (hpQ (hprime hpD)).elim
      · exact ⟨hpn, hpQ⟩
    · rintro ⟨hpn, hpQ⟩
      exact ⟨Or.inr hpn, hpQ⟩
  unfold groupFreePart
  change (∏ p ∈ (D * n).primeFactors \ Q, p ^ (D * n).factorization p) =
    ∏ p ∈ n.primeFactors \ Q, p ^ n.factorization p
  rw [hset]
  apply Finset.prod_congr rfl
  intro p hp
  have hpD : p ∉ D.primeFactors := fun h => (Finset.mem_sdiff.mp hp).2 (hprime h)
  have hzero : D.factorization p = 0 := by
    rw [← Nat.support_factorization] at hpD
    simpa only [Finsupp.mem_support_iff, not_not] using hpD
  rw [Nat.factorization_mul hD hn, Finsupp.add_apply, hzero, zero_add]

theorem endpoint_mul_supported (G : PrimeGroups) (x : ℝ) (E : Endpoint) (D n : ℕ)
    (hD : D ≠ 0) (hprime : D.primeFactors ⊆ Finset.univ.biUnion G.primes) :
    endpoint G x E (D * n) = endpoint G x E n := by
  unfold endpoint
  rw [groupFreePart_mul_supported G D n hD hprime]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SharedProducts
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Graph

def sharedSlots {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) (g : P.Group) :
    Finset (Fin J) := Finset.univ \ ν.changed g

def sharedProduct {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) : ℕ :=
  ∏ g, ∏ i ∈ sharedSlots ν g, (a g (ν.slot i)).val

def freeProduct {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (u : P.Aux J) : ℕ := ∏ g, ∏ i ∈ ν.changed g, (u g i).val

def sharedLaw {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) : ℝ :=
  ∏ g, ∏ i ∈ sharedSlots ν g, P.mu g (a g (ν.slot i))

theorem shared_slot_count {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (g : P.Group) : J + ell = (sharedSlots ν g).card + ν.t g := by
  have hc : (sharedSlots ν g).card + (ν.changed g).card = J := by
    simpa only [sharedSlots, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ν.changed g))
  unfold Pattern.t
  omega

theorem pattern_D_split {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) (u : P.Aux J) :
    ν.D a u = sharedProduct ν a * freeProduct ν u := by
  unfold Pattern.D sharedProduct freeProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g hg
  have hs : (Finset.univ : Finset (Fin J)).filter (fun i => i ∉ ν.changed g) = sharedSlots ν g := by
    ext i
    simp [sharedSlots]
  calc
    _ = (∏ i ∈ sharedSlots ν g, (a g (ν.slot i)).val) * ∏ i ∈ ν.changed g, (u g i).val := by
      simp only [sharedSlots, Finset.prod_ite, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      rw [hs]
      exact mul_comm _ _
    _ = _ := rfl

theorem sharedProduct_pos {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) : 0 < sharedProduct ν a := by
  apply Finset.prod_pos
  intro g hg
  apply Finset.prod_pos
  intro i hi
  exact (P.prime g _ (a g (ν.slot i)).property).pos

theorem freeProduct_pos {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (u : P.Aux J) : 0 < freeProduct ν u := by
  apply Finset.prod_pos
  intro g hg
  apply Finset.prod_pos
  intro i hi
  exact (P.prime g _ (u g i).property).pos

theorem sharedProduct_primeFactors {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) : (sharedProduct ν a).primeFactors ⊆ P.allPrimes := by
  apply primeFactors_prod_supported
  · intro g hg
    exact Finset.prod_pos (fun i hi => (P.prime g _ (a g (ν.slot i)).property).pos)
  · intro g hg
    apply primeFactors_prod_supported
    · intro i hi
      exact (P.prime g _ (a g (ν.slot i)).property).pos
    · intro i hi
      rw [(P.prime g _ (a g (ν.slot i)).property).primeFactors, Finset.singleton_subset_iff]
      exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, (a g (ν.slot i)).property⟩

theorem freeProduct_primeFactors {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (u : P.Aux J) : (freeProduct ν u).primeFactors ⊆ P.allPrimes := by
  apply primeFactors_prod_supported
  · intro g hg
    exact Finset.prod_pos (fun i hi => (P.prime g _ (u g i).property).pos)
  · intro g hg
    apply primeFactors_prod_supported
    · intro i hi
      exact (P.prime g _ (u g i).property).pos
    · intro i hi
      rw [(P.prime g _ (u g i).property).primeFactors, Finset.singleton_subset_iff]
      exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, (u g i).property⟩

theorem shared_slot_injective {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) :
    Function.Injective ν.slot := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun z : Fin (J + ell) => z.val) hij

theorem sharedProduct_dvd_listProduct {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) : sharedProduct ν a ∣ listProduct P a := by
  apply Finset.prod_dvd_prod_of_dvd
  intro g hg
  have heq : (∏ i ∈ sharedSlots ν g, (a g (ν.slot i)).val) =
      ∏ j ∈ (sharedSlots ν g).image ν.slot, (a g j).val := by
    rw [Finset.prod_image (fun i hi j hj hij => shared_slot_injective ν hij)]
  rw [heq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

theorem physical_sharedProduct_dvd {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    {n : ℤ} (a : P.Labels (J + ell)) (hn : 0 ≤ n) (ha : P.physical (J + ell) n a) :
    sharedProduct ν a ∣ n.toNat :=
  dvd_trans (sharedProduct_dvd_listProduct ν a) (physical_listProduct_dvd P a hn ha)

theorem endpoint_sharedProduct {G : Blueprint.Analytic.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G.graph J ell m) (a : G.graph.Labels (J + ell))
    (x : ℝ) (E : Blueprint.Analytic.Endpoint) (n : ℕ) :
    Blueprint.Analytic.endpoint G x E (sharedProduct ν a * n) = Blueprint.Analytic.endpoint G x E n :=
  endpoint_mul_supported G x E _ n (sharedProduct_pos ν a).ne' (sharedProduct_primeFactors ν a)

theorem sharedLaw_eq_harmonic {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) :
    sharedLaw ν a = (∏ g, P.V g ^ (-((sharedSlots ν g).card : ℤ))) / (sharedProduct ν a : ℝ) := by
  unfold sharedLaw sharedProduct PrimeGroups.mu
  simp only [Nat.cast_prod, mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_const, div_eq_mul_inv, zpow_neg, zpow_natCast, inv_pow]

theorem markMass_shared_split {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (hV : ∀ g, P.V g ≠ 0) :
    P.markMass (J + ell) = (∏ g, P.V g ^ (-((sharedSlots ν g).card : ℤ))) * ν.physicalTargetMass := by
  unfold PrimeGroups.markMass Pattern.physicalTargetMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g hg
  rw [← zpow_add₀ (hV g)]
  congr 1
  have hc : ((J + ell : ℕ) : ℤ) = ((sharedSlots ν g).card : ℤ) + (ν.t g : ℤ) := by
    exact_mod_cast shared_slot_count ν g
  omega

/-- The harmonic factor from removing the shared product converts its entire
normalization to independent shared draws, leaving one list mass per endpoint. -/
theorem shared_harmonic_normalization {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (hV : ∀ g, P.V g ≠ 0) :
    P.markMass (J + ell) * ν.physicalTargetMass / (sharedProduct ν a : ℝ) =
      sharedLaw ν a * ν.physicalTargetMass ^ 2 := by
  rw [markMass_shared_split ν hV, sharedLaw_eq_harmonic]
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.GroupOmega
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem omegaGroup_mul_coprime (G : PrimeGroups) (g : Fin G.size) (D n : ℕ)
    (hcop : Nat.Coprime D n) : omegaGroup G g (D * n) = omegaGroup G g D + omegaGroup G g n := by
  classical
  have heq : (G.primes g).filter (fun p => p ∣ D * n) =
      ((G.primes g).filter (fun p => p ∣ D)) ∪ ((G.primes g).filter (fun p => p ∣ n)) := by
    ext p
    by_cases hp : p ∈ G.primes g
    · simp only [Finset.mem_filter, hp, true_and, Finset.mem_union]
      exact (G.prime g p hp).dvd_mul
    · simp [hp]
  have hd : Disjoint ((G.primes g).filter (fun p => p ∣ D))
      ((G.primes g).filter (fun p => p ∣ n)) := by
    apply Finset.disjoint_left.mpr
    intro p hpD hpn
    have hp := G.prime g p (Finset.mem_filter.mp hpD).1
    have hpd := Nat.dvd_gcd (Finset.mem_filter.mp hpD).2 (Finset.mem_filter.mp hpn).2
    rw [hcop.gcd_eq_one] at hpd
    exact hp.not_dvd_one hpd
  unfold omegaGroup
  rw [heq, Finset.card_union_of_disjoint hd]

theorem omega_mul_coprime (G : PrimeGroups) (D n : ℕ) (hcop : Nat.Coprime D n) :
    omega G (D * n) = omega G D + omega G n := by
  unfold omega
  simp_rw [omegaGroup_mul_coprime G _ D n hcop]
  rw [Finset.sum_add_distrib]

theorem graph_omegaGroup_nat (G : PrimeGroups) (g : Fin G.size) (n : ℕ) :
    G.graph.omegaGroup g (n : ℤ) = omegaGroup G g n := by
  simp only [Blueprint.Graph.PrimeGroups.omegaGroup, PrimeGroups.graph,
    Int.natCast_dvd_natCast, omegaGroup]

theorem graph_omega_nat (G : PrimeGroups) (n : ℕ) : G.graph.omega (n : ℤ) = omega G n := by
  unfold Blueprint.Graph.PrimeGroups.omega omega
  simp only [graph_omegaGroup_nat]

/-- The two square-root damping factors give the full integer power used in
the marked-weight definition; no natural subtraction is used. -/
theorem damping_sq_int (P : Geometry) (G : PrimeGroups) (J m : ℕ)
    (A : Blueprint.Graph.Model P.graph G.graph J m) (n : ℕ) :
    A.damping (n : ℤ) ^ 2 =
      P.q ^ ((omega G n : ℤ) - (((J + P.ell) * G.size : ℕ) : ℤ)) := by
  simp only [Blueprint.Graph.Model.damping, Geometry.graph, PrimeGroups.graph,
    graph_omega_nat, Nat.cast_add, Nat.cast_mul]
  let b : ℝ := ((omega G n : ℝ) - ((J : ℝ) + P.ell) * G.size) / 2
  change (P.q ^ b) ^ 2 = _
  have heq : b * (2 : ℝ) =
      (((omega G n : ℤ) - (((J + P.ell) * G.size : ℕ) : ℤ) : ℤ) : ℝ) := by
    dsimp [b]
    push_cast
    ring
  rw [← Real.rpow_mul_natCast P.damping.1.le b 2]
  simp only [Nat.cast_ofNat]
  rw [heq]
  simpa only [Nat.cast_add, Nat.cast_mul] using
    Real.rpow_intCast P.q ((omega G n : ℤ) - (((J + P.ell) * G.size : ℕ) : ℤ))

/-- Exact damping conversion once the shared-product counts and the excluded
overlap condition have been proved for a stripped configuration. -/
theorem damping_sq_strip_of_counts (P : Geometry) (G : PrimeGroups) (J m : ℕ)
    (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (D n : ℕ)
    (hcop : Nat.Coprime D n) (hcounts : ∀ g, omegaGroup G g D = (sharedSlots ν g).card) :
    A.damping ((D * n : ℕ) : ℤ) ^ 2 = P.q ^ ((omega G n : ℤ) - ∑ g, (ν.t g : ℤ)) := by
  have hN : omega G D + ∑ g, ν.t g = (J + P.ell) * G.size := by
    unfold omega
    simp_rw [hcounts]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ g : Fin G.size, (J + P.ell) := Finset.sum_congr rfl
        (fun g hg => (shared_slot_count ν g).symm)
      _ = _ := by simp; ring
  have hZ : (omega G D : ℤ) + ∑ g, (ν.t g : ℤ) = (((J + P.ell) * G.size : ℕ) : ℤ) := by
    exact_mod_cast hN
  rw [damping_sq_int, omega_mul_coprime G D n hcop]
  congr 1
  push_cast at hZ ⊢
  omega

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SharedCounts
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core

theorem prime_dvd_sharedProduct_iff {P : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern P J ell m) (a : P.Labels (J + ell))
    {p : ℕ} (hp : p.Prime) :
    p ∣ sharedProduct ν a ↔ ∃ g i, i ∈ sharedSlots ν g ∧ p = (a g (ν.slot i)).val := by
  unfold sharedProduct
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨g, hg, hd⟩
    obtain ⟨i, hi, hpi⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hd
    refine ⟨g, i, hi, ?_⟩
    exact (Nat.dvd_prime (P.prime g _ (a g (ν.slot i)).property)).mp hpi |>.resolve_left hp.ne_one
  · rintro ⟨g, i, hi, rfl⟩
    exact ⟨g, Finset.mem_univ _, Finset.dvd_prod_of_mem _ hi⟩

/-- Group disjointness identifies every divisor of the shared product with
one of that group's selected shared coordinates, even for repeated labels. -/
theorem sharedProduct_group_filter {P : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern P J ell m) (a : P.Labels (J + ell)) (g : P.Group) :
    (P.primes g).filter (fun p => p ∣ sharedProduct ν a) =
      (sharedSlots ν g).image (fun i => (a g (ν.slot i)).val) := by
  ext p
  constructor
  · intro hp
    obtain ⟨h, i, hi, heq⟩ := (prime_dvd_sharedProduct_iff ν a
      (P.prime g p (Finset.mem_filter.mp hp).1)).mp (Finset.mem_filter.mp hp).2
    have hgh : g = h := by
      by_contra hne
      apply Finset.disjoint_left.mp (P.disjoint g h hne) (Finset.mem_filter.mp hp).1
      simpa only [heq] using (a h (ν.slot i)).property
    subst h
    exact Finset.mem_image.mpr ⟨i, hi, heq.symm⟩
  · intro hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨(a g (ν.slot i)).property,
      (prime_dvd_sharedProduct_iff ν a (P.prime g _ (a g (ν.slot i)).property)).mpr
        ⟨g, i, hi, rfl⟩⟩

theorem omegaGroup_sharedProduct (G : Blueprint.Analytic.PrimeGroups) {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G.graph J ell m) (a : G.graph.Labels (J + ell))
    (ha : ∀ g, Function.Injective (a g)) (g : Fin G.size) :
    Blueprint.Analytic.omegaGroup G g (sharedProduct ν a) = (sharedSlots ν g).card := by
  unfold Blueprint.Analytic.omegaGroup
  rw [show G.primes g = G.graph.primes g from rfl, sharedProduct_group_filter]
  apply Finset.card_image_of_injective
  intro i j hij
  exact shared_slot_injective ν (ha g (Subtype.ext hij))

theorem sharedProduct_coprime_iff {P : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern P J ell m) (a : P.Labels (J + ell)) (n : ℕ) :
    Nat.Coprime (sharedProduct ν a) n ↔
      ∀ g i, i ∈ sharedSlots ν g → ¬(a g (ν.slot i)).val ∣ n := by
  constructor
  · intro h g i hi hd
    have hp := P.prime g _ (a g (ν.slot i)).property
    have hD := (prime_dvd_sharedProduct_iff ν a hp).mpr ⟨g, i, hi, rfl⟩
    have hdiv := Nat.dvd_gcd hD hd
    rw [h.gcd_eq_one] at hdiv
    exact hp.not_dvd_one hdiv
  · intro h
    by_contra hc
    obtain ⟨p, hp, hD, hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨g, i, hi, rfl⟩ := (prime_dvd_sharedProduct_iff ν a hp).mp hD
    exact h g i hi hn

theorem damping_sq_strip (P : Blueprint.Analytic.Geometry) (G : Blueprint.Analytic.PrimeGroups)
    (J m : ℕ) (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (a : G.graph.Labels (J + P.ell))
    (ha : ∀ g, Function.Injective (a g)) (n : ℕ)
    (hn : ∀ g i, i ∈ sharedSlots ν g → ¬(a g (ν.slot i)).val ∣ n) :
    A.damping ((sharedProduct ν a * n : ℕ) : ℤ) ^ 2 =
      P.q ^ ((Blueprint.Analytic.omega G n : ℤ) - ∑ g, (ν.t g : ℤ)) := by
  apply damping_sq_strip_of_counts P G J m A ν
  · exact (sharedProduct_coprime_iff ν a n).mpr hn
  · exact omegaGroup_sharedProduct G ν a ha

/-- The correction counts distinct primes, rather than their valuations. -/
def groupOverlap (G : Blueprint.Analytic.PrimeGroups) (g : Fin G.size) (D n : ℕ) : ℕ :=
  ((G.primes g).filter (fun p => p ∣ D ∧ p ∣ n)).card

def primeOverlap (G : Blueprint.Analytic.PrimeGroups) (D n : ℕ) : ℕ :=
  ∑ g, groupOverlap G g D n

theorem omegaGroup_mul_overlap (G : Blueprint.Analytic.PrimeGroups) (g : Fin G.size)
    (D n : ℕ) :
    Blueprint.Analytic.omegaGroup G g (D * n) + groupOverlap G g D n =
      Blueprint.Analytic.omegaGroup G g D + Blueprint.Analytic.omegaGroup G g n := by
  have hu : (G.primes g).filter (fun p => p ∣ D * n) =
      ((G.primes g).filter (fun p => p ∣ D)) ∪ ((G.primes g).filter (fun p => p ∣ n)) := by
    ext p
    by_cases hp : p ∈ G.primes g
    · simp only [Finset.mem_filter, hp, true_and, Finset.mem_union]
      exact (G.prime g p hp).dvd_mul
    · simp [hp]
  have hi : ((G.primes g).filter (fun p => p ∣ D)) ∩
      ((G.primes g).filter (fun p => p ∣ n)) =
      (G.primes g).filter (fun p => p ∣ D ∧ p ∣ n) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter]
    tauto
  unfold Blueprint.Analytic.omegaGroup groupOverlap
  rw [hu, ← hi]
  exact Finset.card_union_add_card_inter _ _

theorem omega_mul_overlap (G : Blueprint.Analytic.PrimeGroups) (D n : ℕ) :
    Blueprint.Analytic.omega G (D * n) + primeOverlap G D n =
      Blueprint.Analytic.omega G D + Blueprint.Analytic.omega G n := by
  unfold Blueprint.Analytic.omega primeOverlap
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun g hg => omegaGroup_mul_overlap G g D n)

theorem groupOverlap_sharedProduct (G : Blueprint.Analytic.PrimeGroups) {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G.graph J ell m) (a : G.graph.Labels (J + ell))
    (ha : ∀ g, Function.Injective (a g)) (g : Fin G.size) (n : ℕ) :
    groupOverlap G g (sharedProduct ν a) n =
      ((sharedSlots ν g).filter (fun i => (a g (ν.slot i)).val ∣ n)).card := by
  have hf : (G.primes g).filter (fun p => p ∣ sharedProduct ν a ∧ p ∣ n) =
      ((G.graph.primes g).filter (fun p => p ∣ sharedProduct ν a)).filter (fun p => p ∣ n) := by
    ext p
    simp only [Finset.mem_filter]
    tauto
  unfold groupOverlap
  rw [hf, sharedProduct_group_filter, Finset.filter_image]
  apply Finset.card_image_of_injective
  intro i j hij
  exact shared_slot_injective ν (ha g (Subtype.ext hij))

/-- Exact signed-power identity, including the shared endpoint overlaps that
are subsequently discarded in the analytic lift. -/
theorem damping_sq_shared_overlap (P : Blueprint.Analytic.Geometry)
    (G : Blueprint.Analytic.PrimeGroups) (J m : ℕ)
    (A : Blueprint.Graph.Model P.graph G.graph J m)
    (ν : Blueprint.Graph.Pattern G.graph J P.ell m) (a : G.graph.Labels (J + P.ell))
    (ha : ∀ g, Function.Injective (a g)) (n : ℕ) :
    A.damping ((sharedProduct ν a * n : ℕ) : ℤ) ^ 2 =
      P.q ^ ((Blueprint.Analytic.omega G n : ℤ) - ∑ g, (ν.t g : ℤ) -
        (primeOverlap G (sharedProduct ν a) n : ℤ)) := by
  have hN : Blueprint.Analytic.omega G (sharedProduct ν a) + ∑ g, ν.t g =
      (J + P.ell) * G.size := by
    unfold Blueprint.Analytic.omega
    simp_rw [omegaGroup_sharedProduct G ν a ha]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ g : Fin G.size, (J + P.ell) :=
        Finset.sum_congr rfl (fun g hg => (shared_slot_count ν g).symm)
      _ = _ := by simp; ring
  have hNZ : (Blueprint.Analytic.omega G (sharedProduct ν a) : ℤ) +
      ∑ g, (ν.t g : ℤ) = (((J + P.ell) * G.size : ℕ) : ℤ) := by
    exact_mod_cast hN
  have hMZ : (Blueprint.Analytic.omega G (sharedProduct ν a * n) : ℤ) +
      (primeOverlap G (sharedProduct ν a) n : ℤ) =
      (Blueprint.Analytic.omega G (sharedProduct ν a) : ℤ) +
        (Blueprint.Analytic.omega G n : ℤ) := by
    exact_mod_cast omega_mul_overlap G (sharedProduct ν a) n
  rw [damping_sq_int]
  congr 1
  push_cast at hNZ ⊢
  omega

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SharedLists
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Graph

def unsharedSlots {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) (g : P.Group) :
    Finset (Fin (J + ell)) := Finset.univ \ (sharedSlots ν g).image ν.slot

def unsharedProduct {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) : ℕ := ∏ g, ∏ i ∈ unsharedSlots ν g, (a g i).val

theorem mem_unsharedSlots {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (g : P.Group) (i : Fin (J + ell)) : i ∈ unsharedSlots ν g ↔ ¬ν.shared g i := by
  simp [unsharedSlots, sharedSlots, Pattern.shared, and_comm]

theorem unshared_slot_count {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (g : P.Group) : (unsharedSlots ν g).card = ν.t g := by
  have hc := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ ((sharedSlots ν g).image ν.slot))
  have hi : ((sharedSlots ν g).image ν.slot).card = (sharedSlots ν g).card :=
    Finset.card_image_of_injective _ (shared_slot_injective ν)
  rw [hi] at hc
  have hs := shared_slot_count ν g
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  change (unsharedSlots ν g).card + (sharedSlots ν g).card = J + ell at hc
  omega

theorem listProduct_shared_unshared {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) :
    listProduct P a = sharedProduct ν a * unsharedProduct ν a := by
  unfold listProduct sharedProduct unsharedProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g hg
  have heq : (∏ i ∈ sharedSlots ν g, (a g (ν.slot i)).val) =
      ∏ i ∈ (sharedSlots ν g).image ν.slot, (a g i).val := by
    rw [Finset.prod_image (fun i hi j hj hij => shared_slot_injective ν hij)]
  rw [heq, mul_comm]
  exact (Finset.prod_sdiff (Finset.subset_univ ((sharedSlots ν g).image ν.slot))).symm

/-- Unshared mark divisors survive stripping even when the endpoint contains
an additional occurrence of a shared prime. -/
theorem unsharedProduct_dvd_strip {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (n : ℕ)
    (hd : listProduct P a ∣ sharedProduct ν a * n) : unsharedProduct ν a ∣ n := by
  rw [listProduct_shared_unshared] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (sharedProduct_pos ν a) hd

theorem unsharedProduct_dvd_physical_strip {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (n : ℕ)
    (ha : P.physical (J + ell) ((sharedProduct ν a * n : ℕ) : ℤ) a) :
    unsharedProduct ν a ∣ n := by
  apply unsharedProduct_dvd_strip ν a n
  simpa only [Int.toNat_natCast] using
    physical_listProduct_dvd P a (Int.natCast_nonneg _) ha

theorem unshared_label_dvd_strip {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (n : ℕ)
    (ha : P.physical (J + ell) ((sharedProduct ν a * n : ℕ) : ℤ) a)
    (g : P.Group) (i : Fin (J + ell)) (hi : ¬ν.shared g i) : (a g i).val ∣ n := by
  apply dvd_trans _ (unsharedProduct_dvd_physical_strip ν a n ha)
  apply dvd_trans (Finset.dvd_prod_of_mem _ ((mem_unsharedSlots ν g i).mpr hi))
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g)

theorem compatible_sharedProduct {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a b : P.Labels (J + ell)) (hab : ν.compatible a b) :
    sharedProduct ν a = sharedProduct ν b := by
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  have his : ν.shared g (ν.slot i) :=
    ⟨i, rfl, (Finset.mem_sdiff.mp hi).2⟩
  rw [hab g (ν.slot i) his]

theorem free_label_dvd_product {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (u : P.Aux J) (g : P.Group) (i : Fin J)
    (hi : i ∈ ν.changed g) : (u g i).val ∣ freeProduct ν u := by
  apply dvd_trans (Finset.dvd_prod_of_mem _ hi)
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g)

theorem dvd_shift_iff (p D n n' : ℕ) (k : ℤ) (hD : p ∣ D)
    (hshift : (n' : ℤ) = (n : ℤ) + k * (D : ℤ)) : p ∣ n ↔ p ∣ n' := by
  have hstep : (p : ℤ) ∣ k * (D : ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hD) k
  constructor
  · intro hn
    apply Int.natCast_dvd_natCast.mp
    rw [hshift]
    exact dvd_add (Int.natCast_dvd_natCast.mpr hn) hstep
  · intro hn'
    apply Int.natCast_dvd_natCast.mp
    have hd := dvd_sub (Int.natCast_dvd_natCast.mpr hn') hstep
    simpa only [hshift, add_sub_cancel_right] using hd

/-- After free/shared coincidences are removed, every remaining ban violation
lies among multiples of one free prime at both stripped endpoints. -/
theorem ban_violation_free_divisor {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a b : P.Labels (J + ell)) (u : P.Aux J)
    (n n' : ℕ) (k : ℤ) (hab : ν.compatible a b)
    (ha : P.physical (J + ell) ((sharedProduct ν a * n : ℕ) : ℤ) a)
    (hb : P.physical (J + ell) ((sharedProduct ν a * n' : ℕ) : ℤ) b)
    (hshift : (n' : ℤ) = (n : ℤ) + k * (freeProduct ν u : ℤ))
    (hshared : ∀ g i, i ∈ ν.changed g → ∀ j, ν.shared g j →
      u g i ≠ a g j ∧ u g i ≠ b g j)
    (hban : ¬ν.ban a b u) :
    ∃ g i, i ∈ ν.changed g ∧ (u g i).val ∣ freeProduct ν u ∧
      (u g i).val ∣ n ∧ (u g i).val ∣ n' := by
  unfold Pattern.ban at hban
  push Not at hban
  obtain ⟨g, i, hi, j, heq⟩ := hban
  have heq' : u g i = a g j ∨ u g i = b g j := by
    by_cases he : u g i = a g j
    · exact Or.inl he
    · exact Or.inr (heq he)
  have hD := free_label_dvd_product ν u g i hi
  have hs : ¬ν.shared g j := by
    intro hsj
    obtain ⟨hna, hnb⟩ := hshared g i hi j hsj
    rcases heq' with heq | heq
    · exact hna heq
    · exact hnb heq
  have hb' : P.physical (J + ell) ((sharedProduct ν b * n' : ℕ) : ℤ) b := by
    rwa [compatible_sharedProduct ν a b hab] at hb
  have he : (u g i).val ∣ n ∨ (u g i).val ∣ n' := by
    rcases heq' with heq | heq
    · left
      rw [heq]
      exact unshared_label_dvd_strip ν a n ha g j hs
    · right
      rw [heq]
      exact unshared_label_dvd_strip ν b n' hb' g j hs
  have hd := dvd_shift_iff (u g i).val (freeProduct ν u) n n' k hD hshift
  rcases he with hn | hn'
  · exact ⟨g, i, hi, hD, hn, hd.mp hn⟩
  · exact ⟨g, i, hi, hD, hd.mpr hn', hn'⟩

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointCollision
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem endpoint_square_sum_le_of_injective {ι : Type*} (s : Finset ι)
    (v : ι → ℕ) (hv : Set.InjOn v s) (G : PrimeGroups) (x Y : ℝ)
    (E : Endpoint) (D : ℕ)
    (hs : ∀ i ∈ s, 1 ≤ v i ∧ (v i : ℝ) ≤ Y ∧ D ∣ v i) :
    (∑ i ∈ s, ‖endpoint G x E (v i)‖ ^ 2) ≤
      ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => D ∣ n), ‖endpoint G x E n‖ ^ 2 := by
  classical
  have heq : (∑ n ∈ s.image v, ‖endpoint G x E n‖ ^ 2) =
      ∑ i ∈ s, ‖endpoint G x E (v i)‖ ^ 2 := Finset.sum_image hv
  rw [← heq]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro n hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hvi, hviY, hDvi⟩ := hs i hi
  have hY : 0 ≤ Y := (Nat.cast_nonneg (v i)).trans hviY
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hvi, (Nat.le_floor_iff hY).mpr hviY⟩, hDvi⟩

/-- A free-prime collision costs its reciprocal in the normalized endpoint
pairing. The coefficient sequences are arbitrary under EndpointBound. -/
theorem endpoint_product_sum_multiples :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
      ∀ (G : PrimeGroups) (x C τ η X Y : ℝ) (E H : Endpoint) (D : ℕ),
        1 ≤ L x → EndpointBound x C τ η E → EndpointBound x C τ η H →
        0 < X → 1 ≤ D → (D : ℝ) ≤ Y →
        D.primeFactors ⊆ Finset.univ.biUnion G.primes →
        ∀ {ι : Type*} (s : Finset ι) (u v : ι → ℕ),
          Set.InjOn u s → Set.InjOn v s →
          (∀ i ∈ s, X ≤ (u i : ℝ)) →
          (∀ i ∈ s, 1 ≤ u i ∧ (u i : ℝ) ≤ Y ∧ D ∣ u i ∧
            1 ≤ v i ∧ (v i : ℝ) ≤ Y ∧ D ∣ v i) →
          (∑ i ∈ s, ‖endpoint G x E (u i)‖ * ‖endpoint G x H (v i)‖ / (u i : ℝ)) ≤
            (K * (Y / D) * L x ^ (4 * C) * Real.log (2 * Y / D) ^ c) / X := by
  classical
  obtain ⟨c, K, hc, hK, hm⟩ := endpoint_square_sum_prefix_multiples
  refine ⟨c, K, hc, hK, ?_⟩
  intro G x C τ η X Y E H D hL hE hH hX hD hDY hprimes ι s u v hu hv hlo hs
  let R := K * (Y / D) * L x ^ (4 * C) * Real.log (2 * Y / D) ^ c
  have hEu : (∑ i ∈ s, ‖endpoint G x E (u i)‖ ^ 2) ≤ R := by
    exact (endpoint_square_sum_le_of_injective s u hu G x Y E D
      (fun i hi => ⟨(hs i hi).1, (hs i hi).2.1, (hs i hi).2.2.1⟩)).trans
        (hm G x C τ η Y E D hL hE hD hDY hprimes)
  have hHv : (∑ i ∈ s, ‖endpoint G x H (v i)‖ ^ 2) ≤ R := by
    exact (endpoint_square_sum_le_of_injective s v hv G x Y H D
      (fun i hi => (hs i hi).2.2.2)).trans
        (hm G x C τ η Y H D hL hH hD hDY hprimes)
  have hR : 0 ≤ R := (Finset.sum_nonneg (fun i hi => sq_nonneg _)).trans hEu
  have hCS : (∑ i ∈ s, ‖endpoint G x E (u i)‖ * ‖endpoint G x H (v i)‖) ≤ R := by
    calc
      _ ≤ Real.sqrt (∑ i ∈ s, ‖endpoint G x E (u i)‖ ^ 2) *
          Real.sqrt (∑ i ∈ s, ‖endpoint G x H (v i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ Real.sqrt R * Real.sqrt R :=
        mul_le_mul (Real.sqrt_le_sqrt hEu) (Real.sqrt_le_sqrt hHv)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = R := Real.mul_self_sqrt hR
  calc
    _ ≤ (∑ i ∈ s, ‖endpoint G x E (u i)‖ * ‖endpoint G x H (v i)‖) / X := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum (fun i hi =>
        div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hX (hlo i hi))
    _ ≤ R / X := div_le_div_of_nonneg_right hCS hX.le

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointShiftCollision
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem shifted_toNat_injOn (s : Finset ℕ) (h : ℤ)
    (hs : ∀ n ∈ s, 0 ≤ (n : ℤ) + h) :
    Set.InjOn (fun n : ℕ => ((n : ℤ) + h).toNat) s := by
  intro n hn r hr heq
  have heqZ := congrArg (fun z : ℕ => (z : ℤ)) heq
  rw [Int.toNat_of_nonneg (hs n hn), Int.toNat_of_nonneg (hs r hr)] at heqZ
  omega

/-- The collision average on the actual positive signed shift. Both endpoint
ranges are bounded by Y, so a single divisor-moment constant applies. -/
theorem endpoint_shift_sum_free_multiples :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧
      ∀ (G : PrimeGroups) (x C τ η X Y : ℝ) (E H : Endpoint) (p D : ℕ) (k : ℤ),
        1 ≤ L x → EndpointBound x C τ η E → EndpointBound x C τ η H →
        0 < X → 1 ≤ p → (p : ℝ) ≤ Y → p ∣ D →
        p.primeFactors ⊆ Finset.univ.biUnion G.primes →
        ∀ s : Finset ℕ,
          (∀ n ∈ s, X ≤ (n : ℝ)) →
          (∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ Y ∧ p ∣ n ∧
            0 < (n : ℤ) + k * (D : ℤ) ∧
            ((n : ℤ) + k * (D : ℤ)).toNat ≤ Y) →
          (∑ n ∈ s, ‖endpoint G x E n‖ *
            ‖endpoint G x H ((n : ℤ) + k * (D : ℤ)).toNat‖ / (n : ℝ)) ≤
            (K * (Y / p) * L x ^ (4 * C) * Real.log (2 * Y / p) ^ c) / X := by
  obtain ⟨c, K, hc, hK, hm⟩ := endpoint_product_sum_multiples
  refine ⟨c, K, hc, hK, ?_⟩
  intro G x C τ η X Y E H p D k hL hE hH hX hp hpY hpD hprimes s hlo hs
  let v : ℕ → ℕ := fun n => ((n : ℤ) + k * (D : ℤ)).toNat
  apply hm G x C τ η X Y E H p hL hE hH hX hp hpY hprimes s id v
  · exact Function.injective_id.injOn
  · exact shifted_toNat_injOn s _ (fun n hn => (hs n hn).2.2.2.1.le)
  · exact hlo
  · intro n hn
    obtain ⟨hn1, hnY, hpn, hpos, hvY⟩ := hs n hn
    have hvZ : (v n : ℤ) = (n : ℤ) + k * (D : ℤ) :=
      Int.toNat_of_nonneg hpos.le
    have hv1 : 1 ≤ v n := by
      have hvpos : (0 : ℤ) < (v n : ℤ) := hvZ.symm ▸ hpos
      have : 0 < v n := by exact_mod_cast hvpos
      omega
    have hpv : p ∣ v n :=
      (dvd_shift_iff p D n (v n) k hpD hvZ).mp hpn
    exact ⟨hn1, hnY, hpn, hv1, hvY, hpv⟩

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.LongGrowth
section
noncomputable section
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem eventual_log_le_rpow_mul (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ Real.log y ≤ c * y ^ r := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), (isLittleO_log_rpow_atTop hr).bound hc]
    with y hy hb
  refine ⟨hy, ?_⟩
  simpa only [Real.norm_of_nonneg (Real.log_nonneg hy),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ y) r)] using hb

/-- Positive powers of x absorb arbitrary powers of log x. -/
theorem eventual_log_power_le_power (a A : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ L x ∧ L x ^ A ≤ x ^ a := by
  have hL := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have hb := (isLittleO_log_rpow_rpow_atTop A ha).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hL, hb] with x hx hL hb
  refine ⟨hx, hL, ?_⟩
  simpa only [L, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) A),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) a)] using hb

theorem eventual_negative_power_le_log_power (a A : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ L x ∧ x ^ (-a) ≤ L x ^ (-A) := by
  filter_upwards [eventual_log_power_le_power a A ha] with x hx
  refine ⟨hx.1, hx.2.1, ?_⟩
  rw [Real.rpow_neg (by linarith : 0 ≤ x), Real.rpow_neg (by linarith : 0 ≤ L x)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith : 0 < L x) A) hx.2.2

def roughDepth (h₀ : ℕ) (x : ℝ) : ℕ := 2 * (h₀ + ⌈L x ^ (1 / 4 : ℝ)⌉₊)

theorem roughDepth_ge (h₀ : ℕ) (x : ℝ) : h₀ ≤ roughDepth h₀ x := by
  dsimp [roughDepth]
  omega

theorem roughDepth_even (h₀ : ℕ) (x : ℝ) : Even (roughDepth h₀ x) := by
  refine ⟨h₀ + ⌈L x ^ (1 / 4 : ℝ)⌉₊, ?_⟩
  dsimp [roughDepth]
  omega

theorem roughDepth_lower (h₀ : ℕ) (x : ℝ) :
    2 * L x ^ (1 / 4 : ℝ) ≤ (roughDepth h₀ x : ℝ) := by
  have h := Nat.le_ceil (L x ^ (1 / 4 : ℝ))
  dsimp [roughDepth]
  push_cast
  nlinarith [(Nat.cast_nonneg h₀ : 0 ≤ (h₀ : ℝ))]

theorem roughDepth_upper (h₀ : ℕ) (x : ℝ) (hL : 0 ≤ L x) :
    ((4 * roughDepth h₀ x + 2 : ℕ) : ℝ) ≤
      8 * (h₀ : ℝ) + 10 + 8 * L x ^ (1 / 4 : ℝ) := by
  have hceil : (⌈L x ^ (1 / 4 : ℝ)⌉₊ : ℝ) ≤ L x ^ (1 / 4 : ℝ) + 1 := by
    have h := Nat.ceil_le_floor_add_one (L x ^ (1 / 4 : ℝ))
    have hR : (⌈L x ^ (1 / 4 : ℝ)⌉₊ : ℝ) ≤ (⌊L x ^ (1 / 4 : ℝ)⌋₊ : ℝ) + 1 := by
      exact_mod_cast h
    have hf := Nat.floor_le (Real.rpow_nonneg hL (1 / 4 : ℝ))
    linarith
  dsimp [roughDepth]
  push_cast
  linarith

theorem rough_level_exponent_le (h₀ : ℕ) (x : ℝ) (hL : 1 ≤ L x) :
    Real.sqrt (L x) * ((4 * roughDepth h₀ x + 2 : ℕ) : ℝ) ≤
      (8 * (h₀ : ℝ) + 18) * L x ^ (3 / 4 : ℝ) := by
  have hLpos : 0 < L x := by linarith
  have hsqrt : Real.sqrt (L x) ≤ L x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hprod : Real.sqrt (L x) * L x ^ (1 / 4 : ℝ) = L x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLpos]
    norm_num
  have hbound := mul_le_mul_of_nonneg_left (roughDepth_upper h₀ x hLpos.le) (Real.sqrt_nonneg (L x))
  have hs := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 8 * (h₀ : ℝ) + 10 by positivity)
  nlinarith [hprod]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.CollisionLog
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem endpoint_shift_sum_free_multiples_log :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (C τ η X Y R : ℝ) (E H : Endpoint) (p D : ℕ) (k : ℤ),
        EndpointBound x C τ η E → EndpointBound x C τ η H →
        0 < X → 0 < R → 1 ≤ p → (p : ℝ) ≤ Y → p ∣ D →
        p.primeFactors ⊆ Finset.univ.biUnion G.primes →
        Y ≤ x ^ (2 : ℕ) → Y ≤ R * X →
        ∀ s : Finset ℕ,
          (∀ n ∈ s, X ≤ (n : ℝ)) →
          (∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ Y ∧ p ∣ n ∧
            0 < (n : ℤ) + k * (D : ℤ) ∧
            ((n : ℤ) + k * (D : ℤ)).toNat ≤ Y) →
          (∑ n ∈ s, ‖endpoint G x E n‖ *
            ‖endpoint G x H ((n : ℤ) + k * (D : ℤ)).toNat‖ / (n : ℝ)) ≤
            K * R * L x ^ (4 * C + c) / p := by
  obtain ⟨c, K, hc, hK, hm⟩ := endpoint_shift_sum_free_multiples
  refine ⟨c, K * (3 : ℝ) ^ c, hc, mul_pos hK (Real.rpow_pos_of_pos (by norm_num) c), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx hL
  intro G C τ η X Y R E H p D k hE hH hX hR hp hpY hpD hprimes hYx hYRX s hlo hs
  change 1 ≤ L x at hL
  have hLpos : 0 < L x := by linarith
  have hxpos : 0 < x := by linarith
  have hpR : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hppos : 0 < (p : ℝ) := by linarith
  have hYpos : 0 < Y := hppos.trans_le hpY
  have harg : 1 ≤ 2 * Y / (p : ℝ) := (le_div_iff₀ hppos).mpr (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * Y / p) := Real.log_nonneg harg
  have hlog : Real.log (2 * Y / p) ≤ 3 * L x := by
    have hargle : 2 * Y / (p : ℝ) ≤ 2 * x ^ (2 : ℕ) :=
      (div_le_self (by positivity : 0 ≤ 2 * Y) hpR).trans (by gcongr)
    have hlogx : Real.log (2 * x ^ (2 : ℕ)) = Real.log 2 + 2 * L x := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hxpos.ne'), Real.log_pow]
      simp only [L, Nat.cast_ofNat]
    apply (Real.log_le_log (by positivity) hargle).trans
    rw [hlogx]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hYX : Y / X ≤ R := (div_le_iff₀ hX).mpr (by simpa [mul_comm] using hYRX)
  have hpow : Real.log (2 * Y / p) ^ c ≤ (3 * L x) ^ c :=
    Real.rpow_le_rpow hlog0 hlog hc
  have hb := hm G x C τ η X Y E H p D k hL hE hH hX hp hpY hpD hprimes s hlo hs
  calc
    _ ≤ (K * (Y / p) * L x ^ (4 * C) * Real.log (2 * Y / p) ^ c) / X := hb
    _ = K * (Y / X) * L x ^ (4 * C) * Real.log (2 * Y / p) ^ c / p := by ring
    _ ≤ K * R * L x ^ (4 * C) * (3 * L x) ^ c / p := by gcongr
    _ = (K * (3 : ℝ) ^ c) * R * L x ^ (4 * C + c) / p := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hLpos.le,
        Real.rpow_add hLpos]
      ring

/-- Every fixed logarithmic power times this prime-scale error has arbitrary
logarithmic saving. The exponent a only needs to be positive. -/
theorem eventual_log_power_mul_exp_neg (a A B : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ L x ∧
      L x ^ B * Real.exp (-(L x ^ a)) ≤ L x ^ (-A) := by
  let v := |A + B| + 1
  have hv : 0 < v := by dsimp [v]; positivity
  have he := Real.tendsto_log_atTop.eventually
    (eventual_log_le_rpow_mul a v⁻¹ ha (inv_pos.mpr hv))
  filter_upwards [he] with x hx
  change 1 ≤ L x ∧ Real.log (L x) ≤ v⁻¹ * L x ^ a at hx
  have hL : 0 < L x := by linarith [hx.1]
  refine ⟨hx.1, ?_⟩
  have hlog : Real.log (L x) ≤ v⁻¹ * L x ^ a := by simpa only [L] using hx.2
  have hc : |A + B| * v⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hv]
    dsimp [v]
    linarith
  have hb : Real.log (L x) * (A + B) ≤ L x ^ a := by
    calc
      _ ≤ Real.log (L x) * |A + B| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.log_nonneg hx.1)
      _ ≤ (v⁻¹ * L x ^ a) * |A + B| :=
        mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
      _ = (|A + B| * v⁻¹) * L x ^ a := by ring
      _ ≤ 1 * L x ^ a := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hL.le a)
      _ = _ := one_mul _
  have hB : L x ^ B = Real.exp (Real.log (L x) * B) := Real.rpow_def_of_pos hL B
  have hA : L x ^ (-A) = Real.exp (Real.log (L x) * (-A)) := Real.rpow_def_of_pos hL (-A)
  rw [hB, hA, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem eventual_constant_log_power_mul_exp_neg (a A B K : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ L x ∧
      K * L x ^ B * Real.exp (-(L x ^ a)) ≤ L x ^ (-A) := by
  filter_upwards [eventual_log_power_mul_exp_neg a A (B + 1) ha,
    Real.tendsto_log_atTop.eventually_ge_atTop K] with x hx hK
  change K ≤ L x at hK
  refine ⟨hx.1, ?_⟩
  have hLpos : 0 < L x := by linarith [hx.1]
  calc
    _ ≤ L x * L x ^ B * Real.exp (-(L x ^ a)) := by gcongr
    _ = L x ^ (B + 1) * Real.exp (-(L x ^ a)) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]
      ring
    _ ≤ _ := hx.2

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FreeCollisionTheorem
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem admissible_group_prime_lower (P : Geometry) (G : PrimeGroups) (x : ℝ)
    (hL : 1 ≤ L x) (hG : Admissible P x G) (g : Fin G.size)
    (p : ℕ) (hp : p ∈ G.primes g) : Real.exp (L x ^ P.a) ≤ (p : ℝ) := by
  classical
  have h := hG.2.2.2.1 g p hp
  by_cases hs : g ∈ G.small
  · simp only [if_pos hs] at h
    exact h.1
  · simp only [if_neg hs] at h
    have hac : P.a ≤ P.c := (P.ordered.2.1.trans P.ordered.2.2.1).le
    exact (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL hac)).trans
      h.1

theorem admissible_group_prime_inv (P : Geometry) (G : PrimeGroups) (x : ℝ)
    (hL : 1 ≤ L x) (hG : Admissible P x G) (g : Fin G.size)
    (p : ℕ) (hp : p ∈ G.primes g) : (p : ℝ)⁻¹ ≤ Real.exp (-(L x ^ P.a)) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (admissible_group_prime_lower P G x hL hG g p hp)

theorem admissible_group_atom_le (P : Geometry) (G : PrimeGroups) (x : ℝ)
    (hL : 1 ≤ L x) (hG : Admissible P x G) (g : Fin G.size)
    (p : G.graph.Prime g) :
    G.graph.mu g p ≤ P.vmin⁻¹ * Real.exp (-(L x ^ P.a)) := by
  change (G.graph.V g * (p.val : ℝ))⁻¹ ≤ _
  rw [graph_mass, mul_inv]
  have hV : (mass G g)⁻¹ ≤ P.vmin⁻¹ :=
    inv_anti₀ P.positive.2.2.1 (hG.2.2.1 g).1
  have hp := admissible_group_prime_inv P G x hL hG g p.val p.property
  exact mul_le_mul hV hp (inv_nonneg.mpr (Nat.cast_nonneg _))
    (inv_nonneg.mpr P.positive.2.2.1.le)

/-- Every single free-label endpoint collision has arbitrary log saving,
uniformly in the actual signed shift and all bounded endpoint coefficients. -/
theorem endpoint_free_prime_error_negligible (P : Geometry) (A C τ η R : ℝ) (hR : 0 < R) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (E H : Endpoint) (g : Fin G.size) (p D : ℕ)
        (k : ℤ) (X Y : ℝ) (s : Finset ℕ),
        Admissible P x G → EndpointBound x C τ η E → EndpointBound x C τ η H →
        p ∈ G.primes g → 0 < X → (p : ℝ) ≤ Y → p ∣ D →
        Y ≤ x ^ (2 : ℕ) → Y ≤ R * X →
        (∀ n ∈ s, X ≤ (n : ℝ)) →
        (∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ Y ∧ p ∣ n ∧
          0 < (n : ℤ) + k * (D : ℤ) ∧
          ((n : ℤ) + k * (D : ℤ)).toNat ≤ Y) →
        (∑ n ∈ s, ‖endpoint G x E n‖ *
          ‖endpoint G x H ((n : ℤ) + k * (D : ℤ)).toNat‖ / (n : ℝ)) ≤ L x ^ (-A) := by
  obtain ⟨c, K, hc, hK, hm⟩ := endpoint_shift_sum_free_multiples_log
  filter_upwards [hm,
    eventual_constant_log_power_mul_exp_neg P.a A (4 * C + c) (K * R) P.ordered.1]
    with x hx hdecay
  intro G E H g p D k X Y s hG hE hH hp hX hpY hpD hYx hYRX hlo hs
  have hpprime := G.prime g p hp
  have hp1 : 1 ≤ p := by have := hpprime.two_le; omega
  have hprimes : p.primeFactors ⊆ Finset.univ.biUnion G.primes := by
    rw [hpprime.primeFactors, Finset.singleton_subset_iff]
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hp⟩
  have hLpos : 0 < L x := by linarith [hdecay.1]
  have hinv := admissible_group_prime_inv P G x hdecay.1 hG g p hp
  calc
    _ ≤ K * R * L x ^ (4 * C + c) / p :=
      hx G C τ η X Y R E H p D k hE hH hX hR hp1 hpY hpD hprimes hYx hYRX s hlo hs
    _ = (K * R * L x ^ (4 * C + c)) * (p : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (K * R * L x ^ (4 * C + c)) * Real.exp (-(L x ^ P.a)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ ≤ _ := hdecay.2

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SharedProbability
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

abbrev SharedIndex {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) :=
  (g : P.Group) × {i : Fin J // i ∈ sharedSlots ν g}

abbrev SharedDraw {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) :=
  (j : SharedIndex ν) → P.Prime j.1

def sharedDrawLaw {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (z : SharedDraw ν) : ℝ := productLaw (fun j : SharedIndex ν => P.mu j.1) z

def sharedRestriction {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) : SharedDraw ν := fun j => a j.1 (ν.slot j.2.val)

theorem sharedDrawLaw_restriction {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (a : P.Labels (J + ell)) : sharedDrawLaw ν (sharedRestriction ν a) = sharedLaw ν a := by
  unfold sharedDrawLaw productLaw sharedRestriction sharedLaw
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro g hg
  exact (Finset.prod_subtype (sharedSlots ν g) (fun i => Iff.rfl)
    (fun i => P.mu g (a g (ν.slot i)))).symm

theorem sharedDrawLaw_sum {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (hV : ∀ g, P.V g ≠ 0) : (∑ z : SharedDraw ν, sharedDrawLaw ν z) = 1 := by
  exact productLaw_sum (fun j : SharedIndex ν => P.mu j.1)
    (fun j => group_law_sum P j.1 (hV j.1))

theorem sharedIndex_card_le {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) :
    Fintype.card (SharedIndex ν) ≤ J * P.count := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  calc
    _ ≤ ∑ g : P.Group, J := Finset.sum_le_sum (fun g hg => by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ (sharedSlots ν g)))
    _ = _ := by simp; ring

def sharedForbidden {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (n n' D : ℕ) (i : SharedIndex ν)
    (r : ∀ j : {j : SharedIndex ν // j ≠ i}, P.Prime j.val.1) : Finset ℕ :=
  n.primeFactors ∪ n'.primeFactors ∪ D.primeFactors ∪
    Finset.univ.image (fun j : {j : SharedIndex ν // j ≠ i} => (r j).val)

theorem sharedForbidden_card {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (n n' D : ℕ) (i : SharedIndex ν)
    (r : ∀ j : {j : SharedIndex ν // j ≠ i}, P.Prime j.val.1) :
    (sharedForbidden ν n n' D i r).card ≤
      n.primeFactors.card + n'.primeFactors.card + D.primeFactors.card +
        Fintype.card (SharedIndex ν) := by
  have h1 := Finset.card_union_le n.primeFactors n'.primeFactors
  have h2 := Finset.card_union_le (n.primeFactors ∪ n'.primeFactors) D.primeFactors
  have h3 := Finset.card_union_le (n.primeFactors ∪ n'.primeFactors ∪ D.primeFactors)
    (Finset.univ.image (fun j : {j : SharedIndex ν // j ≠ i} => (r j).val))
  have hI : (Finset.univ.image (fun j : {j : SharedIndex ν // j ≠ i} => (r j).val)).card ≤
      Fintype.card (SharedIndex ν) :=
    Finset.card_image_le.trans (by
      simpa only [Finset.card_univ] using
        (Fintype.card_subtype_le (fun j : SharedIndex ν => j ≠ i)))
  unfold sharedForbidden
  omega

/-- Harmonic probability of an endpoint overlap, a free/shared coincidence,
or a repeated shared prime, using the actual selected shared coordinates. -/
theorem shared_draw_exclusion_probability (P : Blueprint.Analytic.Geometry)
    (G : Blueprint.Analytic.PrimeGroups) (x : ℝ) (hL : 1 ≤ Blueprint.Analytic.L x)
    (hG : Blueprint.Analytic.Admissible P x G) {J ell m : ℕ}
    (ν : Pattern G.graph J ell m) (n n' D : ℕ) :
    (∑ z : SharedDraw ν,
      if ∃ i : SharedIndex ν, (z i).val ∈ sharedForbidden ν n n' D i (fun j => z j.val)
      then sharedDrawLaw ν z else 0) ≤
        (Fintype.card (SharedIndex ν) : ℝ) *
          (n.primeFactors.card + n'.primeFactors.card + D.primeFactors.card +
            Fintype.card (SharedIndex ν) : ℕ) *
          (P.vmin⁻¹ * Real.exp (-(Blueprint.Analytic.L x ^ P.a))) := by
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [Blueprint.Analytic.graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  apply productLaw_any_forbidden (fun j : SharedIndex ν => G.graph.mu j.1)
    (fun j a => inv_nonneg.mpr (mul_nonneg (hV j.1).le (Nat.cast_nonneg a.val)))
    (fun j => group_law_sum G.graph j.1 (hV j.1).ne')
    (fun j a => a.val) (fun j => Subtype.val_injective)
    (sharedForbidden ν n n' D)
    (n.primeFactors.card + n'.primeFactors.card + D.primeFactors.card + Fintype.card (SharedIndex ν))
    (P.vmin⁻¹ * Real.exp (-(Blueprint.Analytic.L x ^ P.a)))
    (mul_nonneg (inv_nonneg.mpr P.positive.2.2.1.le) (Real.exp_pos _).le)
    (fun j a => admissible_group_atom_le P G x hL hG j.1 a)
    (sharedForbidden_card ν n n' D)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FreeDraws
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

abbrev FreeIndex {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) :=
  (g : P.Group) × {i : Fin J // i ∈ ν.changed g}

abbrev FreeDraw {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) :=
  (j : FreeIndex ν) → P.Prime j.1

def freeDrawLaw {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (u : FreeDraw ν) : ℝ := productLaw (fun j : FreeIndex ν => P.mu j.1) u

def freeRestriction {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (u : P.Aux J) : FreeDraw ν := fun j => u j.1 j.2.val

def assembleAux {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (u : FreeDraw ν) (z : SharedDraw ν) : P.Aux J := fun g i =>
  if hi : i ∈ ν.changed g then u ⟨g, ⟨i, hi⟩⟩
  else z ⟨g, ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩

theorem assembleAux_free {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (u : FreeDraw ν) (z : SharedDraw ν)
    (g : P.Group) (i : {i : Fin J // i ∈ ν.changed g}) :
    assembleAux ν u z g i.val = u ⟨g, i⟩ := by
  rw [assembleAux, dif_pos i.property]

theorem assembleAux_unused {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (u : FreeDraw ν) (z : SharedDraw ν)
    (g : P.Group) (i : {i : Fin J // i ∈ sharedSlots ν g}) :
    assembleAux ν u z g i.val = z ⟨g, i⟩ := by
  rw [assembleAux, dif_neg (Finset.mem_sdiff.mp i.property).2]

def auxSplit {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) :
    P.Aux J ≃ FreeDraw ν × SharedDraw ν where
  toFun u := (freeRestriction ν u, fun j => u j.1 j.2.val)
  invFun uz := assembleAux ν uz.1 uz.2
  left_inv u := by
    funext g i
    dsimp [assembleAux, freeRestriction]
    split_ifs <;> rfl
  right_inv uz := by
    apply Prod.ext
    · funext j
      exact assembleAux_free ν uz.1 uz.2 j.1 j.2
    · funext j
      exact assembleAux_unused ν uz.1 uz.2 j.1 j.2

theorem freeDrawLaw_sum {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (hV : ∀ g, P.V g ≠ 0) :
    (∑ u : FreeDraw ν, freeDrawLaw ν u) = 1 :=
  productLaw_sum _ (fun j => group_law_sum P j.1 (hV j.1))

theorem freeIndex_card_le {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) : Fintype.card (FreeIndex ν) ≤ m * P.count := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  calc
    _ ≤ ∑ g : P.Group, m := Finset.sum_le_sum (fun g hg => ν.bound g)
    _ = _ := by simp; ring

def freeDrawProduct {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (u : FreeDraw ν) : ℕ := ∏ i : FreeIndex ν, (u i).val

theorem freeDrawProduct_restriction {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (u : P.Aux J) :
    freeDrawProduct ν (freeRestriction ν u) = freeProduct ν u := by
  unfold freeDrawProduct freeRestriction freeProduct
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro g hg
  exact (Finset.prod_subtype (ν.changed g) (fun i => Iff.rfl)
    (fun i => (u g i).val)).symm

theorem freeProduct_assembleAux {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (u : FreeDraw ν) (z : SharedDraw ν) :
    freeProduct ν (assembleAux ν u z) = freeDrawProduct ν u := by
  rw [← freeDrawProduct_restriction]
  congr 1
  funext j
  exact assembleAux_free ν u z j.1 j.2

theorem auxMass_assemble {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (u : FreeDraw ν) (z : SharedDraw ν) :
    ν.auxMass (assembleAux ν u z) = freeDrawLaw ν u * sharedDrawLaw ν z := by
  unfold Pattern.auxMass freeDrawLaw sharedDrawLaw productLaw
  rw [Fintype.prod_sigma, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g hg
  have hc : (∏ i ∈ ν.changed g, P.mu g (assembleAux ν u z g i)) =
      ∏ i : {i : Fin J // i ∈ ν.changed g}, P.mu g (u ⟨g, i⟩) := by
    rw [Finset.prod_subtype (ν.changed g) (fun i => Iff.rfl)
      (fun i => P.mu g (assembleAux ν u z g i))]
    apply Finset.prod_congr rfl
    intro i hi
    rw [assembleAux_free]
  have hs : (∏ i ∈ sharedSlots ν g, P.mu g (assembleAux ν u z g i)) =
      ∏ i : {i : Fin J // i ∈ sharedSlots ν g}, P.mu g (z ⟨g, i⟩) := by
    rw [Finset.prod_subtype (sharedSlots ν g) (fun i => Iff.rfl)
      (fun i => P.mu g (assembleAux ν u z g i))]
    apply Finset.prod_congr rfl
    intro i hi
    rw [assembleAux_unused]
  rw [← hc, ← hs, mul_comm]
  exact (Finset.prod_sdiff (Finset.subset_univ (ν.changed g))).symm

/-- Every unused auxiliary label integrates to one. Only the designated
free labels and their harmonic laws remain in the stripped expectation. -/
theorem sum_auxMass_free {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (hV : ∀ g, P.V g ≠ 0) (f : FreeDraw ν → ℂ) :
    (∑ u : P.Aux J, (ν.auxMass u : ℂ) * f (freeRestriction ν u)) =
      ∑ u : FreeDraw ν, (freeDrawLaw ν u : ℂ) * f u := by
  rw [← (auxSplit ν).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u hu
  change (∑ z : SharedDraw ν, (ν.auxMass (assembleAux ν u z) : ℂ) *
    f (freeRestriction ν (assembleAux ν u z))) = _
  have heq (z : SharedDraw ν) : freeRestriction ν (assembleAux ν u z) = u := by
    funext j
    exact assembleAux_free ν u z j.1 j.2
  simp_rw [heq, auxMass_assemble, Complex.ofReal_mul]
  calc
    _ = (∑ z : SharedDraw ν, (sharedDrawLaw ν z : ℂ)) * ((freeDrawLaw ν u : ℂ) * f u) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    _ = _ := by
      rw [← Complex.ofReal_sum, sharedDrawLaw_sum ν hV, Complex.ofReal_one, one_mul]

theorem coefficient_assembleAux_unused_ext {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a b : P.BigLabels (J + ell))
    (u : FreeDraw ν) (z z' : SharedDraw ν) :
    ν.coefficient a b (fun g => assembleAux ν u z g.val) =
      ν.coefficient a b (fun g => assembleAux ν u z' g.val) := by
  apply ν.coefficient_aux_ext
  intro g i hi
  rw [assembleAux_free ν u z g.val ⟨i, hi⟩, assembleAux_free ν u z' g.val ⟨i, hi⟩]

theorem sum_auxMass_coefficient {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (hV : ∀ g, P.V g ≠ 0)
    (a b : P.BigLabels (J + ell)) (z₀ : SharedDraw ν) :
    (∑ u : P.Aux J, (ν.auxMass u : ℂ) * ν.coefficient a b (fun g => u g.val)) =
      ∑ u : FreeDraw ν, (freeDrawLaw ν u : ℂ) *
        ν.coefficient a b (fun g => assembleAux ν u z₀ g.val) := by
  have hc (u : P.Aux J) : ν.coefficient a b (fun g => u g.val) =
      ν.coefficient a b (fun g => assembleAux ν (freeRestriction ν u) z₀ g.val) := by
    apply ν.coefficient_aux_ext
    intro g i hi
    rw [assembleAux_free ν (freeRestriction ν u) z₀ g.val ⟨i, hi⟩]
    rfl
  calc
    _ = ∑ u : P.Aux J, (ν.auxMass u : ℂ) *
        ν.coefficient a b (fun g => assembleAux ν (freeRestriction ν u) z₀ g.val) :=
      Finset.sum_congr rfl (fun u hu => congrArg (fun c => (ν.auxMass u : ℂ) * c) (hc u))
    _ = _ := sum_auxMass_free ν hV
      (fun u => ν.coefficient a b (fun g => assembleAux ν u z₀ g.val))

end Erdos821.P5Core

end
end
