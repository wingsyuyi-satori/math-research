module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU014
public import XU027
public import XU031
public import XU032
public import XU035
public import XU067
public import XU069
public import XU070
public import XU071
public import XUCommon

@[expose] public section

-- Source module Erdos821.P5.MellinCellCancellation
section
noncomputable section
open scoped BigOperators Classical
open Filter MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The actual cell correlation with the original coupled cutoff has
arbitrary logarithmic saving. Fourier mass and the absolute tail cost
are fixed before the saving, discrepancy and lift depth. -/
theorem eventual_comparison_cell_cancellation
    (hsep : Blueprint.FourierSeparation) (hfourier : FourierArcTask)
    (hadapter : ComparisonMinorArcAdapterTask) (henergy : MarkedEndpointEnergyTask)
    (hsquare : SmoothEndpointSquareTask)
    (P : Geometry) (m : ℕ) (D C τ η lo hi hexp : ℝ) (bounds : ℕ → ℝ)
    (hD : 0 < D) (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi)
    (hh : 0 < hexp) (hb : ∀ j, 0 ≤ bounds j) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (J Q : ℕ) (ν : Pattern G.graph J P.ell m)
          (block : G.graph.BigGroup → Bool) (j : ℤ × ℤ)
          (χA χB : CharacterIndex Q) (z : SharedDraw ν)
          (E H : Endpoint) (Z a₁ a₂ : ℝ) (Ψ : ℝ → ℂ) (k : ℤ),
          Admissible P x G →
          (∀ side : Bool, ∃ g : G.graph.BigGroup,
            block g = side ∧ (ν.changed g.val).Nonempty) →
          j ∈ comparisonCells ν block (L x ^ (-hexp)) →
          EndpointBound x C τ η E → EndpointBound x C τ η H →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
          x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C → |a₁| ≤ L x ^ C →
          CutoffBound x C lo hi Ψ bounds → discrepancy x B E.alpha →
          ‖comparisonCellCorrelation ν block (L x ^ (-hexp)) j χA χB
            x Z a₁ a₂ E H Ψ k (fun u => cutoffRoots lo hi Z (freeDrawProduct ν u))‖ ≤
            K * L x ^ (-D) := by
  obtain ⟨Cf, Kcost, hCf, hKcost, hsepA⟩ := comparison_smooth_cutoff_separation hsep
    C lo hi hexp bounds hC hlo hhi hh hb
  obtain ⟨C₂, Ktail, hC₂, hKtail, hall⟩ := eventual_smooth_cell_all_frequency_bound
    hfourier hsquare P m C τ η lo hi hexp hC hlo hhi hh
  let Rcost := C₂ + 1
  obtain ⟨B, Kmain, hB, hKmain, hmain⟩ := eventual_smooth_comparison_cell_cancellation
    hfourier hadapter henergy hsquare P m (D + Kcost + 1) C (max C Cf + 1)
    τ η lo hi hexp (by positivity) hC hlo hhi hh
  obtain ⟨KA, hKA, hseparate⟩ := hsepA (D + |Rcost| + 1) (by positivity)
  refine ⟨B, Kmain + KA, hB, add_pos hKmain hKA, ?_⟩
  filter_upwards [hall, hmain, hseparate, (eventual_mellin_shift_frequency_bound C Cf hC).2,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop Ktail] with x hall hmain hsep hfreq hL htailcost
  change 1 ≤ L x at hL
  change Ktail ≤ L x at htailcost
  have hLp : 0 < L x := by linarith
  intro G J Q ν block j χA χB z E H Z a₁ a₂ Ψ k hG hne hj hE hH hk hkb hZlo hZhi ha hΨ hdisc
  obtain ⟨α, hα, hαmass, hαtail, heq⟩ := hsep Ψ hΨ
  let Y := Z * comparisonJointScale (L x ^ (-hexp)) j
  let F := fun ξ : Fin 1 → ℝ => smoothComparisonCellCorrelation ν block
    (L x ^ (-hexp)) j χA χB x Y a₁ a₂ (mellinFrequency ξ) lo hi hlo hhi E H k
  let S : Set (Fin 1 → ℝ) := {ξ | ‖ξ‖ ≤ L x ^ Cf}
  have hS : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  have htail : (∫ ξ in Sᶜ, ‖α ξ‖) ≤ KA * L x ^ (-(D + |Rcost| + 1)) := by
    simpa only [S, Set.compl_setOf, not_le] using hαtail
  have hv (ξ : Fin 1 → ℝ) (hξ : ξ ∈ S) : |mellinFrequency ξ| ≤ L x ^ (max C Cf + 1) := by
    have hz : |(0 : ℝ)| ≤ L x ^ C := by simp; positivity
    simpa only [sub_zero, zero_sub, abs_neg] using hfreq 0 0 0 ξ hz hz (by ring) hξ
  have hmain' (ξ : Fin 1 → ℝ) (hξ : ξ ∈ S) :
      ‖F ξ‖ ≤ Kmain * L x ^ (-(D + Kcost + 1)) :=
    hmain G J Q ν block j χA χB z E H Z a₁ a₂ (mellinFrequency ξ) k
      hG hne hj hE hH hk hkb hZlo hZhi ha (hv ξ hξ) hdisc
  have hall' (ξ : Fin 1 → ℝ) : ‖F ξ‖ ≤ L x ^ Rcost := by
    have ht := hall G J Q ν block j χA χB z E H Z a₁ a₂ (mellinFrequency ξ) k
      hG hne hj hE hH hZlo hZhi hkb
    apply ht.trans
    calc
      _ ≤ L x * L x ^ C₂ := mul_le_mul_of_nonneg_right htailcost (Real.rpow_nonneg hLp.le _)
      _ = _ := by rw [Real.rpow_add hLp, Real.rpow_one]; ring
  rw [heq P G J m Q ν block j χA χB z Z a₁ a₂ E H k hZlo hkb]
  have hbound := mellin_main_tail_integral_bound α F hα
    (smooth_comparison_cell_integrable ν block _ j χA χB x Y a₁ a₂ lo hi hlo hhi E H k α hα)
    S hS (Kmain * L x ^ (-(D + Kcost + 1))) (L x ^ Rcost) (by positivity) hmain' hall'
  have hnum := logarithmic_main_tail_bound (L x) 1 (∫ ξ, ‖α ξ‖)
    (∫ ξ in Sᶜ, ‖α ξ‖) 1 Kmain KA Kcost Rcost D hL (by norm_num) hKmain.le hKA.le
    (by simpa only [one_mul] using hL) hαmass htail
  exact hbound.trans (by simpa only [one_mul] using hnum)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonCellCostTask
section
noncomputable section

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- §4 comparison normalizations must be paid linearly by the actual
coefficient supremum; Family.Residual supplies no pattern-count bound.

Extend u to a full big endpoint list using a₀ for the final ell slots.
Its selected endpoint products equal its selected auxiliary products.
At this diagonal each character term is the nonnegative real |χ(D)|².
The primitive conductor-one character belongs to the packet when Q≥1,
so each diagonal character sum is at least one. Retained cell masses are
positive since ξ>0. Thus the diagonal coefficient norm dominates the
product of the two cell inverses. If either cell is discarded the desired
left side is zero. Finish with coefficient_norm_le_patternCost.

This is independent of the scale lemmas, P1/P2 inputs and J bounds. -/
def ComparisonCellCostTask : Prop :=
  ∀ (G : Blueprint.Graph.PrimeGroups) (J ell m Q : ℕ)
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (h ξ : ℝ),
    1 ≤ Q → 0 < ξ → HasComparisonCoefficient ν block Q h ξ →
    ∀ (_a₀ : G.BigLabels (J + ell)) (u : G.BigAux J),
      ‖comparisonCellInverse ν block false h ξ (cell h (selectedProduct ν block false u)) *
        comparisonCellInverse ν block true h ξ (cell h (selectedProduct ν block true u))‖ ≤
        patternCost ν

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5CellCost.Proof
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Cell

open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- Extend the auxiliary prefix by the supplied reference endpoint. -/
def extendAux {G : Blueprint.Graph.PrimeGroups} {J ell : ℕ}
    (a₀ : G.BigLabels (J + ell)) (u : G.BigAux J) : G.BigLabels (J + ell) :=
  fun g i => if hi : i.val < J then u g ⟨i.val, hi⟩ else a₀ g i

lemma extendAux_slot {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (a₀ : G.BigLabels (J + ell)) (u : G.BigAux J)
    (g : G.BigGroup) (i : Fin J) :
    extendAux a₀ u g (ν.slot i) = u g i := by
  simp [extendAux, Pattern.slot]

lemma selectedEndpoint_extendAux {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (side : Bool)
    (a₀ : G.BigLabels (J + ell)) (u : G.BigAux J) :
    selectedEndpoint ν block side (extendAux a₀ u) = selectedProduct ν block side u := by
  unfold selectedEndpoint selectedProduct
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hc : block g = side ∧ i ∈ ν.changed g.val
  · simp only [if_pos hc]
    exact congrArg Subtype.val (extendAux_slot ν a₀ u g i)
  · simp only [if_neg hc]

lemma diagonalCharacterSum_re_ge_one {Q : ℕ} (hQ : 1 ≤ Q) (n : ℕ) :
    1 ≤ (∑ χ ∈ primitiveCharacters Q,
      star (charValue χ n) * charValue χ n).re := by
  classical
  let χ₀ : CharacterIndex Q :=
    ⟨⟨0, Nat.zero_lt_one.trans_le hQ⟩, 1⟩
  have hmem : χ₀ ∈ primitiveCharacters Q := by
    simp only [primitiveCharacters, Finset.mem_filter, Finset.mem_univ, true_and]
    change (1 : DirichletCharacter ℂ 1).IsPrimitive
    exact DirichletCharacter.isPrimitive_one_level_one
  have hval : charValue χ₀ n = 1 := by
    change (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1
    letI : Subsingleton (ZMod 1) := (ZMod.subsingleton_iff).2 rfl
    rw [show (n : ZMod 1) = 1 from Subsingleton.elim _ _]
    simp
  have hterm (χ : CharacterIndex Q) :
      0 ≤ (star (charValue χ n) * charValue χ n).re := by
    have heq :
        (star (charValue χ n) * charValue χ n).re = ‖charValue χ n‖ ^ 2 := by
      simpa only [Complex.star_def, ← Complex.ofReal_pow, Complex.ofReal_re] using
        congrArg Complex.re (Complex.conj_mul' (charValue χ n))
    rw [heq]
    exact sq_nonneg _
  have hsingle :
      (star (charValue χ₀ n) * charValue χ₀ n).re ≤
        ∑ χ ∈ primitiveCharacters Q, (star (charValue χ n) * charValue χ n).re :=
    Finset.single_le_sum (fun χ hχ => hterm χ) hmem
  calc
    1 = (star (charValue χ₀ n) * charValue χ₀ n).re := by simp [hval]
    _ ≤ ∑ χ ∈ primitiveCharacters Q, (star (charValue χ n) * charValue χ n).re := hsingle
    _ = (∑ χ ∈ primitiveCharacters Q,
          star (charValue χ n) * charValue χ n).re := by simp

lemma selectedKernel_diag_norm_ge_inverse {G : Blueprint.Graph.PrimeGroups}
    {J ell m : ℕ} (ν : Pattern G J ell m) (block : G.BigGroup → Bool)
    (side : Bool) (Q : ℕ) (h ξ : ℝ) (d : ℕ) (hQ : 1 ≤ Q) (hξ : 0 < ξ)
    (hret : ξ ≤ selectedCellMass ν block side h (cell h d)) :
    (selectedCellMass ν block side h (cell h d))⁻¹ ≤
      ‖selectedKernel ν block side Q h ξ d d‖ := by
  let v := selectedCellMass ν block side h (cell h d)
  have hpos : 0 < v := hξ.trans_le hret
  have hs : 1 ≤ (∑ χ ∈ primitiveCharacters Q,
      star (charValue χ d) * charValue χ d).re := diagonalCharacterSum_re_ge_one hQ d
  have hnorm : 1 ≤ ‖∑ χ ∈ primitiveCharacters Q,
      star (charValue χ d) * charValue χ d‖ := hs.trans (Complex.re_le_norm _)
  have hK : selectedKernel ν block side Q h ξ d d =
      (v : ℂ)⁻¹ * ∑ χ ∈ primitiveCharacters Q,
        star (charValue χ d) * charValue χ d := by
    simp [selectedKernel, v, hret]
  change v⁻¹ ≤ ‖selectedKernel ν block side Q h ξ d d‖
  calc
    v⁻¹ = v⁻¹ * 1 := by ring
    _ ≤ v⁻¹ * ‖∑ χ ∈ primitiveCharacters Q,
        star (charValue χ d) * charValue χ d‖ :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpos.le)
    _ = ‖selectedKernel ν block side Q h ξ d d‖ := by
      rw [hK, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]

theorem comparisonCellCostTask_proof : P5Core.ComparisonCellCostTask := by
  intro G J ell m Q ν block h ξ hQ hξ hc a₀ u
  by_cases hA : ξ ≤ selectedCellMass ν block false h
      (cell h (selectedProduct ν block false u))
  · by_cases hB : ξ ≤ selectedCellMass ν block true h
        (cell h (selectedProduct ν block true u))
    · have hcoeff := hc (extendAux a₀ u) (extendAux a₀ u) u
      rw [selectedEndpoint_extendAux ν block false a₀ u,
        selectedEndpoint_extendAux ν block true a₀ u] at hcoeff
      have hposA : 0 < selectedCellMass ν block false h
          (cell h (selectedProduct ν block false u)) := hξ.trans_le hA
      have hposB : 0 < selectedCellMass ν block true h
          (cell h (selectedProduct ν block true u)) := hξ.trans_le hB
      have hIA_norm :
          ‖P5Core.comparisonCellInverse ν block false h ξ
              (cell h (selectedProduct ν block false u))‖ =
            (selectedCellMass ν block false h
              (cell h (selectedProduct ν block false u)))⁻¹ := by
        rw [show P5Core.comparisonCellInverse ν block false h ξ
              (cell h (selectedProduct ν block false u)) =
              (selectedCellMass ν block false h
                (cell h (selectedProduct ν block false u)) : ℂ)⁻¹ by
            simp [P5Core.comparisonCellInverse, hA],
          norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hposA]
      have hIB_norm :
          ‖P5Core.comparisonCellInverse ν block true h ξ
              (cell h (selectedProduct ν block true u))‖ =
            (selectedCellMass ν block true h
              (cell h (selectedProduct ν block true u)))⁻¹ := by
        rw [show P5Core.comparisonCellInverse ν block true h ξ
              (cell h (selectedProduct ν block true u)) =
              (selectedCellMass ν block true h
                (cell h (selectedProduct ν block true u)) : ℂ)⁻¹ by
            simp [P5Core.comparisonCellInverse, hB],
          norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hposB]
      have hKA := selectedKernel_diag_norm_ge_inverse ν block false Q h ξ
        (selectedProduct ν block false u) hQ hξ hA
      have hKB := selectedKernel_diag_norm_ge_inverse ν block true Q h ξ
        (selectedProduct ν block true u) hQ hξ hB
      have hIA :
          ‖P5Core.comparisonCellInverse ν block false h ξ
              (cell h (selectedProduct ν block false u))‖ ≤
            ‖selectedKernel ν block false Q h ξ
              (selectedProduct ν block false u) (selectedProduct ν block false u)‖ := by
        rw [hIA_norm]
        exact hKA
      have hIB :
          ‖P5Core.comparisonCellInverse ν block true h ξ
              (cell h (selectedProduct ν block true u))‖ ≤
            ‖selectedKernel ν block true Q h ξ
              (selectedProduct ν block true u) (selectedProduct ν block true u)‖ := by
        rw [hIB_norm]
        exact hKB
      calc
        _ = ‖P5Core.comparisonCellInverse ν block false h ξ
                (cell h (selectedProduct ν block false u))‖ *
              ‖P5Core.comparisonCellInverse ν block true h ξ
                (cell h (selectedProduct ν block true u))‖ := norm_mul _ _
        _ ≤ ‖selectedKernel ν block false Q h ξ
                (selectedProduct ν block false u) (selectedProduct ν block false u)‖ *
              ‖selectedKernel ν block true Q h ξ
                (selectedProduct ν block true u) (selectedProduct ν block true u)‖ :=
          mul_le_mul hIA hIB (norm_nonneg _) (norm_nonneg _)
        _ = ‖P5Core.comparisonSign ν *
              selectedKernel ν block false Q h ξ
                (selectedProduct ν block false u) (selectedProduct ν block false u) *
              selectedKernel ν block true Q h ξ
                (selectedProduct ν block true u) (selectedProduct ν block true u)‖ := by
          rw [norm_mul, norm_mul, P5Core.comparisonSign_norm]
          ring
        _ = ‖ν.coefficient (extendAux a₀ u) (extendAux a₀ u) u‖ := by
          rw [← hcoeff]
        _ ≤ P5Core.patternCost ν :=
          P5Core.coefficient_norm_le_patternCost ν _ _ _
    · have hzero : P5Core.comparisonCellInverse ν block true h ξ
          (cell h (selectedProduct ν block true u)) = 0 := by
        simp [P5Core.comparisonCellInverse, hB]
      rw [hzero]
      simp only [mul_zero, norm_zero]
      exact P5Core.patternCost_nonneg ν
  · have hzero : P5Core.comparisonCellInverse ν block false h ξ
        (cell h (selectedProduct ν block false u)) = 0 := by
      simp [P5Core.comparisonCellInverse, hA]
    rw [hzero]
    simp only [zero_mul, norm_zero]
    exact P5Core.patternCost_nonneg ν

end Erdos821.P5Cell

end
end

-- Source module Erdos821.P5.ComparisonCellCostAdapter
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The accepted diagonal cost theorem applies to the actual occupied cell,
using an assembled free/shared auxiliary draw. -/
theorem comparison_cell_inverse_product_le_patternCost
    {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (hQ : 1 ≤ Q) (hξ : 0 < ξ) (hc : HasComparisonCoefficient ν block Q h ξ)
    (a₀ : G.BigLabels (J + ell)) (z : SharedDraw ν)
    (j : ℤ × ℤ) (hj : j ∈ comparisonCells ν block h) :
    ‖comparisonCellInverse ν block false h ξ j.1 *
      comparisonCellInverse ν block true h ξ j.2‖ ≤ patternCost ν := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
  have hd := P5Cell.comparisonCellCostTask_proof G J ell m Q ν block h ξ hQ hξ hc a₀
    (fun g => assembleAux ν u z g.val)
  simp_rw [selectedProduct_assembleAux ν block] at hd
  exact hd

theorem comparison_cell_signed_cost_le_patternCost
    {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (hQ : 1 ≤ Q) (hξ : 0 < ξ) (hc : HasComparisonCoefficient ν block Q h ξ)
    (a₀ : G.BigLabels (J + ell)) (z : SharedDraw ν)
    (j : ℤ × ℤ) (hj : j ∈ comparisonCells ν block h) :
    ‖comparisonSign ν * comparisonCellInverse ν block false h ξ j.1 *
      comparisonCellInverse ν block true h ξ j.2‖ ≤ patternCost ν := by
  rw [mul_assoc, norm_mul, comparisonSign_norm, one_mul]
  exact comparison_cell_inverse_product_le_patternCost ν block Q h ξ hQ hξ hc a₀ z j hj

/-- Cell and character costs sum linearly through the actual pattern cost,
without a bound on the residual family's number of patterns. -/
theorem comparison_cell_character_sum_norm_le
    {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
    (hQ : 1 ≤ Q) (hξ : 0 < ξ) (hc : HasComparisonCoefficient ν block Q h ξ)
    (a₀ : G.BigLabels (J + ell)) (z : SharedDraw ν)
    (f : (ℤ × ℤ) → CharacterIndex Q → CharacterIndex Q → ℂ) :
    ‖∑ j ∈ comparisonCells ν block h, ∑ χA ∈ primitiveCharacters Q,
      ∑ χB ∈ primitiveCharacters Q,
        (comparisonSign ν * comparisonCellInverse ν block false h ξ j.1 *
          comparisonCellInverse ν block true h ξ j.2) * f j χA χB‖ ≤
    patternCost ν * ∑ j ∈ comparisonCells ν block h, ∑ χA ∈ primitiveCharacters Q,
      ∑ χB ∈ primitiveCharacters Q, ‖f j χA χB‖ := by
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro χA hχA
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro χB hχB
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (comparison_cell_signed_cost_le_patternCost ν block Q h ξ hQ hξ hc a₀ z j hj) (norm_nonneg _)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonSummationCosts
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- Positive harmonic mass supplies a label in every group. Full ideal
labels may repeat, so there is no condition on the number of slots. -/
theorem admissible_full_big_labels (P : Geometry) (G : PrimeGroups) (x : ℝ)
    (R : ℕ) (hG : Admissible P x G) : Nonempty (G.graph.BigLabels R) := by
  have hne (g : Fin G.size) : (G.primes g).Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    have hm := P.positive.2.2.1.trans_le (hG.2.2.1 g).1
    have hzMass : mass G g = 0 := by simp [mass, hz]
    rw [hzMass] at hm
    exact lt_irrefl 0 hm
  choose p hp using hne
  exact ⟨fun g i => ⟨p g.val, hp g.val⟩⟩

theorem comparison_character_count_le_log_power (x qexp : ℝ) (hL : 0 < L x) :
    ((primitiveCharacters ⌊L x ^ qexp⌋₊).card : ℝ) ^ 2 ≤ L x ^ (4 * qexp) := by
  have hc : ((primitiveCharacters ⌊L x ^ qexp⌋₊).card : ℝ) ≤ (⌊L x ^ qexp⌋₊ : ℝ) ^ 2 := by
    exact_mod_cast P4Char.count_part ⌊L x ^ qexp⌋₊
  have hf : (⌊L x ^ qexp⌋₊ : ℝ) ≤ L x ^ qexp := Nat.floor_le (Real.rpow_nonneg hL.le _)
  have hf0 : (0 : ℝ) ≤ (⌊L x ^ qexp⌋₊ : ℝ) := Nat.cast_nonneg _
  have hp0 := Real.rpow_nonneg hL.le qexp
  have hc' : ((primitiveCharacters ⌊L x ^ qexp⌋₊).card : ℝ) ≤ (L x ^ qexp) ^ 2 :=
    hc.trans (by nlinarith)
  have hn : (0 : ℝ) ≤ (primitiveCharacters ⌊L x ^ qexp⌋₊).card := Nat.cast_nonneg _
  calc
    _ ≤ ((L x ^ qexp) ^ 2) ^ 2 := by nlinarith [sq_nonneg (L x ^ qexp)]
    _ = _ := by
      simp only [pow_two]
      simp_rw [← Real.rpow_add hL]
      congr 1
      ring

/-- The complete cell/character count has a fixed logarithmic cost,
uniformly over all lift depths and actual occupied comparison cells. -/
theorem eventual_comparison_summation_count (P : Geometry) (m : ℕ) (qexp hexp : ℝ)
    (hh : 0 < hexp) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (J ell : ℕ) (ν : Pattern G.graph J ell m)
        (block : G.graph.BigGroup → Bool), Admissible P x G →
        ((comparisonCells ν block (L x ^ (-hexp))).card : ℝ) *
          ((primitiveCharacters ⌊L x ^ qexp⌋₊).card : ℝ) ^ 2 ≤
            L x ^ (2 * (P.d + hexp + 1) + 4 * qexp) := by
  filter_upwards [eventual_comparisonCells_count P m hexp hh,
    Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with x hc hL
  change 0 < L x at hL
  intro G J ell ν block hG
  calc
    _ ≤ L x ^ (2 * (P.d + hexp + 1)) * L x ^ (4 * qexp) :=
      mul_le_mul (hc G J ell ν block hG) (comparison_character_count_le_log_power x qexp hL)
        (sq_nonneg _) (Real.rpow_nonneg hL.le _)
    _ = _ := (Real.rpow_add hL _ _).symm

/-- The retained inverse-cell weights are charged to the actual pattern
cost before the bounded cell/character correlations are summed. -/
theorem comparison_cell_character_sum_norm_le_constant
    {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool) (Q : ℕ) (h ξ K : ℝ)
    (hQ : 1 ≤ Q) (hξ : 0 < ξ) (hc : HasComparisonCoefficient ν block Q h ξ)
    (a₀ : G.BigLabels (J + ell)) (z : SharedDraw ν)
    (f : (ℤ × ℤ) → CharacterIndex Q → CharacterIndex Q → ℂ)
    (hf : ∀ j ∈ comparisonCells ν block h, ∀ χA ∈ primitiveCharacters Q,
      ∀ χB ∈ primitiveCharacters Q, ‖f j χA χB‖ ≤ K) :
    ‖∑ j ∈ comparisonCells ν block h, ∑ χA ∈ primitiveCharacters Q,
      ∑ χB ∈ primitiveCharacters Q,
        (comparisonSign ν * comparisonCellInverse ν block false h ξ j.1 *
          comparisonCellInverse ν block true h ξ j.2) * f j χA χB‖ ≤
      patternCost ν * ((comparisonCells ν block h).card : ℝ) *
        ((primitiveCharacters Q).card : ℝ) ^ 2 * K := by
  apply (comparison_cell_character_sum_norm_le ν block Q h ξ hQ hξ hc a₀ z f).trans
  calc
    _ ≤ patternCost ν * ∑ j ∈ comparisonCells ν block h,
        ∑ χA ∈ primitiveCharacters Q, ∑ χB ∈ primitiveCharacters Q, K := by
      apply mul_le_mul_of_nonneg_left _ (patternCost_nonneg ν)
      exact Finset.sum_le_sum (fun j hj => Finset.sum_le_sum
        (fun χA hχA => Finset.sum_le_sum (fun χB hχB => hf j hj χA hχA χB hχB)))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonPatternCancellation
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- Each actual comparison pattern has arbitrary-log cancellation paid
linearly by its coefficient supremum. The finite cell and character
counts are absorbed before discrepancy and the lift depth are chosen. -/
theorem eventual_comparison_pattern_cancellation
    (hsep : Blueprint.FourierSeparation) (hfourier : FourierArcTask)
    (hadapter : ComparisonMinorArcAdapterTask) (henergy : MarkedEndpointEnergyTask)
    (hsquare : SmoothEndpointSquareTask)
    (P : Geometry) (m : ℕ) (D C τ η lo hi qexp hexp ξexp : ℝ) (bounds : ℕ → ℝ)
    (hD : 0 < D) (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi)
    (hq : 0 < qexp) (hh : 0 < hexp) (hb : ∀ j, 0 ≤ bounds j) :
    ∃ Bdisc K : ℝ, 0 < Bdisc ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (J : ℕ) (B : Family P.graph G.graph J m)
          (v : Fin B.count) (block : G.graph.BigGroup → Bool) (z : SharedDraw (B.pattern v))
          (E H : Endpoint) (Z a₁ a₂ : ℝ) (Ψ : ℝ → ℂ) (k : ℤ),
          Admissible P x G →
          (∀ side : Bool, ∃ g : G.graph.BigGroup,
            block g = side ∧ ((B.pattern v).changed g.val).Nonempty) →
          HasComparisonCoefficient (B.pattern v) block ⌊L x ^ qexp⌋₊
            (L x ^ (-hexp)) (L x ^ (-ξexp)) →
          EndpointBound x C τ η E → EndpointBound x C τ η H →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
          x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C → |a₁| ≤ L x ^ C →
          CutoffBound x C lo hi Ψ bounds → discrepancy x Bdisc E.alpha →
          ‖residualStrippedLift B v x Z a₁ a₂ E H Ψ k z
            (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))‖ ≤
            (K * L x ^ (-D)) * patternCost (B.pattern v) := by
  let Csum := 2 * (P.d + hexp + 1) + 4 * qexp
  have hCsum : 0 < Csum := by
    have hd : 0 < P.d := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
    dsimp only [Csum]
    positivity
  obtain ⟨Bdisc, K, hBdisc, hK, hcell⟩ := eventual_comparison_cell_cancellation
    hsep hfourier hadapter henergy hsquare P m (D + Csum) C τ η lo hi hexp bounds
    (by positivity) hC hlo hhi hh hb
  refine ⟨Bdisc, K, hBdisc, hK, ?_⟩
  filter_upwards [hcell, eventual_comparison_summation_count P m qexp hexp hh,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hcell hcount hL
  change 1 ≤ L x at hL
  have hLp : 0 < L x := by linarith
  have hQ : 1 ≤ ⌊L x ^ qexp⌋₊ := Nat.le_floor
    (by simpa using Real.one_le_rpow hL hq.le)
  have hξ : 0 < L x ^ (-ξexp) := Real.rpow_pos_of_pos hLp _
  intro G J B v block z E H Z a₁ a₂ Ψ k hG hne hc hE hH hk hkb hZlo hZhi ha hΨ hdisc
  let Q := ⌊L x ^ qexp⌋₊
  let f : (ℤ × ℤ) → CharacterIndex Q → CharacterIndex Q → ℂ :=
    fun j χA χB => comparisonCellCorrelation (B.pattern v) block (L x ^ (-hexp))
    j χA χB x Z a₁ a₂ E H Ψ k
    (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))
  let a₀ : G.graph.BigLabels (J + P.ell) := Classical.choice
    (admissible_full_big_labels P G x (J + P.ell) hG)
  rw [residualStrippedLift_comparison_cell_expansion B v block Q (L x ^ (-hexp))
    (L x ^ (-ξexp)) hc x Z a₁ a₂ E H Ψ k z]
  have hsum := comparison_cell_character_sum_norm_le_constant (B.pattern v) block Q
    (L x ^ (-hexp)) (L x ^ (-ξexp)) (K * L x ^ (-(D + Csum))) hQ hξ hc a₀ z f
    (fun j hj χA hχA χB hχB => hcell G J Q (B.pattern v) block j χA χB z
      E H Z a₁ a₂ Ψ k hG hne hj hE hH hk hkb hZlo hZhi ha hΨ hdisc)
  apply hsum.trans
  have hcN := hcount G J P.ell (B.pattern v) block hG
  calc
    _ = patternCost (B.pattern v) *
        (((comparisonCells (B.pattern v) block (L x ^ (-hexp))).card : ℝ) *
          ((primitiveCharacters Q).card : ℝ) ^ 2) *
        (K * L x ^ (-(D + Csum))) := by ring
    _ ≤ patternCost (B.pattern v) * L x ^ Csum *
        (K * L x ^ (-(D + Csum))) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcN (patternCost_nonneg _)) (by positivity)
    _ = _ := by
      calc
        _ = (K * patternCost (B.pattern v)) *
            (L x ^ Csum * L x ^ (-(D + Csum))) := by ring
        _ = _ := by rw [← Real.rpow_add hLp, show Csum + -(D + Csum) = -D by ring]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.RawCorrelation
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem freeDrawProduct_eq_one_of_empty {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (hν : ∀ g, ν.changed g = ∅)
    (u : FreeDraw ν) : freeDrawProduct ν u = 1 := by
  unfold freeDrawProduct
  apply Finset.prod_eq_one
  intro i hi
  have hmem := i.2.property
  have hf : False := by simpa [hν i.1] using hmem
  exact False.elim hf

theorem raw_pattern_t {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Blueprint.Graph.Pattern G J ell m) (hν : ∀ g, ν.changed g = ∅) :
    ν.t = fun _ => ell := by
  funext g
  simp [Blueprint.Graph.Pattern.t, hν g]

theorem raw_residual_coefficient {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (raw : Fin B.count)
    (hc : ∀ a b u, (B.pattern raw).coefficient a b u = 1)
    (z₀ : SharedDraw (B.pattern raw)) (u : FreeDraw (B.pattern raw)) :
    residualUnsharedCoefficient B raw z₀ u = fun _ _ => 1 := by
  funext r s
  exact hc _ _ _

theorem raw_stripped_marked_row {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (raw : Fin B.count)
    (he : ∀ g, (B.pattern raw).changed g = ∅)
    (hc : ∀ a b u, (B.pattern raw).coefficient a b u = 1)
    (z₀ : SharedDraw (B.pattern raw)) (u : FreeDraw (B.pattern raw)) (n n' : ℕ) :
    strippedMarkedRow (B.pattern raw) n n' (residualUnsharedCoefficient B raw z₀ u) =
      ((markWeight G P.q (fun _ => P.ell) n * markWeight G P.q (fun _ => P.ell) n' : ℝ) : ℂ) := by
  rw [raw_residual_coefficient B raw hc z₀ u]
  unfold strippedMarkedRow
  simpa only [raw_pattern_t (B.pattern raw) he, mul_one] using
    unshared_marked_constant_row P (B.pattern raw) n n' (1 : ℂ)

/-- Exact identification of the raw stripped pattern with the frozen
shiftCorrelation, retaining its real interval endpoints and signed shift. -/
theorem raw_stripped_lift_eq_shiftCorrelation {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (raw : Fin B.count)
    (he : ∀ g, (B.pattern raw).changed g = ∅)
    (hc : ∀ a b u, (B.pattern raw).coefficient a b u = 1)
    (hV : ∀ g, G.graph.V g ≠ 0) (z₀ : SharedDraw (B.pattern raw))
    (x Z a₁ a₂ lo hi : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hX : 1 ≤ lo * Z) (hk : |(k : ℝ)| ≤ lo * Z / 2) :
    residualStrippedLift B raw x Z a₁ a₂ E H Ψ k z₀
      (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern raw) u)) =
      shiftCorrelation P G x Z a₁ a₂ k E H Ψ lo hi := by
  unfold residualStrippedLift
  simp_rw [freeDrawProduct_eq_one_of_empty (B.pattern raw) he,
    raw_stripped_marked_row B raw he hc z₀,
    Nat.cast_one, mul_one]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, freeDrawLaw_sum (B.pattern raw) hV,
    Complex.ofReal_one, one_mul]
  unfold shiftCorrelation
  simp only [cutoffRoots, Nat.cast_one, mul_one]
  apply Finset.sum_congr rfl
  intro n hn
  have hncut : n ∈ cutoffRoots lo hi Z 1 := by
    simpa only [cutoffRoots, Nat.cast_one, mul_one] using hn
  have hX' : 1 ≤ lo * Z * (1 : ℕ) := by simpa using hX
  obtain ⟨hn1, hnlo, hnhi, hn'pos, hn'hi⟩ :=
    cutoffRoots_ranges lo hi Z 1 k hlo hhi hZ (by norm_num) hX' hk n hncut
  simp only [Nat.cast_one, mul_one] at hn'pos
  have hnpos : 0 < n := by omega
  rw [if_pos ⟨hnpos, hn'pos⟩]
  have hshift : (((n : ℤ) + k).toNat : ℝ) = (n : ℝ) + (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn'pos.le
  simp only [strippedLiftScalar, harmonicCutoff, Nat.cast_one, mul_one, div_one,
    Int.cast_natCast, Int.cast_add, hshift, Complex.ofReal_mul]
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.RawReduction
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- All signed comparison patterns, with their actual unshared marked
coefficients, after excluding the raw pattern from the family. -/
def strippedComparisonSum {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (raw : Fin B.count)
    (x Z a₁ a₂ lo hi : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (z₀ : (v : Fin B.count) → SharedDraw (B.pattern v)) : ℂ :=
  ∑ v ∈ (Finset.univ : Finset (Fin B.count)).erase raw,
    residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
      (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))

theorem stripped_family_eq_raw_add_comparison {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (raw : Fin B.count)
    (x Z a₁ a₂ lo hi : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ)
    (z₀ : (v : Fin B.count) → SharedDraw (B.pattern v)) :
    (∑ v : Fin B.count, residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
      (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))) =
      residualStrippedLift B raw x Z a₁ a₂ E H Ψ k (z₀ raw)
        (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern raw) u)) +
      strippedComparisonSum B raw x Z a₁ a₂ lo hi E H Ψ k z₀ := by
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ raw)).symm

/-- Cancellation of the full lift and the signed comparison sum suffices
for the raw correlation; the exact family stripping error is paid once. -/
theorem raw_correlation_le_of_stripping {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (raw : Fin B.count)
    (he : ∀ g, (B.pattern raw).changed g = ∅)
    (hc : ∀ a b u, (B.pattern raw).coefficient a b u = 1)
    (hV : ∀ g, G.graph.V g ≠ 0)
    (x Y Z a₁ a₂ lo hi : ℝ) (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ ε : ℝ)
    (z₀ unused : (v : Fin B.count) → SharedDraw (B.pattern v))
    (hlo : 0 < lo) (hhi : lo < hi) (hZ : 0 < Z)
    (hX : 1 ≤ lo * Z) (hk : |(k : ℝ)| ≤ lo * Z / 2)
    (herr : ‖fullResidualLift B x Y Z a₁ a₂ E H Ψ k ζ unused -
      ∑ v : Fin B.count, residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
        (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))‖ ≤ ε) :
    ‖shiftCorrelation P G x Z a₁ a₂ k E H Ψ lo hi‖ ≤
      ‖fullResidualLift B x Y Z a₁ a₂ E H Ψ k ζ unused‖ +
      ‖strippedComparisonSum B raw x Z a₁ a₂ lo hi E H Ψ k z₀‖ + ε := by
  let F := fullResidualLift B x Y Z a₁ a₂ E H Ψ k ζ unused
  let S := ∑ v : Fin B.count, residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
    (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))
  let C := strippedComparisonSum B raw x Z a₁ a₂ lo hi E H Ψ k z₀
  have hsum : S = shiftCorrelation P G x Z a₁ a₂ k E H Ψ lo hi + C := by
    dsimp only [S, C]
    rw [stripped_family_eq_raw_add_comparison B raw x Z a₁ a₂ lo hi E H Ψ k z₀,
      raw_stripped_lift_eq_shiftCorrelation B raw he hc hV (z₀ raw)
        x Z a₁ a₂ lo hi E H Ψ k hlo hhi hZ hX hk]
  have hid : shiftCorrelation P G x Z a₁ a₂ k E H Ψ lo hi = F - C - (F - S) := by
    rw [hsum]
    ring
  change ‖_‖ ≤ ‖F‖ + ‖C‖ + ε
  rw [hid]
  exact (norm_sub_le (F - C) (F - S)).trans (add_le_add (norm_sub_le F C) herr)

/-- Uniform reduction of the frozen correlation to the full physical
residual lift and its signed stripped comparisons, with arbitrary log saving.
The raw pattern is extracted from the actual Family.Residual witness. -/
theorem eventual_shiftCorrelation_reduction (P : Geometry) (J m : ℕ)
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
        ∃ raw : Fin B.count,
          (∀ g, (B.pattern raw).changed g = ∅) ∧
          (∀ a b u, (B.pattern raw).coefficient a b u = 1) ∧
          ‖shiftCorrelation P G x Z a₁ a₂ k E H Ψ lo hi‖ ≤
            ‖fullResidualLift B x (x ^ (2 : ℕ)) Z a₁ a₂ E H Ψ k ζ unused‖ +
            ‖strippedComparisonSum B raw x Z a₁ a₂ lo hi E H Ψ k z₀‖ + L x ^ (-A) := by
  filter_upwards [full_residual_stripping_negligible P J m A C C₁ τ η lo hi bounds hC hlo hhi,
    eventual_cutoff_draw_ranges P J P.ell m C lo hi hC hlo hhi] with x hstrip hrange
  intro G Q h ξ B Z a₁ a₂ E H Ψ k ζ z₀ unused hG hB hE hH hmass hk hZlo hZhi hΨ hζ
  obtain ⟨raw, block, he, hc, hcomparisons⟩ := hB
  let u₀ : FreeDraw (B.pattern raw) := fun i => False.elim (by
    have hf : False := by simpa [he i.1] using i.2.property
    exact hf)
  have hprod : freeDrawProduct (B.pattern raw) u₀ = 1 :=
    freeDrawProduct_eq_one_of_empty (B.pattern raw) he u₀
  obtain ⟨hZpos, hX1, hkhalf, hDCx, hYx, hshared⟩ :=
    hrange G (B.pattern raw) u₀ Z k hG hk hZlo hZhi
  simp only [hprod, Nat.cast_one, mul_one] at hX1
  have hV (g : Fin G.size) : G.graph.V g ≠ 0 := by
    rw [graph_mass]
    exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).ne'
  refine ⟨raw, he, hc, ?_⟩
  apply raw_correlation_le_of_stripping B raw he hc hV x (x ^ (2 : ℕ)) Z a₁ a₂ lo hi E H Ψ
    k ζ (L x ^ (-A)) z₀ unused hlo hhi hZpos hX1 hkhalf
  exact hstrip G Q h ξ B Z a₁ a₂ E H Ψ k ζ z₀ unused hG ⟨raw, block, he, hc, hcomparisons⟩
    hE hH hmass hk hZlo hZhi hΨ hζ

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparisonFamilyCancellation
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The actual signed comparison sum has arbitrary-log cancellation,
using only the residual family's linear pattern mass. The raw pattern
and comparison block are selected before any endpoint or cutoff. -/
theorem eventual_comparison_family_cancellation
    (hsep : Blueprint.FourierSeparation) (hfourier : FourierArcTask)
    (hadapter : ComparisonMinorArcAdapterTask) (henergy : MarkedEndpointEnergyTask)
    (hsquare : SmoothEndpointSquareTask)
    (P : Geometry) (m : ℕ) (D C C₁ τ η lo hi qexp hexp ξexp : ℝ) (bounds : ℕ → ℝ)
    (hD : 0 < D) (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi)
    (hq : 0 < qexp) (hh : 0 < hexp) (hb : ∀ j, 0 ≤ bounds j) :
    ∃ Bdisc K : ℝ, 0 < Bdisc ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (J : ℕ) (B : Family P.graph G.graph J m),
          Admissible P x G →
          B.Residual ⌊L x ^ qexp⌋₊ (L x ^ (-hexp)) (L x ^ (-ξexp)) →
          (B.model 1 0).patternMass ≤ L x ^ C₁ →
          ∃ raw : Fin B.count,
            (∀ g, (B.pattern raw).changed g = ∅) ∧
            (∀ a b u, (B.pattern raw).coefficient a b u = 1) ∧
            ∀ (E H : Endpoint) (Z a₁ a₂ : ℝ) (Ψ : ℝ → ℂ) (k : ℤ)
              (z₀ : (v : Fin B.count) → SharedDraw (B.pattern v)),
              EndpointBound x C τ η E → EndpointBound x C τ η H →
              k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
              x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C → |a₁| ≤ L x ^ C →
              CutoffBound x C lo hi Ψ bounds → discrepancy x Bdisc E.alpha →
              ‖strippedComparisonSum B raw x Z a₁ a₂ lo hi E H Ψ k z₀‖ ≤ K * L x ^ (-D) := by
  let Ds := D + |C₁| + 1
  obtain ⟨Bdisc, K, hBdisc, hK, hpattern⟩ := eventual_comparison_pattern_cancellation
    hsep hfourier hadapter henergy hsquare P m Ds C τ η lo hi qexp hexp ξexp bounds
    (by dsimp only [Ds]; positivity) hC hlo hhi hq hh hb
  refine ⟨Bdisc, K, hBdisc, hK, ?_⟩
  filter_upwards [hpattern, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hpattern hL
  change 1 ≤ L x at hL
  have hLp : 0 < L x := by linarith
  intro G J B hG hB hmass
  obtain ⟨raw, block, he, hc, hv⟩ := residual_comparison_coefficients B hB
  refine ⟨raw, he, hc, ?_⟩
  intro E H Z a₁ a₂ Ψ k z₀ hE hH hk hkb hZlo hZhi ha hΨ hdisc
  have hcoef : 0 ≤ K * L x ^ (-Ds) := by positivity
  have hterm (v : Fin B.count) (hvraw : v ≠ raw) :
      ‖residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
        (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))‖ ≤
          (K * L x ^ (-Ds)) * patternCost (B.pattern v) :=
    hpattern G J B v block (z₀ v) E H Z a₁ a₂ Ψ k hG (hv v hvraw).2.1 (hv v hvraw).2.2
      hE hH hk hkb hZlo hZhi ha hΨ hdisc
  unfold strippedComparisonSum
  calc
    _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin B.count)).erase raw,
        ‖residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
          (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin B.count)).erase raw,
        (K * L x ^ (-Ds)) * patternCost (B.pattern v) :=
      Finset.sum_le_sum (fun v hv => hterm v (Finset.mem_erase.mp hv).1)
    _ = (K * L x ^ (-Ds)) * ∑ v ∈ (Finset.univ : Finset (Fin B.count)).erase raw,
        patternCost (B.pattern v) := by rw [Finset.mul_sum]
    _ ≤ (K * L x ^ (-Ds)) * ∑ v : Fin B.count, patternCost (B.pattern v) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset raw _)
          (fun v hv hnot => patternCost_nonneg _)) hcoef
    _ = (K * L x ^ (-Ds)) * (B.model 1 0).patternMass := by
      rw [sum_patternCost_eq_patternMass B 1 0]
    _ ≤ (K * L x ^ (-Ds)) * L x ^ C₁ := mul_le_mul_of_nonneg_left hmass hcoef
    _ = K * L x ^ (-Ds + C₁) := by rw [mul_assoc, ← Real.rpow_add hLp]
    _ ≤ K * L x ^ (-D) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by dsimp only [Ds]; linarith [le_abs_self C₁])) hK.le

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FullLiftCancellation
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The raw-plus-comparison physical lift has arbitrary logarithmic
saving for one actual residual family. The family precedes endpoints,
cutoffs, shifts and all their frequencies. -/
theorem residual_family_full_lift_bound (hsep : Blueprint.FourierSeparation)
    (ht : Blueprint.TransferenceInputs) (hid : IdealConstruction)
    (P : Geometry) (D C τ η lo hi : ℝ) (bounds : ℕ → ℝ)
    (hD : 0 < D) (hC : 0 < C) (hτ : 0 < τ) (hτhi : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo < hi) (hbounds : ∀ j, 0 ≤ bounds j) :
    ∃ m J₀ : ℕ, ∃ C₁ qexp hexp ξexp : ℝ,
      0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ J : ℕ, J₀ ≤ J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups), Admissible P x G → ∃ B : Family P.graph G.graph J m,
          B.Residual ⌊L x ^ qexp⌋₊ (L x ^ (-hexp)) (L x ^ (-ξexp)) ∧
          (B.model 1 0).patternMass ≤ L x ^ C₁ ∧
          ∀ (E H : Endpoint) (k : ℤ) (Z a₁ a₂ ζ : ℝ) (Ψ : ℝ → ℂ)
            (unused : (v : Fin B.count) → SharedDraw (B.pattern v)),
            EndpointBound x C τ η E → EndpointBound x C τ η H →
            k ≠ 0 → |(k : ℝ)| ≤ L x ^ C → 0 < Z →
            |a₁| ≤ L x ^ C → |a₂| ≤ L x ^ C → ζ = -a₁ - a₂ →
            CutoffBound x C lo hi Ψ bounds →
            ‖fullResidualLift B x (x ^ (2 : ℕ)) Z a₁ a₂ E H Ψ k ζ unused‖ ≤ K * L x ^ (-D) := by
  obtain ⟨Cf, Kcost, hCf, hKcost, hcutoff⟩ :=
    mellinCutoffTask_proof hsep C lo hi bounds hC hlo hhi hbounds
  have hmainD : 0 < D + Kcost + 1 := by linarith
  obtain ⟨m, J₀, C₁, qexp, hexp, ξexp, hq, hh, hξ, hfamily⟩ :=
    residual_family_main_dyadic_bound ht.pairing hid P C τ η Cf (D + Kcost + 1)
      hC hτ hτhi hmainD
  obtain ⟨c, hc⟩ := eventual_dyadic_mellin_absolute_bound ht.absolute P C τ η hτ
  obtain ⟨Cabs, habs⟩ := hc m C₁
  let Rcost : ℝ := Cabs + 2 * c
  have htailD : 0 < D + |Rcost| + 1 := by positivity
  obtain ⟨KA, hKA, hfourier⟩ := hcutoff (D + |Rcost| + 1) htailD
  let Cdyad : ℝ := 2 / Real.log 2 + 1
  have hCdyad : 0 < Cdyad := by dsimp [Cdyad]; positivity
  refine ⟨m, J₀, C₁, qexp, hexp, ξexp, hq, hh, hξ, ?_⟩
  intro J hJ
  obtain ⟨Kmain, hKmain, hmain⟩ := hfamily J hJ
  refine ⟨Cdyad * (Kmain + KA), mul_pos hCdyad (add_pos hKmain hKA), ?_⟩
  filter_upwards [hmain, habs J, hfourier, eventual_retainedSourceDyads_bounds P J C τ hτ,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hmain habs hfourier hdyad hL
  change 1 ≤ L x at hL
  intro G hG
  obtain ⟨B, hres, hmass, hmain⟩ := hmain G hG
  refine ⟨B, hres, hmass, ?_⟩
  intro E H k Z a₁ a₂ ζ Ψ unused hE hH hk hkbound hZ ha₁ ha₂ hζ hΨ
  obtain ⟨α, hα, hαmass, hrep, hαtail⟩ := hfourier Ψ hΨ
  let S : Set (Fin 1 → ℝ) := {ξ | ‖ξ‖ ≤ L x ^ Cf}
  have hS : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  have hV (g : Fin G.size) : G.graph.V g ≠ 0 := by
    rw [graph_mass]
    exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).ne'
  have htail : (∫ ξ in Sᶜ, ‖α ξ‖) ≤ KA * L x ^ (-(D + |Rcost| + 1)) := by
    simpa only [S, Set.compl_setOf, not_le] using hαtail
  have hfull := fullResidualLift_norm_le_main_tail B x Z a₁ a₂ C τ η E H Ψ k ζ unused
    hE hdyad.2.1 hV hZ (hdyad.2.2.2 G m B k hG hkbound) α hα hrep S hS
    (Kmain * L x ^ (-(D + Kcost + 1))) (L x ^ Rcost)
    (mul_nonneg hKmain.le (Real.rpow_nonneg (by linarith : 0 ≤ L x) _))
    (fun ξ hξ i hi => hmain E H k Z a₁ a₂ ζ ξ i hE hH hk hkbound ha₁ ha₂ hζ hξ hi)
    (fun ξ i hi => habs G B E H k Z a₁ a₂ ζ (mellinFrequency ξ) i hG hE hH hmass hi)
  exact hfull.trans (logarithmic_main_tail_bound (L x) ((retainedSourceDyads x τ).card : ℝ)
    (∫ ξ, ‖α ξ‖) (∫ ξ in Sᶜ, ‖α ξ‖) Cdyad Kmain KA Kcost Rcost D
    hL (Nat.cast_nonneg _) hKmain.le hKA.le hdyad.2.2.1 hαmass htail)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.StrippedFamilyCancellation
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- Cancellation of the actual signed stripped family, uniformly over
both endpoint data and the arbitrary unused shared draws. -/
theorem residual_family_stripped_lift_bound (hsep : Blueprint.FourierSeparation)
    (ht : Blueprint.TransferenceInputs) (hid : IdealConstruction)
    (P : Geometry) (D C τ η lo hi : ℝ) (bounds : ℕ → ℝ)
    (hD : 0 < D) (hC : 0 < C) (hτ : 0 < τ) (hτhi : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo < hi) (hbounds : ∀ j, 0 ≤ bounds j) :
    ∃ m J₀ : ℕ, ∃ C₁ qexp hexp ξexp : ℝ,
      0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ J : ℕ, J₀ ≤ J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups), Admissible P x G → ∃ B : Family P.graph G.graph J m,
          B.Residual ⌊L x ^ qexp⌋₊ (L x ^ (-hexp)) (L x ^ (-ξexp)) ∧
          (B.model 1 0).patternMass ≤ L x ^ C₁ ∧
          ∀ (E H : Endpoint) (k : ℤ) (Z a₁ a₂ : ℝ) (Ψ : ℝ → ℂ)
            (z₀ : (v : Fin B.count) → SharedDraw (B.pattern v)),
            EndpointBound x C τ η E → EndpointBound x C τ η H →
            k ≠ 0 → |(k : ℝ)| ≤ L x ^ C → x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
            |a₁| ≤ L x ^ C → |a₂| ≤ L x ^ C → CutoffBound x C lo hi Ψ bounds →
            ‖∑ v : Fin B.count, residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
              (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))‖ ≤ K * L x ^ (-D) := by
  obtain ⟨m, J₀, C₁, qexp, hexp, ξexp, hq, hh, hξ, hfamily⟩ :=
    residual_family_full_lift_bound hsep ht hid P D C τ η lo hi bounds
      hD hC hτ hτhi hlo hhi hbounds
  refine ⟨m, J₀, C₁, qexp, hexp, ξexp, hq, hh, hξ, ?_⟩
  intro J hJ
  obtain ⟨K, hK, hfull⟩ := hfamily J hJ
  refine ⟨K + 1, by linarith, ?_⟩
  filter_upwards [hfull, full_residual_stripping_negligible P J m D C C₁ τ η lo hi bounds hC hlo hhi,
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hfull hstrip hx hL
  change 1 ≤ L x at hL
  intro G hG
  obtain ⟨B, hres, hmass, hfull⟩ := hfull G hG
  refine ⟨B, hres, hmass, ?_⟩
  intro E H k Z a₁ a₂ Ψ z₀ hE hH hk hkbound hZlo hZhi ha₁ ha₂ hΨ
  have hZ : 0 < Z := (mul_pos (by linarith : 0 < x)
    (Real.rpow_pos_of_pos (by linarith : 0 < L x) (-C))).trans_le hZlo
  have hnorm := hfull E H k Z a₁ a₂ (-a₁ - a₂) Ψ z₀ hE hH hk hkbound hZ ha₁ ha₂ rfl hΨ
  have herr := hstrip G ⌊L x ^ qexp⌋₊ (L x ^ (-hexp)) (L x ^ (-ξexp)) B Z a₁ a₂ E H Ψ k
    (-a₁ - a₂) z₀ z₀ hG hres hE hH hmass hkbound hZlo hZhi hΨ rfl
  let S := ∑ v : Fin B.count, residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
    (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))
  let F := fullResidualLift B x (x ^ (2 : ℕ)) Z a₁ a₂ E H Ψ k (-a₁ - a₂) z₀
  change ‖S‖ ≤ (K + 1) * L x ^ (-D)
  calc
    _ = ‖F - (F - S)‖ := by congr 1; ring
    _ ≤ ‖F‖ + ‖F - S‖ := norm_sub_le _ _
    _ ≤ K * L x ^ (-D) + L x ^ (-D) := add_le_add hnorm herr
    _ = _ := by ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.RawCorrelationBound
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- The remaining obligation is the signed comparison sum, for any raw
pattern of the actual residual family. The error has arbitrary log saving. -/
theorem residual_family_shiftCorrelation_bound (hsep : Blueprint.FourierSeparation)
    (ht : Blueprint.TransferenceInputs) (hid : IdealConstruction)
    (P : Geometry) (D C τ η lo hi : ℝ) (bounds : ℕ → ℝ)
    (hD : 0 < D) (hC : 0 < C) (hτ : 0 < τ) (hτhi : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo < hi) (hbounds : ∀ j, 0 ≤ bounds j) :
    ∃ m J₀ : ℕ, ∃ C₁ qexp hexp ξexp : ℝ,
      0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ J : ℕ, J₀ ≤ J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups), Admissible P x G → ∃ B : Family P.graph G.graph J m,
          B.Residual ⌊L x ^ qexp⌋₊ (L x ^ (-hexp)) (L x ^ (-ξexp)) ∧
          (B.model 1 0).patternMass ≤ L x ^ C₁ ∧
          ∀ raw : Fin B.count, (∀ g, (B.pattern raw).changed g = ∅) →
            (∀ a b u, (B.pattern raw).coefficient a b u = 1) →
            ∀ (E H : Endpoint) (k : ℤ) (Z a₁ a₂ : ℝ) (Ψ : ℝ → ℂ)
              (z₀ : (v : Fin B.count) → SharedDraw (B.pattern v)),
              EndpointBound x C τ η E → EndpointBound x C τ η H →
              k ≠ 0 → |(k : ℝ)| ≤ L x ^ C → x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
              |a₁| ≤ L x ^ C → |a₂| ≤ L x ^ C → CutoffBound x C lo hi Ψ bounds →
              ‖shiftCorrelation P G x Z a₁ a₂ k E H Ψ lo hi‖ ≤
                ‖strippedComparisonSum B raw x Z a₁ a₂ lo hi E H Ψ k z₀‖ + K * L x ^ (-D) := by
  obtain ⟨m, J₀, C₁, qexp, hexp, ξexp, hq, hh, hξ, hfamily⟩ :=
    residual_family_stripped_lift_bound hsep ht hid P D C τ η lo hi bounds
      hD hC hτ hτhi hlo hhi hbounds
  refine ⟨m, J₀, C₁, qexp, hexp, ξexp, hq, hh, hξ, ?_⟩
  intro J hJ
  obtain ⟨K, hK, hstrip⟩ := hfamily J hJ
  refine ⟨K, hK, ?_⟩
  filter_upwards [hstrip, eventual_cutoff_draw_ranges P J P.ell m C lo hi hC hlo hhi]
    with x hstrip hrange
  intro G hG
  obtain ⟨B, hres, hmass, hstrip⟩ := hstrip G hG
  refine ⟨B, hres, hmass, ?_⟩
  intro raw he hc E H k Z a₁ a₂ Ψ z₀ hE hH hk hkbound hZlo hZhi ha₁ ha₂ hΨ
  let u₀ : FreeDraw (B.pattern raw) := fun i => False.elim (by
    have hf : False := by simpa [he i.1] using i.2.property
    exact hf)
  have hprod := freeDrawProduct_eq_one_of_empty (B.pattern raw) he u₀
  obtain ⟨hZpos, hX1, hkhalf, hDCx, hYx, hshared⟩ :=
    hrange G (B.pattern raw) u₀ Z k hG hkbound hZlo hZhi
  simp only [hprod, Nat.cast_one, mul_one] at hX1
  have hV (g : Fin G.size) : G.graph.V g ≠ 0 := by
    rw [graph_mass]
    exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).ne'
  have hnorm := hstrip E H k Z a₁ a₂ Ψ z₀ hE hH hk hkbound hZlo hZhi ha₁ ha₂ hΨ
  let S := ∑ v : Fin B.count, residualStrippedLift B v x Z a₁ a₂ E H Ψ k (z₀ v)
    (fun u => cutoffRoots lo hi Z (freeDrawProduct (B.pattern v) u))
  let A := strippedComparisonSum B raw x Z a₁ a₂ lo hi E H Ψ k z₀
  have hsum : S = shiftCorrelation P G x Z a₁ a₂ k E H Ψ lo hi + A := by
    dsimp only [S, A]
    rw [stripped_family_eq_raw_add_comparison B raw x Z a₁ a₂ lo hi E H Ψ k z₀,
      raw_stripped_lift_eq_shiftCorrelation B raw he hc hV (z₀ raw)
        x Z a₁ a₂ lo hi E H Ψ k hlo hhi hZpos hX1 hkhalf]
  have heq : shiftCorrelation P G x Z a₁ a₂ k E H Ψ lo hi = S - A := by rw [hsum]; ring
  change ‖_‖ ≤ ‖A‖ + K * L x ^ (-D)
  rw [heq]
  exact (norm_sub_le S A).trans (by linarith [hnorm])

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5SmoothSquare.Proof
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Ssq
open Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem comparisonSmoothSource_sq_le
    (G : PrimeGroups) (x Y a v lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi)
    (hY : 0 < Y) (hL : 1 ≤ L x) (E : Endpoint) (mark : ℕ → ℂ) (M : ℝ)
    (hmark : ∀ n, ‖mark n‖ ≤ L x ^ M) (n : ℕ) :
    ‖comparisonSmoothSource G x Y a v lo hi hlo hhi E mark n‖ ^ 2 ≤
      ((2 / lo) ^ 2 * L x ^ (2 * M)) * ‖endpoint G x E n‖ ^ 2 := by
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  have hcutnorm :
      ‖(comparisonSourceSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact comparisonSourceSizeCutoff_norm_le lo hi hlo hhi _
  by_cases hcut : comparisonSourceSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) = 0
  · simp [comparisonSmoothSource, hcut]
    positivity
  · have hsupp := comparisonSourceSizeCutoff_support lo hi hlo hhi
      (Function.mem_support.mpr hcut)
    have hn0 : n ≠ 0 := by
      intro hn
      subst n
      simp at hsupp
      linarith [hlo]
    have hnNat : 0 < n := Nat.pos_of_ne_zero hn0
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hnNat
    have hratioLower : lo / 2 ≤ (n : ℝ) / Y := hsupp.1
    have hratio : Y / (n : ℝ) ≤ 2 / lo := by
      apply (div_le_iff₀ hnR).2
      have hlow : (lo / 2) * Y ≤ (n : ℝ) := (le_div_iff₀ hY).mp hratioLower
      have hmul : Y * lo ≤ 2 * (n : ℝ) := by nlinarith [hlow]
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hlo).2 hmul
    have hnormEq :
        ‖comparisonSmoothSource G x Y a v lo hi hlo hhi E mark n‖ =
          ‖(comparisonSourceSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) : ℂ)‖ *
            (|Y| / (n : ℝ) * ‖endpoint G x E n‖ * ‖mark n‖) := by
      rw [comparisonSmoothSource, norm_mul, comparisonMellinSource_norm]
    have hratioAbs : |Y| / (n : ℝ) ≤ 2 / lo := by
      simpa [abs_of_nonneg hY.le] using hratio
    have hnorm :
        ‖comparisonSmoothSource G x Y a v lo hi hlo hhi E mark n‖ ≤
          (2 / lo) * ‖endpoint G x E n‖ * L x ^ M := by
      rw [hnormEq]
      have hinner : |Y| / (n : ℝ) * ‖endpoint G x E n‖ * ‖mark n‖ ≤
          (2 / lo) * ‖endpoint G x E n‖ * L x ^ M := by
        calc
          _ ≤ ((2 / lo) * ‖endpoint G x E n‖) * ‖mark n‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hratioAbs (norm_nonneg _)) (norm_nonneg _)
          _ ≤ ((2 / lo) * ‖endpoint G x E n‖) * L x ^ M :=
            mul_le_mul_of_nonneg_left (hmark n) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ 1 * ((2 / lo) * ‖endpoint G x E n‖ * L x ^ M) := by
          simpa only [one_mul] using
            mul_le_mul hcutnorm hinner (by positivity) (by positivity)
        _ = _ := by ring
    have hsq := mul_self_le_mul_self (norm_nonneg _) hnorm
    have hpow : (L x ^ M) ^ 2 = L x ^ (2 * M) := by
      rw [pow_two, ← Real.rpow_add hLpos]
      congr 1
      ring
    calc
      _ ≤ (((2 / lo) * ‖endpoint G x E n‖) * L x ^ M) ^ 2 := by
        simpa only [pow_two] using hsq
      _ = ((2 / lo) ^ 2 * L x ^ (2 * M)) * ‖endpoint G x E n‖ ^ 2 := by
        rw [mul_pow, mul_pow, hpow]
        ring

theorem comparisonSmoothTarget_sq_le
    (G : PrimeGroups) (x Y a lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi)
    (hL : 1 ≤ L x) (E : Endpoint) (mark : ℕ → ℂ) (M : ℝ)
    (hmark : ∀ n, ‖mark n‖ ≤ L x ^ M) (n : ℕ) :
    ‖comparisonSmoothTarget G x Y a lo hi hlo hhi E mark n‖ ^ 2 ≤
      (L x ^ (2 * M)) * ‖endpoint G x E n‖ ^ 2 := by
  have hcutnorm :
      ‖(comparisonTargetSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact comparisonTargetSizeCutoff_norm_le lo hi hlo hhi _
  have hnormEq :
      ‖comparisonSmoothTarget G x Y a lo hi hlo hhi E mark n‖ =
        ‖(comparisonTargetSizeCutoff lo hi hlo hhi ((n : ℝ) / Y) : ℂ)‖ *
          (‖endpoint G x E n‖ * ‖mark n‖) := by
    rw [comparisonSmoothTarget, norm_mul, comparisonMellinTarget_norm]
  have hnorm :
      ‖comparisonSmoothTarget G x Y a lo hi hlo hhi E mark n‖ ≤
        ‖endpoint G x E n‖ * L x ^ M := by
    rw [hnormEq]
    have hinner : ‖endpoint G x E n‖ * ‖mark n‖ ≤
        ‖endpoint G x E n‖ * L x ^ M :=
      mul_le_mul_of_nonneg_left (hmark n) (norm_nonneg _)
    calc
      _ ≤ 1 * (‖endpoint G x E n‖ * L x ^ M) := by
        simpa only [one_mul] using
          mul_le_mul hcutnorm hinner (by positivity) (by positivity)
      _ = _ := by ring
  have hsq := mul_self_le_mul_self (norm_nonneg _) hnorm
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  have hpow : (L x ^ M) ^ 2 = L x ^ (2 * M) := by
    rw [pow_two, ← Real.rpow_add hLpos]
    congr 1
    ring
  calc
    _ ≤ (‖endpoint G x E n‖ * L x ^ M) ^ 2 := by
      simpa only [pow_two] using hsq
    _ = (L x ^ (2 * M)) * ‖endpoint G x E n‖ ^ 2 := by
      rw [mul_pow, hpow]
      ring

theorem comparison_interval_subset_prefix (lo hi U : ℝ) (hlo : 1 ≤ lo)
    (hhi : hi ≤ U) :
    Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ ⊆ Finset.Icc 1 ⌊U⌋₊ := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hnlo, hnhi⟩
  have hceilR : (1 : ℝ) ≤ (⌈lo⌉₊ : ℝ) := hlo.trans (Nat.le_ceil lo)
  have hceil : 1 ≤ ⌈lo⌉₊ := by exact_mod_cast hceilR
  have hfloor : ⌊hi⌋₊ ≤ ⌊U⌋₊ := Nat.floor_mono hhi
  exact Finset.mem_Icc.mpr ⟨hceil.trans hnlo, hnhi.trans hfloor⟩

/-- The two smooth comparison endpoint sequences have uniform fixed-power
square norms. Their supports lie in one fixed multiple of `Y`, where the
endpoint prefix divisor moment with `D = 1` applies. -/
theorem smoothEndpointSquareTask_proof : SmoothEndpointSquareTask := by
  intro P m C τ η lo hi hC hlo hhi
  obtain ⟨M, hmark⟩ := eventual_comparisonMarkedEndpoint_bound P m
  obtain ⟨c, K₀, hc, hK₀, hprefix⟩ := endpoint_square_sum_prefix_multiples
  let B : ℝ := max (2 * hi + lo) (2 * hi + 5 * lo / 4)
  let A : ℝ := max 1 ((2 / lo) ^ 2)
  let H : ℝ := max 1 (2 * B)
  let R : ℝ := Real.log H + 2
  let Ctotal : ℝ := 2 * M + 4 * C + c
  let C₂ : ℝ := max 0 Ctotal
  let K : ℝ := K₀ * B * R ^ c * A
  have hB₁ : 2 * hi + lo ≤ B := le_max_left _ _
  have hB₂ : 2 * hi + 5 * lo / 4 ≤ B := le_max_right _ _
  have hhiPos : 0 < hi := hlo.trans hhi
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hBlo : lo / 4 ≤ B := (by linarith : lo / 4 ≤ 2 * hi + lo).trans hB₁
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hA₂ : (2 / lo) ^ 2 ≤ A := le_max_right _ _
  have hApos : 0 < A := by positivity
  have hH₁ : 1 ≤ H := le_max_left _ _
  have hH₂ : 2 * B ≤ H := le_max_right _ _
  have hHpos : 0 < H := by linarith
  have hRpos : 0 < R := by
    dsimp [R]
    have := Real.log_nonneg hH₁
    linarith
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; exact le_max_left _ _
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (mul_pos (mul_pos hK₀ hBpos)
      (Real.rpow_pos_of_pos hRpos c)) hApos
  refine ⟨C₂, K, hC₂, hK, ?_⟩
  have hlargePower : ∀ᶠ x : ℝ in atTop, 4 / lo ≤ x ^ (0.99 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (0.99 : ℝ))).eventually_ge_atTop (4 / lo)
  filter_upwards [hmark, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), hlargePower] with x hxmark hx hxL hxpow
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hL : 1 ≤ L x := hxL
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  intro G J Q ν block h j χ E Y a v hlo' hhi' hG hE hYlo hYhi
  have hYpos : 0 < Y := by
    have hxpowpos : 0 < x ^ (0.99 : ℝ) := Real.rpow_pos_of_pos hxpos _
    exact hxpowpos.trans_le hYlo
  have hYlarge : 1 ≤ lo / 4 * Y := by
    have hlo4 : 0 ≤ lo / 4 := by positivity
    calc
      1 = (lo / 4) * (4 / lo) := by field_simp [hlo.ne']
      _ ≤ (lo / 4) * x ^ (0.99 : ℝ) := mul_le_mul_of_nonneg_left hxpow hlo4
      _ ≤ (lo / 4) * Y := mul_le_mul_of_nonneg_left hYlo hlo4
  have hU : 1 ≤ B * Y := by
    calc
      1 ≤ lo / 4 * Y := hYlarge
      _ ≤ B * Y := mul_le_mul_of_nonneg_right hBlo hYpos.le
  let U : ℝ := B * Y
  have hUpos : 0 < U := mul_pos hBpos hYpos
  have hY2 : Y ≤ x ^ (2 : ℝ) := by
    exact hYhi.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hUarg : 2 * U ≤ H * x ^ (2 : ℝ) := by
    dsimp [U]
    calc
      2 * (B * Y) = (2 * B) * Y := by ring
      _ ≤ H * Y := mul_le_mul_of_nonneg_right hH₂ hYpos.le
      _ ≤ H * x ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hY2 (by positivity)
  have hlogU : Real.log (2 * U) ≤ R * L x := by
    have hlog := Real.log_le_log (by positivity : 0 < 2 * U) hUarg
    have hlogRight : Real.log (H * x ^ (2 : ℝ)) = Real.log H + 2 * Real.log x := by
      rw [Real.log_mul hHpos.ne' (Real.rpow_pos_of_pos hxpos _).ne', Real.log_rpow hxpos]
    rw [hlogRight] at hlog
    have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH₁
    have hLlog : 1 ≤ Real.log x := by simpa only [L] using hL
    dsimp [R]
    rw [L]
    nlinarith
  have hlogU_nonneg : 0 ≤ Real.log (2 * U) :=
    Real.log_nonneg (by nlinarith [hU])
  have hlogpow : Real.log (2 * U) ^ c ≤ R ^ c * L x ^ c := by
    calc
      _ ≤ (R * L x) ^ c := Real.rpow_le_rpow hlogU_nonneg hlogU hc
      _ = _ := by rw [Real.mul_rpow hRpos.le hLpos.le]
  have hUge : 1 ≤ U := by change 1 ≤ B * Y; exact hU
  have hUgeCast : ((1 : ℕ) : ℝ) ≤ U := by exact_mod_cast hUge
  have hprefixE := hprefix G x C τ η U E 1 hL hE (by norm_num) hUgeCast (by simp)
  have hprefixE' :
      (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖endpoint G x E n‖ ^ 2) ≤
        K₀ * U * L x ^ (4 * C) * Real.log (2 * U) ^ c := by
    simpa [Nat.one_dvd] using hprefixE
  have hrootsS : comparisonCommonRoots lo hi Y ⊆ Finset.Icc 1 ⌊U⌋₊ := by
    change Finset.Icc ⌈lo / 2 * Y⌉₊ ⌊(2 * hi + lo) * Y⌋₊ ⊆ _
    apply comparison_interval_subset_prefix
    · nlinarith [hYlarge]
    · exact mul_le_mul_of_nonneg_right hB₁ hYpos.le
  have hrootsT :
      Finset.Icc ⌈lo / 4 * Y⌉₊ ⌊(2 * hi + 5 * lo / 4) * Y⌋₊ ⊆ Finset.Icc 1 ⌊U⌋₊ := by
    apply comparison_interval_subset_prefix
    · exact hYlarge
    · exact mul_le_mul_of_nonneg_right hB₂ hYpos.le
  have hmarkS (n : ℕ) :
      ‖comparisonMarkedEndpoint ν block true h j χ n‖ ≤ L x ^ M :=
    hxmark G J Q ν block true h j χ n hG
  have hmarkT (n : ℕ) :
      ‖comparisonMarkedEndpoint ν block false h j χ n‖ ≤ L x ^ M :=
    hxmark G J Q ν block false h j χ n hG
  have hcoefS : (2 / lo) ^ 2 * L x ^ (2 * M) ≤ A * L x ^ (2 * M) :=
    mul_le_mul_of_nonneg_right hA₂ (Real.rpow_nonneg hLpos.le _)
  have hcoefT : L x ^ (2 * M) ≤ A * L x ^ (2 * M) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hLpos.le _) hA₁
  have hsumS_nonneg :
      0 ≤ ∑ n ∈ comparisonCommonRoots lo hi Y, ‖endpoint G x E n‖ ^ 2 := by positivity
  have hsumT_nonneg :
      0 ≤ ∑ n ∈ Finset.Icc ⌈lo / 4 * Y⌉₊ ⌊(2 * hi + 5 * lo / 4) * Y⌋₊,
        ‖endpoint G x E n‖ ^ 2 := by positivity
  have hsourcePrefix :
      sqNorm (comparisonCommonRoots lo hi Y)
        (comparisonSmoothSource G x Y a v lo hi hlo' hhi' E
          (comparisonMarkedEndpoint ν block true h j χ)) ≤
        A * L x ^ (2 * M) * (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖endpoint G x E n‖ ^ 2) := by
    change (∑ n ∈ comparisonCommonRoots lo hi Y,
        ‖comparisonSmoothSource G x Y a v lo hi hlo' hhi' E
          (comparisonMarkedEndpoint ν block true h j χ) n‖ ^ 2) ≤ _
    calc
      _ ≤ ∑ n ∈ comparisonCommonRoots lo hi Y,
          ((2 / lo) ^ 2 * L x ^ (2 * M)) * ‖endpoint G x E n‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        exact comparisonSmoothSource_sq_le G x Y a v lo hi hlo' hhi'
          hYpos hL E (comparisonMarkedEndpoint ν block true h j χ) M hmarkS n
      _ = ((2 / lo) ^ 2 * L x ^ (2 * M)) *
          ∑ n ∈ comparisonCommonRoots lo hi Y, ‖endpoint G x E n‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ A * L x ^ (2 * M) *
          ∑ n ∈ comparisonCommonRoots lo hi Y, ‖endpoint G x E n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoefS hsumS_nonneg
      _ ≤ A * L x ^ (2 * M) *
          ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖endpoint G x E n‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hrootsS (by intros; positivity)
  have htargetPrefix :
      sqNorm (Finset.Icc ⌈lo / 4 * Y⌉₊ ⌊(2 * hi + 5 * lo / 4) * Y⌋₊)
        (comparisonSmoothTarget G x Y a lo hi hlo' hhi' E
          (comparisonMarkedEndpoint ν block false h j χ)) ≤
        A * L x ^ (2 * M) * (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖endpoint G x E n‖ ^ 2) := by
    change (∑ n ∈ Finset.Icc ⌈lo / 4 * Y⌉₊ ⌊(2 * hi + 5 * lo / 4) * Y⌋₊,
        ‖comparisonSmoothTarget G x Y a lo hi hlo' hhi' E
          (comparisonMarkedEndpoint ν block false h j χ) n‖ ^ 2) ≤ _
    calc
      _ ≤ ∑ n ∈ Finset.Icc ⌈lo / 4 * Y⌉₊ ⌊(2 * hi + 5 * lo / 4) * Y⌋₊,
          L x ^ (2 * M) * ‖endpoint G x E n‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        exact comparisonSmoothTarget_sq_le G x Y a lo hi hlo' hhi' hL E
          (comparisonMarkedEndpoint ν block false h j χ) M hmarkT n
      _ = L x ^ (2 * M) *
          ∑ n ∈ Finset.Icc ⌈lo / 4 * Y⌉₊ ⌊(2 * hi + 5 * lo / 4) * Y⌋₊,
            ‖endpoint G x E n‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ A * L x ^ (2 * M) *
          ∑ n ∈ Finset.Icc ⌈lo / 4 * Y⌉₊ ⌊(2 * hi + 5 * lo / 4) * Y⌋₊,
            ‖endpoint G x E n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoefT hsumT_nonneg
      _ ≤ A * L x ^ (2 * M) *
          ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖endpoint G x E n‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hrootsT (by intros; positivity)
  have hcommonBound :
      A * L x ^ (2 * M) * (K₀ * U * L x ^ (4 * C) * Real.log (2 * U) ^ c) ≤
        K * Y * L x ^ C₂ := by
    have hpowtotal : L x ^ (2 * M) * L x ^ (4 * C) * L x ^ c = L x ^ Ctotal := by
      calc
        _ = L x ^ (2 * M + 4 * C) * L x ^ c := by rw [← Real.rpow_add hLpos]
        _ = L x ^ (2 * M + 4 * C + c) := by rw [← Real.rpow_add hLpos]
        _ = _ := by simp [Ctotal]
    calc
      _ ≤ A * L x ^ (2 * M) * (K₀ * U * L x ^ (4 * C) * (R ^ c * L x ^ c)) := by
        calc
          _ = (A * L x ^ (2 * M) * (K₀ * U * L x ^ (4 * C))) *
              Real.log (2 * U) ^ c := by ring
          _ ≤ (A * L x ^ (2 * M) * (K₀ * U * L x ^ (4 * C))) *
              (R ^ c * L x ^ c) :=
            mul_le_mul_of_nonneg_left hlogpow (by positivity)
          _ = _ := by ring
      _ = K * Y * L x ^ Ctotal := by
        rw [show K = K₀ * B * R ^ c * A by rfl, show U = B * Y by rfl,
          ← hpowtotal]
        ring
      _ ≤ K * Y * L x ^ C₂ := by
        apply mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (le_max_right 0 Ctotal))
        positivity
  constructor
  · exact hsourcePrefix.trans (mul_le_mul_of_nonneg_left hprefixE' (by positivity)) |>.trans hcommonBound
  · exact htargetPrefix.trans (mul_le_mul_of_nonneg_left hprefixE' (by positivity)) |>.trans hcommonBound

end Erdos821.P5Ssq

end
end

-- Source module Erdos821.P5.ShiftAssembly
section
set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- Combine the raw lift and the signed comparison family at one fixed
lift depth. All analytic costs precede the discrepancy exponent. -/
theorem shiftEstimate_of_tasks
    (hsep : Blueprint.FourierSeparation) (ht : Blueprint.TransferenceInputs)
    (hid : IdealConstruction) (hfourier : FourierArcTask)
    (hadapter : ComparisonMinorArcAdapterTask) (henergy : MarkedEndpointEnergyTask)
    (hsquare : SmoothEndpointSquareTask) : Blueprint.ShiftEstimate := by
  intro P D C τ η lo hi bounds hD hC hI
  by_cases hτ : 0 < τ ∧ τ ≤ 1
  · let bounds' : ℕ → ℝ := fun j => max 0 (bounds j)
    have hb : ∀ j, 0 ≤ bounds' j := fun j => le_max_left _ _
    obtain ⟨m, J₀, C₁, qexp, hexp, ξexp, hq, hh, hξ, hraw⟩ :=
      residual_family_shiftCorrelation_bound hsep ht hid P D C τ η lo hi bounds'
        hD hC hτ.1 hτ.2 hI.1 hI.2 hb
    obtain ⟨Kr, hKr, hraw⟩ := hraw J₀ le_rfl
    obtain ⟨Bdisc, Kc, hBdisc, hKc, hcomparison⟩ :=
      eventual_comparison_family_cancellation hsep hfourier hadapter henergy hsquare
        P m D C C₁ τ η lo hi qexp hexp ξexp bounds'
        hD hC hI.1 hI.2 hq hh hb
    refine ⟨Bdisc, Kc + Kr, hBdisc, add_pos hKc hKr, ?_⟩
    filter_upwards [hraw, hcomparison,
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hraw hcomparison hL
    change 1 ≤ L x at hL
    intro G E H k Z a₁ a₂ Ψ hG hE hH hk hkb hZlo hZhi ha₁ ha₂ hΨ hdisc
    have hΨ' : CutoffBound x C lo hi Ψ bounds' := by
      refine ⟨hΨ.1, hΨ.2.1, ?_⟩
      intro j y
      exact (hΨ.2.2 j y).trans (mul_le_mul_of_nonneg_right
        (le_max_right 0 (bounds j)) (Real.rpow_nonneg (by linarith : 0 ≤ L x) _))
    obtain ⟨B, hres, hmass, hraw⟩ := hraw G hG
    obtain ⟨raw, he, hc, hcomparison⟩ := hcomparison G J₀ B hG hres hmass
    have hV (g : Fin G.size) : G.graph.V g ≠ 0 := by
      rw [graph_mass]
      exact (P.positive.2.2.1.trans_le (hG.2.2.1 g).1).ne'
    let z₀ : (v : Fin B.count) → SharedDraw (B.pattern v) :=
      fun v => unusedAuxDraw (B.pattern v) hV
    calc
      _ ≤ ‖strippedComparisonSum B raw x Z a₁ a₂ lo hi E H Ψ k z₀‖ +
          Kr * L x ^ (-D) :=
        hraw raw he hc E H k Z a₁ a₂ Ψ z₀ hE hH hk hkb hZlo hZhi ha₁ ha₂ hΨ'
      _ ≤ Kc * L x ^ (-D) + Kr * L x ^ (-D) :=
        add_le_add
          (hcomparison E H Z a₁ a₂ Ψ k z₀ hE hH hk hkb hZlo hZhi ha₁ hΨ' hdisc) le_rfl
      _ = (Kc + Kr) * L x ^ (-D) := by ring
  · refine ⟨1, 1, by norm_num, by norm_num, Filter.Eventually.of_forall ?_⟩
    intro x G E H k Z a₁ a₂ Ψ hG hE
    exact False.elim (hτ ⟨hE.1, by linarith [hE.2.1, hE.2.2.1]⟩)

theorem shifted_cancellation_of_remaining_tasks
    (hfourier : FourierArcTask) (hadapter : ComparisonMinorArcAdapterTask)
    (henergy : MarkedEndpointEnergyTask) (hc : Blueprint.ClassicalInputs)
    (_hs : Blueprint.SieveInputs) (ht : Blueprint.TransferenceInputs)
    (hi : Blueprint.IdealInputs) : Blueprint.ShiftEstimate :=
  shiftEstimate_of_tasks hc.separation ht hi.construction hfourier hadapter henergy
    P5Ssq.smoothEndpointSquareTask_proof

example (hsep : Blueprint.FourierSeparation) (ht : Blueprint.TransferenceInputs)
    (hid : IdealConstruction) (hfourier : FourierArcTask)
    (hadapter : ComparisonMinorArcAdapterTask) (henergy : MarkedEndpointEnergyTask)
    (hsquare : SmoothEndpointSquareTask) : Erdos821.Blueprint.Analytic.lifted_shift_statement :=
  shiftEstimate_of_tasks hsep ht hid hfourier hadapter henergy hsquare

example (hfourier : FourierArcTask) (hadapter : ComparisonMinorArcAdapterTask)
    (henergy : MarkedEndpointEnergyTask) : Erdos821.Blueprint.shifted_cancellation_statement :=
  shifted_cancellation_of_remaining_tasks hfourier hadapter henergy

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5FourierArcProof.FourierArc
section
set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical ComplexConjugate
open MeasureTheory

namespace Erdos821.P5FourierArcProof

open Erdos821.P5Core
open Blueprint.Analytic

lemma integral_e_int (q : ℤ) :
    (∫ θ in (0 : ℝ)..1, e (θ * (q : ℝ))) = if q = 0 then 1 else 0 := by
  by_cases hq : q = 0
  · subst q
    simp [Blueprint.Analytic.e]
  · have hcoef : ((2 * Real.pi * (q : ℝ)) * Complex.I : ℂ) ≠ 0 := by
      have hreal : 2 * Real.pi * (q : ℝ) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero
          · norm_num
          · exact Real.pi_ne_zero
        · exact_mod_cast hq
      exact mul_ne_zero (by exact_mod_cast hreal) Complex.I_ne_zero
    have hperiod : Complex.exp (2 * (Real.pi : ℂ) * (q : ℂ) * Complex.I) = 1 := by
      have hcast : 2 * (Real.pi : ℂ) * (q : ℂ) * Complex.I =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [hcast]
      exact Complex.exp_int_mul_two_pi_mul_I q
    rw [show (fun θ : ℝ => e (θ * (q : ℝ))) =
        (fun θ : ℝ => Complex.exp (((2 * Real.pi * (q : ℝ)) * Complex.I) * θ)) by
          funext θ
          simp only [Blueprint.Analytic.e]
          congr 1
          push_cast
          ring]
    rw [integral_exp_mul_complex hcoef]
    simp [hq, hperiod]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [Blueprint.Analytic.e]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

@[simp] lemma e_zero : e 0 = 1 := by
  simp [Blueprint.Analytic.e]

lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  simp only [Blueprint.Analytic.e]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.star_exp]
  congr 1
  simp [star_mul]
  ring

@[fun_prop] lemma continuous_e : Continuous e := by
  unfold Blueprint.Analytic.e
  fun_prop

@[fun_prop] lemma continuous_integerAdditivePolynomial (s : Finset ℤ) (a : ℤ → ℂ) :
    Continuous (integerAdditivePolynomial s a) := by
  unfold integerAdditivePolynomial
  fun_prop

lemma e_mul3 (x y z : ℝ) : e x * e y * e z = e (x + y + z) := by
  rw [← e_add x y, ← e_add (x + y) z]

lemma shift_integrand_expansion (s t : Finset ℤ) (a b : ℤ → ℂ) (d : ℤ) (θ : ℝ) :
    star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ * e (-θ * d) =
      ∑ n ∈ s, ∑ m ∈ t,
        (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ)) := by
  simp only [integerAdditivePolynomial, star_sum, star_mul, star_e]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _hn
  apply Finset.sum_congr rfl
  intro m _hm
  calc
    _ = (star (a n) * b m) * (e (-θ * n) * e (θ * m) * e (-θ * d)) := by ring
    _ = (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ)) := by
      rw [e_mul3]
      congr 1
      push_cast
      ring

lemma shift_correlation_proof (s t : Finset ℤ) (a b : ℤ → ℂ) (d : ℤ) :
    (∑ n ∈ s, ∑ m ∈ t, if m = n + d then star (a n) * b m else 0) =
      ∫ θ in (0 : ℝ)..1,
        star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ * e (-θ * d) := by
  symm
  calc
    ∫ θ in (0 : ℝ)..1,
        star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ * e (-θ * d) =
      ∫ θ in (0 : ℝ)..1,
        ∑ n ∈ s, ∑ m ∈ t,
          (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro θ _hθ
        exact shift_integrand_expansion s t a b d θ
    _ = ∑ n ∈ s, ∑ m ∈ t,
          (star (a n) * b m) *
            (∫ θ in (0 : ℝ)..1, e (θ * ((m - n - d : ℤ) : ℝ))) := by
        have hout : ∀ n ∈ s, IntervalIntegrable
            (fun θ => ∑ m ∈ t,
              (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ))) volume 0 1 := by
          intro n _hn
          apply Continuous.intervalIntegrable
          fun_prop
        rw [intervalIntegral.integral_finsetSum hout]
        apply Finset.sum_congr rfl
        intro n _hn
        have hin : ∀ m ∈ t, IntervalIntegrable
            (fun θ => (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ))) volume 0 1 := by
          intro m _hm
          apply Continuous.intervalIntegrable
          fun_prop
        rw [intervalIntegral.integral_finsetSum hin]
        apply Finset.sum_congr rfl
        intro m _hm
        rw [intervalIntegral.integral_const_mul]
    _ = ∑ n ∈ s, ∑ m ∈ t,
          if m = n + d then star (a n) * b m else 0 := by
        apply Finset.sum_congr rfl
        intro n _hn
        apply Finset.sum_congr rfl
        intro m _hm
        rw [integral_e_int]
        by_cases hmn : m = n + d
        · simp [hmn]
        · have hzero : m - n - d ≠ 0 := by omega
          simp [hmn, hzero]

lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_re]
  exact Complex.normSq_eq_norm_sq z

lemma sum_re_star_mul_self (s : Finset ℤ) (a : ℤ → ℂ) :
    (∑ n ∈ s, star (a n) * a n).re = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
      simp only [Finset.sum_insert hn, Complex.add_re, re_star_mul_self]
      rw [ih]

lemma parseval_proof (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ θ in (0 : ℝ)..1, ‖integerAdditivePolynomial s a θ‖ ^ 2) =
      ∑ n ∈ s, ‖a n‖ ^ 2 := by
  let P := fun θ => integerAdditivePolynomial s a θ
  have hdiag :
      (∑ n ∈ s, ∑ m ∈ s, if m = n then star (a n) * a m else 0) =
        ∑ n ∈ s, star (a n) * a n := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [hn]
  have hshift := shift_correlation_proof s s a a 0
  simp only [add_zero] at hshift
  rw [hdiag] at hshift
  simp only [Int.cast_zero, mul_zero, e_zero, mul_one] at hshift
  have hP : Continuous (integerAdditivePolynomial s a) :=
    continuous_integerAdditivePolynomial s a
  have hcont : Continuous (fun θ =>
      star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial s a θ) := by
    fun_prop
  have hInt : IntervalIntegrable (fun θ => star (P θ) * P θ) volume 0 1 :=
    hcont.intervalIntegrable (μ := volume) 0 1
  have hRe :
      (∫ θ in (0 : ℝ)..1, (star (P θ) * P θ).re) =
        (∫ θ in (0 : ℝ)..1, star (P θ) * P θ).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_re hInt.1
  have hsumRe :
      (∑ n ∈ s, star (a n) * a n).re = ∑ n ∈ s, ‖a n‖ ^ 2 := by
    exact sum_re_star_mul_self s a
  calc
    ∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 =
      ∫ θ in (0 : ℝ)..1, (star (P θ) * P θ).re := by
        apply intervalIntegral.integral_congr
        intro θ _hθ
        exact (re_star_mul_self (integerAdditivePolynomial s a θ)).symm
    _ = (∫ θ in (0 : ℝ)..1, star (P θ) * P θ).re := hRe
    _ = (∑ n ∈ s, star (a n) * a n).re := congrArg Complex.re hshift |>.symm
    _ = ∑ n ∈ s, ‖a n‖ ^ 2 := hsumRe

lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hIntA : (∫ x, f x ^ 2 ∂μ) ≤ A)
    (hIntB : (∫ x, g x ^ 2 ∂μ) ≤ B) :
    (∫ x, f x * g x ∂μ) ≤ Real.sqrt A * Real.sqrt B := by
  let I : ℝ := ∫ x, f x * g x ∂μ
  have hI0 : 0 ≤ I := integral_nonneg (fun x => mul_nonneg (hf0 x) (hg0 x))
  have hquad : ∀ t : ℝ, 0 ≤ t → 2 * t * I ≤ A + t ^ 2 * B := by
    intro t _ht
    have hnonneg : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg _)
    have hexp : (fun x => (f x - t * g x) ^ 2) =
        fun x => (f x ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2 := by
      funext x
      ring
    have hInt1 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
    have hInt2 : Integrable (fun x => t ^ 2 * g x ^ 2) μ := hg2.const_mul (t ^ 2)
    have hIntSub : Integrable (fun x => f x ^ 2 - 2 * t * (f x * g x)) μ := hf2.sub hInt1
    rw [hexp, integral_add hIntSub hInt2, integral_sub hf2 hInt1,
      integral_const_mul, integral_const_mul] at hnonneg
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hB' : t ^ 2 * (∫ x, g x ^ 2 ∂μ) ≤ t ^ 2 * B :=
      mul_le_mul_of_nonneg_left hIntB ht2
    linarith
  have hsq : I ^ 2 ≤ A * B := by
    by_cases hBpos : B = 0
    · subst hBpos
      have hIzero : I = 0 := by
        by_contra hIne
        have hq := hquad ((A + 1) / I) (div_nonneg (by linarith) hI0)
        have hcancel : 2 * ((A + 1) / I) * I = 2 * A + 2 := by
          field_simp [hIne]
        linarith
      simp [hIzero]
    · have hq := hquad (I / B) (div_nonneg hI0 hB)
      have hmul := mul_le_mul_of_nonneg_left hq hB
      have hleft : B * (2 * (I / B) * I) = 2 * I ^ 2 := by
        field_simp [hBpos]
      have hright : B * (A + (I / B) ^ 2 * B) = A * B + I ^ 2 := by
        field_simp [hBpos]
      linarith
  calc
    I = Real.sqrt (I ^ 2) := (Real.sqrt_sq hI0).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

lemma arc_indicator_sq (S : Set ℝ) (F : ℝ → ℂ) (θ : ℝ) :
    (S.indicator (fun x => ‖F x‖) θ) ^ 2 = S.indicator (fun x => ‖F x‖ ^ 2) θ := by
  by_cases hθ : θ ∈ S <;> simp [hθ]

lemma arc_indicator_mul (S : Set ℝ) (F G : ℝ → ℂ) (θ : ℝ) :
    S.indicator (fun x => ‖F x‖) θ * ‖G θ‖ =
      S.indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
  by_cases hθ : θ ∈ S <;> simp [hθ]

lemma arc_local_cs (F G : ℝ → ℂ) (c Δ B E : ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hIntB : (∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) ≤ B)
    (hIntE : (∫ θ in (c - Δ)..(c + Δ), ‖F θ‖ ^ 2) ≤ E) :
    (∫ θ in Set.Ioc (0 : ℝ) 1,
      (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) ≤
        Real.sqrt E * Real.sqrt B := by
  let S : Set ℝ := Set.Icc (c - Δ) (c + Δ)
  have hS : MeasurableSet S := measurableSet_Icc
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let f : ℝ → ℝ := S.indicator (fun x => ‖F x‖)
  let g : ℝ → ℝ := fun x => ‖G x‖
  have hf0 : ∀ x, 0 ≤ f x := fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) x
  have hg0 : ∀ x, 0 ≤ g x := fun x => norm_nonneg _
  have hF2_cont : Continuous (fun x => ‖F x‖ ^ 2) := by fun_prop
  have hG2_cont : Continuous (fun x => ‖G x‖ ^ 2) := by fun_prop
  have hFG_cont : Continuous (fun x => ‖F x‖ * ‖G x‖) := by fun_prop
  have hF2_int_S : IntegrableOn (fun x => ‖F x‖ ^ 2) S volume :=
    hF2_cont.integrableOn_Icc
  have hF2_ind_int : Integrable (S.indicator (fun x => ‖F x‖ ^ 2)) volume :=
    (integrable_indicator_iff hS).2 hF2_int_S
  have hf2_eq : (fun x => f x ^ 2) = S.indicator (fun x => ‖F x‖ ^ 2) := by
    funext x
    exact arc_indicator_sq S F x
  have hf2 : Integrable (fun x => f x ^ 2) μ := by
    rw [hf2_eq]
    exact hF2_ind_int.integrableOn
  have hg2 : Integrable (fun x => g x ^ 2) μ :=
    hG2_cont.integrableOn_Ioc
  have hfg_eq : (fun x => f x * g x) = S.indicator (fun x => ‖F x‖ * ‖G x‖) := by
    funext x
    exact arc_indicator_mul S F G x
  have hfg : Integrable (fun x => f x * g x) μ := by
    rw [hfg_eq]
    exact hFG_cont.integrableOn_Ioc.indicator hS
  have hIntF : (∫ x, f x ^ 2 ∂μ) ≤ E := by
    calc
      (∫ x, f x ^ 2 ∂μ) = ∫ x in Set.Ioc (0 : ℝ) 1, S.indicator (fun y => ‖F y‖ ^ 2) x := by
        rw [hf2_eq]
      _ ≤ ∫ x, S.indicator (fun y => ‖F y‖ ^ 2) x := by
        refine setIntegral_le_integral hF2_ind_int ?_
        filter_upwards with x
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
      _ = ∫ x in S, ‖F x‖ ^ 2 := integral_indicator hS
      _ = ∫ x in Set.Ioc (c - Δ) (c + Δ), ‖F x‖ ^ 2 := by
        dsimp [S]
        exact MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ x in (c - Δ)..(c + Δ), ‖F x‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
      _ ≤ E := hIntE
  have hIntG : (∫ x, g x ^ 2 ∂μ) ≤ B := by
    have hle : (0 : ℝ) ≤ 1 := by norm_num
    simpa [μ, g, intervalIntegral.integral_of_le hle] using hIntB
  have hcs := integral_mul_le_sqrt_mul_sqrt μ f g E B hE hB hf0 hg0 hf2 hg2 hfg hIntF hIntG
  simpa [μ, hfg_eq] using hcs

lemma major_minor_pointwise_bound (F G M : ℝ → ℂ) (centers : Finset ℝ) (Δ ε θ : ℝ)
    (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hM1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖M x‖ ≤ 1)
    (hMε : ∀ x ∈ Set.Icc (0 : ℝ) 1, (∀ c ∈ centers, Δ < |x - c|) → ‖M x‖ ≤ ε) :
    ‖star (F θ) * G θ * M θ‖ ≤
      ε * (‖F θ‖ * ‖G θ‖) +
        ∑ c ∈ centers,
          (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
  have hnorm : ‖star (F θ) * G θ * M θ‖ = ‖F θ‖ * ‖G θ‖ * ‖M θ‖ := by
    rw [norm_mul, norm_mul, norm_star]
  rw [hnorm]
  have hFG0 : 0 ≤ ‖F θ‖ * ‖G θ‖ := mul_nonneg (norm_nonneg (F θ)) (norm_nonneg (G θ))
  have hInd0 : ∀ c : ℝ, 0 ≤ (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
    intro c
    exact Set.indicator_nonneg (fun x _ => mul_nonneg (norm_nonneg (F x)) (norm_nonneg (G x))) θ
  have hsum0 : 0 ≤ ∑ c ∈ centers,
      (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
    apply Finset.sum_nonneg
    intro c _hc
    exact hInd0 c
  by_cases hminor : ∀ c ∈ centers, Δ < |θ - c|
  · have hMle : ‖M θ‖ ≤ ε := hMε θ hθ hminor
    have h1 : ‖F θ‖ * ‖G θ‖ * ‖M θ‖ ≤ ε * (‖F θ‖ * ‖G θ‖) := by
      calc
        ‖F θ‖ * ‖G θ‖ * ‖M θ‖ ≤ ‖F θ‖ * ‖G θ‖ * ε :=
          mul_le_mul_of_nonneg_left hMle hFG0
        _ = ε * (‖F θ‖ * ‖G θ‖) := by ring
    linarith
  · simp only [not_forall, not_lt] at hminor
    rcases hminor with ⟨c₀, hc₀, hdist⟩
    have hmem : θ ∈ Set.Icc (c₀ - Δ) (c₀ + Δ) := by
      rw [Set.mem_Icc]
      rcases abs_le.1 hdist with ⟨h1, h2⟩
      constructor <;> linarith
    have hMle : ‖M θ‖ ≤ 1 := hM1 θ hθ
    have h1 : ‖F θ‖ * ‖G θ‖ * ‖M θ‖ ≤ ‖F θ‖ * ‖G θ‖ := by
      calc
        ‖F θ‖ * ‖G θ‖ * ‖M θ‖ ≤ ‖F θ‖ * ‖G θ‖ * 1 :=
          mul_le_mul_of_nonneg_left hMle hFG0
        _ = ‖F θ‖ * ‖G θ‖ := mul_one _
    have hind : (Set.Icc (c₀ - Δ) (c₀ + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ =
        ‖F θ‖ * ‖G θ‖ := Set.indicator_of_mem hmem _
    have hsingle : ‖F θ‖ * ‖G θ‖ ≤ ∑ c ∈ centers,
        (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
      rw [← hind]
      exact Finset.single_le_sum (fun c _ => hInd0 c) hc₀
    have hε0 : 0 ≤ ε * (‖F θ‖ * ‖G θ‖) := mul_nonneg hε hFG0
    linarith

lemma arc_bound_proof
    (F G M : ℝ → ℂ) (centers : Finset ℝ) (Δ A B E ε : ℝ)
    (hF : Continuous F) (hG : Continuous G) (hM : Continuous M)
    (hΔ : 0 ≤ Δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hIntA : (∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 2) ≤ A)
    (hIntB : (∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) ≤ B)
    (hM1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖M θ‖ ≤ 1)
    (hMε : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ c ∈ centers, Δ < |θ - c|) → ‖M θ‖ ≤ ε)
    (hIntE : ∀ c ∈ centers, (∫ θ in (c - Δ)..(c + Δ), ‖F θ‖ ^ 2) ≤ E) :
    ‖∫ θ in (0 : ℝ)..1, star (F θ) * G θ * M θ‖ ≤
      ε * Real.sqrt A * Real.sqrt B +
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hle01 : (0 : ℝ) ≤ 1 := by norm_num
  have hFGM_cont : Continuous (fun θ => star (F θ) * G θ * M θ) := by fun_prop
  have hFG_cont : Continuous (fun θ => ‖F θ‖ * ‖G θ‖) := by fun_prop
  have hF2_cont : Continuous (fun θ => ‖F θ‖ ^ 2) := by fun_prop
  have hG2_cont : Continuous (fun θ => ‖G θ‖ ^ 2) := by fun_prop
  have hFGM_int : Integrable (fun θ => ‖star (F θ) * G θ * M θ‖) μ :=
    hFGM_cont.norm.integrableOn_Ioc
  have hFG_int : Integrable (fun θ => ‖F θ‖ * ‖G θ‖) μ :=
    hFG_cont.integrableOn_Ioc
  have hArc_int : ∀ c ∈ centers,
      Integrable ((Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖)) μ := by
    intro c _hc
    exact hFG_cont.integrableOn_Ioc.indicator measurableSet_Icc
  have hSum_int : Integrable (fun θ => ∑ c ∈ centers,
      (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) μ :=
    integrable_finsetSum centers hArc_int
  have hRhs_int : Integrable (fun θ =>
      ε * (‖F θ‖ * ‖G θ‖) + ∑ c ∈ centers,
        (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) μ :=
    (hFG_int.const_mul ε).add hSum_int
  have hdom : (fun θ => ‖star (F θ) * G θ * M θ‖) ≤ᵐ[μ]
      fun θ => ε * (‖F θ‖ * ‖G θ‖) + ∑ c ∈ centers,
        (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact major_minor_pointwise_bound F G M centers Δ ε θ hε (Set.Ioc_subset_Icc_self hθ) hM1 hMε
  have hGlobalCS : (∫ θ, ‖F θ‖ * ‖G θ‖ ∂μ) ≤ Real.sqrt A * Real.sqrt B := by
    refine integral_mul_le_sqrt_mul_sqrt μ (fun θ => ‖F θ‖) (fun θ => ‖G θ‖) A B
      hA hB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hF2_cont.integrableOn_Ioc hG2_cont.integrableOn_Ioc hFG_int ?_ ?_
    · simpa [μ, intervalIntegral.integral_of_le hle01] using hIntA
    · simpa [μ, intervalIntegral.integral_of_le hle01] using hIntB
  have hSumBound : (∫ θ, (∑ c ∈ centers,
      (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) ∂μ) ≤
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
    rw [integral_finsetSum centers hArc_int]
    calc
      (∑ c ∈ centers, ∫ θ, (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ ∂μ) ≤
        ∑ _c ∈ centers, Real.sqrt E * Real.sqrt B := by
          apply Finset.sum_le_sum
          intro c hc
          exact arc_local_cs F G c Δ B E hF hG hΔ hB hE hIntB (hIntE c hc)
      _ = (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
          simp [mul_assoc]
  calc
    ‖∫ θ in (0 : ℝ)..1, star (F θ) * G θ * M θ‖ =
        ‖∫ θ, star (F θ) * G θ * M θ ∂μ‖ := by
      rw [intervalIntegral.integral_of_le hle01]
    _ ≤ ∫ θ, ‖star (F θ) * G θ * M θ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ, (ε * (‖F θ‖ * ‖G θ‖) + ∑ c ∈ centers,
          (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) ∂μ :=
      integral_mono_ae hFGM_int hRhs_int hdom
    _ = ε * (∫ θ, ‖F θ‖ * ‖G θ‖ ∂μ) +
        ∫ θ, (∑ c ∈ centers,
          (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) ∂μ := by
      rw [integral_add (hFG_int.const_mul ε) hSum_int, integral_const_mul]
    _ ≤ ε * (Real.sqrt A * Real.sqrt B) +
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
      exact add_le_add (mul_le_mul_of_nonneg_left hGlobalCS hε) hSumBound
    _ = ε * Real.sqrt A * Real.sqrt B +
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by ring

theorem FourierArcTask_proof : Erdos821.P5Core.FourierArcTask :=
  ⟨shift_correlation_proof, parseval_proof, arc_bound_proof⟩


end Erdos821.P5FourierArcProof

namespace Erdos821.P5Core

theorem FourierArcTask_proof : FourierArcTask :=
  Erdos821.P5FourierArcProof.FourierArcTask_proof


end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ShiftTwoTasks
section
set_option autoImplicit false

namespace Erdos821.P5Core

/-- Insert the proved Fourier arc and square tasks into the exact P5
package signature. Only the minor adapter and marked energy remain. -/
theorem shifted_cancellation_of_two_tasks
    (hadapter : ComparisonMinorArcAdapterTask) (henergy : MarkedEndpointEnergyTask) :
    Erdos821.Blueprint.shifted_cancellation_statement :=
  shifted_cancellation_of_remaining_tasks FourierArcTask_proof hadapter henergy

/-- The standalone frozen shift type with the proved P1, P2 and P4
packages, leaving P3 explicit until its final input is delivered. -/
theorem lifted_shift_of_two_tasks
    (ht : Blueprint.TransferenceInputs) (hadapter : ComparisonMinorArcAdapterTask)
    (henergy : MarkedEndpointEnergyTask) : Erdos821.Blueprint.Analytic.lifted_shift_statement :=
  shifted_cancellation_of_two_tasks hadapter henergy Blueprint.classical_inputs
    (Blueprint.sieve_inputs_proof Blueprint.classical_inputs) ht
    (Blueprint.ideal_inputs_proof Blueprint.classical_inputs)

end Erdos821.P5Core

end

-- Source module Erdos821.P5MinorAdapter.FreeTuple
section
set_option autoImplicit false

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0

namespace Erdos821.P5Madapt
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

local instance graphPrimeFintype {G : Blueprint.Graph.PrimeGroups} (g : G.Group) :
    Fintype (G.Prime g) := by
  change Fintype {p : ℕ // p ∈ G.primes g}
  exact Fintype.ofFinset (G.primes g) (fun _ => Iff.rfl)

variable {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
variable (ν : Pattern G J ell m) (block : G.BigGroup → Bool)

local instance adapterTupleFintype (k : G.Group → ℕ) :
    Fintype (Blueprint.Analytic.Tuple (Erdos821.P4Probe.analyticGroups G) k) :=
  inferInstanceAs (Fintype (∀ g : G.Group, Fin (k g) → G.Prime g))

abbrev sideCoordinates (side : Bool) (g : G.BigGroup) : Finset (Fin J) :=
  Erdos821.P4Probe.patternAuxCoordinates ν block side g

abbrev sideCounts (side : Bool) : Fin G.count → ℕ :=
  Erdos821.P4Probe.selectedCounts (sideCoordinates ν block side)

abbrev SidePartial (side : Bool) :=
  Erdos821.P4Probe.BigRowPartial (sideCoordinates ν block side)

def sidePartial (side : Bool) (u : Erdos821.P5Core.FreeDraw ν) : SidePartial ν block side :=
  fun g i => by
    have hi : i.val ∈ ν.changed g.val := by
      by_cases hb : block g = side
      · simpa [sideCoordinates, Erdos821.P4Probe.patternAuxCoordinates, hb] using i.property
      · have hiEmpty : i.val ∈ (∅ : Finset (Fin J)) := by
          simpa [sideCoordinates, Erdos821.P4Probe.patternAuxCoordinates, hb] using i.property
        simp at hiEmpty
    exact u ⟨g.val, ⟨i.val, hi⟩⟩

def sideTuple (side : Bool) (u : Erdos821.P5Core.FreeDraw ν) :
    Blueprint.Analytic.Tuple (Erdos821.P4Probe.analyticGroups G)
      (sideCounts ν block side) :=
  Erdos821.P4Probe.rowPartialTuple (sideCoordinates ν block side)
    (sidePartial ν block side u)

theorem sideTuple_product (side : Bool) (u : Erdos821.P5Core.FreeDraw ν) :
    Blueprint.Analytic.product (Erdos821.P4Probe.analyticGroups G)
      (sideCounts ν block side) (sideTuple ν block side u) =
      ∏ g : G.BigGroup, ∏ i : {i // i ∈ sideCoordinates ν block side g},
        (sidePartial ν block side u g i).val := by
  exact Erdos821.P4Probe.rowPartialTuple_product _ _

theorem sideTuple_weight (side : Bool) (u : Erdos821.P5Core.FreeDraw ν) :
    Blueprint.Analytic.tupleWeight (Erdos821.P4Probe.analyticGroups G)
      (sideCounts ν block side) (sideTuple ν block side u) =
      ∏ g : G.BigGroup, ∏ i : {i // i ∈ sideCoordinates ν block side g},
        G.mu g.val (sidePartial ν block side u g i) := by
  exact Erdos821.P4Probe.rowPartialTuple_weight _ _

theorem sideTuple_product_eq (side : Bool) (u : Erdos821.P5Core.FreeDraw ν) :
    Blueprint.Analytic.product (Erdos821.P4Probe.analyticGroups G)
      (sideCounts ν block side) (sideTuple ν block side u) =
      Erdos821.P5Core.comparisonFreeProduct ν block side u := by
  rw [sideTuple_product]
  unfold Erdos821.P5Core.comparisonFreeProduct
  apply Finset.prod_congr rfl
  intro g _
  by_cases hb : block g = side
  · let f : Fin J → ℕ := fun i =>
      if hi : block g = side ∧ i ∈ ν.changed g.val then
        (u ⟨g.val, ⟨i, hi.2⟩⟩).val else 1
    have h1 : (∏ i : {i // i ∈ sideCoordinates ν block side g},
        (sidePartial ν block side u g i).val) =
        ∏ i : {i // i ∈ sideCoordinates ν block side g}, f i.val := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : i.val ∈ ν.changed g.val := by
        simpa [sideCoordinates, Erdos821.P4Probe.patternAuxCoordinates, hb] using i.property
      have hcond : block g = side ∧ i.val ∈ ν.changed g.val := ⟨hb, hi⟩
      dsimp [f, sidePartial]
      rw [dite_eq_left hcond]
    rw [h1, Finset.prod_coe_sort (sideCoordinates ν block side g) f]
    have hcoord : sideCoordinates ν block side g = ν.changed g.val := by
      simp [sideCoordinates, Erdos821.P4Probe.patternAuxCoordinates, hb]
    rw [hcoord]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have hcond : ¬(block g = side ∧ i ∈ ν.changed g.val) := fun h => hi h.2
    dsimp [f]
    exact dite_eq_right hcond
  · have hL : (∏ i : {i // i ∈ sideCoordinates ν block side g},
        (sidePartial ν block side u g i).val) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      have hiEmpty : i.val ∈ (∅ : Finset (Fin J)) := by
        simpa [sideCoordinates, Erdos821.P4Probe.patternAuxCoordinates, hb] using i.property
      exact False.elim (Finset.notMem_empty _ hiEmpty)
    have hR : (∏ i : Fin J,
        if hi : block g = side ∧ i ∈ ν.changed g.val then
          (u ⟨g.val, ⟨i, hi.2⟩⟩).val else 1) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      have hcond : ¬(block g = side ∧ i ∈ ν.changed g.val) := fun h => hb h.1
      exact dite_eq_right hcond
    rw [hL, hR]

theorem sideTuple_freeRestriction (side : Bool) (u : G.Aux J) :
    sideTuple ν block side (Erdos821.P5Core.freeRestriction ν u) =
      Erdos821.P4Probe.selectedAuxTuple ν block side
        (fun g i => u g.val i) := by
  rfl

theorem sum_univ_fintype_irrel {α : Type*} (s t : Fintype α) (f : α → ℂ) :
    Finset.sum (@Finset.univ α s) f = Finset.sum (@Finset.univ α t) f := by
  classical
  have h : (@Finset.univ α s) = (@Finset.univ α t) := by
    ext a
    simp
  exact congrArg (fun s : Finset α => Finset.sum s f) h

def groupRows (J : ℕ) (g : G.Group) := Fin J → G.Prime g

local instance groupRowsFintype (J : ℕ) (g : G.Group) : Fintype (groupRows J g) :=
  inferInstanceAs (Fintype (Fin J → G.Prime g))

def fullRowWeight (J : ℕ) (g : G.Group) (a : groupRows J g) : ℝ :=
  ∏ i : Fin J, G.mu g (a i)

def bigGroupSubtypeEquiv : {g : G.Group // g ∈ G.bigGroups} ≃ G.BigGroup where
  toFun g := ⟨g.val, by simpa [PrimeGroups.bigGroups] using g.property⟩
  invFun g := ⟨g.val, by simp [PrimeGroups.bigGroups, g.property]⟩
  left_inv g := by apply Subtype.ext; rfl
  right_inv g := by apply Subtype.ext; rfl

def partialBigAuxEquiv :
    Erdos821.P4Probe.PartialSample G.bigGroups (groupRows (G := G) J) ≃ G.BigAux J where
  toFun a := fun g => a ((bigGroupSubtypeEquiv (G := G)).symm g)
  invFun z := fun g => z (bigGroupSubtypeEquiv (G := G) g)
  left_inv a := by
    funext g
    rfl
  right_inv z := by
    funext g
    rfl

theorem partialBigAuxEquiv_auxRestriction (u : G.Aux J) :
    partialBigAuxEquiv (G := G) (J := J)
        (fun g : {g : G.Group // g ∈ G.bigGroups} => u g.val) =
      (fun (g : G.BigGroup) (i : Fin J) => u g.val i) := by
  funext g i
  rfl

theorem partialBigAuxEquiv_weight
    (a : Erdos821.P4Probe.PartialSample G.bigGroups (groupRows (G := G) J)) :
    Erdos821.P4Probe.partialProductWeight (fullRowWeight (G := G) J)
        G.bigGroups a =
      Blueprint.Graph.Pattern.bigAuxMass ν (partialBigAuxEquiv (G := G) (J := J) a) := by
  unfold Erdos821.P4Probe.partialProductWeight fullRowWeight
    Blueprint.Graph.Pattern.bigAuxMass
  apply Fintype.prod_equiv (bigGroupSubtypeEquiv (G := G))
  intro g
  change (∏ i : Fin J, G.mu g.val (a g i)) =
    ∏ i : Fin J, G.mu g.val
      (a ((bigGroupSubtypeEquiv (G := G)).symm (bigGroupSubtypeEquiv (G := G) g)) i)
  apply Finset.prod_congr rfl
  intro i _
  have he : (bigGroupSubtypeEquiv (G := G)).symm
      (bigGroupSubtypeEquiv (G := G) g) = g := by
    apply Subtype.ext
    rfl
  cases he
  rfl

theorem fullRowWeight_sum (hV : ∀ g : G.Group, 0 < G.V g) (g : G.Group) :
    (∑ a : groupRows J g, fullRowWeight J g a) = 1 := by
  calc
    _ = ∏ i : Fin J, ∑ p : G.Prime g, G.mu g p := by
      unfold fullRowWeight
      exact (Fintype.prod_sum (fun _ : Fin J => fun p : G.Prime g => G.mu g p)).symm
    _ = 1 := by
      apply Finset.prod_eq_one
      intro i _
      exact Erdos821.P5Core.group_law_sum G g (ne_of_gt (hV g))

theorem freeDraw_pair_expect (hV : ∀ g : G.Group, 0 < G.V g)
    (H : Blueprint.Analytic.Tuple (Erdos821.P4Probe.analyticGroups G)
          (sideCounts ν block false) →
        Blueprint.Analytic.Tuple (Erdos821.P4Probe.analyticGroups G)
          (sideCounts ν block true) → ℂ) :
    (∑ u : Erdos821.P5Core.FreeDraw ν,
        (Erdos821.P5Core.freeDrawLaw ν u : ℂ) *
          H (sideTuple ν block false u) (sideTuple ν block true u)) =
      ∑ a : Blueprint.Analytic.Tuple (Erdos821.P4Probe.analyticGroups G)
          (sideCounts ν block false),
        ∑ b : Blueprint.Analytic.Tuple (Erdos821.P4Probe.analyticGroups G)
            (sideCounts ν block true),
          ((Blueprint.Analytic.tupleWeight (Erdos821.P4Probe.analyticGroups G)
              (sideCounts ν block false) a *
            Blueprint.Analytic.tupleWeight (Erdos821.P4Probe.analyticGroups G)
              (sideCounts ν block true) b : ℝ) : ℂ) * H a b := by
  let Hbig : G.BigAux J → ℂ := fun z =>
    H (Erdos821.P4Probe.selectedAuxTuple ν block false z)
      (Erdos821.P4Probe.selectedAuxTuple ν block true z)
  let Hpartial :
      Erdos821.P4Probe.PartialSample G.bigGroups (groupRows (G := G) J) → ℂ :=
    fun a => Hbig (partialBigAuxEquiv (G := G) (J := J) a)
  let Hfree : Erdos821.P5Core.FreeDraw ν → ℂ := fun u =>
    H (sideTuple ν block false u) (sideTuple ν block true u)
  let Hfull : G.Aux J → ℂ := fun u => Hfree (Erdos821.P5Core.freeRestriction ν u)
  have hfree := Erdos821.P5Core.sum_auxMass_free ν
    (fun g => (hV g).ne') Hfree
  have hrows (g : G.Group) :
      (∑ a : groupRows J g, fullRowWeight J g a) = 1 :=
    fullRowWeight_sum (G := G) (J := J) hV g
  have hpartial := Erdos821.P4Probe.partial_expectation_complex
    (fullRowWeight J) hrows G.bigGroups Hpartial
  have hpartialAux :
      (∑ u : G.Aux J, (ν.auxMass u : ℂ) * Hfull u) =
        ∑ a : Erdos821.P4Probe.PartialSample G.bigGroups (groupRows (G := G) J),
          (Erdos821.P4Probe.partialProductWeight
            (fullRowWeight J) G.bigGroups a : ℂ) *
            Hpartial a := by
    calc
      _ = ∑ u : G.Aux J,
          (Erdos821.P4Probe.productWeight (fullRowWeight J) u : ℂ) *
            Hpartial (fun g => u g.val) := by
        apply Finset.sum_congr rfl
        intro u _
        have hmass : ν.auxMass u =
            Erdos821.P4Probe.productWeight (fullRowWeight J) u := rfl
        have htest : Hfull u = Hpartial (fun g => u g.val) := by
          dsimp [Hfull, Hfree, Hpartial, Hbig]
          rw [partialBigAuxEquiv_auxRestriction]
          simp only [sideTuple_freeRestriction]
        rw [hmass, htest]
      _ = _ := by
        exact (sum_univ_fintype_irrel _ _
          (fun y : G.Aux J =>
            (Erdos821.P4Probe.productWeight (fullRowWeight J) y : ℂ) *
              Hpartial (fun g => y g.val))).trans
          (hpartial.trans (sum_univ_fintype_irrel _ _
            (fun a =>
              (Erdos821.P4Probe.partialProductWeight
                (fullRowWeight J) G.bigGroups a : ℂ) * Hpartial a)))
  have hbig :
      (∑ a : Erdos821.P4Probe.PartialSample G.bigGroups (groupRows (G := G) J),
          (Erdos821.P4Probe.partialProductWeight
            (fullRowWeight J) G.bigGroups a : ℂ) *
            Hpartial a) =
        ∑ z : G.BigAux J, (Blueprint.Graph.Pattern.bigAuxMass ν z : ℂ) * Hbig z := by
    apply Fintype.sum_equiv (partialBigAuxEquiv (G := G) (J := J))
    intro a
    rw [partialBigAuxEquiv_weight]
  calc
    _ = ∑ u : G.Aux J, (ν.auxMass u : ℂ) * Hfull u := hfree.symm
    _ = ∑ z : G.BigAux J, (Blueprint.Graph.Pattern.bigAuxMass ν z : ℂ) * Hbig z := by
      rw [hpartialAux, hbig]
    _ = _ := Erdos821.P4Probe.bigAux_selected_pair_expect ν block hV H

theorem sideCounts_bigSlots (side : Bool)
    (hne : ∃ g : G.BigGroup, block g = side ∧ (ν.changed g.val).Nonempty) :
    Blueprint.Analytic.bigSlots (Erdos821.P4Probe.analyticGroups G)
      (sideCounts ν block side) m := by
  rcases hne with ⟨g, hblock, hchanged⟩
  have hpos : 0 < sideCounts ν block side g.val := by
    simp [sideCounts, P4Probe.selectedCounts, sideCoordinates,
      P4Probe.patternAuxCoordinates, g.property, hblock,
      Finset.card_pos.mpr hchanged]
  refine ⟨?_, ?_⟩
  · exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun g _ => Nat.zero_le _) (Finset.mem_univ _))
  · intro (g' : G.Group)
    constructor
    · by_cases hbig : G.big g' = true
      · unfold sideCounts P4Probe.selectedCounts sideCoordinates
        simp only [hbig, ↓reduceDIte]
        by_cases hb : block ⟨g', hbig⟩ = side
        · simp [P4Probe.patternAuxCoordinates, hb]
          exact ν.bound g'
        · simp [P4Probe.patternAuxCoordinates, hb]
      · simp [sideCounts, P4Probe.selectedCounts, hbig]
    · intro hs
      change g' ∈ G.smallGroups at hs
      have hiff : g' ∈ G.smallGroups ↔ G.big g' = false :=
        Finset.mem_filter.trans (by simp only [Finset.mem_univ, true_and])
      have hsmall : G.big g' = false := hiff.mp hs
      simp [sideCounts, P4Probe.selectedCounts, hsmall]

theorem analyticGroups_graph (G : Blueprint.Analytic.PrimeGroups) :
    Erdos821.P4Probe.analyticGroups G.graph = G := by
  cases G with
  | mk size primes small prime disjoint =>
    dsimp [Erdos821.P4Probe.analyticGroups, Blueprint.Analytic.PrimeGroups.graph]
    congr 1
    exact Blueprint.Analytic.graph_small ⟨size, primes, small, prime, disjoint⟩

end Erdos821.P5Madapt

end
end

-- Source module Erdos821.P5MinorAdapter.Proof
section
set_option autoImplicit false

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
open Filter
set_option maxHeartbeats 0

namespace Erdos821.P5Madapt
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

attribute [local instance] graphPrimeFintype adapterTupleFintype

theorem mu_sum (G : Blueprint.Analytic.PrimeGroups) (g : Fin G.size)
    (hmass : 0 < Blueprint.Analytic.mass G g) :
    (∑ p : Blueprint.Analytic.Label G g, Blueprint.Analytic.mu G g p.val) = 1 := by
  have hne : Blueprint.Analytic.mass G g ≠ 0 := ne_of_gt hmass
  have h1 : (∑ p : Blueprint.Analytic.Label G g, Blueprint.Analytic.mu G g p.val) =
      ∑ p ∈ G.primes g, Blueprint.Analytic.mu G g p :=
    Finset.sum_coe_sort (G.primes g) (fun p => Blueprint.Analytic.mu G g p)
  rw [h1]
  unfold Blueprint.Analytic.mu Blueprint.Analytic.mass
  have h2 : ∀ p ∈ G.primes g,
      1 / ((∑ q ∈ G.primes g, 1 / (q : ℝ)) * (p : ℝ)) =
      (∑ q ∈ G.primes g, 1 / (q : ℝ))⁻¹ * (1 / (p : ℝ)) := by
    intro p _
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hne

theorem tupleWeight_sum (G : Blueprint.Analytic.PrimeGroups) (k : Fin G.size → ℕ)
    (hmass : ∀ g, 0 < Blueprint.Analytic.mass G g) :
    (∑ z : Blueprint.Analytic.Tuple G k, Blueprint.Analytic.tupleWeight G k z) = 1 := by
  unfold Blueprint.Analytic.tupleWeight
  trans ∏ g : Fin G.size, ∑ z : Fin (k g) → Blueprint.Analytic.Label G g,
    ∏ j : Fin (k g), Blueprint.Analytic.mu G g (z j).val
  · exact (Fintype.prod_sum (fun (g : Fin G.size)
      (z : Fin (k g) → Blueprint.Analytic.Label G g) =>
      ∏ j : Fin (k g), Blueprint.Analytic.mu G g (z j).val)).symm
  apply Finset.prod_eq_one
  intro g _
  trans ∏ _j : Fin (k g), ∑ p : Blueprint.Analytic.Label G g,
    Blueprint.Analytic.mu G g p.val
  · exact (Fintype.prod_sum (fun (_j : Fin (k g))
      (p : Blueprint.Analytic.Label G g) => Blueprint.Analytic.mu G g p.val)).symm
  · apply Finset.prod_eq_one
    intro _ _
    exact mu_sum G g (hmass g)

theorem tupleWeight_nonneg (G : Blueprint.Analytic.PrimeGroups) (k : Fin G.size → ℕ)
    (z : Blueprint.Analytic.Tuple G k) :
    0 ≤ Blueprint.Analytic.tupleWeight G k z :=
  Erdos821.S34.Proofs.tupleWeight_nonneg (Erdos821.S34Core.coreGroups G) k z

theorem tupleNorm_sq_le_one (G : Blueprint.Analytic.PrimeGroups) (k : Fin G.size → ℕ)
    (hmass : ∀ g, 0 < Blueprint.Analytic.mass G g)
    (f : Blueprint.Analytic.Tuple G k → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    (Blueprint.Analytic.tupleNorm G k f) ^ 2 ≤ 1 := by
  have hsq : (Blueprint.Analytic.tupleNorm G k f) ^ 2 =
      ∑ z, Blueprint.Analytic.tupleWeight G k z * ‖f z‖ ^ 2 :=
    Erdos821.S34.Proofs.tupleNorm_sq (Erdos821.S34Core.coreGroups G) k f
  rw [hsq, ← tupleWeight_sum G k hmass]
  apply Finset.sum_le_sum
  intro z _
  have hfz : ‖f z‖ ^ 2 ≤ 1 := by
    nlinarith [hf z, norm_nonneg (f z)]
  exact mul_le_of_le_one_right (tupleWeight_nonneg G k z) hfz

def cellTupleTest (G' : Blueprint.Analytic.PrimeGroups) (k : Fin G'.size → ℕ)
    (h : ℝ) (j : ℤ) (f : ℕ → ℂ) (z : Blueprint.Analytic.Tuple G' k) : ℂ :=
  if Blueprint.Analytic.cell h (Blueprint.Analytic.product G' k z) = j then
    f (Blueprint.Analytic.product G' k z)
  else 0

theorem cellTupleTest_norm_le (G' : Blueprint.Analytic.PrimeGroups) (k : Fin G'.size → ℕ)
    (h : ℝ) (j : ℤ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (z : Blueprint.Analytic.Tuple G' k) :
    ‖cellTupleTest G' k h j f z‖ ≤ 1 := by
  unfold cellTupleTest
  split_ifs
  · exact hf _
  · simp

def cellProductSupport (G' : Blueprint.Analytic.PrimeGroups) (k : Fin G'.size → ℕ)
    (h : ℝ) (j : ℤ) : Finset ℕ :=
  (Finset.univ.image (Blueprint.Analytic.product G' k)).filter
    (fun n => Blueprint.Analytic.cell h n = j)

def cellIntSupport (G' : Blueprint.Analytic.PrimeGroups) (k : Fin G'.size → ℕ)
    (h : ℝ) (j : ℤ) : Finset ℤ :=
  (cellProductSupport G' k h j).map ⟨Nat.cast, Nat.cast_injective⟩

def collapsedIntCoeff (G' : Blueprint.Analytic.PrimeGroups) (k : Fin G'.size → ℕ)
    (h : ℝ) (j : ℤ) (f : ℕ → ℂ) (n : ℤ) : ℂ :=
  Blueprint.Analytic.collapse G' k (cellTupleTest G' k h j f) n.toNat

theorem tuple_product_pos (G' : Blueprint.Analytic.PrimeGroups) (k : Fin G'.size → ℕ)
    (z : Blueprint.Analytic.Tuple G' k) :
    0 < Blueprint.Analytic.product G' k z := by
  unfold Blueprint.Analytic.product
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact (G'.prime g (z g i).val (z g i).property).pos

theorem mem_cellProductSupport_pos_and_cell (G' : Blueprint.Analytic.PrimeGroups)
    (k : Fin G'.size → ℕ) (h : ℝ) (j : ℤ) {n : ℕ}
    (hn : n ∈ cellProductSupport G' k h j) :
    0 < n ∧ Blueprint.Analytic.cell h n = j := by
  rcases Finset.mem_filter.mp hn with ⟨himg, hcell⟩
  rcases Finset.mem_image.mp himg with ⟨z, _, rfl⟩
  exact ⟨tuple_product_pos G' k z, hcell⟩

theorem mem_cellIntSupport_bounds (G' : Blueprint.Analytic.PrimeGroups)
    (k : Fin G'.size → ℕ) (h : ℝ) (hh : 0 < h) (hexp : Real.exp h ≤ 2)
    (j : ℤ) {m : ℤ} (hm : m ∈ cellIntSupport G' k h j) :
    Erdos821.P5Core.comparisonCellScale h j ≤ (m : ℝ) ∧
      (m : ℝ) ≤ 2 * Erdos821.P5Core.comparisonCellScale h j := by
  rcases Finset.mem_map.mp hm with ⟨n, hn, rfl⟩
  change ((n : ℤ) : ℝ) ≥ _ ∧ _
  obtain ⟨hpos, hcell⟩ := mem_cellProductSupport_pos_and_cell G' k h j hn
  obtain ⟨hlo, hhi⟩ := Erdos821.P5Core.comparisonCellScale_bounds h hh n hpos
  rw [hcell] at hlo hhi
  simp only [Function.Embedding.coeFn_mk, Int.cast_natCast]
  refine ⟨hlo, hhi.le.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hexp (Erdos821.P5Core.comparisonCellScale_pos h j).le

theorem collapse_sum_eq_tuple_sum (G' : Blueprint.Analytic.PrimeGroups)
    (k : Fin G'.size → ℕ) (h : ℝ) (j : ℤ) (f : ℕ → ℂ) (Φ : ℕ → ℂ) :
    (∑ n ∈ cellProductSupport G' k h j,
        Blueprint.Analytic.collapse G' k (cellTupleTest G' k h j f) n * Φ n) =
      ∑ z : Blueprint.Analytic.Tuple G' k,
        (Blueprint.Analytic.tupleWeight G' k z : ℂ) *
          cellTupleTest G' k h j f z * Φ (Blueprint.Analytic.product G' k z) := by
  unfold Blueprint.Analytic.collapse Blueprint.Analytic.expect
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have hite : (∑ n ∈ cellProductSupport G' k h j,
      (Blueprint.Analytic.tupleWeight G' k z : ℂ) *
        (if Blueprint.Analytic.product G' k z = n then cellTupleTest G' k h j f z else 0) *
        Φ n) =
      ∑ n ∈ cellProductSupport G' k h j,
        if Blueprint.Analytic.product G' k z = n then
          (Blueprint.Analytic.tupleWeight G' k z : ℂ) * cellTupleTest G' k h j f z * Φ n
        else 0 := by
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> ring
  rw [hite, Finset.sum_ite_eq]
  by_cases hcell : Blueprint.Analytic.cell h (Blueprint.Analytic.product G' k z) = j
  · have hmem : Blueprint.Analytic.product G' k z ∈ cellProductSupport G' k h j := by
      unfold cellProductSupport
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩, hcell⟩
    rw [ite_eq_left hmem]
  · have hzero : cellTupleTest G' k h j f z = 0 := by
      unfold cellTupleTest
      exact ite_eq_right hcell
    rw [hzero]
    simp

theorem comparisonMultiplier_eq_int_bilinear {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (block : G.BigGroup → Bool)
    (h : ℝ) (j : ℤ × ℤ) (fA fB : ℕ → ℂ) (k : ℤ) (θ : ℝ)
    (hV : ∀ g : G.Group, 0 < G.V g) :
    let G' := Erdos821.P4Probe.analyticGroups G
    let kA : Fin G'.size → ℕ := sideCounts ν block false
    let kB : Fin G'.size → ℕ := sideCounts ν block true
    Erdos821.P5Core.comparisonMultiplier ν block h j fA fB k θ =
      ∑ n ∈ cellIntSupport G' kA h j.1,
        ∑ v ∈ cellIntSupport G' kB h j.2,
          collapsedIntCoeff G' kA h j.1 fA n *
          collapsedIntCoeff G' kB h j.2 fB v *
          Blueprint.Analytic.e (-(k : ℝ) * θ * n * v) := by
  intro G' kA kB
  have hmap :
      (∑ n ∈ cellIntSupport G' kA h j.1,
        ∑ v ∈ cellIntSupport G' kB h j.2,
          collapsedIntCoeff G' kA h j.1 fA n *
          collapsedIntCoeff G' kB h j.2 fB v *
          Blueprint.Analytic.e (-(k : ℝ) * θ * n * v)) =
      ∑ n ∈ cellProductSupport G' kA h j.1,
        ∑ v ∈ cellProductSupport G' kB h j.2,
          Blueprint.Analytic.collapse G' kA (cellTupleTest G' kA h j.1 fA) n *
          Blueprint.Analytic.collapse G' kB (cellTupleTest G' kB h j.2 fB) v *
          Blueprint.Analytic.e (-(k : ℝ) * θ * (n : ℝ) * (v : ℝ)) := by
    unfold cellIntSupport collapsedIntCoeff
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Function.Embedding.coeFn_mk, Int.toNat_natCast, Int.cast_natCast]
  rw [hmap]
  have hcollapse :
      (∑ n ∈ cellProductSupport G' kA h j.1,
        ∑ v ∈ cellProductSupport G' kB h j.2,
          Blueprint.Analytic.collapse G' kA (cellTupleTest G' kA h j.1 fA) n *
          Blueprint.Analytic.collapse G' kB (cellTupleTest G' kB h j.2 fB) v *
          Blueprint.Analytic.e (-(k : ℝ) * θ * (n : ℝ) * (v : ℝ))) =
      ∑ zA : Blueprint.Analytic.Tuple G' kA,
        ∑ zB : Blueprint.Analytic.Tuple G' kB,
          ((Blueprint.Analytic.tupleWeight G' kA zA *
            Blueprint.Analytic.tupleWeight G' kB zB : ℝ) : ℂ) *
            (cellTupleTest G' kA h j.1 fA zA *
             cellTupleTest G' kB h j.2 fB zB *
             Blueprint.Analytic.e (-(k : ℝ) * θ *
               (Blueprint.Analytic.product G' kA zA : ℝ) *
               (Blueprint.Analytic.product G' kB zB : ℝ))) := by
    have hinner (n : ℕ) :
        (∑ v ∈ cellProductSupport G' kB h j.2,
          Blueprint.Analytic.collapse G' kA (cellTupleTest G' kA h j.1 fA) n *
          Blueprint.Analytic.collapse G' kB (cellTupleTest G' kB h j.2 fB) v *
          Blueprint.Analytic.e (-(k : ℝ) * θ * (n : ℝ) * (v : ℝ))) =
        Blueprint.Analytic.collapse G' kA (cellTupleTest G' kA h j.1 fA) n *
          ∑ zB : Blueprint.Analytic.Tuple G' kB,
            (Blueprint.Analytic.tupleWeight G' kB zB : ℂ) *
              cellTupleTest G' kB h j.2 fB zB *
              Blueprint.Analytic.e (-(k : ℝ) * θ * (n : ℝ) *
                (Blueprint.Analytic.product G' kB zB : ℝ)) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, collapse_sum_eq_tuple_sum G' kB h j.2 fB]
      simp_rw [mul_assoc]
      rfl
    simp_rw [hinner]
    rw [collapse_sum_eq_tuple_sum G' kA h j.1 fA]
    apply Finset.sum_congr rfl
    intro zA _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro zB _
    push_cast
    ring
  rw [hcollapse]
  let H : Blueprint.Analytic.Tuple G' kA → Blueprint.Analytic.Tuple G' kB → ℂ :=
    fun zA zB =>
      cellTupleTest G' kA h j.1 fA zA *
      cellTupleTest G' kB h j.2 fB zB *
      Blueprint.Analytic.e (-(k : ℝ) * θ *
        (Blueprint.Analytic.product G' kA zA : ℝ) *
        (Blueprint.Analytic.product G' kB zB : ℝ))
  have hpair := freeDraw_pair_expect ν block hV H
  have hpair' :
      (∑ zA : Blueprint.Analytic.Tuple G' kA,
        ∑ zB : Blueprint.Analytic.Tuple G' kB,
          ((Blueprint.Analytic.tupleWeight G' kA zA *
            Blueprint.Analytic.tupleWeight G' kB zB : ℝ) : ℂ) * H zA zB) =
      ∑ u : Erdos821.P5Core.FreeDraw ν,
        (Erdos821.P5Core.freeDrawLaw ν u : ℂ) *
          H (sideTuple ν block false u) (sideTuple ν block true u) :=
    hpair.symm
  change Erdos821.P5Core.comparisonMultiplier ν block h j fA fB k θ =
    ∑ zA : Blueprint.Analytic.Tuple G' kA,
      ∑ zB : Blueprint.Analytic.Tuple G' kB,
        ((Blueprint.Analytic.tupleWeight G' kA zA *
          Blueprint.Analytic.tupleWeight G' kB zB : ℝ) : ℂ) * H zA zB
  rw [hpair']
  unfold Erdos821.P5Core.comparisonMultiplier
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  dsimp [H, cellTupleTest]
  rw [sideTuple_product_eq ν block false u, sideTuple_product_eq ν block true u]
  by_cases hA : Blueprint.Analytic.cell h (Erdos821.P5Core.comparisonFreeProduct ν block false u) = j.1 <;>
    by_cases hB : Blueprint.Analytic.cell h (Erdos821.P5Core.comparisonFreeProduct ν block true u) = j.2 <;>
    (simp [Erdos821.P5Core.comparisonCellPair, Prod.ext_iff, hA, hB]; try ring)

theorem collapsedIntCoeff_sq_sum_le (G' : Blueprint.Analytic.PrimeGroups)
    (k : Fin G'.size → ℕ) (hmass : ∀ g, 0 < Blueprint.Analytic.mass G' g)
    (h : ℝ) (hh : 0 < h) (j : ℤ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (M : ℝ) (hM : 0 ≤ M)
    (hatom : ∀ n : ℕ, 0 < n → Blueprint.Analytic.rho G' k n ≤ M / (n : ℝ)) :
    (∑ n ∈ cellIntSupport G' k h j, ‖collapsedIntCoeff G' k h j f n‖ ^ 2) ≤
      M / Erdos821.P5Core.comparisonCellScale h j := by
  have hmap :
      (∑ n ∈ cellIntSupport G' k h j, ‖collapsedIntCoeff G' k h j f n‖ ^ 2) =
        Blueprint.Analytic.sqNorm (cellProductSupport G' k h j)
          (Blueprint.Analytic.collapse G' k (cellTupleTest G' k h j f)) := by
    unfold cellIntSupport collapsedIntCoeff Blueprint.Analytic.sqNorm
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Function.Embedding.coeFn_mk, Int.toNat_natCast]
  rw [hmap]
  let U := Erdos821.P5Core.comparisonCellScale h j
  have hUpos : 0 < U := Erdos821.P5Core.comparisonCellScale_pos h j
  have hR : 0 ≤ M / U := div_nonneg hM hUpos.le
  have hρ : ∀ n ∈ cellProductSupport G' k h j, Blueprint.Analytic.rho G' k n ≤ M / U := by
    intro n hn
    obtain ⟨hpos, hcell⟩ := mem_cellProductSupport_pos_and_cell G' k h j hn
    obtain ⟨hlo, _⟩ := Erdos821.P5Core.comparisonCellScale_bounds h hh n hpos
    rw [hcell] at hlo
    exact (hatom n hpos).trans (div_le_div_of_nonneg_left hM hUpos hlo)
  have hcol := Blueprint.Analytic.collapse_l2_proof G' k (cellTupleTest G' k h j f)
    (cellProductSupport G' k h j) (M / U) hR hρ
  have hnorm : (Blueprint.Analytic.tupleNorm G' k (cellTupleTest G' k h j f)) ^ 2 ≤ 1 :=
    tupleNorm_sq_le_one G' k hmass (cellTupleTest G' k h j f)
      (cellTupleTest_norm_le G' k h j f hf)
  exact hcol.trans (mul_le_of_le_one_right hR hnorm)

theorem eventual_cell_scale_lower_half (P : Geometry) (hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x : ℝ in atTop, L x ^ (P.c / 2) ≤ L x ^ P.c - L x ^ (-hexp) := by
  have hc : 0 < P.c := by
    rcases P.ordered with ⟨_, _, hbc, _⟩
    linarith
  have hc2 : 0 < P.c / 2 := half_pos hc
  have hLc2 := ((tendsto_rpow_atTop hc2).comp Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ)
  have hL1 := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  filter_upwards [hLc2, hL1] with x h2 h1
  change 2 ≤ L x ^ (P.c / 2) at h2
  change 1 ≤ L x at h1
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one h1
  have hneg : L x ^ (-hexp) ≤ 1 := by
    rw [Real.rpow_neg hLpos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 hh.le)
  have hsq : L x ^ P.c = L x ^ (P.c / 2) * L x ^ (P.c / 2) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  nlinarith

end Erdos821.P5Madapt

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups
open Erdos821.P5Madapt

theorem ComparisonMinorArcAdapterTask_proof : ComparisonMinorArcAdapterTask := by
  intro hminor P m C A hexp hC hA hh
  let Catom : ℝ := P.C₀ * (Real.log (Nat.factorial m) + m * Real.log (max 1 P.vmin⁻¹))
  let C' : ℝ := max C (Catom + 1)
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  let δ : ℝ := P.c / 2
  have hc : 0 < P.c := by
    rcases P.ordered with ⟨_, _, hbc, _⟩
    linarith
  have hδ : 0 < δ := half_pos hc
  obtain ⟨Carc, K, hCarc, hK, hminor_ev⟩ :=
    hminor Blueprint.Analytic.integer_bilinear_proof C' δ A hC' hδ hA
  refine ⟨Carc, K, hCarc, hK, ?_⟩
  filter_upwards [hminor_ev,
    Blueprint.Analytic.product_atom_bound_proof P m,
    eventual_comparisonJointScale_bounds P m hexp (2 : ℝ) hh (by norm_num),
    Erdos821.S34Core.eventually_cell_width hexp hh,
    eventual_cell_scale_lower_half P hexp hh]
    with x hmin hatom hjoint hwidth hhalf
  intro G J ell ν block j fA fB k θ hG hne hj hf hk hkb harc
  let h : ℝ := L x ^ (-hexp)
  let U : ℝ := comparisonCellScale h j.1
  let V : ℝ := comparisonCellScale h j.2
  let G' : Blueprint.Analytic.PrimeGroups := Erdos821.P4Probe.analyticGroups G.graph
  let kA : Fin G'.size → ℕ := sideCounts ν block false
  let kB : Fin G'.size → ℕ := sideCounts ν block true
  let s : Finset ℤ := cellIntSupport G' kA h j.1
  let t : Finset ℤ := cellIntSupport G' kB h j.2
  let a : ℤ → ℂ := collapsedIntCoeff G' kA h j.1 fA
  let b : ℤ → ℂ := collapsedIntCoeff G' kB h j.2 fB
  have hvmin : 0 < P.vmin := P.positive.2.2.1
  have hmass (g : Fin G'.size) : 0 < Blueprint.Analytic.mass G' g := by
    change 0 < Blueprint.Analytic.mass G g
    exact lt_of_lt_of_le hvmin (hG.2.2.1 g).1
  have hV (g : G.graph.Group) : 0 < G.graph.V g := by
    rw [Blueprint.Analytic.graph_mass G g]
    exact hmass g
  rw [comparisonMultiplier_eq_int_bilinear ν block h j fA fB k θ hV]
  obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp hj
  have hcellA : cell h (comparisonFreeProduct ν block false u₀) = j.1 :=
    congrArg Prod.fst hu₀
  have hcellB : cell h (comparisonFreeProduct ν block true u₀) = j.2 :=
    congrArg Prod.snd hu₀
  have hU_lower : Real.exp (L x ^ δ) ≤ U := by
    have hlow := admissible_comparisonCellScale_lower P G x ν block false u₀ h hwidth.1 hG (hne false)
    rw [hcellA] at hlow
    exact (Real.exp_le_exp.mpr hhalf).trans hlow
  have hV_lower : Real.exp (L x ^ δ) ≤ V := by
    have hlow := admissible_comparisonCellScale_lower P G x ν block true u₀ h hwidth.1 hG (hne true)
    rw [hcellB] at hlow
    exact (Real.exp_le_exp.mpr hhalf).trans hlow
  have hUV_upper : U * V ≤ x ^ (2 : ℕ) := by
    have hup : U * V ≤ x ^ (2 : ℝ) := (hjoint.2.2 G J ell ν block j hG hne hj).2
    rwa [← Real.rpow_natCast x 2, Nat.cast_ofNat]
  have hkb' : |(k : ℝ)| ≤ L x ^ C' :=
    hkb.trans (Real.rpow_le_rpow_of_exponent_le hjoint.2.1 (le_max_left _ _))
  have hexp2 : Real.exp h ≤ 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hwidth.2
  have hs_bounds : ∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U :=
    fun n hn => mem_cellIntSupport_bounds G' kA h hwidth.1 hexp2 j.1 hn
  have ht_bounds : ∀ n ∈ t, V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V :=
    fun n hn => mem_cellIntSupport_bounds G' kB h hwidth.1 hexp2 j.2 hn
  have hG' : Admissible P x G' := by
    dsimp [G']
    rwa [analyticGroups_graph G]
  have hkA : bigSlots G' kA m := sideCounts_bigSlots ν block false (hne false)
  have hkB : bigSlots G' kB m := sideCounts_bigSlots ν block true (hne true)
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hjoint.2.1
  have hM_nonneg : 0 ≤ L x ^ Catom := Real.rpow_nonneg hLpos.le _
  have hM_le : L x ^ Catom ≤ L x ^ C' := by
    apply Real.rpow_le_rpow_of_exponent_le hjoint.2.1
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have ha_sq : (∑ n ∈ s, ‖a n‖ ^ 2) ≤ L x ^ C' / U := by
    have h1 := collapsedIntCoeff_sq_sum_le G' kA hmass h hwidth.1 j.1 fA
      (fun n => (hf n).1) (L x ^ Catom) hM_nonneg (hatom G' hG' kA hkA)
    exact h1.trans (div_le_div_of_nonneg_right hM_le (comparisonCellScale_pos h j.1).le)
  have hb_sq : (∑ n ∈ t, ‖b n‖ ^ 2) ≤ L x ^ C' / V := by
    have h1 := collapsedIntCoeff_sq_sum_le G' kB hmass h hwidth.1 j.2 fB
      (fun n => (hf n).2) (L x ^ Catom) hM_nonneg (hatom G' hG' kB hkB)
    exact h1.trans (div_le_div_of_nonneg_right hM_le (comparisonCellScale_pos h j.2).le)
  exact hmin U V θ k s t a b hU_lower hV_lower hUV_upper hk hkb'
    hs_bounds ht_bounds ha_sq hb_sq harc

example : ComparisonMinorArcAdapterTask := @ComparisonMinorArcAdapterTask_proof


end Erdos821.P5Core

namespace Erdos821.P5Madapt

theorem ComparisonMinorArcAdapterTask_proof : Erdos821.P5Core.ComparisonMinorArcAdapterTask :=
  Erdos821.P5Core.ComparisonMinorArcAdapterTask_proof


end Erdos821.P5Madapt

end
end
