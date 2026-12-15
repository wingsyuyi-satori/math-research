module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU008
public import XU012
public import XU014
public import XU019
public import XU024
public import XU027
public import XUCommon

@[expose] public section

-- Source module Erdos821.P4Frame.Frame
section
set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate

namespace Erdos821.P4Frame

noncomputable section

def frameCellMass {α κ : Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (j : κ) : ℝ :=
  ∑ x, if cell x = j then w x else 0

def frameCellKernel {α κ γ : Type*} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ) (D X : α) : ℂ :=
  if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
    (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
  else 0

def frameCellApply {α κ γ : Type*} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ)
    (f : α → ℂ) (X : α) : ℂ :=
  ∑ D, (w D : ℂ) * frameCellKernel w cell χ ξ D X * f D

def weightedFrameNorm {α : Type*} [Fintype α] (w : α → ℝ) (f : α → ℂ) : ℝ :=
  Real.sqrt (∑ x, w x * ‖f x‖ ^ 2)

/-- §3 conditional frame estimate. Weights need not have total mass one.
There is no cell-count cost: distinct cells are orthogonal blocks.
Suggested route: weighted vectors sqrt(w x) χ(c,x) / sqrt(cell mass),
then OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram and gram_large_sieve
(OAI.NumberTheory.PrimeGaps.AdditiveSieve, prebuilt). -/
def CellFrameTask : Prop :=
  ∀ (α κ γ : Type) [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ),
    (∀ x, 0 ≤ w x) → (∀ c x, ‖χ c x‖ ≤ 1) → 0 < ξ → 0 ≤ δ →
    (∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) →
    ∀ f : α → ℂ,
      weightedFrameNorm w (frameCellApply w cell χ ξ f) ≤
        (1 + (Fintype.card γ : ℝ) * δ / ξ) * weightedFrameNorm w f

end

noncomputable section

variable {α κ γ : Type*} [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]

/-- Cell coefficient: weighted inner product of `χ c` with `f` over cell `j`. -/
def cellCoeff (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (f : α → ℂ)
    (j : κ) (c : γ) : ℂ :=
  ∑ D, if cell D = j then (w D : ℂ) * star (χ c D) * f D else 0

lemma mass_nonneg (w : α → ℝ) (cell : α → κ) (hw : ∀ x, 0 ≤ w x) (j : κ) :
    0 ≤ frameCellMass w cell j := by
  unfold frameCellMass
  apply Finset.sum_nonneg
  intro x _
  by_cases h : cell x = j <;> simp [h, hw x]

/-- `Tf` vanishes on cells whose mass is below `ξ`. -/
lemma apply_eq_zero_of_lt (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ)
    (ξ : ℝ) (f : α → ℂ) (X : α)
    (h : ¬ ξ ≤ frameCellMass w cell (cell X)) :
    frameCellApply w cell χ ξ f X = 0 := by
  unfold frameCellApply frameCellKernel
  apply Finset.sum_eq_zero
  intro D _
  have hD : ¬ (cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X)) := by
    intro hcon
    exact h hcon.2
  simp [hD]

/-- `Tf` formula on cells whose mass reaches `ξ`. -/
lemma apply_eq_formula_of_le (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ)
    (ξ : ℝ) (f : α → ℂ) (X : α)
    (h : ξ ≤ frameCellMass w cell (cell X)) :
    frameCellApply w cell χ ξ f X =
      (frameCellMass w cell (cell X) : ℂ)⁻¹ *
        ∑ c, cellCoeff w cell χ f (cell X) c * χ c X := by
  classical
  unfold frameCellApply frameCellKernel cellCoeff
  have hker : ∀ D : α,
      (if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
        (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
        else 0)
      = if cell D = cell X then
        (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
        else 0 := by
    intro D
    by_cases hD : cell D = cell X
    · simp [hD, h]
    · simp [hD]
  simp_rw [hker]
  have hexpand : ∀ D : α,
      (w D : ℂ) *
        (if cell D = cell X then
          (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
          else 0) * f D
      = (frameCellMass w cell (cell X) : ℂ)⁻¹ *
        ∑ c, (if cell D = cell X then (w D : ℂ) * star (χ c D) * f D else 0) *
          χ c X := by
    intro D
    by_cases hD : cell D = cell X
    · simp only [hD, if_true]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    · simp [hD]
  simp_rw [hexpand]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]

/-- Weighted cell vector `√w(x) χ(c,x)` supported on cell `j`. -/
def cellVec (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (j : κ) (c : γ) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun x => if cell x = j then ((Real.sqrt (w x) : ℝ) : ℂ) * χ c x else 0)

/-- Weighted signal vector `√w(x) f(x)` supported on cell `j`. -/
def cellU (w : α → ℝ) (cell : α → κ) (f : α → ℂ) (j : κ) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun x => if cell x = j then ((Real.sqrt (w x) : ℝ) : ℂ) * f x else 0)

lemma sqrt_mul_self_complex (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (x : α) :
    ((Real.sqrt (w x) : ℝ) : ℂ) * ((Real.sqrt (w x) : ℝ) : ℂ) = (w x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw x)]

lemma star_sqrt_complex (x : α) (w : α → ℝ) :
    star (((Real.sqrt (w x) : ℝ) : ℂ)) = ((Real.sqrt (w x) : ℝ) : ℂ) := by
  simp

lemma inner_cellVec (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (j : κ) (c d : γ) :
    inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d) =
      ∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0 := by
  classical
  unfold cellVec
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · simp only [hx, if_true, PiLp.toLp_apply]
    rw [RCLike.inner_apply']
    have hsq := sqrt_mul_self_complex w hw x
    have hstar := star_sqrt_complex x w
    have hconj : conj (((Real.sqrt (w x) : ℝ) : ℂ) * χ c x) =
        ((Real.sqrt (w x) : ℝ) : ℂ) * star (χ c x) := by
      rw [map_mul, Complex.conj_ofReal, starRingEnd_apply]
    rw [hconj]
    calc ((Real.sqrt (w x) : ℝ) : ℂ) * star (χ c x) *
            (((Real.sqrt (w x) : ℝ) : ℂ) * χ d x)
        = (((Real.sqrt (w x) : ℝ) : ℂ) * ((Real.sqrt (w x) : ℝ) : ℂ)) *
            (star (χ c x) * χ d x) := by ring
      _ = (w x : ℂ) * star (χ c x) * χ d x := by rw [hsq]; ring
  · simp [hx, WithLp.ofLp_toLp]

lemma inner_cellU (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (f : α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (j : κ) (c : γ) :
    inner ℂ (cellVec w cell χ j c) (cellU w cell f j) = cellCoeff w cell χ f j c := by
  classical
  unfold cellVec cellU cellCoeff
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · simp only [hx, if_true, PiLp.toLp_apply]
    rw [RCLike.inner_apply']
    have hsq := sqrt_mul_self_complex w hw x
    have hstar := star_sqrt_complex x w
    have hconj : conj (((Real.sqrt (w x) : ℝ) : ℂ) * χ c x) =
        ((Real.sqrt (w x) : ℝ) : ℂ) * star (χ c x) := by
      rw [map_mul, Complex.conj_ofReal, starRingEnd_apply]
    rw [hconj]
    calc ((Real.sqrt (w x) : ℝ) : ℂ) * star (χ c x) *
            (((Real.sqrt (w x) : ℝ) : ℂ) * f x)
        = (((Real.sqrt (w x) : ℝ) : ℂ) * ((Real.sqrt (w x) : ℝ) : ℂ)) *
            (star (χ c x) * f x) := by ring
      _ = (w x : ℂ) * star (χ c x) * f x := by rw [hsq]; ring
  · rw [if_neg hx]
    simp only [WithLp.ofLp_toLp]
    simp [hx]

lemma norm_cellU_sq (w : α → ℝ) (cell : α → κ) (f : α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (j : κ) :
    ‖cellU w cell f j‖ ^ 2 =
      ∑ x, if cell x = j then w x * ‖f x‖ ^ 2 else 0 := by
  classical
  have h : ‖cellU w cell f j‖ ^ 2 = ∑ x, ‖cellU w cell f j x‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = j
  · simp only [cellU, hx, if_true, PiLp.toLp_apply]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (w x) := Real.sqrt_nonneg _
    have hnorm_sqrt : ‖(((Real.sqrt (w x) : ℝ) : ℂ))‖ = Real.sqrt (w x) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt_nonneg]
    rw [norm_mul, hnorm_sqrt, mul_pow, Real.sq_sqrt (hw x)]
  · simp [cellU, hx, PiLp.toLp_apply, WithLp.ofLp_toLp]

lemma inner_diag_le (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (j : κ) (c : γ) :
    ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j c)‖ ≤
      frameCellMass w cell j := by
  classical
  rw [inner_cellVec w cell χ hw j c c]
  calc ‖∑ x, (if cell x = j then (w x : ℂ) * star (χ c x) * χ c x else 0)‖
      ≤ ∑ x, ‖(if cell x = j then (w x : ℂ) * star (χ c x) * χ c x else 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x, (if cell x = j then w x else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : cell x = j
        · simp only [hx, if_true]
          have h1 : ‖(((w x : ℝ)) : ℂ)‖ = w x := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x)]
          have hstar_norm : ‖star (χ c x)‖ = ‖χ c x‖ := by simp
          have hχ1 : ‖χ c x‖ ≤ 1 := hχ c x
          have hnn : 0 ≤ ‖χ c x‖ := norm_nonneg _
          have hprod : ‖χ c x‖ * ‖χ c x‖ ≤ 1 := by
            calc ‖χ c x‖ * ‖χ c x‖ ≤ 1 * 1 :=
                  mul_le_mul hχ1 hχ1 hnn zero_le_one
              _ = 1 := one_mul 1
          calc ‖(w x : ℂ) * star (χ c x) * χ c x‖
              = ‖(((w x : ℝ)) : ℂ)‖ * ‖star (χ c x)‖ * ‖χ c x‖ := by
                simp [norm_mul]
            _ = w x * (‖χ c x‖ * ‖χ c x‖) := by rw [h1, hstar_norm]; ring
            _ ≤ w x * 1 := by
                apply mul_le_mul_of_nonneg_left hprod (hw x)
            _ = w x := mul_one _
        · simp [hx]
    _ = frameCellMass w cell j := rfl

lemma row_sum_le (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (j : κ)
    (hoff : ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ)
    (c : γ) :
    ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
      frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
  classical
  have hdiag : ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j c)‖ ≤
      frameCellMass w cell j :=
    inner_diag_le w cell χ hw hχ j c
  have hoff' : ∀ d ∈ Finset.univ.erase c,
      ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤ δ := by
    intro d hd
    have hne : c ≠ d := by
      intro heq
      have hmem := Finset.mem_erase.mp hd
      exact hmem.1 heq.symm
    have hne' : c ≠ d := hne
    -- inner equals hypothesis sum
    rw [inner_cellVec w cell χ hw j c d]
    exact hoff c d hne'
  have hsplit : ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ =
      ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j c)‖ +
        ∑ d ∈ Finset.univ.erase c,
          ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ := by
    have h := Finset.add_sum_erase (Finset.univ : Finset γ)
      (fun d => ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖)
      (Finset.mem_univ c)
    linarith [h]
  rw [hsplit]
  have herase_le : ∑ d ∈ Finset.univ.erase c,
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
      ((Finset.univ.erase c).card : ℝ) * δ := by
    calc ∑ d ∈ Finset.univ.erase c,
            ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖
        ≤ ∑ _d ∈ Finset.univ.erase c, δ :=
          Finset.sum_le_sum hoff'
      _ = ((Finset.univ.erase c).card : ℝ) * δ := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((Finset.univ.erase c).card : ℝ) ≤ (Fintype.card γ : ℝ) := by
    have hle : (Finset.univ.erase c).card ≤ (Finset.univ : Finset γ).card :=
      Finset.card_le_card (Finset.erase_subset _ _)
    have heq : (Finset.univ : Finset γ).card = Fintype.card γ :=
      Finset.card_univ
    rw [heq] at hle
    exact_mod_cast hle
  have herase_le2 : ((Finset.univ.erase c).card : ℝ) * δ ≤
      (Fintype.card γ : ℝ) * δ :=
    mul_le_mul_of_nonneg_right hcard_le hδ
  linarith [hdiag, herase_le, herase_le2]

/-- Synthesis vector `∑ c, a_c • v_c` for cell `j`. -/
def synthVec (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (f : α → ℂ)
    (j : κ) : EuclideanSpace ℂ α :=
  ∑ c ∈ (Finset.univ : Finset γ),
    (cellCoeff w cell χ f j c) • cellVec w cell χ j c

lemma norm_synth_le (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (f : α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (j : κ)
    (hoff : ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) :
    ‖synthVec w cell χ f j‖ ^ 2 ≤
      (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) *
        ∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2 := by
  classical
  have hB : 0 ≤ frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
    have hM := mass_nonneg w cell hw j
    have hcard : 0 ≤ (Fintype.card γ : ℝ) * δ := by
      apply mul_nonneg
      · exact_mod_cast Nat.zero_le _
      · exact hδ
    linarith
  have hrows : ∀ c ∈ (Finset.univ : Finset γ),
      ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
        frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
    intro c _
    exact row_sum_le w cell χ hw hχ δ hδ j hoff c
  have hgram := OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram
    (Finset.univ : Finset γ) (cellVec w cell χ j)
    (fun c => cellCoeff w cell χ f j c)
  have hdef : (∑ i ∈ (Finset.univ : Finset γ),
      (cellCoeff w cell χ f j i) • cellVec w cell χ j i) =
      synthVec w cell χ f j := rfl
  rw [hdef] at hgram
  -- hgram : ‖synth‖^2 ≤ ∑_c ‖a_c‖^2 * row_c
  calc ‖synthVec w cell χ f j‖ ^ 2
      ≤ ∑ c ∈ (Finset.univ : Finset γ),
          ‖cellCoeff w cell χ f j c‖ ^ 2 *
            (∑ d ∈ (Finset.univ : Finset γ),
              ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖) := hgram
    _ ≤ ∑ c ∈ (Finset.univ : Finset γ),
          ‖cellCoeff w cell χ f j c‖ ^ 2 *
            (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) := by
        apply Finset.sum_le_sum
        intro c hc
        apply mul_le_mul_of_nonneg_left (hrows c hc) (sq_nonneg _)
    _ = (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) *
          ∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]

lemma coeff_energy_le (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (f : α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (j : κ)
    (hoff : ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) :
    ∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2 ≤
      (frameCellMass w cell j + (Fintype.card γ : ℝ) * δ) *
        ‖cellU w cell f j‖ ^ 2 := by
  classical
  have hB : 0 ≤ frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
    have hM := mass_nonneg w cell hw j
    have hcard : 0 ≤ (Fintype.card γ : ℝ) * δ := by
      apply mul_nonneg
      · exact_mod_cast Nat.zero_le _
      · exact hδ
    linarith
  have hrows : ∀ c ∈ (Finset.univ : Finset γ),
      ∑ d ∈ (Finset.univ : Finset γ),
        ‖inner ℂ (cellVec w cell χ j c) (cellVec w cell χ j d)‖ ≤
        frameCellMass w cell j + (Fintype.card γ : ℝ) * δ := by
    intro c _
    exact row_sum_le w cell χ hw hχ δ hδ j hoff c
  have hlarge := OAI.LargePrimeGaps.gram_large_sieve
    (Finset.univ : Finset γ) (cellVec w cell χ j) hB hrows (cellU w cell f j)
  -- hlarge : ∑_c ‖inner (v c) u‖^2 ≤ B * ‖u‖^2
  have heq : ∀ c : γ, ‖inner ℂ (cellVec w cell χ j c) (cellU w cell f j)‖ ^ 2 =
      ‖cellCoeff w cell χ f j c‖ ^ 2 := by
    intro c
    rw [inner_cellU w cell χ f hw j c]
  simp_rw [heq] at hlarge
  exact hlarge

lemma synth_apply (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (f : α → ℂ)
    (j : κ) (X : α) :
    (synthVec w cell χ f j) X =
      if cell X = j then ((Real.sqrt (w X) : ℝ) : ℂ) *
        (∑ c, cellCoeff w cell χ f j c * χ c X) else 0 := by
  classical
  unfold synthVec cellVec
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : cell X = j
  · simp only [hx, if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  · simp [hx]

lemma norm_synth_sq (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (f : α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (j : κ) :
    ‖synthVec w cell χ f j‖ ^ 2 =
      ∑ X, if cell X = j then
        w X * ‖∑ c, cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0 := by
  classical
  have h : ‖synthVec w cell χ f j‖ ^ 2 =
      ∑ X, ‖(synthVec w cell χ f j) X‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [h]
  apply Finset.sum_congr rfl
  intro X _
  rw [synth_apply w cell χ f j X]
  by_cases hx : cell X = j
  · simp only [hx, if_true]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (w X) := Real.sqrt_nonneg _
    have hnorm_sqrt : ‖(((Real.sqrt (w X) : ℝ) : ℂ))‖ = Real.sqrt (w X) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt_nonneg]
    rw [norm_mul, hnorm_sqrt, mul_pow, Real.sq_sqrt (hw X)]
  · simp [hx]

lemma per_cell_le (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (f : α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ c x, ‖χ c x‖ ≤ 1)
    (ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hoff : ∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ)
    (j : κ) (hMj : ξ ≤ frameCellMass w cell j) :
    (∑ X, if cell X = j then
      w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0) ≤
      (1 + (Fintype.card γ : ℝ) * δ / ξ) ^ 2 *
        (∑ X, if cell X = j then w X * ‖f X‖ ^ 2 else 0) := by
  classical
  set M := frameCellMass w cell j with hMdef
  set B : ℝ := M + (Fintype.card γ : ℝ) * δ with hBdef
  set C : ℝ := 1 + (Fintype.card γ : ℝ) * δ / ξ with hCdef
  have hMpos : 0 < M := lt_of_lt_of_le hξ hMj
  have hMnonneg : 0 ≤ M := le_of_lt hMpos
  have hcard_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ := by
    apply mul_nonneg
    · exact_mod_cast Nat.zero_le _
    · exact hδ
  have hBnonneg : 0 ≤ B := by simp [hBdef]; linarith
  have hEj_nonneg : 0 ≤ ∑ X, if cell X = j then w X * ‖f X‖ ^ 2 else 0 := by
    apply Finset.sum_nonneg
    intro X _
    by_cases hx : cell X = j
    · simp only [hx, if_true]
      apply mul_nonneg (hw X) (sq_nonneg _)
    · simp [hx]
  have hoff_j : ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ :=
    hoff j hMj
  have hsynth : ‖synthVec w cell χ f j‖ ^ 2 ≤ B ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
    have h1 := norm_synth_le w cell χ f hw hχ δ hδ j hoff_j
    have h2 := coeff_energy_le w cell χ f hw hχ δ hδ j hoff_j
    have hu2 := norm_cellU_sq w cell f hw j
    rw [← hBdef] at h1 h2
    -- h1 : ‖synth‖^2 ≤ B * ∑‖a‖^2, h2 : ∑‖a‖^2 ≤ B * ‖u‖^2
    calc ‖synthVec w cell χ f j‖ ^ 2
        ≤ B * (∑ c ∈ (Finset.univ : Finset γ), ‖cellCoeff w cell χ f j c‖ ^ 2) := h1
      _ ≤ B * (B * ‖cellU w cell f j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hBnonneg
      _ = B ^ 2 * ‖cellU w cell f j‖ ^ 2 := by ring
  have hu_eq : ‖cellU w cell f j‖ ^ 2 =
      ∑ X, if cell X = j then w X * ‖f X‖ ^ 2 else 0 :=
    norm_cellU_sq w cell f hw j
  have hsynth_eq : ‖synthVec w cell χ f j‖ ^ 2 =
      ∑ X, if cell X = j then
        w X * ‖∑ c, cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0 :=
    norm_synth_sq w cell χ f hw j
  -- Relate Tf energy to synth energy via M⁻²
  have hMne : (M : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hMpos
  have hnorm_inv : ‖((M : ℝ) : ℂ)⁻¹‖ = M⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  have hE_eq : (∑ X, if cell X = j then
      w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0) =
      (M ^ 2)⁻¹ * (∑ X, if cell X = j then
        w X * ‖∑ c, cellCoeff w cell χ f j c * χ c X‖ ^ 2 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    by_cases hx : cell X = j
    · simp only [hx, if_true]
      have hMX : frameCellMass w cell (cell X) = M := by
        simp [hMdef, hx]
      have hle : ξ ≤ frameCellMass w cell (cell X) := by
        rw [hMX]; exact hMj
      have hTf := apply_eq_formula_of_le w cell χ ξ f X hle
      have hcoeff : ∀ c : γ, cellCoeff w cell χ f (cell X) c =
          cellCoeff w cell χ f j c := by
        intro c
        simp [hx]
      rw [hTf]
      simp_rw [hcoeff]
      rw [hMX]
      -- ‖M⁻¹ * S‖^2 = M⁻² * ‖S‖^2
      have hS : ∀ S : ℂ, w X * ‖((M : ℝ) : ℂ)⁻¹ * S‖ ^ 2 =
          (M ^ 2)⁻¹ * (w X * ‖S‖ ^ 2) := by
        intro S
        rw [norm_mul, hnorm_inv, mul_pow, inv_pow]
        ring
      exact hS _
    · simp [hx]
  rw [hE_eq, ← hsynth_eq, ← hu_eq]
  -- Now goal: M⁻² * ‖synth‖^2 ≤ C^2 * E_j, with ‖synth‖^2 ≤ B^2 * E_j
  have hBM_le : B / M ≤ C := by
    simp only [hBdef, hCdef]
    have ha_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ := hcard_nonneg
    have h1div : (1 : ℝ) / M ≤ 1 / ξ :=
      one_div_le_one_div_of_le hξ hMj
    have hdiv : (Fintype.card γ : ℝ) * δ / M ≤
        (Fintype.card γ : ℝ) * δ / ξ := by
      gcongr
    have hBM : (M + (Fintype.card γ : ℝ) * δ) / M =
        1 + (Fintype.card γ : ℝ) * δ / M := by
      field_simp
    rw [hBM]
    linarith [hdiv]
  have hBM_nonneg : 0 ≤ B / M := div_nonneg hBnonneg (le_of_lt hMpos)
  have hC_nonneg : 0 ≤ C := by
    simp only [hCdef]
    have : 0 ≤ (Fintype.card γ : ℝ) * δ / ξ := by
      apply div_nonneg hcard_nonneg (le_of_lt hξ)
    linarith
  have hsq_le : (B / M) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ hBM_nonneg hBM_le 2
  have hmain : (M ^ 2)⁻¹ * ‖synthVec w cell χ f j‖ ^ 2 ≤
      C ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
    have h1 : (M ^ 2)⁻¹ * ‖synthVec w cell χ f j‖ ^ 2 ≤
        (M ^ 2)⁻¹ * (B ^ 2 * ‖cellU w cell f j‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left hsynth (by positivity)
    have h2 : (M ^ 2)⁻¹ * (B ^ 2 * ‖cellU w cell f j‖ ^ 2) =
        (B / M) ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
      rw [div_pow]
      field_simp
    rw [h2] at h1
    calc (M ^ 2)⁻¹ * ‖synthVec w cell χ f j‖ ^ 2
        ≤ (B / M) ^ 2 * ‖cellU w cell f j‖ ^ 2 := h1
      _ ≤ C ^ 2 * ‖cellU w cell f j‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact hmain

theorem CellFrameTask_proof : CellFrameTask := by
  classical
  intro α κ γ _ _ _ _ w cell χ ξ δ hw hχ hξ hδ hoff f
  unfold weightedFrameNorm
  set C : ℝ := 1 + (Fintype.card γ : ℝ) * δ / ξ with hCdef
  have hcard_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ := by
    apply mul_nonneg
    · exact_mod_cast Nat.zero_le _
    · exact hδ
  have hCdiv_nonneg : 0 ≤ (Fintype.card γ : ℝ) * δ / ξ :=
    div_nonneg hcard_nonneg (le_of_lt hξ)
  have hC_nonneg : 0 ≤ C := by simp [hCdef]; linarith
  have hC_sq_nonneg : 0 ≤ C ^ 2 := sq_nonneg _
  -- Partition of total energies over cells
  have hpart : ∀ g : α → ℝ,
      (∑ j : κ, ∑ X : α, (if cell X = j then g X else 0)) = ∑ X, g X := by
    intro g
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    have hsingle : (∑ j : κ, (if cell X = j then g X else 0)) = g X := by
      calc (∑ j : κ, (if cell X = j then g X else 0))
          = (∑ j ∈ (Finset.univ : Finset κ), (if cell X = j then g X else 0)) :=
            rfl
        _ = (if cell X = cell X then g X else 0) :=
            Finset.sum_eq_single (cell X)
              (fun b _ hb => by
                have hne : ¬ (cell X = b) := fun heq => hb heq.symm
                simp [hne])
              (fun hmem => absurd (Finset.mem_univ _) hmem)
        _ = g X := if_pos rfl
    exact hsingle
  -- Actually `∑ j : κ, ...` is `∑ j ∈ univ, ...` definitionally; adjust
  have hE_part : (∑ j : κ, ∑ X : α, (if cell X = j then w X * ‖f X‖ ^ 2 else 0))
      = ∑ X, w X * ‖f X‖ ^ 2 := hpart _
  have hE'_part : (∑ j : κ, ∑ X : α,
      (if cell X = j then w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0))
      = ∑ X, w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 := hpart _
  -- Per-cell bound
  have hcell : ∀ j : κ,
      (∑ X : α, (if cell X = j then
        w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0)) ≤
        C ^ 2 * (∑ X : α, (if cell X = j then w X * ‖f X‖ ^ 2 else 0)) := by
    intro j
    by_cases hMj : ξ ≤ frameCellMass w cell j
    · have hle := per_cell_le w cell χ f hw hχ ξ δ hξ hδ hoff j hMj
      simp only [hCdef] at hle ⊢
      exact hle
    · -- Vanishing block
      have hzero : (∑ X : α, (if cell X = j then
          w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro X _
        by_cases hx : cell X = j
        · simp only [hx, if_true]
          have hMX : frameCellMass w cell (cell X) = frameCellMass w cell j := by
            simp [hx]
          have hlt : ¬ ξ ≤ frameCellMass w cell (cell X) := by
            rw [hMX]; exact hMj
          have hTf0 := apply_eq_zero_of_lt w cell χ ξ f X hlt
          simp [hTf0]
        · simp [hx]
      rw [hzero]
      apply mul_nonneg (sq_nonneg _)
      apply Finset.sum_nonneg
      intro X _
      by_cases hx : cell X = j
      · simp only [hx, if_true]
        apply mul_nonneg (hw X) (sq_nonneg _)
      · simp [hx]
  have htotal : (∑ X, w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2) ≤
      C ^ 2 * (∑ X, w X * ‖f X‖ ^ 2) := by
    rw [← hE'_part, ← hE_part, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact hcell j
  -- Take square roots
  have hsqrt : Real.sqrt (∑ X, w X * ‖frameCellApply w cell χ ξ f X‖ ^ 2) ≤
      C * Real.sqrt (∑ X, w X * ‖f X‖ ^ 2) := by
    have hE_nonneg : 0 ≤ ∑ X, w X * ‖f X‖ ^ 2 := by
      apply Finset.sum_nonneg
      intro X _
      apply mul_nonneg (hw X) (sq_nonneg _)
    have hC2E : C * Real.sqrt (∑ X, w X * ‖f X‖ ^ 2) =
        Real.sqrt (C ^ 2 * (∑ X, w X * ‖f X‖ ^ 2)) := by
      rw [Real.sqrt_mul hC_sq_nonneg, Real.sqrt_sq hC_nonneg]
    rw [hC2E]
    exact Real.sqrt_le_sqrt htotal
  simpa [hCdef] using hsqrt

example : CellFrameTask := CellFrameTask_proof

end

end Erdos821.P4Frame

end

-- Source module Erdos821.S34.FrameTasks
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34Core

noncomputable section

def frameCellMass {α κ : Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (j : κ) : ℝ :=
  ∑ x, if cell x = j then w x else 0

def frameCellKernel {α κ γ : Type*} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ) (D X : α) : ℂ :=
  if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
    (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
  else 0

def frameCellApply {α κ γ : Type*} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ)
    (f : α → ℂ) (X : α) : ℂ :=
  ∑ D, (w D : ℂ) * frameCellKernel w cell χ ξ D X * f D

def weightedFrameNorm {α : Type*} [Fintype α] (w : α → ℝ) (f : α → ℂ) : ℝ :=
  Real.sqrt (∑ x, w x * ‖f x‖ ^ 2)

/-- §3 conditional frame estimate. Weights need not have total mass one.
There is no cell-count cost: distinct cells are orthogonal blocks.
Suggested route: weighted vectors sqrt(w x) χ(c,x) / sqrt(cell mass),
then OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram and gram_large_sieve
(OAI.NumberTheory.PrimeGaps.AdditiveSieve, prebuilt). -/
def CellFrameTask : Prop :=
  ∀ (α κ γ : Type) [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ),
    (∀ x, 0 ≤ w x) → (∀ c x, ‖χ c x‖ ≤ 1) → 0 < ξ → 0 ≤ δ →
    (∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) →
    ∀ f : α → ℂ,
      weightedFrameNorm w (frameCellApply w cell χ ξ f) ≤
        (1 + (Fintype.card γ : ℝ) * δ / ξ) * weightedFrameNorm w f

end
end Erdos821.S34Core

end

-- Source module Erdos821.P4Char.Basic
section
set_option autoImplicit false

open scoped BigOperators

namespace Erdos821.P4Char

open Blueprint.Analytic

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Finite character facts used by the cell-kernel supremum, reproduction,
and frame estimates. CharacterIndex uses levels 1 through Q, never zero.
Route for count: Fintype.card of DirichletCharacter at level r is totient r;
each level has at most Q characters. Route for norm: character values are
zero on nonunits and roots of unity on units. -/
def PrimitiveCharacterTask : Prop :=
  (∀ Q : ℕ, (primitiveCharacters Q).card ≤ Q ^ 2) ∧
  (∀ (Q : ℕ) (χ : CharacterIndex Q) (n : ℕ), ‖charValue χ n‖ ≤ 1)

/-- Each positive level contributes at most `m` Dirichlet characters. -/
lemma card_dirichlet_le (m : ℕ) (hm : 0 < m) :
    Fintype.card (DirichletCharacter ℂ m) ≤ m := by
  have : NeZero m := ⟨ne_of_gt hm⟩
  have : NeZero ((Monoid.exponent (ZMod m)ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hcard : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  rw [hcard]
  exact Nat.totient_le m

/-- Count part: the primitive characters at levels `1..Q` number at most `Q ^ 2`. -/
theorem count_part : ∀ Q : ℕ, (primitiveCharacters Q).card ≤ Q ^ 2 := by
  intro Q
  have hsub : (primitiveCharacters Q).card ≤ Fintype.card (CharacterIndex Q) :=
    Finset.card_le_univ _
  have huniv : Fintype.card (CharacterIndex Q) ≤ ∑ _r : Fin Q, Q := by
    show Fintype.card ((r : Fin Q) × DirichletCharacter ℂ (r.val + 1)) ≤ _
    rw [Fintype.card_sigma]
    apply Finset.sum_le_sum
    intro r _
    calc Fintype.card (DirichletCharacter ℂ (r.val + 1))
        ≤ r.val + 1 := card_dirichlet_le _ (Nat.succ_pos _)
      _ ≤ Q := Nat.succ_le_of_lt r.is_lt
  have hsum : ∑ _r : Fin Q, Q = Q ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, pow_two]
  exact hsub.trans (huniv.trans hsum.le)

/-- Norm part: every character value has norm at most one. -/
theorem norm_part :
    ∀ (Q : ℕ) (χ : CharacterIndex Q) (n : ℕ), ‖charValue χ n‖ ≤ 1 := by
  intro Q χ n
  show ‖χ.2 ((n : ℕ) : ZMod (χ.1.val + 1))‖ ≤ 1
  exact DirichletCharacter.norm_le_one _ _

theorem PrimitiveCharacterTask_proof : PrimitiveCharacterTask :=
  ⟨count_part, norm_part⟩

example : PrimitiveCharacterTask := PrimitiveCharacterTask_proof

end

end Erdos821.P4Char

end

-- Source module Erdos821.S34.CharacterTasks
section
set_option autoImplicit false

namespace Erdos821.S34Core

open Blueprint.Analytic

/-- Finite character facts used by the cell-kernel supremum, reproduction,
and frame estimates. CharacterIndex uses levels 1 through Q, never zero.
Route for count: Fintype.card of DirichletCharacter at level r is totient r;
each level has at most Q characters. Route for norm: character values are
zero on nonunits and roots of unity on units. -/
def PrimitiveCharacterTask : Prop :=
  (∀ Q : ℕ, (primitiveCharacters Q).card ≤ Q ^ 2) ∧
  (∀ (Q : ℕ) (χ : CharacterIndex Q) (n : ℕ), ‖charValue χ n‖ ≤ 1)

end Erdos821.S34Core

end

-- Source module Erdos821.S34.CellSup
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34Core

theorem primitiveCharacterTask_proof : PrimitiveCharacterTask :=
  Erdos821.P4Char.PrimitiveCharacterTask_proof

end Erdos821.S34Core

namespace Erdos821.Blueprint.Analytic

theorem cell_kernel_sup_proof : Erdos821.Blueprint.Analytic.cell_kernel_sup_statement := by
  intro G k Q h ξ hξ D X
  have hcount := Erdos821.S34Core.primitiveCharacterTask_proof.1 Q
  have hchar := Erdos821.S34Core.primitiveCharacterTask_proof.2
  unfold cellKernel
  split_ifs with hc
  · have hν : 0 < cellMass G k h (cell h X) := hξ.trans_le hc.2
    have hs : ‖∑ χ ∈ primitiveCharacters Q, star (charValue χ D) * charValue χ X‖ ≤ (Q : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ χ ∈ primitiveCharacters Q, ‖star (charValue χ D) * charValue χ X‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ primitiveCharacters Q, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul, norm_star]
          simpa only [one_mul] using mul_le_mul (hchar Q χ D) (hchar Q χ X)
            (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        _ = ((primitiveCharacters Q).card : ℝ) := by simp
        _ ≤ (Q : ℝ) ^ 2 := by exact_mod_cast hcount
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
    calc
      _ ≤ (cellMass G k h (cell h X))⁻¹ * (Q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hν.le)
      _ ≤ ξ⁻¹ * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
        (by simpa only [one_div] using one_div_le_one_div_of_le hξ hc.2) (sq_nonneg _)
      _ = _ := by ring
  · simp only [norm_zero]
    positivity

example : Erdos821.Blueprint.Analytic.cell_kernel_sup_statement := @cell_kernel_sup_proof

end Erdos821.Blueprint.Analytic

end

-- Source module Erdos821.S34.FrameBridge
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section

open Blueprint.Analytic

theorem cellFrameTask_proof : CellFrameTask :=
  Erdos821.P4Frame.CellFrameTask_proof

/-- A frame acts on its finite set of occupied cells, even when the cell
index type itself is infinite. -/
theorem frame_any_cell {α κ γ : Type} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (c : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ a x, ‖χ a x‖ ≤ 1)
    (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j : κ, ξ ≤ frameCellMass w c j → ∀ a b : γ, a ≠ b →
      ‖∑ x, if c x = j then (w x : ℂ) * star (χ a x) * χ b x else 0‖ ≤ δ)
    (f : α → ℂ) :
    weightedFrameNorm w (frameCellApply w c χ ξ f) ≤
      (1 + (Fintype.card γ : ℝ) * δ / ξ) * weightedFrameNorm w f := by
  let cells := Finset.univ.image c
  let c' : α → ↥cells := fun x => ⟨c x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  have heq (x : α) (j : ↥cells) : c' x = j ↔ c x = j.val := Subtype.ext_iff
  have hm (j : ↥cells) : frameCellMass w c' j = frameCellMass w c j.val := by
    simp only [frameCellMass, heq]
  have hk (D X : α) : frameCellKernel w c' χ ξ D X = frameCellKernel w c χ ξ D X := by
    simp only [frameCellKernel, hm, heq]
    rfl
  have hg (j : ↥cells) (hj : ξ ≤ frameCellMass w c' j)
      (a b : γ) (hab : a ≠ b) :
      ‖∑ x, if c' x = j then (w x : ℂ) * star (χ a x) * χ b x else 0‖ ≤ δ := by
    simp only [heq]
    exact hgram j.val (by rwa [hm] at hj) a b hab
  have ht := cellFrameTask_proof α ↥cells γ w c' χ ξ δ hw hχ hξ hδ hg f
  have ha : frameCellApply w c' χ ξ f = frameCellApply w c χ ξ f := by
    funext X
    simp only [frameCellApply, hk]
  rwa [ha] at ht

def cellApply (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ)
    (h ξ : ℝ) (f : Tuple G k → ℂ) (X : Tuple G k) : ℂ :=
  expect G k (fun D => cellKernel G k Q h ξ (product G k D) (product G k X) * f D)

theorem cell_operator_norm (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ)
    (h ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j : ℤ, ξ ≤ cellMass G k h j →
      ∀ χ ∈ primitiveCharacters Q, ∀ ψ ∈ primitiveCharacters Q, χ ≠ ψ →
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ)
    (f : Tuple G k → ℂ) :
    tupleNorm G k (cellApply G k Q h ξ f) ≤
      (1 + (Q : ℝ) ^ 2 * δ / ξ) * tupleNorm G k f := by
  let w := tupleWeight G k
  let c := fun z : Tuple G k => cell h (product G k z)
  let χ := fun a : ↥(primitiveCharacters Q) => fun z : Tuple G k =>
    charValue a.val (product G k z)
  have hw (z : Tuple G k) : 0 ≤ w z :=
    Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k z
  have hg (j : ℤ) (hj : ξ ≤ frameCellMass w c j)
      (a b : ↥(primitiveCharacters Q)) (hab : a ≠ b) :
      ‖∑ z, if c z = j then (w z : ℂ) * star (χ a z) * χ b z else 0‖ ≤ δ := by
    have he : a.val ≠ b.val := fun he => hab (Subtype.ext he)
    have ht := hgram j hj a.val a.property b.val b.property he
    simpa only [expect, w, c, χ, mul_ite, mul_zero, mul_assoc] using ht
  have hf := frame_any_cell w c χ ξ δ hw
    (fun a z => primitiveCharacterTask_proof.2 Q a.val (product G k z)) hξ hδ hg f
  have hk (D X : Tuple G k) : frameCellKernel w c χ ξ D X =
      cellKernel G k Q h ξ (product G k D) (product G k X) := by
    unfold frameCellKernel
    change (if cell h (product G k D) = cell h (product G k X) ∧
        ξ ≤ cellMass G k h (cell h (product G k X)) then
      (cellMass G k h (cell h (product G k X)) : ℂ)⁻¹ *
        ∑ a : ↥(primitiveCharacters Q), star (charValue a.val (product G k D)) *
          charValue a.val (product G k X) else 0) = _
    unfold cellKernel
    split_ifs
    · congr 1
      exact Finset.sum_coe_sort (primitiveCharacters Q)
        (fun a => star (charValue a (product G k D)) * charValue a (product G k X))
    · rfl
  have ha : frameCellApply w c χ ξ f = cellApply G k Q h ξ f := by
    funext X
    simp only [frameCellApply, cellApply, expect, hk, w, mul_assoc]
  rw [ha] at hf
  have hc : (Fintype.card ↥(primitiveCharacters Q) : ℝ) ≤ (Q : ℝ) ^ 2 := by
    simpa only [Fintype.card_coe] using (show ((primitiveCharacters Q).card : ℝ) ≤ (Q : ℝ) ^ 2 by
      exact_mod_cast primitiveCharacterTask_proof.1 Q)
  calc
    _ ≤ (1 + (Fintype.card ↥(primitiveCharacters Q) : ℝ) * δ / ξ) * tupleNorm G k f := hf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact add_le_add (le_refl 1)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hδ) hξ.le)

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.CellCosts
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34Core

open Blueprint.Analytic

theorem kernel_log_localization (G : PrimeGroups) (k : Fin G.size → ℕ)
    (Q : ℕ) (h ξ : ℝ) (hh : 0 < h) (D X : ℕ)
    (hne : cellKernel G k Q h ξ D X ≠ 0) :
    |Real.log D - Real.log X| < h := by
  have heq : cell h D = cell h X := by
    unfold cellKernel at hne
    split_ifs at hne with hc
    · exact hc.1
    · exact False.elim (hne rfl)
  have hDlo := Int.floor_le (Real.log D / h)
  have hDhi := Int.lt_floor_add_one (Real.log D / h)
  have hXlo := Int.floor_le (Real.log X / h)
  have hXhi := Int.lt_floor_add_one (Real.log X / h)
  change ⌊Real.log D / h⌋ = ⌊Real.log X / h⌋ at heq
  rw [heq] at hDlo hDhi
  have hDlo' := (le_div_iff₀ hh).mp hDlo
  have hDhi' := (div_lt_iff₀ hh).mp hDhi
  have hXlo' := (le_div_iff₀ hh).mp hXlo
  have hXhi' := (div_lt_iff₀ hh).mp hXhi
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem kernel_l1_bound (G : PrimeGroups) (k : Fin G.size → ℕ)
    (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ) (X : ℕ) :
    (∑ D : Tuple G k, tupleWeight G k D * ‖cellKernel G k Q h ξ (product G k D) X‖) ≤
      (Q : ℝ) ^ 2 := by
  let ν := cellMass G k h (cell h X)
  have hw (D : Tuple G k) : 0 ≤ tupleWeight G k D :=
    Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k D
  by_cases hret : ξ ≤ ν
  · have hν : 0 < ν := hξ.trans_le hret
    have hpoint (D : Tuple G k) :
        ‖cellKernel G k Q h ξ (product G k D) X‖ ≤
          if cell h (product G k D) = cell h X then (Q : ℝ) ^ 2 / ν else 0 := by
      by_cases hm : cell h (product G k D) = cell h X
      · have hk : cellKernel G k Q h ξ (product G k D) X =
            cellKernel G k Q h ν (product G k D) X := by
          simp [cellKernel, hm, show ξ ≤ cellMass G k h (cell h X) from hret, ν]
        rw [if_pos hm, hk]
        exact cell_kernel_sup_proof G k Q h ν hν (product G k D) X
      · simp [cellKernel, hm]
    calc
      _ ≤ ∑ D : Tuple G k, tupleWeight G k D *
          (if cell h (product G k D) = cell h X then (Q : ℝ) ^ 2 / ν else 0) :=
        Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hpoint D) (hw D)
      _ = ((Q : ℝ) ^ 2 / ν) * ν := by
        dsimp [ν, cellMass]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D _
        split_ifs <;> ring
      _ = _ := div_mul_cancel₀ _ hν.ne'
  · have hz (D : Tuple G k) : cellKernel G k Q h ξ (product G k D) X = 0 := by
      simp only [cellKernel]
      simp only [show ¬ ξ ≤ cellMass G k h (cell h X) from hret, and_false, ite_false]
    simp only [hz, norm_zero, mul_zero, Finset.sum_const_zero]
    positivity

end Erdos821.S34Core

end

-- Source module Erdos821.S34.KernelTransport
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem cellKernel_star (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ)
    (h ξ : ℝ) (D X : ℕ) :
    star (cellKernel G k Q h ξ D X) = cellKernel G k Q h ξ X D := by
  by_cases hc : cell h D = cell h X
  · unfold cellKernel
    rw [hc]
    simp only [true_and]
    split_ifs
    · simp [map_sum, mul_comm]
    · simp
  · simp [cellKernel, hc, Ne.symm hc]

def cellTransposeApply (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ)
    (h ξ : ℝ) (f : Tuple G k → ℂ) (D : Tuple G k) : ℂ :=
  expect G k (fun X => cellKernel G k Q h ξ (product G k D) (product G k X) * f X)

theorem cellTransposeApply_eq (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ)
    (h ξ : ℝ) (f : Tuple G k → ℂ) :
    cellTransposeApply G k Q h ξ f = fun D => star (cellApply G k Q h ξ (fun X => star (f X)) D) := by
  funext D
  simp only [cellTransposeApply, cellApply, expect, star_sum, star_mul, star_star,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro X _
  have hs := cellKernel_star G k Q h ξ (product G k X) (product G k D)
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    congrArg (fun z : ℂ => (tupleWeight G k X : ℂ) * z * f X) hs.symm

theorem tupleNorm_star (G : PrimeGroups) (k : Fin G.size → ℕ) (f : Tuple G k → ℂ) :
    tupleNorm G k (fun X => star (f X)) = tupleNorm G k f := by
  simp only [tupleNorm, norm_star]

theorem cell_transpose_operator_norm (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ)
    (h ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j : ℤ, ξ ≤ cellMass G k h j →
      ∀ χ ∈ primitiveCharacters Q, ∀ ψ ∈ primitiveCharacters Q, χ ≠ ψ →
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ)
    (f : Tuple G k → ℂ) :
    tupleNorm G k (cellTransposeApply G k Q h ξ f) ≤
      (1 + (Q : ℝ) ^ 2 * δ / ξ) * tupleNorm G k f := by
  rw [cellTransposeApply_eq, tupleNorm_star]
  simpa only [tupleNorm_star] using cell_operator_norm G k Q h ξ δ hξ hδ hgram (fun X => star (f X))

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.EventualFrame
section
set_option autoImplicit false
open scoped BigOperators Classical
open Filter

namespace Erdos821.S34Core
noncomputable section
open Blueprint Blueprint.Analytic

theorem gram_factor_le_two (L q ξexp K : ℝ) (Q : ℕ)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hKL : K ≤ L ^ (2 : ℕ))
    (hQ : (Q : ℝ) ≤ L ^ q) :
    1 + (Q : ℝ) ^ 2 * (K * L ^ (-(2 * q + ξexp + 2))) / L ^ (-ξexp) ≤ 2 := by
  have hLpos : 0 < L := by linarith
  have hξpos : 0 < L ^ (-ξexp) := Real.rpow_pos_of_pos hLpos _
  have hδ : 0 ≤ K * L ^ (-(2 * q + ξexp + 2)) := mul_nonneg hK (Real.rpow_nonneg hLpos.le _)
  have hQsq : (Q : ℝ) ^ 2 ≤ L ^ (2 * q) := by
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
    have he : (L ^ q) ^ (2 : ℕ) = L ^ (2 * q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      norm_num
      ring
    rwa [he] at hs
  have hb : (Q : ℝ) ^ 2 * (K * L ^ (-(2 * q + ξexp + 2))) ≤ L ^ (-ξexp) := by
    calc
      _ ≤ L ^ (2 * q) * (K * L ^ (-(2 * q + ξexp + 2))) :=
        mul_le_mul_of_nonneg_right hQsq hδ
      _ = K * L ^ (-ξexp - 2) := by
        rw [mul_left_comm, ← Real.rpow_add hLpos]
        congr 1
        ring
      _ = L ^ (-ξexp) * (K / L ^ (2 : ℕ)) := by
        rw [show -ξexp - 2 = -ξexp + (-2) by ring, Real.rpow_add hLpos,
          Real.rpow_neg hLpos.le (2 : ℝ), Real.rpow_two]
        ring
      _ ≤ L ^ (-ξexp) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one₀ (by positivity : (0 : ℝ) < L ^ (2 : ℕ))).mpr hKL) hξpos.le
      _ = _ := mul_one _
  have hd := (div_le_one₀ hξpos).mpr hb
  linarith

theorem eventually_cell_operator_norm (hchar : CharacterCellTask) (hc : HarmonicCharacters)
    (P : Geometry) (m : ℕ) (qexp ξexp : ℝ) (hq : 0 < qexp) (hξexp : 0 < ξexp) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ k, bigSlots G k m → ∀ (Q : ℕ) (h : ℝ), (Q : ℝ) ≤ L x ^ qexp → 0 < h →
      ∀ f : Tuple G k → ℂ,
        tupleNorm G k (cellApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f ∧
        tupleNorm G k (cellTransposeApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f := by
  let D := 2 * qexp + ξexp + 2
  have hD : 0 < D := by dsimp [D]; linarith
  obtain ⟨K, hK, hcell⟩ := hchar hc P m qexp D hq hD
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hcell, hL.eventually_ge_atTop (max 1 K)] with x hx hLx
  have hL1 : 1 ≤ L x := (le_max_left 1 K).trans hLx
  have hLpos : 0 < L x := by linarith
  have hKL : K ≤ L x ^ (2 : ℕ) := by
    have hkL := (le_max_right 1 K).trans hLx
    nlinarith
  intro G hG k hk Q h hQ hh f
  let δ := K * L x ^ (-D)
  have hδ : 0 ≤ δ := mul_nonneg hK.le (Real.rpow_nonneg hLpos.le _)
  have hξ : 0 < L x ^ (-ξexp) := Real.rpow_pos_of_pos hLpos _
  have hgram (j : ℤ) (_hj : L x ^ (-ξexp) ≤ cellMass G k h j)
      (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q)
      (ψ : CharacterIndex Q) (hψ : ψ ∈ primitiveCharacters Q) (hne : χ ≠ ψ) :
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ :=
    hx G hG k hk Q h j χ ψ hQ hh hχ hψ hne
  have hfac := gram_factor_le_two (L x) qexp ξexp K Q hL1 hK.le hKL hQ
  have hnorm := mul_le_mul_of_nonneg_right hfac
    (Real.sqrt_nonneg (∑ z, tupleWeight G k z * ‖f z‖ ^ 2))
  constructor
  · exact (cell_operator_norm G k Q h (L x ^ (-ξexp)) δ hξ hδ hgram f).trans hnorm
  · exact (cell_transpose_operator_norm G k Q h (L x ^ (-ξexp)) δ hξ hδ hgram f).trans hnorm

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.CharacterCellBridge
section
set_option autoImplicit false
open Filter

namespace Erdos821.S34Core

theorem characterCellTask_proof : CharacterCellTask :=
  Erdos821.P4Cell.CharacterCellTask_proof

open Blueprint.Analytic

/-- The uniform frame norm estimate with the harmonic input discharged. -/
theorem cell_operator_norm_eventual (P : Geometry) (m : ℕ) (qexp ξexp : ℝ)
    (hq : 0 < qexp) (hξexp : 0 < ξexp) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ k, bigSlots G k m → ∀ (Q : ℕ) (h : ℝ), (Q : ℝ) ≤ L x ^ qexp → 0 < h →
      ∀ f : Tuple G k → ℂ,
        tupleNorm G k (cellApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f ∧
        tupleNorm G k (cellTransposeApply G k Q h (L x ^ (-ξexp)) f) ≤ 2 * tupleNorm G k f :=
  eventually_cell_operator_norm characterCellTask_proof Blueprint.classical_inputs.harmonic
    P m qexp ξexp hq hξexp

end Erdos821.S34Core

end

-- Source module Erdos821.P4Rat.RationalFourier
section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators Classical ComplexConjugate

namespace Erdos821.P4Rat

open Blueprint.Analytic

/-- §3 rational Fourier expansion, on the group of reduced residue classes.
Suggested proof: coefficient = normalized character transform of the unit
phase; reconstruct by DirichletCharacter.sum_char_inv_mul_char_eq, and use
OAI.LargePrimeGaps.character_transform_bound for the L1 estimate. -/
def RationalFourierTask : Prop :=
  ∀ (r : ℕ) (u : ℤ), 1 ≤ r →
    ∃ c : DirichletCharacter ℂ r → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (r.totient : ℝ) ∧
      ∀ n : ℕ, Nat.Coprime n r →
        e ((u : ℝ) * n / r) = ∑ ψ, c ψ * ψ (n : ZMod r)

lemma rf_e_norm (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

lemma rf_e_add_int (t : ℝ) (k : ℤ) : e (t + (k : ℝ)) = e t := by
  have hcast : (((t + (k : ℝ)) : ℝ) : ℂ) = ((t : ℝ) : ℂ) + ((k : ℤ) : ℂ) := by
    push_cast
    ring
  have harg : (2 * (Real.pi : ℂ) * (((t + (k : ℝ)) : ℝ) : ℂ) * Complex.I : ℂ)
      = 2 * (Real.pi : ℂ) * ((t : ℝ) : ℂ) * Complex.I
        + ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hcast]
    ring
  have h1 : Complex.exp (((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I k
  unfold e
  rw [harg, Complex.exp_add, h1, mul_one]

lemma rf_e_nat_mod (r : ℕ) (hr : 0 < r) (u : ℤ) (n : ℕ) :
    e ((u : ℝ) * (n : ℝ) / (r : ℝ)) = e ((u : ℝ) * ((n % r : ℕ) : ℝ) / (r : ℝ)) := by
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have hdivmod : n / r * r + n % r = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n r
  have hcast : (n : ℝ) = ((n / r : ℕ) : ℝ) * (r : ℝ) + ((n % r : ℕ) : ℝ) := by
    exact_mod_cast hdivmod.symm
  have hk : (((u * ((n / r : ℕ) : ℤ) : ℤ)) : ℝ) = (u : ℝ) * ((n / r : ℕ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast]
  have hsplit : (u : ℝ) * (n : ℝ) / (r : ℝ)
      = (u : ℝ) * ((n % r : ℕ) : ℝ) / (r : ℝ) + ((u * ((n / r : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [hk, hcast]
    field_simp
    ring
  rw [hsplit]
  exact rf_e_add_int _ _

noncomputable def rf_unitPhase (r : ℕ) (u : ℤ) (v : (ZMod r)ˣ) : ℂ :=
  e ((u : ℝ) * ((v.val.val : ℕ) : ℝ) / (r : ℝ))

lemma rf_unitPhase_norm (r : ℕ) (u : ℤ) (v : (ZMod r)ˣ) : ‖rf_unitPhase r u v‖ = 1 :=
  rf_e_norm _

noncomputable def rf_coeff (r : ℕ) [NeZero r] (u : ℤ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ((r.totient : ℂ))⁻¹ * ∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))

lemma rf_star_eq (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r) (v : (ZMod r)ˣ) :
    star (ψ (v.val : ZMod r)) = ψ ((v.val : ZMod r)⁻¹) := by
  simpa [RCLike.star_def] using OAI.LargePrimeGaps.conj_character_unit (q := r) ψ v

theorem RationalFourierTask_proof : RationalFourierTask := by
  intro r u hr
  have hr_pos : 0 < r := by omega
  have hNe : NeZero r := ⟨by omega⟩
  have hphi_pos : 0 < r.totient := Nat.totient_pos.mpr hr_pos
  have hphi_posR : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast hphi_pos
  have hphi_nonnegR : (0 : ℝ) ≤ (r.totient : ℝ) := le_of_lt hphi_posR
  have hphi_neC : ((r.totient : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hphi_pos
  have hexp_ne : Monoid.exponent ((ZMod r)ˣ) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hNeExp : NeZero ((Monoid.exponent ((ZMod r)ˣ) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr hexp_ne⟩
  refine ⟨rf_coeff r u, ?_, ?_⟩
  · -- L1 bound
    have hnorm_c : ∀ ψ, ‖rf_coeff r u ψ‖
        = (r.totient : ℝ)⁻¹ * ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ := by
      intro ψ
      unfold rf_coeff
      rw [norm_mul]
      have hnorm_inv : ‖((r.totient : ℂ))⁻¹‖ = (r.totient : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
      rw [hnorm_inv]
    have hsum_f : (∑ v : (ZMod r)ˣ, ‖rf_unitPhase r u v‖ ^ 2) = (r.totient : ℝ) := by
      have h1 : ∀ v : (ZMod r)ˣ, ‖rf_unitPhase r u v‖ ^ 2 = (1 : ℝ) := by
        intro v
        rw [rf_unitPhase_norm, one_pow]
      simp [h1, ZMod.card_units_eq_totient]
    have hbound := OAI.LargePrimeGaps.character_transform_bound
      (q := r) (fun v => rf_unitPhase r u v)
    rw [hsum_f] at hbound
    have hstar_inv : ∀ (ψ : DirichletCharacter ℂ r) (v : (ZMod r)ˣ),
        rf_unitPhase r u v * star (ψ (v.val : ZMod r))
          = rf_unitPhase r u v * ψ⁻¹ (v.val : ZMod r) := by
      intro ψ v
      rw [MulChar.star_apply']
    have hS_eq : (∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ ^ 2)
        = ∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * ψ⁻¹ (v.val : ZMod r)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro ψ _
      have hInner : (∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r)))
          = ∑ v : (ZMod r)ˣ, rf_unitPhase r u v * ψ⁻¹ (v.val : ZMod r) :=
        Finset.sum_congr rfl (fun v _ => hstar_inv ψ v)
      rw [hInner]
    have hBij : (∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * ψ⁻¹ (v.val : ZMod r)‖ ^ 2)
        = ∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * ψ (v.val : ZMod r)‖ ^ 2 :=
      Fintype.sum_bijective (fun ψ : DirichletCharacter ℂ r => ψ⁻¹)
        inv_involutive.bijective _ _ (fun _ => rfl)
    have hS_le : (∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ ^ 2)
        ≤ (r.totient : ℝ) * (r.totient : ℝ) := by
      rw [hS_eq, hBij]
      exact hbound
    have hcard : Fintype.card (DirichletCharacter ℂ r) = r.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
    have hCS : (∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖) ^ 2
        ≤ (Fintype.card (DirichletCharacter ℂ r) : ℝ)
          * ∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hcard] at hCS
    have hsum_c_sq : (∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖ ^ 2)
        = ((r.totient : ℝ))⁻¹ ^ 2 * ∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [hnorm_c ψ, mul_pow]
    have hsum_c_le1 : (∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖ ^ 2) ≤ 1 := by
      rw [hsum_c_sq]
      have hle : ((r.totient : ℝ))⁻¹ ^ 2 * ∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ ^ 2
          ≤ ((r.totient : ℝ))⁻¹ ^ 2 * ((r.totient : ℝ) * (r.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_le (sq_nonneg _)
      have heq : ((r.totient : ℝ))⁻¹ ^ 2 * ((r.totient : ℝ) * (r.totient : ℝ)) = 1 := by
        field_simp
      rw [heq] at hle
      exact hle
    have hSq_le : (∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖) ^ 2 ≤ (r.totient : ℝ) := by
      calc (∑ ψ, ‖rf_coeff r u ψ‖) ^ 2
          ≤ (r.totient : ℝ) * ∑ ψ, ‖rf_coeff r u ψ‖ ^ 2 := hCS
        _ ≤ (r.totient : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hsum_c_le1 hphi_nonnegR
        _ = (r.totient : ℝ) := mul_one _
    have hnn : 0 ≤ ∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    exact (Real.le_sqrt hnn hphi_nonnegR).mpr hSq_le
  · -- reconstruction
    intro n hn
    have hUnit : IsUnit ((n : ℕ) : ZMod r) := (ZMod.isUnit_iff_coprime n r).mpr hn
    let un : (ZMod r)ˣ := hUnit.unit
    have hun : ((un.val : ZMod r)) = ((n : ℕ) : ZMod r) := IsUnit.unit_spec _
    have hInner : ∀ v : (ZMod r)ˣ,
        (∑ ψ : DirichletCharacter ℂ r, star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r))
          = if v.val = un.val then ((r.totient : ℕ) : ℂ) else 0 := by
      intro v
      have h1 : ∀ ψ : DirichletCharacter ℂ r,
          star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r)
            = ψ ((v.val : ZMod r)⁻¹) * ψ (un.val : ZMod r) := by
        intro ψ
        rw [rf_star_eq r ψ v]
      simp_rw [h1]
      exact DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
        (a := (v.val : ZMod r)) v.isUnit (un.val : ZMod r)
    have hf_un : rf_unitPhase r u un = e ((u : ℝ) * (n : ℝ) / (r : ℝ)) := by
      unfold rf_unitPhase
      have hval : ((un.val.val : ℕ)) = n % r := by
        rw [hun]
        exact ZMod.val_natCast r n
      rw [hval]
      exact (rf_e_nat_mod r hr_pos u n).symm
    have hRHS : (∑ ψ : DirichletCharacter ℂ r, rf_coeff r u ψ * ψ ((n : ℕ) : ZMod r))
        = ∑ ψ : DirichletCharacter ℂ r, rf_coeff r u ψ * ψ (un.val : ZMod r) := by
      apply Finset.sum_congr rfl
      intro ψ _
      rw [← hun]
    rw [hRHS]
    have hswap : (∑ ψ : DirichletCharacter ℂ r, rf_coeff r u ψ * ψ (un.val : ZMod r))
        = ((r.totient : ℕ) : ℂ)⁻¹ * ∑ v : (ZMod r)ˣ, rf_unitPhase r u v *
          (∑ ψ : DirichletCharacter ℂ r, star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r)) := by
      have h1 : ∀ ψ : DirichletCharacter ℂ r,
          rf_coeff r u ψ * ψ (un.val : ZMod r)
            = ((r.totient : ℕ) : ℂ)⁻¹
              * ((∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r)))
                * ψ (un.val : ZMod r)) := by
        intro ψ
        unfold rf_coeff
        ring
      simp_rw [h1, ← Finset.mul_sum]
      have h2 : ∀ ψ : DirichletCharacter ℂ r,
          (∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))) * ψ (un.val : ZMod r)
            = ∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r) := by
        intro ψ
        exact Finset.sum_mul _ _ _
      simp_rw [h2]
      rw [Finset.sum_comm]
      apply congrArg
      apply Finset.sum_congr rfl
      intro v _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
    rw [hswap]
    simp_rw [hInner]
    have hcollapse : (∑ v : (ZMod r)ˣ,
          rf_unitPhase r u v * (if v.val = un.val then ((r.totient : ℕ) : ℂ) else 0))
        = rf_unitPhase r u un * ((r.totient : ℕ) : ℂ) := by
      have h1 : ∀ v : (ZMod r)ˣ, v ≠ un →
          rf_unitPhase r u v * (if v.val = un.val then ((r.totient : ℕ) : ℂ) else 0) = 0 := by
        intro v hv
        have hne : ¬ (v.val = un.val) := fun heq => hv (Units.ext heq)
        rw [if_neg hne, mul_zero]
      have h2 : rf_unitPhase r u un * (if un.val = un.val then ((r.totient : ℕ) : ℂ) else 0)
          = rf_unitPhase r u un * ((r.totient : ℕ) : ℂ) := by
        rw [if_pos rfl]
      have hEq := Finset.sum_eq_single un (fun v _ hv => h1 v hv) (fun hmem => absurd (Finset.mem_univ un) hmem)
      rw [h2] at hEq
      exact hEq
    have hfin : ((r.totient : ℕ) : ℂ)⁻¹ * (rf_unitPhase r u un * ((r.totient : ℕ) : ℂ))
        = rf_unitPhase r u un := by
      have h : ((r.totient : ℕ) : ℂ)⁻¹ * ((r.totient : ℕ) : ℂ) = 1 :=
        inv_mul_cancel₀ hphi_neC
      calc ((r.totient : ℕ) : ℂ)⁻¹ * (rf_unitPhase r u un * ((r.totient : ℕ) : ℂ))
          = rf_unitPhase r u un * (((r.totient : ℕ) : ℂ)⁻¹ * ((r.totient : ℕ) : ℂ)) := by ring
        _ = rf_unitPhase r u un * 1 := by rw [h]
        _ = rf_unitPhase r u un := mul_one _
    -- goal after rw [hswap] + simp_rw [hInner] is e = φ⁻¹ * ∑_v ...
    rw [hcollapse, hfin]
    exact hf_un.symm

example : RationalFourierTask := RationalFourierTask_proof

end Erdos821.P4Rat

end

-- Source module Erdos821.P4Rat.PrimitiveInduction
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.P4Rat

open Blueprint.Analytic

/-- Every character mod r is represented by its primitive inducing character
in the packet of conductors at most Q, at all integers coprime to r. -/
def PrimitiveInductionTask : Prop :=
  ∀ (Q r : ℕ), 1 ≤ r → r ≤ Q → ∀ ψ : DirichletCharacter ℂ r,
    ∃ χ ∈ primitiveCharacters Q, ∀ n : ℕ, Nat.Coprime n r →
      charValue χ n = ψ (n : ZMod r)

lemma ind_conductor_cast_helper {m n : ℕ} (h : m = n) (χ : DirichletCharacter ℂ n) :
    (h ▸ χ).conductor = χ.conductor := by
  cases h
  rfl

lemma ind_apply_cast_nat_helper {m n : ℕ} (h : m = n) (χ : DirichletCharacter ℂ n)
    (k : ℕ) : (h ▸ χ) ((k : ZMod m)) = χ ((k : ZMod n)) := by
  cases h
  rfl

theorem PrimitiveInductionTask_proof : PrimitiveInductionTask := by
  intro Q r hr hQr ψ
  have hr_pos : 0 < r := by omega
  have : NeZero r := ⟨by omega⟩
  have hc_pos : 0 < ψ.conductor := Nat.pos_of_ne_zero ψ.conductor_ne_zero
  have hc_dvd : ψ.conductor ∣ r := ψ.conductor_dvd_level
  have hc_le : ψ.conductor ≤ r := Nat.le_of_dvd hr_pos hc_dvd
  have hc_leQ : ψ.conductor ≤ Q := le_trans hc_le hQr
  let qFin : Fin Q := ⟨ψ.conductor - 1, by omega⟩
  have h_eq : qFin.val + 1 = ψ.conductor := by
    show ψ.conductor - 1 + 1 = ψ.conductor
    exact Nat.sub_add_cancel hc_pos
  let χ₂ : DirichletCharacter ℂ (qFin.val + 1) :=
    h_eq ▸ ψ.primitiveCharacter
  have hPrim0 : ψ.primitiveCharacter.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hPrim : χ₂.IsPrimitive := by
    unfold DirichletCharacter.IsPrimitive at hPrim0 ⊢
    rw [ind_conductor_cast_helper h_eq ψ.primitiveCharacter, hPrim0]
    exact h_eq.symm
  let χ : CharacterIndex Q := ⟨qFin, χ₂⟩
  have hmem : χ ∈ primitiveCharacters Q := by
    simp only [primitiveCharacters, Finset.mem_filter, Finset.mem_univ, true_and]
    show χ₂.IsPrimitive
    exact hPrim
  refine ⟨χ, hmem, fun n hn => ?_⟩
  show χ₂ ((n : ZMod (qFin.val + 1))) = ψ ((n : ZMod r))
  have hcast : χ₂ ((n : ZMod (qFin.val + 1))) =
      ψ.primitiveCharacter ((n : ZMod ψ.conductor)) :=
    ind_apply_cast_nat_helper h_eq ψ.primitiveCharacter n
  rw [hcast]
  have hInt : ψ.primitiveCharacter (((n : ℤ)) : ZMod ψ.conductor) =
      ψ ((((n : ℤ))) : ZMod r) :=
    ψ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hNat : ψ.primitiveCharacter ((n : ZMod ψ.conductor)) = ψ ((n : ZMod r)) := by
    have h1 : ((((n : ℕ) : ℤ)) : ZMod ψ.conductor) = ((n : ZMod ψ.conductor)) := by
      rw [Int.cast_natCast]
    have h2 : ((((n : ℕ) : ℤ)) : ZMod r) = ((n : ZMod r)) := by
      rw [Int.cast_natCast]
    rw [← h1, ← h2]
    exact hInt
  exact hNat

example : PrimitiveInductionTask := PrimitiveInductionTask_proof

end Erdos821.P4Rat

end

-- Source module Erdos821.S34.RationalCharacterTasks
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
open Blueprint.Analytic

/-- §3 rational Fourier expansion, on the group of reduced residue classes.
Suggested proof: coefficient = normalized character transform of the unit
phase; reconstruct by DirichletCharacter.sum_char_inv_mul_char_eq, and use
OAI.LargePrimeGaps.character_transform_bound for the L1 estimate. -/
def RationalFourierTask : Prop :=
  ∀ (r : ℕ) (u : ℤ), 1 ≤ r →
    ∃ c : DirichletCharacter ℂ r → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (r.totient : ℝ) ∧
      ∀ n : ℕ, Nat.Coprime n r →
        e ((u : ℝ) * n / r) = ∑ ψ, c ψ * ψ (n : ZMod r)

/-- Every character mod r is represented by its primitive inducing character
in the packet of conductors at most Q, at all integers coprime to r. -/
def PrimitiveInductionTask : Prop :=
  ∀ (Q r : ℕ), 1 ≤ r → r ≤ Q → ∀ ψ : DirichletCharacter ℂ r,
    ∃ χ ∈ primitiveCharacters Q, ∀ n : ℕ, Nat.Coprime n r →
      charValue χ n = ψ (n : ZMod r)

end Erdos821.S34Core

end

-- Source module Erdos821.S34.RationalCharacterBridge
section
set_option autoImplicit false

namespace Erdos821.S34Core

theorem rationalFourierTask_proof : RationalFourierTask :=
  Erdos821.P4Rat.RationalFourierTask_proof

theorem primitiveInductionTask_proof : PrimitiveInductionTask :=
  Erdos821.P4Rat.PrimitiveInductionTask_proof

end Erdos821.S34Core

end

-- Source module Erdos821.S34.CellCount
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem occupied_cell_count {α : Type*} [Fintype α] (n : α → ℕ)
    (h H : ℝ) (hh : 0 < h) (hH : 0 ≤ H)
    (hn : ∀ x, Real.log (n x) ≤ H) :
    ((Finset.univ.image (fun x => cell h (n x))).card : ℝ) ≤ H / h + 1 := by
  have hfloor : 0 ≤ ⌊H / h⌋ := Int.floor_nonneg.mpr (div_nonneg hH hh.le)
  have hs : Finset.univ.image (fun x => cell h (n x)) ⊆ Finset.Icc 0 ⌊H / h⌋ := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_Icc.mpr
    constructor
    · exact Int.floor_nonneg.mpr (div_nonneg (Real.log_natCast_nonneg _) hh.le)
    · exact Int.floor_mono (div_le_div_of_nonneg_right (hn x) hh.le)
  have hc : ((Finset.Icc (0 : ℤ) ⌊H / h⌋).card : ℝ) = (⌊H / h⌋ : ℝ) + 1 := by
    have ht := Int.card_Icc_of_le (a := (0 : ℤ)) (b := ⌊H / h⌋) (by omega)
    simp only [sub_zero] at ht
    exact_mod_cast ht
  calc
    _ ≤ ((Finset.Icc (0 : ℤ) ⌊H / h⌋).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ = _ := hc
    _ ≤ _ := by linarith [Int.floor_le (H / h)]

theorem product_cell_count (P : Geometry) (x : ℝ) (G : PrimeGroups)
    (hL : 0 ≤ L x) (hT : 0 ≤ T x) (hG : Admissible P x G)
    (k : Fin G.size → ℕ) (m : ℕ) (hk : bigSlots G k m)
    (h : ℝ) (hh : 0 < h) :
    ((Finset.univ.image (fun z : Tuple G k => cell h (product G k z))).card : ℝ) ≤
      ((m : ℝ) * P.C₀ * T x * L x ^ P.d) / h + 1 := by
  apply occupied_cell_count (fun z => product G k z) h _ hh
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
      P.positive.2.1.le) hT) (Real.rpow_nonneg hL _)
  · exact fun z => (log_product_bounds P x G hL hG k m hk z).2

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.ProductDyads
section
set_option autoImplicit false
open scoped BigOperators Classical
open Filter

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

def dyadIndex (n : ℕ) : ℤ := cell (Real.log 2) n
def dyadScale (j : ℤ) : ℝ := Real.exp (Real.log 2 * j)

theorem dyadScale_pos (j : ℤ) : 0 < dyadScale j := Real.exp_pos _

theorem product_in_dyad (n : ℕ) (hn : 0 < n) :
    dyadScale (dyadIndex n) ≤ n ∧ (n : ℝ) < 2 * dyadScale (dyadIndex n) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow := Int.floor_le (Real.log n / Real.log 2)
  have hhigh := Int.lt_floor_add_one (Real.log n / Real.log 2)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo : Real.log 2 * (dyadIndex n : ℝ) ≤ Real.log n := by
    change Real.log 2 * (⌊Real.log n / Real.log 2⌋ : ℝ) ≤ _
    have h := (le_div_iff₀ hlog2).mp hlow
    nlinarith
  have hhi : Real.log n < Real.log 2 * (dyadIndex n : ℝ) + Real.log 2 := by
    change Real.log n < Real.log 2 * (⌊Real.log n / Real.log 2⌋ : ℝ) + Real.log 2
    have h := (div_lt_iff₀ hlog2).mp hhigh
    nlinarith
  constructor
  · simpa only [dyadScale, Real.exp_log hnR] using Real.exp_le_exp.mpr hlo
  · have ht := Real.exp_lt_exp.mpr hhi
    simpa only [Real.exp_add, Real.exp_log hnR, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      dyadScale, mul_comm] using ht

theorem eventually_product_cell_count (P : Geometry) (m : ℕ) (hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ((Finset.univ.image (fun z : Tuple G k => cell (L x ^ (-hexp)) (product G k z))).card : ℝ) ≤
        L x ^ (P.d + 1 + hexp) := by
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hd : 0 < P.d := by have h := P.ordered; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_log_count_bound ((m : ℝ) * P.C₀) (by positivity),
    hL.eventually_ge_atTop 1] with x hc hL1
  have hLpos : 0 < L x := by linarith
  have hT : 0 ≤ T x := Real.log_nonneg hL1
  have hp : 1 ≤ L x ^ (P.d + hexp) := Real.one_le_rpow hL1 (by linarith)
  intro G hG k hk
  have hcount := product_cell_count P x G hLpos.le hT hG k m hk
    (L x ^ (-hexp)) (Real.rpow_pos_of_pos hLpos _)
  apply hcount.trans
  calc
    _ = ((m : ℝ) * P.C₀ * T x) * L x ^ (P.d + hexp) + 1 := by
      rw [Real.rpow_neg hLpos.le, div_inv_eq_mul, Real.rpow_add hLpos]
      ring
    _ ≤ ((m : ℝ) * P.C₀ * T x + 1) * L x ^ (P.d + hexp) := by nlinarith
    _ ≤ L x * L x ^ (P.d + hexp) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLpos.le _)
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ (P.d + hexp) := by rw [Real.rpow_one]
        _ = L x ^ (1 + (P.d + hexp)) := (Real.rpow_add hLpos _ _).symm
        _ = _ := by congr 1; ring

theorem eventually_product_dyad_count (P : Geometry) (m : ℕ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ((Finset.univ.image (fun z : Tuple G k => dyadIndex (product G k z))).card : ℝ) ≤
        L x ^ (P.d + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hd : 0 < P.d := by have h := P.ordered; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_log_count_bound ((m : ℝ) * P.C₀ / Real.log 2) (by positivity),
    hL.eventually_ge_atTop 1] with x hc hL1
  have hLpos : 0 < L x := by linarith
  have hT : 0 ≤ T x := Real.log_nonneg hL1
  intro G hG k hk
  have hcount := product_cell_count P x G hLpos.le hT hG k m hk (Real.log 2) hlog2
  change ((Finset.univ.image (fun z : Tuple G k => dyadIndex (product G k z))).card : ℝ) ≤ _ at hcount
  apply hcount.trans
  have hp : 1 ≤ L x ^ P.d := Real.one_le_rpow hL1 hd.le
  calc
    _ = ((m : ℝ) * P.C₀ / Real.log 2 * T x) * L x ^ P.d + 1 := by ring
    _ ≤ ((m : ℝ) * P.C₀ / Real.log 2 * T x + 1) * L x ^ P.d := by nlinarith
    _ ≤ L x * L x ^ P.d := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLpos.le _)
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ P.d := by rw [Real.rpow_one]
        _ = L x ^ (1 + P.d) := (Real.rpow_add hLpos _ _).symm
        _ = _ := by congr 1; ring

theorem eventually_product_dyad_scale (P : Geometry) (m : ℕ) (A : ℝ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ∀ z : Tuple G k, L x ^ A ≤ dyadScale (dyadIndex (product G k z)) := by
  have hc : 0 < P.c := by have h := P.ordered; linarith [h.1, h.2.1, h.2.2.1]
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_power_le_label_scale A P.c (1 / 2) hc (by norm_num),
    hL.eventually_ge_atTop 0] with x hx hLx
  intro G hG k hk z
  have hn := tuple_product_pos G k z
  have hp := (log_product_bounds P x G hLx hG k m hk z).1
  have hpR : (0 : ℝ) < product G k z := by exact_mod_cast hn
  have he : Real.exp (L x ^ P.c) ≤ (product G k z : ℝ) := by
    simpa only [Real.exp_log hpR] using Real.exp_le_exp.mpr hp
  have hd := (product_in_dyad _ hn).2
  linarith

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.ComparisonGeometry
section
set_option autoImplicit false
open scoped BigOperators Classical
open Filter

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

def atomExponent (P : Geometry) (m : ℕ) : ℝ :=
  P.C₀ * (Real.log (Nat.factorial m) + m * Real.log (max 1 P.vmin⁻¹))

theorem atomExponent_nonneg (P : Geometry) (m : ℕ) : 0 ≤ atomExponent P m := by
  have hfac : (1 : ℝ) ≤ Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  have hf := Real.log_nonneg hfac
  have hm := Real.log_nonneg (le_max_left (1 : ℝ) P.vmin⁻¹)
  exact mul_nonneg P.positive.2.1.le (add_nonneg hf (mul_nonneg (Nat.cast_nonneg m) hm))

theorem eventually_cell_width (hexp : ℝ) (hh : 0 < hexp) :
    ∀ᶠ x in atTop, 0 < L x ^ (-hexp) ∧ L x ^ (-hexp) ≤ Real.log 2 := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have ht := (tendsto_rpow_neg_atTop hh).comp hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ht.eventually (eventually_lt_nhds hlog2), hL.eventually_gt_atTop 0] with x hx hLx
  exact ⟨Real.rpow_pos_of_pos hLx _, hx.le⟩

theorem eventually_big_prime_power (P : Geometry) (q : ℝ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ g ∈ G.big, ∀ p ∈ G.primes g, L x ^ q < (p : ℝ) := by
  have hc : 0 < P.c := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  filter_upwards [eventually_power_le_label_scale q P.c (1 / 2) hc (by norm_num)] with x hx
  intro G hG g hg p hp
  have hs : g ∉ G.small := (Finset.mem_sdiff.mp hg).2
  have hbound := hG.2.2.2.1 g p hp
  rw [if_neg hs] at hbound
  have he := Real.exp_pos (L x ^ P.c)
  linarith [hbound.1]

theorem eventually_dyad_denominator_log (P : Geometry) (m : ℕ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ a b, bigSlots G a m → bigSlots G b m →
      ∀ (X : Tuple G a) (Y : Tuple G b) (r : ℝ), 1 ≤ r →
        r ≤ dyadScale (dyadIndex (product G a X)) * dyadScale (dyadIndex (product G b Y)) →
        Real.log (2 * r) ≤ L x ^ (P.d + 1) := by
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hd : 0 < P.d := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_log_count_bound (2 * (m : ℝ) * P.C₀) (by positivity),
    hL.eventually_ge_atTop 1] with x hc hL1
  have hLp : 0 < L x := by linarith
  have hpow : 1 ≤ L x ^ P.d := Real.one_le_rpow hL1 hd.le
  intro G hG a b ha hb X Y r hr hrUV
  let U := dyadScale (dyadIndex (product G a X))
  let V := dyadScale (dyadIndex (product G b Y))
  have hU : 0 < U := dyadScale_pos _
  have hV : 0 < V := dyadScale_pos _
  have hlogU : Real.log U ≤ (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
    exact (Real.log_le_log hU (product_in_dyad _ (tuple_product_pos G a X)).1).trans
      (log_product_bounds P x G hLp.le hG a m ha X).2
  have hlogV : Real.log V ≤ (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
    exact (Real.log_le_log hV (product_in_dyad _ (tuple_product_pos G b Y)).1).trans
      (log_product_bounds P x G hLp.le hG b m hb Y).2
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hrp : 0 < r := by linarith
  have hlogr := Real.log_le_log hrp hrUV
  rw [Real.log_mul hU.ne' hV.ne'] at hlogr
  calc
    _ = Real.log 2 + Real.log r := Real.log_mul (by norm_num) hrp.ne'
    _ ≤ 1 + 2 * (m : ℝ) * P.C₀ * T x * L x ^ P.d := by linarith
    _ ≤ (2 * (m : ℝ) * P.C₀ * T x + 1) * L x ^ P.d := by nlinarith
    _ ≤ L x * L x ^ P.d := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLp.le _)
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ P.d := by rw [Real.rpow_one]
        _ = L x ^ (1 + P.d) := (Real.rpow_add hLp _ _).symm
        _ = _ := by congr 1; ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.BilinearDecayArithmetic
section
set_option autoImplicit false

namespace Erdos821.S34Core

noncomputable section

def bilinearDecay (U V r : ℝ) : ℝ :=
  1 / V + 1 / r + Real.log (2 * r) / U + r * Real.log (2 * r) / (U * V)

theorem bilinear_scale_sqrt_bound (U V r H : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hr : 1 ≤ r) (hH : 0 ≤ H) :
    Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) ≤
      4 * H * Real.sqrt (bilinearDecay U V r) := by
  let F := U + (1 + V / r) * (U + r * Real.log (2 * r))
  have hrpos : 0 < r := by linarith
  have hlog : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hUV : 0 < U * V := mul_pos hU hV
  have he : F / (U * V) = 2 / V + 1 / r + Real.log (2 * r) / U + r * Real.log (2 * r) / (U * V) := by
    dsimp [F]
    field_simp
    ring
  have hB : F / (U * V) ≤ 4 * bilinearDecay U V r := by
    rw [he]
    rw [show 2 / V = 2 * (1 / V) by ring]
    unfold bilinearDecay
    have h1 : 0 ≤ 1 / r := by positivity
    have h2 : 0 ≤ Real.log (2 * r) / U := div_nonneg hlog hU.le
    have h3 : 0 ≤ r * Real.log (2 * r) / (U * V) := by positivity
    have h4 : 0 ≤ 1 / V := by positivity
    linarith
  have heq : Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) * Real.sqrt F =
      2 * H * Real.sqrt (F / (U * V)) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * H / U),
      ← Real.sqrt_mul (by positivity : 0 ≤ (2 * H / U) * (2 * H / V))]
    have ha : (2 * H / U) * (2 * H / V) * F = (2 * H) ^ 2 * (F / (U * V)) := by ring
    rw [ha, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * H)]
  change Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) * Real.sqrt F ≤ _
  rw [heq]
  calc
    _ ≤ 2 * H * Real.sqrt (4 * bilinearDecay U V r) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num; ring

theorem bilinear_decay_minor_bound (U V r Q S Y : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hr : 1 ≤ r) (hQ : 0 < Q) (hS : 0 < S)
    (hY : 0 ≤ Y) (hrQ : Q < r) (hrS : r ≤ U * V / S)
    (hlog : Real.log (2 * r) ≤ Y) :
    bilinearDecay U V r ≤ 1 / V + 1 / Q + Y / U + Y / S := by
  have hrpos : 0 < r := by linarith
  have hlog0 : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  unfold bilinearDecay
  apply add_le_add
  · exact add_le_add (add_le_add (le_refl _) (one_div_le_one_div_of_le hQ hrQ.le))
      (div_le_div_of_nonneg_right hlog hU.le)
  · have hnum := mul_le_mul hrS hlog hlog0 (by positivity : 0 ≤ U * V / S)
    calc
      _ ≤ (U * V / S) * Y / (U * V) := div_le_div_of_nonneg_right hnum (mul_pos hU hV).le
      _ = _ := by field_simp

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.PrecisionPowers
section
set_option autoImplicit false

namespace Erdos821.S34Core
noncomputable section

def comparisonPowerQ (B κ d : ℝ) : ℝ := 2 * (B + κ + 10) + d + 3
def comparisonPowerH (B q C₄ : ℝ) : ℝ := 5 * q + C₄ + B + 20
def comparisonPowerXi (B d h : ℝ) : ℝ := 2 * B + d + 1 + h + 20
def comparisonPowerD (B q ξ : ℝ) : ℝ := B + ξ + 3 * q + 20

theorem rpow_nat_pow (L a : ℝ) (n : ℕ) (hL : 0 ≤ L) :
    (L ^ a) ^ n = L ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  congr 1
  ring

theorem sqrt_rpow (L a : ℝ) (hL : 0 ≤ L) : Real.sqrt (L ^ a) = L ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL]
  congr 1
  ring

theorem rpow_cost_absorption (L C a b : ℝ) (hL : 1 ≤ L) (hC : C ≤ L) (hab : b + 1 ≤ a) :
    C * L ^ b ≤ L ^ a := by
  have hp : 0 < L := by linarith
  calc
    _ ≤ L * L ^ b := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hp.le _)
    _ = L ^ (b + 1) := by
      calc
        _ = L ^ b * L ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
        _ = _ := (Real.rpow_add hp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL hab

theorem floor_rpow_bounds (L q : ℝ) (hL : 0 < L) (hpow : 2 ≤ L ^ q) :
    0 < (⌊L ^ q⌋₊ : ℝ) ∧ L ^ q / 2 ≤ (⌊L ^ q⌋₊ : ℝ) ∧ (⌊L ^ q⌋₊ : ℝ) ≤ L ^ q := by
  have hfloor := Nat.lt_floor_add_one (L ^ q)
  have hnonneg : (0 : ℝ) ≤ (⌊L ^ q⌋₊ : ℝ) := Nat.cast_nonneg _
  have hlow : L ^ q / 2 ≤ (⌊L ^ q⌋₊ : ℝ) := by linarith
  refine ⟨?_, hlow, Nat.floor_le (Real.rpow_nonneg hL.le _)⟩
  linarith

theorem minor_power_precision (L K B κ d U V r : ℝ)
    (hL : 2 ≤ L) (hK : 0 < K) (hKL : 60 * K ≤ L)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (hU : L ^ comparisonPowerQ B κ d ≤ U) (hV : L ^ comparisonPowerQ B κ d ≤ V)
    (hr : 1 ≤ r) (hrQ : (⌊L ^ comparisonPowerQ B κ d⌋₊ : ℝ) < r)
    (hrS : r ≤ U * V / L ^ comparisonPowerQ B κ d)
    (hlog : Real.log (2 * r) ≤ L ^ (d + 1)) :
    20 * K * L ^ κ * Real.sqrt (bilinearDecay U V r) ≤ L ^ (-B - 2) := by
  let q := comparisonPowerQ B κ d
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hq : 1 ≤ q := by dsimp [q, comparisonPowerQ]; linarith
  have hp2 : 2 ≤ L ^ q := hL.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hq)
  have hpowp : 0 < L ^ q := Real.rpow_pos_of_pos hLp _
  obtain ⟨hQp, hQlo, hQhi⟩ := floor_rpow_bounds L q hLp hp2
  have hUp : 0 < U := hpowp.trans_le hU
  have hVp : 0 < V := hpowp.trans_le hV
  have hminor := bilinear_decay_minor_bound U V r ⌊L ^ q⌋₊ (L ^ q) (L ^ (d + 1))
    hUp hVp hr hQp hpowp (Real.rpow_nonneg hLp.le _) hrQ hrS hlog
  have hVinv : 1 / V ≤ L ^ (-q) := by
    calc
      _ ≤ 1 / L ^ q := one_div_le_one_div_of_le hpowp hV
      _ = _ := by rw [Real.rpow_neg hLp.le, one_div]
  have hQinv : 1 / (⌊L ^ q⌋₊ : ℝ) ≤ 2 * L ^ (-q) := by
    calc
      _ ≤ 1 / (L ^ q / 2) := one_div_le_one_div_of_le (by positivity) hQlo
      _ = _ := by rw [Real.rpow_neg hLp.le]; ring
  have hUdiv : L ^ (d + 1) / U ≤ L ^ (d + 1 - q) := by
    rw [Real.rpow_sub hLp]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hLp.le _) hpowp hU
  have hcomp : L ^ (-q) ≤ L ^ (d + 1 - q) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hdec : bilinearDecay U V r ≤ 5 * L ^ (-2 * (B + κ + 11)) := by
    have hqeq : d + 1 - q = -2 * (B + κ + 11) := by dsimp [q, comparisonPowerQ]; ring
    rw [Real.rpow_sub hLp] at hUdiv
    have hsEq : L ^ (d + 1) / L ^ q = L ^ (-2 * (B + κ + 11)) := by rw [← Real.rpow_sub hLp, hqeq]
    rw [hsEq] at hminor hUdiv
    rw [hqeq] at hcomp
    linarith
  have hs5 : Real.sqrt 5 ≤ 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hroot : Real.sqrt (bilinearDecay U V r) ≤ 3 * L ^ (-(B + κ + 11)) := by
    calc
      _ ≤ Real.sqrt (5 * L ^ (-2 * (B + κ + 11))) := Real.sqrt_le_sqrt hdec
      _ = Real.sqrt 5 * L ^ (-(B + κ + 11)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5), sqrt_rpow L _ hLp.le]
        congr 1
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs5 (Real.rpow_nonneg hLp.le _)
  calc
    _ ≤ 20 * K * L ^ κ * (3 * L ^ (-(B + κ + 11))) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = 60 * K * L ^ (-B - 11) := by
      have he : L ^ κ * L ^ (-(B + κ + 11)) = L ^ (-B - 11) := by
        rw [← Real.rpow_add hLp]
        congr 1
        ring
      calc
        _ = 60 * K * (L ^ κ * L ^ (-(B + κ + 11))) := by ring
        _ = _ := by rw [he]
    _ ≤ _ := rpow_cost_absorption L (60 * K) (-B - 2) (-B - 11) hL1 hKL (by linarith)

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.MajorPrecision
section
set_option autoImplicit false

namespace Erdos821.S34Core
noncomputable section

theorem rpow_quot_product (L K a b c : ℝ) (hL : 0 < L) :
    L ^ a * (K * L ^ b) / L ^ c = K * L ^ (a + b - c) := by
  calc
    _ = K * (L ^ a * L ^ b / L ^ c) := by ring
    _ = _ := by rw [← Real.rpow_add hL, ← Real.rpow_sub hL]

theorem major_power_precision (L K B q d C₄ hExp ξExp DExp ζ NA NB : ℝ) (Q : ℕ)
    (hL : 3 ≤ L) (hK : 0 < K) (hKL : 3 * K ≤ L)
    (hπL : 2 * (1 + 64 * Real.pi) ≤ L)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hd : 0 ≤ d) (hC₄ : 0 ≤ C₄)
    (hhEq : hExp = comparisonPowerH B q C₄)
    (hξEq : ξExp = comparisonPowerXi B d hExp)
    (hDEq : DExp = comparisonPowerD B q ξExp)
    (hQ : (Q : ℝ) ≤ L ^ q) (hζ : |ζ| ≤ L ^ C₄)
    (hNA : NA ≤ L ^ (d + 1 + hExp)) (hNB : NB ≤ L ^ (d + 1 + hExp)) :
    (Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp) ≤ 1 ∧
    Real.sqrt ((NA + NB) * L ^ (-ξExp)) +
        (Q : ℝ) ^ 4 * (2 * L ^ (-hExp) * (|ζ| + 64 * Real.pi * L ^ q)) +
        3 * ((Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp)) * Real.sqrt (Q : ℝ) ≤ L ^ (-B) := by
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hKle : K ≤ L := by linarith
  let ε := (Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp)
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hQ2 : (Q : ℝ) ^ 2 ≤ L ^ (2 * q) := by
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
    simpa only [rpow_nat_pow L q 2 hLp.le, Nat.cast_ofNat] using ht
  have hQ4 : (Q : ℝ) ^ 4 ≤ L ^ (4 * q) := by
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 4
    simpa only [rpow_nat_pow L q 4 hLp.le, Nat.cast_ofNat] using ht
  have hε : ε ≤ K * L ^ (-B - q - 20) := by
    calc
      _ ≤ L ^ (2 * q) * (K * L ^ (-DExp)) / L ^ (-ξExp) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ2 (by positivity)) (by positivity)
      _ = _ := by
        rw [rpow_quot_product L K _ _ _ hLp]
        congr 1
        congr 1
        rw [hDEq]
        unfold comparisonPowerD
        ring
  have hε1 : ε ≤ 1 := by
    calc
      _ ≤ K * L ^ (-B - q - 20) := hε
      _ ≤ L ^ (0 : ℝ) := rpow_cost_absorption L K 0 (-B - q - 20) hL1 hKle (by linarith)
      _ = _ := Real.rpow_zero _
  have hdiscard : Real.sqrt ((NA + NB) * L ^ (-ξExp)) ≤ L ^ (-B - 2) := by
    have hm : (NA + NB) * L ^ (-ξExp) ≤ 2 * L ^ (-2 * B - 20) := by
      calc
        _ ≤ (2 * L ^ (d + 1 + hExp)) * L ^ (-ξExp) :=
          mul_le_mul_of_nonneg_right (by linarith [hNA, hNB]) (Real.rpow_nonneg hLp.le _)
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hLp]
          congr 1
          congr 1
          rw [hξEq]
          unfold comparisonPowerXi
          ring
    have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    calc
      _ ≤ Real.sqrt (2 * L ^ (-2 * B - 20)) := Real.sqrt_le_sqrt hm
      _ = Real.sqrt 2 * L ^ (-B - 10) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_rpow L _ hLp.le]
        congr 1
        congr 1
        ring
      _ ≤ 2 * L ^ (-B - 10) := mul_le_mul_of_nonneg_right hs2 (Real.rpow_nonneg hLp.le _)
      _ ≤ _ := rpow_cost_absorption L 2 (-B - 2) (-B - 10) hL1 (by linarith) (by linarith)
  have hfreeze : (Q : ℝ) ^ 4 * (2 * L ^ (-hExp) * (|ζ| + 64 * Real.pi * L ^ q)) ≤ L ^ (-B - 2) := by
    have hC : |ζ| + 64 * Real.pi * L ^ q ≤ (1 + 64 * Real.pi) * L ^ (q + C₄) := by
      have hz : L ^ C₄ ≤ L ^ (q + C₄) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hq' : L ^ q ≤ L ^ (q + C₄) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have ht := mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ 64 * Real.pi)
      nlinarith [hζ.trans hz]
    calc
      _ ≤ L ^ (4 * q) * (2 * L ^ (-hExp) * ((1 + 64 * Real.pi) * L ^ (q + C₄))) :=
        mul_le_mul hQ4 (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity) (by positivity)
      _ = (2 * (1 + 64 * Real.pi)) * L ^ (-B - 20) := by
        have he : L ^ (4 * q) * L ^ (-hExp) * L ^ (q + C₄) = L ^ (-B - 20) := by
          rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
          congr 1
          rw [hhEq]
          unfold comparisonPowerH
          ring
        calc
          _ = (2 * (1 + 64 * Real.pi)) * (L ^ (4 * q) * L ^ (-hExp) * L ^ (q + C₄)) := by ring
          _ = _ := by rw [he]
      _ ≤ _ := rpow_cost_absorption L _ (-B - 2) (-B - 20) hL1 hπL (by linarith)
  have hchar : 3 * ε * Real.sqrt (Q : ℝ) ≤ L ^ (-B - 2) := by
    have hrootQ : Real.sqrt (Q : ℝ) ≤ L ^ (q / 2) := by
      calc
        _ ≤ Real.sqrt (L ^ q) := Real.sqrt_le_sqrt hQ
        _ = _ := sqrt_rpow L q hLp.le
    calc
      _ ≤ 3 * (K * L ^ (-B - q - 20)) * L ^ (q / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hε (by norm_num)) hrootQ (Real.sqrt_nonneg _) (by positivity)
      _ = (3 * K) * L ^ (-B - q / 2 - 20) := by
        have he : L ^ (-B - q - 20) * L ^ (q / 2) = L ^ (-B - q / 2 - 20) := by
          rw [← Real.rpow_add hLp]
          congr 1
          ring
        calc
          _ = (3 * K) * (L ^ (-B - q - 20) * L ^ (q / 2)) := by ring
          _ = _ := by rw [he]
      _ ≤ _ := rpow_cost_absorption L (3 * K) (-B - 2) (-B - q / 2 - 20) hL1 hKL (by linarith)
  refine ⟨hε1, ?_⟩
  have hs := add_le_add (add_le_add hdiscard hfreeze) hchar
  have hlast := rpow_cost_absorption L 3 (-B) (-B - 2) hL1 hL (by linarith)
  exact hs.trans (by convert hlast using 1 <;> ring)

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.ProbabilityBilinear
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

def integerBilinearConstant : ℝ :=
  Classical.choose (integer_bilinear_proof 4 (by norm_num))

theorem integerBilinearConstant_pos : 0 < integerBilinearConstant :=
  (Classical.choose_spec (integer_bilinear_proof 4 (by norm_num))).1

theorem sum_product_fibers {α β : Type} [Fintype α] [DecidableEq β]
    (P : α → β) (a : α → ℂ) (F : β → ℂ) :
    (∑ n ∈ Finset.univ.image P, (∑ x, if P x = n then a x else 0) * F n) =
      ∑ x, a x * F (P x) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hp : P x ∈ Finset.univ.image P := Finset.mem_image_of_mem P (Finset.mem_univ x)
  simp [ite_mul, hp]

/-- Collapse arbitrary ordered tests to finite integer-product coefficients;
normalization is not needed for this reduction. -/
theorem weighted_bilinear_reduction {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (P : α → ℤ) (R : β → ℤ) (f : α → ℂ) (g : β → ℂ)
    (U V N M θ η : ℝ) (u : ℤ) (r : ℕ) (H₁ H₂ : ℝ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hθ : θ = (u : ℝ) / r + η) (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hP : ∀ x, N ≤ (P x : ℝ) ∧ (P x : ℝ) ≤ N + 4 * U)
    (hR : ∀ y, M ≤ (R y : ℝ) ∧ (R y : ℝ) ≤ M + 4 * V)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hρ₁ : ∀ n ∈ Finset.univ.image P, (∑ x, if P x = n then w x else 0) ≤ H₁)
    (hρ₂ : ∀ n ∈ Finset.univ.image R, (∑ y, if R y = n then v y else 0) ≤ H₂) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)‖ ≤
        integerBilinearConstant * Real.sqrt H₁ * weightedFrameNorm w f *
          Real.sqrt H₂ * weightedFrameNorm v g *
          Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  let K := integerBilinearConstant
  have hK : 0 < K := integerBilinearConstant_pos
  have hbil := (Classical.choose_spec (integer_bilinear_proof 4 (by norm_num))).2
  let a : ℤ → ℂ := fun n => ∑ x, if P x = n then (w x : ℂ) * f x else 0
  let b : ℤ → ℂ := fun n => ∑ y, if R y = n then (v y : ℂ) * g y else 0
  have hcollapse₁ := Erdos821.S34.Proofs.finite_collapse_l2 w hw P f
    (Finset.univ.image P) H₁ hH₁ hρ₁
  have hcollapse₂ := Erdos821.S34.Proofs.finite_collapse_l2 v hv R g
    (Finset.univ.image R) H₂ hH₂ hρ₂
  have hnorm₁ : Real.sqrt (∑ n ∈ Finset.univ.image P, ‖a n‖ ^ 2) ≤
      Real.sqrt H₁ * weightedFrameNorm w f := by
    calc
      _ ≤ Real.sqrt (H₁ * ∑ x, w x * ‖f x‖ ^ 2) := Real.sqrt_le_sqrt hcollapse₁
      _ = _ := by rw [Real.sqrt_mul hH₁]; rfl
  have hnorm₂ : Real.sqrt (∑ n ∈ Finset.univ.image R, ‖b n‖ ^ 2) ≤
      Real.sqrt H₂ * weightedFrameNorm v g := by
    calc
      _ ≤ Real.sqrt (H₂ * ∑ y, v y * ‖g y‖ ^ 2) := Real.sqrt_le_sqrt hcollapse₂
      _ = _ := by rw [Real.sqrt_mul hH₂]; rfl
  have hsum : (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)) =
      ∑ n ∈ Finset.univ.image P, ∑ t ∈ Finset.univ.image R,
        a n * b t * e (θ * n * t) := by
    symm
    calc
      _ = ∑ n ∈ Finset.univ.image P, ∑ y,
          a n * ((v y : ℂ) * g y) * e (θ * n * R y) := by
        apply Finset.sum_congr rfl
        intro n _
        simp only [mul_assoc (a n)]
        rw [← Finset.mul_sum]
        have ht := sum_product_fibers R (fun y => (v y : ℂ) * g y)
          (fun t => e (θ * n * t))
        change a n * (∑ t ∈ Finset.univ.image R, b t * e (θ * n * t)) = _
        rw [show (∑ t ∈ Finset.univ.image R, b t * e (θ * n * t)) =
          ∑ y, (v y : ℂ) * g y * e (θ * n * R y) from ht]
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ y, ∑ x, ((w x : ℂ) * f x) *
          (((v y : ℂ) * g y) * e (θ * P x * R y)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        simpa only [a, mul_assoc] using sum_product_fibers P
          (fun x => (w x : ℂ) * f x)
          (fun n => ((v y : ℂ) * g y) * e (θ * n * R y))
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
  rw [hsum]
  have hp' : ∀ n ∈ Finset.univ.image P, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ N + 4 * U := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact hP x
  have hr' : ∀ n ∈ Finset.univ.image R, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ M + 4 * V := by
    intro n hn
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hn
    exact hR y
  have hb := hbil U V N M θ η u r (Finset.univ.image P) (Finset.univ.image R)
    a b hU hV hr hu hθ hη hp' hr'
  have hn : K * Real.sqrt (∑ n ∈ Finset.univ.image P, ‖a n‖ ^ 2) *
      Real.sqrt (∑ t ∈ Finset.univ.image R, ‖b t‖ ^ 2) ≤
      K * (Real.sqrt H₁ * weightedFrameNorm w f) *
        (Real.sqrt H₂ * weightedFrameNorm v g) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hnorm₁ hK.le) hnorm₂
      (Real.sqrt_nonneg _)
    exact mul_nonneg hK.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ht := hb.trans (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))
  convert ht using 1 <;> ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.BilinearRestrictions
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem restricted_frame_norm_le {α : Type} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (f : α → ℂ) (s : Finset α) :
    weightedFrameNorm (fun x : ↥s => w x.val) (fun x => f x.val) ≤ weightedFrameNorm w f := by
  unfold weightedFrameNorm
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_coe_sort s (fun x => w x * ‖f x‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
    mul_nonneg (hw x) (sq_nonneg _)

theorem restricted_fiber_mass_le {α β : Type} [Fintype α] [DecidableEq β]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P : α → β) (s : Finset α) (n : β) :
    (∑ x : ↥s, if P x.val = n then w x.val else 0) ≤
      ∑ x, if P x = n then w x else 0 := by
  rw [Finset.sum_coe_sort s (fun x => if P x = n then w x else 0)]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro x _ _
  split_ifs
  · exact hw x
  · exact le_rfl

theorem bilinear_reduction_restricted {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (P : α → ℤ) (R : β → ℤ) (f : α → ℂ) (g : β → ℂ)
    (s : Finset α) (t : Finset β) (U V N M θ η : ℝ) (u : ℤ) (r : ℕ) (H₁ H₂ : ℝ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hθ : θ = (u : ℝ) / r + η) (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hP : ∀ x ∈ s, N ≤ (P x : ℝ) ∧ (P x : ℝ) ≤ N + 4 * U)
    (hR : ∀ y ∈ t, M ≤ (R y : ℝ) ∧ (R y : ℝ) ≤ M + 4 * V)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hρ₁ : ∀ n ∈ s.image P, (∑ x, if P x = n then w x else 0) ≤ H₁)
    (hρ₂ : ∀ n ∈ t.image R, (∑ y, if R y = n then v y else 0) ≤ H₂) :
    ‖∑ x ∈ s, ∑ y ∈ t, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)‖ ≤
      integerBilinearConstant * Real.sqrt H₁ * weightedFrameNorm w f *
        Real.sqrt H₂ * weightedFrameNorm v g *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  have hp (n : ℤ) (hn : n ∈ Finset.univ.image (fun x : ↥s => P x.val)) :
      (∑ x : ↥s, if P x.val = n then w x.val else 0) ≤ H₁ := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact (restricted_fiber_mass_le w hw P s (P x.val)).trans
      (hρ₁ _ (Finset.mem_image_of_mem P x.property))
  have hq (n : ℤ) (hn : n ∈ Finset.univ.image (fun y : ↥t => R y.val)) :
      (∑ y : ↥t, if R y.val = n then v y.val else 0) ≤ H₂ := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hn
    exact (restricted_fiber_mass_le v hv R t (R y.val)).trans
      (hρ₂ _ (Finset.mem_image_of_mem R y.property))
  have hb := weighted_bilinear_reduction
    (fun x : ↥s => w x.val) (fun y : ↥t => v y.val)
    (fun x => hw x.val) (fun y => hv y.val)
    (fun x => P x.val) (fun y => R y.val) (fun x => f x.val) (fun y => g y.val)
    U V N M θ η u r H₁ H₂ hU hV hr hu hθ hη
    (fun x => hP x.val x.property) (fun y => hR y.val y.property) hH₁ hH₂ hp hq
  have hs := restricted_frame_norm_le w hw f s
  have ht := restricted_frame_norm_le v hv g t
  have heq : (∑ x : ↥s, ∑ y : ↥t, (w x.val : ℂ) * (v y.val : ℂ) *
      f x.val * g y.val * e (θ * P x.val * R y.val)) =
      ∑ x ∈ s, ∑ y ∈ t, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y) := by
    rw [Finset.sum_coe_sort s (fun x => ∑ y : ↥t, (w x : ℂ) * (v y.val : ℂ) *
      f x * g y.val * e (θ * P x * R y.val))]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_coe_sort t (fun y => (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y))
  change ‖∑ x : ↥s, ∑ y : ↥t, (w x.val : ℂ) * (v y.val : ℂ) *
      f x.val * g y.val * e (θ * P x.val * R y.val)‖ ≤ _ at hb
  rw [heq] at hb
  apply hb.trans
  have hbase : 0 ≤ integerBilinearConstant * Real.sqrt H₁ :=
    mul_nonneg integerBilinearConstant_pos.le (Real.sqrt_nonneg _)
  have hleft := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs hbase) (Real.sqrt_nonneg H₂)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hleft ht (Real.sqrt_nonneg _) (by
      exact mul_nonneg (mul_nonneg hbase (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _)

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.ProbabilityDyads
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem atom_cap_on_range (G : PrimeGroups) (k : Fin G.size → ℕ)
    (s : Finset (Tuple G k)) (U H : ℝ) (hU : 0 < U) (hH : 0 ≤ H)
    (hlo : ∀ z ∈ s, U / 2 ≤ (product G k z : ℝ))
    (hρ : ∀ n : ℕ, 0 < n → rho G k n ≤ H / n) :
    ∀ n ∈ s.image (fun z => (product G k z : ℤ)),
      (∑ z, if (product G k z : ℤ) = n then tupleWeight G k z else 0) ≤ 2 * H / U := by
  intro n hn
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
  have he : (∑ D, if (product G k D : ℤ) = (product G k z : ℤ) then tupleWeight G k D else 0) =
      rho G k (product G k z) := by
    simp only [rho, Int.natCast_inj]
  rw [he]
  calc
    _ ≤ H / product G k z := hρ _ (tuple_product_pos G k z)
    _ ≤ H / (U / 2) := div_le_div_of_nonneg_left hH (by linarith) (hlo z hz)
    _ = _ := by field_simp

theorem probability_bilinear_dyads (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (s : Finset (Tuple G a)) (t : Finset (Tuple G b))
    (f : Tuple G a → ℂ) (g : Tuple G b → ℂ) (U V H θ η ζ : ℝ) (u : ℤ) (r : ℕ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hs : ∀ z ∈ s, U / 2 ≤ (product G a z : ℝ) ∧ (product G a z : ℝ) ≤ 4 * U)
    (ht : ∀ z ∈ t, V / 2 ≤ (product G b z : ℝ) ∧ (product G b z : ℝ) ≤ 4 * V)
    (hρa : ∀ n : ℕ, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n : ℕ, 0 < n → rho G b n ≤ H / n) :
    ‖∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
        f X * g Y * mellin (product G a X * product G b Y) ζ *
        e (θ * product G a X * product G b Y)‖ ≤
      integerBilinearConstant * Real.sqrt (2 * H / U) * tupleNorm G a f *
        Real.sqrt (2 * H / V) * tupleNorm G b g *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  have hUp : 0 < U := by linarith
  have hVp : 0 < V := by linarith
  let f' := fun X => f X * mellin (product G a X) ζ
  let g' := fun Y => g Y * mellin (product G b Y) ζ
  have hwa := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a
  have hwb := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b
  have hp (z : Tuple G a) (hz : z ∈ s) :
      U / 2 ≤ ((product G a z : ℤ) : ℝ) ∧ ((product G a z : ℤ) : ℝ) ≤ U / 2 + 4 * U := by
    norm_cast
    constructor
    · exact (hs z hz).1
    · linarith [(hs z hz).2]
  have hq (z : Tuple G b) (hz : z ∈ t) :
      V / 2 ≤ ((product G b z : ℤ) : ℝ) ∧ ((product G b z : ℤ) : ℝ) ≤ V / 2 + 4 * V := by
    norm_cast
    constructor
    · exact (ht z hz).1
    · linarith [(ht z hz).2]
  have hb := bilinear_reduction_restricted (tupleWeight G a) (tupleWeight G b) hwa hwb
    (fun X => (product G a X : ℤ)) (fun Y => (product G b Y : ℤ)) f' g' s t
    U V (U / 2) (V / 2) θ η u r (2 * H / U) (2 * H / V)
    hU hV hr hu hθ hη hp hq (by positivity) (by positivity)
    (atom_cap_on_range G a s U H hUp hH (fun z hz => (hs z hz).1) hρa)
    (atom_cap_on_range G b t V H hVp hH (fun z hz => (ht z hz).1) hρb)
  have heq : (∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
      f' X * g' Y * e (θ * (product G a X : ℤ) * (product G b Y : ℤ))) =
      ∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
        f X * g Y * mellin (product G a X * product G b Y) ζ *
        e (θ * product G a X * product G b Y) := by
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    have hX : (0 : ℝ) < product G a X := by exact_mod_cast tuple_product_pos G a X
    have hY : (0 : ℝ) < product G b Y := by exact_mod_cast tuple_product_pos G b Y
    simp only [f', g', Erdos821.P5Core.mellin_mul _ _ ζ hX hY, Int.cast_natCast]
    ring
  rw [heq] at hb
  have hf : weightedFrameNorm (tupleWeight G a) f' = tupleNorm G a f := by
    simp only [weightedFrameNorm, tupleNorm, f', norm_mul, Erdos821.P5Core.norm_mellin, mul_one]
  have hg : weightedFrameNorm (tupleWeight G b) g' = tupleNorm G b g := by
    simp only [weightedFrameNorm, tupleNorm, g', norm_mul, Erdos821.P5Core.norm_mellin, mul_one]
  rwa [hf, hg] at hb

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.TupleBilinear
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

def tuplePhase (G : PrimeGroups) (a b : Fin G.size → ℕ) (θ ζ : ℝ)
    (X : Tuple G a) (Y : Tuple G b) : ℂ :=
  mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y)

theorem tuple_norm_nonneg (G : PrimeGroups) (k : Fin G.size → ℕ) (f : Tuple G k → ℂ) :
    0 ≤ tupleNorm G k f := Real.sqrt_nonneg _

theorem supported_tuple_bilinear (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (f : Tuple G a → ℂ) (g : Tuple G b → ℂ) (U V H θ η ζ : ℝ) (u : ℤ) (r : ℕ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hf : ∀ X, f X ≠ 0 → U / 2 ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 4 * U)
    (hg : ∀ Y, g Y ≠ 0 → V / 2 ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 4 * V)
    (hρa : ∀ n : ℕ, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n : ℕ, 0 < n → rho G b n ≤ H / n) :
    ‖expect G a (fun X => expect G b (fun Y => f X * g Y * tuplePhase G a b θ ζ X Y))‖ ≤
      4 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) *
        tupleNorm G a f * tupleNorm G b g := by
  let s := Finset.univ.filter (fun X => f X ≠ 0)
  let t := Finset.univ.filter (fun Y => g Y ≠ 0)
  have hs (X : Tuple G a) (hX : X ∈ s) := hf X (Finset.mem_filter.mp hX).2
  have ht (Y : Tuple G b) (hY : Y ∈ t) := hg Y (Finset.mem_filter.mp hY).2
  have hb := probability_bilinear_dyads G a b s t f g U V H θ η ζ u r
    hU hV hH hr hu hθ hη hs ht hρa hρb
  have heq : expect G a (fun X => expect G b (fun Y => f X * g Y * tuplePhase G a b θ ζ X Y)) =
      ∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
        f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) := by
    unfold expect tuplePhase
    simp only [Finset.mul_sum]
    symm
    calc
      _ = ∑ X ∈ s, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
          f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) := by
        apply Finset.sum_congr rfl
        intro X _
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro Y _ hn
        have hy : g Y = 0 := by simpa [t] using hn
        simp [hy]
      _ = ∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
          f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro X _ hn
        have hx : f X = 0 := by simpa [s] using hn
        simp [hx]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro X _
        apply Finset.sum_congr rfl
        intro Y _
        ring
  rw [heq]
  apply hb.trans
  have hdec := bilinear_scale_sqrt_bound U V r H (by linarith) (by linarith)
    (by exact_mod_cast hr) hH
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdec integerBilinearConstant_pos.le) (tuple_norm_nonneg G a f))
        (tuple_norm_nonneg G b g)
  convert hm using 1 <;> ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.KernelDyadicSupport
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem kernel_dyadic_localization (G : PrimeGroups) (k : Fin G.size → ℕ)
    (Q : ℕ) (h ξ U : ℝ) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (D X : ℕ) (hD : 0 < D) (hX : 0 < X)
    (hlo : U ≤ (X : ℝ)) (hhi : (X : ℝ) ≤ 2 * U)
    (hne : cellKernel G k Q h ξ D X ≠ 0) :
    U / 2 ≤ (D : ℝ) ∧ (D : ℝ) ≤ 4 * U := by
  have hloc := abs_lt.mp (kernel_log_localization G k Q h ξ hh D X hne)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hl : Real.log X - Real.log 2 ≤ Real.log D := by linarith [hloc.1]
  have hu : Real.log D ≤ Real.log X + Real.log 2 := by linarith [hloc.2]
  have hel := Real.exp_le_exp.mpr hl
  have heu := Real.exp_le_exp.mpr hu
  rw [Real.exp_sub, Real.exp_log hXR, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hDR] at hel
  rw [Real.exp_add, Real.exp_log hXR, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hDR] at heu
  constructor <;> linarith

theorem transpose_apply_dyadic_support (G : PrimeGroups) (k : Fin G.size → ℕ)
    (Q : ℕ) (h ξ U : ℝ) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (f : Tuple G k → ℂ) (hf : ∀ X, f X ≠ 0 → U ≤ (product G k X : ℝ) ∧ (product G k X : ℝ) ≤ 2 * U)
    (D : Tuple G k) (hne : cellTransposeApply G k Q h ξ f D ≠ 0) :
    U / 2 ≤ (product G k D : ℝ) ∧ (product G k D : ℝ) ≤ 4 * U := by
  unfold cellTransposeApply expect at hne
  obtain ⟨X, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hK : cellKernel G k Q h ξ (product G k D) (product G k X) ≠ 0 := by
    intro hz
    simp only [hz, zero_mul, mul_zero] at ht
    exact ht rfl
  have hF : f X ≠ 0 := by
    intro hz
    simp only [hz, mul_zero] at ht
    exact ht rfl
  exact kernel_dyadic_localization G k Q h ξ U hh hh2 _ _
    (tuple_product_pos G k D) (tuple_product_pos G k X) (hf X hF).1 (hf X hF).2 hK

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.KernelReindex
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem sum_quad_reorder {α β γ δ M : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [AddCommMonoid M] (F : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem transpose_kernel_pairing {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (K : α → α → ℂ) (H : β → β → ℂ)
    (f : β → ℂ) (g : α → ℂ) (phase : α → β → ℂ) :
    (∑ X, ∑ Y, (w X : ℂ) * (v Y : ℂ) * star (f Y) * g X *
      (∑ D, ∑ E, (w D : ℂ) * (v E : ℂ) * K D X * H E Y * phase D E)) =
      ∑ D, ∑ E, (w D : ℂ) * (v E : ℂ) *
        (∑ X, (w X : ℂ) * K D X * g X) *
        (∑ Y, (v Y : ℂ) * H E Y * star (f Y)) * phase D E := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_quad_reorder]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.MinorDyadic
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem dyadic_comparison_bilinear (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ U V H θ η ζ : ℝ) (u : ℤ) (r : ℕ)
    (f : Tuple G b → ℂ) (g : Tuple G a → ℂ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ)) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (hg : ∀ X, g X ≠ 0 → U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hf : ∀ Y, f Y ≠ 0 → V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
    (hρa : ∀ n : ℕ, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n : ℕ, 0 < n → rho G b n ≤ H / n)
    (hFrameA : ∀ F : Tuple G a → ℂ, tupleNorm G a (cellTransposeApply G a Q h ξ F) ≤ 2 * tupleNorm G a F)
    (hFrameB : ∀ F : Tuple G b → ℂ, tupleNorm G b (cellTransposeApply G b Q h ξ F) ≤ 2 * tupleNorm G b F) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      20 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) * tupleNorm G b f * tupleNorm G a g := by
  let phase := tuplePhase G a b θ ζ
  let R := expect G b (fun Y => expect G a (fun X => star (f Y) * g X * phase X Y))
  let C := expect G b (fun Y => expect G a (fun X => star (f Y) * g X *
    expect G a (fun D => expect G b (fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) * phase D E))))
  let A := cellTransposeApply G a Q h ξ g
  let B := cellTransposeApply G b Q h ξ (fun Y => star (f Y))
  have hdecomp : comparisonError G a b Q h ξ θ ζ f g = R - C := by
    simp only [comparisonError, R, C, phase, tuplePhase, expect, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hR_eq : R = expect G a (fun X => expect G b (fun Y => g X * star (f Y) * phase X Y)) := by
    simp only [R, expect, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    ring
  have hC_eq : C = expect G a (fun D => expect G b (fun E => A D * B E * phase D E)) := by
    have ht := transpose_kernel_pairing (tupleWeight G a) (tupleWeight G b)
      (fun D X => cellKernel G a Q h ξ (product G a D) (product G a X))
      (fun E Y => cellKernel G b Q h ξ (product G b E) (product G b Y)) f g phase
    have hleft : C = (∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * star (f Y) * g X *
        (∑ D, ∑ E, (tupleWeight G a D : ℂ) * (tupleWeight G b E : ℂ) *
          cellKernel G a Q h ξ (product G a D) (product G a X) *
          cellKernel G b Q h ξ (product G b E) (product G b Y) * phase D E)) := by
      simp only [C, expect, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      apply Finset.sum_congr rfl
      intro Y _
      apply Finset.sum_congr rfl
      intro D _
      apply Finset.sum_congr rfl
      intro E _
      ring
    rw [hleft, ht]
    simp only [A, B, cellTransposeApply, expect, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro E _
    apply Finset.sum_congr rfl
    intro Y _
    apply Finset.sum_congr rfl
    intro X _
    ring
  have hg' (X : Tuple G a) (hX : g X ≠ 0) :
      U / 2 ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 4 * U := by
    have hx := hg X hX
    constructor <;> linarith
  have hf' (Y : Tuple G b) (hY : star (f Y) ≠ 0) :
      V / 2 ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 4 * V := by
    have hy := hf Y (by intro hz; simp [hz] at hY)
    constructor <;> linarith
  have hA (D : Tuple G a) (hD : A D ≠ 0) := transpose_apply_dyadic_support G a Q h ξ U hh hh2 g hg D hD
  have hB (E : Tuple G b) (hE : B E ≠ 0) :
      V / 2 ≤ (product G b E : ℝ) ∧ (product G b E : ℝ) ≤ 4 * V := by
    apply transpose_apply_dyadic_support G b Q h ξ V hh hh2 (fun Y => star (f Y)) _ E hE
    intro Y hY
    exact hf Y (by intro hz; simp [hz] at hY)
  have hrb := supported_tuple_bilinear G a b g (fun Y => star (f Y)) U V H θ η ζ u r
    hU hV hH hr hu hθ hη hg' hf' hρa hρb
  rw [← hR_eq, tupleNorm_star] at hrb
  have hcb := supported_tuple_bilinear G a b A B U V H θ η ζ u r
    hU hV hH hr hu hθ hη hA hB hρa hρb
  rw [← hC_eq] at hcb
  have hAn : tupleNorm G a A ≤ 2 * tupleNorm G a g := hFrameA g
  have hBn : tupleNorm G b B ≤ 2 * tupleNorm G b f := by
    simpa only [B, tupleNorm_star] using hFrameB (fun Y => star (f Y))
  have hk : 0 ≤ 4 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) integerBilinearConstant_pos.le) hH) (Real.sqrt_nonneg _)
  have hc_bound := hcb.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hAn hk) hBn (tuple_norm_nonneg G b B)
      (mul_nonneg hk (mul_nonneg (by norm_num) (tuple_norm_nonneg G a g))))
  rw [hdecomp]
  have hn := (norm_sub_le R C).trans (add_le_add hrb hc_bound)
  convert hn using 1 <;> ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.FrameReproduction
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section

theorem frame_apply_expansion {α κ γ : Type} [Fintype α] [Fintype γ]
    [DecidableEq κ] (w : α → ℝ) (c : α → κ) (χ : γ → α → ℂ)
    (ξ : ℝ) (X : α) (b : γ) (hret : ξ ≤ frameCellMass w c (c X)) :
    frameCellApply w c χ ξ (χ b) X =
      ∑ a, (frameCellMass w c (c X) : ℂ)⁻¹ * χ a X *
        (∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0) := by
  unfold frameCellApply
  calc
    _ = ∑ D, ∑ a, (frameCellMass w c (c X) : ℂ)⁻¹ * χ a X *
        (if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0) := by
      apply Finset.sum_congr rfl
      intro D _
      by_cases hD : c D = c X
      · simp only [frameCellKernel, hD, hret, and_self, ite_true,
          Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      · simp [frameCellKernel, hD]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

theorem frame_reproduction {α κ γ : Type} [Fintype α] [Fintype γ]
    [DecidableEq κ] (w : α → ℝ) (c : α → κ) (χ : γ → α → ℂ)
    (ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hχ : ∀ a x, ‖χ a x‖ ≤ 1) (X : α) (b : γ)
    (hret : ξ ≤ frameCellMass w c (c X))
    (hdiag : (∑ D, if c D = c X then
      (w D : ℂ) * star (χ b D) * χ b D else 0) = (frameCellMass w c (c X) : ℂ))
    (hgram : ∀ a : γ, a ≠ b →
      ‖∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0‖ ≤ δ) :
    ‖frameCellApply w c χ ξ (χ b) X - χ b X‖ ≤ (Fintype.card γ : ℝ) * δ / ξ := by
  let ν := frameCellMass w c (c X)
  let F := fun a : γ => (ν : ℂ)⁻¹ * χ a X *
    (∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0)
  have hν : 0 < ν := hξ.trans_le hret
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hb : F b = χ b X := by
    change (ν : ℂ)⁻¹ * χ b X *
      (∑ D, if c D = c X then (w D : ℂ) * star (χ b D) * χ b D else 0) = χ b X
    rw [hdiag]
    change (ν : ℂ)⁻¹ * χ b X * (ν : ℂ) = χ b X
    field_simp
  have heq : frameCellApply w c χ ξ (χ b) X - χ b X = ∑ a ∈ Finset.univ.erase b, F a := by
    rw [frame_apply_expansion w c χ ξ X b hret]
    change (∑ a, F a) - χ b X = _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), hb, add_sub_cancel_right]
  rw [heq]
  calc
    _ ≤ ∑ a ∈ Finset.univ.erase b, ‖F a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.univ.erase b, δ / ξ := by
      apply Finset.sum_le_sum
      intro a ha
      have hab := (Finset.mem_erase.mp ha).1
      dsimp [F]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
      calc
        _ ≤ ν⁻¹ * 1 * δ := mul_le_mul
          (mul_le_mul_of_nonneg_left (hχ a X) (inv_nonneg.mpr hν.le)) (hgram a hab)
          (norm_nonneg _) (by positivity)
        _ ≤ ξ⁻¹ * δ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by
            simpa only [one_div] using one_div_le_one_div_of_le hξ hret) hδ
        _ = _ := by ring
    _ ≤ (Fintype.card γ : ℝ) * δ / ξ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.univ.erase b).card : ℝ) ≤ (Fintype.card γ : ℝ) := by
        exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := b))
      calc
        _ ≤ (Fintype.card γ : ℝ) * (δ / ξ) := mul_le_mul_of_nonneg_right hc (div_nonneg hδ hξ.le)
        _ = _ := by ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.CharacterReproduction
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem tuple_product_coprime (G : PrimeGroups) (k : Fin G.size → ℕ)
    (r : ℕ) (hr : 0 < r)
    (hp : ∀ g, 0 < k g → ∀ p ∈ G.primes g, r < p) (z : Tuple G k) :
    Nat.Coprime (product G k z) r := by
  unfold product
  apply Nat.coprime_prod_left_iff.mpr
  intro g _
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  exact Nat.coprime_of_lt_prime hr.ne' (hp g (by have hj := j.isLt; omega) (z g j).val (z g j).property)
    (G.prime g (z g j).val (z g j).property)

theorem charValue_norm_of_coprime {Q : ℕ} (χ : CharacterIndex Q) (n : ℕ)
    (hn : Nat.Coprime n (χ.1.val + 1)) : ‖charValue χ n‖ = 1 := by
  have hu := (ZMod.isUnit_iff_coprime n (χ.1.val + 1)).mpr hn
  simpa only [charValue, IsUnit.unit_spec] using χ.2.unit_norm_eq_one hu.unit

theorem cell_character_reproduction (G : PrimeGroups) (k : Fin G.size → ℕ)
    (Q : ℕ) (h ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q)
    (hunit : ∀ z : Tuple G k, Nat.Coprime (product G k z) (χ.1.val + 1))
    (hgram : ∀ j : ℤ, ξ ≤ cellMass G k h j →
      ∀ ψ ∈ primitiveCharacters Q, ψ ≠ χ →
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue ψ (product G k z)) * charValue χ (product G k z) else 0)‖ ≤ δ)
    (X : Tuple G k) (hret : ξ ≤ cellMass G k h (cell h (product G k X))) :
    ‖cellApply G k Q h ξ (fun z => charValue χ (product G k z)) X -
        charValue χ (product G k X)‖ ≤ (Q : ℝ) ^ 2 * δ / ξ := by
  let w := tupleWeight G k
  let c := fun z : Tuple G k => cell h (product G k z)
  let chars := fun a : ↥(primitiveCharacters Q) => fun z : Tuple G k =>
    charValue a.val (product G k z)
  let b : ↥(primitiveCharacters Q) := ⟨χ, hχ⟩
  have hdiag : (∑ D, if c D = c X then
      (w D : ℂ) * star (chars b D) * chars b D else 0) = (frameCellMass w c (c X) : ℂ) := by
    simp only [frameCellMass, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro D _
    have hn := charValue_norm_of_coprime χ (product G k D) (hunit D)
    have hs : star (chars b D) * chars b D = 1 := by
      change star (charValue χ (product G k D)) * charValue χ (product G k D) = 1
      simp only [Complex.star_def, Complex.conj_mul', hn]
      norm_num
    split_ifs
    · rw [mul_assoc, hs, mul_one]
    · simp
  have hg (a : ↥(primitiveCharacters Q)) (hab : a ≠ b) :
      ‖∑ D, if c D = c X then (w D : ℂ) * star (chars a D) * chars b D else 0‖ ≤ δ := by
    have ha : a.val ≠ χ := fun he => hab (Subtype.ext he)
    simpa only [expect, w, c, chars, b, mul_ite, mul_zero, mul_assoc] using
      hgram (c X) hret a.val a.property ha
  have ht := frame_reproduction w c chars ξ δ hξ hδ
    (fun a D => primitiveCharacterTask_proof.2 Q a.val (product G k D)) X b hret hdiag hg
  have hk (D : Tuple G k) : frameCellKernel w c chars ξ D X =
      cellKernel G k Q h ξ (product G k D) (product G k X) := by
    unfold frameCellKernel
    change (if c D = c X ∧ ξ ≤ cellMass G k h (c X) then
      (cellMass G k h (c X) : ℂ)⁻¹ *
        ∑ a : ↥(primitiveCharacters Q), star (charValue a.val (product G k D)) *
          charValue a.val (product G k X) else 0) = _
    unfold cellKernel
    change (if cell h (product G k D) = cell h (product G k X) ∧ ξ ≤ cellMass G k h (cell h (product G k X)) then _ else _) = _
    split_ifs
    · congr 1
      exact Finset.sum_coe_sort (primitiveCharacters Q)
        (fun a => star (charValue a (product G k D)) * charValue a (product G k X))
    · rfl
  have he : frameCellApply w c chars ξ (chars b) X =
      cellApply G k Q h ξ (fun z => charValue χ (product G k z)) X := by
    simp only [frameCellApply, cellApply, expect, hk, w, chars, b, mul_assoc]
  rw [he] at ht
  change ‖cellApply G k Q h ξ (fun z => charValue χ (product G k z)) X -
    charValue χ (product G k X)‖ ≤ _ at ht
  apply ht.trans
  have hc : (Fintype.card ↥(primitiveCharacters Q) : ℝ) ≤ (Q : ℝ) ^ 2 := by
    simpa only [Fintype.card_coe] using (show ((primitiveCharacters Q).card : ℝ) ≤ (Q : ℝ) ^ 2 by
      exact_mod_cast primitiveCharacterTask_proof.1 Q)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hδ) hξ.le

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.ProbabilityPairing
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34Core

theorem weighted_l1_le_l2 {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hprob : ∑ x, w x = 1) (f : α → ℂ) :
    (∑ x, w x * ‖f x‖) ≤ Real.sqrt (∑ x, w x * ‖f x‖ ^ 2) := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x * ‖f x‖) (f := w) (g := fun x => w x * ‖f x‖ ^ 2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  rw [hprob, one_mul] at hc
  have hn : 0 ≤ ∑ x, w x * ‖f x‖ := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (norm_nonneg _)
  have he : 0 ≤ ∑ x, w x * ‖f x‖ ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hs := Real.sq_sqrt he
  nlinarith [Real.sqrt_nonneg (∑ x, w x * ‖f x‖ ^ 2)]

theorem independent_pairing_bound {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hwprob : ∑ x, w x = 1) (hvprob : ∑ y, v y = 1)
    (f : β → ℂ) (g : α → ℂ) (R : α → β → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hR : ∀ x y, ‖R x y‖ ≤ E) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ ≤
      E * Real.sqrt (∑ x, w x * ‖g x‖ ^ 2) * Real.sqrt (∑ y, v y * ‖f y‖ ^ 2) := by
  have hlw := weighted_l1_le_l2 w hw hwprob g
  have hlv := weighted_l1_le_l2 v hv hvprob f
  calc
    _ ≤ ∑ x, ∑ y, ‖(w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    _ ≤ ∑ x, ∑ y, E * (w x * ‖g x‖) * (v y * ‖f y‖) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw x), abs_of_nonneg (hv y)]
      have h := mul_le_mul_of_nonneg_left (hR x y)
        (mul_nonneg (mul_nonneg (mul_nonneg (hw x) (hv y)) (norm_nonneg (f y))) (norm_nonneg (g x)))
      convert h using 1 <;> ring
    _ = E * (∑ x, w x * ‖g x‖) * (∑ y, v y * ‖f y‖) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlw hE) hlv
        (Finset.sum_nonneg fun y _ => mul_nonneg (hv y) (norm_nonneg _)) (by positivity)

end Erdos821.S34Core

end
