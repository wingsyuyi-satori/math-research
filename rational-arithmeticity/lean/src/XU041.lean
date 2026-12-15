module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU022
public import XU039
public import XU040
public import XUCommon

@[expose] public section

-- Source module Erdos821.P9.AssignmentBounds
section
open scoped BigOperators
open Filter

namespace Erdos821.P9Core

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Every slot value stays below the upper endpoint of its band, including the rough slot. -/
theorem slotValue_le_bandUpper (C : Erdos821.Blueprint.CandidateData)
    (x : ℝ) (jstar : ℕ) (s : C.bands.Slot x)
    (v : C.bands.SlotValue x jstar s) :
    (v.val : ℝ) ≤ Real.exp (C.bands.c₂ * C.bands.scale x s.1.val) := by
  let lo := Real.exp (C.bands.c₁ * C.bands.scale x s.1.val)
  let hi := Real.exp (C.bands.c₂ * C.bands.scale x s.1.val)
  have hinterval : v.val ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ := by
    by_cases hs : s.1.val = jstar ∧ s.2.val = 0
    · have hv : v.val ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (Erdos821.Blueprint.Analytic.rough (Erdos821.Blueprint.Analytic.W x)) := by
        simpa [lo, hi, Erdos821.Blueprint.BandData.slotValues, hs] using v.property
      exact (Finset.mem_filter.mp hv).1
    · have hv : v.val ∈ C.bands.band x s.1.val := by
        simpa [lo, hi, Erdos821.Blueprint.BandData.slotValues, hs] using v.property
      exact (Finset.mem_filter.mp hv).1
  have hnat : v.val ≤ ⌊hi⌋₊ := (Finset.mem_Icc.mp hinterval).2
  have hcast : (v.val : ℝ) ≤ (⌊hi⌋₊ : ℝ) := by exact_mod_cast hnat
  exact hcast.trans (Nat.floor_le (Real.exp_nonneg _))


lemma one_sub_product_le_sum {s : Finset ℕ} (f : ℕ → ℝ)
    (hf0 : ∀ p ∈ s, 0 ≤ f p) (hf1 : ∀ p ∈ s, f p ≤ 1) :
    1 - ∏ p ∈ s, (1 - f p) ≤ ∑ p ∈ s, f p := by
  classical
  revert hf0 hf1
  induction s using Finset.induction_on with
  | empty => intro; simp
  | @insert p s hp ih =>
      intro hf0 hf1
      have hf0s : ∀ q ∈ s, 0 ≤ f q := by
        intro q hq
        exact hf0 q (Finset.mem_insert_of_mem hq)
      have hf1s : ∀ q ∈ s, f q ≤ 1 := by
        intro q hq
        exact hf1 q (Finset.mem_insert_of_mem hq)
      have hprod0 : 0 ≤ ∏ q ∈ s, (1 - f q) :=
        Finset.prod_nonneg (by intro q hq; linarith [hf1s q hq])
      have hprod1 : ∏ q ∈ s, (1 - f q) ≤ 1 :=
        Finset.prod_le_one₀
          (by intro q hq; linarith [hf1s q hq])
          (by intro q hq; linarith [hf0s q hq])
      have hrem : 0 ≤ 1 - ∏ q ∈ s, (1 - f q) := sub_nonneg.mpr hprod1
      have hmul : (1 - f p) * (1 - ∏ q ∈ s, (1 - f q)) ≤
          1 - ∏ q ∈ s, (1 - f q) := by
        calc
          (1 - f p) * (1 - ∏ q ∈ s, (1 - f q)) ≤
              1 * (1 - ∏ q ∈ s, (1 - f q)) :=
            mul_le_mul_of_nonneg_right
              (by linarith [hf0 p (Finset.mem_insert_self p s)]) hrem
          _ = 1 - ∏ q ∈ s, (1 - f q) := by ring
      simp only [Finset.prod_insert hp, Finset.sum_insert hp]
      have halg : 1 - ((1 - f p) * ∏ q ∈ s, (1 - f q)) =
          f p + (1 - f p) * (1 - ∏ q ∈ s, (1 - f q)) := by ring
      rw [halg]
      simpa [add_comm] using add_le_add_left (hmul.trans (ih hf0s hf1s)) (f p)


abbrev MicroIndexType (C : Erdos821.Blueprint.CandidateData) (x : ℝ) :=
  {j : ℕ // j ∈ Finset.Ico C.micro (C.bands.last x + 1)}

noncomputable def microSlotIndexEquiv (C : Erdos821.Blueprint.CandidateData)
    (x : ℝ) : MicroSlotSubtype C x ≃ MicroIndexType C x × Fin C.bands.r₀ where
  toFun s :=
    (⟨s.val.1.val, by
      have hlow : C.micro ≤ s.val.1.val := (Finset.mem_filter.mp s.property).2
      have hhigh : s.val.1.val < C.bands.last x + 1 := s.val.1.isLt
      exact Finset.mem_Ico.mpr ⟨by omega, hhigh⟩⟩,
      s.val.2)
  invFun q :=
    ⟨(⟨q.1.val, by
        have hhigh := (Finset.mem_Ico.mp q.1.property).2
        omega⟩, q.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_Ico.mp q.1.property).1⟩⟩
  left_inv s := by
    apply Subtype.ext
    rcases s with ⟨⟨⟨j, hj⟩, r⟩, hs⟩
    rfl
  right_inv q := by
    rcases q with ⟨⟨j, hj⟩, r⟩
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

theorem microSlot_exponent_sum (C : Erdos821.Blueprint.CandidateData)
    (x : ℝ) (hratio : C.bands.ratio = 2) :
    (∑ s : MicroSlotSubtype C x,
      C.bands.c₂ * C.bands.scale x s.val.1.val) =
      (C.bands.r₀ : ℝ) * C.bands.c₂ * C.bands.s' *
        Erdos821.Blueprint.Analytic.L x *
        (∑ j ∈ Finset.Ico C.micro (C.bands.last x + 1), (1 / (2 : ℝ) ^ j)) := by
  classical
  let e := microSlotIndexEquiv C x
  calc
    (∑ s : MicroSlotSubtype C x,
        C.bands.c₂ * C.bands.scale x s.val.1.val) =
      ∑ q : MicroIndexType C x × Fin C.bands.r₀,
        C.bands.c₂ * C.bands.scale x q.1.val := by
          exact Fintype.sum_equiv e
            (fun s => C.bands.c₂ * C.bands.scale x s.val.1.val)
            (fun q => C.bands.c₂ * C.bands.scale x q.1.val)
            (by intro s; rfl)
    _ = ∑ j : MicroIndexType C x, ∑ i : Fin C.bands.r₀,
          C.bands.c₂ * C.bands.scale x j.val := by
      rw [Fintype.sum_prod_type]
    _ = ∑ j : MicroIndexType C x,
          (C.bands.r₀ : ℝ) * (C.bands.c₂ * C.bands.scale x j.val) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp
    _ = (C.bands.r₀ : ℝ) * C.bands.c₂ * C.bands.s' *
          Erdos821.Blueprint.Analytic.L x *
          (∑ j : MicroIndexType C x, (1 / (2 : ℝ) ^ j.val)) := by
      simp_rw [Erdos821.Blueprint.BandData.scale, hratio]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hpow : (2 : ℝ) ^ j.val ≠ 0 := by positivity
      field_simp [hpow]
      <;> ring
    _ = _ := by
      change (C.bands.r₀ : ℝ) * C.bands.c₂ * C.bands.s' *
          Erdos821.Blueprint.Analytic.L x *
          (∑ j : {j : ℕ // j ∈ Finset.Ico C.micro (C.bands.last x + 1)},
            (1 / (2 : ℝ) ^ j.val)) = _
      congr 1
      exact Finset.sum_coe_sort
        (Finset.Ico C.micro (C.bands.last x + 1))
        (fun j : ℕ => (1 / (2 : ℝ) ^ j))

theorem microSlot_exponent_sum_le (C : Erdos821.Blueprint.CandidateData)
    (x : ℝ) (hvalid : C.bands.Valid) (hratio : C.bands.ratio = 2)
    (htail : 2 * (C.bands.r₀ : ℝ) * C.bands.c₂ * C.bands.s' /
      (2 : ℝ) ^ C.micro ≤ 1 / 25)
    (hL : 0 ≤ Erdos821.Blueprint.Analytic.L x) :
    (∑ s : MicroSlotSubtype C x,
      C.bands.c₂ * C.bands.scale x s.val.1.val) ≤
      Erdos821.Blueprint.Analytic.L x / 25 := by
  rw [microSlot_exponent_sum C x hratio]
  have hgeom0 := geom_sum_Ico_le_of_lt_one
    (x := (1 / 2 : ℝ)) (m := C.micro) (n := C.bands.last x + 1)
    (by norm_num) (by norm_num)
  have hgeom :
      (∑ j ∈ Finset.Ico C.micro (C.bands.last x + 1), (1 / (2 : ℝ) ^ j)) ≤
        2 * (1 / (2 : ℝ) ^ C.micro) := by
    calc
      (∑ j ∈ Finset.Ico C.micro (C.bands.last x + 1), (1 / (2 : ℝ) ^ j)) =
          ∑ j ∈ Finset.Ico C.micro (C.bands.last x + 1), (1 / 2 : ℝ) ^ j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [div_eq_mul_inv, inv_pow]
      _ ≤ (1 / 2 : ℝ) ^ C.micro / (1 - 1 / 2 : ℝ) := hgeom0
      _ = 2 * (1 / (2 : ℝ) ^ C.micro) := by
        field_simp
        rw [← mul_pow]
        norm_num
  have hcoeff : 0 ≤ (C.bands.r₀ : ℝ) * C.bands.c₂ * C.bands.s' *
      Erdos821.Blueprint.Analytic.L x := by
    rcases hvalid with ⟨hr₀, hc₁, hc₁₂, hs', hratio', hsmall, hvalidTail⟩
    have hr₀R : (0 : ℝ) ≤ C.bands.r₀ := by exact_mod_cast (Nat.zero_le C.bands.r₀)
    have hc₂ : 0 < C.bands.c₂ := hc₁.trans hc₁₂
    exact mul_nonneg (mul_nonneg (mul_nonneg hr₀R hc₂.le) hs'.le) hL
  calc
    _ ≤ (C.bands.r₀ : ℝ) * C.bands.c₂ * C.bands.s' *
        Erdos821.Blueprint.Analytic.L x * (2 * (1 / (2 : ℝ) ^ C.micro)) :=
      mul_le_mul_of_nonneg_left hgeom hcoeff
    _ = (2 * (C.bands.r₀ : ℝ) * C.bands.c₂ * C.bands.s' /
          (2 : ℝ) ^ C.micro) * Erdos821.Blueprint.Analytic.L x := by
      field_simp
      <;> ring
    _ ≤ Erdos821.Blueprint.Analytic.L x / 25 := by
      calc
        _ ≤ (1 / 25 : ℝ) * Erdos821.Blueprint.Analytic.L x :=
          mul_le_mul_of_nonneg_right htail hL
        _ = Erdos821.Blueprint.Analytic.L x / 25 := by ring

theorem microAssignmentProduct_le_x_rpow
    (C : Erdos821.Blueprint.CandidateData) (x : ℝ) (jstar : ℕ)
    (hvalid : C.bands.Valid) (hratio : C.bands.ratio = 2)
    (htail : 2 * (C.bands.r₀ : ℝ) * C.bands.c₂ * C.bands.s' /
      (2 : ℝ) ^ C.micro ≤ 1 / 25)
    (hx : 1 < x) (m : MicroAssignments C x jstar) :
    (microAssignmentProduct C x jstar m : ℝ) ≤ x ^ (1 / 25 : ℝ) := by
  have hL : 0 ≤ Erdos821.Blueprint.Analytic.L x := by
    dsimp [Erdos821.Blueprint.Analytic.L]
    exact Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)
  have hprodCast : (microAssignmentProduct C x jstar m : ℝ) =
      ∏ s : MicroSlotSubtype C x, ((m s).val : ℝ) := by
    simp [microAssignmentProduct, Nat.cast_prod]
  have hprod : (∏ s : MicroSlotSubtype C x, ((m s).val : ℝ)) ≤
      ∏ s : MicroSlotSubtype C x,
        Real.exp (C.bands.c₂ * C.bands.scale x s.val.1.val) := by
    apply Finset.prod_le_prod₀
    · intro s hs
      exact Nat.cast_nonneg _
    · intro s hs
      exact slotValue_le_bandUpper C x jstar s.val (m s)
  have hsum := microSlot_exponent_sum_le C x hvalid hratio htail hL
  calc
    (microAssignmentProduct C x jstar m : ℝ) =
        ∏ s : MicroSlotSubtype C x, ((m s).val : ℝ) := hprodCast
    _ ≤ ∏ s : MicroSlotSubtype C x,
        Real.exp (C.bands.c₂ * C.bands.scale x s.val.1.val) := hprod
    _ = Real.exp (∑ s : MicroSlotSubtype C x,
        C.bands.c₂ * C.bands.scale x s.val.1.val) := by rw [← Real.exp_sum]
    _ ≤ Real.exp (Erdos821.Blueprint.Analytic.L x / 25) :=
      Real.exp_le_exp.mpr hsum
    _ = x ^ (1 / 25 : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
      congr 1
      dsimp [Erdos821.Blueprint.Analytic.L]
      ring

theorem markProduct_le_exp_groupSize
    (P : Erdos821.Blueprint.Analytic.Geometry)
    (G : Erdos821.Blueprint.Analytic.PrimeGroups) (x : ℝ) (u : ℕ)
    (hAdm : Erdos821.Blueprint.Analytic.Admissible P x G)
    (hL : 1 ≤ Erdos821.Blueprint.Analytic.L x)
    (hb : P.b = 1 / 5) (hd : P.d = 2 / 5)
    (marks : MarkChoices G u) :
    (markProduct G u marks : ℝ) ≤
      Real.exp ((G.size : ℝ) * Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ)) := by
  classical
  rcases hAdm with ⟨hsmallCount, hbigCount, hmass, hprime, hinterval⟩
  have hbound (g : Fin G.size) :
      ((marks g).val : ℝ) ≤ Real.exp (Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ)) := by
    have hgroup := (Finset.mem_filter.mp (marks g).property).1
    have hprime' := hprime g (marks g).val hgroup
    by_cases hg : g ∈ G.small
    · rw [if_pos hg] at hprime'
      have hup : ((marks g).val : ℝ) ≤ Real.exp (Erdos821.Blueprint.Analytic.L x ^ P.b) :=
        hprime'.2
      have hpow : Erdos821.Blueprint.Analytic.L x ^ P.b ≤
          Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) := by
        rw [hb]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      exact hup.trans (Real.exp_le_exp.mpr hpow)
    · rw [if_neg hg] at hprime'
      simpa [hd] using hprime'.2
  have hprod : (markProduct G u marks : ℝ) ≤
      ∏ g : Fin G.size, Real.exp (Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ)) := by
    rw [markProduct, Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro g hg
      exact Nat.cast_nonneg _
    · intro g hg
      exact hbound g
  calc
    (markProduct G u marks : ℝ) ≤
        ∏ g : Fin G.size, Real.exp (Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ)) := hprod
    _ = Real.exp ((G.size : ℝ) *
          Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ)) := by
      simp [Finset.prod_const, Real.exp_nat_mul, mul_comm]

theorem groupSize_le_two_C0_T
    (P : Erdos821.Blueprint.Analytic.Geometry)
    (G : Erdos821.Blueprint.Analytic.PrimeGroups) (x : ℝ)
    (hAdm : Erdos821.Blueprint.Analytic.Admissible P x G) :
    (G.size : ℝ) ≤ 2 * P.C₀ * Erdos821.Blueprint.Analytic.T x := by
  classical
  rcases hAdm with ⟨hsmall, hbig, hmass, hprime, hinterval⟩
  have hdisj : Disjoint G.small G.big := by
    refine Finset.disjoint_left.mpr ?_
    intro g hg hgb
    exact (Finset.mem_sdiff.mp hgb).2 hg
  have hunion : G.small ∪ G.big = Finset.univ := by
    ext g
    simp [Erdos821.Blueprint.Analytic.PrimeGroups.big]
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  have hsize : G.size = G.small.card + G.big.card := by
    simpa using hcard
  have hsizeR : (G.size : ℝ) = G.small.card + G.big.card := by
    exact_mod_cast hsize
  rcases hsmall with ⟨hsmallLo, hsmallHi⟩
  rcases hbig with ⟨hbigLo, hbigHi⟩
  have hs : (G.small.card : ℝ) ≤ P.C₀ * Erdos821.Blueprint.Analytic.T x := hsmallHi
  have hb : (G.big.card : ℝ) ≤ P.C₀ * Erdos821.Blueprint.Analytic.T x := hbigHi
  rw [hsizeR]
  linarith

theorem markProduct_le_x_half
    (P : Erdos821.Blueprint.Analytic.Geometry)
    (G : Erdos821.Blueprint.Analytic.PrimeGroups) (x : ℝ) (u : ℕ)
    (hAdm : Erdos821.Blueprint.Analytic.Admissible P x G)
    (hL : 1 ≤ Erdos821.Blueprint.Analytic.L x)
    (hLpow : 40 * P.C₀ ≤ Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ))
    (hb : P.b = 1 / 5) (hd : P.d = 2 / 5) (hx : 1 < x)
    (marks : MarkChoices G u) :
    (markProduct G u marks : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
  have hC0 : 0 ≤ P.C₀ := P.positive.2.1.le
  have hlogL : 1 ≤ Real.log x := by
    simpa [Erdos821.Blueprint.Analytic.L] using hL
  have hlog : Erdos821.Blueprint.Analytic.T x ≤
      10 * Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) := by
    dsimp [Erdos821.Blueprint.Analytic.T]
    calc
      Real.log (Erdos821.Blueprint.Analytic.L x) ≤
          (Erdos821.Blueprint.Analytic.L x) ^ (1 / 10 : ℝ) / (1 / 10 : ℝ) :=
        Real.log_le_rpow_div (x := Erdos821.Blueprint.Analytic.L x)
          (by linarith) (ε := (1 / 10 : ℝ)) (by norm_num)
      _ = 10 * Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) := by
        field_simp
        <;> ring
  have hsmallPow : Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) ≤
      Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hLpos : 0 < Erdos821.Blueprint.Analytic.L x := by linarith
  have hpowSq : Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) *
      Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) =
        Erdos821.Blueprint.Analytic.L x := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hpowMul : Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) *
      Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) =
        Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by
    calc
      _ = Erdos821.Blueprint.Analytic.L x ^ ((1 / 10 : ℝ) + (2 / 5 : ℝ)) :=
        (Real.rpow_add hLpos _ _).symm
      _ = Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by congr 1 <;> norm_num
  have hpowSq : Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) *
      Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) = Erdos821.Blueprint.Analytic.L x := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hlargePow : 40 * P.C₀ ≤ Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) :=
    hLpow.trans hsmallPow
  have hexp : (G.size : ℝ) * Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) ≤
      Erdos821.Blueprint.Analytic.L x / 2 := by
    have hsize := groupSize_le_two_C0_T P G x hAdm
    have hbound : (G.size : ℝ) * Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) ≤
        20 * P.C₀ * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ (2 * P.C₀ * Erdos821.Blueprint.Analytic.T x) *
            Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg (by linarith) _)
        _ ≤ (2 * P.C₀ * (10 * Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ))) *
            Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) hC0))
            (Real.rpow_nonneg (by linarith) _)
        _ = 20 * P.C₀ * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by
          calc
            (2 * P.C₀ * (10 * Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ))) *
                Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) =
              20 * P.C₀ * (Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) *
                Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ)) := by ring
            _ = 20 * P.C₀ * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by
              rw [hpowMul]
    calc
      _ ≤ 20 * P.C₀ * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := hbound
      _ ≤ Erdos821.Blueprint.Analytic.L x / 2 := by
        calc
          20 * P.C₀ * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) =
              (40 * P.C₀) * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) / 2 := by ring
          _ ≤ Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) *
                Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) / 2 := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlargePow (Real.rpow_nonneg (by linarith) _))
              (by norm_num)
          _ = Erdos821.Blueprint.Analytic.L x / 2 := by rw [hpowSq]
  have hexpMark := markProduct_le_exp_groupSize P G x u hAdm hL hb hd marks
  have hmarkExp : (markProduct G u marks : ℝ) ≤
      Real.exp (Erdos821.Blueprint.Analytic.L x / 2) :=
    hexpMark.trans (Real.exp_le_exp.mpr hexp)
  calc
    (markProduct G u marks : ℝ) ≤
        Real.exp (Erdos821.Blueprint.Analytic.L x / 2) := hmarkExp
    _ = x ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
      congr 1
      dsimp [Erdos821.Blueprint.Analytic.L]
      ring

theorem candidate_micro_mark_product_le_x_three_fifths
    (C : Erdos821.Blueprint.CandidateData) (δ x : ℝ) (jstar u : ℕ)
    (hC : C.Geometry δ)
    (hAdm : Erdos821.Blueprint.Analytic.Admissible C.bands.geometry x
      (C.bands.groups x))
    (hx : 1 < x) (hL : 1 ≤ Erdos821.Blueprint.Analytic.L x)
    (hLpow : 40 * C.bands.geometry.C₀ ≤
      Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ))
    (m : MicroAssignments C x jstar) (marks : MarkChoices (C.bands.groups x) u) :
    ((microAssignmentProduct C x jstar m * markProduct (C.bands.groups x) u marks : ℕ) : ℝ) ≤
      x ^ (3 / 5 : ℝ) := by
  rcases hC with ⟨hvalid, hc₁, hc₂, hratio, hs', hδ, hlast, hprefix, hgap,
    hq, hell, ha, hb, hc, hd, hmicro, hlo, hhi, htheta, htailBound, htail,
    hpsiSmooth, hpsiSupport, hpsiNonneg, hpsiPositive⟩
  have hmicro := microAssignmentProduct_le_x_rpow C x jstar hvalid hratio htailBound hx m
  have hmark := markProduct_le_x_half C.bands.geometry (C.bands.groups x) x u
    hAdm hL hLpow hb hd hx marks
  have hxpos : 0 < x := by linarith
  have hprodNat :
      ((microAssignmentProduct C x jstar m *
        markProduct (C.bands.groups x) u marks : ℕ) : ℝ) =
        (microAssignmentProduct C x jstar m : ℝ) *
          (markProduct (C.bands.groups x) u marks : ℝ) := by simp
  calc
    ((microAssignmentProduct C x jstar m *
        markProduct (C.bands.groups x) u marks : ℕ) : ℝ) =
        (microAssignmentProduct C x jstar m : ℝ) *
          (markProduct (C.bands.groups x) u marks : ℝ) := hprodNat
    _ ≤ x ^ (1 / 25 : ℝ) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul hmicro hmark (Nat.cast_nonneg _) (Real.rpow_nonneg hxpos.le _)
    _ = x ^ ((1 / 25 : ℝ) + (1 / 2 : ℝ)) :=
      (Real.rpow_add hxpos _ _).symm
    _ ≤ x ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)




theorem markProduct_le_x_rpow_epsilon
    (P : Erdos821.Blueprint.Analytic.Geometry)
    (G : Erdos821.Blueprint.Analytic.PrimeGroups) (x : ℝ) (u : ℕ)
    (hAdm : Erdos821.Blueprint.Analytic.Admissible P x G)
    (hL : 1 ≤ Erdos821.Blueprint.Analytic.L x)
    (ε : ℝ) (hε : 0 < ε)
    (hLbig : 20 * P.C₀ ≤ ε * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ))
    (hb : P.b = 1 / 5) (hd : P.d = 2 / 5) (hx : 1 < x)
    (marks : MarkChoices G u) :
    (markProduct G u marks : ℝ) ≤ x ^ ε := by
  have hC₀ : 0 ≤ P.C₀ := P.positive.2.1.le
  have hlogL : 1 ≤ Real.log x := by
    simpa [Erdos821.Blueprint.Analytic.L] using hL
  have hlog : Erdos821.Blueprint.Analytic.T x ≤
      10 * Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) := by
    dsimp [Erdos821.Blueprint.Analytic.T]
    calc
      Real.log (Erdos821.Blueprint.Analytic.L x) ≤
          Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) / (1 / 10 : ℝ) :=
        Real.log_le_rpow_div (x := Erdos821.Blueprint.Analytic.L x)
          (by linarith) (ε := (1 / 10 : ℝ)) (by norm_num)
      _ = 10 * Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) := by
        field_simp
        <;> ring
  have hLpos : 0 < Erdos821.Blueprint.Analytic.L x := by linarith
  have hpowMul : Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) *
      Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) =
        Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by
    calc
      _ = Erdos821.Blueprint.Analytic.L x ^ ((1 / 10 : ℝ) + (2 / 5 : ℝ)) :=
        (Real.rpow_add hLpos _ _).symm
      _ = Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by congr 1 <;> norm_num
  have hpowSq : Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) *
      Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) =
        Erdos821.Blueprint.Analytic.L x := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hsize := groupSize_le_two_C0_T P G x hAdm
  have hbound : (G.size : ℝ) * Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) ≤
      20 * P.C₀ * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (2 * P.C₀ * Erdos821.Blueprint.Analytic.T x) *
          Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg (by linarith) _)
      _ ≤ (2 * P.C₀ * (10 * Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ))) *
          Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) hC₀))
          (Real.rpow_nonneg (by linarith) _)
      _ = 20 * P.C₀ * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by
        calc
          (2 * P.C₀ * (10 * Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ))) *
              Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) =
            20 * P.C₀ * (Erdos821.Blueprint.Analytic.L x ^ (1 / 10 : ℝ) *
              Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ)) := by ring
          _ = 20 * P.C₀ * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := by
            rw [hpowMul]
  have hexp : (G.size : ℝ) * Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ) ≤
      ε * Erdos821.Blueprint.Analytic.L x := by
    calc
      _ ≤ 20 * P.C₀ * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) := hbound
      _ ≤ (ε * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ)) *
            Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hLbig (Real.rpow_nonneg (by linarith) _)
      _ = ε * Erdos821.Blueprint.Analytic.L x := by
        calc
          (ε * Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ)) *
              Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) =
            ε * (Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ) *
              Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ)) := by ring
          _ = ε * Erdos821.Blueprint.Analytic.L x := by rw [hpowSq]
  have hmark := markProduct_le_exp_groupSize P G x u hAdm hL hb hd marks
  calc
    (markProduct G u marks : ℝ) ≤
        Real.exp ((G.size : ℝ) * Erdos821.Blueprint.Analytic.L x ^ (2 / 5 : ℝ)) := hmark
    _ ≤ Real.exp (ε * Erdos821.Blueprint.Analytic.L x) := Real.exp_le_exp.mpr hexp
    _ = x ^ ε := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
      congr 1
      dsimp [Erdos821.Blueprint.Analytic.L]
      ring


theorem candidate_micro_mark_product_le_x_one_twentieth
    (C : Erdos821.Blueprint.CandidateData) (δ x : ℝ) (jstar u : ℕ)
    (hC : C.Geometry δ)
    (hAdm : Erdos821.Blueprint.Analytic.Admissible C.bands.geometry x
      (C.bands.groups x))
    (hx : 1 < x) (hL : 1 ≤ Erdos821.Blueprint.Analytic.L x)
    (hLpow : 2000 * C.bands.geometry.C₀ ≤
      Erdos821.Blueprint.Analytic.L x ^ (1 / 2 : ℝ))
    (m : MicroAssignments C x jstar) (marks : MarkChoices (C.bands.groups x) u) :
    ((microAssignmentProduct C x jstar m * markProduct (C.bands.groups x) u marks : ℕ) : ℝ) ≤
      x ^ (1 / 20 : ℝ) := by
  rcases hC with ⟨hvalid, hc₁, hc₂, hratio, hs', hδ, hlast, hprefix, hgap,
    hq, hell, ha, hb, hc, hd, hmicro, hlo, hhi, htheta, hsmall, htail,
    hpsiSmooth, hpsiSupport, hpsiNonneg, hpsiPositive⟩
  have hmicro := microAssignmentProduct_le_x_rpow C x jstar hvalid hratio hsmall hx m
  have hmark := markProduct_le_x_rpow_epsilon C.bands.geometry (C.bands.groups x)
    x u hAdm hL (1 / 100 : ℝ) (by norm_num)
    (by nlinarith [hLpow]) hb hd hx marks
  have hxpos : 0 < x := by linarith
  have hprodNat :
      ((microAssignmentProduct C x jstar m *
        markProduct (C.bands.groups x) u marks : ℕ) : ℝ) =
        (microAssignmentProduct C x jstar m : ℝ) *
          (markProduct (C.bands.groups x) u marks : ℝ) := by simp
  calc
    ((microAssignmentProduct C x jstar m *
        markProduct (C.bands.groups x) u marks : ℕ) : ℝ) =
        (microAssignmentProduct C x jstar m : ℝ) *
          (markProduct (C.bands.groups x) u marks : ℝ) := hprodNat
    _ ≤ x ^ (1 / 25 : ℝ) * x ^ (1 / 100 : ℝ) :=
      mul_le_mul hmicro hmark (Nat.cast_nonneg _) (Real.rpow_nonneg hxpos.le _)
    _ = x ^ ((1 / 25 : ℝ) + (1 / 100 : ℝ)) :=
      (Real.rpow_add hxpos _ _).symm
    _ ≤ x ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)





theorem sieveProduct_pos (y : ℝ) : 0 < Erdos821.Blueprint.sieveProduct y := by
  classical
  unfold Erdos821.Blueprint.sieveProduct
  apply Finset.prod_pos
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  have hpgt : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hpcast : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
  have hrec : 1 / (p : ℝ) < 1 := by
    calc
      1 / (p : ℝ) < 1 / (1 : ℝ) :=
        one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hpgt
      _ = 1 := by norm_num
  exact sub_pos.mpr (by simpa [one_div] using hrec)

theorem fixed_band_sieveProduct_ratio
    (B : Erdos821.Blueprint.BandData) (j : ℕ) (hvalid : B.Valid)
    (hratio : B.ratio = 2) (hc₁ : B.c₁ = 1) (hc₂ : B.c₂ = 6 / 5)
    (hM : Tendsto (fun y : ℝ => Real.log y * Erdos821.Blueprint.sieveProduct y)
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))) :
    Tendsto (fun x : ℝ =>
      Erdos821.Blueprint.sieveProduct (Real.exp (B.c₂ * B.scale x j)) /
        Erdos821.Blueprint.sieveProduct (Real.exp (B.c₁ * B.scale x j)))
      atTop (nhds (5 / 6 : ℝ)) := by
  classical
  rcases hvalid with ⟨hr₀, hc₁pos, hc₁₂, hs', hrat, hsmall, hvalidTail⟩
  let ylo : ℝ → ℝ := fun x => Real.exp (B.c₁ * B.scale x j)
  let yhi : ℝ → ℝ := fun x => Real.exp (B.c₂ * B.scale x j)
  have hL : Tendsto (fun x : ℝ => Erdos821.Blueprint.Analytic.L x) atTop atTop := by
    simpa [Erdos821.Blueprint.Analytic.L] using Real.tendsto_log_atTop
  have hcoef : 0 < B.s' / (2 : ℝ) ^ j := div_pos hs' (by positivity)
  have hscaleEq : (fun x : ℝ => B.scale x j) =
      fun x => (B.s' / (2 : ℝ) ^ j) * Erdos821.Blueprint.Analytic.L x := by
    funext x
    simp [Erdos821.Blueprint.BandData.scale, hratio,
      Erdos821.Blueprint.Analytic.L]
    <;> ring
  have hscale : Tendsto (fun x : ℝ => B.scale x j) atTop atTop := by
    have hmul := (tendsto_const_mul_atTop_of_pos hcoef).2 hL
    exact hmul.congr' (Filter.EventuallyEq.of_eq hscaleEq.symm)
  have hloarg : Tendsto (fun x : ℝ => B.c₁ * B.scale x j) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc₁pos).2 hscale
  have hhiarg : Tendsto (fun x : ℝ => B.c₂ * B.scale x j) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (hc₁pos.trans hc₁₂)).2 hscale
  have hylo : Tendsto ylo atTop atTop := by
    change Tendsto (fun x => Real.exp (B.c₁ * B.scale x j)) atTop atTop
    exact Real.tendsto_exp_atTop.comp hloarg
  have hyhi : Tendsto yhi atTop atTop := by
    change Tendsto (fun x => Real.exp (B.c₂ * B.scale x j)) atTop atTop
    exact Real.tendsto_exp_atTop.comp hhiarg
  have hmlo : Tendsto (fun x =>
      Real.log (ylo x) * Erdos821.Blueprint.sieveProduct (ylo x))
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    convert hM.comp hylo using 1 <;> rfl
  have hmhi : Tendsto (fun x =>
      Real.log (yhi x) * Erdos821.Blueprint.sieveProduct (yhi x))
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    convert hM.comp hyhi using 1 <;> rfl
  have hcM : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 :=
    (Real.exp_ne_zero _)
  have hquot0 := hmhi.div hmlo hcM
  have hquot : Tendsto (fun x =>
      (Real.log (yhi x) * Erdos821.Blueprint.sieveProduct (yhi x)) /
        (Real.log (ylo x) * Erdos821.Blueprint.sieveProduct (ylo x)))
      atTop (nhds 1) := by
    convert hquot0 using 1 <;> simp [hcM]
  have hscalePos : ∀ᶠ x : ℝ in atTop, 0 < B.scale x j := by
    filter_upwards [hscale.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    exact hx
  have hratioEq : (fun x =>
      Erdos821.Blueprint.sieveProduct (yhi x) /
        Erdos821.Blueprint.sieveProduct (ylo x)) =ᶠ[atTop]
      fun x => (B.c₁ / B.c₂) *
        ((Real.log (yhi x) * Erdos821.Blueprint.sieveProduct (yhi x)) /
          (Real.log (ylo x) * Erdos821.Blueprint.sieveProduct (ylo x))) := by
    filter_upwards [hscalePos] with x hx
    have hlogLo : Real.log (ylo x) = B.c₁ * B.scale x j := by
      simp [ylo, Real.log_exp]
    have hlogHi : Real.log (yhi x) = B.c₂ * B.scale x j := by
      simp [yhi, Real.log_exp]
    have hVlo : Erdos821.Blueprint.sieveProduct (ylo x) ≠ 0 :=
      ne_of_gt (sieveProduct_pos (ylo x))
    have hVhi : Erdos821.Blueprint.sieveProduct (yhi x) ≠ 0 :=
      ne_of_gt (sieveProduct_pos (yhi x))
    rw [hlogLo, hlogHi]
    field_simp [ne_of_gt hx, hc₁pos.ne', (hc₁pos.trans hc₁₂).ne', hVlo, hVhi]
    <;> ring
  have hcombo : Tendsto (fun x => (B.c₁ / B.c₂) *
      ((Real.log (yhi x) * Erdos821.Blueprint.sieveProduct (yhi x)) /
        (Real.log (ylo x) * Erdos821.Blueprint.sieveProduct (ylo x))))
      atTop (nhds (B.c₁ / B.c₂)) := by
    simpa using tendsto_const_nhds.mul hquot
  have hratioLimit := hcombo.congr' hratioEq.symm
  simpa [ylo, yhi, hc₁, hc₂] using hratioLimit

theorem fixed_band_reciprocal_sum_lower
    (B : Erdos821.Blueprint.BandData) (j : ℕ) (hvalid : B.Valid)
    (hratio : B.ratio = 2) (hc₁ : B.c₁ = 1) (hc₂ : B.c₂ = 6 / 5)
    (hM : Tendsto (fun y : ℝ => Real.log y * Erdos821.Blueprint.sieveProduct y)
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))) :
    ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ B.band x j, (p : ℝ)⁻¹) ≥ 1 / 12 := by
  have hratioLimit := fixed_band_sieveProduct_ratio B j hvalid hratio hc₁ hc₂ hM
  have hratioEventually : ∀ᶠ x : ℝ in atTop,
      Erdos821.Blueprint.sieveProduct (Real.exp (B.c₂ * B.scale x j)) /
        Erdos821.Blueprint.sieveProduct (Real.exp (B.c₁ * B.scale x j)) < 11 / 12 := by
    exact hratioLimit.eventually (Iio_mem_nhds (by norm_num : (5 / 6 : ℝ) < 11 / 12))
  have hxEventually : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  filter_upwards [hratioEventually, hxEventually] with x hratioX hx
  let ylo := Real.exp (B.c₁ * B.scale x j)
  let yhi := Real.exp (B.c₂ * B.scale x j)
  let Qlo := Erdos821.Blueprint.primesUpTo ylo
  let Qhi := Erdos821.Blueprint.primesUpTo yhi
  let diff := Qhi \ Qlo
  have hscale : 0 < B.scale x j := by
    have hL : 0 < Erdos821.Blueprint.Analytic.L x :=
      Real.log_pos hx
    rcases hvalid with ⟨hr₀, hc₁pos, hc₁₂, hs', _, _, _⟩
    rw [Erdos821.Blueprint.BandData.scale, hratio]
    exact div_pos (mul_pos hs' hL) (by positivity)
  have hya : 0 ≤ ylo := (Real.exp_pos _).le
  have hyb : 0 ≤ yhi := (Real.exp_pos _).le
  have hylohi : ylo ≤ yhi := by
    apply Real.exp_le_exp.mpr
    nlinarith [hc₁, hc₂, hscale]
  have hQsub : Qlo ⊆ Qhi :=
    Erdos821.P9Core.primesUpTo_mono hylohi hya hyb
  have hdiffBand : diff ⊆ B.band x j := by
    intro p hp
    have hpmem := Finset.mem_sdiff.mp hp
    have hprime : p.Prime :=
      (Erdos821.P9Core.mem_primesUpTo_iff yhi hyb p).1 hpmem.1 |>.1
    have hupper : (p : ℝ) ≤ yhi :=
      (Erdos821.P9Core.mem_primesUpTo_iff yhi hyb p).1 hpmem.1 |>.2
    have hnotlo : ¬ (p : ℝ) ≤ ylo := by
      intro h
      exact hpmem.2 ((Erdos821.P9Core.mem_primesUpTo_iff ylo hya p).2 ⟨hprime, h⟩)
    have hlo : ⌈ylo⌉₊ ≤ p := Nat.ceil_le.mpr (le_of_lt (not_le.mp hnotlo))
    have hhi : p ≤ ⌊yhi⌋₊ := (Nat.le_floor_iff hyb).mpr hupper
    rw [Erdos821.Blueprint.BandData.band, Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hprime⟩
  have hprodBand : (∏ p ∈ B.band x j, (1 - (p : ℝ)⁻¹)) ≤
      ∏ p ∈ diff, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_le_prod_of_subset_of_le_one₀ hdiffBand
    · intro p hp
      have hprime := (Finset.mem_filter.mp hp).2
      have hpgt : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      have hinv : (p : ℝ)⁻¹ ≤ 1 := by
        simpa [one_div] using
          (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (le_of_lt hpgt))
      exact sub_nonneg.mpr hinv
    · intro p hp hnot
      have hprime := (Finset.mem_filter.mp hp).2
      have hpgt : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      have hinv : (p : ℝ)⁻¹ ≤ 1 := by
        simpa [one_div] using
          (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (le_of_lt hpgt))
      have hrec0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
      exact sub_le_self 1 hrec0
  have hparts : Erdos821.Blueprint.sieveProduct yhi =
      Erdos821.Blueprint.sieveProduct ylo *
        ∏ p ∈ diff, (1 - (p : ℝ)⁻¹) := by
    have h := (Finset.prod_sdiff (s₁ := Qlo) (s₂ := Qhi)
      (f := fun p : ℕ => 1 - (p : ℝ)⁻¹) hQsub).symm
    dsimp [diff, Qhi, Qlo, Erdos821.Blueprint.sieveProduct] at h ⊢
    calc
      ∏ p ∈ Qhi, (1 - (p : ℝ)⁻¹) =
          (∏ p ∈ diff, (1 - (p : ℝ)⁻¹)) *
            ∏ p ∈ Qlo, (1 - (p : ℝ)⁻¹) := h
      _ = (∏ p ∈ Qlo, (1 - (p : ℝ)⁻¹)) *
            ∏ p ∈ diff, (1 - (p : ℝ)⁻¹) := by ac_rfl
  have hdiffEq : (∏ p ∈ diff, (1 - (p : ℝ)⁻¹)) =
      Erdos821.Blueprint.sieveProduct yhi / Erdos821.Blueprint.sieveProduct ylo := by
    rw [hparts]
    field_simp [ne_of_gt (sieveProduct_pos ylo)]
  have hbandProd :
      (∏ p ∈ B.band x j, (1 - (p : ℝ)⁻¹)) ≤ 11 / 12 := by
    calc
      (∏ p ∈ B.band x j, (1 - (p : ℝ)⁻¹)) ≤
          ∏ p ∈ diff, (1 - (p : ℝ)⁻¹) := hprodBand
      _ = Erdos821.Blueprint.sieveProduct yhi /
            Erdos821.Blueprint.sieveProduct ylo := hdiffEq
      _ ≤ 11 / 12 := hratioX.le
  have hsum := one_sub_product_le_sum (s := B.band x j)
      (fun p => (p : ℝ)⁻¹)
      (by
        intro p hp
        have hprime := (Finset.mem_filter.mp hp).2
        exact inv_nonneg.mpr (Nat.cast_nonneg _))
      (by
        intro p hp
        have hprime := (Finset.mem_filter.mp hp).2
        have hpgt : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
        have hinv : (p : ℝ)⁻¹ ≤ 1 := by
          simpa [one_div] using
            (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (le_of_lt hpgt))
        exact hinv)
  linarith

theorem candidate_macro_band_reciprocal_lower_eventually
    (C : Erdos821.Blueprint.CandidateData) (δ : ℝ)
    (hC : C.Geometry δ)
    (hM : Tendsto (fun y : ℝ => Real.log y * Erdos821.Blueprint.sieveProduct y)
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))) :
    ∀ᶠ x : ℝ in atTop, ∀ j ∈ Finset.range C.micro,
      (∑ p ∈ C.bands.band x j, (p : ℝ)⁻¹) ≥ 1 / 12 := by
  rcases hC with ⟨hvalid, hc₁, hc₂, hratio, hs', hδ, hlast, hprefix, hgap,
    hq, hell, ha, hb, hc, hd, hmicro, hlo, hhi, htheta, hsmall, htail,
    hpsiSmooth, hpsiSupport, hpsiNonneg, hpsiPositive⟩
  rw [Filter.eventually_all_finset]
  intro j hj
  exact fixed_band_reciprocal_sum_lower C.bands j hvalid hratio hc₁ hc₂ hM

def slotReciprocalMass (B : Erdos821.Blueprint.BandData)
    (x : ℝ) (jstar : ℕ) (s : B.Slot x) : ℝ :=
  ∑ v ∈ B.slotValues x jstar s, (v : ℝ)⁻¹

theorem candidate_macro_slot_reciprocal_lower_eventually
    (C : Erdos821.Blueprint.CandidateData) (δ : ℝ) (jstar : ℕ)
    (hC : C.Geometry δ) (hj : C.micro ≤ jstar)
    (hM : Tendsto (fun y : ℝ => Real.log y * Erdos821.Blueprint.sieveProduct y)
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))) :
    ∀ᶠ x : ℝ in atTop,
      C.micro ≤ C.bands.last x + 1 ∧
        ∀ s : MacroSlotSubtype C x,
          1 / 12 ≤ slotReciprocalMass C.bands x jstar s.val := by
  have hbands := candidate_macro_band_reciprocal_lower_eventually C δ hC hM
  rcases hC with ⟨hvalid, hc₁, hc₂, hratio, hs', hδ, hlast, hprefix, hgap,
    hq, hell, ha, hb, hc, hd, hmicro, hlo, hhi, htheta, hsmall, htail,
    hpsiSmooth, hpsiSupport, hpsiNonneg, hpsiPositive⟩
  have hlastLarge : ∀ᶠ x : ℝ in atTop, C.micro ≤ C.bands.last x := by
    rcases hvalid with ⟨hr₀, hb₁, hb₂, hs'valid, hratio', hsmall', hgapValid, hlast, hvalidTail⟩
    exact hlast.eventually (eventually_ge_atTop C.micro)
  filter_upwards [hlastLarge, hbands] with x hlastx hbandx
  constructor
  · omega
  · intro s
    have hsidx : s.val.1.val < C.micro := (Finset.mem_filter.mp s.property).2
    have hsj : s.val.1.val < jstar := lt_of_lt_of_le hsidx hj
    have hnotSpecial : ¬ (s.val.1.val = jstar ∧ s.val.2.val = 0) := by omega
    have hvalues : C.bands.slotValues x jstar s.val = C.bands.band x s.val.1.val := by
      simp [Erdos821.Blueprint.BandData.slotValues, hnotSpecial]
    have hband := hbandx s.val.1.val (Finset.mem_range.mpr hsidx)
    rw [slotReciprocalMass, hvalues]
    exact hband


theorem slot_reciprocal_subtype_sum_eq
    (C : Erdos821.Blueprint.CandidateData) (x : ℝ) (jstar : ℕ)
    (s : C.bands.Slot x) :
    (∑ v : C.bands.SlotValue x jstar s, ((v.val : ℝ)⁻¹)) =
      ∑ v ∈ C.bands.slotValues x jstar s, ((v : ℝ)⁻¹) := by
  exact Finset.sum_coe_sort (C.bands.slotValues x jstar s)
    (fun v => ((v : ℝ)⁻¹))

theorem macroSlot_reciprocal_product_lower_eventually
    (C : Erdos821.Blueprint.CandidateData) (δ : ℝ) (jstar : ℕ)
    (hC : C.Geometry δ) (hj : C.micro ≤ jstar)
    (hM : Tendsto (fun y : ℝ => Real.log y * Erdos821.Blueprint.sieveProduct y)
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))) :
    ∀ᶠ x : ℝ in atTop,
      C.micro ≤ C.bands.last x + 1 ∧
        (1 / (12 : ℝ)) ^ (C.micro * C.bands.r₀) ≤
          ∏ s : MacroSlotSubtype C x,
            ∑ v : C.bands.SlotValue x jstar s.val, ((v.val : ℝ)⁻¹) := by
  have hslot := candidate_macro_slot_reciprocal_lower_eventually C δ jstar hC hj hM
  filter_upwards [hslot] with x hx
  rcases hx with ⟨hbound, hlow⟩
  have hcard : Fintype.card (MacroSlotSubtype C x) = Fintype.card (MacroSlotIndex C) :=
    Fintype.card_congr (macroSlotEquiv C x hbound)
  have hcard' : Fintype.card (MacroSlotSubtype C x) = C.micro * C.bands.r₀ := by
    simpa [MacroSlotIndex, Fintype.card_prod] using hcard
  have hprod :
      (∏ s : MacroSlotSubtype C x, (1 / (12 : ℝ))) ≤
        ∏ s : MacroSlotSubtype C x,
          ∑ v : C.bands.SlotValue x jstar s.val, ((v.val : ℝ)⁻¹) := by
    apply Finset.prod_le_prod₀
    · intro s hs
      norm_num
    · intro s hs
      rw [slot_reciprocal_subtype_sum_eq]
      exact hlow s
  have hcardFinset : (macroSlots C x).card = C.micro * C.bands.r₀ := by
    simpa [MacroSlotSubtype] using hcard'
  have hconst : (∏ s : MacroSlotSubtype C x, (1 / (12 : ℝ))) =
      (1 / (12 : ℝ)) ^ (C.micro * C.bands.r₀) := by
    simp [Finset.prod_const, hcardFinset]
  exact ⟨hbound, hconst ▸ hprod⟩

theorem slot_reciprocal_product_factorization
    (C : Erdos821.Blueprint.CandidateData) (x : ℝ) (jstar : ℕ) :
    (∏ s : C.bands.Slot x,
      ∑ v ∈ C.bands.slotValues x jstar s, ((v : ℝ)⁻¹)) =
      (∏ s : MicroSlotSubtype C x,
        ∑ v : C.bands.SlotValue x jstar s.val, ((v.val : ℝ)⁻¹)) *
      (∏ s : MacroSlotSubtype C x,
        ∑ v : C.bands.SlotValue x jstar s.val, ((v.val : ℝ)⁻¹)) := by
  classical
  let f := fun s : C.bands.Slot x =>
    ∑ v ∈ C.bands.slotValues x jstar s, ((v : ℝ)⁻¹)
  have hpart := micro_macro_slots_partition C x
  change (∏ s ∈ Finset.univ, f s) = _
  calc
    (∏ s ∈ Finset.univ, f s) =
        (∏ s ∈ microSlots C x, f s) * (∏ s ∈ macroSlots C x, f s) := by
      rw [← hpart.2, Finset.prod_union hpart.1]
    _ = (∏ s : MicroSlotSubtype C x,
          ∑ v : C.bands.SlotValue x jstar s.val, ((v.val : ℝ)⁻¹)) *
        (∏ s : MacroSlotSubtype C x,
          ∑ v : C.bands.SlotValue x jstar s.val, ((v.val : ℝ)⁻¹)) := by
      rw [← Finset.prod_coe_sort (microSlots C x) f,
        ← Finset.prod_coe_sort (macroSlots C x) f]
      apply congrArg₂ (· * ·) <;>
        apply Finset.prod_congr rfl <;> intro s hs <;>
        rw [slot_reciprocal_subtype_sum_eq]

theorem normalized_micro_harmonic_le_harmonicQ_eventually
    (C : Erdos821.Blueprint.CandidateData) (δ : ℝ) (jstar : ℕ)
    (hC : C.Geometry δ) (hj : C.micro ≤ jstar)
    (hM : Tendsto (fun y : ℝ => Real.log y * Erdos821.Blueprint.sieveProduct y)
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))) :
    ∀ᶠ x : ℝ in atTop,
      listNormalizer C.bands x *
          (Fintype.card (MacroSlotIndex C)).factorial *
          (∏ s : MicroSlotSubtype C x,
            ∑ v : C.bands.SlotValue x jstar s.val, ((v.val : ℝ)⁻¹)) ≤
        ((Fintype.card (MacroSlotIndex C)).factorial : ℝ) *
          (12 : ℝ) ^ (C.micro * C.bands.r₀) * C.bands.harmonicQ x jstar := by
  have hmacro := macroSlot_reciprocal_product_lower_eventually C δ jstar hC hj hM
  filter_upwards [hmacro] with x hx
  rcases hx with ⟨hbound, hmacroLower⟩
  let microRaw := ∏ s : MicroSlotSubtype C x,
    ∑ v : C.bands.SlotValue x jstar s.val, ((v.val : ℝ)⁻¹)
  let macroRaw := ∏ s : MacroSlotSubtype C x,
    ∑ v : C.bands.SlotValue x jstar s.val, ((v.val : ℝ)⁻¹)
  let N := C.micro * C.bands.r₀
  let F : ℝ := (Fintype.card (MacroSlotIndex C)).factorial
  have hfactor :
      (∏ s : C.bands.Slot x,
        ∑ v ∈ C.bands.slotValues x jstar s, ((v : ℝ)⁻¹)) = microRaw * macroRaw := by
    simpa [microRaw, macroRaw] using slot_reciprocal_product_factorization C x jstar
  have hQeq : C.bands.harmonicQ x jstar =
      listNormalizer C.bands x * (microRaw * macroRaw) := by
    calc
      C.bands.harmonicQ x jstar = listNormalizer C.bands x *
          (∏ s : C.bands.Slot x,
            ∑ v ∈ C.bands.slotValues x jstar s, ((v : ℝ)⁻¹)) := by
        simp [Erdos821.Blueprint.BandData.harmonicQ, listNormalizer]
      _ = listNormalizer C.bands x * (microRaw * macroRaw) := by rw [hfactor]
  have hmicro0 : 0 ≤ microRaw := by
    apply Finset.prod_nonneg
    intro s hs
    apply Finset.sum_nonneg
    intro v hv
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  have hnorm0 : 0 ≤ listNormalizer C.bands x := by
    unfold listNormalizer
    exact inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)
  have hF0 : 0 ≤ F := by positivity
  have hbase0 : 0 ≤ listNormalizer C.bands x * F * microRaw :=
    mul_nonneg (mul_nonneg hnorm0 hF0) hmicro0
  have hscalar : 1 ≤ (12 : ℝ) ^ N * macroRaw := by
    have hpow : (12 : ℝ) ^ N * (1 / (12 : ℝ)) ^ N = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      1 = (12 : ℝ) ^ N * (1 / (12 : ℝ)) ^ N := hpow.symm
      _ ≤ (12 : ℝ) ^ N * macroRaw :=
        mul_le_mul_of_nonneg_left hmacroLower (pow_nonneg (by norm_num) _)
  have hmain :
      listNormalizer C.bands x * F * microRaw ≤
        (listNormalizer C.bands x * F * microRaw) *
          ((12 : ℝ) ^ N * macroRaw) :=
    le_mul_of_one_le_right hbase0 hscalar
  calc
    listNormalizer C.bands x *
        (Fintype.card (MacroSlotIndex C)).factorial * microRaw =
        listNormalizer C.bands x * F * microRaw := by rfl
    _ ≤ (listNormalizer C.bands x * F * microRaw) *
          ((12 : ℝ) ^ N * macroRaw) := hmain
    _ = F * (12 : ℝ) ^ N * C.bands.harmonicQ x jstar := by
      rw [hQeq]
      dsimp [F, N]
      ring






end

end Erdos821.P9Core

end

-- Source module Erdos821.S9.AssignmentHarmonic
section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core

theorem global_mark_normalized_harmonic_sum (G : PrimeGroups)
    (hmass : ∀ g, 0 < mass G g) :
    (∑ marks : GlobalMarkChoices G,
      (∏ g, (mass G g)⁻¹) / (globalMarkProduct G marks : ℝ)) = 1 := by
  classical
  have hterm (marks : GlobalMarkChoices G) :
      (∏ g, (mass G g)⁻¹) / (globalMarkProduct G marks : ℝ) =
        ∏ g, (mass G g)⁻¹ * ((marks g).val : ℝ)⁻¹ := by
    simp [globalMarkProduct, div_eq_mul_inv, Nat.cast_prod,
      Finset.prod_inv_distrib, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun g (p : GlobalMarkOption G g) =>
    (mass G g)⁻¹ * (p.val : ℝ)⁻¹)]
  have hgroup (g : Fin G.size) :
      (∑ p : GlobalMarkOption G g, (mass G g)⁻¹ * (p.val : ℝ)⁻¹) = 1 := by
    rw [← Finset.mul_sum]
    have hsum : (∑ p : GlobalMarkOption G g, (p.val : ℝ)⁻¹) = mass G g := by
      simpa only [mass, one_div] using
        Finset.sum_coe_sort (G.primes g) (fun p : ℕ => (p : ℝ)⁻¹)
    rw [hsum, inv_mul_cancel₀ (hmass g).ne']
  simp only [hgroup, Finset.prod_const_one]

theorem assignment_harmonic_sum (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (hmass : ∀ g, 0 < mass (C.bands.groups x) g) :
    (∑ m : MicroAssignments C x jstar,
      ∑ marks : GlobalMarkChoices (C.bands.groups x),
        assignmentCoefficient C x / (assignmentModulus C x jstar m marks : ℝ)) =
      microHarmonicMass C x jstar := by
  classical
  let F : ℝ := listNormalizer C.bands x * (Fintype.card (MacroSlotIndex C)).factorial
  have hterm (m : MicroAssignments C x jstar)
      (marks : GlobalMarkChoices (C.bands.groups x)) :
      assignmentCoefficient C x / (assignmentModulus C x jstar m marks : ℝ) =
        (F * (microAssignmentProduct C x jstar m : ℝ)⁻¹) *
          ((∏ g, (mass (C.bands.groups x) g)⁻¹) /
            (globalMarkProduct (C.bands.groups x) marks : ℝ)) := by
    simp only [assignmentCoefficient, assignmentModulus, Nat.cast_mul,
      div_eq_mul_inv, mul_inv_rev, F]
    ring
  simp_rw [hterm, ← Finset.mul_sum,
    global_mark_normalized_harmonic_sum _ hmass, mul_one]
  rw [← Finset.mul_sum, micro_assignment_harmonic_mass]
  rfl

theorem microHarmonicMass_le_harmonicQ_eventually
    (hc : ClassicalInputs) (C : CandidateData) (δ : ℝ) (hC : C.Geometry δ)
    (jstar : ℕ) (hj : C.micro ≤ jstar) :
    ∀ᶠ x : ℝ in atTop,
      microHarmonicMass C x jstar ≤
        ((Fintype.card (MacroSlotIndex C)).factorial : ℝ) *
          (12 : ℝ) ^ (C.micro * C.bands.r₀) * C.bands.harmonicQ x jstar := by
  exact normalized_micro_harmonic_le_harmonicQ_eventually C δ jstar hC hj hc.mertens.2

end Erdos821.S56Core

end
end

-- Source module Erdos821.S9.AssignmentMoments
section
noncomputable section
open scoped BigOperators
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core

theorem assignmentCoefficient_nonneg (C : CandidateData) (x : ℝ) :
    0 ≤ assignmentCoefficient C x := by
  unfold assignmentCoefficient listNormalizer
  apply mul_nonneg
  · positivity
  · apply Finset.prod_nonneg
    intro g hg
    apply inv_nonneg.mpr
    unfold mass
    positivity

theorem assignmentModulus_pos (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (m : MicroAssignments C x jstar) (marks : GlobalMarkChoices (C.bands.groups x)) :
    0 < assignmentModulus C x jstar m marks := by
  apply Nat.mul_pos
  · exact Finset.prod_pos (fun s _ => Erdos821.P7Core.slotValue_pos C.bands (m s))
  · exact Finset.prod_pos (fun g _ =>
      ((C.bands.groups x).prime g _ (marks g).property).pos)

theorem assignmentModulus_le_x_one_twentieth
    (C : CandidateData) (δ x : ℝ) (jstar : ℕ) (hC : C.Geometry δ)
    (hAdm : Admissible C.bands.geometry x (C.bands.groups x))
    (hx : 1 < x) (hL : 1 ≤ L x)
    (hLpow : 2000 * C.bands.geometry.C₀ ≤ L x ^ (1 / 2 : ℝ))
    (m : MicroAssignments C x jstar) (marks : GlobalMarkChoices (C.bands.groups x)) :
    (assignmentModulus C x jstar m marks : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
  classical
  let G := C.bands.groups x
  let u := globalMarkProduct G marks
  let divisors : MarkChoices G u := fun g => ⟨(marks g).val,
    Finset.mem_filter.mpr ⟨(marks g).property,
      Finset.dvd_prod_of_mem (fun g => (marks g).val) (Finset.mem_univ g)⟩⟩
  have heq : markProduct G u divisors = globalMarkProduct G marks := rfl
  have h := candidate_micro_mark_product_le_x_one_twentieth C δ x jstar u
    hC hAdm hx hL hLpow m divisors
  change ((microAssignmentProduct C x jstar m * markProduct G u divisors : ℕ) : ℝ) ≤
    x ^ (1 / 20 : ℝ) at h
  rw [heq] at h
  exact h

theorem assignment_coefficient_sum_le
    (C : CandidateData) (x H : ℝ) (jstar : ℕ)
    (hmass : ∀ g, 0 < mass (C.bands.groups x) g)
    (hsize : ∀ (m : MicroAssignments C x jstar)
      (marks : GlobalMarkChoices (C.bands.groups x)),
      (assignmentModulus C x jstar m marks : ℝ) ≤ H) :
    (∑ m : MicroAssignments C x jstar,
      ∑ marks : GlobalMarkChoices (C.bands.groups x), assignmentCoefficient C x) ≤
      H * microHarmonicMass C x jstar := by
  classical
  rw [← assignment_harmonic_sum C x jstar hmass]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  apply Finset.sum_le_sum
  intro marks ht
  have hD : (0 : ℝ) < assignmentModulus C x jstar m marks := by
    exact_mod_cast assignmentModulus_pos C x jstar m marks
  have hquot : 0 ≤ assignmentCoefficient C x /
      (assignmentModulus C x jstar m marks : ℝ) :=
    div_nonneg (assignmentCoefficient_nonneg C x) hD.le
  calc
    assignmentCoefficient C x = (assignmentModulus C x jstar m marks : ℝ) *
        (assignmentCoefficient C x / (assignmentModulus C x jstar m marks : ℝ)) := by
      field_simp
    _ ≤ H * (assignmentCoefficient C x /
        (assignmentModulus C x jstar m marks : ℝ)) :=
      mul_le_mul_of_nonneg_right (hsize m marks) hquot

theorem assignment_modulus_coefficient_sum_le
    (C : CandidateData) (x H : ℝ) (jstar : ℕ) (hH : 0 ≤ H)
    (hmass : ∀ g, 0 < mass (C.bands.groups x) g)
    (hsize : ∀ (m : MicroAssignments C x jstar)
      (marks : GlobalMarkChoices (C.bands.groups x)),
      (assignmentModulus C x jstar m marks : ℝ) ≤ H) :
    (∑ m : MicroAssignments C x jstar,
      ∑ marks : GlobalMarkChoices (C.bands.groups x),
        assignmentCoefficient C x * (assignmentModulus C x jstar m marks : ℝ)) ≤
      H ^ 2 * microHarmonicMass C x jstar := by
  classical
  calc
    _ ≤ H * (∑ m : MicroAssignments C x jstar,
        ∑ marks : GlobalMarkChoices (C.bands.groups x), assignmentCoefficient C x) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro marks ht
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hsize m marks)
        (assignmentCoefficient_nonneg C x)
    _ ≤ H * (H * microHarmonicMass C x jstar) :=
      mul_le_mul_of_nonneg_left (assignment_coefficient_sum_le C x H jstar hmass hsize) hH
    _ = H ^ 2 * microHarmonicMass C x jstar := by ring

end Erdos821.S56Core

end
end

-- Source module Erdos821.P9.Lattice
section
open scoped BigOperators

namespace Erdos821.P9Core

theorem residue_count_full_block (a r c : ℕ) (hr : 0 < r) :
    ((Finset.Ico a (a + r)).filter fun n => n % r = c % r).card = 1 := by
  classical
  have himage : (Finset.Ico a (a + r)).image (fun n => n % r) = Finset.range r :=
    Nat.image_Ico_mod a r
  have hc : c % r < r := Nat.mod_lt c hr
  obtain ⟨n, hn, hmod⟩ := Finset.mem_image.mp (by rw [himage]; exact Finset.mem_range.mpr hc)
  have hinj : Set.InjOn (fun n => n % r) (Finset.Ico a (a + r) : Finset ℕ) :=
    Nat.mod_injOn_Ico a r
  have hfilter : (Finset.Ico a (a + r)).filter (fun m => m % r = c % r) = {n} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hres⟩
      have hmn : m % r = n % r := hres.trans hmod.symm
      have hmSet : m ∈ (Finset.Ico a (a + r) : Set ℕ) := by simpa using hm
      have hnSet : n ∈ (Finset.Ico a (a + r) : Set ℕ) := by simpa using hn
      have : m = n := hinj hmSet hnSet hmn
      exact this
    · intro hmn
      subst m
      exact ⟨hn, hmod⟩
  rw [hfilter, Finset.card_singleton]

theorem residue_count_multiple_blocks (a r c q : ℕ) (hr : 0 < r) :
    ((Finset.Ico a (a + q * r)).filter fun n => n % r = c % r).card = q := by
  classical
  induction q with
  | zero => simp
  | succ q ih =>
      let mid := a + q * r
      have hend : a + (q + 1) * r = mid + r := by
        calc
          a + (q + 1) * r = a + (Nat.succ q) * r := by congr 2 <;> omega
          _ = a + (q * r + r) := by rw [Nat.succ_mul]
          _ = mid + r := by simp [mid, Nat.add_assoc]
      have hsplit : Finset.Ico a (a + (q + 1) * r) =
          Finset.Ico a mid ∪ Finset.Ico mid (mid + r) := by
        rw [← hend]
        exact (Finset.Ico_union_Ico_eq_Ico (by dsimp [mid]; omega) (by omega)).symm
      have hdisj : Disjoint
          ((Finset.Ico a mid).filter fun n => n % r = c % r)
          ((Finset.Ico mid (mid + r)).filter fun n => n % r = c % r) := by
        refine Finset.disjoint_left.mpr ?_
        intro n hn hn'
        simp only [Finset.mem_filter, Finset.mem_Ico] at hn hn'
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih,
        residue_count_full_block mid r c hr]

theorem residue_interval_count_nat (a b r c : ℕ) (hab : a ≤ b) (hr : 0 < r) :
    |(((Finset.Ico a b).filter fun n => n % r = c % r).card : ℝ) -
        ((b - a : ℕ) : ℝ) / (r : ℝ)| ≤ 2 := by
  classical
  let length := b - a
  let q := length / r
  let s := length % r
  let mid := a + q * r
  have hdecomp : q * r + s = length := by
    dsimp [q, s, length]
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (b - a) r
  have hslt : s < r := by dsimp [s, length]; exact Nat.mod_lt _ hr
  have hmidle : mid ≤ b := by
    dsimp [mid, q, length]
    calc
      a + (b - a) / r * r ≤ a + (b - a) := Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
      _ = b := Nat.add_sub_of_le hab
  have hend : b = mid + s := by
    have hLen : b - a = q * r + s := by simpa [length] using hdecomp.symm
    calc
      b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      _ = a + (q * r + s) := by rw [hLen]
      _ = mid + s := by simp [mid, Nat.add_assoc]
  have hsplit : Finset.Ico a b = Finset.Ico a mid ∪ Finset.Ico mid b := by
    have hamid : a ≤ mid := by dsimp [mid]; omega
    exact (Finset.Ico_union_Ico_eq_Ico hamid hmidle).symm
  have hdisj : Disjoint
      ((Finset.Ico a mid).filter fun n => n % r = c % r)
      ((Finset.Ico mid b).filter fun n => n % r = c % r) := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn hn'
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn hn'
    omega
  have htail_le : ((Finset.Ico mid b).filter fun n => n % r = c % r).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro n m hn hm
    have hn' : n ∈ Finset.Ico mid b ∧ n % r = c % r := by simpa [Finset.mem_filter] using hn
    have hm' : m ∈ Finset.Ico mid b ∧ m % r = c % r := by simpa [Finset.mem_filter] using hm
    have hnIco : mid ≤ n ∧ n < b := Finset.mem_Ico.mp hn'.1
    have hmIco : mid ≤ m ∧ m < b := Finset.mem_Ico.mp hm'.1
    rw [hend] at hnIco hmIco
    have hblockN : n ∈ Finset.Ico mid (mid + r) := by
      exact Finset.mem_Ico.mpr ⟨hnIco.1,
        lt_of_lt_of_le hnIco.2 (Nat.add_le_add_left hslt.le mid)⟩
    have hblockM : m ∈ Finset.Ico mid (mid + r) := by
      exact Finset.mem_Ico.mpr ⟨hmIco.1,
        lt_of_lt_of_le hmIco.2 (Nat.add_le_add_left hslt.le mid)⟩
    have hblockNSet : n ∈ (Finset.Ico mid (mid + r) : Set ℕ) := by simpa using hblockN
    have hblockMSet : m ∈ (Finset.Ico mid (mid + r) : Set ℕ) := by simpa using hblockM
    exact Nat.mod_injOn_Ico mid r hblockNSet hblockMSet (hn'.2.trans hm'.2.symm)
  have hcount :
      ((Finset.Ico a b).filter fun n => n % r = c % r).card =
        q + ((Finset.Ico mid b).filter fun n => n % r = c % r).card := by
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
    rw [residue_count_multiple_blocks a r c q hr]
  have hcountLo : (q : ℝ) ≤
      (((Finset.Ico a b).filter fun n => n % r = c % r).card : ℝ) := by
    rw [hcount]
    rw [Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hcountHi :
      (((Finset.Ico a b).filter fun n => n % r = c % r).card : ℝ) ≤ q + 1 := by
    rw [hcount]
    have hcard : (↑((Finset.Ico mid b).filter fun n => n % r = c % r).card : ℝ) ≤ 1 := by
      exact_mod_cast htail_le
    rw [Nat.cast_add]
    nlinarith [hcard]
  have hdiv : ((b - a : ℕ) : ℝ) / (r : ℝ) = q + (s : ℝ) / r := by
    have hcast : ((b - a : ℕ) : ℝ) = (q : ℝ) * r + s := by
      have hh := congrArg (fun n : ℕ => (n : ℝ)) hdecomp
      simpa [length, Nat.cast_add, Nat.cast_mul] using hh.symm
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
    rw [hcast]
    field_simp [hrR]
  have hsR : 0 ≤ (s : ℝ) / r := by positivity
  have hsRlt : (s : ℝ) / r < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < r)]
    exact_mod_cast hslt
  rw [abs_le]
  constructor <;> linarith [hcountLo, hcountHi, hdiv, hsR, hsRlt]

theorem pair_lattice_count_nat (a b c d r u v : ℕ) (hab : a ≤ b) (hcd : c ≤ d)
    (hr : 0 < r) :
    |(((Finset.Ico a b).filter fun n => n % r = u % r).card : ℝ) *
        (((Finset.Ico c d).filter fun n => n % r = v % r).card : ℝ) -
        ((b - a : ℕ) : ℝ) * (d - c : ℕ) / (r : ℝ) ^ 2| ≤
      4 + 2 * (((b - a : ℕ) : ℝ) + (d - c : ℕ)) / (r : ℝ) := by
  let A : ℝ := ((Finset.Ico a b).filter fun n => n % r = u % r).card
  let B : ℝ := ((Finset.Ico c d).filter fun n => n % r = v % r).card
  let X : ℝ := (b - a : ℕ) / r
  let Y : ℝ := (d - c : ℕ) / r
  have hA : |A - X| ≤ 2 := by
    simpa [A, X] using residue_interval_count_nat a b r u hab hr
  have hB : |B - Y| ≤ 2 := by
    simpa [B, Y] using residue_interval_count_nat c d r v hcd hr
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hXY : X * Y = ((b - a : ℕ) : ℝ) * (d - c : ℕ) / (r : ℝ) ^ 2 := by
    dsimp [X, Y]
    field_simp [hrR]
  have herror :
      |A * B - X * Y| ≤ |A - X| * Y + |B - Y| * X + |A - X| * |B - Y| := by
    calc
      |A * B - X * Y| = |(A - X) * Y + (B - Y) * X + (A - X) * (B - Y)| := by
        congr 1
        ring
      _ ≤ |(A - X) * Y| + |(B - Y) * X| + |(A - X) * (B - Y)| := by
        calc
          |(A - X) * Y + (B - Y) * X + (A - X) * (B - Y)| ≤
              |(A - X) * Y + (B - Y) * X| + |(A - X) * (B - Y)| := abs_add_le _ _
          _ ≤ |(A - X) * Y| + |(B - Y) * X| + |(A - X) * (B - Y)| := by
            have htri := abs_add_le ((A - X) * Y) ((B - Y) * X)
            nlinarith [htri]
      _ ≤ |A - X| * Y + |B - Y| * X + |A - X| * |B - Y| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hY, abs_of_nonneg hX]
  have hAY : |A - X| * Y ≤ 2 * Y := mul_le_mul_of_nonneg_right hA hY
  have hBX : |B - Y| * X ≤ 2 * X := mul_le_mul_of_nonneg_right hB hX
  have hAB : |A - X| * |B - Y| ≤ 4 := by
    calc
      |A - X| * |B - Y| ≤ 2 * 2 :=
        mul_le_mul hA hB (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      _ = 4 := by norm_num
  have hbound : |A * B - X * Y| ≤ 2 * Y + 2 * X + 4 := by
    calc
      |A * B - X * Y| ≤ |A - X| * Y + |B - Y| * X + |A - X| * |B - Y| := herror
      _ ≤ 2 * Y + 2 * X + 4 := by nlinarith [hAY, hBX, hAB]
  have hscale : 2 * Y + 2 * X =
      2 * (((b - a : ℕ) : ℝ) + (d - c : ℕ)) / (r : ℝ) := by
    dsimp [X, Y]
    field_simp [hrR]
    ring
  simpa [A, B, hXY, hscale, add_comm] using hbound


end Erdos821.P9Core

end

-- Source module Erdos821.P9.PairGrid
section
open scoped BigOperators

namespace Erdos821.P9Core

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Reduction of a natural pair to its two residue coordinates. -/
def pairResidue (r : ℕ) (z : ℕ × ℕ) : ZMod r × ZMod r :=
  ((z.1 : ZMod r), (z.2 : ZMod r))

theorem natCast_zmod_eq_iff_mod_eq_val (r n : ℕ) [NeZero r] (q : ZMod r) :
    (n : ZMod r) = q ↔ n % r = q.val := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt n hr)] using hv
  · intro h
    apply ZMod.val_injective r
    have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt n hr)] using h

theorem pair_grid_residue_fiber_count
    (a b c d r : ℕ) (hr : 0 < r) (R : Finset (ZMod r × ZMod r)) :
    (Finset.product (Finset.Ico a b) (Finset.Ico c d) |>.filter
      fun z => pairResidue r z ∈ R).card =
      ∑ q ∈ R,
        ((Finset.Ico a b).filter fun m => m % r = q.1.val).card *
          ((Finset.Ico c d).filter fun n => n % r = q.2.val).card := by
  classical
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let grid := Finset.product (Finset.Ico a b) (Finset.Ico c d)
  let valid := grid.filter fun z => pairResidue r z ∈ R
  have hcard : valid.card =
      ∑ q ∈ R, (valid.filter fun z => pairResidue r z = q).card := by
    simpa [valid] using
      (Finset.card_eq_sum_card_fiberwise
        (f := pairResidue r) (s := valid) (t := R)
        (fun z hz => (Finset.mem_filter.mp hz).2))
  have hfiber (q : ZMod r × ZMod r) (hq : q ∈ R) :
      valid.filter (fun z => pairResidue r z = q) =
        (Finset.Ico a b).filter (fun m => m % r = q.1.val) ×ˢ
          (Finset.Ico c d).filter (fun n => n % r = q.2.val) := by
    ext z
    rcases z with ⟨m, n⟩
    constructor
    · intro hz
      rcases Finset.mem_filter.mp hz with ⟨hzvalid, heq⟩
      rcases Finset.mem_filter.mp hzvalid with ⟨hzgrid, hR⟩
      rcases Finset.mem_product.mp hzgrid with ⟨hm, hn⟩
      have h₁ := (natCast_zmod_eq_iff_mod_eq_val r m q.1).mp
        (congrArg Prod.fst heq)
      have h₂ := (natCast_zmod_eq_iff_mod_eq_val r n q.2).mp
        (congrArg Prod.snd heq)
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hm, h₁⟩,
        Finset.mem_filter.mpr ⟨hn, h₂⟩⟩
    · intro hz
      rcases Finset.mem_product.mp hz with ⟨hm, hn⟩
      rcases Finset.mem_filter.mp hm with ⟨hmgrid, hmodm⟩
      rcases Finset.mem_filter.mp hn with ⟨hngrid, hmodn⟩
      have heq : pairResidue r (m, n) = q := by
        apply Prod.ext
        · exact (natCast_zmod_eq_iff_mod_eq_val r m q.1).mpr hmodm
        · exact (natCast_zmod_eq_iff_mod_eq_val r n q.2).mpr hmodn
      have hR : pairResidue r (m, n) ∈ R := heq ▸ hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hmgrid, hngrid⟩, hR⟩, heq⟩

  rw [hcard]
  apply Finset.sum_congr rfl
  intro q hq
  rw [hfiber q hq, Finset.card_product]

theorem pair_grid_count_area_error
    (a b c d r : ℕ) (hab : a ≤ b) (hcd : c ≤ d) (hr : 0 < r)
    (R : Finset (ZMod r × ZMod r)) :
    |(((Finset.product (Finset.Ico a b) (Finset.Ico c d)).filter
        fun z => pairResidue r z ∈ R).card : ℝ) -
      (R.card : ℝ) * ((b - a : ℕ) : ℝ) * (d - c : ℕ) / (r : ℝ) ^ 2| ≤
      (R.card : ℝ) *
        (4 + 2 * (((b - a : ℕ) : ℝ) + (d - c : ℕ)) / (r : ℝ)) := by
  classical
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let grid := Finset.product (Finset.Ico a b) (Finset.Ico c d)
  let valid := grid.filter fun z => pairResidue r z ∈ R
  let F := fun q : ZMod r × ZMod r =>
    (((Finset.Ico a b).filter fun m => m % r = q.1.val).card : ℝ) *
      ((Finset.Ico c d).filter fun n => n % r = q.2.val).card
  let area : ℝ := ((b - a : ℕ) : ℝ) * (d - c : ℕ) / (r : ℝ) ^ 2
  let err : ℝ := 4 + 2 * (((b - a : ℕ) : ℝ) + (d - c : ℕ)) / (r : ℝ)
  have hcount := pair_grid_residue_fiber_count a b c d r hr R
  have hcountR : (valid.card : ℝ) = ∑ q ∈ R, F q := by
    dsimp [valid, grid, F]
    exact_mod_cast hcount
  have hlocal : ∀ q ∈ R, |F q - area| ≤ err := by
    intro q hq
    have hlat := pair_lattice_count_nat a b c d r q.1.val q.2.val hab hcd hr
    simpa [F, area, err, Nat.mod_eq_of_lt q.1.val_lt,
      Nat.mod_eq_of_lt q.2.val_lt] using hlat
  have hmain : (valid.card : ℝ) - (R.card : ℝ) * area =
      ∑ q ∈ R, (F q - area) := by
    rw [hcountR, Finset.sum_sub_distrib]
    simp [area, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have herror : |(valid.card : ℝ) - (R.card : ℝ) * area| ≤
      (R.card : ℝ) * err := by
    calc
      |(valid.card : ℝ) - (R.card : ℝ) * area| =
          |∑ q ∈ R, (F q - area)| := by rw [hmain]
      _ ≤ ∑ q ∈ R, |F q - area| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ R, err := Finset.sum_le_sum (by
        intro q hq
        exact hlocal q hq)
      _ = (R.card : ℝ) * err := by simp [Finset.sum_const, nsmul_eq_mul]
  have hEq :
      (((Finset.product (Finset.Ico a b) (Finset.Ico c d)).filter
        fun z => pairResidue r z ∈ R).card : ℝ) -
        (R.card : ℝ) * ((b - a : ℕ) : ℝ) * (d - c : ℕ) / (r : ℝ) ^ 2 =
      (valid.card : ℝ) - (R.card : ℝ) * area := by
    simp [valid, grid, area]
    <;> ring
  calc
    |(((Finset.product (Finset.Ico a b) (Finset.Ico c d)).filter
        fun z => pairResidue r z ∈ R).card : ℝ) -
        (R.card : ℝ) * ((b - a : ℕ) : ℝ) * (d - c : ℕ) / (r : ℝ) ^ 2| =
      |(valid.card : ℝ) - (R.card : ℝ) * area| := by rw [hEq]
    _ ≤ (R.card : ℝ) * err := herror
    _ = (R.card : ℝ) *
        (4 + 2 * (((b - a : ℕ) : ℝ) + (d - c : ℕ)) / (r : ℝ)) := by rfl


end

end Erdos821.P9Core

end

-- Source module Erdos821.P9.CRT
section
open scoped BigOperators

namespace Erdos821.P9Core

noncomputable section
attribute [local instance] Classical.propDecidable

noncomputable def squarefree_zmod_equiv_prime_factors (d : ℕ) (hd : d ≠ 0) (hsq : Squarefree d) :
    ZMod d ≃+* (∀ p : d.primeFactors, ZMod p.val) := by
  have hfactor : ∀ p : d.primeFactors, d.factorization p.val = 1 := by
    intro p
    have hpDvd : p.val ∣ d := (Nat.mem_primeFactors.mp p.property).2.1
    have hpPrime : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
    have hpos : 0 < d.factorization p.val := hpPrime.factorization_pos_of_dvd hd hpDvd
    have hle : d.factorization p.val ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hd).mp hsq p.val
    omega
  have hpow : ∀ p : d.primeFactors, p.val ^ d.factorization p.val = p.val := by
    intro p
    rw [hfactor p, pow_one]
  exact (ZMod.equivPi d hd).trans (RingEquiv.piCongrRight fun p => RingEquiv.cast (hpow p))

def pairBadCount (p : ℕ) (belowW banned : Bool) : ℕ :=
  (if belowW then 2 * p - 1 else 0) + (if banned then p - 1 else 0)

theorem pairBadCount_le_square (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (belowW banned : Bool) : pairBadCount p belowW banned ≤ p ^ 2 := by
  have hlinear : pairBadCount p belowW banned ≤ 3 * p := by
    cases belowW <;> cases banned <;> simp [pairBadCount] <;> omega
  have hsq : 3 * p ≤ p ^ 2 := by
    calc
      3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
      _ = p ^ 2 := by ring
  exact hlinear.trans hsq

def pairBadLocal (p : ℕ) (belowW banned : Bool) (v : ZMod p × ZMod p) : Prop :=
  (if belowW then v.1 * v.2 = 0 else False) ∨
    (if banned then v.1 * v.2 = 1 else False)

noncomputable def pairBadRoots (p : ℕ) [NeZero p] (belowW banned : Bool) :
    Finset (ZMod p × ZMod p) := by
  classical
  exact Finset.univ.filter (pairBadLocal p belowW banned)

theorem pairBadCount_cast_eq_pairNu (p : ℕ) (hp3 : 3 ≤ p)
    (belowW banned : Bool) :
    (pairBadCount p belowW banned : ℝ) = pairNu p belowW banned := by
  have hp1 : 1 ≤ p := by omega
  have hp2 : 1 ≤ 2 * p := by omega
  cases belowW <;> cases banned <;>
    simp [pairBadCount, pairNu, Nat.cast_sub hp1, Nat.cast_sub hp2]

theorem pair_bad_local_count (p : ℕ) [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (belowW banned : Bool) :
    (pairBadRoots p belowW banned).card = pairBadCount p belowW banned := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let zeroRoots : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun v => v.1 * v.2 = 0)
  let oneRoots : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun v => v.1 * v.2 = 1)
  have hzeroCount : zeroRoots.card = 2 * p - 1 := by
    simpa [zeroRoots] using (pair_bad_residue_counts p hp).1
  have honeCount : oneRoots.card = p - 1 := by
    simpa [oneRoots] using (pair_bad_residue_counts p hp).2
  have hdisj : Disjoint zeroRoots oneRoots := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hv'
    have h0 := (Finset.mem_filter.mp hv).2
    have h1 := (Finset.mem_filter.mp hv').2
    exact zero_ne_one (h0.symm.trans h1)
  have hrootOne : pairBadRoots p false true = oneRoots := by
    ext v
    simp [pairBadRoots, pairBadLocal, oneRoots]
  have hrootZero : pairBadRoots p true false = zeroRoots := by
    ext v
    simp [pairBadRoots, pairBadLocal, zeroRoots]
  have hrootBoth : pairBadRoots p true true = zeroRoots ∪ oneRoots := by
    ext v
    simp [pairBadRoots, pairBadLocal, zeroRoots, oneRoots]
  cases belowW <;> cases banned
  · simp [pairBadRoots, pairBadLocal, pairBadCount]
  · rw [hrootOne]
    simp [pairBadCount, honeCount]
  · rw [hrootZero]
    simp [pairBadCount, hzeroCount]
  · have hcard : (pairBadRoots p true true).card = zeroRoots.card + oneRoots.card := by
      rw [hrootBoth, Finset.card_union_of_disjoint hdisj]
    simp [pairBadCount, hcard, hzeroCount, honeCount]

theorem pairBadCountProduct_le_square (d : ℕ) (W : ℝ) (P A : Finset ℕ)
    (hsq : Squarefree d) (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p) :
    (∏ p : d.primeFactors,
      pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
        (decide (p.val ∉ P ∨ p.val ∉ A))) ≤ d ^ 2 := by
  classical
  let Q := d.primeFactors
  have hprod :
      (∏ p ∈ Q, pairBadCount p (decide ((p : ℝ) ≤ W))
        (decide (p ∉ P ∨ p ∉ A))) ≤ ∏ p ∈ Q, p ^ 2 := by
    apply Finset.prod_le_prod
    intro p hp
    exact pairBadCount_le_square p (Nat.prime_of_mem_primeFactors hp) (hd3 p hp)
      (decide ((p : ℝ) ≤ W)) (decide (p ∉ P ∨ p ∉ A))
  have hsubtype₁ :
      (∏ p : d.primeFactors,
        pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A))) =
      ∏ p ∈ Q, pairBadCount p (decide ((p : ℝ) ≤ W))
        (decide (p ∉ P ∨ p ∉ A)) := by
    simpa [Q] using
      (Finset.prod_coe_sort (d.primeFactors : Finset ℕ)
        (fun p : ℕ => pairBadCount p (decide ((p : ℝ) ≤ W))
          (decide (p ∉ P ∨ p ∉ A))) )
  have hsubtype₂ :
      (∏ p : d.primeFactors, p.val ^ 2) = ∏ p ∈ Q, p ^ 2 :=
    by
      simpa [Q] using
        (Finset.prod_coe_sort (d.primeFactors : Finset ℕ) (fun p : ℕ => p ^ 2))
  have hpow : ∏ p ∈ Q, p ^ 2 = (∏ p ∈ Q, p) ^ 2 := by
    rw [Finset.prod_pow]
  rw [hpow, Nat.prod_primeFactors_of_squarefree hsq] at hprod
  rw [hsubtype₁]
  exact hprod

theorem pair_root_tuple_count (d : ℕ) (W : ℝ) (P A : Finset ℕ)
    (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p)
    [∀ p : d.primeFactors, NeZero p.val] :
    Fintype.card
        {v : (p : d.primeFactors) → ZMod p.val × ZMod p.val //
          ∀ p, pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) (v p)} =
      ∏ p : d.primeFactors,
        pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) := by
  classical
  rw [Fintype.card_congr Equiv.subtypePiEquivPi, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro p hpP
  have hpPrime : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
  have hp3 : 3 ≤ p.val := hd3 p p.property
  letI : NeZero p.val := ⟨hpPrime.ne_zero⟩
  have hcard : Fintype.card {v : ZMod p.val × ZMod p.val //
      pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
        (decide (p.val ∉ P ∨ p.val ∉ A)) v} =
      pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
        (decide (p.val ∉ P ∨ p.val ∉ A)) := by
    simpa [Fintype.card_subtype, pairBadRoots] using
      pair_bad_local_count p.val hpPrime hp3
        (decide ((p.val : ℝ) ≤ W)) (decide (p.val ∉ P ∨ p.val ∉ A))
  exact hcard

abbrev PairPrimeCoordinates (d : ℕ) :=
  (p : d.primeFactors) → ZMod p.val × ZMod p.val

abbrev PrimeCoordinates (d : ℕ) :=
  (p : d.primeFactors) → ZMod p.val

abbrev PairCRTCoordinates (D d : ℕ) :=
  (ZMod D × ZMod D) × PairPrimeCoordinates d

noncomputable def pairRearrange (A B : Type*) :
    ((A × B) × (A × B)) ≃ (A × A) × (B × B) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv x := by cases x with | mk x y => cases x; cases y; rfl
  right_inv x := by cases x with | mk x y => cases x; cases y; rfl

noncomputable def pairFunctionsEquiv {ι : Type*} (A B : ι → Type*) :
    ((i : ι) → A i) × ((i : ι) → B i) ≃ ((i : ι) → A i × B i) where
  toFun f i := (f.1 i, f.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv f := by cases f; rfl
  right_inv f := by funext i; exact Prod.eta (f i)

noncomputable def single_crt_equiv (D d : ℕ) (hcop : Nat.Coprime D d)
    (hd : d ≠ 0) (hsq : Squarefree d) :
    ZMod (D * d) ≃+* ZMod D × PrimeCoordinates d := by
  let eD : ZMod (D * d) ≃+* ZMod D × ZMod d := ZMod.chineseRemainder hcop
  let eFactor : ZMod d ≃+* PrimeCoordinates d :=
    squarefree_zmod_equiv_prime_factors d hd hsq
  exact eD.trans (RingEquiv.prodCongr (RingEquiv.refl _) eFactor)

noncomputable def pair_crt_equiv (D d : ℕ) (hcop : Nat.Coprime D d)
    (hd : d ≠ 0) (hsq : Squarefree d) :
    (ZMod (D * d) × ZMod (D * d)) ≃ PairCRTCoordinates D d := by
  let e := single_crt_equiv D d hcop hd hsq
  exact (Equiv.prodCongr e.toEquiv e.toEquiv).trans
    ((pairRearrange (ZMod D) (PrimeCoordinates d)).trans
      (Equiv.prodCongr (Equiv.refl _) (pairFunctionsEquiv _ _)))

def pairBaseReduction (D d : ℕ) : ZMod (D * d) →+* ZMod D :=
  ZMod.castHom (dvd_mul_of_dvd_left (dvd_refl D) d) (ZMod D)

def pairPrimeReduction (D d : ℕ) (p : d.primeFactors) :
    ZMod (D * d) →+* ZMod p.val :=
  ZMod.castHom (dvd_mul_of_dvd_right ((Nat.mem_primeFactors.mp p.property).2.1) D)
    (ZMod p.val)

theorem single_crt_equiv_base_left (D d : ℕ) (hcop : Nat.Coprime D d)
    (hd : d ≠ 0) (hsq : Squarefree d) (x : ZMod (D * d)) :
    (single_crt_equiv D d hcop hd hsq x).1 = pairBaseReduction D d x := by
  let f : ZMod (D * d) →+* ZMod D :=
    (RingHom.fst (ZMod D) (PrimeCoordinates d)).comp
      (single_crt_equiv D d hcop hd hsq).toRingHom
  have hf : f = pairBaseReduction D d := RingHom.ext_zmod f _
  exact congrArg (fun g : ZMod (D * d) →+* ZMod D => g x) hf

theorem single_crt_equiv_prime_apply (D d : ℕ) (hcop : Nat.Coprime D d)
    (hd : d ≠ 0) (hsq : Squarefree d) (p : d.primeFactors)
    (x : ZMod (D * d)) :
    ((single_crt_equiv D d hcop hd hsq x).2 p) = pairPrimeReduction D d p x := by
  let f : ZMod (D * d) →+* ZMod p.val :=
    (Pi.evalRingHom (fun q : d.primeFactors => ZMod q.val) p).comp
      ((RingHom.snd (ZMod D) (PrimeCoordinates d)).comp
        (single_crt_equiv D d hcop hd hsq).toRingHom)
  have hf : f = pairPrimeReduction D d p := RingHom.ext_zmod f _
  simpa [f, single_crt_equiv, RingEquiv.trans_apply, RingHom.comp_apply] using
    congrArg (fun g : ZMod (D * d) →+* ZMod p.val => g x) hf

theorem pair_crt_equiv_base_left (D d : ℕ) (hcop : Nat.Coprime D d)
    (hd : d ≠ 0) (hsq : Squarefree d) (x y : ZMod (D * d)) :
    (pair_crt_equiv D d hcop hd hsq (x, y)).1.1 = pairBaseReduction D d x := by
  change (single_crt_equiv D d hcop hd hsq x).1 = pairBaseReduction D d x
  exact single_crt_equiv_base_left D d hcop hd hsq x

theorem pair_crt_equiv_base_right (D d : ℕ) (hcop : Nat.Coprime D d)
    (hd : d ≠ 0) (hsq : Squarefree d) (x y : ZMod (D * d)) :
    (pair_crt_equiv D d hcop hd hsq (x, y)).1.2 = pairBaseReduction D d y := by
  change (single_crt_equiv D d hcop hd hsq y).1 = pairBaseReduction D d y
  exact single_crt_equiv_base_left D d hcop hd hsq y

theorem pair_crt_equiv_prime_left (D d : ℕ) (hcop : Nat.Coprime D d)
    (hd : d ≠ 0) (hsq : Squarefree d) (p : d.primeFactors)
    (x y : ZMod (D * d)) :
    ((pair_crt_equiv D d hcop hd hsq (x, y)).2 p).1 = pairPrimeReduction D d p x := by
  change ((single_crt_equiv D d hcop hd hsq x).2 p) = pairPrimeReduction D d p x
  exact single_crt_equiv_prime_apply D d hcop hd hsq p x

theorem pair_crt_equiv_prime_right (D d : ℕ) (hcop : Nat.Coprime D d)
    (hd : d ≠ 0) (hsq : Squarefree d) (p : d.primeFactors)
    (x y : ZMod (D * d)) :
    ((pair_crt_equiv D d hcop hd hsq (x, y)).2 p).2 = pairPrimeReduction D d p y := by
  change ((single_crt_equiv D d hcop hd hsq y).2 p) = pairPrimeReduction D d p y
  exact single_crt_equiv_prime_apply D d hcop hd hsq p y

noncomputable def unitPairEquiv (D : ℕ) [NeZero D] :
    {v : ZMod D × ZMod D // v.1 * v.2 = 1} ≃ (ZMod D)ˣ where
  toFun v := Units.mkOfMulEqOne v.val.1 v.val.2 v.property
  invFun u := ⟨(u.val, (u⁻¹ : (ZMod D)ˣ)), u.val_inv⟩
  left_inv v := by
    apply Subtype.ext
    rcases v with ⟨⟨a, b⟩, hab⟩
    simp [Units.mkOfMulEqOne]
  right_inv u := by
    apply Units.ext
    rfl

theorem base_pair_root_count (D : ℕ) [NeZero D] :
    Fintype.card {v : ZMod D × ZMod D // v.1 * v.2 = 1} = D.totient := by
  rw [Fintype.card_congr (unitPairEquiv D), ZMod.card_units_eq_totient]

theorem pair_crt_coordinate_root_count (D d : ℕ) (W : ℝ) (P A : Finset ℕ)
    (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p) [NeZero D]
    [∀ p : d.primeFactors, NeZero p.val] :
    Fintype.card
      {v : PairCRTCoordinates D d //
        v.1.1 * v.1.2 = 1 ∧
          ∀ p, pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) (v.2 p)} =
      D.totient *
        ∏ p : d.primeFactors,
          pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) := by
  classical
  let Base := {v : ZMod D × ZMod D // v.1 * v.2 = 1}
  let Local := {v : PairPrimeCoordinates d //
    ∀ p, pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
      (decide (p.val ∉ P ∨ p.val ∉ A)) (v p)}
  let e : {v : PairCRTCoordinates D d //
        v.1.1 * v.1.2 = 1 ∧
          ∀ p, pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) (v.2 p)} ≃ Base × Local :=
    { toFun := fun v => (⟨v.val.1, v.property.1⟩, ⟨v.val.2, v.property.2⟩)
      invFun := fun v => ⟨(v.1.val, v.2.val), ⟨v.1.property, v.2.property⟩⟩
      left_inv := by intro v; cases v; rfl
      right_inv := by intro v; cases v; rfl }
  have hLocal : Fintype.card Local =
      ∏ p : d.primeFactors,
        pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) := by
    simpa [Local] using pair_root_tuple_count d W P A hd3
  rw [Fintype.card_congr e, Fintype.card_prod, base_pair_root_count, hLocal]

theorem pair_crt_residue_count (D d : ℕ) (W : ℝ) (P A : Finset ℕ)
    (hcop : Nat.Coprime D d) (hD : D ≠ 0) (hd : d ≠ 0) (hsq : Squarefree d)
    (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p) [NeZero D] [NeZero (D * d)]
    [∀ p : d.primeFactors, NeZero p.val] :
    Fintype.card
      {v : ZMod (D * d) × ZMod (D * d) //
        (pair_crt_equiv D d hcop hd hsq v).1.1 *
            (pair_crt_equiv D d hcop hd hsq v).1.2 = 1 ∧
          ∀ p, pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A))
            ((pair_crt_equiv D d hcop hd hsq v).2 p)} =
      Nat.totient D *
        ∏ p : d.primeFactors,
          pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) := by
  classical
  let e := pair_crt_equiv D d hcop hd hsq
  let localGood := fun v : PairCRTCoordinates D d =>
    v.1.1 * v.1.2 = 1 ∧ ∀ p,
      pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
        (decide (p.val ∉ P ∨ p.val ∉ A)) (v.2 p)
  have hequiv :
      {v : ZMod (D * d) × ZMod (D * d) // localGood (e v)} ≃
        {v : PairCRTCoordinates D d // localGood v} := by
    refine
      { toFun := fun v => ⟨e v.val, v.property⟩
        invFun := fun v => ⟨e.symm v.val, by simpa using v.property⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro v
      apply Subtype.ext
      simp
    · intro v
      apply Subtype.ext
      simp
  have hcount := pair_crt_coordinate_root_count D d W P A hd3
  have hmain : Fintype.card {v : PairCRTCoordinates D d // localGood v} =
      Nat.totient D * ∏ p : d.primeFactors,
        pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) := by
    simpa [localGood] using hcount
  rw [Fintype.card_congr hequiv]
  simpa [localGood, e] using hmain

theorem pair_crt_divisibility_root_count (D d : ℕ) (W : ℝ) (P A : Finset ℕ)
    (hcop : Nat.Coprime D d) (hD : D ≠ 0) (hd : d ≠ 0) (hsq : Squarefree d)
    (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p) [NeZero D] [NeZero (D * d)]
    [∀ p : d.primeFactors, NeZero p.val] :
    Fintype.card
      {v : ZMod (D * d) × ZMod (D * d) //
        pairBaseReduction D d v.1 * pairBaseReduction D d v.2 = 1 ∧
          ∀ p, pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A))
            (pairPrimeReduction D d p v.1, pairPrimeReduction D d p v.2)} =
      Nat.totient D *
        ∏ p : d.primeFactors,
          pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) := by
  classical
  let directGood := fun v : ZMod (D * d) × ZMod (D * d) =>
    pairBaseReduction D d v.1 * pairBaseReduction D d v.2 = 1 ∧ ∀ p,
      pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
        (decide (p.val ∉ P ∨ p.val ∉ A))
        (pairPrimeReduction D d p v.1, pairPrimeReduction D d p v.2)
  let crtGood := fun v : ZMod (D * d) × ZMod (D * d) =>
    (pair_crt_equiv D d hcop hd hsq v).1.1 *
        (pair_crt_equiv D d hcop hd hsq v).1.2 = 1 ∧
      ∀ p, pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
        (decide (p.val ∉ P ∨ p.val ∉ A))
        ((pair_crt_equiv D d hcop hd hsq v).2 p)
  have hgood : ∀ v, directGood v ↔ crtGood v := by
    intro v
    rcases v with ⟨x, y⟩
    have hbaseLeft := pair_crt_equiv_base_left D d hcop hd hsq x y
    have hbaseRight := pair_crt_equiv_base_right D d hcop hd hsq x y
    have hprimePair (p : d.primeFactors) :
        ((pair_crt_equiv D d hcop hd hsq (x, y)).2 p) =
          (pairPrimeReduction D d p x, pairPrimeReduction D d p y) := by
      exact Prod.ext
        (pair_crt_equiv_prime_left D d hcop hd hsq p x y)
        (pair_crt_equiv_prime_right D d hcop hd hsq p x y)
    constructor
    · rintro ⟨hbase, hbad⟩
      constructor
      · have hbase' : pairBaseReduction D d x * pairBaseReduction D d y = 1 := by
          simpa using hbase
        rw [hbaseLeft, hbaseRight]
        exact hbase'
      · intro p
        rw [hprimePair p]
        simpa using hbad p
    · rintro ⟨hbase, hbad⟩
      constructor
      · rw [hbaseLeft, hbaseRight] at hbase
        simpa using hbase
      · intro p
        have hp := hbad p
        rw [hprimePair p] at hp
        simpa using hp
  let e : {v : ZMod (D * d) × ZMod (D * d) // directGood v} ≃
      {v : ZMod (D * d) × ZMod (D * d) // crtGood v} :=
    { toFun := fun v => ⟨v.val, (hgood v.val).mp v.property⟩
      invFun := fun v => ⟨v.val, (hgood v.val).mpr v.property⟩
      left_inv := by intro v; apply Subtype.ext; rfl
      right_inv := by intro v; apply Subtype.ext; rfl }
  have hcount := pair_crt_residue_count D d W P A hcop hD hd hsq hd3
  have hcrt : Fintype.card {v : ZMod (D * d) × ZMod (D * d) // crtGood v} =
      Nat.totient D * ∏ p : d.primeFactors,
        pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) := by
    simpa [crtGood] using hcount
  rw [Fintype.card_congr e]
  exact hcrt

theorem pair_crt_divisibility_root_count_le
    (D d : ℕ) (W : ℝ) (P A : Finset ℕ)
    (hcop : Nat.Coprime D d) (hD : D ≠ 0) (hd : d ≠ 0) (hsq : Squarefree d)
    (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p) [NeZero D] [NeZero (D * d)]
    [∀ p : d.primeFactors, NeZero p.val] :
    Fintype.card
      {v : ZMod (D * d) × ZMod (D * d) //
        pairBaseReduction D d v.1 * pairBaseReduction D d v.2 = 1 ∧
          ∀ p, pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A))
            (pairPrimeReduction D d p v.1, pairPrimeReduction D d p v.2)} ≤ D * d ^ 2 := by
  rw [pair_crt_divisibility_root_count D d W P A hcop hD hd hsq hd3]
  have hbad := pairBadCountProduct_le_square d W P A hsq hd3
  exact Nat.mul_le_mul (Nat.totient_le D) hbad




end

end Erdos821.P9Core

end

-- Source module Erdos821.P9.PairRemainder
section
open scoped BigOperators
open Filter

namespace Erdos821.P9Core

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Counting pairs in a box after the fixed `D` congruence and squarefree local
bad events differs from its area term by the total lattice error. -/
theorem pair_grid_crt_remainder_bound
    (a b c e D d : ℕ) (W : ℝ) (P A : Finset ℕ)
    (hab : a ≤ b) (hce : c ≤ e) (hD : 0 < D) (hd : 0 < d)
    (hcop : Nat.Coprime D d) (hsq : Squarefree d)
    (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p) [NeZero (D * d)] :
    let r := D * d
    let R : Finset (ZMod r × ZMod r) := Finset.univ.filter fun v =>
      pairBaseReduction D d v.1 * pairBaseReduction D d v.2 = 1 ∧
        ∀ p : d.primeFactors,
          pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A))
            (pairPrimeReduction D d p v.1, pairPrimeReduction D d p v.2)
    |(((Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
        fun z => pairResidue r z ∈ R).card : ℝ) -
      (Nat.totient D : ℝ) *
        (∏ p : d.primeFactors,
          pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ) *
        ((b - a : ℕ) : ℝ) * (e - c : ℕ) / (r : ℝ) ^ 2|
      ≤ (D : ℝ) * d ^ (2 : ℕ) *
        (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) := by
  classical
  let r := D * d
  let R : Finset (ZMod r × ZMod r) := Finset.univ.filter fun v =>
    pairBaseReduction D d v.1 * pairBaseReduction D d v.2 = 1 ∧
      ∀ p : d.primeFactors,
        pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A))
          (pairPrimeReduction D d p v.1, pairPrimeReduction D d p v.2)
  letI : NeZero D := ⟨Nat.ne_of_gt hD⟩
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  letI : NeZero r := ⟨Nat.ne_of_gt (Nat.mul_pos hD hd)⟩
  letI : ∀ p : d.primeFactors, NeZero p.val := fun p =>
    ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  have hr : 0 < r := Nat.mul_pos hD hd
  have hrootCard : R.card = Nat.totient D *
      ∏ p : d.primeFactors,
        pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) := by
    simpa [R, r, Fintype.card_subtype] using
      pair_crt_divisibility_root_count D d W P A hcop (Nat.ne_of_gt hD)
        (Nat.ne_of_gt hd) hsq hd3
  have hrootCardLe : R.card ≤ D * d ^ (2 : ℕ) := by
    simpa [R, r, Fintype.card_subtype] using
      pair_crt_divisibility_root_count_le D d W P A hcop
        (Nat.ne_of_gt hD) (Nat.ne_of_gt hd) hsq hd3
  have hgrid := pair_grid_count_area_error a b c e r hab hce hr R
  have hrootCardR : (R.card : ℝ) = (Nat.totient D : ℝ) *
      (∏ p : d.primeFactors,
        (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)) := by
    exact_mod_cast hrootCard
  have hmain : (R.card : ℝ) * ((b - a : ℕ) : ℝ) * (e - c : ℕ) /
        (r : ℝ) ^ 2 =
      (Nat.totient D : ℝ) *
        (∏ p : d.primeFactors,
          (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)) *
        ((b - a : ℕ) : ℝ) * (e - c : ℕ) / (r : ℝ) ^ 2 := by
    rw [hrootCardR]
  have hgrid' :
      |(((Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
          fun z => pairResidue r z ∈ R).card : ℝ) -
        (Nat.totient D : ℝ) *
          (∏ p : d.primeFactors,
            (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
              (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)) *
          ((b - a : ℕ) : ℝ) * (e - c : ℕ) / (r : ℝ) ^ 2| ≤
        (R.card : ℝ) *
          (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) := by
    rw [← hmain]
    exact hgrid
  have hcountLe : (R.card : ℝ) ≤ (D : ℝ) * (d : ℝ) ^ 2 := by
    exact_mod_cast hrootCardLe
  have herrNonneg : 0 ≤
      4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ) := by
    positivity
  calc
    |(((Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
        fun z => pairResidue r z ∈ R).card : ℝ) -
      (Nat.totient D : ℝ) *
        (∏ p : d.primeFactors,
          (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
            (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)) *
        ((b - a : ℕ) : ℝ) * (e - c : ℕ) / (r : ℝ) ^ 2| ≤
      (R.card : ℝ) *
        (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) := hgrid'
    _ ≤ (D : ℝ) * (d : ℝ) ^ 2 *
        (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hcountLe herrNonneg
    _ = _ := by rfl

theorem sum_nat_cast_Icc_le_square (n : ℕ) :
    (∑ d ∈ Finset.Icc 1 n, (d : ℝ)) ≤ (n : ℝ) ^ 2 := by
  classical
  let s := Finset.Icc 1 n
  have hcard : s.card = n := by simp [s]
  have hsum : (∑ d ∈ s, (d : ℝ)) ≤ ∑ d ∈ s, (n : ℝ) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdle : d ≤ n := (Finset.mem_Icc.mp (by simpa [s] using hd)).2
    exact_mod_cast hdle
  calc
    (∑ d ∈ Finset.Icc 1 n, (d : ℝ)) = ∑ d ∈ s, (d : ℝ) := by rfl
    _ ≤ ∑ d ∈ s, (n : ℝ) := hsum
    _ = (n : ℝ) ^ 2 := by simp [Finset.sum_const, s, hcard]; ring

theorem sum_nat_cast_sq_Icc_le_cube (n : ℕ) :
    (∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 := by
  classical
  let s := Finset.Icc 1 n
  have hcard : s.card = n := by simp [s]
  have hsum : (∑ d ∈ s, (d : ℝ) ^ 2) ≤ ∑ d ∈ s, (n : ℝ) ^ 2 := by
    apply Finset.sum_le_sum
    intro d hd
    have hdmem : d ∈ Finset.Icc 1 n := by simpa [s] using hd
    have hleNat := (Finset.mem_Icc.mp hdmem).2
    have hle : (d : ℝ) ≤ n := by exact_mod_cast hleNat
    have hnonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc
    (∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2) = ∑ d ∈ s, (d : ℝ) ^ 2 := by rfl
    _ ≤ ∑ d ∈ s, (n : ℝ) ^ 2 := hsum
    _ = (n : ℝ) ^ 3 := by simp [Finset.sum_const, s, hcard]; ring

theorem sum_remainder_errors_level_bound
    (N : ℕ) (D W : ℝ) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (f : ℕ → ℝ)
    (hf : ∀ d ∈ S, |f d| ≤ 4 * D * (d : ℝ) ^ 2 + 2 * W * d) :
    (∑ d ∈ S, |f d|) ≤ 4 * D * (N : ℝ) ^ 3 + 2 * W * (N : ℝ) ^ 2 := by
  classical
  calc
    (∑ d ∈ S, |f d|) ≤
        ∑ d ∈ S, (4 * D * (d : ℝ) ^ 2 + 2 * W * d) :=
      Finset.sum_le_sum hf
    _ ≤ ∑ d ∈ Finset.Icc 1 N,
        (4 * D * (d : ℝ) ^ 2 + 2 * W * d) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (by
        intro d hd hnot
        positivity)
    _ = 4 * D * (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ 2) +
          2 * W * (∑ d ∈ Finset.Icc 1 N, (d : ℝ)) := by
      calc
        _ = ∑ d ∈ Finset.Icc 1 N,
              (4 * D * (d : ℝ) ^ 2 + 2 * W * (d : ℝ)) := by
          apply Finset.sum_congr rfl
          intro d hd
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * D * (N : ℝ) ^ 3 + 2 * W * (N : ℝ) ^ 2 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (sum_nat_cast_sq_Icc_le_cube N) (by positivity)
      · exact mul_le_mul_of_nonneg_left (sum_nat_cast_Icc_le_square N) (by positivity)




end

end Erdos821.P9Core

end

-- Source module Erdos821.P9.PairSieveData
section
open scoped BigOperators

namespace Erdos821.P9Core

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The fixed assignment progression for a pair of factors. -/
def pairSieveBaseGood (D d : ℕ) (z : ℕ × ℕ) : Prop :=
  pairBaseReduction D d (z.1 : ZMod (D * d)) *
      pairBaseReduction D d (z.2 : ZMod (D * d)) = 1

/-- The two local product bad events, evaluated on natural pairs. -/
def pairSieveBad (W : ℝ) (P A : Finset ℕ) (p : ℕ) (z : ℕ × ℕ) : Prop :=
  pairBadLocal p (decide ((p : ℝ) ≤ W)) (decide (p ∉ P ∨ p ∉ A))
    ((z.1 : ZMod p), (z.2 : ZMod p))

theorem pairBaseReduction_natCast (D d n : ℕ) :
    pairBaseReduction D d (n : ZMod (D * d)) = (n : ZMod D) := by
  simp [pairBaseReduction]

theorem pairPrimeReduction_natCast (D d : ℕ) (p : d.primeFactors) (n : ℕ) :
    pairPrimeReduction D d p (n : ZMod (D * d)) = (n : ZMod p.val) := by
  simp [pairPrimeReduction]

theorem pairSieveBaseGood_eq_crtBase (D d : ℕ) (z : ℕ × ℕ) :
    pairSieveBaseGood D 1 z =
      (pairBaseReduction D d (z.1 : ZMod (D * d)) *
        pairBaseReduction D d (z.2 : ZMod (D * d)) = 1) := by
  simp [pairSieveBaseGood, pairBaseReduction_natCast]

theorem pairSieveBad_eq_crtLocal
    (D d : ℕ) (W : ℝ) (P A : Finset ℕ) (p : d.primeFactors) (z : ℕ × ℕ) :
    pairSieveBad W P A p.val z =
      pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
        (decide (p.val ∉ P ∨ p.val ∉ A))
        (pairPrimeReduction D d p (z.1 : ZMod (D * d)),
          pairPrimeReduction D d p (z.2 : ZMod (D * d))) := by
  simp [pairSieveBad, pairPrimeReduction_natCast]

/-- Sieve data for pairs in a rectangular box on the fixed `D` progression. -/
def pairSieveData
    (a b c e D : ℕ) (W : ℝ) (P A Q : Finset ℕ)
    (hD : 0 < D)
    (hQprime : ∀ p ∈ Q, p.Prime) :
    Erdos821.Blueprint.SieveData (ℕ × ℕ) where
  objects := (Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
    (pairSieveBaseGood D 1)
  weight := fun _ => 1
  primes := Q
  bad := pairSieveBad W P A
  X := ((Nat.totient D : ℝ) * (b - a : ℕ) * (e - c : ℕ)) / (D : ℝ) ^ 2
  density := fun p => pairDensity p (decide ((p : ℝ) ≤ W)) (decide (p ∉ P ∨ p ∉ A))
  nonneg := by intro z hz; norm_num
  prime := hQprime
  X_nonneg := by positivity


theorem sieveRemainder_eq_filtered_card
    {α : Type} (S : Erdos821.Blueprint.SieveData α) (d : ℕ)
    (hweight : ∀ a ∈ S.objects, S.weight a = 1) :
    S.remainder d =
      ((S.objects.filter fun a => ∀ p ∈ d.primeFactors, S.bad p a).card : ℝ) -
        S.X * S.g d := by
  classical
  rw [Erdos821.Blueprint.SieveData.remainder]
  have hcard : (S.objects.filter fun a => ∀ p ∈ d.primeFactors, S.bad p a).card =
      ∑ a ∈ S.objects, if ∀ p ∈ d.primeFactors, S.bad p a then 1 else 0 := by
    rw [Finset.card_eq_sum_ones]
    simp [Finset.sum_filter]
  have hcardR : ((S.objects.filter fun a =>
      ∀ p ∈ d.primeFactors, S.bad p a).card : ℝ) =
      ∑ a ∈ S.objects, if ∀ p ∈ d.primeFactors, S.bad p a then 1 else 0 := by
    exact_mod_cast hcard
  rw [hcardR]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [hweight a ha]
  simp [Erdos821.Blueprint.SieveData.monomial]


theorem pairSieveData_local_filter_eq_crtRoots
    (a b c e D d : ℕ) (W : ℝ) (P A Q : Finset ℕ)
    (hD : 0 < D) (hQprime : ∀ p ∈ Q, p.Prime)
    [NeZero (D * d)] :
    let S := pairSieveData a b c e D W P A Q hD hQprime
    (S.objects.filter fun z =>
      ∀ p ∈ d.primeFactors, S.bad p z) =
      (Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter fun z =>
        pairResidue (D * d) z ∈
          (Finset.univ.filter fun v : ZMod (D * d) × ZMod (D * d) =>
            pairBaseReduction D d v.1 * pairBaseReduction D d v.2 = 1 ∧
              ∀ p : d.primeFactors,
                pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
                  (decide (p.val ∉ P ∨ p.val ∉ A))
                  (pairPrimeReduction D d p v.1, pairPrimeReduction D d p v.2)) := by
  classical
  let S := pairSieveData a b c e D W P A Q hD hQprime
  let R : Finset (ZMod (D * d) × ZMod (D * d)) := Finset.univ.filter fun v =>
    pairBaseReduction D d v.1 * pairBaseReduction D d v.2 = 1 ∧
      ∀ p : d.primeFactors,
        pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A))
          (pairPrimeReduction D d p v.1, pairPrimeReduction D d p v.2)
  ext z
  simp [pairSieveData, R, pairSieveBaseGood, pairSieveBad,
    pairBaseReduction_natCast, pairPrimeReduction_natCast, pairResidue]
  constructor
  · rintro ⟨⟨hz, hbase⟩, hbad⟩
    exact ⟨hz, ⟨hbase, hbad⟩⟩
  · rintro ⟨hz, ⟨hbase, hbad⟩⟩
    exact ⟨⟨hz, hbase⟩, hbad⟩



theorem pairSieveData_remainder_bound
    (a b c e D d : ℕ) (W : ℝ) (P A Q : Finset ℕ)
    (hab : a ≤ b) (hce : c ≤ e) (hD : 0 < D) (hd : 0 < d)
    (hcop : Nat.Coprime D d) (hsq : Squarefree d)
    (hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p)
    (hQprime : ∀ p ∈ Q, p.Prime) :
    |(pairSieveData a b c e D W P A Q hD hQprime).remainder d| ≤
      4 * (D : ℝ) * (d : ℝ) ^ 2 +
        2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * (d : ℝ) := by
  classical
  let S := pairSieveData a b c e D W P A Q hD hQprime
  let r := D * d
  letI : NeZero r := ⟨Nat.ne_of_gt (Nat.mul_pos hD hd)⟩
  let R : Finset (ZMod r × ZMod r) := Finset.univ.filter fun v =>
    pairBaseReduction D d v.1 * pairBaseReduction D d v.2 = 1 ∧
      ∀ p : d.primeFactors,
        pairBadLocal p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A))
          (pairPrimeReduction D d p v.1, pairPrimeReduction D d p v.2)
  let width : ℝ := ((b - a : ℕ) : ℝ) * (e - c : ℕ)
  let countSubtype : ℝ :=
    ∏ p : d.primeFactors,
      (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
        (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)
  let rootMain : ℝ :=
    (Nat.totient D : ℝ) * countSubtype * width / (r : ℝ) ^ 2
  have hX : S.X =
      (Nat.totient D : ℝ) * width / (D : ℝ) ^ 2 := by
    simp [S, pairSieveData, width]
    <;> ring
  have hlocalDensity (p : d.primeFactors) :
      S.density p.val =
        (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ) / (p.val : ℝ) ^ 2 := by
    change pairDensity p.val (decide ((p.val : ℝ) ≤ W))
      (decide (p.val ∉ P ∨ p.val ∉ A)) = _
    rw [pairDensity, ← pairBadCount_cast_eq_pairNu p.val (hd3 p.val p.property)]
  have hG : S.g d =
      (∏ p ∈ d.primeFactors,
        (pairBadCount p (decide ((p : ℝ) ≤ W))
          (decide (p ∉ P ∨ p ∉ A)) : ℝ)) / (d : ℝ) ^ 2 := by
    change (∏ p ∈ d.primeFactors, S.density p) = _
    calc
      _ = ∏ p ∈ d.primeFactors,
          (pairBadCount p (decide ((p : ℝ) ≤ W))
            (decide (p ∉ P ∨ p ∉ A)) : ℝ) / (p : ℝ) ^ 2 := by
        apply Finset.prod_congr rfl
        intro p hp
        exact hlocalDensity ⟨p, hp⟩
      _ = (∏ p ∈ d.primeFactors,
            (pairBadCount p (decide ((p : ℝ) ≤ W))
              (decide (p ∉ P ∨ p ∉ A)) : ℝ)) /
          (d : ℝ) ^ 2 := by
        rw [Finset.prod_div_distrib]
        have hprimeProduct :
            (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.prod_primeFactors_of_squarefree hsq
        rw [Finset.prod_pow, hprimeProduct]
  have hcountProduct :
      (∏ p : d.primeFactors,
        (pairBadCount p.val (decide ((p.val : ℝ) ≤ W))
          (decide (p.val ∉ P ∨ p.val ∉ A)) : ℝ)) =
      ∏ p ∈ d.primeFactors,
        (pairBadCount p (decide ((p : ℝ) ≤ W))
          (decide (p ∉ P ∨ p ∉ A)) : ℝ) := by
    exact Finset.prod_coe_sort (d.primeFactors : Finset ℕ)
      (fun p : ℕ => (pairBadCount p (decide ((p : ℝ) ≤ W))
        (decide (p ∉ P ∨ p ∉ A)) : ℝ))
  have hcenter : S.X * S.g d = rootMain := by
    rw [hX, hG, ← hcountProduct]
    dsimp [rootMain, countSubtype, width, r]
    rw [Nat.cast_mul]
    have hDc : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
    have hdc : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    field_simp [hDc, hdc]
    <;> ring_nf
  have hfilter0 := pairSieveData_local_filter_eq_crtRoots
    a b c e D d W P A Q hD hQprime
  have hfilterS :
      (S.objects.filter fun z => ∀ p ∈ d.primeFactors, S.bad p z) =
        (Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
          (fun z => pairResidue r z ∈ R) := by
    simpa [S, r, R] using hfilter0
  have hrem : S.remainder d =
      ((Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
        (fun z => pairResidue r z ∈ R)).card - S.X * S.g d := by
    have hw : ∀ z ∈ S.objects, S.weight z = 1 := by intro z hz; rfl
    rw [sieveRemainder_eq_filtered_card S d hw, hfilterS]
  have hcrt := pair_grid_crt_remainder_bound a b c e D d W P A
    hab hce hD hd hcop hsq hd3
  have hbound :
      |((Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
          (fun z => pairResidue r z ∈ R)).card - rootMain| ≤
        (D : ℝ) * (d : ℝ) ^ 2 *
          (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) := by
    convert hcrt using 1 <;> simp [R, rootMain, countSubtype, width, r] <;> ring_nf
    <;> ring
  rw [hrem, hcenter]
  calc
    |((Finset.product (Finset.Ico a b) (Finset.Ico c e)).filter
        (fun z => pairResidue r z ∈ R)).card - rootMain| ≤
      (D : ℝ) * (d : ℝ) ^ 2 *
        (4 + 2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) / (r : ℝ)) := hbound
    _ = 4 * (D : ℝ) * (d : ℝ) ^ 2 +
        2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * (d : ℝ) := by
      rw [Nat.cast_mul]
      have hDc : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
      have hdc : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
      field_simp [hDc, hdc]
      <;> ring

theorem pairSieveData_remainderSum_bound
    (a b c e D : ℕ) (W z : ℝ) (P A Q : Finset ℕ)
    (hab : a ≤ b) (hce : c ≤ e)
    (hD : 0 < D) (hQprime : ∀ p ∈ Q, p.Prime)
    (hQlarge : ∀ p ∈ Q, 3 ≤ p) (hQnotD : ∀ p ∈ Q, ¬p ∣ D)
    (hQallowed : A ⊆ Q) :
    let S := pairSieveData a b c e D W P A Q hD hQprime
    S.remainderSum z ≤
      4 * (D : ℝ) * (⌊z⌋₊ : ℝ) ^ 3 +
        2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * (⌊z⌋₊ : ℝ) ^ 2 := by
  classical
  let S := pairSieveData a b c e D W P A Q hD hQprime
  let level := ⌊z⌋₊
  have hsubset : S.products z ⊆ Finset.Icc 1 level := by
    exact Finset.filter_subset _ _
  have herror : ∀ d ∈ S.products z,
      |S.remainder d| ≤
        4 * (D : ℝ) * (d : ℝ) ^ 2 +
          2 * (((b - a : ℕ) : ℝ) + (e - c : ℕ)) * (d : ℝ) := by
    intro d hdS
    have hmem := Finset.mem_filter.mp hdS
    have hd1 := (Finset.mem_Icc.mp hmem.1).1
    rcases hmem.2 with ⟨hsq, hdPrimes⟩
    have hdpos : 0 < d := by omega
    have hcop : Nat.Coprime D d := by
      by_contra hnotcop
      obtain ⟨p, hp, hpD, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotcop
      have hpFactor : p ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd, Nat.ne_of_gt hdpos⟩
      have hpQ : p ∈ Q := hdPrimes hpFactor
      exact hQnotD p hpQ hpD
    have hd3 : ∀ p ∈ d.primeFactors, 3 ≤ p := by
      intro p hp
      exact hQlarge p (hdPrimes hp)
    exact pairSieveData_remainder_bound a b c e D d W P A Q
      hab hce hD hdpos hcop hsq hd3 hQprime
  have hsum := sum_remainder_errors_level_bound level
    (D : ℝ) (((b - a : ℕ) : ℝ) + (e - c : ℕ))
    (by positivity) (by positivity) (S.products z) hsubset S.remainder herror
  simpa [S, level, Erdos821.Blueprint.SieveData.remainderSum] using hsum

theorem pairSieveData_product_eq_pairFiniteProduct
    (a b c e D : ℕ) (W z : ℝ) (P A Q : Finset ℕ)
    (hD : 0 < D) (hz0 : 0 ≤ z)
    (hQsubset : Q ⊆ Erdos821.Blueprint.primesUpTo z)
    (hQcomplete : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ z → ¬ p ∣ D → p ∈ Q)
    (hQprime : ∀ p ∈ Q, p.Prime) (hQlarge : ∀ p ∈ Q, 3 ≤ p)
    (hQnotD : ∀ p ∈ Q, ¬p ∣ D) :
    (pairSieveData a b c e D W P A Q hD hQprime).product =
      pairFiniteProduct (Erdos821.Blueprint.primesUpTo z) W D P A := by
  classical
  let Qall := Erdos821.Blueprint.primesUpTo z
  let S := pairSieveData a b c e D W P A Q hD hQprime
  have hextra : ∀ p ∈ Qall \ Q, pairLocalFactor p W D P A = 1 := by
    intro p hp
    have hpAll := (Finset.mem_sdiff.mp hp).1
    have hpData := (Erdos821.P9Core.mem_primesUpTo_iff z hz0 p).1 hpAll
    have hpPrime := hpData.1
    have hpz := hpData.2
    by_cases hp2 : p = 2
    · subst p
      simp [pairLocalFactor]
    · have hp2le : 2 ≤ p := hpPrime.two_le
      have hp3 : 3 ≤ p := by omega
      have hpD : p ∣ D := by
        by_contra hpD
        exact (Finset.mem_sdiff.mp hp).2 (hQcomplete p hpPrime hp3 hpz hpD)
      simp [pairLocalFactor, hp3, hpD]
  have hprod :
      pairFiniteProduct Qall W D P A =
        ∏ p ∈ Q, pairLocalFactor p W D P A := by
    rw [pairFiniteProduct]
    calc
      (∏ p ∈ Qall, pairLocalFactor p W D P A) =
          (∏ p ∈ Qall \ Q, pairLocalFactor p W D P A) *
            (∏ p ∈ Q, pairLocalFactor p W D P A) :=
        (Finset.prod_sdiff hQsubset).symm
      _ = (∏ p ∈ Qall \ Q, (1 : ℝ)) *
            (∏ p ∈ Q, pairLocalFactor p W D P A) := by
        congr 1
        apply Finset.prod_congr rfl
        intro p hp
        exact hextra p hp
      _ = _ := by simp
  have hlocal : ∀ p ∈ Q,
      pairLocalFactor p W D P A =
        1 - pairDensity p (decide ((p : ℝ) ≤ W))
          (decide (p ∉ P ∨ p ∉ A)) := by
    intro p hp
    have hp3 := hQlarge p hp
    have hpD := hQnotD p hp
    simp [pairLocalFactor, hp3, hpD]
  calc
    S.product = ∏ p ∈ Q,
        (1 - pairDensity p (decide ((p : ℝ) ≤ W))
          (decide (p ∉ P ∨ p ∉ A))) := by
      rfl
    _ = ∏ p ∈ Q, pairLocalFactor p W D P A := by
      apply Finset.prod_congr rfl
      intro p hp
      exact (hlocal p hp).symm
    _ = pairFiniteProduct Qall W D P A := hprod.symm

theorem pairSieveData_densityBounds
    (a b c e D : ℕ) (W z : ℝ) (P A Q : Finset ℕ)
    (hD : 0 < D) (hW2 : 2 ≤ W) (hWz : W ≤ z) (hz : 1 < z)
    (hQsubset : Q ⊆ Erdos821.Blueprint.primesUpTo z)
    (hQprime : ∀ p ∈ Q, p.Prime) (hQlarge : ∀ p ∈ Q, 3 ≤ p)
    (hQnotD : ∀ p ∈ Q, ¬ p ∣ D)
    (hPsubset : P ⊆ Erdos821.Blueprint.primesUpTo W) (hAsubset : A ⊆ P)
    (hM : ∃ K : ℝ, ∀ y : ℝ, 2 ≤ y →
      |(∑ p ∈ Erdos821.Blueprint.primesUpTo y, (p : ℝ)⁻¹) -
        Real.log (Real.log y)| ≤ K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (pairSieveData a b c e D W P A Q hD hQprime).densityBounds z (2 / 9) C₀ := by
  classical
  obtain ⟨K, hK⟩ := hM
  have hK0 : 0 ≤ K := by
    have htwo := hK 2 (by norm_num)
    exact le_trans (abs_nonneg _) htwo
  let C₀ : ℝ := 3 * (Real.log 2 + 2 * K) + 1
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  let S := pairSieveData a b c e D W P A Q hD hQprime
  have hInterval (w : ℝ) (hw : 1 < w) :
      (∑ p ∈ Q.filter fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w ^ 2,
        S.density p) ≤ C₀ := by
    let I := Q.filter fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w ^ 2
    have hlocal (p : ℕ) (hp : p ∈ I) :
        S.density p ≤ 3 / (p : ℝ) := by
      have hpQ := (Finset.mem_filter.mp hp).1
      have hpP := hQprime p hpQ
      have hp3 := hQlarge p hpQ
      simpa [S, pairSieveData] using (pair_density_bound p hpP hp3
        (decide ((p : ℝ) ≤ W)) (decide (p ∉ P ∨ p ∉ A))).2.1
    have hIle : (∑ p ∈ I, S.density p) ≤ 3 * (∑ p ∈ I, (p : ℝ)⁻¹) := by
      calc
        _ ≤ ∑ p ∈ I, 3 / (p : ℝ) := Finset.sum_le_sum (by
          intro p hp
          exact hlocal p hp)
        _ = 3 * (∑ p ∈ I, (p : ℝ)⁻¹) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.mul_sum]
    by_cases hw2 : 2 ≤ w
    · let Qlo := Erdos821.Blueprint.primesUpTo w
      let Qhi := Erdos821.Blueprint.primesUpTo (w ^ 2)
      have hWw2 : w ≤ w ^ 2 := by nlinarith
      have hQlo : Qlo ⊆ Qhi := by
        apply Erdos821.P9Core.primesUpTo_mono hWw2 (by linarith) (by positivity)
      have hIsub : I ⊆ Qhi \ Qlo := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpQ, ⟨hwp, hpw2⟩⟩
        have hpPrime := hQprime p hpQ
        have hpHi : p ∈ Qhi :=
          (Erdos821.P9Core.mem_primesUpTo_iff (w ^ 2) (by positivity) p).2
            ⟨hpPrime, hpw2⟩
        have hpNotLo : p ∉ Qlo := by
          intro hpLo
          exact (not_lt_of_ge
            ((Erdos821.P9Core.mem_primesUpTo_iff w (by linarith) p).1 hpLo).2) hwp
        exact Finset.mem_sdiff.mpr ⟨hpHi, hpNotLo⟩
      have hrecipDiff : (∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹) =
          (∑ p ∈ Qhi, (p : ℝ)⁻¹) - ∑ p ∈ Qlo, (p : ℝ)⁻¹ := by
        have hsum :
            (∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹) +
                ∑ p ∈ Qlo, (p : ℝ)⁻¹ =
              ∑ p ∈ Qhi, (p : ℝ)⁻¹ := Finset.sum_sdiff hQlo
        linarith
      have hhighBound :
          (∑ p ∈ Qhi, (p : ℝ)⁻¹) - Real.log (Real.log (w ^ 2)) ≤ K := by
        have h := hK (w ^ 2) (by nlinarith)
        exact (abs_le.mp h).2
      have hlowBound : Real.log (Real.log w) -
          (∑ p ∈ Qlo, (p : ℝ)⁻¹) ≤ K := by
        have h := hK w (by linarith)
        have hleft := (abs_le.mp h).1
        linarith
      have hlogRatio : Real.log (Real.log (w ^ 2)) - Real.log (Real.log w) =
          Real.log 2 := by
        have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
        rw [Real.log_pow]
        norm_num1
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hlogw)]
        ring
      have hrecipI : (∑ p ∈ I, (p : ℝ)⁻¹) ≤ Real.log 2 + 2 * K := by
        calc
          (∑ p ∈ I, (p : ℝ)⁻¹) ≤ ∑ p ∈ Qhi \ Qlo, (p : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hIsub (by
              intro p hp hnot
              have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
              exact inv_nonneg.mpr hp0)
          _ = (∑ p ∈ Qhi, (p : ℝ)⁻¹) - ∑ p ∈ Qlo, (p : ℝ)⁻¹ := hrecipDiff
          _ ≤ Real.log (Real.log (w ^ 2)) - Real.log (Real.log w) + 2 * K := by
            linarith [hhighBound, hlowBound]
          _ = Real.log 2 + 2 * K := by rw [hlogRatio]
      have hILeC : (∑ p ∈ I, S.density p) ≤ C₀ := by
        calc
          _ ≤ 3 * (∑ p ∈ I, (p : ℝ)⁻¹) := hIle
          _ ≤ 3 * (Real.log 2 + 2 * K) := mul_le_mul_of_nonneg_left hrecipI (by norm_num)
          _ ≤ C₀ := by dsimp [C₀]; linarith
      simpa [I] using hILeC
    · have hwLt : w < 2 := lt_of_not_ge hw2
      have hwSq : w ^ 2 < 4 := by nlinarith
      have hIone : I ⊆ {3} := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpQ, ⟨hwp, hpw2⟩⟩
        have hpNat : 3 ≤ p := hQlarge p hpQ
        have hpLt : (p : ℝ) < 4 := lt_of_le_of_lt hpw2 hwSq
        have hpNatLt : p < 4 := by exact_mod_cast hpLt
        have hpeq : p = 3 := by omega
        simp [hpeq]
      have hIleOne : (∑ p ∈ I, S.density p) ≤ 1 := by
        calc
          _ ≤ ∑ p ∈ I, 1 := Finset.sum_le_sum (by
            intro p hp
            have hpQ := (Finset.mem_filter.mp hp).1
            have h := (pair_density_bound p (hQprime p hpQ) (hQlarge p hpQ)
              (decide ((p : ℝ) ≤ W)) (decide (p ∉ P ∨ p ∉ A))).2.2
            simpa [S, pairSieveData] using (h.trans (by norm_num : (7 / 9 : ℝ) ≤ 1)))
          _ ≤ ∑ p ∈ ({3} : Finset ℕ), (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hIone (by intro p hp hnot; norm_num)
          _ = 1 := by simp
      have hILeC : (∑ p ∈ I, S.density p) ≤ C₀ := by
        calc
          _ ≤ 1 := hIleOne
          _ ≤ C₀ := by dsimp [C₀]; linarith [hK0, Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
      simpa [I] using hILeC
  refine ⟨C₀, hC₀, ?_⟩
  refine ⟨hz, by norm_num, ?_, ?_⟩
  · intro p hp
    have hpQ := hQprime p hp
    have hpz := (Erdos821.P9Core.mem_primesUpTo_iff z (by linarith) p).1 (hQsubset hp)
    have hlocal := pair_density_bound p hpQ (hQlarge p hp)
      (decide ((p : ℝ) ≤ W)) (decide (p ∉ P ∨ p ∉ A))
    constructor
    · exact hpz.2
    constructor
    · exact hlocal.1
    · have hDensity : S.density p ≤ 7 / 9 := by
        simpa [S, pairSieveData] using hlocal.2.2
      calc
        S.density p ≤ 7 / 9 := hDensity
        _ ≤ 1 - 2 / 9 := by norm_num
  · intro w hw
    simpa [S, pairSieveData] using hInterval w hw

theorem block_sieve_upper_bound
    (hs : Erdos821.Blueprint.SieveInputs) (η C₀ z : ℝ)
    (hη : 0 < η) (hC₀ : 0 < C₀)
    (S : Erdos821.Blueprint.SieveData (ℕ × ℕ))
    (hDensity : S.densityBounds z η C₀) :
    ∃ K : ℝ, 0 < K ∧
      S.sifted ≤ K * S.X * S.product + K * S.remainderSum (z ^ (10 : ℕ)) := by
  obtain ⟨K, hK, h₀, hBlock⟩ := hs.block η C₀ hη hC₀
  exact ⟨K, hK, (hBlock (ℕ × ℕ) S z hDensity).1⟩





end

end Erdos821.P9Core

end

-- Source module Erdos821.S9.PairBudgetTask
section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core
attribute [local instance] Classical.propDecidable

def pairBudgetPrimes (C : CandidateData) (x : ℝ) (D : ℕ) : Finset ℕ :=
  (primesUpTo (x ^ C.theta)).filter fun p => 3 ≤ p ∧ ¬ p ∣ D

def pairBudgetData (C : CandidateData) (x M N : ℝ) (D : ℕ)
    (R : Finset ℕ) (hD : 0 < D) (allow : PermissionIndex R → Bool) :
    SieveData (ℕ × ℕ) :=
  pairSieveData ⌈M⌉₊ ⌈2 * M⌉₊ ⌈N⌉₊ ⌈2 * N⌉₊ D (W x)
    (groupPrimeSet (C.bands.groups x)) (permissionAllowed R allow)
    (pairBudgetPrimes C x D) hD (by
      intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)

/-- A single assignment's Boolean-mask sieve bound, with constants chosen
uniformly before the box, modulus, mask set and later rough-slot index. -/
def PairSieveBudgetTask : Prop :=
  ∀ (hc : ClassicalInputs) (hs : SieveInputs),
    DivisorCompensationTask → MaskHarmonicPTask →
    ∀ (δ : ℝ) (C : CandidateData), C.Geometry δ →
    ∃ A K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (M N : ℝ) (D : ℕ) (R : Finset ℕ) (hD : 0 < D),
        0 ≤ M → 0 ≤ N → M ≤ x ^ (0.54 : ℝ) → N ≤ x ^ (0.54 : ℝ) →
        (D : ℝ) ≤ x ^ (1 / 20 : ℝ) →
        (∀ p : ℕ, p.Prime → p ∣ D → L x ^ (20 : ℕ) ≤ (p : ℝ)) →
        R ⊆ groupPrimeSet (C.bands.groups x) →
        (∑ allow : PermissionIndex R → Bool,
          permissionMaskProbability R C.bands.geometry.q allow *
            (pairBudgetData C x M N D R hD allow).sifted) ≤
          K * (((((⌈2 * M⌉₊ - ⌈M⌉₊ : ℕ) : ℝ) *
                ((⌈2 * N⌉₊ - ⌈N⌉₊ : ℕ) : ℝ)) / D) *
              sieveProduct (W x) ^ 2 * sieveProduct (x ^ C.theta) *
                C.bands.harmonicP x +
            ((D : ℝ) * x ^ (0.1 : ℝ) + x ^ (0.59 : ℝ)) * L x ^ A)

end Erdos821.S56Core

end
end

-- Source module Erdos821.S9.AssignmentSiftedTask
section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core
attribute [local instance] Classical.propDecidable

def assignmentPrimeLower (C : CandidateData) (x : ℝ) (jstar : ℕ)
    (m : MicroAssignments C x jstar) (marks : GlobalMarkChoices (C.bands.groups x)) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ assignmentModulus C x jstar m marks →
    L x ^ (20 : ℕ) ≤ (p : ℝ)

def assignmentSiftedAverage (C : CandidateData) (x M N : ℝ) (jstar : ℕ)
    (m : MicroAssignments C x jstar) (marks : GlobalMarkChoices (C.bands.groups x)) : ℝ :=
  ∑ allow : PermissionIndex (assignmentMaskPrimes C x marks) → Bool,
    permissionMaskProbability (assignmentMaskPrimes C x marks) C.bands.geometry.q allow *
      (pairBudgetData C x M N (assignmentModulus C x jstar m marks)
        (assignmentMaskPrimes C x marks) (assignmentModulus_pos C x jstar m marks) allow).sifted

def assignmentSiftedSum (C : CandidateData) (x M N : ℝ) (jstar : ℕ) : ℝ :=
  ∑ m : MicroAssignments C x jstar,
    ∑ marks : GlobalMarkChoices (C.bands.groups x),
      if assignmentPrimeLower C x jstar m marks then
        assignmentCoefficient C x * assignmentSiftedAverage C x M N jstar m marks
      else 0

def AssignmentSiftedBridgeTask : Prop :=
  ∀ (δ : ℝ) (C : CandidateData), C.Geometry δ → C.Bounds δ →
    ∃ B : ℝ, 0 < B ∧ ∀ jstar : ℕ, C.j₀ ≤ jstar →
      ∀ᶠ x : ℝ in atTop, ∀ M N : ℝ,
        balancedRoughSum C x M N jstar ≤ B * assignmentSiftedSum C x M N jstar

end Erdos821.S56Core

end
end

-- Source module Erdos821.S9.SieveAggregation
section
noncomputable section
open scoped BigOperators
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P9Core

theorem mask_sieve_average_bound {α : Type*} [Fintype α]
    (prob count comp : α → ℝ) (K X B E HP : ℝ)
    (hprob : ∀ t, 0 ≤ prob t) (hsum : ∑ t, prob t = 1)
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hB : 0 ≤ B)
    (hcomp : (∑ t, prob t * comp t) ≤ HP)
    (hcount : ∀ t, count t ≤ K * X * B * comp t + K * E) :
    (∑ t, prob t * count t) ≤ K * X * B * HP + K * E := by
  calc
    _ ≤ ∑ t, prob t * (K * X * B * comp t + K * E) :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hcount t) (hprob t))
    _ = K * X * B * (∑ t, prob t * comp t) + K * E * (∑ t, prob t) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro t ht <;> ring
    _ ≤ K * X * B * HP + K * E := by
      rw [hsum, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left hcomp
        (mul_nonneg (mul_nonneg hK hX) hB)) le_rfl

theorem assignment_sieve_sum_bound (C : CandidateData) (x H a b c : ℝ)
    (jstar : ℕ) (hH : 0 ≤ H) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hmass : ∀ g, 0 < mass (C.bands.groups x) g)
    (hsize : ∀ (m : MicroAssignments C x jstar)
      (marks : GlobalMarkChoices (C.bands.groups x)),
      (assignmentModulus C x jstar m marks : ℝ) ≤ H)
    (counts : MicroAssignments C x jstar → GlobalMarkChoices (C.bands.groups x) → ℝ)
    (hcounts : ∀ m marks, counts m marks ≤
      a / (assignmentModulus C x jstar m marks : ℝ) +
        b * (assignmentModulus C x jstar m marks : ℝ) + c) :
    (∑ m : MicroAssignments C x jstar,
      ∑ marks : GlobalMarkChoices (C.bands.groups x),
        assignmentCoefficient C x * counts m marks) ≤
      (a + b * H ^ 2 + c * H) * microHarmonicMass C x jstar := by
  classical
  let sumD := ∑ m : MicroAssignments C x jstar,
    ∑ marks : GlobalMarkChoices (C.bands.groups x),
      assignmentCoefficient C x * (assignmentModulus C x jstar m marks : ℝ)
  let sumOne := ∑ m : MicroAssignments C x jstar,
    ∑ marks : GlobalMarkChoices (C.bands.groups x), assignmentCoefficient C x
  calc
    _ ≤ ∑ m : MicroAssignments C x jstar,
        ∑ marks : GlobalMarkChoices (C.bands.groups x),
          assignmentCoefficient C x *
            (a / (assignmentModulus C x jstar m marks : ℝ) +
              b * (assignmentModulus C x jstar m marks : ℝ) + c) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro marks ht
      exact mul_le_mul_of_nonneg_left (hcounts m marks) (assignmentCoefficient_nonneg C x)
    _ = a * (∑ m : MicroAssignments C x jstar,
        ∑ marks : GlobalMarkChoices (C.bands.groups x),
          assignmentCoefficient C x / (assignmentModulus C x jstar m marks : ℝ)) +
        b * sumD + c * sumOne := by
      have hterm (m : MicroAssignments C x jstar)
          (marks : GlobalMarkChoices (C.bands.groups x)) :
          assignmentCoefficient C x *
            (a / (assignmentModulus C x jstar m marks : ℝ) +
              b * (assignmentModulus C x jstar m marks : ℝ) + c) =
            a * (assignmentCoefficient C x / (assignmentModulus C x jstar m marks : ℝ)) +
              b * (assignmentCoefficient C x * (assignmentModulus C x jstar m marks : ℝ)) +
                c * assignmentCoefficient C x := by ring
      simp_rw [hterm]
      simp only [sumD, sumOne, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ a * microHarmonicMass C x jstar +
        b * (H ^ 2 * microHarmonicMass C x jstar) +
        c * (H * microHarmonicMass C x jstar) := by
      rw [assignment_harmonic_sum C x jstar hmass]
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (assignment_modulus_coefficient_sum_le C x H jstar hH hmass hsize) hb))
        (mul_le_mul_of_nonneg_left
          (assignment_coefficient_sum_le C x H jstar hmass hsize) hc)
    _ = (a + b * H ^ 2 + c * H) * microHarmonicMass C x jstar := by ring

end Erdos821.S56Core

end
end

-- Source module Erdos821.S9.BoxGeometry
section
noncomputable section
open scoped BigOperators
namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem odd_product_index (m n : ℕ) (hodd : Odd (m * n)) :
    m * n = 2 * ((m * n - 1) / 2) + 1 := by
  rcases hodd with ⟨k, hk⟩
  omega

theorem balancedRoughSum_eq_zero_of_large_box
    (C : CandidateData) (x M N : ℝ) (jstar : ℕ)
    (hx : 1 ≤ x) (hM : 0 ≤ M) (hN : 0 ≤ N) (hbox : 5 * x < M * N)
    (hsupport : ∀ u : ℕ, C.weighted x jstar u ≠ 0 → (u : ℝ) ≤ 2 * x) :
    balancedRoughSum C x M N jstar = 0 := by
  classical
  unfold balancedRoughSum
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  by_cases hp : Odd (m * n) ∧ 1 < m * n
  · rw [if_pos hp]
    by_contra hne
    have hu := hsupport _ hne
    have hmul := odd_product_index m n hp.1
    have hmulR : (m : ℝ) * n = 2 * (((m * n - 1) / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hmul
    have hmlo : M ≤ (m : ℝ) := (Nat.le_ceil M).trans (by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
    have hnlo : N ≤ (n : ℝ) := (Nat.le_ceil N).trans (by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1)
    have hprod : M * N ≤ (m : ℝ) * n :=
      mul_le_mul hmlo hnlo hN (Nat.cast_nonneg m)
    nlinarith
  · simp only [if_neg hp]

theorem dyadic_nat_width_le (M : ℝ) (hM : 0 ≤ M) :
    ((⌈2 * M⌉₊ - ⌈M⌉₊ : ℕ) : ℝ) ≤ M + 1 := by
  have hceil : ⌈M⌉₊ ≤ ⌈2 * M⌉₊ := Nat.ceil_mono (by linarith)
  rw [Nat.cast_sub hceil]
  have hlo := Nat.le_ceil M
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 2 * M by linarith)
  linarith

theorem dyadic_area_le (x M N : ℝ) (hx : 1 ≤ x) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hprod : M * N ≤ 5 * x) :
    ((⌈2 * M⌉₊ - ⌈M⌉₊ : ℕ) : ℝ) * ((⌈2 * N⌉₊ - ⌈N⌉₊ : ℕ) : ℝ) ≤ 20 * x := by
  have hwidthM := dyadic_nat_width_le M (by linarith)
  have hwidthN := dyadic_nat_width_le N (by linarith)
  calc
    _ ≤ (M + 1) * (N + 1) := mul_le_mul hwidthM hwidthN
      (Nat.cast_nonneg _) (by linarith)
    _ ≤ (2 * M) * (2 * N) := mul_le_mul (by linarith) (by linarith)
      (by linarith) (by linarith)
    _ ≤ 20 * x := by nlinarith

end Erdos821.S56Core

end
end
