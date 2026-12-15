module

public import FlatLines
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

-- Source module FlatCoding
section

/-!
# Packing by the nine scalar tests

A sign ambiguity in recovery costs a factor two. The maximal scalar
packing is used directly, with no regularity assumption on the set.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

variable {r s R M : ℝ} {D : Set RatGroup} {B C : Finset RatGroup}

theorem scalar_cover (A : Finset ℝ) (hr : 0 < r) :
    ∃ S ⊆ A, Sep S r ∧ ∀ x ∈ A, ∃ y ∈ S, |x-y| < r := by
  classical
  let T := A.powerset.filter (fun S => Sep S r)
  have hn : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset A),
    by intro x hx; exact (notMem_empty _ hx).elim⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image T card hn
  obtain ⟨hs,hs'⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hs
  refine ⟨S,hsub,hs',?_⟩
  intro x hx
  by_contra! h
  have hx' : x ∉ S := by
    intro he
    have := h x he
    rw [sub_self,abs_zero] at this
    exact hr.not_ge this
  have hi : insert x S ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsub),?_⟩
    intro y hy z hz hne
    rcases mem_insert.mp hy with hy' | hy'
    · subst y
      rcases mem_insert.mp hz with hz' | hz'
      · exact (hne hz'.symm).elim
      · exact h _ hz'
    rcases mem_insert.mp hz with hz' | hz'
    · rw [hz',abs_sub_comm]
      exact h _ hy'
    · exact hs' _ hy' _ hz' hne
  have hc := hmax _ hi
  rw [card_insert_of_notMem hx'] at hc
  omega

def GroupSep (B : Finset RatGroup) (r : ℝ) : Prop :=
  ∀ b ∈ B, ∀ c ∈ B, b ≠ c → r ≤ mag (mat b - mat c)

theorem sign_bound {Ω : Type*} [Fintype Ω] (f : B → Ω) (hs : GroupSep B s)
    (hr : 2*r < s)
    (h : ∀ b c : B, f b = f c →
      mag (mat b-mat c) ≤ r ∨ mag (mat b+mat c) ≤ r) :
    B.card ≤ 2 * Fintype.card Ω := by
  classical
  by_cases hn : Nonempty B
  · let _ : Nonempty B := hn
    let a := Function.invFun f
    let tag := fun x : B => (decide (x = a (f x)),f x)
    have hsep (x y : B) (hne : x ≠ y) : s ≤ mag (mat x - mat y) :=
      hs _ x.property _ y.property (fun he => hne (Subtype.ext he))
    have hsum (x y : B) (he : f x = f y) (hne : x ≠ y) : mag (mat x + mat y) ≤ r := by
      rcases h x y he with h' | h'
      · linarith [hsep x y hne,mag_nonneg (mat x - mat y)]
      · exact h'
    have hi : Function.Injective tag := by
      intro x y he
      have heq : f x = f y := congrArg Prod.snd he
      have hd : decide (x = a (f x)) = decide (y = a (f y)) := congrArg Prod.fst he
      rw [heq] at hd
      by_cases hy : y = a (f y)
      · have hx : x = a (f y) := of_decide_eq_true (hd.trans (decide_eq_true hy))
        exact hx.trans hy.symm
      have hx : x ≠ a (f y) := by
        intro he'
        exact hy (of_decide_eq_true (hd.symm.trans (decide_eq_true he')))
      have ha : f (a (f y)) = f y := Function.apply_invFun_apply
      have h₁ := hsum _ _ (heq.trans ha.symm) hx
      have h₂ := hsum _ _ ha.symm hy
      by_contra hne
      have h₃ := hsep x y hne
      rw [←add_sub_add_right_eq_sub (mat x) (mat y) (mat (a (f y)))] at h₃
      linarith [mag_sub (mat x+mat (a (f y))) (mat y+mat (a (f y)))]
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool] using
      Fintype.card_le_of_injective tag hi
  · have he : B = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb => hn ⟨⟨b,hb⟩⟩
    simp [he]

theorem Pulse.probe_mem (P : Pulse D R) (H : Alphabet D) {b : RatGroup}
    (h : ∀ u ∈ D^2, ∀ v ∈ D^2, u*b*v ∈ C) (i j : Fin 3) :
    P.probe b i j ∈ scalarSet P.g P.h P.s C :=
  coeff_mem _ _ _ (h _ ((H.power 2).inv (P.row.member H i)) _ (P.col.member H j))

theorem Pulse.encode (P : Pulse D R) (H : Alphabet D) (hr : 0 < r)
    (hs : GroupSep B s) (hb : ∀ b ∈ B, mag (mat b) ≤ M)
    (hC : ∀ b ∈ B, ∀ u ∈ D^2, ∀ v ∈ D^2, u*b*v ∈ C)
    (hgap : 2*(distortion M R*(2*r)) < s) :
    ∃ S ⊆ scalarSet P.g P.h P.s C, Sep S r ∧ B.card ≤ 2*S.card^9 := by
  classical
  obtain ⟨S,hS,hsep,hcover⟩ := scalar_cover (scalarSet P.g P.h P.s C) hr
  have hex (b : B) (i j : Fin 3) : ∃ y : S, |P.probe b i j-(y:ℝ)| < r := by
    obtain ⟨y,hy,hy'⟩ := hcover _ (P.probe_mem H (hC _ b.property) i j)
    exact ⟨⟨y,hy⟩,hy'⟩
  choose f hf using hex
  have h (b c : B) (he : f b = f c) (i j : Fin 3) :
      |P.probe b i j-P.probe c i j| ≤ 2*r := by
    have h₁ := hf b i j
    rw [he] at h₁
    have h₂ := hf c i j
    rw [←sub_sub_sub_cancel_right (P.probe b i j) (P.probe c i j) (f c i j : ℝ)]
    exact (abs_sub _ _).trans (by linarith)
  have hcnt := sign_bound f hs hgap fun b c he =>
    P.recover (hb _ b.property) (hb _ c.property) (h b c he)
  refine ⟨S,hS,hsep,?_⟩
  simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,←pow_mul] using hcnt

end Route.Flat
end
end

-- Source module FlatLinear
section

/-!
# First-order realization of signed conjugate sums

In dimension two the adjugate is linear. Taking an inverse therefore
preserves the first-order error exactly when the target is traceless.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

def distOne (x : RatGroup) := mag (mat x - 1)

def signal (x : RatGroup) := core (mat x)

theorem mag_adjugate (X : View) : mag X.adjugate = mag X := by
  simp [mag,Matrix.adjugate_fin_two,max_comm,max_left_comm]

theorem adj_sub (X Y : View) : (X-Y).adjugate = X.adjugate-Y.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring

theorem adj_zero_trace {X : View} (h : X.trace = 0) : X.adjugate = -X := by
  rw [Matrix.trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> linarith

theorem mag_det (X : View) : |X.det| ≤ 2*mag X^2 := by
  rw [Matrix.det_fin_two]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (entry_mag X 0 0) (entry_mag X 1 1)
    (abs_nonneg _) (mag_nonneg _)
  have h₂ := mul_le_mul (entry_mag X 0 1) (entry_mag X 1 0)
    (abs_nonneg _) (mag_nonneg _)
  linarith

theorem signal_error (x : RatGroup) :
    mag (mat x-1-signal x) ≤ distOne x^2 := by
  have ht : (mat x-1).det = 2-(mat x).trace := by
    have hd := mat_det x
    rw [Matrix.det_fin_two] at hd
    simp [Matrix.det_fin_two,Matrix.trace_fin_two]
    linarith
  have he : mat x-1-signal x = (-((mat x-1).det/2)) • (1 : View) := by
    rw [ht,signal,core,show -((2-(mat x).trace)/2) = (mat x).trace/2-1 by ring,
      sub_smul,one_smul]
    abel
  rw [he,mag_smul,mag_one,mul_one,abs_neg,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2),distOne]
  linarith [mag_det (mat x-1)]

theorem dist_nonneg (x : RatGroup) : 0 ≤ distOne x := mag_nonneg _

theorem dist_inv (x : RatGroup) : distOne x⁻¹ = distOne x := by
  rw [distOne,distOne,←mag_adjugate (mat x-1),adj_sub,mat_inv,Matrix.adjugate_one]

theorem signal_lower {x : RatGroup} (h : 2*distOne x ≤ 1) :
    distOne x ≤ 2*mag (signal x) := by
  have he := mag_add (mat x-1-signal x) (signal x)
  rw [sub_add_cancel] at he
  change distOne x ≤ _ at he
  nlinarith [signal_error x,mul_le_mul_of_nonneg_right h (dist_nonneg x)]

theorem dist_mul (x y : RatGroup) :
    distOne (x*y) ≤ distOne x + distOne y + 2*distOne x*distOne y := by
  rw [distOne,mat_mul,show mat x*mat y-1 =
    (mat x-1)+(mat y-1)+(mat x-1)*(mat y-1) by noncomm_ring]
  exact (mag_sum3 _ _ _).trans (add_le_add le_rfl (mag_mul _ _))

structure Approx (t C : ℝ) (x : RatGroup) (X : View) : Prop where
  near : distOne x ≤ C*t
  error : mag (mat x - 1 - X) ≤ C*t^2

variable {t C E M : ℝ} {X Y : View} {x y g : RatGroup}

theorem Approx.weaken (h : Approx t C x X) (ht : 0 ≤ t) (hc : C ≤ E) :
    Approx t E x X :=
  ⟨h.near.trans (mul_le_mul_of_nonneg_right hc ht),
    h.error.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

theorem Approx.base (x : RatGroup) : Approx (distOne x) 1 x (signal x) :=
  ⟨by rw [one_mul],by rw [one_mul]; exact signal_error x⟩

theorem Approx.zero (ht : 0 ≤ t) : Approx t 1 1 0 := by
  exact ⟨by simpa [distOne,mat_one,mag_zero] using ht,
    by simpa [mat_one,mag_zero] using sq_nonneg t⟩

theorem Approx.inv (h : Approx t C x X) (ht : X.trace = 0) : Approx t C x⁻¹ (-X) := by
  refine ⟨by rw [dist_inv]; exact h.near,?_⟩
  have he := h.error
  rwa [←mag_adjugate,adj_sub,adj_sub,Matrix.adjugate_one,adj_zero_trace ht,
    ←mat_inv] at he

theorem Approx.conjugate (h : Approx t C x X) (hg : mag (mat g) ≤ M) :
    Approx t (4*M^2*C) (g*x*g⁻¹) (act g X) := by
  have he : mat (g*x*g⁻¹)-1 = act g (mat x-1) := by
    rw [act_sub,act_unit,act,mat_mul,mat_mul]
  have hm (Y : View) (u : ℝ) (hu : mag Y ≤ C*u) : mag (act g Y) ≤ 4*M^2*C*u := by
    exact (mag_act _ _).trans (by
      linarith [mul_le_mul (pow_le_pow_left₀ (mag_nonneg _) hg 2) hu (mag_nonneg _)
        (sq_nonneg _)])
  refine ⟨?_,?_⟩
  · rw [distOne,he]
    exact hm _ _ h.near
  · rw [he,←act_sub]
    exact hm _ _ h.error

theorem Approx.product (hx : Approx t C x X) (hy : Approx t C y Y)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1) : Approx t (2*C+2*C^2) (x*y) (X+Y) := by
  have hterm := mul_le_mul hx.near hy.near (dist_nonneg y) ((dist_nonneg x).trans hx.near)
  constructor
  · have ht' : (C*t)^2 ≤ C^2*t := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith : t^2 ≤ t) (sq_nonneg _)
    linarith [dist_mul x y,hx.near,hy.near]
  · rw [mat_mul,show mat x*mat y-1-(X+Y) =
      (mat x-1-X)+(mat y-1-Y)+(mat x-1)*(mat y-1) by noncomm_ring]
    apply le_trans (mag_sum3 _ _ _)
    have hmul : mag ((mat x-1)*(mat y-1)) ≤ 2*distOne x*distOne y := mag_mul _ _
    linarith [hx.error,hy.error]

end Route.Flat
end
end

-- Source module FlatCells
section

/-!
# Finite entry cells and one initial small quotient
-/

noncomputable section
namespace Route.Flat

open Finset

abbrev Address := (Fin 2 × Fin 2) → ℤ

def cell (r : ℝ) (X : View) : Address := fun ij => ⌊X ij.1 ij.2/r⌋

def label (r : ℝ) (x : RatGroup) : Address := cell r (mat x)

def cellBound (k : ℝ) : ℕ := (2*⌈k⌉₊+1)^4

variable {X Y : View} {r s M k : ℝ} {x y : RatGroup} {B : Finset RatGroup}
  {K : Set RatGroup}

theorem same_cell (hr : 0 < r) (h : cell r X = cell r Y) : mag (X-Y) < r := by
  have he (i j : Fin 2) : |X i j-Y i j| < r := by
    have heq : ⌊X i j/r⌋ = ⌊Y i j/r⌋ := congrFun h (i,j)
    have h₁ := Int.floor_le (X i j/r)
    have h₂ := Int.lt_floor_add_one (X i j/r)
    rw [heq] at h₁ h₂
    have h₃ := Int.floor_le (Y i j/r)
    have h₄ := Int.lt_floor_add_one (Y i j/r)
    have hh : |X i j/r - Y i j/r| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    rw [←sub_div,abs_div,abs_of_pos hr,div_lt_iff₀ hr,one_mul] at hh
    exact hh
  exact max_lt (max_lt (he 0 0) (he 0 1)) (max_lt (he 1 0) (he 1 1))

theorem cell_lower {a b : ℝ} (hr : 0 < r) (h : a-b ≤ k*r) :
    ⌊a/r⌋ ≤ ⌊b/r⌋ + (⌈k⌉₊:ℤ) := by
  have hh := (div_le_iff₀ hr).mpr h
  rw [sub_div] at hh
  have hn : (⌊a/r⌋:ℝ) < (⌊b/r⌋:ℝ) + (⌈k⌉₊:ℝ)+1 := by
    linarith [Int.floor_le (a/r),Int.lt_floor_add_one (b/r),Nat.le_ceil k]
  have hn' : ⌊a/r⌋ < ⌊b/r⌋+(⌈k⌉₊:ℤ)+1 := by exact_mod_cast hn
  omega

def nearby (k : ℝ) (a : Address) : Finset Address :=
  Fintype.piFinset fun i => Icc (a i-(⌈k⌉₊:ℤ)) (a i+(⌈k⌉₊:ℤ))

theorem nearby_card (k : ℝ) (a : Address) : (nearby k a).card = cellBound k := by
  unfold nearby cellBound
  rw [Fintype.card_piFinset]
  have h (i : Fin 2 × Fin 2) :
      (Icc (a i-(⌈k⌉₊:ℤ)) (a i+(⌈k⌉₊:ℤ))).card = 2*⌈k⌉₊+1 := by
    rw [Int.card_Icc]
    omega
  simp only [h,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin]

theorem near_cell (hr : 0 < r) (h : mag (X-Y) ≤ k*r) :
    cell r X ∈ nearby k (cell r Y) := by
  apply Fintype.mem_piFinset.mpr
  intro ij
  obtain ⟨lo,hi⟩ := abs_le.mp (mag_le.mp h ij.1 ij.2)
  have h₁ : X ij.1 ij.2 - Y ij.1 ij.2 ≤ k*r := hi
  have h₂ : Y ij.1 ij.2 - X ij.1 ij.2 ≤ k*r := by
    change -(k*r) ≤ X ij.1 ij.2-Y ij.1 ij.2 at lo
    linarith
  apply mem_Icc.mpr
  exact ⟨sub_le_iff_le_add.mpr (cell_lower hr h₂),cell_lower hr h₁⟩

theorem cells_bound (hr : 0 < r) (h : ∀ x ∈ B, mag (mat x-Y) ≤ k*r) :
    (B.image (label r)).card ≤ cellBound k := by
  rw [←nearby_card k (cell r Y)]
  apply card_le_card
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact near_cell hr (h x hx)

theorem GroupSep.near_card (hs : GroupSep B r) (hr : 0 < r)
    (h : ∀ x ∈ B, mag (mat x-Y) ≤ k*r) : B.card ≤ cellBound k := by
  have hi : Set.InjOn (label r) B := by
    intro x hx y hy he
    by_contra hne
    exact (same_cell hr he).not_ge (hs x hx y hy hne)
  exact (card_image_iff.mpr hi).symm.le.trans (cells_bound hr h)

theorem quotient_upper (hx : mag (mat x) ≤ M) (hy : mag (mat y - mat x) ≤ r) :
    distOne (x⁻¹*y) ≤ 2*M*r := by
  rw [distOne,show mat (x⁻¹*y)-1 = mat x⁻¹ * (mat y - mat x) by
    rw [mul_sub,←mat_mul,←mat_mul,inv_mul_cancel,mat_one]]
  apply le_trans (mag_mul _ _)
  rw [mag_inv]
  linarith [mul_le_mul hx hy (mag_nonneg _) ((mag_nonneg _).trans hx)]

theorem quotient_lower (hx : mag (mat x) ≤ M) (y : RatGroup) :
    mag (mat y - mat x) ≤ 2*M*distOne (x⁻¹*y) := by
  rw [distOne,show mat y-mat x = mat x*(mat (x⁻¹*y)-1) by
    rw [mul_sub,←mat_mul,mul_inv_cancel_left,mul_one]]
  exact (mag_mul _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by norm_num)) (mag_nonneg _))

theorem initial_small (hr : 0 < r) (hm : M ≤ k*r)
    (hb : ∀ x ∈ B, mag (mat x) ≤ M) (hs : GroupSep B s)
    (hK : ∀ x ∈ B, ∀ y ∈ B, x⁻¹*y ∈ K) (hc : cellBound k < B.card) :
    ∃ y ∈ K, s ≤ 2*M*distOne y ∧ distOne y ≤ 2*M*r := by
  have hn : ¬ GroupSep B r := by
    intro h
    apply hc.not_ge
    exact h.near_card (Y:=0) hr fun x hx => by rw [sub_zero]; exact (hb _ hx).trans hm
  unfold GroupSep at hn
  push Not at hn
  obtain ⟨y,hy,x,hx,hne,hlt⟩ := hn
  exact ⟨x⁻¹*y,hK _ hx _ hy,(hs _ hy _ hx hne).trans (quotient_lower (hb _ hx) y),
    quotient_upper (hb _ hx) hlt.le⟩

end Route.Flat
end
end
