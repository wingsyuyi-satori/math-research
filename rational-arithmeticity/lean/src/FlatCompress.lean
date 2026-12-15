module

public import FlatDouble
public import Mathlib.Algebra.Group.Pointwise.Set.Finite

@[expose] public section

-- Source module FlatLayer
section

/-!
# One complete layer, from the word mass to group packing

All hypotheses of Scales refer to real or integer inequalities. There
is no input concerning dimension, density, or existence of matrices
near a desired target.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

structure Scales (W : Walk) where
  i : ℕ
  j : ℕ
  m : ℕ
  z : ℝ
  r : ℝ
  k : ℝ
  s : ℝ
  q : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  index : i ≤ W.length
  escape : 1 < (W.A.card:ℝ)^(2*i)*W.q
  cells : W.H ≤ k*r
  small : W.Enough s ((cellBound k:ℝ)+1)
  rpos : 0 < r
  seed : 2*(2*W.H*r) ≤ 1
  decrease : 256*W.L^2*(2*W.H*r) ≤ 1
  stop : 2*q ≤ 1
  qpos : 0 ≤ q
  budget : (256*W.L^2*(2*W.H*r))^j*(2*W.H*r) ≤ q
  retain : (2*W.H)*(64*lieCost (W.R i)*t) ≤ q*s
  exponent : 2 ≤ m
  base : 16 ≤ z
  box : (48*(W.R i)^2*(W.M j)^2)^(2^(depth m) : ℕ) ≤ z
  grids : ∀ l : ℕ, 0 < l → l ≤ supply m → ∃ a : ℝ,
    2*(distortion (W.M j) (W.R i)*(2*((z^l)⁻¹)^(levels m))) < a ∧
    W.Enough a (2*((z^l)^(stride m))^9)
  upos : 0 < u
  margin : factor (W.R i) (depth m) *
    (u+2*errorCost (W.M j) (branch (depth m))*q^2) < scalarScale m z*(t/2)
  bound : errorCost (W.M j) (branch (depth m))*q ≤ v

theorem Walk.layer (W : Walk) (T : Scales W) :
    Cluster W.B (2*blockLength T.m T.j) T.u T.v (blockSize T.m T.z) := by
  obtain ⟨D,hD,hA,⟨P⟩,hM⟩ := W.frame T.index T.escape
  obtain ⟨y,hy,hlo,hhi⟩ := W.small T.rpos T.cells T.small
  have h₁ : 2*distOne y ≤ 1 := by linarith [T.seed]
  have hh : 256*W.L^2*distOne y ≤ 256*W.L^2*(2*W.H*T.r) :=
    mul_le_mul_of_nonneg_left hhi (by positivity)
  have h₂ := hh.trans T.decrease
  have hp : 0 ≤ 256*W.L^2*distOne y := mul_nonneg (by positivity) (dist_nonneg _)
  have h₃ : (256*W.L^2*distOne y)^T.j*distOne y ≤ T.q :=
    (mul_le_mul (pow_le_pow_left₀ hp hh _) hhi (dist_nonneg _)
      (pow_nonneg (hp.trans hh) _)).trans T.budget
  have h₄ : 64*lieCost (W.R T.i)*T.t ≤ T.q*distOne y := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*W.H by linarith [W.hpos])
    exact T.retain.trans (by linarith [mul_le_mul_of_nonneg_left hlo T.qpos])
  have hfinite : (W.B^2).Finite := by
    rw [pow_two]
    exact W.finite.mul W.finite
  obtain ⟨E,hE,hs,hh',hc⟩ := P.cluster hA (W.symm.power 2) hfinite hD hM
    hy h₁ h₂ T.stop h₃ h₄ T.exponent T.base (W.M_ge _) (W.power_mag _) T.box
    (W.source T.grids) T.upos T.margin T.bound
  rw [←pow_mul] at hE
  exact ⟨E,hE,hs,hh',hc⟩

/-- Purely numerical scale concatenation. The first parameter is the
resulting word length. The three real parameters are the separation,
radius and cardinal lower bound. -/
inductive Layers (W : Walk) : ℕ → ℝ → ℝ → ℝ → Prop
  | single (T : Scales W) :
      Layers W (2*blockLength T.m T.j) T.u T.v (blockSize T.m T.z)
  | join {m n r t L s v M u w}
      (a : Layers W m r t L) (b : Layers W n s v M)
      (ht : t ≤ 1) (hu : u+8*v ≤ r) (hs : 4*u ≤ s) (hu₀ : 0 < u)
      (hw : t+v+2*t*v ≤ w) (hM : 0 ≤ M) : Layers W (m+n) u w (L*M)
  | weaken {m n r t L s v M}
      (a : Layers W m r t L) (hm : m ≤ n) (hs : s ≤ r) (ht : t ≤ v) (hM : M ≤ L) :
      Layers W n s v M

theorem Layers.cluster {W : Walk} {n : ℕ} {r t L : ℝ} (h : Layers W n r t L) :
    Cluster W.B n r t L := by
  induction h with
  | single T => exact W.layer T
  | join _ _ ht hu hs hu₀ hw hM ih ik => exact ih.join ik ht hu hs hu₀ hw hM
  | weaken _ hm hs ht hM ih => exact ih.weaken W.symm hm hs ht hM

theorem Layers.count {W : Walk} {n : ℕ} {r t L : ℝ} (h : Layers W n r t L)
    (hr : 0 < r) {F : Finset RatGroup} (hf : W.B^n ⊆ F) :
    L ≤ ((F.image (label r)).card:ℝ) := by
  obtain ⟨E,hE,hs,_,hn⟩ := h.cluster
  have hi : Set.InjOn (label r) E := by
    intro x hx y hy he
    by_contra hne
    exact (same_cell hr he).not_ge (hs x hx y hy hne)
  refine hn.trans (Nat.cast_le.mpr ?_)
  rw [←card_image_iff.mpr hi]
  exact card_le_card (image_mono (label r) (fun {_} hh => hf (hE hh)))

end Route.Flat
end
end

-- Source module FlatPairing
section

/-!
# Popular right differences from many equal left quotient cells
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Classical

variable {α β : Type*} {F : Finset α} {f : α → β} {x : α} {z : β}

theorem fiber_def : x ∈ fiber F f z ↔ x ∈ F ∧ f x = z := mem_filter

theorem relation_size (F : Finset α) (R : α → α → Prop) :
    size ((F ×ˢ F).filter fun p => R p.1 p.2) =
      ∑ a ∈ F, size (F.filter (R a)) := by
  unfold size
  simp only [←sum_boole, sum_product]

theorem energy_relation (F : Finset α) (f : α → β) :
    energy F f = size ((F ×ˢ F).filter fun p => f p.2 = f p.1) := by
  rw [relation_size F (fun x y => f y = f x)]
  rfl

def flipPairs (p : (α × α) × (α × α)) :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

theorem flip_mem (p : (α × α) × (α × α)) :
    flipPairs p ∈ (F ×ˢ F) ×ˢ (F ×ˢ F) ↔ p ∈ (F ×ˢ F) ×ˢ (F ×ˢ F) := by
  simp only [flipPairs,mem_product]
  tauto

def matching (A : Finset α) (q : α × α → β) (p : α × α) :=
  (A ×ˢ A).filter fun z => q (p.2,z.2) = q (p.1,z.1)

theorem matching_iff {A : Finset α} {q : α × α → β} {p z : α × α} :
    z ∈ matching A q p ↔ z ∈ A ×ˢ A ∧ q (p.2,z.2) = q (p.1,z.1) := mem_filter

theorem matching_count (A : Finset α) (q : α × α → β) :
    energy (A ×ˢ A) q = ∑ p ∈ A ×ˢ A, size (matching A q p) := by
  let F := A ×ˢ A
  let R := fun p z : α × α => q (p.2,z.2) = q (p.1,z.1)
  have he : ((F ×ˢ F).filter fun p => q p.2 = q p.1).card =
      ((F ×ˢ F).filter fun p => R p.1 p.2).card := by
    apply card_nbij' flipPairs flipPairs
    · intro p hp
      exact mem_filter.mpr ⟨(flip_mem _).mpr (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    · intro p hp
      exact mem_filter.mpr ⟨(flip_mem _).mpr (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  rw [energy_relation]
  exact (congrArg (Nat.cast : ℕ → ℝ) he).trans (relation_size F R)

def popular (A : Finset α) (q : α × α → β) (w : ℝ) :=
  (A ×ˢ A).filter (fun p => w ≤ size (matching A q p))

theorem popular_sum (A : Finset α) (q : α × α → β) {w L : ℝ} (hw : 0 ≤ w)
    (h : ∀ p ∈ A ×ˢ A, size (matching A q p) ≤ L) :
    energy (A ×ˢ A) q ≤ size A^2*w + size (popular A q w)*L := by
  let F := A ×ˢ A
  have he : ∑ p ∈ F, size (matching A q p) ≤
      ∑ p ∈ F, (w + if w ≤ size (matching A q p) then L else 0) := by
    apply sum_le_sum
    intro p hp
    split_ifs with ht
    · linarith [h p hp]
    · linarith
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  rw [matching_count,pow_two,←size_prod]
  exact he

theorem popular_lower (A : Finset α) (q : α × α → β)
    {w L P Z : ℝ} (hZ : size ((A ×ˢ A).image q) ≤ Z)
    (hp : 0 < Z) (hL : 0 < L) (hw : 0 ≤ w)
    (h : ∀ p ∈ A ×ˢ A, size (matching A q p) ≤ L)
    (hn : Z*(size A^2*w + P*L) ≤ size A^4) :
    P ≤ size (popular A q w) := by
  have h₁ : size A^4 ≤ Z*energy (A ×ˢ A) q := by
    have h₂ := energy_lower (A ×ˢ A) q
    have he : 0 ≤ energy (A ×ˢ A) q := by rw [energy_relation]; exact size_nonneg _
    rw [size_prod,←pow_two,←pow_mul] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right hZ he)
  have h₃ := le_of_mul_le_mul_left (hn.trans h₁) hp
  exact le_of_mul_le_mul_right
    (le_of_add_le_add_left (h₃.trans (popular_sum A q hw h))) hL

end Route.Flat
end
end

-- Source module FlatNear
section

/-!
# Many near representations of each popular right difference
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Classical

def repRadius (M : ℝ) := 4*M^2+4*M

def repLoss (M : ℝ) := cellBound (4*M*repRadius M)

def quotientLabel (r : ℝ) (p : RatGroup × RatGroup) := label r (quotient p)

def CloseRep (M r : ℝ) (g a b : RatGroup) : Prop :=
  mag (mat g-mat (a⁻¹*b)) ≤ repRadius M*r

def reps (A : Finset RatGroup) (M r : ℝ) (g : RatGroup) :=
  (A ×ˢ A).filter (fun p => CloseRep M r g p.1 p.2)

variable {M r w : ℝ} {g x y a b c e : RatGroup} {A : Finset RatGroup}

theorem repRadius_nonneg (hM : 0 ≤ M) : 0 ≤ repRadius M := by
  unfold repRadius
  positivity

theorem CloseRep.inv (h : CloseRep M r g a b) : CloseRep M r g⁻¹ b a := by
  unfold CloseRep
  rw [show b⁻¹*a = (a⁻¹*b)⁻¹ by rw [mul_inv_rev,inv_inv],inv_gap]
  exact h

theorem reps_inverse (A : Finset RatGroup) (M r : ℝ) (g : RatGroup) :
    size (reps A M r g) ≤ size (reps A M r g⁻¹) := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.swap
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,he.inv⟩
  exact Prod.swap_injective.injOn

theorem reps_one (A : Finset RatGroup) (hM : 0 ≤ M) (hr : 0 < r) :
    size A ≤ size (reps A M r 1) := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun a => (a,a))
  · intro a ha
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,ha⟩,?_⟩
    change CloseRep M r 1 a a
    rw [CloseRep,inv_mul_cancel,sub_self,mag_zero]
    exact mul_nonneg (repRadius_nonneg hM) hr.le
  exact fun _ _ _ _ he => congrArg Prod.fst he

theorem quotient_switch (hc : mag (mat c) ≤ M) (hb : mag (mat b) ≤ M)
    (h : mag (mat (a*b⁻¹)-mat (c*e⁻¹)) ≤ r) :
    mag (mat (c⁻¹*a)-mat (e⁻¹*b)) ≤ 4*M^2*r := by
  have he : mat (c⁻¹*a)-mat (e⁻¹*b) =
      mat c⁻¹*(mat (a*b⁻¹)-mat (c*e⁻¹))*mat b := by
    rw [mul_sub,sub_mul,←mat_mul,←mat_mul,←mat_mul,←mat_mul]
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  rw [he]
  have h₁ : mag (mat c⁻¹*(mat (a*b⁻¹)-mat (c*e⁻¹))) ≤ 2*M*r := by
    apply le_trans (mag_mul _ _)
    rw [mag_inv]
    linarith [mul_le_mul hc h (mag_nonneg _) ((mag_nonneg _).trans hc)]
  apply le_trans (mag_mul _ _)
  linarith [mul_le_mul h₁ hb (mag_nonneg _) ((mag_nonneg _).trans h₁)]

theorem matched_bound (hr : 0 < r) (hm : ∀ a ∈ A, mag (mat a) ≤ M)
    (hc : c ∈ A) (hy : mag (mat y) ≤ M)
    (hx' : label r x = label r c) (hy' : label r y = label r a) :
    matching A (quotientLabel r) (c,a) ⊆ reps A M r (x⁻¹*y) := by
  rintro ⟨e,b⟩ hp
  obtain ⟨hp,he⟩ := matching_iff.mp hp
  obtain ⟨_,hb⟩ := mem_product.mp hp
  have heq : label r (a*b⁻¹) = label r (c*e⁻¹) := he
  have h₁ := quotient_switch (hm _ hc) (hm _ hb) (same_cell hr heq).le
  have h₂ := gap_product (show mag (mat c⁻¹) ≤ M by rw [mag_inv]; exact hm c hc) hy
    (show mag (mat c⁻¹-mat x⁻¹) ≤ r by rw [inv_gap]; exact (same_cell hr hx'.symm).le)
    (show mag (mat a-mat y) ≤ r from (same_cell hr hy'.symm).le)
  refine mem_filter.mpr ⟨hp,?_⟩
  change mag (mat (x⁻¹*y)-mat (e⁻¹*b)) ≤ repRadius M*r
  rw [show mat (x⁻¹*y)-mat (e⁻¹*b) =
    (mat (c⁻¹*a)-mat (e⁻¹*b))-(mat (c⁻¹*a)-mat (x⁻¹*y)) by abel]
  apply le_trans (mag_sub _ _)
  unfold repRadius
  linarith

theorem rep_choices (hr : 0 < r) (hinj : Set.InjOn (label r) A)
    (ha : mag (mat a) ≤ M) (g : RatGroup) :
    (A.filter (CloseRep M r g a)).card ≤ repLoss M := by
  apply card_diameter id hr (hinj.mono (filter_subset _ _))
  intro b hb c hc
  have hb' := (mem_filter.mp hb).2
  have hc' := (mem_filter.mp hc).2
  unfold CloseRep at hb' hc'
  have h : mag (mat (a⁻¹*b)-mat (a⁻¹*c)) ≤ 2*(repRadius M*r) := by
    rw [show mat (a⁻¹*b)-mat (a⁻¹*c) =
      (mat g-mat (a⁻¹*c))-(mat g-mat (a⁻¹*b)) by abel]
    exact (mag_sub _ _).trans (by linarith)
  exact (left_solve (show mag (mat a⁻¹) ≤ M by rw [mag_inv]; exact ha) h).trans (by ring_nf; exact le_rfl)

theorem rep_bound (hr : 0 < r) (hinj : Set.InjOn (label r) A)
    (hm : ∀ a ∈ A, mag (mat a) ≤ M) (g : RatGroup) :
    size (reps A M r g) ≤ size A*(repLoss M:ℝ) := by
  have he : size (reps A M r g) = ∑ a ∈ A, size (A.filter (CloseRep M r g a)) := by
    convert relation_size A (CloseRep M r g) using 1
    unfold reps
    congr
  rw [he]
  exact (sum_le_sum (fun a ha => (Nat.cast_le.mpr (rep_choices hr hinj (hm _ ha) g) :
    size (A.filter (CloseRep M r g a)) ≤ (repLoss M:ℝ)))).trans
    (by rw [sum_const,nsmul_eq_mul,size])

theorem match_bound (hr : 0 < r) (hinj : Set.InjOn (label r) A)
    (hm : ∀ a ∈ A, mag (mat a) ≤ M) (p : RatGroup × RatGroup) (hp : p ∈ A ×ˢ A) :
    size (matching A (quotientLabel r) p) ≤ size A*(repLoss M:ℝ) := by
  obtain ⟨hc,ha⟩ := mem_product.mp hp
  exact (size_mono (matched_bound hr hm hc (hm _ ha) rfl rfl)).trans (rep_bound hr hinj hm _)

end Route.Flat
end
end

-- Source module FlatCompress
section

/-!
# Compression of one extra factor by two cell labels

The input position u is held fixed for each output. A representation
g ≈ a⁻¹b replaces u g x⁻¹ by (u a⁻¹)(b x⁻¹). This turns the word
bound into a recurrence with two labels at every step.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise Classical

def spread (W M : ℝ) := 8*W*M*repRadius M + 4*(2*W*M+2*M^2)

def stepLoss (W M : ℝ) := cellBound (spread W M) + cellBound (2*W) + repLoss M

variable {W M r w : ℝ} {u g x a b u' g' x' a' b' : RatGroup}
  {A B U : Finset RatGroup}

theorem replace_gap (hu : mag (mat u) ≤ W) (hx : mag (mat x) ≤ M)
    (he : CloseRep M r g a b) :
    mag (mat (u*g*x⁻¹)-mat ((u*a⁻¹)*(b*x⁻¹))) ≤ 4*W*M*repRadius M*r := by
  have h : mag (mat u*(mat g-mat (a⁻¹*b))) ≤ 2*W*(repRadius M*r) := by
    apply le_trans (mag_mul _ _)
    unfold CloseRep at he
    linarith [mul_le_mul hu he (mag_nonneg _) ((mag_nonneg _).trans hu)]
  rw [show mat (u*g*x⁻¹)-mat ((u*a⁻¹)*(b*x⁻¹)) =
    mat u*(mat g-mat (a⁻¹*b))*mat x⁻¹ by simp only [mat_mul,mul_sub,sub_mul,mul_assoc]]
  apply le_trans (mag_mul _ _)
  rw [mag_inv]
  linarith [mul_le_mul h hx (mag_nonneg _) ((mag_nonneg _).trans h)]

theorem replacement_labels (hr : 0 < r)
    (hu : mag (mat u) ≤ W) (hu' : mag (mat u') ≤ W)
    (hx : mag (mat x) ≤ M) (hx' : mag (mat x') ≤ M)
    (ha : mag (mat a) ≤ M) (hb' : mag (mat b') ≤ M)
    (he : CloseRep M r g a b) (he' : CloseRep M r g' a' b')
    (hi : label r (u*a⁻¹) = label r (u'*a'⁻¹))
    (hj : label r (b*x⁻¹) = label r (b'*x'⁻¹)) :
    mag (mat (u*g*x⁻¹)-mat (u'*g'*x'⁻¹)) ≤ spread W M*r := by
  let M' := 2*W*M+2*M^2
  have hp := (mag_nonneg _).trans hu
  have hm := (mag_nonneg _).trans hx
  have hl : mag (mat (u*a⁻¹)) ≤ M' :=
    (mag_product hu (show mag (mat a⁻¹) ≤ M by rw [mag_inv]; exact ha)).trans
      (le_add_of_nonneg_right (by positivity))
  have hR : mag (mat (b'*x'⁻¹)) ≤ M' :=
    (mag_product hb' (show mag (mat x'⁻¹) ≤ M by rw [mag_inv]; exact hx')).trans
      (by dsimp [M']; linarith [mul_nonneg hp hm])
  have hmid := gap_product hl hR (same_cell hr hi).le (same_cell hr hj).le
  have hfin := replace_gap hu' hx' he'
  have hinit := replace_gap hu hx he
  let Y := mat ((u*a⁻¹)*(b*x⁻¹))
  let Z := mat ((u'*a'⁻¹)*(b'*x'⁻¹))
  rw [show mat (u*g*x⁻¹)-mat (u'*g'*x'⁻¹) =
    (mat (u*g*x⁻¹)-Y)+(Y-Z)-(mat (u'*g'*x'⁻¹)-Z) by abel]
  apply le_trans (mag_sub _ _)
  apply le_trans (add_le_add (mag_add _ _) le_rfl)
  change mag (mat (u*g*x⁻¹)-Y) ≤ _ at hinit
  change mag (Y-Z) ≤ _ at hmid
  change mag (mat (u'*g'*x'⁻¹)-Z) ≤ _ at hfin
  unfold spread
  dsimp only [M'] at hmid
  linarith

def rightCells (r : ℝ) (U A : Finset RatGroup) :=
  (U ×ˢ A).image (fun z => label r (quotient z))

theorem rightCells_mem (r : ℝ) (hu : u ∈ U) (hx : x ∈ A) :
    label r (u*x⁻¹) ∈ rightCells r U A :=
  mem_image.mpr ⟨(u,x),mem_product.mpr ⟨hu,hx⟩,rfl⟩

theorem stage_rep (r : ℝ) {q : Address} (hq : q ∈ rightCells r (U*B) A) :
    ∃ u g x, (u ∈ U ∧ g ∈ B ∧ x ∈ A) ∧ label r (u*g*x⁻¹) = q := by
  obtain ⟨⟨h,x⟩,hh,rfl⟩ := mem_image.mp hq
  obtain ⟨hh,hx⟩ := mem_product.mp hh
  obtain ⟨u,hu,g,hg,rfl⟩ := Finset.mem_mul.mp hh
  exact ⟨u,g,x,⟨hu,hg,hx⟩,rfl⟩

theorem left_rep_count (hr : 0 < r) (hu : mag (mat u) ≤ W)
    (hi : Set.InjOn (label r) A) (i : Address) :
    (A.filter (fun a => label r (u*a⁻¹) = i)).card ≤ cellBound (2*W) := by
  apply card_diameter id hr (hi.mono (filter_subset _ _))
  intro a ha b hb
  change mag (mat a-mat b) ≤ 2*W*r
  rw [←inv_gap]
  exact left_solve hu (same_cell hr ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)).le

theorem filtered_pair_mem {α : Type*} {P : α → Prop} {d : DecidablePred P}
    {S : Finset α} {q : α} (h : q ∈ @Finset.filter α P d S) : q ∈ S ∧ P q := by
  let _ := d
  exact Finset.mem_filter.mp h

set_option maxHeartbeats 500000 in
theorem stage_compress (hr : 0 < r) (hi : Set.InjOn (label r) A)
    (hA : ∀ x ∈ A, mag (mat x) ≤ M) (hU : ∀ u ∈ U, mag (mat u) ≤ W)
    (hw : ∀ g ∈ B, w ≤ size (reps A M r g)) :
    size (rightCells r (U*B) A)*w ≤
      size (rightCells r U A)*size (quotLabels r A)*(stepLoss W M:ℝ)^3 := by
  let Q := rightCells r (U*B) A
  choose! u g x hm he using fun q (hq : q ∈ Q) => stage_rep r hq
  let R := fun q => CloseRep M r (g q)
  let l := fun q a => label r (u q*a⁻¹)
  let f := fun q b => label r (b*(x q)⁻¹)
  have hc : cellBound (spread W M) ≤ stepLoss W M :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hl : cellBound (2*W) ≤ stepLoss W M :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hg : repLoss M ≤ stepLoss W M := Nat.le_add_left _ _
  refine Place.pair_compression Q A (rightCells r U A) (quotLabels r A)
    R l f (stepLoss W M) w ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact hw _ (hm _ hq).2.1
  · intro q hq a ha b hb _
    exact ⟨rightCells_mem _ (hm _ hq).1 ha,rightCells_mem _ hb (hm _ hq).2.2⟩
  · intro i _ j _
    apply le_trans _ hc
    apply card_diameter (fun q => u q*g q*(x q)⁻¹) hr
    · intro a ha b hb hh
      exact (he _ (filtered_pair_mem ha).1).symm.trans (hh.trans (he _ (filtered_pair_mem hb).1))
    intro q hq q' hq'
    obtain ⟨hq,a,ha,b,hb,hr₁,hi₁,hj₁⟩ := filtered_pair_mem hq
    obtain ⟨hq',a',ha',b',hb',hr₂,hi₂,hj₂⟩ := filtered_pair_mem hq'
    exact replacement_labels hr (hU _ (hm _ hq).1) (hU _ (hm _ hq').1)
      (hA _ (hm _ hq).2.2) (hA _ (hm _ hq').2.2) (hA _ ha) (hA _ hb') hr₁ hr₂
      (hi₁.trans hi₂.symm) (hj₁.trans hj₂.symm)
  · intro q hq i _
    apply le_trans _ ((left_rep_count hr (hU _ (hm _ hq).1) hi i).trans hl)
    apply card_le_card
    intro a ha
    obtain ⟨ha,h₁,_⟩ := filtered_pair_mem ha
    exact mem_filter.mpr ⟨ha,h₁⟩
  · intro q hq a ha
    exact (rep_choices hr hi (hA _ ha) _).trans hg

end Route.Flat
end
end

-- Source module FlatPowerBound
section

/-!
# Uniform control of every fixed power of the popular set

Iterating the two-label bound avoids enumerating complete encodings of
long tuples. The bound is a recurrence on ordinary nonnegative reals.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise Classical

def stageSize (M w Z N : ℝ) : ℕ → ℝ
  | 0 => N
  | n+1 => stageSize M w Z N n * Z * (stepLoss ((4*M^2)^n) M:ℝ)^3 / w

def powerSize (M w Z N : ℝ) (n : ℕ) :=
  stageSize M w Z N n * (cellBound (2*M):ℝ)

variable {A B U : Finset RatGroup} {M r w Z N : ℝ} {x : RatGroup}

theorem first_stage (A : Finset RatGroup) (r : ℝ) :
    size (rightCells r 1 A) ≤ size A := by
  apply Nat.cast_le.mpr
  exact card_image_le.trans (by rw [card_product]; simp)

theorem right_stage (hr : 0 < r) (hx : x ∈ A) (hm : mag (mat x) ≤ M) :
    size (U.image (label r)) ≤ size (rightCells r U A)*(cellBound (2*M):ℝ) := by
  let Q := U.image (label r)
  have hh (q : Address) (hq : q ∈ Q) : ∃ y ∈ U, label r y = q := mem_image.mp hq
  choose! y hy he using hh
  let f := fun q => label r (y q*x⁻¹)
  apply fiber_bound (f:=f) (fun q hq => rightCells_mem _ (hy _ hq) hx)
  intro i _
  apply Nat.cast_le.mpr
  apply card_diameter y hr
  · intro p hp q hq h
    exact (he p (fiber_def.mp hp).1).symm.trans (h.trans (he q (fiber_def.mp hq).1))
  intro p hp q hq
  have h : label r (y p*x⁻¹) = label r (y q*x⁻¹) :=
    (fiber_def.mp hp).2.trans (fiber_def.mp hq).2.symm
  exact right_solve (show mag (mat x⁻¹) ≤ M by rw [mag_inv]; exact hm) (same_cell hr h).le

theorem stage_bound (hr : 0 < r) (hM : 1 ≤ M) (hi : Set.InjOn (label r) A)
    (hA : ∀ x ∈ A, mag (mat x) ≤ M) (hN : size A ≤ N)
    (hB : ∀ x ∈ B, mag (mat x) ≤ 2*M^2)
    (hw : ∀ g ∈ B, w ≤ size (reps A M r g)) (hp : 0 < w)
    (hZ : size (quotLabels r A) ≤ Z) (n : ℕ) :
    size (rightCells r (B^n) A) ≤ stageSize M w Z N n := by
  induction n with
  | zero =>
    rw [pow_zero,stageSize]
    exact (first_stage _ _).trans hN
  | succ n ih =>
    have hU : ∀ g ∈ B^n, mag (mat g) ≤ (4*M^2)^n := by
      intro g hg
      change g ∈ ((B^n:Finset RatGroup) : Set RatGroup) at hg
      rw [Finset.coe_pow] at hg
      have hu := mag_mat_pow (by nlinarith : 1 ≤ 2*M^2) (D:=(B : Set RatGroup)) hB hg
      rw [show 2*(2*M^2) = 4*M^2 by ring] at hu
      exact hu
    rw [pow_succ,stageSize,le_div_iff₀ hp]
    exact (stage_compress hr hi hA hU hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ih hZ (size_nonneg _) ((size_nonneg _).trans ih)) (by positivity))

theorem power_bound (hr : 0 < r) (hM : 1 ≤ M) (hi : Set.InjOn (label r) A)
    (hA : ∀ x ∈ A, mag (mat x) ≤ M) (hne : A.Nonempty) (hN : size A ≤ N)
    (hB : ∀ x ∈ B, mag (mat x) ≤ 2*M^2)
    (hw : ∀ g ∈ B, w ≤ size (reps A M r g)) (hp : 0 < w)
    (hZ : size (quotLabels r A) ≤ Z) (n : ℕ) :
    size ((B^n).image (label r)) ≤ powerSize M w Z N n := by
  obtain ⟨x,hx⟩ := hne
  exact (right_stage hr hx (hA _ hx)).trans (mul_le_mul_of_nonneg_right
    (stage_bound hr hM hi hA hN hB hw hp hZ n) (Nat.cast_nonneg _))

end Route.Flat
end
end
