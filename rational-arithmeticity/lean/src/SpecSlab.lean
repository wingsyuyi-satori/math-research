module

public import FlatDouble

@[expose] public section

-- Source module PlaceSlabFrame
section

/-!
# Normalizing a bilinear slab by rational changes of basis

The selected row and column both have a maximal entry. Divide by
that signed entry and extend the normalized pair to a unimodular
matrix whose entries have absolute value at most one. No singular
value decomposition or choice of an irrational direction is needed.
-/

noncomputable section
namespace Route.Flat.Slab

open Arch

variable {a b : ℚ} {U V X : Mat} {M : ℝ}

theorem complete_row (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hp : a = 1 ∨ b = 1) :
    ∃ P : Mat, height P ≤ 1 ∧ P.val 0 0 = a ∧ P.val 0 1 = b := by
  rcases hp with rfl|rfl
  · exact ⟨⟨!![(1:ℚ),b;0,1],by simp [Matrix.det_fin_two]⟩,by simp [height,hb],rfl,rfl⟩
  exact ⟨⟨!![a,(1:ℚ);-1,0],by simp [Matrix.det_fin_two]⟩,by simp [height,ha],rfl,rfl⟩

theorem normalize_row (f : Idx → ℚ) {s : ℚ} (hs : s ≠ 0)
    (hm : ∀ j, |f j| ≤ |s|) (hp : ∃ j, f j = s) :
    ∃ P : Mat, height P ≤ 1 ∧ ∀ j, f j = s*P.val 0 j := by
  have hd (j : Idx) : |f j/s| ≤ 1 := by
    rw [abs_div,div_le_one (abs_pos.mpr hs)]
    exact hm j
  have he : f 0/s = 1 ∨ f 1/s = 1 := by
    obtain ⟨j,hj⟩ := hp
    fin_cases j
    · exact Or.inl ((div_eq_one_iff_eq hs).mpr hj)
    exact Or.inr ((div_eq_one_iff_eq hs).mpr hj)
  obtain ⟨P,hP,h₁,h₂⟩ := complete_row (hd 0) (hd 1) he
  refine ⟨P,hP,fun j => ?_⟩
  fin_cases j
  · change f 0 = s*P.val 0 0
    rw [h₁,mul_div_cancel₀ _ hs]
  change f 1 = s*P.val 0 1
  rw [h₂,mul_div_cancel₀ _ hs]

theorem mag_unit (hU : height U ≤ 1) : mag (mat U) ≤ 1 := by
  apply mag_le.mpr
  intro i j
  rw [mat_entry]
  exact_mod_cast height_le.mp hU i j

theorem left_frame (U : Mat) : ∃ P : Mat, mag (mat P) ≤ 1 ∧
    ∀ j, U.val (row U) j = U.val (row U) (col U)*P.val 0 j := by
  obtain ⟨P,hP,h⟩ := normalize_row (U.val (row U)) (pivot_ne U)
    (fun j => (entry_le U _ j).trans_eq (pivot U).symm) ⟨col U,rfl⟩
  exact ⟨P,mag_unit hP,h⟩

theorem right_frame (V : Mat) : ∃ Q : Mat, mag (mat Q) ≤ 1 ∧
    ∀ i, V.val i (col V) = V.val (row V) (col V)*Q.val i 0 := by
  obtain ⟨P,hP,h⟩ := normalize_row (fun i => V.val i (col V)) (pivot_ne V)
    (fun i => (entry_le V i _).trans_eq (pivot V).symm) ⟨row V,rfl⟩
  let Q : Mat := ⟨P.val.transpose,by rw [Matrix.det_transpose,P.property]⟩
  exact ⟨Q,mag_unit (height_le.mpr (fun i j => height_le.mp hP j i)),h⟩

theorem frame_entry {P Q : Mat}
    (hP : ∀ j, U.val (row U) j = U.val (row U) (col U)*P.val 0 j)
    (hQ : ∀ i, V.val i (col V) = V.val (row V) (col V)*Q.val i 0) (X : Mat) :
    |(P*X*Q).val 0 0| * height U * height V ≤ height (U*X*V) := by
  have hh : (U*X*V).val (row U) (col V) =
      (P*X*Q).val 0 0 * U.val (row U) (col U) * V.val (row V) (col V) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    rw [hP 0,hP 1,hQ 0,hQ 1]
    ring
  have he := entry_le (U*X*V) (row U) (col V)
  rwa [hh,abs_mul,abs_mul,pivot,pivot] at he

theorem frame (U V : Mat) :
    ∃ P Q : Mat, mag (mat P) ≤ 1 ∧ mag (mat Q) ≤ 1 ∧ ∀ X : Mat,
      |mat (P*X*Q) 0 0| * (height U:ℝ) * (height V:ℝ) ≤ (height (U*X*V):ℝ) := by
  obtain ⟨P,hP,h₁⟩ := left_frame U
  obtain ⟨Q,hQ,h₂⟩ := right_frame V
  refine ⟨P,Q,hP,hQ,fun X => ?_⟩
  rw [mat_entry]
  exact_mod_cast frame_entry h₁ h₂ X

end Route.Flat.Slab
end
end

-- Source module PlaceSlab
section

noncomputable section

/-!
# A three-entry coordinate chart in a narrow slab

For a determinant-one matrix with small upper left entry, the lower
left entry is bounded away from zero. The determinant then controls
the missing upper right entry with an explicit Lipschitz bound.
-/

namespace Route.Flat.Slab

variable {M r w a b c d a' b' c' d' : ℝ} {X Y : View} {P Q x y : RatGroup}

theorem det_lower (hw : 8*M*w ≤ 1)
    (ha : |a| ≤ w) (hb : |b| ≤ 4*M) (hd : |d| ≤ 4*M) (hdet : a*d-b*c = 1) :
    1 ≤ 8*M*|c| := by
  have h₁ : |a*d| ≤ w*(4*M) := by
    rw [abs_mul]
    exact mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₂ : |b*c| ≤ 4*M*|c| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h := (abs_sub (a*d) (b*c)).trans (add_le_add h₁ h₂)
  rw [hdet,abs_one] at h
  linarith only [hw,h]

theorem det_gap (hM : 1 ≤ M) (hr : 0 < r) (hc : 1 ≤ 8*M*|c|)
    (hd : |d| ≤ 4*M) (ha' : |a'| ≤ 4*M) (hb' : |b'| ≤ 4*M)
    (hdet : a*d-b*c = 1) (hdet' : a'*d'-b'*c' = 1)
    (h₁ : |a-a'| ≤ r) (h₂ : |c-c'| ≤ r) (h₃ : |d-d'| ≤ r) :
    |b-b'| ≤ 96*M^2*r := by
  have hm := zero_le_one.trans hM
  have hh : |c| * |b-b'| ≤ 12*M*r := by
    rw [←abs_mul,show c*(b-b') = (a-a')*d + a'*(d-d') - b'*(c-c') by
      linarith only [hdet,hdet']]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_mul]
    linarith only [mul_le_mul h₁ hd (abs_nonneg _) hr.le,
      mul_le_mul ha' h₃ (abs_nonneg _) (by positivity),
      mul_le_mul hb' h₂ (abs_nonneg _) (by positivity)]
  calc
    _ ≤ 8*M*|c| * |b-b'| := le_mul_of_one_le_left (abs_nonneg _) hc
    _ ≤ 8*M*(12*M*r) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

def slots (r : ℝ) (X : View) : ℤ × ℤ × ℤ :=
  (⌊X 0 0/r⌋,⌊X 1 0/r⌋,⌊X 1 1/r⌋)

theorem floor_close (hr : 0 < r) (he : ⌊a/r⌋ = ⌊b/r⌋) : |a-b| ≤ r := by
  have h₁ := Int.floor_le (a/r)
  have h₂ := Int.lt_floor_add_one (a/r)
  rw [he] at h₁ h₂
  have h₃ := Int.floor_le (b/r)
  have h₄ := Int.lt_floor_add_one (b/r)
  have hh : |a/r-b/r| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  rw [←sub_div,abs_div,abs_of_pos hr,div_lt_iff₀ hr,one_mul] at hh
  exact hh.le

theorem slot_gap (hM : 1 ≤ M) (hr : 0 < r) (hw : 8*M*w ≤ 1)
    (hX : mag X ≤ 4*M) (hY : mag Y ≤ 4*M)
    (hd : X.det = 1) (he : Y.det = 1) (ha : |X 0 0| ≤ w)
    (h : slots r X = slots r Y) : mag (X-Y) ≤ 96*M^2*r := by
  obtain ⟨h₁,h₂,h₃⟩ := (show ⌊X 0 0/r⌋ = ⌊Y 0 0/r⌋ ∧
      ⌊X 1 0/r⌋ = ⌊Y 1 0/r⌋ ∧ ⌊X 1 1/r⌋ = ⌊Y 1 1/r⌋ by
    simpa only [slots,Prod.mk.injEq] using h)
  rw [Matrix.det_fin_two] at hd he
  have hc := det_lower hw ha (mag_le.mp hX 0 1) (mag_le.mp hX 1 1) hd
  have h₄ : r ≤ 96*M^2*r := le_mul_of_one_le_left hr.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM))
  exact max_le (max_le ((floor_close hr h₁).trans h₄)
    (det_gap hM hr hc (mag_le.mp hX 1 1) (mag_le.mp hY 0 0) (mag_le.mp hY 0 1) hd he
      (floor_close hr h₁) (floor_close hr h₂) (floor_close hr h₃)))
    (max_le ((floor_close hr h₂).trans h₄) ((floor_close hr h₃).trans h₄))

theorem shifted_mag (hP : mag (mat P) ≤ 1) (hQ : mag (mat Q) ≤ 1) (hx : mag (mat x) ≤ M) :
    mag (mat (P*x*Q)) ≤ 4*M :=
  (mag_product (mag_product hP hx) hQ).trans (le_of_eq (by ring))

theorem shifted_gap (hM : 1 ≤ M) (hr : 0 < r) (hw : 8*M*w ≤ 1)
    (hP : mag (mat P) ≤ 1) (hQ : mag (mat Q) ≤ 1)
    (hx : mag (mat x) ≤ M) (hy : mag (mat y) ≤ M)
    (ha : |mat (P*x*Q) 0 0| ≤ w)
    (he : slots r (mat (P*x*Q)) = slots r (mat (P*y*Q))) :
    mag (mat x-mat y) ≤ 384*M^2*r := by
  have h := slot_gap hM hr hw (shifted_mag hP hQ hx) (shifted_mag hP hQ hy)
    (mat_det _) (mat_det _) ha he
  exact (left_solve hP (right_solve hQ h)).trans (le_of_eq (by ring))

end Route.Flat.Slab

/-!
# Counting cells in a normalized slab

The three integer labels lie in intervals of lengths bounded by
5w/r, 20M/r and 20M/r. The omitted entry is controlled by the chart,
so each triple meets only a bounded number of the original addresses.
-/

namespace Route.Flat.Slab

open Finset
open scoped Classical

variable {α : Type*} {M w r Q x : ℝ} {P R : RatGroup}

def spanCells (s : ℝ) := Icc (-(⌈s⌉₊:ℤ)) (⌈s⌉₊:ℤ)

theorem slot_mem (hr : 0 < r) (hx : |x| ≤ w) : ⌊x/r⌋ ∈ spanCells (w/r) := by
  have hb : |x/r| ≤ (⌈w/r⌉₊:ℝ) := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_div_of_nonneg_right hx hr.le).trans (Nat.le_ceil _)
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  apply mem_Icc.mpr
  exact ⟨Int.le_floor.mpr (by exact_mod_cast hl),by exact_mod_cast (Int.floor_le _).trans hu⟩

theorem span_exact (s : ℝ) : (spanCells s).card = 2*⌈s⌉₊+1 := by
  rw [spanCells,Int.card_Icc]
  omega

theorem span_count {s : ℝ} (hs : 1 ≤ s) : size (spanCells s) ≤ 5*s := by
  rw [size,span_exact]
  push_cast
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hs)]

theorem cells_count (hM : 1 ≤ M) :
    (cellBound (384*M^2):ℝ) ≤ (1920*M^2)^4 := by
  have h : 1 ≤ 384*M^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM)
  have ht := span_count h
  rw [size,span_exact] at ht
  rw [cellBound,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (ht.trans_eq (by ring)) _

def triples (r M w : ℝ) :=
  spanCells (w/r) ×ˢ (spanCells (4*M/r) ×ˢ spanCells (4*M/r))

theorem triples_mem {X : View} (hr : 0 < r) (hX : mag X ≤ 4*M) (ha : |X 0 0| ≤ w) :
    slots r X ∈ triples r M w :=
  mem_product.mpr ⟨slot_mem hr ha,mem_product.mpr
    ⟨slot_mem hr (mag_le.mp hX 1 0),slot_mem hr (mag_le.mp hX 1 1)⟩⟩

theorem triples_count (hM : 1 ≤ M) (hr : 0 < r) (hr₁ : r ≤ 1) (hw : r ≤ w) :
    size (triples r M w) ≤ (5*(w/r))*(5*(4*M/r))^2 := by
  have h₁ := span_count ((one_le_div hr).mpr hw)
  have h₂ := span_count ((one_le_div hr).mpr (show r ≤ 4*M by linarith))
  rw [triples,size_prod,size_prod,←pow_two]
  exact mul_le_mul h₁ (pow_le_pow_left₀ (size_nonneg _) h₂ _) (sq_nonneg _)
    ((size_nonneg _).trans h₁)

theorem in_fiber {β : Type*} {E : Finset α} {g : α → β} {i : β} {t : α} :
    t ∈ fiber E g i ↔ t ∈ E ∧ g t = i := mem_filter

theorem cell_mass (E : Finset α) (f : α → RatGroup) (hM : 1 ≤ M) (hr : 0 < r)
    (hQ : 0 ≤ Q) (hm : ∀ x ∈ E, mag (mat (f x)) ≤ M)
    (hq : ∀ i : Address, weightAt E (address r f) i ≤ Q)
    (hP : mag (mat P) ≤ 1) (hR : mag (mat R) ≤ 1)
    (hw : 8*M*w ≤ 1) (ha : ∀ x ∈ E, |mat (P*f x*R) 0 0| ≤ w) (i : ℤ × ℤ × ℤ) :
    weightAt E (fun x => slots r (mat (P*f x*R))) i ≤ (1920*M^2)^4*Q := by
  let B := fiber E (fun x => slots r (mat (P*f x*R))) i
  have hs : B ⊆ E := fun _ h => (in_fiber.mp h).1
  have hh : size (B.image (address r f)) ≤ (cellBound (384*M^2):ℝ) := by
    apply Nat.cast_le.mpr
    apply image_diameter f hr
    intro x hx y hy
    exact shifted_gap hM hr hw hP hR (hm _ (hs hx)) (hm _ (hs hy)) (ha x (hs hx))
      ((in_fiber.mp hx).2.trans (in_fiber.mp hy).2.symm)
  have ht : ∀ x ∈ B, address r f x ∈ B.image (address r f) :=
    fun _ h => mem_image_of_mem _ h
  refine (fiber_bound ht (A:=Q) ?_).trans
    (mul_le_mul_of_nonneg_right (hh.trans (cells_count hM)) hQ)
  exact fun x _ => (weight_mono hs (address r f) _).trans (hq _)

theorem chart_count (E : Finset α) (f : α → RatGroup)
    (hM : 1 ≤ M) (hr : 0 < r) (hr₁ : r ≤ 1) (hQ : 0 ≤ Q)
    (hm : ∀ x ∈ E, mag (mat (f x)) ≤ M)
    (hq : ∀ i : Address, weightAt E (address r f) i ≤ Q)
    (hP : mag (mat P) ≤ 1) (hR : mag (mat R) ≤ 1) (hw : r ≤ w)
    (hn : 8*M*w ≤ 1) (ha : ∀ x ∈ E, |mat (P*f x*R) 0 0| ≤ w) :
    size E ≤ (5*(w/r))*(5*(4*M/r))^2 * ((1920*M^2)^4*Q) := by
  have ht : ∀ x ∈ E, slots r (mat (P*f x*R)) ∈ triples r M w :=
    fun x hx => triples_mem hr (shifted_mag hP hR (hm _ hx)) (ha _ hx)
  exact (fiber_bound ht (fun i _ => cell_mass E f hM hr hQ hm hq hP hR hn ha i)).trans
    (mul_le_mul_of_nonneg_right (triples_count hM hr hr₁ hw) (by positivity))

end Route.Flat.Slab

/-!
# From a uniform cell bound to a bilinear slab estimate

Wide slabs are covered by the total mass. Narrow ones are normalized
by two bounded determinant-one changes of basis and counted in three
coordinates. The threshold r is only required to be below the tested
width after normalization.
-/

namespace Route.Flat

open Finset
open scoped Classical

namespace Slab

variable {α : Type*} {M Q r w : ℝ}

theorem chart_budget (hM : 1 ≤ M) (hr : 0 < r) (hQ : 0 ≤ Q) (hw : 0 ≤ w) :
    (5*(w/r))*(5*(4*M/r))^2 * ((1920*M^2)^4*Q) ≤ Q*w*(100*M)^100/r^3 := by
  have h₁ : (2000:ℝ)*1920^4*M^10 ≤ (100*M)^10 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h₂ : (100*M)^10 ≤ (100*M)^100 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ = Q*w*(2000*1920^4*M^10)/r^3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)) (by positivity)

theorem wide_budget (hM : 1 ≤ M) (hr : 0 < r) (hQ : 0 ≤ Q)
    (hw : 0 ≤ w) (ht : 1 ≤ 8*M*w) :
    Q*(r⁻¹)^3 ≤ Q*w*(100*M)^100/r^3 := by
  have h₁ : 8*M ≤ (100*M)^100 := by
    refine (show 8*M ≤ 100*M by linarith).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 100*M)
      (by decide : 1 ≤ 100)
  have h₂ := ht.trans (mul_le_mul_of_nonneg_right h₁ hw)
  rw [inv_pow,←div_eq_mul_inv,mul_assoc Q w]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right hQ (by rwa [mul_comm])

theorem normalized (E : Finset α) (f : α → RatGroup)
    (hM : 1 ≤ M) (hr : 0 < r) (hr₁ : r ≤ 1) (hQ : 0 ≤ Q)
    (hm : ∀ x ∈ E, mag (mat (f x)) ≤ M)
    (hq : ∀ i : Address, weightAt E (address r f) i ≤ Q)
    (hs : size E ≤ Q*(r⁻¹)^3)
    {P R : RatGroup} (hP : mag (mat P) ≤ 1) (hR : mag (mat R) ≤ 1) (hw : r ≤ w)
    (ha : ∀ x ∈ E, |mat (P*f x*R) 0 0| ≤ w) :
    size E ≤ Q*w*(100*M)^100/r^3 := by
  rcases le_total 1 (8*M*w) with ht|ht
  · exact hs.trans (wide_budget hM hr hQ (hr.le.trans hw) ht)
  exact (chart_count E f hM hr hr₁ hQ hm hq hP hR hw ht ha).trans
    (chart_budget hM hr hQ (hr.le.trans hw))

end Slab

theorem slab {α : Type*} (F : Finset α) (f : α → Arch.Mat) {M r Q : ℝ}
    (hM : 1 ≤ M) (hr : 0 < r) (hr₁ : r ≤ 1) (hQ : 0 ≤ Q)
    (hm : ∀ x ∈ F, mag (mat (f x)) ≤ M)
    (hw : ∀ q : Address, weightAt F (address r f) q ≤ Q)
    (hs : size F ≤ Q*(r⁻¹)^3) (U V : Arch.Mat) (W : ℚ)
    (_hW : 0 < W) (huv : r*(Arch.height U:ℝ)*(Arch.height V:ℝ) ≤ W) :
    size (F.filter fun x => Arch.height (U*f x*V) ≤ W) *
        (Arch.height U:ℝ) * (Arch.height V:ℝ) ≤ Q*(W:ℝ)*(100*M)^100/r^3 := by
  let E := F.filter fun x => Arch.height (U*f x*V) ≤ W
  let a : ℝ := Arch.height U
  let b : ℝ := Arch.height V
  have ha : 0 < a := by unfold a; exact_mod_cast Arch.height_pos U
  have hb : 0 < b := by unfold b; exact_mod_cast Arch.height_pos V
  have hab := mul_pos ha hb
  let w := (W:ℝ)/(a*b)
  have h₁ : r ≤ w := (le_div_iff₀ hab).mpr (by rw [←mul_assoc];exact huv)
  have h₂ : E ⊆ F := filter_subset _ _
  obtain ⟨P,R,hP,hR,h⟩ := Slab.frame U V
  have h₃ : ∀ x ∈ E, |mat (P*f x*R) 0 0| ≤ w := by
    intro x hx
    apply (le_div_iff₀ hab).mpr
    rw [←mul_assoc]
    exact (h (f x)).trans (by exact_mod_cast (mem_filter.mp hx).2)
  have h₄ := Slab.normalized E f hM hr hr₁ hQ (fun x hx => hm x (h₂ hx))
    (fun i => (weight_mono h₂ _ _).trans (hw i)) ((size_mono h₂).trans hs) hP hR h₁ h₃
  change size E*a*b ≤ _
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₄ hab.le).trans ?_
  unfold w
  exact le_of_eq (by field_simp)

end Route.Flat
end
end

-- Source module SpecSlabCost
section

/-! The loss in passing from block energy to a slab at full length.
The same bound applies to all word lengths in the upper half of the
range. -/

noncomputable section
namespace Route.Flat

open Finset Filter
open Place (words symmetric)

variable {A : Finset RatGroup} {p d l m L : ℕ} {M r X Y Z : ℝ}

def slabFactor (M : ℝ) (L : ℕ) : ℝ := 2*(20*M^2)^4*4^L

theorem slabFactor_one (hM : 1 ≤ M) (L : ℕ) : 1 ≤ slabFactor M L :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM))))
    (one_le_pow₀ (by norm_num))

theorem slab_cells (hM : 1 ≤ M) : (cellBound (4*M^2):ℝ) ≤ (20*M^2)^4 := by
  have ht := Slab.span_count
    (show 1 ≤ 4*M^2 from one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM))
  rw [size,Slab.span_exact] at ht
  rw [cellBound,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (ht.trans_eq (by ring)) _

theorem slab_factor_bound (hX : 1 ≤ X) (hM : X ≤ M) (hm : m ≤ L) :
    2*(cellBound (4*X^2):ℝ)*4^m ≤ slabFactor M L := by
  have hX' := zero_le_one.trans hX
  unfold slabFactor
  refine mul_le_mul (mul_le_mul_of_nonneg_left ((slab_cells hX).trans ?_) (by norm_num))
    (pow_le_pow_right₀ (by norm_num) hm) (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX' hM _) (by norm_num)) _

theorem slab_factor_tiny {S : Scale} {f : ℕ → ℝ} {l : ℕ → ℕ}
    (hf : Tiny S f) (hl : Tiny S (fun i => (4:ℝ)^(l i))) :
    Tiny S (fun i => slabFactor (f i) (l i)*(100*f i)^100) := by
  have h₂ := S.tiny (by norm_num : (0:ℝ) ≤ 2)
  have h₂₀ := S.tiny (by norm_num : (0:ℝ) ≤ 20)
  have h₁₀₀ := S.tiny (by norm_num : (0:ℝ) ≤ 100)
  exact ((h₂.weight ((h₂₀.weight (hf.fixed_pow 2)).fixed_pow 4)).weight hl).weight
    ((h₁₀₀.weight hf).fixed_pow 100)

theorem symmetric_volume (a : Place.Alphabet p d A) (m : ℕ) :
    ((symmetric A).card:ℝ)^(2*m) = 4^m*(A.card:ℝ)^(16*m) := by
  rw [a.sym_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,←pow_mul,
    show 8*(2*m)=16*m by omega,pow_mul (2:ℝ) 2 m]
  norm_num

theorem slab_cell_budget (a : Place.Alphabet p d A) (hA : 9 ≤ A.card)
    (hX : 1 ≤ X) (hM : X ≤ M) (hY : 0 ≤ Y)
    (he : fraction (symmetric A) m r ≤ Y) (hl : 16*m ≤ l) (hl' : l ≤ L) :
    (A.card:ℝ)^(l-16*m) * (2*(cellBound (4*X^2):ℝ)*wordEnergy (symmetric A) m r) ≤
      (A.card:ℝ)^l * Y * slabFactor M L := by
  have hp : 0 < (symmetric A).card := by
    rw [a.sym_card]
    have : 0 < A.card := by omega
    positivity
  have he' := (div_le_iff₀ (by positivity :
    0 < ((symmetric A).card:ℝ)^(2*m))).mp he
  rw [symmetric_volume a] at he'
  calc
    _ ≤ (A.card:ℝ)^(l-16*m) * (2*(cellBound (4*X^2):ℝ)*(Y*(4^m*(A.card:ℝ)^(16*m)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' (by positivity)) (by positivity)
    _ = ((A.card:ℝ)^(l-16*m)*(A.card:ℝ)^(16*m)) * Y *
        (2*(cellBound (4*X^2):ℝ)*4^m) := by ring
    _ ≤ _ := by
      rw [←pow_add,Nat.sub_add_cancel hl]
      exact mul_le_mul_of_nonneg_left (slab_factor_bound hX hM (by omega)) (by positivity)

theorem slab_full_budget (F : Finset (List RatGroup)) (hM : 1 ≤ M)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hY : r^3 ≤ Y)
    (hZ : Y*(slabFactor M L*(100*M)^100) ≤ Z*r^3)
    (hm : ∀ w ∈ F, mag (mat w.prod) ≤ M)
    (hc : ∀ q : Address, weightAt F (address r List.prod) q ≤
      size F * Y * slabFactor M L)
    (U V : Arch.Mat) (W : ℚ) (hW : 0 < W)
    (hw : r*(Arch.height U:ℝ)*(Arch.height V:ℝ) ≤ W) :
    size (F.filter fun w => Arch.height (U*w.prod*V) ≤ W) *
      (Arch.height U:ℝ) * (Arch.height V:ℝ) ≤ size F * (W:ℝ) * Z := by
  have hp := size_nonneg F
  have hf := slabFactor_one hM L
  have hy : 0 ≤ Y := (pow_nonneg hr.le 3).trans hY
  have hq : 0 ≤ size F * Y * slabFactor M L := by positivity
  have hh : size F ≤ size F * Y * slabFactor M L * (r⁻¹)^3 := by
    rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hY hp).trans
      (le_mul_of_one_le_right (by positivity) hf)
  refine (slab F List.prod hM hr hr₁ hq hm hc hh U V W hW hw).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = (size F * (W:ℝ))*(Y*(slabFactor M L*(100*M)^100)) := by ring
    _ ≤ (size F * (W:ℝ))*(Z*r^3) := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = _ := by ring

end Route.Flat
end
end

-- Source module FlatTransfer
section

/-!
# From block energy to a bound for every cell at the original length
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Classical Pointwise
open Route.Place (words symmetric words_add append_inj card_words mem_words_letters)

variable {A : Finset RatGroup} {p n m l : ℕ} {r M : ℝ}

theorem positive_chunk {w : List RatGroup} (h : w ∈ words A (8*m)) :
    ∃ y ∈ words (symmetric A) m, y.prod = w.prod := by
  obtain ⟨hl,hw⟩ := mem_words_letters.mp h
  have he := hw.prod_mem
  rw [hl,pow_mul] at he
  obtain ⟨y,hy,hm,hp⟩ := Place.pow_letters he
  exact ⟨y,mem_words_letters.mpr ⟨hm,fun _ hx => mem_union.mpr (.inl (hy _ hx))⟩,hp⟩

theorem in_source_fiber {α β : Type*} {F : Finset α} {f : α → β} {x : α} {y : β} :
    x ∈ fiber F f y ↔ x ∈ F ∧ f x = y := mem_filter

theorem signed_majorant (a : Place.Alphabet p n A) (r : ℝ) (m : ℕ) :
    wordEnergy A (8*m) r ≤ wordEnergy (symmetric A) m r := by
  choose! y hy he using fun w (hw : w ∈ words A (8*m)) => positive_chunk hw
  have hi : Set.InjOn y (words A (8*m)) := by
    intro v hv w hw heq
    exact a.injective (mem_words_letters.mp hv).2 (mem_words_letters.mp hw).2
      (congrArg (Place.vertex p) ((he _ hv).symm.trans ((congrArg List.prod heq).trans (he _ hw))))
  have hs : (words A (8*m)).image y ⊆ words (symmetric A) m := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact hy _ hv
  refine le_trans (le_of_eq ?_) (energy_mono hs (address r List.prod))
  rw [energy_image_injective hi]
  unfold wordEnergy energy
  apply sum_congr rfl
  intro w hw
  unfold massAt weightAt
  apply congrArg size
  ext v
  rw [in_source_fiber,in_source_fiber]
  apply and_congr_right
  intro hv
  simp only [address,he _ hw,he _ hv]

theorem shifted_cap {α : Type*} {F : Finset α} {f : α → RatGroup}
    (hr : 0 < r) (hm : ∀ x ∈ F, mag (mat (f x)) ≤ M)
    {z : RatGroup} (hz : mag (mat z) ≤ M) (q : Address) :
    weightAt (F ×ˢ F) (fun w => label r (f w.1*f w.2*z)) q ≤
      2*(cellBound (4*M^2):ℝ)*energy F (address r f) := by
  apply Place.Clip.output_cap
  · intro x hx i
    have hL : ((F.filter (fun y => label r (f x * f y * z) = i)).image
        (fun y => label r (f y))).card ≤ cellBound (4*M^2) := by
      apply image_diameter f hr
      intro b hb c hc
      have h : label r (f x * f b * z) = label r (f x * f c * z) :=
        (mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm
      exact (left_solve (hm _ hx) (right_solve hz (same_cell hr h).le)).trans
        (by ring_nf; exact le_rfl)
    exact filtered_image_bound F (address r f) (fun y => label r (f x*f y*z) = i) hL
  intro y hy i
  have hR : ((F.filter (fun x => label r (f x * f y * z) = i)).image
      (fun x => label r (f x))).card ≤ cellBound (4*M^2) := by
    apply image_diameter f hr
    intro b hb c hc
    have he : label r (f b * f y * z) = label r (f c * f y * z) :=
      (mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm
    rw [mul_assoc,mul_assoc] at he
    exact (right_solve (mag_product (hm _ hy) hz) (same_cell hr he).le).trans
      (by ring_nf; exact le_rfl)
  exact filtered_image_bound F (address r f) (fun x => label r (f x*f y*z) = i) hR

theorem weight_pair_add (A : Finset RatGroup) (j k : ℕ) (r : ℝ) (q : Address) :
    weightAt (words A (j+j+k)) (address r List.prod) q =
    ∑ z ∈ words A k, weightAt (words A j ×ˢ words A j)
      (fun w => label r (w.1.prod * w.2.prod * z.prod)) q := by
  have hsum {α : Type} (F : Finset α) (f : α → Address) :
      weightAt F f q = ∑ w ∈ F, if f w = q then (1:ℝ) else 0 := by
    rw [weightAt,size,fiber,sum_boole]
    congr
  rw [hsum,Place.sum_words_add,sum_comm]
  apply sum_congr rfl
  intro z _
  rw [hsum,sum_product,Place.sum_words_add]
  simp only [address,List.prod_append]

theorem cell_bound_of_energy (a : Place.Alphabet p n A) (hM : 1 ≤ M)
    (hm : ∀ x ∈ A, mag (mat x) ≤ M) (hr : 0 < r) (hl : 16*m ≤ l)
    (q : Address) :
    weightAt (words A l) (address r List.prod) q ≤
    (A.card:ℝ)^(l-16*m) * (2*(cellBound (4*((2*M)^l)^2):ℝ)*wordEnergy (symmetric A) m r) := by
  let k := l-16*m
  have hh : ∀ i ≤ l, ∀ w ∈ words A i, mag (mat w.prod) ≤ (2*M)^l :=
    fun _ hi _ hw => (word_mag hM hm hw).trans (pow_le_pow_right₀ (by linarith) hi)
  conv_lhs => rw [show l = 8*m+8*m+k by dsimp [k]; omega,weight_pair_add]
  have hx := hh (8*m) (by omega)
  apply le_trans (sum_le_sum (fun z hz =>
    (shifted_cap hr hx (hh k (by dsimp [k]; omega) z hz) q).trans
      (mul_le_mul_of_nonneg_left (signed_majorant a r m) (by positivity))))
  rw [sum_const,nsmul_eq_mul,card_words,Nat.cast_pow]
  

end Route.Flat
end
end

-- Source module SpecSlab
section

/-!
# Failure of slab distribution forces large symmetric energy

Use one length from the admissible interval for each counterexample.
For every candidate signed block length m, two chunks of 8m positive
letters fit inside every allowed test word. The remaining letters are
counted with multiplicity in the uniform cell estimate.
-/

noncomputable section
namespace Route.Flat

open Filter Arch
open Place (words symmetric)

variable {ε : ℝ} {K : ℚ} {T i m : ℕ}

theorem slab_width_scale (S : Scale) (i : ℕ) {U V : Mat} {W : ℚ}
    (hw : height U * height V ≤ W * 2^(6*S.n i)) :
    S.E (-6) i * (height U:ℝ) * (height V:ℝ) ≤ W := by
  have hw' : (height U:ℝ)*(height V:ℝ) ≤ (W:ℝ)*2^(6*S.n i) := by exact_mod_cast hw
  have ht : (2:ℝ)^(6*S.n i) = S.E 6 i := by simpa only [Nat.cast_ofNat] using (S.e_nat 6 i).symm
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hw' (S.e_pos _ _).le).trans_eq ?_
  rw [mul_left_comm,ht,S.e_mul,neg_add_cancel,S.e_zero,mul_one]

theorem slab_rate_budget (S : Scale) (i : ℕ) {Y : ℝ} (he : 0 < ε) (hY : Y ≤ S.E (ε/2) i) :
    (S.E (-6) i)^3 ≤ S.E (-18+ε/2) i ∧
    S.E (-18+ε/2) i * Y ≤ S.E ε i * (S.E (-6) i)^3 := by
  have hr : (S.E (-6) i)^3 = S.E (-18) i := by rw [S.e_pow];norm_num
  rw [hr]
  refine ⟨S.e_le (by linarith) _,(mul_le_mul_of_nonneg_left hY (S.e_pos _ _).le).trans_eq ?_⟩
  rw [S.e_mul,S.e_mul,show (-18+ε/2)+(ε/2) = ε+(-18) by ring]

theorem slab_from_cells (C : ∀ i, Failure ε K T i) (he : 0 < ε) (hk : 1 ≤ K)
    (hm : m ≤ 2^(i+1)*(C i).base)
    (hb : slabFactor ((2*(K:ℝ))^(C i).length) (C i).length *
      (100*(2*(K:ℝ))^(C i).length)^100 ≤ (sequence C).E (ε/2) i)
    (hf : fraction (symmetric (C i).A) m ((sequence C).E (-6) i) ≤
      (sequence C).E (-18+ε/2) i) : Growth.Slab (C i).A ε (C i).n (C i).length := by
  let S := sequence C
  let L := (C i).length
  let M := (2*(K:ℝ))^L
  let r := S.E (-6) i
  let Y := S.E (-18+ε/2) i
  have hr : 0 < r := S.e_pos _ _
  have hr₁ : r ≤ 1 := (S.e_le (by norm_num : (-6:ℝ) ≤ 0) i).trans_eq (S.e_zero _)
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h₂ : (1:ℝ) ≤ 2*K := by linarith
  have hM : 1 ≤ M := one_le_pow₀ h₂
  obtain ⟨hY,hZ⟩ := slab_rate_budget S i he hb
  obtain ⟨p,d,a⟩ := (C i).alphabet
  intro l hl hl' U V W hW hw
  have hml : 16*m ≤ l := by unfold Failure.length at hl';omega
  have hX : (2*(K:ℝ))^l ≤ M := pow_le_pow_right₀ h₂ hl
  have hw' : ∀ w ∈ words (C i).A l, mag (mat w.prod) ≤ M :=
    fun _ h => (word_mag hK (C i).mag h).trans hX
  have hc (q : Address) :
      weightAt (words (C i).A l) (address r List.prod) q ≤
        size (words (C i).A l) * Y * slabFactor M L := by
    rw [size_words]
    refine (cell_bound_of_energy a hK (C i).mag hr hml q).trans ?_
    exact slab_cell_budget a (C i).card (one_le_pow₀ h₂) hX (S.e_pos _ _).le hf hml hl
  have h := slab_full_budget (words (C i).A l) hM hr hr₁ hY hZ hw' hc
    U V W hW (slab_width_scale S i hw)
  rw [size_words] at h
  exact h

theorem large_energy (C : ∀ i, Failure ε K T i) (he : 0 < ε) (hk : 1 ≤ K) :
    ∀ᶠ i in atTop, ∀ m ≤ 2^(i+1)*(C i).base,
      (sequence C).E (-18+ε/2) i < fraction (symmetric (C i).A) m ((sequence C).E (-6) i) := by
  have hp : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hm := short_power (S:=sequence C) (m:=fun i => (C i).length)
    (fun i => (C i).short) (by linarith : 0 ≤ 2*(K:ℝ))
  have hl := short_power (S:=sequence C) (m:=fun i => (C i).length)
    (fun i => (C i).short) (by norm_num : (0:ℝ) ≤ 4)
  filter_upwards [(slab_factor_tiny hm hl).bound (ε/2) (by positivity)] with i hi
  intro j hj
  by_contra! hf
  exact (C i).fail _ (C i).scale.1 (C i).scale.2 (slab_from_cells C he hk hj hi hf)

end Route.Flat
end
end
