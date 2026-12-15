module

public import FlatWalk
public import PlaceWalk

@[expose] public section

-- Source module FlatQuotient
section

/-!
# Four-edge recovery and a small quotient set
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Classical
open Route.Place (walks mem_walks walk_compression dense_walks)

def quotient (q : RatGroup × RatGroup) := q.1*q.2⁻¹

def quotLabels (r : ℝ) (A : Finset RatGroup) :=
  (A ×ˢ A).image (fun q => label r (quotient q))

def walkLoss (M : ℝ) := cellBound (2*M) + cellBound (32*(2*M^2)^3)

variable {r M w γ : ℝ} {a b c d x y a' b' c' d' : RatGroup}
  {A E : Finset RatGroup} {Y : Finset Address}

theorem quotient_near (hr : 0 < r)
    (ha : mag (mat a) ≤ M) (hb' : mag (mat b') ≤ M)
    (h₁ : label r a = label r a') (h₂ : label r b = label r b') :
    mag (mat (a*b⁻¹) - mat (a'*b'⁻¹)) ≤ 4*M*r := by
  have h₂' : mag (mat b⁻¹ - mat b'⁻¹) ≤ r := by rw [inv_gap]; exact (same_cell hr h₂).le
  exact (gap_product ha (by rwa [mag_inv]) (same_cell hr h₁).le h₂').trans
    (by ring_nf; exact le_rfl)

theorem four_gap (hr : 0 < r)
    (ha : mag (mat a) ≤ M) (hb : mag (mat b) ≤ M)
    (hc : mag (mat c) ≤ M) (_hd : mag (mat d) ≤ M)
    (_ha' : mag (mat a') ≤ M) (hb' : mag (mat b') ≤ M)
    (hc' : mag (mat c') ≤ M) (hd' : mag (mat d') ≤ M)
    (h₁ : label r a = label r a') (h₂ : label r b = label r b')
    (h₃ : label r c = label r c') (h₄ : label r d = label r d') :
    mag (mat ((a*b⁻¹)*(c*d⁻¹)) - mat ((a'*b'⁻¹)*(c'*d'⁻¹))) ≤ 32*M^3*r := by
  have hL := mag_product ha (show mag (mat b⁻¹) ≤ M by rwa [mag_inv])
  have hR := mag_product hc' (show mag (mat d'⁻¹) ≤ M by rwa [mag_inv])
  exact (gap_product hL hR (quotient_near hr ha hb' h₁ h₂)
    (quotient_near hr hc hd' h₃ h₄)).trans (by ring_nf; exact le_rfl)

theorem path_product (x y z u v : RatGroup) :
    ((x*u)*(z*u)⁻¹)*((z*v)*(y*v)⁻¹) = x*y⁻¹ := by
  rw [mul_inv_rev,mul_inv_rev,mul_assoc x,←mul_assoc u,mul_inv_cancel,one_mul,
    mul_assoc z,←mul_assoc v,mul_inv_cancel,one_mul,mul_assoc,inv_mul_cancel_left]

theorem walk_bound (hr : 0 < r) (hM : ∀ x ∈ E, mag (mat x) ≤ M)
    (R : RatGroup → RatGroup → Prop)
    (hl : ∀ x ∈ E, ∀ y ∈ E, R x y → productLabel r x y ∈ Y)
    (hA : A ⊆ E)
    (hw : ∀ x ∈ A, ∀ y ∈ A, w ≤ size (walks E R x y))
    (hi : Set.InjOn (label r) E) :
    size (quotLabels r A)*w ≤ size Y^4*(walkLoss M:ℝ)^4 := by
  let Q := quotLabels r A
  have he (q : Address) (hq : q ∈ Q) :
      ∃ x y, (x ∈ A ∧ y ∈ A) ∧ label r (x*y⁻¹) = q := by
    obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp hq
    exact ⟨x,y,mem_product.mp hp,he⟩
  choose! l t hlt hq using he
  have hE (q) (h : q ∈ Q) : l q ∈ E ∧ t q ∈ E :=
    ⟨hA (hlt q h).1,hA (hlt q h).2⟩
  have h₁ (x) (hx : x ∈ E) (b : Address) :
      (E.filter (fun y => productLabel r x y = b)).card ≤ walkLoss M := by
    have h := left_count E id hr (hM _ hx) b
    change ((E.filter (fun y => productLabel r x y = b)).image (label r)).card ≤ _ at h
    rw [card_image_iff.mpr (hi.mono (filter_subset _ _))] at h
    exact h.trans (Nat.le_add_right _ _)
  have h₂ (y) (hy : y ∈ E) (b : Address) :
      (E.filter (fun x => productLabel r x y = b)).card ≤ walkLoss M := by
    have h := right_count E id hr (hM _ hy) b
    change ((E.filter (fun x => productLabel r x y = b)).image (label r)).card ≤ _ at h
    rw [card_image_iff.mpr (hi.mono (filter_subset _ _))] at h
    exact h.trans (Nat.le_add_right _ _)
  refine walk_compression E R (productLabel r) Y Q l t _ w hE hl ?_ ?_ ?_
    (fun q h => hw _ (hlt q h).1 _ (hlt q h).2)
  · intro x hx b
    rw [filter_congr_decidable E (fun y => productLabel r x y = b)
      (fun _ => Classical.propDecidable _)]
    exact h₁ x hx b
  · intro y hy b
    rw [filter_congr_decidable E (fun x => productLabel r x y = b)
      (fun _ => Classical.propDecidable _)]
    exact h₂ y hy b
  intro a b c d
  apply le_trans _ (Nat.le_add_left (cellBound (32*(2*M^2)^3)) (cellBound (2*M)))
  apply card_diameter (fun q => l q*(t q)⁻¹) hr
  · intro i hix j hjx heq
    exact (hq i (mem_filter.mp hix).1).symm.trans (heq.trans (hq j (mem_filter.mp hjx).1))
  intro i hix j hjx
  obtain ⟨hix,z,u,v,hwalk,ha,hb,hc,hd⟩ := mem_filter.mp hix
  obtain ⟨hjx,z',u',v',hwalk',ha',hb',hc',hd'⟩ := mem_filter.mp hjx
  obtain ⟨hz,hu,hv⟩ := (mem_walks.mp hwalk).1
  obtain ⟨hz',hu',hv'⟩ := (mem_walks.mp hwalk').1
  obtain ⟨hi₁,hi₂⟩ := hE i hix
  obtain ⟨hj₁,hj₂⟩ := hE j hjx
  have hmul (x) (hx : x ∈ E) (y) (hy : y ∈ E) :
      mag (mat (x*y)) ≤ 2*M^2 :=
    (mag_product (hM _ hx) (hM _ hy)).trans (by ring_nf; exact le_rfl)
  rw [←path_product (l i) (t i) z u v,←path_product (l j) (t j) z' u' v']
  exact four_gap hr (hmul _ hi₁ _ hu) (hmul _ hz _ hu) (hmul _ hz _ hv) (hmul _ hi₂ _ hv)
    (hmul _ hj₁ _ hu') (hmul _ hz' _ hu') (hmul _ hz' _ hv') (hmul _ hj₂ _ hv')
    (ha.trans ha'.symm) (hb.trans hb'.symm) (hc.trans hc'.symm) (hd.trans hd'.symm)

end Route.Flat
end
end

-- Source module PlaceClipMass
section

/-!
# Output cells of a product sample

Partition an output fiber according to the larger of the two input
cell weights. This yields a uniform fiber bound directly from energy.
-/

noncomputable section

namespace Route.Place.Clip

open Finset Flat
open scoped Classical

variable {α β γ : Type*}

theorem size_join [DecidableEq α] (A B : Finset α) : size (A ∪ B) ≤ size A + size B := by
  unfold size
  exact_mod_cast card_union_le A B

theorem rows (F : Finset α) (P : α × α → Prop) [DecidablePred P] :
    size ((F ×ˢ F).filter P) = ∑ x ∈ F, size (F.filter fun y => P (x,y)) := by
  simp only [size,natCast_card_filter,sum_product]

theorem cols (F : Finset α) (P : α × α → Prop) [DecidablePred P] :
    size ((F ×ˢ F).filter P) = ∑ x ∈ F, size (F.filter fun y => P (y,x)) := by
  simp only [size,natCast_card_filter,sum_product]
  exact sum_comm

theorem light_size (F : Finset α) (f : α → β) (g : α → γ) {i : γ} {L a : ℝ}
    (hl : size ((F.filter fun y => g y = i).image f) ≤ L) (ha : 0 ≤ a)
    {T : Finset α} (hT : T ⊆ F) (ht : ∀ y ∈ T, g y = i ∧ massAt F f y ≤ a) :
    size T ≤ L*a := by
  have hi : T.image f ⊆ (F.filter fun y => g y = i).image f :=
    image_mono f (show T ⊆ F.filter fun y => g y = i from
      fun y hy => mem_filter.mpr ⟨hT hy,(ht y hy).1⟩)
  have hm (y) (hy : y ∈ T) : massAt T f y ≤ a :=
    (weight_mono hT f _).trans (ht y hy).2
  exact (image_bound T f hm).trans (mul_le_mul_of_nonneg_right ((size_mono hi).trans hl) ha)

theorem oriented (F : Finset α) (f : α → β) (g : α → α → γ) (L : ℝ)
    (hl : ∀ x ∈ F, ∀ i : γ, size ((F.filter fun y => g x y = i).image f) ≤ L)
    (i : γ) (T : α → Finset α) (hs : ∀ x ∈ F, T x ⊆ F)
    (ht : ∀ x ∈ F, ∀ y ∈ T x, g x y = i ∧ massAt F f y ≤ massAt F f x) :
    (∑ x ∈ F, size (T x)) ≤ L*energy F f := by
  rw [energy,mul_sum]
  apply sum_le_sum
  intro x hx
  exact light_size F f (g x) (hl x hx i) (mass_pos hx f).le (hs x hx) (ht x hx)

theorem forward_cap (F : Finset α) (f : α → β) (g : α × α → γ) (L : ℝ)
    (hl : ∀ x ∈ F, ∀ i : γ, size ((F.filter fun y => g (x,y) = i).image f) ≤ L)
    (i : γ) :
    size ((F ×ˢ F).filter fun p => g p = i ∧ massAt F f p.2 ≤ massAt F f p.1) ≤
      L * energy F f := by
  rw [rows]
  apply oriented F f (fun x y => g (x,y)) L hl i _ (fun _ _ => filter_subset _ _)
  intro x _ y hy
  exact (mem_filter.mp hy).2

theorem backward_cap (F : Finset α) (f : α → β) (g : α × α → γ) (L : ℝ)
    (hr : ∀ x ∈ F, ∀ i : γ, size ((F.filter fun y => g (y,x) = i).image f) ≤ L)
    (i : γ) :
    size ((F ×ˢ F).filter fun p => g p = i ∧ massAt F f p.1 ≤ massAt F f p.2) ≤
      L * energy F f := by
  rw [cols]
  apply oriented F f (fun x y => g (y,x)) L hr i _ (fun _ _ => filter_subset _ _)
  intro x _ y hy
  exact (mem_filter.mp hy).2

theorem output_cap (F : Finset α) (f : α → β) (g : α × α → γ) (L : ℝ)
    (hl : ∀ x ∈ F, ∀ i : γ, size ((F.filter fun y => g (x,y) = i).image f) ≤ L)
    (hr : ∀ x ∈ F, ∀ i : γ, size ((F.filter fun y => g (y,x) = i).image f) ≤ L)
    (i : γ) : weightAt (F ×ˢ F) g i ≤ 2*L*energy F f := by
  let A := fun p : α × α => g p = i ∧ massAt F f p.2 ≤ massAt F f p.1
  let B := fun p : α × α => g p = i ∧ massAt F f p.1 ≤ massAt F f p.2
  have hs : Flat.fiber (F ×ˢ F) g i ⊆ (F ×ˢ F).filter A ∪ (F ×ˢ F).filter B := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    rcases le_total (massAt F f p.2) (massAt F f p.1) with h|h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hp,he,h⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,he,h⟩))
  unfold weightAt
  have h₁ := size_mono hs
  have h₂ := size_join ((F ×ˢ F).filter A) ((F ×ˢ F).filter B)
  rw [mul_assoc,two_mul]
  exact h₁.trans (h₂.trans (add_le_add (forward_cap F f g L hl i) (backward_cap F f g L hr i)))

theorem heavy_outputs (T : Finset α) (g : α → γ) {t M : ℝ} (ht : 0 < t)
    (hm : 0 < M) (h : ∀ i, weightAt T g i ≤ M) :
    ∃ Y : Finset γ, t*size Y ≤ size T ∧
      (energy T g - t*size T)/M ≤ size (T.filter fun p => g p ∈ Y) := by
  let Y := (T.image g).filter fun i => t ≤ weightAt T g i
  refine ⟨Y,?_,?_⟩
  · calc
      _ = ∑ _i ∈ Y, t := by rw [sum_const,nsmul_eq_mul,mul_comm,size]
      _ ≤ ∑ i ∈ Y, weightAt T g i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ T.image g, weightAt T g i := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => size_nonneg _)
      _ = _ := fiber_image T g
  have hbound : energy T g ≤ ∑ p ∈ T, (t + if g p ∈ Y then M else 0) := by
    apply sum_le_sum
    intro p hp
    split_ifs with he
    · exact (h _).trans (le_add_of_nonneg_left ht.le)
    rw [add_zero]
    exact le_of_not_ge fun hh => he (mem_filter.mpr ⟨mem_image_of_mem _ hp,hh⟩)
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hbound
  rw [div_le_iff₀ hm,sub_le_iff_le_add]
  unfold size
  linarith

end Route.Place.Clip
end
end

-- Source module PlaceClip
section

/-!
# Retaining inputs in a prescribed range of cell weights
-/

noncomputable section

namespace Route.Place

open Finset Flat
open scoped Classical

variable {α β γ : Type*}

namespace Clip

theorem heavy_inputs (F : Finset α) (f : α → β) {h : ℝ} (hh : 0 < h) :
    size (F.filter fun y => h < massAt F f y) ≤ energy F f/h := by
  let T := F.filter fun y => h < massAt F f y
  rw [le_div_iff₀ hh]
  calc
    _ = ∑ _y ∈ T, h := by rw [sum_const,nsmul_eq_mul];rfl
    _ ≤ ∑ y ∈ T, massAt F f y :=
      sum_le_sum fun y hy => le_of_lt (mem_filter.mp hy).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => size_nonneg _)

theorem discard (F : Finset α) (f : α → β) (r : α → γ) (Y : Finset γ)
    {L t a h : ℝ} (hL : 0 < L) (ht : 0 < t) (ha : 0 < a) (hh : 0 < h)
    (hr : ∀ i : γ, size ((F.filter fun y => r y = i).image f) ≤ L)
    (hy : t*size Y ≤ size F^2) :
    size (F.filter fun y => r y ∈ Y ∧ ¬(a ≤ massAt F f y ∧ massAt F f y ≤ h)) ≤
      energy F f/h + L*size F^2*a/t := by
  let T := F.filter fun y => r y ∈ Y ∧ massAt F f y < a
  have hT : size T ≤ size Y*(L*a) := by
    apply fiber_bound (f:=r) (fun _ hm => (mem_filter.mp hm).2.1)
    intro i _
    refine light_size F f r (hr i) ha.le ((filter_subset _ _).trans (filter_subset _ _)) ?_
    intro y hm
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    exact ⟨he,(mem_filter.mp hm).2.2.le⟩
  have hs : F.filter (fun y => r y ∈ Y ∧ ¬(a ≤ massAt F f y ∧ massAt F f y ≤ h)) ⊆
      (F.filter fun y => h < massAt F f y) ∪ T := by
    intro y hm
    obtain ⟨hm,hy',hn⟩ := mem_filter.mp hm
    by_cases he : h < massAt F f y
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hm,he⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hm,hy',lt_of_not_ge fun h' =>
      hn ⟨h',le_of_not_gt he⟩⟩))
  refine (size_mono hs).trans ((Clip.size_join _ _).trans
    (add_le_add (heavy_inputs F f hh) (hT.trans ?_)))
  rw [le_div_iff₀ ht]
  calc
    _ = (t*size Y)*(L*a) := by ring
    _ ≤ size F^2*(L*a) := mul_le_mul_of_nonneg_right hy (mul_pos hL ha).le
    _ = _ := by ring

end Clip

theorem clip (F : Finset α) (f : α → β) (g : α × α → γ) (L t a h : ℝ)
    (hL : 0 < L) (ht : 0 < t) (ha : 0 < a) (hh : 0 < h)
    (hl : ∀ x ∈ F, ∀ i : γ, size ((F.filter fun y => g (x,y) = i).image f) ≤ L)
    (hr : ∀ x ∈ F, ∀ i : γ, size ((F.filter fun y => g (y,x) = i).image f) ≤ L) :
    ∃ Y : Finset γ, t*size Y ≤ size F^2 ∧
      (energy (F ×ˢ F) g - t*size F^2)/(2*L*energy F f) -
        2*size F*(energy F f/h + L*size F^2*a/t) ≤
      size ((F ×ˢ F).filter fun p => a ≤ massAt F f p.1 ∧ massAt F f p.1 ≤ h ∧
        a ≤ massAt F f p.2 ∧ massAt F f p.2 ≤ h ∧ g p ∈ Y) := by
  rcases F.eq_empty_or_nonempty with hF|hF
  · refine ⟨∅,?_⟩
    simp [hF,size,energy]
  have he : 0 < energy F f := sum_pos (fun _ hm => mass_pos hm f) hF
  obtain ⟨Y,hY,hout⟩ := Clip.heavy_outputs (F ×ˢ F) g ht
    (by positivity : 0 < 2*L*energy F f) (Clip.output_cap F f g L hl hr)
  rw [size_prod,←pow_two] at hY hout
  refine ⟨Y,hY,?_⟩
  let A := fun p : α × α => a ≤ massAt F f p.1 ∧ massAt F f p.1 ≤ h ∧
    a ≤ massAt F f p.2 ∧ massAt F f p.2 ≤ h ∧ g p ∈ Y
  let B := fun p : α × α => g p ∈ Y ∧ ¬(a ≤ massAt F f p.2 ∧ massAt F f p.2 ≤ h)
  let C := fun p : α × α => g p ∈ Y ∧ ¬(a ≤ massAt F f p.1 ∧ massAt F f p.1 ≤ h)
  let d := energy F f/h + L*size F^2*a/t
  have hb : size ((F ×ˢ F).filter B) ≤ size F*d := by
    rw [Clip.rows]
    calc
      _ ≤ ∑ _x ∈ F, d := sum_le_sum fun x hx =>
        Clip.discard F f (fun y => g (x,y)) Y hL ht ha hh (hl x hx) hY
      _ = _ := by rw [sum_const,nsmul_eq_mul];rfl
  have hc : size ((F ×ˢ F).filter C) ≤ size F*d := by
    rw [Clip.cols]
    calc
      _ ≤ ∑ _x ∈ F, d := sum_le_sum fun x hx =>
        Clip.discard F f (fun y => g (y,x)) Y hL ht ha hh (hr x hx) hY
      _ = _ := by rw [sum_const,nsmul_eq_mul];rfl
  have hs : (F ×ˢ F).filter (fun p => g p ∈ Y) ⊆
      (F ×ˢ F).filter A ∪ ((F ×ˢ F).filter B ∪ (F ×ˢ F).filter C) := by
    intro p hp
    obtain ⟨hp,hy⟩ := mem_filter.mp hp
    by_cases h₁ : a ≤ massAt F f p.1 ∧ massAt F f p.1 ≤ h
    · by_cases h₂ : a ≤ massAt F f p.2 ∧ massAt F f p.2 ≤ h
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hp,h₁.1,h₁.2,h₂.1,h₂.2,hy⟩))
      exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_filter.mpr ⟨hp,hy,h₂⟩))))
    exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_filter.mpr ⟨hp,hy,h₁⟩))))
  have hu := (size_mono hs).trans ((Clip.size_join _ _).trans
    (add_le_add le_rfl ((Clip.size_join _ _).trans (add_le_add hb hc))))
  rw [sub_le_iff_le_add]
  exact (hout.trans hu).trans (by unfold A d;exact le_of_eq (by ring))

end Route.Place
end
end

-- Source module FlatSelection
section

/-!
# From a large product energy to a small quotient set
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Classical
open Route.Place (clip dense_walks walks)

variable {α β : Type*} {F : Finset α} {f : α → RatGroup} {r M a t h γ N Z : ℝ}

theorem filtered_image_bound (F : Finset α) (f : α → β) (p : α → Prop)
    {d d' : DecidableEq β} {i i' : DecidablePred p} {L : ℕ}
    (hb : (@Finset.image α β d f (@Finset.filter α p i F)).card ≤ L) :
    size (@Finset.image α β d' f (@Finset.filter α p i' F)) ≤ (L:ℝ) := by
  have he := Subsingleton.elim d' d
  have hi := Subsingleton.elim i' i
  rw [he,hi]
  exact Nat.cast_le.mpr hb

def retainedBound (F : Finset α) (f : α → RatGroup) (r M t a h : ℝ) :=
  let L := (cellBound (2*M):ℝ)
  let E := energy F (address r f)
  (energy (F ×ˢ F) (paired r f)-t*size F^2)/(2*L*E) -
    2*size F*(E/h + L*size F^2*a/t)

theorem retain_cells (hr : 0 < r) (hm : ∀ x ∈ F, mag (mat (f x)) ≤ M)
    (ht : 0 < t) (ha : 0 < a) (hh : 0 < h) :
    ∃ Y : Finset Address, t*size Y ≤ size F^2 ∧
      retainedBound F f r M t a h ≤ size (retained F f r a h Y) := by
  have hp : 0 < (cellBound (2*M):ℝ) := by unfold cellBound; positivity
  obtain ⟨Y,hY,hb⟩ := clip F (address r f) (paired r f) _ _ _ _ hp ht ha hh
    (fun x hx b => filtered_image_bound F (address r f)
      (fun y => paired r f (x,y) = b) (left_count F f hr (hm _ hx) b))
    (fun y hy b => filtered_image_bound F (address r f)
      (fun x => paired r f (x,y) = b) (right_count F f hr (hm _ hy) b))
  refine ⟨Y,hY,hb.trans (le_of_eq ?_)⟩
  unfold retained
  congr

structure Selection (F : Finset α) (f : α → RatGroup) (r M t a h γ N Z : ℝ) : Prop where
  ht : 0 < t
  ha : 0 < a
  hh : 0 < h
  hγ : 0 < γ
  hn : 0 < N
  many : N^2*h^2 ≤ retainedBound F f r M t a h
  dense : γ*(size F/a)^2*h^2 ≤ retainedBound F f r M t a h
  compress : ((size F^2/t)*(cellBound (4*M):ℝ))^4 * (walkLoss M:ℝ)^4 ≤
    Z*(γ^5*N^3/262144)

structure Selected (F : Finset α) (f : α → RatGroup) (r M a h γ N Z : ℝ)
    (A : Finset RatGroup) : Prop where
  inj : Set.InjOn (label r) A
  height : ∀ x ∈ A, mag (mat x) ≤ M
  samples : ∀ x ∈ A, a ≤ weightAt F (address r f) (label r x) ∧
    weightAt F (address r f) (label r x) ≤ h
  lower : γ*N/4 ≤ size A
  upper : size A ≤ size F/a
  quotient : size (quotLabels r A) ≤ Z

theorem select (hr : 0 < r) (hm : ∀ x ∈ F, mag (mat (f x)) ≤ M)
    (P : Selection F f r M t a h γ N Z) :
    ∃ A, Selected F f r M a h γ N Z A := by
  obtain ⟨Y,hY,hp⟩ := retain_cells hr hm P.ht P.ha P.hh
  obtain ⟨E,R⟩ := select_reps F f r a h
  let Y' := enlarge (4*M) Y
  let edge := fun x y => productLabel r x y ∈ Y'
  have he : retainedBound F f r M t a h ≤ size (edges E r Y')*h^2 :=
    hp.trans (R.edge_bound hr hm Y)
  have hn : N ≤ size E := by
    have hl := le_of_mul_le_mul_right (P.many.trans he) (pow_pos P.hh 2)
    have hk : size (edges E r Y') ≤ size E^2 :=
      (size_mono (filter_subset _ _)).trans (by rw [size_prod,pow_two])
    nlinarith [size_nonneg E,P.hn]
  have hu := (le_div_iff₀ P.ha).mpr R.total
  have hd : γ*size E^2 ≤ size (edges E r Y') :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_nonneg _) hu 2) P.hγ.le).trans
      (le_of_mul_le_mul_right (P.dense.trans he) (pow_pos P.hh 2))
  have hE : E.Nonempty := card_pos.mp (by
    have hh := P.hn.trans_le hn
    unfold size at hh
    exact_mod_cast hh)
  obtain ⟨A,hA,hl,hwalk⟩ := dense_walks E edge hE P.hγ (by
    refine hd.trans (le_of_eq ?_)
    unfold size edges edge
    congr)
  refine ⟨A,⟨fun _ hx _ hy => R.inj (hA hx) (hA hy),
    fun x hx => R.high hm x (hA hx),fun _ hx => R.bounds (hA hx),
    (by unfold size at hn ⊢; linarith [mul_le_mul_of_nonneg_left hn P.hγ.le]),
    (size_mono hA).trans hu,?_⟩⟩
  have hw : ∀ x ∈ A, ∀ y ∈ A, γ^5*N^3/262144 ≤ size (walks E edge x y) := by
    intro x hx y hy
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.hn.le hn _)
        (pow_pos P.hγ _).le) (by norm_num)) (hwalk x hx y hy)
  have hc := walk_bound hr (R.high hm) edge (Y:=Y') (fun _ _ _ _ h => h) hA hw R.inj
  have hy : size Y' ≤ (size F^2/t)*(cellBound (4*M):ℝ) := by
    have h₁ : size Y' ≤ size Y*(cellBound (4*M):ℝ) := by
      unfold size Y'
      exact_mod_cast enlarge_card (4*M) Y
    exact h₁.trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ P.ht).mpr (by rwa [mul_comm])) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (show 0 < γ^5*N^3/262144 by
    have := P.hγ; have := P.hn; positivity)
  exact hc.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_nonneg _) hy _)
      (by positivity)).trans P.compress)

end Route.Flat
end
end

-- Source module FlatDouble
section

/-!
# Energy under doubling of the word length
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Classical
open Route.Place (words words_add append_inj card_words)

variable {α β γ : Type*}

theorem weight_image_injective [DecidableEq β] {F : Finset α} {h : α → β}
    (hi : Set.InjOn h F) (f : β → γ) (g : γ) :
    weightAt (F.image h) f g = weightAt F (fun a => f (h a)) g := by
  have he : fiber (F.image h) f g = (fiber F (fun a => f (h a)) g).image h := by
    ext x
    simp only [fiber,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,he⟩
      exact ⟨a,⟨ha,he⟩,rfl⟩
    rintro ⟨a,⟨ha,he⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,he⟩
  have hh : (fiber F (fun a => f (h a)) g : Set α) ⊆ F := filter_subset _ _
  rw [weightAt,he,size,card_image_iff.mpr (hi.mono hh)]
  rfl

theorem energy_image_injective [DecidableEq β] {F : Finset α} {h : α → β}
    (hi : Set.InjOn h F) (f : β → γ) :
    energy (F.image h) f = energy F (fun a => f (h a)) := by
  rw [energy,sum_image hi,energy]
  exact sum_congr rfl (fun x _ => weight_image_injective hi f (f (h x)))

theorem energy_pos {F : Finset α} (h : F.Nonempty) (f : α → β) :
    0 < energy F f :=
  sum_pos (fun _ hx => mass_pos hx f) h

theorem energy_le (F : Finset α) (f : α → β) : energy F f ≤ size F^2 := by
  calc
    _ ≤ ∑ _a ∈ F, size F := sum_le_sum (fun a _ =>
      size_mono (show fiber F f (f a) ⊆ F from filter_subset _ _))
    _ = _ := by rw [sum_const,nsmul_eq_mul,size,sq]

def wordEnergy (A : Finset RatGroup) (m : ℕ) (r : ℝ) :=
  energy (words A m) (address r List.prod)

def fraction (A : Finset RatGroup) (m : ℕ) (r : ℝ) :=
  wordEnergy A m r / (A.card:ℝ)^(2*m)

variable {A : Finset RatGroup} {m : ℕ} {r τ : ℝ}

theorem size_words (A : Finset RatGroup) (m : ℕ) :
    size (words A m) = (A.card:ℝ)^m := by
  rw [size,card_words,Nat.cast_pow]

theorem wordEnergy_double (A : Finset RatGroup) (m : ℕ) (r : ℝ) :
    wordEnergy A (m+m) r = energy (words A m ×ˢ words A m) (paired r List.prod) := by
  rw [wordEnergy,words_add,energy_image_injective append_inj]
  simp only [address,List.prod_append]
  rfl

theorem wordEnergy_pos (hA : 0 < A.card) (m : ℕ) (r : ℝ) : 0 < wordEnergy A m r := by
  refine energy_pos (card_pos.mp ?_) _
  rw [card_words]
  exact pow_pos hA _

theorem fraction_le (A : Finset RatGroup) (m : ℕ) (r : ℝ) : fraction A m r ≤ 1 := by
  have h := energy_le (words A m) (address r List.prod)
  rw [size_words,←pow_mul,mul_comm m 2] at h
  exact div_le_one_of_le₀ h (by positivity)

theorem large_step (hA : 0 < A.card)
    (h : τ*fraction A m r ≤ fraction A (m+m) r) :
    τ*wordEnergy A m r * size (words A m)^2 ≤
      energy (words A m ×ˢ words A m) (paired r List.prod) := by
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast hA
  rw [fraction,fraction,mul_add,pow_add,wordEnergy_double] at h
  rw [size_words,←pow_mul,mul_comm m 2]
  field_simp at h
  exact h

theorem numerical_step (τ : ℝ) (hl : 0 < τ) (F : ℕ → ℝ) (k : ℕ)
    (h₀ : F 0 ≤ 1) (h : τ^k < F k) :
    ∃ i < k, τ*F i ≤ F (i+1) := by
  by_contra! hbad
  have hb : ∀ i ≤ k, F i ≤ τ^i := by
    intro i hi
    induction i with
    | zero => rw [pow_zero]; exact h₀
    | succ i ih =>
      rw [pow_succ']
      exact (hbad i hi).le.trans (mul_le_mul_of_nonneg_left (ih (by omega)) hl.le)
  exact h.not_ge (hb k le_rfl)

theorem find_step (hA : 0 < A.card) (hl : 0 < τ) (r : ℝ)
    (m k : ℕ) (h : ∀ i ≤ k, τ^k < fraction A (2^i*m) r) :
    ∃ i < k, τ*wordEnergy A (2^i*m) r * size (words A (2^i*m))^2 ≤
      energy (words A (2^i*m) ×ˢ words A (2^i*m)) (paired r List.prod) := by
  obtain ⟨i,hi,hh⟩ := numerical_step τ hl (fun j => fraction A (2^j*m) r)
    k (fraction_le A (2^0*m) r) (h k le_rfl)
  have he : 2^(i+1)*m = 2^i*m + 2^i*m := by rw [pow_succ',mul_assoc,two_mul]
  rw [he] at hh
  exact ⟨i,hi,large_step hA hh⟩

end Route.Flat
end
end
