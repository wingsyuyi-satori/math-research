module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

-- Source module PlaceWalkCount
section

/-!
# Incidence identities for four-step walks in a bipartite graph

A walk from x to y is encoded by its middle vertex z on the left
and its two vertices u,v on the right. Repeated vertices are allowed.
-/

noncomputable section

namespace Route.Place

open Finset
open scoped Classical

variable {α β : Type*}

def walks (E : Finset α) (R : α → α → Prop) (x y : α) :=
  (E ×ˢ E ×ˢ E).filter fun t =>
    R x t.2.1 ∧ R t.1 t.2.1 ∧ R y t.2.2 ∧ R t.1 t.2.2

theorem mem_walks {E : Finset α} {R : α → α → Prop} {x y z u v : α} :
    (z,u,v) ∈ walks E R x y ↔
      (z ∈ E ∧ u ∈ E ∧ v ∈ E) ∧ R x u ∧ R z u ∧ R y v ∧ R z v := by
  simp [walks]

namespace Walk

variable (E : Finset α) (R : α → α → Prop)

def common (x y : α) := E.filter fun r => R x r ∧ R y r

def left (r : α) := E.filter fun x => R x r

def bad (t : ℝ) (x y : α) : Prop := ((common E R x y).card:ℝ) < t

def pairs (t : ℝ) (S : Finset α) :=
  (S ×ˢ S).filter fun p => bad E R t p.1 p.2

def failures (t : ℝ) (S : Finset α) (x : α) := S.filter (bad E R t x)

theorem incidence (A : Finset α) (B : Finset β) (r : α → β → Prop) :
    (((A ×ˢ B).filter fun t => r t.1 t.2).card:ℝ) =
      ∑ a ∈ A, ((B.filter (r a)).card:ℝ) := by
  rw [natCast_card_filter,sum_product]
  simp only [sum_boole]

theorem incidence_swap (A : Finset α) (B : Finset β) (r : α → β → Prop) :
    (∑ a ∈ A, ((B.filter (r a)).card:ℝ)) =
      ∑ b ∈ B, ((A.filter fun a => r a b).card:ℝ) := by
  simp_rw [natCast_card_filter]
  exact sum_comm

theorem walk_count (x y : α) : ((walks E R x y).card:ℝ) =
    ∑ z ∈ E, ((common E R x z).card:ℝ) * (common E R y z).card := by
  rw [walks,natCast_card_filter,sum_product]
  apply sum_congr rfl
  intro z _
  have he : (E ×ˢ E).filter (fun w => R x w.1 ∧ R z w.1 ∧ R y w.2 ∧ R z w.2) =
      common E R x z ×ˢ common E R y z := by
    ext p
    simp [common,and_assoc,and_left_comm,and_comm]
  rw [sum_boole,he,card_product,Nat.cast_mul]

theorem bad_sum (t : ℝ) (ht : 0 ≤ t) :
    ∑ r ∈ E, ((pairs E R t (left E R r)).card:ℝ) ≤ (E.card:ℝ)^2*t := by
  let f := fun r (q : α × α) => R q.1 r ∧ R q.2 r ∧ bad E R t q.1 q.2
  have he (r : α) : pairs E R t (left E R r) = (E ×ˢ E).filter (f r) := by
    ext q
    simp [f,left,pairs,and_assoc,and_left_comm,and_comm]
  simp_rw [he]
  simp_rw [natCast_card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _q ∈ E ×ˢ E, t := by
      apply sum_le_sum
      intro q _
      rw [sum_boole]
      by_cases h : bad E R t q.1 q.2
      · have hh : E.filter (fun r => f r q) = common E R q.1 q.2 := by
          ext r
          simp [f,h,common]
        rw [hh]
        exact le_of_lt h
      simp [f,h,ht]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,pow_two]

theorem choose_left {γ : ℝ} (hE : E.Nonempty) (hg : 0 < γ)
    (h : γ*(E.card:ℝ)^2 ≤ (((E ×ˢ E).filter fun t => R t.1 t.2).card:ℝ)) :
    ∃ S ⊆ E, γ*E.card/2 ≤ (S.card:ℝ) ∧
      8*((pairs E R (γ^2*E.card/256) S).card:ℝ) ≤ (S.card:ℝ)^2 := by
  let d := γ*(E.card:ℝ)
  let t := γ^2*(E.card:ℝ)/256
  have hn : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr hE
  have hd : 0 < d := mul_pos hg hn
  have h₁ : γ*(E.card:ℝ)^2 ≤ ∑ r ∈ E, ((left E R r).card:ℝ) := by
    exact h.trans_eq ((incidence E E R).trans (incidence_swap E E R))
  have h₂ := bad_sum E R t (by unfold t;positivity)
  let score := fun r => d*(left E R r).card - 16*((pairs E R t (left E R r)).card:ℝ)
  have h₃ : (∑ _r ∈ E, d^2/2) ≤ ∑ r ∈ E, score r := by
    unfold score
    rw [sum_const,nsmul_eq_mul,sum_sub_distrib,←mul_sum,←mul_sum]
    have he := mul_le_mul_of_nonneg_left h₁ hd.le
    have hpos : 0 ≤ γ^2*(E.card:ℝ)^3 := by positivity
    unfold d t at *
    linarith
  obtain ⟨r,hr,hs⟩ := exists_max_image E score hE
  have h₄ : d^2/2 ≤ score r := by
    by_contra! hlt
    exact h₃.not_gt (sum_lt_sum_of_nonempty hE fun z hz => (hs z hz).trans_lt hlt)
  let S := left E R r
  let b := ((pairs E R t S).card:ℝ)
  change d^2/2 ≤ d*S.card - 16*b at h₄
  have hb : 0 ≤ b := by unfold b; positivity
  have hs' : d/2 ≤ (S.card:ℝ) := by
    apply le_of_mul_le_mul_left _ hd
    linarith
  refine ⟨S,filter_subset _ _,hs',?_⟩
  change 8*b ≤ (S.card:ℝ)^2
  nlinarith [mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]

end Walk

end Route.Place
end
end

-- Source module PlaceWalk
section

/-!
# A large set with many four-step walks between any two vertices
-/

noncomputable section

namespace Route.Place

open Finset
open scoped Classical

variable {α : Type*}

namespace Walk

variable (E : Finset α) (R : α → α → Prop)

def retained (t : ℝ) (S : Finset α) :=
  S.filter fun x => ((failures E R t S x).card:ℝ) ≤ (S.card:ℝ)/4

theorem retained_size {t : ℝ} {S : Finset α} (hs : 0 < (S.card:ℝ))
    (hb : 8*((pairs E R t S).card:ℝ) ≤ (S.card:ℝ)^2) :
    (S.card:ℝ)/2 ≤ ((retained E R t S).card:ℝ) := by
  let T := S \ retained E R t S
  have hcard : (T.card:ℝ) + (retained E R t S).card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show retained E R t S ⊆ S from filter_subset _ _)
  have hp : (T.card:ℝ)*(S.card/4:ℝ) ≤ ((pairs E R t S).card:ℝ) := by
    calc
      _ = ∑ _x ∈ T, (S.card:ℝ)/4 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, ((failures E R t S x).card:ℝ) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
        exact le_of_not_ge fun h => hx' (mem_filter.mpr ⟨hx,h⟩)
      _ ≤ ∑ x ∈ S, ((failures E R t S x).card:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
      _ = _ := (incidence S S (bad E R t)).symm
  apply le_of_mul_le_mul_left _ hs
  nlinarith [congrArg (fun z : ℝ => z*S.card) hcard]

theorem walk_lower {t : ℝ} (ht : 0 ≤ t) {S : Finset α} (hS : S ⊆ E)
    {x y : α} (hx : x ∈ retained E R t S) (hy : y ∈ retained E R t S) :
    (S.card:ℝ)/2*t^2 ≤ ((walks E R x y).card:ℝ) := by
  let T := failures E R t S x ∪ failures E R t S y
  let V := S \ T
  have hT : T ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hV : (S.card:ℝ)/2 ≤ V.card := by
    have hcard : (V.card:ℝ) + T.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hT
    have h₂ : (T.card:ℝ) ≤ (failures E R t S x).card + ((failures E R t S y).card:ℝ) := by
      exact_mod_cast (card_union_le (failures E R t S x) (failures E R t S y))
    linarith [(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  rw [walk_count]
  calc
    _ ≤ (V.card:ℝ)*t^2 := mul_le_mul_of_nonneg_right hV (sq_nonneg t)
    _ = ∑ _z ∈ V, t^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ V, ((common E R x z).card:ℝ)*(common E R y z).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      have hx' : t ≤ ((common E R x z).card:ℝ) :=
        le_of_not_gt fun h => hn (mem_union.mpr (.inl (mem_filter.mpr ⟨hz,h⟩)))
      have hy' : t ≤ ((common E R y z).card:ℝ) :=
        le_of_not_gt fun h => hn (mem_union.mpr (.inr (mem_filter.mpr ⟨hz,h⟩)))
      rw [pow_two]
      exact mul_le_mul hx' hy' ht (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hS) (fun _ _ _ => by positivity)

end Walk

theorem dense_walks (E : Finset α) (R : α → α → Prop) {γ : ℝ} (hE : E.Nonempty)
    (hg : 0 < γ)
    (h : γ*(E.card:ℝ)^2 ≤ (((E ×ˢ E).filter fun t => R t.1 t.2).card:ℝ)) :
    ∃ F ⊆ E, γ*E.card/4 ≤ (F.card:ℝ) ∧ ∀ x ∈ F, ∀ y ∈ F,
      γ^5 * (E.card:ℝ)^3 / 262144 ≤ ((walks E R x y).card:ℝ) := by
  obtain ⟨S,hs,hs',hb⟩ := Walk.choose_left E R hE hg h
  have hn : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr hE
  have hpos : 0 < (S.card:ℝ) := lt_of_lt_of_le (by positivity) hs'
  let t := γ^2*(E.card:ℝ)/256
  refine ⟨Walk.retained E R t S,(filter_subset _ _).trans hs,?_,?_⟩
  · exact le_trans (by linarith) (Walk.retained_size E R hpos hb)
  intro x hx y hy
  have ht : 0 ≤ t := by unfold t; positivity
  calc
    _ = (γ*E.card/4)*t^2 := by unfold t;ring
    _ ≤ (S.card:ℝ)/2*t^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
    _ ≤ _ := Walk.walk_lower E R ht hs hx hy

end Route.Place
end
end

-- Source module PlaceCompression
section

/-!
# Finite estimates for compressed encodings

An object has many witnesses. Each witness gives a label. A given
label can belong to only a bounded number of objects, and only a
bounded number of witnesses for each of these objects.
-/

noncomputable section

namespace Route.Place

open Finset
open scoped Classical

variable {α β γ κ : Type*}

theorem compressed [DecidableEq β] (Q : Finset κ) (T : κ → Finset α) (Y : Finset β) (f : κ → α → β)
    {w : ℝ} {L K : ℕ} (hw : ∀ q ∈ Q, w ≤ ((T q).card:ℝ))
    (hy : ∀ q ∈ Q, ∀ t ∈ T q, f q t ∈ Y)
    (hQ : ∀ i ∈ Y, (Q.filter fun q => ∃ t ∈ T q, f q t = i).card ≤ L)
    (hK : ∀ q ∈ Q, ∀ i ∈ Y, ((T q).filter fun t => f q t = i).card ≤ K) :
    (Q.card:ℝ)*w ≤ (Y.card:ℝ)*L*K := by
  let F := fun q i => (T q).filter fun t => f q t = i
  have hf (q : κ) (hq : q ∈ Q) :
      ((T q).card:ℝ) = ∑ i ∈ Y, ((F q i).card:ℝ) := by
    simpa only [F,sum_const,nsmul_one] using
      (sum_fiberwise_of_maps_to (hy q hq) (fun _ => (1:ℝ))).symm
  have hg (i : β) (hi : i ∈ Y) :
      (∑ q ∈ Q, ((F q i).card:ℝ)) ≤ (L:ℝ)*K := by
    let P := Q.filter fun q => ∃ t ∈ T q, f q t = i
    calc
      _ = ∑ q ∈ P, ((F q i).card:ℝ) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro q hq hn
        have he : F q i = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          exact hn (mem_filter.mpr ⟨hq,t,mem_filter.mp ht⟩)
        rw [he,card_empty,Nat.cast_zero]
      _ ≤ ∑ _q ∈ P, (K:ℝ) := by
        apply sum_le_sum
        intro q hq
        exact_mod_cast hK q (mem_filter.mp hq).1 i hi
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ i hi) (by positivity)
  calc
    _ = ∑ _q ∈ Q, w := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ q ∈ Q, ((T q).card:ℝ) := sum_le_sum hw
    _ = ∑ i ∈ Y, ∑ q ∈ Q, ((F q i).card:ℝ) := (sum_congr rfl hf).trans sum_comm
    _ ≤ ∑ _i ∈ Y, (L:ℝ)*K := sum_le_sum hg
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

theorem pair_compression (Q : Finset κ) (A : Finset α) (I : Finset β) (J : Finset γ)
    (R : κ → α → α → Prop) (f : κ → α → β) (g : κ → α → γ) (L : ℕ) (w : ℝ)
    (hw : ∀ q ∈ Q, w ≤ (((A ×ˢ A).filter fun t => R q t.1 t.2).card:ℝ))
    (hy : ∀ q ∈ Q, ∀ a ∈ A, ∀ b ∈ A, R q a b → f q a ∈ I ∧ g q b ∈ J)
    (hQ : ∀ i ∈ I, ∀ j ∈ J,
      (Q.filter fun q => ∃ a ∈ A, ∃ b ∈ A, R q a b ∧ f q a = i ∧ g q b = j).card ≤ L)
    (hf : ∀ q ∈ Q, ∀ i ∈ I, (A.filter fun a => f q a = i ∧ ∃ b ∈ A, R q a b).card ≤ L)
    (hg : ∀ q ∈ Q, ∀ a ∈ A, (A.filter (R q a)).card ≤ L) :
    (Q.card:ℝ)*w ≤ (I.card:ℝ)*J.card*(L:ℝ)^3 := by
  let T := fun q => (A ×ˢ A).filter fun t => R q t.1 t.2
  let c := fun q (t : α × α) => (f q t.1,g q t.2)
  have hi : ∀ q ∈ Q, ∀ t ∈ T q, c q t ∈ I ×ˢ J := by
    rintro q hq ⟨a,b⟩ ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact mem_product.mpr (hy q hq a ha b hb he)
  have hq : ∀ i ∈ I ×ˢ J, (Q.filter fun q => ∃ t ∈ T q, c q t = i).card ≤ L := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    refine le_trans (card_le_card ?_) (hQ i hi j hj)
    intro q hz
    obtain ⟨hz,⟨a,b⟩,ht,he⟩ := mem_filter.mp hz
    obtain ⟨ht,hr⟩ := mem_filter.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact mem_filter.mpr ⟨hz,a,ha,b,hb,hr,Prod.mk.inj he⟩
  have hk : ∀ q ∈ Q, ∀ i ∈ I ×ˢ J, ((T q).filter fun t => c q t = i).card ≤ L*L := by
    rintro q hq' ⟨i,j⟩ hij
    let B := A.filter fun a => f q a = i ∧ ∃ b ∈ A, R q a b
    let F := fun a => (A.filter (R q a)).image (fun b => (a,b))
    have hsub : (T q).filter (fun t => c q t = (i,j)) ⊆ B.biUnion F := by
      rintro ⟨a,b⟩ hab
      obtain ⟨ht,he⟩ := mem_filter.mp hab
      obtain ⟨ht,hr⟩ := mem_filter.mp ht
      obtain ⟨ha,hb⟩ := mem_product.mp ht
      exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,(Prod.mk.inj he).1,b,hb,hr⟩,
        mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hr⟩,rfl⟩⟩
    have hF : ∀ a ∈ B, (F a).card ≤ L :=
      fun a ha => card_image_le.trans (hg q hq' a (mem_filter.mp ha).1)
    exact (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hF).trans
      (Nat.mul_le_mul_right _ (hf q hq' i (mem_product.mp hij).1)))
  apply (compressed (K:=L*L) (L:=L) Q T (I ×ˢ J) c hw hi hq hk).trans
  rw [card_product,Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

end Route.Place
end
end

-- Source module PlaceWalkCode
section

/-!
# Compression of four-step walks by their four edge labels
-/

noncomputable section

namespace Route.Place

open Finset
open scoped Classical

variable {α β κ : Type*}

def edgeLabels (f : α → α → β) (x y : α) (t : α × α × α) :=
  (f x t.2.1, f t.1 t.2.1, f t.1 t.2.2, f y t.2.2)

theorem label_fiber (E : Finset α) (R : α → α → Prop) (f : α → α → β) (L : ℕ)
    (hl : ∀ x ∈ E, ∀ b, (E.filter fun y => f x y = b).card ≤ L)
    (hr : ∀ y ∈ E, ∀ b, (E.filter fun x => f x y = b).card ≤ L)
    {x y : α} (hx : x ∈ E) (a b c d : β) :
    ((walks E R x y).filter fun t => edgeLabels f x y t = (a,b,c,d)).card ≤ L^3 := by
  let U := E.filter fun u => f x u = a
  let Z := fun u => E.filter fun z => f z u = b
  let V := fun z => E.filter fun v => f z v = c
  let F := fun (u z : α) => (V z).image fun v => (z,u,v)
  let G := fun u => (Z u).biUnion (F u)
  have hsub : (walks E R x y).filter (fun t => edgeLabels f x y t = (a,b,c,d)) ⊆
      U.biUnion G := by
    rintro ⟨z,u,v⟩ ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨hz,hu,hv⟩ := (mem_walks.mp ht).1
    obtain ⟨ha,hb,hc,_⟩ : f x u = a ∧ f z u = b ∧ f z v = c ∧ f y v = d := by
      simpa only [edgeLabels,Prod.mk.injEq] using he
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,ha⟩,mem_biUnion.mpr
      ⟨z,mem_filter.mpr ⟨hz,hb⟩,mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,hc⟩,rfl⟩⟩⟩
  have hG (u) (hu : u ∈ U) : (G u).card ≤ L*L := by
    have hF : ∀ z ∈ Z u, (F u z).card ≤ L :=
      fun z hz => card_image_le.trans (hl z (mem_filter.mp hz).1 c)
    exact (card_biUnion_le_card_mul _ _ _ hF).trans
      (Nat.mul_le_mul_right _ (hr u (mem_filter.mp hu).1 b))
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hG).trans ?_)
  rw [show L^3 = L*(L*L) by ring]
  exact Nat.mul_le_mul_right _ (hl x hx a)

theorem walk_compression (E : Finset α) (R : α → α → Prop) (f : α → α → β)
    (Y : Finset β) (Q : Finset κ) (l r : κ → α) (L : ℕ) (w : ℝ)
    (he : ∀ q ∈ Q, l q ∈ E ∧ r q ∈ E)
    (hi : ∀ x ∈ E, ∀ y ∈ E, R x y → f x y ∈ Y)
    (hl : ∀ x ∈ E, ∀ b, (E.filter fun y => f x y = b).card ≤ L)
    (hr : ∀ y ∈ E, ∀ b, (E.filter fun x => f x y = b).card ≤ L)
    (hQ : ∀ a b c d,
      (Q.filter fun q => ∃ z u v, (z,u,v) ∈ walks E R (l q) (r q) ∧
        f (l q) u = a ∧ f z u = b ∧ f z v = c ∧ f (r q) v = d).card ≤ L)
    (hw : ∀ q ∈ Q, w ≤ ((walks E R (l q) (r q)).card:ℝ)) :
    (Q.card:ℝ)*w ≤ (Y.card:ℝ)^4*(L:ℝ)^4 := by
  let T := fun q => walks E R (l q) (r q)
  let B := Y ×ˢ Y ×ˢ Y ×ˢ Y
  let c := fun q => edgeLabels f (l q) (r q)
  have h₁ : ∀ q ∈ Q, ∀ t ∈ T q, c q t ∈ B := by
    rintro q hq ⟨z,u,v⟩ ht
    obtain ⟨⟨hz,hu,hv⟩,ha,hb,hd,hc⟩ := mem_walks.mp ht
    obtain ⟨hl,hr⟩ := he q hq
    exact mem_product.mpr ⟨hi _ hl _ hu ha,mem_product.mpr ⟨hi _ hz _ hu hb,
      mem_product.mpr ⟨hi _ hz _ hv hc,hi _ hr _ hv hd⟩⟩⟩
  have h₂ : ∀ i ∈ B, (Q.filter fun q => ∃ t ∈ T q, c q t = i).card ≤ L := by
    rintro ⟨a,b,d,e⟩ _
    refine (card_le_card ?_).trans (hQ a b d e)
    intro q hq
    obtain ⟨hq,⟨z,u,v⟩,ht,hh⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq,z,u,v,ht,by simpa only [c,edgeLabels,Prod.mk.injEq] using hh⟩
  have h₃ : ∀ q ∈ Q, ∀ i ∈ B, ((T q).filter fun t => c q t = i).card ≤ L^3 := by
    rintro q hq ⟨a,b,d,e⟩ _
    exact label_fiber E R f L hl hr (he q hq).1 a b d e
  apply (compressed Q T B c hw h₁ h₂ h₃).trans
  simp only [B,card_product,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

end Route.Place
end
end
