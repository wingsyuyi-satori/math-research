module

public import FlatCommutator
public import CoreLayers
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

-- Source module FlatWalk
section

/-!
# Finite parameters for the real growth estimate

The only lower bound imposed on the set B is its mass for the actual
difference walk. Every scale condition below is purely numerical.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise
open Claim.Greenberg
open Route.Place (symmetric)

structure Walk where
  p : ℕ
  n : ℕ
  A : Finset RatGroup
  alphabet : Place.Alphabet p n A
  large : 9 ≤ A.card
  d : ℕ
  denom : 1 ≤ d
  clear : ∀ x ∈ A, Clears d x
  length : ℕ
  V : ℝ
  vpos : 1 ≤ V
  vbound : ∀ x ∈ symmetric A, mag (mat x) ≤ V
  B : Set RatGroup
  finite : B.Finite
  symm : Alphabet B
  H : ℝ
  hpos : 1 ≤ H
  hbound : ∀ b ∈ B, mag (mat b) ≤ H
  q : ℝ
  mass : q*((symmetric A).card:ℝ)^(2*length) ≤ pairs (symmetric A) length B

def Walk.Enough (W : Walk) (r M : ℝ) : Prop :=
  ∃ j ≤ W.length, (W.d:ℝ)^(8*j)*(2*(2*W.V)^(2*W.length+1))*r ≤ 1 ∧
    M ≤ (W.A.card:ℝ)^(2*j)*W.q

def Walk.L (W : Walk) := (2*W.H)^80

def Walk.R (W : Walk) (i : ℕ) := radius (W.d^(16*i)) W.L

def Walk.M (W : Walk) (j : ℕ) := (2*W.H)^(2*width j)

theorem Walk.L_ge (W : Walk) : 1 ≤ W.L :=
  one_le_pow₀ (by linarith [W.hpos] : 1 ≤ 2*W.H)

theorem Walk.M_ge (W : Walk) (j : ℕ) : 1 ≤ W.M j :=
  one_le_pow₀ (by linarith [W.hpos] : 1 ≤ 2*W.H)

theorem Walk.R_ge (W : Walk) (i : ℕ) : 1 ≤ W.R i := by
  have hd := one_le_pow₀ W.denom (n:=16*i)
  simpa only [pow_zero,R] using radius_grid hd (by decide : 0 ≤ 80) W.L

theorem Walk.power_mag (W : Walk) (j : ℕ) :
    ∀ x ∈ (W.B^2)^(width j), mag (mat x) ≤ W.M j := by
  intro x hx
  rw [←pow_mul] at hx
  exact mag_mat_pow W.hpos W.hbound hx

theorem Walk.enough (W : Walk) {r M : ℝ} (h : W.Enough r M) :
    ∃ B : Finset RatGroup, ↑B ⊆ W.B ∧ GroupSep B r ∧ M ≤ (B.card:ℝ) := by
  obtain ⟨j,hj,hg,hc⟩ := h
  obtain ⟨B,hB,hs,hn⟩ := suffix_packing W.alphabet W.large W.clear W.denom hj
    W.mass W.vpos W.vbound hg
  exact ⟨B,hB,hs,hc.trans hn⟩

theorem Walk.frame (W : Walk) {i : ℕ} (hi : i ≤ W.length)
    (hq : 1 < (W.A.card:ℝ)^(2*i)*W.q) :
    ∃ D ⊆ W.B^2, Alphabet D ∧ Nonempty (Pulse D (W.R i)) ∧
      ∀ x ∈ D^40, mag (mat x) ≤ W.L := by
  obtain ⟨D,hD,hA,hmove,hgrid⟩ := suffix_orbit W.alphabet W.large W.clear hi W.mass hq
  have hsub : D ⊆ W.B^2 := by
    rw [pow_two]
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_mul.mp (hD hx)
    have hu' : u⁻¹ ∈ W.B := hu
    exact Set.mul_mem_mul (by simpa using W.symm.inv hu') hv
  have hbound (x) (hx : x ∈ D^40) : mag (mat x) ≤ W.L := by
    have hh := Set.pow_subset_pow_left hsub hx
    rw [←pow_mul] at hh
    exact mag_mat_pow W.hpos W.hbound hh
  refine ⟨D,hsub,hA,?_,hbound⟩
  exact pulse_exists hA hmove (one_le_pow₀ W.denom) hgrid W.L_ge
    (fun g hg => hbound g (Set.pow_subset_pow_right hA.one (by decide : 4 ≤ 40) hg))

theorem Walk.small (W : Walk) {r k s : ℝ}
    (hr : 0 < r) (hk : W.H ≤ k*r) (hc : W.Enough s ((cellBound k : ℝ)+1)) :
    ∃ y ∈ W.B^2, s ≤ 2*W.H*distOne y ∧ distOne y ≤ 2*W.H*r := by
  obtain ⟨B,hB,hs,hn⟩ := W.enough hc
  have hh : cellBound k < B.card := by
    exact_mod_cast (show (cellBound k:ℝ) < (B.card:ℝ) by linarith)
  apply initial_small hr hk (fun b hb => W.hbound b (hB hb)) hs _ hh
  intro x hx y hy
  rw [pow_two]
  exact Set.mul_mem_mul (W.symm.inv (hB hx)) (hB hy)

theorem Walk.source (W : Walk) {m i j : ℕ} {z : ℝ}
    (h : ∀ l : ℕ, 0 < l → l ≤ supply m → ∃ s : ℝ,
      2*(distortion (W.M j) (W.R i)*(2*((z^l)⁻¹)^(levels m))) < s ∧
      W.Enough s (2*((z^l)^(stride m))^9)) :
    Source (W.B^2) (W.M j) (W.R i) z m := by
  intro l hl hl'
  obtain ⟨s,hs,he⟩ := h l hl hl'
  obtain ⟨B,hB,hsep,hcnt⟩ := W.enough he
  exact ⟨B,s,fun _ hb => W.symm.pad (hB hb) (by decide),hsep,hs,hcnt⟩

end Route.Flat
end
end

-- Source module FlatCounter
section

/-!
# A diagonal sequence if the uniform estimate fails
-/

noncomputable section
namespace Route.Flat

open Finset

open Filter Route.Arch
open scoped Pointwise Classical

def stretch (i : ℕ) := 128*2^(i+1)

structure Failure (ε : ℝ) (K : ℚ) (T i : ℕ) where
  A : Finset Mat
  D : ℕ
  k : ℕ
  n : ℕ
  big : stretch i * (i+1) ≤ k
  size : 2^k ≤ A.card
  denom : D ≤ 2^(T*k)
  large : 1 < D
  code : Place.Code D A
  height : ∀ g ∈ A, Arch.height g ≤ K
  late : k*(i+1) ≤ n
  fail : ∀ m, n ≤ k*m → k*m ≤ stretch i*n → ¬ Growth.Slab A ε n m

theorem failures (h : ¬ Growth.Estimate) :
    ∃ (ε : ℝ) (K : ℚ) (T : ℕ), 0 < ε ∧ 1 ≤ K ∧ 1 ≤ T ∧
      Nonempty (∀ i : ℕ, Failure ε K T i) := by
  unfold Growth.Estimate at h
  simp only [eventually_atTop] at h
  push Not at h
  obtain ⟨ε,K,T,he,hk,ht,hh⟩ := h
  refine ⟨ε,K,T,he,hk,ht,?_⟩
  have hf (i : ℕ) : Nonempty (Failure ε K T i) := by
    have hs : 1 ≤ stretch i := by unfold stretch; exact Nat.succ_le_of_lt (by positivity)
    obtain ⟨k,hb,A,D,hA,hD,hd,hc,hg,hn⟩ := hh (stretch i) hs (stretch i*(i+1))
    obtain ⟨n,hl,hm⟩ := hn (k*(i+1))
    exact ⟨⟨A,D,k,n,hb,hA,hD,hd,hc,hg,hl,hm⟩⟩
  exact ⟨fun i => Classical.choice (hf i)⟩

variable {ε : ℝ} {K : ℚ} {T i : ℕ}

def Failure.base (C : Failure ε K T i) := 2*(C.n/C.k+1)

def Failure.length (C : Failure ε K T i) := 32*(2^(i+1)*C.base)

theorem Failure.klarge (C : Failure ε K T i) : 4 ≤ C.k := by
  have h := C.big
  unfold stretch at h
  have hp := Nat.le_mul_of_pos_right (128*2^(i+1)) (Nat.succ_pos i)
  have hx : 1 ≤ 2^(i+1) := one_le_pow₀ (by decide)
  exact (show 4 ≤ 128 by decide).trans ((Nat.le_mul_of_pos_right 128 hx).trans (hp.trans h))

theorem Failure.card (C : Failure ε K T i) : 9 ≤ C.A.card :=
  le_trans (show 9 ≤ 2^4 by decide) ((Nat.pow_le_pow_right (by decide) C.klarge).trans C.size)

theorem Failure.kpos (C : Failure ε K T i) : 0 < C.k := by have := C.klarge; omega

theorem Failure.nlarge (C : Failure ε K T i) : i+1 ≤ C.n :=
  (Nat.le_mul_of_pos_left (i+1) C.kpos).trans C.late

theorem Failure.denpow (C : Failure ε K T i) : C.D ≤ C.A.card^T := by
  apply C.denom.trans
  rw [mul_comm T,pow_mul]
  exact Nat.pow_le_pow_left C.size T

theorem Failure.alphabet (C : Failure ε K T i) :
    ∃ p d, Place.Alphabet p d C.A := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt C.large)
  exact ⟨p,_,C.code.localCode _ hp hd⟩

theorem Failure.base_bounds (C : Failure ε K T i) :
    2*C.n ≤ C.k*C.base ∧ C.k*C.base ≤ 4*C.n := by
  have h₁ : C.n ≤ C.k*(C.n/C.k+1) :=
    (Nat.lt_mul_div_succ C.n C.kpos).le
  have h₂ := Nat.mul_div_le C.n C.k
  have h₃ := (Nat.le_mul_of_pos_right C.k (Nat.succ_pos i)).trans C.late
  unfold base
  constructor <;> nlinarith

theorem Failure.scale (C : Failure ε K T i) :
    C.n ≤ C.k*C.length ∧ C.k*C.length ≤ stretch i*C.n := by
  have hs : 1 ≤ 2^(i+1) := one_le_pow₀ (by decide)
  obtain ⟨h₁,h₂⟩ := C.base_bounds
  unfold length stretch
  constructor
  · have h₃ := Nat.le_mul_of_pos_left (C.k*C.base) hs
    linarith
  linarith [Nat.mul_le_mul_left (2^(i+1)) h₂]

theorem Failure.short (C : Failure ε K T i) : C.length * (i+1) ≤ C.n := by
  have hs : 0 < stretch i := by unfold stretch; positivity
  apply Nat.le_of_mul_le_mul_left _ hs
  rw [show stretch i*(C.length*(i+1)) = stretch i*(i+1)*C.length by ring]
  exact (Nat.mul_le_mul_right C.length C.big).trans C.scale.2

theorem Failure.den_length (C : Failure ε K T i) {m : ℕ} (h : C.base ≤ m) :
    (2:ℝ)^(4*C.n) ≤ (C.A.card:ℝ)^(2*m) := by
  have h₁ : 2*C.n ≤ C.k*m := C.base_bounds.1.trans (Nat.mul_le_mul_left _ h)
  have h₂ : 4*C.n ≤ C.k*(2*m) := by linarith
  have h₃ : 2^(4*C.n) ≤ C.A.card^(2*m) := by
    refine (Nat.pow_le_pow_right (by decide) h₂).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left C.size _
  exact_mod_cast h₃

theorem Failure.mag (C : Failure ε K T i) (x : RatGroup) (hx : x ∈ C.A) :
    mag (mat x) ≤ (K:ℝ) := by
  apply mag_le.mpr
  intro i j
  rw [mat_entry]
  exact_mod_cast (height_le.mp (C.height x hx) i j)

def symHeight (K : ℚ) := (2*(K:ℝ))^8

theorem symHeight_one (hK : 1 ≤ K) : 1 ≤ symHeight K := by
  have hh : (1:ℝ) ≤ K := by exact_mod_cast hK
  exact one_le_pow₀ (by linarith)

theorem Failure.sym_mag (C : Failure ε K T i) (hK : 1 ≤ K)
    (x : RatGroup) (hx : x ∈ Place.symmetric C.A) : Route.Flat.mag (mat x) ≤ symHeight K := by
  have hh : ∀ x ∈ C.A^8, Route.Flat.mag (mat x) ≤ symHeight K := by
    intro x hx
    have hs : x ∈ (C.A : Set RatGroup)^8 := by rw [←Finset.coe_pow]; exact hx
    exact mag_mat_pow (by exact_mod_cast hK : 1 ≤ (K:ℝ))
      (D:=(C.A : Set RatGroup)) C.mag hs
  rcases Finset.mem_union.mp hx with h|h
  · exact hh _ h
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  change Route.Flat.mag (mat y⁻¹) ≤ _
  rw [mag_inv]
  exact hh _ hy

def sequence (C : ∀ i, Failure ε K T i) : Scale where
  n i := (C i).n
  grows := tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (C i).nlarge) tendsto_id

def Scale.tax (S : Scale) (i : ℕ) := S.E (20/((i:ℝ)+1)) i

theorem Scale.tax_pos (S : Scale) (i : ℕ) : 0 < S.tax i := S.e_pos _ _

theorem Scale.tax_pow (S : Scale) (i : ℕ) :
    ((S.tax i)⁻¹)^(i+1) = S.E (-20) i := by
  rw [tax,S.e_inv,S.e_pow]
  push_cast
  congr 2
  field_simp

def naturalScale : Scale where
  n := id
  grows := tendsto_id

theorem Scale.tax_tiny (S : Scale) : Tiny S S.tax := by
  refine ⟨Eventually.of_forall (fun i => (S.tax_pos i).le),?_⟩
  intro b hb
  have ht : Tendsto (fun i : ℕ => b*(i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  filter_upwards [ht.eventually (eventually_ge_atTop 20)] with i hi
  exact S.e_le ((div_le_iff₀ (by positivity : 0 < (i:ℝ)+1)).mpr (by linarith)) _

theorem short_power {S : Scale} {m : ℕ → ℕ} (hm : ∀ i, m i*(i+1) ≤ S.n i)
    {c : ℝ} (hc : 0 ≤ c) : Tiny S (fun i => c^(m i)) := by
  refine ⟨Eventually.of_forall (fun _ => by positivity),?_⟩
  intro b hb
  filter_upwards [(naturalScale.e_grows hb).eventually (eventually_ge_atTop c)]
    with i hi
  apply (pow_le_pow_left₀ hc hi (m i)).trans
  rw [Scale.e_pow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have hs : (m i:ℝ)*(i:ℝ) ≤ (S.n i:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left (m i) (Nat.le_succ i)).trans (hm i)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hb.le

theorem denominator_tiny (C : ∀ i, Failure ε K T i) :
    Tiny (sequence C) (fun i => ((C i).D:ℝ)) := by
  have h := short_power (S:=sequence C) (m:=fun i => (C i).k)
    (fun i => (C i).late) (show 0 ≤ (2:ℝ)^T by positivity)
  refine h.mono (Eventually.of_forall (fun i => ⟨Nat.cast_nonneg _,?_⟩))
  rw [←pow_mul]
  exact_mod_cast (C i).denom

end Route.Flat
end
end

-- Source module FlatGeometry
section

/-!
# Label multiplicities for products of bounded matrices
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Classical

variable {α : Type*} {a b c d : RatGroup} {M N r s k : ℝ} {F : Finset α}

theorem mag_flip (X Y : View) : mag (X-Y) = mag (Y-X) := by
  rw [←mag_neg (X-Y),neg_sub]

theorem inv_gap (a b : RatGroup) : mag (mat a⁻¹ - mat b⁻¹) = mag (mat a-mat b) := by
  rw [mat_inv,mat_inv,←adj_sub,mag_adjugate]

theorem mag_product (ha : mag (mat a) ≤ M) (hb : mag (mat b) ≤ N) :
    mag (mat (a*b)) ≤ 2*M*N := by
  rw [mat_mul]
  exact (mag_mul _ _).trans
    (by linarith [mul_le_mul ha hb (mag_nonneg _) ((mag_nonneg _).trans ha)])

theorem gap_product (ha : mag (mat a) ≤ M) (hd : mag (mat d) ≤ M)
    (hac : mag (mat a-mat c) ≤ r) (hbd : mag (mat b-mat d) ≤ s) :
    mag (mat (a*b)-mat (c*d)) ≤ 2*M*(r+s) := by
  rw [mat_mul,mat_mul,show mat a*mat b-mat c*mat d =
    mat a*(mat b-mat d)+(mat a-mat c)*mat d by noncomm_ring]
  have hm := (mag_nonneg _).trans ha
  have h₁ := mul_le_mul ha hbd (mag_nonneg _) hm
  have h₂ := mul_le_mul hac hd (mag_nonneg _) ((mag_nonneg _).trans hac)
  apply le_trans (mag_add _ _)
  linarith [mag_mul (mat a) (mat b-mat d),mag_mul (mat a-mat c) (mat d)]

theorem left_solve (ha : mag (mat a) ≤ M)
    (h : mag (mat (a*b)-mat (a*c)) ≤ r) : mag (mat b-mat c) ≤ 2*M*r :=
  (translate_distance ha _ _).trans (mul_le_mul_of_nonneg_left h
    (by linarith [mag_nonneg (mat a)]))

theorem right_solve (ha : mag (mat a) ≤ M)
    (h : mag (mat (b*a)-mat (c*a)) ≤ r) : mag (mat b-mat c) ≤ 2*M*r := by
  rw [←inv_gap] at h
  rw [mul_inv_rev,mul_inv_rev] at h
  rw [←inv_gap]
  exact left_solve (by rwa [mag_inv]) h

theorem image_diameter (f : α → RatGroup) (hr : 0 < r)
    (h : ∀ x ∈ F, ∀ y ∈ F, mag (mat (f x)-mat (f y)) ≤ k*r) :
    (F.image (fun x => label r (f x))).card ≤ cellBound k := by
  rcases F.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  rw [←nearby_card k (label r (f x))]
  apply card_le_card
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  exact near_cell hr (h _ hy _ hx)

theorem card_diameter (f : α → RatGroup) (hr : 0 < r)
    (hinj : Set.InjOn (fun x => label r (f x)) F)
    (h : ∀ x ∈ F, ∀ y ∈ F, mag (mat (f x)-mat (f y)) ≤ k*r) :
    F.card ≤ cellBound k :=
  (card_image_iff.mpr hinj).symm.le.trans (image_diameter f hr h)

def productLabel (r : ℝ) (x y : RatGroup) := label r (x*y)

theorem left_count (F : Finset α) (f : α → RatGroup) (hr : 0 < r)
    (ha : mag (mat a) ≤ M) (q : Address) :
    ((F.filter (fun x => productLabel r a (f x) = q)).image
      (fun x => label r (f x))).card ≤ cellBound (2*M) := by
  apply image_diameter f hr
  intro x hx y hy
  exact left_solve ha (same_cell hr ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)).le

theorem right_count (F : Finset α) (f : α → RatGroup) (hr : 0 < r)
    (ha : mag (mat a) ≤ M) (q : Address) :
    ((F.filter (fun x => productLabel r (f x) a = q)).image
      (fun x => label r (f x))).card ≤ cellBound (2*M) := by
  apply image_diameter f hr
  intro x hx y hy
  exact right_solve ha (same_cell hr ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)).le

def enlarge (k : ℝ) (Y : Finset Address) := Y.biUnion (nearby k)

theorem enlarge_card (k : ℝ) (Y : Finset Address) :
    (enlarge k Y).card ≤ Y.card * cellBound k := by
  unfold enlarge
  exact card_biUnion_le.trans (by simp [nearby_card])

theorem product_cover (hr : 0 < r) (ha : mag (mat a) ≤ M) (hd : mag (mat d) ≤ M)
    (hac : label r a = label r c) (hbd : label r b = label r d)
    {Y : Finset Address} (hy : productLabel r c d ∈ Y) :
    productLabel r a b ∈ enlarge (4*M) Y := by
  refine mem_biUnion.mpr ⟨_,hy,near_cell hr ?_⟩
  exact (gap_product ha hd (same_cell hr hac).le (same_cell hr hbd).le).trans
    (by ring_nf; exact le_rfl)

end Route.Flat
end
end

-- Source module FlatEnergy
section

/-!
# Finite cell energy and counting fibers

Weights are ordinary real cardinalities. The energy is kept
unnormalized throughout the extraction.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Classical

variable {α β γ : Type*}

def size (F : Finset α) : ℝ := (F.card:ℝ)

def fiber (F : Finset α) (f : α → β) (i : β) := F.filter (fun a => f a = i)

def weightAt (F : Finset α) (f : α → β) (i : β) := size (fiber F f i)

def massAt (F : Finset α) (f : α → β) (a : α) := weightAt F f (f a)

def energy (F : Finset α) (f : α → β) := ∑ a ∈ F, massAt F f a

variable {F G : Finset α} {I J : Finset β} {f : α → β} {i : β} {a : α}
  {A B : ℝ}

theorem size_nonneg (F : Finset α) : 0 ≤ size F := Nat.cast_nonneg _

theorem size_pos (h : F.Nonempty) : 0 < size F := by
  unfold size
  exact_mod_cast card_pos.mpr h

theorem size_mono (h : F ⊆ G) : size F ≤ size G := Nat.cast_le.mpr (card_le_card h)

theorem size_union (F G : Finset α) : size (F ∪ G) ≤ size F + size G := by
  unfold size
  exact_mod_cast card_union_le F G

theorem size_prod (F : Finset α) (I : Finset β) : size (F ×ˢ I) = size F * size I := by
  rw [size,size,size,card_product,Nat.cast_mul]

theorem size_img (F : Finset α) (f : α → β) : size (F.image f) ≤ size F :=
  Nat.cast_le.mpr card_image_le

theorem fiber_size (F : Finset α) (f : α → β) (I : Finset β)
    (h : ∀ a ∈ F, f a ∈ I) :
    ∑ i ∈ I, weightAt F f i = size F := by
  have h' : (∑ i ∈ I, ∑ _a ∈ F.filter (fun a => f a = i), (1:ℝ)) =
      ∑ _a ∈ F, (1:ℝ) := sum_fiberwise_of_maps_to h _
  simpa only [weightAt,size,fiber,sum_const,nsmul_eq_mul,mul_one] using h'

theorem fiber_image (F : Finset α) (f : α → β) :
    ∑ i ∈ F.image f, weightAt F f i = size F :=
  fiber_size F f _ (fun _ h => mem_image_of_mem _ h)

theorem weight_mono (h : F ⊆ G) (f : α → β) (i : β) : weightAt F f i ≤ weightAt G f i :=
  size_mono (filter_subset_filter _ h)

theorem fiber_bound (h : ∀ a ∈ F, f a ∈ I)
    (hw : ∀ i ∈ I, weightAt F f i ≤ A) : size F ≤ size I*A := by
  rw [←fiber_size F f I h]
  exact (sum_le_sum hw).trans (by rw [sum_const,nsmul_eq_mul,size])

theorem image_bound (F : Finset α) (f : α → β)
    (hw : ∀ a ∈ F, massAt F f a ≤ A) : size F ≤ size (F.image f)*A := by
  apply fiber_bound (fun _ ha => mem_image_of_mem f ha)
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact hw a ha

theorem mass_pos (ha : a ∈ F) (f : α → β) : 0 < massAt F f a :=
  size_pos ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩

theorem energy_sum (F : Finset α) (f : α → β) :
    energy F f = ∑ i ∈ F.image f, (weightAt F f i)^2 := by
  rw [energy,←sum_fiberwise_of_maps_to (g:=f)
    (t:=F.image f) (fun x (h : x ∈ F) => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ _a ∈ fiber F f i, weightAt F f i := by
      apply sum_congr rfl
      intro a ha
      rw [massAt,(mem_filter.mp ha).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,pow_two]; rfl

theorem energy_mono (h : F ⊆ G) (f : α → β) : energy F f ≤ energy G f := by
  unfold energy
  exact (sum_le_sum (fun a _ => weight_mono h f (f a))).trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => size_nonneg _))

theorem energy_lower (F : Finset α) (f : α → β) :
    size F^2 ≤ size (F.image f)*energy F f := by
  rw [energy_sum,←fiber_image F f]
  exact sq_sum_le_card_mul_sum_sq

end Route.Flat
end
end

-- Source module FlatRepresentatives
section

/-!
# Choosing one matrix in each retained cell

Each ordered pair of retained cells accounts for at most h^2 ordered
samples. The product cell of the representatives is allowed a fixed
enlargement to account for the choice of points in each cell.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Classical

variable {α : Type*} {F : Finset α} {f : α → RatGroup} {r M a h : ℝ}
  {E : Finset RatGroup} {Y : Finset Address}

def address (r : ℝ) (f : α → RatGroup) (x : α) := label r (f x)

def paired (r : ℝ) (f : α → RatGroup) (p : α × α) := productLabel r (f p.1) (f p.2)

def active (F : Finset α) (f : α → RatGroup) (r a h : ℝ) :=
  (F.image (address r f)).filter (fun i =>
    a ≤ weightAt F (address r f) i ∧ weightAt F (address r f) i ≤ h)

structure Representatives (F : Finset α) (f : α → RatGroup) (r a h : ℝ)
    (E : Finset RatGroup) : Prop where
  sub : E ⊆ F.image f
  inj : Set.InjOn (label r) E
  labels : E.image (label r) = active F f r a h

theorem select_reps (F : Finset α) (f : α → RatGroup) (r a h : ℝ) :
    ∃ E, Representatives F f r a h E := by
  have hh : Set.SurjOn (label r) ↑(F.image f) ↑(active F f r a h) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    exact ⟨f x,mem_image_of_mem _ hx,rfl⟩
  obtain ⟨E,hE,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hh
  exact ⟨E,hE,hi,he⟩

theorem Representatives.bounds (R : Representatives F f r a h E) {x : RatGroup} (hx : x ∈ E) :
    a ≤ weightAt F (address r f) (label r x) ∧ weightAt F (address r f) (label r x) ≤ h := by
  have h' := mem_image_of_mem (label r) hx
  rw [R.labels] at h'
  exact (mem_filter.mp h').2

theorem Representatives.high (R : Representatives F f r a h E) (hm : ∀ u ∈ F, mag (mat (f u)) ≤ M) :
    ∀ x ∈ E, mag (mat x) ≤ M := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (R.sub hx)
  exact hm u hu

theorem Representatives.total (R : Representatives F f r a h E) : size E*a ≤ size F := by
  have he : size E = size (active F f r a h) := by
    rw [←R.labels,size,size,card_image_iff.mpr R.inj]
  have htotal := fiber_size F (address r f) (F.image (address r f))
    (fun _ hx => mem_image_of_mem _ hx)
  rw [he,←htotal]
  calc
    _ = ∑ _i ∈ active F f r a h, a := by rw [sum_const,nsmul_eq_mul,size]
    _ ≤ ∑ i ∈ active F f r a h, weightAt F (address r f) i :=
      sum_le_sum (fun _ hi => (mem_filter.mp hi).2.1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => size_nonneg _)

def retained (F : Finset α) (f : α → RatGroup) (r a h : ℝ) (Y : Finset Address) :=
  (F ×ˢ F).filter fun p => a ≤ massAt F (address r f) p.1 ∧ massAt F (address r f) p.1 ≤ h ∧
    a ≤ massAt F (address r f) p.2 ∧ massAt F (address r f) p.2 ≤ h ∧ paired r f p ∈ Y

def edges (E : Finset RatGroup) (r : ℝ) (Y : Finset Address) :=
  (E ×ˢ E).filter fun p => productLabel r p.1 p.2 ∈ Y

theorem Representatives.find (R : Representatives F f r a h E) {x : α}
    (hx : x ∈ F) (hl : a ≤ massAt F (address r f) x) (hu : massAt F (address r f) x ≤ h) :
    ∃ b ∈ E, label r b = address r f x := by
  apply mem_image.mp
  rw [R.labels]
  exact mem_filter.mpr ⟨mem_image_of_mem _ hx,hl,hu⟩

theorem fiber_iff {β : Type*} {F : Finset α} {f : α → β} {x : α} {i : β} :
    x ∈ fiber F f i ↔ x ∈ F ∧ f x = i := mem_filter

set_option maxHeartbeats 500000 in
theorem Representatives.edge_bound (R : Representatives F f r a h E) (hr : 0 < r)
    (hm : ∀ u ∈ F, mag (mat (f u)) ≤ M) (Y : Finset Address) :
    size (retained F f r a h Y) ≤ size (edges E r (enlarge (4*M) Y))*h^2 := by
  let R' := edges E r (enlarge (4*M) Y)
  let Q := retained F f r a h Y
  let g := address r f
  let l := fun p : α × α => (g p.1,g p.2)
  let k := fun p : RatGroup × RatGroup => (label r p.1,label r p.2)
  have hm' := R.high hm
  have hmap (p : α × α) (hp : p ∈ Q) : l p ∈ R'.image k := by
    obtain ⟨hp,hx₁,hx₂,hy₁,hy₂,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨u,hu,hu'⟩ := R.find hx hx₁ hx₂
    obtain ⟨v,hv,hv'⟩ := R.find hy hy₁ hy₂
    have hc := product_cover hr (hm' _ hu) (hm _ hy) hu' hv' he
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hc⟩,
      Prod.ext hu' hv'⟩
  have hcnt (i : Address × Address) (hi : i ∈ R'.image k) : weightAt Q l i ≤ h^2 := by
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hi
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    have hsub : fiber Q l (k (u,v)) ⊆
        fiber F g (label r u) ×ˢ fiber F g (label r v) := by
      intro p hp
      obtain ⟨hp,he⟩ := fiber_iff.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨fiber_iff.mpr ⟨hx,congrArg Prod.fst he⟩,
          fiber_iff.mpr ⟨hy,congrArg Prod.snd he⟩⟩
    apply le_trans (size_mono hsub)
    rw [size_prod,pow_two]
    exact mul_le_mul (R.bounds hu).2 (R.bounds hv).2 (size_nonneg _)
      ((size_nonneg _).trans (R.bounds hu).2)
  exact (fiber_bound hmap hcnt).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (sq_nonneg _))

end Route.Flat
end
end
