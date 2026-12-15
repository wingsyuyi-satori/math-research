module

public import CoreGeometry
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith

@[expose] public section

-- Source module GrowthCount
section

/-!
# Fibers and equal-output pairs
-/

noncomputable section
namespace Route.Growth

open Finset

variable {X Y : Type*} [DecidableEq Y]

theorem fibers_real (S : Finset X) (f : X → Y) (T : Finset Y)
    (h : ∀ x ∈ S, f x ∈ T) :
    (S.card:ℝ) = ∑ y ∈ T, ((S.filter fun x => f x = y).card:ℝ) := by
  exact_mod_cast card_eq_sum_card_fiberwise h

theorem fibers_le (S : Finset X) (f : X → Y) (T : Finset Y)
    (h : ∀ x ∈ S, f x ∈ T) (r : ℝ)
    (hc : ∀ y ∈ T, ((S.filter fun x => f x = y).card:ℝ) ≤ r) :
    (S.card:ℝ) ≤ T.card*r := by
  rw [fibers_real S f T h]
  exact (sum_le_sum hc).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem image_fibers (S : Finset X) (f : X → Y) (r : ℝ)
    (hc : ∀ y ∈ S.image f, ((S.filter fun x => f x = y).card:ℝ) ≤ r) :
    (S.card:ℝ) ≤ (S.image f).card*r :=
  fibers_le S f _ (fun _ hx => mem_image_of_mem _ hx) _ hc

def equalPairs (S : Finset X) (f : X → Y) : Finset (X × X) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2

theorem mem_equalPairs {S : Finset X} {f : X → Y} {z : X × X} :
    z ∈ equalPairs S f ↔ (z.1 ∈ S ∧ z.2 ∈ S) ∧ f z.1 = f z.2 := by
  rw [equalPairs,mem_filter,mem_product]

theorem equal_count (S : Finset X) (f : X → Y) :
    ((equalPairs S f).card:ℝ) = ∑ y ∈ S.image f,
      ((S.filter fun x => f x = y).card:ℝ)^2 := by
  rw [fibers_real _ (fun z : X × X => f z.1) (S.image f)
    (fun _ hz => mem_image_of_mem _ (mem_equalPairs.mp hz).1.1)]
  refine sum_congr rfl fun y _ => ?_
  let A := S.filter fun x => f x = y
  have h : (equalPairs S f).filter (fun z => f z.1 = y) = A ×ˢ A := by
    ext z
    simp only [A,mem_product,mem_filter,mem_equalPairs]
    exact ⟨fun ⟨⟨⟨h₁,h₂⟩,he⟩,hy⟩ => ⟨⟨h₁,hy⟩,h₂,he.symm.trans hy⟩,
      fun ⟨⟨h₁,hy⟩,h₂,hz⟩ => ⟨⟨⟨h₁,h₂⟩,hy.trans hz.symm⟩,hy⟩⟩
  rw [h,card_product,Nat.cast_mul,sq]

theorem equal_lower (S : Finset X) (f : X → Y) :
    (S.card:ℝ)^2 ≤ ((S.image f).card:ℝ) * (equalPairs S f).card := by
  let b := fun y => ((S.filter fun x => f x = y).card:ℝ)
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (S.image f) (r:=b) (f:=fun _ => (1:ℝ))
    (g:=fun y => (b y)^2) (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
    (fun _ _ => by rw [one_mul])
  rw [equal_count,fibers_real S f (S.image f) (fun _ hx => mem_image_of_mem f hx)]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using h

end Route.Growth
end
end

-- Source module RealBall
section

/-!
# A single partition of the entire real group

The number of parts meeting a ball of radius 2^n is at most
2^21 times the square of its radius, even near the identity.
-/

noncomputable section
namespace Route.Arch

open Claim.IV Return Finset

variable {x y : Mat} {n k : ℕ}

theorem height_floor (x : Mat) : 1 ≤ 2*height x := by
  have h := height_mul x⁻¹ x
  rw [height_inv,inv_mul_cancel] at h
  have ht := (Core.height_integral
    (LU.Arithmetic.Greenberg.Denominator.clears_self
      LU.Arithmetic.Greenberg.Denominator.exact_one)).trans h
  nlinarith [height_pos x]

theorem height_power (x : Mat) : ∃ n : ℕ, height x ≤ 2^n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (height x) (by norm_num : (1:ℚ) < 2)
  exact ⟨n,hn.le⟩

def stage (x : Mat) : ℕ := Nat.find (height_power x)

theorem stage_height (x : Mat) : height x ≤ 2^(stage x) := Nat.find_spec (height_power x)

theorem stage_le (hx : height x ≤ 2^n) : stage x ≤ n := Nat.find_min' _ hx

theorem stage_lower (x : Mat) : (2:ℚ)^(stage x) ≤ 2*height x := by
  cases h : stage x with
  | zero => rw [pow_zero];exact height_floor x
  | succ n =>
    have hm : (2:ℚ)^n < height x := by
      by_contra! he
      have := stage_le he
      omega
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hm.le (by norm_num)

theorem stage_wide (x : Mat) : Wide (stage x) x := by
  have := height_pos x
  exact ⟨by linarith [stage_lower x],by linarith [stage_height x]⟩

def zone (x : Mat) := (stage x,bucket (stage x) x)

theorem zone_box (he : zone x = zone y) : Box (y⁻¹*x) := by
  have hx := stage_wide x
  obtain ⟨hj,hb⟩ := Prod.mk.inj he
  rw [hj] at hx hb
  exact quotient_box hx (stage_wide y) (code_inj hb)

theorem geometric (n : ℕ) : ∑ j ∈ range (n+1), (2:ℕ)^(2*j) ≤ 2*2^(2*n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.mul_succ,pow_add]
    omega

theorem zone_size (S : Finset Mat) (hs : ∀ x ∈ S, height x ≤ 2^n) :
    (S.image zone).card ≤ 2^21*2^(2*n) := by
  let F := fun j => ((S.filter (fun x => stage x = j)).image (bucket j)).image (Prod.mk j)
  have hsub : S.image zone ⊆ (range (n+1)).biUnion F := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    refine mem_biUnion.mpr ⟨stage x,mem_range.mpr (Nat.lt_succ_of_le (stage_le (hs x hx))),?_⟩
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩))
  have hh : ∀ j, (F j).card ≤ 2^20*2^(2*j) := by
    intro j
    refine card_image_le.trans (bucket_size _ ?_)
    intro x hx
    rw [←(mem_filter.mp hx).2]
    exact stage_wide x
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ j ∈ range (n+1), (2:ℕ)^20*2^(2*j) := sum_le_sum (fun j _ => hh j)
    _ = 2^20 * ∑ j ∈ range (n+1), (2:ℕ)^(2*j) := (mul_sum _ _ _).symm
    _ ≤ 2^20 * (2*2^(2*n)) := Nat.mul_le_mul_left _ (geometric n)
    _ = _ := by rw [←mul_assoc];rfl

end Route.Arch
end
end

-- Source module GrowthPairs
section

/-!
# Quotients of equal-zone pairs and the multiplier of a repeated quotient
-/

noncomputable section
namespace Route.Growth

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Core Finset

abbrev Sample := List Mat × Mat
abbrev Pair := Sample × Sample

variable {G : Subgroup Mat} {A : Finset Mat} {n m j D : ℕ}
  {x y : Sample} {r s : Pair} {S : Finset Sample}

def cell (x : Sample) := zone (point x)

def segment (i : ℕ) (x : Sample) := x.1.take i

def retained (S : Finset Sample) (j : ℕ) :=
  (equalPairs S cell).filter fun r => segment j r.1 ≠ segment j r.2

def deleted (S : Finset Sample) (j : ℕ) :=
  (equalPairs S cell).filter fun r => segment j r.1 = segment j r.2

def value (r : Pair) : Mat := (point r.2)⁻¹ * point r.1

def repeats (S : Finset Sample) (j : ℕ) := equalPairs (retained S j) value

def multiplier (z : Pair × Pair) := point z.2.1 * (point z.1.1)⁻¹

theorem kept (hr : r ∈ retained S j) :
    (r.1 ∈ S ∧ r.2 ∈ S) ∧ cell r.1 = cell r.2 ∧ segment j r.1 ≠ segment j r.2 :=
  ⟨(mem_equalPairs.mp (mem_filter.mp hr).1).1,
    (mem_equalPairs.mp (mem_filter.mp hr).1).2,(mem_filter.mp hr).2⟩

theorem split_pairs (S : Finset Sample) (j : ℕ) :
    ((equalPairs S cell).card:ℝ) = (retained S j).card + (deleted S j).card := by
  unfold retained deleted
  rw [add_comm,←Nat.cast_add]
  exact congrArg Nat.cast (card_filter_add_card_filter_not (fun z : Pair => segment j z.1 = segment j z.2)).symm

theorem sample_info (hx : x ∈ samples G A n m) :
    x.1.length = m ∧ Place.Letters A x.1 ∧ x.2 ∈ G ∧ Clears 1 x.2 ∧ Shell n x.2 := by
  obtain ⟨hw,hh⟩ := mem_product.mp hx
  obtain ⟨hl,ha⟩ := Place.mem_words_letters.mp hw
  exact ⟨hl,ha,mem_band.mp hh⟩

theorem point_inj (hc : Place.Code D A) (hd : 1 < D) :
    Set.InjOn point (↑(samples G A n m) : Set Sample) := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hd.ne'
  intro x hx y hy he
  obtain ⟨_,hl,_,hh,_⟩ := sample_info hx
  obtain ⟨_,hl',_,hh',_⟩ := sample_info hy
  obtain ⟨h₁,h₂⟩ := (hc.localCode p hp hp').unique_product hl hl' hh hh' he
  exact Prod.ext h₁ h₂

theorem point_mem (ha : ∀ x ∈ A, x ∈ G) (hx : x ∈ samples G A n m) : point x ∈ G := by
  obtain ⟨_,hl,hg,_⟩ := sample_info hx
  exact G.mul_mem (G.list_prod_mem fun _ h => ha _ (hl _ h)) hg

theorem point_exact (hc : Place.Code D A) (hx : x ∈ samples G A n m) :
    ExactDen (D^m) (point x) := by
  obtain ⟨hl,ha,_,hh,_⟩ := sample_info hx
  simpa only [hl,point] using hc.exact ha hh

theorem retained_value (hc : Place.Code D A) (ha : ∀ x ∈ A, x ∈ G)
    (hr : r ∈ retained (samples G A n m) j) :
    value r ∈ G ∧ Clears (D^(2*m)) (value r) ∧ Return.Box (value r) := by
  obtain ⟨⟨h₁,h₂⟩,he,_⟩ := kept hr
  refine ⟨G.mul_mem (G.inv_mem (point_mem ha h₂)) (point_mem ha h₁),?_,zone_box he⟩
  rw [two_mul,pow_add]
  exact clears_mul (clears_inv (clears_self (point_exact hc h₂)))
    (clears_self (point_exact hc h₁))

theorem multiplier_clears (hc : Place.Code D A) (hj : j ≤ m)
    {z : Pair × Pair} (hz : z ∈ repeats (samples G A n m) j) :
    Clears (D^(2*j)) (multiplier z) := by
  obtain ⟨⟨hr,hs⟩,he⟩ := mem_equalPairs.mp hz
  obtain ⟨⟨hx,hy⟩,_,hd⟩ := kept hr
  obtain ⟨⟨hx',hy'⟩,_⟩ := kept hs
  obtain ⟨lx,ax,_,cx,_⟩ := sample_info hx
  obtain ⟨ly,ay,_,cy,_⟩ := sample_info hy
  obtain ⟨lx',ax',_,cx',_⟩ := sample_info hx'
  obtain ⟨ly',ay',_,cy',_⟩ := sample_info hy'
  exact ((exact_den _).2 _).mpr
    (hc.multiplier_dvd ax ay ax' ay' lx ly lx' ly' cx cy cx' cy' hj hd he)

theorem multiplier_data {z : Pair × Pair} (hz : z ∈ repeats S j) :
    multiplier z * point z.1.1 = point z.2.1 ∧ multiplier z * point z.1.2 = point z.2.2 := by
  have he := (mem_equalPairs.mp hz).2
  refine ⟨by simp [multiplier],?_⟩
  have hx : point z.2.1 = point z.2.2 * value z.1 := by rw [he];simp [value]
  unfold multiplier
  rw [hx,value]
  simp [mul_assoc]

variable {P : Finset Pair} {b : ℝ}

theorem pair_count (F : Sample → Finset Sample)
    (hp : ∀ z ∈ P, z.1 ∈ S ∧ z.2 ∈ F z.1)
    (hf : ∀ x ∈ S, ((F x).card:ℝ) ≤ b) :
    (P.card:ℝ) ≤ S.card*b := by
  refine fibers_le P Prod.fst S (fun z hz => (hp z hz).1) _ ?_
  intro x hx
  refine le_trans ?_ (hf x hx)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    rw [←he]
    exact (hp z hz).2
  intro a ha b hb he
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

theorem deleted_upper (S : Finset Sample) (j : ℕ)
    (hf : ∀ x ∈ S, ((S.filter fun y =>
      zone (point y) = zone (point x) ∧ y.1.take j = x.1.take j).card:ℝ) ≤ b) :
    ((deleted S j).card:ℝ) ≤ S.card*b := by
  refine pair_count _ ?_ hf
  intro z hz
  obtain ⟨hz,hp⟩ := mem_filter.mp hz
  obtain ⟨⟨h₁,h₂⟩,he⟩ := mem_equalPairs.mp hz
  exact ⟨h₁,mem_filter.mpr ⟨h₂,he.symm,hp.symm⟩⟩

def copies (S : Finset Sample) (j : ℕ) (z : Mat) :=
  (repeats S j).filter fun y => multiplier y = z

theorem copies_inj (hinj : Set.InjOn point (↑S : Set Sample)) (j : ℕ) (z : Mat) :
    Set.InjOn Prod.fst (↑(copies S j z) : Set (Pair × Pair)) := by
  intro u hu v hv he
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  have h₁ := (kept (mem_equalPairs.mp hu).1.2).1
  have h₂ := (kept (mem_equalPairs.mp hv).1.2).1
  obtain ⟨hx,hy⟩ := multiplier_data hu
  have h := hu'.trans hv'.symm
  rw [h,he] at hx hy
  exact Prod.ext he (Prod.ext (hinj h₁.1 h₂.1 (hx.symm.trans (multiplier_data hv).1))
    (hinj h₁.2 h₂.2 (hy.symm.trans (multiplier_data hv).2)))

theorem copies_upper (hc : Place.Code D A) (hd : 1 < D) (z : Mat)
    (hf : ∀ x ∈ samples G A n m, (((samples G A n m).filter fun y =>
      zone (point y) = zone (point x)).card:ℝ) ≤ b) :
    ((copies (samples G A n m) j z).card:ℝ) ≤ (moves G A n m z).card * b := by
  let S := samples G A n m
  rw [←card_image_of_injOn (copies_inj (S:=S) (point_inj hc hd) j z)]
  refine pair_count (fun x => S.filter fun y => zone (point y) = zone (point x)) ?_
    (fun _ hx => hf _ (mem_filter.mp hx).1)
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_equalPairs.mp hy
  obtain ⟨⟨hx,hv⟩,heq,_⟩ := kept h₁
  refine ⟨mem_filter.mpr ⟨hx,?_⟩,mem_filter.mpr ⟨hv,heq.symm⟩⟩
  rw [←he,(multiplier_data hy).1]
  exact mem_image_of_mem _ (kept h₂).1.1

theorem point_height {u : ℕ}
    (hw : ∀ w ∈ Place.words A m, height w.prod ≤ 2^u)
    (hx : x ∈ samples G A n m) : height (point x) ≤ 2^(n+u+2) := by
  obtain ⟨hw',hh⟩ := mem_product.mp hx
  refine (height_mul x.1.prod x.2).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hw _ hw') (by norm_num))
    (mem_band.mp hh).2.2.2.le (height_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add,pow_add,pow_add]
  ring

theorem cell_count {u : ℕ} (hu : 10 ≤ u)
    (hw : ∀ w ∈ Place.words A m, height w.prod ≤ 2^u) :
    ((samples G A n m).image cell).card ≤ 2^(2*n+6*u) := by
  let S := samples G A n m
  have hs : ∀ y ∈ S.image point, height y ≤ 2^(n+u+2) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact point_height hw hx
  have hc := zone_size (S.image point) hs
  rw [image_image] at hc
  refine hc.trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem multiplier_stage {u : ℕ} (hu : 10 ≤ u)
    (hw : ∀ w ∈ Place.words A m, height w.prod ≤ 2^u)
    {z : Pair × Pair} (hz : z ∈ repeats (samples G A n m) j) :
    stage (multiplier z) ≤ 2*n+4*u := by
  obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_equalPairs.mp hz
  apply stage_le
  refine (height_mul _ _).trans ?_
  rw [height_inv]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (point_height hw (kept h₂).1.1) (by norm_num))
    (point_height hw (kept h₁).1.1) (height_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc,←pow_add,←pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Route.Growth
end
end

-- Source module GrowthDyad
section

/-!
# Real exponents with base two
-/

noncomputable section
namespace Route.Growth

def E (x : ℝ) : ℝ := (2:ℝ)^x

variable {x y : ℝ}

theorem Epos (x : ℝ) : 0 < E x := by unfold E;positivity

theorem Ezero : E 0 = 1 := Real.rpow_zero _
theorem Eone : E 1 = 2 := Real.rpow_one _

theorem Enat (n : ℕ) : (2:ℝ)^n = E n := (Real.rpow_natCast _ _).symm

theorem Eprod (x y : ℝ) : E x * E y = E (x+y) :=
  (Real.rpow_add (by norm_num : (0:ℝ) < 2) _ _).symm

theorem Epow (x : ℝ) (n : ℕ) : E x ^ n = E (x*n) :=
  (Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) _ _).symm

theorem Ele : E x ≤ E y ↔ x ≤ y := Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)

theorem Elt : E x < E y ↔ x < y := Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)

theorem Emono (h : x ≤ y) : E x ≤ E y := Ele.mpr h

theorem Esub (x y : ℝ) : E (x-y)*E y = E x := by rw [Eprod,sub_add_cancel]

theorem Etwice (x : ℝ) : E x + E x = E (x+1) := by rw [←Eprod,Eone,mul_two]

theorem Ecompare {c d : ℝ} (hc : 0 ≤ c) (hab : c ≤ d) (hxy : x ≤ y) :
    c * E x ≤ d * E y :=
  mul_le_mul hab (Emono hxy) (Epos x).le (hc.trans hab)

end Route.Growth
end
end

-- Source module GrowthScales
section

/-!
# Integer scales for the two counts

Only the common exponential base is sent to a large selected index.
The prefix length is rounded up, and the powers used to absorb the
number of shells are chosen before any matrices are sampled.
-/

noncomputable section
namespace Route.Growth

variable {J B k m n u H T C : ℕ}

def pad (J n : ℕ) := 2*(n/J+1)

def cut (k u : ℕ) := (32*u)/k+1

theorem rounded (hk : 0 < k) (v : ℕ) :
    v < k*(v/k+1) ∧ k*(v/k+1) ≤ v+k := by
  rw [Nat.mul_succ]
  have hl := Nat.mod_lt v hk
  have ht := Nat.mod_add_div v k
  omega

structure Padding (J n u : ℕ) : Prop where
  lower : 2*n ≤ J*u
  upper : J*u ≤ 4*n
  small : 100*u ≤ n
  terms : 3*n+1 ≤ 2^u

theorem padding (hJ : 400 ≤ J) (h : J*(3*J+1) ≤ n) : Padding J n (pad J n) := by
  have hj : 0 < J := by omega
  let t := n/J+1
  obtain ⟨h₁,h₂⟩ := rounded hj n
  have hc : 3*J+1 ≤ t := by
    have hv : 3*J+1 ≤ n/J := (Nat.le_div_iff_mul_le hj).mpr (by rwa [mul_comm])
    unfold t
    omega
  have h₃ : J ≤ n := (Nat.le_mul_of_pos_right J (by omega)).trans h
  have hr : J*pad J n = 2*(J*t) := by unfold pad t;ring
  change n < J*t at h₁
  change J*t ≤ n+J at h₂
  have h₄ : J*pad J n ≤ 4*n := by omega
  refine ⟨by omega,h₄,?_,?_⟩
  · have := Nat.mul_le_mul_right (pad J n) hJ
    omega
  · change 3*n+1 ≤ 2^(2*t)
    rw [two_mul,pow_add]
    have ht : t ≤ 2^t := Nat.lt_two_pow_self.le
    refine le_trans ?_ (Nat.mul_le_mul (hc.trans ht) ht)
    have hp : 1 ≤ t := by omega
    rw [add_mul,one_mul,mul_assoc]
    omega

theorem padding_big (hJ : 0 < J) {M : ℕ} (h : J*M ≤ n) : M ≤ pad J n := by
  have h' : M ≤ n/J := (Nat.le_div_iff_mul_le hJ).mpr (by rwa [mul_comm])
  unfold pad
  omega

theorem length_bounds (hp : Padding J n u) (hk : 0 < k) (hk' : k ≤ u) (hm : n ≤ k*m) :
    32*u ≤ k*cut k u ∧ k*cut k u ≤ 33*u ∧ 2*cut k u ≤ m := by
  obtain ⟨hl,hr⟩ := rounded hk (32*u)
  change 32*u < k*cut k u at hl
  change k*cut k u ≤ 32*u+k at hr
  refine ⟨hl.le,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [mul_left_comm]
  have := hp.small
  omega

theorem word_room (hp : Padding J n u) (hJ : 0 < J) (hk : 0 < k)
    (hk' : (H+1)*B*J ≤ k) (hm : k*m ≤ B*n) : (H+1)*m ≤ u := by
  apply Nat.le_of_mul_le_mul_left _ hJ
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ = (H+1)*J*(k*m) := by ring
    _ ≤ (H+1)*J*(B*n) := Nat.mul_le_mul_left _ hm
    _ = (H+1)*B*J*n := by ring
    _ ≤ k*n := Nat.mul_le_mul_right _ hk'
    _ ≤ k*(J*u) := Nat.mul_le_mul_left _ (by have := hp.lower;omega)

theorem power_room (hp : Padding J n u) (hm : k*m ≤ B*n) :
    2*k*(2*m) ≤ u*(4*B*J) := by
  calc
    _ = 4*(k*m) := by ring
    _ ≤ 4*(B*n) := Nat.mul_le_mul_left _ hm
    _ ≤ 4*(B*(J*u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := hp.lower;omega))
    _ = _ := by ring

theorem den_room (hk : k*cut k u ≤ 33*u) : T*k*(2*cut k u) ≤ 66*T*u := by
  calc
    _ = 2*T*(k*cut k u) := by ring
    _ ≤ 2*T*(33*u) := Nat.mul_le_mul_left _ hk
    _ = _ := by ring

def lossRate (J : ℕ) : ℝ := 1/(J:ℝ)

def margin (a : ℝ) := min (2*(a-1)^2) (2-a)

theorem choose_scale {α : ℝ} (ha : 1 < α) (hb : α < 2) (C T : ℕ) :
    ∃ J : ℕ, 400 ≤ J ∧ 0 < lossRate J ∧ α+lossRate J < 2 ∧
      4*(66*(C:ℝ)*T+100) < margin (α+lossRate J)*J := by
  let w := min (2*(α-1)^2) ((2-α)/2)
  have ht : 0 < α-1 := by linarith
  have hw : 0 < w := lt_min (by positivity) (by linarith)
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 400 (4*(66*(C:ℝ)*T+100)/w))
  obtain ⟨hj,hj'⟩ := max_lt_iff.mp hJ
  have hpos : 0 < (J:ℝ) := by linarith
  have h₁ := (div_lt_iff₀ hw).mp hj'
  have he : 0 < lossRate J := by unfold lossRate; positivity
  have h₂ : lossRate J < w := by
    apply (div_lt_iff₀ hpos).mpr
    rw [mul_comm]
    nlinarith [show 0 ≤ (C:ℝ)*T by positivity]
  have h₃ : w ≤ (2-α)/2 := min_le_right _ _
  have h₄ : w ≤ margin (α+lossRate J) := by
    apply le_min _ (by linarith)
    exact (show w ≤ 2*(α-1)^2 from min_le_left _ _).trans
      (by nlinarith [mul_pos he ht])
  refine ⟨J,by exact_mod_cast hj.le,he,by linarith,?_⟩
  rw [mul_comm (J:ℝ)] at h₁
  exact h₁.trans_le (mul_le_mul_of_nonneg_right h₄ hpos.le)

theorem rate_room (hp : Padding J n u) (hJ : 0 < J) :
    2*lossRate J*(n:ℝ) ≤ u := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have h : 2*(n:ℝ) ≤ (J:ℝ)*u := by exact_mod_cast hp.lower
  unfold lossRate
  rw [show 2*(1/(J:ℝ))*n = (2*n)/(J:ℝ) by ring,div_le_iff₀ hj,mul_comm (u:ℝ)]
  exact h

theorem no_room {a : ℝ} {d : ℕ} (hp : Padding J n u) (hn : 0 < n) (hJ : 0 < J)
    (hm : 4*(66*(C:ℝ)*T+100) < margin a*J) (hd : d ≤ 66*T*u) :
    (C:ℝ)*d + 86*u < margin a*n := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : (J:ℝ)*u ≤ 4*n := by exact_mod_cast hp.upper
  have hd' : (d:ℝ) ≤ 66*(T:ℝ)*u := by exact_mod_cast hd
  apply lt_of_mul_lt_mul_left _ hj.le
  calc
    _ ≤ (J:ℝ)*(C*(66*(T:ℝ)*u) + 86*u) := by gcongr
    _ ≤ (66*(C:ℝ)*T+100)*(J*u) := by nlinarith [show 0 ≤ (J:ℝ)*u by positivity]
    _ ≤ (66*(C:ℝ)*T+100)*(4*n) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 4*(66*(C:ℝ)*T+100)*n := by ring
    _ < margin a*J*n := mul_lt_mul_of_pos_right hm hn'
    _ = _ := by ring

end Route.Growth
end
end

-- Source module CoreMinimal
section

/-!
# A minimal obstruction in a fixed tiny real interval

A hypothetical failure can be chosen to have the fewest denominator
primes among positive failures in (0,1/1024). A missing prime at a
small nonzero lower left entry would produce a strictly smaller failure
by transport through a square. This gives separation at every place.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg Claim.Packing LU.Arithmetic LU.Parabolic
open LU.Arithmetic.Propagation LU.Arithmetic.Greenberg.Denominator Arch

variable {q r : ℚ} {x y : Mat} {p D : ℕ}

def Failure (q : ℚ) : Prop :=
  0 < q ∧ q < 1/1024 ∧ 1 < q.den ∧ ¬ fractional q

structure Least (q : ℚ) : Prop where
  bad : Failure q
  minimal : ∀ r : ℚ, Failure r → q.den.primeFactors.card ≤ r.den.primeFactors.card

theorem interval_of_no_failure (h : ∀ q : ℚ, Failure q → False) : Interval := by
  apply (Certified.IV.interval_iff.trans arithmetic_iff_shifts).mpr
  apply (square_window_iff (a := 0) (b := 1/32) le_rfl (by norm_num) (by norm_num) 0).mpr
  intro x hx hl hex
  by_contra hf
  exact h (x^2) ⟨by positivity,by nlinarith,Certified.Greenberg.den_gt
    (abs_pos.mpr (by positivity)) (by rw [abs_of_nonneg (sq_nonneg _)];nlinarith),hf⟩

theorem minimal_failure (h : ¬ Interval) : ∃ q : ℚ, Least q := by
  classical
  have hex : ∃ n : ℕ, ∃ q : ℚ, Failure q ∧ q.den.primeFactors.card = n := by
    by_contra hn
    exact h (interval_of_no_failure fun q hq => hn ⟨_,q,hq,rfl⟩)
  obtain ⟨q,hq,he⟩ := Nat.find_spec hex
  exact ⟨q,hq,fun r hr => he.le.trans (Nat.find_min' hex ⟨r,hr,rfl⟩)⟩

theorem Least.interior (h : Least q) : Interior q := by
  have ht := h.bad
  rw [Interior,abs_of_pos ht.1]
  exact ⟨ht.1,ht.2.1.trans (by norm_num),ht.2.2.1⟩

theorem Least.rigid (h : Least q) : Rigid (Γ q) :=
  Greenberg.Packing.rigid h.bad.2.2.1
    (mt (Certified.Greenberg.arithmetic_iff h.bad.1.ne' h.bad.2.2.1).mp h.bad.2.2.2)

theorem Least.square (h : Least q) (hx : x ∈ Γ q)
    (hc : x.val 1 0 ≠ 0) (hl : |x.val 1 0| < 1/32) : Failure ((x.val 1 0)^2) := by
  have hl' : (x.val 1 0)^2 < 1/1024 := by nlinarith [abs_nonneg (x.val 1 0),sq_abs (x.val 1 0)]
  refine ⟨sq_pos_of_ne_zero hc,hl',Certified.Greenberg.den_gt (abs_pos.mpr (pow_ne_zero 2 hc))
    ?_,fun hf => h.bad.2.2.2 (fractional_square hx hc hf)⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hl'.trans (by norm_num)

theorem Least.small_zero (h : Least q) (hx : x ∈ Γ q) (hc : Clears D x)
    (hd : D ≠ 0) (hs : D.primeFactors ⊆ q.den.primeFactors)
    (hp : p ∈ q.den.primeFactors) (hz : Place.e p x = 0) (hl : |x.val 1 0| < 1/32) :
    x.val 1 0 = 0 := by
  by_contra hne
  have hmin := h.minimal _ (h.square hx hne hl)
  rw [Rat.den_pow,Nat.primeFactors_pow _ (by decide : 2 ≠ 0)] at hmin
  have hdiv := clear_iff.mp (clears_self (exact_den x)) 1 0
  have hsub : (x.val 1 0).den.primeFactors ⊆ q.den.primeFactors :=
    (Nat.primeFactors_mono (clear_iff.mp hc 1 0) hd).trans hs
  have he := Finset.eq_of_subset_of_card_le hsub hmin
  rw [←he] at hp
  obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hp
  have ht := (Nat.Prime.dvd_iff_one_le_factorization hp' (exact_den x).1.ne').mp (hd'.trans hdiv)
  change 1 ≤ Place.e p x at ht
  rw [hz] at ht
  omega

end Route.Core
end
end
