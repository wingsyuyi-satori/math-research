module

public import GrowthAlphabet

@[expose] public section

-- Source module RealOverlap
section

/-!
# Bounded first-factor ambiguity

Two products of large height with comparable first factors determine
these factors up to a bounded integral quotient. A two-by-two minor
identity gives this directly without a projective ping-pong construction.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Matrix.SpecialLinearGroup

variable {x y u v z : Mat} {n : ℕ} {K : ℚ}

theorem mixed_minor (u z : Mat) (k l a j : Idx) :
    |z.val k l*u.val a j-z.val a l*u.val k j| ≤ height (z⁻¹*u) := by
  by_cases h : k = a
  · subst a
    rw [sub_self,abs_zero]
    exact height_nonneg _
  have he : |z.val k l*u.val a j-z.val a l*u.val k j| =
      |(z⁻¹*u).val (1-l) j| := by
    rw [coe_mul,coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases k <;> fin_cases l <;> fin_cases a
    all_goals try exact (h rfl).elim
    all_goals norm_num
    all_goals first | (congr 1;ring1) | (rw [←abs_neg (z.val _ _*_ - _)];congr 1;ring1)
  exact he.trans_le (entry_le _ _ _)

theorem quotient_minor (x u z : Mat) (i j k l : Idx) :
    |z.val k l*(x⁻¹*u).val i j - (x⁻¹*z).val i l*u.val k j| ≤
      2*height x*height (z⁻¹*u) := by
  have h (a : Idx) : |(x⁻¹).val i a*(z.val k l*u.val a j-z.val a l*u.val k j)| ≤
      height x*height (z⁻¹*u) := by
    rw [abs_mul]
    exact mul_le_mul ((entry_le x⁻¹ _ _).trans_eq (height_inv x))
      (mixed_minor _ _ _ _ _ _) (abs_nonneg _) (height_nonneg _)
  rw [coe_mul,coe_mul,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  let f := fun a : Idx => (x⁻¹).val i a*(z.val k l*u.val a j-z.val a l*u.val k j)
  exact (show _ = |f 0+f 1| by unfold f;congr 1;ring).trans_le
    ((abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans (by linarith)))

theorem quotient_height (x u z : Mat) :
    height z*height (x⁻¹*u) ≤
      2*height x*height (z⁻¹*u) + height (x⁻¹*z)*height u := by
  obtain ⟨i,j,hi⟩ := max_entry (x⁻¹*u)
  obtain ⟨k,l,hk⟩ := max_entry z
  have h := quotient_minor x u z i j k l
  have h' : |(x⁻¹*z).val i l*u.val k j| ≤ height (x⁻¹*z)*height u := by
    rw [abs_mul]
    exact mul_le_mul (entry_le _ _ _) (entry_le _ _ _) (abs_nonneg _) (height_nonneg _)
  rw [←hk,←hi,←abs_mul]
  have hr := abs_sub_le (z.val k l*(x⁻¹*u).val i j) ((x⁻¹*z).val i l*u.val k j) 0
  rw [sub_zero,sub_zero] at hr
  exact hr.trans (add_le_add h h')

def Good (K : ℚ) (x z : Mat) : Prop :=
  height x * height (x⁻¹*z) ≤ 10*K*height z

theorem linked_good (x w y : Mat) (hw : height w ≤ K)
    (he : height x * height y ≤ 5*height (x*w*y)) : Good K x (x*w*y) := by
  have hk := (height_pos _).trans_le hw
  unfold Good
  rw [←mul_assoc x⁻¹,inv_mul_cancel_left]
  calc
    _ ≤ height x*(2*K*height y) := mul_le_mul_of_nonneg_left
      ((height_mul w y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by norm_num)) (height_nonneg _))) (height_nonneg _)
    _ = 2*K*(height x*height y) := by ring
    _ ≤ 2*K*(5*height (x*w*y)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem ambiguity (hx : Shell n x) (hu : Shell n u) (hx' : Good K x z) (hu' : Good K u z) :
    height (x⁻¹*u) ≤ 60*K := by
  have h₁ : height x ≤ 2*height u := by
    have h := hx.2
    rw [pow_succ] at h
    linarith [hu.1]
  have h₂ : height u ≤ 2*height x := by
    have h := hu.2
    rw [pow_succ] at h
    linarith [hx.1]
  apply le_of_mul_le_mul_left _ (height_pos z)
  refine (quotient_height x u z).trans ?_
  rw [show height (z⁻¹*u) = height (u⁻¹*z) by
    rw [←height_inv (z⁻¹*u),mul_inv_rev,inv_inv]]
  have a := mul_le_mul_of_nonneg_right h₁ (height_nonneg (u⁻¹*z))
  have b := mul_le_mul_of_nonneg_left h₂ (height_nonneg (x⁻¹*z))
  unfold Good at hx' hu'
  linarith only [a,b,hx',hu']

end Route.Core
end
end

-- Source module RealGrowth
section

/-!
# Multiplication of an integral shell by a whole ball

A uniform shift in the height scale and a uniform bound on the
multiplicity suffice for all powers of a good shell.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Finset

variable {G : Subgroup Mat} {q : ℚ} {n m a b K : ℕ} {x y : Mat}

def ball (G : Subgroup Mat) (n : ℕ) : Finset Mat := by
  classical
  exact (compact (2^n)).filter (fun x => x ∈ G)

theorem mem_ball : x ∈ ball G n ↔ x ∈ G ∧ Clears 1 x ∧ height x ≤ 2^n := by
  classical
  rw [ball,mem_filter,mem_compact]
  push_cast
  tauto

theorem ball_mono (G : Subgroup Mat) (h : n ≤ m) : ball G n ⊆ ball G m := by
  intro x hx
  obtain ⟨hg,hc,hh⟩ := mem_ball.mp hx
  exact mem_ball.mpr ⟨hg,hc,hh.trans (pow_le_pow_right₀ (by norm_num) h)⟩

theorem ball_pos (G : Subgroup Mat) (n : ℕ) : 1 ≤ (ball G n).card := by
  apply card_pos.mpr
  refine ⟨1,mem_ball.mpr ⟨G.one_mem,clears_self exact_one,?_⟩⟩
  rw [show height 1 = 1 by norm_num [height]]
  exact one_le_pow₀ (by norm_num)

def link (hq : q ≠ 0) (r : Mat × Mat) := (link_exists hq r.1 r.2).choose

def joined (hq : q ≠ 0) (r : Mat × Mat) := r.1*link hq r*r.2

theorem link_data (hq : q ≠ 0) (r : Mat × Mat) :
    link hq r ∈ links q ∧ height r.1*height r.2 ≤ 5*height (joined hq r) :=
  (link_exists hq r.1 r.2).choose_spec

def LinkBound (q : ℚ) (K : ℕ) := ∀ w ∈ links q, height w ≤ K

theorem link_bound (q : ℚ) : ∃ K : ℕ, LinkBound q K := by
  have hn : (links q).Nonempty := ⟨1,by simp [links]⟩
  obtain ⟨w,_,hw⟩ := exists_max_image _ height hn
  obtain ⟨K,hK⟩ := exists_nat_gt (height w)
  exact ⟨K,fun x hx => (hw x hx).trans hK.le⟩

theorem joined_mem (hq : q ≠ 0) (hk : LinkBound q K) (ha : 8*K ≤ 2^a)
    (r : Mat × Mat) (hr : r ∈ band (Γ q) n ×ˢ ball (Γ q) m) :
    joined hq r ∈ ball (Γ q) (n+a+m) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hr
  obtain ⟨h₁,h₂,h₃⟩ := mem_band.mp hx
  obtain ⟨h₄,h₅,h₆⟩ := mem_ball.mp hy
  have hw := (link_data hq r).1
  obtain ⟨hg,hc⟩ := link_integral hw
  refine mem_ball.mpr ⟨(Γ q).mul_mem ((Γ q).mul_mem h₁ hg) h₄,
    integral_mul (integral_mul h₂ hc) h₅,?_⟩
  have ha' : 8*(K:ℚ) ≤ 2^a := by exact_mod_cast ha
  have hh : height (r.1*link hq r) ≤ 2*2^(n+1)*K := by
    exact (height_mul _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left h₃.2.le (by norm_num)) (hk _ hw)
      (height_nonneg _) (by positivity))
  calc
    _ ≤ 2*(2*2^(n+1)*(K:ℚ))*2^m := (height_mul _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hh (by norm_num)) h₆ (height_nonneg _) (by positivity))
    _ = 2^n*(8*(K:ℚ))*2^m := by rw [pow_succ];ring
    _ ≤ 2^n*2^a*2^m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha'
      (by positivity)) (by positivity)
    _ = _ := by rw [←pow_add,←pow_add]

theorem joined_card (hq : q ≠ 0) (hk : LinkBound q K) (n m : ℕ) :
    (band (Γ q) n).card*(ball (Γ q) m).card ≤
      ((compact (60*K)).card*(links q).card)*
        ((band (Γ q) n ×ˢ ball (Γ q) m).image (joined hq)).card := by
  rw [←card_product,←card_product]
  refine fiber_bound _ (joined hq) _ (fun r s => (r.1⁻¹*s.1,link hq s)) ?_ ?_
  · intro r hr s hs he
    obtain ⟨_,h₁,h₂⟩ := mem_band.mp (mem_product.mp hr).1
    obtain ⟨_,h₃,h₄⟩ := mem_band.mp (mem_product.mp hs).1
    have good (u : Mat × Mat) : Good K u.1 (joined hq u) :=
      linked_good _ _ _ (hk _ (link_data hq u).1) (link_data hq u).2
    refine mem_product.mpr ⟨mem_compact.mpr
      ⟨integral_mul (clears_inv h₁) h₃,?_⟩,(link_data hq s).1⟩
    push_cast
    exact ambiguity h₂ h₄ (good r) (he.symm ▸ good s)
  · intro r s u he hf
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hf
    have h₃ : s.1 = u.1 := mul_left_cancel h₁
    unfold joined at he
    rw [h₃,h₂] at he
    exact Prod.ext h₃ (mul_left_cancel he)

def RealProduct (G : Subgroup Mat) (a : ℕ) : Prop :=
  ∀ n m : ℕ, (band G n).card * (ball G m).card ≤ 2^a * (ball G (n+a+m)).card

theorem real_product (hq : q ≠ 0) : ∃ a : ℕ, 0 < a ∧ RealProduct (Γ q) a := by
  obtain ⟨K,hk⟩ := link_bound q
  let a := 8*K+(compact (60*K)).card*(links q).card+1
  have hle : a < 2^a := Nat.lt_two_pow_self
  have ha : 8*K ≤ 2^a := le_trans (by unfold a;omega : 8*K ≤ a) hle.le
  have hb : (compact (60*K)).card*(links q).card ≤ 2^a :=
    le_trans (by unfold a;omega : _ ≤ a) hle.le
  refine ⟨a,by unfold a;omega,?_⟩
  intro n m
  refine (joined_card hq hk n m).trans (Nat.mul_le_mul hb (card_le_card ?_))
  intro z hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  exact joined_mem hq hk ha r hr

end Route.Core
end
end

-- Source module SpecMoveCover
section

/-!
Fix a left multiplier z. If z w h = v k, set g = k h⁻¹. Then the
word w and the integral element h satisfy independent restrictions
for this g. The union is an upper bound even with repeated products.
-/

noncomputable section
namespace Route.Growth

open Arch Core Finset
open LU.Arithmetic.Greenberg.Denominator
open scoped Classical

variable {G : Subgroup Mat} {A : Finset Mat} {n m u : ℕ} {z g : Mat}

def movers (G : Subgroup Mat) (z : Mat) (u : ℕ) :=
  (ball G (stage z+3*u)).filter fun g => (2:ℚ)^stage z ≤ height g * 2^(3*u)

def moveWords (A : Finset Mat) (m u : ℕ) (z g : Mat) :=
  (Place.words A m).filter fun w => height (z*w.prod*g⁻¹) ≤ 2^u

def moveShell (G : Subgroup Mat) (n : ℕ) (g : Mat) :=
  (band G n).filter fun h => g*h ∈ band G n

theorem word_sandwich (hu : 10 ≤ u) {x y : Mat} (hx : height x ≤ 2^u)
    (hy : height y ≤ 2^u) (z : Mat) : 2*height (x*z*y) ≤ height z * 2^(3*u) := by
  have h := (height_mul x z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (height_nonneg _))
  calc
    _ ≤ 2 * (2 * (2*2^u*height z)*2^u) := mul_le_mul_of_nonneg_left
      ((height_mul _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left h (by norm_num)) hy (height_nonneg _)
        (by have := height_nonneg z; positivity))) (by norm_num)
    _ = height z * 2^(3+u+u) := by rw [pow_add,pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
      (height_nonneg _)

theorem mover_mem (hu : 10 ≤ u) {w v h k : Mat} (hw : height w ≤ 2^u)
    (hv : height v ≤ 2^u) (hh : h ∈ band G n) (hk : k ∈ band G n)
    (he : z*(w*h) = v*k) : k*h⁻¹ ∈ movers G z u := by
  have eg : v⁻¹*z*w = k*h⁻¹ := by
    have he' : v⁻¹*z*w*h = k*h⁻¹*h := by
      simp only [mul_assoc,he,inv_mul_cancel_left,inv_mul_cancel,mul_one]
    exact mul_right_cancel he'
  have ez : v*(k*h⁻¹)*w⁻¹ = z := by
    rw [←eg,←mul_assoc v, mul_inv_cancel_left,mul_inv_cancel_right]
  obtain ⟨h₁,h₂,_⟩ := mem_band.mp hh
  obtain ⟨h₃,h₄,_⟩ := mem_band.mp hk
  refine mem_filter.mpr ⟨mem_ball.mpr ⟨G.mul_mem h₃ (G.inv_mem h₁),
    integral_mul h₄ (clears_inv h₂),?_⟩,?_⟩
  · have hg := word_sandwich hu (show height v⁻¹ ≤ 2^u by rw [height_inv];exact hv) hw z
    rw [eg] at hg
    rw [pow_add]
    exact (show height (k*h⁻¹) ≤ 2*height (k*h⁻¹) by linarith [height_nonneg (k*h⁻¹)]).trans
      (hg.trans (mul_le_mul_of_nonneg_right (stage_height z) (by positivity)))
  · have hg := word_sandwich hu hv (show height w⁻¹ ≤ 2^u by rw [height_inv];exact hw) (k*h⁻¹)
    rw [ez] at hg
    exact (stage_lower z).trans hg

theorem moves_cover (hu : 10 ≤ u) (hw : ∀ w ∈ Place.words A m, height w.prod ≤ 2^u)
    (z : Mat) :
    moves G A n m z ⊆ (movers G z u).biUnion fun g =>
      moveWords A m u z g ×ˢ moveShell G n g := by
  rintro ⟨w,h⟩ hx
  obtain ⟨hh,hy⟩ := mem_filter.mp hx
  obtain ⟨⟨v,k⟩,hk,he⟩ := mem_image.mp hy
  obtain ⟨h₁,h₂⟩ := mem_product.mp hh
  obtain ⟨h₃,h₄⟩ := mem_product.mp hk
  change v.prod*k = z*(w.prod*h) at he
  refine mem_biUnion.mpr ⟨k*h⁻¹,mover_mem hu (hw _ h₁) (hw _ h₃) h₂ h₄ he.symm,
    mem_product.mpr ⟨mem_filter.mpr ⟨h₁,?_⟩,mem_filter.mpr ⟨h₂,?_⟩⟩⟩
  · have hw' : z*w.prod*(k*h⁻¹)⁻¹ = v.prod := by
      rw [mul_inv_rev,inv_inv,←mul_assoc,mul_assoc z,←he,mul_inv_cancel_right]
    rw [hw']
    exact hw _ h₃
  · rw [inv_mul_cancel_right]
    exact h₄

theorem slab_width (hn : 100*u ≤ n) (hz : stage z ≤ 2*n+4*u)
    (hg : g ∈ movers G z u) :
    height z * height g⁻¹ ≤ 2^u * 2^(6*n) := by
  rw [height_inv]
  have hu' := (mem_ball.mp (mem_filter.mp hg).1).2.2
  refine (mul_le_mul (stage_height z) hu' (height_nonneg _) (by positivity)).trans ?_
  rw [←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Route.Growth
end
end

-- Source module SpecMoveScale
section

/-! The three factors for a fixed left multiplier. The word and
shell bounds use both lower estimates for the translated height. -/

noncomputable section
namespace Route.Growth

open Arch Core Finset

variable {G : Subgroup Mat} {A : Finset Mat} {n m u : ℕ} {z g : Mat} {ε a : ℝ}

theorem movers_bound (ha' : a ≤ 2)
    (hb : ∀ r : ℕ, ((ball G r).card:ℝ) ≤ (2:ℝ)^u*(2:ℝ)^(a*(r:ℝ))) (z : Mat) :
    ((movers G z u).card:ℝ) ≤ (2:ℝ)^(7*(u:ℝ)+a*(stage z:ℝ)) := by
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ((hb _).trans ?_)
  rw [←Real.rpow_natCast (2:ℝ) u,←Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α:=ℝ) u)]

theorem mover_large (hg : g ∈ movers G z u) :
    (2:ℝ)^(stage z:ℝ) ≤ (height g:ℝ) * 2^(3*(u:ℝ)) := by
  rw [show 3*(u:ℝ) = ((3*u:ℕ):ℝ) by simp,Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast (mem_filter.mp hg).2

theorem moveWords_bound (hu : 10 ≤ u) (hn : 100*u ≤ n) (he : ε*(n:ℝ) ≤ u)
    (hs : Slab A ε n m) (hz : stage z ≤ 2*n+4*u) (hg : g ∈ movers G z u) :
    ((moveWords A m u z g).card:ℝ) ≤
      (A.card:ℝ)^m * (2:ℝ)^(6*(u:ℝ)-2*(stage z:ℝ)) := by
  have h₁ : (2:ℝ)^(stage z:ℝ) ≤ (height z:ℝ)*2^(u:ℝ) := by
    rw [Real.rpow_natCast,Real.rpow_natCast]
    have hh : (2:ℚ)^(stage z) ≤ height z*2^u := by
      rw [mul_comm]
      refine (stage_lower z).trans (mul_le_mul_of_nonneg_right ?_ (height_nonneg _))
      exact le_self_pow₀ (by norm_num) (by omega)
    exact_mod_cast hh
  have h₂ : (2:ℝ)^(stage z:ℝ) ≤ (height g⁻¹:ℝ)*2^(3*(u:ℝ)) := by
    rw [height_inv]; exact mover_large hg
  have h₃ : ((moveWords A m u z g).card:ℝ) * (height z:ℝ) * (height g⁻¹:ℝ) ≤
      (A.card:ℝ)^m * (2:ℝ)^(u:ℝ) * 2^(u:ℝ) := by
    refine (hs m le_rfl (by omega) z g⁻¹ (2^u) (by positivity) (slab_width hn hz hg)).trans ?_
    rw [Rat.cast_pow,Rat.cast_ofNat]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
      (by positivity) (by positivity)
    rw [Real.rpow_natCast]
  have hq : (0:ℝ) < height z := by exact_mod_cast height_pos _
  apply le_of_mul_le_mul_right _
    (by positivity : 0 < (2:ℝ)^(stage z:ℝ) * (2:ℝ)^(stage z:ℝ))
  calc
    _ ≤ ((moveWords A m u z g).card:ℝ) *
        (((height z:ℝ)*2^(u:ℝ)) * ((height g⁻¹:ℝ)*2^(3*(u:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity)
    _ = (((moveWords A m u z g).card:ℝ)*(height z:ℝ)*(height g⁻¹:ℝ)) *
        (2^(u:ℝ)*2^(3*(u:ℝ))) := by ring
    _ ≤ ((A.card:ℝ)^m * (2:ℝ)^(u:ℝ) * 2^(u:ℝ))*(2^(u:ℝ)*2^(3*(u:ℝ))) :=
      mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by
      simp only [mul_assoc]
      simp only [←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 2
      ring

theorem moveShell_ball (ha' : a ≤ 2) (hu : 10 ≤ u)
    (hb : ∀ r : ℕ, ((ball G r).card:ℝ) ≤ (2:ℝ)^u*(2:ℝ)^(a*(r:ℝ))) (g : Mat) :
    ((moveShell G n g).card:ℝ) ≤ (2:ℝ)^(4*(u:ℝ)+a*(n:ℝ)) := by
  have hsub : moveShell G n g ⊆ ball G (n+1) := by
    intro h hh
    obtain ⟨h₁,h₂,h₃⟩ := mem_band.mp (mem_filter.mp hh).1
    exact mem_ball.mpr ⟨h₁,h₂,h₃.2.le⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((hb _).trans ?_)
  rw [←Real.rpow_natCast (2:ℝ) u,←Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [show (10:ℝ) ≤ u by exact_mod_cast hu]

theorem moveShell_disk (hc : (2:ℕ)^40 * (compact 4).card ≤ 2^u)
    (hg : g ∈ movers G z u) (n : ℕ) :
    ((moveShell G n g).card:ℝ) ≤ (2:ℝ)^(4*(u:ℝ)+(2*(n:ℝ)-(stage z:ℝ))) := by
  have hc' : (2:ℝ)^40 * (compact 4).card ≤ 2^u := by exact_mod_cast hc
  have hh : ((moveShell G n g).card:ℝ) * (height g:ℝ) ≤
      (2:ℝ)^(u:ℝ) * 2^(2*(n:ℝ)) := by
    rw [show 2*(n:ℝ) = ((2*n:ℕ):ℝ) by simp,Real.rpow_natCast,Real.rpow_natCast]
    exact (two_disks G n g).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(stage z:ℝ))
  calc
    _ ≤ ((moveShell G n g).card:ℝ) * ((height g:ℝ) * 2^(3*(u:ℝ))) :=
      mul_le_mul_of_nonneg_left (mover_large hg) (by positivity)
    _ = ((moveShell G n g).card:ℝ) * (height g:ℝ) * 2^(3*(u:ℝ)) := by ring
    _ ≤ (2:ℝ)^(u:ℝ)*2^(2*(n:ℝ))*2^(3*(u:ℝ)) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by
      simp only [←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring

theorem moveShell_bound (ha' : a ≤ 2) (hu : 10 ≤ u)
    (hb : ∀ r : ℕ, ((ball G r).card:ℝ) ≤ (2:ℝ)^u*(2:ℝ)^(a*(r:ℝ)))
    (hc : (2:ℕ)^40 * (compact 4).card ≤ 2^u) (hg : g ∈ movers G z u) (n : ℕ) :
    ((moveShell G n g).card:ℝ) ≤
      (2:ℝ)^(4*(u:ℝ)+min (a*(n:ℝ)) (2*(n:ℝ)-(stage z:ℝ))) := by
  rcases le_total (a*(n:ℝ)) (2*(n:ℝ)-(stage z:ℝ)) with he | he
  · rw [min_eq_left he]
    exact moveShell_ball ha' hu hb g
  · rw [min_eq_right he]
    exact moveShell_disk hc hg n

end Route.Growth
end
end

-- Source module SpecMoves
section

/-! Repeated quotients. The number of initial samples compatible
with one fixed left multiplier. -/

noncomputable section
namespace Route.Growth

open Arch Core Finset

variable {G : Subgroup Mat} {A : Finset Mat} {n m u : ℕ} {ε a : ℝ}

theorem move_sharp (ha' : a ≤ 2) (hu : 10 ≤ u) (hn : 100*u ≤ n) (he : ε*(n:ℝ) ≤ u)
    (hb : ∀ r : ℕ, ((ball G r).card:ℝ) ≤ (2:ℝ)^u*(2:ℝ)^(a*(r:ℝ)))
    (hc : (2:ℕ)^40 * (compact 4).card ≤ 2^u)
    (hw : ∀ w ∈ Place.words A m, height w.prod ≤ 2^u)
    (hs : Slab A ε n m) (z : Mat) (hz : stage z ≤ 2*n+4*u) :
    ((moves G A n m z).card:ℝ) ≤ (A.card:ℝ)^m *
      (2:ℝ)^((a-2)*(stage z:ℝ) + 17*(u:ℝ) + min (a*(n:ℝ)) (2*(n:ℝ)-(stage z:ℝ))) := by
  let U := (A.card:ℝ)^m * (2:ℝ)^(6*(u:ℝ)-2*(stage z:ℝ))
  let H := (2:ℝ)^(4*(u:ℝ)+min (a*(n:ℝ)) (2*(n:ℝ)-(stage z:ℝ)))
  have hU : 0 ≤ U := by unfold U;positivity
  have hH : 0 ≤ H := by unfold H;positivity
  have hcnt : ((moves G A n m z).card:ℝ) ≤ ((movers G z u).card:ℝ)*(U*H) := by
    refine (Nat.cast_le.mpr ((card_le_card (moves_cover hu hw z)).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro g hg
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul (moveWords_bound hu hn he hs hz hg)
      (moveShell_bound ha' hu hb hc hg n) (by positivity) hU
  refine hcnt.trans ((mul_le_mul_of_nonneg_right (movers_bound ha' hb z)
    (mul_nonneg hU hH)).trans_eq ?_)
  unfold U H
  rw [show ∀ x y v t : ℝ, x*(y*v*t) = y*(x*v*t) from fun x y v t => by ring]
  simp only [←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2
  ring

theorem move_bound (_ha : 1 ≤ a) (ha' : a ≤ 2) (hu : 10 ≤ u) (hn : 100*u ≤ n)
    (he : ε*(n:ℝ) ≤ u)
    (hb : ∀ r : ℕ, ((ball G r).card:ℝ) ≤ (2:ℝ)^u*(2:ℝ)^(a*(r:ℝ)))
    (hc : (2:ℕ)^40 * (compact 4).card ≤ 2^u)
    (hw : ∀ w ∈ Place.words A m, height w.prod ≤ 2^u)
    (hs : Slab A ε n m) (z : Mat) (hz : stage z ≤ 2*n+4*u) :
    ((moves G A n m z).card:ℝ) ≤ (A.card:ℝ)^m *
      (2:ℝ)^((a-2)*(stage z:ℝ) + 50*(u:ℝ) + min (a*(n:ℝ)) (2*(n:ℝ)-(stage z:ℝ))) := by
  refine (move_sharp ha' hu hn he hb hc hw hs z hz).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (by positivity))
  linarith [Nat.cast_nonneg (α:=ℝ) u]

end Route.Growth
end
end
