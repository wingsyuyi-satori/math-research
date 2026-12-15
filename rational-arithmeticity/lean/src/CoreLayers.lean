module

public import ReturnCount
public import Collision
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

-- Source module RealHeight
section

/-!
# Real shells in rational coordinates

The height is the largest absolute entry. The elementary bounds
below suffice for dyadic counting. In particular no choice of a
singular vector, real angle or hyperbolic metric is needed here.
-/

noncomputable section
namespace Route.Arch

open Claim.IV Claim.Greenberg Return Matrix.SpecialLinearGroup

abbrev Mat := SL ℚ
abbrev Idx := Fin 2

def height (x : Mat) : ℚ :=
  max (max |x.val 0 0| |x.val 0 1|) (max |x.val 1 0| |x.val 1 1|)

variable {x y : Mat} {r s : ℚ} {n : ℕ}

theorem height_le : height x ≤ r ↔ ∀ i j, |x.val i j| ≤ r := by
  simp [height,Fin.forall_fin_two]

theorem entry_le (x : Mat) (i j : Idx) : |x.val i j| ≤ height x :=
  height_le.mp le_rfl i j

theorem height_nonneg (x : Mat) : 0 ≤ height x :=
  (abs_nonneg _).trans (entry_le x 0 0)

theorem height_pos (x : Mat) : 0 < height x := by
  by_contra! h
  have he (i j : Idx) : x.val i j = 0 := abs_nonpos_iff.mp (height_le.mp h i j)
  have hd := x.property
  rw [Matrix.det_fin_two,he,he,he,he] at hd
  norm_num at hd

theorem height_inv (x : Mat) : height x⁻¹ = height x := by
  simp [height,coe_inv,Matrix.adjugate_fin_two,max_comm,max_left_comm,max_assoc]

theorem height_mul (x y : Mat) : height (x*y) ≤ 2*height x*height y := by
  apply height_le.mpr
  intro i j
  rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  have hh (k : Idx) : |x.val i k * y.val k j| ≤ height x*height y := by
    rw [abs_mul]
    exact mul_le_mul (entry_le _ _ _) (entry_le _ _ _) (abs_nonneg _) (height_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add (hh 0) (hh 1)).trans (by ring_nf;exact le_rfl))

theorem box_iff : Box x ↔ height x ≤ 4 := height_le.symm

def Shell (n : ℕ) (x : Mat) : Prop :=
  (2:ℚ)^n ≤ height x ∧ height x < 2^(n+1)

def Wide (n : ℕ) (x : Mat) : Prop :=
  (2:ℚ)^n ≤ 8*height x ∧ height x ≤ 16*2^n

theorem Wide.inv (hx : Wide n x) : Wide n x⁻¹ := by
  simpa only [Wide,height_inv] using hx

theorem Shell.inv (hx : Shell n x) : Shell n x⁻¹ := by
  simpa only [Shell,height_inv] using hx

theorem box_shell (hx : Box x) (hy : Shell n y) : Wide n (x*y) := by
  have hb := box_iff.mp hx
  constructor
  · have he := height_mul x⁻¹ (x*y)
    rw [inv_mul_cancel_left,height_inv] at he
    exact hy.1.trans (he.trans (mul_le_mul_of_nonneg_right (by linarith) (height_nonneg _)))
  · refine (height_mul x y).trans ?_
    have h : height y ≤ 2*2^n := by simpa only [pow_succ'] using hy.2.le
    exact (mul_le_mul (by linarith : (2:ℚ)*height x ≤ 8) h (height_nonneg _)
      (by norm_num)).trans (by ring_nf;exact le_rfl)

theorem shell_box (hx : Box x) (hy : Shell n y) : Wide n (y*x) := by
  have hb : Box x⁻¹ := box_iff.mpr (by rw [height_inv];exact box_iff.mp hx)
  simpa only [mul_inv_rev,inv_inv] using (box_shell hb hy.inv).inv

theorem wide_quot (hx : Wide n x) (hy : Wide n y) :
    height (y⁻¹*x) ≤ 2^(2*n+9) := by
  have he := height_mul y⁻¹ x
  rw [height_inv] at he
  refine he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hy.2 (by norm_num)) hx.2
    (height_nonneg _) (by positivity)).trans ?_)
  rw [pow_add,pow_mul']
  ring_nf
  exact le_rfl

theorem max_entry (x : Mat) : ∃ i j, |x.val i j| = height x := by
  by_contra! h
  have hs (i j : Idx) := lt_of_le_of_ne (entry_le x i j) (h i j)
  have he : height x < height x := max_lt (max_lt (hs 0 0) (hs 0 1))
    (max_lt (hs 1 0) (hs 1 1))
  exact (lt_irrefl _ he)

def row (x : Mat) : Idx := (max_entry x).choose

def col (x : Mat) : Idx := (max_entry x).choose_spec.choose

theorem pivot (x : Mat) : |x.val (row x) (col x)| = height x :=
  (max_entry x).choose_spec.choose_spec

theorem pivot_ne (x : Mat) : x.val (row x) (col x) ≠ 0 :=
  abs_pos.mp ((height_pos x).trans_eq (pivot x).symm)

def slope (x : Mat) : ℚ := x.val (1-row x) (col x) / x.val (row x) (col x)

theorem slope_le (x : Mat) : |slope x| ≤ 1 := by
  rw [slope,abs_div,pivot,div_le_iff₀ (height_pos x),one_mul]
  exact entry_le _ _ _

theorem slope_mul (x : Mat) : slope x * x.val (row x) (col x) = x.val (1-row x) (col x) :=
  div_mul_cancel₀ _ (pivot_ne x)

end Route.Arch
end
end

-- Source module GrowthInput
section

/-!
# The real estimate used by the repeated-quotient argument

All sample spaces are finite lists. The letter scale k is selected
after the stretch bound B, and the shell index n after the alphabet.
-/

noncomputable section
namespace Route.Growth

open Arch Finset Filter

def Slab (A : Finset Mat) (ε : ℝ) (n m : ℕ) : Prop :=
  ∀ i ≤ m, m ≤ 2*i → ∀ U V : Mat, ∀ W : ℚ, 0 < W →
    height U * height V ≤ W * 2^(6*n) →
      (((Place.words A i).filter fun w => height (U*w.prod*V) ≤ W).card:ℝ) *
        (height U:ℝ) * (height V:ℝ) ≤ (A.card:ℝ)^i * (W:ℝ) * (2:ℝ)^(ε*(n:ℝ))

def Estimate : Prop :=
  ∀ (ε : ℝ) (K : ℚ) (T : ℕ), 0 < ε → 1 ≤ K → 1 ≤ T →
    ∃ B : ℕ, 1 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ (A : Finset Mat) (D : ℕ),
      2^k ≤ A.card → D ≤ 2^(T*k) → 1 < D → Place.Code D A →
      (∀ g ∈ A, height g ≤ K) → ∀ᶠ n : ℕ in atTop,
        ∃ m : ℕ, n ≤ k*m ∧ k*m ≤ B*n ∧ Slab A ε n m

end Route.Growth
end
end

-- Source module CoreLayers
section

/-!
# Concrete finite sets for the two growth rates

Both sets contain rational determinant-one matrices and have exact
membership equivalences. Multiplicities from different words never
enter the cardinalities.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Arch Return

variable {x y : Mat} {p n D m : ℕ} {G : Subgroup Mat}

def coordinates (D : ℕ) (x : Mat) (ij : Idx × Idx) : ℤ :=
  ⌊(D:ℚ)*x.val ij.1 ij.2⌋

theorem coordinates_eq (hx : Clears D x) (i j : Idx) :
    (coordinates D x (i,j):ℚ) = (D:ℚ)*x.val i j := by
  obtain ⟨a,ha⟩ := hx i j
  simp only [coordinates,ha,Int.floor_intCast]

theorem coordinates_inj (hd : 0 < D) (hx : Clears D x) (hy : Clears D y)
    (he : coordinates D x = coordinates D y) : x = y := by
  apply Subtype.ext
  ext i j
  apply mul_left_cancel₀ (by positivity : (D:ℚ) ≠ 0)
  rw [←coordinates_eq hx,←coordinates_eq hy,he]

theorem finite_box (hd : 0 < D) (M : ℕ) (S : Set Mat)
    (hs : ∀ x ∈ S, Clears D x ∧ height x ≤ M) : S.Finite := by
  let I := Finset.Icc (-((D*M:ℕ):ℤ)) (D*M:ℕ)
  let T := Fintype.piFinset (fun _ : Idx × Idx => I)
  refine Set.Finite.of_injOn (f := coordinates D) (t := (T : Set (Idx × Idx → ℤ))) ?_ ?_
    (Finset.finite_toSet T)
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    intro ij
    apply floor_mem
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg D),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((entry_le _ _ _).trans (hs x hx).2) (Nat.cast_nonneg D)
  · exact fun x hx y hy h => coordinates_inj hd (hs x hx).1 (hs y hy).1 h

def compact (M : ℕ) : Finset Mat :=
  (finite_box (D := 1) Nat.one_pos M {x | Clears 1 x ∧ height x ≤ M}
    (fun _ hx => hx)).toFinset

theorem mem_compact {M : ℕ} : x ∈ compact M ↔ Clears 1 x ∧ height x ≤ M :=
  Set.Finite.mem_toFinset _

def band (G : Subgroup Mat) (n : ℕ) : Finset Mat :=
  (finite_box (D := 1) Nat.one_pos (2^(n+1))
    {x | x ∈ G ∧ Clears 1 x ∧ Shell n x}
    (fun _ hx => ⟨hx.2.1,by push_cast;exact hx.2.2.2.le⟩)).toFinset

theorem mem_band : x ∈ band G n ↔ x ∈ G ∧ Clears 1 x ∧ Shell n x :=
  Set.Finite.mem_toFinset _

def exactLayer (G : Subgroup Mat) (D : ℕ) : Finset Mat :=
  if hd : 0 < D then
    (finite_box hd 4 {x | x ∈ G ∧ ExactDen D x ∧ Box x}
      (fun _ hx => ⟨clears_self hx.2.1,by norm_num;exact box_iff.mp hx.2.2⟩)).toFinset
  else ∅

theorem mem_exact : x ∈ exactLayer G D ↔ x ∈ G ∧ ExactDen D x ∧ Box x := by
  unfold exactLayer
  split_ifs with hd
  · exact Set.Finite.mem_toFinset _
  · exact ⟨fun hx => (Finset.notMem_empty x hx).elim,fun hx => (hd hx.2.1.1).elim⟩

def layer (G : Subgroup Mat) (p n : ℕ) : Finset Mat := exactLayer G (p^n)

theorem mem_layer : x ∈ layer G p n ↔ x ∈ G ∧ ExactDen (p^n) x ∧ Box x :=
  mem_exact

theorem height_integral (hx : Clears 1 x) : 1 ≤ height x := by
  obtain ⟨a,ha⟩ := hx (row x) (col x)
  rw [Nat.cast_one,one_mul] at ha
  have hne : a ≠ 0 := fun h => pivot_ne x (by rw [ha,h,Int.cast_zero])
  rw [←pivot x,ha]
  exact_mod_cast (show (1:ℤ) ≤ |a| from (abs_pos.mpr hne : 0 < |a|))

theorem band_of_height (hg : x ∈ G) (hx : Clears 1 x) (hb : height x ≤ 2^m) :
    ∃ j ≤ m, x ∈ band G j := by
  induction m with
  | zero =>
    refine ⟨0,le_rfl,mem_band.mpr ⟨hg,hx,height_integral hx,?_⟩⟩
    norm_num at hb ⊢
    linarith
  | succ m ih =>
    by_cases h : height x ≤ 2^m
    · obtain ⟨j,hj,hh⟩ := ih h
      exact ⟨j,hj.trans (Nat.le_succ _),hh⟩
    rcases lt_or_eq_of_le hb with he|he
    · exact ⟨m,Nat.le_succ _,mem_band.mpr ⟨hg,hx,(lt_of_not_ge h).le,he⟩⟩
    exact ⟨m+1,le_rfl,mem_band.mpr ⟨hg,hx,he.ge,he.trans_lt
      (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))⟩⟩

end Route.Core
end
end

-- Source module CoreProducts
section

/-!
# Multiplicity of products

The same finite set of integral matrices controls all scales and all primes.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Arch Return Finset

variable {x y : Mat} {p n D m : ℕ} {G : Subgroup Mat}

theorem fiber_bound {α β γ : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (t : Finset γ) (r : α → α → γ)
    (hr : ∀ x ∈ s, ∀ y ∈ s, f x = f y → r x y ∈ t)
    (hi : ∀ x y z, f y = f z → r x y = r x z → y = z) :
    s.card ≤ t.card * (s.image f).card := by
  refine card_le_mul_card_image _ _ ?_
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  refine card_le_card_of_injOn (r x) ?_ ?_
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact hr x hx y hy he.symm
  · intro y hy z hz
    exact hi x y z ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)

theorem integral_mul (hx : Clears 1 x) (hy : Clears 1 y) : Clears 1 (x*y) := by
  simpa only [one_mul] using clears_mul hx hy

theorem low_mul (hx : Box x) (hy : Box y) : height (x*y) ≤ 32 := by
  refine (height_mul x y).trans ?_
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (box_iff.mp hx) (by norm_num : (0:ℚ) ≤ 2))
    (box_iff.mp hy) (height_nonneg _) (by norm_num)
  exact h.trans (by norm_num)

theorem inv_box (hx : Box x) : Box x⁻¹ := by
  rwa [box_iff,height_inv,←box_iff]

def mix (A B : Finset Mat) : Finset Mat :=
  (A ×ˢ B).image (fun z => z.1*z.2)

theorem mem_mix {A B : Finset Mat} : x ∈ mix A B ↔ ∃ a ∈ A, ∃ b ∈ B, a*b = x := by
  simp only [mix,mem_image,Prod.exists,mem_product,and_assoc,exists_and_left]

theorem card_left {A B : Finset Mat}
    (ha : ∀ a ∈ A, Box a) (hb : ∀ b ∈ B, Clears 1 b) :
    A.card * B.card ≤ (compact 32).card * (mix A B).card := by
  rw [←card_product]
  refine fiber_bound (A ×ˢ B) (fun z => z.1*z.2) (compact 32) (fun z w => z.1⁻¹*w.1) ?_ ?_
  · rintro ⟨a,b⟩ hz ⟨c,d⟩ hw he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    obtain ⟨h₃,h₄⟩ := mem_product.mp hw
    change a*b = c*d at he
    refine mem_compact.mpr ⟨?_,low_mul (inv_box (ha a h₁)) (ha c h₃)⟩
    have eq : a⁻¹*c = b*d⁻¹ := by
      rw [←mul_inv_cancel_right c d,←he,←mul_assoc,inv_mul_cancel_left]
    simp only [eq]
    exact integral_mul (hb b h₂) (clears_inv (hb d h₄))
  · rintro ⟨a,b⟩ ⟨c,d⟩ ⟨u,v⟩ he hr
    have h : c = u := mul_left_cancel hr
    subst u
    exact Prod.ext rfl (mul_left_cancel he)

theorem card_right {A B : Finset Mat}
    (ha : ∀ a ∈ A, Clears 1 a) (hb : ∀ b ∈ B, Box b) :
    A.card * B.card ≤ (compact 32).card * (mix A B).card := by
  rw [←card_product]
  refine fiber_bound (A ×ˢ B) (fun z => z.1*z.2) (compact 32) (fun z w => w.2*z.2⁻¹) ?_ ?_
  · rintro ⟨a,b⟩ hz ⟨c,d⟩ hw he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    obtain ⟨h₃,h₄⟩ := mem_product.mp hw
    change a*b = c*d at he
    refine mem_compact.mpr ⟨?_,low_mul (hb d h₄) (inv_box (hb b h₂))⟩
    have eq : d*b⁻¹ = c⁻¹*a := by
      rw [←inv_mul_cancel_left c d,←he,mul_assoc c⁻¹, mul_inv_cancel_right]
    simp only [eq]
    exact integral_mul (clears_inv (ha c h₃)) (ha a h₁)
  · rintro ⟨a,b⟩ ⟨c,d⟩ ⟨u,v⟩ he hr
    have h : d = v := mul_right_cancel hr
    subst v
    exact Prod.ext (mul_right_cancel he) rfl

end Route.Core
end
end
