module

public import FlatAction
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

-- Source module FlatDual
section

/-!
# Determinant-free coordinates for the adjoint orbit

The two reconstruction formulas are polynomial identities. The same
nonzero scalar controls both the vector and covector coordinate systems.
-/

noncomputable section
namespace Route.Flat

open Finset

theorem br_flip (X Y : View) : br X Y = - br Y X := by
  rw [br,br,neg_sub]

theorem br_sub_right (X Y Z : View) : br X (Y-Z) = br X Y - br X Z := by
  rw [br,br,br,mul_sub,sub_mul]
  abel

theorem br_smul_right (X Y : View) (a : ℝ) : br X (a • Y) = a • br X Y := by
  rw [br,br,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem cov_cycle (X Y Z : View) : cov X (br Y Z) = cov Z (br X Y) := by
  simp only [cov,br_trace,mul_zero]
  rw [br,br,mul_sub,mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_cycle' X Y Z,Matrix.trace_mul_cycle' X Z Y,Matrix.trace_mul_cycle' Y X Z]

theorem cov_neg (X Y : View) : cov X (-Y) = - cov X Y := by
  rw [cov,cov,mul_neg,Matrix.trace_neg,Matrix.trace_neg]
  ring

theorem cov_sub (X Y Z : View) : cov X (Y-Z) = cov X Y-cov X Z := by
  rw [cov,cov,cov,mul_sub,Matrix.trace_sub,Matrix.trace_sub]
  ring

theorem cov_add (X Y Z : View) : cov X (Y+Z) = cov X Y+cov X Z := by
  rw [cov,cov,cov,mul_add,Matrix.trace_add,Matrix.trace_add]
  ring

theorem cov_core (X Y : View) : cov X (core Y) = cov X Y := by
  rw [core,cov_sub,cov_smul]
  have hz : cov X 1 = 0 := by
    simp only [cov,mul_one,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat]
    ring
  rw [hz,mul_zero,sub_zero]

theorem cov_coordinates (V U T X : View) :
    cov T (br V U) • core X = cov V X • br U T + cov U X • br T V +
      cov T X • br V U := by
  have eq := bracket_triple V X (br U T)
  rw [bracket_triple X U T,br_sub_right,br_smul_right,br_smul_right,
    br_core_right,br_core_right,core_of_trace (br_trace _ _),
    cov_cycle V U T,cov_comm X T,cov_comm X U,br_flip V T,smul_neg] at eq
  rw [←sub_add_cancel (cov T (br V U) • core X) (cov V X • br U T),←eq]
  abel

theorem vec_coordinates (V U T X : View) :
    cov T (br V U) • core X = cov (br U T) X • core V + cov (br T V) X • core U +
      cov (br V U) X • core T := by
  have eq := bracket_triple (br V U) X T
  rw [br_flip (br V U) _,bracket_triple (br X T) V U,
    cov_comm (br V U) T,cov_comm (br X T) U,cov_comm (br X T) V,
    cov_cycle U X T,cov_cycle T U X,cov_cycle V X T,cov_cycle T V X,
    br_flip T U,cov_neg,cov_comm X (br U T),cov_comm X (br T V),neg_smul] at eq
  rw [←sub_add_cancel (cov T (br V U) • core X) (cov (br V U) X • core T),←eq]
  abel

theorem dual_coefficient (V U T X : View) :
    cov T (br V U) * cov V X = cov V (cov V X • br U T + cov U X • br T V +
      cov T X • br V U) := by
  rw [←cov_coordinates,cov_smul,cov_core]

end Route.Flat
end
end

-- Source module FlatOperator
section

/-!
# Bounded signed sums of adjoint words

Built B X n Y records conjugations, additions and subtractions starting
from X, with at most n steps on any branch. The description is also
suitable for directly replacing a first-order sum by a group product.
-/

noncomputable section
namespace Route.Flat

open Finset

inductive Built (B : Set RatGroup) (X : View) : ℕ → View → Prop
  | base : Built B X 0 X
  | zero : Built B X 0 0
  | keep {n Y} (h : Built B X n Y) : Built B X (n+1) Y
  | move {n Y g} (hg : g ∈ B) (h : Built B X n Y) : Built B X (n+1) (act g Y)
  | plus {n Y Z} (hy : Built B X n Y) (hz : Built B X n Z) : Built B X (n+1) (Y+Z)
  | minus {n Y Z} (hy : Built B X n Y) (hz : Built B X n Z) : Built B X (n+1) (Y-Z)

variable {X Y Z : View} {B : Set RatGroup} {n m : ℕ} {g h s : RatGroup}

theorem Built.mono (h : Built B X n Y) (hn : n ≤ m) : Built B X m Y := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.keep

theorem Built.compose (h : Built B X n Y) (h' : Built B Y m Z) :
    Built B X (n+m) Z := by
  induction h' with
  | base => exact h
  | zero => exact Built.mono .zero (Nat.zero_le _)
  | keep _ ih => exact ih.keep
  | move hg _ ih => exact ih.move hg
  | plus _ _ ih ik => exact ih.plus ik
  | minus _ _ ih ik => exact ih.minus ik

theorem Built.diff (hy : Built B X n Y) (hg : g ∈ B) (hgi : g⁻¹ ∈ B) :
    Built B X (n+2) (actDiff g Y) := (hy.move hg).minus (hy.move hgi)

structure Frame (B : Set RatGroup) (g h s : RatGroup) : Prop where
  gmem : g ∈ B
  gimem : g⁻¹ ∈ B
  hmem : h ∈ B
  himem : h⁻¹ ∈ B
  smem : s ∈ B

theorem Built.projection (hy : Built B X n Y) (F : Frame B g h s) :
    Built B X (n+8) (project g h s Y) := by
  rw [←project_formula]
  have h₁ := (hy.diff F.hmem F.himem).diff F.gmem F.gimem
  have h₂ := (hy.diff F.gmem F.gimem).diff F.hmem F.himem
  exact ((h₁.minus h₂).diff F.gmem F.gimem).move F.smem

theorem project_smul (g h s : RatGroup) (a : ℝ) (X : View) :
    project g h s (a • X) = a • project g h s X := by
  rw [project,project,cov_smul,mul_smul]

/-- An unnormalized scalar coordinate. No division by a trace is used. -/
def coeff (g h s b : RatGroup) := cov (square g) (act b (axis g h s))

theorem project_sandwich (g h s b : RatGroup) (X : View) :
    project g h s (act b (project g h s X)) = coeff g h s b • project g h s X := by
  rw [project,project,act_smul,cov_smul,mul_smul,coeff,smul_comm]

def scalarSet (g h s : RatGroup) (C : Finset RatGroup) : Finset ℝ :=
  insert 0 (insert 1 (C.image (coeff g h s)))

theorem coeff_mem (g h s : RatGroup) {C : Finset RatGroup} {b : RatGroup}
    (hb : b ∈ C) : coeff g h s b ∈ scalarSet g h s C :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hb))

theorem Built.start (F : Frame B g h s) {C : Finset RatGroup} (hc : ↑C ⊆ B) {a : ℝ}
    (ha : a ∈ scalarSet g h s C) (X : View) : Built B X 17 (a • project g h s X) := by
  rcases mem_insert.mp ha with he | ha
  · rw [he,zero_smul]
    exact Built.mono .zero (by decide)
  rcases mem_insert.mp ha with he | ha
  · rw [he,one_smul]
    exact Built.mono (Built.projection .base F) (by decide)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [←project_sandwich]
  exact ((Built.projection .base F).move (hc hb)).projection F

end Route.Flat
end
end

-- Source module FlatFrame
section

/-!
# A bounded rank one frame from movement of traceless lines

Products of at most two letters suffice for a nonscalar square. The
entire construction uses only products of at most four letters.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

structure Alphabet (D : Set RatGroup) : Prop where
  one : 1 ∈ D
  inv : ∀ {g}, g ∈ D → g⁻¹ ∈ D

variable {D : Set RatGroup} {m n : ℕ} {g h a b : RatGroup} {X : View}

theorem Alphabet.pad (H : Alphabet D) (hg : g ∈ D) (hn : 1 ≤ n) : g ∈ D^n :=
  Set.pow_subset_pow_right H.one hn (by rwa [pow_one])

theorem in_length (ha : a ∈ D^m) (hb : b ∈ D^n) :
    a*b ∈ D^(m+n) := by rw [pow_add]; exact Set.mul_mem_mul ha hb

theorem in_two (ha : a ∈ D) (hb : b ∈ D) : a*b ∈ D^2 := by
  rw [pow_two]
  exact Set.mul_mem_mul ha hb

theorem Alphabet.power (H : Alphabet D) (n : ℕ) : Alphabet (D^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨rfl,fun {g} hg => by
      have h : g = 1 := hg
      rw [h,inv_one]
      exact rfl⟩
  | succ n ih =>
    refine ⟨Set.one_mem_pow H.one,?_⟩
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_mul.mp hx
    rw [mul_inv_rev,pow_succ']
    exact Set.mul_mem_mul (H.inv hv) (ih.inv hu)

theorem act_fixed_iff (g : RatGroup) (X : View) :
    act g X = X ↔ br (mat g) X = 0 := by
  rw [act,br,sub_eq_zero]
  have h₁ : mat g⁻¹ * mat g = 1 := by rw [←mat_mul,inv_mul_cancel,mat_one]
  have h₂ : mat g * mat g⁻¹ = 1 := by rw [←mat_mul,mul_inv_cancel,mat_one]
  constructor
  · intro h
    calc
      _ = mat g * X * (mat g⁻¹ * mat g) := by rw [h₁,mul_one]
      _ = _ := by rw [←mul_assoc,h]
  · intro h
    rw [h,mul_assoc,h₂,mul_one]

theorem Moves.nonscalar (hD : Moves D) : ∃ g ∈ D, core (mat g) ≠ 0 := by
  let U : View := !![0,1;0,0]
  have ht : U.trace = 0 := by simp [U,Matrix.trace_fin_two]
  have hn : U ≠ 0 := by
    intro he
    have hz := congrArg (fun A : View => A 0 1) he
    simp [U] at hz
  obtain ⟨g,hg,hg'⟩ := hD U ht hn
  refine ⟨g,hg,?_⟩
  intro he
  have he' : act g U = U := by
    rw [act_fixed_iff,←br_core_left,he,br_zero_left]
  exact hg' (by rw [he',br,sub_self])

theorem involution (hg : core (square g) = 0) (X : View) :
    act g X = act g⁻¹ X := by
  rw [←sub_eq_zero,act_diff,←br_core_left]
  change br (core (square g)) X = 0
  rw [hg,br_zero_left]

theorem Moves.nonscalar_square (hD : Moves D) (H : Alphabet D) :
    ∃ g ∈ D^2, core (square g) ≠ 0 := by
  obtain ⟨g,hg,hg'⟩ := hD.nonscalar
  obtain ⟨h,hh,hh'⟩ := hD.first hg'
  by_contra! he
  have h₁ := he _ (H.pad hg (by decide))
  have h₂ := he _ (H.pad hh (by decide))
  have h₃ := he _ (in_two hg hh)
  apply hh'
  rw [←act_fixed_iff,act_comp,involution h₃,mul_inv_rev,←act_comp,
    ←involution h₁,←involution h₂,act_own]

theorem square_conj (u g : RatGroup) : square (u*g*u⁻¹) = act u (square g) := by
  rw [square,square,act_mul,act,mat_mul,mat_mul]

theorem Moves.orbit (hD : Moves D) (H : Alphabet D) (hx : core X ≠ 0) :
    ∃ u ∈ D, ∃ v ∈ D^2, cov (act v X) (br X (act u X)) ≠ 0 := by
  obtain ⟨u,hu,v,hv,_,hv'⟩ := hD.triple hx
  rcases hv' with h | h
  · exact ⟨u,hu,v,H.pad hv (by decide),h⟩
  · exact ⟨u,hu,_,in_two hv hu,h⟩

theorem Moves.frame (hD : Moves D) (H : Alphabet D) :
    ∃ g h s, Frame (D^4) g h s ∧ cov (square g) (axis g h s) ≠ 0 := by
  obtain ⟨g,hg,hg'⟩ := hD.nonscalar_square H
  obtain ⟨u,hu,v,hv,hv'⟩ := hD.orbit H hg'
  have hm : D^2 ⊆ D^4 := Set.pow_subset_pow_right H.one (by decide)
  have h₁ : g ∈ D^4 := hm hg
  have h₂ : u*g*u⁻¹ ∈ D^4 :=
    in_length (in_length (H.pad hu (le_refl 1)) hg) (H.pad (H.inv hu) (le_refl 1))
  have h₃ := H.power 4
  refine ⟨g,u*g*u⁻¹,v⁻¹,⟨h₁,h₃.inv h₁,h₂,h₃.inv h₂,h₃.inv (hm hv)⟩,?_⟩
  rw [axis,cov_inv,square_conj]
  exact hv'

end Route.Flat
end
end

-- Source module FlatCoordinates
section

/-!
# Explicit norms for the two adjoint coordinate systems
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

def volume (U V W : View) := cov W (br U V)

def mix (U V W : View) (a b c : ℝ) := a • U + b • V + c • W

structure Control (U V W : View) (R : ℝ) : Prop where
  pos : 1 ≤ R
  left : mag U ≤ R
  middle : mag V ≤ R
  right : mag W ≤ R
  low : 1 ≤ R * |volume U V W|

variable {U V W X Y : View} {R S a b c : ℝ}

theorem Control.volume_ne (h : Control U V W R) : volume U V W ≠ 0 := by
  intro he
  have hl := h.low
  rw [he,abs_zero,mul_zero] at hl
  exact one_pos.not_ge hl

theorem cov_br_zero (U V : View) : cov (br U V) U = 0 := by
  rw [cov_comm,cov_cycle,br,sub_self]
  simp [cov]

theorem cov_br_zero' (U V : View) : cov (br U V) V = 0 := by
  rw [cov_comm,br_flip,cov_neg,cov_comm]
  exact neg_eq_zero.mpr (cov_br_zero V U)

theorem cov_mix (U V W : View) (a b c : ℝ) :
    cov (br V W) (mix U V W a b c) = a*volume U V W := by
  rw [mix,cov_add,cov_add,cov_smul,cov_smul,cov_smul,cov_br_zero,cov_br_zero',
    mul_zero,mul_zero,add_zero,add_zero,cov_comm,cov_cycle,volume]

theorem mix_rotate (U V W : View) (a b c : ℝ) : mix U V W a b c = mix V W U b c a := by
  unfold mix
  abel

theorem Control.rotate (h : Control U V W R) : Control V W U R := by
  refine ⟨h.pos,h.middle,h.right,h.left,?_⟩
  rw [volume,cov_cycle]
  exact h.low

theorem Control.one_entry (h : Control U V W R) (a b c : ℝ) :
    |a| ≤ 48*R^3*mag (mix U V W a b c) := by
  have hv : mag (br V W) ≤ 4*R^2 :=
    (mag_br V W).trans (by
      have h' := mul_le_mul h.middle h.right (mag_nonneg W) (by linarith [h.pos])
      linarith)
  let A := mix U V W a b c
  calc
    _ ≤ |a| * (R * |volume U V W|) := le_mul_of_one_le_right (abs_nonneg _) h.low
    _ = R * |a*volume U V W| := by rw [abs_mul]; ring
    _ = R * |cov (br V W) A| := by rw [←cov_mix U V W a b c]
    _ ≤ R * (12*mag (br V W)*mag A) :=
      mul_le_mul_of_nonneg_left (mag_cov _ _) (by linarith [h.pos])
    _ ≤ R * (12*(4*R^2)*mag A) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num))
          (mag_nonneg A)) (by linarith [h.pos])
    _ = _ := by dsimp only [A]; ring

theorem Control.all_entries (h : Control U V W R) (a b c : ℝ) :
    max (max |a| |b|) |c| ≤ 48*R^3*mag (mix U V W a b c) := by
  have hb := h.rotate.one_entry b c a
  rw [←mix_rotate] at hb
  have hc := h.rotate.rotate.one_entry c a b
  rw [←mix_rotate,←mix_rotate] at hc
  exact max_le (max_le (h.one_entry _ _ _) hb) hc

theorem Control.cov_entries (h : Control U V W R)
    (hx : X.trace = 0) (ha : |cov U X| ≤ S) (hb : |cov V X| ≤ S)
    (hc : |cov W X| ≤ S) : mag X ≤ 12*R^3*S := by
  have hr : 0 ≤ R := by linarith [h.pos]
  have hterm (A B C : View) (ha' : |cov A X| ≤ S) (hb' : mag B ≤ R) (hc' : mag C ≤ R) :
      mag (cov A X • br B C) ≤ S*(4*R^2) := by
    rw [mag_smul]
    exact mul_le_mul ha' ((mag_br B C).trans
      (by linarith [mul_le_mul hb' hc' (mag_nonneg C) hr]))
      (mag_nonneg _) ((abs_nonneg _).trans ha')
  calc
    _ ≤ R * |volume U V W| * mag X := le_mul_of_one_le_left (mag_nonneg _) h.low
    _ = R * mag (cov W (br U V) • core X) := by
      rw [mag_smul,core_of_trace hx,volume,mul_assoc]
    _ ≤ R * (S*(4*R^2) + S*(4*R^2) + S*(4*R^2)) := by
      rw [cov_coordinates]
      apply mul_le_mul_of_nonneg_left _ hr
      exact (mag_sum3 _ _ _).trans (add_le_add (add_le_add
        (hterm U V W ha h.middle h.right) (hterm V W U hb h.right h.left))
        (hterm W U V hc h.left h.middle))
    _ = _ := by ring

theorem Control.extract (h : Control U V W R) (hx : X.trace = 0) :
    ∃ Z ∈ ({U,V,W} : Set View), mag X ≤ 12*R^3*|cov Z X| := by
  let M := max (max |cov U X| |cov V X|) |cov W X|
  have he : ∃ Z ∈ ({U,V,W} : Set View), M = |cov Z X| := by
    rcases max_choice (max |cov U X| |cov V X|) |cov W X| with hm | hm
    · rcases max_choice |cov U X| |cov V X| with hv | hv
      · exact ⟨U,by simp,hm.trans hv⟩
      · exact ⟨V,by simp,hm.trans hv⟩
    · exact ⟨W,by simp,hm⟩
  obtain ⟨Z,hZ,hM⟩ := he
  refine ⟨Z,hZ,?_⟩
  rw [←hM]
  exact h.cov_entries hx ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)

end Route.Flat
end
end

-- Source module FlatDigits
section

/-!
# Denominators of the fixed frame

Digits d n x says that d^n clears x. The determinant-like quantity
volume is a polynomial, so it has a lower bound once it is nonzero.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

def Digits (d n : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (d:ℝ)^n * x = z

def OnGrid (d n : ℕ) (X : View) : Prop := ∀ i j, Digits d n (X i j)

variable {m n k d : ℕ} {a b : ℝ} {X Y Z : View} {D : Set RatGroup} {g h s : RatGroup}

theorem Digits.add (ha : Digits d n a) (hb : Digits d n b) : Digits d n (a+b) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨u+v,by rw [mul_add,hu,hv,Int.cast_add]⟩

theorem Digits.sub (ha : Digits d n a) (hb : Digits d n b) : Digits d n (a-b) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨u-v,by rw [mul_sub,hu,hv,Int.cast_sub]⟩

theorem Digits.mul (ha : Digits d n a) (hb : Digits d m b) : Digits d (n+m) (a*b) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨u*v,?_⟩
  rw [Int.cast_mul,←hu,←hv,pow_add]
  ring

theorem Digits.double (ha : Digits d n a) : Digits d n (2*a) := by
  rw [two_mul]
  exact ha.add ha

theorem Digits.lower (ha : Digits d n a) (hd : 1 ≤ d) (hn : a ≠ 0) :
    1 ≤ (d:ℝ)^n * |a| := by
  obtain ⟨z,hz⟩ := ha
  have hp : 0 < (d:ℝ)^n := pow_pos (by exact_mod_cast (show 0 < d from hd)) _
  have hne : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact mul_ne_zero hp.ne' hn hz
  rw [←abs_of_pos hp,←abs_mul,hz]
  exact_mod_cast (show 1 ≤ |z| from Int.one_le_abs hne)

theorem OnGrid.sub (hx : OnGrid d n X) (hy : OnGrid d n Y) : OnGrid d n (X-Y) :=
  fun i j => (hx i j).sub (hy i j)

theorem OnGrid.mul (hx : OnGrid d n X) (hy : OnGrid d m Y) : OnGrid d (n+m) (X*Y) := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hx i 0).mul (hy 0 j)).add ((hx i 1).mul (hy 1 j))

theorem OnGrid.tr (hx : OnGrid d n X) : Digits d n X.trace := by
  rw [Matrix.trace_fin_two]
  exact (hx _ _).add (hx _ _)

theorem OnGrid.bracket (hx : OnGrid d n X) (hy : OnGrid d m Y) :
    OnGrid d (n+m) (br X Y) := by
  have hyx := hy.mul hx
  rw [Nat.add_comm] at hyx
  exact (hx.mul hy).sub hyx

theorem OnGrid.coefficient (hx : OnGrid d n X) (hy : OnGrid d m Y) :
    Digits d (n+m) (cov X Y) := (hx.tr.mul hy.tr).sub (hx.mul hy).tr.double

theorem OnGrid.vol (hx : OnGrid d n X) (hy : OnGrid d m Y) (hz : OnGrid d k Z) :
    Digits d (k+(n+m)) (volume X Y Z) := hz.coefficient (hx.bracket hy)

theorem OnGrid.act_by (hx : OnGrid d n X) (hg : OnGrid d m (mat g))
    (hi : OnGrid d m (mat g⁻¹)) : OnGrid d (m+n+m) (act g X) :=
  (hg.mul hx).mul hi

theorem OnGrid.one (d : ℕ) : OnGrid d 0 1 := by
  intro i j
  by_cases he : i = j
  · subst j
    exact ⟨1,by simp⟩
  · exact ⟨0,by simp [he]⟩

theorem grid_power (hd : ∀ x ∈ D, OnGrid d 1 (mat x))
    (hg : g ∈ D^m) : OnGrid d m (mat g) := by
  induction m generalizing g with
  | zero =>
    rw [pow_zero] at hg
    have h : g = 1 := hg
    rw [h,mat_one]
    exact OnGrid.one d
  | succ m ih =>
    rw [pow_succ] at hg
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_mul.mp hg
    rw [mat_mul]
    exact (ih hu).mul (hd v hv)

theorem grid_square (hd : ∀ x ∈ D, OnGrid d 1 (mat x))
    (hg : g ∈ D^4) : OnGrid d 8 (square g) :=
  (grid_power hd hg).mul (grid_power hd hg)

theorem grid_axis (H : Alphabet D) (hd : ∀ x ∈ D, OnGrid d 1 (mat x))
    (F : Frame (D^4) g h s) : OnGrid d 24 (axis g h s) :=
  ((grid_square hd F.gmem).bracket (grid_square hd F.hmem)).act_by
    (grid_power hd F.smem) (grid_power hd ((H.power 4).inv F.smem))

theorem grid_weight (H : Alphabet D) (hd : ∀ x ∈ D, OnGrid d 1 (mat x))
    (F : Frame (D^4) g h s) : Digits d 32 (cov (square g) (axis g h s)) :=
  (grid_square hd F.gmem).coefficient (grid_axis H hd F)

theorem grid_volume (H : Alphabet D) (hd : ∀ x ∈ D, OnGrid d 1 (mat x))
    (hx : OnGrid d n X) (hu : g ∈ D^2) (hv : h ∈ D^2) :
    Digits d (3*n+8) (volume X (act g X) (act h X)) := by
  have hU := hx.act_by (grid_power hd hu) (grid_power hd ((H.power 2).inv hu))
  have hV := hx.act_by (grid_power hd hv) (grid_power hd ((H.power 2).inv hv))
  rw [show 3*n+8 = 2+n+2+(n+(2+n+2)) by omega]
  exact hx.vol hU hV

end Route.Flat
end
end
