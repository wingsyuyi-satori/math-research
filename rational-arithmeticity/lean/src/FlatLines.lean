module

public import FlatFrame
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

-- Source module FlatCondition
section

/-!
# A rationally conditioned coordinate system

The bound involves only the clearing denominator d and an upper bound
L for products of at most four letters. No ambient spectral input is
needed.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

def radius (d : ℕ) (L : ℝ) := 256*L^8+(d:ℝ)^80

structure Orbit (D : Set RatGroup) (R : ℝ) (X : View) where
  u : RatGroup
  v : RatGroup
  umem : u ∈ D^2
  vmem : v ∈ D^2
  ctrl : Control X (act u X) (act v X) R

structure Pulse (D : Set RatGroup) (R : ℝ) where
  g : RatGroup
  h : RatGroup
  s : RatGroup
  frm : Frame (D^4) g h s
  low : 1 ≤ R * |cov (square g) (axis g h s)|
  row : Orbit D R (square g)
  col : Orbit D R (axis g h s)

variable {D : Set RatGroup} {d n : ℕ} {R L : ℝ} {X : View} {g h s : RatGroup}

theorem mag_mat_pow (hL : 1 ≤ L) (hb : ∀ x ∈ D, mag (mat x) ≤ L)
    (hg : g ∈ D^n) : mag (mat g) ≤ (2*L)^n := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero] at hg
    have he : g = 1 := hg
    rw [he,mat_one,mag_one,pow_zero]
  | succ n ih =>
    rw [pow_succ] at hg
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_mul.mp hg
    rw [mat_mul,pow_succ]
    refine (mag_mul _ _).trans ?_
    have hp : 0 ≤ 2*L := by linarith
    have hh := mul_le_mul (ih hu) (hb _ hv) (mag_nonneg _) (pow_nonneg hp _)
    linarith

theorem mag_square (hg : mag (mat g) ≤ L) : mag (square g) ≤ 2*L^2 := by
  refine (mag_mul _ _).trans ?_
  have hm := mul_self_le_mul_self (mag_nonneg _) hg
  linarith

theorem mag_axis (hg : mag (mat g) ≤ L) (hh : mag (mat h) ≤ L) (hs : mag (mat s) ≤ L) :
    mag (axis g h s) ≤ 64*L^6 := by
  have h₁ : mag (br (square g) (square h)) ≤ 16*L^4 := by
    refine (mag_br _ _).trans ?_
    have hx := mul_le_mul (mag_square hg) (mag_square hh) (mag_nonneg _)
      (by positivity)
    linarith
  refine (mag_act _ _).trans ?_
  have h₂ := mul_le_mul (pow_le_pow_left₀ (mag_nonneg _) hs 2) h₁
    (mag_nonneg _) (sq_nonneg _)
  linarith

theorem radius_grid (hd : 1 ≤ d) (hn : n ≤ 80) (L : ℝ) : (d:ℝ)^n ≤ radius d L := by
  unfold radius
  apply le_add_of_nonneg_of_le (by positivity)
  exact pow_le_pow_right₀ (by exact_mod_cast hd) hn

theorem radius_base (d : ℕ) (L : ℝ) : 256*L^8 ≤ radius d L := by
  unfold radius
  exact le_add_of_nonneg_right (by positivity)

theorem orbit_exists (H : Alphabet D) (hD : Moves D)
    (hd : 1 ≤ d) (hq : ∀ x ∈ D, OnGrid d 1 (mat x))
    (hb : ∀ x ∈ D^4, mag (mat x) ≤ L)
    (hn : n ≤ 24) (hx : OnGrid d n X) (hm : mag X ≤ 64*L^6) (hc : core X ≠ 0) :
    Nonempty (Orbit D (radius d L) X) := by
  obtain ⟨u,hu,v,hv,hne⟩ := hD.orbit H hc
  have hu' := H.pad hu (show 1 ≤ 2 by decide)
  have hsize := radius_base d L
  have hval : 1 ≤ radius d L := by
    have hv' := radius_grid hd (show 0 ≤ 80 by decide) L
    rwa [pow_zero] at hv'
  have hvol : 1 ≤ radius d L * |volume X (act u X) (act v X)| :=
    ((grid_volume H hq hx hu' hv).lower hd hne).trans
      (mul_le_mul_of_nonneg_right (radius_grid hd (by omega) L) (abs_nonneg _))
  have hbound (y : RatGroup) (hy : y ∈ D^2) : mag (act y X) ≤ radius d L := by
    have hy' := hb _ (Set.pow_subset_pow_right H.one (by decide : 2 ≤ 4) hy)
    have hy₂ := mul_le_mul (pow_le_pow_left₀ (mag_nonneg _) hy' 2) hm
      (mag_nonneg _) (sq_nonneg _)
    exact (mag_act _ _).trans ((by linarith : 4*mag (mat y)^2*mag X ≤ 256*L^8).trans hsize)
  have hbase : mag X ≤ radius d L := by
    simpa only [act_one] using hbound 1 (Set.one_mem_pow H.one)
  exact ⟨⟨u,v,hu',hv,⟨hval,hbase,hbound u hu',hbound v hv,hvol⟩⟩⟩

theorem pulse_exists (H : Alphabet D) (hD : Moves D)
    (hd : 1 ≤ d) (hq : ∀ x ∈ D, OnGrid d 1 (mat x))
    (hL : 1 ≤ L) (hb : ∀ x ∈ D^4, mag (mat x) ≤ L) :
    Nonempty (Pulse D (radius d L)) := by
  obtain ⟨g,h,s,F,hne⟩ := hD.frame H
  have hg := hb g F.gmem
  have h₁ : core (square g) ≠ 0 := by
    intro he
    apply hne
    rw [cov_comm,←cov_core,he]
    simp [cov]
  have h₂ : core (axis g h s) ≠ 0 := by
    intro he
    apply hne
    rw [←cov_core,he]
    simp [cov]
  have h₃ : mag (square g) ≤ 64*L^6 := by
    have hle := pow_le_pow_right₀ hL (by decide : 2 ≤ 6)
    linarith [mag_square hg,sq_nonneg L]
  have h₄ := mag_axis hg (hb h F.hmem) (hb s F.smem)
  obtain ⟨r⟩ := orbit_exists H hD hd hq hb (by decide : 8 ≤ 24)
    (grid_square hq F.gmem) h₃ h₁
  obtain ⟨c⟩ := orbit_exists H hD hd hq hb (le_refl 24)
    (grid_axis H hq F) h₄ h₂
  refine ⟨⟨g,h,s,F,?_,r,c⟩⟩
  exact ((grid_weight H hq F).lower hd hne).trans
    (mul_le_mul_of_nonneg_right (radius_grid hd (by decide : 32 ≤ 80) _) (abs_nonneg _))

end Route.Flat
end
end

-- Source module FlatEvaluation
section

/-!
# Nine scalar tests for a real adjoint action

A quantitative extension of the three-coordinate identity applies
both to a difference of conjugations and to a Lie bracket.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

variable {D : Set RatGroup} {R S : ℝ} {X Y Z U V W : View}

theorem Control.extend (h : Control U V W R)
    (hu : U.trace = 0) (hv : V.trace = 0) (hw : W.trace = 0)
    (F : View → View) (ha : ∀ A B, F (A+B) = F A + F B)
    (hs : ∀ (r : ℝ) A, F (r • A) = r • F A)
    (h₀ : mag (F U) ≤ S) (h₁ : mag (F V) ≤ S) (h₂ : mag (F W) ≤ S)
    (hx : X.trace = 0) : mag (F X) ≤ 144*R^3*mag X*S := by
  have hr : 0 ≤ R := by linarith [h.pos]
  have hh (A B C : View) (hA : mag A ≤ R) (hB : mag B ≤ R) (hC : mag (F C) ≤ S) :
      mag (cov (br A B) X • F C) ≤ 48*R^2*mag X*S := by
    have hbr : mag (br A B) ≤ 4*R^2 :=
      (mag_br A B).trans (by linarith [mul_le_mul hA hB (mag_nonneg B) hr])
    have hcov : |cov (br A B) X| ≤ 48*R^2*mag X := by
      exact (mag_cov _ _).trans
        (by linarith [mul_le_mul_of_nonneg_right hbr (mag_nonneg X)])
    rw [mag_smul]
    exact mul_le_mul hcov hC (mag_nonneg _) ((abs_nonneg _).trans hcov)
  have he := congrArg F (vec_coordinates U V W X)
  rw [core_of_trace hx,core_of_trace hu,core_of_trace hv,core_of_trace hw,
    hs,ha,ha,hs,hs,hs] at he
  calc
    _ ≤ R * |volume U V W| * mag (F X) :=
      le_mul_of_one_le_left (mag_nonneg _) h.low
    _ = R * mag (cov W (br U V) • F X) := by rw [mag_smul,volume,mul_assoc]
    _ ≤ R * (48*R^2*mag X*S + 48*R^2*mag X*S + 48*R^2*mag X*S) := by
      rw [he]
      apply mul_le_mul_of_nonneg_left _ hr
      exact (mag_sum3 _ _ _).trans (add_le_add (add_le_add
        (hh V W U h.middle h.right h₀) (hh W U V h.right h.left h₁))
        (hh U V W h.left h.middle h₂))
    _ = _ := by ring

def Orbit.atIndex (O : Orbit D R X) : Fin 3 → RatGroup := ![1,O.u,O.v]

theorem Orbit.member (O : Orbit D R X) (H : Alphabet D) (i : Fin 3) :
    O.atIndex i ∈ D^2 := by
  fin_cases i
  · exact Set.one_mem_pow H.one
  · exact O.umem
  · exact O.vmem

theorem Orbit.extract (O : Orbit D R Y) (hx : X.trace = 0) :
    ∃ i : Fin 3, mag X ≤ 12*R^3*|cov (act (O.atIndex i) Y) X| := by
  obtain ⟨T,hT,he⟩ := O.ctrl.extract hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
  rcases hT with h | h | h <;> rw [h] at he
  · refine ⟨0,?_⟩
    change mag X ≤ 12*R^3*|cov (act 1 Y) X|
    rwa [act_one]
  · exact ⟨1,he⟩
  · exact ⟨2,he⟩

theorem Orbit.cov_bound (O : Orbit D R Y) (hx : X.trace = 0)
    (h : ∀ i, |cov (act (O.atIndex i) Y) X| ≤ S) : mag X ≤ 12*R^3*S := by
  obtain ⟨i,hi⟩ := O.extract hx
  refine hi.trans (mul_le_mul_of_nonneg_left (h i) ?_)
  have hr : 0 ≤ R := by linarith [O.ctrl.pos]
  positivity

theorem Orbit.extend (O : Orbit D R Y) (hy : Y.trace = 0)
    (F : View → View) (ha : ∀ A B, F (A+B) = F A + F B)
    (hs : ∀ (r : ℝ) A, F (r • A) = r • F A)
    (h : ∀ i, mag (F (act (O.atIndex i) Y)) ≤ S)
    (hx : X.trace = 0) : mag (F X) ≤ 144*R^3*mag X*S := by
  have hz : mag (F Y) ≤ S := by
    have h₀ := h 0
    change mag (F (act 1 Y)) ≤ S at h₀
    rwa [act_one] at h₀
  exact O.ctrl.extend hy (by rw [act_trace,hy]) (by rw [act_trace,hy])
    F ha hs hz (h 1) (h 2) hx

def Pulse.probe (P : Pulse D R) (b : RatGroup) (i j : Fin 3) : ℝ :=
  coeff P.g P.h P.s ((P.row.atIndex i)⁻¹ * b * P.col.atIndex j)

theorem Pulse.probe_eq (P : Pulse D R) (b : RatGroup) (i j : Fin 3) :
    P.probe b i j = cov (act (P.row.atIndex i) (square P.g))
      (act b (act (P.col.atIndex j) (axis P.g P.h P.s))) := by
  rw [probe,coeff,←act_comp,←act_comp,cov_inv]

theorem axis_trace (g h s : RatGroup) : (axis g h s).trace = 0 := by
  rw [axis,act_trace,br_trace]

theorem Pulse.test (P : Pulse D R) {b c : RatGroup}
    (h : ∀ i j, |P.probe b i j - P.probe c i j| ≤ S)
    (hx : X.trace = 0) :
    mag (act b X - act c X) ≤ 1728*R^6*mag X*S := by
  let F := fun T : View => act b T - act c T
  have hF (i) : mag (F (act (P.col.atIndex i) (axis P.g P.h P.s))) ≤ 12*R^3*S := by
    apply P.row.cov_bound
    · dsimp only [F]
      simp only [Matrix.trace_sub,act_trace,sub_self]
    intro j
    dsimp only [F]
    rw [cov_sub,←probe_eq,←probe_eq]
    exact h j i
  have ha : ∀ A B, F (A+B) = F A+F B := by
    intro A B
    dsimp only [F]
    rw [act_add,act_add]
    abel
  have hs : ∀ (r : ℝ) A, F (r • A) = r • F A := by
    intro r A
    dsimp only [F]
    rw [act_smul,act_smul,smul_sub]
  exact (P.col.extend (axis_trace _ _ _) F ha hs hF hx).trans (by ring_nf; exact le_rfl)

end Route.Flat
end
end

-- Source module FlatRecover
section

/-!
# Recovering the two-by-two entries up to sign

The two off-diagonal matrix units suffice. The determinant equation
controls the distance of a diagonal entry from the nearer sign.
-/

noncomputable section
namespace Route.Flat

open Finset

variable {X : View} {b c : RatGroup} {R M S L : ℝ} {D : Set RatGroup}

def up : View := !![0,1;0,0]
def down : View := !![0,0;1,0]

theorem up_trace : up.trace = 0 := by simp [up,Matrix.trace_fin_two]

theorem down_trace : down.trace = 0 := by simp [down,Matrix.trace_fin_two]

theorem mag_up : mag up = 1 := by simp [up,mag]

theorem mag_down : mag down = 1 := by simp [down,mag]

theorem unit_test {d : ℝ}
    (h₁ : mag (br X up) ≤ d) (h₂ : mag (br X down) ≤ d) :
    |X 0 1| ≤ d ∧ |X 1 0| ≤ d ∧ |X 0 0-X 1 1| ≤ d := by
  have a := mag_le.mp h₂ 0 0
  have b' := mag_le.mp h₁ 0 0
  have c' := mag_le.mp h₁ 0 1
  simp only [br,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] at a b' c'
  simp [up,down] at a b' c'
  exact ⟨a,b',c'⟩

theorem det_close {d : ℝ} (hd : X.det = 1) (hx : 0 ≤ X 0 0) (hm : mag X ≤ M)
    (ha : |X 0 1| ≤ d) (hb : |X 1 0| ≤ d) (hc : |X 0 0-X 1 1| ≤ d) :
    mag (X-1) ≤ 2*M*d+d := by
  have hp := (mag_nonneg X).trans hm
  have hd' := (abs_nonneg _).trans ha
  have hterm : 0 ≤ 2*M*d := by positivity
  have h : |X 0 0-1| ≤ 2*M*d := by
    rw [Matrix.det_fin_two] at hd
    calc
      _ ≤ |X 0 0-1| * |X 0 0+1| :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith [le_abs_self (X 0 0+1)])
      _ = |X 0 0*(X 0 0-X 1 1) + X 0 1*X 1 0| := by
        rw [←abs_mul]
        congr 1
        linarith
      _ ≤ _ := by
        apply le_trans (abs_add_le _ _)
        rw [abs_mul,abs_mul]
        linarith [mul_le_mul (mag_le.mp hm 0 0) hc (abs_nonneg _) hp,
          mul_le_mul (mag_le.mp hm 0 1) hb (abs_nonneg _) hp]
  have h' : |X 1 1-1| ≤ 2*M*d+d := by
    rw [show X 1 1-1 = (X 0 0-1)-(X 0 0-X 1 1) by ring]
    exact (abs_sub _ _).trans (add_le_add h hc)
  apply mag_le.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem det_sign {d : ℝ} (hd : X.det = 1) (hm : mag X ≤ M)
    (h₁ : mag (br X up) ≤ d) (h₂ : mag (br X down) ≤ d) :
    mag (X-1) ≤ 2*M*d+d ∨ mag (X+1) ≤ 2*M*d+d := by
  obtain ⟨ha,hb,hc⟩ := unit_test h₁ h₂
  rcases le_total 0 (X 0 0) with hx | hx
  · exact Or.inl (det_close hd hx hm ha hb hc)
  right
  have hd' : (-X).det = 1 := by rw [Matrix.det_fin_two] at hd; simpa [Matrix.det_fin_two] using hd
  have h := det_close (d:=d) hd' (by simp [hx]) (by rwa [mag_neg] : mag (-X) ≤ M)
    (by simpa only [Matrix.neg_apply,abs_neg] using ha)
    (by simpa only [Matrix.neg_apply,abs_neg] using hb) (by
      rw [Matrix.neg_apply,Matrix.neg_apply,show -X 0 0 - -X 1 1 = -(X 0 0 - X 1 1) by ring,abs_neg]
      exact hc)
  rw [show -X-1 = -(X+1) by abel,mag_neg] at h
  exact h

theorem move_br (b c : RatGroup) (X : View) :
    br (mat (c⁻¹*b)) X = mat c⁻¹ * (act b X - act c X) * mat b := by
  rw [mat_mul,br,mul_sub,sub_mul,act,act]
  have hb : mat b⁻¹ * mat b = 1 := by rw [←mat_mul,inv_mul_cancel,mat_one]
  have hc : mat c⁻¹ * mat c = 1 := by rw [←mat_mul,inv_mul_cancel,mat_one]
  have hc' : mat c⁻¹ * (mat c * X * mat c⁻¹) = X * mat c⁻¹ := by
    rw [←mul_assoc,←mul_assoc,hc,one_mul]
  rw [hc']
  simp only [mul_assoc,hb,mul_one]

theorem br_test (hb : mag (mat b) ≤ M) (hc : mag (mat c) ≤ M)
    (h : mag (act b X - act c X) ≤ L) :
    mag (br (mat (c⁻¹*b)) X) ≤ 4*M^2*L := by
  let A := act b X - act c X
  have hp := (mag_nonneg _).trans hc
  rw [move_br]
  have h₁ : mag (mat c⁻¹ * A) ≤ 2*M*L := by
    apply le_trans (mag_mul _ _)
    rw [mag_inv]
    linarith [mul_le_mul hc h (mag_nonneg _) hp]
  exact (mag_mul _ _).trans
    (by linarith [mul_le_mul h₁ hb (mag_nonneg _) ((mag_nonneg _).trans h₁)])

def distortion (M R : ℝ) := 2*M*(4*M^2+1)*(4*M^2)*(1728*R^6)

theorem Pulse.recover (P : Pulse D R) (hb : mag (mat b) ≤ M) (hc : mag (mat c) ≤ M)
    (h : ∀ i j, |P.probe b i j-P.probe c i j| ≤ S) :
    mag (mat b-mat c) ≤ distortion M R*S ∨ mag (mat b+mat c) ≤ distortion M R*S := by
  have hu := P.test h up_trace
  have hd := P.test h down_trace
  rw [mag_up,mul_one] at hu
  rw [mag_down,mul_one] at hd
  have hp := (mag_nonneg _).trans hc
  have hk : mag (mat (c⁻¹*b)) ≤ 2*M^2 := by
    rw [mat_mul]
    apply le_trans (mag_mul _ _)
    rw [mag_inv]
    linarith [mul_le_mul hc hb (mag_nonneg _) hp]
  let d := 4*M^2*(1728*R^6*S)
  have ht (Y : View) (hy : mag Y ≤ 2*(2*M^2)*d+d) :
      mag (mat c*Y) ≤ distortion M R*S := by
    apply le_trans (mag_mul _ _)
    have hm := mul_le_mul hc hy (mag_nonneg _) hp
    unfold distortion
    dsimp only [d] at hm
    linarith
  rcases det_sign (mat_det _) hk (br_test hb hc hu) (br_test hb hc hd) with h₁ | h₂
  · left
    have h₁' := ht _ h₁
    rwa [mul_sub,←mat_mul,mul_inv_cancel_left,mul_one] at h₁'
  · right
    have h₂' := ht _ h₂
    rwa [mul_add,←mat_mul,mul_inv_cancel_left,mul_one] at h₂'

end Route.Flat
end
end

-- Source module FlatLines
section

/-!
# Traceless line stabilizers are metabelian

The centralizer calculation includes the isotropic case. It only
requires a single nonzero test against the traceless matrix.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped commutatorElement

variable {X Y Z : View} {g h : RatGroup}

theorem mat_injective : Function.Injective mat := by
  intro g h he
  apply Subtype.ext
  ext i j
  have hh := congrArg (fun A : View => A i j) he
  change (g.val i j : ℝ) = (h.val i j : ℝ) at hh
  exact_mod_cast hh

theorem cov_nonzero (ht : X.trace = 0) (hne : X ≠ 0) :
    ∃ T : View, cov T X ≠ 0 := by
  by_contra! h
  have h₁ := h up
  have h₂ := h down
  have h₃ := h !![1,0;0,0]
  simp only [cov,ht,mul_zero,zero_sub,Matrix.trace_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two] at h₁ h₂ h₃
  simp [up,down] at h₁ h₂ h₃
  rw [Matrix.trace_fin_two] at ht
  apply hne
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem central_core (ht : X.trace = 0) (hne : X ≠ 0) (he : br X Y = 0) :
    ∃ t : ℝ, core Y = t • X := by
  obtain ⟨T,hT⟩ := cov_nonzero ht hne
  have hh := bracket_triple T X Y
  rw [he,br,mul_zero,zero_mul,sub_zero,core_of_trace ht,eq_comm,sub_eq_zero] at hh
  refine ⟨(cov T X)⁻¹*cov T Y,?_⟩
  rw [mul_smul,hh,inv_smul_smul₀ hT]

theorem central_commute (ht : X.trace = 0) (hne : X ≠ 0)
    (hy : br Y X = 0) (hz : br Z X = 0) : br Y Z = 0 := by
  obtain ⟨t,he⟩ := central_core ht hne (show br X Z = 0 by rw [br_flip,hz,neg_zero])
  rw [←br_core_right,he,br_smul_right,hy,smul_zero]

def line (X : View) : Subgroup RatGroup where
  carrier := {g | ∃ a : ℝ, a ≠ 0 ∧ act g X = a • X}
  one_mem' := ⟨1,one_ne_zero,by rw [act_one,one_smul]⟩
  mul_mem' := by
    rintro g h ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    exact ⟨b*a,mul_ne_zero hb ha,by rw [←act_comp,hb',act_smul,ha',mul_smul]⟩
  inv_mem' := by
    rintro g ⟨a,ha,he⟩
    refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
    have hh := congrArg (act g⁻¹) he
    rw [act_comp,inv_mul_cancel,act_one,act_smul] at hh
    exact (inv_smul_eq_iff₀ ha).mpr hh |>.symm

theorem mem_line (ht : X.trace = 0) (hne : X ≠ 0) (hb : br X (act g X) = 0) :
    g ∈ line X := by
  obtain ⟨a,ha⟩ := central_core ht hne hb
  rw [core_of_trace ((act_trace g X).trans ht)] at ha
  refine ⟨a,?_,ha⟩
  intro h
  apply hne
  rw [h,zero_smul] at ha
  have h' := congrArg (act g⁻¹) ha
  rwa [act_comp,inv_mul_cancel,act_one,act_zero] at h'

theorem comm_fixed (hg : g ∈ line X) (hh : h ∈ line X) :
    act ⁅g,h⁆ X = X := by
  obtain ⟨a,ha,ea⟩ := hg
  obtain ⟨b,hb,eb⟩ := hh
  have h₁ : act g⁻¹ X = a⁻¹ • X := by
    have h' := congrArg (act g⁻¹) ea
    rw [act_comp,inv_mul_cancel,act_one,act_smul] at h'
    exact ((inv_smul_eq_iff₀ ha).mpr h').symm
  have h₂ : act h⁻¹ X = b⁻¹ • X := by
    have h' := congrArg (act h⁻¹) eb
    rw [act_comp,inv_mul_cancel,act_one,act_smul] at h'
    exact ((inv_smul_eq_iff₀ hb).mpr h').symm
  rw [commutatorElement_def,←act_comp,←act_comp,←act_comp]
  simp only [h₂,h₁,act_smul,eb,ea]
  rw [smul_comm b a,inv_smul_smul₀ ha,inv_smul_smul₀ hb]

theorem line_metabelian (ht : X.trace = 0) (hne : X ≠ 0) :
    ∀ a ∈ line X, ∀ b ∈ line X, ∀ c ∈ line X, ∀ d ∈ line X, Commute ⁅a,b⁆ ⁅c,d⁆ := by
  intro a ha b hb c hc d hd
  have h₁ := (act_fixed_iff _ _).mp (comm_fixed ha hb)
  have h₂ := (act_fixed_iff _ _).mp (comm_fixed hc hd)
  have h₃ := central_commute ht hne h₁ h₂
  rw [br,sub_eq_zero,←mat_mul,←mat_mul] at h₃
  exact mat_injective h₃

end Route.Flat
end
end

-- Source module FlatBudget
section

/-!
# Parameters and rational directions of the scalar growth argument

The fine resolution is r^T and each step asks for x*y^T separated
values. The auxiliary indices a and b are both short compared with T.
-/

noncomputable section
namespace Route.Flat

open Finset

structure Budget where
  r : ℝ
  x : ℝ
  y : ℝ
  a : ℕ
  b : ℕ
  T : ℕ
  hr : 0 < r
  hx : 16 ≤ x
  hy : 1 ≤ y
  inv : r*x = 1
  sa : 8 ≤ a
  sb : 7*a+2 ≤ b
  st : 6*a+b+2 ≤ T
  grow : x^4 ≤ y^(a-6)
  mesh : 6*x*y^T * r^(T-6*a-b) ≤ 1

structure Seed (P : Budget) (A : Finset ℝ) : Prop where
  zero : 0 ∈ A
  one : 1 ∈ A
  box : ∀ z ∈ A, |z| ≤ P.x
  sep : ∀ i : ℕ, i ≤ P.T → Pack A (P.r^i) (P.y^i)

variable {P : Budget} {A : Finset ℝ} {i j : ℕ}

theorem Budget.xpos (P : Budget) : 0 < P.x := by linarith [P.hx]

theorem Budget.ypos (P : Budget) : 0 < P.y := by linarith [P.hy]

theorem Budget.thin (P : Budget) : 16*P.r ≤ 1 := by
  calc
    _ = P.r*16 := mul_comm _ _
    _ ≤ P.r*P.x := mul_le_mul_of_nonneg_left P.hx P.hr.le
    _ = _ := P.inv

theorem Budget.small (P : Budget) : P.r ≤ 1 := by linarith [P.hr,P.thin]

theorem Budget.pos (P : Budget) (i : ℕ) : 0 < P.r^i := pow_pos P.hr _

theorem Budget.desc (P : Budget) (h : i ≤ j) : P.r^j ≤ P.r^i :=
  pow_le_pow_of_le_one P.hr.le P.small h

theorem Budget.drop (P : Budget) (h : i < j) : 16 * P.r^j ≤ P.r^i := by
  calc
    _ ≤ 16 * P.r^(i+1) := mul_le_mul_of_nonneg_left (P.desc h) (by norm_num)
    _ = (16*P.r) * P.r^i := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_left (P.pos i).le P.thin

theorem Budget.shift (P : Budget) (i : ℕ) : P.x * P.r^(i+1) = P.r^i := by
  rw [pow_succ',←mul_assoc,mul_comm P.x,P.inv,one_mul]

theorem Budget.pair (P : Budget) :
    3*P.x*P.y^P.T ≤ P.y^(P.T-6*P.a) * P.y^P.b := by
  have h := P.sb
  have ht := P.st
  have ha := P.sa
  have hm : P.a-6 ≤ P.b-6*P.a := by omega
  have h₁ : 3*P.x ≤ P.x^4 := by
    have h₂ := pow_le_pow_right₀ (show 1 ≤ P.x by linarith [P.hx])
      (show 2 ≤ (4:ℕ) by decide)
    exact le_trans (by nlinarith [P.hx] : 3*P.x ≤ P.x^2) h₂
  calc
    _ ≤ P.y^(P.b-6*P.a)*P.y^P.T :=
      mul_le_mul_of_nonneg_right
        ((h₁.trans P.grow).trans (pow_le_pow_right₀ P.hy hm)) (pow_pos P.ypos _).le
    _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega

def diffs (A : Finset ℝ) := image₂ (· - ·) A A

def slopes (P : Budget) (A : Finset ℝ) : Finset ℝ :=
  image₂ (· / ·) (diffs A) ((diffs A).filter (fun z => P.r^P.a ≤ |z|))

theorem difference {z : ℝ} (hz : z ∈ diffs A) :
    z ∈ expr A 1 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hz
  exact sub_expr (from_base hx 0) (from_base hy 0)

theorem seed_delta (S : Seed P A) {z : ℝ} (hz : z ∈ diffs A) :
    |z| ≤ 2*P.x := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hz
  exact (abs_sub x y).trans (by linarith [S.box _ hx,S.box _ hy])

theorem slope_rep {z : ℝ} (hz : z ∈ slopes P A) :
    ∃ n ∈ diffs A, ∃ d ∈ diffs A, P.r^P.a ≤ |d| ∧ n/d = z := by
  obtain ⟨n,hn,d,hd,rfl⟩ := mem_image₂.mp hz
  exact ⟨n,hn,d,(mem_filter.mp hd).1,(mem_filter.mp hd).2,rfl⟩

theorem slope_zero (S : Seed P A) : 0 ∈ slopes P A := by
  have h := P.desc (Nat.zero_le P.a)
  rw [pow_zero] at h
  have h₀ : 0 ∈ diffs A := mem_image₂.mpr ⟨0,S.zero,0,S.zero,sub_self _⟩
  have h₁ : 1 ∈ diffs A := mem_image₂.mpr ⟨1,S.one,0,S.zero,sub_zero _⟩
  exact mem_image₂.mpr ⟨0,h₀,1,mem_filter.mpr ⟨h₁,by simpa only [abs_one] using h⟩,
    zero_div _⟩

def Net (P : Budget) (A : Finset ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ q ∈ slopes P A, |t-q| < P.r^(P.T-5*P.a)

end Route.Flat
end
end
