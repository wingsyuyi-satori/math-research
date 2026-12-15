module

public import FlatJoin
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section

-- Source module FlatLie
section

/-!
# Extracting a single transverse conjugate

The same frame that produced the scalar coordinates prevents the
commutator iteration from collapsing. A bounded expression suffices,
since some individual adjoint word already gives the lower bound.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

variable {K D : Set RatGroup} {X Y Z : View} {R : ℝ} {n : ℕ}

theorem br_add_right (X Y Z : View) : br X (Y+Z) = br X Y + br X Z := by
  rw [br,br,br,mul_add,add_mul]
  abel

theorem Built.extract_term (h : Built K Y n Z) (H : Alphabet K) (X : View) (b : RatGroup) :
    ∃ g ∈ K^n, mag (br X (act b Z)) ≤ 2^n * mag (br X (act (b*g) Y)) := by
  induction h generalizing b with
  | base => exact ⟨1,Set.one_mem_pow H.one,by rw [mul_one,pow_zero,one_mul]⟩
  | zero =>
    refine ⟨1,Set.one_mem_pow H.one,?_⟩
    rw [act_zero,br,mul_zero,zero_mul,sub_zero,mag_zero,pow_zero,one_mul]
    exact mag_nonneg _
  | @keep n Z _ ih =>
    obtain ⟨g,hg,he⟩ := ih b
    exact ⟨_,Set.pow_subset_pow_right H.one (Nat.le_succ n) hg,
      he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (Nat.le_succ n)) (mag_nonneg _))⟩
  | @move n Z u hu _ ih =>
    obtain ⟨g,hg,he⟩ := ih (b*u)
    refine ⟨u*g,by rw [pow_succ']; exact Set.mul_mem_mul hu hg,?_⟩
    rw [act_comp,←mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.le_succ n)) (mag_nonneg _))
  | @plus n Z W _ _ ih ik =>
    obtain ⟨g,hg,he⟩ := ih b
    obtain ⟨k,hk,hf⟩ := ik b
    rw [act_add,br_add_right,pow_succ (2:ℝ) n]
    rcases le_total (mag (br X (act b Z))) (mag (br X (act b W))) with hl | hl
    · exact ⟨_,Set.pow_subset_pow_right H.one (Nat.le_succ n) hk,
        (mag_add _ _).trans (by linarith)⟩
    · exact ⟨_,Set.pow_subset_pow_right H.one (Nat.le_succ n) hg,
        (mag_add _ _).trans (by linarith)⟩
  | @minus n Z W _ _ ih ik =>
    obtain ⟨g,hg,he⟩ := ih b
    obtain ⟨k,hk,hf⟩ := ik b
    rw [act_sub,br_sub_right,pow_succ (2:ℝ) n]
    rcases le_total (mag (br X (act b Z))) (mag (br X (act b W))) with hl | hl
    · exact ⟨_,Set.pow_subset_pow_right H.one (Nat.le_succ n) hk,
        (mag_sub _ _).trans (by linarith)⟩
    · exact ⟨_,Set.pow_subset_pow_right H.one (Nat.le_succ n) hg,
        (mag_sub _ _).trans (by linarith)⟩

theorem bound_br {d : ℝ} (ht : X.trace = 0)
    (h₁ : mag (br X up) ≤ d) (h₂ : mag (br X down) ≤ d) : mag X ≤ d := by
  obtain ⟨ha,hb,hc⟩ := unit_test h₁ h₂
  rw [Matrix.trace_fin_two] at ht
  have hu := abs_le.mp hc
  have hp := (abs_nonneg _).trans ha
  unfold mag
  exact max_le (max_le (abs_le.mpr ⟨by linarith,by linarith⟩) ha)
    (max_le hb (abs_le.mpr ⟨by linarith,by linarith⟩))

theorem Orbit.transverse (O : Orbit D R Y) (hy : Y.trace = 0) (hx : X.trace = 0) :
    ∃ j, mag X ≤ 144*R^3*mag (br X (act (O.atIndex j) Y)) := by
  let f := fun i => mag (br X (act (O.atIndex i) Y))
  obtain ⟨j,_,hj⟩ := exists_max_image univ f univ_nonempty
  have h (i) : mag (br X (act (O.atIndex i) Y)) ≤ f j := hj i (mem_univ _)
  have hh (W : View) (ht : W.trace = 0) :
      mag (br X W) ≤ 144*R^3*mag W*f j :=
    O.extend hy (br X) (br_add_right X) (fun r A => br_smul_right X A r) h ht
  have hu := hh _ up_trace
  have hd := hh _ down_trace
  rw [mag_up,mul_one] at hu
  rw [mag_down,mul_one] at hd
  exact ⟨j,bound_br hx hu hd⟩

def lieCost (R : ℝ) := 144*R^3*(12*R^3)*2^10

theorem Pulse.transverse (P : Pulse D R) (H : Alphabet D)
    (hx : X.trace = 0) (hy : Y.trace = 0) :
    ∃ g ∈ (D^4)^10, mag X * mag Y ≤ lieCost R * mag (br X (act g Y)) := by
  obtain ⟨j,hj⟩ := P.col.transverse (axis_trace _ _ _) hx
  obtain ⟨i,hi⟩ := P.row.extract hy
  rw [←cov_inv] at hi
  have hm : D^2 ⊆ D^4 := Set.pow_subset_pow_right H.one (by decide)
  have ha : Built (D^4) Y 1 (act (P.row.atIndex i)⁻¹ Y) :=
    Built.move (hm ((H.power 2).inv (P.row.member H i))) .base
  have hb := (ha.projection P.frm).move (hm (P.col.member H j))
  obtain ⟨g,hg,hg'⟩ := hb.extract_term (H.power 4) X 1
  rw [act_one,one_mul,project,act_smul,br_smul_right,mag_smul] at hg'
  have hr : 0 ≤ R := by linarith [P.row.ctrl.pos]
  have h₁ := mul_le_mul hj hi (mag_nonneg _) ((mag_nonneg _).trans hj)
  have h₂ := mul_le_mul_of_nonneg_left hg'
    (by positivity : 0 ≤ 144*R^3*(12*R^3))
  refine ⟨g,hg,?_⟩
  unfold lieCost
  linarith

end Route.Flat
end
end

-- Source module FlatCommutator
section

/-!
# Quantitative motion of a short group commutator

The first-order brackets used in the lower bound are exact, since
subtracting a scalar matrix has no effect on a bracket.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise commutatorElement

variable {D K : Set RatGroup} {x y g : RatGroup} {M R : ℝ} {n : ℕ}

theorem mag_mat (x : RatGroup) : mag (mat x) ≤ distOne x+1 := by
  have h := mag_add (mat x-1) 1
  rw [sub_add_cancel,mag_one] at h
  exact h

theorem dist_conj (hg : mag (mat g) ≤ M) (y : RatGroup) :
    distOne (g*y*g⁻¹) ≤ 4*M^2*distOne y := by
  have h := ((Approx.base y).conjugate hg).near
  rwa [mul_one] at h

theorem comm_br (x y : RatGroup) :
    br (mat x) (mat y) = (mat ⁅x,y⁆-1)*mat (y*x) := by
  rw [sub_mul,one_mul,←mat_mul,commutatorElement_def]
  have h : x*y*x⁻¹*y⁻¹*(y*x) = x*y := by
    rw [←mul_assoc,mul_assoc (x*y*x⁻¹) y⁻¹ y,inv_mul_cancel,mul_one,
      mul_assoc (x*y) x⁻¹ x,inv_mul_cancel,mul_one]
  rw [h,mat_mul,mat_mul,br]

theorem br_comm (x y : RatGroup) :
    mat ⁅x,y⁆-1 = br (mat x) (mat y) * mat (y*x)⁻¹ := by
  rw [comm_br,mul_assoc,←mat_mul,mul_inv_cancel,mat_one,mul_one]

theorem near_mul (hx : distOne x ≤ 1) (hy : distOne y ≤ 1) :
    mag (mat (y*x)) ≤ 8 := by
  rw [mat_mul]
  apply le_trans (mag_mul _ _)
  have h₁ : mag (mat x) ≤ 2 := by linarith [mag_mat x]
  have h₂ : mag (mat y) ≤ 2 := by linarith [mag_mat y]
  linarith [mul_le_mul h₂ h₁ (mag_nonneg _) (by norm_num)]

theorem comm_upper (hx : distOne x ≤ 1) (hy : distOne y ≤ 1) :
    distOne ⁅x,y⁆ ≤ 64*distOne x*distOne y := by
  have hb : mag (br (mat x) (mat y)) ≤ 4*distOne x*distOne y := by
    rw [show br (mat x) (mat y) = br (mat x-1) (mat y-1) by unfold br; noncomm_ring]
    exact mag_br _ _
  rw [distOne,br_comm]
  apply le_trans (mag_mul _ _)
  rw [mag_inv]
  linarith [mul_le_mul hb (near_mul hx hy) (mag_nonneg _) ((mag_nonneg _).trans hb)]

theorem comm_lower (hx : distOne x ≤ 1) (hy : distOne y ≤ 1) :
    mag (br (mat x) (mat y)) ≤ 16*distOne ⁅x,y⁆ := by
  rw [comm_br]
  apply le_trans (mag_mul _ _)
  rw [distOne]
  linarith [mul_le_mul_of_nonneg_left (near_mul hx hy) (mag_nonneg (mat ⁅x,y⁆-1))]

theorem conjugate_signal (g y : RatGroup) : act g (signal y) = signal (g*y*g⁻¹) := by
  rw [signal,signal,act_core,act,mat_mul,mat_mul]

theorem comm_mem (H : Alphabet K) (hg : g ∈ K^40) (hx : x ∈ K^n) (hy : y ∈ K) :
    ⁅x,g*y*g⁻¹⁆ ∈ K^(2*n+162) := by
  have h₁ := in_length (in_length hg (H.pad hy (le_refl 1))) ((H.power _).inv hg)
  rw [commutatorElement_def,show 2*n+162 = n+81+n+81 by omega]
  exact in_length (in_length (in_length hx h₁) ((H.power _).inv hx)) ((H.power _).inv h₁)

theorem Pulse.shrink (P : Pulse D R) (H : Alphabet D) (HK : Alphabet K)
    (hd : D ⊆ K) (hM : ∀ g ∈ D^40, mag (mat g) ≤ M)
    (hx : x ∈ K^n) (hy : y ∈ K)
    (ht : 2*distOne x ≤ 1) (hu : 2*distOne y ≤ 1) (hv : 4*M^2*distOne y ≤ 1) :
    ∃ z ∈ K^(2*n+162),
      distOne x*distOne y ≤ 64*lieCost R*distOne z ∧
      distOne z ≤ 256*M^2*distOne x*distOne y := by
  obtain ⟨g,hg,hg'⟩ := P.transverse H (show (signal x).trace = 0 from core_trace _)
    (show (signal y).trace = 0 from core_trace _)
  rw [←pow_mul] at hg
  have hgK : g ∈ K^40 := Set.pow_subset_pow_left hd hg
  have hnear := dist_conj (hM g hg) y
  have hgn := hnear.trans hv
  have hxn : distOne x ≤ 1 := by linarith
  refine ⟨_,comm_mem HK hgK hx hy,?_,?_⟩
  · rw [conjugate_signal,signal,signal,signal,br_core_left,br_core_right] at hg'
    have hr : 0 ≤ R := by linarith [P.row.ctrl.pos]
    have hl : 0 ≤ lieCost R := by unfold lieCost; positivity
    have hlow := mul_le_mul (signal_lower ht) (signal_lower hu) (dist_nonneg _)
      (by linarith [mag_nonneg (signal x)])
    have hl' := mul_le_mul_of_nonneg_left (comm_lower hxn hgn) hl
    unfold signal at hlow
    linarith
  · exact (comm_upper hxn hgn).trans
      (by linarith [mul_le_mul_of_nonneg_left hnear (dist_nonneg x)])

end Route.Flat
end
end

-- Source module FlatStop
section

/-!
# Stopping the commutator construction at a prescribed radius

The iteration count is fixed in advance. The first step that drops
below q cannot overshoot it by more than the displayed factor.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

def totalLength : ℕ → ℕ → ℕ
  | 0,n => n
  | k+1,n => totalLength k (2*n+162)

theorem totalLength_le (k n : ℕ) : n ≤ totalLength k n := by
  induction k generalizing n with
  | zero => rw [totalLength]
  | succ k ih =>
    rw [totalLength]
    exact le_trans (by omega) (ih (2*n+162))

variable {D K : Set RatGroup} {R M q : ℝ} {x y : RatGroup} {k n : ℕ}

theorem Pulse.first_hit (P : Pulse D R) (H : Alphabet D) (HK : Alphabet K)
    (hd : D ⊆ K) (hM : ∀ g ∈ D^40, mag (mat g) ≤ M)
    (hy : y ∈ K) (hu : 2*distOne y ≤ 1) (hv : 4*M^2*distOne y ≤ 1)
    (hw : 256*M^2*distOne y ≤ 1) (hx : x ∈ K^n) (ht : 2*distOne x ≤ 1)
    (hlo : q*distOne y ≤ 64*lieCost R*distOne x)
    (hbudget : (256*M^2*distOne y)^k*distOne x ≤ q) :
    ∃ z ∈ K^(totalLength k n), q*distOne y ≤ 64*lieCost R*distOne z ∧ distOne z ≤ q := by
  induction k generalizing n x with
  | zero =>
    rw [pow_zero,one_mul] at hbudget
    exact ⟨x,hx,hlo,hbudget⟩
  | succ k ih =>
    by_cases he : distOne x ≤ q
    · exact ⟨x,Set.pow_subset_pow_right HK.one (totalLength_le _ _) hx,hlo,he⟩
    obtain ⟨z,hz,h₁,h₂⟩ := P.shrink H HK hd hM hx hy ht hu hv
    have hp := dist_nonneg y
    have h₃ : distOne z ≤ 256*M^2*distOne y*distOne x :=
      h₂.trans (by ring_nf; exact le_rfl)
    have h₄ : distOne z ≤ distOne x :=
      h₃.trans (mul_le_of_le_one_left (dist_nonneg x) hw)
    have h₅ := (mul_le_mul_of_nonneg_right (le_of_not_ge he) hp).trans h₁
    rw [totalLength]
    refine ih hz (by linarith) h₅ ?_
    rw [pow_succ,mul_assoc ((256*M^2*distOne y)^k)] at hbudget
    exact le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity)) hbudget

theorem Pulse.tune (P : Pulse D R) (H : Alphabet D) (HK : Alphabet K)
    (hd : D ⊆ K) (hM : ∀ g ∈ D^40, mag (mat g) ≤ M)
    (hy : y ∈ K) (hu : 2*distOne y ≤ 1) (hw : 256*M^2*distOne y ≤ 1)
    (hq : q ≤ 1) (hbudget : (256*M^2*distOne y)^k*distOne y ≤ q) :
    ∃ z ∈ K^(totalLength k 1), q*distOne y ≤ 64*lieCost R*distOne z ∧ distOne z ≤ q := by
  have hv : 4*M^2*distOne y ≤ 1 := by linarith
  have h₁ := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ (144:ℝ) by norm_num) (one_le_pow₀ P.row.ctrl.pos (n:=3))
  have h₂ := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ (12:ℝ) by norm_num) (one_le_pow₀ P.row.ctrl.pos (n:=3))
  have h₃ : 1 ≤ 64*lieCost R := by
    unfold lieCost
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) (by norm_num))
  exact P.first_hit H HK hd hM hy hu hv hw (HK.pad hy (le_refl 1)) hu
    (mul_le_mul_of_nonneg_right (hq.trans h₃) (dist_nonneg _)) hbudget

end Route.Flat
end
end

-- Source module FlatCluster
section

/-!
# A finite scalar-to-group growth step

Only separated subsets of the original set K are required. The
larger powers appearing in the conclusion have explicit fixed length.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

def width (j : ℕ) := totalLength j 1 + 5

def blockLength (m j : ℕ) := width j * wordCost (branch (depth m))

def scalarScale (m : ℕ) (z : ℝ) := ((z^(supply m))⁻¹)^(levels m)

def blockSize (m : ℕ) (z : ℝ) := ((z^(supply m))^(levels m-stride m))^3

def Source (K : Set RatGroup) (M R z : ℝ) (m : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ supply m → ∃ B : Finset RatGroup, ∃ s : ℝ,
    ↑B ⊆ K ∧ GroupSep B s ∧
    2*(distortion M R*(2*((z^i)⁻¹)^(levels m))) < s ∧
    2*((z^i)^(stride m))^9 ≤ (B.card:ℝ)

variable {K D : Set RatGroup} {M R L z q t u v r : ℝ} {m j n : ℕ} {y x : RatGroup}

theorem tolerance_mono (hr : 0 ≤ r) (hR : 1 ≤ R)
    (h : t ≤ distOne x) (h' : distOne x ≤ q)
    (hg : factor R n * (u+2*errorCost M (branch n)*q^2) < r*(t/2)) :
    Tolerance M R n r (distOne x) u := by
  have hR₀ : 0 ≤ R := by linarith
  have hf : 0 ≤ factor R n := by unfold factor signalCost; positivity
  have hE : 0 ≤ 2*errorCost M (branch n) := by linarith [error_one M (branch n)]
  have hs := pow_le_pow_left₀ (dist_nonneg x) h' 2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hE)) hf)
    (hg.trans_le (mul_le_mul_of_nonneg_left (by linarith) hr))

theorem Pulse.cluster (P : Pulse D R) (H : Alphabet D) (HK : Alphabet K)
    (hf : K.Finite) (hd : D ⊆ K) (hL : ∀ g ∈ D^40, mag (mat g) ≤ L)
    (hy : y ∈ K) (hy₁ : 2*distOne y ≤ 1) (hy₂ : 256*L^2*distOne y ≤ 1)
    (hq : 2*q ≤ 1) (hbudget : (256*L^2*distOne y)^j*distOne y ≤ q)
    (ht : 64*lieCost R*t ≤ q*distOne y)
    (hm : 2 ≤ m) (hz : 16 ≤ z) (hM : 1 ≤ M)
    (hmag : ∀ g ∈ K^(width j), mag (mat g) ≤ M)
    (hbox : (48*R^2*M^2)^(2^(depth m) : ℕ) ≤ z)
    (hsource : Source K M R z m)
    (hu : 0 < u)
    (hgap : factor R (depth m) * (u+2*errorCost M (branch (depth m))*q^2) <
      scalarScale m z*(t/2))
    (hv : errorCost M (branch (depth m))*q ≤ v) :
    Cluster K (blockLength m j) u v (blockSize m z) := by
  classical
  have hR := P.row.ctrl.pos
  have hr : 0 < R := by linarith
  have hz₀ : 0 < z := by linarith
  have hj : 5 ≤ width j := by unfold width; omega
  let C := hf.toFinset ^ 5
  have he : (C : Set RatGroup) = K^5 := by rw [Finset.coe_pow,Set.Finite.coe_toFinset]
  have hc : ↑C ⊆ K^(width j) := by rw [he]; exact Set.pow_subset_pow_right HK.one hj
  have hC : ∀ b ∈ C, mag (mat b) ≤ M := fun b hb => hmag _ (hc hb)
  have hmem (b : RatGroup) (hb : b ∈ K) (l : RatGroup) (hl : l ∈ D^2)
      (r : RatGroup) (hr : r ∈ D^2) : l*b*r ∈ C := by
    change l*b*r ∈ (C : Set RatGroup)
    rw [he]
    have h₂ : D^2 ⊆ K^2 := Set.pow_subset_pow_left hd
    exact in_length (in_length (h₂ hl) (HK.pad hb (le_refl 1))) (h₂ hr)
  obtain ⟨x,hx,hlo,hhi⟩ := P.tune H HK hd hL hy hy₁ hy₂ (by linarith) hbudget
  have hx' : x ∈ K^(width j) :=
    Set.pow_subset_pow_right HK.one (Nat.le_add_right _ _) hx
  have ht' : t ≤ distOne x := le_of_mul_le_mul_left (ht.trans hlo)
    (by unfold lieCost; positivity)
  have hsup := P.scalar_supply H hm hz hM hC hbox (by
    intro i hi hi'
    obtain ⟨B,s,hB,hsep,hs,hc'⟩ := hsource i hi hi'
    exact ⟨B,s,hsep,fun b hb => hmag _ (HK.pad (hB hb) (by omega)),
      fun b hb => hmem _ (hB hb),hs,hc'⟩)
  obtain ⟨S,hS,hsep,hn⟩ := hsup
  have hs : 0 ≤ scalarScale m z := by unfold scalarScale; positivity
  have htol := tolerance_mono hs hR ht' hhi hgap
  have hsub : D^4 ⊆ K^(width j) := Set.pow_subset_pow hd HK.one (by omega)
  obtain ⟨B,hB,hsep',hn',hnear⟩ := P.block H (HK.power _) hsub hc hmag hS hsep hs
    hx' (by linarith) hu htol
  refine ⟨B,?_,hsep',?_,?_⟩
  · rwa [blockLength,pow_mul]
  · intro b hb
    exact (hnear _ hb).trans ((mul_le_mul_of_nonneg_left hhi
      (by linarith [error_one M (branch (depth m))])).trans hv)
  · rw [hn',Nat.cast_pow,blockSize]
    exact pow_le_pow_left₀ (by positivity) hn _

end Route.Flat
end
end
