module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NoncommRing

@[expose] public section

-- Source module FlatRates
section

/-!
# Upper exponential rates along a sequence of shell indices
-/

noncomputable section
namespace Route.Flat

open Finset

open Filter

/-- The shell indices in a putative sequence of counterexamples. -/
structure Scale where
  n : ℕ → ℕ
  grows : Tendsto n atTop atTop

def Scale.E (S : Scale) (a : ℝ) (i : ℕ) : ℝ := (2:ℝ)^(a*(S.n i:ℝ))

variable {S : Scale} {a b : ℝ} {f g : ℕ → ℝ} {i : ℕ}

theorem Scale.pos (S : Scale) : ∀ᶠ i in atTop, 0 < S.n i :=
  S.grows.eventually (eventually_gt_atTop 0)

theorem Scale.e_pos (S : Scale) (a : ℝ) (i : ℕ) : 0 < S.E a i := by
  unfold E
  positivity

theorem Scale.e_lt (S : Scale) (h : a < b) : ∀ᶠ i in atTop, S.E a i < S.E b i := by
  filter_upwards [S.pos] with i hi
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (mul_lt_mul_of_pos_right h (Nat.cast_pos.mpr hi))

theorem Scale.e_le (S : Scale) (h : a ≤ b) (i : ℕ) : S.E a i ≤ S.E b i :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

theorem Scale.e_grows (S : Scale) (h : 0 < a) : Tendsto (S.E a) atTop atTop := by
  have ht : Tendsto (fun i => (S.n i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.grows
  exact (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
    (ht.const_mul_atTop h)

@[simp] theorem Scale.e_zero (S : Scale) (i : ℕ) : S.E 0 i = 1 := by simp [E]

theorem Scale.e_one (S : Scale) (i : ℕ) : S.E 1 i = (2:ℝ)^(S.n i) := by simp [E]

theorem Scale.e_nat (S : Scale) (n i : ℕ) : S.E n i = (2:ℝ)^(n*S.n i) := by
  rw [E,←Nat.cast_mul,Real.rpow_natCast]

theorem Scale.e_mul (S : Scale) (a b : ℝ) (i : ℕ) :
    S.E a i * S.E b i = S.E (a+b) i := by
  rw [E,E,E,add_mul,Real.rpow_add (by norm_num : (0:ℝ) < 2)]

theorem Scale.e_inv (S : Scale) (a : ℝ) (i : ℕ) : (S.E a i)⁻¹ = S.E (-a) i := by
  rw [E,E,neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]

theorem Scale.e_pow (S : Scale) (a : ℝ) (n i : ℕ) :
    (S.E a i)^n = S.E (a*n) i := by
  rw [E,E,mul_right_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (a*(S.n i:ℝ)) n]

/-- A one-sided bound, including eventual nonnegativity. -/
structure Upper (S : Scale) (f : ℕ → ℝ) (a : ℝ) : Prop where
  nn : ∀ᶠ i in atTop, 0 ≤ f i
  bound : ∀ b : ℝ, a < b → ∀ᶠ i in atTop, f i ≤ S.E b i

abbrev Tiny (S : Scale) (f : ℕ → ℝ) := Upper S f 0

theorem Scale.upper (S : Scale) (a : ℝ) : Upper S (S.E a) a :=
  ⟨Eventually.of_forall (fun _ => (S.e_pos _ _).le),
    fun _ h => Eventually.of_forall (S.e_le h.le)⟩

theorem Scale.tiny (S : Scale) {c : ℝ} (hc : 0 ≤ c) : Tiny S (fun _ => c) :=
  ⟨Eventually.of_forall (fun _ => hc),fun _ hb => (S.e_grows hb).eventually
    (eventually_ge_atTop c)⟩

theorem Upper.lt (hf : Upper S f a) (h : a < b) :
    ∀ᶠ i in atTop, f i < S.E b i := by
  obtain ⟨c,ha,hb⟩ := exists_between h
  filter_upwards [hf.bound _ ha,S.e_lt hb] with i h₁ h₂ using h₁.trans_lt h₂

theorem Upper.mono (hg : Upper S g a) (h : ∀ᶠ i in atTop, 0 ≤ f i ∧ f i ≤ g i) :
    Upper S f a := by
  refine ⟨h.mono (fun _ h => h.1),?_⟩
  intro b hb
  filter_upwards [hg.bound _ hb,h] with i hd hi using hi.2.trans hd

theorem Upper.weaken (hf : Upper S f a) (h : a ≤ b) : Upper S f b :=
  ⟨hf.nn,fun _ hc => hf.bound _ (h.trans_lt hc)⟩

theorem Upper.mul (hf : Upper S f a) (hg : Upper S g b) :
    Upper S (fun i => f i * g i) (a+b) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.nn,hg.nn] with i hi hj using mul_nonneg hi hj
  intro c h
  let d := (c-a-b)/2
  have ha : a < a+d := by dsimp [d]; linarith
  have hb : b < b+d := by dsimp [d]; linarith
  filter_upwards [hf.bound _ ha,hg.bound _ hb,hg.nn] with i hi hj hp
  have hm := mul_le_mul hi hj hp (S.e_pos _ _).le
  rw [S.e_mul,show a+d+(b+d)=c by dsimp [d]; ring] at hm
  exact hm

theorem Upper.pow (hf : Upper S f a) (n : ℕ) :
    Upper S (fun i => f i^n) (a*n) := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,mul_zero]; exact S.tiny (by norm_num)
  | succ n ih =>
    simp only [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul hf

theorem Upper.add (hf : Upper S f a) (hg : Upper S g a) :
    Upper S (fun i => f i + g i) a := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.nn,hg.nn] with i hi hj using add_nonneg hi hj
  intro c h
  obtain ⟨b,ha,hb⟩ := exists_between h
  have hh := ((S.tiny (by norm_num : (0:ℝ) ≤ 2)).mul (S.upper b)).bound c (by linarith)
  filter_upwards [hf.bound _ ha,hg.bound _ ha,hh] with i hi hj he
  exact (add_le_add hi hj).trans (by rw [←two_mul]; exact he)

theorem Upper.weight (hf : Tiny S f) (hg : Upper S g a) :
    Upper S (fun i => f i * g i) a := by
  simpa only [zero_add] using hf.mul hg

theorem Upper.weight' (hf : Upper S f a) (hg : Tiny S g) :
    Upper S (fun i => f i * g i) a := by
  simpa only [add_zero] using hf.mul hg

theorem Upper.fixed_pow (hf : Tiny S f) (n : ℕ) : Tiny S (fun i => f i^n) := by
  simpa only [zero_mul] using hf.pow n

theorem Upper.exp (hf : Upper S f a) (hg : Upper S g b) (h : a+b < 0) :
    ∀ᶠ i in atTop, f i * g i < 1 := by
  simpa only [Scale.e_zero] using (hf.mul hg).lt h

theorem Upper.one (hf : Upper S f a) (h : a < 0) : ∀ᶠ i in atTop, f i < 1 := by
  simpa only [Scale.e_zero] using hf.lt h

theorem Upper.eq (hf : Upper S f a) (h : ∀ᶠ i in atTop, f i = g i) : Upper S g a :=
  hf.mono (by filter_upwards [hf.nn,h] with i hp he; rw [←he]; exact ⟨hp,le_rfl⟩)

end Route.Flat
end
end

-- Source module FlatSets
section

noncomputable section
namespace Route.Flat

open Finset

/-! Finite scalar expressions and separated subsets. -/

def expr (A : Finset ℝ) : ℕ → Finset ℝ
  | 0 => A
  | n + 1 =>
    let B := expr A n
    B ∪ image₂ (· + ·) B B ∪ image₂ (· - ·) B B ∪ image₂ (· * ·) B B

variable {A B S : Finset ℝ} {x y r M : ℝ} {i j : ℕ}

theorem expr_step (A : Finset ℝ) (i : ℕ) : expr A i ⊆ expr A (i+1) := by
  intro x hx
  rw [expr]
  exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inl hx)))))

theorem expr_mono (h : i ≤ j) : expr A i ⊆ expr A j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact Subset.trans ih (expr_step A n)

theorem from_base (hx : x ∈ A) (i : ℕ) : x ∈ expr A i :=
  expr_mono (Nat.zero_le i) (show x ∈ expr A 0 by simpa [expr] using hx)

theorem add_expr (hx : x ∈ expr A i) (hy : y ∈ expr A i) :
    x + y ∈ expr A (i+1) := by
  rw [expr]
  exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr
    (.inr (mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩))))))

theorem sub_expr (hx : x ∈ expr A i) (hy : y ∈ expr A i) :
    x - y ∈ expr A (i+1) := by
  rw [expr]
  exact mem_union.mpr (.inl (mem_union.mpr
    (.inr (mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩))))

theorem mul_expr (hx : x ∈ expr A i) (hy : y ∈ expr A i) :
    x * y ∈ expr A (i+1) := by
  rw [expr]
  exact mem_union.mpr (.inr (mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩))

theorem pow_expr (h₁ : 1 ∈ A) (hx : x ∈ expr A i) (j : ℕ) :
    x ^ j ∈ expr A (i+j) := by
  induction j with
  | zero => simpa only [pow_zero, Nat.add_zero] using from_base h₁ i
  | succ j ih =>
    rw [pow_succ, ← Nat.add_assoc]
    exact mul_expr ih (expr_mono (Nat.le_add_right i j) hx)

theorem expr_comp (A : Finset ℝ) (i j : ℕ) :
    expr (expr A i) j = expr A (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [expr,ih,←Nat.add_assoc]
    rfl

def Sep (S : Finset ℝ) (r : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x-y|

def Pack (A : Finset ℝ) (r M : ℝ) : Prop :=
  ∃ S ⊆ A, Sep S r ∧ M ≤ (S.card : ℝ)

theorem pack_mono (h : Pack A r M) (hAB : A ⊆ B) : Pack B r M := by
  obtain ⟨S,hS,hs,hn⟩ := h
  exact ⟨S,Subset.trans hS hAB,hs,hn⟩

theorem pack_single (hx : x ∈ A) (r : ℝ) : Pack A r 1 := by
  refine ⟨{x},singleton_subset_iff.mpr hx,?_,by simp⟩
  intro y hy z hz hne
  have : y = z := (mem_singleton.mp hy).trans (mem_singleton.mp hz).symm
  exact (hne this).elim

theorem sep_image_pack {α : Type*} {F : Finset α} (f : α → ℝ)
    (hmap : ∀ x ∈ F, f x ∈ A) (hr : 0 < r)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → r ≤ |f x-f y|)
    (hcnt : M ≤ (F.card : ℝ)) : Pack A r M := by
  have hi : Set.InjOn f F := by
    intro x hx y hy hxy
    by_contra hne
    have h := hsep x hx y hy hne
    rw [hxy, sub_self, abs_zero] at h
    exact hr.not_ge h
  refine ⟨F.image f,?_,?_,by rwa [card_image_iff.mpr hi]⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact hmap a ha
  · intro z hz w hw hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    exact hsep a ha b hb (fun h => hne (congrArg f h))

end Route.Flat
end
end

-- Source module FlatAction
section

/-!
# Rank one from two differences of adjoint actions

The identity D(g) X = [g²,X] for D(g) = Ad(g)-Ad(g⁻¹) is specific
to determinant-one matrices of size two. A second bracket identity
gives the explicit covector and vector in the rank one expression.
-/

noncomputable section
namespace Route.Flat

open Matrix.SpecialLinearGroup

abbrev RatGroup := Matrix.SpecialLinearGroup (Fin 2) ℚ
abbrev View := Matrix (Fin 2) (Fin 2) ℝ

def mat (g : RatGroup) : View :=
  (Matrix.SpecialLinearGroup.map (Rat.castHom ℝ) g).val

theorem mat_entry (g : RatGroup) (i j : Fin 2) :
    mat g i j = (g.val i j : ℝ) := rfl

theorem mat_mul (g h : RatGroup) : mat (g*h) = mat g * mat h := by
  unfold mat
  rw [map_mul,coe_mul]

theorem mat_inv (g : RatGroup) : mat g⁻¹ = (mat g).adjugate := by
  unfold mat
  rw [map_inv,coe_inv]

theorem mat_one : mat 1 = 1 := by
  unfold mat
  rw [map_one,coe_one]

theorem mat_det (g : RatGroup) : (mat g).det = 1 :=
  (Matrix.SpecialLinearGroup.map (Rat.castHom ℝ) g).property

def act (g : RatGroup) (X : View) : View := mat g * X * mat g⁻¹

theorem act_comp (g h : RatGroup) (X : View) :
    act g (act h X) = act (g*h) X := by
  simp only [act,mat_mul,mul_inv_rev,mul_assoc]

theorem act_one (X : View) : act 1 X = X := by
  rw [act,inv_one,mat_one,one_mul,mul_one]

theorem act_add (g : RatGroup) (X Y : View) :
    act g (X+Y) = act g X + act g Y := by rw [act,mul_add,add_mul]; rfl

theorem act_sub (g : RatGroup) (X Y : View) :
    act g (X-Y) = act g X - act g Y := by rw [act,mul_sub,sub_mul]; rfl

theorem act_smul (g : RatGroup) (r : ℝ) (X : View) :
    act g (r • X) = r • act g X := by
  rw [act,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem act_zero (g : RatGroup) : act g 0 = 0 := by rw [act,mul_zero,zero_mul]

theorem act_trace (g : RatGroup) (X : View) : (act g X).trace = X.trace := by
  rw [act,Matrix.trace_mul_comm,←mul_assoc,←mat_mul,inv_mul_cancel,mat_one,one_mul]

def br (B C : View) : View := B*C-C*B

def cov (B X : View) : ℝ := B.trace*X.trace-2*(B*X).trace

theorem cov_smul (B X : View) (s : ℝ) : cov B (s • X) = s*cov B X := by
  rw [cov,cov,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem br_trace (B C : View) : (br B C).trace = 0 := by
  rw [br,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

theorem act_diff (g : RatGroup) (X : View) :
    act g X - act g⁻¹ X = br (mat g * mat g) X := by
  rw [act,act,inv_inv,mat_inv,br]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [Matrix.adjugate_fin_two] <;> ring

theorem bracket_comm (B C X : View) :
    br B (br C X) - br C (br B X) = br (br B C) X := by
  unfold br
  noncomm_ring

set_option maxHeartbeats 500000 in
theorem bracket_rank (B C X : View) :
    br B (br (br B C) X) = cov B X • br B C := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [br,cov,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def square (g : RatGroup) : View := mat g * mat g

def axis (g h s : RatGroup) := act s (br (square g) (square h))

def project (g h s : RatGroup) (X : View) := cov (square g) X • axis g h s

def actDiff (g : RatGroup) (X : View) := act g X - act g⁻¹ X

theorem project_formula (g h s : RatGroup) (X : View) :
    act s (actDiff g (actDiff g (actDiff h X) - actDiff h (actDiff g X))) =
      project g h s X := by
  simp only [actDiff,act_diff,bracket_comm,bracket_rank,act_smul,project,axis,square]

end Route.Flat
end
end

-- Source module FlatAxes
section

/-!
# Elementary traceless identities and a short orbit test

An invariant covector would force the orbit of a bracket to stay on
one line. The explicit double bracket gives a length-two test.
-/

noncomputable section
namespace Route.Flat

open Finset

variable {X Y Z : View} {g h : RatGroup}

def core (X : View) := X - (X.trace/2) • (1 : View)

theorem core_trace (X : View) : (core X).trace = 0 := by
  simp only [core,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,
    Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem core_of_trace (h : X.trace = 0) : core X = X := by
  simp [core,h]

theorem act_unit (g : RatGroup) : act g 1 = 1 := by
  rw [act,mul_one,←mat_mul,mul_inv_cancel,mat_one]

theorem act_core (g : RatGroup) (X : View) : act g (core X) = core (act g X) := by
  rw [core,core,act_sub,act_smul,act_trace,act_unit]

theorem act_mul (g : RatGroup) (X Y : View) :
    act g (X*Y) = act g X * act g Y := by
  have he : mat g⁻¹ * mat g = 1 := by rw [←mat_mul,inv_mul_cancel,mat_one]
  simp only [act,mul_assoc]
  rw [←mul_assoc (mat g⁻¹) (mat g),he,one_mul]

theorem act_br (g : RatGroup) (X Y : View) : act g (br X Y) = br (act g X) (act g Y) := by
  rw [br,act_sub,act_mul,act_mul,br]

theorem act_own (g : RatGroup) : act g (mat g) = mat g := by
  rw [act,mul_assoc,←mat_mul,mul_inv_cancel,mat_one,mul_one]

theorem br_zero_left (X : View) : br 0 X = 0 := by rw [br,mul_zero,zero_mul,sub_zero]

theorem br_core_left (X Y : View) : br (core X) Y = br X Y := by
  rw [br,core,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,br]
  abel

theorem br_core_right (X Y : View) : br X (core Y) = br X Y := by
  rw [br,core,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,br]
  abel

theorem cov_comm (X Y : View) : cov X Y = cov Y X := by
  rw [cov,cov,Matrix.trace_mul_comm,mul_comm X.trace]

theorem cov_act (g : RatGroup) (X Y : View) :
    cov (act g X) (act g Y) = cov X Y := by
  rw [cov,cov,←act_mul,act_trace,act_trace,act_trace]

theorem cov_inv (g : RatGroup) (X Y : View) :
    cov X (act g⁻¹ Y) = cov (act g X) Y := by
  rw [←cov_act g X (act g⁻¹ Y),act_comp,mul_inv_cancel,act_one]

set_option maxHeartbeats 500000 in
theorem bracket_triple (X Y Z : View) :
    br X (br Y Z) = cov X Z • core Y - cov X Y • core Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [br,cov,core,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- No line in the three-dimensional traceless space is preserved
by every member of D. This form uses only the bracket. -/
def Moves (D : Set RatGroup) : Prop :=
  ∀ X : View, X.trace = 0 → X ≠ 0 → ∃ g ∈ D, br X (act g X) ≠ 0

variable {D : Set RatGroup}

theorem Moves.first (hD : Moves D) (hx : core X ≠ 0) :
    ∃ g ∈ D, br X (act g X) ≠ 0 := by
  obtain ⟨g,hg,h⟩ := hD _ (core_trace _) hx
  rw [act_core,br_core_left,br_core_right] at h
  exact ⟨g,hg,h⟩

theorem Moves.triple (hD : Moves D) (hx : core X ≠ 0) :
    ∃ u ∈ D, ∃ v ∈ D, br X (act u X) ≠ 0 ∧
      (cov (act v X) (br X (act u X)) ≠ 0 ∨
       cov (act (v*u) X) (br X (act u X)) ≠ 0) := by
  obtain ⟨u,hu,hu'⟩ := hD.first hx
  obtain ⟨v,hv,hv'⟩ := hD _ (br_trace _ _) hu'
  refine ⟨u,hu,v,hv,hu',?_⟩
  by_contra! he
  rw [act_br,act_comp,bracket_triple,cov_comm,cov_comm _ (act v X),he.1,he.2,
    zero_smul,zero_smul,sub_zero] at hv'
  exact hv' rfl

end Route.Flat
end
end

-- Source module FlatMagnitude
section

/-!
# Entrywise height for the real adjoint action

The constants here are for the maximum of the four absolute entries.
-/

noncomputable section
namespace Route.Flat

open Finset

def mag (X : View) := max (max |X 0 0| |X 0 1|) (max |X 1 0| |X 1 1|)

variable {X Y Z : View} {a b : ℝ}

theorem mag_le : mag X ≤ a ↔ ∀ i j, |X i j| ≤ a := by
  simp [mag,Fin.forall_fin_two]

theorem entry_mag (X : View) (i j : Fin 2) : |X i j| ≤ mag X := mag_le.mp le_rfl i j

theorem mag_nonneg (X : View) : 0 ≤ mag X := (abs_nonneg _).trans (entry_mag X 0 0)

theorem mag_zero : mag 0 = 0 := by simp [mag]

theorem mag_one : mag 1 = 1 := by simp [mag]

theorem mag_eq_zero : mag X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    exact abs_nonpos_iff.mp (mag_le.mp h.le i j)
  · rintro rfl
    exact mag_zero

theorem mag_pos (h : X ≠ 0) : 0 < mag X :=
  (mag_nonneg X).lt_of_ne (Ne.symm (mt mag_eq_zero.mp h))

theorem mag_neg (X : View) : mag (-X) = mag X := by simp [mag]

theorem mag_add (X Y : View) : mag (X+Y) ≤ mag X + mag Y := by
  apply mag_le.mpr
  intro i j
  exact (abs_add_le (X i j) (Y i j)).trans (add_le_add (entry_mag X i j) (entry_mag Y i j))

theorem mag_sub (X Y : View) : mag (X-Y) ≤ mag X + mag Y := by
  rw [sub_eq_add_neg,←mag_neg Y]
  exact mag_add _ _

theorem mag_mul (X Y : View) : mag (X*Y) ≤ 2*mag X*mag Y := by
  apply mag_le.mpr
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  have h (k : Fin 2) : |X i k * Y k j| ≤ mag X*mag Y := by
    rw [abs_mul]
    exact mul_le_mul (entry_mag X i k) (entry_mag Y k j) (abs_nonneg _) (mag_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans (by linarith))

theorem mag_smul (a : ℝ) (X : View) : mag (a • X) = |a| * mag X := by
  simp only [mag,Matrix.smul_apply,smul_eq_mul,abs_mul,
    mul_max_of_nonneg _ _ (abs_nonneg a)]

theorem mag_trace (X : View) : |X.trace| ≤ 2*mag X := by
  rw [Matrix.trace_fin_two]
  exact (abs_add_le _ _).trans (by linarith [entry_mag X 0 0,entry_mag X 1 1])

theorem mag_inv (g : RatGroup) : mag (mat g⁻¹) = mag (mat g) := by
  simp [mag,mat_inv,Matrix.adjugate_fin_two,max_comm,max_left_comm,max_assoc]

theorem mag_act (g : RatGroup) (X : View) : mag (act g X) ≤ 4*mag (mat g)^2*mag X := by
  rw [act]
  refine (mag_mul _ _).trans ?_
  rw [mag_inv]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mag_mul _ _) (by norm_num))
    (mag_nonneg _)).trans (by ring_nf; exact le_rfl)

theorem mag_br (X Y : View) : mag (br X Y) ≤ 4*mag X*mag Y := by
  rw [br]
  exact (mag_sub _ _).trans (by linarith [mag_mul X Y,mag_mul Y X])

theorem mag_cov (X Y : View) : |cov X Y| ≤ 12*mag X*mag Y := by
  rw [cov]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := mul_le_mul (mag_trace X) (mag_trace Y) (abs_nonneg _)
    (show 0 ≤ 2*mag X by linarith [mag_nonneg X])
  linarith [mag_trace (X*Y),mag_mul X Y]

theorem mag_sum3 (X Y Z : View) : mag (X+Y+Z) ≤ mag X+mag Y+mag Z :=
  (mag_add _ _).trans (add_le_add (mag_add _ _) le_rfl)

end Route.Flat
end
end
