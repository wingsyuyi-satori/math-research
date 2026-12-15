module

public import PlaceMoment
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

-- Source module SpecKernel
section

/-! A Hilbert--Schmidt bound for the part of a right-invariant kernel
on a single cyclic frequency. Conjugation transports all row
projections and hence preserves the sum of their squared norms. -/

noncomputable section
namespace Route.Spec

open Finset ZMod

variable {G : Type*} [Group G] [Fintype G] {H : ℕ} [NeZero H]

def RightKernel (M : G → G → ℂ) : Prop :=
  ∀ x y g, M (x*g) (y*g) = M x y

def action (M : G → G → ℂ) (f : G → ℂ) (x : G) : ℂ :=
  ∑ y, M x y * f y

def matrixMass (M : G → G → ℂ) : ℝ := ∑ x, mass2 (M x)

def projectMass (U : ZMod H → G) (M : G → G → ℂ) (a : ZMod H) : ℝ :=
  ∑ x, mass2 (project U a (M x))

omit [Group G] in
theorem matrixMass_nonneg (M : G → G → ℂ) : 0 ≤ matrixMass M :=
  sum_nonneg fun _ _ => mass2_nonneg _

theorem projectMass_nonneg (U : ZMod H → G) (M : G → G → ℂ) (a : ZMod H) :
    0 ≤ projectMass U M a := sum_nonneg fun _ _ => mass2_nonneg _

theorem projectMass_sum (U : ZMod H → G) (M : G → G → ℂ) :
    ∑ a : ZMod H, projectMass U M a = matrixMass M := by
  unfold projectMass matrixMass
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => project_parseval U (M x))

variable {M : G → G → ℂ} {U : ZMod H → G}

theorem action_right (hm : RightKernel M) (g : G) (f : G → ℂ) (x : G) :
    action M f (x*g) = action M (fun y => f (y*g)) x := by
  unfold action
  symm
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ ?_
  intro y
  change M x y * f (y*g) = M (x*g) (y*g) * f (y*g)
  rw [hm x y g]

theorem project_action (hm : RightKernel M) (U : ZMod H → G)
    (a : ZMod H) (f : G → ℂ) :
    project U a (action M f) = action M (project U a f) := by
  funext x
  unfold project
  simp only [action_right hm]
  unfold action
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun t _ => ?_
  ring

theorem project_pair (a : ZMod H) (f g : G → ℂ)
    (hv : ∀ x t, f (x*U t) = stdAddChar ((-a)*t) * f x) :
    ∑ x, g x * f x = ∑ x, project U (-a) g x * f x := by
  have he (t : ZMod H) : ∑ x, stdAddChar ((-a)*t) * g (x*U t) * f x =
      ∑ x, g x * f x := by
    refine Fintype.sum_equiv (Equiv.mulRight (U t)) _ _ ?_
    intro x
    change stdAddChar ((-a)*t) * g (x*U t) * f x = g (x*U t) * f (x*U t)
    rw [hv]
    ring
  simp only [project,mul_assoc (H:ℂ)⁻¹,sum_mul,←mul_sum]
  rw [sum_comm]
  simp only [he,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne H),one_mul]

theorem project_energy (a : ZMod H) (f : G → ℂ)
    (hv : ∀ x t, f (x*U t) = stdAddChar ((-a)*t) * f x) (M : G → G → ℂ) :
    mass2 (action M f) ≤ projectMass U M (-a) * mass2 f := by
  unfold projectMass
  rw [sum_mul]
  unfold mass2 action
  apply sum_le_sum
  intro x _
  rw [project_pair a f (M x) hv]
  exact sum_norm_sq _ _

omit [Fintype G] in
theorem project_rotate (hm : RightKernel M) {u : (ZMod H)ˣ} {g : G}
    (hg : ∀ t, g*U t*g⁻¹ = U (u.val*t))
    (a : ZMod H) (x y : G) :
    project U (a*u.val) (M (x*g)) (y*g) = project U a (M x) y := by
  unfold project
  congr 1
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ ?_
  intro t
  change stdAddChar (a*u.val*t) * M (x*g) (y*g*U t) =
    stdAddChar (a*(u.val*t)) * M x (y*U (u.val*t))
  have he : y*g*U t = y*U (u.val*t)*g := by
    rw [←hg,mul_assoc y (g * U t * g⁻¹),inv_mul_cancel_right,mul_assoc y]
  rw [mul_assoc,he,hm x _ g]

theorem projectMass_rotate (hm : RightKernel M) {u : (ZMod H)ˣ} {g : G}
    (hg : ∀ t, g*U t*g⁻¹ = U (u.val*t)) (a : ZMod H) :
    projectMass U M (a*u.val) = projectMass U M a := by
  unfold projectMass mass2
  symm
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x =>
    Fintype.sum_equiv (Equiv.mulRight g) _ _ fun y => ?_
  exact congrArg (fun z : ℂ => ‖z‖^2) (project_rotate hm hg a x y).symm

def HasOrbit (U : ZMod H → G) (r : ZMod H) (D : ℕ) : Prop :=
  ∀ a : ZMod H, a*r ≠ 0 → ∃ T : Finset (ZMod H), D ≤ 8*T.card ∧
    ∀ b ∈ T, ∃ (u : (ZMod H)ˣ) (g : G), b = a*u.val ∧ ∀ t, g*U t*g⁻¹ = U (u.val*t)

theorem projectMass_le {r : ZMod H} {D : ℕ}
    (ho : HasOrbit U r D) (hm : RightKernel M) {a : ZMod H} (ha : a*r ≠ 0) :
    (D:ℝ) * projectMass U M a ≤ 8 * matrixMass M := by
  obtain ⟨T,hT,hg⟩ := ho a ha
  have hu : (D:ℝ) ≤ 8*T.card := by exact_mod_cast hT
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (projectMass_nonneg U M a)
    _ = 8*∑ _ ∈ T, projectMass U M a := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ = 8*∑ b ∈ T, projectMass U M b := by
      congr 1
      apply sum_congr rfl
      intro b hb
      obtain ⟨u,g,rfl,h⟩ := hg b hb
      exact (projectMass_rotate hm h a).symm
    _ ≤ 8*∑ b : ZMod H, projectMass U M b :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun b _ _ => projectMass_nonneg _ _ b)) (by norm_num)
    _ = _ := by rw [projectMass_sum]

end Route.Spec
end
end

-- Source module SpecDifference
section

/-! Saving on functions with vanishing low cyclic frequencies.
Subtracting one translate by the last unipotent subgroup automatically
enforces this condition. -/

noncomputable section
namespace Route.Spec

open Finset ZMod

variable {G : Type*} [Group G] [Fintype G] {H D : ℕ} [NeZero H]
variable {M : G → G → ℂ} {U : ZMod H → G} {r : ZMod H}

theorem off_spectrum
    (hU : ∀ t s, U (t+s) = U t * U s)
    (ho : HasOrbit U r D) (hm : RightKernel M) (f : G → ℂ)
    (hf : ∀ a : ZMod H, a*r = 0 → ∀ x, project U a f x = 0) :
    (D:ℝ) * mass2 (action M f) ≤ 8 * matrixMass M * mass2 f := by
  conv_lhs => rw [←project_parseval U (action M f)]
  conv_rhs => rw [←project_parseval U f]
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro a _
  rw [project_action hm]
  by_cases ha : a*r = 0
  · simp only [mass2,action,hf a ha,mul_zero,sum_const_zero,norm_zero,
      zero_pow (by decide : 2 ≠ 0),le_refl]
  have hn : (-a)*r ≠ 0 := by rw [neg_mul];exact neg_ne_zero.mpr ha
  calc
    _ ≤ (D:ℝ) * (projectMass U M (-a) * mass2 (project U a f)) :=
      mul_le_mul_of_nonneg_left (project_energy a _ (project_eigen U hU a f) M)
        (Nat.cast_nonneg D)
    _ = (D:ℝ) * projectMass U M (-a) * mass2 (project U a f) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (projectMass_le ho hm hn) (mass2_nonneg _)

def shift (g : G) (f : G → ℂ) (x : G) : ℂ := f (x*g)
def diff (g : G) (f : G → ℂ) (x : G) : ℂ := f x - f (x*g)

theorem mass2_shift (g : G) (f : G → ℂ) : mass2 (shift g f) = mass2 f :=
  Equiv.sum_comp (Equiv.mulRight g) (fun x => ‖f x‖^2)

omit [Group G] in
theorem mass2_sub (f g : G → ℂ) :
    mass2 (fun x => f x - g x) ≤ 2 * (mass2 f + mass2 g) := by
  unfold mass2
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  refine (pow_le_pow_left₀ (by positivity) (norm_sub_le (f x) (g x)) 2).trans ?_
  nlinarith only [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem mass2_diff (g : G) (f : G → ℂ) : mass2 (diff g f) ≤ 4 * mass2 f := by
  exact (mass2_sub f (shift g f)).trans_eq (by rw [mass2_shift];ring)

theorem diff_action (hm : RightKernel M) (g : G) (f : G → ℂ) :
    diff g (action M f) = action M (diff g f) := by
  funext x
  rw [diff,action_right hm]
  simp only [diff,action,mul_sub,sum_sub_distrib]

theorem shift_action (hm : RightKernel M) (g : G) (f : G → ℂ) :
    shift g (action M f) = action M (shift g f) :=
  funext (action_right hm g f)

omit [Fintype G] in
theorem project_diff_zero (hU : ∀ t s, U (t+s) = U t * U s)
    (a : ZMod H) (ha : a*r = 0) (t : ZMod H) (f : G → ℂ) (x : G) :
    project U a (diff (U (r*t)) f) x = 0 := by
  have he : project U a (diff (U (r*t)) f) x =
      project U a f x - project U a f (x*U (r*t)) := by
    have hu (s : ZMod H) : x * U s * U (r*t) = x * U (r*t) * U s := by
      rw [mul_assoc,mul_assoc,←hU,←hU,add_comm]
    unfold project diff
    simp only [mul_sub,sum_sub_distrib]
    rw [show (∑ s : ZMod H, stdAddChar (a*s)*f (x*U s*U (r*t))) = _ from
      sum_congr rfl (fun s _ => congrArg (fun g => stdAddChar (a*s)*f g) (hu s))]
  rw [he,project_eigen U hU,neg_mul,←mul_assoc,ha,zero_mul,neg_zero,
    AddChar.map_zero_eq_one,one_mul,sub_self]

theorem unipotent_diff
    (hU : ∀ t s, U (t+s) = U t * U s)
    (ho : HasOrbit U r D) (hm : RightKernel M) (f : G → ℂ) (t : ZMod H) :
    (D:ℝ) * mass2 (diff (U (r*t)) (action M f)) ≤ 32 * matrixMass M * mass2 f := by
  rw [diff_action hm]
  have hc := matrixMass_nonneg M
  refine (off_spectrum hU ho hm _ (fun a ha => project_diff_zero hU a ha t f)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mass2_diff (U (r*t)) f)
    (by positivity : 0 ≤ 8 * matrixMass M)).trans_eq (by ring)

theorem mass2_diff_conj (g h : G) (f : G → ℂ) :
    mass2 (diff (g*h*g⁻¹) f) = mass2 (diff h (shift g⁻¹ f)) := by
  rw [←mass2_shift g⁻¹ (diff _ _)]
  have he : shift g⁻¹ (diff (g*h*g⁻¹) f) = diff h (shift g⁻¹ f) := by
    funext x
    simp only [shift,diff,mul_assoc,inv_mul_cancel_left]
  rw [he]

theorem conjugate_diff
    (hU : ∀ t s, U (t+s) = U t * U s)
    (ho : HasOrbit U r D) (hm : RightKernel M) (f : G → ℂ) (t : ZMod H) (g : G) :
    (D:ℝ) * mass2 (diff (g*U (r*t)*g⁻¹) (action M f)) ≤ 32 * matrixMass M * mass2 f := by
  rw [mass2_diff_conj,shift_action hm]
  exact (unipotent_diff hU ho hm (shift g⁻¹ f) t).trans_eq (by rw [mass2_shift])

theorem diff_product (g h : G) (f : G → ℂ) :
    mass2 (diff (g*h) f) ≤ 2 * (mass2 (diff g f) + mass2 (diff h f)) := by
  have he : diff (g*h) f = fun x => diff g f x - (-shift g (diff h f) x) := by
    funext x
    simp only [diff,shift,mul_assoc]
    ring
  rw [he]
  refine (mass2_sub (diff g f) (fun x => -shift g (diff h f) x)).trans_eq ?_
  have hn : mass2 (fun x => -shift g (diff h f) x) = mass2 (diff h f) := by
    simpa only [mass2,norm_neg] using mass2_shift g (diff h f)
  rw [hn]

theorem triple_diff
    (hU : ∀ t s, U (t+s) = U t * U s)
    (ho : HasOrbit U r D) (hm : RightKernel M) (f : G → ℂ)
    (g : G) (hg : ∃ (a b c : ZMod H) (x y z : G),
      g = (x*U (r*a)*x⁻¹) * (y*U (r*b)*y⁻¹) * (z*U (r*c)*z⁻¹)) :
    (D:ℝ) * mass2 (diff g (action M f)) ≤ 320 * matrixMass M * mass2 f := by
  obtain ⟨a,b,c,x,y,z,rfl⟩ := hg
  have hu (g h : G) := mul_le_mul_of_nonneg_left (diff_product g h (action M f))
    (Nat.cast_nonneg (α:=ℝ) D)
  have h₁ := hu (x*U (r*a)*x⁻¹) (y*U (r*b)*y⁻¹)
  have h₂ := hu ((x*U (r*a)*x⁻¹) * (y*U (r*b)*y⁻¹)) (z*U (r*c)*z⁻¹)
  linarith only [h₁,h₂,conjugate_diff hU ho hm f a x,
    conjugate_diff hU ho hm f b y,conjugate_diff hU ho hm f c z]

end Route.Spec
end
end

-- Source module SpecFiber
section

/-! Conditional expectation along a surjective group homomorphism.
All norms here use counting measure. -/

noncomputable section
namespace Route.Spec

open Finset
open scoped ComplexConjugate

variable {G L : Type*} [Group G] [Fintype G] [Group L] [Fintype L]

theorem mass2_add_const {α : Type*} [Fintype α] (f : α → ℂ) (a : ℂ) (hz : ∑ x, f x = 0) :
    (∑ x, ‖f x+a‖^2) = mass2 f + Fintype.card α * ‖a‖^2 := by
  have he (z : ℂ) : ((‖z+a‖^2:ℝ):ℂ) =
      ((‖z‖^2:ℝ):ℂ) + ((‖a‖^2:ℝ):ℂ) + z*conj a + a*conj z := by
    simp only [Complex.ofReal_pow,←Complex.mul_conj',map_add]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast]
  simp only [he,sum_add_distrib,←sum_mul,←mul_sum,←map_sum,hz,map_zero,zero_mul,mul_zero,
    add_zero,sum_const,card_univ,nsmul_eq_mul]
  rw [mass2,Complex.ofReal_sum]

variable (π : G →* L) [Fintype π.ker]

def Balanced (f : G → ℂ) : Prop := ∀ x, ∑ k : π.ker, f (x*k.val) = 0

omit [Fintype G] [Fintype L] in
theorem fiber_change {x y : G} (he : π x = π y) (f : G → ℂ) :
    ∑ k : π.ker, f (x*k.val) = ∑ k : π.ker, f (y*k.val) := by
  let u : π.ker := ⟨y⁻¹*x,by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]⟩
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ ?_
  intro k
  change f (x*k.val) = f (y*(y⁻¹*x*k.val))
  rw [←mul_assoc, mul_inv_cancel_left]

theorem coset_sum {A : Type*} [AddCommMonoid A] (f : G → A)
    (r : L → G) (hr : ∀ y, π (r y) = y) :
    ∑ x, f x = ∑ y, ∑ k : π.ker, f (r y * k.val) := by
  let e := fun q : L × π.ker => r q.1 * q.2.val
  have hinv (q : L × π.ker) : π (e q) = q.1 := by
    simp only [e,map_mul,hr,MonoidHom.mem_ker.mp q.2.property,mul_one]
  have hb : Function.Bijective e := by
    constructor
    · rintro ⟨y,u⟩ ⟨z,v⟩ he
      have hh : y = z := (hinv (y,u)).symm.trans ((congrArg π he).trans (hinv (z,v)))
      subst z
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
    · intro x
      let k : π.ker := ⟨(r (π x))⁻¹*x,by rw [MonoidHom.mem_ker,map_mul,map_inv,hr,inv_mul_cancel]⟩
      exact ⟨(π x,k),mul_inv_cancel_left _ _⟩
  calc
    _ = ∑ q : L × π.ker, f (e q) :=
      (Fintype.sum_bijective e hb _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

theorem coset_card (hπ : Function.Surjective π) :
    Fintype.card G = Fintype.card π.ker * Fintype.card L := by
  choose r hr using hπ
  have he := coset_sum π (fun _ => (1:ℕ)) r hr
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,Nat.mul_comm] using he

theorem lift_mass2 (hπ : Function.Surjective π) (f : L → ℂ) :
    mass2 (fun x => f (π x)) = Fintype.card π.ker * mass2 f := by
  choose r hr using hπ
  unfold mass2
  rw [coset_sum π _ r hr]
  have hk (k : π.ker) : π k.val = 1 := MonoidHom.mem_ker.mp k.property
  simp only [map_mul,hr,hk,mul_one,sum_const,card_univ,nsmul_eq_mul,←mul_sum]

theorem mass2_split (hπ : Function.Surjective π) (f : G → ℂ) (g : L → ℂ)
    (hf : Balanced π f) :
    mass2 (fun x => f x + g (π x)) = mass2 f + Fintype.card π.ker * mass2 g := by
  choose r hr using hπ
  have hk (k : π.ker) : π k.val = 1 := MonoidHom.mem_ker.mp k.property
  unfold mass2
  rw [coset_sum π _ r hr,coset_sum π (fun x => ‖f x‖^2) r hr,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [map_mul,hk,mul_one,hr]
  exact mass2_add_const (fun k : π.ker => f (r y*k.val)) (g y) (hf (r y))

theorem split_function (hπ : Function.Surjective π) (f : G → ℂ) :
    ∃ (u : G → ℂ) (g : L → ℂ), f = (fun x => u x + g (π x)) ∧ Balanced π u ∧
      (Fintype.card π.ker:ℝ) * mass1 g ≤ mass1 f := by
  choose r hr using hπ
  let g := fun y => (Fintype.card π.ker:ℂ)⁻¹ * ∑ k : π.ker, f (r y*k.val)
  let u := fun x => f x - g (π x)
  have hk (k : π.ker) : π k.val = 1 := MonoidHom.mem_ker.mp k.property
  have hg (y : L) : (Fintype.card π.ker:ℂ) * g y = ∑ k : π.ker, f (r y*k.val) := by
    unfold g
    rw [←mul_assoc,mul_inv_cancel₀
      (by exact_mod_cast Fintype.card_ne_zero (α:=π.ker)),one_mul]
  refine ⟨u,g,by funext x;simp only [u,sub_add_cancel],?_,?_⟩
  · intro x
    simp only [u,sum_sub_distrib,map_mul,hk,mul_one,sum_const,card_univ,nsmul_eq_mul,hg]
    exact sub_eq_zero.mpr (fiber_change π (hr (π x)).symm f)
  · unfold mass1
    rw [coset_sum π _ r hr,mul_sum]
    apply sum_le_sum
    intro y _
    rw [←Complex.norm_natCast,←norm_mul,hg]
    exact norm_sum_le _ _

end Route.Spec
end
end

-- Source module SpecBalanced
section

/-! An operator bound on a full new layer, obtained by averaging
a three-factor bound over the kernel of one level reduction. -/

noncomputable section
namespace Route.Spec

open Finset

variable {G L : Type*} [Group G] [Fintype G] [Group L]
variable {π : G →* L} [Fintype π.ker] {M : G → G → ℂ} {f : G → ℂ}

theorem balanced_action (hm : RightKernel M) (hf : Balanced π f) :
    Balanced π (action M f) := by
  intro x
  simp only [action_right hm]
  unfold action
  rw [sum_comm]
  simp only [←mul_sum,hf _,mul_zero,sum_const_zero]

theorem balanced_norm (hf : Balanced π f) :
    (Fintype.card π.ker:ℝ) * mass2 f ≤ ∑ k : π.ker, mass2 (diff k.val f) := by
  unfold mass2
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  have hz : ∑ k : π.ker, -f (x*k.val) = 0 := by rw [sum_neg_distrib,hf x,neg_zero]
  have he := mass2_add_const (fun k : π.ker => -f (x*k.val)) (f x) hz
  simp only [diff,sub_eq_neg_add]
  rw [he]
  exact le_add_of_nonneg_left (mass2_nonneg _)

theorem balanced_average {D : ℕ} {A : ℝ} (hf : Balanced π f)
    (hb : ∀ g : π.ker, (D:ℝ)*mass2 (diff g.val f) ≤ A) :
    (D:ℝ)*mass2 f ≤ A := by
  have hn : 0 < (Fintype.card π.ker:ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (balanced_norm hf) (Nat.cast_nonneg D)).trans ?_
  rw [mul_sum,←nsmul_eq_mul,←card_univ,←sum_const]
  exact sum_le_sum fun g _ => hb g

theorem new_layer {H D : ℕ} [NeZero H] {U : ZMod H → G} {r : ZMod H}
    (hU : ∀ t s, U (t+s) = U t * U s)
    (ho : HasOrbit U r D) (hm : RightKernel M)
    (hk : ∀ g : G, π g = 1 → ∃ (a b c : ZMod H) (x y z : G),
      g = (x*U (r*a)*x⁻¹) * (y*U (r*b)*y⁻¹) * (z*U (r*c)*z⁻¹))
    (hf : Balanced π f) :
    (D:ℝ) * mass2 (action M f) ≤ 320 * matrixMass M * mass2 f := by
  refine balanced_average (balanced_action hm hf) ?_
  intro g
  exact triple_diff hU ho hm f g.val (hk g.val (MonoidHom.mem_ker.mp g.property))

end Route.Spec
end
end
