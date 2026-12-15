module

public import PlaceAction
public import SpecFactors
public import CoreMoments
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

-- Source module PlaceTransport
section

/-!
# Equal fibers for a transitive finite action
-/

noncomputable section

namespace Route.Place

open Finset
open scoped Classical

section

variable (G : Type*) [Group G] [Fintype G] {X : Type*} [MulAction G X]

def transport (x y : X) : Finset G := univ.filter fun g => g • x = y

theorem mem_transport {x y : X} {g : G} :
    g ∈ transport G x y ↔ g • x = y := by simp [transport]

theorem transport_pos (x : X) : 0 < (transport G x x).card :=
  card_pos.mpr ⟨1,(mem_transport G).mpr (one_smul _ _)⟩

variable [MulAction.IsPretransitive G X]

theorem transport_le (x y z : X) :
    (transport G x y).card ≤ (transport G x z).card := by
  obtain ⟨h,hh⟩ := MulAction.exists_smul_eq G y z
  apply card_le_card_of_injOn (fun g => h*g)
  · intro g hg
    change h*g ∈ transport G x z
    rw [mem_transport,mul_smul,(mem_transport G).mp hg,hh]
  exact fun _ _ _ _ he => mul_left_cancel he

theorem transport_card (x y : X) : (transport G x y).card = (transport G x x).card :=
  Nat.le_antisymm (transport_le G x y x) (transport_le G x x y)

variable [Fintype X]

theorem orbit_sum (x : X) (f : X → ℝ) :
    (∑ g : G, f (g • x)) = ((transport G x x).card:ℝ) * ∑ y : X, f y := by
  have h : ∀ g ∈ (univ : Finset G), g • x ∈ (univ : Finset X) := fun _ _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to' (g:=fun g => g • x) h f,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [sum_const,nsmul_eq_mul]
  change ((transport G x y).card:ℝ) * f y = _
  rw [transport_card]

theorem orbit_total (x : X) :
    Fintype.card G = (transport G x x).card * Fintype.card X := by
  have h := orbit_sum G x (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_one] at h
  exact_mod_cast h

end

theorem transport_bound {D : ℕ} [NeZero D] (x y : Sphere D) :
    (transport (SLMod (D^2)) x y).card ≤ D^4 := by
  rw [transport_card]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (NeZero.pos D) 2)
  calc
    _ ≤ (transport (SLMod (D^2)) x x).card * Fintype.card (Sphere D) :=
      Nat.mul_le_mul_left _ (sphere_volume_lower D)
    _ = Fintype.card (SLMod (D^2)) := (orbit_total (SLMod (D^2)) x).symm
    _ ≤ (D^2)^3 := card_SLMod_le _
    _ = D^4*D^2 := by ring

end Route.Place
end
end

-- Source module PlaceMix
section

/-!
# Encoding a layer followed by an integral shell

Only the location of an inverse product is recorded. Each integral
factor moves the location of the first factor by its inverse action.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg LU.Arithmetic.Greenberg.Denominator
  Arch Core Finset Collision Return
open scoped Classical

variable {p n D : ℕ} {x y : Mat} {S H : Finset Mat}

def packed (D : ℕ) (x : Mat) : ℕ := Encodable.encode (tuple D.primeFactors x⁻¹)

def asIntegral (H : Finset Mat) : Finset integral := H.subtype (· ∈ integral)

@[simp] theorem mem_asIntegral {u : integral} : u ∈ asIntegral H ↔ u.val ∈ H :=
  mem_subtype

def invertSet (H : Finset Mat) : Finset integral :=
  (asIntegral H).image fun h => h⁻¹

theorem exact_inverse (hx : ExactDen D x) : ExactDen D x⁻¹ := by
  simpa only [den_inv,den_eq hx] using exact_den x⁻¹

variable [NeZero D]

def spot (D : ℕ) [NeZero D] (x : Mat) : Sphere D :=
  if hx : ExactDen D x then point (exact_inverse hx) else origin D

theorem spot_point (hx : ExactDen D x) : spot D x = point (exact_inverse hx) := by
  rw [spot,dite_eq_left hx]

theorem spot_eq (hx : ExactDen D x) (hy : ExactDen D y) :
    spot D x = spot D y ↔ Clears 1 (x*y⁻¹) := by
  rw [spot_point hx,spot_point hy,point_eq,Cartan.integral_iff,inv_inv]

theorem spot_packed (hx : ExactDen D x) (hy : ExactDen D y) :
    packed D x = packed D y ↔ spot D x = spot D y := by
  rw [spot_point hx,spot_point hy,packed,packed,Encodable.encode_inj]
  exact ⟨fun h => Sphere.ext h,fun h => congrArg Sphere.val h⟩

theorem spot_location (hp : p.Prime) {x y : Mat}
    (hx : ExactDen (p^n) x) (hy : ExactDen (p^n) y) [NeZero (p^n)] :
    location p x = location p y ↔ spot (p^n) x = spot (p^n) y := by
  rw [spot_eq hx hy]
  constructor
  · intro he
    have hh := integral_quot hp (exact_inverse hy) (exact_inverse hx)
      (by simpa only [vertex,inv_inv] using he.symm)
    simpa only [inv_inv] using hh
  exact fun h => (location_eq hp).mpr (e_integral hp h)

theorem spot_mul (hx : ExactDen D x) (g : integral) :
    spot D (x*g.val) = g⁻¹ • spot D x := by
  have he := exact_left hx (Cartan.integral_iff.mp g.property)
  rw [spot_point he,spot_point hx,Sphere.smul_point,point_eq]
  simp

def population (S : Finset Mat) (u : Sphere D) : ℝ :=
  (S.filter fun x => spot D x = u).card

theorem population_nonneg (S : Finset Mat) (u : Sphere D) : 0 ≤ population S u :=
  Nat.cast_nonneg _

theorem population_sum (S : Finset Mat) : ∑ u : Sphere D, population S u = (S.card:ℝ) := by
  have hh : ∀ x ∈ S, spot D x ∈ (univ : Finset (Sphere D)) := fun _ _ => mem_univ _
  simpa only [sum_const,nsmul_one,population] using
    sum_fiberwise_of_maps_to hh (fun _ => (1:ℝ))

theorem population_bound (hs : ∀ x ∈ S, Box x ∧ ExactDen D x) (u : Sphere D) :
    population S u ≤ ((compact 32).card:ℝ) := by
  apply Nat.cast_le.mpr
  let T := S.filter fun x => spot D x = u
  rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
  · change T.card ≤ _
    simp [ht]
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  apply card_le_card_of_injOn (fun y => y*z⁻¹)
  · intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_compact.mpr
      ⟨(spot_eq (hs y hy).2 (hs z hz).2).mp (hy'.trans hz'.symm),
        low_mul (hs y hy).1 (inv_box (hs z hz).1)⟩
  exact fun _ _ _ _ he => mul_right_cancel he

omit [NeZero D] in
theorem mix_exact (hs : ∀ x ∈ S, ExactDen D x) (hh : ∀ x ∈ H, Clears 1 x)
    (hx : x ∈ mix S H) : ExactDen D x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mix.mp hx
  exact exact_left (hs u hu) (hh v hv)

theorem population_mix (hs : ∀ x ∈ S, ExactDen D x) (hh : ∀ x ∈ H, Clears 1 x)
    (u : Sphere D) :
    population (mix S H) u ≤ ∑ g ∈ invertSet H, population S (g⁻¹ • u) := by
  let F := fun g : integral =>
    (S.filter fun x => spot D x = g⁻¹ • u).image (fun x => x*g.val⁻¹)
  have hsub : (mix S H).filter (fun y => spot D y = u) ⊆ (invertSet H).biUnion F := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨x,hx,v,hv,rfl⟩ := mem_mix.mp hy
    let g : integral := ⟨v,Cartan.integral_iff.mpr (hh v hv)⟩
    have hg : g ∈ asIntegral H := mem_asIntegral.mpr hv
    refine mem_biUnion.mpr ⟨g⁻¹,mem_image_of_mem _ hg,mem_image.mpr
      ⟨x,mem_filter.mpr ⟨hx,?_⟩,?_⟩⟩
    · rw [←he,show v = g.val from rfl,spot_mul (hs x hx),inv_smul_smul]
    simp [g]
  have h := (card_le_card hsub).trans card_biUnion_le
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr card_image_le

theorem energy_spots (M : Finset Mat) (P : Mat → ℕ)
    (he : ∀ x ∈ M, ∀ y ∈ M, P x = P y → spot D x = spot D y) :
    energy M P ≤ ∑ u : Sphere D, (population M u)^2 := by
  rw [←energy_eq]
  calc
    _ ≤ ∑ x ∈ M, population M (spot D x) := by
      apply sum_le_sum
      intro x hx
      apply Nat.cast_le.mpr
      apply card_le_card
      intro y hy
      obtain ⟨hy,h⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,he y hy x hx h⟩
    _ = _ := by
      have h : ∀ x ∈ M, spot D x ∈ (univ : Finset (Sphere D)) := fun _ _ => mem_univ _
      rw [←sum_fiberwise_of_maps_to' h (population M)]
      apply sum_congr rfl
      intro u _
      rw [sum_const,nsmul_eq_mul,pow_two]
      rfl

end Route.Place
end
end

-- Source module SpecProject
section

/-! Parseval's identity along any unipotent orbit, with counting measure. -/

noncomputable section
namespace Route.Spec

open Finset ZMod
open scoped ComplexConjugate

variable {H : ℕ} [NeZero H]

theorem raw_parseval (s : ZMod H → ℂ) :
    ∑ a : ZMod H, ‖∑ t : ZMod H, stdAddChar (a*t) * s t‖^2 =
      (H:ℝ)* ∑ t : ZMod H, ‖s t‖^2 := by
  have he (a : ZMod H) :
      ((‖∑ t : ZMod H, stdAddChar (a*t) * s t‖^2 : ℝ) : ℂ) =
        ∑ t : ZMod H, ∑ u : ZMod H, stdAddChar (a*(t-u)) * (s t * conj (s u)) := by
    rw [Complex.ofReal_pow,←Complex.mul_conj',map_sum,sum_mul]
    apply sum_congr rfl
    intro t _
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    rw [map_mul (starRingEnd ℂ),mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp only [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  simp only [←sum_mul, AddChar.sum_mulShift _ (isPrimitive_stdAddChar H),
    sub_eq_zero,ZMod.card,apply_ite,Nat.cast_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
    Complex.mul_conj',Complex.ofReal_pow]

theorem line_parseval (s : ZMod H → ℂ) :
    ∑ a : ZMod H, ‖(H:ℂ)⁻¹ * ∑ t : ZMod H, stdAddChar (a*t) * s t‖^2 =
      (H:ℝ)⁻¹ * ∑ t : ZMod H, ‖s t‖^2 := by
  simp only [norm_mul,norm_inv,Complex.norm_natCast,mul_pow,←mul_sum]
  rw [raw_parseval,←mul_assoc,sq,mul_assoc _ _ (H:ℝ),inv_mul_cancel₀
    (by exact_mod_cast NeZero.ne H),mul_one]

variable {G : Type*} [Group G] [Fintype G]

def mass2 {α : Type*} [Fintype α] (f : α → ℂ) : ℝ := ∑ x, ‖f x‖^2

theorem mass2_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ mass2 f :=
  sum_nonneg fun _ _ => sq_nonneg _

def project (U : ZMod H → G) (a : ZMod H) (f : G → ℂ) (x : G) : ℂ :=
  (H:ℂ)⁻¹ * ∑ t : ZMod H, stdAddChar (a*t) * f (x*U t)

theorem project_parseval (U : ZMod H → G) (f : G → ℂ) :
    ∑ a : ZMod H, mass2 (project U a f) = mass2 f := by
  unfold mass2 project
  rw [sum_comm]
  have h (x : G) := line_parseval (fun t => f (x * U t))
  simp only [h]
  rw [←mul_sum,sum_comm]
  have hh (t : ZMod H) : ∑ x : G, ‖f (x*U t)‖^2 = ∑ x : G, ‖f x‖^2 :=
    Equiv.sum_comp (Equiv.mulRight (U t)) (fun x => ‖f x‖^2)
  simp only [hh,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne H),one_mul]

omit [Fintype G] in
theorem project_eigen (U : ZMod H → G) (hU : ∀ t s, U (t+s) = U t * U s)
    (a : ZMod H) (f : G → ℂ) (x : G) (s : ZMod H) :
    project U a f (x*U s) = stdAddChar ((-a)*s) * project U a f x := by
  unfold project
  rw [mul_left_comm (stdAddChar _)]
  congr 1
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft s) _ _ ?_
  intro t
  change stdAddChar (a*t) * f (x*U s*U t) =
    stdAddChar ((-a)*s) * (stdAddChar (a*(s+t)) * f (x*U (s+t)))
  rw [hU,mul_assoc x,←mul_assoc (stdAddChar ((-a)*s)),←AddChar.map_add_eq_mul,
    show (-a)*s+a*(s+t) = a*t by ring]

theorem sum_norm_sq {α : Type*} [Fintype α] (f g : α → ℂ) :
    ‖∑ x, f x * g x‖^2 ≤ mass2 f * mass2 g := by
  have h := norm_sum_le univ (fun x => f x * g x)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (by positivity) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖) (fun x => ‖g x‖))

end Route.Spec
end
end

-- Source module SpecRegular
section

/-! The regular representation estimate for prime-power quotients. -/

noncomputable section
namespace Route.Spec

open Finset Arch Claim.Greenberg Place

def mass1 {α : Type*} [Fintype α] (f : α → ℂ) : ℝ := ∑ x, ‖f x‖

theorem mass1_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ mass1 f :=
  sum_nonneg fun _ _ => norm_nonneg _

def evolution {H : ℕ} (S : Finset integral) (f : SLMod H → ℂ) (x : SLMod H) : ℂ :=
  ∑ a ∈ S, f ((reduce H a)⁻¹*x)

def Regular (p K B : ℕ) : Prop :=
  ∀ t : ℕ, K ≤ t → ∀ S : Finset integral,
    (∀ x ∈ S, Shell t x.val) → (∀ x ∈ S, x⁻¹ ∈ S) →
    ∀ e : ℕ, ∀ [_inst : Fintype (SLMod (p^e))], ∀ f : SLMod (p^e) → ℂ,
      (Fintype.card (SLMod (p^e)):ℝ) * mass2 (evolution S f) ≤
        2^K*((2:ℝ)^(2*t))^2*
          ((mass1 f)^2 + (Fintype.card (SLMod (p^e)):ℝ)*mass2 f/2^(t/B))

end Route.Spec
end
end

-- Source module PlaceRegular
section

/-!
# Passing a regular-representation second moment to the finite sphere

The multiplicity of the orbit map occurs twice on both sides, so
the same constants work for the action on the homogeneous set.
-/

noncomputable section

namespace Route.Place

open Claim.Greenberg Finset Arch Spec

variable {D p n K B e t : ℕ} {T : Finset integral}

def sphereEvolution (T : Finset integral) (f : Sphere D → ℂ) (x : Sphere D) :=
  ∑ a ∈ T, f (a⁻¹ • x)

def pull [NeZero D] (f : Sphere D → ℂ) (g : SLMod (D^2)) := f (g • origin D)

theorem evolution_pull [NeZero D] (T : Finset integral) (f : Sphere D → ℂ) :
    evolution T (pull f) = pull (sphereEvolution T f) := by
  funext g
  unfold evolution pull sphereEvolution
  apply sum_congr rfl
  intro a _
  rw [mul_smul,←map_inv,reduce_smul]

theorem pull_one [NeZero D] (f : Sphere D → ℂ) :
    mass1 (pull f) =
      ((transport (SLMod (D^2)) (origin D) (origin D)).card:ℝ)*mass1 f :=
  orbit_sum _ _ (fun x => ‖f x‖)

theorem pull_two [NeZero D] (f : Sphere D → ℂ) :
    mass2 (pull f) =
      ((transport (SLMod (D^2)) (origin D) (origin D)).card:ℝ)*mass2 f :=
  orbit_sum _ _ (fun x => ‖f x‖^2)

theorem remove_transport {m V u v w R d : ℝ} (hm : 0 < m)
    (h : m*V*(m*u) ≤ R*((m*v)^2 + m*V*(m*w)/d)) :
    V*u ≤ R*(v^2+V*w/d) := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  calc
    _ = m*V*(m*u) := by ring
    _ ≤ _ := h
    _ = _ := by ring

theorem regular_level (hr : Regular p K B) (ht : K ≤ t)
    (hs : ∀ x ∈ T, Shell t x.val) (hi : ∀ x ∈ T, x⁻¹ ∈ T)
    (he : p^e = D^2) :
    ∀ [_inst : Fintype (SLMod (D^2))], ∀ f : SLMod (D^2) → ℂ,
      (Fintype.card (SLMod (D^2)):ℝ) * mass2 (evolution T f) ≤
        2^K*((2:ℝ)^(2*t))^2*
          ((mass1 f)^2 + (Fintype.card (SLMod (D^2)):ℝ)*mass2 f/2^(t/B)) := by
  rw [←he]
  exact hr t ht T hs hi e

theorem sphere_moment [NeZero D] (hr : Regular p K B) (ht : K ≤ t)
    (hs : ∀ x ∈ T, Shell t x.val) (hi : ∀ x ∈ T, x⁻¹ ∈ T)
    (he : p^e = D^2) (f : Sphere D → ℂ) :
    (Fintype.card (Sphere D):ℝ)*mass2 (sphereEvolution T f) ≤
      2^K*((2:ℝ)^(2*t))^2*
        ((mass1 f)^2 + (Fintype.card (Sphere D):ℝ)*mass2 f/2^(t/B)) := by
  have h := regular_level hr ht hs hi he (pull f)
  rw [evolution_pull,pull_two,pull_one,pull_two,orbit_total (SLMod (D^2)) (origin D),
    Nat.cast_mul] at h
  exact remove_transport (by exact_mod_cast transport_pos (SLMod (D^2)) (origin D)) h

end Route.Place
end
end

-- Source module PlaceDistribution
section

/-!
# Pushing layer counts to the sphere and lifting product energy
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
  Arch Core Finset Collision Return Spec
open scoped Classical

variable {D p n t : ℕ} {G : Subgroup Mat} {S H : Finset Mat}

section
variable [NeZero D]

def distribution (S : Finset Mat) (u : Sphere D) : ℂ := population S u

theorem dist_norm (S : Finset Mat) (u : Sphere D) :
    ‖distribution S u‖ = population S u := by
  rw [distribution,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (population_nonneg _ _)]

theorem dist_one (S : Finset Mat) :
    mass1 (distribution (D:=D) S) = (S.card:ℝ) := by
  simp only [mass1,dist_norm,population_sum]

theorem dist_two (hs : ∀ x ∈ S, Box x ∧ ExactDen D x) :
    mass2 (distribution (D:=D) S) ≤ ((compact 32).card:ℝ)*(S.card:ℝ) := by
  calc
    _ ≤ ∑ u : Sphere D, ((compact 32).card:ℝ) * population S u := by
      refine sum_le_sum fun u _ => ?_
      rw [dist_norm,pow_two]
      exact mul_le_mul_of_nonneg_right (population_bound hs u) (population_nonneg _ _)
    _ = _ := by rw [←mul_sum,population_sum]

theorem evolution_norm (T : Finset integral) (S : Finset Mat) (u : Sphere D) :
    ‖sphereEvolution T (distribution S) u‖ = ∑ a ∈ T, population S (a⁻¹ • u) := by
  unfold sphereEvolution distribution
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact sum_nonneg fun _ _ => population_nonneg _ _

theorem energy_evolution (hs : ∀ x ∈ S, ExactDen D x) (hh : ∀ x ∈ H, Clears 1 x)
    (P : Mat → ℕ) (he : ∀ x ∈ mix S H, ∀ y ∈ mix S H, P x = P y → spot D x = spot D y) :
    energy (mix S H) P ≤ mass2 (sphereEvolution (invertSet H) (distribution (D:=D) S)) := by
  refine (energy_spots _ _ he).trans (sum_le_sum fun u _ => ?_)
  rw [evolution_norm]
  exact pow_le_pow_left₀ (population_nonneg _ _) (population_mix hs hh u) 2

end

theorem band_inverse {x : Mat} (hx : x ∈ band G t) : x⁻¹ ∈ band G t := by
  obtain ⟨hg,hc,hs⟩ := mem_band.mp hx
  exact mem_band.mpr ⟨G.inv_mem hg,clears_inv hc,hs.inv⟩

theorem invertSet_shell : ∀ x ∈ invertSet (band G t), Shell t x.val := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_band.mp (mem_asIntegral.mp hy)).2.2.inv

theorem invertSet_inv : ∀ x ∈ invertSet (band G t), x⁻¹ ∈ invertSet (band G t) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem _ (show y⁻¹ ∈ asIntegral (band G t) from
    mem_asIntegral.mpr (band_inverse (mem_asIntegral.mp hy)))

theorem layer_box (G : Subgroup Mat) (p n : ℕ) :
    ∀ x ∈ layer G p n, Box x ∧ ExactDen (p^n) x :=
  fun _ h => ⟨(mem_layer.mp h).2.2,(mem_layer.mp h).2.1⟩

theorem energy_layer (G : Subgroup Mat) (hp : p.Prime) (n t : ℕ) [NeZero (p^n)] :
    energy (mix (layer G p n) (band G t)) (location p) ≤
      mass2 (sphereEvolution (invertSet (band G t)) (distribution (D:=p^n) (layer G p n))) := by
  refine energy_evolution (fun x hx => (layer_box G p n x hx).2)
    (fun _ h => (mem_band.mp h).2.1) _ ?_
  intro x hx y hy
  exact (spot_location hp (left_data hx).2.1 (left_data hy).2.1).mp

end Route.Place
end
end

-- Source module PlaceMoment
section

/-!
# The tree moment from the regular estimate

The regular estimate at level p^(2n) is only applied once, to the
lift of the counting measure on an exact denominator layer. All
constants apart from the regular estimate are absolute.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg Arch Core Finset Collision Return Spec
open scoped Classical

variable {D p n t K K' B : ℕ} {G : Subgroup Mat}

theorem normalize_moment {d V a b u R z : ℝ}
    (hd : 0 < d) (hv : d ≤ V) (ha : 0 ≤ a) (hr : 0 ≤ R) (hz : 0 < z)
    (hk : K + threshold ≤ K') (hb : b ≤ ((compact 32).card:ℝ)*a)
    (hm : V*u ≤ 2^K*R*(a^2+V*b/z)) :
    u ≤ 2^K'*d*R*(a/d)*(a/d+1/z) := by
  have hV := hd.trans_le hv
  have hj : 1 ≤ (2:ℝ)^threshold := one_le_pow₀ (by norm_num)
  have h₁ : a^2/V ≤ 2^threshold*(a^2/d) := by
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hd hv).trans
      (le_mul_of_one_le_left (by positivity) hj)
  have h₂ : b/z ≤ 2^threshold*(a/z) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_right (cost_real le_rfl) ha)) hz.le
  calc
    _ ≤ 2^K*R*(a^2/V+b/z) := by
      apply le_of_mul_le_mul_left _ hV
      apply hm.trans
      exact le_of_eq (by field_simp)
    _ ≤ 2^K*R*(2^threshold*(a^2/d)+2^threshold*(a/z)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = 2^(K+threshold)*(R*(a^2/d+a/z)) := by rw [pow_add]; ring
    _ ≤ 2^K'*(R*(a^2/d+a/z)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
        (by positivity)
    _ = _ := by field_simp

theorem tree_moment (hp : p.Prime) (hr : Regular p K B) (hk : K + threshold ≤ K') :
    TreeMoment G p K' B := by
  intro n _ t ht
  let : NeZero p := ⟨hp.ne_zero⟩
  have h₁ := sphere_moment hr (by omega : K ≤ t)
    (invertSet_shell (G:=G)) invertSet_inv (pow_mul p n 2)
    (distribution (D:=p^n) (layer G p n))
  rw [dist_one] at h₁
  have h₂ : (p:ℝ)^(2*n) ≤ (Fintype.card (Sphere (p^n)):ℝ) := by
    rw [Nat.mul_comm 2 n,pow_mul]
    exact_mod_cast sphere_volume_lower (p^n)
  have h₃ := hp.pos
  rw [rate_eq]
  exact (energy_layer G hp n t).trans
    (normalize_moment (by positivity) h₂ (by positivity) (by positivity)
      (by positivity) hk (dist_two (layer_box G p n)) h₁)

end Route.Place
end
end
