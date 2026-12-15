module

public import SpecRectangle
public import GrowthAlphabet
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

-- Source module SpecMobScale
section

/-! Affine stabilizers via partition into residue classes. -/

noncomputable section
namespace Route.Spec

open Finset

variable {q H : ℕ} [NeZero q]

def compatible (q H : ℕ) [NeZero q] : Finset (ZMod q)ˣ :=
  univ.filter fun t : (ZMod q)ˣ => ∃ h : ZMod q, t.val = 1 + (H:ZMod q) * h

theorem compatible_ratio {x y : (ZMod q)ˣ} (he : x.val.val % H = y.val.val % H) :
    x*y⁻¹ ∈ compatible q H := by
  refine mem_filter.mpr ⟨mem_univ _,
    ((x.val.val/H:ℕ) - (y.val.val/H:ℕ) : ZMod q) * (y⁻¹).val,?_⟩
  have h (z : ZMod q) :
      ((z.val%H:ℕ):ZMod q) + (H:ZMod q) * ((z.val/H:ℕ):ZMod q) = z := by
    rw [←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  have hx := h x.val
  rw [he] at hx
  rw [Units.val_mul,←Units.mul_inv y]
  linear_combination -(y⁻¹).val * hx + (y⁻¹).val * (h y.val)

theorem compatible_card (hH : H ≠ 0) :
    q.totient ≤ (compatible q H).card * H := by
  rw [← ZMod.card_units_eq_totient,←card_univ]
  let r := fun t : (ZMod q)ˣ => t.val.val % H
  have hi : (univ.image r).card ≤ H := by
    rw [←card_range H]
    refine card_le_card ?_
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hH))
  refine (card_le_mul_card_image (f := r) univ (compatible q H).card ?_).trans
    (Nat.mul_le_mul_left _ hi)
  intro a ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp ha
  refine card_le_card_of_injOn (fun x : (ZMod q)ˣ => x*y⁻¹) ?_ ?_
  · intro x hx
    exact compatible_ratio (mem_filter.mp hx).2
  · intro x _ z _ he
    exact mul_right_cancel he

theorem compatible_orbit (hH : H ≠ 0) (a b : ZMod q) :
    q ≤ q.divisors.card * (freqD a b * ((compatible q H).image (scaled a b)).card * H) := by
  have hf : (compatible q H).card ≤ freqD a b *
      ((compatible q H).image (scaled a b)).card := by
    refine card_le_mul_card_image _ _ ?_
    intro w hw
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (scale_fiber a b w
      (image_mono _ (subset_univ _) hw))
  have hq : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ n ∈ q.divisors, n.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := by
        refine sum_le_sum fun n hn => ?_
        exact Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos q))
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hn))
      _ = _ := by rw [sum_const,smul_eq_mul]
  exact hq.trans (Nat.mul_le_mul_left _ ((compatible_card hH).trans (Nat.mul_le_mul_right _ hf)))

variable (C : Mobius q H)

theorem mob_orbit_moment (hH : H ≠ 0) (a b : ZMod q) :
    (((compatible q H).image (scaled a b)).card:ℝ) * ‖mobK C a b‖ ^ 4 ≤
      2 * (H:ℝ)^2 * (q.divisors.card : ℝ) ^ 2 * (q:ℝ) ^ 4 := by
  calc
    _ = ∑ _ ∈ (compatible q H).image (scaled a b), ‖mobK C a b‖ ^ 4 := by
      rw [sum_const, nsmul_eq_mul]
    _ = ∑ w ∈ (compatible q H).image (scaled a b), ‖mobK C w.1 w.2‖ ^ 4 := by
      apply sum_congr rfl
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      obtain ⟨h,ht⟩ := (mem_filter.mp hu).2
      rw [mob_affine C a b u h ht]
    _ ≤ ∑ w : ZMod q × ZMod q, ‖mobK C w.1 w.2‖ ^ 4 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := mob_moment_bound C hH

theorem mob_fourth (hH : H ≠ 0) (a b : ZMod q) :
    ‖mobK C a b‖ ^ 4 ≤
      (2 * (q:ℝ)^3 * (q.divisors.card:ℝ)^3) * (H:ℝ)^3 * (freqD a b:ℝ) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ho : (q:ℝ) ≤ (q.divisors.card:ℝ) *
      ((freqD a b:ℝ) * (((compatible q H).image (scaled a b)).card:ℝ) * H) := by
    exact_mod_cast compatible_orbit hH a b
  apply le_of_mul_le_mul_left _ hq
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right ho (by positivity : 0 ≤ ‖mobK C a b‖^4)
    _ = (q.divisors.card:ℝ) * (freqD a b:ℝ) * H *
        ((((compatible q H).image (scaled a b)).card:ℝ) * ‖mobK C a b‖ ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mob_orbit_moment C hH a b)
        (by positivity : 0 ≤ (q.divisors.card:ℝ) * (freqD a b:ℝ) * H)
    _ = _ := by ring

end Route.Spec
end
end

-- Source module SpecLarge
section

/-! Removing the length restriction and allowing arbitrary unit steps. -/

namespace Route.Spec

open Finset ZMod

variable {q X Y H : ℕ} [NeZero q] {T : ℝ}

omit [NeZero q] in
theorem rect_swap (X Y : ℕ) (u v : ZMod q) (c : (ZMod q)ˣ) :
    rectCount X Y u v c = rectCount Y X v u c := by
  unfold rectCount
  refine card_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm, ?_⟩
    rw [mul_comm]
    exact he
  · intro z hz
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm, ?_⟩
    rw [mul_comm]
    exact he
  · intro z _
    rfl
  · intro z _
    rfl

theorem rect_large (u v : ZMod q) (c : (ZMod q)ˣ) (hx : q ≤ X) (Y : ℕ) :
    rectCount X Y u v c * q ≤ 2 * X * Y := by
  have he : rectCount X Y u v c ≤ ((range (X/q+1)) ×ˢ Icc 1 Y).card := by
    unfold rectCount
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.1 / q,z.2))
    · intro z hz
      obtain ⟨hx',hy⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp hx').2)),hy⟩
    · rintro ⟨x,y⟩ hz ⟨x',y'⟩ hz' h
      obtain ⟨hx',hy'⟩ : x/q = x'/q ∧ y = y' := Prod.mk.inj h
      subst y'
      have hc : (u + (x:ZMod q)) * (v + (y:ZMod q)) = c.val := (mem_filter.mp hz).2
      have hu : IsUnit (v + (y:ZMod q)) :=
        isUnit_of_mul_isUnit_right (hc.symm ▸ c.isUnit)
      have he : u + (x:ZMod q) = u + (x':ZMod q) :=
        hu.mul_left_inj.mp (hc.trans (mem_filter.mp hz').2.symm)
      have hm : x % q = x' % q := by
        rw [←ZMod.val_natCast,←ZMod.val_natCast,add_left_cancel he]
      have hx'' : x = x' := by
        have hl := Nat.mod_add_div x q
        have hr := Nat.mod_add_div x' q
        rw [hm,hx'] at hl
        exact hl.symm.trans hr
      exact Prod.ext hx'' rfl
  rw [card_product,card_range,Nat.card_Icc, Nat.add_sub_cancel] at he
  calc
    _ ≤ (X/q+1)*Y*q := Nat.mul_le_mul_right _ he
    _ = (X/q*q + q)*Y := by ring
    _ ≤ _ := by rw [two_mul]; exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.div_mul_le_self _ _) hx)

def progressCount (X Y : ℕ) (u v : ZMod q) (s t c : (ZMod q)ˣ) : ℕ :=
  ((Icc 1 X ×ˢ Icc 1 Y).filter fun z =>
    (u + s.val*(z.1 : ZMod q)) * (v + t.val*(z.2 : ZMod q)) = c.val).card

omit [NeZero q] in
theorem progress_shift (X Y : ℕ) (u v : ZMod q) (s t c : (ZMod q)ˣ) :
    progressCount X Y u v s t c =
      rectCount X Y ((s⁻¹).val*u) ((t⁻¹).val*v) ((s*t)⁻¹*c) := by
  unfold progressCount rectCount
  congr 1
  ext z
  simp only [mem_filter]
  apply and_congr_right
  intro _
  symm
  rw [← (s*t).isUnit.mul_right_inj, Units.val_mul ((s*t)⁻¹) c,
    ←mul_assoc (s*t).val ((s*t)⁻¹).val c.val, Units.mul_inv,
    one_mul,Units.val_mul, mul_mul_mul_comm (s.val) (t.val), mul_add s.val, mul_add t.val,
    ←mul_assoc s.val,←mul_assoc t.val,Units.mul_inv,Units.mul_inv,one_mul,one_mul]

theorem all_rectangles (u v : ZMod q) (s t c : (ZMod q)ˣ) (X Y : ℕ)
    (h : q ≤ 2^H) (ht : 0 ≤ T)
    (hT : 2 * (q:ℝ)^3 * (q.divisors.card:ℝ)^3 ≤ T^4) :
    (progressCount X Y u v s t c:ℝ) * q ≤
      2*(X:ℝ)*Y + T*q*(1+2*(q.divisors.card:ℝ)*(H:ℝ))^2 := by
  rw [progress_shift]
  rcases le_total q X with hx | hx
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact_mod_cast rect_large _ _ _ hx Y
  rcases le_total q Y with hy | hy
  · rw [rect_swap]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [mul_right_comm (2:ℝ)]
    exact_mod_cast rect_large _ _ _ hy X
  refine (rectangle_bound _ _ _ hx hy h ht hT).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) X] : (X:ℝ) ≤ 2*X)
    (by positivity)) _

end Route.Spec
end

-- Source module SpecError
section

/-! The uniform error has twentieth power bounded by a fixed multiple of q^16. -/

noncomputable section
namespace Route.Spec

def rootBudget (q : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (2*(q:ℝ)^3*(q.divisors.card:ℝ)^3))

def rectError (q : ℕ) : ℝ :=
  rootBudget q * (1+2*(q.divisors.card:ℝ)*((Nat.log 2 q + 1 : ℕ):ℝ))^2

def rectConstant : ℝ := (2:ℝ)^5 * 3^40 * (divisorConstant 95:ℝ)

theorem rootBudget_nonneg (q : ℕ) : 0 ≤ rootBudget q := Real.sqrt_nonneg _

theorem rootBudget_pow (q : ℕ) :
    rootBudget q ^ 4 = 2*(q:ℝ)^3*(q.divisors.card:ℝ)^3 := by
  rw [rootBudget, show (4:ℕ)=2*2 by decide, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

theorem rectError_nonneg (q : ℕ) : 0 ≤ rectError q :=
  mul_nonneg (rootBudget_nonneg q) (sq_nonneg _)

theorem error_arithmetic {X D B Q Z : ℝ} (hx : 1 ≤ X) (hq : 0 ≤ Q)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hdx : D ≤ X) (hbx : B ≤ X)
    (hz : Z^4 = 2*Q^3*D^3) :
    (Z * (1+2*D*B)^2)^20 ≤ (2:ℝ)^5 * 3^40 * X^95 * Q^15 := by
  have hx0 := zero_le_one.trans hx
  have h : 1+2*D*B ≤ 3*X^2 := by
    have h' := mul_le_mul hdx hbx hb hx0
    have h'' := mul_le_mul hx hx zero_le_one hx0
    nlinarith only [h',h'']
  calc
    _ = (2*Q^3*D^3)^5 * (1+2*D*B)^40 := by rw [←hz];ring
    _ ≤ (2*Q^3*X^3)^5 * (3*X^2)^40 :=
      mul_le_mul
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdx _) (by positivity)) _)
        (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)
    _ = _ := by ring

theorem rectError_power {q : ℕ} (hq : q ≠ 0) :
    rectError q ^ 20 ≤ rectConstant * (q:ℝ)^16 := by
  let x := max q.divisors.card (Nat.log 2 q+1)
  have ht : (x:ℝ) ^ 95 ≤ (divisorConstant 95 : ℝ) * (q:ℝ) := by
    exact_mod_cast combined_power (by decide : 0 < 95) hq
  have hb : ((Nat.log 2 q+1:ℕ):ℝ) ≤ (x:ℝ) := by exact_mod_cast le_max_right _ _
  have hd : (q.divisors.card:ℝ) ≤ (x:ℝ) := by exact_mod_cast le_max_left _ _
  have hx : 1 ≤ (x:ℝ) := by
    have h : 1 ≤ x := (Nat.le_add_left 1 (Nat.log 2 q)).trans (le_max_right _ _)
    exact_mod_cast h
  unfold rectError
  refine (error_arithmetic hx (by positivity : 0 ≤ (q:ℝ)) (by positivity) (by positivity)
    hd hb (rootBudget_pow q)).trans ?_
  unfold rectConstant
  calc
    _ ≤ (2:ℝ)^5 * 3^40 * ((divisorConstant 95:ℝ) * q) * (q:ℝ)^15 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
    _ = _ := by ring

theorem progress_bound {q : ℕ} [NeZero q] (X Y : ℕ) (u v : ZMod q)
    (s t c : (ZMod q)ˣ) :
    (progressCount X Y u v s t c:ℝ) * (q:ℝ) ≤
      2*(X:ℝ)*Y + rectError q * q := by
  have h : q ≤ 2^(Nat.log 2 q + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  exact (all_rectangles u v s t c X Y h (rootBudget_nonneg q)
    (rootBudget_pow q).ge).trans_eq (by unfold rectError; ring)

end Route.Spec
end
end

-- Source module SpecMobRect
section

/-! Counting fractional linear graphs in squares. -/

noncomputable section
namespace Route.Spec

open Finset ZMod
open Route.PV (kernel)

variable {q H X : ℕ} [NeZero q] (C : Mobius q H)

def mobCount (X : ℕ) : ℕ :=
  ((Icc 1 X ×ˢ Icc 1 X).filter fun z =>
    lhs C (z.1:ZMod q) * z.2 + C.d * z.1 = C.k).card

theorem mob_point_count (x y : ZMod q) :
    (∑ t : MobPoint C, if t.val = (x,y) then (q:ℂ)^2 else 0) =
      if lhs C x * y + C.d * x = C.k then (q:ℂ)^2 else 0 := by
  by_cases h : lhs C x * y + C.d * x = C.k
  · let t : MobPoint C := ⟨(x,y),h⟩
    have hi (r : MobPoint C) : r.val = (x,y) ↔ r = t :=
      ⟨fun he => Subtype.ext he,fun he => he ▸ rfl⟩
    simp [hi,h]
  · have hn (t : MobPoint C) : t.val ≠ (x,y) := by
      intro he
      have hp := t.property
      rw [he] at hp
      exact h hp
    simp [hn,h]

def mobTerm (X : ℕ) (w : ZMod q × ZMod q) :=
  phase w (-(0,0)) * kernel (-w.1) X * kernel (-w.2) X * mobK C w.1 w.2

theorem mob_transform (X : ℕ) :
    (mobCount C X : ℂ) * (q:ℂ)^2 =
      ∑ w : ZMod q × ZMod q, mobTerm C X w := by
  let I := Icc 1 X ×ˢ Icc 1 X
  let F (z : ℕ × ℕ) (w : ZMod q × ZMod q) :=
      ∑ t : MobPoint C, phase w (t.val - point 0 0 z)
  calc
    _ = ∑ z ∈ I, ∑ w : ZMod q × ZMod q, F z w := by
      unfold F
      rw [mobCount,←nsmul_eq_mul,←sum_const,sum_filter]
      apply sum_congr rfl
      intro z _
      rw [sum_comm]
      simp only [phase_sum,point,zero_add,mob_point_count]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      have hf (z : ℕ × ℕ) :
          F z w = phase w (-(point 0 0 z)) * mobK C w.1 w.2 := by
        unfold F
        simp only [sub_eq_add_neg,phase_add,←sum_mul,mobK,Prod.mk.eta]
        rw [mul_comm]
      simp only [hf,←sum_mul,I,point_transform,mobTerm]

theorem mob_charge (hH : H ≠ 0) (a b : ZMod q) (hne : (a,b) ≠ (0,0)) :
    ‖mobK C a b‖ ≤ (rootBudget q * H) * ((charge a:ℝ) * (charge b:ℝ)) := by
  have hf : freqD a b ≤ charge a * charge b := by
    simpa only [Units.val_one,mul_one] using freqD_le a b 1 hne
  have hd : (freqD a b:ℝ) ≤ ((charge a:ℝ) * (charge b:ℝ)) ^ 4 := by
    exact_mod_cast hf.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hh : (H:ℝ)^3 ≤ (H:ℝ)^4 := by
    exact_mod_cast Nat.pow_le_pow_right (Nat.pos_of_ne_zero hH) (by decide : 3 ≤ 4)
  have hr := rootBudget_nonneg q
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [mul_pow,mul_pow,rootBudget_pow]
  exact (mob_fourth C hH a b).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) hd (by positivity) (by positivity))

theorem mob_term_zero (X : ℕ) :
    ‖mobTerm C X (0,0)‖ ≤ (X:ℝ) * X * q := by
  have hq : (Fintype.card (MobPoint C):ℝ) ≤ (q:ℝ) := by
    have hc := Fintype.card_le_of_injective (fun x : MobPoint C => x.val.1)
      (fun _ _ h => mobPoint_ext C h)
    rw [ZMod.card] at hc
    exact_mod_cast hc
  rw [mobTerm,norm_mul,norm_mul,norm_mul,phase_norm]
  simp only [one_mul,neg_zero,zero_mul,kernel,mobK,phase,
    zero_add,AddChar.map_zero_eq_one,sum_const,card_univ,
    Nat.card_Icc,nsmul_eq_mul,mul_one,Complex.norm_natCast]
  simpa using mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (X:ℝ) * X)

theorem mob_term_bound (hH : H ≠ 0) (w : ZMod q × ZMod q) (hx : X ≤ q) :
    ‖mobTerm C X w‖ ≤
      (if w = (0,0) then (X:ℝ) * X * q else 0) +
          (rootBudget q * H) * (q:ℝ)^2 * (envelope w.1 * envelope w.2) := by
  obtain ⟨a,b⟩ := w
  have ht := rootBudget_nonneg q
  by_cases hn : (a,b) = (0,0)
  · rw [hn,ite_eq_left rfl]
    exact (mob_term_zero C X).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (mul_nonneg (envelope_nonneg _) (envelope_nonneg _))))
  rw [ite_eq_right hn, zero_add]
  simp only [mobTerm,norm_mul,phase_norm,one_mul,Route.PV.kernel_neg]
  calc
    _ ≤ ‖kernel a X‖ * ‖kernel b X‖ * ((rootBudget q*H) * ((charge a:ℝ) * (charge b:ℝ))) :=
      mul_le_mul_of_nonneg_left (mob_charge C hH a b hn) (by positivity)
    _ = (rootBudget q*H) * (((charge a:ℝ) * ‖kernel a X‖) * ((charge b:ℝ) * ‖kernel b X‖)) := by ring
    _ ≤ (rootBudget q*H) * (((q:ℝ) * envelope a) * ((q:ℝ) * envelope b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (kernel_charge a hx) (kernel_charge b hx)
        (by positivity) (mul_nonneg (by positivity) (envelope_nonneg _))) (by positivity)
    _ = _ := by ring

theorem mob_small (hH : H ≠ 0) (hx : X ≤ q) :
    (mobCount C X:ℝ) * q ≤ (X:ℝ)^2 + rectError q * H * q := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ht := rootBudget_nonneg q
  let L := Nat.log 2 q + 1
  have h : q ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hsum : 0 ≤ ∑ j : ZMod q, envelope j :=
    sum_nonneg fun _ _ => envelope_nonneg _
  have hp : (∑ w : ZMod q × ZMod q, envelope w.1 * envelope w.2) =
      (∑ j : ZMod q, envelope j)^2 := by
    rw [Fintype.sum_prod_type,sq,sum_mul]
    simp only [mul_sum]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ = ‖(mobCount C X:ℂ) * (q:ℂ)^2‖ := by
      rw [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,sq,mul_assoc]
    _ ≤ ∑ w : ZMod q × ZMod q, ‖mobTerm C X w‖ := by
      rw [mob_transform]
      exact norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun w _ => mob_term_bound C hH w hx
    _ = (X:ℝ)*X*q + (rootBudget q*H)*(q:ℝ)^2*(∑ j : ZMod q, envelope j)^2 := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),←mul_sum,hp]
    _ ≤ (X:ℝ)*X*q + (rootBudget q*H)*(q:ℝ)^2*(1+2*(q.divisors.card:ℝ)*(L:ℝ))^2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hsum (envelope_sum h) 2) (by positivity)) _
    _ = _ := by unfold rectError L;ring

end Route.Spec
end
end

-- Source module SpecMobBudget
section

/-! Uniform arithmetic bounds at small congruence levels. -/

noncomputable section
namespace Route.Spec

open Finset

variable {q H R X : ℕ} [NeZero q] (C : Mobius q H)

omit [NeZero q] in
theorem mob_large (hx : q ≤ X) :
    mobCount C X * q ≤ 2 * X^2 := by
  have he : mobCount C X ≤ ((range (X/q+1)) ×ˢ Icc 1 X).card := by
    unfold mobCount
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.1 / q,z.2))
    · intro z hz
      obtain ⟨hx',hy⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp hx').2)),hy⟩
    · rintro ⟨x,y⟩ hz ⟨x',y'⟩ hz' h
      obtain ⟨hx',hy'⟩ : x/q = x'/q ∧ y = y' := Prod.mk.inj h
      subst y'
      let z : MobPoint C := ⟨(x,y),(mem_filter.mp hz).2⟩
      let z' : MobPoint C := ⟨(x',y),(mem_filter.mp hz').2⟩
      have he : (x:ZMod q) = x' := congrArg (fun r : MobPoint C => r.val.1)
        (mobPoint_ext_snd C (x:=z) (y:=z') rfl)
      have hm : x % q = x' % q := by
        rw [←ZMod.val_natCast,←ZMod.val_natCast,he]
      have hx'' : x = x' := by
        have hl := Nat.mod_add_div x q
        have hr := Nat.mod_add_div x' q
        rw [hm,hx'] at hl
        exact hl.symm.trans hr
      exact Prod.ext hx'' rfl
  rw [card_product,card_range,Nat.card_Icc, Nat.add_sub_cancel] at he
  calc
    _ ≤ (X/q+1)*X*q := Nat.mul_le_mul_right _ he
    _ = (X/q*q + q)*X := by ring
    _ ≤ (X + X)*X := Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.div_mul_le_self _ _) hx)
    _ = _ := by ring

theorem mob_count_bound (hH : H ≠ 0) (X : ℕ) :
    (mobCount C X:ℝ) * q ≤ 2*(X:ℝ)^2 + rectError q * H * q := by
  rcases le_total q X with hx | hx
  · have he := rectError_nonneg q
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact_mod_cast mob_large C hx
  · refine (mob_small C hH hx).trans ?_
    exact add_le_add_left (by linarith only [sq_nonneg (X:ℝ)] : (X:ℝ)^2 ≤ 2*X^2) _

theorem rectConstant_nonneg : 0 ≤ rectConstant := by
  unfold rectConstant
  positivity

theorem rectError_level (hq : q ≤ R) (hr : H^15 ≤ R) :
    rectError q * (H:ℝ)^3 ≤ (1+rectConstant) * R := by
  have hc := rectConstant_nonneg
  have hp : (q:ℝ)^16 ≤ (R:ℝ)^16 := by exact_mod_cast Nat.pow_le_pow_left hq 16
  have hh : ((H:ℝ)^3)^20 ≤ (R:ℝ)^4 := by
    rw [←pow_mul,show 3*20 = 15*4 by decide,pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hr 4
  have hb : rectConstant ≤ (1+rectConstant)^20 := by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀
      (le_add_of_nonneg_right hc : 1 ≤ 1+rectConstant) (by decide : 1 ≤ 20)
  apply le_of_pow_le_pow_left₀ (n:=20) (by decide) (by positivity)
  calc
    _ = rectError q^20 * ((H:ℝ)^3)^20 := mul_pow _ _ _
    _ ≤ (rectConstant * (q:ℝ)^16) * (R:ℝ)^4 :=
      mul_le_mul (rectError_power (NeZero.ne q)) hh (by positivity) (by positivity)
    _ ≤ ((1+rectConstant)^20 * (R:ℝ)^16) * (R:ℝ)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hb hp (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring

def spanLength (R H : ℕ) := 2*R/H + 1

theorem span_mul (R H : ℕ) : spanLength R H * H ≤ 2*R + H := by
  rw [spanLength,add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem span_level (hq : q ≤ R) (hr : H^15 ≤ R) :
    (spanLength q H:ℝ)^2 * (H:ℝ)^2 ≤ 10 * R * q := by
  have he : (spanLength q H:ℝ) * H ≤ 2*(q:ℝ) + H := by exact_mod_cast span_mul q H
  have hh : (H:ℝ)^2 ≤ (R:ℝ)*(q:ℝ) := by
    have h : H^2 ≤ H^15 := by
      by_cases h0 : H = 0
      · simp [h0]
      exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (by decide)
    exact_mod_cast h.trans (hr.trans (Nat.le_mul_of_pos_right _ (NeZero.pos q)))
  have hu : (q:ℝ)*(q:ℝ) ≤ (R:ℝ)*(q:ℝ) := by exact_mod_cast Nat.mul_le_mul_right q hq
  rw [←mul_pow]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  nlinarith only [hh,hu,sq_nonneg (2*(q:ℝ)-H)]

def sliceConstant : ℝ := 21 + rectConstant

theorem sliceConstant_nonneg : 0 ≤ sliceConstant :=
  add_nonneg (by norm_num) rectConstant_nonneg

theorem mob_uniform (hH : H ≠ 0) (hq : q ≤ R) (hr : H^15 ≤ R) :
    (mobCount C (spanLength q H):ℝ) * (H:ℝ)^2 ≤ sliceConstant * R := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (mobCount C (spanLength q H):ℝ) * q * (H:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mob_count_bound C hH _) (sq_nonneg (H:ℝ))
    _ = 2*((spanLength q H:ℝ)^2 * (H:ℝ)^2) + rectError q * (H:ℝ)^3 * q := by ring
    _ ≤ 2*(10*(R:ℝ)*q) + (1+rectConstant)*R*q :=
      add_le_add (mul_le_mul_of_nonneg_left (span_level hq hr) (by norm_num))
        (mul_le_mul_of_nonneg_right (rectError_level hq hr) hp.le)
    _ = _ := by unfold sliceConstant;ring

end Route.Spec
end
end

-- Source module SpecMobSlice
section

/-! A fixed nonzero entry of a matrix leaves one fractional linear
congruence. The accounting below is uniform in the common prime factors
of the entry and the level, and allows negative entries. -/

noncomputable section
namespace Route.Spec

open Finset

variable {q H R : ℕ} {a b c d : ℤ}

def splitCode (q H : ℕ) (a : ℤ) : ℕ := (a+q).toNat / H + 1
def splitStart (q H : ℕ) (a : ℤ) : ℤ := (a+q) % H - q - H

theorem splitCode_mem (ha : |a| ≤ q) (H : ℕ) :
    splitCode q H a ∈ Icc 1 (spanLength q H) := by
  apply mem_Icc.mpr
  unfold splitCode spanLength
  refine ⟨Nat.le_add_left _ _,Nat.add_le_add_right (Nat.div_le_div_right ?_) _⟩
  have h := (abs_le.mp ha).2
  omega

theorem splitCode_eq (ha : |a| ≤ q) (h : b ≡ a [ZMOD H]) :
    a = splitStart q H b + (H:ℤ) * splitCode q H a := by
  have hn : 0 ≤ a+q := by linarith only [(abs_le.mp ha).1]
  have hh : (b+q) % H = (a+q) % H := h.add_right q
  rw [splitStart,hh,splitCode,Int.natCast_add,Int.natCast_one,Int.natCast_ediv,
    Int.toNat_of_nonneg hn]
  linear_combination -(Int.emod_add_mul_ediv (a+q) H)

theorem splitCode_inj (ha : |a| ≤ q) (hb : |b| ≤ q) (h : a ≡ b [ZMOD H])
    (he : splitCode q H a = splitCode q H b) : a = b := by
  have hx := splitCode_eq ha (Int.ModEq.refl (n := (H:ℤ)) a)
  rw [he] at hx
  exact hx.trans (splitCode_eq hb h).symm

def splitPoly (H : ℕ) (A D : ℤ) (x y : ℕ) : ℤ :=
  ((H:ℤ)*x+A)*y+D*x

theorem splitPoly_eq {A D : ℤ} {x y : ℕ} (ha : a = A + (H:ℤ)*x)
    (hd : d = D + (H:ℤ)*y) (he : a*d-b*c = 1) :
    A*D + (H:ℤ)*splitPoly H A D x y = 1 + b*c := by
  rw [ha,hd] at he
  unfold splitPoly
  linear_combination he

theorem mob_slice {α : Type*} (S : Finset α) (a b d : α → ℤ)
    (hc : c ≠ 0) (hH : H ≠ 0) (hq : c.natAbs ≤ R) (hr : H^15 ≤ R)
    (hb : ∀ x ∈ S, |a x| ≤ c.natAbs ∧ |d x| ≤ c.natAbs)
    (hdet : ∀ x ∈ S, a x*d x-b x*c = 1)
    (hmod : ∀ x ∈ S, ∀ y ∈ S, a x ≡ a y [ZMOD H] ∧ b x ≡ b y [ZMOD H] ∧ d x ≡ d y [ZMOD H])
    (hinj : ∀ x ∈ S, ∀ y ∈ S, a x = a y → d x = d y → x = y) :
    (S.card:ℝ) * (H:ℝ)^2 ≤ sliceConstant * R := by
  rcases S.eq_empty_or_nonempty with hS | ⟨v,hv⟩
  · rw [hS,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg sliceConstant_nonneg (Nat.cast_nonneg R)
  let q := c.natAbs
  let A := splitStart q H (a v)
  let D := splitStart q H (d v)
  let X := fun t => splitCode q H (a t)
  let Y := fun t => splitCode q H (d t)
  let K := fun t => splitPoly H A D (X t) (Y t)
  have hvd (t : α) (ht : t ∈ S) :
      A*D + (H:ℤ)*K t = 1 + b t*c := by
    have hm := hmod v hv t ht
    exact splitPoly_eq (splitCode_eq (hb t ht).1 hm.1) (splitCode_eq (hb t ht).2 hm.2.2)
      (hdet t ht)
  have hz : (c:ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr dvd_rfl)
  have hu : (A:ZMod q)*D + (H:ZMod q)*(K v:ZMod q) = 1 := by
    have he := congrArg (fun n : ℤ => (n:ZMod q)) (hvd v hv)
    push_cast at he
    simpa only [hz,mul_zero,add_zero] using he
  let C : Mobius q H := ⟨A,D,K v,hu.symm ▸ isUnit_one⟩
  have hcar : S.card ≤ mobCount C (spanLength q H) := by
    unfold mobCount
    apply card_le_card_of_injOn (fun t => (X t,Y t))
    · intro t ht
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨splitCode_mem (hb t ht).1 H,splitCode_mem (hb t ht).2 H⟩,?_⟩
      obtain ⟨m,hm⟩ := Int.modEq_iff_add_fac.mp (hmod v hv t ht).2.1
      have hk : K t = K v + m*c := by
        apply mul_left_cancel₀ (by exact_mod_cast hH : (H:ℤ) ≠ 0)
        have he := hvd t ht
        rw [hm] at he
        linear_combination he - (hvd v hv)
      have hf : (K t:ZMod q) = (K v:ZMod q) := by
        rw [hk,Int.cast_add,Int.cast_mul,hz,mul_zero,add_zero]
      change ((H:ZMod q)*(X t:ZMod q) + (A:ZMod q)) * (Y t:ZMod q) +
        (D:ZMod q)*(X t:ZMod q) = (K v:ZMod q)
      simpa only [K,splitPoly,Int.cast_add,Int.cast_mul,Int.cast_natCast] using hf
    · intro x hx y hy he
      have hm := hmod x hx y hy
      exact hinj x hx y hy
        (splitCode_inj (hb x hx).1 (hb y hy).1 hm.1 (Prod.mk.inj he).1)
        (splitCode_inj (hb x hx).2 (hb y hy).2 hm.2.2 (Prod.mk.inj he).2)
  let : NeZero q := ⟨Int.natAbs_ne_zero.mpr hc⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcar) (sq_nonneg (H:ℝ))).trans
    (mob_uniform C hH hq hr)

end Route.Spec
end
end
