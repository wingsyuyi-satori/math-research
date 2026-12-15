module

public import SpecFactors
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

-- Source module PVPhase
section

/-!
# Elementary estimates for the interval Fourier kernel

All logarithms have been replaced by the condition q ≤ 2^H.
The value 0⁻¹ = 0 in ℝ is used only to omit the zero frequency.
-/

noncomputable section
namespace Route.PV

open Finset ZMod
open scoped Real ComplexConjugate

variable {q H : ℕ} [NeZero q]

theorem harmonic (H : ℕ) :
    (∑ i ∈ range (2^H), (i:ℝ)⁻¹) ≤ (H:ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.cast_succ]
    refine add_le_add ih ?_
    calc
      _ ≤ ∑ _i ∈ range (2^H), (((2^H:ℕ):ℝ))⁻¹ := by
        refine sum_le_sum fun i _ => ?_
        rw [←one_div,←one_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_add_right (2^H) i)
      _ = 1 := by
        rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

def weight (j : ZMod q) := (j.val:ℝ)⁻¹

theorem total_weight (hq : q ≤ 2^H) :
    (∑ j : ZMod q, weight j) ≤ (H:ℝ) := by
  have he : (∑ j : ZMod q, weight j) =
      ∑ i ∈ (univ : Finset (ZMod q)).image ZMod.val, (i:ℝ)⁻¹ := by
    rw [sum_image (val_injective q).injOn]
    rfl
  rw [he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (harmonic H)
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((val_lt j).trans_le hq)
  · intro i _ _
    positivity

theorem arc (j : ZMod q) (hj : 2*j.val ≤ q) :
    4*(j.val:ℝ) / q ≤ ‖stdAddChar j-1‖ := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have h : 2*(j.val:ℝ) / q ≤ 1 :=
    (div_le_one hq).mpr (by exact_mod_cast hj)
  have hs := Real.le_sin_mul (by positivity) h
  rw [stdAddChar_apply,toCircle_apply,
    show (2*(Real.pi:ℂ)*Complex.I*j.val/q) =
      Complex.I * ((2*Real.pi*(j.val:ℝ)/q:ℝ):ℂ) by push_cast;ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have he : 2*π*(j.val:ℝ)/q/2 = π/2*(2*(j.val:ℝ)/q) := by ring
  rw [he]
  rw [show 4*(j.val:ℝ)/q = 2*(2*(j.val:ℝ)/q) by ring]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans (le_abs_self _)

def kernel (j : ZMod q) (X : ℕ) := ∑ r ∈ Icc 1 X, stdAddChar (j*(r:ZMod q))

theorem telescope (j : ZMod q) (X : ℕ) :
    kernel j X * (stdAddChar j - 1) =
      stdAddChar (j*((X+1:ℕ):ZMod q)) - stdAddChar j := by
  unfold kernel
  induction X with
  | zero => simp
  | succ X ih =>
    have ht : Icc 1 (X+1) = insert (X+1) (Icc 1 X) := by
      ext n
      simp only [mem_insert,mem_Icc]
      omega
    rw [ht,sum_insert (by simp),add_mul,ih]
    have he : stdAddChar (j*((X+1+1:ℕ):ZMod q)) =
        stdAddChar (j*((X+1:ℕ):ZMod q))*stdAddChar j := by
      rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,AddChar.map_add_eq_mul]
    rw [he]
    ring

theorem mul_bound (j : ZMod q) (X : ℕ) :
    ‖kernel j X‖ * ‖stdAddChar j - 1‖ ≤ 2 := by
  rw [←norm_mul,telescope]
  refine (norm_sub_le _ _).trans ?_
  simp only [stdAddChar_apply,Circle.norm_coe]
  norm_num

theorem small_kernel {j : ZMod q} (hj : j ≠ 0) (hs : 2*j.val ≤ q) (X : ℕ) :
    ‖kernel j X‖ ≤ (q:ℝ)*weight j := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hv : 0 < (j.val:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero ((val_eq_zero j).not.mpr hj)
  have ha := (mul_le_mul_of_nonneg_left (arc j hs) (norm_nonneg (kernel j X))).trans
    (mul_bound j X)
  rw [weight,←div_eq_mul_inv,le_div_iff₀ hv]
  rw [←mul_div_assoc,div_le_iff₀ hq] at ha
  linarith only [ha,hq]

theorem kernel_neg (j : ZMod q) (X : ℕ) :
    ‖kernel (-j) X‖ = ‖kernel j X‖ := by
  have he : kernel (-j) X = conj (kernel j X) := by
    simp only [kernel,neg_mul,AddChar.map_neg_eq_conj,map_sum]
  rw [he,RCLike.norm_conj]

theorem kernel_bound {j : ZMod q} (hj : j ≠ 0) (X : ℕ) :
    ‖kernel j X‖ ≤ (q:ℝ)*(weight j+weight (-j)) := by
  have hp (a : ZMod q) : 0 ≤ weight a := by unfold weight;positivity
  rw [mul_add]
  by_cases hs : 2*j.val ≤ q
  · exact (small_kernel hj hs X).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hp _)))
  · have hs' : 2*(-j).val ≤ q := by
      rw [neg_val,ite_eq_right hj]
      omega
    rw [←kernel_neg j]
    exact (small_kernel (neg_ne_zero.mpr hj) hs' X).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (hp _)))

end Route.PV
end
end

-- Source module SpecWeights
section

/-! Bounding the Fourier weights of a progression, with their common divisor. -/

noncomputable section
namespace Route.Spec

open Finset
open Route.PV (kernel weight)

variable {q H : ℕ} [NeZero q]

def content (j : ZMod q) : ℕ := Nat.gcd q j.val

theorem content_pos (j : ZMod q) : 0 < content j :=
  Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) (NeZero.pos q)

theorem content_neg (j : ZMod q) : content (-j) = content j := by
  by_cases h : j = 0
  · simp [h]
  · rw [content,content,ZMod.neg_val,ite_eq_right h,Nat.gcd_self_sub_right j.val_lt.le]

def reduceFreq (j : ZMod q) : ℕ × ℕ := (content j,j.val / content j)

theorem reduce_injective : Function.Injective (reduceFreq (q:=q)) := by
  intro j k he
  have hh (r : ZMod q) : (reduceFreq r).1 * (reduceFreq r).2 = r.val :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  exact ZMod.val_injective q (by rw [←hh j,←hh k,he])

theorem weighted_bound (h : q ≤ 2^H) :
    (∑ j : ZMod q, (content j:ℝ) * weight j) ≤ q.divisors.card * (H:ℝ) := by
  have hs : (univ : Finset (ZMod q)).image reduceFreq ⊆ q.divisors ×ˢ range (2^H) := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,NeZero.ne q⟩,
      mem_range.mpr ((Nat.div_le_self _ _).trans_lt (j.val_lt.trans_le h))⟩
  calc
    _ = ∑ p ∈ (univ : Finset (ZMod q)).image reduceFreq, (p.2:ℝ)⁻¹ := by
      rw [sum_image reduce_injective.injOn]
      refine sum_congr rfl fun j _ => ?_
      have hval : ((reduceFreq j).2:ℝ) * (content j:ℝ) = j.val := by
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right q j.val)
      have hpos : (content j:ℝ) ≠ 0 := by exact_mod_cast (content_pos j).ne'
      rw [weight,←hval,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ hpos,one_mul]
    _ ≤ ∑ p ∈ q.divisors ×ˢ range (2^H), (p.2:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [sum_product]
      change (∑ _ ∈ q.divisors, ∑ i ∈ range (2^H), (i:ℝ)⁻¹) ≤ _
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Route.PV.harmonic H) (by positivity)

def charge (j : ZMod q) : ℕ := if j = 0 then 1 else content j

theorem charge_pos (j : ZMod q) : 0 < charge j := by
  unfold charge
  split
  · exact Nat.one_pos
  · exact content_pos _

def envelope (j : ZMod q) : ℝ :=
  (if j = 0 then 1 else 0) + (content j:ℝ) * (weight j + weight (-j))

omit [NeZero q] in
theorem envelope_nonneg (j : ZMod q) : 0 ≤ envelope j := by
  unfold envelope weight
  split <;> positivity

theorem envelope_sum (h : q ≤ 2^H) :
    (∑ j : ZMod q, envelope j) ≤ 1 + 2 * q.divisors.card * (H:ℝ) := by
  have ht : (∑ j : ZMod q, (content j:ℝ) * weight (-j)) =
      ∑ j : ZMod q, (content j:ℝ) * weight j := by
    exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => by
      simp only [Equiv.neg_apply,content_neg])
  simp only [envelope,mul_add,sum_add_distrib,ht]
  rw [sum_ite_eq',ite_eq_left (mem_univ _)]
  linarith only [weighted_bound h]

theorem kernel_charge (j : ZMod q) {X : ℕ} (hx : X ≤ q) :
    (charge j:ℝ) * ‖kernel j X‖ ≤ (q:ℝ) * envelope j := by
  by_cases hj : j = 0
  · subst j
    simp [charge,envelope,kernel,weight,Nat.card_Icc,hx]
  · rw [charge,ite_eq_right hj,envelope,ite_eq_right hj,zero_add,mul_left_comm (q:ℝ)]
    exact mul_le_mul_of_nonneg_left (Route.PV.kernel_bound hj X) (by positivity)

end Route.Spec
end
end

-- Source module SpecExpansion
section

/-! Fourier expansion of a shifted modular hyperbola in a rectangle. -/

noncomputable section
namespace Route.Spec

open Finset ZMod
open Route.PV (kernel)

variable {q : ℕ} [NeZero q]

def rectCount (X Y : ℕ) (u v : ZMod q) (c : (ZMod q)ˣ) : ℕ :=
  ((Icc 1 X ×ˢ Icc 1 Y).filter fun z =>
    (u + (z.1 : ZMod q)) * (v + (z.2 : ZMod q)) = c.val).card

def curve (c t : (ZMod q)ˣ) : ZMod q × ZMod q :=
  (t.val,c.val * (t⁻¹).val)

omit [NeZero q] in
theorem curve_prod (c t : (ZMod q)ˣ) :
    (curve c t).1 * (curve c t).2 = c.val := by
  change t.val * (c.val * (t⁻¹).val) = c.val
  rw [mul_left_comm,Units.mul_inv,mul_one]

theorem curve_count (c : (ZMod q)ˣ) (x y : ZMod q) :
    (∑ t : (ZMod q)ˣ, if curve c t = (x,y) then (q:ℂ)^2 else 0) =
      if x*y = c.val then (q:ℂ)^2 else 0 := by
  by_cases h : x*y = c.val
  · have ht : x * (y * (c⁻¹).val) = 1 := by rw [←mul_assoc,h,Units.mul_inv]
    let t : (ZMod q)ˣ := ⟨x,y * (c⁻¹).val,ht,(mul_comm _ _).trans ht⟩
    have hc : curve c t = (x,y) := by
      change (x,c.val * (y * (c⁻¹).val)) = (x,y)
      rw [mul_left_comm,Units.mul_inv,mul_one]
    have hi (r : (ZMod q)ˣ) : curve c r = (x,y) ↔ r = t := by
      rw [←hc]
      exact ⟨fun hr => Units.ext (congrArg Prod.fst hr), fun h' => h' ▸ rfl⟩
    simp [hi,h]
  · have hn (t : (ZMod q)ˣ) : curve c t ≠ (x,y) := by
      intro he
      have hp := curve_prod c t
      rw [he] at hp
      exact h hp
    simp [hn,h]

def point (u v : ZMod q) (z : ℕ × ℕ) : ZMod q × ZMod q :=
  (u + z.1,v + z.2)

theorem curve_transform (w : ZMod q × ZMod q) (c : (ZMod q)ˣ) :
    (∑ t : (ZMod q)ˣ, phase w (curve c t)) = kloost w.1 (w.2*c.val) := by
  simp only [kloost,phase,curve,mul_assoc]

theorem point_transform (w : ZMod q × ZMod q) (u v : ZMod q) (X Y : ℕ) :
    (∑ z ∈ Icc 1 X ×ˢ Icc 1 Y, phase w (-(point u v z))) =
      phase w (-(u,v)) * kernel (-w.1) X * kernel (-w.2) Y := by
  rw [sum_product,kernel,mul_sum,sum_mul,kernel]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [phase,point,Prod.fst_neg,Prod.snd_neg,← AddChar.map_add_eq_mul]
  congr 1
  ring

def rectTerm (X Y : ℕ) (u v : ZMod q) (c : (ZMod q)ˣ) (w : ZMod q × ZMod q) :=
  phase w (-(u,v)) * kernel (-w.1) X * kernel (-w.2) Y * kloost w.1 (w.2*c.val)

theorem rectangle_transform (X Y : ℕ) (u v : ZMod q) (c : (ZMod q)ˣ) :
    (rectCount X Y u v c : ℂ) * (q:ℂ)^2 =
      ∑ w : ZMod q × ZMod q, rectTerm X Y u v c w := by
  let I := Icc 1 X ×ˢ Icc 1 Y
  let F (z : ℕ × ℕ) (w : ZMod q × ZMod q) :=
      ∑ t : (ZMod q)ˣ, phase w (curve c t - point u v z)
  calc
    _ = ∑ z ∈ I, ∑ w : ZMod q × ZMod q, F z w := by
      unfold F
      rw [rectCount,←nsmul_eq_mul,←sum_const,sum_filter]
      apply sum_congr rfl
      intro z _
      rw [sum_comm]
      simp only [phase_sum,point,curve_count]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      have hf (z : ℕ × ℕ) :
          F z w = phase w (-(point u v z)) * kloost w.1 (w.2*c.val) := by
        unfold F
        simp only [sub_eq_add_neg,phase_add,←sum_mul,curve_transform]
        rw [mul_comm]
      simp only [hf,←sum_mul,I,point_transform,rectTerm]

end Route.Spec
end
end

-- Source module SpecRectangle
section

/-! A finite rectangle estimate, keeping all divisor and logarithmic factors explicit. -/

noncomputable section
namespace Route.Spec

open Finset ZMod
open Route.PV (kernel)

variable {q X Y H : ℕ} [NeZero q] {T : ℝ}

omit [NeZero q] in
theorem divides_content {j : ZMod q} {d : ℕ} (c : (ZMod q)ˣ) (hd : d ∣ q)
    (hj : d ∣ (j*c.val).val) : d ∣ content j := by
  rw [content]
  refine Nat.dvd_gcd hd ?_
  have hp : d ∣ j.val * c.val.val := by
    rw [← Nat.mod_add_div (j.val * c.val.val) q]
    rw [ZMod.val_mul] at hj
    exact dvd_add hj (dvd_mul_of_dvd_left hd _)
  exact ((ZMod.val_coe_unit_coprime c).coprime_dvd_right hd).symm.dvd_of_dvd_mul_right hp

theorem freqD_le (a b : ZMod q) (c : (ZMod q)ˣ)
    (hne : (a,b) ≠ (0,0)) : freqD a (b*c.val) ≤ charge a * charge b := by
  have ha : freqD a (b*c.val) ∣ q := Nat.gcd_dvd_left _ _
  have hb : freqD a (b*c.val) ∣ Nat.gcd a.val (b*c.val).val := Nat.gcd_dvd_right _ _
  refine Nat.le_of_dvd (Nat.mul_pos (charge_pos _) (charge_pos _)) ?_
  by_cases h : a = 0
  · have hn : b ≠ 0 := fun hh => hne (Prod.ext h hh)
    rw [show charge b = content b by rw [charge,ite_eq_right hn]]
    exact dvd_mul_of_dvd_right (divides_content c ha (hb.trans (Nat.gcd_dvd_right _ _))) _
  · rw [show charge a = content a by rw [charge,ite_eq_right h],content]
    exact dvd_mul_of_dvd_left (Nat.dvd_gcd ha (hb.trans (Nat.gcd_dvd_left _ _))) _

theorem kloost_charge (a b : ZMod q) (c : (ZMod q)ˣ)
    (hne : (a,b) ≠ (0,0)) (ht : 0 ≤ T)
    (hT : 2 * (q:ℝ)^3 * (q.divisors.card:ℝ)^3 ≤ T^4) :
    ‖kloost a (b*c.val)‖ ≤ T * ((charge a:ℝ) * (charge b:ℝ)) := by
  have hd : (freqD a (b*c.val):ℝ) ≤ ((charge a:ℝ) * (charge b:ℝ)) ^ 4 := by
    exact_mod_cast (freqD_le a b c hne).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [mul_pow]
  exact (kloost_fourth a (b*c.val)).trans (mul_le_mul hT hd (by positivity) (by positivity))

theorem phase_norm (w z : ZMod q × ZMod q) : ‖phase w z‖ = 1 := by
  simp only [phase,stdAddChar_apply,Circle.norm_coe]

theorem term_zero (X Y : ℕ) (u v : ZMod q) (c : (ZMod q)ˣ) :
    ‖rectTerm X Y u v c (0,0)‖ ≤ (X:ℝ) * Y * q := by
  have hq : (q.totient:ℝ) ≤ (q:ℝ) := by exact_mod_cast Nat.totient_le q
  simp only [rectTerm,norm_mul,phase_norm,one_mul,neg_zero,zero_mul,kernel,kloost,
    zero_add,AddChar.map_zero_eq_one,sum_const,card_univ,ZMod.card_units_eq_totient,
    Nat.card_Icc,nsmul_eq_mul,mul_one,Complex.norm_natCast]
  simpa using mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (X:ℝ) * Y)

theorem term_bound (u v : ZMod q) (c : (ZMod q)ˣ) (w : ZMod q × ZMod q)
    (hx : X ≤ q) (hy : Y ≤ q) (ht : 0 ≤ T)
    (hT : 2 * (q:ℝ)^3 * (q.divisors.card:ℝ)^3 ≤ T^4) :
    ‖rectTerm X Y u v c w‖ ≤
      (if w = (0,0) then (X:ℝ) * Y * q else 0) +
          T * (q:ℝ)^2 * (envelope w.1 * envelope w.2) := by
  obtain ⟨a,b⟩ := w
  by_cases hn : (a,b) = (0,0)
  · rw [hn,ite_eq_left rfl]
    exact (term_zero X Y u v c).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (mul_nonneg (envelope_nonneg _) (envelope_nonneg _))))
  rw [ite_eq_right hn, zero_add]
  simp only [rectTerm,norm_mul,phase_norm,one_mul,Route.PV.kernel_neg]
  calc
    _ ≤ ‖kernel a X‖ * ‖kernel b Y‖ * (T * ((charge a:ℝ) * (charge b:ℝ))) :=
      mul_le_mul_of_nonneg_left (kloost_charge a b c hn ht hT) (by positivity)
    _ = T * (((charge a:ℝ) * ‖kernel a X‖) * ((charge b:ℝ) * ‖kernel b Y‖)) := by ring
    _ ≤ T * (((q:ℝ) * envelope a) * ((q:ℝ) * envelope b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (kernel_charge a hx) (kernel_charge b hy)
        (by positivity) (mul_nonneg (by positivity) (envelope_nonneg _))) ht
    _ = _ := by ring

theorem rectangle_bound (u v : ZMod q) (c : (ZMod q)ˣ)
    (hx : X ≤ q) (hy : Y ≤ q) (h : q ≤ 2^H) (ht : 0 ≤ T)
    (hT : 2 * (q:ℝ)^3 * (q.divisors.card:ℝ)^3 ≤ T^4) :
    (rectCount X Y u v c:ℝ) * q ≤
      (X:ℝ)*Y + T*q*(1+2*(q.divisors.card:ℝ)*(H:ℝ))^2 := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hsum : 0 ≤ ∑ j : ZMod q, envelope j :=
    sum_nonneg fun _ _ => envelope_nonneg _
  have hp : (∑ w : ZMod q × ZMod q, envelope w.1 * envelope w.2) =
      (∑ j : ZMod q, envelope j)^2 := by
    rw [Fintype.sum_prod_type,sq,sum_mul]
    simp only [mul_sum]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ = ‖(rectCount X Y u v c:ℂ) * (q:ℂ)^2‖ := by
      rw [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,sq,mul_assoc]
    _ ≤ ∑ w : ZMod q × ZMod q, ‖rectTerm X Y u v c w‖ := by
      rw [rectangle_transform]
      exact norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun w _ => term_bound u v c w hx hy ht hT
    _ = (X:ℝ)*Y*q + T*(q:ℝ)^2*(∑ j : ZMod q, envelope j)^2 := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),←mul_sum,hp]
    _ ≤ (X:ℝ)*Y*q + T*(q:ℝ)^2*(1+2*(q.divisors.card:ℝ)*(H:ℝ))^2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hsum (envelope_sum h) 2) (by positivity)) _
    _ = _ := by ring

end Route.Spec
end
end

-- Source module SpecMobMoment
section

/-! Full two-frequency moment and its affine scaling symmetry. -/

noncomputable section
namespace Route.Spec

open Finset ZMod
open scoped ComplexConjugate

variable {q H : ℕ} [NeZero q] (C : Mobius q H)

def mobK (a b : ZMod q) : ℂ :=
  ∑ x : MobPoint C, phase (a,b) x.val

theorem mob_square (v : ZMod q × ZMod q) :
    mobK C v.1 v.2 ^ 2 = ∑ t : MobPair C, phase v (mobSum C t) := by
  rw [sq, Fintype.sum_prod_type]
  simp only [mobK, sum_mul,mul_sum,mobSum,phase_add,Prod.mk.eta]
  rw [sum_comm]

theorem mob_fourth_product (v : ZMod q × ZMod q) :
    ((‖mobK C v.1 v.2‖ ^ 4 : ℝ) : ℂ) =
      ∑ p : MobPair C × MobPair C, phase v (mobSum C p.1 - mobSum C p.2) := by
  have h (z : ℂ) : ((‖z‖ ^ 4 : ℝ) : ℂ) = z ^ 2 * conj (z ^ 2) := by
    rw [Complex.mul_conj', norm_pow, Complex.ofReal_pow, Complex.ofReal_pow]
    ring
  rw [h,mob_square,map_sum,sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [mul_sum,sub_eq_add_neg,phase_add,phase_neg]

theorem mob_moment :
    (∑ v : ZMod q × ZMod q, ‖mobK C v.1 v.2‖ ^ 4) =
      (mobCollisions C).card * (q:ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_natCast]
  simp only [mob_fourth_product]
  rw [sum_comm]
  simp only [phase_sum]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem mob_moment_bound (hH : H ≠ 0) :
    (∑ v : ZMod q × ZMod q, ‖mobK C v.1 v.2‖ ^ 4) ≤
      2 * (H:ℝ)^2 * (q.divisors.card : ℝ) ^ 2 * (q:ℝ) ^ 4 := by
  rw [mob_moment]
  have he : ((mobCollisions C).card:ℝ) ≤
      2 * (H:ℝ)^2 * ((q.divisors.card : ℝ) ^ 2 * (q:ℝ) ^ 2) := by
    exact_mod_cast mobCollisions_card C hH
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg (q:ℝ))).trans_eq (by ring)

omit [NeZero q] in
def dilate (t : (ZMod q)ˣ) (h : ZMod q) (ht : t.val = 1 + (H:ZMod q) * h)
    (x : MobPoint C) : MobPoint C :=
  ⟨(t.val * x.val.1 + C.a*h,(t⁻¹).val*(x.val.2-C.d*h)), by
    have he : lhs C (t.val*x.val.1+C.a*h) = t.val * lhs C x.val.1 := by
      unfold lhs
      rw [ht]
      ring
    change lhs C (t.val*x.val.1+C.a*h) * ((t⁻¹).val*(x.val.2-C.d*h)) +
      C.d * (t.val*x.val.1+C.a*h) = C.k
    rw [he,mul_mul_mul_comm, Units.mul_inv,one_mul,ht]
    have hh := x.property
    unfold lhs at hh ⊢
    linear_combination hh⟩

omit [NeZero q] in
theorem dilate_injective (t : (ZMod q)ˣ) (h : ZMod q) (ht : t.val = 1 + (H:ZMod q) * h) :
    Function.Injective (dilate C t h ht) := by
  intro x y he
  have ha := congrArg (fun r : MobPoint C => r.val.1) he
  exact mobPoint_ext C (t.isUnit.mul_left_cancel (add_right_cancel ha))

theorem mob_affine (a b : ZMod q) (t : (ZMod q)ˣ) (h : ZMod q) (ht : t.val = 1 + (H:ZMod q) * h) :
    ‖mobK C (scaled a b t).1 (scaled a b t).2‖ = ‖mobK C a b‖ := by
  let r := (C.a*h, - (t⁻¹).val * (C.d*h))
  have he : mobK C (scaled a b t).1 (scaled a b t).2 * phase (a,b) r = mobK C a b := by
    unfold mobK
    rw [sum_mul]
    let e := Equiv.ofBijective (dilate C t h ht)
      (Finite.injective_iff_bijective.mp (dilate_injective C t h ht))
    refine Fintype.sum_equiv e _ _ ?_
    intro x
    change phase (scaled a b t) x.val * phase (a,b) r = phase (a,b) (dilate C t h ht x).val
    simp only [phase,scaled,r,dilate,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simpa only [norm_mul,phase_norm,mul_one] using congrArg norm he

end Route.Spec
end
end
