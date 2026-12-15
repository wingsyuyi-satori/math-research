module

public import SpecMobBudget
public import CoreMoments
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

-- Source module SpecRealSplit
section

/-! The p-part of the pivot for determinant ±p^(2t).
The two complementary powers of p are charged independently. -/

noncomputable section
namespace Route.Spec

open Finset

variable {p i j t L m : ℕ} {a b c d δ : ℤ}

def Divided (p i j : ℕ) (a c d : ℤ) : Prop :=
  ((p^i:ℕ):ℤ) ∣ a ∧ ((p^j:ℕ):ℤ) ∣ d ∧
    ∃ m : ℕ, m ≠ 0 ∧ p.Coprime m ∧ c.natAbs = (p^i*p^j)*m

theorem split_determinant (hp : p.Prime) (hD : 4 ≤ p^t)
    (hδ : |δ| = (p^t:ℤ)^2) (hd : a*d-b*c = δ)
    (hc : (p^t:ℤ) ≤ 8*|c| ∧ |c| ≤ 4*(p^t:ℤ)) :
    ∃ i ∈ range (2*t+1), ∃ j ∈ range (2*t+1), Divided p i j a c d := by
  have hpos : 0 < (p:ℤ)^t := by exact_mod_cast Nat.pow_pos hp.pos
  have hc0 : c.natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    intro he
    rw [he,abs_zero,mul_zero] at hc
    exact hpos.not_ge hc.1
  let r := c.natAbs.factorization p
  have hq : p^r ∣ c.natAbs := Nat.ordProj_dvd _ _
  have hmax : c.natAbs ≤ 4*p^t := by
    have h := hc.2
    rw [←Int.natCast_natAbs] at h
    exact_mod_cast h
  have hr : r ≤ 2*t := by
    apply (pow_le_pow_iff_right₀ hp.one_lt).mp
    rw [two_mul,pow_add]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hq).trans
      (hmax.trans (Nat.mul_le_mul_right _ hD))
  have hδ' : ((p^r:ℕ):ℤ) ∣ δ := by
    rw [←dvd_abs,hδ,←Int.natCast_pow,←Int.natCast_pow,Int.natCast_dvd_natCast,←pow_mul,mul_comm t]
    exact pow_dvd_pow p hr
  have hh : ((p^r:ℕ):ℤ) ∣ a*d := by
    rw [show a*d = δ+b*c by linarith only [hd]]
    exact dvd_add hδ' (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hq) _)
  rw [Int.natCast_dvd,Int.natAbs_mul] at hh
  obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hh
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show u ∣ p^r from ⟨v,he⟩)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show v ∣ p^r from ⟨p^i,he.trans (mul_comm _ _)⟩)
  refine ⟨i,mem_range.mpr (by omega),j,mem_range.mpr (by omega),
    Int.natCast_dvd.mpr hu,Int.natCast_dvd.mpr hv,ordCompl[p] c.natAbs,
    (Nat.ordCompl_pos p hc0).ne',Nat.coprime_ordCompl hp hc0,?_⟩
  rw [←he]
  exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem determinant_unit (hδ : |δ| = (p^t:ℤ)^2) (hm : p.Coprime m) :
    IsUnit (δ:ZMod m) := by
  have hp : IsUnit ((|δ|:ℤ):ZMod m) := by
    rw [hδ,Int.cast_pow,Int.cast_pow,Int.cast_natCast]
    exact (((ZMod.isUnit_iff_coprime _ _).mpr hm).pow t).pow 2
  rcases le_total 0 δ with h | h
  · rwa [abs_of_nonneg h] at hp
  · rw [abs_of_nonpos h,Int.cast_neg] at hp
    simpa only [neg_neg] using hp.neg

theorem code_affine {h : ℕ} {x y : ℤ} (ha : |x-y| ≤ L)
    (hx : (h:ℤ) ∣ x) (hy : (h:ℤ) ∣ y) :
    x = (splitStart L h 0 + y) + (h:ℤ) * splitCode L h (x-y) := by
  have he := splitCode_eq ha (dvd_sub hx hy).zero_modEq_int
  linarith only [he]

theorem code_affine_inj {h : ℕ} {x y z : ℤ} (hx : |x-z| ≤ L) (hy : |y-z| ≤ L)
    (h₁ : (h:ℤ) ∣ x) (h₂ : (h:ℤ) ∣ y) (h₃ : (h:ℤ) ∣ z)
    (he : splitCode L h (x-z) = splitCode L h (y-z)) : x = y := by
  have ht := code_affine hx h₁ h₃
  rw [he] at ht
  exact ht.trans (code_affine hy h₂ h₃).symm

theorem count_affine [NeZero m] {α : Type*} (S : Finset α)
    (a d : α → ℤ) (A D : ℤ) (h k : ℕ)
    (hh : h.Coprime m) (hk : k.Coprime m) (ht : IsUnit (δ:ZMod m))
    (h₁ : (h:ℤ) ∣ A) (h₂ : (k:ℤ) ∣ D)
    (ha : ∀ x ∈ S, |a x - A| ≤ L ∧ (h:ℤ) ∣ a x)
    (hd : ∀ x ∈ S, |d x - D| ≤ L ∧ (k:ℤ) ∣ d x)
    (he : ∀ x ∈ S, (a x:ZMod m) * (d x:ZMod m) = δ)
    (hi : ∀ x ∈ S, ∀ y ∈ S, a x = a y → d x = d y → x = y) :
    (S.card:ℝ) * m ≤ 2*(spanLength L h:ℝ)*spanLength L k + rectError m * m := by
  let X := fun x => splitCode L h (a x-A)
  let Y := fun x => splitCode L k (d x-D)
  let u := ((splitStart L h 0 + A : ℤ) : ZMod m)
  let v := ((splitStart L k 0 + D : ℤ) : ZMod m)
  let s := ZMod.unitOfCoprime h hh
  let t := ZMod.unitOfCoprime k hk
  have hc : S.card ≤ progressCount (spanLength L h) (spanLength L k) u v s t ht.unit := by
    unfold progressCount
    apply card_le_card_of_injOn (fun x => (X x,Y x))
    · intro x hx
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨splitCode_mem (ha x hx).1 h,splitCode_mem (hd x hx).1 k⟩,?_⟩
      have hax : (a x:ZMod m) = u + s.val * (X x:ZMod m) := by
        have ht := congrArg (fun z : ℤ => (z:ZMod m)) (code_affine (ha x hx).1 (ha x hx).2 h₁)
        simpa only [u,s,X,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.coe_unitOfCoprime] using ht
      have hdx : (d x:ZMod m) = v + t.val * (Y x:ZMod m) := by
        have ht := congrArg (fun z : ℤ => (z:ZMod m)) (code_affine (hd x hx).1 (hd x hx).2 h₂)
        simpa only [v,t,Y,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.coe_unitOfCoprime] using ht
      exact (congrArg₂ (· * ·) hax hdx).symm.trans (he x hx)
    · intro x hx y hy hxy
      exact hi x hx y hy
        (code_affine_inj (ha x hx).1 (ha y hy).1 (ha x hx).2 (ha y hy).2 h₁ (Prod.mk.inj hxy).1)
        (code_affine_inj (hd x hx).1 (hd y hy).1 (hd x hx).2 (hd y hy).2 h₂ (Prod.mk.inj hxy).2)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg m)).trans
    (progress_bound _ _ _ _ _ _ _)

end Route.Spec
end
end

-- Source module SpecRealCost
section

/-! Summable costs for two powers of the denominator prime. -/

noncomputable section
namespace Route.Spec

open Finset

variable {D L m h k p : ℕ}

def realSliceConstant : ℝ := 225+rectConstant*4^16

theorem realSliceConstant_nonneg : 0 ≤ realSliceConstant :=
  add_nonneg (by norm_num) (mul_nonneg rectConstant_nonneg (by positivity))

theorem real_error (hL : D^9 ≤ L^10) (hm : m ≠ 0) (hb : m ≤ 4*D) :
    rectError m * D ≤ (1+rectConstant*4^16)*(L:ℝ)^2 := by
  have he : (m:ℝ)^16 ≤ (4*(D:ℝ))^16 := by exact_mod_cast Nat.pow_le_pow_left hb 16
  have ht : ((D:ℝ)^9)^4 ≤ ((L:ℝ)^10)^4 := by exact_mod_cast Nat.pow_le_pow_left hL 4
  have hc := rectConstant_nonneg
  have hu : rectConstant*4^16 ≤ (1+rectConstant*4^16)^20 := by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+rectConstant*4^16)
      (by decide : 1 ≤ 20)
  apply le_of_pow_le_pow_left₀ (n:=20) (by decide) (by positivity)
  calc
    _ = rectError m^20 * (D:ℝ)^20 := mul_pow _ _ _
    _ ≤ (rectConstant * (4*(D:ℝ))^16) * (D:ℝ)^20 :=
      mul_le_mul_of_nonneg_right ((rectError_power hm).trans
        (mul_le_mul_of_nonneg_left he hc)) (by positivity)
    _ = rectConstant*4^16*((D:ℝ)^9)^4 := by ring
    _ ≤ (1+rectConstant*4^16)^20 * ((L:ℝ)^10)^4 :=
      mul_le_mul hu ht (by positivity) (by positivity)
    _ = _ := by ring

theorem span_product (hL : D^9 ≤ L^10) (hh : 0 < h) (hk : 0 < k) (hb : h*k ≤ 4*D) :
    (spanLength L h:ℝ)*spanLength L k*((h:ℝ)*k) ≤
      14*(L:ℝ)^2 * Real.sqrt ((h:ℝ)*k) := by
  have hu : 0 < D := by
    have hpos := Nat.mul_pos hh hk
    omega
  have hv : 0 < L := by
    by_contra! he
    have hz : L = 0 := by omega
    simp [hz,hu.ne'] at hL
  have hl : (D:ℝ) ≤ (L:ℝ)^2 := by
    have he : D^9 ≤ (L^2)^9 := hL.trans (by rw [←pow_mul];exact Nat.pow_le_pow_right hv (by decide))
    exact_mod_cast (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp he
  let z := (h:ℝ)*k
  have hz : 1 ≤ z := by unfold z;exact_mod_cast (show 1 ≤ h*k from Nat.mul_pos hh hk)
  have hq : z ≤ 4*(D:ℝ) := by unfold z;exact_mod_cast hb
  have hr : 1 ≤ Real.sqrt z := Real.one_le_sqrt.mpr hz
  have hr' : Real.sqrt z ≤ 2*L := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [hq,hl]⟩
  have hcost : z ≤ 2*L*Real.sqrt z := by
    calc
      _ = Real.sqrt z * Real.sqrt z := (Real.mul_self_sqrt (by linarith only [hz])).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hr' (Real.sqrt_nonneg _)
  have hs : (h:ℝ)+k ≤ 2*z := by
    have hh' : (h:ℝ) ≤ z := by unfold z;exact_mod_cast Nat.le_mul_of_pos_right h hk
    have hk' : (k:ℝ) ≤ z := by unfold z;exact_mod_cast Nat.le_mul_of_pos_left k hh
    linarith
  have hlz : z ≤ (L:ℝ)*z := le_mul_of_one_le_left (by linarith only [hz])
    (by exact_mod_cast (show 1 ≤ L from hv))
  have h₁ : (spanLength L h:ℝ)*h ≤ 2*(L:ℝ)+h := by exact_mod_cast span_mul L h
  have h₂ : (spanLength L k:ℝ)*k ≤ 2*(L:ℝ)+k := by exact_mod_cast span_mul L k
  calc
    _ = ((spanLength L h:ℝ)*h)*((spanLength L k:ℝ)*k) := by ring
    _ ≤ (2*(L:ℝ)+h)*(2*(L:ℝ)+k) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = 4*(L:ℝ)^2+2*L*((h:ℝ)+k)+z := by unfold z;ring
    _ ≤ 4*(L:ℝ)^2+2*L*(2*z)+L*z :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _) hlz
    _ = 4*(L:ℝ)^2+5*L*z := by ring
    _ ≤ 4*(L:ℝ)^2*Real.sqrt z+5*L*(2*L*Real.sqrt z) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hr)
        (mul_le_mul_of_nonneg_left hcost (by positivity))
    _ = 14*(L:ℝ)^2 * Real.sqrt z := by ring

theorem real_slice_cost {N : ℕ}
    (hL : D^9 ≤ L^10) (hm : m ≠ 0) (hh : 0 < h) (hk : 0 < k)
    (hlo : D ≤ 8*(h*k*m)) (hhi : h*k*m ≤ 4*D)
    (hc : (N:ℝ) * m ≤ 2*(spanLength L h:ℝ)*spanLength L k + rectError m * m) :
    (N:ℝ) * D ≤ realSliceConstant*(L:ℝ)^2*Real.sqrt ((h:ℝ)*k) := by
  have hm' := Nat.pos_of_ne_zero hm
  have hu : m ≤ 4*D := (Nat.le_mul_of_pos_left m (Nat.mul_pos hh hk)).trans hhi
  have hv : h*k ≤ 4*D := (Nat.le_mul_of_pos_right _ hm').trans hhi
  have hl : (D:ℝ) ≤ 8*((h:ℝ)*k*m) := by exact_mod_cast hlo
  have he := real_error hL hm hu
  have hs := span_product hL hh hk hv
  have hr : 1 ≤ Real.sqrt ((h:ℝ)*k) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ h*k from Nat.mul_pos hh hk))
  have hconst := rectConstant_nonneg
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) by exact_mod_cast hm')
  calc
    _ = ((N:ℝ)*m)*D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg D)
    _ = 2*(spanLength L h:ℝ)*spanLength L k*D + rectError m * D * m := by ring
    _ ≤ 2*(spanLength L h:ℝ)*spanLength L k*(8*((h:ℝ)*k*m)) +
        (1+rectConstant*4^16)*(L:ℝ)^2*m :=
      add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
    _ = ((spanLength L h:ℝ)*spanLength L k*((h:ℝ)*k))*(16*m) +
        (1+rectConstant*4^16)*(L:ℝ)^2*m := by ring
    _ ≤ (14*(L:ℝ)^2 * Real.sqrt ((h:ℝ)*k))*(16*m) +
        (1+rectConstant*4^16)*(L:ℝ)^2*m*Real.sqrt ((h:ℝ)*k) :=
      add_le_add (mul_le_mul_of_nonneg_right hs (by positivity))
        (le_mul_of_one_le_right (by positivity) hr)
    _ = _ := by unfold realSliceConstant;ring

def primeWeight (p i : ℕ) := (Real.sqrt ((p:ℝ)^i))⁻¹

theorem weight_nonneg (p i : ℕ) : 0 ≤ primeWeight p i := by
  unfold primeWeight
  positivity

theorem primeWeight_sum (hp : p.Prime) (N : ℕ) :
    ∑ i ∈ range N, primeWeight p i ≤ 4 := by
  have hroot : (4:ℝ)/3 ≤ Real.sqrt (p:ℝ) := by
    have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    apply Real.le_sqrt (by norm_num) (Nat.cast_nonneg p) |>.mpr
    linarith only [ht]
  have hstep (i : ℕ) : 4*primeWeight p (i+1) ≤ 3*primeWeight p i := by
    have hh : (0:ℝ) < p := by exact_mod_cast hp.pos
    unfold primeWeight
    rw [pow_succ,Real.sqrt_mul (by positivity),mul_inv_rev,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [hroot]
  have ht (n : ℕ) : (∑ i ∈ range n, primeWeight p i) + 4*primeWeight p n ≤ 4 := by
    induction n with
    | zero => simp [primeWeight]
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih,hstep n]
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (weight_nonneg p N))).trans (ht N)

end Route.Spec
end
end

-- Source module SpecRealBox
section

/-! A uniform short-box estimate for all denominator powers.
Only the first-coordinate width on each individual pivot is required.
The determinant may be either sign, with the same sign throughout the set. -/

noncomputable section
namespace Route.Spec

open Finset

variable {α : Type*} {p i j t L D h : ℕ} {δ : ℤ}

theorem pivot_count (T : Finset ℤ) (hu : ∀ c ∈ T, |c| ≤ 4*(D:ℤ))
    (hv : ∀ c ∈ T, c ≠ 0) (hd : ∀ c ∈ T, h ∣ c.natAbs) :
    T.card * h ≤ 12 * D := by
  rcases T.eq_empty_or_nonempty with hT | ⟨c,hc⟩
  · simp [hT]
  have hb (x : ℤ) (hx : x ∈ T) : |x| ≤ ((4*D:ℕ):ℤ) := by
    push_cast
    exact hu x hx
  have hh : h ≤ 4*D := by
    have he := hb c hc
    rw [← Int.natCast_natAbs] at he
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (hv c hc)) (hd c hc)).trans (by exact_mod_cast he)
  have ht : T.card ≤ (Icc 1 (spanLength (4*D) h)).card := by
    apply card_le_card_of_injOn (splitCode (4*D) h)
    · intro x hx
      exact splitCode_mem (hb x hx) h
    · intro x hx y hy he
      exact splitCode_inj (hb x hx) (hb y hy)
        (Int.modEq_iff_dvd.mpr (dvd_sub (Int.natCast_dvd.mpr (hd y hy))
          (Int.natCast_dvd.mpr (hd x hx)))) he
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  exact (Nat.mul_le_mul_right _ ht).trans ((span_mul _ _).trans (by omega))

theorem count_split_slice (S : Finset α) (a b c d : α → ℤ)
    (hp : p.Prime) (hL : (p^t)^9 ≤ L^10) (hδ : |δ| = (p^t:ℤ)^2)
    (hd : ∀ x ∈ S, a x*d x-b x*c x = δ)
    (hc : ∀ x ∈ S, (p^t:ℤ) ≤ 8*|c x| ∧ |c x| ≤ 4*(p^t:ℤ))
    (ha : ∀ x ∈ S, ∀ y ∈ S, c x = c y → |a x-a y| ≤ (L:ℤ))
    (he : ∀ x ∈ S, ∀ y ∈ S, |d x-d y| ≤ (L:ℤ))
    (hi : ∀ x ∈ S, ∀ y ∈ S, a x = a y → c x = c y → d x = d y → x = y)
    (hv : ∀ x ∈ S, Divided p i j (a x) (c x) (d x))
    (hf : ∀ x ∈ S, ∀ y ∈ S, c x = c y) :
    (S.card:ℝ)*(p^t:ℝ) ≤ realSliceConstant*(L:ℝ)^2*Real.sqrt ((p:ℝ)^i*p^j) := by
  rcases S.eq_empty_or_nonempty with hS | ⟨v,hv'⟩
  · have hpos := realSliceConstant_nonneg
    rw [hS,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨ha',hd',m,hm,hpm,hco⟩ := hv v hv'
  let : NeZero m := ⟨hm⟩
  have hlo : p^t ≤ 8*(p^i*p^j*m) := by
    rw [←hco]
    have ht := (hc v hv').1
    rw [←Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have hhi : p^i*p^j*m ≤ 4*p^t := by
    rw [←hco]
    have ht := (hc v hv').2
    rw [←Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have hz : (c v:ZMod m) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,hco]
    exact dvd_mul_left _ _
  have hg (x : α) (hx : x ∈ S) : (a x:ZMod m)*(d x:ZMod m) = δ := by
    have hh := congrArg (fun z : ℤ => (z:ZMod m)) (hd x hx)
    rw [hf x hx v hv'] at hh
    push_cast at hh
    simpa only [hz,mul_zero,sub_zero] using hh
  have hrect := count_affine S a d (a v) (d v) (p^i) (p^j)
    (hpm.pow_left i) (hpm.pow_left j) (determinant_unit hδ hpm) ha' hd'
    (fun x hx => ⟨ha x hx v hv' (hf x hx v hv'),(hv x hx).1⟩)
    (fun x hx => ⟨he x hx v hv',(hv x hx).2.1⟩) hg
    (fun x hx y hy h₁ h₂ => hi x hx y hy h₁ (hf x hx y hy) h₂)
  simpa only [Nat.cast_pow] using real_slice_cost hL hm
    (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) hlo hhi hrect

theorem split_budget {N M : ℕ} (hp : p.Prime)
    (hu : M*(p^i*p^j) ≤ 12*p^t)
    (hv : (N:ℝ)*(p:ℝ)^t ≤ M*(realSliceConstant*(L:ℝ)^2*Real.sqrt ((p:ℝ)^i*p^j))) :
    (N:ℝ) ≤ 12*realSliceConstant*(L:ℝ)^2*primeWeight p i*primeWeight p j := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hu' : (M:ℝ)*((p:ℝ)^i*p^j) ≤ 12*(p:ℝ)^t := by exact_mod_cast hu
  have hn := realSliceConstant_nonneg
  have hw : (N:ℝ)*Real.sqrt ((p:ℝ)^i*p^j) ≤ 12*realSliceConstant*(L:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)^t)
    calc
      _ = (N:ℝ)*p^t*Real.sqrt ((p:ℝ)^i*p^j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _)
      _ = (M:ℝ)*((p:ℝ)^i*p^j)*(realSliceConstant*(L:ℝ)^2) := by
        rw [mul_assoc (M:ℝ),mul_assoc,Real.mul_self_sqrt (by positivity)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ realSliceConstant*(L:ℝ)^2)
      _ = _ := by ring
  rw [Real.sqrt_mul (by positivity),←mul_assoc] at hw
  unfold primeWeight
  rw [←div_eq_mul_inv,←div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  exact (mul_right_comm _ _ _).le.trans hw

theorem count_split (S : Finset α) (a b c d : α → ℤ)
    (hp : p.Prime) (hL : (p^t)^9 ≤ L^10) (hδ : |δ| = (p^t:ℤ)^2)
    (hd : ∀ x ∈ S, a x*d x-b x*c x = δ)
    (hc : ∀ x ∈ S, (p^t:ℤ) ≤ 8*|c x| ∧ |c x| ≤ 4*(p^t:ℤ))
    (ha : ∀ x ∈ S, ∀ y ∈ S, c x = c y → |a x-a y| ≤ (L:ℤ))
    (he : ∀ x ∈ S, ∀ y ∈ S, |d x-d y| ≤ (L:ℤ))
    (hi : ∀ x ∈ S, ∀ y ∈ S, a x = a y → c x = c y → d x = d y → x = y)
    (hv : ∀ x ∈ S, Divided p i j (a x) (c x) (d x)) :
    (S.card:ℝ) ≤ 12*realSliceConstant*(L:ℝ)^2*primeWeight p i*primeWeight p j := by
  have hu : (S.image c).card*(p^i*p^j) ≤ 12*p^t := by
    refine pivot_count _ ?_ ?_ ?_
    · intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      rw [Int.natCast_pow]
      exact (hc x hx).2
    · intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      intro hz
      have ht := (hc x hx).1
      rw [hz,abs_zero,mul_zero] at ht
      exact (show (0:ℤ) < p^t by exact_mod_cast Nat.pow_pos hp.pos).not_ge ht
    · intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      obtain ⟨m,_,_,hm⟩ := (hv x hx).2.2
      exact ⟨m,hm⟩
  refine split_budget hp hu ?_
  rw [card_eq_sum_card_image c S,Nat.cast_sum,sum_mul,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro r _
  refine count_split_slice _ a b c d hp hL hδ
    (fun x hx => hd x (mem_filter.mp hx).1)
    (fun x hx => hc x (mem_filter.mp hx).1)
    (fun x hx y hy => ha x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun x hx y hy => he x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun x hx => hv x (mem_filter.mp hx).1)
    (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

def realBoxConstant : ℝ := 192*realSliceConstant

theorem realBoxConstant_nonneg : 0 ≤ realBoxConstant :=
  mul_nonneg (by norm_num) realSliceConstant_nonneg

theorem real_box (S : Finset α) (a b c d : α → ℤ) {p t L : ℕ} {δ : ℤ}
    (hp : p.Prime) (hD : 4 ≤ p^t) (hL : (p^t)^9 ≤ L^10) (hδ : |δ| = (p^t:ℤ)^2)
    (hd : ∀ x ∈ S, a x*d x-b x*c x = δ)
    (hc : ∀ x ∈ S, (p^t:ℤ) ≤ 8*|c x| ∧ |c x| ≤ 4*(p^t:ℤ))
    (ha : ∀ x ∈ S, ∀ y ∈ S, c x = c y → |a x-a y| ≤ (L:ℤ))
    (he : ∀ x ∈ S, ∀ y ∈ S, |d x-d y| ≤ (L:ℤ))
    (hi : ∀ x ∈ S, ∀ y ∈ S, a x = a y → c x = c y → d x = d y → x = y) :
    (S.card:ℝ) ≤ realBoxConstant * (L:ℝ)^2 := by
  classical
  let I := range (2*t+1)
  let F := fun i j => S.filter (fun x => Divided p i j (a x) (c x) (d x))
  have hsub : S ⊆ I.biUnion fun i => I.biUnion (F i) := by
    intro x hx
    obtain ⟨i,hi,j,hj,hh⟩ := split_determinant hp hD hδ (hd x hx) (hc x hx)
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,hh⟩⟩⟩
  have hcar : S.card ≤ ∑ i ∈ I, ∑ j ∈ I, (F i j).card :=
    (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum (fun _ _ => card_biUnion_le)))
  have hn := realSliceConstant_nonneg
  have hw := primeWeight_sum hp (2*t+1)
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((F i j).card:ℝ) := by exact_mod_cast hcar
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, 12*realSliceConstant*(L:ℝ)^2*primeWeight p i*primeWeight p j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact count_split (F i j) a b c d hp hL hδ
        (fun x hx => hd x (mem_filter.mp hx).1)
        (fun x hx => hc x (mem_filter.mp hx).1)
        (fun x hx y hy => ha x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        (fun x hx y hy => he x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        (fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        (fun _ hx => (mem_filter.mp hx).2)
    _ = 12*realSliceConstant*(L:ℝ)^2*(∑ i ∈ I, primeWeight p i)^2 := by
      simp only [←mul_sum,←sum_mul]
      ring
    _ ≤ 12*realSliceConstant*(L:ℝ)^2*4^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => weight_nonneg _ _) hw 2)
        (by positivity)
    _ = _ := by unfold realBoxConstant;ring

end Route.Spec
end
end

-- Source module AngleEnergy
section

/-!
# The real-place second moment in the only range needed by the iteration

The proof uses the integer box count, bounded angular bins and the
elementary size of a prime-power layer. No high-frequency estimate
on the circle is assumed.
-/

noncomputable section
namespace Route.Angular

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Return Core Finset Collision Spec

variable {G : Subgroup Mat} {h : Mat} {n p t K : ℕ}

theorem verified_count : BoxCount realBoxConstant := by
  intro S a b c d p t L δ
  exact real_box S a b c d

def slice (G : Subgroup Mat) (p t n i : ℕ) (h : Mat) :=
  (layer G p t).filter fun u => Arch.location n (h*u) = i

theorem slice_size (hp : p.Prime) (ht : 20*n ≤ t) (hd : 4 ≤ p^t)
    (i : ℕ) (hh : h ∈ band G n) :
    (2:ℝ)^(2*n)*(slice G p t n i h).card ≤ factor realBoxConstant * (p:ℝ)^(2*t) := by
  let S := slice G p t n i h
  let V := S.image Inv.inv
  have data : ∀ u ∈ V, (Clears (p^t) u ∧ Box u) ∧ bucket n (u*h⁻¹) = i := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨ha,he⟩ := mem_filter.mp hu
    obtain ⟨_,hc,hb⟩ := mem_layer.mp ha
    rw [Arch.location,mul_inv_rev] at he
    exact ⟨⟨clears_inv (clears_self hc),inv_box hb⟩,he⟩
  have hs := angular_bound verified_count realBoxConstant_nonneg hp ht hd
    (mem_band.mp hh).2.2.inv V (fun _ hv => (data _ hv).1)
    (fun _ hu _ hv => (data _ hu).2.trans (data _ hv).2.symm)
  have he : V.card = S.card := card_image_of_injective _ inv_injective
  rw [he,←pow_mul,mul_comm t 2] at hs
  exact hs

theorem part_size (G : Subgroup Mat) (hp : p.Prime) (ht : 20*n ≤ t) (hd : 4 ≤ p^t)
    (i : ℕ) :
    (2:ℝ)^(2*n)*(part (mix (band G n) (layer G p t)) (Arch.location n) i).card ≤
      (band G n).card*(factor realBoxConstant*(p:ℝ)^(2*t)) := by
  let F := fun h => (slice G p t n i h).image fun u => h*u
  have hc : (part (mix (band G n) (layer G p t)) (Arch.location n) i).card ≤
      ∑ h ∈ band G n, (slice G p t n i h).card := by
    refine le_trans (card_le_card (t := (band G n).biUnion F) ?_)
      (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))
    intro z hz
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    obtain ⟨h,hh,u,hu,rfl⟩ := mem_mix.mp ha
    exact mem_biUnion.mpr ⟨h,hh,mem_image_of_mem _ (mem_filter.mpr ⟨hu,he⟩)⟩
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hc)
    (by positivity : (0:ℝ) ≤ 2^(2*n))
  rw [Nat.cast_sum,mul_sum] at hh
  refine hh.trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum
    (fun h hh => slice_size hp ht hd i (show h ∈ band G n from hh))

def energyConstant := factor realBoxConstant*(((compact 32).card:ℝ)*2)

theorem angular_energy (G : Subgroup Mat) (hp : p.Prime) (ht : 20*n ≤ t) (hd : 4 ≤ p^t) :
    (2:ℝ)^(2*n)*energy (mix (band G n) (layer G p t)) (Arch.location n) ≤
      energyConstant*((p:ℝ)^(2*t))^2*((band G n).card:ℝ)^2 := by
  let S := mix (band G n) (layer G p t)
  have hc : S.card ≤ (band G n).card*((compact 32).card*(2*p^(2*t))) := by
    have h : S.card ≤ (band G n ×ˢ layer G p t).card := card_image_le
    rw [card_product] at h
    exact h.trans (Nat.mul_le_mul_left _ (card_layer G hp _))
  have hc' : (S.card:ℝ) ≤ (band G n).card*((compact 32).card*(2*(p:ℝ)^(2*t))) := by
    exact_mod_cast hc
  have h₀ := factor_nonneg realBoxConstant_nonneg
  rw [←energy_eq,mul_sum]
  calc
    _ ≤ ∑ _ ∈ S, ((band G n).card:ℝ)*(factor realBoxConstant*(p:ℝ)^(2*t)) :=
      sum_le_sum fun x _ => part_size G hp ht hd (Arch.location n x)
    _ = (S.card:ℝ)*((band G n).card*(factor realBoxConstant*(p:ℝ)^(2*t))) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq (by unfold energyConstant;ring)

theorem far_moment (G : Subgroup Mat) (hp : p.Prime) (hk : 20 ≤ K)
    (hc : energyConstant ≤ (2:ℝ)^K) : FarMoment G p K := by
  intro n hn t ht
  have ht' := (Nat.mul_le_mul_right n hk).trans ht
  have hd : 4 ≤ p^t :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ t)).trans
      (Nat.pow_le_pow_left hp.two_le _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(2*n) by positivity)
  refine (angular_energy G hp ht' hd).trans ?_
  rw [realRate,Arch.density]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg ((p:ℝ)^(2*t))))
    (sq_nonneg ((band G n).card:ℝ))
  exact h.trans_eq (by field_simp)

end Route.Angular
end
end
