module

public import IVBase.Support
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Pi

@[expose] public section

-- Source module Place
section

/-!
# The finite-place distance of a rational unimodular matrix

All scales below are measured on the even vertices. The distance from
the root in the usual tree is twice the exponent of the denominator.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator

variable {p n D : ℕ} {x y z : SL ℚ}

/-- The exponent of the common denominator at the prime p. -/
def e (p : ℕ) (x : SL ℚ) : ℕ := (denominator x).factorization p

theorem den_eq (hx : ExactDen D x) : denominator x = D :=
  Nat.dvd_antisymm (((exact_den x).2 _).mp (clears_self hx))
    ((hx.2 _).mp (clears_self (exact_den x)))

theorem den_inv (x : SL ℚ) : denominator x⁻¹ = denominator x := by
  apply Nat.dvd_antisymm
  · exact ((exact_den _).2 _).mp (clears_inv (clears_self (exact_den x)))
  · apply ((exact_den _).2 _).mp
    simpa using clears_inv (clears_self (exact_den x⁻¹))

theorem e_eq (hp : p.Prime) (hx : ExactDen D x) : e p x = padicValNat p D := by
  rw [e,den_eq hx,Nat.factorization_def _ hp]

@[simp] theorem e_inv (p : ℕ) (x : SL ℚ) : e p x⁻¹ = e p x := by
  rw [e,den_inv,e]

@[simp] theorem e_one (p : ℕ) : e p 1 = 0 := by
  rw [e,den_eq exact_one]
  simp

theorem e_shell (hp : p.Prime) (hx : ExactDen (p^n) x) : e p x = n := by
  rw [e,den_eq hx,Nat.factorization_pow,hp.factorization]
  simp

theorem den_mul_dvd (x y : SL ℚ) :
    denominator (x*y) ∣ denominator x * denominator y :=
  ((exact_den _).2 _).mp (clears_mul (clears_self (exact_den x)) (clears_self (exact_den y)))

theorem e_mul_le (p : ℕ) (x y : SL ℚ) : e p (x*y) ≤ e p x + e p y := by
  have h := Nat.factorization_le_iff_dvd (exact_den (x*y)).1.ne'
    (mul_ne_zero (exact_den x).1.ne' (exact_den y).1.ne') |>.mpr (den_mul_dvd x y)
  rw [Nat.factorization_mul (exact_den x).1.ne' (exact_den y).1.ne'] at h
  exact h p

theorem e_swap (p : ℕ) (x y : SL ℚ) : e p (x*y⁻¹) = e p (y*x⁻¹) := by
  rw [← e_inv p (x*y⁻¹),mul_inv_rev,inv_inv]

theorem e_triangle (p : ℕ) (x y z : SL ℚ) :
    e p (x*z⁻¹) ≤ e p (x*y⁻¹) + e p (y*z⁻¹) := by
  simpa only [mul_assoc,inv_mul_cancel_left] using e_mul_le p (x*y⁻¹) (y*z⁻¹)

theorem e_lower (p : ℕ) (x y : SL ℚ) : e p x ≤ e p (x*y⁻¹) + e p y := by
  simpa using e_mul_le p (x*y⁻¹) y

/-- Length of the common initial path of the two inverse vertices. -/
def meet (p : ℕ) (x y : SL ℚ) : ℕ := e p x + e p y - e p (x*y⁻¹)

theorem meet_add (p : ℕ) (x y : SL ℚ) :
    meet p x y + e p (x*y⁻¹) = e p x + e p y := by
  exact Nat.sub_add_cancel (by simpa using e_mul_le p x y⁻¹)

theorem meet_comm (p : ℕ) (x y : SL ℚ) : meet p x y = meet p y x := by
  rw [meet,meet,add_comm (e p x),e_swap p x y]

theorem meet_le (p : ℕ) (x y : SL ℚ) : meet p x y ≤ 2*e p x := by
  have h := e_lower p y x
  rw [e_swap p y x] at h
  have := meet_add p x y
  omega

@[simp] theorem meet_self (p : ℕ) (x : SL ℚ) : meet p x x = 2*e p x := by
  simp [meet,two_mul]

/-- Integral rows after clearing the exact common denominator. -/
def row (x : SL ℚ) (i j : Fin 2) : ℤ :=
  (clears_self (exact_den x) i j).choose

theorem row_eq (x : SL ℚ) (i j : Fin 2) :
    (row x i j : ℚ) = (denominator x : ℚ)*x.val i j :=
  (clears_self (exact_den x) i j).choose_spec.symm

theorem row_det (x : SL ℚ) :
    row x 0 0 * row x 1 1 - row x 0 1 * row x 1 0 = (denominator x : ℤ)^2 := by
  have hd := x.property
  rw [Matrix.det_fin_two] at hd
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,row_eq]
  linear_combination (denominator x : ℚ)^2 * hd

theorem primitive (hp : p.Prime) (x : SL ℚ) :
    ∃ i j, ¬ (p:ℤ) ∣ row x i j := by
  by_contra! h
  have ha : (p:ℤ) ∣ (denominator x:ℤ)^2 := by
    rw [← row_det x]
    exact dvd_sub (dvd_mul_of_dvd_left (h _ _) _) (dvd_mul_of_dvd_left (h _ _) _)
  have hd : p ∣ denominator x := hp.dvd_of_dvd_pow (show p ∣ denominator x ^ 2 by
    exact_mod_cast ha)
  obtain ⟨d,hd⟩ := hd
  have hc : Clears d x := by
    intro i j
    obtain ⟨a,ha⟩ := h i j
    refine ⟨a,?_⟩
    apply mul_left_cancel₀ (show (p:ℚ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [← mul_assoc,← Nat.cast_mul,← hd,← row_eq,ha,Int.cast_mul,Int.cast_natCast]
  have hx := (exact_den x).1
  have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ hd.symm) hx)
    (((exact_den x).2 _).mp hc)
  rw [hd] at hle hx
  have h2 := Nat.mul_le_mul_right d hp.two_le
  omega

end Route.Place
end
end

-- Source module PlaceMeet
section

/-!
# Common paths from integral minors

The exact common path length is the largest p-power exponent dividing
every cross minor. The determinant identity on three integral rows gives
the tree inequality without constructing a simplicial tree.
-/

noncomputable section

namespace Route.Place

open Claim.IV LU.Arithmetic.Greenberg.Denominator Matrix.SpecialLinearGroup

variable {p k n : ℕ} {x y z : SL ℚ}

theorem cancel_pow (hp : p.Prime) {a b : ℤ} (ha : ¬ (p:ℤ) ∣ a)
    (h : (p:ℤ)^k ∣ a*b) : (p:ℤ)^k ∣ b := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] at h
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at ha
  exact ((hp.coprime_iff_not_dvd.mpr ha).pow_left k).dvd_of_dvd_mul_left h

def wedge (r s : Fin 2 → ℤ) := r 0 * s 1 - r 1 * s 0

theorem wedge_rev (r s : Fin 2 → ℤ) : wedge r s = -wedge s r := by
  unfold wedge
  ring

theorem wedge_chain (hp : p.Prime) {r s t : Fin 2 → ℤ} {j : Fin 2}
    (ht : ¬ (p:ℤ) ∣ t j) (h₁ : (p:ℤ)^k ∣ wedge r t)
    (h₂ : (p:ℤ)^k ∣ wedge t s) : (p:ℤ)^k ∣ wedge r s := by
  apply cancel_pow hp ht
  rw [show t j * wedge r s = s j * wedge r t + r j * wedge t s by
    fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,wedge] <;> ring]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

theorem cross_rows {d : ℕ}
    (hd : denominator x * denominator y = denominator (x*y⁻¹) * d)
    (i : Fin 2) :
    wedge (row x i) (row y 1) = d * row (x*y⁻¹) i 0 ∧
    wedge (row x i) (row y 0) = -(d * row (x*y⁻¹) i 1) := by
  have hdq : (denominator x:ℚ) * denominator y = denominator (x*y⁻¹) * (d:ℚ) := by
    exact_mod_cast hd
  constructor
  · apply Int.cast_injective (α:=ℚ)
    simp only [wedge,Int.cast_sub,Int.cast_mul,Int.cast_natCast,row_eq]
    rw [← mul_assoc (d:ℚ),mul_comm (d:ℚ),← hdq,
      coe_mul,coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    simp
    ring
  · apply Int.cast_injective (α:=ℚ)
    simp only [wedge,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast,row_eq]
    rw [← mul_assoc (d:ℚ),mul_comm (d:ℚ),← hdq,
      coe_mul,coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    simp
    ring

theorem meet_iff (hp : p.Prime) :
    k ≤ meet p x y ↔ ∀ i j, (p:ℤ)^k ∣ wedge (row x i) (row y j) := by
  obtain ⟨d,hd⟩ := den_mul_dvd x y⁻¹
  rw [den_inv] at hd
  have hd0 : d ≠ 0 := by
    intro h
    rw [h,mul_zero] at hd
    exact (mul_ne_zero (exact_den x).1.ne' (exact_den y).1.ne') hd
  have hm : e p x + e p y = e p (x*y⁻¹) + d.factorization p := by
    have h := congrArg (fun a : ℕ => a.factorization p) hd
    simpa only [Nat.factorization_mul (exact_den x).1.ne' (exact_den y).1.ne',
      Nat.factorization_mul (exact_den (x*y⁻¹)).1.ne' hd0,Finsupp.add_apply,e] using h
  have he : meet p x y = d.factorization p := by
    unfold meet
    omega
  rw [he,← hp.pow_dvd_iff_le_factorization hd0]
  constructor
  · intro h i j
    have hpz : (p:ℤ)^k ∣ (d:ℤ) := by exact_mod_cast h
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [(cross_rows hd i).2]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left hpz _)
    · rw [(cross_rows hd i).1]
      exact dvd_mul_of_dvd_left hpz _
  · intro h
    obtain ⟨i,j,hij⟩ := primitive hp (x*y⁻¹)
    have hpz : (p:ℤ)^k ∣ (d:ℤ) := by
      apply cancel_pow hp hij
      rw [mul_comm]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [← (cross_rows hd i).1]
        exact h i _
      · rw [← dvd_neg,← (cross_rows hd i).2]
        exact h i _
    exact_mod_cast hpz

theorem meet_trans (hp : p.Prime) (h₁ : k ≤ meet p x y) (h₂ : k ≤ meet p y z) :
    k ≤ meet p x z := by
  obtain ⟨i,j,hij⟩ := primitive hp y
  exact (meet_iff hp).mpr fun a b => wedge_chain hp hij
    ((meet_iff hp).mp h₁ a i) ((meet_iff hp).mp h₂ i b)

theorem meet_min (hp : p.Prime) (x y z : SL ℚ) :
    min (meet p x y) (meet p y z) ≤ meet p x z :=
  meet_trans hp (min_le_left _ _) (min_le_right _ _)

theorem four_point (hp : p.Prime) (x y z w : SL ℚ) :
    e p (x*z⁻¹) + e p (y*w⁻¹) ≤
    max (e p (x*y⁻¹) + e p (z*w⁻¹)) (e p (x*w⁻¹) + e p (y*z⁻¹)) := by
  have h := meet_min hp (x*w⁻¹) (y*w⁻¹) (z*w⁻¹)
  have h₁ := meet_add p (x*w⁻¹) (y*w⁻¹)
  have h₂ := meet_add p (y*w⁻¹) (z*w⁻¹)
  have h₃ := meet_add p (x*w⁻¹) (z*w⁻¹)
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at h₁ h₂ h₃
  omega

end Route.Place
end
end

-- Source module PlaceSlope
section

/-!
# Two charts for the primitive rows at a finite place

The first nonzero coordinate modulo p fixes the chart. The common
image of the rows is a line modulo the full power p^(2e).
-/

noncomputable section

namespace Route.Place

open Claim.IV

variable {p k n : ℕ} {x y : SL ℚ}

theorem lin_residue (hp : p.Prime) {a : ℤ} (ha : ¬ (p:ℤ) ∣ a) (b : ℤ) (k : ℕ) :
    ∃ t : ℕ, t < p^k ∧ (p:ℤ)^k ∣ a*t - b := by
  let m := (p:ℤ)^k
  have hm : 0 < m := pow_pos (Int.natCast_pos.mpr hp.pos) _
  have hc : p.Coprime a.natAbs := hp.coprime_iff_not_dvd.mpr (by
    rwa [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs])
  have h := Int.gcd_eq_gcd_ab a m
  rw [Int.gcd_def,show m.natAbs = p^k by simp [m],(hc.symm.pow_right k).gcd_eq_one,
    Nat.cast_one] at h
  let w := a.gcdA m * b
  refine ⟨(w % m).toNat,?_,?_⟩
  · have hh := Int.emod_lt_of_pos w hm
    have he : m = ((p^k:ℕ):ℤ) := by simp [m]
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg w hm.ne')]
    refine ⟨-(a.gcdB m*b + a*(w / m)),?_⟩
    change a * (w % m) - b = m * _
    rw [Int.emod_def]
    unfold w
    linear_combination -b*h

/-- The two representatives are (1,t) and (t,1). -/
def model (b : Bool) (t : ℕ) : Fin 2 → ℤ :=
  if b then ![(t:ℤ),1] else ![1,(t:ℤ)]

theorem model_primitive (hp : p.Prime) (b : Bool) (t : ℕ) :
    ∃ i, ¬ (p:ℤ) ∣ model b t i := by
  have hh : ¬ (p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  cases b
  · exact ⟨0,by simpa [model] using hh⟩
  · exact ⟨1,by simpa [model] using hh⟩

def Chart (p : ℕ) (x : SL ℚ) (c : Bool × ℕ) : Prop :=
  c.2 < p^(2*e p x) ∧ (c.1 = true → 0 < e p x ∧ p ∣ c.2) ∧
  ∀ i, (p:ℤ)^(2*e p x) ∣ wedge (row x i) (model c.1 c.2)

theorem chart_exists (hp : p.Prime) (x : SL ℚ) : ∃ c, Chart p x c := by
  have hs := (meet_iff (x:=x) (y:=x) hp).mp (meet_self p x).ge
  by_cases hz : e p x = 0
  · refine ⟨(false,0),?_⟩
    simp [Chart,hz]
  by_cases hf : ∃ i, ¬(p:ℤ) ∣ row x i 0
  · obtain ⟨i,hi⟩ := hf
    obtain ⟨t,ht,h⟩ := lin_residue hp hi (row x i 1) (2*e p x)
    refine ⟨(false,t),ht,by simp,fun j => wedge_chain hp hi (hs j i) ?_⟩
    simpa [wedge,model] using h
  push Not at hf
  obtain ⟨i,j,hij⟩ := primitive hp x
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact (hij (hf i)).elim
  obtain ⟨t,ht,h⟩ := lin_residue hp hij (row x i 0) (2*e p x)
  refine ⟨(true,t),ht,fun _ => ⟨Nat.pos_of_ne_zero hz,?_⟩,
    fun j => wedge_chain hp hij (hs j i) ?_⟩
  · have hh : (p:ℤ) ∣ row x i 1*t - row x i 0 :=
      (dvd_pow_self _ (show 2*e p x ≠ 0 by omega)).trans h
    have hd : (p:ℤ) ∣ row x i 1*t := by simpa using dvd_add hh (hf i)
    have hf' : (p:ℤ) ∣ (t:ℤ) := by
      simpa using cancel_pow hp (k:=1) hij (b:=(t:ℤ)) (by simpa using hd)
    exact_mod_cast hf'
  · rw [← dvd_neg]
    simpa [model,wedge] using h

def chart (p : ℕ) (x : SL ℚ) : Bool × ℕ :=
  if hp : p.Prime then (chart_exists hp x).choose else (false,0)

theorem chart_spec (hp : p.Prime) (x : SL ℚ) : Chart p x (chart p x) := by
  rw [chart,dite_eq_left hp]
  exact (chart_exists hp x).choose_spec

def line (p : ℕ) (x : SL ℚ) := model (chart p x).1 (chart p x).2

theorem row_line (hp : p.Prime) (h : k ≤ 2*e p x) (i : Fin 2) :
    (p:ℤ)^k ∣ wedge (row x i) (line p x) :=
  (pow_dvd_pow _ h).trans ((chart_spec hp x).2.2 i)

theorem line_row (hp : p.Prime) (h : k ≤ 2*e p x) (i : Fin 2) :
    (p:ℤ)^k ∣ wedge (line p x) (row x i) := by
  rw [wedge_rev,dvd_neg]
  exact row_line hp h i

theorem line_iff (hp : p.Prime) (hx : k ≤ 2*e p x) (hy : k ≤ 2*e p y) :
    k ≤ meet p x y ↔ (p:ℤ)^k ∣ wedge (line p x) (line p y) := by
  constructor
  · intro h
    obtain ⟨i,a,ha⟩ := primitive hp x
    obtain ⟨j,b,hb⟩ := primitive hp y
    exact wedge_chain hp ha (line_row hp hx i)
      (wedge_chain hp hb ((meet_iff hp).mp h i j) (row_line hp hy j))
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, ¬ (p:ℤ) ∣ line p x i := model_primitive hp _ _
    obtain ⟨j,hj⟩ : ∃ j, ¬ (p:ℤ) ∣ line p y j := model_primitive hp _ _
    exact (meet_iff hp).mpr fun a b => wedge_chain hp hi (row_line hp hx a)
      (wedge_chain hp hj h (line_row hp hy b))

theorem chart_modEq (hp : p.Prime) (h : k ≤ meet p x y)
    (he : (chart p x).1 = (chart p y).1) :
    (chart p x).2 ≡ (chart p y).2 [MOD p^k] := by
  have hy := meet_le p y x
  rw [meet_comm] at hy
  have hh := (line_iff hp (h.trans (meet_le p x y)) (h.trans hy)).mp h
  unfold line at hh
  rw [he] at hh
  rw [Nat.modEq_iff_dvd,Int.natCast_pow]
  cases hb : (chart p y).1
  · simpa [hb,model,wedge] using hh
  · rw [← dvd_neg]
    simpa [hb,model,wedge] using hh

theorem chart_eq_of_pos (hp : p.Prime) (h : 0 < meet p x y) :
    (chart p x).1 = (chart p y).1 := by
  have hh : ∀ a b : SL ℚ, 0 < meet p a b →
      (chart p a).1 = false → (chart p b).1 = true → False := by
    intro a b hab ha hb
    have hb' := meet_le p b a
    rw [meet_comm] at hb'
    have hw := (line_iff hp (hab.trans_le (meet_le p a b)) (hab.trans_le hb')).mp hab
    have hd : (p:ℤ) ∣ 1 - (chart p a).2 * ((chart p b).2:ℤ) := by
      simpa [line,ha,hb,model,wedge] using hw
    have he : (p:ℤ) ∣ ((chart p b).2:ℤ) := by exact_mod_cast ((chart_spec hp b).2.1 hb).2
    have hf : (p:ℤ) ∣ 1 := by simpa using dvd_add hd (dvd_mul_of_dvd_right he ((chart p a).2:ℤ))
    exact hp.not_dvd_one (by exact_mod_cast hf)
  cases ha : (chart p x).1 <;> cases hb : (chart p y).1
  · rfl
  · exact (hh x y h ha hb).elim
  · exact (hh y x (by rwa [meet_comm]) hb ha).elim
  · rfl

end Route.Place
end
end

-- Source module PlaceMidpoint
section

/-!
# The midpoint multiplicity bound

A location records an inverse vertex as a natural number. Two products
with the same quotient and equal half-distance n on both sides have
a common initial path of length at least the denominator exponent of
that quotient. Only the remaining digits of a chart can vary.
-/

noncomputable section

namespace Route.Place

open Claim.IV Finset

variable {p k n : ℕ} {x y : SL ℚ}

def location (p : ℕ) (x : SL ℚ) : ℕ :=
  Encodable.encode (e p x, chart p x)

def vertex (p : ℕ) (x : SL ℚ) : ℕ := location p x⁻¹

theorem location_data :
    location p x = location p y ↔ e p x = e p y ∧ chart p x = chart p y := by
  rw [location,location,Encodable.encode_inj,Prod.mk.injEq]

theorem location_eq (hp : p.Prime) :
    location p x = location p y ↔ e p (x*y⁻¹) = 0 := by
  rw [location_data]
  constructor
  · rintro ⟨he,hc⟩
    have hm : 2*e p x ≤ meet p x y := by
      rw [line_iff hp le_rfl (by omega : 2*e p x ≤ 2*e p y)]
      rw [line,line,hc]
      simp [wedge,mul_comm]
    have := meet_add p x y
    omega
  intro h
  have h₁ := e_lower p x y
  have h₂ := e_lower p y x
  rw [e_swap p y x] at h₂
  have he : e p x = e p y := by omega
  have hm : meet p x y = 2*e p x := by have := meet_add p x y; omega
  have hb : (chart p x).1 = (chart p y).1 := by
    by_cases hpos : 0 < meet p x y
    · exact chart_eq_of_pos hp hpos
    have hx := (chart_spec hp x).2.1
    have hy := (chart_spec hp y).2.1
    cases ha : (chart p x).1 <;> cases hc : (chart p y).1
    · rfl
    · have := (hy hc).1; omega
    · have := (hx ha).1; omega
    · rfl
  have hv := chart_modEq hp hm.ge hb
  have ht := (chart_spec hp y).1
  rw [← he] at ht
  refine ⟨he,Prod.ext hb ?_⟩
  unfold Nat.ModEq at hv
  rwa [Nat.mod_eq_of_lt (chart_spec hp x).1,Nat.mod_eq_of_lt ht] at hv

theorem vertex_eq (hp : p.Prime) :
    vertex p x = vertex p y ↔ e p (x⁻¹*y) = 0 := by
  rw [vertex,vertex,location_eq hp,inv_inv]

theorem location_right (hp : p.Prime) (x y z : SL ℚ) :
    location p (x*z) = location p (y*z) ↔ location p x = location p y := by
  rw [location_eq hp,location_eq hp,mul_inv_rev,mul_assoc,mul_inv_cancel_left]

theorem vertex_left (hp : p.Prime) (x y z : SL ℚ) :
    vertex p (z*x) = vertex p (z*y) ↔ vertex p x = vertex p y := by
  rw [vertex_eq hp,vertex_eq hp,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

/-- The remaining digits after stripping k known digits of the slope. -/
def tail (p k i : ℕ) : Bool × ℕ :=
  let c := ((Encodable.decode i : Option (ℕ × Bool × ℕ)).getD default).2
  (c.1,c.2 / p^k)

@[simp] theorem tail_location (p k : ℕ) (x : SL ℚ) :
    tail p k (location p x) = ((chart p x).1,(chart p x).2/p^k) := by
  simp only [tail,location,Encodable.encodek,Option.getD_some]

theorem recover (hp : p.Prime) (he : e p x = e p y) (hm : k ≤ meet p x y)
    (ht : tail p k (location p x) = tail p k (location p y)) :
    location p x = location p y := by
  rw [tail_location,tail_location,Prod.mk.injEq] at ht
  have hv := chart_modEq hp hm ht.1
  refine location_data.mpr ⟨he,Prod.ext ht.1 ?_⟩
  calc
    _ = (chart p x).2 % p^k + p^k * ((chart p x).2 / p^k) := (Nat.mod_add_div _ _).symm
    _ = (chart p y).2 % p^k + p^k * ((chart p y).2 / p^k) := by
      rw [ht.2]
      exact congrArg (· + p^k * ((chart p y).2 / p^k)) hv
    _ = _ := Nat.mod_add_div _ _

theorem prefix_bound (hp : p.Prime) (S : Finset (SL ℚ))
    (hs : ∀ x ∈ S, e p x = n)
    (hm : ∀ x ∈ S, ∀ y ∈ S, k ≤ meet p x y) :
    (S.image (location p)).card ≤ 2 * p^(2*n-k) := by
  have h : (S.image (location p)).card ≤
      ((univ : Finset Bool) ×ˢ range (p^(2*n-k))).card := by
    apply card_le_card_of_injOn (tail p k)
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      rw [tail_location]
      refine mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩
      have hk := hm x hx x hx
      rw [meet_self,hs x hx] at hk
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _),← pow_add,Nat.sub_add_cancel hk]
      simpa only [hs x hx] using (chart_spec hp x).1
    · intro i hi j hj hij
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      exact recover hp ((hs x hx).trans (hs y hy).symm) (hm x hx y hy) hij
  simpa using h

theorem sphere_bound (hp : p.Prime) (S : Finset (SL ℚ))
    (hs : ∀ x ∈ S, e p x = n) : (S.image (location p)).card ≤ 2 * p^(2*n) := by
  simpa using prefix_bound hp S hs (k:=0) (fun _ _ _ _ => Nat.zero_le _)

theorem vertex_bound (hp : p.Prime) (S : Finset (SL ℚ))
    (hs : ∀ x ∈ S, e p x = n) : (S.image (vertex p)).card ≤ 2 * p^(2*n) := by
  let T := S.image (fun x => x⁻¹)
  have ht : ∀ x ∈ T, e p x = n := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [e_inv,hs y hy]
  change (S.image (fun x => location p x⁻¹)).card ≤ _
  simpa only [T,image_image,Function.comp_def] using sphere_bound hp T ht

theorem midpoint_prefix {Y : SL ℚ} (hx : e p x = n) (hy : e p (x*Y⁻¹) = n) :
    meet p x Y = e p Y := by
  unfold meet
  omega

theorem midpoint (hp : p.Prime) (S : Finset (SL ℚ)) (Y : SL ℚ)
    (hs : ∀ x ∈ S, e p x = n ∧ e p (x*Y⁻¹) = n) :
    (S.image (location p)).card ≤ 2 * p^(2*n-e p Y) := by
  apply prefix_bound hp S (fun x hx => (hs x hx).1)
  intro x hx y hy
  exact meet_trans hp (midpoint_prefix (hs x hx).1 (hs x hx).2).ge
    (by rw [meet_comm]; exact (midpoint_prefix (hs y hy).1 (hs y hy).2).ge)

end Route.Place
end
end

-- Source module PlaceWords
section

/-!
# Reading products at one finite place

The forward and inverse charts of the letters are injective. The
additivity condition on two consecutive letters expresses precisely
that no forward first edge equals an inverse first edge.
-/

noncomputable section

namespace Route.Place

open Claim.IV Finset

variable {p n j : ℕ} {x y z : SL ℚ} {A : Finset (SL ℚ)}

def overlap (p : ℕ) (x y : SL ℚ) : ℕ := meet p x⁻¹ y⁻¹

theorem overlap_eq (p : ℕ) (x y : SL ℚ) :
    overlap p x y = e p x + e p y - e p (x⁻¹*y) := by
  simp only [overlap,meet,e_inv,inv_inv]

theorem overlap_add (p : ℕ) (x y : SL ℚ) :
    overlap p x y + e p (x⁻¹*y) = e p x + e p y := by
  simpa only [overlap,e_inv,inv_inv] using meet_add p x⁻¹ y⁻¹

theorem overlap_trans (hp : p.Prime) (h₁ : j ≤ overlap p x y) (h₂ : j ≤ overlap p y z) :
    j ≤ overlap p x z := meet_trans hp h₁ h₂

theorem overlap_comm (p : ℕ) (x y : SL ℚ) : overlap p x y = overlap p y x :=
  meet_comm p x⁻¹ y⁻¹

theorem follow (h : e p (x*y) = e p x + e p y) :
    overlap p x (x*y) = 2*e p x := by
  have hh := overlap_add p x (x*y)
  rw [inv_mul_cancel_left] at hh
  omega

theorem add_triple (hp : p.Prime) (hy : 0 < e p y)
    (hxy : e p (x*y) = e p x + e p y) (hyz : e p (y*z) = e p y + e p z) :
    e p (x*(y*z)) = e p x + e p (y*z) := by
  have h : overlap p x⁻¹ (y*z) = 0 := by
    by_contra! hn
    have h' := overlap_trans hp (Nat.pos_of_ne_zero hn)
      (show 1 ≤ overlap p (y*z) y by rw [overlap_comm,follow hyz]; omega)
    rw [overlap_eq,e_inv,inv_inv] at h'
    omega
  have h' := overlap_add p x⁻¹ (y*z)
  rw [h,e_inv,inv_inv] at h'
  omega

theorem overlap_left (hxy : e p (x*y) = e p x + e p y)
    (hxz : e p (x*z) = e p x + e p z) :
    overlap p (x*y) (x*z) = 2*e p x + overlap p y z := by
  have h := overlap_add p (x*y) (x*z)
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at h
  have := overlap_add p y z
  omega

theorem e_mul_zero (x : SL ℚ) (hy : e p y = 0) : e p (x*y) = e p x := by
  have h := e_mul_le p x y
  have h' := e_mul_le p (x*y) y⁻¹
  rw [mul_inv_cancel_right,e_inv] at h'
  omega

theorem zero_mul_e (hx : e p x = 0) (y : SL ℚ) : e p (x*y) = e p y := by
  rw [← e_inv p (x*y),mul_inv_rev,e_mul_zero _ (by rwa [e_inv]),e_inv]

theorem vertex_mul (hp : p.Prime) (x : SL ℚ) (hy : e p y = 0) :
    vertex p (x*y) = vertex p x := by
  rw [eq_comm,vertex_eq hp,inv_mul_cancel_left,hy]

theorem location_mul (hp : p.Prime) (hx : e p x = 0) (y : SL ℚ) :
    location p (x*y) = location p y := by
  rw [location_eq hp,mul_inv_cancel_right,hx]

theorem overlap_right {h k : SL ℚ} (x y : SL ℚ) (hh : e p h = 0) (hk : e p k = 0) :
    overlap p (x*h) (y*k) = overlap p x y := by
  rw [overlap_eq,e_mul_zero x hh,e_mul_zero y hk,mul_inv_rev,mul_assoc,
    zero_mul_e (by rwa [e_inv]),← mul_assoc,e_mul_zero _ hk,overlap_eq]

structure Alphabet (p n : ℕ) (A : Finset (SL ℚ)) : Prop where
  prime : p.Prime
  pos : 0 < n
  height : ∀ x ∈ A, e p x = n
  step : ∀ x ∈ A, ∀ y ∈ A, e p (x*y) = n + n
  out : Set.InjOn (vertex p) A
  back : Set.InjOn (location p) A

def reverseLetters (A : Finset (SL ℚ)) : Finset (SL ℚ) := A.image (fun x => x⁻¹)

theorem Alphabet.reverse (a : Alphabet p n A) : Alphabet p n (reverseLetters A) := by
  refine ⟨a.prime,a.pos,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [e_inv,a.height u hu]
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [← mul_inv_rev,e_inv,a.step v hv u hu]
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [vertex,vertex,inv_inv,inv_inv] at he
    exact congrArg Inv.inv (a.back hu hv he)
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact congrArg Inv.inv (a.out hu hv he)

def Letters (A : Finset (SL ℚ)) (w : List (SL ℚ)) : Prop := ∀ x ∈ w, x ∈ A

@[simp] theorem letters_cons {w : List (SL ℚ)} :
    Letters A (x::w) ↔ x ∈ A ∧ Letters A w := by
  simp [Letters]

@[simp] theorem letters_append {u v : List (SL ℚ)} :
    Letters A (u++v) ↔ Letters A u ∧ Letters A v := by
  simp only [Letters,List.mem_append,or_imp,forall_and]

variable {u v w : List (SL ℚ)}

theorem Alphabet.prepend (a : Alphabet p n A) (hx : x ∈ A) (hw : Letters A w) :
    e p (x*w.prod) = e p x + e p w.prod := by
  induction w generalizing x with
  | nil => simp
  | cons y w ih =>
    obtain ⟨hy,ht⟩ := letters_cons.mp hw
    rw [List.prod_cons]
    exact add_triple a.prime (by rw [a.height y hy]; exact a.pos)
      (by rw [a.step x hx y hy,a.height x hx,a.height y hy]) (ih hy ht)

theorem Alphabet.prod_height (a : Alphabet p n A) (hw : Letters A w) :
    e p w.prod = w.length*n := by
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨hx,ht⟩ := letters_cons.mp hw
    rw [List.prod_cons,a.prepend hx ht,ih ht,a.height x hx,List.length_cons,Nat.add_mul]
    omega

theorem Alphabet.split_height (a : Alphabet p n A) (hu : Letters A u) (hv : Letters A v) :
    e p (u.prod*v.prod) = e p u.prod + e p v.prod := by
  rw [← List.prod_append,a.prod_height (letters_append.mpr ⟨hu,hv⟩),
    a.prod_height hu,a.prod_height hv,List.length_append,Nat.add_mul]

theorem Alphabet.decode (a : Alphabet p n A) (hu : Letters A u) (hv : Letters A v)
    (h₁ : j ≤ u.length) (h₂ : j ≤ v.length)
    (hh : 2*(j*n) ≤ overlap p u.prod v.prod) : u.take j = v.take j := by
  induction j generalizing u v with
  | zero => simp
  | succ j ih =>
    cases u with
    | nil => simp at h₁
    | cons x u =>
      cases v with
      | nil => simp at h₂
      | cons y v =>
        obtain ⟨hx,hw⟩ := letters_cons.mp hu
        obtain ⟨hy,ht⟩ := letters_cons.mp hv
        rw [List.prod_cons,List.prod_cons,Nat.succ_mul j n] at hh
        have hx₁ := a.height x hx
        have hy₁ := a.height y hy
        have hf := follow (a.prepend hx hw)
        have hg := follow (a.prepend hy ht)
        rw [overlap_comm] at hg
        have he : 2*n ≤ overlap p x y :=
          overlap_trans a.prime (y:=x*u.prod) (by omega)
            (overlap_trans a.prime (y:=y*v.prod) (by omega) (by omega))
        have he' : vertex p x = vertex p y := by
          rw [vertex_eq a.prime]
          have := overlap_add p x y
          omega
        have hxy := a.out hx hy he'
        subst y
        rw [overlap_left (a.prepend hx hw) (a.prepend hx ht)] at hh
        simp only [List.length_cons,Nat.succ_le_succ_iff] at h₁ h₂
        rw [List.take_succ_cons,List.take_succ_cons,ih hw ht h₁ h₂ (by omega)]

theorem Alphabet.injective (a : Alphabet p n A) (hu : Letters A u) (hv : Letters A v)
    (he : vertex p u.prod = vertex p v.prod) : u = v := by
  have hm := (location_data.mp he).1
  rw [e_inv,e_inv,a.prod_height hu,a.prod_height hv] at hm
  have hlen := Nat.eq_of_mul_eq_mul_right a.pos hm
  rw [vertex_eq a.prime] at he
  have ho : 2*(u.length*n) ≤ overlap p u.prod v.prod := by
    rw [overlap_eq,a.prod_height hu,a.prod_height hv,he,←hlen]
    omega
  have hd := a.decode hu hv le_rfl hlen.le ho
  rwa [List.take_length,hlen,List.take_length] at hd

end Route.Place
end
end

-- Source module PlacePowers
section

/-!
# Finite powers of a decodable alphabet
-/

noncomputable section

namespace Route.Place

open Claim.IV Finset
open scoped Pointwise

variable {p n m j : ℕ} {A : Finset (SL ℚ)} {x : SL ℚ}

theorem ofFn_letters (f : Fin m → A) :
    Letters A (List.ofFn fun i => (f i : SL ℚ)) := by
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact (f i).property

theorem pow_letters (hx : x ∈ A^m) :
    ∃ w : List (SL ℚ), Letters A w ∧ w.length = m ∧ w.prod = x := by
  obtain ⟨f,he⟩ := Finset.mem_pow.mp hx
  exact ⟨_,ofFn_letters f,List.length_ofFn,he⟩

theorem Letters.prod_mem {w : List (SL ℚ)} (hw : Letters A w) : w.prod ∈ A^w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact mul_mem_mul (letters_cons.mp hw).1 (ih (letters_cons.mp hw).2)

theorem Alphabet.pow_height (a : Alphabet p n A) (hx : x ∈ A^m) : e p x = m*n := by
  obtain ⟨w,hw,hl,rfl⟩ := pow_letters hx
  rw [a.prod_height hw,hl]

theorem Alphabet.pow_card (a : Alphabet p n A) (r : ℕ) : (A^r).card = A.card^r := by
  refine Nat.le_antisymm card_pow_le ?_
  let F := fun f : Fin r → A => (List.ofFn fun i => (f i : SL ℚ)).prod
  have hc : (univ : Finset (Fin r → A)).card ≤ (A^r).card := by
    apply card_le_card_of_injOn F
    · exact fun f _ => Finset.mem_pow.mpr ⟨f,rfl⟩
    intro f _ g _ h
    have he := a.injective (ofFn_letters f) (ofFn_letters g) (congrArg (vertex p) h)
    have he' := List.ofFn_injective he
    funext i
    exact Subtype.ext (congrFun he' i)
  simpa using hc

theorem Alphabet.pow_disjoint (a : Alphabet p n A) (hr : 0 < m) :
    Disjoint (A^m) (reverseLetters (A^m)) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
  have he : y⁻¹*y ∈ A^(m+m) := by
    rw [pow_add]
    exact mul_mem_mul hx hy
  have h := a.pow_height he
  rw [inv_mul_cancel,e_one] at h
  exact (Nat.mul_pos (Nat.add_pos_left hr m) a.pos).ne h

theorem reverse_pow (A : Finset (SL ℚ)) (m : ℕ) :
    reverseLetters (A^m) = (reverseLetters A)^m := by
  change (A^m)⁻¹ = (A⁻¹)^m
  rw [inv_pow]

def symmetric (A : Finset (SL ℚ)) := A^8 ∪ reverseLetters (A^8)

theorem Alphabet.sym_card (a : Alphabet p n A) : (symmetric A).card = 2*A.card^8 := by
  rw [symmetric,card_union_of_disjoint (a.pow_disjoint (by decide))]
  change (A^8).card + ((A^8)⁻¹).card = _
  rw [card_inv,a.pow_card,two_mul]

theorem Alphabet.sym_inv (_a : Alphabet p n A) (g : SL ℚ) (hg : g ∈ symmetric A) :
    g⁻¹ ∈ symmetric A := by
  rcases mem_union.mp hg with h|h
  · exact mem_union.mpr (.inr (mem_image_of_mem _ h))
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_union.mpr (.inl (by simpa using hx))

theorem Alphabet.overlap_count (a : Alphabet p n A) (x : SL ℚ) (hj : j ≤ m) :
    ((A^m).filter fun g => 2*(j*n) ≤ overlap p g x).card ≤ A.card^(m-j) := by
  let F := (A^m).filter fun g => 2*(j*n) ≤ overlap p g x
  change F.card ≤ _
  rcases F.eq_empty_or_nonempty with h|⟨g,hg⟩
  · rw [h,card_empty]
    exact Nat.zero_le _
  obtain ⟨hg,ho⟩ := mem_filter.mp hg
  obtain ⟨u,hu,hl,rfl⟩ := pow_letters hg
  let f := fun y : SL ℚ => (u.take j).prod * y
  have hsub : F ⊆ (A^(m-j)).image f := by
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨v,hv,hv',rfl⟩ := pow_letters hy
    rw [overlap_comm] at hy'
    have he := a.decode hu hv (hj.trans_eq hl.symm) (hj.trans_eq hv'.symm)
      (overlap_trans a.prime ho hy')
    have hd : Letters A (v.drop j) := fun z hz => hv z (List.mem_of_mem_drop hz)
    refine mem_image.mpr ⟨(v.drop j).prod,?_,?_⟩
    · simpa only [List.length_drop,hv'] using hd.prod_mem
    rw [show f (v.drop j).prod = (u.take j).prod * (v.drop j).prod from rfl,he,
      ←List.prod_append,List.take_append_drop]
  exact (card_le_card hsub).trans (card_image_le.trans card_pow_le)

end Route.Place
end
end

-- Source module PlaceSamples
section

/-!
# Uniform finite samples of words

The entries are lists, so words are counted with their full
multiplicity even when their products coincide.
-/

noncomputable section

namespace Route.Place

open Claim.IV Finset

section
variable {α : Type*} [DecidableEq α] {A : Finset α} {j k : ℕ} {w : List α}

def words (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | m+1 => (A ×ˢ words A m).image (fun t => t.1 :: t.2)

@[simp] theorem mem_words : w ∈ words A j ↔ w.length = j ∧ ∀ x ∈ w, x ∈ A := by
  induction j generalizing w with
  | zero =>
    cases w <;> simp [words]
  | succ j ih =>
    cases w with
    | nil => simp [words]
    | cons x w =>
      simp [words,ih,and_comm,and_left_comm]

theorem card_words (A : Finset α) (j : ℕ) : (words A j).card = A.card^j := by
  induction j with
  | zero => simp [words]
  | succ j ih =>
    rw [words,card_image_of_injective _ (by
      rintro ⟨x,u⟩ ⟨y,v⟩ h
      exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2),card_product,ih,pow_succ']

theorem append_inj :
    Set.InjOn (fun t : List α × List α => t.1 ++ t.2)
      (↑(words A j ×ˢ words A k) : Set (List α × List α)) := by
  rintro ⟨x,u⟩ hu ⟨y,v⟩ hv h
  have hx := (mem_words.mp (mem_product.mp hu).1).1
  have hy := (mem_words.mp (mem_product.mp hv).1).1
  have he := List.append_inj h (hx.trans hy.symm)
  exact Prod.ext he.1 he.2

theorem words_add (A : Finset α) (j k : ℕ) :
    words A (j+k) = (words A j ×ˢ words A k).image (fun t => t.1 ++ t.2) := by
  ext w
  constructor
  · intro h
    obtain ⟨hl,hh⟩ := mem_words.mp h
    refine mem_image.mpr ⟨(w.take j,w.drop j),mem_product.mpr ⟨?_,?_⟩,List.take_append_drop _ _⟩
    · exact mem_words.mpr ⟨by simp [hl],fun _ hm => hh _ (List.mem_of_mem_take hm)⟩
    exact mem_words.mpr ⟨by simp [hl],fun _ hm => hh _ (List.mem_of_mem_drop hm)⟩
  intro h
  obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hh
  obtain ⟨hx,hx'⟩ := mem_words.mp hx
  obtain ⟨hy,hy'⟩ := mem_words.mp hy
  refine mem_words.mpr ⟨by rw [List.length_append,hx,hy],?_⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (hx' t) (hy' t)

theorem sum_words_add {β : Type*} [AddCommMonoid β] (A : Finset α) (j k : ℕ)
    (f : List α → β) :
    (∑ w ∈ words A (j+k), f w) = ∑ u ∈ words A j, ∑ v ∈ words A k, f (u++v) := by
  rw [words_add,sum_image append_inj,sum_product]

theorem sum_words_succ {β : Type*} [AddCommMonoid β] (A : Finset α) (j : ℕ)
    (f : List α → β) :
    (∑ w ∈ words A (j+1), f w) = ∑ a ∈ A, ∑ v ∈ words A j, f (a::v) := by
  rw [words,sum_image,sum_product]
  rintro ⟨x,u⟩ _ ⟨y,v⟩ _ h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

end

theorem mem_words_letters {A : Finset (SL ℚ)} {j : ℕ} {w : List (SL ℚ)} :
    w ∈ words A j ↔ w.length = j ∧ Letters A w := mem_words

end Route.Place
end
end
