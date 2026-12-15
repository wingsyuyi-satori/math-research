module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

-- Source module ArithmeticLine
section

/-!
# The progression of admissible numerators

All bounds are independent of A. A fixed small factor h divides s².
Each index gives an actual integer in the original residue class.
We keep a subprogression whose variable part is coprime to every
integer up to t^52. No prime number theorem is needed here.
-/

namespace Route.Line

variable {s A u : ℤ} {p t : ℕ}

def X (t : ℕ) : ℕ := 2^(t^104)

def rows (t : ℕ) : ℕ := 2^(t^104 - 4*t^103)

structure Grid (t : ℕ) where
  h : ℕ
  M : ℕ
  y : ℕ
  hp : 0 < h
  hl : h ≤ t
  yp : 0 < y
  yl : y ≤ M
  yc : y.Coprime M
  big : (t^52).factorial ∣ M
  small : h*M ≤ 2^(4*t^103)

def Grid.base (L : Grid t) (i : ℕ) : ℕ := L.y+i*L.M
def Grid.v (L : Grid t) (i : ℕ) : ℕ := L.h*L.base i

theorem Grid.base_coprime (L : Grid t) (i : ℕ) : (L.base i).Coprime L.M :=
  (Nat.coprime_add_mul_right_left _ _ _).mpr L.yc

theorem Grid.pos (L : Grid t) (i : ℕ) : 0 < L.v i :=
  Nat.mul_pos L.hp (Nat.add_pos_left L.yp _)

theorem Grid.bound (L : Grid t) (ht : 4 ≤ t) {i : ℕ} (hi : i < rows t) :
    L.v i ≤ X t := by
  have he : 4*t^103 ≤ t^104 := by
    rw [pow_succ' t 103]
    exact Nat.mul_le_mul_right _ ht
  calc
    L.v i ≤ L.h*(L.M+i*L.M) := Nat.mul_le_mul_left _ (Nat.add_le_add_right L.yl _)
    _ = (i+1)*(L.h*L.M) := by ring
    _ ≤ rows t * 2^(4*t^103) := Nat.mul_le_mul hi L.small
    _ = X t := by rw [rows,←pow_add,Nat.sub_add_cancel he,X]

theorem Grid.small_part (L : Grid t) {i d : ℕ} (hd : 0 < d) (h : d ≤ t^52)
    (hdv : d ∣ L.v i ^ 2) : d ∣ L.h^2 := by
  have hdM := (Nat.dvd_factorial hd h).trans L.big
  have hc := ((L.base_coprime i).symm.of_dvd_left hdM).pow_right 2
  rw [Grid.v,mul_pow] at hdv
  exact hc.dvd_of_dvd_mul_right hdv

theorem Grid.coprime (L : Grid t) (hp : Nat.Prime p) (hpt : p ≤ t)
    (hc : p.Coprime L.h) (i : ℕ) : p.Coprime ((L.v i)^2) := by
  have hle : t ≤ t^52 := le_self_pow₀ (L.hp.trans_le L.hl) (by decide : (52:ℕ) ≠ 0)
  have hd := (Nat.dvd_factorial hp.pos (hpt.trans hle)).trans L.big
  exact (hc.mul_right ((L.base_coprime i).symm.of_dvd_left hd)).pow_right _

theorem lift_residue {a b : ℤ} {M : ℕ} (hm : 1 < M)
    (hc : IsCoprime a b) (hd : b.natAbs ∣ M) :
    ∃ y : ℕ, 0 < y ∧ y ≤ M ∧ y.Coprime M ∧ b ∣ a-(y:ℤ) := by
  let _ : NeZero M := ⟨by omega⟩
  have ha : IsCoprime a (b.natAbs:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact Int.isCoprime_iff_nat_coprime.mp hc
  obtain ⟨x,hx⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfIsCoprime a ha)
  let y := (x:ZMod M).val
  have he : (y:ZMod M) = x := ZMod.natCast_zmod_val _
  have hy : y.Coprime M := (ZMod.isUnit_iff_coprime _ _).mp (he.symm ▸ x.isUnit)
  have hp : 0 < y := by
    by_contra! hn
    have hz : y=0 := by omega
    rw [hz,Nat.coprime_zero_left] at hy
    omega
  refine ⟨y,hp,(ZMod.val_lt _).le,hy,?_⟩
  have hred : (y:ZMod b.natAbs) = (a:ZMod b.natAbs) := by
    rw [←ZMod.cast_natCast hd y,he,←ZMod.unitsMap_val hd,hx,ZMod.coe_unitOfIsCoprime]
  rw [←Int.natAbs_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,
    Int.cast_natCast,hred,sub_self]

theorem factor_gcd (hs : s ≠ 0) (hu : u ≠ 0) (hc : IsCoprime A u) :
    ∃ (h : ℕ) (a b : ℤ), 0 < h ∧ h ∣ s.natAbs^2 ∧
      A*s-u = (h:ℤ)*a ∧ s*u = (h:ℤ)*b ∧ IsCoprime a b := by
  let h := (A*s-u).gcd (s*u)
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left (A*s-u) (s*u)
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right (A*s-u) (s*u)
  change A*s-u = (h:ℤ)*a at ha
  change s*u = (h:ℤ)*b at hb
  have hp : 0 < h := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.cast_zero,zero_mul] at hb
    exact mul_ne_zero hs hu hb
  refine ⟨h,a,b,hp,?_,ha,hb,?_⟩
  · obtain ⟨r,w,hr⟩ := hc
    have hdiv : (h:ℤ) ∣ s^2 := by
      refine ⟨r*(s*a+b)+w*s*b,?_⟩
      linear_combination -s^2*hr + r*s*ha + (r+w*s)*hb
    rw [← Int.natAbs_pow,← Int.natAbs_natCast h,Int.natAbs_dvd_natAbs]
    exact hdiv
  · refine ⟨(A*s-u).gcdA (s*u),(A*s-u).gcdB (s*u),?_⟩
    have he : (h:ℤ) = (A*s-u)*(A*s-u).gcdA (s*u)+(s*u)*(A*s-u).gcdB (s*u) :=
      Int.gcd_eq_gcd_ab _ _
    apply mul_left_cancel₀ (show (h:ℤ) ≠ 0 by positivity)
    rw [mul_one]
    linear_combination -he - (A*s-u).gcdA (s*u)*ha - (A*s-u).gcdB (s*u)*hb

theorem factorial_bound (ht : 52 ≤ t) : (t^52).factorial ≤ 2^(t^103) := by
  have ht0 : 0 < t := by omega
  calc
    _ ≤ (t^52)^(t^52) := Nat.factorial_le_pow _
    _ ≤ ((2^t)^52)^(t^52) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (show t < 2^t from Nat.lt_two_pow_self).le _) _
    _ ≤ _ := by
      rw [←pow_mul,←pow_mul,←mul_assoc]
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ t*t*t^52 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
        _ = t^54 := by ring
        _ ≤ _ := Nat.pow_le_pow_right ht0 (by decide)

theorem make (ht : 52 ≤ t) (hsize : s.natAbs^2 ≤ t)
    (hs : s ≠ 0) (hu : u ≠ 0) (hb : u.natAbs ≤ 2^(t^103)) (hc : IsCoprime A u) :
    ∃ L : Grid t, L.h ∣ s.natAbs^2 ∧
      ∀ i : ℕ, ∃ k : ℤ, (L.v i:ℤ) = A*s-u-k*s*u := by
  obtain ⟨h,a,b,hp,hdiv,ha,he,hcop⟩ := factor_gcd hs hu hc
  have hs0 := Int.natAbs_pos.mpr hs
  have ht0 : 0 < t := by omega
  have hh := (Nat.le_of_dvd (pow_pos hs0 _) hdiv).trans hsize
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact mul_ne_zero hs hu he
  let M := b.natAbs*(t^52).factorial
  have hm : 1 < M := by
    have hle : 2 ≤ t^52 := (show 2 ≤ t by omega).trans (le_self_pow₀ ht0 (by decide : (52:ℕ) ≠ 0))
    have h2 : 2 ∣ M := (Nat.dvd_factorial (by decide) hle).trans (dvd_mul_left _ _)
    exact Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hb0) (Nat.factorial_pos _)) h2
  have hbm : b.natAbs ∣ M := dvd_mul_right _ _
  obtain ⟨y,hyp,hyl,hyc,hdy⟩ := lift_residue hm hcop hbm
  have hsmall : h*M ≤ 2^(4*t^103) := by
    have hse : s.natAbs*u.natAbs = h*b.natAbs := by
      rw [←Int.natAbs_mul,he,Int.natAbs_mul,Int.natAbs_natCast]
    have hs' : s.natAbs ≤ 2^(t^103) := by
      have hl : s.natAbs ≤ t := (le_self_pow₀ hs0 (by decide : (2:ℕ) ≠ 0)).trans hsize
      exact (hl.trans (le_self_pow₀ ht0 (by decide : (103:ℕ) ≠ 0))).trans
        (show t^103 < 2^(t^103) from Nat.lt_two_pow_self).le
    rw [show h*M = s.natAbs*u.natAbs*(t^52).factorial by
      unfold M;rw [←mul_assoc,←hse]]
    refine (Nat.mul_le_mul (Nat.mul_le_mul hs' hb) (factorial_bound ht)).trans ?_
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let L : Grid t := ⟨h,M,y,hp,hh,hyp,hyl,hyc,dvd_mul_left _ _,hsmall⟩
  refine ⟨L,hdiv,?_⟩
  intro i
  have h1 : b ∣ (M:ℤ) := by
    rw [←Int.natAbs_dvd]
    exact_mod_cast hbm
  obtain ⟨k,hk⟩ := dvd_sub hdy (dvd_mul_of_dvd_right h1 (i:ℤ))
  refine ⟨k,?_⟩
  change ((h*(y+i*M):ℕ):ℤ) = _
  push_cast
  linear_combination -ha + k*he - (h:ℤ)*hk

end Route.Line
end

-- Source module GridBudget
section

/-!
# Summing the losses in the conductor sieve

Rows that meet a conductor d are separated by more than sqrt(d)/h.
The +1 in that estimate is charged only when the conductor window
can occur. The other term is summed by a geometric series.
-/

namespace Route.Line

open Finset

variable {t i W : ℕ}

def width (t i : ℕ) := if i = 0 then t^26 else t^(110*i)

def limit (t i : ℕ) := 2*t^(106*i+2)

theorem width_pos (ht : 0 < t) (i : ℕ) : 0 < width t i := by
  unfold width
  split <;> positivity

set_option exponentiation.threshold 6600 in
theorem fit_window (ht : 660 ≤ t) (hb : t^(110*i) ≤ X t) :
    t^(106*i+120) ≤ rows t := by
  have ht₀ : 0 < t := by omega
  have h1 : 660*t ≤ t^103 := by
    calc
      _ ≤ t*t := Nat.mul_le_mul_right t ht
      _ = t^2 := (sq _).symm
      _ ≤ _ := Nat.pow_le_pow_right ht₀ (by decide)
  have h2 : 660*t^103 ≤ t^104 := by
    rw [pow_succ' t 103]
    exact Nat.mul_le_mul_right _ ht
  have hh : 53*t^104+6600*t ≤ (t^104-4*t^103)*55 := by omega
  have hl : (t^(106*i+120))^55 ≤ rows t ^55 := by
    calc
      _ = (t^(110*i))^53*t^6600 := by
        rw [←pow_mul,←pow_mul,←pow_add]
        congr 1
        omega
      _ ≤ (X t)^53*(2^t)^6600 := Nat.mul_le_mul
        (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left (show t < 2^t from Nat.lt_two_pow_self).le _)
      _ ≤ _ := by
        rw [X,rows,←pow_mul,←pow_mul,←pow_add,←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  exact (Nat.pow_lt_pow_left h (by decide : (55:ℕ) ≠ 0)).not_ge hl

theorem window_cost (ht : 660 ≤ t) (hb : t^(110*i) ≤ X t) :
    4*t^104*limit t i ≤ rows t := by
  have ht₀ : 0 < t := by omega
  calc
    _ = 8*(t^104*t^(106*i+2)) := by unfold limit;ring
    _ ≤ t*(t^104*t^(106*i+2)) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ t^(106*i+120) := by
      rw [←pow_add,←pow_succ']
      exact Nat.pow_le_pow_right ht₀ (by omega)
    _ ≤ _ := fit_window ht hb

theorem width_budget (ht : 660 ≤ t) (i : ℕ) :
    8*2^i*limit t i*t ≤ width t i := by
  have ht₀ : 0 < t := by omega
  rw [limit,show 8*2^i*(2*t^(106*i+2))*t = 16*2^i*t^(106*i+3) by
    rw [show 106*i+3 = (106*i+2)+1 by omega,pow_succ]; ring]
  unfold width
  split
  next hi =>
    subst i
    simp only [mul_zero,zero_add,pow_zero,mul_one]
    refine (Nat.mul_le_mul_right _ (show 16 ≤ t by omega)).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right ht₀ (by decide)
  next hi =>
    have h : 16*2^i ≤ t^i := by
      rw [show 16*2^i = 2^(4+i) by rw [pow_add];norm_num]
      calc
        _ ≤ 2^(5*i) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2^5)^i := pow_mul _ _ _
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right ht₀ (by omega)

theorem weighted_cost (ht : 660 ≤ t) (L : Grid t) (i : ℕ) :
    8*2^i*(limit t i*(L.h*rows t/width t i)) ≤ rows t := by
  have hw : 0 < width t i := width_pos (by omega) i
  apply le_of_mul_le_mul_right _ hw
  calc
    _ = (8*2^i*limit t i)*(width t i*(L.h*rows t/width t i)) := by ring
    _ ≤ (8*2^i*limit t i)*(L.h*rows t) :=
      Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ (8*2^i*limit t i)*(t*rows t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ L.hl)
    _ = rows t * (8*2^i*limit t i*t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (width_budget ht i)

theorem geom_budget (f : ℕ → ℕ) (h : ∀ i, 8*2^i*f i ≤ W) (k : ℕ) :
    4*(∑ i ∈ range k, f i) ≤ W := by
  suffices ∀ s, 4*2^s*(∑ i ∈ range k, f (s+i)) ≤ W by simpa using this 0
  induction k with
  | zero => simp
  | succ k ih =>
    intro s
    rw [sum_range_succ']
    have h₁ := h s
    have h₂ := ih (s+1)
    have he : (∑ i ∈ range k, f (s+(i+1))) = ∑ i ∈ range k, f (s+1+i) := by
      apply sum_congr rfl
      intro i _
      rw [show s+(i+1) = s+1+i by omega]
    rw [he]
    simp only [Nat.add_zero]
    rw [pow_succ,show 4*(2^s*2) = 8*2^s by ring] at h₂
    rw [mul_add]
    rw [show 8*2^s = 2*(4*2^s) by ring,mul_assoc 2 (4*2^s)] at h₁ h₂
    omega

end Route.Line
end

-- Source module GridSpacing
section

/-!
# Counting rows for each exceptional conductor

If d divides the squares of two grid values then d divides the square
of h times the difference of their indices. This gives uniform spacing
without estimating the number of roots of a quadratic congruence.
-/

namespace Route.Line

open Finset

variable {t d i j T : ℕ} (L : Grid t)

def fiber (d : ℕ) := (Finset.range (rows t)).filter fun i => d ∣ L.v i ^ 2

theorem spacing (hi : d ∣ L.v i ^ 2) (hj : d ∣ L.v j ^ 2)
    (hij : i < j) (hd : T^2 < d) : L.h*i + T < L.h*j := by
  have he : L.base j - L.base i = (j-i)*L.M := by
    rw [Grid.base,Grid.base,Nat.add_sub_add_left,Nat.sub_mul]
  have hcop : (Nat.gcd (L.base i) (L.base j)).Coprime L.M :=
    (L.base_coprime i).of_dvd_left (Nat.gcd_dvd_left _ _)
  have hg : Nat.gcd (L.base i) (L.base j) ∣ j-i := by
    apply hcop.dvd_of_dvd_mul_right
    rw [←he]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hdiv := Nat.dvd_gcd hi hj
  rw [Nat.pow_gcd_pow,Grid.v,Grid.v,Nat.gcd_mul_left] at hdiv
  have hmin : d ∣ (L.h*(j-i))^2 :=
    hdiv.trans (pow_dvd_pow_of_dvd (mul_dvd_mul_left L.h hg) _)
  have hle : d ≤ (L.h*(j-i))^2 :=
    Nat.le_of_dvd (pow_pos (Nat.mul_pos L.hp (Nat.sub_pos_of_lt hij)) _) hmin
  have hlt : T < L.h*(j-i) := by
    by_contra! h
    exact (not_lt.mpr ((hle.trans (Nat.pow_le_pow_left h _)))) hd
  rw [Nat.mul_sub] at hlt
  omega

theorem quot_strict {a b : ℕ} (ht : 0 < T) (h : a+T < b) : a/T < b/T := by
  have hle : a / T ≤ b / T := Nat.div_le_div_right (show a ≤ b by omega)
  apply lt_of_le_of_ne hle
  intro he
  have h1 := Nat.mod_add_div a T
  have h2 := Nat.mod_add_div b T
  rw [he] at h1
  have hx := Nat.mod_lt b ht
  omega

theorem fiber_bound (hT : 0 < T) (hd : T^2 < d) :
    (fiber L d).card ≤ L.h*rows t/T + 1 := by
  let f := fun i => L.h*i/T
  have hm : ∀ i ∈ fiber L d, f i ∈ range (L.h*rows t/T+1) := by
    intro i hi
    have hlu := (mem_range.mp (mem_filter.mp hi).1).le
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ hlu)))
  have hlt (i : ℕ) (hi : i ∈ fiber L d) (j : ℕ) (hj : j ∈ fiber L d) (hij : i < j) :
      f i < f j := quot_strict hT
        (spacing L (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij hd)
  have hin : Set.InjOn f (fiber L d) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((hlt i hi j hj h).ne he)
    · exact h
    · exact False.elim ((hlt j hj i hi h).ne he.symm)
  exact (card_le_card_of_injOn f hm hin).trans_eq (card_range _)

end Route.Line
end

-- Source module GramBound
section

/-!
# The Gram estimate for the exceptional conductors

The argument works with any finite family of complex rows. We assume
a correlation bound only between distinct rows. In the application it
comes from the Pólya–Vinogradov inequality.
-/

noncomputable section
namespace Route.Gram

open Finset
open scoped ComplexConjugate

variable {D I : Finset ℕ} {f : ℕ → ℕ → ℂ} {b : ℕ → ℂ} {Z V : ℝ}

def pair (I : Finset ℕ) (f : ℕ → ℕ → ℂ) (d e : ℕ) : ℂ :=
  ∑ i ∈ I, f d i * conj (f e i)

def phase (z : ℂ) : ℂ := conj z / (‖z‖:ℂ)

theorem phase_norm (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [phase,h]
  simp [phase,norm_ne_zero_iff.mpr h]

theorem phase_mul (z : ℂ) : phase z * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [phase,div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _ hn]

theorem expand (D I : Finset ℕ) (f : ℕ → ℕ → ℂ) (b : ℕ → ℂ) :
    ((∑ i ∈ I, ‖∑ d ∈ D, b d * f d i‖^2 : ℝ) : ℂ) =
      ∑ d ∈ D, ∑ e ∈ D, (b d * conj (b e)) * pair I f d e := by
  calc
    _ = ∑ i ∈ I, ∑ d ∈ D, ∑ e ∈ D,
        (b d * conj (b e)) * (f d i * conj (f e i)) := by
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro i _
      rw [Complex.ofReal_pow,←Complex.mul_conj',map_sum,sum_mul]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      rw [map_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      simp only [pair,mul_sum]

theorem energy (hV : 0 ≤ V)
    (hz : ∀ d ∈ D, ‖pair I f d d‖ ≤ Z)
    (hv : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ‖pair I f d e‖ ≤ V)
    (hb : ∀ d ∈ D, ‖b d‖ ≤ 1) :
    (∑ i ∈ I, ‖∑ d ∈ D, b d * f d i‖^2) ≤
      (D.card:ℝ)*(Z+D.card*V) := by
  have hpos : 0 ≤ ∑ i ∈ I, ‖∑ d ∈ D, b d * f d i‖^2 := by positivity
  rw [←Real.norm_of_nonneg hpos,←Complex.norm_real,expand]
  refine (norm_sum_le _ _).trans ?_
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply sum_le_sum
  intro d hd
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ D, ((if d=e then Z else 0)+V) := by
      apply sum_le_sum
      intro e he
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      have hu := (mul_le_of_le_one_left (norm_nonneg (b e)) (hb d hd)).trans (hb e he)
      refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ?_
      split_ifs with h
      · subst e
        exact (hz d hd).trans (le_add_of_nonneg_right hV)
      · rw [zero_add]
        exact hv d hd e he h
    _ = _ := by simp [sum_add_distrib,hd,nsmul_eq_mul]

theorem synthesis (D I : Finset ℕ) (f : ℕ → ℕ → ℂ) (c : ℕ → ℝ) :
    let F := fun d => ∑ i ∈ I, (c i:ℂ)*f d i
    let b := fun d => phase (F d)
    (∑ d ∈ D, ‖F d‖)^2 ≤ (∑ i ∈ I, c i ^ 2) *
      ∑ i ∈ I, ‖∑ d ∈ D, b d * f d i‖^2 := by
  intro F b
  have he : ((∑ d ∈ D, ‖F d‖ : ℝ):ℂ) =
      ∑ i ∈ I, (c i:ℂ) * (∑ d ∈ D, b d * f d i) := by
    rw [Complex.ofReal_sum]
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [←phase_mul (F d)]
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm]
  have hpos : 0 ≤ ∑ d ∈ D, ‖F d‖ := by positivity
  have hu : ∑ d ∈ D, ‖F d‖ ≤
      ∑ i ∈ I, |c i| * ‖∑ d ∈ D, b d * f d i‖ := by
    rw [←Real.norm_of_nonneg hpos,←Complex.norm_real,he]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs])
  apply (pow_le_pow_left₀ hpos hu 2).trans
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq I (fun i => |c i|)
    (fun i => ‖∑ d ∈ D, b d * f d i‖)

theorem bound (hZ : 0 ≤ Z) (hV : 0 ≤ V)
    (hz : ∀ d ∈ D, ‖pair I f d d‖ ≤ Z)
    (hv : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ‖pair I f d e‖ ≤ V)
    (c : ℕ → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hlarge : ∀ d ∈ D, U ≤ ‖∑ i ∈ I, (c i:ℂ)*f d i‖) :
    (D.card:ℝ)*U^2 ≤ (Z+D.card*V)*(∑ i ∈ I, c i ^ 2) := by
  by_cases hD : D = ∅
  · subst D
    simpa using mul_nonneg hZ (show 0 ≤ ∑ i ∈ I, c i ^ 2 by positivity)
  have hp : (0:ℝ) < D.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
  let F := fun d => ∑ i ∈ I, (c i:ℂ)*f d i
  let b := fun d => phase (F d)
  have hu : D.card*U ≤ ∑ d ∈ D, ‖F d‖ := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hlarge
  have he := energy hV hz hv (b:=b) (fun _ _ => phase_norm _)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (D.card*U)^2 := by ring
    _ ≤ (∑ d ∈ D, ‖F d‖)^2 := pow_le_pow_left₀ (by positivity) hu _
    _ ≤ _ := synthesis D I f c
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity :
        0 ≤ ∑ i ∈ I, c i ^ 2)).trans_eq (by ring)

end Route.Gram
end
end

-- Source module PrimeMoments
section

/-!
# Coefficients of powers of a prime sum

The exact recursion counts ordered tuples, with repetitions allowed.
To bound a coefficient at a positive m, at most log₂ m choices of
the last prime can contribute. This version loses a factor H^k
when all primes are ≤ 2^H. We keep this factor explicitly.
-/

namespace Route.Moment

open Finset

variable {P : Finset ℕ} {m x H : ℕ}

def box (x k : ℕ) := Icc 1 (x^k)

def coeff (P : Finset ℕ) (x : ℕ) : ℕ → ℕ → ℕ
  | 0,m => if m=1 then 1 else 0
  | k+1,m => ∑ l ∈ P, ∑ r ∈ box x k,
      if m=l*r then coeff P x k r else 0

theorem box_card (x k : ℕ) : (box x k).card = x^k := by
  rw [box,Nat.card_Icc]
  omega

theorem prime_count (hp : ∀ l ∈ P, Nat.Prime l) (hm : 0 < m) (h : m ≤ 2^H) :
    (P.filter fun l => l ∣ m).card ≤ H := by
  let Q := P.filter fun l => l ∣ m
  have hq : ∀ l ∈ Q, l.Prime := fun l hl => hp l (mem_filter.mp hl).1
  have hd : (∏ l ∈ Q, (l:ℤ)) ∣ (m:ℤ) := by
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hne
      change IsCoprime (a:ℤ) (b:ℤ)
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (Nat.coprime_primes (hq _ ha) (hq _ hb)).mpr hne
    intro l hl
    exact_mod_cast (mem_filter.mp hl).2
  have hd' : (∏ l ∈ Q, l) ∣ m := by
    rw [←Nat.cast_prod] at hd
    exact_mod_cast hd
  have he : 2^Q.card ≤ 2^H := by
    calc
      2^Q.card = ∏ _l ∈ Q, 2 := by rw [prod_const]
      _ ≤ ∏ l ∈ Q, l := Finset.prod_le_prod fun l hl => (hq l hl).two_le
      _ ≤ m := Nat.le_of_dvd hm hd'
      _ ≤ _ := h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

theorem pair_mem {l r k : ℕ} (hl : 0 < l) (hb : l ≤ x) (hr : r ∈ box x k) :
    l*r ∈ box x (k+1) := by
  obtain ⟨hr₀,hr₁⟩ := mem_Icc.mp hr
  exact mem_Icc.mpr ⟨Nat.mul_pos hl hr₀,(Nat.mul_le_mul hb hr₁).trans_eq
    (pow_succ' x k).symm⟩

theorem transform {R : Type*} [CommSemiring R] (hP : ∀ l ∈ P, 0 < l ∧ l ≤ x)
    (F : ℕ → R) (k : ℕ) :
    ∑ m ∈ box x (k+1), (coeff P x (k+1) m:R)*F m =
      ∑ l ∈ P, ∑ r ∈ box x k, (coeff P x k r:R)*F (l*r) := by
  simp only [coeff,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  have hm := pair_mem (hP l hl).1 (hP l hl).2 hr
  simp [ite_mul,hm]

theorem expansion {R : Type*} [CommSemiring R] (hP : ∀ l ∈ P, 0 < l ∧ l ≤ x)
    (F : ℕ → R) (h1 : F 1 = 1) (hf : ∀ r l, F (r*l) = F r * F l) (k : ℕ) :
    ∑ m ∈ box x k, (coeff P x k m:R)*F m = (∑ l ∈ P, F l)^k := by
  induction k with
  | zero => simp [box,coeff,h1]
  | succ k ih =>
    rw [transform hP,pow_succ',sum_mul]
    apply sum_congr rfl
    intro l _
    rw [←ih,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [hf,mul_left_comm]

theorem mass (hP : ∀ l ∈ P, 0 < l ∧ l ≤ x) (k : ℕ) :
    ∑ m ∈ box x k, coeff P x k m = P.card^k := by
  simpa using expansion hP (fun _ => (1:ℕ)) rfl (by simp) k

theorem upper (hp : ∀ l ∈ P, Nat.Prime l) (hx : x ≤ 2^H)
    (k : ℕ) (hm : m ∈ box x k) : coeff P x k m ≤ H^k*k.factorial := by
  induction k generalizing m with
  | zero => simp [coeff];split <;> decide
  | succ k ih =>
    have hm₀ : 0 < m := (mem_Icc.mp hm).1
    have hm₁ : m ≤ 2^(H*(k+1)) := by
      rw [pow_mul]
      exact (mem_Icc.mp hm).2.trans (Nat.pow_le_pow_left hx _)
    have hc := prime_count hp hm₀ hm₁
    rw [coeff]
    calc
      _ ≤ ∑ l ∈ P, if l ∣ m then H^k*k.factorial else 0 := by
        apply sum_le_sum
        intro l hl
        have hpos := (hp l hl).pos
        by_cases he : l ∣ m
        · rw [ite_eq_left he]
          by_cases hmem : m/l ∈ box x k
          · rw [sum_eq_single_of_mem (m/l) hmem]
            · split_ifs
              · exact ih hmem
              · exact Nat.zero_le _
            intro r _ hne
            exact ite_eq_right fun h => hne (by rw [h,Nat.mul_div_cancel_left _ hpos])
          · apply le_of_eq_of_le (sum_eq_zero ?_) (Nat.zero_le _)
            intro r hr
            exact ite_eq_right fun h => hmem (by rw [h,Nat.mul_div_cancel_left _ hpos];exact hr)
        · rw [ite_eq_right he]
          exact (sum_eq_zero fun r _ => ite_eq_right
            (show m ≠ l*r from fun h => he ⟨r,h⟩)).le
      _ = (P.filter fun l => l ∣ m).card*(H^k*k.factorial) := by
        rw [←sum_filter,sum_const,smul_eq_mul]
      _ ≤ H*(k+1)*(H^k*k.factorial) := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [pow_succ,Nat.factorial_succ]; ring

theorem square_mass (hp : ∀ l ∈ P, l.Prime) (hb : ∀ l ∈ P, l ≤ x)
    (hx : x ≤ 2^H) (k : ℕ) :
    ∑ m ∈ box x k, (coeff P x k m)^2 ≤ (H^k*k.factorial)*P.card^k := by
  calc
    _ ≤ ∑ m ∈ box x k, H^k*k.factorial*coeff P x k m := by
      apply sum_le_sum
      intro m hm
      rw [sq]
      exact Nat.mul_le_mul_right _ (upper hp hx k hm)
    _ = _ := by rw [←mul_sum,mass (fun l hl => ⟨(hp l hl).pos,hb l hl⟩)]

end Route.Moment
end
