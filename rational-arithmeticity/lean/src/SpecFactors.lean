module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.LinearCombination

@[expose] public section

-- Source module SpecFactors
section

namespace Route.Spec

open Finset

/-! Counting the factorizations of zero over a residue ring. -/

variable {q : ℕ} [NeZero q]

def multiples (q d : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun x => d ∣ x.val

theorem multiples_card {d : ℕ} (hd : d ∣ q) :
    (multiples q d).card ≤ q / d := by
  have hs : multiples q d ⊆ (range (q / d)).image (fun i => ((d * i : ℕ) : ZMod q)) := by
    intro x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    refine mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (a := d) ?_), ?_⟩
    · rw [← hi, Nat.mul_div_cancel' hd]
      exact x.val_lt
    · rw [← hi, ZMod.natCast_zmod_val]
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

def zeroTriples (q : ℕ) [NeZero q] : Finset (ZMod q × ZMod q × ZMod q) :=
  univ.filter fun x => x.1 * x.2.1 * x.2.2 = 0

def factorPairs (q : ℕ) : Finset (ℕ × ℕ) :=
  (q.divisors ×ˢ q.divisors).filter fun d => d.1 * d.2 ∣ q

def factorBox (q : ℕ) [NeZero q] (d : ℕ × ℕ) : Finset (ZMod q × ZMod q × ZMod q) :=
  multiples q d.1 ×ˢ (multiples q d.2 ×ˢ multiples q (q / (d.1 * d.2)))

theorem factorBox_card {d : ℕ × ℕ} (hd : d ∈ factorPairs q) :
    (factorBox q d).card ≤ q ^ 2 := by
  obtain ⟨hp,hdq⟩ := mem_filter.mp hd
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have had := (Nat.mem_divisors.mp ha).1
  have hbd := (Nat.mem_divisors.mp hb).1
  rw [factorBox,card_product,card_product]
  refine (Nat.mul_le_mul (multiples_card had) (Nat.mul_le_mul (multiples_card hbd)
    (multiples_card (Nat.div_dvd_of_dvd hdq)))).trans ?_
  rw [Nat.div_div_self hdq (NeZero.ne q)]
  apply le_of_eq
  calc
    _ = (d.1 * (q / d.1)) * (d.2 * (q / d.2)) := by ring
    _ = q ^ 2 := by rw [Nat.mul_div_cancel' had, Nat.mul_div_cancel' hbd, sq]

theorem zeroTriples_cover :
    zeroTriples q ⊆ (factorPairs q).biUnion (factorBox q) := by
  rintro ⟨s,u,v⟩ hx
  have hh : q ∣ s.val * u.val * v.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_mul]
    simpa only [ZMod.natCast_zmod_val] using (mem_filter.mp hx).2
  obtain ⟨ab,c,hab,hc,hq⟩ := exists_dvd_and_dvd_of_dvd_mul hh
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hab
  have hp : a * b ∣ q := ⟨c,hq⟩
  have hd : (a,b) ∈ factorPairs q :=
    mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hp,NeZero.ne q⟩,
       Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hp,NeZero.ne q⟩⟩,hp⟩
  have hdv : q / (a*b) = c := Nat.mul_left_cancel (Nat.pos_of_dvd_of_pos hp (NeZero.pos q))
    ((Nat.mul_div_cancel' hp).trans hq)
  refine mem_biUnion.mpr ⟨(a,b),hd,?_⟩
  simp [factorBox,multiples,ha,hb,hdv,hc]

theorem zeroTriples_card (q : ℕ) [NeZero q] :
    (zeroTriples q).card ≤ q.divisors.card ^ 2 * q ^ 2 := by
  have hp : (factorPairs q).card ≤ q.divisors.card ^ 2 := by
    rw [sq,←card_product]
    exact card_le_card (filter_subset _ _)
  exact (card_le_card zeroTriples_cover).trans
    ((card_biUnion_le_card_mul _ _ _ (fun _ h => factorBox_card h)).trans
      (Nat.mul_le_mul_right _ hp))

theorem annihilator_card (a b : ZMod q) :
    (univ.filter fun t : ZMod q => a*t = 0 ∧ b*t = 0).card ≤
      Nat.gcd q (Nat.gcd a.val b.val) := by
  let d := Nat.gcd q (Nat.gcd a.val b.val)
  have hd : d ∣ q := Nat.gcd_dvd_left _ _
  have hs : (univ.filter fun t : ZMod q => a*t = 0 ∧ b*t = 0) ⊆ multiples q (q/d) := by
    intro t ht
    obtain ⟨ha,hb⟩ := (mem_filter.mp ht).2
    have mulzero (x : ZMod q) (h : x*t = 0) : q ∣ x.val * t.val := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val,h]
    refine mem_filter.mpr ⟨mem_univ _, (Nat.div_dvd_iff_dvd_mul hd
      (Nat.pos_of_dvd_of_pos hd (NeZero.pos q))).mpr ?_⟩
    unfold d
    rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right _ _) (Nat.dvd_gcd (mulzero a ha) (mulzero b hb))
  exact (card_le_card hs).trans ((multiples_card (Nat.div_dvd_of_dvd hd)).trans
    (Nat.div_div_self hd (NeZero.ne q)).le)

end Route.Spec
end

-- Source module SpecEnergy
section

/-! The additive energy of the graph of inversion over arbitrary residue rings. -/

namespace Route.Spec

open Finset

abbrev UnitPair (q : ℕ) := (ZMod q)ˣ × (ZMod q)ˣ

variable {q : ℕ} [NeZero q]

def pairValue (x : UnitPair q) : ZMod q × ZMod q :=
  (↑x.1 + ↑x.2, ↑(x.1⁻¹) + ↑(x.2⁻¹))

def collisions (q : ℕ) [NeZero q] : Finset (UnitPair q × UnitPair q) :=
  univ.filter fun p => pairValue p.1 = pairValue p.2

def encode (p : UnitPair q × UnitPair q) : ZMod q × ZMod q × ZMod q :=
  (↑p.1.1 + ↑p.1.2, ↑p.2.1 - ↑p.1.1, ↑p.2.1 - ↑p.1.2)

omit [NeZero q] in
theorem inverse_sum (x y : (ZMod q)ˣ) :
    (↑(x⁻¹) + ↑(y⁻¹)) * ((x : ZMod q) * ↑y) = ↑x + ↑y := by
  calc
    _ = ↑(x⁻¹) * (x : ZMod q) * ↑y + ↑(y⁻¹) * (y : ZMod q) * ↑x := by ring
    _ = _ := by rw [Units.inv_mul, Units.inv_mul, one_mul, one_mul, add_comm]

theorem encode_maps {p : UnitPair q × UnitPair q} (hp : p ∈ collisions q) :
    encode p ∈ zeroTriples q := by
  obtain ⟨⟨x,y⟩,z,w⟩ := p
  have he := (mem_filter.mp hp).2
  simp only [pairValue,Prod.mk.injEq] at he
  obtain ⟨hs,hi⟩ := he
  have hz : ((z : ZMod q) - (x : ZMod q)) * ((z : ZMod q) - (y : ZMod q)) = x.val * y.val - z.val * w.val := by
    calc
      _ = (z : ZMod q) * ((z : ZMod q) - ((x : ZMod q) + (y : ZMod q))) + x.val * y.val := by ring
      _ = _ := by rw [hs]; ring
  have ht : ((x : ZMod q) + (y : ZMod q)) * (x.val * y.val) = ((x : ZMod q) + (y : ZMod q)) * (z.val * w.val) := by
    calc
      _ = ((z⁻¹).val + (w⁻¹).val) * (z.val * w.val) * (x.val * y.val) := by rw [inverse_sum,hs]
      _ = ((x⁻¹).val + (y⁻¹).val) * (x.val * y.val) * (z.val * w.val) := by rw [hi]; ring
      _ = _ := by rw [inverse_sum]
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp only [encode]
  rw [mul_assoc,hz,mul_sub,ht,sub_self]

theorem double_fiber (a : ZMod q) :
    (univ.filter fun x : ZMod q => 2*x = a).card ≤ 2 := by
  by_cases h : ∃ y : ZMod q, 2*y = a
  · obtain ⟨y,hy⟩ := h
    refine (card_le_card_of_injOn (fun x : ZMod q => x-y) ?_ ?_).trans
      ((annihilator_card (2:ZMod q) 0).trans ?_)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,by rw [mul_sub, (mem_filter.mp hx).2, hy,sub_self],
        zero_mul _⟩
    · intro x _ z _ he
      exact sub_left_inj.mp he
    · rw [ZMod.val_zero, Nat.gcd_zero_right, ← Nat.cast_two, ZMod.val_natCast,
        Nat.gcd_comm, ← Nat.gcd_rec q 2]
      exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  · have he : (univ.filter fun x : ZMod q => 2*x = a) = ∅ := by
      ext y
      simp [show 2*y ≠ a from fun h' => h ⟨y,h'⟩]
    rw [he,card_empty]
    decide

theorem encode_fiber (b : ZMod q × ZMod q × ZMod q) :
    ((collisions q).filter fun p => encode p = b).card ≤ 2 := by
  refine (card_le_card_of_injOn (fun p : UnitPair q × UnitPair q => (p.2.1 : ZMod q))
    ?_ ?_).trans (double_fiber (b.1+b.2.1+b.2.2))
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (mem_filter.mp hp).2]
    simp only [encode]
    ring
  · rintro ⟨⟨x,y⟩,z,w⟩ hp ⟨⟨x',y'⟩,z',w'⟩ hp' hz
    change (z : ZMod q) = ↑z' at hz
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    obtain ⟨h',hb'⟩ := mem_filter.mp hp'
    have hcp := hb.trans hb'.symm
    have he := (mem_filter.mp h).2
    have he' := (mem_filter.mp h').2
    simp only [encode,pairValue,Prod.mk.injEq] at hcp he he'
    have hx : x = x' := Units.ext (sub_right_inj.mp
      (hz ▸ hcp.2.1))
    have hy : y = y' := Units.ext (sub_right_inj.mp
      (hz ▸ hcp.2.2))
    have hzw : (z : ZMod q) + ↑w = ↑z' + ↑w' := he.1.symm.trans (hcp.1.trans he'.1)
    rw [hz] at hzw
    exact Prod.ext (Prod.ext hx hy) (Prod.ext (Units.ext hz) (Units.ext (add_left_cancel hzw)))

theorem collisions_card (q : ℕ) [NeZero q] :
    (collisions q).card ≤ 2 * (q.divisors.card ^ 2 * q ^ 2) := by
  have hs : (collisions q).image encode ⊆ zeroTriples q := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact encode_maps hp
  exact (card_le_mul_card_image (f := encode) (collisions q) 2 (fun b _ => encode_fiber b)).trans
    (Nat.mul_le_mul_left _ ((card_le_card hs).trans (zeroTriples_card q)))

end Route.Spec
end

-- Source module SpecFourth
section

/-! The exact fourth moment over both frequencies. -/

noncomputable section
namespace Route.Spec

open Finset ZMod
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

def kloost (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, stdAddChar (a * x.val + b * (x⁻¹).val)

def phase (v t : ZMod q × ZMod q) : ℂ :=
  stdAddChar (v.1 * t.1 + v.2 * t.2)

theorem phase_neg (v t : ZMod q × ZMod q) :
    phase v (-t) = conj (phase v t) := by
  simp only [phase, Prod.fst_neg,Prod.snd_neg,mul_neg,← neg_add,AddChar.map_neg_eq_conj]

theorem phase_add (v r t : ZMod q × ZMod q) :
    phase v (r+t) = phase v r * phase v t := by
  unfold phase
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add]
  ring

theorem phase_sum (r t : ZMod q × ZMod q) :
    ∑ v : ZMod q × ZMod q, phase v (r-t) = if r = t then (q:ℂ)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [phase,Prod.fst_sub,Prod.snd_sub,AddChar.map_add_eq_mul,← mul_sum,← sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card,sub_eq_zero]
  by_cases h₁ : r.1 = t.1 <;> by_cases h₂ : r.2 = t.2 <;>
    simp [Prod.ext_iff,h₁,h₂,sq]

theorem kloost_square (v : ZMod q × ZMod q) :
    kloost v.1 v.2 ^ 2 = ∑ t : UnitPair q, phase v (pairValue t) := by
  rw [sq, Fintype.sum_prod_type]
  simp only [kloost, sum_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  unfold phase
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [pairValue]
  ring

theorem fourth_product (v : ZMod q × ZMod q) :
    ((‖kloost v.1 v.2‖ ^ 4 : ℝ) : ℂ) =
      ∑ p : UnitPair q × UnitPair q, phase v (pairValue p.1 - pairValue p.2) := by
  have h (z : ℂ) : ((‖z‖ ^ 4 : ℝ) : ℂ) = z ^ 2 * conj (z ^ 2) := by
    rw [Complex.mul_conj', norm_pow, Complex.ofReal_pow, Complex.ofReal_pow]
    ring
  rw [h,kloost_square,map_sum,sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [mul_sum,sub_eq_add_neg,phase_add,phase_neg]

theorem fourth_moment_complex (q : ℕ) [NeZero q] :
    (∑ v : ZMod q × ZMod q, ((‖kloost v.1 v.2‖ ^ 4 : ℝ) : ℂ)) =
      (collisions q).card * (q:ℂ) ^ 2 := by
  simp only [fourth_product]
  rw [sum_comm]
  simp only [phase_sum]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem fourth_moment (q : ℕ) [NeZero q] :
    (∑ v : ZMod q × ZMod q, ‖kloost v.1 v.2‖ ^ 4) =
      (collisions q).card * (q:ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
    using fourth_moment_complex q

theorem fourth_moment_bound (q : ℕ) [NeZero q] :
    (∑ v : ZMod q × ZMod q, ‖kloost v.1 v.2‖ ^ 4) ≤
      2 * (q.divisors.card : ℝ) ^ 2 * (q:ℝ) ^ 4 := by
  rw [fourth_moment]
  have he : ((collisions q).card:ℝ) ≤ 2 * ((q.divisors.card : ℝ) ^ 2 * (q:ℝ) ^ 2) := by
    exact_mod_cast collisions_card q
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg (q:ℝ))).trans_eq (by ring)

end Route.Spec
end
end

-- Source module SpecOrbit
section

/-! Scaling a frequency pair by units, including the common divisor loss. -/

noncomputable section
namespace Route.Spec

open Finset ZMod

variable {q : ℕ} [NeZero q]

def freqD (a b : ZMod q) := Nat.gcd q (Nat.gcd a.val b.val)

def scaled (a b : ZMod q) (t : (ZMod q)ˣ) : ZMod q × ZMod q :=
  (a*t.val,b*(t⁻¹).val)

theorem kloost_scale (a b : ZMod q) (t : (ZMod q)ˣ) :
    kloost (scaled a b t).1 (scaled a b t).2 = kloost a b := by
  unfold kloost
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ ?_
  intro x
  change stdAddChar (a*t.val*x.val + b*(t⁻¹).val*(x⁻¹).val) =
    stdAddChar (a * (t*x).val + b * ((t*x)⁻¹).val)
  rw [mul_inv_rev,Units.val_mul,Units.val_mul]
  congr 1
  ring

omit [NeZero q] in
theorem scale_difference {a b : ZMod q} {u v : (ZMod q)ˣ}
    (he : scaled a b u = scaled a b v) :
    a * (u.val - v.val) = 0 ∧ b * (u.val - v.val) = 0 := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  refine ⟨by rw [mul_sub,ha,sub_self],?_⟩
  have h (x y : (ZMod q)ˣ) : b*(x⁻¹).val*(x.val*y.val) = b*y.val := by
    rw [←mul_assoc,mul_assoc b,Units.inv_mul,mul_one]
  rw [mul_sub,←h v u,←h u v,hb,mul_comm u.val v.val,sub_self]

theorem scale_fiber (a b : ZMod q) (w : ZMod q × ZMod q)
    (hw : w ∈ univ.image (scaled a b)) :
    (univ.filter fun t : (ZMod q)ˣ => scaled a b t = w).card ≤ freqD a b := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hw
  refine (card_le_card_of_injOn (fun u : (ZMod q)ˣ => u.val - v.val) ?_ ?_).trans
    (annihilator_card a b)
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,scale_difference (mem_filter.mp hu).2⟩
  · intro x _ y _ h
    exact Units.ext (sub_left_inj.mp h)

theorem orbit_size (a b : ZMod q) :
    q ≤ q.divisors.card * (freqD a b * (univ.image (scaled a b)).card) := by
  have hf : q.totient ≤ freqD a b * (univ.image (scaled a b)).card := by
    rw [← ZMod.card_units_eq_totient,←card_univ]
    exact card_le_mul_card_image _ _ (scale_fiber a b)
  have hq : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ n ∈ q.divisors, n.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := by
        refine sum_le_sum fun n hn => ?_
        exact Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos q))
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hn))
      _ = _ := by rw [sum_const,smul_eq_mul]
  exact hq.trans (Nat.mul_le_mul_left _ hf)

theorem orbit_moment (a b : ZMod q) :
    ((univ.image (scaled a b)).card:ℝ) * ‖kloost a b‖ ^ 4 ≤
      2 * (q.divisors.card : ℝ) ^ 2 * (q:ℝ) ^ 4 := by
  calc
    _ = ∑ _ ∈ univ.image (scaled a b), ‖kloost a b‖ ^ 4 := by
      rw [sum_const, nsmul_eq_mul]
    _ = ∑ w ∈ univ.image (scaled a b), ‖kloost w.1 w.2‖ ^ 4 := by
      apply sum_congr rfl
      intro w hw
      obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      rw [kloost_scale]
    _ ≤ ∑ w : ZMod q × ZMod q, ‖kloost w.1 w.2‖ ^ 4 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := fourth_moment_bound q

theorem kloost_fourth (a b : ZMod q) :
    ‖kloost a b‖ ^ 4 ≤
      2 * (q:ℝ)^3 * (q.divisors.card:ℝ)^3 * (freqD a b:ℝ) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ho : (q:ℝ) ≤ (q.divisors.card:ℝ) *
      ((freqD a b:ℝ) * ((univ.image (scaled a b)).card:ℝ)) := by
    exact_mod_cast orbit_size a b
  apply le_of_mul_le_mul_left _ hq
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right ho (by positivity : 0 ≤ ‖kloost a b‖^4)
    _ = (q.divisors.card:ℝ) * (freqD a b:ℝ) *
        (((univ.image (scaled a b)).card:ℝ) * ‖kloost a b‖ ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (orbit_moment a b)
        (by positivity : 0 ≤ (q.divisors.card:ℝ) * (freqD a b:ℝ))
    _ = _ := by ring

end Route.Spec
end
end

-- Source module SpecMobius
section

/-! Fractional linear graphs modulo arbitrary moduli. A nonunit leading
coefficient is allowed. This avoids separating the factors common to
the congruence level and a matrix entry. -/

noncomputable section
namespace Route.Spec

open Finset

structure Mobius (q H : ℕ) where
  a : ZMod q
  d : ZMod q
  k : ZMod q
  valid : IsUnit (a*d + (H:ZMod q)*k)

variable {q H : ℕ} (C : Mobius q H)

def lhs (x : ZMod q) := (H:ZMod q)*x + C.a
def rhs (y : ZMod q) := (H:ZMod q)*y + C.d

abbrev MobPoint := {z : ZMod q × ZMod q // lhs C z.1 * z.2 + C.d * z.1 = C.k}

theorem mob_product (x : MobPoint C) :
    lhs C x.val.1 * rhs C x.val.2 = C.a*C.d + (H:ZMod q)*C.k := by
  have he := x.property
  unfold lhs at he
  unfold lhs rhs
  linear_combination (H:ZMod q)*he

theorem mob_unit (x : MobPoint C) : IsUnit (lhs C x.val.1) := by
  have ht := C.valid
  rw [←mob_product C x] at ht
  exact isUnit_of_mul_isUnit_left ht

theorem mob_difference (x y : MobPoint C) :
    (x.val.2 - y.val.2) * (lhs C x.val.1 * lhs C y.val.1) =
    (y.val.1 - x.val.1) * (C.a*C.d + (H:ZMod q)*C.k) := by
  have hz : (x.val.2 - y.val.2) * lhs C x.val.1 =
      (y.val.1 - x.val.1) * rhs C y.val.2 := by
    have he := x.property.trans y.property.symm
    unfold lhs at he
    unfold lhs rhs
    linear_combination he
  rw [← mul_assoc,hz,mul_assoc, mul_comm (rhs _ _),mob_product]

theorem mobPoint_ext {x y : MobPoint C} (h : x.val.1 = y.val.1) : x = y := by
  apply Subtype.ext
  refine Prod.ext h ((mob_unit C x).mul_left_cancel ?_)
  have he := x.property.trans y.property.symm
  rw [h] at he ⊢
  exact add_right_cancel he

theorem mobPoint_ext_snd {x y : MobPoint C} (h : x.val.2 = y.val.2) : x = y := by
  have ht := mob_difference C x y
  rw [h,sub_self,zero_mul] at ht
  exact mobPoint_ext C (sub_eq_zero.mp (C.valid.mul_right_cancel (ht.symm.trans
    (zero_mul _).symm))).symm

theorem mob_identity (x y z w : MobPoint C)
    (hx : x.val.1 + y.val.1 = z.val.1 + w.val.1)
    (hy : x.val.2 + y.val.2 = z.val.2 + w.val.2) :
    ((H:ZMod q)*((H:ZMod q)*(x.val.1+y.val.1)+2*C.a)) *
      (z.val.1 - x.val.1) * (z.val.1 - y.val.1) = 0 := by
  have hh : z.val.1 - x.val.1 = y.val.1 - w.val.1 := by linear_combination -hx
  have hh' : x.val.2 - z.val.2 = w.val.2 - y.val.2 := by linear_combination hy
  let u := C.a*C.d + (H:ZMod q)*C.k
  have he : (z.val.1-x.val.1)*u*(lhs C w.val.1 * lhs C y.val.1) =
      (z.val.1-x.val.1)*u*(lhs C x.val.1 * lhs C z.val.1) := by
    conv_lhs => rw [show (z.val.1-x.val.1)*u = _ from (mob_difference C x z).symm,hh']
    conv_rhs => rw [hh,show (y.val.1-w.val.1)*u = _ from (mob_difference C w y).symm]
    ring
  have hw : w.val.1 = x.val.1 + y.val.1 - z.val.1 := by rw [hx]; ring
  rw [hw] at he
  unfold lhs at he
  apply C.valid.mul_right_cancel
  change _ * u = 0 * u
  linear_combination -he

end Route.Spec
end
end

-- Source module SpecMobEnergy
section

/-! Common-denominator energy bound for arbitrary integral levels. -/

noncomputable section
namespace Route.Spec

open Finset

variable {q H : ℕ} [NeZero q]

theorem scalar_fiber (b : ZMod q) (D : ℕ) (hD : 0 < D) :
    (univ.filter fun x : ZMod q => (D:ZMod q)*x = b).card ≤ D := by
  by_cases h : ∃ y : ZMod q, (D:ZMod q)*y = b
  · obtain ⟨y,hy⟩ := h
    refine (card_le_card_of_injOn (fun x : ZMod q => x-y) ?_ ?_).trans
      ((annihilator_card (D:ZMod q) 0).trans ?_)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,by rw [mul_sub, (mem_filter.mp hx).2, hy,sub_self],
        zero_mul _⟩
    · intro x _ z _ he
      exact sub_left_inj.mp he
    · rw [ZMod.val_zero, Nat.gcd_zero_right, ZMod.val_natCast,
        Nat.gcd_comm, ← Nat.gcd_rec q D]
      exact Nat.le_of_dvd hD (Nat.gcd_dvd_right _ _)
  · have he : (univ.filter fun x : ZMod q => (D:ZMod q)*x = b) = ∅ := by
      ext y
      simp [show (D:ZMod q)*y ≠ b from fun h' => h ⟨y,h'⟩]
    rw [he,card_empty]
    exact hD.le

variable (C : Mobius q H)

abbrev MobPair := MobPoint C × MobPoint C

def mobSum (x : MobPair C) := x.1.val + x.2.val

def mobCollisions : Finset (MobPair C × MobPair C) :=
  univ.filter fun p => mobSum C p.1 = mobSum C p.2

def mobEncode (p : MobPair C × MobPair C) : ZMod q × ZMod q × ZMod q :=
  ((H:ZMod q)*((H:ZMod q)*(p.1.1.val.1+p.1.2.val.1)+2*C.a),
    p.2.1.val.1-p.1.1.val.1,p.2.1.val.1-p.1.2.val.1)

theorem mobEncode_maps {p : MobPair C × MobPair C} (hp : p ∈ mobCollisions C) :
    mobEncode C p ∈ zeroTriples q := by
  have he := (mem_filter.mp hp).2
  exact mem_filter.mpr ⟨mem_univ _,mob_identity C p.1.1 p.1.2 p.2.1 p.2.2
    (congrArg Prod.fst he) (congrArg Prod.snd he)⟩

theorem mobEncode_fiber (hH : H ≠ 0) (b : ZMod q × ZMod q × ZMod q) :
    ((mobCollisions C).filter fun p => mobEncode C p = b).card ≤ 2*H^2 := by
  refine (card_le_card_of_injOn (fun p : MobPair C × MobPair C => p.2.1.val.1)
    ?_ ?_).trans (scalar_fiber (b.1+(H:ZMod q)^2*(b.2.1+b.2.2)-2*(H:ZMod q)*C.a)
      (2*H^2) (by positivity))
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (mem_filter.mp hp).2]
    simp only [mobEncode,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rintro ⟨⟨x,y⟩,z,w⟩ hp ⟨⟨x',y'⟩,z',w'⟩ hp' hz
    change z.val.1 = z'.val.1 at hz
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    obtain ⟨h',hb'⟩ := mem_filter.mp hp'
    have hcp := hb.trans hb'.symm
    have he := (mem_filter.mp h).2
    have he' := (mem_filter.mp h').2
    simp only [mobEncode,mobSum,Prod.mk.injEq] at hcp he he'
    have hz' := mobPoint_ext C hz
    have hx : x = x' := mobPoint_ext C (sub_right_inj.mp (hz ▸ hcp.2.1))
    have hy : y = y' := mobPoint_ext C (sub_right_inj.mp (hz ▸ hcp.2.2))
    rw [hx,hy,hz',he'] at he
    exact Prod.ext (Prod.ext hx hy) (Prod.ext hz' (Subtype.ext (add_left_cancel he.symm)))

theorem mobCollisions_card (hH : H ≠ 0) :
    (mobCollisions C).card ≤ 2 * H^2 * (q.divisors.card ^ 2 * q ^ 2) := by
  have hs : (mobCollisions C).image (mobEncode C) ⊆ zeroTriples q := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact mobEncode_maps C hp
  exact (card_le_mul_card_image (f := mobEncode C) (mobCollisions C) _
      (fun b _ => mobEncode_fiber C hH b)).trans
    (Nat.mul_le_mul_left _ ((card_le_card hs).trans (zeroTriples_card q)))

end Route.Spec
end
end
