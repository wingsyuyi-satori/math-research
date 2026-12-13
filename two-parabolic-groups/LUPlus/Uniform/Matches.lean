module

public import LUPlus.Uniform.Form

@[expose] public section

/-!
# Multiplying congruence factors

No domain or field assumption is used. Factors need only commute with the
two given letters and with one another. Congruences are written on the right.
-/

namespace LU.Uniform

open LU.Simultaneous
open Polynomial
noncomputable section

variable {R : Type*} [Ring R] {x y : R} {u v : Word}

def parameter (x y : R) := x*y+y*x

theorem parameter_x (hx : x*x = 0) : Commute (parameter x y) x := by
  change (x*y+y*x)*x = x*(x*y+y*x)
  simp only [add_mul, mul_add, mul_assoc, hx, mul_zero, add_zero]
  rw [← mul_assoc x x, hx, zero_mul, zero_add]

theorem parameter_y (hy : y*y = 0) : Commute (parameter x y) y := by
  rw [show parameter x y = parameter y x by unfold parameter; rw [add_comm]]
  exact parameter_x hy

theorem poly_commute {z a : R} (h : Commute z a) (p : ℤ[X]) :
    Commute (atZ z p) a := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add]
    exact hp.add_left hr
  | monomial i k =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, atZ_C, atZ_X]
    exact (Int.cast_commute k a).mul_left (h.pow_left i)

theorem commutes_value {d : R} (h₁ : Commute d x) (h₂ : Commute d y) (w : Word) :
    Commute d (value x y w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons s w ih =>
    rw [value_cons]
    refine Commute.mul_right ?_ ih
    cases s
    · exact (Commute.one_right _).add_right h₁
    · exact (Commute.one_right _).sub_right h₁
    · exact (Commute.one_right _).add_right h₂
    · exact (Commute.one_right _).sub_right h₂

theorem factor_commutes (hx : x*x = 0) (hy : y*y = 0) (p : ℤ[X]) (w : Word) :
    Commute (atZ (parameter x y) p) (value x y w) :=
  commutes_value (poly_commute (parameter_x hx) p) (poly_commute (parameter_y hy) p) w

theorem step_inverse (hx : x*x = 0) (hy : y*y = 0) (s : Letter) :
    step x y s * step x y s.inv = 1 := by
  cases s <;> simp [step, Letter.inv, mul_add, add_mul, mul_sub, sub_mul, hx, hy]

theorem value_inverse (hx : x*x = 0) (hy : y*y = 0) (w : Word) :
    value x y w * value x y (invWord w) = 1 := by
  induction w with
  | nil => simp [invWord]
  | cons s w ih =>
    have hi : invWord (s :: w) = invWord w ++ [s.inv] := by simp [invWord]
    rw [hi, value_append, value_cons, value_cons, value_nil, mul_one,
      ← mul_assoc, mul_assoc (step x y s), ih, mul_one, step_inverse hx hy]

/-- Congruence to 1 modulo an integer polynomial evaluated at ab+ba. -/
def Matches (x y : R) (p : ℤ[X]) (w : Word) : Prop :=
  ∃ d : R, value x y w - 1 = d * atZ (parameter x y) p

theorem matches_linear (hx : x*x = 0) (hy : y*y = 0)
    {q : ℚ} (h : Vanish q u) : Matches x y (linear q) u := by
  obtain ⟨l,r,s,t⟩ := h
  obtain ⟨l,hl⟩ := linear_dvd l
  obtain ⟨r,hr⟩ := linear_dvd r
  obtain ⟨s,hs⟩ := linear_dvd s
  obtain ⟨t,ht⟩ := linear_dvd t
  let V := atZ (parameter x y)
  refine ⟨x*V l + y*V r + x*y*V s + y*x*V t,?_⟩
  rw [normal_form hx hy, hl, hr, hs, ht, mul_comm (linear q) l, mul_comm (linear q) r,
    mul_comm (linear q) s, mul_comm (linear q) t]
  simp only [normal, V, parameter, map_mul, add_mul, mul_assoc]
  abel

theorem Matches.conjugated {p : ℤ[X]} (hx : x*x = 0) (hy : y*y = 0)
    (h : Matches x y p u) (w : Word) : Matches x y p (conjugate w u) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨value x y w * (d * value x y (invWord w)), ?_⟩
  rw [conjugate, value_append, value_append]
  have h₁ : value x y w * value x y u * value x y (invWord w) - 1 =
      value x y w * (value x y u - 1) * value x y (invWord w) := by
    rw [mul_sub, mul_one, sub_mul, value_inverse hx hy]
  rw [h₁,hd]
  simp only [mul_assoc, (factor_commutes hx hy p (invWord w)).eq]

private theorem difference {X Y X' Y' p q d e : R}
    (hX : X*X'=1) (hY : Y*Y'=1) (hd : X-1=d*p) (he : Y-1=e*q)
    (h₁ : Commute p Y) (h₂ : Commute q X) (h₃ : Commute p q)
    (h₄ : Commute (p*q) X') (h₅ : Commute (p*q) Y') :
    X*Y*X'*Y' - 1 = ((d*e-e*d)*X'*Y')*(p*q) := by
  have ha : (X-1)*(Y-1) = d*e*(p*q) := by
    rw [hd, mul_assoc, (h₁.sub_right (Commute.one_right _)).eq, he, h₃.eq, mul_assoc,
      mul_assoc]
  have hb : (Y-1)*(X-1) = e*d*(p*q) := by
    rw [he, mul_assoc, (h₂.sub_right (Commute.one_right _)).eq, hd, mul_assoc, mul_assoc]
  have hc : X*Y - Y*X = (d*e-e*d)*(p*q) := by
    rw [sub_mul, ← ha, ← hb]
    noncomm_ring
  calc
    _ = (X*Y - Y*X)*X'*Y' := by
      rw [sub_mul, sub_mul, mul_assoc Y X X', hX, mul_one, hY]
    _ = _ := by
      rw [hc, mul_assoc _ (p*q) X', h₄.eq, ← mul_assoc, mul_assoc _ (p*q) Y',
        h₅.eq, ← mul_assoc]

theorem Matches.product {p q : ℤ[X]} (hx : x*x = 0) (hy : y*y = 0)
    (hu : Matches x y p u) (hv : Matches x y q v) : Matches x y (p*q) (comm u v) := by
  obtain ⟨d,hd⟩ := hu
  obtain ⟨e,he⟩ := hv
  have hcom (w : Word) := factor_commutes hx hy (p*q) w
  simp only [map_mul] at hcom
  have hpq : Commute (atZ (parameter x y) p) (atZ (parameter x y) q) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  refine ⟨((d*e-e*d)*value x y (invWord u))*value x y (invWord v), ?_⟩
  unfold Simultaneous.comm
  rw [value_append, value_append, value_append, map_mul]
  exact difference (value_inverse hx hy u) (value_inverse hx hy v) hd he
    (factor_commutes hx hy p v) (factor_commutes hx hy q u) hpq (hcom _) (hcom _)

end
end LU.Uniform
