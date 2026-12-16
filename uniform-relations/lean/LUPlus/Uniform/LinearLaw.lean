module

public import LUPlus.Uniform.SingleTest
public import LUPlus.Simultaneous.Tower

@[expose] public section

/-!
# Lifting a law to a power of the constraint at linear cost

The iteration works inside the given ring. Sandwiched between two copies
of y, conjugation of 1+y multiplies the two previous error factors.
No inversion of a scalar and no characteristic assumption is needed.
-/

namespace LU.Uniform
open LU.Simultaneous Polynomial
universe u
noncomputable section

variable {R : Type*} [Ring R] {x y z g h : R} {v : Word}

private def Sandwich (y z : R) (n : ℕ) (g : R) : Prop :=
  ∃ a : R, y*g*y = a*y*z^n

private theorem first_sandwich (hy : y*y = 0) (hc : Commute z y)
    {a : R} (ha : g - 1 = a*z) : Sandwich y z 1 g := by
  refine ⟨y*a, ?_⟩
  rw [← sub_add_cancel g 1, ha, mul_add, mul_one, add_mul, hy, add_zero, pow_one]
  simp only [mul_assoc, hc.eq]

private theorem double_sandwich {n : ℕ} (hy : y*y = 0)
    (hc : Commute z y) (hh : Commute z h)
    (hg₀ : Sandwich y z n g) (hh₀ : Sandwich y z n h) :
    Sandwich y z (n+n) (1+g*y*h) ∧ Sandwich y z (n+n) (1-g*y*h) := by
  obtain ⟨a,ha⟩ := hg₀
  obtain ⟨b,hb⟩ := hh₀
  have ht : y*(g*y*h)*y = a*b*y*z^(n+n) := by
    calc
      _ = (y*g*y)*(h*y) := by simp only [mul_assoc]
      _ = a*y*(h*y)*z^n := by
        rw [ha, mul_assoc (a*y), ((hh.mul_right hc).pow_left n).eq,
          ← mul_assoc]
      _ = a*(y*h*y)*z^n := by simp only [mul_assoc]
      _ = _ := by rw [hb, pow_add]; simp only [mul_assoc]
  exact ⟨⟨a*b,by rw [mul_add, mul_one, add_mul, hy, zero_add, ht]⟩,
    ⟨-(a*b),by rw [mul_sub, mul_one, sub_mul, hy, zero_sub, ht, neg_mul, neg_mul]⟩⟩

private theorem conjugated_b (hx : x*x = 0) (hy : y*y = 0) (v : Word) :
    value x y (conjugate v [.b]) = 1 + value x y v * y * value x y (invWord v) ∧
    value x y (invWord (conjugate v [.b])) =
      1 - value x y v * y * value x y (invWord v) := by
  have hr : invWord (conjugate v [.b]) = conjugate v [.bi] := by
    rw [conjugate, invWord_append, invWord_append, invWord_invWord,
      ← List.append_assoc]
    rfl
  rw [hr]
  simp only [conjugate, value_append, value_cons, value_nil, mul_one, step,
    mul_add, mul_sub, add_mul, sub_mul, value_inverse hx hy, and_self]

private theorem tower_sandwich {p : ℤ[X]} (hx : x*x = 0) (hy : y*y = 0)
    (hv : Matches x y p v) (n : ℕ) :
    Sandwich y (atZ (parameter x y) p) (2^n) (value x y (tower v n)) ∧
    Sandwich y (atZ (parameter x y) p) (2^n) (value x y (invWord (tower v n))) := by
  have hc := poly_commute (parameter_y (x:=x) hy) p
  induction n with
  | zero =>
    obtain ⟨a,ha⟩ := hv
    have hi : value x y (invWord v) - 1 =
        -(value x y (invWord v)*a) * atZ (parameter x y) p := by
      rw [neg_mul, mul_assoc, ← ha, mul_sub, mul_one]
      have hi' := value_inverse hx hy (invWord v)
      rw [invWord_invWord] at hi'
      rw [hi', neg_sub]
    rw [tower, pow_zero]
    exact ⟨first_sandwich hy hc ha,first_sandwich hy hc hi⟩
  | succ n ih =>
    have h := conjugated_b hx hy (tower v n)
    rw [tower, h.1, h.2, pow_succ, mul_two]
    exact double_sandwich hy hc (factor_commutes hx hy p _) ih.1 ih.2

theorem close_law {p : ℤ[X]} (hx : x*x = 0) (hy : y*y = 0)
    (hv : Matches x y p v) (n : ℕ) (hz : (atZ (parameter x y) p)^(2^n) = 0) :
    value x y (closeTower v n) = 1 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := tower_sandwich hx hy hv n
  rw [hz,mul_zero] at ha hb
  have hc : value x y (tower v (n+1)) * value x y [.b] =
      value x y [.b] * value x y (tower v (n+1)) := by
    rw [tower, (conjugated_b hx hy _).1, value_cons, value_nil, mul_one, step]
    have he : value x y (tower v n) * y * value x y (invWord (tower v n)) * y = 0 := by
      rw [mul_assoc, mul_assoc, ← mul_assoc y, hb, mul_zero]
    have he' : y * (value x y (tower v n) * y * value x y (invWord (tower v n))) = 0 := by
      rw [← mul_assoc, ← mul_assoc, ha, zero_mul]
    simp only [add_mul, mul_add, one_mul, mul_one, he, he', add_zero]
    abel
  unfold closeTower Simultaneous.comm
  rw [value_append, value_append, value_append, hc, mul_assoc (value x y [.b]),
    value_inverse hx hy, mul_one, value_inverse hx hy]

/-- Explicit lifting cost for any given nonempty reduced law. -/
theorem lift_linear {p : ℤ[X]} (hp : p ≠ 0)
    (hv : Reduced v) (hne : v ≠ []) (hd : DividesCoeffs p v)
    (m : ℕ) (hm : 0 < m) :
    ∃ w : Word, Framed .a .bi w ∧ w.length ≤ 8*(v.length+5)*m ∧
      DividesCoeffs (p^m) w := by
  obtain ⟨t,ht,hf⟩ := frame .a hv hne
  obtain ⟨n,hn,hlt⟩ := dyadic m hm
  refine ⟨_,close_framed hf n,?_,(universal_iff_coeffs _ (pow_ne_zero m hp) _).mp ?_⟩
  · rw [close_length]
    simp only [conjugate, List.length_append, invWord_length, ht]
    rw [show 2 + v.length + 2 + 1 = v.length+5 by omega]
    calc
      _ ≤ 4*(2*m)*(v.length+5) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlt.le)
      _ = _ := by ring
  · intro T inst x y hx hy he
    rw [map_pow] at he
    have h : Matches x y p v :=
      matches_coefficients hx hy hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    apply close_law hx hy (h.conjugated hx hy t) n
    exact pow_eq_zero_of_le hn he

/-- A fixed integral polynomial satisfying the root criterion has universal
laws of length at most a fixed constant times the required order. -/
theorem polynomial_linear (p : ℤ[X]) (hp : p ≠ 0) (h : ∀ z : ℂ, atZ z p = 0 → Related z) :
    ∃ C₀ : ℕ, ∀ m : ℕ, 0 < m → ∃ w : Word, Framed .a .bi w ∧ w.length ≤ C₀*m ∧
      ∀ {R : Type u} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        (atZ (x*y+y*x) p)^m = 0 → value x y w = 1 := by
  obtain ⟨v,hv,hne,hu⟩ := polynomial_law.{0} p hp h
  refine ⟨8*(v.length+5),?_⟩
  intro m hm
  obtain ⟨w,hw,hl,hd⟩ := lift_linear hp hv hne ((universal_iff_coeffs p hp v).mp hu) m hm
  refine ⟨w,hw,hl,?_⟩
  intro R inst x y hx hy he
  exact hd.law x y hx hy (by rw [map_pow,he])

end
end LU.Uniform
