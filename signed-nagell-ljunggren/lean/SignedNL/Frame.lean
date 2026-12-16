import SignedNL.Diagonal
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Elementary algebra of the integral fifth cyclotomic ring. The integral
power basis, evaluation property and principal ideal property are supplied
by Mathlib in Realization. -/
namespace SignedNL
variable {O : Type} [CommRing O]

def F (z : O) := z^4 + z^3 + z^2 + z + 1

def block (z : O) (a b c d : ℤ) : O :=
  (a : O) + b*z + c*z^2 + d*z^3

structure Frame (O : Type) [CommRing O] where
  z : O
  rel : F z = 0
  span : ∀ v : O, ∃ a b c d : ℤ, v = block z a b c d
  indep : ∀ {a b c d : ℤ}, block z a b c d = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
  lift : ∀ {R : Type} [CommRing R] (r : R), F r = 0 → ∃ e : O →+* R, e z = r

namespace Frame
variable (P : Frame O)
theorem eq_zero : P.z^4 + P.z^3 + P.z^2 + P.z + 1 = 0 := P.rel

@[simp] theorem fifth : P.z^5 = 1 := by
  linear_combination (P.z - 1) * P.eq_zero

theorem zUnit : IsUnit P.z :=
  by
    have e : P.z * P.z^4 = 1 := by rw [← pow_succ', P.fifth]
    exact ⟨⟨P.z, P.z^4, e, (mul_comm _ _).trans e⟩, rfl⟩

theorem coord_eq {a b c d a' b' c' d' : ℤ}
    (h : block P.z a b c d = block P.z a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have e : block P.z (a-a') (b-b') (c-c') (d-d') = 0 := by
    unfold block at *
    push_cast
    linear_combination h
  have := P.indep e
  omega

theorem sq_rel : F (P.z ^ 2) = 0 := by
  unfold F
  linear_combination (P.z^4-P.z^3+P.z^2-P.z+1)*P.eq_zero

noncomputable def σ : O →+* O := (P.lift _ P.sq_rel).choose

@[simp] theorem sigma_z : P.σ P.z = P.z^2 := (P.lift _ P.sq_rel).choose_spec

noncomputable def bar : O →+* O := P.σ.comp P.σ

@[simp] theorem bar_z : P.bar P.z = P.z^4 := by
  simp [bar, ← pow_mul]

@[simp] theorem sigma_square (v : O) : P.σ (P.σ v) = P.bar v := rfl

@[simp] theorem bar_bar (v : O) : P.bar (P.bar v) = v := by
  have e : P.bar (P.bar P.z) = P.z := by
    rw [P.bar_z, map_pow, P.bar_z, ← pow_mul, show 4 * 4 = 5*3+1 by decide,
      pow_succ, pow_mul, P.fifth, one_pow, one_mul]
  obtain ⟨a,b,c,d,rfl⟩ := P.span v
  simp only [block, map_add, map_intCast, map_mul, map_pow, e]

theorem bar_sigma (v : O) : P.bar (P.σ v) = P.σ (P.bar v) := rfl

theorem real_mod_five : ∃ e : O →+* ZMod 5, e P.z = 1 ∧ ∀ v, e (P.bar v) = e v := by
  obtain ⟨e,he⟩ := P.lift (1 : ZMod 5) (by decide)
  refine ⟨e,he,fun v => ?_⟩
  obtain ⟨a,b,c,d,rfl⟩ := P.span v
  simp [block, he]

theorem proj {x a : ℤ} {b : O}
    (h : (x:O) - P.z = ((a:O)-P.z)*b^5) : FifthCondition x a := by
  intro m hm r hr
  have : NeZero m := ⟨hm.ne'⟩
  have hf : F (r:ZMod m) = 0 := by
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd (phi5 r) m).mpr hr
    simpa [F, phi5] using ht
  obtain ⟨e,he⟩ := P.lift _ hf
  have eq := congrArg e h
  simp only [map_sub, map_intCast, he, map_mul, map_pow] at eq
  refine ⟨(e b).val, (ZMod.intCast_eq_intCast_iff _ _ m).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination eq
end Frame
end SignedNL
