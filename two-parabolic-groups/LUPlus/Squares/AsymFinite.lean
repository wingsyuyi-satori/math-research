module

public import LUPlus.Squares.AsymBase

@[expose] public section

/-!
# Two finite inequalities for the asymmetric triple

Both tables are checked by reduction. No bound on the exponents in
the original word is imposed.
-/

namespace LU.Squares.Asym

private def smallCheck (j r : ℤ) : Prop :=
  let l := -8*(j+1)-(r+6)^2-40
  |(r+13)*j+10| ≤ |j|+2 → 4 ∣ l → j^2 ≤ |j^2*l-64*j-16|

private instance (j r : ℤ) : Decidable (smallCheck j r) := by
  unfold smallCheck
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem smallTable :
    ∀ i : Fin 39, ∀ k : Fin 55, smallCheck ((i.val:ℤ)-19) ((k.val:ℤ)-27) := by
  decide +kernel

theorem smallBound {j r L : ℤ} (hj : |j| < 20) (hr : |r| ≤ 27)
    (hc : |(r+13)*j+10| ≤ |j|+2) (hd : 4 ∣ L) (hl : L = -8*(j+1)-(r+6)^2-40) :
    j^2 ≤ |j^2*L-64*j-16| := by
  have hh := abs_le.mp (show |j| ≤ 19 by omega)
  have hh' := abs_le.mp hr
  have ht := smallTable ⟨(j+19).toNat,by omega⟩ ⟨(r+27).toNat,by omega⟩
  change smallCheck ((↑(j+19).toNat : ℤ)-19) ((↑(r+27).toNat : ℤ)-27) at ht
  rw [show (↑(j+19).toNat : ℤ)-19 = j by omega,
      show (↑(r+27).toNat : ℤ)-27 = r by omega] at ht
  subst L
  exact ht hc hd

def lead (a : ℤ) : ℤ := a*(3*a-128)
def second (a : ℤ) : ℤ := -16*a^2+314*a+12160
def third (a : ℤ) : ℤ := 1904*a-70973
def last (a : ℤ) : ℤ := -1856*a+63648

private def dominates (a : ℤ) : Prop :=
  a ≠ 43 →
    |second a| * 60^2 + |third a| * 60 + |last a| < |lead a| * 60^3

private instance (a : ℤ) : Decidable (dominates a) := by
  unfold dominates
  infer_instance

set_option maxRecDepth 8000 in
private theorem cubicTable :
    ∀ i : Fin 53, dominates ((i.val:ℤ)+14) := by
  decide +kernel

/-- Only 43 escapes the leading coefficient estimate, and its cubic
has no root modulo three. -/
theorem noCubic {a u : ℤ} (ha : 14 ≤ a) (ha' : a ≤ 66) (hu : 60 ≤ |u|)
    (he : lead a*u^3+second a*u^2+third a*u+last a=0) : False := by
  by_cases h43 : a = 43
  · subst a
    unfold lead second third last at he
    obtain ⟨k,hk⟩ : ∃ k : ℤ, u=3*k ∨ u=3*k+1 ∨ u=3*k+2 := ⟨u/3,by omega⟩
    rcases hk with hh|hh|hh <;> rw [hh] at he <;> ring_nf at he <;> omega
  have ht := cubicTable ⟨(a-14).toNat,by omega⟩
  change dominates ((↑(a-14).toNat:ℤ)+14) at ht
  rw [show (↑(a-14).toNat:ℤ)+14 = a by omega] at ht
  have hlt := ht h43
  have hb : |lead a| * |u|^3 ≤ |second a| * |u|^2+|third a| * |u|+|last a| := by
    have h' : lead a*u^3 = -(second a*u^2+third a*u+last a) := by
      linarith only [he]
    rw [← abs_pow,← abs_mul,h',abs_neg]
    exact absAdd (absAdd (by norm_num [abs_mul,abs_pow]) (by norm_num [abs_mul])) le_rfl
  have h1 := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ |second a| * 60^2 * |u|^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 60) hu 2)
    (show 0 ≤ |third a| * 60 * |u| by positivity)
  have h3 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 60) hu 3) (abs_nonneg (last a))
  have h4 := mul_lt_mul_of_pos_right hlt (show 0 < |u|^3 by
    have : 0 < |u| := by omega
    positivity)
  linarith only [hb,h1,h2,h3,h4]

end LU.Squares.Asym
