import SignedNL.Frame
import SignedNL.Large
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity

namespace SignedNL

theorem quartic_upper {x : ℤ} (hx : 1 < x.natAbs) :
    phi5 x < ((x.natAbs:ℤ)+1)^4 := by
  let u := (x.natAbs:ℤ)
  have hu : 1 < u := by unfold u; omega
  have h : phi5 x ≤ phi5 u := by
    unfold phi5
    rcases le_total 0 x with hp|hn
    · rw [show u = x by unfold u; omega]
    · rw [show x = -u by unfold u; omega]
      nlinarith [show 0 < u^3 by positivity]
  apply lt_of_le_of_lt h
  change phi5 u < (u+1)^4
  unfold phi5
  nlinarith [show 0 < u^3 by positivity]

theorem quartic_lower {x : ℤ} (hx : 10000 ≤ x.natAbs) :
    5^3 ≤ phi5 x := by
  have h1 : 125 ≤ x^2+x+1 := by
    rcases (show 10000 ≤ x ∨ x ≤ -10000 by omega) with h|h <;> nlinarith
  have h2 : 0 ≤ x*(x+1) := by nlinarith
  unfold phi5
  nlinarith [mul_nonneg (sq_nonneg x) h2]

theorem high_exp {x : ℤ} {y q : ℕ} (hx : 1 < x.natAbs) (hy : 2 ≤ y)
    (hq : 7 ≤ q) (bu : x.natAbs < 2^21) (e : phi5 x = (y:ℤ)^q) : False := by
  apply no_large_exp hy hq _ e
  have h : ((x.natAbs:ℤ)+1)^4 ≤ 2^84 := by
    rw [show (2:ℤ)^84 = (2^21)^4 by norm_num]
    exact pow_le_pow_left₀ (by positivity) (by omega) 4
  have hh := lt_of_lt_of_le (quartic_upper hx) h
  rw [e] at hh
  exact_mod_cast hh

theorem cube_growth {v y : ℤ} (hv : 10000 ≤ v) (hb : (v-1)^2 ≤ 4*y) :
    (v+1)^4 ≤ y^3 := by
  have h : (v+1)^2 ≤ 8*y := by nlinarith
  have h' : 512 ≤ (v+1)^2 := by nlinarith
  have h₃ := pow_le_pow_left₀ (sq_nonneg _) h 3
  have h₄ := mul_le_mul_of_nonneg_right h' (show 0 ≤ (v+1)^4 by positivity)
  linarith
end SignedNL
