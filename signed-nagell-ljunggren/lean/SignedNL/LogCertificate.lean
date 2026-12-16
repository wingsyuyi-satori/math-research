import SignedNL.Metrics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Logarithm certificates. Each of 16 terms is rounded down using only
natural-number division. There is room for sixteen units of rounding
and one further unit for the analytic tail. -/
namespace SignedNL.LogCertificate
open Real
open Finset

def scale : ℕ := 100000000000000

def tick (p q i : ℕ) : ℕ :=
  (scale * p^(2*i+1)) / ((2*i+1)*q^(2*i+1))

def total (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total p q n + tick p q n

theorem total_eq (p q n : ℕ) : total p q n = ∑ i ∈ range n, tick p q i := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,sum_range_succ]

private theorem floor_bound (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  rw [le_div_iff₀ hb',div_le_iff₀ hb']
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · have h : a ≤ (a/b+1)*b := by
      rw [add_mul, one_mul, Nat.mul_comm (a/b)]
      have h' := Nat.mod_add_div a b
      have := Nat.mod_lt a hb
      omega
    exact_mod_cast h

private theorem term (p q i : ℕ) (hq : 0 < q) :
    (tick p q i:ℝ) ≤ (scale:ℝ)*(((p:ℝ)/q)^(2*i+1)/(2*(i:ℝ)+1)) ∧
    (scale:ℝ)*(((p:ℝ)/q)^(2*i+1)/(2*(i:ℝ)+1)) ≤ (tick p q i:ℝ)+1 := by
  have h := floor_bound (scale*p^(2*i+1)) ((2*i+1)*q^(2*i+1)) (by positivity)
  unfold tick
  have e : (((scale*p^(2*i+1):ℕ):ℝ))/(((2*i+1)*q^(2*i+1):ℕ):ℝ) =
      (scale:ℝ)*(((p:ℝ)/q)^(2*i+1)/(2*(i:ℝ)+1)) := by
    push_cast
    rw [div_pow]
    field_simp
  rwa [e] at h

private theorem tails {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1/3) :
    (scale:ℝ)*(z^(2*16+1:ℕ)/(1-z^2)) ≤ 1 := by
  have hs := pow_le_pow_left₀ hz h 2
  have hp : 0 < 1-z^2 := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hp]
  norm_num [scale]
  linarith only [hs,pow_le_pow_left₀ hz h 33]

theorem interval {p q b : ℕ} (hq : 0 < q) (hp : 3*p ≤ q) (ev : total p q 16 = b) :
    (2:ℝ)*b ≤ 100000000000000*log ((1+(p:ℝ)/q)/(1-(p:ℝ)/q)) ∧
    100000000000000*log ((1+(p:ℝ)/q)/(1-(p:ℝ)/q)) ≤ 2*((b:ℝ)+17) := by
  let z := (p:ℝ)/q
  have hz : 0 ≤ z := by unfold z; positivity
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have h : z ≤ 1/3 := by
    apply (div_le_iff₀ hq').mpr
    have : 3*(p:ℝ) ≤ q := by exact_mod_cast hp
    linarith
  have lt : z < 1 := by linarith
  have hl := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div hz lt 16)
    (Nat.cast_nonneg (α:=ℝ) scale)
  have hu := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add hz lt 16)
    (Nat.cast_nonneg (α:=ℝ) scale)
  have t := tails hz h
  have lo := Finset.sum_le_sum (s:=range 16) (fun i _ => (term p q i hq).1)
  have hi := Finset.sum_le_sum (s:=range 16) (fun i _ => (term p q i hq).2)
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul] at hi
  rw [← Nat.cast_sum, ← total_eq, ev, ← Finset.mul_sum] at lo hi
  rw [mul_add] at hu
  dsimp only [z] at hl hu t
  norm_num only [scale,Nat.cast_ofNat,mul_one] at hl hu t lo hi
  constructor <;> linarith only [hl,hu,t,lo,hi]

theorem scaled {p q b : ℕ} (k : ℤ) (x : ℝ) (hx : 0 < x)
    (hq : 0 < q) (hp : 3*p ≤ q) (ev : total p q 16 = b)
    (e : (1+(p:ℝ)/q)/(1-(p:ℝ)/q) = x / 2^k) :
    (2:ℝ)*b ≤ 100000000000000*(log x - k*log 2) ∧
    100000000000000*(log x - k*log 2) ≤ 2*((b:ℝ)+17) := by
  have h := interval hq hp ev
  rwa [e,log_div hx.ne' (by positivity),log_zpow] at h

end SignedNL.LogCertificate
