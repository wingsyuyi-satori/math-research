module

public import LUPlus.Squares.FiveCore
public import LUPlus.Squares.Central
public import LUPlus.Squares.Sum
public import LUPlus.Squares.Asym

@[expose] public section

/-!
# The two branches after normalizing the central triple

The congruence for a+e comes from the same five-term equation.
In the nonzero quotient branch the two auxiliary factors in the
integer estimate are the prefix numerators, in opposite directions.
-/

namespace LU.Squares

private theorem sum_mod {n a d e : ℤ} (hz : zeroFive n a 1 (-1) d e) :
    (n-1)^2 ∣ a+e-1 := by
  refine ⟨(5-4*n)*((n-1)^2*a*d*e-n^2*(a*e-a+(a-1)*d*e)) +
    (4*n^3+3*n^2+2*n+1)*(a+e-1), ?_⟩
  unfold zeroFive X at hz
  linear_combination (5-4*n)*hz

private theorem normalized {n a d e : ℤ} (hn : 18000 ≤ |n|) (ho : n%2 = 1)
    (ha : 41 ≤ |a|) (he : e ≠ 0) (hz : zeroFive n a 1 (-1) d e) : False := by
  obtain ⟨m,hm⟩ := sum_mod hz
  by_cases hm0 : m = 0
  · have hs : a = 1-e := by rw [hm0,mul_zero] at hm; omega
    have he' : 40 ≤ |e| := by
      rw [hs, Int.abs_eq_natAbs] at ha
      rw [Int.abs_eq_natAbs]
      omega
    apply excludeSum n e d hn ho he'
    rw [Int.abs_eq_natAbs] at hn
    apply mul_left_cancel₀ (pow_ne_zero 2 (show n-1 ≠ 0 by omega))
    unfold zeroFive X at hz
    rw [hs] at hz
    linear_combination -hz
  have hs : a = 1 + m*(n-1)^2 - e := by linear_combination hm
  apply excludeAsym (-n) m d e (H n a 1 (-1) d) (H n e d (-1) 1)
    (by rwa [abs_neg]) (by omega) hm0 he
  · rw [hz.prod ho]; ring
  · unfold zeroFive H X at *
    rw [hs] at hz ⊢
    linear_combination hz
  · unfold H X
    ring

theorem five_large {n a b c d e : ℤ} (hn : 18000 ≤ |n|) (ho : n%2 = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hz : zeroFive n a b c d e) (hne : a*b ≠ d*e) : False := by
  obtain ⟨A,D,E,hA,_,hE,hz',_⟩ := reduceFive n a b c d e hn ho ha hb hc hd he
    hz hne hz.divides' hz.divides
  apply normalized (a:=A) (d:=D) hn ho hA hE
  unfold zeroFive X
  simpa only [neg_one_mul,mul_one] using hz'

end LU.Squares
