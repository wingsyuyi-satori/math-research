module

public import LUPlus.Arithmetic.Short
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The two diagonal entries of a five-term zero

We clear denominators once, so all subsequent tests can use integers.
The reduced diagonal ratio is X/Y and the first four digits give
the numerator H of this ratio over the common denominator n^4.
-/
namespace LU.Squares

def X (n a b : ℤ) := n^2+(n-1)^2*a*b
def H (n a b c d : ℤ) := X n a b * X n c d + (n-1)^2*n^2*(a*d)
def zeroFive (n a b c d e : ℤ) : Prop :=
  c*X n a b*X n d e + a*n^2*X n d e + e*n^2*X n a b = 0

theorem X_mod (n a b : ℤ) (ho : n % 2 = 1) : ∃ k : ℤ, X n a b = 4*k+1 := by
  let j := n/2
  have he : n = 2*j+1 := by unfold j; omega
  refine ⟨j^2+j+j^2*a*b,?_⟩
  unfold X
  rw [he]; ring

theorem X_ne (n a b : ℤ) (ho : n % 2 = 1) : X n a b ≠ 0 := by
  obtain ⟨k,hk⟩ := X_mod n a b ho
  omega

theorem zeroFive.reverse {n a b c d e : ℤ} (hz : zeroFive n a b c d e) :
    zeroFive n e d c b a := by
  unfold zeroFive X at *
  linear_combination hz

theorem zeroFive.entry {n a b c d e : ℤ} (hz : zeroFive n a b c d e) :
    H n a b c d * X n d e = n^4*X n a b := by
  unfold zeroFive H X at *
  linear_combination (n-1)^2*d * hz

theorem zeroFive.divides {n a b c d e : ℤ} (hz : zeroFive n a b c d e) :
    X n d e ∣ n^4*X n a b :=
  ⟨H n a b c d, hz.entry.symm.trans (mul_comm _ _)⟩

theorem zeroFive.divides' {n a b c d e : ℤ} (hz : zeroFive n a b c d e) :
    X n a b ∣ n^4*X n d e := by
  have hr := hz.reverse.divides
  rwa [show X n e d = X n d e by unfold X; ring,
    show X n b a = X n a b by unfold X; ring] at hr

theorem zeroFive.prod {n a b c d e : ℤ} (hz : zeroFive n a b c d e)
    (ho : n%2 = 1) : H n a b c d * H n e d c b = n^8 := by
  have hr := hz.reverse.entry
  rw [show X n e d = X n d e by unfold X; ring,
    show X n b a = X n a b by unfold X; ring] at hr
  apply mul_right_cancel₀ (X_ne n a b ho)
  rw [mul_assoc,hr,mul_left_comm,hz.entry]
  ring

theorem H_mod (n a b c d : ℤ) : (n-1)^2 ∣ H n a b c d - n^4 := by
  refine ⟨n^2*(a*b+c*d)+(n^2+(n-1)^2*b*c)*a*d,?_⟩
  unfold H X
  ring

theorem zeroFive.ne_abs {n a b c d e : ℤ} (hz : zeroFive n a b c d e)
    (hn : 1 < |n|) (ho : n%2 = 1) (hne : a*b ≠ d*e) :
    |H n a b c d| ≠ n^4 := by
  have hn' := hn
  rw [Int.abs_eq_natAbs] at hn'
  have hn0 := pow_ne_zero 4 (show n ≠ 0 by omega)
  have he := hz.entry
  intro h
  rcases le_total 0 (H n a b c d) with h0|h0
  · rw [abs_of_nonneg h0] at h
    rw [h] at he
    have hh := mul_left_cancel₀ hn0 he
    apply hne
    apply mul_left_cancel₀ (pow_ne_zero 2 (show n-1 ≠ 0 by omega))
    unfold X at hh
    linear_combination -hh
  · rw [abs_of_nonpos h0] at h
    rw [show H n a b c d = -n^4 by omega,neg_mul,← mul_neg] at he
    have hh := mul_left_cancel₀ hn0 he
    obtain ⟨i,hi⟩ := X_mod n a b ho
    obtain ⟨j,hj⟩ := X_mod n d e ho
    omega

end LU.Squares
