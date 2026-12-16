module

public import PaperIIPackedDigits

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Finset

variable {B a b d p e r C : ℕ}

def weight (p h r : ℕ) := if h < r then 0 else if h = r then p else p-1

theorem weight_le (p h r : ℕ) : weight p h r ≤ p := by
  unfold weight
  split_ifs <;> omega

theorem correct (hb : 0 < B) (hp : 0 < p)
    (ha : ∀ i, p*atHeight B a i < B) (j : ℕ) :
    atHeight B ((p-1)*a + a%B) j = weight p j 0 * atHeight B a j := by
  have ht : ∀ i, (p-1)*atHeight B a i < B :=
    fun i => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (ha i)
  have hx (i : ℕ) :
      atHeight B ((p-1)*a) i + atHeight B (a%B) i = weight p i 0 * atHeight B a i := by
    rw [digit_mul hb ht,digit_bottom hb,weight,ite_eq_right (Nat.not_lt_zero _)]
    split
    · subst i
      rw [← Nat.succ_mul,show (p-1).succ = p by omega]
    rw [add_zero]
  rw [digit_add hb,hx]
  intro i
  rw [hx]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (weight_le _ _ _)) (ha i)

/-- A term shifts the input down by e−r positions and up by r.
The bottom digit gets a weight of p instead of p−1. -/
theorem digit_term (hp : 0 < p) (hr : r ≤ e) (ha : ∀ i, p*atHeight (2^d) a i < 2^d)
    (h : ℕ) :
    atHeight (2^d) (term d p e a r) h =
      weight p h r * atHeight (2^d) a (h+e-2*r) := by
  have hb : 0 < (2:ℕ)^d := by positivity
  have hh (i : ℕ) : p*atHeight (2^d) (a/(2^d)^(e-r)) i < 2^d := by
    rw [digit_down];exact ha _
  simp only [term,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,pow_mul]
  rw [digit_up hb]
  by_cases ht : h < r
  · rw [ite_eq_left ht,weight,ite_eq_left ht,zero_mul]
  rw [ite_eq_right ht,correct hb hp hh,digit_down,show e-r+(h-r)=h+e-2*r by omega]
  rw [weight,weight,ite_eq_right ht,ite_eq_right (Nat.not_lt_zero _)]
  split_ifs <;> first | rfl | omega

def longTerm (d p e b : ℕ) := p*((b >>> (d*(e+1))) <<< (d*(e+1)))

theorem digit_long (ha : ∀ i, p*atHeight (2^d) b i < 2^d) (h : ℕ) :
    atHeight (2^d) (longTerm d p e b) h =
      if e < h then p*atHeight (2^d) b h else 0 := by
  have hb : 0 < (2:ℕ)^d := by positivity
  simp only [longTerm,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,pow_mul]
  rw [digit_mul hb]
  · rw [digit_up hb,digit_down]
    split_ifs with hh he he
    · omega
    · rw [mul_zero]
    · rw [Nat.add_sub_of_le (by omega)]
    omega
  intro i
  rw [digit_up hb,digit_down]
  split
  · rwa [mul_zero]
  exact ha _

theorem steps_sum (d p e a n : ℕ) :
    terms d p e a n = ∑ r ∈ range n, term d p e a r := by
  induction n with
  | zero => simp [terms]
  | succ n ih => rw [terms,ih,sum_range_succ]

end
end PaperII.Packed
