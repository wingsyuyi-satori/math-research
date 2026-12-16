module

public import PaperIIPackedTerm

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Finset

variable {a b d p e C : ℕ}

/-- Exact action on one height of the profile. -/
def action (p e : ℕ) (X Y : ℕ → ℕ) (h : ℕ) :=
  (∑ i : Fin (e+1), weight p h i.val * X (h+e-2*i.val)) +
  if e < h then p*Y h else 0

def size (p e : ℕ) := p*(e+2)

theorem action_le {X Y : ℕ → ℕ} (hx : ∀ i, X i ≤ C) (hy : ∀ i, Y i ≤ C) (h : ℕ) :
    action p e X Y h ≤ size p e*C := by
  have ht : ∀ i : Fin (e+1), weight p h i.val * X (h+e-2*i.val) ≤ p*C :=
    fun i => Nat.mul_le_mul (weight_le _ _ _) (hx _)
  have he : (if e < h then p*Y h else 0) ≤ p*C := by
    split
    · exact Nat.mul_le_mul_left _ (hy _)
    exact Nat.zero_le _
  refine (add_le_add (Finset.sum_le_sum (fun i _ => ht i)) he).trans ?_
  simp only [size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

theorem digit_step (hp : 0 < p)
    (ha : ∀ i, atHeight (2^d) a i ≤ C) (hb : ∀ i, atHeight (2^d) b i ≤ C)
    (ht : size p e*C < 2^d) (h : ℕ) :
    atHeight (2^d) (step d p e a b) h =
      action p e (atHeight (2^d) a) (atHeight (2^d) b) h := by
  have hB : 0 < (2:ℕ)^d := by positivity
  have hl : p*C < 2^d := lt_of_le_of_lt (Nat.mul_le_mul_right C
    (show p ≤ size p e from Nat.le_mul_of_pos_right _ (by omega))) ht
  have hu i := lt_of_le_of_lt (Nat.mul_le_mul_left p (ha i)) hl
  have hv i := lt_of_le_of_lt (Nat.mul_le_mul_left p (hb i)) hl
  let f := fun i : Fin (e+1) => term d p e a i.val
  have he : step d p e a b = (∑ i, f i) + longTerm d p e b := by
    unfold step
    rw [steps_sum,← Fin.sum_univ_eq_sum_range]
    rfl
  have hs (k : ℕ) :
      (∑ i, atHeight (2^d) (f i) k) + atHeight (2^d) (longTerm d p e b) k =
        action p e (atHeight (2^d) a) (atHeight (2^d) b) k := by
    rw [digit_long hv,action]
    congr 1
    exact Finset.sum_congr rfl fun i _ => digit_term hp (Nat.le_of_lt_succ i.isLt) hu _
  have hx k := (hs k).trans_lt ((action_le ha hb k).trans_lt ht)
  have hh k := lt_of_le_of_lt (Nat.le_add_right _ _) (hx k)
  rw [he,digit_add hB,digit_sum hB hh,hs]
  intro i
  rw [digit_sum hB hh]
  exact hx i

end
end PaperII.Packed
