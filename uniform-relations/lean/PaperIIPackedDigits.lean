module

public import PaperIIWeights
public import PaperIIPackedOps

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Finset

variable {B a b p e r : ℕ}

def atHeight (B a h : ℕ) := a / B^h % B

theorem next_height (B a h : ℕ) :
    atHeight B a (h+1) = atHeight B (a/B) h := by
  rw [atHeight,atHeight,pow_succ',Nat.div_div_eq_div_mul]

theorem digit_add (hb : 0 < B) (ha : ∀ i, atHeight B a i + atHeight B b i < B) (h : ℕ) :
    atHeight B (a+b) h = atHeight B a h + atHeight B b h := by
  induction h generalizing a b with
  | zero =>
    have h₀ := ha 0
    simp only [atHeight,pow_zero,Nat.div_one] at *
    rw [Nat.add_mod,Nat.mod_eq_of_lt h₀]
  | succ h ih =>
    have h₀ := ha 0
    simp only [atHeight,pow_zero,Nat.div_one] at h₀
    rw [next_height,Nat.add_div hb,ite_eq_right (not_le.mpr h₀),add_zero,next_height,next_height]
    apply ih
    intro i
    simpa only [next_height] using ha (i+1)

theorem digit_mul (hb : 0 < B) (ha : ∀ i, p * atHeight B a i < B) (h : ℕ) :
    atHeight B (p*a) h = p*atHeight B a h := by
  induction p generalizing h with
  | zero => simp [atHeight]
  | succ p ih =>
    have hs : ∀ i, p * atHeight B a i < B := fun i =>
      (Nat.mul_le_mul_right _ (Nat.le_succ p)).trans_lt (ha i)
    rw [Nat.succ_mul,digit_add hb,ih hs _,Nat.succ_mul]
    intro i
    rw [ih hs _,← Nat.succ_mul]
    exact ha i

theorem digit_sum {ι : Type} {S : Finset ι} {f : ι → ℕ} (hb : 0 < B)
    (ha : ∀ i, ∑ j ∈ S, atHeight B (f j) i < B) (h : ℕ) :
    atHeight B (∑ j ∈ S, f j) h = ∑ j ∈ S, atHeight B (f j) h := by
  classical
  induction S using Finset.induction_on generalizing h with
  | empty => simp [atHeight]
  | @insert j S hj ih =>
    simp only [sum_insert hj] at ha ⊢
    have hs : ∀ i, ∑ j ∈ S, atHeight B (f j) i < B :=
      fun i => (Nat.le_add_left _ _).trans_lt (ha i)
    rw [digit_add hb,ih hs _]
    intro i
    rw [ih hs _]
    exact ha i

theorem digit_up (hb : 0 < B) (a r h : ℕ) :
    atHeight B (a*B^r) h = if h < r then 0 else atHeight B a (h-r) := by
  by_cases hh : h < r
  · rw [ite_eq_left hh,atHeight,show r = (r-(h+1)+1) + h by omega,pow_add,
      ← mul_assoc,Nat.mul_div_cancel _ (by positivity),pow_succ,← mul_assoc,Nat.mul_mod_left]
  rw [ite_eq_right hh,atHeight,atHeight,show B^h = B^(h-r)*B^r by rw [← pow_add,Nat.sub_add_cancel
    (by omega)],Nat.mul_div_mul_right _ _ (by positivity)]

theorem digit_down (B a r h : ℕ) :
    atHeight B (a/B^r) h = atHeight B a (r+h) := by
  rw [atHeight,atHeight,pow_add,Nat.div_div_eq_div_mul]

theorem digit_bottom (hb : 0 < B) (a h : ℕ) :
    atHeight B (a%B) h = if h = 0 then atHeight B a 0 else 0 := by
  by_cases hh : h = 0
  · simp [hh,atHeight]
  have he : a%B < B^h := (Nat.mod_lt a hb).trans_le (Nat.le_self_pow hh _)
  rw [ite_eq_right hh,atHeight,Nat.div_eq_of_lt he,Nat.zero_mod]

end
end PaperII.Packed
