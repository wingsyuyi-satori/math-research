import Shuffle.Size

namespace Shuffle

variable {S L W m n e : ℕ}

theorem notpm {V u : ℕ} (lo : 1 < u) (hi : u+1 < V)
    (h : (u : ZMod V)=1 ∨ (u : ZMod V) = -1) : False := by
  rcases h with h|h
  · have hd : V ∣ u-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub lo.le,Nat.cast_one,h,sub_self]
    have := Nat.le_of_dvd (by omega : 0 < u-1) hd
    omega
  · have hd : V ∣ u+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    have := Nat.le_of_dvd (by omega : 0 < u+1) hd
    omega

theorem pm_pow {R : Type} [CommRing R] {x y : R}
    (h : x = y ∨ x = -y) (k : ℕ) : x^k = y^k ∨ x^k = -(y^k) := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    rcases ih with hh|hh <;> rw [hh] <;> rcases h with he|he <;> rw [he] <;> simp

theorem pm_mul {R : Type} [CommRing R] {a b x y : R}
    (h : a = b ∨ a = -b) (g : x = y ∨ x = -y) :
    a*x = b*y ∨ a*x = -(b*y) := by
  rcases h with h|h <;> rcases g with g|g <;> rw [h,g] <;> simp

theorem Case.reduce {H i k r : ℕ} (t : Case S L W m n e)
    (dist : L = W+H ∨ W = L+H)
    (h1 : m = 2*k+i) (h2 : 2*k = n+r) :
    ((S^i*H^r : ℕ) : ZMod W) = 1 ∨ ((S^i*H^r : ℕ) : ZMod W) = -1 := by
  have hw : (W : ZMod W) = 0 := by simp
  have hw' : (W : ZMod W)^e = 0 := by
    rw [hw, zero_pow (by have := t.ee; omega : e ≠ 0)]
  have eq : (S:ZMod W)^m = (L:ZMod W)^n := by
    rcases t.near with h|h
    · have h' := congrArg (Nat.cast : ℕ → ZMod W) h
      push_cast at h'
      rwa [hw',add_zero] at h'
    · have h' := congrArg (Nat.cast : ℕ → ZMod W) h.symm
      push_cast at h'
      rwa [hw',add_zero] at h'
  have hs : (S:ZMod W)^2 = (L:ZMod W)^2 ∨ (S:ZMod W)^2 = -((L:ZMod W)^2) := by
    rcases t.tri with h|h
    · left
      have h' := congrArg (Nat.cast : ℕ → ZMod W) h
      push_cast at h'
      simpa only [hw,zero_pow (by decide : 2 ≠ 0),add_zero] using h'
    · right
      have h' := congrArg (Nat.cast : ℕ → ZMod W) h
      push_cast at h'
      apply eq_neg_of_add_eq_zero_left
      simpa only [hw, zero_pow (by decide : 2 ≠ 0)] using h'
  have hl : (L:ZMod W) = (H:ZMod W) ∨ (L:ZMod W) = -(H:ZMod W) := by
    rcases dist with h|h
    · left
      rw [h,Nat.cast_add,hw,zero_add]
    · right
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add,← h,hw]
  have hc := pm_pow hs k
  simp only [←pow_mul, h2, pow_add] at hc
  rw [h1,pow_add,h2,pow_add] at eq
  have hu := ((ZMod.isUnit_iff_coprime L W).mpr t.lwco).pow n
  have g := pm_pow hl r
  push_cast
  rcases hc with h|h <;> rw [h] at eq <;> rcases g with h3|h3 <;> rw [h3] at eq
  · left; apply hu.mul_right_cancel; linear_combination eq
  · right; apply hu.mul_right_cancel; linear_combination -eq
  · right; apply hu.mul_right_cancel; linear_combination -eq
  · left; apply hu.mul_right_cancel; linear_combination eq

end Shuffle
