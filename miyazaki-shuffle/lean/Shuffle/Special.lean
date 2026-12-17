import Shuffle.Reduction

namespace Shuffle
variable {S L W e : ℕ}

/-- A square-zero displacement of the seventh power determines its linear term. -/
private theorem shift {R : Type} [CommRing R] {p u s w : R}
    (hu : IsUnit u) (h3 : p^3 = s*u) (h : p*u = u+w) (hw : w^2 = 0) :
    p = 1 + s*w := by
  have hpw : p*w = w := by
    apply hu.mul_right_cancel
    linear_combination w*h + hw
  have hl : p^3*w = w := by
    linear_combination (p^2+p+1)*hpw
  rw [h3] at hl
  apply hu.mul_right_cancel
  linear_combination h - hl

private theorem lift_seven {R : Type} [CommRing R] {s l w : R}
    (hl : IsUnit l) (ht : s^2 = l^2 ∨ s^2 = -l^2)
    (he : s^7 = l^5 + w ∨ l^5 = s^7 + w) (hw : w^2 = 0) :
    (s*l - s*w = 1 ∨ s*l - s*w = -1) ∨ (s*l + s*w = 1 ∨ s*l + s*w = -1) := by
  have aux : ∃ p : R, (p = s*l ∨ p = -(s*l)) ∧ p*l^5 = s^7 ∧ p^3 = s*l^5 := by
    rcases ht with h|h
    · refine ⟨s*l,.inl rfl,?_,?_⟩
      · linear_combination -(s*(s^4+s^2*l^2+l^4))*h
      · linear_combination (s*l^3)*h
    · refine ⟨-(s*l),.inr rfl,?_,?_⟩
      · linear_combination -(s*(s^4-s^2*l^2+l^4))*h
      · linear_combination -(s*l^3)*h
  obtain ⟨p,ph,hl5,hp3⟩ := aux
  rcases he with eq|eq
  · have hp := shift (hl.pow 5) hp3 (hl5.trans eq) hw
    rcases ph with h|h <;> rw [h] at hp
    · left; left; linear_combination hp
    · right; right; linear_combination -hp
  · have hp := shift (hl.pow 5) hp3 (w := -w) (by linear_combination hl5 - eq)
      (by rw [neg_sq, hw])
    rcases ph with h|h <;> rw [h] at hp
    · right; left; linear_combination hp
    · left; right; linear_combination -hp

theorem Case.seven_five (t : Case S L W 7 5 e) (big : 16384 ≤ L) : False := by
  obtain ⟨hs,hl,hw⟩ := t.skinny big (by decide)
  have hu := t.s
  have hv := t.w
  obtain ⟨H,hh,hdef,ht⟩ := t.distance big (by decide)
  have hh' : H ≤ L+W := by rcases ht with h|h <;> omega
  have bound : S*(L+W)+1 < W^2 := by
    have a1 : 27*S < 10*W := by omega
    have a2 : 9*(L+W) < 19*W := by omega
    have a3 := Nat.mul_le_mul a1.le a2.le
    nlinarith
  have rule : ∀ v : ℕ, 0 < v → v ≤ L+W →
      (((S:ZMod (W^2))*v = 1 ∨ (S:ZMod (W^2))*v = -1) → False) := by
    intro v vp cap hp
    have lo : 1 < S*v := lt_of_lt_of_le hu (Nat.le_mul_of_pos_right _ vp)
    have hi : S*v + 1 < W^2 := by have := Nat.mul_le_mul_left S cap; omega
    exact notpm lo hi (by simpa only [Nat.cast_mul] using hp)
  have hw2 : (W:ZMod (W^2))^2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have hw2e : ((W:ZMod (W^2))^e)^2 = 0 := by
    rw [←pow_mul, mul_comm e 2, pow_mul, hw2,zero_pow (by have := t.ee; omega : e ≠ 0)]
  have htri : (S:ZMod (W^2))^2 = (L:ZMod (W^2))^2 ∨
      (S:ZMod (W^2))^2 = -(L:ZMod (W^2))^2 := by
    rcases t.tri with h|h
    · left
      have h' := congrArg (Nat.cast : ℕ → ZMod (W^2)) h
      push_cast at h'
      rwa [hw2,add_zero] at h'
    · right
      have h' := congrArg (Nat.cast : ℕ → ZMod (W^2)) h
      push_cast at h'
      exact eq_neg_of_add_eq_zero_left (h'.trans hw2)
  have heq : (S:ZMod (W^2))^7 = (L:ZMod (W^2))^5 + (W:ZMod (W^2))^e ∨
      (L:ZMod (W^2))^5 = (S:ZMod (W^2))^7 + (W:ZMod (W^2))^e := by
    rcases t.near with h|h
    · left; simpa only [Nat.cast_pow,Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod (W^2)) h
    · right; simpa only [Nat.cast_pow,Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod (W^2)) h
  have hx := lift_seven ((ZMod.isUnit_iff_coprime L (W^2)).mpr (t.lwco.pow_right 2))
      htri heq hw2e
  rcases t.ee with h|h
  · rw [h,pow_one,←mul_sub,←mul_add] at hx
    rcases hx with hd | hd
    · apply rule H (by omega) hh'
      rcases ht with h | h
      · have hh1 : (L:ZMod (W^2)) = (W:ZMod (W^2)) + H := by rw [←Nat.cast_add, ←h.1]
        simpa only [hh1,add_sub_cancel_left] using hd
      · have hh1 : (W:ZMod (W^2)) = (L:ZMod (W^2)) + H := by rw [←Nat.cast_add, ←h.1]
        have hh2 : (L:ZMod (W^2)) - W = -(H:ZMod (W^2)) := by rw [hh1]; ring
        rw [hh2,mul_neg] at hd
        rcases hd with hp|hp
        · right; linear_combination -hp
        · left; linear_combination -hp
    · apply rule (L+W) (by omega) (by omega)
      simpa only [Nat.cast_add] using hd
  · apply rule L (by omega) (by omega)
    simpa only [h,hw2,mul_zero,sub_zero,add_zero,or_self] using hx

end Shuffle
