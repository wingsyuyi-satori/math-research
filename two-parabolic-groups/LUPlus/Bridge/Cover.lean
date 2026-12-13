module

public import LUPlus.Arithmetic.Lifting

@[expose] public section

/-!
# Covering the rational interval by integral multiples

The first multiple above two works unless it is three. In lowest
terms this leaves only the exceptional fraction three halves.
-/

namespace LU.Bridge

private theorem chooseMultiple (s t : ℕ) (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t)
    (hl : s < 4 * t) :
    (s = 3 ∧ t = 2) ∨ ∃ k : ℕ, 0 < k ∧ 2 * t < s * k ∧ s * k < 4 * t ∧ s * k ≠ 3 * t := by
  have hnd : ¬ t ∣ s := by
    intro h
    have h1 := hc.symm.eq_one_of_dvd h
    omega
  have hne : s ≠ 2 * t := by
    intro h
    exact hnd (by rw [h]; exact dvd_mul_left _ _)
  let k := 2 * t / s + 1
  have hb : 2 * t < s * k ∧ s * k ≤ 2 * t + s := by
    have h₁ := Nat.mod_add_div (2 * t) s
    have h₂ := Nat.mod_lt (2 * t) hs
    unfold k
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hu : s * k < 4 * t := by
    by_cases h : 2 * t < s
    · unfold k
      simpa only [Nat.div_eq_of_lt h, zero_add, mul_one] using hl
    · omega
  by_cases he : s * k = 3 * t
  · left
    have hts : t ≤ s := by omega
    have h3 : s ∣ 3 := hc.dvd_of_dvd_mul_right (show s ∣ 3 * t from ⟨k, he.symm⟩)
    have h3' := Nat.prime_three.eq_one_or_self_of_dvd s h3
    have hnt : s ≠ t := by
      intro h
      exact hnd (by rw [h])
    omega
  · exact Or.inr ⟨k, Nat.succ_pos _, hb.1, hu, he⟩

/-- Apart from three halves, every nonintegral reduced fraction in
`(0,4)` has a nonintegral positive multiple in `(2,4)`. -/
theorem cover (s t : ℕ) (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t) (hl : s < 4 * t) :
    (s = 3 ∧ t = 2) ∨ ∃ k a b : ℕ, 0 < k ∧ 1 < b ∧ a.Coprime b ∧ 2 * b < a ∧
      a < 4 * b ∧ (a : ℚ) / b = (s : ℚ) / t * (k : ℚ) := by
  rcases chooseMultiple s t hs ht hc hl with h | ⟨k, hk, hlo, hhi, hne⟩
  · exact Or.inl h
  right
  let g := Nat.gcd (s * k) t
  let a := s * k / g
  let b := t / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have ha : g * a = s * k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g * b = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have h₂ : 2 * b < a := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [ha, mul_left_comm, hb]
    exact hlo
  have h₄ : a < 4 * b := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [ha, mul_left_comm g 4, hb]
    exact hhi
  have hb' : 1 < b := by
    by_contra! h
    have ha' : a = 3 := by omega
    have hb₁ : b = 1 := by omega
    rw [hb₁, mul_one] at hb
    rw [ha', hb, mul_comm] at ha
    exact hne ha.symm
  refine ⟨k, a, b, hk, hb', hab, h₂, h₄, ?_⟩
  have hcross : a * t = s * k * b := by
    rw [← hb, ← ha]
    ring
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast hcross

end LU.Bridge
