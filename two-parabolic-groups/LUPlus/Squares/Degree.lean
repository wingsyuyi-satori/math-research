module

public import LUPlus.Squares.Minimum

@[expose] public section

/-!
# Minimum degree in the generalized Chebyshev convention

For nonzero q the zero tests agree at each individual list, in both
parities. The leading coefficient is nonzero on the allowed lists.
-/

namespace LU.Squares

open LU.Arithmetic LU.Continuant

theorem root_iff {q : ℚ} (hq : q ≠ 0) {u : ℂ} (hu : u^2 = -(q : ℂ)) (w : List ℤ) :
    (K w).eval₂ (Int.castRingHom ℂ) u = 0 ↔ D q w = 0 := by
  have h0 : u ≠ 0 := by
    intro h
    rw [h] at hu
    simp [hq] at hu
  have he := eval_pair q u hu w (w.length/2)
  by_cases hp : w.length % 2 = 0
  · rw [(he.1 (by omega)).1]
    simp
  · rw [(he.2 (by omega)).1]
    simp [h0]

theorem degrees_eq {q : ℚ} (hq : q ≠ 0) {u : ℂ} (hu : u^2 = -(q : ℂ)) :
    {k : ℕ | ∃ w : List ℤ, Nonzero w ∧ (K w).natDegree = k ∧
      (K w).eval₂ (Int.castRingHom ℂ) u = 0} = zeroLengths q := by
  ext k
  constructor
  · rintro ⟨w,hw,hl,hz⟩
    exact ⟨w,hw,(K_degree hw).symm.trans hl,(root_iff hq hu w).mp hz⟩
  · rintro ⟨w,hw,hl,hz⟩
    exact ⟨w,hw,(K_degree hw).trans hl,(root_iff hq hu w).mpr hz⟩

/-- The same minimum as for the rational recurrence, stated in
terms of the actual degrees of the polynomials at a complex root. -/
theorem minimum_degree (n : ℤ) (hn : 1 < |n|) (q : ℚ) (hq : q = square n ∨ q = -(square n))
    (u : ℂ) (hu : u^2 = -(q : ℂ)) :
    IsLeast {k : ℕ | ∃ w : List ℤ, Nonzero w ∧ (K w).natDegree = k ∧
      (K w).eval₂ (Int.castRingHom ℂ) u = 0} (zeroCost n) := by
  have hq0 : q ≠ 0 := by
    rcases hq with rfl|rfl
    · exact square_ne hn
    · exact neg_ne_zero.mpr (square_ne hn)
  rw [degrees_eq hq0 hu]
  exact minimum n hn q hq

end LU.Squares
