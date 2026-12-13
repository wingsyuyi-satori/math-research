module

public import LUPlus.Squares.Initial
public import LUPlus.Squares.Five
public import LUPlus.Squares.Lengths

@[expose] public section

/-!
# Exact least continuant length for both signs of the square family
-/

namespace LU.Squares

open LU.Arithmetic LU.Continuant

theorem lower_bound {n : ℤ} (hn : 1 < |n|) {k : ℕ} (hk : k ∈ zeroLengths (square n)) :
    zeroCost n ≤ k := by
  obtain ⟨w,hw,rfl,hz⟩ := hk
  by_contra! hlt
  have h0 : w.length ≠ 0 := by
    intro h
    rw [List.length_eq_zero_iff.mp h,D_nil] at hz
    exact one_ne_zero hz
  have h1 : w.length ≠ 1 := by
    intro h
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    have ha := hw a (by simp)
    rw [D_one] at hz
    exact ha (by exact_mod_cast hz)
  have h2 : n ≠ 2 := by
    intro h
    simp [zeroCost,h] at hlt
    omega
  have ho : w.length % 2 = 1 := by
    by_contra h
    exact exclude_even hn h2 hz (by omega)
  have h34 : ¬(n = 3 ∨ n = 4) := by
    intro h
    simp [zeroCost,h2,h] at hlt
    omega
  rw [zeroCost,ite_eq_right h2,ite_eq_right h34] at hlt
  have hcases : w.length = 3 ∨ w.length = 5 := by split at hlt <;> omega
  rcases hcases with h|h
  · obtain ⟨a,u,rfl,hu⟩ := List.length_eq_succ_iff.mp h
    obtain ⟨b,v,rfl,hv⟩ := List.length_eq_succ_iff.mp hu
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hv
    simp only [nonzero_cons] at hw
    exact excludeThree n a b c hn h2 (by omega) (by omega)
      hw.1 hw.2.1 hw.2.2.1 (clear_three hn hz)
  · have hn' : ¬ (n%2 = 0 ∨ n = -3 ∨ n = 5) := by
      intro hx
      rw [ite_eq_left hx] at hlt
      omega
    obtain ⟨a,u,rfl,hu⟩ := List.length_eq_succ_iff.mp h
    obtain ⟨b,v,rfl,hv⟩ := List.length_eq_succ_iff.mp hu
    obtain ⟨c,s,rfl,hs⟩ := List.length_eq_succ_iff.mp hv
    obtain ⟨d,t,rfl,ht⟩ := List.length_eq_succ_iff.mp hs
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp ht
    simp only [nonzero_cons] at hw
    exact excludeFive hn (by omega) (by omega) (by omega) (by omega)
      hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 (clear_five hn hz)

/-- Minimum over every list of nonzero signed integers. -/
theorem minimum (n : ℤ) (hn : 1 < |n|) (q : ℚ) (hq : q = square n ∨ q = -(square n)) :
    IsLeast (zeroLengths q) (zeroCost n) := by
  have hs : zeroLengths q = zeroLengths (square n) := by
    rcases hq with rfl|rfl
    · rfl
    · exact zeroLengths_neg (square_ne hn)
  rw [hs]
  obtain ⟨k,hk,hb⟩ := upper_bound n hn
  have he := le_antisymm hb (lower_bound hn hk)
  exact ⟨he ▸ hk, fun _ h => lower_bound hn h⟩

end LU.Squares
