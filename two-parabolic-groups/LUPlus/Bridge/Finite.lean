module

public import LUPlus.Bridge.Action

@[expose] public section

/-!
# A finite family of cusp tests

Each test asks for the conjugate of the lower generator by U(1/p)
inside the group at the specified parameter. Two tests in a common
subgroup give a test at the difference of their parameters.
-/

namespace LU.Bridge

open LU.Parabolic LU.Arithmetic Matrix.SpecialLinearGroup

def cusp (p : ℕ) (q : ℚ) : Prop := target (1/(p:ℚ)) q ∈ group q

def level (q : ℚ) (p j : ℕ) : ℚ := q / (p : ℚ)^(2*j)

theorem level_succ (q : ℚ) (p j : ℕ) :
    level q p (j+1) = level q p j / (p:ℚ)^2 := by
  rw [level,level,Nat.mul_succ,pow_add,div_div]

theorem common {p : ℕ} (hp : p ≠ 0) {q : ℚ} {j : ℕ}
    (hq : cusp p q)
    (hi : cusp p (q + level q p j) ∨ cusp p (q - level q p j)) :
    cusp p (level q p j) := by
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp
  let r := level q p j
  let m : ℤ := p^(2*j)
  have he : (m:ℚ)*r = q := by
    unfold m r level
    push_cast
    field_simp
  have hg : group q ≤ group r := by
    simpa only [he] using group_multiple r m
  have h := hg hq
  change target (1/(p:ℚ)) r ∈ group r
  rcases hi with hplus|hminus
  · have h1 : group (q+r) ≤ group r := by
      simpa only [Int.cast_add,Int.cast_one,add_mul,one_mul,he] using group_multiple r (m+1)
    have h2 := (group r).mul_mem (h1 hplus) ((group r).inv_mem h)
    rwa [target_sub,add_sub_cancel_left] at h2
  · have h1 : group (q-r) ≤ group r := by
      simpa only [Int.cast_sub,Int.cast_one,sub_mul,one_mul,he] using group_multiple r (m-1)
    have h2 := (group r).mul_mem h ((group r).inv_mem (h1 hminus))
    rwa [target_sub,sub_sub_cancel] at h2

/-- The input consists of one base test, one neighboring test per
intermediate level, and a reciprocal entry at the final level. -/
theorem finite_test {p J k : ℕ} {q : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (hk : 0 < k)
    (h0 : cusp p q)
    (hh : ∀ j : ℕ, 0 < j → j < J →
      cusp p (q + level q p j) ∨ cusp p (q - level q p j))
    (hend : entry (level q p J) p k) :
    upper (1/(p:ℚ)) ∈ group q := by
  have all : ∀ j : ℕ, j ≤ J → entry (level q p j) p k := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact hend
    | of_succ j hj ih =>
      rw [level_succ] at ih
      have hn : level q p j ≠ 0 := div_ne_zero hq
        (pow_ne_zero _ (by exact_mod_cast hp : (p:ℚ) ≠ 0))
      refine pull hn hp hk ?_ ih
      by_cases hj0 : j = 0
      · simpa [hj0,level,cusp] using h0
      · exact common hp h0 (hh j (by omega) hj)
  obtain ⟨g,hg,hd⟩ := (by simpa [level] using all 0 (Nat.zero_le J) : entry q p k)
  exact entry_shift hq hp hk (Subgroup.le_normalizer hg) hd

end LU.Bridge
