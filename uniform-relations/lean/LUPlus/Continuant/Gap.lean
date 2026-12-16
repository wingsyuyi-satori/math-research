module

public import LUPlus.Continuant.Interval
public import LUPlus.Continuant.Chord

@[expose] public section

/-!
# Relations near the endpoints require many power blocks

The angle bound and the chord of sine on [0, π/6] imply a uniform rational
inequality (4 − |q|) r² ≥ 36, where r counts maximal powers.
-/
namespace LU.Continuant

theorem syllable_gap {q : ℚ} (hq : q ≠ 0) {w : Word} (hw : Reduced w)
    (hne : w ≠ []) (he : eval (q : ℝ) w = 1) :
    36 ≤ (4 - |q|) * (syllableCount w : ℚ)^2 := by
  obtain ⟨hr, hcos⟩ := syllable_bound hq hw hne he
  have hr' : 6 ≤ (syllableCount w : ℝ) := by exact_mod_cast hr
  have hp : 0 < (syllableCount w : ℝ) := by linarith
  have h := hcos.trans (cos_bound_of_six hr')
  have hx : 36 / (syllableCount w : ℝ)^2 ≤ 4 - |(q : ℝ)| := by linarith only [h]
  have hy := (div_le_iff₀ (by positivity)).mp hx
  exact_mod_cast hy

theorem syllables_near_four {q : ℚ} (hq : q ≠ 0) {n : ℕ} (hn : 0 < n)
    (hnear : 4 - 1 / (n : ℚ)^2 ≤ |q|) {w : Word} (hw : Reduced w)
    (hne : w ≠ []) (he : eval (q : ℝ) w = 1) : 6*n ≤ syllableCount w := by
  obtain ⟨hr, hcos⟩ := syllable_bound hq hw hne he
  have hnear' : (((4 - 1 / (n : ℚ)^2) : ℚ) : ℝ) ≤ ((|q| : ℚ) : ℝ) :=
    Rat.cast_le.mpr hnear
  push_cast at hnear'
  exact six_mul_le_of_near hn hr (hnear'.trans hcos)

private theorem near_four_range {n : ℕ} (hn : 0 < n) :
    0 < 4 - 1 / (n : ℚ)^2 ∧ |4 - 1 / (n : ℚ)^2| < 4 := by
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 : (1 : ℚ) ≤ (n : ℚ)^2 := one_le_pow₀ h1
  have h3 := div_le_self (show 0 ≤ (1 : ℚ) by norm_num) h2
  have h4 : 0 < 4 - 1 / (n : ℚ)^2 := by linarith
  refine ⟨h4, ?_⟩
  rw [abs_of_pos h4]
  exact sub_lt_self _ (by positivity)

/-- Every nonempty reduced relation at qₙ = 4 − 1/n² has at least 6n
syllables. The family is nonempty for every positive integer n. -/
theorem syllables_four_sub_inv_sq (n : ℕ) (hn : 0 < n) {w : Word} (hw : Reduced w)
    (hne : w ≠ []) (he : eval (4 - 1 / (n : ℝ)^2) w = 1) :
    6*n ≤ syllableCount w := by
  have hq := (near_four_range hn).1
  exact syllables_near_four hq.ne' hn (le_abs_self _) hw hne (by simpa using he)

theorem four_mul_le_syllables (n : ℕ) (hn : 0 < n) {w : Word} (hw : Reduced w)
    (hne : w ≠ []) (he : eval (4 - 1 / (n : ℝ)^2) w = 1) :
    4*n ≤ syllableCount w := by
  have := syllables_four_sub_inv_sq n hn hw hne he
  omega

theorem exists_long_relation (n : ℕ) (hn : 0 < n) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval (4 - 1 / (n : ℝ)^2) w = 1 ∧
      6*n ≤ syllableCount w ∧ syllableCount w ≤ w.length := by
  obtain ⟨hq, hb⟩ := near_four_range hn
  obtain ⟨w, hw, hne, he⟩ := LU.Relative.rational_relation _ hq.ne' hb
  have he' : eval (4 - 1 / (n : ℝ)^2) w = 1 := by simpa using he
  exact ⟨w, hw, hne, he', syllables_four_sub_inv_sq n hn hw hne he', syllableCount_le hw⟩

/-- The constant 36 in `syllable_gap` is attained by (A(3) B⁻¹)³. -/
theorem sharp_at_three :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval 3 w = 1 ∧ syllableCount w = 6 ∧
      (4 - |(3 : ℚ)|) * (syllableCount w : ℚ)^2 = 36 := by
  let w : Word := [.a, .bi, .a, .bi, .a, .bi]
  have hlen : syllableCount w = 6 := by decide
  refine ⟨w, ?_, by simp [w], ?_, hlen, by rw [hlen]; norm_num⟩
  · apply reduced_a_bi
    simp [w]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [w, mat, A, Matrix.mul_apply, Fin.sum_univ_two]

end LU.Continuant
