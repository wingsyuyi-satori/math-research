import Shuffle.Elementary
import Shuffle.Estimate

namespace Shuffle
open Real
variable {S L W m n e : ℕ}

theorem Frame.compare (t : Frame S L W) :
    log (W:ℝ) < log (L:ℝ) + 0.35 := by
  have hL := t.l
  have hW := t.w
  have hb : (W:ℝ)^2 < 2*(L:ℝ)^2 := by exact_mod_cast t.w2
  have h := log_lt_log (by positivity) hb
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

theorem Case.narrow (t : Case S L W m 7 e) (hm : 9 ≤ m) (big : 16384 ≤ L) :
    log (W:ℝ) ≤ log (L:ℝ) + 1/72 := by
  have hS := t.s
  have hW := t.w
  have up := (t.powerBounds big).1
  have h1 := Nat.pow_le_pow_right (by omega : 0 < S) hm
  have h2 : 6*S < L := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 9 ≠ 0)).mp
    rw [mul_pow]
    calc
      6^9*S^9 ≤ 6^9*(2*L^7) := Nat.mul_le_mul_left _ (by omega)
      _ = (6^9*2)*L^7 := by ring
      _ < L^2 * L^7 := Nat.mul_lt_mul_of_pos_right
          (by have := Nat.pow_le_pow_left big 2; omega) (by positivity)
      _ = _ := by ring
  have h3 := Nat.pow_lt_pow_left h2 (by decide : 2 ≠ 0)
  have h4 : 36*W^2 ≤ 37*L^2 := by rcases t.tri with h|h <;> nlinarith
  have h5 : (W:ℝ)^2 ≤ 37/36*(L:ℝ)^2 := by
    have : (36:ℝ)*W^2 ≤ 37*L^2 := by exact_mod_cast h4
    linarith
  have he := log_le_log (by positivity) h5
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at he
  norm_num at he
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<37/36)]

theorem Frame.log_lower (t : Frame S L W) : 1.38 < log (L:ℝ) := by
  have h1 : (2:ℝ)^2 ≤ L := by exact_mod_cast t.l
  have hh := log_le_log (by norm_num) h1
  rw [log_pow] at hh
  norm_num at hh
  linarith [Real.log_two_gt_d9]

theorem high_exclusion (spec : DihedralInput) : HighExclusion := by
  intro S L W m n e t cases
  have h1 := t.log_lower
  have h2 := t.mn
  rcases cases with high|⟨big,hn,hm⟩
  · have hu := t.general_bound spec (by omega) (by omega)
    have hh := mul_le_mul_of_nonneg_right
      (show (11:ℝ) ≤ n by exact_mod_cast high) (show 0 ≤ log (L:ℝ) by linarith)
    linarith [t.compare]
  have hb : (2:ℝ)^14 ≤ L := by exact_mod_cast big
  have ha := log_le_log (by norm_num) hb
  rw [log_pow] at ha
  norm_num at ha
  have ha1 : 9.7 < log (L:ℝ) := by linarith [Real.log_two_gt_d9]
  have hu := t.large_bound spec hn hm big
  by_cases he : n=7
  · subst n
    norm_num at hu
    linarith [t.narrow hm big]
  · have hh := mul_le_mul_of_nonneg_right
      (show (8:ℝ) ≤ n by exact_mod_cast (show 8 ≤ n by omega)) (show 0 ≤ log (L:ℝ) by linarith)
    linarith [t.compare]

/-- Primitive shuffled equation, with either parity for the leg on the left.
The two external hypotheses are explicit arguments. -/
theorem shuffled_classification (beal : BealInput) (spec : DihedralInput)
    {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    c^x + b^y = a^z ↔ c = b+1 ∧ x=1 ∧ y=1 ∧ z=2 :=
  classification_of_exclusion beal (high_exclusion spec) ha hb ht co hx hy hz

end Shuffle
