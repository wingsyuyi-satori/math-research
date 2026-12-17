import Comparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Shuffle.THL
open Real Set MeasureTheory intervalIntegral

def bottom (l d w x : ℝ) := min (min (w*x) d) (2*l-w*x) / x^2
def top (l w x : ℝ) := min (w*x/2) (l-w*x/2) / x^2
def gain (s l d w : ℝ) :=
  ((∫ x in (1:ℝ)..11/4, bottom l d w x) +
   (∫ x in (11/4:ℝ)..19/5, top l w x) - s*w)/(287/209)
def s₀ := log 2/2-log 3/4
def s₁ := log 2/2+log 3/4

lemma bint (l d w : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (bottom l d w) volume a b := by
  apply ContinuousOn.intervalIntegrable
  unfold bottom
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  have h := lt_of_lt_of_le (lt_min ha hb) hx.1
  exact pow_ne_zero _ h.ne'

lemma tint (l w : ℝ) :
    IntervalIntegrable (top l w) volume (11/4) (19/5) := by
  apply ContinuousOn.intervalIntegrable
  unfold top
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  have h := lt_of_lt_of_le (show (0:ℝ) < min (11/4) (19/5) by norm_num) hx.1
  exact pow_ne_zero _ h.ne'

lemma part {a b : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (r s : ℝ) (onI : ∀ x ∈ Icc a b, f x = (r*x+s)/x^2) :
    (∫ x in a..b, f x) = r*log (b/a)+s*(1/a-1/b) := by
  have eq : EqOn f (fun x => (r*x+s)/x^2) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact onI
  rw [integral_congr eq]
  have hb := ha.trans_le hab
  have hh : ∀ x ∈ uIcc a b, x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (ha.trans_le hx.1).ne'
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => r*log x - s/x)]
  · rw [log_div hb.ne' ha.ne']; ring
  · intro x hx
    have h := hh x hx
    have E := ((hasDerivAt_log h).const_mul r).sub
      ((hasDerivAt_const x s).div (hasDerivAt_id' x) h)
    convert E using 1
    <;> field_simp <;> ring
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun x hx => pow_ne_zero 2 (hh x hx))).intervalIntegrable

set_option maxHeartbeats 1000000 in
theorem integrate10 : fourth = gain s₀ 5 4 2.61 := by
  let f := bottom 5 4 2.61
  let g := top 5 2.61
  have A : ∀ x ∈ Icc (1:ℝ) (4/2.61), f x = (2.61*x+0)/x^2 := by
    intro x hx
    unfold f bottom
    rw [min_eq_left (by linarith [hx.2] : 2.61*x ≤ 4), min_eq_left (by linarith [hx.2]), add_zero]
  have B : ∀ x ∈ Icc (4/2.61:ℝ) (6/2.61), f x = (0*x+4)/x^2 := by
    intro x hx
    unfold f bottom
    rw [min_eq_right (by linarith [hx.1] : 4 ≤ 2.61*x), min_eq_left (by linarith [hx.2]), zero_mul, zero_add]
  have C : ∀ x ∈ Icc (6/2.61:ℝ) (11/4), f x = (-2.61*x+10)/x^2 := by
    intro x hx
    unfold f bottom
    rw [min_eq_right (by linarith [hx.1] : 4 ≤ 2.61*x), min_eq_right (by linarith [hx.1])]
    ring
  have D : ∀ x ∈ Icc (11/4:ℝ) (19/5), g x = (-(2.61/2)*x+5)/x^2 := by
    intro x hx
    unfold g top
    rw [min_eq_right (by linarith [hx.1])]
    ring
  have p (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b :=
    bint _ _ _ ha hb
  unfold gain
  rw [← integral_add_adjacent_intervals (p 1 (4/2.61) (by norm_num) (by norm_num))
    (p _ (11/4) (by norm_num) (by norm_num)),
    ← integral_add_adjacent_intervals (p (4/2.61) (6/2.61) (by norm_num) (by norm_num))
    (p _ (11/4) (by norm_num) (by norm_num)),
    part (by norm_num) (by norm_num) _ _ A,
    part (by norm_num) (by norm_num) _ _ B,
    part (by norm_num) (by norm_num) _ _ C,
    part (by norm_num) (by norm_num) _ _ D]
  unfold fourth s₀
  simp only [div_one]
  ring

end Shuffle.THL
