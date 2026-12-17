import Laws
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace Shuffle.THL
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
lemma low (a : ℝ) (h : |1-a| < 1) :
    -( |1-a|^6 / (1-|1-a|)) - ((1-a) + (1-a)^2/2 + (1-a)^3/3 + (1-a)^4/4 + (1-a)^5/5) ≤ log a := by
  have q := (abs_le.mp (abs_log_sub_add_sum_range_le h 5)).1
  rw [show 1-(1-a) = a by ring] at q
  norm_num [Finset.sum_range_succ] at q
  linarith

theorem eval_u6 : 0.84091 ≤ gain s₀ 3 2 1.52 := by
  let f := bottom 3 2 1.52
  let g := top 3 1.52
  have e0 : ∀ x ∈ Icc (1:ℝ) (2/1.52), f x = (1.52*x+0)/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e1 : ∀ x ∈ Icc ((2/1.52):ℝ) ((2*3-2)/1.52), f x = (0*x+2)/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e2 : ∀ x ∈ Icc (((2*3-2)/1.52):ℝ) (11/4), f x = (-1.52*x+(2*3))/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e3 : ∀ x ∈ Icc ((11/4):ℝ) (19/5), g x = ((-1.52/2)*x+3)/x^2 := by
    intro x hx
    unfold g top
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have bi (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b :=
    bint _ _ _ ha hb
  have q := low (((2/1.52)^4 * 3 / (((11/4)/((2*3-2)/1.52))^4 * ((19/5)/(11/4))^2 * 2^2)):ℝ) (by norm_num)
  have pack : log ((2/1.52)^4 * 3 / (((11/4)/((2*3-2)/1.52))^4 * ((19/5)/(11/4))^2 * 2^2)) = 4 * log (2/1.52) - 4 * log ((11/4)/((2*3-2)/1.52)) - 2*log ((19/5)/(11/4)) - 2*log 2 + log 3 := by
    rw [log_div (by norm_num) (by norm_num)]
    repeat' first
      | rw [log_mul (by positivity) (by positivity)]
      | rw [log_pow]
    push_cast
    ring
  rw [pack] at q
  unfold gain s₀
  rw [← integral_add_adjacent_intervals (bi 1 (2/1.52) (by norm_num) (by norm_num)) (bi (2/1.52) (11/4) (by norm_num) (by norm_num))]
  rw [← integral_add_adjacent_intervals (bi (2/1.52) ((2*3-2)/1.52) (by norm_num) (by norm_num)) (bi ((2*3-2)/1.52) (11/4) (by norm_num) (by norm_num))]
  rw [part (by norm_num) (by norm_num) _ _ e0]
  rw [part (by norm_num) (by norm_num) _ _ e1]
  rw [part (by norm_num) (by norm_num) _ _ e2]
  rw [part (by norm_num) (by norm_num) _ _ e3]
  simp only [div_one]
  norm_num at q ⊢
  linarith only [q]

theorem eval_u9 : 1.37456 ≤ gain s₀ 4.5 3.5 2.35 := by
  let f := bottom 4.5 3.5 2.35
  let g := top 4.5 2.35
  have e0 : ∀ x ∈ Icc (1:ℝ) (3.5/2.35), f x = (2.35*x+0)/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e1 : ∀ x ∈ Icc ((3.5/2.35):ℝ) ((2*4.5-3.5)/2.35), f x = (0*x+3.5)/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e2 : ∀ x ∈ Icc (((2*4.5-3.5)/2.35):ℝ) (11/4), f x = (-2.35*x+(2*4.5))/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e3 : ∀ x ∈ Icc ((11/4):ℝ) (19/5), g x = ((-2.35/2)*x+4.5)/x^2 := by
    intro x hx
    unfold g top
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have bi (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b :=
    bint _ _ _ ha hb
  have q := low (((3.5/2.35)^4 * 3 / (((11/4)/((2*4.5-3.5)/2.35))^4 * ((19/5)/(11/4))^2 * 2^2)):ℝ) (by norm_num)
  have pack : log ((3.5/2.35)^4 * 3 / (((11/4)/((2*4.5-3.5)/2.35))^4 * ((19/5)/(11/4))^2 * 2^2)) = 4 * log (3.5/2.35) - 4 * log ((11/4)/((2*4.5-3.5)/2.35)) - 2*log ((19/5)/(11/4)) - 2*log 2 + log 3 := by
    rw [log_div (by norm_num) (by norm_num)]
    repeat' first
      | rw [log_mul (by positivity) (by positivity)]
      | rw [log_pow]
    push_cast
    ring
  rw [pack] at q
  unfold gain s₀
  rw [← integral_add_adjacent_intervals (bi 1 (3.5/2.35) (by norm_num) (by norm_num)) (bi (3.5/2.35) (11/4) (by norm_num) (by norm_num))]
  rw [← integral_add_adjacent_intervals (bi (3.5/2.35) ((2*4.5-3.5)/2.35) (by norm_num) (by norm_num)) (bi ((2*4.5-3.5)/2.35) (11/4) (by norm_num) (by norm_num))]
  rw [part (by norm_num) (by norm_num) _ _ e0]
  rw [part (by norm_num) (by norm_num) _ _ e1]
  rw [part (by norm_num) (by norm_num) _ _ e2]
  rw [part (by norm_num) (by norm_num) _ _ e3]
  simp only [div_one]
  norm_num at q ⊢
  linarith only [q]

theorem eval_v5 : 0.27352 ≤ gain s₁ 2.5 1.5 0.79 := by
  let f := bottom 2.5 1.5 0.79
  let g := top 2.5 0.79
  have e0 : ∀ x ∈ Icc (1:ℝ) (1.5/0.79), f x = (0.79*x+0)/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e1 : ∀ x ∈ Icc ((1.5/0.79):ℝ) (11/4), f x = (0*x+1.5)/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e2 : ∀ x ∈ Icc ((11/4):ℝ) (2.5/0.79), g x = ((0.79/2)*x+0)/x^2 := by
    intro x hx
    unfold g top
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e3 : ∀ x ∈ Icc ((2.5/0.79):ℝ) (19/5), g x = ((-0.79/2)*x+2.5)/x^2 := by
    intro x hx
    unfold g top
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have bi (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b :=
    bint _ _ _ ha hb
  have ti (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    unfold g top
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    exact pow_ne_zero _ (lt_of_lt_of_le (lt_min ha hb) hx.1).ne'
  have q := low (((1.5/0.79)^4 * ((2.5/0.79)/(11/4))^2 / (((19/5)/(2.5/0.79))^2 * 2^2 * 3)):ℝ) (by norm_num)
  have pack : log ((1.5/0.79)^4 * ((2.5/0.79)/(11/4))^2 / (((19/5)/(2.5/0.79))^2 * 2^2 * 3)) = 4 * log (1.5/0.79) + 2 * log ((2.5/0.79)/(11/4)) - 2*log ((19/5)/(2.5/0.79)) - 2*log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num)]
    repeat' first
      | rw [log_mul (by positivity) (by positivity)]
      | rw [log_pow]
    push_cast
    ring
  rw [pack] at q
  unfold gain s₁
  rw [← integral_add_adjacent_intervals (bi 1 (1.5/0.79) (by norm_num) (by norm_num)) (bi (1.5/0.79) (11/4) (by norm_num) (by norm_num))]
  rw [← integral_add_adjacent_intervals (ti (11/4) (2.5/0.79) (by norm_num) (by norm_num)) (ti (2.5/0.79) (19/5) (by norm_num) (by norm_num))]
  rw [part (by norm_num) (by norm_num) _ _ e0]
  rw [part (by norm_num) (by norm_num) _ _ e1]
  rw [part (by norm_num) (by norm_num) _ _ e2]
  rw [part (by norm_num) (by norm_num) _ _ e3]
  simp only [div_one]
  norm_num at q ⊢
  linarith only [q]

theorem eval_v7 : 0.42363 ≤ gain s₁ 3.5 2.5 1.21 := by
  let f := bottom 3.5 2.5 1.21
  let g := top 3.5 1.21
  have e0 : ∀ x ∈ Icc (1:ℝ) (2.5/1.21), f x = (1.21*x+0)/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e1 : ∀ x ∈ Icc ((2.5/1.21):ℝ) (11/4), f x = (0*x+2.5)/x^2 := by
    intro x hx
    unfold f bottom
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e2 : ∀ x ∈ Icc ((11/4):ℝ) (3.5/1.21), g x = ((1.21/2)*x+0)/x^2 := by
    intro x hx
    unfold g top
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have e3 : ∀ x ∈ Icc ((3.5/1.21):ℝ) (19/5), g x = ((-1.21/2)*x+3.5)/x^2 := by
    intro x hx
    unfold g top
    obtain ⟨hx,hy⟩ := hx
    congr 1
    simp only [min_def]
    split_ifs <;> linarith
  have bi (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b :=
    bint _ _ _ ha hb
  have ti (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    unfold g top
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    exact pow_ne_zero _ (lt_of_lt_of_le (lt_min ha hb) hx.1).ne'
  have q := low (((2.5/1.21)^4 * ((3.5/1.21)/(11/4))^2 / (((19/5)/(3.5/1.21))^2 * 2^2 * 3)):ℝ) (by norm_num)
  have pack : log ((2.5/1.21)^4 * ((3.5/1.21)/(11/4))^2 / (((19/5)/(3.5/1.21))^2 * 2^2 * 3)) = 4 * log (2.5/1.21) + 2 * log ((3.5/1.21)/(11/4)) - 2*log ((19/5)/(3.5/1.21)) - 2*log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num)]
    repeat' first
      | rw [log_mul (by positivity) (by positivity)]
      | rw [log_pow]
    push_cast
    ring
  rw [pack] at q
  unfold gain s₁
  rw [← integral_add_adjacent_intervals (bi 1 (2.5/1.21) (by norm_num) (by norm_num)) (bi (2.5/1.21) (11/4) (by norm_num) (by norm_num))]
  rw [← integral_add_adjacent_intervals (ti (11/4) (3.5/1.21) (by norm_num) (by norm_num)) (ti (3.5/1.21) (19/5) (by norm_num) (by norm_num))]
  rw [part (by norm_num) (by norm_num) _ _ e0]
  rw [part (by norm_num) (by norm_num) _ _ e1]
  rw [part (by norm_num) (by norm_num) _ _ e2]
  rw [part (by norm_num) (by norm_num) _ _ e3]
  simp only [div_one]
  norm_num at q ⊢
  linarith only [q]

theorem from_comparison (h : Comparison (gain s₀) (gain s₁)) : DihedralInput :=
  of_published ⟨h,eval_u6,eval_u9,eval_v5,eval_v7⟩
#print axioms Shuffle.THL.from_comparison
end Shuffle.THL
