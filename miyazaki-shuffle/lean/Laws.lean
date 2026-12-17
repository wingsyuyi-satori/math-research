import Integral
noncomputable section
namespace Shuffle.THL
open Real Set MeasureTheory intervalIntegral

lemma bI (l d w : ℝ) : IntervalIntegrable (bottom l d w) volume 1 (11/4) :=
  bint l d w (by norm_num) (by norm_num)

lemma minadd (a b c d : ℝ) : min a b + min c d ≤ min (a+c) (b+d) :=
  le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    (add_le_add (min_le_right _ _) (min_le_right _ _))

theorem laws (s : ℝ) : Tests (gain s) where
  mono := by
    intro l d l' d' w hl hd
    unfold gain
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sub_le_sub _ le_rfl
    apply add_le_add
    · apply integral_mono_on (by norm_num) (bI _ _ _) (bI _ _ _)
      intro x _
      unfold bottom
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact min_le_min (min_le_min le_rfl hd) (by linarith)
    · apply integral_mono_on (by norm_num) (tint _ _) (tint _ _)
      intro x _
      unfold top
      exact div_le_div_of_nonneg_right (min_le_min le_rfl (by linarith)) (sq_nonneg _)
  scale := by
    intro a ha l d w
    have P : ∀ x, a * bottom l d w x = bottom (a*l) (a*d) (a*w) x := by
      intro x
      unfold bottom
      rw [← mul_div_assoc, mul_min_of_nonneg _ _ ha, mul_min_of_nonneg _ _ ha]
      congr 1
      ring_nf
    have Q : ∀ x, a * top l w x = top (a*l) (a*w) x := by
      intro x
      unfold top
      rw [← mul_div_assoc, mul_min_of_nonneg _ _ ha]
      congr 1
      ring_nf
    unfold gain
    rw [← mul_div_assoc, mul_sub, mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      funext P, funext Q]
    exact le_of_eq (by ring)
  add := by
    intro l d w l' d' w'
    unfold gain
    rw [← add_div, sub_add_sub_comm, add_add_add_comm, ← mul_add]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sub_le_sub _ le_rfl
    apply add_le_add
    · rw [← integral_add (bI _ _ _) (bI _ _ _)]
      apply integral_mono_on (by norm_num) ((bI _ _ _).add (bI _ _ _)) (bI _ _ _)
      intro x _
      unfold bottom
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine (minadd _ _ _ _).trans (min_le_min ?_ ?_)
      · exact (minadd _ _ _ _).trans (by rw [add_mul])
      · linarith
    · rw [← integral_add (tint _ _) (tint _ _)]
      apply integral_mono_on (by norm_num) ((tint _ _).add (tint _ _)) (tint _ _)
      intro x _
      unfold top
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (minadd _ _ _ _).trans (min_le_min (by linarith) (by linarith))

structure Published : Prop where
  comparison : Comparison (gain s₀) (gain s₁)
  u6 : 0.84091 ≤ gain s₀ 3 2 1.52
  u9 : 1.37456 ≤ gain s₀ 4.5 3.5 2.35
  v5 : 0.27352 ≤ gain s₁ 2.5 1.5 0.79
  v7 : 0.42363 ≤ gain s₁ 3.5 2.5 1.21

theorem of_published (h : Published) : DihedralInput :=
  derive (J := gain s₀) (K := gain s₁)
    ⟨h.comparison,laws _,laws _,h.u6,h.u9,h.v5,h.v7,integrate10⟩
#print axioms Shuffle.THL.of_published
end Shuffle.THL
