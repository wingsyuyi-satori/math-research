import SignedNL.Metrics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp

/-! Integration of the isolated layer tests in reciprocal-square measure.
Order one is half the order-two kernel with d=c. -/
namespace SignedNL
open Real Set MeasureTheory intervalIntegral
noncomputable section

def kernel (c d w z : ℝ) := min (w*z) (min d (2*c-w*z)) / z^2

def K (c d w l r : ℝ) := ∫ z in l..r, kernel c d w z

def firstLayer (c w z : ℝ) := min (w*z/2) (c-w*z/2) / z^2

theorem half_layer (c w z : ℝ) : firstLayer c w z = kernel c c w z / 2 := by
  unfold firstLayer kernel
  rcases le_total (w*z) c with h|h
  · rw [min_eq_left (by linarith : w*z/2 ≤ c-w*z/2),
      min_eq_left (by linarith : c ≤ 2*c-w*z),min_eq_left h]
    ring
  · rw [min_eq_right (by linarith : c-w*z/2 ≤ w*z/2),
      min_eq_right (by linarith : 2*c-w*z ≤ c),
      min_eq_right (by linarith : 2*c-w*z ≤ w*z)]
    ring

theorem first_layer_integral (c w l r : ℝ) :
    (∫ z in l..r, firstLayer c w z) = K c c w l r / 2 := by
  simp only [half_layer,K,intervalIntegral.integral_div]

theorem ker_int (c d w : ℝ) {l r : ℝ} (hl : 0 < l) (hr : l ≤ r) :
    IntervalIntegrable (kernel c d w) volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hr]
  have hn : ∀ z ∈ Icc l r, z^2 ≠ 0 := fun z hz => pow_ne_zero 2 (hl.trans_le hz.1).ne'
  have h : Continuous (fun z : ℝ => min (w*z) (min d (2*c-w*z))) := by fun_prop
  exact h.continuousOn.div (by fun_prop : ContinuousOn (fun z : ℝ => z^2) (Icc l r)) hn

lemma K_mono {c d d' w l r : ℝ} (hl : 0 < l) (hr : l ≤ r) (hd : d ≤ d') :
    K c d w l r ≤ K c d' w l r := by
  refine integral_mono_on hr (ker_int _ _ _ hl hr) (ker_int _ _ _ hl hr) (fun z _ => ?_)
  exact div_le_div_of_nonneg_right
    (min_le_min le_rfl (min_le_min hd le_rfl)) (sq_nonneg _)

lemma K_scale {c : ℝ} (h : 0 ≤ c) (d w l r : ℝ) :
    K c (c*d) (c*w) l r = c * K 1 d w l r := by
  unfold K
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only [kernel]
  rw [← mul_div_assoc,mul_min_of_nonneg _ _ h,mul_min_of_nonneg _ _ h]
  ring_nf

def piece (l r A B : ℝ) := A*log (r/l) + B*(1/l-1/r)

theorem affine_eq {w d l r A B : ℝ} (hl : 0 < l) (hr : l ≤ r)
    (eq : ∀ z ∈ Icc l r, min (w*z) (min d (2*1-w*z)) = A*z+B) :
    K 1 d w l r = piece l r A B := by
  have hi : K 1 d w l r = (A*log r - B*r⁻¹) - (A*log l - B*l⁻¹) := by
    refine integral_eq_sub_of_hasDerivAt (f:=fun z => A*log z-B*z⁻¹) ?_
      (ker_int _ _ _ hl hr)
    rw [uIcc_of_le hr]
    intro z hz
    have hp := hl.trans_le hz.1
    unfold kernel
    rw [eq z hz]
    convert ((Real.hasDerivAt_log hp.ne').const_mul A).sub
      (((hasDerivAt_id' z).inv hp.ne').const_mul B) using 1
    field_simp
    ring
  rw [hi,piece,log_div (hl.trans_le hr).ne' hl.ne']
  ring

/-- The two clipped cuts i,j need only satisfy these endpoint checks. -/
theorem K_formula {d w l r i j : ℝ} (hd : d ≤ 1) (hw : 0 ≤ w)
    (hl : 0 < l) (hi : l ≤ i) (hj : i ≤ j) (hr : j ≤ r)
    (hA : l=i ∨ w*i ≤ d)
    (hB : i=j ∨ (d ≤ w*i ∧ w*j ≤ 2-d))
    (hC : j=r ∨ 2-d ≤ w*j) :
    K 1 d w l r = piece l i w 0 + piece i j 0 d + piece j r (-w) 2 := by
  have hi' := hl.trans_le hi
  have hj' := hi'.trans_le hj
  have h₁ : K 1 d w l i = piece l i w 0 := by
    rcases hA with e|h
    · subst i; simp [K,piece,hl.ne']
    refine affine_eq hl hi (fun z hz => ?_)
    have := mul_le_mul_of_nonneg_left hz.2 hw
    rw [min_eq_left (show w*z ≤ min d (2*1-w*z) from le_min (by linarith) (by linarith)),add_zero]
  have h₂ : K 1 d w i j = piece i j 0 d := by
    rcases hB with e|⟨h₁',h₂'⟩
    · subst j; simp [K,piece]
    refine affine_eq hi' hj (fun z hz => ?_)
    have he := mul_le_mul_of_nonneg_left hz.1 hw
    have ht := mul_le_mul_of_nonneg_left hz.2 hw
    rw [min_eq_left (by linarith : d ≤ 2*1-w*z),min_eq_right (by linarith : d ≤ w*z)]
    ring
  have h₃ : K 1 d w j r = piece j r (-w) 2 := by
    rcases hC with e|h
    · subst r; simp [K,piece,hj'.ne']
    refine affine_eq hj' hr (fun z hz => ?_)
    have := mul_le_mul_of_nonneg_left hz.1 hw
    rw [min_eq_right (by linarith : 2*1-w*z ≤ d),
      min_eq_right (by linarith : 2*1-w*z ≤ w*z)]
    ring
  rw [← h₁,← h₂,← h₃]
  unfold K
  rw [integral_add_adjacent_intervals (ker_int _ _ _ hl hi) (ker_int _ _ _ hi' hj),
      integral_add_adjacent_intervals (ker_int _ _ _ hl (hi.trans hj)) (ker_int _ _ _ hj' hr)]

end
end SignedNL
