module

public import LyndonUllman.Algebra
public import LyndonUllman.Words

@[expose] public section

/-! Transfer from positive integer quotients to all nonzero rational parameters. -/

namespace LU

private def swapA : Letter → Letter
  | .a => .ai
  | .ai => .a
  | .b => .b
  | .bi => .bi

private theorem swapA_reduced {w : Word} (hw : Reduced w) : Reduced (w.map swapA) := by
  unfold Reduced at hw ⊢
  rw [List.isChain_map]
  refine List.IsChain.imp ?_ hw
  intro x y h he
  have hi : ∀ z : Letter, swapA (swapA z) = z := by intro z; cases z <;> rfl
  have hc : ∀ z : Letter, swapA z.inv = (swapA z).inv := by intro z; cases z <;> rfl
  exact h (by simpa only [← hc, hi] using congrArg swapA he)

private theorem eval_swapA (q : ℝ) (w : Word) :
    eval q (w.map swapA) = eval (-q) w := by
  have h : mat q ∘ swapA = mat (-q) := by
    funext x
    cases x <;> simp [swapA, mat]
  simp only [eval, List.map_map, h]

/-- The sign change swaps the two a letters and preserves the two b letters.
    The numerator and denominator used on the positive side are those of |q|. -/
theorem rational_transfer
    (pos : ∀ s t : ℕ, 0<s → 0<t → (s:ℝ)/t < 4 →
      ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval ((s:ℝ)/t) w = 1)
    (q : ℚ) (hq : q ≠ 0) (hb : |q| < 4) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval (q:ℝ) w = 1 := by
  let r : ℚ := |q|
  have hr : 0 < r := abs_pos.mpr hq
  have hn : 0 < r.num := Rat.num_pos.mpr hr
  have he : (r.num.natAbs : ℝ) / r.den = (r : ℝ) := by
    have hncast : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le]
    rw [hncast, Rat.cast_def]
  have hlt : (r.num.natAbs : ℝ) / r.den < 4 := by
    rw [he]
    exact_mod_cast (show r < 4 from hb)
  obtain ⟨w, hw, hne, hw1⟩ :=
    pos r.num.natAbs r.den (Int.natAbs_pos.mpr hn.ne') r.den_pos hlt
  rw [he] at hw1
  change eval (↑|q| : ℝ) w = 1 at hw1
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · rw [abs_of_neg hneg, Rat.cast_neg] at hw1
    exact ⟨w.map swapA, swapA_reduced hw, fun h => hne (List.map_eq_nil_iff.mp h),
      (eval_swapA _ w).trans hw1⟩
  · rw [abs_of_pos hpos] at hw1
    exact ⟨w, hw, hne, hw1⟩

end LU
