module

public import PaperIIExplicit
public import LUPlus.Continuant.Interval

@[expose] public section

namespace PaperII.Quota
open LU Runs LU.Continuant
noncomputable section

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
private theorem swap_runs (w : Word) : σ (w.map swapA) = σ w := by
  have h (x) : upper (swapA x) = upper x := by cases x <;> rfl
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => cases x <;> rfl
    | cons y xs =>
      rw [List.map_cons,List.map_cons,σ_step,σ_step x,h,h]
      rw [List.map_cons] at ih
      rw [ih]

theorem signed_finite {s t M : ℕ} {y : ℝ} (h : Inputs s t M y)
    (q : ℚ) (he : |q| = (s:ℚ)/t) :
    let p := setup s t M y
    ∃ x : Word, x ≠ [] ∧ Reduced x ∧ eval (q:ℝ) x = 1 ∧
      x.length ≤ 2*p.d p.N ∧ σ x ≤ 2*p.f p.N := by
  obtain ⟨x,hn,hr,hx,hl,hf⟩ := (tune h).certificate
  have hq : |(q:ℝ)| = (s:ℝ)/t := by rw [← Rat.cast_abs,he]; push_cast; rfl
  change eval (s/(t:ℝ)) x = 1 at hx
  rw [← hq] at hx
  rcases le_or_gt 0 (q:ℝ) with hp|hp
  · rw [abs_of_nonneg hp] at hx
    exact ⟨x,hn,hr,hx,hl,hf⟩
  rw [abs_of_neg hp] at hx
  exact ⟨x.map swapA,by simpa using hn,swapA_reduced hr,(eval_swapA _ x).trans hx,
    by simpa using hl,by rwa [swap_runs]⟩

theorem odd_list {s t M : ℕ} {y : ℝ} (h : Inputs s t M y)
    (q : ℚ) (he : |q| = (s:ℚ)/t) :
    let p := setup s t M y
    ∃ ns : List ℤ, Nonzero ns ∧ ns.length % 2 = 1 ∧ 5 ≤ ns.length ∧
      ns.length ≤ 2*p.f p.N-1 ∧ weight ns ≤ 2*p.d p.N-1 ∧
      ∀ ξ : ℂ, ξ^2 = -(q:ℂ) → (K ns).eval₂ (Int.castRingHom ℂ) ξ = 0 := by
  have hs := h.numerator
  have ht := h.denominator
  have hq := abs_pos.mp (by rw [he]; positivity : 0 < |q|)
  obtain ⟨x,hn,hr,hx,hl,hf⟩ := signed_finite h q he
  obtain ⟨hz,ho,h5,_,hw,hd,_⟩ := extract_valid hq hr hn hx
  have hc : (extract x).length < σ x := extract_lt_syllableCount hr hn
  refine ⟨_,hz,ho,h5,Nat.le_sub_one_of_lt (hc.trans_le hf),
    Nat.le_sub_one_of_lt (hw.trans_le hl),?_⟩
  exact K_root_of_D (m:=(extract x).length/2) (by omega) hd

end
end PaperII.Quota
