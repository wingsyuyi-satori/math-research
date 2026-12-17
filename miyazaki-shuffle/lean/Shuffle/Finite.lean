import Shuffle.FiniteCore
import Shuffle.Params

namespace Shuffle
variable {S L W m n e : ℕ}

theorem Case.not_away (t : Case S L W m n e) (hn : n ≤ 10) (h : away S L W = true) :
    False := by
  have h1 := t.lo
  have h2 := t.mn
  have h3 := t.hi
  unfold away at h
  have ht := below_true h (show n-3 < 8 by omega)
  dsimp only at ht
  rw [Nat.sub_add_cancel h1] at ht
  have he := below_true ht (show m-(n+1) < n-1 by omega)
  rw [Nat.add_sub_of_le (show n+1 ≤ m by omega)] at he
  have hq : L^n - S^m + (S^m - L^n) = W^e := by
    rcases t.near with h|h <;> omega
  rw [hq] at he
  rcases t.ee with h|h <;> subst e <;> simp [sq] at he

private theorem verified {f g : ℕ} (hg : 0 < g) (hf : g < f)
    (hh : f*f + g*g < 24000) :
    testPair f g = true := by
  have hb : f < 155 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have hrow := smallRows (show f-1 < 156 by omega)
  unfold testRow at hrow
  have hx := below_true hrow (show g-1 < f-1 by omega)
  simpa only [Nat.sub_add_cancel hg, Nat.sub_add_cancel (show 1 ≤ f by omega)] using hx

theorem Case.small (t : Case S L W m n e) (small : L < 16384) (hn : n ≤ 10) :
    False := by
  have hs : 0 < S := by have := t.s; omega
  have hw : 0 < W := by have := t.w; omega
  have hl : 0 < L := by have := t.l; omega
  have hw' : W < 24000 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    have hL := Nat.pow_lt_pow_left small (by decide : 2 ≠ 0)
    have := t.w2
    omega
  apply t.not_away hn
  rcases t.tri with h|h
  · obtain ⟨f,g,hg,hf,hc,hab⟩ := parameters hs hw hl h t.swco
    have hx := verified hg hf (by omega)
    simp only [testPair, Bool.and_eq_true] at hx
    rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hc,hb]; exact hx.1.1
    · rw [hb,hc,ha]; exact hx.1.2
  · obtain ⟨f,g,hg,hf,hc,hab⟩ := parameters hs hl hw h t.slco
    have hx := verified hg hf (by omega)
    simp only [testPair, Bool.and_eq_true] at hx
    have hslt := t.sl
    rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [← ha, ← hb, min_eq_left hslt.le, max_eq_right hslt.le, ← hc] at hx
      exact hx.2
    · rw [← ha, ← hb, min_eq_right hslt.le, max_eq_left hslt.le, ← hc] at hx
      exact hx.2

end Shuffle
