import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.CancelDenoms
import Mathlib.NumberTheory.PythagoreanTriples

namespace Shuffle

/-- The small term has base W. S carries the larger exponent m. -/
structure Frame (S L W : ℕ) : Prop where
  s : 1 < S
  l : 4 ≤ L
  w : 1 < W
  sl : S < L
  slco : S.Coprime L
  swco : S.Coprime W
  lwco : L.Coprime W
  tri : S^2 + W^2 = L^2 ∨ S^2 + L^2 = W^2

def Near (S L W m n e : ℕ) : Prop :=
  S^m = L^n + W^e ∨ L^n = S^m + W^e

structure Case (S L W m n e : ℕ) : Prop extends Frame S L W where
  lo : 3 ≤ n
  mn : n < m
  hi : m < 2*n
  ee : e = 1 ∨ e = 2
  near : Near S L W m n e

def BealInput : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    3 ≤ x → 3 ≤ y → 3 ≤ z → a^x + b^y ≠ c^z

variable {S L W m n e : ℕ}

theorem Frame.w2 (t : Frame S L W) : W^2 < 2*L^2 := by
  have h := Nat.pow_lt_pow_left t.sl (by decide : 2 ≠ 0)
  rcases t.tri with h' | h' <;> omega

theorem Frame.s2 (t : Frame S L W) : 2*L ≤ S^2+1 := by
  rcases t.tri with h | h
  · have h' : W < L := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by have := t.s; nlinarith)
    have hh := Nat.pow_le_pow_left (show W + 1 ≤ L by omega) 2
    nlinarith
  · have h' : L < W := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by have := t.s; nlinarith)
    have hh := Nat.pow_le_pow_left (show L + 1 ≤ W by omega) 2
    nlinarith

theorem Frame.we (t : Frame S L W) (he : e = 1 ∨ e = 2) : W^e < 2*L^2 :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by have := t.w; omega) (by omega : e ≤ 2)) t.w2

theorem Frame.side_gap (t : Frame S L W) : W^2 < L^3 - S^3 := by
  have hn : L^2 + L*S + S^2 ≤ L^3 - S^3 := by
    have h := Nat.mul_le_mul_right (L^2 + L*S + S^2) (show S+1 ≤ L from t.sl)
    have hh : (S+1)*(L^2 + L*S + S^2) + L^3 = L*(L^2 + L*S + S^2) + (L^2 + L*S + S^2) + S^3 := by ring
    omega
  have hp : 0 < L*S := Nat.mul_pos (by have := t.l; omega) (by have := t.s; omega)
  rcases t.tri with h | h <;> omega

theorem Frame.order (t : Frame S L W) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (he : e = 1 ∨ e = 2) (h : Near S L W m n e) : Case S L W m n e := by
  have hS := t.s
  have hL := t.l
  have hW := t.we he
  have hmn : n < m := by
    by_contra! hle
    have gap : S^m + W^e < L^m := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
      have hh : S^3 + W^e < L^3 := by
        have h1 := t.side_gap
        have h2 := Nat.pow_le_pow_right (show 0 < W by have := t.w; omega) (show e ≤ 2 by omega)
        omega
      rw [pow_add, pow_add]
      have ht := Nat.mul_lt_mul_of_pos_right hh (show 0 < L^i by positivity)
      have hh1 := Nat.pow_le_pow_left t.sl.le i
      have hh2 := Nat.mul_le_mul_left (S^3) hh1
      have hh3 := Nat.le_mul_of_pos_right (W^e) (show 0 < L^i by positivity)
      rw [add_mul] at ht
      omega
    have hle' := Nat.pow_le_pow_right (show 0 < L by omega) hle
    rcases h with h|h <;> omega
  have hi : m < 2*n := by
    by_contra! hge
    have ht := t.s2
    have hh : L^3 + 2*L^2 < (S^2)^3 := by
      have h0 : (L+1)^3 ≤ (S^2)^3 := Nat.pow_le_pow_left (by omega) _
      nlinarith
    have h1 : L^n + 2*L^2 < (S^2)^n := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add, pow_add]
      have hb := Nat.mul_lt_mul_of_pos_right hh (show 0 < (S^2)^i by positivity)
      have hc := Nat.mul_le_mul_left (L^3) (Nat.pow_le_pow_left (show L ≤ S^2 by omega) i)
      have hd := Nat.le_mul_of_pos_right (2*L^2) (show 0 < (S^2)^i by positivity)
      rw [add_mul] at hb
      omega
    rw [← pow_mul] at h1
    have h2 := Nat.pow_le_pow_right (show 0 < S by omega) hge
    rcases h with h|h <;> omega
  exact ⟨t, hn, hmn, hi, he, h⟩

end Shuffle
