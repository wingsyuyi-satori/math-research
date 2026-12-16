module

public import PaperIIDifference
public import PaperIIBoxes
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace PaperII.Quota
open Finset

variable {α β : Type} [DecidableEq β] {U : Finset α} {V : Finset β} {f : α → β}

theorem total_bound (h : Set.MapsTo f ↑U ↑V) {b : ℕ}
    (hf : ∀ y ∈ V, #{x ∈ U | f x = y} ≤ b) :
    #U ≤ #V * b := by
  rw [card_eq_sum_card_fiberwise h]
  exact sum_le_card_nsmul V _ b hf

theorem largest (hU : U.Nonempty) (h : Set.MapsTo f ↑U ↑V) :
    ∃ y ∈ V, ∃ W : Finset α, W.Nonempty ∧
      (∀ x ∈ W, x ∈ U ∧ f x = y) ∧ #U ≤ #V * #W := by
  obtain ⟨a,ha⟩ := hU
  obtain ⟨y,hy,hm⟩ := exists_max_image V (fun j => #{x ∈ U | f x = j}) ⟨f a,h ha⟩
  have hh := total_bound h hm
  exact ⟨y,hy,_,card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr ⟨a,ha⟩).trans_le hh)),
    fun _ hx => mem_filter.mp hx,hh⟩

theorem pigeon {k : ℕ} (f : α → Fin k) (hU : U.Nonempty) :
    ∃ a ∈ U, ∃ W : Finset α, (∀ x ∈ W, x ∈ U ∧ f x = f a) ∧ #U ≤ k * #W := by
  obtain ⟨_,_,W,⟨a,ha⟩,hw,hm⟩ := largest (f:=f) (V:=univ) hU (fun _ _ => mem_univ _)
  exact ⟨a,(hw _ ha).1,W,fun x hx => ⟨(hw x hx).1,(hw x hx).2.trans (hw a ha).2.symm⟩,
    by simpa using hm⟩

noncomputable abbrev L := Real.logb 2

theorem log_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y :=
  (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hx (hx.trans_le h)).mpr h

theorem log_nat {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : L a ≤ L b :=
  log_le (by positivity) (by exact_mod_cast h)

theorem log_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    L (↑(a*b : ℕ)) = L a + L b := by
  rw [Nat.cast_mul,L,Real.logb_mul (by positivity) (by positivity)]

@[simp] theorem log_two : L 2 = 1 := Real.logb_self_eq_one (by norm_num)

@[simp] theorem log_pow (n : ℕ) : L ((2:ℝ)^n) = n := by
  rw [L,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

@[simp] theorem log_pow' (n : ℕ) : L (↑(2^n:ℕ)) = n := by push_cast; exact log_pow n

theorem log_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ L n :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

theorem log_upper (n : ℕ) : L (n+1) ≤ n := by
  have hh : n+1 ≤ 2^n := Nat.lt_two_pow_self
  simpa using (log_nat (by omega) hh)

end PaperII.Quota
