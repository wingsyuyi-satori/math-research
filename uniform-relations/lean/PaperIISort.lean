module

public import PaperIIRemainder

@[expose] public section

namespace PaperII.Digits
open LU.Continuant
noncomputable section

def Ranked (A : ℕ) (u : List ℕ) := ∀ x ∈ u, x ≤ A * prior x u

variable {u : List ℕ} {A b r : ℕ}

theorem prior_le (b : ℕ) (hu : ∀ x ∈ u, 0 < x) : prior b u ≤ u.prod := by
  induction u with
  | nil => simp [prior]
  | cons x u ih =>
    have hx := hu x (List.mem_cons_self ..)
    have h := ih (fun y hy => hu _ (List.mem_cons_of_mem _ hy))
    by_cases he : x < b
    · simpa [prior,he] using Nat.mul_le_mul_left x h
    have he' : prior b u ≤ x*u.prod := h.trans (Nat.le_mul_of_pos_left _ hx)
    simpa [prior,he] using he'

theorem prior_erase (hb : b ∈ u) (hr : r ≤ b) : prior r u = prior r (u.erase b) := by
  have hh := ((List.perm_cons_erase hb).filter (fun y => decide (y < r))).prod_eq
  simpa [prior,not_lt_of_ge hr] using hh

theorem ranked_bound (hu : ∀ x ∈ u, 0 < x) (h : Ranked A u) :
    u.prod ≤ A^(2^u.length-1) ∧ ∀ x ∈ u, x ≤ A^(2^(u.length-1)) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hnil : u = []
    · simp [hnil] at hn
      simp [hnil,← hn]
    let b := u.max hnil
    have hb : b ∈ u := List.max_mem hnil
    have hm : ∀ x ∈ u, x ≤ b := fun _ hx => List.le_max_of_mem hx
    have hl := List.length_erase_of_mem hb
    have hp := List.length_pos_iff.mpr hnil
    have hh : ∀ x ∈ u.erase b, 0 < x := fun _ hx => hu _ (List.mem_of_mem_erase hx)
    have hr : Ranked A (u.erase b) := by
      intro x hx
      have hx' := List.mem_of_mem_erase hx
      rw [← prior_erase hb (hm _ hx')]
      exact h x hx'
    have hx := (ih (n-1) (by omega) hh hr (hl.trans (by rw [hn]))).1
    have h1 : b ≤ A^(2^(n-1)) := by
      have hz := h b hb
      rw [prior_erase hb le_rfl] at hz
      apply hz.trans
      apply (Nat.mul_le_mul_left _ ((prior_le _ hh).trans hx)).trans
      rw [← pow_succ',Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity))]
    refine ⟨?_,fun x hxu => (hm _ hxu).trans h1⟩
    rw [← List.prod_erase hb]
    apply (Nat.mul_le_mul h1 hx).trans
    rw [← pow_add,show 2^(n-1)+(2^(n-1)-1) = 2^n-1 by
      have he : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      omega]

theorem ranked_of_clear {l : List ℤ} {s t : ℤ} {m : ℕ}
    (hs : s.natAbs ≤ m) (ht : t.natAbs ≤ m) (hn : Nonzero l)
    (he : cleared s t anyDigit l = 0)
    (hz : ∀ r ∈ l.map Int.natAbs, cleared s t (small r) l ≠ 0) :
    Ranked (H m l.length) (l.map Int.natAbs) := by
  intro r hr
  have h := Int.natAbs_le_of_dvd_ne_zero (large_dvd s t r l) (hz _ hr)
  have hh := remainder hs ht hn r
  unfold err at hh
  rw [he,zero_sub,Int.natAbs_neg,mass_factor r l] at hh
  apply Nat.le_of_mul_le_mul_left _ (large_pos r hn)
  apply ((Nat.mul_le_mul_right r h).trans hh).trans
  exact le_of_eq (by ring)

end
end PaperII.Digits
