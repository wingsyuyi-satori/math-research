module

public import PaperIIPackedAction

@[expose] public section

namespace PaperII.Packed
noncomputable section


variable {d p e n : ℕ}

/-- Two consecutive profiles. The dummy row at index −1 is zero. -/
def profile (p e : ℕ) : ℕ → (ℕ → ℕ) × (ℕ → ℕ)
  | 0 => (fun i => if i = 0 then 1 else 0, fun _ => 0)
  | n+1 =>
    let z := profile p e n
    (action p e z.1 z.2,z.1)

theorem size_pos (hp : 0 < p) (e : ℕ) : 0 < size p e := by unfold size;positivity

theorem profile_bound (hp : 0 < p) (e n : ℕ) :
    (∀ i, (profile p e n).1 i ≤ size p e^n) ∧
    (∀ i, (profile p e n).2 i ≤ size p e^n) := by
  induction n with
  | zero => simp only [profile,pow_zero];constructor <;> intro i <;> (try split_ifs) <;> simp
  | succ n ih =>
    simp only [profile,pow_succ']
    exact ⟨action_le ih.1 ih.2,fun i => (ih.1 i).trans (Nat.le_mul_of_pos_left _ (size_pos hp _))⟩

theorem simulate (hp : 0 < p) (ht : size p e^n < 2^d) :
    atHeight (2^d) (run d p e n).1 = (profile p e n).1 ∧
    atHeight (2^d) (run d p e n).2 = (profile p e n).2 := by
  induction n with
  | zero =>
    rw [pow_zero] at ht
    simp only [profile,run]
    constructor
    · funext i
      by_cases hi : i = 0
      · simp [atHeight,hi,Nat.mod_eq_of_lt ht]
      have hl := ht.trans_le (Nat.le_self_pow hi _)
      simp [atHeight,hi,Nat.div_eq_of_lt hl]
    funext i
    simp [atHeight]
  | succ n ih =>
    rw [pow_succ'] at ht
    obtain ⟨hx,hy⟩ := ih ((Nat.le_mul_of_pos_left _ (size_pos hp _)).trans_lt ht)
    obtain ⟨ha,hb⟩ := profile_bound hp e n
    rw [← hx] at ha
    rw [← hy] at hb
    simp only [profile,run]
    refine ⟨funext fun i => ?_,hx⟩
    rw [digit_step hp ha hb ht,hx,hy]

theorem value_profile (hp : 0 < p) (ht : size p e^n < 2^d) :
    value d p e n = (profile p e n).1 0 := by
  simpa [atHeight,value] using congrFun (simulate hp ht).1 0

theorem profile_recurrence (p e n h : ℕ) :
    (profile p e (n+1)).1 h =
      (∑ i : Fin (e+1), weight p h i.val * (profile p e n).1 (h+e-2*i.val)) +
      if n = 0 then 0 else if e < h then p*(profile p e (n-1)).1 h else 0 := by
  rw [profile]
  simp only [action]
  cases n <;> simp [profile]

end
end PaperII.Packed
