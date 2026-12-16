module

public import PaperIIGlobal

@[expose] public section

namespace PaperII.CatalanLimit
noncomputable section


open Paths Columns Filter Topology

def walks (n h : ℕ) := Paths.W 1 1 0 n h

theorem start (n : ℕ) : walks (n+1) 0 = walks n 1 := by
  unfold walks
  rw [recurrence]
  simp [Fin.sum_univ_two,Paths.step]

theorem next (n h : ℕ) :
    walks (n+1) (h+1) = walks n (h+2) + walks n h := by
  unfold walks
  rw [recurrence]
  simp [Fin.sum_univ_two,Paths.step]

theorem above (n h : ℕ) (hh : n < h) : walks n h = 0 := by
  induction n generalizing h with
  | zero => simp [walks,hh.ne']
  | succ n ih =>
    cases h with
    | zero => omega
    | succ h => rw [next,ih _ (by omega),ih _ (by omega),add_zero]

theorem exact (n : ℕ) : walks n n = 1 := by
  induction n with
  | zero => simp [walks]
  | succ n ih => rw [next,above _ _ (by omega),zero_add,ih]

/-- Return count from height h with k up-steps. This binomial
difference also proves the reflection count without enumerating paths. -/
theorem ballot (n h k : ℕ) (hn : n = h+2*k) :
    walks n h = n.choose (h+k) - (n.choose (h+k+1):ℝ) := by
  induction n generalizing h k with
  | zero =>
    obtain ⟨rfl,rfl⟩ : h = 0 ∧ k = 0 := by omega
    simp [walks]
  | succ n ih =>
    cases k with
    | zero =>
      have hh : h = n+1 := by omega
      rw [hh,exact]
      simp
    | succ k =>
      cases h with
      | zero =>
        have he : n.choose (k+1) = n.choose k := by
          rw [← Nat.choose_symm (show k ≤ n by omega),show n-k=k+1 by omega]
        simp only [zero_add] at *
        rw [start,ih 1 k (by omega),Nat.choose,Nat.choose,add_comm 1 k,he]
        push_cast
        ring
      | succ h =>
        rw [next,ih _ k (by omega),ih _ (k+1) (by omega),
          show h+1+(k+1)=h+k+1+1 by omega,show h+2+k=h+k+1+1 by omega,
          show h+(k+1)=h+k+1 by omega,Nat.choose,Nat.choose]
        push_cast
        ring

end
end PaperII.CatalanLimit
