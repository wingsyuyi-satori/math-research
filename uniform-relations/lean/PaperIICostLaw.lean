module

public import PaperIIRunCost
public import PaperIISeq

@[expose] public section
/-! Exact free group cost and the cost of the second-phase suffixes. -/
namespace PaperII.Cost
open LU Runs Blocks
noncomputable section

variable {s t M R : ℕ} {u v w : Word}

theorem subadd (s t : ℕ) (hM : 0 < M) (u v : Word) :
    cost s t M (u++v) ≤ cost s t M u + cost s t M v :=
  ((cost_paid s t hM u).append (cost_paid s t hM v)).bound

theorem inverted (s t : ℕ) (hM : 0 < M) (w : Word) :
    cost s t M (invWord w) = cost s t M w := by
  exact le_antisymm (cost_paid s t hM w).invert.bound (by
    simpa using (cost_paid s t hM (invWord w)).invert.bound)

theorem congr (s t : ℕ) (hM : 0 < M) (he : freeWord u = freeWord v) :
    cost s t M u = cost s t M v :=
  le_antisymm ((cost_paid s t hM v).congr he.symm).bound ((cost_paid s t hM u).congr he).bound

theorem length_bound (s t : ℕ) (hM : 0 < M) (w : Word) : cost s t M w ≤ w.length := by
  obtain ⟨_,hn,hl⟩ := feasible s t hM w
  exact hn.paid.bound.trans hl

theorem denominator (s : ℕ) (ht : 0 < t) (hM : 0 < M) (w : Word) :
    Den t (cost s t M w) (eval (s/(t:ℝ)) w) := (cost_paid s t hM w).denom ht

theorem cut (s t : ℕ) (hM : 0 < M) (hr : Reduced (u++v)) :
    cost s t M u + cost s t M v ≤ cost s t M (u++v) + (M+1) := by
  obtain ⟨w,hw,he⟩ := cost_paid s t hM (u++v)
  obtain ⟨a,b,hu,ha,hb⟩ := visit hr he
  obtain ⟨i,j,h1,h2,h3⟩ := hw.split hM hu
  exact (Nat.add_le_add (h1.paid.congr ha).bound (h2.paid.congr hb).bound).trans h3

theorem free_block (ht : 0 < t) (hs : 0 < s) (hM : 0 < M) {o : Bool} {p : Pairs}
    (hp : p ∈ family s t M R o) : Raw s t M 0 (ordered o p) := by
  obtain ⟨hc,hl⟩ := family_code ht hs hM hp
  exact Raw.small hc.red (by rw [σ,hc.content,hl]) (family_iff.mp hp).2

theorem free_chain (ht : 0 < t) (hs : 0 < s) (hM : 0 < M) {o : Bool} {l : Blocks.Chain}
    (ha : ∀ p ∈ l, p ∈ family s t M R o) :
    cost s t M (encode o l) = 0 := by
  suffices h : Raw s t M 0 (encode o l) from Nat.eq_zero_of_le_zero h.paid.bound
  induction l with
  | nil => exact Raw.nil _ _ _
  | cons p l ih =>
    obtain ⟨h1,h2⟩ := List.forall_mem_cons.mp ha
    exact (ih h2).append (free_block ht hs hM h1)

end
end PaperII.Cost
