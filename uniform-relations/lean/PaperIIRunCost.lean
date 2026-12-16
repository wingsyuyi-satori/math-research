module

public import PaperIICost

@[expose] public section

/-! A reduced word with r syllables needs at most ceil(r/2) lower powers. -/
namespace PaperII.Cost
open LU LU.Continuant Runs

variable {s t M n : ℕ} {u v w : Word} {x y : Letter}

theorem sign_unique (h : y ≠ x.inv) (he : upper x = upper y) : x = y := by
  cases x <;> cases y <;> simp [upper,Letter.inv] at *

theorem first_run (hr : Reduced (x::w)) :
    ∃ n : ℕ, 0 < n ∧ ∃ v, x::w = List.replicate n x ++ v ∧
      ∀ y ∈ v.head?, upper x ≠ upper y := by
  induction w with
  | nil => exact ⟨1,by decide,[],rfl,by simp⟩
  | cons y w ih =>
    by_cases he : upper x = upper y
    · obtain ⟨hy,h⟩ := List.isChain_cons_cons.mp hr
      obtain rfl := sign_unique hy he
      obtain ⟨n,hn,v,hv,he⟩ := ih h
      exact ⟨n+1,by omega,v,by rw [List.replicate_succ,List.cons_append,← hv],he⟩
    exact ⟨1,by decide,y::w,rfl,by simpa using he⟩

theorem raw_from (s t : ℕ) (hM : 0 < M) (hr : Reduced (x::w)) :
    ∃ n, Raw s t M n (x::w) ∧ 2*n ≤ σ (x::w)+toll x := by
  induction hlen : w.length using Nat.strong_induction_on generalizing x w with
  | h n ih =>
    obtain ⟨k,hk,v,hv,hsep⟩ := first_run hr
    have hl := congrArg List.length hv
    rw [List.length_cons,List.length_append,List.length_replicate] at hl
    rw [hv] at hr ⊢
    have he : Separate (List.replicate k x) v := by
      simpa [Separate,List.getLast?_replicate,hk.ne'] using hsep
    have hσ : σ (List.replicate k x ++ v) = 1+σ v := by
      rw [σ,he.powers_append,(single x k hk).content,List.length_append]
      rfl
    rw [hσ]
    cases v with
    | nil =>
      rw [List.append_nil,σ_nil]
      exact ⟨_,run s t hM x k,by unfold toll; split <;> omega⟩
    | cons y v =>
      have hr' : Reduced (y::v) := (List.isChain_append.mp hr).2.1
      rw [List.length_cons] at hl
      obtain ⟨n,hn,hc⟩ := ih v.length (by omega) hr' rfl
      refine ⟨_,(run s t hM x k).append hn,?_⟩
      have he := hsep y (by simp)
      unfold toll at hc ⊢
      cases hx : upper x <;> cases hy : upper y <;> simp [hx,hy] at he hc ⊢ <;> omega

theorem half (s t : ℕ) (hM : 0 < M) (hr : Reduced w) :
    ∃ n, Raw s t M n w ∧ 2*n ≤ σ w+1 := by
  cases w with
  | nil => exact ⟨0,Raw.nil _ _ _,by simp⟩
  | cons x w =>
    obtain ⟨n,hn,he⟩ := raw_from s t hM hr
    exact ⟨n,hn,by unfold toll at he; split at he <;> omega⟩

theorem Raw.split (hM : 0 < M) (h : Raw s t M n w) (he : w = u++v) :
    ∃ i j, Raw s t M i u ∧ Raw s t M j v ∧ i+j ≤ n+(M+1) := by
  induction h generalizing u v with
  | small hr hl hd =>
    rw [he] at hr hl
    obtain ⟨i,hi,hi'⟩ := half s t hM (w := u) (List.isChain_append.mp hr).1
    obtain ⟨j,hj,hj'⟩ := half s t hM (w := v) (List.isChain_append.mp hr).2.1
    exact ⟨i,j,hi,hj,by have := σ_cut u v; omega⟩
  | lower x hx k =>
    have h : List.replicate k x = List.replicate u.length x ++ List.replicate v.length x := by
      rw [← List.replicate_add,← List.length_append,← he,List.length_replicate]
    have h' := List.append_inj (he.symm.trans h) (List.length_replicate).symm
    exact ⟨1,1,by rw [h'.1]; exact Raw.lower x hx _,by rw [h'.2]; exact Raw.lower x hx _,by omega⟩
  | @append i j a b ha hb h1 h2 =>
    rcases List.append_eq_append_iff.mp he with ⟨l,rfl,hl⟩|⟨l,rfl,hl⟩
    · obtain ⟨r,d,hr,hd,hle⟩ := h2 hl
      exact ⟨_,_,ha.append hr,hd,by omega⟩
    obtain ⟨r,d,hr,hd,hle⟩ := h1 rfl
    rw [hl]
    exact ⟨_,_,hr,hd.append hb,by omega⟩

end PaperII.Cost
