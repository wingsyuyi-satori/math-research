module

public import LUPlus.Continuant.Syllables

@[expose] public section

/-!
# A linear syllable code for both orders

Separate means that no syllable straddles the indicated join.
The content of a run is its signed exponent, as in the continuant proof.
-/
namespace PaperII.Runs
open LU LU.Continuant

def starts (b : Bool) (w : Word) := ∃ x, w.head? = some x ∧ upper x = b
def ends (b : Bool) (w : Word) := ∃ x, w.getLast? = some x ∧ upper x = b
def Separate (u v : Word) := ∀ x ∈ u.getLast?, ∀ y ∈ v.head?, upper x ≠ upper y
def σ (w : Word) := (powers w).length

structure Code (a b : Bool) (w : Word) (ns : List ℤ) : Prop where
  red : Reduced w
  beginAt : starts a w
  endAt : ends b w
  content : powers w = ns
  back : powers w.reverse = ns.reverse

variable {a b c d : Bool} {u v w : Word} {ns ms : List ℤ} {x y : Letter}

theorem starts.ne (h : starts a w) : w ≠ [] := by
  rintro rfl
  simp [starts] at h

theorem starts.append (h : starts a u) (v : Word) : starts a (u++v) := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨x,by simp [List.head?_append,hx],hy⟩

theorem ends.append (h : ends b v) (u : Word) : ends b (u++v) := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨x,by simp [List.getLast?_append,hx],hy⟩

theorem separate_of (hu : ends b u) (hv : starts c v) (hne : b ≠ c) :
    Separate u v := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  simpa [Separate,hx,hy] using hne

theorem Separate.reduce (h : Separate u v) (hu : Reduced u) (hv : Reduced v) :
    Reduced (u++v) := by
  apply List.IsChain.append hu hv
  rintro x hx y hy rfl
  exact (h x hx _ hy) (by cases x <;> rfl)

theorem Separate.rev (h : Separate u v) : Separate v.reverse u.reverse := by
  unfold Separate
  rw [List.getLast?_reverse,List.head?_reverse]
  exact fun y hy x hx => (h x hx y hy).symm

theorem σ_step (x y : Letter) (w : Word) :
    σ (x::y::w) = σ (y::w) + if upper x = upper y then 0 else 1 := by
  unfold σ
  rw [powers]
  split <;> simp

theorem powers_ne (x : Letter) (u : Word) : powers (x::u) ≠ [] := by
  have h : 0 < σ (x::u) := by
    induction u generalizing x with
    | nil => exact Nat.one_pos
    | cons y u ih => rw [σ_step]; exact Nat.add_pos_left (ih _) _
  exact List.ne_nil_of_length_pos h

theorem Separate.powers_append (h : Separate u v) : powers (u++v) = powers u ++ powers v := by
  induction u with
  | nil => simp [powers]
  | cons x u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [powers]
      | cons y v =>
        have hh : upper x ≠ upper y := by simpa [Separate] using h
        simp only [List.cons_append,List.nil_append,powers,hh,ite_false]
    | cons y u =>
      have h' : Separate (y::u) v := by simpa [Separate] using h
      have he := ih h'
      rw [List.cons_append,List.cons_append,powers]
      conv_rhs => rw [powers]
      rw [List.cons_append] at he
      rw [he]
      split
      · cases hu : powers (y::u) with
        | nil => exact (powers_ne y u hu).elim
        | cons => rfl
      rfl

theorem reverse_reduced (h : Reduced w) : Reduced w.reverse := by
  rw [Reduced,List.isChain_reverse]
  apply List.IsChain.imp _ h
  intro x y hxy hyx
  exact hxy (by rw [hyx,Letter.inv_inv])

theorem Code.append (h : Code a b u ns) (k : Code c d v ms) (hne : b ≠ c) :
    Code a d (u++v) (ns++ms) := by
  have hs := separate_of h.endAt k.beginAt hne
  exact ⟨hs.reduce h.red k.red,h.beginAt.append v,k.endAt.append u,
    by rw [hs.powers_append,h.content,k.content],
    by rw [List.reverse_append,hs.rev.powers_append,h.back,k.back,List.reverse_append]⟩

theorem Code.rev (h : Code a b w ns) : Code b a w.reverse ns.reverse := by
  refine ⟨reverse_reduced h.red,?_,?_,h.back,by simpa using h.content⟩
  · simpa [starts,ends,List.head?_reverse] using h.endAt
  simpa [ends,starts,List.getLast?_reverse] using h.beginAt

theorem replicate_content (x : Letter) (n : ℕ) :
    powers (List.replicate (n+1) x) = [(n+1:ℕ)*sign x] := by
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    rw [List.replicate_succ] at ih
    rw [List.replicate_succ,List.replicate_succ,powers,ite_eq_left rfl,ih]
    simp
    ring

theorem single (x : Letter) (n : ℕ) (hn : 0 < n) :
    Code (upper x) (upper x) (List.replicate n x) [(n:ℤ)*sign x] := by
  have he : powers (List.replicate n x) = [(n:ℤ)*sign x] := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact replicate_content x m
  exact ⟨reduced_replicate _ _,⟨x,by simp [List.head?_replicate,hn.ne'],rfl⟩,
    ⟨x,by simp [List.getLast?_replicate,hn.ne'],rfl⟩,he,by simpa using he⟩

end PaperII.Runs
