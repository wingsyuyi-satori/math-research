module

public import PaperIIFibres
public import PaperIIGrid

@[expose] public section

namespace PaperII.Quota
open LU Runs Cost Finset

/-- The two search limits are independent and both must hold. -/
structure Short (d f : ℕ) (x : Word) : Prop where
  red : Reduced x
  len : x.length ≤ d
  syl : σ x ≤ f

structure Member (s t M d f n : ℕ) (x : Word) : Prop extends Short d f x where
  paid : cost s t M x ≤ n
  height : Bound 10 (eval (s/(t:ℝ)) x)

/-- A nonempty subfamily suffices at every stage. -/
structure Pool (s t M d f n : ℕ) (A : Finset Word) : Prop where
  ne : A.Nonempty
  mem : ∀ x ∈ A, Member s t M d f n x

def Cert (q : ℝ) (d f : ℕ) := ∃ x, x ≠ [] ∧ Short (2*d) (2*f) x ∧ eval q x = 1

variable {s t M d f n u d' f' : ℕ} {x y : Word} {A : Finset Word} {q : ℝ}

theorem Short.inv (h : Short d f x) : Short d f (invWord x) :=
  ⟨h.red.invWord,by simpa using h.len,by simpa using h.syl⟩

theorem Short.mono (h : Short d f x) (hd : d ≤ d') (hf : f ≤ f') : Short d' f' x :=
  ⟨h.red,h.len.trans hd,h.syl.trans hf⟩

theorem Short.diff (hx : Short d f x) (hy : Short d f y) : Short (2*d) (2*f) (Runs.diff x y) :=
  ⟨diff_reduced hx.red hy.red,(diff_length _ _).trans (by rw [two_mul];exact Nat.add_le_add hy.len hx.len),
    (σ_diff _ _).trans (by rw [two_mul];exact Nat.add_le_add hy.syl hx.syl)⟩

theorem Short.unique (h : ¬ Cert q d f) (hx : Short d f x) (hy : Short d f y)
    (he : eval q x = eval q y) : x = y := by
  by_contra hn
  obtain ⟨_,hne,hv⟩ := close_word hx.red hy.red hn he
  exact h ⟨_,hne,hx.diff hy,hv⟩

theorem Pool.bounds (h : Pool s t M d f n A) (ht : 0 < t) (hu : 1 ≤ u) (htu : t ≤ 2^u)
    (hM : 0 < M) (hn : ¬ Cert (s/(t:ℝ)) d f) :
    0 ≤ L (#A) ∧ L (#A) ≤ 4*u*((n:ℝ)+4) ∧ L (#A) ≤ (2*u+1)*(n:ℝ)+(11+u) := by
  have hp := card_pos.mpr h.ne
  obtain ⟨hr,hs⟩ := Grid.grid (s:=s) (n:=n) (A:=A) ht hu htu hM
    (fun x hx => (h.mem x hx).height) (fun x hx => (h.mem x hx).paid)
    (fun x hx y hy => Short.unique hn (h.mem x hx).toShort (h.mem y hy).toShort)
  refine ⟨log_nonneg hp,?_,?_⟩
  · have he := log_nat hp hr
    rw [log_pow'] at he
    push_cast at he
    exact he
  have he := log_le (by positivity) hs
  rw [L,Real.logb_mul (by positivity) (by positivity)] at he
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),add_comm (1:ℝ)] at he
  change L _ ≤ _ * 1 + L _ at he
  push_cast at he
  linarith only [he,log_upper u]

end PaperII.Quota
