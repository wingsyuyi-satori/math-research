module

public import PaperIICuts

@[expose] public section
/-!
# Denominator cost

A paid factor consists of a single lower power. All upper powers are
free. The zero-cost rule also applies to every integral reduced block
of at most 2M syllables, including the integral lower powers.
-/
namespace PaperII.Cost
open LU LU.Continuant Runs
noncomputable section

inductive Raw (s t M : ℕ) : ℕ → Word → Prop
  | small {w} (hr : Reduced w) (hl : σ w ≤ 2*M)
      (hd : Den t 0 (eval (s/(t:ℝ)) w)) : Raw s t M 0 w
  | lower (x : Letter) (hx : upper x = false) (n : ℕ) :
      Raw s t M 1 (List.replicate n x)
  | append {n m : ℕ} {u v : Word} :
      Raw s t M n u → Raw s t M m v → Raw s t M (n+m) (u++v)

def Paid (s t M : ℕ) (w : Word) (d : ℕ) :=
  ∃ u, Raw s t M d u ∧ freeWord u = freeWord w

variable {s t M n m : ℕ} {u v w : Word} {x y : Letter}

theorem Raw.nil (s t M : ℕ) : Raw s t M 0 [] :=
  .small (by simp [Reduced]) (by simp) (by simpa using den_one t)

theorem inv_replicate (n : ℕ) (x : Letter) :
    invWord (List.replicate n x) = List.replicate n x.inv := by simp [invWord]

theorem Raw.invert (h : Raw s t M n w) : Raw s t M n (invWord w) := by
  induction h with
  | small hr hl hd =>
    exact .small hr.invWord (by rwa [σ_inv]) (by rw [eval_invWord]; exact hd.adj)
  | lower x hx n =>
    rw [inv_replicate]
    exact .lower _ (by rwa [upper_inv]) _
  | append _ _ hu hv =>
    rw [invWord_append,add_comm]
    exact hv.append hu

theorem den_lower (s t n : ℕ) (ht : 0 < t) :
    Den t 1 (eval (s/(t:ℝ)) (List.replicate n .a)) := by
  have ht' : (t:ℝ) ≠ 0 := by positivity
  rw [eval_replicate_a]
  have hh : (t:ℝ) * (n*(s/(t:ℝ))) = n*s := by field_simp
  intro i j
  fin_cases i <;> fin_cases j <;> simp [A,hh] <;>
    first | (refine ⟨0,?_⟩; simp; done) | (refine ⟨t,?_⟩; simp; done) |
      (refine ⟨(n:ℤ)*s,?_⟩; simp)

theorem Raw.denom (ht : 0 < t) (h : Raw s t M n w) :
    Den t n (eval (s/(t:ℝ)) w) := by
  induction h with
  | small _ _ hd => exact hd
  | lower x hx n =>
    cases x with
    | a => exact den_lower s t n ht
    | ai =>
      have he : Letter.ai = Letter.a.inv := rfl
      rw [he,← inv_replicate,eval_invWord]
      exact (den_lower s t n ht).adj
    | b | bi => contradiction
  | append _ _ hu hv => rw [eval_append]; exact hu.mul hv

theorem Paid.denom (ht : 0 < t) (h : Paid s t M w n) :
    Den t n (eval (s/(t:ℝ)) w) := by
  obtain ⟨u,hu,he⟩ := h
  rw [← free_eval he]
  exact hu.denom ht

theorem Raw.paid (h : Raw s t M n w) : Paid s t M w n := ⟨w,h,rfl⟩

theorem Paid.append (hu : Paid s t M u n) (hv : Paid s t M v m) :
    Paid s t M (u++v) (n+m) := by
  obtain ⟨x,hx,he⟩ := hu
  obtain ⟨y,hy,hf⟩ := hv
  exact ⟨_,hx.append hy,by rw [free_append,free_append,he,hf]⟩

theorem Paid.invert (h : Paid s t M w n) : Paid s t M (invWord w) n := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨_,hu.invert,by rw [free_inv,free_inv,he]⟩

theorem Paid.congr (h : Paid s t M u n) (he : freeWord u = freeWord v) :
    Paid s t M v n := by
  obtain ⟨w,hw,hf⟩ := h
  exact ⟨_,hw,hf.trans he⟩

def toll (x : Letter) : ℕ := if upper x then 0 else 1

theorem run (s t : ℕ) (hM : 0 < M) (x : Letter) (n : ℕ) :
    Raw s t M (toll x) (List.replicate n x) := by
  have hb : Raw s t M 0 (List.replicate n .b) := by
    apply Raw.small (reduced_replicate _ _) _ (den_Bpow _ _ _)
    cases n with
    | zero => simp
    | succ n => rw [σ,replicate_content,List.length_singleton]; omega
  cases x with
  | a => exact Raw.lower .a rfl _
  | ai => exact Raw.lower .ai rfl _
  | b => exact hb
  | bi => simpa [inv_replicate,Letter.inv,toll,upper] using hb.invert

theorem feasible (s t : ℕ) (hM : 0 < M) (w : Word) :
    ∃ n, Raw s t M n w ∧ n ≤ w.length := by
  induction w with
  | nil => exact ⟨0,.nil _ _ _,le_rfl⟩
  | cons x w ih =>
    obtain ⟨n,hn,hl⟩ := ih
    refine ⟨toll x+n,(run s t hM x 1).append hn,?_⟩
    rw [List.length_cons]
    unfold toll
    split <;> omega

open scoped Classical in
def cost (s t M : ℕ) (w : Word) : ℕ :=
  if h : ∃ n, Paid s t M w n then Nat.find h else 0

theorem cost_paid (s t : ℕ) (hM : 0 < M) (w : Word) : Paid s t M w (cost s t M w) := by
  classical
  obtain ⟨n,hn,_⟩ := feasible s t hM w
  have h : ∃ n, Paid s t M w n := ⟨n,hn.paid⟩
  unfold cost
  split
  · exact Nat.find_spec h
  contradiction

theorem Paid.bound (h : Paid s t M w n) : cost s t M w ≤ n := by
  classical
  have he : ∃ n, Paid s t M w n := ⟨n,h⟩
  unfold cost
  split
  · exact Nat.find_min' he h
  contradiction

end
end PaperII.Cost
