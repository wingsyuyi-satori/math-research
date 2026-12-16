module

public import LyndonUllman.Orbit
public import LyndonUllman.Words

@[expose] public section

/-! Starting tables of arbitrary cardinality 2^r.  The two equally long blocks
start with different letters.  They contain only a and b⁻¹, so that a common
left and right padding block gives the desired shape without cancellation. -/

namespace LU
namespace InitialProof

private def copies (u : Word) : ℕ → Word
  | 0 => []
  | n+1 => u ++ copies u n

private theorem copies_succ' (u : Word) (n : ℕ) :
    copies u (n+1) = copies u n ++ u := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    calc
      _ = u ++ copies u (n+1) := rfl
      _ = u ++ (copies u n ++ u) := congrArg (fun v => u ++ v) ih
      _ = _ := by rw [← List.append_assoc]; rfl

private theorem copies_length (u : Word) (n : ℕ) :
    (copies u n).length = n*u.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem copies_eval (q : ℝ) (u : Word) (n : ℕ) :
    eval q (copies u n) = (eval q u)^n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, eval_append, ih, pow_succ']

private theorem copies_mem {n : ℕ} {x : Letter} {u : Word}
    (h : x ∈ copies u n) : x ∈ u := by
  induction n with
  | zero => simp [copies] at h
  | succ n ih => exact (List.mem_append.mp h).elim id ih

private def U (k : ℕ) := copies [.a, .bi] k
private def V (k : ℕ) := copies [.bi, .a] k
private def alphabet (k : ℕ) : Finset Word := {U k, V k}

private theorem u_length (k : ℕ) : (U k).length = k*2 := by
  rw [U, copies_length]; rfl

private theorem u_start (k : ℕ) (hk : 0<k) : AStart (U k) := by
  cases k with
  | zero => omega
  | succ k => exact Or.inl rfl

private theorem u_end (k : ℕ) (hk : 0<k) : BEnd (U k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [U, copies_succ']
    exact BEnd.append (v := [.a,.bi]) (Or.inr rfl) _

private theorem u_eval (k : ℕ) (q : ℝ) : eval q (U k) = (P q)^k := by
  rw [U, copies_eval]
  have he : mat q .bi = adj B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat,adj,B]
  simp [P, he, show mat q .a = A q from rfl]

private theorem v_eval (k : ℕ) (q : ℝ) : eval q (V k) = (Q q)^k := by
  rw [V,copies_eval]
  have he : mat q .bi = adj B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat,adj,B]
  simp [Q, he, show mat q .a = A q from rfl]

private theorem choices (k : ℕ) (hk : 0<k) : (alphabet k).card = 2 := by
  have h : U k ≠ V k := by
    cases k with
    | zero => omega
    | succ k => simp [U,V,copies]
  simp [alphabet,h]

private theorem block_length {k : ℕ} {z : Word} (hz : z ∈ alphabet k) :
    z.length = k*2 := by
  simp only [alphabet, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact u_length k
  · rw [V,copies_length]; rfl

private theorem block_letters {k : ℕ} {z : Word} (hz : z ∈ alphabet k)
    {x : Letter} (hx : x ∈ z) : x = .a ∨ x = .bi := by
  simp only [alphabet, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · have h := copies_mem (u:=[.a,.bi]) (n:=k) hx
    simpa using h
  · have h := copies_mem (u:=[.bi,.a]) (n:=k) hx
    simpa [or_comm] using h

private theorem mid_card (k : ℕ) (hk : 0<k) (r : ℕ) :
    (seqs (alphabet k) r).card = 2^r := by
  induction r with
  | zero => simp [seqs]
  | succ r ih =>
    rw [seqs]
    refine (Finset.card_image_iff.mpr ?_).trans ?_
    · intro a ha b hb he
      have h₁ := block_length (Finset.mem_product.mp ha).1
      have h₂ := block_length (Finset.mem_product.mp hb).1
      have hx := List.append_inj he (h₁.trans h₂.symm)
      exact Prod.ext hx.1 hx.2
    · rw [Finset.card_product, choices k hk, ih, pow_succ']

private theorem mid_properties (q : ℝ) {k r : ℕ} {w : Word}
    (hw : w ∈ seqs (alphabet k) r) :
    w.length = r*(k*2) ∧ (∀ x ∈ w, x = .a ∨ x = .bi) ∧
    ∃ l : List Mat, l.length = r ∧
      (∀ X ∈ l, X = (P q)^k ∨ X = (Q q)^k) ∧ eval q w = l.prod := by
  induction r generalizing w with
  | zero =>
    simp [seqs] at hw
    subst w
    exact ⟨by simp, by simp, [], rfl, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨z,hz,v,hv,rfl⟩ := mem_seqs_succ.mp hw
    obtain ⟨hlen,hx,l,hl,hh,he⟩ := ih hv
    refine ⟨?_, ?_, eval q z :: l, ?_, ?_, ?_⟩
    · rw [List.length_append, block_length hz, hlen, Nat.succ_mul, Nat.add_comm]
    · intro x hy
      exact (List.mem_append.mp hy).elim (block_letters hz) (hx x)
    · simp [hl]
    · intro X hX
      rcases List.mem_cons.mp hX with rfl|h
      · simp only [alphabet, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact Or.inl (u_eval k q)
        · exact Or.inr (v_eval k q)
      · exact hh X h
    · rw [eval_append, he, List.prod_cons]

private def table (k r : ℕ) : Finset Word :=
  (seqs (alphabet k) r).image (fun w => U k ++ w ++ U k)

private theorem table_card (k : ℕ) (hk : 0<k) (r : ℕ) : (table k r).card = 2^r := by
  unfold table
  refine (Finset.card_image_iff.mpr ?_).trans (mid_card k hk r)
  intro a _ b _ he
  exact List.append_cancel_left (List.append_cancel_right he)

private theorem table_good (k : ℕ) (hk : 0<k) (r : ℕ) :
    Good (table k r) (k*2+r*(k*2)+k*2) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hlen,hx,_⟩ := mid_properties 0 hw
  have hu : U k ∈ alphabet k := by simp [alphabet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_append,u_length, hlen]
  · apply reduced_a_bi
    intro x hy
    rcases List.mem_append.mp hy with hy|hy
    · exact (List.mem_append.mp hy).elim (block_letters hu) (hx x)
    · exact block_letters hu hy
  · exact ((u_start k hk).append w).append _
  · exact (u_end k hk).append _

end InitialProof

open InitialProof

theorem initial_table (s t r : ℕ) (hs : 0<s) (ht : 0<t) (hq : (s:ℝ)/t < 4) :
    ∃ (n d : ℕ) (C : Finset Word), 0<n ∧ 0<d ∧ Good C d ∧ C.card=2^r ∧
    ∀ w∈C, Den t n (eval ((s:ℝ)/t) w) ∧ Bound 4 (eval ((s:ℝ)/t) w) := by
  let q := (s:ℝ)/t
  obtain ⟨k,hk,hb⟩ := orbit_seed q (by dsimp [q]; positivity) hq (r+2)
  let d := k*2+r*(k*2)+k*2
  have hd : 0<d := by dsimp [d]; positivity
  have hg := table_good k hk r
  refine ⟨d,d,table k r,hd,hd,hg,table_card k hk r,?_⟩
  intro w hw
  constructor
  · have h := den_eval s t ht w
    rw [(hg w hw).1] at h
    exact h
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨_,_,l,hl,hh,he⟩ := mid_properties q hv
    let M := (P q)^k
    have h : eval q (U k ++ v ++ U k) = (M :: l ++ [M]).prod := by
      simp [eval_append,u_eval k q,he,M]
    change Bound 4 (eval q (U k ++ v ++ U k))
    rw [h]
    refine hb _ (by simp [hl,Nat.add_assoc]) ?_
    intro X hX
    simp at hX
    rcases hX with rfl|hX|rfl
    · exact Or.inl rfl
    · exact hh X hX
    · exact Or.inl rfl

end LU
