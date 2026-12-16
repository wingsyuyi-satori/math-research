module

public import PaperIIElliptic
public import LyndonUllman.Words

@[expose] public section

/-! The two equal-length blocks of LyndonUllman.Initial without the padding blocks. -/
namespace PaperII.Start
open LU Blocks

private def copies (u : Word) : ℕ → Word
  | 0 => []
  | n+1 => u ++ copies u n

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


theorem alphabet_bound {q : ℝ} (hq : 0 < q) (hq' : q < 4)
    {h : ℕ} (hh : 80 ≤ h*Real.sqrt (4-q)) (r : ℕ) :
    ∃ D : Finset Word, D.card = 2^r ∧ ∀ w ∈ D,
      Reduced w ∧ w.length ≤ 2*h*r ∧ Small ((7/6)^r) (scale (Real.sqrt q) (eval q w)) := by
  obtain ⟨m,hp,hm,hP,hQ⟩ := elliptic hq hq' hh
  refine ⟨seqs (alphabet m) r,mid_card m hp r,?_⟩
  intro w hw
  obtain ⟨hl,hx,l,hr,hmem,he⟩ := mid_properties q hw
  refine ⟨reduced_a_bi hx,?_,?_⟩
  · rw [hl]
    nlinarith
  rw [he,←hr]
  clear he hr
  induction l with
  | nil => simpa using Small.one
  | cons X l ih =>
    have hs : Small (7/6) (scale (Real.sqrt q) X) := by
      rcases hmem X (by simp) with rfl|rfl
      · exact hP
      exact hQ
    rw [List.prod_cons,scale_mul (Real.sqrt_pos.mpr hq),List.length_cons,pow_succ']
    exact hs.mul (ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)))

end PaperII.Start
