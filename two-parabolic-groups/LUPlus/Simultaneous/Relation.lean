module

public import LUPlus.Continuant.Extract

@[expose] public section

/-!
# One ordinary relation for a finite set of parameters

Two letters suffice to conjugate any nonempty reduced word into prescribed
outer letters. This allows a commutator with no cancellations at its three
internal junctions, or across the final and initial letters.
-/
namespace LU.Simultaneous
open LU.Continuant

structure Framed (i j : Letter) (w : Word) : Prop where
  reduced : Reduced w
  head : w.head? = some i
  last : w.getLast? = some j

variable {u v w : Word} {i j c d : Letter}

theorem Framed.ne_nil (h : Framed i j w) : w ≠ [] := by
  intro hw
  have := h.head
  simp [hw] at this

theorem Framed.append (hu : Framed i j u) (hv : Framed c d v) (hc : c ≠ j.inv) :
    Framed i d (u ++ v) := by
  refine ⟨List.IsChain.append hu.reduced hv.reduced ?_, ?_, ?_⟩
  · simp [hu.last, hv.head, hc]
  · simp [List.head?_append, hu.head]
  · simp [List.getLast?_append, hv.last]

theorem Framed.inv (h : Framed i j w) : Framed j.inv i.inv (invWord w) := by
  refine ⟨h.reduced.invWord, ?_, ?_⟩
  · simp [invWord, List.head?_reverse, h.last]
  · simp [invWord, List.getLast?_reverse, h.head]

private theorem unused (i j c : Letter) : ∃ z : Letter, z ≠ i ∧ z ≠ j ∧ z ≠ c := by
  cases i <;> cases j <;> cases c <;>
    first
    | exact ⟨.a, by decide⟩
    | exact ⟨.ai, by decide⟩
    | exact ⟨.b, by decide⟩
    | exact ⟨.bi, by decide⟩

def conjugate (t w : Word) : Word := t ++ w ++ invWord t

def comm (x y : Word) : Word := x ++ y ++ invWord x ++ invWord y

/-- A two-letter conjugator fixes the requested endpoints, preserving all
of the original word, even when the original word is not cyclically reduced. -/
theorem frame (i : Letter) (hw : Reduced w) (hne : w ≠ []) :
    ∃ t : Word, t.length = 2 ∧ Framed i i.inv (conjugate t w) := by
  let x := w.head hne
  let y := w.getLast hne
  have hf : Framed x y w := ⟨hw, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne⟩
  obtain ⟨z, hza, hzx, hzy⟩ := unused i.inv x.inv y
  have ht : Framed i z [i,z] := by
    exact ⟨by simp [Reduced, List.isChain_cons_cons, hza], rfl, rfl⟩
  have hx : x ≠ z.inv := by
    intro h
    exact hzx (by rw [h, Letter.inv_inv])
  have hy : z.inv ≠ y.inv := by
    intro h
    exact hzy (by simpa using congrArg Letter.inv h)
  exact ⟨[i,z], rfl, (ht.append hf hx).append ht.inv hy⟩

theorem comm_frame (hu : Framed .a .ai u) (hv : Framed .b .bi v) :
    Framed .a .bi (comm u v) :=
  ((hu.append hv (by decide)).append hu.inv (by decide)).append hv.inv (by decide)

theorem eval_conjugate {q : ℝ} (t : Word) (h : eval q w = 1) :
    eval q (conjugate t w) = 1 := by
  simp only [conjugate, eval_append, eval_invWord, h, mul_one]
  exact times_adj (det_eval _ _)

theorem eval_comm {q : ℝ} (h : eval q u = 1 ∨ eval q v = 1) :
    eval q (comm u v) = 1 := by
  simp only [comm, eval_append, eval_invWord]
  rcases h with h|h
  · rw [h, adj_one, one_mul, mul_one]
    exact times_adj (det_eval _ _)
  · rw [h, adj_one, mul_one, mul_one]
    exact times_adj (det_eval _ _)

theorem comm_length (u v : Word) : (comm u v).length = 2 * (u.length + v.length) := by
  simp only [comm, List.length_append, invWord_length]
  omega

theorem joint (hu : Reduced u) (hu' : u ≠ []) (hv : Reduced v) (hv' : v ≠ []) :
    ∃ w : Word, Framed .a .bi w ∧ w.length = 2*(u.length + v.length + 8) ∧
      ∀ q : ℝ, eval q u = 1 ∨ eval q v = 1 → eval q w = 1 := by
  obtain ⟨s, hs, hsu⟩ := frame .a hu hu'
  obtain ⟨t, ht, htv⟩ := frame .b hv hv'
  refine ⟨_, comm_frame hsu htv, ?_, ?_⟩
  · simp only [comm_length, conjugate, List.length_append, invWord_length, hs, ht]
    omega
  · intro q h
    exact eval_comm (h.imp (eval_conjugate s) (eval_conjugate t))

def Admissible (S : Finset ℚ) : Prop := ∀ q ∈ S, 0 < |q| ∧ |q| < 4

/-- The harmless extra parameter 1 keeps all statements uniform even for S = ∅. -/
theorem finite_frame (S : Finset ℚ) (hS : Admissible S) :
    ∃ w : Word, Framed .a .bi w ∧ ∀ q ∈ insert (1 : ℚ) S, eval (q : ℝ) w = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu, hne, he⟩ := LU.Relative.rational_relation 1 (by norm_num) (by norm_num)
    obtain ⟨w, hf, _, h⟩ := joint hu hne hu hne
    refine ⟨w, hf, ?_⟩
    intro q hq
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hq
    subst q
    exact h _ (Or.inl he)
  | @insert q S _ ih =>
    have hh := hS q (Finset.mem_insert_self _ _)
    obtain ⟨u, hu, hne, he⟩ := LU.Relative.rational_relation q (abs_pos.mp hh.1) hh.2
    obtain ⟨v, hv, hvall⟩ := ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))
    obtain ⟨w, hf, _, h⟩ := joint hu hne hv.reduced hv.ne_nil
    refine ⟨w, hf, ?_⟩
    intro r hr
    apply h
    simp only [Finset.mem_insert] at hr
    rcases hr with hr | hr | hr
    · exact Or.inr (hvall r (Finset.mem_insert.mpr (Or.inl hr)))
    · subst r
      exact Or.inl he
    · exact Or.inr (hvall r (Finset.mem_insert.mpr (Or.inr hr)))

theorem simultaneous_relation (S : Finset ℚ) (hS : ∀ q ∈ S, 0 < |q| ∧ |q| < 4) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ ∀ q ∈ S, eval (q : ℝ) w = 1 := by
  obtain ⟨w, hf, he⟩ := finite_frame S hS
  exact ⟨w, hf.reduced, hf.ne_nil, fun q hq => he q (Finset.mem_insert_of_mem hq)⟩

/-- A single ordinary word and a single list of odd length work throughout S. -/
theorem simultaneous_chebyshev (S : Finset ℚ) (hS : Admissible S) :
    ∃ (w : Word) (ns : List ℤ) (m : ℕ), Reduced w ∧ w ≠ [] ∧ ns = extract w ∧
      Nonzero ns ∧ 2 ≤ m ∧ ns.length = 2*m+1 ∧ weight ns < w.length ∧
      (K ns).natDegree = 2*m+1 ∧ (K ns).leadingCoeff = ns.prod ∧
      ∀ q ∈ S, eval (q : ℝ) w = 1 ∧ D q ns = 0 ∧ prevD q ns = 1 ∧
        ∀ u : ℂ, u^2 = -(q : ℂ) →
          (K ns).eval₂ (Int.castRingHom ℂ) u = 0 ∧
          (prevK ns).eval₂ (Int.castRingHom ℂ) u = (-1 : ℂ)^m := by
  obtain ⟨w, hf, hall⟩ := finite_frame S hS
  have h1 := hall 1 (Finset.mem_insert_self _ _)
  obtain ⟨hn, ho, hl, _, hw, _, _⟩ :=
    extract_valid (by norm_num : (1 : ℚ) ≠ 0) hf.reduced hf.ne_nil h1
  have hk : (extract w).length = 2*((extract w).length/2)+1 := by omega
  refine ⟨w, extract w, (extract w).length/2, hf.reduced, hf.ne_nil, rfl, hn, by omega, hk,
    hw, (K_degree hn).trans hk, K_leadingCoeff hn, ?_⟩
  intro q hq
  have he := hall q (Finset.mem_insert_of_mem hq)
  obtain ⟨_, _, _, _, _, hd, hp⟩ :=
    extract_valid (abs_pos.mp (hS q hq).1) hf.reduced hf.ne_nil he
  exact ⟨he, hd, hp, poly_values hk hd hp⟩

end LU.Simultaneous
