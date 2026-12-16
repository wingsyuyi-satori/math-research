module

public import PaperIIExtensions

@[expose] public section

namespace PaperII.Quota
open LU Runs Finset Suffix

def common (p : Pair) := commonLen p.1.1 p.2.1
def pre (p : Pair) := p.1.1.take (common p)
def left (p : Pair) := p.1.1.drop (common p)
def right (p : Pair) := p.2.1.drop (common p)
def middle (p : Pair) := invWord (right p) ++ left p
def Y (p : Pair) := invWord p.2.2 ++ middle p ++ p.1.2

theorem decomp₁ (p : Pair) : pre p ++ left p = p.1.1 := List.take_append_drop _ _
theorem decomp₂ (p : Pair) : pre p ++ right p = p.2.1 := by
  rw [pre,right,common,common_take,List.take_append_drop]

theorem middle_free (p : Pair) :
    freeWord (middle p) = (freeWord p.2.1)⁻¹ * freeWord p.1.1 :=
  diff_free p.1.1 p.2.1

theorem Y_free (p : Pair) :
    freeWord (Y p) = (freeWord (write p.2))⁻¹ * freeWord (write p.1) := by
  simp only [Y,write,free_append,free_inv,middle_free,mul_inv_rev,mul_assoc]

theorem Y_eval (q : ℝ) (p : Pair) :
    eval q (Y p) = adj (eval q (write p.2)) * eval q (write p.1) := by
  rw [← eval_invWord,← eval_append]
  exact free_eval (by rw [Y_free,free_append,free_inv]) _

variable {p p' : Pair} {o : Bool} {x y : Word}

theorem suffix_ends (he : ends o x) {i : ℕ} (hi : i < x.length) : ends o (x.drop i) := by
  have hn : x.drop i ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  rw [← List.take_append_drop i x] at he
  simpa only [ends,List.getLast?_append_of_ne_nil _ hn] using he

theorem sep_inv (h : Separate x y) : Separate (invWord y) (invWord x) := by
  simp only [invWord,Separate,List.getLast?_map,List.head?_map,List.getLast?_reverse,
    List.head?_reverse,Option.mem_def] at *
  cases hx : x.getLast? <;> cases hy : y.head? <;>
    simp [hx,hy] at h ⊢
  exact Ne.symm h

theorem end_inv_inv (h : ends o y) (x : Word) :
    ends o (invWord (invWord y ++ x)) := by
  rw [invWord_append,invWord_invWord]
  exact h.append _

structure Cut (o : Bool) (D : Finset Word) (p : Pair) : Prop where
  v₁ : p.1.2 ∈ D
  v₂ : p.2.2 ∈ D
  last₁ : ends (!o) (left p)
  last₂ : ends (!o) (right p)
  lengths : (left p).length = (right p).length

variable {s t M a c w b l z : ℕ} {U D : Finset Word} {lab : Ext → Fin z}

theorem cut_of (hU : Fixed U l o) (hp : p ∈ off U D lab) : Cut o D p := by
  obtain ⟨⟨⟨⟨hu,hv⟩,hu',hv'⟩,_⟩,hd⟩ := off_mem.mp hp
  have hl := (hU.len _ hu).trans (hU.len _ hu').symm
  have hh := common_lt hd hl
  exact ⟨hv,hv',suffix_ends (hU.side _ hu) hh,
    suffix_ends (hU.side _ hu') (hh.trans_eq hl),by simp only [left,right,List.length_drop,hl]⟩

theorem Cut.sep (h : Cut o D p) (hd : Tails s t M a c w b o D) :
    Separate (invWord p.2.2 ++ middle p) p.1.2 ∧ Separate (invWord (middle p)) p.2.2 :=
  ⟨separate_of ((h.last₁.append _).append _) (hd.mem _ h.v₁).2.1 (Bool.not_ne_self _),
    separate_of (end_inv_inv h.last₂ _) (hd.mem _ h.v₂).2.1 (Bool.not_ne_self _)⟩

theorem Cut.decode (h : Cut o D p) (h' : Cut o D p') (hd : Tails s t M a c w b o D)
    (he : Y p = Y p') :
    left p = left p' ∧ p.1.2 = p'.1.2 ∧ right p = right p' ∧ p.2.2 = p'.2.2 := by
  obtain ⟨he',h₁⟩ := hd.decode _ h.v₁ _ h'.v₁ _ _ (h.sep hd).1 (h'.sep hd).1 he
  have hi := congrArg invWord he'
  rw [invWord_append,invWord_append,invWord_invWord,invWord_invWord] at hi
  obtain ⟨hm,h₂⟩ := hd.decode _ h.v₂ _ h'.v₂ _ _ (h.sep hd).2 (h'.sep hd).2 hi
  have hx := invWord_injective hm
  have hlen := congrArg List.length hx
  simp only [middle,List.length_append,invWord_length,h.lengths,h'.lengths] at hlen
  unfold middle at hx
  have heq := List.append_inj hx (by rw [invWord_length,invWord_length]; omega)
  exact ⟨heq.2,h₁,invWord_injective heq.1,h₂⟩

theorem Cut.inj (h : Cut o D p) (h' : Cut o D p') (hd : Tails s t M a c w b o D)
    (he : Y p = Y p') (hx : p.1.1 = p'.1.1) : p = p' := by
  obtain ⟨hl,hv,hr,hv'⟩ := h.decode h' hd he
  have ha := decomp₁ p
  rw [hx,hl,← decomp₁ p'] at ha
  have hb := List.append_cancel_right ha
  refine Prod.ext (Prod.ext hx hv) (Prod.ext ?_ hv')
  rw [← decomp₂ p,← decomp₂ p',hb,hr]

end PaperII.Quota
