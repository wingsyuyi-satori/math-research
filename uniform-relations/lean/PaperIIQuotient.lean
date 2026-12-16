module

public import PaperIICommon

@[expose] public section

/-! The two outputs of a collision. Y remembers the tails and both
pieces after the common prefix. X compares two lost prefixes. -/
namespace PaperII.Quota
open LU Runs Finset Cost

def X (p₀ p : Pair) := diff (invWord p.1.1) (invWord p₀.1.1)

theorem X_eval (q : ℝ) (p₀ p : Pair) :
    eval q (X p₀ p) = eval q p₀.1.1 * adj (eval q p.1.1) := by
  rw [X,diff_eval,← eval_invWord,invWord_invWord,eval_invWord]

theorem X_free {p₀ p : Pair} (hl : left p = left p₀) :
    freeWord (X p₀ p) = freeWord (pre p₀ ++ invWord (pre p)) := by
  have h (r : Pair) : freeWord r.1.1 = freeWord (pre r) * freeWord (left r) := by
    rw [← free_append,decomp₁]
  rw [X,diff_free,free_inv,free_inv,inv_inv,h p,h p₀,hl,mul_inv_rev,
    mul_assoc,← mul_assoc (freeWord (left p₀)),mul_inv_cancel,one_mul,free_append,free_inv]

variable {s t M a c w b d f n z r l d' f' : ℕ} {U D : Finset Word} {lab : Ext → Fin z}
  {p p' p₀ : Pair} {o : Bool}

theorem X_inj (hp : Reduced p.1.1) (hp' : Reduced p'.1.1)
    (h : Cut o D p) (h' : Cut o D p') (hd : Tails s t M a c w b o D)
    (he : Y p = Y p') (hx : X p₀ p = X p₀ p') : p = p' :=
  h.inj h' hd he (invWord_injective (diff_inj hp.invWord hp'.invWord _ hx))

theorem X_good (hM : 0 < M) (hp : Short d f p.1.1) (h₀ : Short d f p₀.1.1)
    (hr : cost s t M (pre p) = r) (hr₀ : cost s t M (pre p₀) = r)
    (hl : left p = left p₀) (hb : Bound 10 (eval (s/(t:ℝ)) p₀.1.1 * adj (eval (s/(t:ℝ)) p.1.1)))
    (hd : 2*d ≤ d') (hf : 2*f ≤ f') :
    Member s t M d' f' (2*r) (X p₀ p) := by
  refine ⟨(hp.inv.diff h₀.inv).mono hd hf,?_,by rwa [X_eval]⟩
  rw [Cost.congr s t hM (X_free hl)]
  apply (subadd s t hM _ _).trans
  rw [inverted s t hM,hr,hr₀,two_mul]

theorem cut_estimate {x y : Word} (hM : 0 < M) (hr : cost s t M x = r)
    (h : Member s t M d f n (x++y)) :
    r ≤ n+(M+1) ∧ cost s t M y ≤ n+(M+1)-r := by
  have h1 := (Cost.cut s t hM h.red).trans (Nat.add_le_add_right h.paid (M+1))
  omega

theorem Y_short (h : Cut o D p) (hd : Tails s t M a c w b o D)
    (h₁ : Short d f p.1.1) (h₂ : Short d f p.2.1) :
    Short (2*(d+a)) (2*(f+c)) (Y p) := by
  have h1 := (hd.mem _ h.v₁).1
  have h2 := (hd.mem _ h.v₂).1.inv
  have hm : Short (2*d) (2*f) (middle p) := h₁.diff h₂
  have hs : Separate (invWord p.2.2) (middle p) := by
    simpa using sep_inv (h.sep hd).2
  refine ⟨(h.sep hd).1.reduce (hs.reduce h2.red hm.red) h1.red,?_,?_⟩
  · rw [Y,List.length_append,List.length_append]
    linarith only [h1.len,h2.len,hm.len]
  rw [Y]
  linarith only [h1.syl,h2.syl,hm.syl,
    σ_subadd (invWord p.2.2) (middle p),σ_subadd (invWord p.2.2 ++ middle p) p.1.2]

theorem Y_good (hM : 0 < M) (h : Cut o D p) (ht : Tails s t M a c w b o D)
    (h₁ : Member s t M d f n p.1.1) (h₂ : Member s t M d f n p.2.1)
    (hr : cost s t M (pre p) = r)
    (hb : Bound 10 (adj (eval (s/(t:ℝ)) (write p.2))*eval (s/(t:ℝ)) (write p.1)))
    (hd : 2*(d+a) ≤ d') (hf : 2*(f+c) ≤ f') :
    Member s t M d' f' (2*(n+(M+1)-r)+2*b) (Y p) := by
  refine ⟨(Y_short h ht h₁.toShort h₂.toShort).mono hd hf,?_,by rwa [Y_eval]⟩
  have h1 := (cut_estimate (y:=left p) hM hr (show Member s t M d f n _ by
    rw [decomp₁]; exact h₁)).2
  have h2 := (cut_estimate (y:=right p) hM hr (show Member s t M d f n _ by
    rw [decomp₂]; exact h₂)).2
  have h3 := (ht.mem _ h.v₁).2.2.1
  have h4 := (ht.mem _ h.v₂).2.2.1
  have h5 : cost s t M (middle p) ≤ 2*(n+(M+1)-r) := by
    apply (subadd s t hM _ _).trans
    rw [inverted s t hM,two_mul]
    exact Nat.add_le_add h2 h1
  unfold Y
  apply (subadd s t hM _ _).trans
  have h6 := subadd s t hM (invWord p.2.2) (middle p)
  rw [inverted s t hM] at h6
  omega

end PaperII.Quota
