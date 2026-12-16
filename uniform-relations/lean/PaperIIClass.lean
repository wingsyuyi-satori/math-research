module

public import PaperIIFibres

@[expose] public section

namespace PaperII.Quota
open LU LU.Continuant Runs Finset

structure Fixed (U : Finset Word) (l : ℕ) (o : Bool) : Prop where
  ne : U.Nonempty
  pos : 0 < l
  len : ∀ x ∈ U, x.length = l
  side : ∀ x ∈ U, ends (!o) x

variable {U A : Finset Word} {l d : ℕ} {o : Bool}

def letters : Finset Word := {[.a],[.ai],[.b],[.bi]}

theorem seq (x : Word) : x ∈ seqs letters x.length := by
  induction x with
  | nil => simp [seqs]
  | cons x xs ih =>
    rw [List.length_cons]
    exact mem_seqs_succ.mpr ⟨[x],by cases x <;> simp [letters],xs,ih,rfl⟩

theorem count_seq (l : ℕ) : #(seqs letters l) ≤ 2^(2*l) := by
  induction l with
  | zero => simp [seqs]
  | succ l ih =>
    rw [seqs,mul_add,pow_add,mul_one]
    apply card_image_le.trans
    rw [card_product,show #letters = 4 by decide,mul_comm _ (2^2)]
    exact Nat.mul_le_mul_left _ ih

theorem Fixed.log (h : Fixed U l o) (hd : l ≤ d) :
    L (L (#U)+1) ≤ 2+L d := by
  have hp := card_pos.mpr h.ne
  have hk : L (#U) ≤ 2*(l:ℝ) := by
    have he : U ⊆ seqs letters l := fun x hx => by rw [← h.len x hx]; exact seq x
    simpa using log_nat hp ((card_le_card he).trans (count_seq _))
  have hl : (l:ℝ) ≤ d := by exact_mod_cast hd
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast h.pos
  have hd' := h.pos.trans_le hd
  have hh := log_le (show 0 < L (#U)+1 by linarith [log_nonneg hp])
    (show L (#U)+1 ≤ (2:ℝ)^2*d by linarith)
  rw [L,Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hh
  norm_num at hh
  exact hh

def classOf (x : Word) := (x.length, !upper (x.getLast?.getD .a))

theorem large_class (ha : 2 ≤ #A) (hl : ∀ x ∈ A, x.length ≤ d) :
    ∃ U : Finset Word, ∃ l o, Fixed U l o ∧ l ≤ d ∧ U ⊆ A ∧
      L (#A) ≤ L (#U)+2+L d ∧ L (#U) ≤ L (#A) := by
  let T := A.erase []
  let V := (Icc 1 d) ×ˢ (univ : Finset Bool)
  have ht : #A ≤ 2 * #T := by
    have h : #A-1 ≤ #T := by
      by_cases hn : [] ∈ A
      · exact (card_erase_of_mem hn).symm.le
      simp [T,hn]
    omega
  have hn : T.Nonempty := card_pos.mp (by omega)
  have hv : Set.MapsTo classOf ↑T ↑V := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨List.length_pos_iff.mpr hne,hl x hx⟩,mem_univ _⟩
  obtain ⟨⟨l,o⟩,hy,U,hu,hw,hc⟩ := largest hn hv
  obtain ⟨hp,hd⟩ : 1 ≤ l ∧ l ≤ d := mem_Icc.mp (mem_product.mp hy).1
  have he : U ⊆ A := fun x hx => (mem_erase.mp (hw x hx).1).2
  refine ⟨U,l,o,⟨hu,hp,fun x hx => congrArg Prod.fst (hw x hx).2,?_⟩,hd,he,?_,
    log_nat (card_pos.mpr hu) (card_le_card he)⟩
  · intro x hx
    have hn := (mem_erase.mp (hw x hx).1).1
    have hf : (!upper (x.getLast?.getD .a)) = o := congrArg Prod.snd (hw x hx).2
    refine ⟨x.getLast hn,List.getLast?_eq_getLast_of_ne_nil hn,?_⟩
    simpa [List.getLast?_eq_getLast_of_ne_nil hn] using congrArg Bool.not hf
  have hV : #V = d*2 := by simp [V,Nat.card_Icc]
  rw [hV] at hc
  have ha' : #A ≤ 2^2*d * #U := ht.trans (by linarith only [hc])
  have hdp := hp.trans hd
  have hg := log_nat (by omega) ha'
  rw [log_mul (by positivity) (card_pos.mpr hu),log_mul (by decide) hdp,log_pow'] at hg
  push_cast at hg
  linarith only [hg]

end PaperII.Quota
