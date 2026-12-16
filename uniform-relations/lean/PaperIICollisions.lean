module

public import PaperIIFibres
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace PaperII.Quota
open Finset

variable {α β : Type} [DecidableEq α] {n b : ℕ}

/-- Count ordered pairs, including the diagonal. -/
def same (A : Finset α) (f : α → Fin n) :=
  (A ×ˢ A).filter fun p => f p.1 = f p.2

omit [DecidableEq α] in
theorem energy (A : Finset α) (f : α → Fin n) : (#A)^2 ≤ n * #(same A f) := by
  let T := (univ : Finset (Fin n))
  let F := fun i => A.filter (fun x => f x = i)
  have hc : #A = ∑ i ∈ T, #(F i) :=
    card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
  have hf (i : Fin n) :
      (same A f).filter (fun p => f p.1 = i) = F i ×ˢ F i := by
    ext ⟨a,c⟩
    simp only [F,same,mem_filter,mem_product]
    grind
  have he : #(same A f) = ∑ i ∈ T, #(F i)^2 := by
    rw [card_eq_sum_card_fiberwise (f:=fun p : α × α => f p.1)
      (t:=T) (fun _ _ => mem_univ _)]
    exact sum_congr rfl (fun i _ => by rw [hf,card_product,sq])
  rw [hc,he]
  simpa [T] using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) (fun i => #(F i))

variable [DecidableEq β]

def off (U : Finset α) (D : Finset β) (f : α × β → Fin n) :=
  (same (U ×ˢ D) f).filter (fun p => p.1.1 ≠ p.2.1)

omit [DecidableEq β] in
theorem off_mem {U : Finset α} {D : Finset β} {f : α × β → Fin n}
    {p : (α × β) × (α × β)} :
    p ∈ off U D f ↔
      (((p.1.1 ∈ U ∧ p.1.2 ∈ D) ∧ (p.2.1 ∈ U ∧ p.2.2 ∈ D)) ∧ f p.1 = f p.2)
      ∧ p.1.1 ≠ p.2.1 := by simp only [off,same,mem_filter,mem_product]

theorem off_count (U : Finset α) (D : Finset β) (f : α × β → Fin n)
    (h : ∀ u ∈ U, ∀ v ∈ D, #{w ∈ D | f (u,w) = f (u,v)} ≤ b)
    (hb : 2*n*b ≤ #U * #D) :
    (#U * #D)^2 ≤ 2*n * #(off U D f) := by
  let A := U ×ˢ D
  let P := same A f
  let Q := P.filter (fun p => p.1.1 = p.2.1)
  have hq : #Q ≤ #A * b := by
    apply total_bound (f:=Prod.snd) (V:=A)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)
    rintro ⟨u,v⟩ hy
    obtain ⟨hu,hv⟩ := mem_product.mp hy
    let W := D.filter (fun w => f (u,w) = f (u,v))
    suffices #{p ∈ Q | p.2 = (u,v)} ≤ #W from this.trans (h u hu v hv)
    apply card_le_card_of_injOn (fun p => p.1.2)
    · rintro ⟨⟨x,w⟩,z⟩ hh
      simp only [Q,P,A,same,SetLike.mem_coe,mem_filter,mem_product] at hh
      obtain ⟨⟨⟨⟨⟨_,hw⟩,_⟩,he⟩,hx⟩,rfl⟩ := hh
      change x = u at hx
      subst x
      exact mem_filter.mpr ⟨hw,he⟩
    rintro ⟨⟨x,w⟩,z⟩ hx ⟨⟨y,s⟩,t⟩ hy he
    simp only [Q,SetLike.mem_coe,mem_filter] at hx hy
    grind
  have hh : #Q + #(off U D f) = #P := card_filter_add_card_filter_not (s:=P)
    (fun p => p.1.1 = p.2.1)
  have he : (#A)^2 ≤ n * #P := energy _ _
  rw [← hh,mul_add] at he
  have ha : #A = #U * #D := card_product U D
  rw [← ha] at hb ⊢
  have ht : 2*n * #Q ≤ (#A)^2 := by
    apply (Nat.mul_le_mul_left (2*n) hq).trans
    rw [mul_comm (#A),← mul_assoc,sq]
    exact Nat.mul_le_mul_right _ hb
  linarith only [ht,he]

end PaperII.Quota
