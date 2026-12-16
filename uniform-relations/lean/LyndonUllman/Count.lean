module

public import LyndonUllman.Base
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Finite fibre counts and two elementary estimates for the collision proof. -/

namespace LU

/-- The ordered pairs in a common box have total multiplicity at least |S|²/r.
    The multiplication form includes empty sets and a cutoff of zero. -/
theorem box_lower {α : Type} [DecidableEq α] (S : Finset α) {r : ℕ} (f : α → Fin r) :
    S.card^2 ≤ r * ((S ×ˢ S).filter (fun z => f z.1 = f z.2)).card := by
  let V : Fin r → Finset α := fun b => S.filter (fun x => f x = b)
  let P := (S ×ˢ S).filter (fun z => f z.1 = f z.2)
  have hS : S.card = ∑ b : Fin r, (V b).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := Finset.univ)
      (by intro x _; exact Finset.mem_univ _)
  have hp (b : Fin r) :
      P.filter (fun z => f z.1 = b) = (V b ×ˢ V b) := by
    ext ⟨x,y⟩
    simp only [P, V, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx,hy⟩,hxy⟩,hxb⟩
      exact ⟨⟨hx,hxb⟩,⟨hy,hxy.symm.trans hxb⟩⟩
    · rintro ⟨⟨hx,hxb⟩,⟨hy,hyb⟩⟩
      exact ⟨⟨⟨hx,hy⟩,hxb.trans hyb.symm⟩,hxb⟩
  have hP : P.card = ∑ b : Fin r, (V b).card^2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s := P) (t := Finset.univ)
      (f := fun z => f z.1) (by intro z _; exact Finset.mem_univ _)]
    exact Finset.sum_congr rfl (by intro b _; rw [hp b, Finset.card_product, sq])
  change S.card^2 ≤ r * P.card
  rw [hS, hP]
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun _ => (1:ℕ)) (fun b => (V b).card))

/-- Each possible output represents at most N inputs. -/
theorem fiber_upper {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (N : ℕ) (h : ∀ x ∈ S, f x ∈ T)
    (hb : ∀ y ∈ T, (S.filter fun x => f x = y).card ≤ N) :
    S.card ≤ T.card*N := by
  rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := T) (f := f)
    (by intro x hx; exact h x hx)]
  simpa only [smul_eq_mul] using
    (Finset.sum_le_card_nsmul T (fun y => (S.filter fun x => f x = y).card) N hb)

/-- Triples determine all pairs with identical first coordinate. -/
theorem diag_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) :
    (((S ×ˢ T) ×ˢ (S ×ˢ T)).filter (fun z => z.1.1 = z.2.1)).card ≤
      S.card * T.card^2 := by
  rw [sq, ← Finset.card_product, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun z => (z.1.1,z.1.2,z.2.2))
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hz ⊢
    exact ⟨hz.1.1.1, hz.1.1.2, hz.1.2.2⟩
  · rintro ⟨⟨x,a⟩,⟨u,b⟩⟩ hz ⟨⟨y,c⟩,⟨v,d⟩⟩ hw he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Prod.mk.injEq] at hz hw he ⊢
    exact ⟨⟨he.1,he.2.1⟩, ⟨hz.2.symm.trans (he.1.trans hw.2),he.2.2⟩⟩

/-- The elementary denominator lattice bound gives a linear cap on k. -/
theorem cap_numeric (c g k t n : ℕ) (hn : 0<n)
    (h : 2^(8*(c+1)*k) ≤ (2*2^g*t^n+1)^4) : k ≤ (4*(g+t+2))*n := by
  have ht : t^n ≤ 2^(t*n) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) n
  have hbase : 2*2^g*t^n+1 ≤ 2^(g+t*n+2) := by
    have hs := Nat.mul_le_mul_left (2 * 2^g) ht
    have hp : 1 ≤ 2^g * 2^(t*n) := Nat.mul_pos (by positivity) (by positivity)
    rw [Nat.pow_add, Nat.pow_add]
    linarith only [hs,hp]
  have he : 8*(c+1)*k ≤ (g+t*n+2)*4 := by
    apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
    rw [Nat.pow_mul 2 (g+t*n+2) 4]
    exact h.trans (Nat.pow_le_pow_left hbase 4)
  have hl : k ≤ 8*(c+1)*k := Nat.le_mul_of_pos_left _ (by omega)
  have hg : g+2 ≤ (g+2)*n := Nat.le_mul_of_pos_right _ hn
  linarith only [hl,he,hg]

/-- The exponent of the coefficient for common-prefix depth j is bounded
    uniformly for all j smaller than m. -/
theorem product_numeric (T k m M j : ℕ) (hj : j < m) :
    (2^(T*k))^(j+1) * 2^(T*((2*(m-j)+M)*k)) ≤ (2^(T*k))^(2*m+M+1) := by
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = T*k*((j+1)+(2*(m-j)+M)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end LU
