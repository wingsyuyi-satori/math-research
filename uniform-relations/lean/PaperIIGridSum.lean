module

public import PaperIIGridTag
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A harmonic sum proof of the two grid bounds with no logarithmic approximation. -/
namespace PaperII.Grid
open Columns Finset
noncomputable section

def H (N : ℕ) : ℝ := ∑ i ∈ range N, ((i:ℝ)+1)⁻¹

theorem H_mono : Monotone H := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

theorem H_double (N : ℕ) (hN : 0 < N) : H (N*2) ≤ H N + 1 := by
  rw [H,H,mul_two,sum_range_add]
  gcongr
  have h : ∑ i ∈ range N, ((↑(N+i) : ℝ)+1)⁻¹ ≤ ∑ _i ∈ range N, (N:ℝ)⁻¹ := by
    apply sum_le_sum
    intro i _
    gcongr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)] at h
  exact h

theorem H_bound (k : ℕ) : H (5*2^k) ≤ 3+k := by
  induction k with
  | zero => norm_num [H,sum_range_succ]
  | succ k ih =>
    rw [pow_succ,← mul_assoc,Nat.cast_succ,← add_assoc]
    exact (H_double _ (by positivity)).trans (by gcongr)

variable {α : Type} {L T n u : ℕ} {D : ℤ} {A : Finset α} {G : α → Block}

theorem sharp_grid (hL : L = 5*T) (ht : T ≤ 2^n) (hd : D ≠ 0)
    (hr : ∀ a ∈ A, Regular L D (G a)) (hi : Set.InjOn G ↑A) :
    (#A:ℝ) ≤ 600*(T:ℝ)^2*(3+n) := by
  have hs : Set.MapsTo (fun a => level (G a)-1) ↑A ↑(range L) := by
    intro a ha
    have hh := (regular_data hd (hr _ ha)).range
    apply mem_range.mpr
    change level (G a)-1 < L
    omega
  have hb (i) (h : i ∈ range L) :
      (#{a ∈ A | level (G a)-1 = i}:ℝ) ≤
        24*(L:ℝ)^2*((i:ℝ)+1)⁻¹ := by
    have hc : #{a ∈ A | level (G a)-1 = i} ≤ #(shelf L (i+1)) := by
      apply card_le_card_of_injOn (fun a => tag L (G a))
      · intro a ha
        obtain ⟨ha,he⟩ := mem_filter.mp ha
        have := (regular_data hd (hr _ ha)).pos
        exact in_shelf hd (hr a ha) (by omega)
      intro a ha b hb he
      have ha' := (mem_filter.mp ha).1
      have hb' := (mem_filter.mp hb).1
      exact hi ha' hb' (tag_inj hd (hr _ ha') (hr _ hb') he)
    have h' := (Nat.mul_le_mul_left (i+1) hc).trans
      (card_shelf (Nat.succ_pos _) (mem_range.mp h))
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast h'
  have h := sum_le_sum hb
  rw [← Finset.mul_sum] at h
  have hc := card_eq_sum_card_fiberwise hs
  have he : (#A:ℝ) ≤ 24*(L:ℝ)^2*H L := by
    rw [hc,Nat.cast_sum]
    exact h
  have hh : H L ≤ 3+n := (H_mono (show L ≤ 5*2^n by rw [hL]; gcongr)).trans (H_bound n)
  apply he.trans
  apply (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 24*(L:ℝ)^2)).trans
  rw [hL,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem raw_grid (hr : ∀ a ∈ A, Regular L D (G a)) (hi : Set.InjOn G ↑A) :
    #A ≤ (2*L+1)^4 := by
  let S := Icc (-(L:ℤ)) (L:ℤ)
  have he : #S = 2*L+1 := by rw [Int.card_Icc]; omega
  have hs (x : ℤ) (h : x.natAbs ≤ L) : x ∈ S := mem_Icc.mpr (by omega)
  have hh : #A ≤ #((S ×ˢ S) ×ˢ (S ×ˢ S)) := by
    apply card_le_card_of_injOn fun a => (((G a).a,(G a).b),((G a).c,(G a).d))
    · intro a ha
      have r := hr _ ha
      exact mem_product.mpr ⟨mem_product.mpr ⟨hs _ r.a,hs _ r.b⟩,mem_product.mpr ⟨hs _ r.c,hs _ r.d⟩⟩
    intro a ha b hb heq
    apply hi ha hb
    cases h1 : G a
    cases h2 : G b
    dsimp only at heq
    rw [h1,h2] at heq
    simpa only [Prod.mk.injEq,Block.mk.injEq,and_assoc] using heq
  rw [card_product,card_product,he] at hh
  exact hh.trans_eq (by ring)

end
end PaperII.Grid
