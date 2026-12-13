module

public import LUPlus.Arithmetic.FromZero
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# Normalizing arbitrary subgroup elements into alternating lists

A fractional translation can be represented by a list starting and
ending at a lower block, up to an integral translation. The same
reduction on the bottom right entry gives an even list.
-/
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup
open LU.Continuant hiding upper

private def form (q : ℚ) (M : QMat) : Prop :=
  ∃ b ns, Nonzero ns ∧ M = alt q b ns

private theorem prepend {q : ℚ} {M : QMat} (b : Bool) (n : ℤ) (hn : n ≠ 0)
    (h : form q M) : form q (block q b n * M) := by
  obtain ⟨c,ns,hs,rfl⟩ := h
  cases ns with
  | nil => exact ⟨b,[n],by simp [Nonzero,hn],rfl⟩
  | cons m ns =>
    by_cases hc : c = b
    · subst c
      rw [alt,← mul_assoc,← block_add]
      by_cases he : n+m = 0
      · refine ⟨!b,ns,((nonzero_cons _ _).mp hs).2,?_⟩
        have h0 : block q b 0 = 1 := by
          ext i j
          cases b <;> fin_cases i <;> fin_cases j <;> simp [block]
        rw [he,h0,one_mul]
      · exact ⟨b,(n+m)::ns,(nonzero_cons _ _).mpr ⟨he,((nonzero_cons _ _).mp hs).2⟩,rfl⟩
    · have hne : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      exact ⟨b,n::m::ns,(nonzero_cons _ _).mpr ⟨hn,hs⟩,rfl⟩

theorem as_alt {q : ℚ} {g : SL2Q} (hg : g ∈ group q) :
    ∃ b ns, Nonzero ns ∧ g.val = alt q b ns := by
  change form q g.val
  unfold group at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨false,[],by simp [Nonzero],rfl⟩
  | mul_left x hx y _ ih =>
    rw [coe_mul]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · simpa [block] using prepend false 1 one_ne_zero ih
    · simpa [block] using prepend true 1 one_ne_zero ih
  | inv_mul_cancel x hx y _ ih =>
    rw [coe_mul]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · rw [← lower_neg]
      simpa [block] using prepend false (-1) (by decide) ih
    · rw [← upper_neg]
      simpa [block] using prepend true (-1) (by decide) ih

private theorem remove_shift {x : ℚ} (hx : ∀ n : ℤ, x ≠ (n:ℚ)) (m : ℤ) :
    ∀ n : ℤ, x - m ≠ (n:ℚ) := by
  intro n h
  apply hx (n+m)
  rw [Int.cast_add,sub_eq_iff_eq_add.mp h]

private theorem trim_left {q x : ℚ} (hg : upper x ∈ group q) :
    ∃ (ns : List ℤ) (a : ℤ), Nonzero ns ∧ alt q false ns = (upper (x-a)).val := by
  obtain ⟨b,ns,hs,he⟩ := as_alt hg
  cases b with
  | false => exact ⟨ns,0,hs,by simpa using he.symm⟩
  | true =>
    cases ns with
    | nil =>
      refine ⟨[],0,hs,?_⟩
      rw [Int.cast_zero,sub_zero]
      exact he.symm
    | cons m ns =>
      refine ⟨ns,m,((nonzero_cons _ _).mp hs).2,?_⟩
      change (upper x).val = (upper m).val * alt q false ns at he
      rw [show x - m = -(m:ℚ)+x by ring,← add_upper,coe_mul,he,← mul_assoc,
        ← coe_mul,upper_neg,inv_mul_cancel,coe_one,one_mul]

def represented (q x : ℚ) : Prop :=
  ∃ ns, Nonzero ns ∧ ns.length % 2 = 1 ∧ alt q false ns = (upper x).val

theorem normalized_shift {q x : ℚ} (hx : ∀ n : ℤ, x ≠ (n:ℚ))
    (h : upper x ∈ group q) : ∃ a : ℤ, represented q (x-a) := by
  obtain ⟨ns,a,hs,he⟩ := trim_left h
  by_cases ho : ns.length % 2 = 1
  · exact ⟨a,ns,hs,ho,he⟩
  induction ns using List.reverseRecOn with
  | nil =>
    exfalso
    apply remove_shift hx a 0
    simpa [alt] using (congrArg (fun M : QMat => M 0 1) he).symm
  | append_singleton ns m _ =>
    simp only [List.length_append,List.length_singleton] at ho
    have hn : ns.length % 2 = 1 := by omega
    refine ⟨a+m,ns,fun k hk => hs k (List.mem_append_left _ hk),hn,?_⟩
    rw [alt_snoc,ite_eq_right (by omega : ns.length % 2 ≠ 0)] at he
    change alt q false ns * (upper m).val = (upper (x-a)).val at he
    rw [Int.cast_add,← sub_sub,sub_eq_add_neg _ (m:ℚ),← add_upper,
      coe_mul,← he,mul_assoc,← coe_mul,upper_neg,mul_inv_cancel,coe_one,mul_one]

theorem even_entry {q : ℚ} {g : SL2Q} (hg : g ∈ group q) :
    ∃ ns, Nonzero ns ∧ ns.length % 2 = 0 ∧ g.val 1 1 = D q ns := by
  obtain ⟨b,ns,hs,he⟩ := as_alt hg
  have aux : ∃ ns, Nonzero ns ∧ g.val 1 1 = alt q false ns 1 1 := by
    rw [he]
    cases b with
    | false => exact ⟨ns,hs,rfl⟩
    | true =>
      cases ns with
      | nil => exact ⟨[],hs,rfl⟩
      | cons m ns => exact ⟨ns,((nonzero_cons _ _).mp hs).2,alt_tail_row q true m ns 1⟩
  obtain ⟨v,hv,hd⟩ := aux
  by_cases h : v.length % 2 = 0
  · exact ⟨v,hv,h,hd.trans ((alt_row q false v).1 h).1⟩
  · have hn : v ≠ [] := by intro h0; simp [h0] at h
    refine ⟨v.dropLast,fun a ha => hv a (List.mem_of_mem_dropLast ha),?_,?_⟩
    · rw [List.length_dropLast]; omega
    · rw [← prev_drop q hn]
      exact hd.trans ((alt_row q false v).2 (by omega)).1

end LU.Arithmetic
