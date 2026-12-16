module

public import PaperIIColumns
public import PaperIIPaths
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# The distribution of a primitive column under a uniformly chosen residue

Below the determinant height, divisibility is one complete residue class.
Above that height the class is empty.
-/

namespace PaperII.Columns

open Finset

variable {p a b : ℤ} {r h P N : ℕ} {g : Block}

theorem solve_congruence (h : IsCoprime p a) (b : ℤ) :
    ∃ v : ℤ, ∀ x, p ∣ a*x+b ↔ p ∣ x-v := by
  obtain ⟨s,t,hst⟩ := h
  let v := -t*b
  have hv : p ∣ a*v+b := by
    refine ⟨s*b,?_⟩
    unfold v
    nlinarith [congrArg (· * b) hst]
  refine ⟨v,fun x => ?_⟩
  have he : a*(x-v) = (a*x+b)-(a*v+b) := by ring
  rw [← dvd_sub_left hv,← he]
  exact ⟨(show IsCoprime p a from ⟨s,t,hst⟩).dvd_of_dvd_mul_left,
    fun hx => dvd_mul_of_dvd_right hx _⟩

theorem residue (hp : Prime p) (hg : Good p h g) (hr : r ≤ h) :
    ∃ v : ℤ, ∀ x, Hit p r g x ↔ p^r ∣ x-v := by
  have hd := (pow_dvd_pow p hr).trans hg.height.1
  by_cases ha : p ∣ g.a
  · have hc : IsCoprime (p^r) g.c :=
      (hp.coprime_iff_not_dvd.mpr (fun hc => hg.first ⟨ha,hc⟩)).pow_left
    obtain ⟨v,hv⟩ := solve_congruence hc g.d
    refine ⟨v,fun x => ?_⟩
    rw [← hv]
    refine ⟨fun hx => hx.2,fun hx => ⟨hc.dvd_of_dvd_mul_left ?_,hx⟩⟩
    rw [show g.c*(g.a*x+g.b) = g.a*(g.c*x+g.d)-g.det by unfold Block.det; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) hd
  have hu : IsCoprime (p^r) g.a := (hp.coprime_iff_not_dvd.mpr ha).pow_left
  obtain ⟨v,hv⟩ := solve_congruence hu g.b
  refine ⟨v,fun x => ?_⟩
  rw [← hv]
  refine ⟨fun hx => hx.1,fun hx => ⟨hx,hu.dvd_of_dvd_mul_left ?_⟩⟩
  rw [show g.a*(g.c*x+g.d) = g.c*(g.a*x+g.b)+g.det by unfold Block.det; ring]
  exact dvd_add (dvd_mul_of_dvd_right hx _) hd

theorem card_residue_mul (a b : ℕ) (ha : 0 < a) (v : ℤ) :
    #{x ∈ range (a*b) | (a:ℤ) ∣ ((x:ℕ):ℤ)-v} = b := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  let z := (v % a).toNat
  have hz : (z : ℤ) = v % a := Int.toNat_of_nonneg (Int.emod_nonneg _ ha'.ne')
  have hz' : z < a := by
    have hz'' := Int.emod_lt_of_pos v ha'
    omega
  have hzv : (a:ℤ) ∣ (z:ℤ)-v := by
    rw [hz, ← Int.modEq_iff_dvd]
    exact (Int.emod_emod v (a:ℤ)).symm
  have heq : {x ∈ range (a*b) | (a:ℤ) ∣ ((x:ℕ):ℤ)-v} =
      (range b).image (fun i => z+a*i) := by
    ext x
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hxb,hx⟩
      have hd := dvd_sub hx hzv
      rw [sub_sub_sub_cancel_right] at hd
      obtain ⟨j,hj⟩ := hd
      have hj' : 0 ≤ j := by
        by_contra! hn
        have hu := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) ha'.le
        rw [mul_neg_one] at hu
        omega
      have he : z+a*j.toNat = x := by
        have hv : (z:ℤ)+(a:ℤ)*(j.toNat:ℤ) = x := by rw [Int.toNat_of_nonneg hj']; omega
        exact_mod_cast hv
      exact ⟨j.toNat,lt_of_mul_lt_mul_left (a := a) (by omega) ha.le,he⟩
    rintro ⟨i,hi,rfl⟩
    have hbound := Nat.mul_le_mul_left a hi
    rw [Nat.mul_succ] at hbound
    refine ⟨by omega,?_⟩
    push_cast
    rw [add_sub_right_comm]
    exact dvd_add hzv (dvd_mul_right _ _)
  rw [heq,card_image_of_injective,card_range]
  exact fun i j hij => Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel hij)

theorem card_residue (hp : 0 < P) (hr : r ≤ N) (v : ℤ) :
    #{x ∈ range (P^N) | (P:ℤ)^r ∣ ((x:ℕ):ℤ)-v} = P^(N-r) := by
  have he : P^N = P^r * P^(N-r) := by rw [← pow_add,Nat.add_sub_of_le hr]
  rw [he,← Nat.cast_pow]
  exact card_residue_mul _ _ (pow_pos hp _) v

open scoped Classical in
theorem card_hit (hp : P.Prime) (hg : Good P h g) (hr : r ≤ N) :
    #{x ∈ range (P^N) | Hit P r g (x:ℕ)} = if r ≤ h then P^(N-r) else 0 := by
  split_ifs with hh
  · obtain ⟨v,hv⟩ := residue (Nat.prime_iff_prime_int.mp hp) hg hh
    simp_rw [hv]
    exact card_residue hp.pos hr v
  rw [filter_false_of_mem (fun x _ hx => hh (hx.height hg)),card_empty]

end PaperII.Columns
