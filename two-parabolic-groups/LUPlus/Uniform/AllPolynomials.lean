module

public import LUPlus.Uniform.ComplexPair
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

@[expose] public section

/-!
# One word for every integral polynomial constraint

Only the set of complex roots matters. In particular, neither multiplicities
nor the content need be invertible in the ring being tested.
-/

namespace LU.Uniform
open LU.Simultaneous Polynomial
universe u
noncomputable section

def HasWord (p : ℤ[X]) : Prop :=
  ∃ w : Word, Reduced w ∧ w ≠ [] ∧
    ∀ {R : Type u} [Ring R] (x y : R), x*x = 0 → y*y = 0 → Matches x y p w

theorem HasWord.mul {p q : ℤ[X]} (hp : HasWord.{u} p) (hq : HasWord.{u} q) :
    HasWord.{u} (p*q) := by
  obtain ⟨v,hv,hvn,hsv⟩ := hp
  obtain ⟨w,hw,hwn,hsw⟩ := hq
  obtain ⟨a₀,_,ha⟩ := frame .a hv hvn
  obtain ⟨b₀,_,hb⟩ := frame .b hw hwn
  have hf := comm_frame ha hb
  refine ⟨_,hf.reduced,hf.ne_nil,?_⟩
  intro R inst x y hx hy
  exact Matches.product hx hy ((hsv x y hx hy).conjugated hx hy a₀)
    ((hsw x y hx hy).conjugated hx hy b₀)

theorem HasWord.of_unit {p : ℤ[X]} (hp : IsUnit p) : HasWord.{u} p := by
  obtain ⟨r,he⟩ := (hp.dvd : p ∣ (1 : ℤ[X]))
  rw [mul_comm] at he
  refine ⟨[.a],by simp [Reduced],by simp,?_⟩
  intro R inst x y _ _
  refine ⟨(value x y [.a] - 1) * atZ (parameter x y) r, ?_⟩
  rw [mul_assoc, ← map_mul, ← he, map_one, mul_one]

private theorem replicate_reduced (n : ℕ) : Reduced (List.replicate n .a) := by
  induction n with
  | zero => simp [Reduced]
  | succ n ih =>
    cases n with
    | zero => simp [Reduced]
    | succ n =>
      rw [List.replicate_succ, List.replicate_succ, Reduced, List.isChain_cons_cons]
      rw [List.replicate_succ] at ih
      exact ⟨by decide,ih⟩

theorem value_replicate {R : Type*} [Ring R] {x : R} (y : R) (hx : x*x = 0)
    (n : ℕ) : value x y (List.replicate n .a) = 1 + x * (n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, value_cons, ih, step, Nat.cast_succ,
      add_mul, one_mul, mul_add, mul_one, ← mul_assoc x x, hx, zero_mul,
      add_zero, mul_add x _ 1, mul_one, add_assoc]

theorem HasWord.of_integer {n : ℤ} (hn : n ≠ 0) : HasWord.{u} (C n) := by
  refine ⟨List.replicate n.natAbs .a,replicate_reduced _,by simpa using hn,?_⟩
  intro R inst x y hx _
  by_cases h : 0 ≤ n
  · refine ⟨x, ?_⟩
    have he : (n.natAbs : R) = (n : R) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]
    rw [value_replicate y hx, atZ_C, he, add_sub_cancel_left]
  · refine ⟨-x, ?_⟩
    have he : (n.natAbs : R) = -(n : R) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge h), Int.cast_neg]
    rw [value_replicate y hx, atZ_C, he, add_sub_cancel_left, neg_mul, mul_neg]

private theorem root_exists {p : ℤ[X]} (hd : p.natDegree ≠ 0) :
    ∃ z : ℂ, atZ z p = 0 := by
  have hn : (p.map (Int.castRingHom ℂ)).degree ≠ 0 := by
    intro h
    have hc : (p.map (Int.castRingHom ℂ)).natDegree = 0 :=
      natDegree_eq_of_degree_eq_some h
    have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
    rw [natDegree_map_eq_of_injective hinj] at hc
    exact hd hc
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hn
  rw [IsRoot.def, eval_map] at hz
  exact ⟨z,hz⟩

theorem HasWord.of_irreducible {p : ℤ[X]} (hp : Irreducible p)
    (h : ∀ z : ℂ, atZ z p = 0 → Related z) : HasWord.{u} p := by
  by_cases hd : p.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero hd
    rw [he]
    apply HasWord.of_integer
    intro hn
    rw [hn, map_zero] at he
    exact hp.ne_zero he
  obtain ⟨z,hz⟩ := root_exists hd
  have hs : ∃ w : Word, Reduced w ∧ w ≠ [] ∧
      atZ z (coeffs w).lo = 0 ∧ atZ z (coeffs w).up = 0 ∧
      atZ z (coeffs w).lu = 0 ∧ atZ z (coeffs w).ul = 0 := by
    by_cases hz' : z = 0
    · subst z
      refine ⟨nilWord,by unfold Reduced nilWord; decide, by decide,?_⟩
      simp only [nilWord, coeffs, prepend, map_add, map_sub, map_mul, map_one, map_zero, atZ_X]
      norm_num
    · obtain ⟨w,hw,hn,he⟩ := h z hz
      exact ⟨w,hw,hn,complex_zero hz' he⟩
  obtain ⟨w,hw,hn,ha,hb,hc,he⟩ := hs
  refine ⟨w,hw,hn,?_⟩
  intro R inst x y hx hy
  exact matches_coefficients hx hy (int_irred_dvd hp hd hz ha) (int_irred_dvd hp hd hz hb)
    (int_irred_dvd hp hd hz hc) (int_irred_dvd hp hd hz he)

theorem polynomial_congruence (p : ℤ[X]) (hp : p ≠ 0)
    (h : ∀ z : ℂ, atZ z p = 0 → Related z) : HasWord.{u} p := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit _ hu => exact HasWord.of_unit hu
  | mul q i hq hi ih =>
    refine HasWord.mul (HasWord.of_irreducible hi ?_) (ih hq ?_)
    · intro z hz
      apply h z
      rw [map_mul,hz,zero_mul]
    · intro z hz
      apply h z
      rw [map_mul,hz,mul_zero]

theorem polynomial_law (p : ℤ[X]) (hp : p ≠ 0) (h : ∀ z : ℂ, atZ z p = 0 → Related z) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧
      ∀ {R : Type u} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        atZ (x*y+y*x) p = 0 → value x y w = 1 := by
  obtain ⟨w,hw,hn,hv⟩ := polynomial_congruence.{u} p hp h
  refine ⟨w,hw,hn,?_⟩
  intro R inst x y hx hy he
  obtain ⟨d,hd⟩ := hv x y hx hy
  rw [parameter,he,mul_zero] at hd
  exact sub_eq_zero.mp hd

/-- The root criterion for a universal law over arbitrary unital rings. -/
theorem polynomial_law_iff (p : ℤ[X]) (hp : p ≠ 0) :
    (∃ w : Word, Reduced w ∧ w ≠ [] ∧
      ∀ {R : Type} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        atZ (x*y+y*x) p = 0 → value x y w = 1) ↔
    ∀ z : ℂ, atZ z p = 0 → Related z := by
  refine ⟨?_,polynomial_law p hp⟩
  rintro ⟨w,hw,hn,h⟩ z hz
  refine ⟨w,hw,hn,h (cLow z) cHigh (cLow_sq _) cHigh_sq ?_⟩
  change atZ (parameter (cLow z) cHigh) p = 0
  rw [scalar_atZ, hz, map_zero]

end
end LU.Uniform
