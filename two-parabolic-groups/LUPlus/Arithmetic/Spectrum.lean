module

public import LUPlus.Arithmetic.Inner

@[expose] public section

/-!
# Two exact continuant tests for membership

In the odd test the inner value can be prescribed exactly. There
are representations of arbitrarily large length. In the even test
one asks for a single prescribed rational value.
-/
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup
open LU.Continuant hiding upper

theorem inner_spectrum (q x : ℚ) (hq : q ≠ 0) :
    (∃ ns, Nonzero ns ∧ ns.length % 2 = 1 ∧ 5 ≤ ns.length ∧
      D q ns = 0 ∧ prevD q ns = 1 ∧ D q ns.tail.dropLast = x) ↔
    |q| < 4 ∧ upper x ∈ group q := by
  constructor
  · intro h
    have hx := (normalized_values hq).mpr h
    obtain ⟨ns,hn,ho,hl,hd,hp,_⟩ := h
    exact ⟨(rational_test_iff q).mpr ⟨ns,hn,ho,hl,hd,hp⟩,hx.mem⟩
  · rintro ⟨hb,hm⟩
    obtain ⟨ns,hn,ho,hl,hd,hp⟩ := (rational_test_iff q).mp hb
    have hy : represented q (D q ns.tail.dropLast) :=
      (normalized_values hq).mpr ⟨ns,hn,ho,hl,hd,hp,rfl⟩
    exact (normalized_values hq).mp (hy.of_mem hm)

/-- The represented class contains a word longer than any prescribed bound. -/
theorem inner_spectrum_long (q x : ℚ) (hq : q ≠ 0)
    (hb : |q| < 4) (hm : upper x ∈ group q) (N : ℕ) :
    ∃ ns, Nonzero ns ∧ ns.length % 2 = 1 ∧ N < ns.length ∧
      D q ns = 0 ∧ prevD q ns = 1 ∧ D q ns.tail.dropLast = x := by
  have rep : represented q x := (normalized_values hq).mpr
    ((inner_spectrum q x hq).mpr ⟨hb,hm⟩)
  obtain ⟨v,hv,hvo,hve⟩ := rep.integers (-1)
  have grow (n : ℕ) :
      ∃ ns, Nonzero ns ∧ ns.length % 2 = 1 ∧ n < ns.length ∧
        alt q false ns = (upper x).val := by
    induction n with
    | zero =>
      obtain ⟨u,hu,ho,he⟩ := rep
      exact ⟨u,hu,ho,by omega,he⟩
    | succ n ih =>
      obtain ⟨u,hu,ho,hl,he⟩ := ih
      refine ⟨u ++ 1 :: v,?_,?_,?_,?_⟩
      · simp only [Nonzero,List.mem_append,List.mem_cons] at hu hv ⊢
        rintro a (ha|rfl|ha)
        · exact hu a ha
        · exact one_ne_zero
        · exact hv a ha
      · rw [List.length_append,List.length_cons]; omega
      · rw [List.length_append,List.length_cons]; omega
      · simpa using join_shift ho he hve 1
  obtain ⟨ns,hn,ho,hl,he⟩ := grow N
  exact ⟨ns,hn,ho,hl,(normalized_data hq hn ho he).2⟩

theorem exact_even (s t k : ℕ) (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t)
    (hk : 0 < k) (hd : s ∣ t^k - 1) :
    fractional (s/t) ↔ ∃ ns, Nonzero ns ∧ 2 ≤ ns.length ∧ ns.length % 2 = 0 ∧
      D (s/t) ns = 1/(t:ℚ)^k := by
  rw [fixed_entry s t k hs ht hc hk hd]
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨ns,hn,ho,hv⟩ := even_entry hg
    refine ⟨ns,hn,?_,ho,hv.symm.trans he⟩
    by_contra h
    have hz : ns.length = 0 := by omega
    have hp : (1:ℚ) < (t:ℚ)^k := by exact_mod_cast Nat.one_lt_pow hk.ne' ht
    have hl : (1:ℚ)/(t:ℚ)^k < 1 := (div_lt_one (by positivity)).mpr hp
    rw [List.length_eq_zero_iff.mp hz,D_nil,he] at hv
    exact hl.ne hv
  · rintro ⟨ns,_,_,ho,he⟩
    obtain ⟨g,hg,hv⟩ := alt_mem ((s:ℚ)/t) false ns
    refine ⟨g,hg,?_⟩
    rw [hv,← he]
    exact ((alt_row _ false ns).1 ho).1

end LU.Arithmetic
