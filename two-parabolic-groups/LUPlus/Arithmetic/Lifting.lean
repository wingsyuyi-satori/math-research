module

public import LUPlus.Arithmetic.Transport

@[expose] public section

/-!
# From a nonintegral translation to a prescribed integral matrix

The reduction and the recovery of all powers of the denominator are
elementary. No congruence subgroup theorem is used in this file.
-/
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup

def fractional (q : ℚ) : Prop :=
  ∃ x : ℚ, (∀ n : ℤ, x ≠ (n:ℚ)) ∧ upper x ∈ group q

theorem prime_of_fractional {q : ℚ} (h : fractional q) :
    ∃ p : ℕ, p.Prime ∧ upper (1/(p:ℚ)) ∈ group q := by
  obtain ⟨x,hx,hu⟩ := h
  have hd : x.den ≠ 1 := by
    intro he
    apply hx x.num
    simpa only [he,Nat.cast_one,div_one] using (Rat.num_div_den x).symm
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hd
  refine ⟨p,hp,divisor_shift x.den_pos.ne' hdiv ?_⟩
  exact bezout_shift x.den_pos.ne' x.reduced (by rwa [Rat.num_div_den])

theorem fractional_of_reciprocal {q : ℚ} {t : ℕ} (ht : 1 < t)
    (h : upper (1/(t:ℚ)) ∈ group q) : fractional q := by
  refine ⟨_,?_,h⟩
  intro n hn
  have ht' : (1:ℚ) < t := by exact_mod_cast ht
  have hp : (0:ℚ) < 1/t := by positivity
  have hlt : (1:ℚ)/t < 1 := (div_lt_one (by positivity)).mpr ht'
  rw [hn] at hp hlt
  have hpos : 0 < n := by exact_mod_cast hp
  have hneg : n < 1 := by exact_mod_cast hlt
  omega

theorem lifting (s t : ℕ) (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t) :
    fractional (s/t) ↔ upper (1/(t:ℚ)) ∈ group (s/t) := by
  refine ⟨?_,fractional_of_reciprocal ht⟩
  intro h
  obtain ⟨p,hp,hu⟩ := prime_of_fractional h
  exact transport hs (by omega) hc hp hu

theorem group_neg (q : ℚ) : group (-q) = group q := by
  have le (x : ℚ) : group (-x) ≤ group x := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl
    · simpa using lower_mem x (-1)
    · simpa using upper_mem x 1
  exact le_antisymm (le q) (by simpa using le (-q))

theorem group_natAbs (s : ℤ) (t : ℕ) :
    group ((s:ℚ)/t) = group ((s.natAbs:ℚ)/t) := by
  cases s with
  | ofNat n => simp
  | negSucc n =>
    have h : ((Int.negSucc n):ℚ) = -(((Int.negSucc n).natAbs:ℕ):ℚ) := by simp
    rw [h,neg_div,group_neg]

theorem signed_lifting (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 1 < t)
    (hc : s.natAbs.Coprime t) :
    fractional (s/t) ↔ upper (1/(t:ℚ)) ∈ group (s/t) := by
  unfold fractional
  rw [group_natAbs]
  exact lifting _ _ (Int.natAbs_pos.mpr hs) ht hc

theorem prescribed_target (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 1 < t)
    (hc : s.natAbs.Coprime t) :
    ∃ c d a : ℤ, 1+s*c=(t:ℤ)*d ∧ c-1-d=(t:ℤ)*a ∧
    (fractional (s/t) ↔ ∃ g ∈ group (s/t),
      g.val = !![1+(s:ℚ)*a,1+d;(s:ℚ)*(c-d),1+(s:ℚ)*c]) := by
  obtain ⟨c,d,a,hd,ha⟩ := solve_target s t (by
    rw [Int.gcd_def,Int.natAbs_natCast]; exact hc.gcd_eq_one)
  refine ⟨c,d,a,hd,ha,?_⟩
  rw [signed_lifting s t hs ht hc]
  simpa only [Int.cast_natCast] using integral_target s t c d a (by omega) hd ha

/-- Every translation with denominator supported on t, in both directions. -/
theorem local_shifts (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 1 < t)
    (hc : s.natAbs.Coprime t) (h : fractional (s/t)) (a : ℤ) (k : ℕ) :
    upper ((a:ℚ)/(t:ℚ)^k) ∈ group (s/t) ∧
    lower ((s:ℚ)*a/(t:ℚ)^k) ∈ group (s/t) := by
  have ht0 : t ≠ 0 := by omega
  have ht' : (t:ℚ) ≠ 0 := by exact_mod_cast ht0
  have hq : (s:ℚ)/t ≠ 0 := div_ne_zero (by exact_mod_cast hs) ht'
  have hu := (signed_lifting s t hs ht hc).mp h
  refine ⟨powered_shift hq ht0 hu a k,?_⟩
  have hl := (exchange_shift hq).mpr (powered_shift hq ht0 hu (a*t) k)
  push_cast at hl
  convert hl using 2
  field_simp

/-- For any given positive power of t equal to one modulo the numerator,
one prescribed diagonal entry is a complete test. -/
theorem fixed_entry (s t k : ℕ) (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t)
    (hk : 0 < k) (hd : s ∣ t^k - 1) :
    fractional (s/t) ↔ ∃ g ∈ group (s/t), g.val 1 1 = 1/(t:ℚ)^k := by
  have ht' : (t:ℚ) ≠ 0 := by positivity
  have hq : (s:ℚ)/t ≠ 0 := div_ne_zero (by positivity) ht'
  have hp := Nat.one_lt_pow hk.ne' ht
  constructor
  · intro h
    have hu := powered_shift hq (by omega : t ≠ 0) ((lifting s t hs ht hc).mp h) (-1) k
    obtain ⟨v,hv⟩ := hd
    have h1 : t^k = 1+s*v := by omega
    have h2 : (t:ℚ)^k = 1+(s:ℚ)*v := by exact_mod_cast h1
    refine ⟨_,(group _).mul_mem (lower_mem ((s:ℚ)/t) ((t:ℤ)*v)) hu,?_⟩
    rw [coe_mul]
    simp [Matrix.mul_apply,Fin.sum_univ_two]
    field_simp
    linear_combination h2
  · rintro ⟨g,hg,he⟩
    have hp2 : 1 < (t^k)^2 := Nat.one_lt_pow (by decide) hp
    apply fractional_of_reciprocal hp2
    have hm := reciprocal_shift hq hg (((t^k)^2:ℕ):ℤ)
    rw [Int.cast_natCast] at hm
    apply hm
    rw [he]
    push_cast
    field_simp

end LU.Arithmetic
