import SignedNL.Assembly
import SignedNL.Spectral

/-! Endpoints in the notation of the paper. The first input is a
specialization of the cited spectral and local results. The second
is the signed classical reduction. -/
namespace SignedNL

theorem comparison (h : Hypothesis21) : SixRootComparison :=
  comparison_of_input (constant_of_hypothesis h)

theorem theorem_1_2 (h : Hypothesis21) : HeightBounds :=
  height_of_comparison (comparison h)

theorem prime_of_small_multiplicity (h : Hypothesis21) (x : ℤ) (n : ℕ)
    (hx : 10000 ≤ x.natAbs) (hn : 7 ≤ n) (hc : Nat.Coprime n 6) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N x n ∧
      ((N x n).factorization p = 1 ∨ (N x n).factorization p = 2) := by
  by_contra he
  apply (theorem_1_2 h).long x n hx hn hc
  intro p hp
  have pr : p.Prime := by
    by_contra hpr
    exact hp (Nat.factorization_eq_zero_of_not_prime _ hpr)
  have hd : p ∣ N x n := by
    by_contra hh
    exact hp (Nat.factorization_eq_zero_of_not_dvd hh)
  by_contra hlt
  exact he ⟨p,pr,hd,by omega⟩

theorem theorem_1_1 (h : Hypothesis21) (bl : BennettLevin) : Classification :=
  classification_of_size bl (discrete_bounds (theorem_1_2 h))

theorem signed_nagell_ljunggren (h : Hypothesis21) (bl : BennettLevin)
    (x y : ℤ) (n q : ℕ) (hx : 1 < x.natAbs) (hy : 1 < y.natAbs)
    (hn : 2 < n) (hq : 2 ≤ q) :
    (∑ i ∈ Finset.range n, x^i) = y^q ↔
    (x = 3 ∧ (y = 11 ∨ y = -11) ∧ n = 5 ∧ q = 2) ∨
    (x = 7 ∧ (y = 20 ∨ y = -20) ∧ n = 4 ∧ q = 2) ∨
    (x = 18 ∧ y = 7 ∧ n = 3 ∧ q = 3) ∨
    (x = -19 ∧ y = 7 ∧ n = 3 ∧ q = 3) :=
  theorem_1_1 h bl x y n q hx hy hn hq

/-- The finite sum is also the displayed integer quotient on the
entire signed domain. The denominator divides the numerator exactly. -/
theorem repunit_quotient {x : ℤ} (hx : 1 < x.natAbs) (n : ℕ) :
    (x^n-1)/(x-1) = repunit x n :=
  Int.ediv_eq_of_eq_mul_left (by omega) (repunit_mul x n).symm

theorem positive_coprime {x : ℤ} {n : ℕ} (hx : 1 < x.natAbs) (hc : Nat.Coprime n 6) :
    0 < repunit x n := by
  have h2 : ¬ 2 ∣ n := fun h => (by decide : ¬(2:ℕ) ∣ 1)
    (hc.gcd_eq_one ▸ Nat.dvd_gcd h (by decide : 2 ∣ 6))
  by_contra! hu
  by_cases h : 1 < x
  · have hh := le_self_pow₀ (n:=n) h.le (by omega)
    have hf := mul_nonpos_of_nonpos_of_nonneg hu (show 0 ≤ x-1 by omega)
    rw [repunit_mul] at hf
    omega
  have hh : x^n ≤ 0 := by
    rw [show n=2*(n/2)+1 by omega,pow_succ,Nat.mul_comm,pow_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by omega)
  have hf := mul_nonneg_of_nonpos_of_nonpos hu (show x-1 ≤ 0 by omega)
  rw [repunit_mul] at hf
  omega

theorem multiplicity_value {x : ℤ} {n : ℕ} (hx : 1 < x.natAbs) (hc : Nat.Coprime n 6) :
    (N x n : ℤ) = (x^n-1)/(x-1) := by
  rw [N,Int.natCast_natAbs,abs_of_pos (positive_coprime hx hc),repunit_quotient hx]

theorem signed_quotient (h : Hypothesis21) (bl : BennettLevin)
    (x y : ℤ) (n q : ℕ) (hx : 1 < x.natAbs) (hy : 1 < y.natAbs)
    (hn : 2 < n) (hq : 2 ≤ q) :
    (x^n-1)/(x-1) = y^q ↔ Known x y n q := by
  rw [repunit_quotient hx]
  exact theorem_1_1 h bl x y n q hx hy hn hq

/-- The reciprocal cells used in the spectral forms and the bands
used in the local pivot integrals describe the same two profiles. -/
theorem Profile.reciprocal (a : Profile) :
    a.cells = a.bands.reverse.map
      (fun b => (⟨1/b.h,1/b.l,if b.second then 2 else 1⟩ : Cell)) := by
  cases a <;> norm_num [Profile.cells,Profile.bands]

#print axioms theorem_1_2
#print axioms theorem_1_1
#print axioms signed_nagell_ljunggren

end SignedNL
