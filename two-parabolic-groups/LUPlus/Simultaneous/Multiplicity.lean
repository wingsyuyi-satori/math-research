module

public import LUPlus.Simultaneous.Relation
public import LUPlus.Simultaneous.Fold

@[expose] public section

/-!
# Simultaneous arbitrary multiplicity

At each target u the two integer polynomials K and prevK + 1 vanish
to high order. They are both nonzero. The construction is uniform in u,
so it works for both square roots of each of the finitely many parameters.
-/
namespace LU.Simultaneous
open LU.Continuant Polynomial

noncomputable def overC (P : Polynomial ℤ) : Polynomial ℂ := P.map (Int.castRingHom ℂ)

theorem overC_ne_zero {P : Polynomial ℤ} (hp : P ≠ 0) : overC P ≠ 0 := by
  have h : Function.Injective (Int.castRingHom ℂ) := by
    intro x y h
    exact Int.cast_inj.mp h
  exact (Polynomial.map_ne_zero_iff h).mpr hp

theorem eval_overC (P : Polynomial ℤ) (u : ℂ) :
    (overC P).eval u = P.eval₂ (Int.castRingHom ℂ) u := by
  rw [overC, Polynomial.eval_map]

theorem multiplicity_of_power {P Q : Polynomial ℤ} {u : ℂ} {m : ℕ}
    (hQ : Q ≠ 0) (hu : P.eval₂ (Int.castRingHom ℂ) u = 0) (hd : P^m ∣ Q) :
    m ≤ rootMultiplicity u (overC Q) := by
  rw [le_rootMultiplicity_iff (overC_ne_zero hQ)]
  have hx : X - C u ∣ overC P := by
    rw [dvd_iff_isRoot, IsRoot, eval_overC, hu]
  apply (pow_dvd_pow_of_dvd hx m).trans
  obtain ⟨R, hr⟩ := hd
  refine ⟨overC R, ?_⟩
  rw [hr, overC, overC, overC, Polynomial.map_mul, Polynomial.map_pow]

theorem eval_zero_of_power {P Q : Polynomial ℤ} {u : ℂ} {m : ℕ}
    (hm : 0 < m) (hu : P.eval₂ (Int.castRingHom ℂ) u = 0) (hd : P^m ∣ Q) :
    Q.eval₂ (Int.castRingHom ℂ) u = 0 := by
  obtain ⟨R, rfl⟩ := hd
  rw [eval₂_mul, eval₂_pow, hu, zero_pow hm.ne', zero_mul]

theorem high_at_root {ns : List ℤ} (hn : Nonzero ns) (ho : ns.length % 2 = 1)
    (n : ℕ) (u : ℂ) (hu : (K ns).eval₂ (Int.castRingHom ℂ) u = 0) :
    let ys := boost ns (n+1)
    (K ys).eval₂ (Int.castRingHom ℂ) u = 0 ∧
    (prevK ys).eval₂ (Int.castRingHom ℂ) u = -1 ∧
    2^(n+1) ≤ rootMultiplicity u (overC (K ys)) ∧
    2^n ≤ rootMultiplicity u (overC (prevK ys + 1)) := by
  have hnn := boost_nonzero hn (n+1)
  have hh : 2 ≤ (boost ns (n+1)).length := by
    have hodd := boost_odd ho n
    rw [boost, fold_length]
    omega
  have hd := boost_dvd ho (n+1)
  have hp := boost_prev_dvd ho n
  refine ⟨eval_zero_of_power (by positivity) hu hd, ?_,
    multiplicity_of_power (K_ne_zero hnn) hu hd,
    multiplicity_of_power (prev_add_ne_zero hnn hh) hu hp⟩
  have hz := eval_zero_of_power (by positivity) hu hp
  rw [eval₂_add, eval₂_one] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Quantitative version after n+1 folds, with exact list length. -/
theorem quantitative_multiplicity (S : Finset ℚ) (hS : Admissible S) (n : ℕ) :
    ∃ (w : Word) (ys : List ℤ), Reduced w ∧ w ≠ [] ∧
      ys = boost (extract w) (n+1) ∧
      ys.length + 1 = 2^(n+1) * ((extract w).length + 1) ∧
      Nonzero ys ∧ ys.length % 2 = 1 ∧
      (K ys).natDegree = ys.length ∧ (K ys).leadingCoeff = ys.prod ∧
      ∀ q ∈ S, eval (q : ℝ) w = 1 ∧ ∀ u : ℂ, u^2 = -(q : ℂ) →
        (K ys).eval₂ (Int.castRingHom ℂ) u = 0 ∧
        (prevK ys).eval₂ (Int.castRingHom ℂ) u = -1 ∧
        2^(n+1) ≤ rootMultiplicity u (overC (K ys)) ∧
        2^n ≤ rootMultiplicity u (overC (prevK ys + 1)) := by
  obtain ⟨w, ns, m, hw, hne, hns, hn, _, hl, _, _, _, he⟩ :=
    simultaneous_chebyshev S hS
  have ho : ns.length % 2 = 1 := by omega
  have hnn := boost_nonzero hn (n+1)
  refine ⟨w, boost ns (n+1), hw, hne, by rw [hns], ?_, hnn, boost_odd ho _,
    K_degree hnn, K_leadingCoeff hnn, ?_⟩
  · rw [boost_length, hns]
  intro q hq
  obtain ⟨heq, _, _, hp⟩ := he q hq
  exact ⟨heq, fun u hu => high_at_root hn ho n u (hp u hu).1⟩

/-- One pair of integer polynomials for all targets and any requested order. -/
theorem simultaneous_multiplicity (S : Finset ℚ) (hS : Admissible S) (m : ℕ) :
    ∃ ns : List ℤ, Nonzero ns ∧ ns.length % 2 = 1 ∧
      (K ns).natDegree = ns.length ∧ (K ns).leadingCoeff = ns.prod ∧
      ∀ q ∈ S, ∀ u : ℂ, u^2 = -(q : ℂ) →
        (K ns).eval₂ (Int.castRingHom ℂ) u = 0 ∧
        (prevK ns).eval₂ (Int.castRingHom ℂ) u = -1 ∧
        m ≤ rootMultiplicity u (overC (K ns)) ∧
        m ≤ rootMultiplicity u (overC (prevK ns + 1)) := by
  obtain ⟨_, ns, _, _, _, _, hn, ho, hd, hl, he⟩ :=
    quantitative_multiplicity S hS m
  refine ⟨ns, hn, ho, hd, hl, ?_⟩
  intro q hq u hu
  obtain ⟨hz, hp, hm₁, hm₂⟩ := (he q hq).2 u hu
  have h1 := Nat.lt_two_pow_self (n := m)
  have h2 := Nat.lt_two_pow_self (n := m+1)
  exact ⟨hz, hp, by omega, by omega⟩

end LU.Simultaneous
