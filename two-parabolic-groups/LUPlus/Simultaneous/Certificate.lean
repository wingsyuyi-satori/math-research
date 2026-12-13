module

public import LUPlus.Simultaneous.Congruence
public import LUPlus.Simultaneous.Multiplicity
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# A single high-order word and its exact Chebyshev certificate

A framed word begins with a lower block and ends with an upper block.
Consequently extraction drops exactly the first block. The top row of the
symbolic matrix specializes to the two positive continuants. Interpolating
on the rational numbers identifies the corresponding integer Chebyshev
polynomials after the substitution q = −X².
-/
namespace LU.Simultaneous
open LU.Continuant Polynomial

noncomputable def parameterPolynomial (S : Finset ℚ) : Polynomial ℚ :=
  ∏ q ∈ S, (X - C q)

theorem product_multiple {S : Finset ℚ} {m : ℕ} {M : QPMat}
    (h : ∀ q ∈ S, Multiple ((X - C q)^m) M) :
    Multiple ((parameterPolynomial S)^m) M := by
  intro i j
  rw [parameterPolynomial, ← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ?_) (fun q hq => h q hq i j)
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit).pow

theorem simultaneous_matrix_product (S : Finset ℚ) (hS : Admissible S) (m : ℕ) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ (∀ q ∈ S, LU.eval (q : ℝ) w = 1) ∧
      ∀ i j : Fin 2, (parameterPolynomial S)^m ∣ (symbolic w - 1) i j := by
  obtain ⟨w, hw, hn, he⟩ := simultaneous_matrix S hS m
  exact ⟨w, hw, hn, fun q hq => (he q hq).1, product_multiple fun q hq => (he q hq).2⟩

private theorem count_parity (x y : Letter) (t : Word)
    (hl : (x :: t).getLast? = some y) :
    (powers (x :: t)).length % 2 = if upper x = upper y then 1 else 0 := by
  induction t generalizing x with
  | nil =>
    have hx : x = y := Option.some.inj hl
    simp [hx, powers]
  | cons z t ih =>
    rw [List.getLast?_cons_cons] at hl
    have hp := ih z hl
    rw [powers]
    split
    · next h => rw [List.length_modifyHead, hp, h]
    · next h =>
      rw [List.length_cons]
      cases hx : upper x <;> cases hy : upper y <;> cases hz : upper z <;>
        simp [hx, hy, hz] at h hp ⊢ <;> omega

variable {w : Word}

theorem symbolic_extract (hw : Framed .a .bi w) (q : ℚ) :
    Polynomial.eval q (symbolic w 0 1) = D q (extract w) ∧
    Polynomial.eval q (symbolic w 0 0) = prevD q (extract w) := by
  cases w with
  | nil => exact (hw.ne_nil rfl).elim
  | cons x t =>
    have hx : x = .a := Option.some.inj hw.head
    subst x
    obtain ⟨n, ns, hpow, _, _, _, he⟩ := compress_exact q .a t hw.reduced
    have hp := count_parity .a .bi t hw.last
    rw [hpow, List.length_cons] at hp
    change (ns.length + 1) % 2 = 0 at hp
    have ho : ns.length % 2 = 1 := by omega
    have hx' : extract (.a :: t) = ns := by
      simp only [extract, hpow, List.tail_cons, ite_eq_right (by omega : ns.length % 2 ≠ 0)]
    rw [hx']
    have he' := (symbolic_real (q : ℝ) (.a :: t)).trans he.symm
    have hi (i j : Fin 2) :
        Polynomial.eval q (symbolic (.a :: t) i j) = alt q false (n :: ns) i j := by
      have hc := congrArg (fun M : Mat => M i j) he'
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coe_eval₂RingHom] at hc
      have hinj : Function.Injective (Rat.castHom ℝ) := Rat.cast_injective
      apply hinj
      rw [← eval₂_at_apply]
      exact hc
    obtain ⟨h1, h2⟩ := (alt_row q true ns).2 ho
    constructor
    · calc
        _ = alt q false (n :: ns) (row (!false)) (row false) := hi 0 1
        _ = alt q true ns (row true) (row (!true)) := alt_tail_row q false n ns _
        _ = _ := by simpa [scale] using h2
    · calc
        _ = alt q false (n :: ns) (row (!false)) (row true) := hi 0 0
        _ = alt q true ns (row true) (row true) := alt_tail_row q false n ns _
        _ = _ := h1

noncomputable def pull : Polynomial ℚ →+* Polynomial ℂ :=
  (compRingHom (-X^2)).comp (mapRingHom (Rat.castHom ℂ))

theorem pull_eval (P : Polynomial ℚ) (z : ℂ) :
    Polynomial.eval z (pull P) = P.eval₂ (Rat.castHom ℂ) (-z^2) := by
  simp only [pull, RingHom.comp_apply, coe_mapRingHom, coe_compRingHom_apply,
    eval_comp, eval_neg, eval_pow, eval_X, Polynomial.eval_map]

theorem pull_eval_rat (P : Polynomial ℚ) (x : ℚ) :
    Polynomial.eval (x : ℂ) (pull P) =
      ((Polynomial.eval (-x^2) P : ℚ) : ℂ) := by
  have hx : -(x : ℂ)^2 = Rat.castHom ℂ (-x^2) := by rw [map_neg, map_pow]; rfl
  rw [pull_eval, hx, eval₂_at_apply]
  rfl

private theorem polynomial_ext_rat {P Q : Polynomial ℂ}
    (h : ∀ x : ℚ, Polynomial.eval (x : ℂ) P = Polynomial.eval (x : ℂ) Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Rat.cast_injective (α := ℂ))).mono
  rintro _ ⟨x, rfl⟩
  exact h x

/-- Direct identification of the extracted polynomial with the top-right
entry, and of its predecessor with the top-left entry. -/
theorem symbolic_chebyshev (hw : Framed .a .bi w) {k : ℕ}
    (hl : (extract w).length = 2*k+1) :
    overC (K (extract w)) = C ((-1 : ℂ)^k) * X * pull (symbolic w 0 1) ∧
    overC (prevK (extract w)) = C ((-1 : ℂ)^k) * pull (symbolic w 0 0) := by
  constructor
  · apply polynomial_ext_rat
    intro x
    have hu : (x : ℂ)^2 = -(((-x^2 : ℚ) : ℂ)) := by
      change _ = -Rat.castHom ℂ (-x^2)
      rw [map_neg, map_pow, neg_neg]
      rfl
    have he := ((eval_pair (-x^2) x hu (extract w) k).2 hl).1
    rw [eval_overC, eval_mul, eval_mul, eval_C, eval_X, pull_eval_rat,
      (symbolic_extract hw _).1, he]
  · apply polynomial_ext_rat
    intro x
    have hu : (x : ℂ)^2 = -(((-x^2 : ℚ) : ℂ)) := by
      change _ = -Rat.castHom ℂ (-x^2)
      rw [map_neg, map_pow, neg_neg]
      rfl
    have he := ((eval_pair (-x^2) x hu (extract w) k).2 hl).2
    rw [eval_overC, eval_mul, eval_C, pull_eval_rat, (symbolic_extract hw _).2, he]

theorem pull_dvd {q : ℚ} {u : ℂ} (hu : u^2 = -(q : ℂ)) {P : Polynomial ℚ} {m : ℕ}
    (hd : (X - C q)^m ∣ P) : (X - C u)^m ∣ pull P := by
  have hx : X - C u ∣ pull (X - C q) := by
    rw [dvd_iff_isRoot, IsRoot, pull_eval, eval₂_sub, eval₂_X, eval₂_C, hu]
    simp
  apply (pow_dvd_pow_of_dvd hx m).trans
  rw [← map_pow]
  exact _root_.map_dvd pull hd

/-- Congruence for a matrix over ℚ[X] propagates to both extracted
polynomials over ℂ[X] under the same quadratic substitution. -/
theorem certificate_multiple (hw : Framed .a .bi w) {k : ℕ}
    (hl : (extract w).length = 2*k+1) {f : Polynomial ℚ}
    (hm : Multiple f (symbolic w - 1)) :
    pull f ∣ overC (K (extract w)) ∧
    pull f ∣ overC (prevK (extract w)) - C ((-1 : ℂ)^k) := by
  obtain ⟨hk, hp⟩ := symbolic_chebyshev hw hl
  have h1 : f ∣ symbolic w 0 1 := by simpa using hm 0 1
  have h2 : f ∣ symbolic w 0 0 - 1 := by simpa using hm 0 0
  constructor
  · rw [hk]
    exact dvd_mul_of_dvd_right (_root_.map_dvd pull h1) _
  · have hh := _root_.map_dvd pull h2
    rw [map_sub, map_one] at hh
    rw [hp, ← mul_sub_one]
    exact dvd_mul_of_dvd_right hh _

private theorem prevC_ne_const {ns : List ℤ} (hn : Nonzero ns) (hl : 2 ≤ ns.length)
    (k : ℕ) : overC (prevK ns) - C ((-1 : ℂ)^k) ≠ 0 := by
  have h : prevK ns - C ((-1 : ℤ)^k) ≠ 0 := by
    induction ns using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton ns n _ =>
      rw [prevK_snoc]
      intro he
      have hd := K_degree ((nonzero_snoc _ _).mp hn).1
      rw [sub_eq_zero.mp he, natDegree_C] at hd
      simp only [List.length_append, List.length_singleton] at hl
      omega
  simpa [overC, Polynomial.map_sub] using overC_ne_zero h

theorem certificate_orders (hw : Framed .a .bi w) {k : ℕ}
    (hn : Nonzero (extract w)) (hk : 2 ≤ k) (hl : (extract w).length = 2*k+1)
    {q : ℚ} {m : ℕ} (hm : Multiple ((X - C q)^m) (symbolic w - 1))
    {u : ℂ} (hu : u^2 = -(q : ℂ)) :
    m ≤ rootMultiplicity u (overC (K (extract w))) ∧
    m ≤ rootMultiplicity u (overC (prevK (extract w)) - C ((-1 : ℂ)^k)) := by
  obtain ⟨h1, h2⟩ := certificate_multiple hw hl hm
  have hx := pull_dvd hu (dvd_refl ((X - C q)^m))
  constructor
  · rw [le_rootMultiplicity_iff (overC_ne_zero (K_ne_zero hn))]
    exact hx.trans h1
  · rw [le_rootMultiplicity_iff (prevC_ne_const hn (by omega) k)]
    exact hx.trans h2

/-- All conclusions use the same word w and exactly the sequence extract w.
Both the matrix and the two polynomial certificates satisfy order m
congruences for the product over all target parameters. -/
theorem joint_certificate (S : Finset ℚ) (hS : Admissible S) (m : ℕ) :
    ∃ (w : Word) (k : ℕ), Reduced w ∧ w ≠ [] ∧
      Nonzero (extract w) ∧ 2 ≤ k ∧ (extract w).length = 2*k+1 ∧
      (K (extract w)).natDegree = 2*k+1 ∧ weight (extract w) < w.length ∧
      (∀ i j : Fin 2, (parameterPolynomial S)^m ∣ (symbolic w - 1) i j) ∧
      pull (parameterPolynomial S)^m ∣ overC (K (extract w)) ∧
      pull (parameterPolynomial S)^m ∣ overC (prevK (extract w)) - C ((-1 : ℂ)^k) ∧
      ∀ q ∈ S, LU.eval (q : ℝ) w = 1 ∧ D q (extract w) = 0 ∧ prevD q (extract w) = 1 ∧
        ∀ u : ℂ, u^2 = -(q : ℂ) →
          (K (extract w)).eval₂ (Int.castRingHom ℂ) u = 0 ∧
          (prevK (extract w)).eval₂ (Int.castRingHom ℂ) u = (-1 : ℂ)^k ∧
          m ≤ rootMultiplicity u (overC (K (extract w))) ∧
          m ≤ rootMultiplicity u (overC (prevK (extract w)) - C ((-1 : ℂ)^k)) := by
  obtain ⟨w, hw, hall⟩ := simultaneous_matrix_power S hS m
  have he := (hall 1 (Finset.mem_insert_self _ _)).1
  obtain ⟨hn, ho, hl, _, hwt, _, _⟩ :=
    extract_valid (by norm_num : (1 : ℚ) ≠ 0) hw.reduced hw.ne_nil he
  let k := (extract w).length / 2
  have hk : 2 ≤ k := by unfold k; omega
  have hlen : (extract w).length = 2*k+1 := by unfold k; omega
  have hm (q : ℚ) (hq : q ∈ S) : Multiple ((X - C q)^m) (symbolic w - 1) :=
    (hall q (Finset.mem_insert_of_mem hq)).2.weaken (pow_dvd_pow _ (Nat.lt_two_pow_self (n := m)).le)
  have hprod := product_multiple hm
  have hp := certificate_multiple hw hlen hprod
  rw [map_pow] at hp
  refine ⟨w, k, hw.reduced, hw.ne_nil, hn, hk, hlen, (K_degree hn).trans hlen, hwt,
    hprod, hp.1, hp.2, ?_⟩
  intro q hq
  have heq := (hall q (Finset.mem_insert_of_mem hq)).1
  obtain ⟨_, _, _, _, _, hd, hprev⟩ :=
    extract_valid (abs_pos.mp (hS q hq).1) hw.reduced hw.ne_nil heq
  refine ⟨heq, hd, hprev, ?_⟩
  intro u hu
  obtain ⟨h1,h2⟩ := poly_values hlen hd hprev u hu
  exact ⟨h1, h2, certificate_orders hw hn hk hlen (hm q hq) hu⟩

end LU.Simultaneous
