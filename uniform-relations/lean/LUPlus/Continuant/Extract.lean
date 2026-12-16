module

public import LUPlus.Continuant.Matrix
public import LUPlus.Relative.Rational

@[expose] public section

/-!
# An odd integer sequence for every rational parameter in the open interval

The witness satisfies the two consecutive values s_{2m+2}(u) = 0 and
s_{2m+1}(u) = (−1)^m. Its absolute exponent sum is strictly less than
the input word length. No ordering or choice of a complex square root is needed.
-/
namespace LU.Continuant

@[simp] theorem weight_snoc (ns : List ℤ) (n : ℤ) :
    weight (ns ++ [n]) = weight ns + n.natAbs := by simp [weight]

theorem D_one (q : ℚ) (a : ℤ) : D q [a] = (a : ℚ) := by
  simpa using D_snoc q [] a

theorem D_two (q : ℚ) (a b : ℤ) : D q [a,b] = (b : ℚ)*q*a + 1 := by
  have h := prevD_snoc q [] a
  simp only [List.nil_append, D_nil] at h
  simpa [D_one, h] using D_snoc q [a] b

/-- Lengths one and three cannot satisfy the simultaneous pair of values. -/
theorem length_lower {q : ℚ} (hq : q ≠ 0) {ns : List ℤ} (hn : Nonzero ns)
    (ho : ns.length % 2 = 1) (hd : D q ns = 0) (hp : prevD q ns = 1) :
    5 ≤ ns.length := by
  by_contra h
  have hl : ns.length = 1 ∨ ns.length = 3 := by omega
  rcases hl with hl | hl
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    rw [D_one] at hd
    exact (hn a (by simp)) (by exact_mod_cast hd)
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    have ha : (a : ℚ) ≠ 0 := by exact_mod_cast hn a (by simp)
    have hb : (b : ℚ) ≠ 0 := by exact_mod_cast hn b (by simp)
    change prevD q ([a,b] ++ [c]) = 1 at hp
    rw [prevD_snoc, D_two] at hp
    exact mul_ne_zero (mul_ne_zero hb hq) ha (by linarith)

/-- Discarding the final block when necessary retains both values.
The initial flag of the tail is immaterial. -/
private theorem trim_tail {q : ℚ} (hq : q ≠ 0) {ns : List ℤ} (hn : Nonzero ns)
    (hne : ns ≠ []) (b : Bool) (h1 : alt q b ns (row b) (row b) = 1)
    (h0 : alt q b ns (row b) (row (!b)) = 0) :
    ∃ xs : List ℤ, (if ns.length % 2 = 0 then ns.dropLast else ns) = xs ∧
      Nonzero xs ∧ xs.length % 2 = 1 ∧ weight xs ≤ weight ns ∧
      D q xs = 0 ∧ prevD q xs = 1 := by
  have hz := (off_zero_iff hq b ns).mp h0
  by_cases he : ns.length % 2 = 0
  · rw [ite_eq_left he] at hz
    have hd := ((alt_row q b ns).1 he).1.symm.trans h1
    induction ns using List.reverseRecOn with
    | nil => contradiction
    | append_singleton xs n _ =>
      have ho : xs.length % 2 = 1 := by
        simp only [List.length_append, List.length_singleton] at he
        omega
      rw [prevD_snoc] at hz
      rw [D_snoc, hz, mul_zero, zero_add] at hd
      refine ⟨xs, by rw [ite_eq_left he, List.dropLast_concat], ((nonzero_snoc _ _).mp hn).1, ho, ?_, hz, hd⟩
      simp
  · rw [ite_eq_right he] at hz
    have ho : ns.length % 2 = 1 := by omega
    exact ⟨ns, ite_eq_right he, hn, ho, le_rfl, hz, ((alt_row q b ns).2 ho).1.symm.trans h1⟩

/-- A purely rational and exact extraction from any nonempty reduced relation. -/
theorem extract_valid {q : ℚ} (hq : q ≠ 0) {w : Word} (hw : Reduced w)
    (hne : w ≠ []) (he : eval (q : ℝ) w = 1) :
    Nonzero (extract w) ∧ (extract w).length % 2 = 1 ∧ 5 ≤ (extract w).length ∧
      (extract w).length ≤ weight (extract w) ∧ weight (extract w) < w.length ∧
      D q (extract w) = 0 ∧ prevD q (extract w) = 1 := by
  obtain ⟨b, n, t, hpow, hn, hwgt, hM⟩ := alt_of_relation_exact hw hne he
  obtain ⟨hn0, ht⟩ := (nonzero_cons _ _).mp hn
  have htne : t ≠ [] := by
    intro h
    subst t
    rw [alt, alt, mul_one] at hM
    have hz := block_off q b n
    rw [hM, one_off] at hz
    exact mul_ne_zero (by exact_mod_cast hn0 : (n : ℚ) ≠ 0) (scale_ne_zero hq b) hz.symm
  have he' (j : Fin 2) : alt q (!b) t (row (!b)) j = (1 : QMat) (row (!b)) j := by
    rw [← alt_tail_row q b n t, hM]
  have h1 : alt q (!b) t (row (!b)) (row (!b)) = 1 := by rw [he']; simp
  have h0 : alt q (!b) t (row (!b)) (row (!(!b))) = 0 := by rw [he', one_off]
  obtain ⟨ns, hext, hnz, ho, hwt, hd, hp⟩ := trim_tail hq ht htne (!b) h1 h0
  have hext' : extract w = ns := by simp only [extract, hpow, List.tail_cons, hext]
  rw [hext']
  refine ⟨hnz, ho, length_lower hq hnz ho hd hp, hnz.length_le, ?_, hd, hp⟩
  rw [weight_cons] at hwgt
  have := Int.natAbs_pos.mpr hn0
  omega

theorem of_word {q : ℚ} (hq : q ≠ 0) {w : Word} (hw : Reduced w)
    (hne : w ≠ []) (he : eval (q : ℝ) w = 1) :
    ∃ ns : List ℤ, Nonzero ns ∧ ns.length % 2 = 1 ∧ 5 ≤ ns.length ∧
      ns.length ≤ weight ns ∧ weight ns < w.length ∧ D q ns = 0 ∧ prevD q ns = 1 :=
  ⟨extract w, extract_valid hq hw hne he⟩

theorem poly_values {q : ℚ} {ns : List ℤ} {m : ℕ} (hl : ns.length = 2*m+1)
    (hd : D q ns = 0) (hp : prevD q ns = 1) (u : ℂ) (hu : u^2 = -(q : ℂ)) :
    (K ns).eval₂ (Int.castRingHom ℂ) u = 0 ∧
    (prevK ns).eval₂ (Int.castRingHom ℂ) u = (-1 : ℂ)^m := by
  obtain ⟨h1,h2⟩ := (eval_pair q u hu ns m).2 hl
  simp [h1, h2, hd, hp]

/-- The rational instance of Theorem A(1)(iii) of Choi–Jo–Kim–Lee,
with the additional condition on the preceding polynomial. -/
theorem odd_chebyshev (q : ℚ) (hq : q ≠ 0) (hb : |q| < 4) :
    ∃ (ns : List ℤ) (m : ℕ), Nonzero ns ∧ 2 ≤ m ∧ ns.length = 2*m+1 ∧
      (K ns).natDegree = 2*m+1 ∧ (K ns).leadingCoeff = ns.prod ∧
      D q ns = 0 ∧ prevD q ns = 1 ∧
      ∀ u : ℂ, u^2 = -(q : ℂ) →
        (K ns).eval₂ (Int.castRingHom ℂ) u = 0 ∧
        (prevK ns).eval₂ (Int.castRingHom ℂ) u = (-1 : ℂ)^m := by
  obtain ⟨w, hw, hne, he⟩ := LU.Relative.rational_relation q hq hb
  obtain ⟨ns, hn, ho, hl, _, _, hd, hp⟩ := of_word hq hw hne he
  have hlen : ns.length = 2 * (ns.length / 2) + 1 := by omega
  exact ⟨ns, ns.length / 2, hn, by omega, hlen, (K_degree hn).trans hlen,
    K_leadingCoeff hn, hd, hp, poly_values hlen hd hp⟩

end LU.Continuant
