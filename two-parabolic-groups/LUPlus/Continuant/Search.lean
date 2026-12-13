module

public import LUPlus.Continuant.Interval
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# A terminating search by total absolute exponent sum

Starting with the empty list, each step prepends +1, prepends −1 or
increases the magnitude of the first exponent. These rules cover every
list of nonzero exponents. Search complexity is exponential in the
smallest total weight, so this procedure is intended for small witnesses.
-/
namespace LU.Continuant

def bump (ns : List ℤ) : List ℤ :=
  ns.modifyHead (fun n => if 0 < n then n+1 else n-1)

def candidates : ℕ → List (List ℤ)
  | 0 => [[]]
  | k+1 => (candidates k).flatMap (fun t => [1 :: t, -1 :: t, bump t])

private theorem mem_succ {k : ℕ} {ns : List ℤ} :
    ns ∈ candidates (k+1) ↔ ∃ t ∈ candidates k,
      ns = 1 :: t ∨ ns = -1 :: t ∨ ns = bump t := by
  simp [candidates]

theorem candidate_weight {k : ℕ} {ns : List ℤ} (h : ns ∈ candidates k) :
    weight ns ≤ k := by
  induction k generalizing ns with
  | zero =>
    simp [candidates] at h
    simp [h]
  | succ k ih =>
    obtain ⟨t, ht, rfl | rfl | rfl⟩ := mem_succ.mp h
    · have hh := ih ht
      rw [weight_cons]
      omega
    · have hh := ih ht
      rw [weight_cons]
      omega
    · have hh := ih ht
      cases t with
      | nil => simp [bump]
      | cons n ns =>
        rw [weight_cons] at hh
        rw [bump, List.modifyHead_cons, weight_cons]
        split <;> omega

private theorem covers_aux (k : ℕ) (ns : List ℤ) (hn : Nonzero ns)
    (hk : weight ns = k) : ns ∈ candidates k := by
  induction k generalizing ns with
  | zero =>
    have h := hn.length_le
    have hh : ns.length = 0 := by omega
    simp [List.length_eq_zero_iff.mp hh, candidates]
  | succ k ih =>
    cases ns with
    | nil => simp at hk
    | cons a t =>
      obtain ⟨ha, ht⟩ := (nonzero_cons _ _).mp hn
      rw [weight_cons] at hk
      apply mem_succ.mpr
      by_cases h1 : a = 1
      · subst a
        exact ⟨t, ih t ht (by omega), Or.inl rfl⟩
      by_cases h2 : a = -1
      · subst a
        exact ⟨t, ih t ht (by omega), Or.inr (Or.inl rfl)⟩
      let m := if 0 < a then a - 1 else a + 1
      have hm : m ≠ 0 := by unfold m; split <;> omega
      have hab : m.natAbs + 1 = a.natAbs := by unfold m; split <;> omega
      have hw : weight (m :: t) = k := by rw [weight_cons]; omega
      refine ⟨m :: t, ih _ ((nonzero_cons _ _).mpr ⟨hm, ht⟩) hw, Or.inr (Or.inr ?_)⟩
      rw [bump, List.modifyHead_cons, List.cons.injEq]
      refine ⟨?_, rfl⟩
      unfold m
      split_ifs <;> omega

theorem candidate_covers {ns : List ℤ} (hn : Nonzero ns) :
    ns ∈ candidates (weight ns) := covers_aux _ _ hn rfl

def test (q : ℚ) (ns : List ℤ) : Bool :=
  ns.all (fun n => n != 0) && decide (ns.length % 2 = 1 ∧ 5 ≤ ns.length ∧
    D q ns = 0 ∧ prevD q ns = 1)

theorem test_iff (q : ℚ) (ns : List ℤ) : test q ns = true ↔
    Nonzero ns ∧ ns.length % 2 = 1 ∧ 5 ≤ ns.length ∧ D q ns = 0 ∧ prevD q ns = 1 := by
  simp [test, Nonzero]

def atWeight (q : ℚ) (k : ℕ) : Option (List ℤ) :=
  (candidates k).find? (test q)

private theorem found {q : ℚ} {ns : List ℤ} (h : test q ns = true) :
    (atWeight q (weight ns)).isSome = true :=
  List.find?_isSome.mpr ⟨ns, candidate_covers ((test_iff q ns).mp h).1, h⟩

theorem terminates (q : ℚ) (hb : |q| < 4) :
    ∃ k : ℕ, (atWeight q k).isSome = true := by
  obtain ⟨ns, hs⟩ := (rational_test_iff q).mp hb
  exact ⟨weight ns, found ((test_iff q ns).mpr hs)⟩

/-- The least total absolute exponent sum at which search succeeds. -/
def firstWeight (q : ℚ) (hb : |q| < 4) : ℕ := Nat.find (terminates q hb)

/-- An executable witness depending only on q and the proof of its interval.
Its termination is a consequence of the rational non-freeness theorem. -/
def witness (q : ℚ) (hb : |q| < 4) : List ℤ :=
  (atWeight q (firstWeight q hb)).getD []

theorem search_eq (q : ℚ) (hb : |q| < 4) :
    atWeight q (firstWeight q hb) = some (witness q hb) := by
  have hh : (atWeight q (firstWeight q hb)).isSome = true :=
    Nat.find_spec (terminates q hb)
  unfold witness
  cases h : atWeight q (firstWeight q hb) with
  | none => simp [h] at hh
  | some ns => rfl

theorem witness_test (q : ℚ) (hb : |q| < 4) : test q (witness q hb) = true :=
  List.find?_some (search_eq q hb)

theorem witness_spec (q : ℚ) (hb : |q| < 4) :
    Nonzero (witness q hb) ∧ (witness q hb).length % 2 = 1 ∧
      5 ≤ (witness q hb).length ∧ D q (witness q hb) = 0 ∧
      prevD q (witness q hb) = 1 := (test_iff q _).mp (witness_test q hb)

theorem witness_weight_eq (q : ℚ) (hb : |q| < 4) :
    weight (witness q hb) = firstWeight q hb := by
  apply le_antisymm
  · exact candidate_weight (List.mem_of_find?_eq_some (search_eq q hb))
  · exact Nat.find_min' (terminates q hb) (found (witness_test q hb))

/-- The minimum refers to the sum of absolute exponents subject to both
continuant constraints. No minimality of the polynomial degree is claimed. -/
theorem witness_minimal (q : ℚ) (hb : |q| < 4) (ns : List ℤ) (h : test q ns = true) :
    weight (witness q hb) ≤ weight ns := by
  rw [witness_weight_eq]
  exact Nat.find_min' (terminates q hb) (found h)

theorem witness_lt_word {q : ℚ} (hb : |q| < 4) (hq : q ≠ 0) {w : Word}
    (hw : Reduced w) (hne : w ≠ []) (he : eval (q : ℝ) w = 1) :
    weight (witness q hb) < w.length := by
  obtain ⟨hn, ho, hl, _, hwt, hd, hp⟩ := extract_valid hq hw hne he
  exact (witness_minimal q hb (extract w)
    ((test_iff q _).mpr ⟨hn, ho, hl, hd, hp⟩)).trans_lt hwt

theorem witness_root (q : ℚ) (hb : |q| < 4) (u : ℂ) (hu : u^2 = -(q : ℂ)) :
    (K (witness q hb)).eval₂ (Int.castRingHom ℂ) u = 0 ∧
    (prevK (witness q hb)).eval₂ (Int.castRingHom ℂ) u =
      (-1 : ℂ)^((witness q hb).length / 2) := by
  obtain ⟨_, ho, _, hd, hp⟩ := witness_spec q hb
  exact poly_values (by omega) hd hp u hu

end LU.Continuant
