module

public import LUPlus.Continuant.Bound

@[expose] public section

/-!
# Exact rational parameter interval

The converse uses the sine bound alone and does not rely on non-freeness.
The zero parameter is handled by a separate five-term sequence.
-/
namespace LU.Continuant

theorem root_lt_two {u : ℂ} {ns : List ℤ} (hn : Nonzero ns)
    (hz : (K ns).eval₂ (Int.castRingHom ℂ) u = 0) : ‖u‖ < 2 := by
  have hθ : 0 < Real.pi / (ns.length + 1 : ℝ) := by positivity
  have hπ : Real.pi / (ns.length + 1 : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by simp)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ hθ
  rw [Real.cos_zero] at hcos
  linarith only [root_bound hn hz, hcos]

theorem small_of_root {q : ℚ} {u : ℂ} (hu : u^2 = -(q : ℂ)) {ns : List ℤ}
    (hn : Nonzero ns) (hz : (K ns).eval₂ (Int.castRingHom ℂ) u = 0) : |q| < 4 := by
  have h : ‖u‖^2 < (4 : ℝ) := by nlinarith [root_lt_two hn hz, norm_nonneg u]
  rw [← norm_pow, hu, norm_neg, Complex.norm_ratCast] at h
  exact_mod_cast h

/-- Exact membership test by the positive continuant over the rationals.
The condition on the previous value is retained even at q = 0. -/
theorem rational_test_iff (q : ℚ) :
    |q| < 4 ↔ ∃ ns : List ℤ, Nonzero ns ∧ ns.length % 2 = 1 ∧
      5 ≤ ns.length ∧ D q ns = 0 ∧ prevD q ns = 1 := by
  constructor
  · intro hb
    by_cases hq : q = 0
    · subst q
      refine ⟨[1,1,1,1,-2], by simp [Nonzero], by decide, by decide, ?_, ?_⟩
      all_goals
        rw [show ([1,1,1,1,-2] : List ℤ) = [] ++ [1] ++ [1] ++ [1] ++ [1] ++ [-2] from rfl]
        simp only [D_snoc, prevD_snoc, D_nil, prevD_nil]
        norm_num
    obtain ⟨ns, m, hn, hm, hl, _, _, hd, hp, _⟩ := odd_chebyshev q hq hb
    exact ⟨ns, hn, by omega, by omega, hd, hp⟩
  · rintro ⟨ns, hn, ho, _, hd, _⟩
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(q : ℂ)) (by decide : 0 < 2)
    have hl : ns.length = 2 * (ns.length / 2) + 1 := by omega
    exact small_of_root hu hn (K_root_of_D hl hd u hu)

/-- This form allows both square roots and makes no parity assumption
in the reverse direction. -/
theorem rational_root_iff (q : ℚ) (u : ℂ) (hu : u^2 = -(q : ℂ)) :
    |q| < 4 ↔ ∃ ns : List ℤ, Nonzero ns ∧
      (K ns).eval₂ (Int.castRingHom ℂ) u = 0 := by
  constructor
  · intro hb
    obtain ⟨ns, hn, ho, _, hd, _⟩ := (rational_test_iff q).mp hb
    have hl : ns.length = 2 * (ns.length / 2) + 1 := by omega
    exact ⟨ns, hn, K_root_of_D hl hd u hu⟩
  · rintro ⟨ns, hn, hz⟩
    exact small_of_root hu hn hz

/-- Number of maximal signed powers in a reduced word. -/
def syllableCount (w : Word) : ℕ := (powers w).length

theorem syllableCount_le {w : Word} (hw : Reduced w) :
    syllableCount w ≤ w.length := by
  cases w with
  | nil => simp [syllableCount, powers]
  | cons x t =>
    obtain ⟨n, ns, hpow, _, hn, hwt, _⟩ := compress_exact 0 x t hw
    rw [syllableCount, hpow, ← hwt]
    exact hn.length_le

theorem extract_lt_syllableCount {w : Word} (hw : Reduced w) (he : w ≠ []) :
    (extract w).length < syllableCount w := by
  cases w with
  | nil => contradiction
  | cons x t =>
    obtain ⟨n, ns, hpow, _⟩ := compress_exact 0 x t hw
    simp only [syllableCount, extract, hpow, List.tail_cons, List.length_cons]
    split
    · rw [List.length_dropLast]
      omega
    · omega

private theorem bound_of_cut {q : ℚ} {ns : List ℤ} (hn : Nonzero ns)
    (ho : ns.length % 2 = 1) (hl : 5 ≤ ns.length) (hd : D q ns = 0)
    {r : ℕ} (hr : ns.length < r) :
    6 ≤ r ∧ |(q : ℝ)| ≤ 4 * Real.cos (Real.pi / (r : ℝ)) ^ 2 := by
  refine ⟨by omega, ?_⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(q : ℂ)) (by decide : 0 < 2)
  have hlen : ns.length = 2 * (ns.length / 2) + 1 := by omega
  have hb := root_bound hn (K_root_of_D hlen hd u hu)
  have hle : (ns.length + 1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (by omega : ns.length + 1 ≤ r)
  have ht := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hle
  have hπ : Real.pi / (ns.length + 1 : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by simp)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ ht
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hcos (by norm_num))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb' 2
  rw [← norm_pow, hu, norm_neg, Complex.norm_ratCast] at hsq
  exact hsq.trans_eq (by ring)

/-- Every nonempty reduced relation has at least six syllables.
The bound uses the number of maximal powers, with no multiplicity. -/
theorem syllable_bound {q : ℚ} (hq : q ≠ 0) {w : Word} (hw : Reduced w)
    (hne : w ≠ []) (he : eval (q : ℝ) w = 1) :
    6 ≤ syllableCount w ∧
      |(q : ℝ)| ≤ 4 * Real.cos (Real.pi / (syllableCount w : ℝ)) ^ 2 := by
  obtain ⟨hn, ho, hl, _, _, hd, _⟩ := extract_valid hq hw hne he
  exact bound_of_cut hn ho hl hd (extract_lt_syllableCount hw hne)

/-- The bound also holds for the uncompressed length. -/
theorem word_length_bound {q : ℚ} (hq : q ≠ 0) {w : Word} (hw : Reduced w)
    (hne : w ≠ []) (he : eval (q : ℝ) w = 1) :
    6 ≤ w.length ∧ |(q : ℝ)| ≤ 4 * Real.cos (Real.pi / (w.length : ℝ)) ^ 2 := by
  obtain ⟨hn, ho, hl, _, _, hd, _⟩ := extract_valid hq hw hne he
  exact bound_of_cut hn ho hl hd
    ((extract_lt_syllableCount hw hne).trans_le (syllableCount_le hw))

end LU.Continuant
