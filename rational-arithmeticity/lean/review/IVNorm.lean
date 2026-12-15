module

public import IVStatement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Elementary checks on the language of Theorem B

These equivalences use Mathlib alone. They identify nilpotence with the
trace condition, and unbounded p-adic entry norms with denominator growth.
-/

namespace PaperIV.Statement

theorem nilpotent_iff (u : SL) :
    IsNilpotent (u.val - 1) ↔ u.val.trace = 2 := by
  constructor
  · intro h
    have ht := (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero
    simpa [Matrix.trace_sub, Matrix.trace_one, sub_eq_zero] using ht
  intro ht
  have hd := u.property
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  refine ⟨2, ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination u.val 0 0 * ht - hd
  · linear_combination u.val 0 1 * ht
  · linear_combination u.val 1 0 * ht
  · linear_combination u.val 1 1 * ht - hd

private theorem den_threshold {p : ℕ} [Fact p.Prime] (x : ℚ) (k : ℕ) :
    p^k ∣ x.den ↔ (p : ℚ)^k ≤ (padicNorm p x.den)⁻¹ := by
  have hn : 0 < padicNorm p x.den :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero (by exact_mod_cast x.den_ne_zero)).symm
  have hp : 0 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← Int.natCast_dvd_natCast, padicNorm.dvd_iff_norm_le, Int.cast_natCast,
    zpow_neg, zpow_natCast, le_inv_comm₀ hn (pow_pos hp _)]

private theorem norm_of_dvd {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hd : p ∣ x.den) :
    padicNorm p x = (padicNorm p x.den)⁻¹ := by
  have hn : ¬ (p : ℤ) ∣ x.num := by
    rw [Int.natCast_dvd]
    exact fun h => Nat.not_coprime_of_dvd_of_dvd hp.out.one_lt h hd x.reduced
  nth_rw 1 [← x.num_div_den, padicNorm.div, (padicNorm.int_eq_one_iff _).mpr hn, one_div]

theorem norm_iff (G : Subgroup SL) (p : ℕ) (hp : p.Prime) :
    (∀ B : ℚ, ∃ g ∈ G, ∃ i j, B < padicNorm p (g.val i j)) ↔
      ∀ k : ℕ, ∃ g ∈ G, ∃ i j, p^k ∣ (g.val i j).den := by
  let : Fact p.Prime := ⟨hp⟩
  have hp' : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  constructor
  · intro h k
    obtain ⟨g, hg, i, j, hB⟩ := h ((p : ℚ)^k)
    refine ⟨g, hg, i, j, (den_threshold _ k).mpr ?_⟩
    let x := g.val i j
    have hD : 0 ≤ padicNorm p x.den := padicNorm.nonneg _
    apply hB.le.trans
    change padicNorm p x ≤ (padicNorm p x.den)⁻¹
    nth_rw 1 [← x.num_div_den, padicNorm.div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hD) (padicNorm.of_int _)
  intro h B
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hp'
  obtain ⟨g, hg, i, j, hd⟩ := h (n+1)
  have hv : p ∣ (g.val i j).den := (dvd_pow_self p (Nat.succ_ne_zero n)).trans hd
  refine ⟨g, hg, i, j, ?_⟩
  rw [norm_of_dvd hv]
  exact hn.trans_le ((den_threshold _ n).mp ((pow_dvd_pow p (Nat.le_succ n)).trans hd))

end PaperIV.Statement
