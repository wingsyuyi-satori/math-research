module

public import LUPlus.Squares.SumQuadratic
import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# Two bounded checks for the quadratic in e

In the middle range the leading term dominates when |e| is at least
1000. At the outer end k is determined by j, and one small modulus
already obstructs each candidate. Both checks use kernel reduction.
-/

namespace LU.Squares

private def shortOdds (b : ℕ) : List ℤ :=
  (List.range b).map fun (i : ℕ) => 2 * (i : ℤ) + 1 - (b : ℤ)

private theorem mem_shortOdds {b : ℕ} {i : ℤ} (hb : b % 2 = 0)
    (hi : i % 2 = 1) (hl : |i| < (b : ℤ)) : i ∈ shortOdds b := by
  have hr := abs_lt.mp hl
  unfold shortOdds
  apply List.mem_map.mpr
  refine ⟨((i + (b : ℤ)) / 2).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem middle_check :
    ∀ j ∈ shortOdds 20, ∀ k ∈ shortOdds 200,
      1000 * |sumB j k| + sumA j k < 1000000 * |sumC j k| := by
  decide +kernel

private def outerOdds : List ℤ :=
  ((List.range 38).map fun (i : ℕ) => 13 + 2 * (i : ℤ)) ++
  ((List.range 38).map fun (i : ℕ) => -(13 + 2 * (i : ℤ)))

private def outerK (j : ℤ) : ℤ := ((j - 2) ^ 2 + 3) / 4

set_option maxHeartbeats 2000000 in
private theorem outer_check :
    ∀ j ∈ outerOdds, ∃ q ∈ ([3, 5, 7, 11, 13, 16, 23, 29] : List ℕ), 0 < q ∧
      ∀ u ∈ List.range q, (sumA j (outerK j) + sumB j (outerK j) * (u : ℤ) +
        sumC j (outerK j) * (u : ℤ) ^ 2) % (q : ℤ) ≠ 0 := by
  decide +kernel

private theorem dominates (A B C e : ℤ) (ha : 0 ≤ A) (he : 1000 ≤ |e|)
    (hd : 1000 * |B| + A < 1000000 * |C|) (hq : A + B * e + C * e ^ 2 = 0) :
    False := by
  have h₁ := abs_add_le A (B * e)
  have h₂ : A + B * e = -(C * e ^ 2) := by linarith only [hq]
  rw [h₂, abs_neg, abs_mul, abs_pow, abs_of_nonneg ha, abs_mul] at h₁
  have h₃ : 0 < 1000 * |C| - |B| := by omega
  have h₄ := mul_le_mul_of_nonneg_right he (abs_nonneg C)
  have h₅ := mul_le_mul_of_nonneg_right he h₃.le
  have h₆ := mul_le_mul_of_nonneg_right h₄ (abs_nonneg e)
  linarith only [h₁, h₅, h₆, hd]

private theorem mem_outerOdds {j : ℤ} (ho : j % 2 = 1)
    (hlo : 13 ≤ |j|) (hhi : |j| < 89) : j ∈ outerOdds := by
  have h := abs_lt.mp hhi
  unfold outerOdds
  apply List.mem_append.mpr
  rcases le_abs.mp hlo with h' | h'
  · left
    apply List.mem_map.mpr
    refine ⟨((j - 13) / 2).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
  · right
    apply List.mem_map.mpr
    refine ⟨((-j - 13) / 2).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

private theorem modular_obstruction (A B C e : ℤ) (q : ℕ) (hq : 0 < q)
    (hc : ∀ u ∈ List.range q,
      (A + B * (u : ℤ) + C * (u : ℤ) ^ 2) % (q : ℤ) ≠ 0)
    (he : A + B * e + C * e ^ 2 = 0) : False := by
  let u := (e % (q : ℤ)).toNat
  have hq' : (0 : ℤ) < q := by omega
  have hu : (u : ℤ) = e % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hm : (u : ℤ) ≡ e [ZMOD (q : ℤ)] := by
    rw [hu]
    exact Int.emod_emod _ _
  have hr : u ∈ List.range q := List.mem_range.mpr (by
    have h := Int.emod_lt_of_pos e hq'
    omega)
  have hh := ((Int.ModEq.refl A).add ((Int.ModEq.refl B).mul hm)).add
    ((Int.ModEq.refl C).mul (hm.pow 2))
  rw [he] at hh
  exact hc u hr (Int.emod_eq_zero_of_dvd (Int.modEq_zero_iff_dvd.mp hh))

namespace SumData

variable {n e m P t j k : ℤ} (h : SumData n e m P t j k)
include h

theorem exclude_middle (he : 1000 ≤ |e|) (hj : |j| < 20) (hk : |k| < 200) : False := by
  have mj := mem_shortOdds (b := 20) (by decide) h.hjodd hj
  have mk := mem_shortOdds (b := 200) (by decide) h.hkodd hk
  exact dominates _ _ _ _ (sq_nonneg _) he (middle_check j mj k mk) h.quadratic

theorem exclude_outer (hlo : 13 ≤ |j|) (hhi : |j| < 89)
    (hgap : 4 * k - (j - 2) ^ 2 = 3) : False := by
  have hk : k = outerK j := by unfold outerK; omega
  obtain ⟨q, _, hq, hc⟩ := outer_check j (mem_outerOdds h.hjodd hlo hhi)
  have he := h.quadratic
  rw [hk] at he
  exact modular_obstruction _ _ _ _ q hq hc he

end SumData

end LU.Squares
