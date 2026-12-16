module

public import PaperIIAlphabet

@[expose] public section

namespace PaperII.Start
open LU Real Blocks
noncomputable section

theorem entry {r : ℝ} {X : Mat} (h : Small r X) (i j : Fin 2) : |X i j| ≤ r := by
  fin_cases i <;> simp <;> linarith only [h j,abs_nonneg (X 0 j),abs_nonneg (X 1 j)]

theorem recover {t r B : ℝ} {X : Mat} (hr : 0 < r) (hr' : r ≤ 2)
    (ht : 1 ≤ t) (htr : 1 ≤ t*r) (h : Small B (scale r X)) :
    ∀ i j, 2*|X i j| ≤ 4*t*B := by
  have h1 := entry h 0 0
  have h2 := entry h 0 1
  have h3 := entry h 1 0
  have h4 := entry h 1 1
  simp [scale,abs_mul,abs_div,abs_of_pos hr] at h1 h2 h3 h4
  rw [div_le_iff₀ hr] at h3
  have hh := h.pos
  have hg := le_mul_of_one_le_left hh ht
  intro i j
  fin_cases i <;> fin_cases j <;> simp
  · linarith
  · linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ t by linarith),
      mul_le_mul_of_nonneg_right htr (abs_nonneg (X 0 1))]
  · linarith [mul_le_mul_of_nonneg_left hr' hh]
  linarith

theorem dyadic {t u n w : ℕ} (ht : t ≤ 2^u) (hw : n + 2*u + 8 ≤ 4*w) :
    4*√(t:ℝ)*((7/6:ℝ)^n) ≤ (2:ℝ)^w := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  have he : (t:ℝ) ≤ 2^u := by exact_mod_cast ht
  calc
    _ = (2:ℝ)^8*(t:ℝ)^2*((7/6:ℝ)^4)^n := by
      rw [mul_pow,mul_pow,pow_right_comm (7/6:ℝ) n 4,show (√(t:ℝ))^4 = (t:ℝ)^2 by
        rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity)]]
      norm_num
    _ ≤ (2:ℝ)^8*((2:ℝ)^u)^2*2^n := by
      gcongr; norm_num
    _ = (2:ℝ)^(n+2*u+8) := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega
    _ ≤ _ := by rw [← pow_mul,mul_comm w]; gcongr; norm_num

theorem raw {s t u h w : ℕ} (hs : 0 < s) (ht : 0 < t) (hu : t ≤ 2^u)
    (hq : (s:ℝ)/t < 4) (hh : 80 ≤ h*√(4-(s:ℝ)/t)) (r : ℕ)
    (hw : r + 2*u + 8 ≤ 4*w) :
    ∃ D : Finset Word, D.card = 2^r ∧ ∀ x ∈ D,
      Reduced x ∧ x.length ≤ 2*h*r ∧ Bound (2^w) (eval ((s:ℝ)/t) x) := by
  have hp : (0:ℝ) < s/t := by positivity
  obtain ⟨D,hD,hd⟩ := alphabet_bound hp hq hh r
  refine ⟨D,hD,?_⟩
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hd x hx
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hb : 1 ≤ √(t:ℝ)*√((s:ℝ)/t) := by
    rw [← Real.sqrt_mul (by positivity),mul_div_cancel₀ _ (by positivity : (t:ℝ) ≠ 0)]
    simpa using Real.sqrt_le_sqrt hs'
  have hr : √((s:ℝ)/t) ≤ 2 := by nlinarith [Real.sq_sqrt hp.le]
  refine ⟨h1,h2,fun i j => ?_⟩
  push_cast
  exact (recover (Real.sqrt_pos.mpr hp) hr (by simpa using Real.sqrt_le_sqrt ht')
    hb h3 i j).trans (dyadic hu hw)

end
end PaperII.Start
