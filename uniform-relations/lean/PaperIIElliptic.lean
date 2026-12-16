module

public import PaperIISpin

@[expose] public section

namespace PaperII.Start
open LU Real Blocks
noncomputable section

theorem elliptic {q : ℝ} (hq : 0 < q) (hq' : q < 4)
    {h : ℕ} (hh : 80 ≤ h*√(4-q)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ h ∧
      Small (7/6) (scale (√q) (P q ^ m)) ∧ Small (7/6) (scale (√q) (Q q ^ m)) := by
  let θ := arccos (1-q/2)
  let r := √q
  let d := √(4-q)
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hr' : r^2 = q := Real.sq_sqrt hq.le
  have hd' : d^2 = 4-q := Real.sq_sqrt (by linarith)
  have hc : cos θ = 1-q/2 := Real.cos_arccos (by linarith) (by linarith)
  have hs : sin θ = r*d/2 := by
    rw [show θ = arccos (1-q/2) from rfl,Real.sin_arccos]
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    linear_combination (d^2/4)*hr' + (q/4)*hd'
  have hn : (2/d)^2-(r/d)^2 = 1 := by
    field_simp
    linarith
  have hp : 0 < h := by
    by_contra! h0
    norm_num [Nat.eq_zero_of_le_zero h0] at hh
  obtain ⟨m,hm,hm',ha⟩ := near θ hp
  have hb : (|r/d|+|(2:ℝ)/d|)*|sin (m*θ)| ≤ 1/6 := by
    rw [abs_of_pos (by positivity : 0 < r/d),abs_of_pos (by positivity : 0 < (2:ℝ)/d)]
    have ht : r ≤ 2 := by nlinarith
    have hg : 4*|sin (m*θ)| ≤ d/6 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < h by positivity)
      change 80 ≤ (h:ℝ)*d at hh
      linarith
    field_simp
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (sin (m*θ)))]
  have hP : scale r (P q) = spin (r/d) (2/d) θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scale,P,A,adj,B,Matrix.mul_apply,Fin.sum_univ_two,spin,hc,hs] <;>
      field_simp <;> nlinarith
  have hQ : scale r (Q q) = spin (-(r/d)) (2/d) θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scale,Q,A,adj,B,Matrix.mul_apply,Fin.sum_univ_two,spin,hc,hs] <;>
      field_simp <;> nlinarith
  refine ⟨m,hm,hm',?_,?_⟩
  · rw [scale_pow hr,hP,spin_pow hn]
    exact spin_small hb
  rw [scale_pow hr,hQ,spin_pow (show (2/d)^2-(-(r/d))^2 = 1 by simpa using hn)]
  exact spin_small (by rwa [abs_neg])

end
end PaperII.Start
