import SignedNL.LogValues
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds

/-! An independent bound for Euler's constant plus log(2π).
The corrected harmonic approximants increase to Euler's constant. -/
namespace SignedNL
open Real Filter LogCertificate
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def correction (x : ℝ) := -(1/(2*x))+1/(12*x^2)-1/(120*x^4)

private theorem log_step {x : ℝ} (hx : 0 < x) :
    log (x+1)-log x ≤ 1/(x+1)+correction (x+1)-correction x := by
  let z := 1/(2*x+1)
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z < 1 := (div_lt_one (by positivity : (0:ℝ)<2*x+1)).mpr (by linarith)
  have hu := log_div_le_sum_range_add hz hz' 3
  have rat : (1+z)/(1-z) = (x+1)/x := by
    have hn : 1-z ≠ 0 := by linarith
    rw [div_eq_div_iff hn hx.ne']
    dsimp only [z]
    field_simp
    ring
  have de : 1-z^2 = 4*x*(x+1)/(2*x+1)^2 := by
    dsimp only [z]
    field_simp
    ring
  rw [rat,log_div (by positivity) hx.ne', de] at hu
  norm_num [Finset.sum_range_succ] at hu
  let M := 2*(z+z^3/3+z^5/5+z^7/(4*x*(x+1)/(2*x+1)^2))
  have hm : log (x+1)-log x ≤ M := by unfold M; linarith only [hu]
  have eq : 1/(x+1)+correction (x+1)-correction x - M =
      (40*x^6+120*x^5+182*x^4+164*x^3+76*x^2+14*x+1)/
        (120*x^4*(x+1)^4*(2*x+1)^5) := by
    dsimp only [M,z,correction]
    field_simp
    ring
  exact hm.trans (sub_nonneg.mp (by rw [eq]; positivity))

def gammaApprox (n : ℕ) := (harmonic n:ℝ)-log (n:ℝ)+correction n

private theorem step (n : ℕ) (h : 0 < n) : gammaApprox n ≤ gammaApprox (n+1) := by
  have hh := log_step (show 0 < (n:ℝ) by exact_mod_cast h)
  simp only [gammaApprox,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_add,Nat.cast_one,Rat.cast_one]
  rw [one_div] at hh
  linarith only [hh]

private theorem lim : Tendsto gammaApprox atTop (nhds eulerMascheroniConstant) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have he : Tendsto (fun n : ℕ => correction (n:ℝ)) atTop (nhds 0) := by
    simp only [correction,one_div,mul_inv_rev]
    simpa using ((((ht.mul_const ((2:ℝ)⁻¹)).neg).add
      ((ht.pow 2).mul_const ((12:ℝ)⁻¹))).sub ((ht.pow 4).mul_const ((120:ℝ)⁻¹)))
  unfold gammaApprox
  simpa only [add_zero] using tendsto_harmonic_sub_log.add he

theorem gamma_lower : 0.57721566 < eulerMascheroniConstant := by
  have ge : gammaApprox 16 ≤ eulerMascheroniConstant := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop 16] with n hn
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (step n (by omega))
  have he : log (16:ℝ) = 4*log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]; norm_num
  have h16 : harmonic 16 = 2436559/720720 := by
    norm_num [harmonic_succ, harmonic_zero]
  norm_num [gammaApprox, h16, correction] at ge
  linarith only [ge,he,log_2.2]

theorem gamma_pi : 2.41509272 ≤ eulerMascheroniConstant + log (2*π) := by
  have h := scaled (p:=1141592653) (q:=5141592653) (b:=22579135255081) 2
    (6.283185306) (by norm_num) (by decide) (by decide) (by decide +kernel) (by norm_num)
  have ht := log_le_log (by norm_num : (0:ℝ)<6.283185306)
    (show (6.283185306:ℝ) ≤ 2*π by linarith only [pi_gt_d20])
  norm_num at h ht
  linarith only [h.1,ht,gamma_lower,log_2.1]

end
end SignedNL
