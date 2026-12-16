module

public import PaperIIChoicesLog

@[expose] public section

namespace PaperII.Choices
noncomputable section


open Quota Real

def signTerm (y : ℝ) := y/(1-y)+log (1-y)-(log 2)^2

variable {y : ℝ}

theorem constant_deriv (hy : 0 < y) (hu : y < 1) :
    HasDerivAt constant (signTerm y / (2*y^2*log 2)) y := by
  have he : 0 < 1-y := by linarith
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hf : constant = fun x : ℝ => (-log (1-x)/log 2+log 2)/(2*x) := by
    funext x
    rw [constant,stretch,L,logb,one_div,log_inv]
  rw [hf]
  have hh := ((((((hasDerivAt_id' y).const_sub (1:ℝ)).log he.ne').neg).div_const (log 2)).add_const
    (log 2)).div ((hasDerivAt_id' y).const_mul 2) (by positivity)
  refine hh.congr_deriv ?_
  unfold signTerm
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem sign_deriv (hu : y < 1) :
    HasDerivAt signTerm (y/(1-y)^2) y := by
  have he : 0 < 1-y := by linarith
  have hh := (hasDerivAt_id' y).const_sub (1:ℝ)
  refine ((((hasDerivAt_id' y).div hh he.ne').add (hh.log he.ne')).sub_const
    ((log 2)^2)).congr_deriv ?_
  field_simp
  ring

theorem increasing : StrictMonoOn signTerm (Set.Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro y hy
    exact (sign_deriv hy.2).continuousAt.continuousWithinAt
  intro y hy
  have hh := interior_subset hy
  rw [(sign_deriv hh.2).deriv]
  exact div_pos hh.1 (sq_pos_of_pos (sub_pos.mpr hh.2))

theorem sign_rule (hy : 0 < y) (hu : y < 1) :
    (deriv constant y < 0 ↔ signTerm y < 0) ∧ (deriv constant y = 0 ↔ signTerm y = 0) ∧
    (0 < deriv constant y ↔ 0 < signTerm y) := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hd : 0 < 2*y^2*log 2 := by positivity
  rw [(constant_deriv hy hu).deriv,div_lt_iff₀ hd,lt_div_iff₀ hd,
    div_eq_zero_iff,zero_mul,or_iff_left hd.ne']
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end
end PaperII.Choices
