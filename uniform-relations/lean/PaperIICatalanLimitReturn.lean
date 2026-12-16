module

public import PaperIICatalanLimitBallot
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

@[expose] public section

namespace PaperII.CatalanLimit
noncomputable section


open Columns Filter Topology

theorem closed (m : ℕ) :
    walks (2*m) 0 = ((2*m).choose m:ℝ)/(m+1) := by
  have he := Nat.add_one_mul_choose_eq (2*m) m
  rw [Nat.choose_succ_succ] at he
  have hh : (2*(m:ℝ)+1)*((2*m).choose m:ℝ) =
      (((2*m).choose m:ℝ) + (2*m).choose (m+1))*(m+1) := by exact_mod_cast he
  rw [ballot (2*m) 0 m (by omega),zero_add,eq_div_iff (by positivity)]
  linarith only [hh]

theorem count (m : ℕ) : walks (2*m) 0 = catalan m := by
  rw [closed,div_eq_iff (by positivity),mul_comm (catalan m:ℝ)]
  exact_mod_cast (succ_mul_catalan_eq_centralBinom m).symm

theorem power_lt {m : ℕ} (hm : 0 < m) : catalan m < 2^(2*m) := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans_lt (Nat.choose_lt_two_pow (2*m) m (by omega))

theorem below {m : ℕ} (hm : 0 < m) :
    (catalan m:ℝ)^(1/((2*m:ℕ):ℝ)) < 2 := by
  have hd : 0 < ((2*m:ℕ):ℝ) := by positivity
  have hl : (catalan m:ℝ) < (2:ℝ)^(2*m) := by exact_mod_cast power_lt hm
  have hh := Real.rpow_lt_rpow (Nat.cast_nonneg _) hl (one_div_pos.mpr hd)
  rwa [← Real.rpow_natCast_mul (by norm_num),one_div,mul_inv_cancel₀ hd.ne',
    Real.rpow_one,← one_div] at hh

end
end PaperII.CatalanLimit
