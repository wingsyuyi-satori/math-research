module

public import PaperIISizes

@[expose] public section

namespace PaperII.Quota
open Columns
noncomputable section

variable {s t : ℕ} {y : ℝ}

theorem relative_le (hs : 0 < s) (ht : 0 < t) (hst : s < 4*t) :
    relative t*(U t:ℝ) ≤ gain (U t) (bits s) (tau₀ t) := by
  have hu := U_pos _ ht
  have ha : bits s ≤ U t + 2 := (bits_iff hs _).mpr (by
    rw [pow_add]
    have hu' : t ≤ 2^(U t) := (bits_bounds ht).2.1
    omega)
  have hb : L (↑(1+bits s:ℕ)) ≤ L (U t+3) := by
    have he := log_nat (by omega : 0 < 1+bits s) (by omega : 1+bits s ≤ U t+3)
    push_cast at he ⊢
    exact he
  have hc := tau_pos ht
  have hd : (bits ((1+bits s)*tau₀ t):ℝ) ≤ L (U t+3)+L (tau₀ t)+1 := by
    apply (Nat.ceil_lt_add_one (log_nonneg (show 0 < (1+bits s)*tau₀ t by positivity))).le.trans
    rw [log_mul (by positivity) hc]
    linarith
  have he : U t ≤ gain (U t) (bits s) (tau₀ t) + 2*bits ((1+bits s)*tau₀ t) := by
    unfold gain
    omega
  have hf : (U t:ℝ) ≤ gain (U t) (bits s) (tau₀ t) + 2*(bits ((1+bits s)*tau₀ t):ℝ) :=
    by exact_mod_cast he
  rw [relative,sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [hf,hd]

theorem tau_cap {M : ℕ} (h : Inputs s t M y) (hr : 0 < relative t) :
    (setup s t M y).τ ≤ cap t := by
  have ht := h.denominator
  have hu := U_pos t ht
  have hg := relative_le h.numerator ht h.range
  change (2*(U t:ℝ)+1)/(gain (U t) (bits s) (tau₀ t):ℝ)+1/(U t:ℝ) ≤ _
  unfold cap
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ (2*(U t:ℝ)+1)/(relative t*U t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hg
    _ = (2+1/(U t:ℝ))/relative t := by field_simp

end
end PaperII.Quota
