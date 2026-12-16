module

public import PaperIIChoicesOrder

@[expose] public section

namespace PaperII.Choices
noncomputable section


open Quota Columns Paths Filter Topology
variable {t u s p e m : ℕ}


def factor (t : ℕ) := (2:ℝ) ^ (7/(U (U t):ℝ))

theorem factor_ge (t : ℕ) : 1 ≤ factor t :=
  Real.one_le_rpow (by norm_num) (by positivity)

theorem factor_limit : Tendsto factor atTop (𝓝 1) := by
  have hh : Tendsto (fun t => (U (U t):ℝ)) atTop atTop := bigU.comp U_ge
  have hv := (tendsto_const_nhds (x:=(2:ℝ))).rpow (hh.const_div_atTop 7) (.inl (by norm_num))
  unfold factor
  simpa using hv

theorem overhead_bound (ht : 0 < t) :
    overhead (U t) ≤ factor t ^ (2*(U (U t))^2) := by
  have hu := U_pos t ht
  have hk := U_pos (U t) hu
  have h₁ : (U t:ℝ)+1 ≤ 2^(U (U t)) := by exact_mod_cast (bits_iff (Nat.succ_pos (U t)) (U (U t))).mp le_rfl
  have hh : (7/(U (U t):ℝ))*((2*U (U t)^2:ℕ):ℝ) = ((14*U (U t):ℕ):ℝ) := by
    push_cast
    field_simp
    ring
  rw [factor,← Real.rpow_mul_natCast (by norm_num),hh,Real.rpow_natCast]
  unfold overhead
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 9)
    (by norm_num : (0:ℝ) ≤ 32)).trans ?_
  rw [show (32:ℝ) = 2^5 by norm_num,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem product (ht : 2 ≤ t) (hr : Range t m) :
    Δ t ^ (2*m) ≤ Dval t m * factor t ^ (2*m) := by
  have hh := (min_order ht).trans hr.1
  have h₀ : 0 < t := by omega
  have hi (p : ℕ) (hp : p ∈ t.primeFactors) :=
    estimate hh hr.2 (prime_data hp).1.two_le (prime_data hp).2.1
      (exponent_limit (bits_bounds h₀).2.1 hp)
  have hx := Finset.prod_le_prod₀ (fun p hp => pow_nonneg
    (prime_rate _ _ (prime_data hp).2.1 (prime_data hp).1.two_le).positive.le _) hi
  rw [Finset.prod_pow,Finset.prod_mul_distrib,Finset.prod_const,← product_formula h₀
    (by omega : 2 ≤ m)] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (exact_gain h₀ (by omega)).2))
  apply (pow_le_pow_left₀ (zero_le_one.trans (overhead_one _)) (overhead_bound h₀) _).trans
  rw [← pow_mul,mul_assoc,mul_comm (U (U t)^2)]
  apply pow_le_pow_right₀ (factor_ge t)
  have hi' := hr.1
  unfold shortOrder omegaCount at hi'
  omega

end
end PaperII.Choices
