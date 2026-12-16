module

public import PaperIIDilation

@[expose] public section

namespace PaperII.Quota
open Filter Finset Paths Columns
noncomputable section

theorem prime_factor_le {p t : ℕ} (hp : p ∈ t.primeFactors) :
    rate (t.factorization p) p ≤ Δ t := by
  rw [← prod_singleton (f:=fun x => rate (t.factorization x) x) p]
  refine prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.mpr hp) ?_ ?_
  · intro q hq
    obtain rfl := mem_singleton.mp hq
    exact (prime_rate _ _ (prime_data hp).2.1 (prime_data hp).1.two_le).positive.le
  intro q hq _
  exact (prime_rate _ _ (prime_data hq).2.1 (prime_data hq).1.two_le).growth.le

theorem gain_liminf {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, 2-ε ≤ Δ t := by
  obtain ⟨P,hP⟩ := exists_nat_gt (2/ε)
  have hP₀ : 0 < (P:ℝ) := lt_trans (by positivity) hP
  have hP' : 0 < P := by exact_mod_cast hP₀
  filter_upwards [eventually_gt_atTop ((P^2)^P)] with t ht
  have ht' : 0 < t := lt_trans (by positivity) ht
  by_contra! hh
  have hb (p : ℕ) (hp : p ∈ t.primeFactors) : p < P ∧ t.factorization p ≤ 2 := by
    obtain ⟨h₁,h₂,_⟩ := prime_data hp
    have hr := prime_rate _ _ h₂ h₁.two_le
    have h₃ := (rate_window h₂ h₁.two_le).1.trans_le (prime_factor_le hp)
    have h₄ : 1 ≤ (t.factorization p:ℝ) := by exact_mod_cast h₂
    have h₅ : 2*(1-(p:ℝ)⁻¹) < 2-ε :=
      (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ (t.factorization p:ℝ)+1) hr.fpos.le).trans_lt (h₃.trans hh)
    have h₆ : (t.factorization p+1:ℝ)*(1/2) < 2 :=
      (mul_le_mul_of_nonneg_left hr.half (by positivity)).trans_lt
        ((h₃.trans hh).trans (by linarith))
    constructor
    · have hpp : (0:ℝ) < p := by exact_mod_cast h₁.pos
      have he' : ε < 2/(p:ℝ) := by rw [div_eq_mul_inv]; linarith
      exact_mod_cast ((lt_div_iff₀ hpp).mp he' |>.trans ((div_lt_iff₀ he).mp hP) |>
        fun h => lt_of_mul_lt_mul_left (by rwa [mul_comm (P:ℝ)] at h : ε*p < ε*P) he.le)
    have h₇ : (t.factorization p:ℝ) < 3 := by linarith
    have h₈ : t.factorization p < 3 := by exact_mod_cast h₇
    omega
  have hc : #t.primeFactors ≤ P := by
    rw [← card_range P]
    exact card_le_card (fun p hp => mem_range.mpr (hb p hp).1)
  apply ht.not_ge
  calc
    t = ∏ p ∈ t.primeFactors, p^t.factorization p := (factor ht').symm
    _ ≤ ∏ _p ∈ t.primeFactors, P^2 := by
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p hp
      exact (Nat.pow_le_pow_left (hb p hp).1.le _).trans
        (Nat.pow_le_pow_right hP' (hb p hp).2)
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by positivity) hc

theorem X_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, s < 4*t → scaleX s t ≤ (1+ε)*Real.sqrt t := by
  filter_upwards [gain_liminf he] with t ht
  intro s hs
  have hd := gain_one t
  have h1 : 2 ≤ (1+ε)*Δ t := by nlinarith
  have h2 : Real.sqrt s ≤ 2*Real.sqrt t := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact_mod_cast hs.le
  rw [scaleX,div_le_iff₀ (by linarith : 0 < Δ t)]
  linarith only [h2,mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (t:ℝ))]

end
end PaperII.Quota
