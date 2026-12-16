module

public import PaperIIGlobal
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

namespace PaperII.Quota
open Paths Columns Finset
noncomputable section

def tau₀ (t : ℕ) := t.divisors.card
def Δ (t : ℕ) := ∏ p ∈ t.primeFactors, rate (t.factorization p) p

variable {t e p M : ℕ}

theorem rate_window (he : 0 < e) (hp : 2 ≤ p) :
    (e+1:ℝ)*(1-(p:ℝ)⁻¹) < rate e p ∧ rate e p < e+1 ∧ 1 < rate e p := by
  let ρ := rate e p
  have r := prime_rate e p he hp
  have h₁ := r.root
  have h₂ := r.growth
  have hb := r.bpos
  have h₃ : 1 < ((e:ℝ)+1)*ρ := by
    unfold ρ
    nlinarith [Nat.cast_nonneg (α:=ℝ) e]
  refine ⟨?_,?_,h₂⟩
  · apply lt_of_mul_lt_mul_right _ r.positive.le
    linarith only [h₁,hb]
  apply lt_of_mul_lt_mul_right _ r.positive.le
  have h₄ := mul_lt_mul_of_pos_right h₃ hb
  unfold ρ at h₄
  linarith only [h₁,h₄]

theorem tau_prod (ht : 0 < t) :
    (tau₀ t:ℝ) = ∏ p ∈ t.primeFactors, (t.factorization p+1:ℝ) := by
  rw [tau₀,Nat.card_divisors ht.ne']
  push_cast
  rfl

theorem gain_one (t : ℕ) : 1 ≤ Δ t := by
  conv_lhs => rw [← Finset.prod_const_one (s:=t.primeFactors)]
  apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := prime_data hp
  exact (prime_rate _ _ h₂ h₁.two_le).growth.le

theorem gain_le (ht : 0 < t) : Δ t ≤ tau₀ t := by
  rw [tau_prod ht]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,_⟩ := prime_data hp
    exact (prime_rate _ _ h₂ h₁.two_le).positive.le
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := prime_data hp
  exact (rate_window h₂ h₁.two_le).2.1.le

theorem gain_lower (ht : 0 < t) :
    (tau₀ t:ℝ)*(∏ p ∈ t.primeFactors, (1-(p:ℝ)⁻¹)) ≤ Δ t := by
  rw [tau_prod ht,← prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,_⟩ := prime_data hp
    exact mul_nonneg (by positivity) (prime_rate _ _ h₂ h₁.two_le).fpos.le
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := prime_data hp
  exact (rate_window h₂ h₁.two_le).1.le

theorem tau_pos (ht : 0 < t) : 0 < tau₀ t := by
  have h := (gain_one t).trans (gain_le ht)
  exact_mod_cast h

theorem product_le (ht : 0 < t) (hM : 2 ≤ M) : Dval t M ≤ (Δ t)^(2*M) := by
  rw [product_formula ht hM,Δ,← prod_pow]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,_⟩ := prime_data hp
    have h := prime_rate _ _ h₂ h₁.two_le
    exact W_nonneg h.fpos.le h.bpos.le _ _
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := prime_data hp
  exact upper_return (prime_rate _ _ h₂ h₁.two_le) _

theorem b_lower {b s : ℕ} (ht : 0 < t) (hM : 2 ≤ M)
    (hb : (s:ℝ)^M ≤ (b:ℝ)^(2*M) * Dval t M) :
    s ≤ (b:ℝ)^2 * (tau₀ t:ℝ)^2 := by
  apply le_of_pow_le_pow_left₀ (show M ≠ 0 by omega) (by positivity)
  rw [mul_pow,← pow_mul,← pow_mul]
  exact hb.trans (mul_le_mul_of_nonneg_left ((product_le ht hM).trans
    (pow_le_pow_left₀ (zero_le_one.trans (gain_one t)) (gain_le ht) _)) (by positivity))

end
end PaperII.Quota
