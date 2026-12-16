module

public import PaperIIPrimeLoss

@[expose] public section

namespace PaperII.Quota
open Finset Columns Paths
noncomputable section

def order (u : ℕ) := u^2+2
def overhead (u : ℕ) := 32*((u:ℝ)+1)^9
def dilation (u : ℕ) := (overhead u)^(1/(u:ℝ))
def scaleX (s t : ℕ) := Real.sqrt s / Δ t

variable {p e u t s : ℕ}

theorem overhead_one (u : ℕ) : 1 ≤ overhead u := by
  unfold overhead
  have h : 1 ≤ ((u:ℝ)+1)^9 := one_le_pow₀ (by simp)
  linarith

theorem dilation_ge (u : ℕ) : 1 ≤ dilation u :=
  Real.one_le_rpow (overhead_one u) (by positivity)

theorem local_error (hp : 2 ≤ p) (he : 0 < e) (hu : e ≤ u) :
    rate e p ^ (2*order u) ≤ localW p e (order u)*overhead u := by
  let n := 2*order u-4
  let ρ := rate e p
  let f := 1-(p:ℝ)⁻¹
  have ho : 3 ≤ order u := by unfold order; nlinarith
  have hn : n = 2*u^2 := by unfold n order; omega
  have hn' : (n:ℝ) = 2*(u:ℝ)^2 := by exact_mod_cast hn
  have hn₀ : 0 < n := by unfold n; omega
  have hr := prime_rate e p he hp
  have hf : 1 ≤ 4*f^2 := by have hh : 1/2 ≤ f := hr.half; nlinarith
  have hρ : 0 < ρ := hr.positive
  have hw : 0 ≤ localW p e (order u) := W_nonneg hr.fpos.le hr.bpos.le _ _
  have h₁ : f^2*ρ^n ≤ localW p e (order u)*(2*(n:ℝ)*((n:ℝ)*e+1)) :=
    (div_le_iff₀ (by positivity)).mp (growth p e (order u) hp he ho).1
  have he' : (e:ℝ) ≤ u := by exact_mod_cast hu
  have hu' := Nat.cast_nonneg (α:=ℝ) u
  have hρ' : ρ ≤ (u:ℝ)+1 := (rate_window he hp).2.1.le.trans (by linarith)
  have h₂ : (n:ℝ) ≤ 2*((u:ℝ)+1)^2 := by nlinarith
  have h₃ : (n:ℝ)*e+1 ≤ 2*((u:ℝ)+1)^3 := by
    rw [hn']
    nlinarith [mul_le_mul_of_nonneg_left he' (sq_nonneg (u:ℝ))]
  calc
    _ = ρ^n * ρ^4 := by rw [← pow_add,show n+4 = 2*order u by unfold n; omega]
    _ ≤ 4*(f^2*ρ^n)*ρ^4 := by
       apply mul_le_mul_of_nonneg_right _ (by positivity)
       rw [← mul_assoc]
       exact le_mul_of_one_le_left (by positivity) hf
    _ ≤ 4*(localW p e (order u)*(2*(2*((u:ℝ)+1)^2)*(2*((u:ℝ)+1)^3)))*((u:ℝ)+1)^4 := by
       apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
         (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ ρ^4)).trans
       gcongr
    _ = _ := by unfold overhead; ring

theorem gain_product (ht : 0 < t) (hu : t ≤ 2^u) :
    (Δ t)^(2*order u) ≤ Dval t (order u) * overhead u ^ u := by
  have hm : 2 ≤ order u := by unfold order; omega
  have hh (p : ℕ) (hp : p ∈ t.primeFactors) :=
    local_error (prime_data hp).1.two_le (prime_data hp).2.1 (exponent_limit hu hp)
  have hx := prod_le_prod₀ (fun p hp => pow_nonneg
    (prime_rate _ _ (prime_data hp).2.1 (prime_data hp).1.two_le).positive.le _) hh
  rw [prod_pow,prod_mul_distrib,prod_const,← product_formula ht hm] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (overhead_one u)
    (prime_limit ht hu)) (zero_le_one.trans (exact_gain ht hm).2))

end
end PaperII.Quota
