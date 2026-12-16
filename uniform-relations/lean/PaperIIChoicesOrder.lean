module

public import PaperIIUniform

@[expose] public section

namespace PaperII.Choices
noncomputable section


open Quota Columns Paths Filter Topology
variable {t u s p e m : ℕ}


def omegaCount (t : ℕ) := t.primeFactors.card
def shortOrder (t : ℕ) := 2 + omegaCount t * U (U t)^2
def Range (t m : ℕ) := shortOrder t ≤ m ∧ m ≤ order (U t)

theorem min_order (ht : 2 ≤ t) : 3 ≤ shortOrder t := by
  have h₁ : 0 < omegaCount t := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr ht)
  have h₂ := U_pos (U t) (U_pos t (by omega))
  have : 0 < omegaCount t*U (U t)^2 := by positivity
  unfold shortOrder
  omega

theorem square_exp (k : ℕ) (hk : 6 ≤ k) : (k+1)^2 ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ 2 k];nlinarith

theorem square_le (hu : 6 < U u) : U u^2 ≤ u := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : U u ≠ 0)
  have he : 2^k ≤ u := by
    by_contra! h
    have hv : U u ≤ k := (bits_iff (Nat.succ_pos _) k).mpr h
    omega
  rw [hk]
  exact (square_exp k (by omega)).trans he

theorem available : ∀ᶠ t in atTop, Range t (shortOrder t) := by
  filter_upwards [eventually_gt_atTop 0,(U_ge.comp U_ge).eventually (eventually_gt_atTop 6)]
    with t ht hk
  have h₁ : omegaCount t ≤ U t := prime_limit ht (bits_bounds ht).2.1
  have h₂ := square_le (u:=U t) hk
  refine ⟨le_rfl,?_⟩
  unfold shortOrder order
  rw [sq (U t),add_comm]
  exact Nat.add_le_add_right (Nat.mul_le_mul h₁ h₂) _

theorem order_log (ht : 2 ≤ t) (hr : Range t m) :
    L m ≤ 2 * L (2 * (U t:ℝ)) := by
  have hp := (min_order ht).trans hr.1
  have hu := U_pos t (by omega)
  have he : m ≤ (2*U t)^2 := hr.2.trans (by unfold order;nlinarith)
  have hh := log_nat (by omega : 0 < m) he
  simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,L,Real.logb_pow] using hh

theorem estimate {m : ℕ} (hm : 3 ≤ m) (hx : m ≤ order u) (hp : 2 ≤ p) (he : 0 < e) (hu : e ≤ u) :
    rate e p ^ (2*m) ≤ localW p e m*overhead u := by
  let n := 2*m-4
  let ρ := rate e p
  let f := 1-(p:ℝ)⁻¹
  have hn : n ≤ 2*u^2 := by unfold n;unfold order at hx;omega
  have hn' : (n:ℝ) ≤ 2*(u:ℝ)^2 := by exact_mod_cast hn
  have hn₀ : 0 < n := by unfold n; omega
  have hr := prime_rate e p he hp
  have hf : 1 ≤ 4*f^2 := by have hh : 1/2 ≤ f := hr.half; nlinarith
  have hρ : 0 < ρ := hr.positive
  have hw : 0 ≤ localW p e m := W_nonneg hr.fpos.le hr.bpos.le _ _
  have h₁ : f^2*ρ^n ≤ localW p e m*(2*(n:ℝ)*((n:ℝ)*e+1)) :=
    (div_le_iff₀ (by positivity)).mp (growth p e m hp he hm).1
  have he' : (e:ℝ) ≤ u := by exact_mod_cast hu
  have hu' := Nat.cast_nonneg (α:=ℝ) u
  have hρ' : ρ ≤ (u:ℝ)+1 := (rate_window he hp).2.1.le.trans (by linarith)
  have h₂ : (n:ℝ) ≤ 2*((u:ℝ)+1)^2 := by nlinarith
  have h₃ : (n:ℝ)*e+1 ≤ 2*((u:ℝ)+1)^3 := by
    have := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) e)
    nlinarith [mul_le_mul_of_nonneg_left he' (sq_nonneg (u:ℝ))]
  calc
    _ = ρ^n * ρ^4 := by rw [← pow_add,show n+4 = 2*m by unfold n; omega]
    _ ≤ 4*(f^2*ρ^n)*ρ^4 := by
       apply mul_le_mul_of_nonneg_right _ (by positivity)
       rw [← mul_assoc]
       exact le_mul_of_one_le_left (by positivity) hf
    _ ≤ 4*(localW p e m*(2*(2*((u:ℝ)+1)^2)*(2*((u:ℝ)+1)^3)))*((u:ℝ)+1)^4 := by
       apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
         (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ ρ^4)).trans
       gcongr
    _ = _ := by unfold overhead; ring


end
end PaperII.Choices
