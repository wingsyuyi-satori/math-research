module

public import PVCorrelation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Using the smooth shifted-prime theorem

IVCore proves that the formula below agrees definitionally with the
ported theorem of Yao Xu. See provenance/ for the upstream sources.
-/

noncomputable section
namespace Route.Xu

open Finset Filter Line Claim.IV Claim.Greenberg

set_option exponentiation.threshold 512

open scoped Classical in
def Supply : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ σ : ℝ, 0 < σ →
    ∀ᶠ x : ℝ in atTop, x ^ (1 - σ) ≤
      (((Ioc ⌊2*x⌋₊ ⌊5*x⌋₊).filter fun l =>
        l.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ l-1 → (r:ℝ) ≤ x^δ).card:ℝ)

theorem root_loss {t : ℝ} (ht : 0 < t) :
    (t^330/5) ^ ((1:ℝ)/660) ≤ Real.sqrt t := by
  refine (Real.rpow_le_rpow (by positivity : 0 ≤ t^330/5)
    (div_le_self (by positivity) (by norm_num)) (by norm_num : (0:ℝ) ≤ 1/660)).trans ?_
  rw [←Real.rpow_natCast,←Real.rpow_mul ht.le,Real.sqrt_eq_rpow]
  norm_num

theorem root_smooth {t : ℝ} (ht : 1 ≤ t) :
    (t^330/5) ^ ((1:ℝ)/5) ≤ t^98 := by
  have hp : 0 < t := by linarith
  refine (Real.rpow_le_rpow (by positivity : 0 ≤ t^330/5)
    (div_le_self (by positivity) (by norm_num)) (by norm_num : (0:ℝ) ≤ 1/5)).trans ?_
  rw [←Real.rpow_natCast,←Real.rpow_mul hp.le,show ((330:ℕ):ℝ)*(1/5) = (66:ℕ) by norm_num,
    Real.rpow_natCast]
  exact pow_le_pow_right₀ ht (by decide)

theorem count {t : ℝ} (ht : 6605^2 ≤ t) :
    1321*t^329 ≤ (t^330/5)^((1:ℝ)-1/660) := by
  have hp : 0 < t := by linarith
  have h₁ : (6605:ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le ht
  have h₂ : 6605*Real.sqrt t ≤ t :=
    (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hp.le)
  rw [Real.rpow_sub (by positivity),Real.rpow_one,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 1321*t^329*Real.sqrt t := mul_le_mul_of_nonneg_left (root_loss hp) (by positivity)
    _ = (t^329/5)*(6605*Real.sqrt t) := by ring
    _ ≤ (t^329/5)*t := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

theorem shifted (h : Supply) : ShiftedPrimes := by
  classical
  obtain ⟨X,hX⟩ := eventually_atTop.1 (h (1/5) (by norm_num) (by norm_num) (1/660) (by norm_num))
  obtain ⟨T,hT⟩ := exists_nat_gt (5*X)
  refine ⟨T+6605^2,?_⟩
  intro t ht p
  have ht₀ : 1 ≤ t := by omega
  have hp : (1:ℝ) ≤ t := by exact_mod_cast ht₀
  have ht' : (6605:ℝ)^2 ≤ t := by exact_mod_cast (show 6605^2 ≤ t by omega)
  let x := (t:ℝ)^330/5
  have hx : X ≤ x := by
    unfold x
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact hT.le.trans ((show (T:ℝ) ≤ t by exact_mod_cast (show T ≤ t by omega)).trans
      (le_self_pow₀ hp (by decide : (330:ℕ) ≠ 0)))
  let P := (Ioc ⌊2*x⌋₊ ⌊5*x⌋₊).filter fun l =>
    l.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ l-1 → (r:ℝ) ≤ x^((1:ℝ)/5)
  have hn : 1321*t^329 ≤ P.card := by
    have hr : 1321*(t:ℝ)^329 ≤ (P.card:ℝ) := (count ht').trans (hX x hx)
    exact_mod_cast hr
  refine ⟨P.erase p,?_,?_⟩
  · have hc : P.card ≤ (P.erase p).card + 1 := by
      have hs : P ⊆ insert p (P.erase p) := by
        intro l hl
        by_cases he : l = p
        · exact mem_insert.mpr (.inl he)
        · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he,hl⟩))
      exact (card_le_card hs).trans (card_insert_le ..)
    have hpos := pow_pos (show 0 < t from ht₀) 329
    omega
  · intro l hl
    obtain ⟨hne,hmem⟩ := mem_erase.mp hl
    obtain ⟨hI,hl₀,hs⟩ := mem_filter.mp hmem
    refine ⟨hl₀,hne,?_,?_⟩
    · have h₁ := (mem_Ioc.mp hI).2
      have h₂ : 5*x = ((t^330:ℕ):ℝ) := by unfold x;push_cast;ring
      rw [h₂,Nat.floor_natCast] at h₁
      exact h₁
    · intro r hr hd
      have h₁ := (hs r hr hd).trans (root_smooth hp)
      exact_mod_cast h₁

theorem congruences (h : Supply) : Transfer.Congruences cap :=
  PV.congruences (shifted h)

end Route.Xu
