module

public import PaperIIAmplify
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace PaperII.Quota
noncomputable section

def rounds (a x : ℝ) := ⌈Real.log x / Real.log a⌉₊

theorem rounds_iff {a x : ℝ} (ha : 1 < a) (hx : 0 < x) (j : ℕ) :
    rounds a x ≤ j ↔ x ≤ a^j := by
  rw [rounds,Nat.ceil_le,div_le_iff₀ (Real.log_pos ha),
    ← Real.log_pow,Real.log_le_log_iff hx (by positivity)]

theorem reaches {a x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    x ≤ a^(rounds a x) := (rounds_iff ha hx _).mp le_rfl

theorem first_rounds {g u m : ℕ} (hu : 1 ≤ u) (hg : u ≤ 2*g)
    (hg' : g ≤ u) (hm : u ≤ m) :
    (u:ℝ)/(18*m) ≤ Real.log (1+g*(1/(8*(m:ℝ)))) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hu.trans hm
  have hu' : (u:ℝ) ≤ 2*g := by exact_mod_cast hg
  have hg'' : (g:ℝ) ≤ m := by exact_mod_cast hg'.trans hm
  have hf : 0 < 8*(m:ℝ)+g := by positivity
  have he : 1+g*(1/(8*(m:ℝ))) = (8*(m:ℝ)+g)/(8*m) := by field_simp
  rw [he]
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu' hm'.le,
    mul_le_mul_of_nonneg_left hg'' (Nat.cast_nonneg (α:=ℝ) u)]

theorem first_target {u h : ℕ} (hu : 1 ≤ u) (hh : h+1 ≤ 2^(7+u)) :
    Real.log (128*(u:ℝ)^2*(h+1)) ≤ 12*u := by
  have h1 : 128*u^2*(h+1) ≤ 2^(14+3*u) := by
    have h' := Nat.pow_le_pow_left ((Nat.lt_two_pow_self (n:=u)).le) 2
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 128 h') hh).trans
    rw [show 14+3*u=7+u*2+(7+u) by omega,pow_add (2:ℕ) (7+u*2) (7+u),
      pow_add (2:ℕ) 7 (u*2),pow_mul]
    exact le_rfl
  have h2 : 128*(u:ℝ)^2*(h+1) ≤ 2^(14+3*u) := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  push_cast at h3
  have h4 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  nlinarith [Real.log_two_lt_d9]

theorem late_rounds {z : ℕ} (hz : 4 ≤ z) :
    1 < (1-2/(z:ℝ))⁻¹ ∧ 2/(z:ℝ) ≤ Real.log (1-2/(z:ℝ))⁻¹ := by
  have h1 : 4 ≤ (z:ℝ) := by exact_mod_cast hz
  have h2 : 2/(z:ℝ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hp : 0 < 1-2/(z:ℝ) := by linarith
  have hl : 0 < 2/(z:ℝ) := by positivity
  refine ⟨(one_lt_inv₀ hp).mpr (by linarith),?_⟩
  have hh := Real.one_sub_inv_le_log_of_pos (inv_pos.mpr hp)
  rwa [inv_inv,sub_sub_cancel] at hh

theorem first_upper {g u h m : ℕ} (hu : 1 ≤ u) (hg : u ≤ 2*g)
    (hg' : g ≤ u) (hm : u ≤ m) (hh : h+1 ≤ 2^(7+u)) :
    rounds (1+g*(1/(8*(m:ℝ)))) (128*(u:ℝ)^2*(h+1)) ≤ 217*m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hu.trans hm
  have hg₀ : 0 < g := by omega
  have hf : 1 < 1+g*(1/(8*(m:ℝ))) := by exact lt_add_of_pos_right _ (by positivity)
  have ha := first_rounds hu hg hg' hm
  have h₁ := (div_le_iff₀ (by positivity : 0 < 18*(m:ℝ))).mp ha
  rw [rounds,Nat.ceil_le,div_le_iff₀ (Real.log_pos hf),Nat.cast_mul,Nat.cast_ofNat]
  have h₂ := first_target hu hh
  linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) u]

theorem second_upper {z : ℕ} {τ : ℝ} (hz : 4 ≤ z) (ht : 1 ≤ τ) (ht' : τ ≤ 7) :
    let J := rounds (1-2/(z:ℝ))⁻¹ τ
    (J:ℝ) ≤ (z:ℝ)/2*Real.log τ+1 ∧ J ≤ 2*z := by
  obtain ⟨ha,hb⟩ := late_rounds hz
  have hp := Real.log_pos ha
  have hl := Real.log_nonneg ht
  have he := Nat.ceil_lt_add_one (div_nonneg hl hp.le)
  have hf : Real.log τ / Real.log (1-2/(z:ℝ))⁻¹ ≤ (z:ℝ)/2*Real.log τ := by
    rw [div_le_iff₀ hp]
    have h₁ := (div_le_iff₀ (show 0 < (z:ℝ) by positivity)).mp hb
    linarith only [mul_le_mul_of_nonneg_left h₁ hl]
  have h₃ := he.le.trans (add_le_add_left hf 1)
  refine ⟨h₃,?_⟩
  have h₄ := Real.log_le_log (by positivity) (ht'.trans (by norm_num : (7:ℝ) ≤ 2^3))
  rw [Real.log_pow] at h₄
  push_cast at h₄
  have h₅ : Real.log τ ≤ 3 := by linarith [Real.log_two_lt_d9]
  have hz' : 4 ≤ (z:ℝ) := by exact_mod_cast hz
  have h₆ : (z:ℝ)/2*Real.log τ+1 ≤ 2*z := by nlinarith
  exact_mod_cast h₃.trans h₆

end
end PaperII.Quota
