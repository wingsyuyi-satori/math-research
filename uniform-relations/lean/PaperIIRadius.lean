module

public import PaperIILocalScale

@[expose] public section

namespace PaperII.Quota
noncomputable section

def stretch (y : ℝ) := L (1/(1-y))
def window (b u : ℕ) (y : ℝ) := ⌈((b:ℝ)+4*u+6)/y⌉₊
def radius (R₀ z : ℕ) (y : ℝ) := max R₀ ⌈(z:ℝ)/2*stretch y⌉₊

variable {y : ℝ} {R₀ z R b u : ℕ}

theorem stretch_lower (hy : 1/2 ≤ y) (hy' : y < 1) : 1 ≤ stretch y := by
  unfold stretch
  apply log_two.symm.le.trans
  apply log_le (by norm_num)
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem window_bounds (hy : 1/2 ≤ y) (hy' : y < 1) (b u : ℕ) :
    4 ≤ window b u y ∧ b+4*u+6 ≤ (window b u y:ℝ)*y := by
  have hp : 0 < y := by linarith
  have hh : (b:ℝ)+4*u+6 ≤ (window b u y:ℝ)*y := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  refine ⟨?_,hh⟩
  have hh' : 4 ≤ (window b u y:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hy'.le (Nat.cast_nonneg (α:=ℝ) (window b u y)),
      Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) u]
  exact_mod_cast hh'

theorem radius_iff (hy' : y < 1) : radius R₀ z y ≤ R ↔
    R₀ ≤ R ∧ 1 ≤ (4:ℝ)^R*(1-y)^z := by
  have hp : 0 < 1-y := by linarith
  have hh : L ((4:ℝ)^R*(1-y)^z) = 2*R-z*stretch y := by
    have he : L 4 = 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
    rw [stretch,one_div,L,Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
      Real.logb_pow,Real.logb_inv]
    change (R:ℝ)*L 4+z*L (1-y) = _
    rw [he]
    unfold L
    ring
  have ht : L 1 = 0 := Real.logb_one
  have hs : L 1 ≤ L ((4:ℝ)^R*(1-y)^z) ↔ 1 ≤ (4:ℝ)^R*(1-y)^z :=
    Real.logb_le_logb (by norm_num) zero_lt_one (by positivity)
  rw [radius,max_le_iff,Nat.ceil_le,← hs,ht,hh]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

theorem radius_bounds (hy : 1/2 ≤ y) (hy' : y < 1) (R₀ z : ℕ) :
    R₀ ≤ radius R₀ z y ∧ z ≤ 2*radius R₀ z y ∧
      1 ≤ (4:ℝ)^(radius R₀ z y)*(1-y)^z := by
  obtain ⟨ha,hb⟩ := (radius_iff hy' (R₀:=R₀) (z:=z)).mp le_rfl
  have he : ⌈(z:ℝ)/2*stretch y⌉₊ ≤ radius R₀ z y := le_max_right _ _
  rw [Nat.ceil_le] at he
  have hx : (z:ℝ) ≤ 2*radius R₀ z y := by
    linarith [mul_le_mul_of_nonneg_left (stretch_lower hy hy') (Nat.cast_nonneg (α:=ℝ) z)]
  exact ⟨ha,by exact_mod_cast hx,hb⟩

end
end PaperII.Quota
