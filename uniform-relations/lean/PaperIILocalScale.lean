module

public import PaperIIFibres

@[expose] public section

namespace PaperII.Quota
noncomputable section

def bits (n : ℕ) := ⌈L n⌉₊

def gain (u v T : ℕ) := max ((u+1)/2) (u-2*bits ((1+v)*T))

theorem bits_iff {n : ℕ} (hn : 0 < n) (u : ℕ) :
    bits n ≤ u ↔ n ≤ 2^u := by
  rw [bits,Nat.ceil_le,← log_pow u]
  exact (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity)
    (by positivity)).trans (by norm_cast)

theorem bits_pow {n : ℕ} (hn : 0 < n) : n ≤ 2^(bits n) :=
  (bits_iff hn _).mp le_rfl

theorem bits_bounds {t : ℕ} (ht : 0 < t) :
    1 ≤ bits (t+1) ∧ t ≤ 2^bits (t+1) ∧ 2^bits (t+1) ≤ 2*t := by
  have h := bits_pow (by omega : 0 < t+1)
  have hp : 0 < bits (t+1) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at h
    omega
  have hl : 2^(bits (t+1)-1) ≤ t := by
    by_contra! hh
    have := (bits_iff (by omega : 0 < t+1) _).mpr hh
    omega
  exact ⟨hp,by omega,by rw [show 2^bits (t+1) = 2*2^(bits (t+1)-1) by
    rw [← pow_succ',Nat.sub_add_cancel hp]]; omega⟩

theorem gain_bounds {u v T : ℕ} (hu : 1 ≤ u) :
    u ≤ 2*gain u v T ∧ gain u v T ≤ u := by unfold gain; omega

theorem multiplier {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ∃ m : ℕ, 0 < m ∧ m ≤ t ∧ (m = 1 ∨ s/(t:ℝ)*m ≤ 1) ∧ t ≤ 2*m*s := by
  by_cases h : t < s
  · exact ⟨1,by decide,ht,Or.inl rfl,by omega⟩
  have hp : 0 < t/s := Nat.div_pos (by omega) hs
  have hx := Nat.div_mul_le_self t s
  have hz : t < (t/s+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (by omega)
  refine ⟨t/s,hp,Nat.div_le_self _ _,Or.inr ?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast hx
  nlinarith

variable {s t m u v b T R : ℕ}

theorem half_gain (hs : 0 < s) (hu : 2^u ≤ 2*t) (hm : t ≤ 2*m*s)
    (hr : 256*s^2 ≤ R^4*t) : 2^(2+(u+1)/2) ≤ m*R^2 := by
  have h₁ : 64*t ≤ (m*R^2)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*s^2 by positivity)
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) (Nat.le_refl (R^4))
    linarith only [hh,Nat.mul_le_mul_right t hr]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega)
  rw [← pow_mul]
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show (2+(u+1)/2)*2 ≤ u+5 by omega))
  rw [pow_add]
  linarith only [hu,h₁]

theorem full_gain (hm : t ≤ 2*m*s) (hT : 0 < T)
    (hb : s ≤ b^2*T^2) (hr : 4*b ≤ R*(1+v)) :
    8*t ≤ m*R^2*(2^bits ((1+v)*T))^2 := by
  have h₁ : 8*t ≤ m*R^2*((1+v)*T)^2 := by
    linarith only [hm,Nat.mul_le_mul_left (16*m) hb,
      Nat.mul_le_mul_right (m*T^2) (Nat.pow_le_pow_left hr 2)]
  exact h₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bits_pow (by positivity)) 2))

theorem tuned_gain (hs : 0 < s) (hu : 2^u ≤ 2*t) (hm : t ≤ 2*m*s)
    (hT : 0 < T) (hb : s ≤ b^2*T^2) (hr : 256*s^2 ≤ R^4*t) (hr' : 4*b ≤ R*(1+v)) :
    2^(2+gain u v T) ≤ m*R^2 := by
  have h := half_gain hs hu hm hr
  by_cases he : u-2*bits ((1+v)*T) ≤ (u+1)/2
  · rwa [gain,max_eq_left he]
  have hf := full_gain hm hT hb hr'
  let a := bits ((1+v)*T)
  rw [gain,max_eq_right (by omega)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^a)^2 by positivity)
  rw [← pow_mul,← pow_add,show 2+(u-2*a)+a*2=2+u by omega,pow_add,pow_mul (2:ℕ) a 2]
  linarith only [hu,hf]

end
end PaperII.Quota
