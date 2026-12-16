import SignedNL.Metrics

/-! From the sum of local estimates to Theorem 1.2. All decimals are
exact rationals. The analytic inequality is an explicit intermediate
proposition, not a new axiom. -/
namespace SignedNL
open Real
noncomputable section

def SummedBound : Prop := ∀ (s : Mode) (x : ℤ) (n : ℕ),
  10000 ≤ x.natAbs → s.length n → Full s.k (N x n) →
  s.g*log (B x n : ℝ) - (s.g-s.a.r)*log (D x : ℝ) - s.a.W*deficit n*L x ≤
    archCost x n + s.a.ceiling + s.a.e2*log 2 + s.a.e3*log 3

structure HeightBounds : Prop where
  long : ∀ (x : ℤ) (n : ℕ), 10000 ≤ x.natAbs → 7 ≤ n → Nat.Coprime n 6 →
    ¬ Full 3 (N x n)
  five : ∀ (x : ℤ), 10000 ≤ x.natAbs → Full 5 (N x 5) → L x < 92.206
  seven : ∀ (x : ℤ), 10000 ≤ x.natAbs → Full 7 (N x 5) → L x < 13.872

theorem final_inequality (h : SummedBound) (s : Mode) {x : ℤ} {n : ℕ}
    (hx : 10000 ≤ x.natAbs) (hn : s.length n) (hf : Full s.k (N x n)) :
    s.slope n * L x < s.price := by
  have len := (Mode.admissible hn).1
  have est := h s x n hx hn hf
  have arch := arch_upper hx len
  have hb := log_B hx len
  have hd := log_D hx
  unfold Mode.slope Mode.price
  cases s <;> simp only [Mode.g,Mode.a,Profile.r] at est ⊢ <;>
    linarith only [hb,hd,arch,est]

theorem price_X : Mode.three.price < 0.225 := by
  simp only [Mode.price,Mode.a,Profile.ceiling,Profile.e2,Profile.e3]
  linarith only [log_two_lt_d9,log_three_lt_d9]

theorem price_P (s : Mode) (ha : s.a = .P) : s.price < 0.418 := by
  rw [Mode.price,ha]
  simp only [Profile.ceiling, Profile.e2, Profile.e3,Profile.W, Profile.r]
  linarith only [log_two_lt_d9,log_three_lt_d9]

theorem slope_X {n : ℕ} (hn : 7 ≤ n) : 0.0344 < Mode.three.slope n := by
  have hu : (7:ℝ) ≤ n := by exact_mod_cast hn
  have h : deficit n = 0 := max_eq_left (by linarith)
  rw [Mode.slope,h]
  simp only [Mode.a, Mode.g, Profile.r, mul_zero, sub_zero]
  linarith

theorem slope_five : 17/3750 < Mode.five.slope 5 := by
  norm_num [Mode.slope, Mode.g, Mode.a,Profile.r,Profile.W,deficit,max_def]

theorem slope_seven : 113/3750 < Mode.seven.slope 5 := by
  norm_num [Mode.slope, Mode.g, Mode.a,Profile.r,Profile.W,deficit,max_def]

theorem height_of_sum (h : SummedBound) : HeightBounds := by
  constructor
  · intro x n hx hn hc hf
    have hb := final_inequality h .three hx (n:=n) ⟨hn,hc⟩ hf
    have hl := L_lower hx
    have he := mul_lt_mul_of_pos_right (slope_X hn) (by linarith : 0 < L x)
    linarith only [he,hl,hb,price_X]
  · intro x hx hf
    have hb := final_inequality h .five hx (n:=5) rfl hf
    have he := mul_lt_mul_of_pos_right slope_five (by linarith [L_lower hx] : 0 < L x)
    linarith only [he,hb,price_P .five rfl]
  · intro x hx hf
    have hb := final_inequality h .seven hx (n:=5) rfl hf
    have he := mul_lt_mul_of_pos_right slope_seven (by linarith [L_lower hx] : 0 < L x)
    linarith only [he,hb,price_P .seven rfl]

theorem discrete_bounds (h : HeightBounds) : SizeBounds := by
  refine ⟨h.long,?_,?_⟩
  · intro x hx hf
    by_contra! hn
    have h' : (2:ℝ)^140 ≤ x.natAbs := by exact_mod_cast hn
    have he := log_le_log (by positivity) h'
    rw [log_pow] at he
    norm_num only [Nat.cast_ofNat] at he
    have hb := h.five x hx hf
    unfold L at hb
    linarith only [he,hb,log_two_gt_d9]
  · intro x hx hf
    by_contra! hn
    have h' : (2:ℝ)^21 ≤ x.natAbs := by exact_mod_cast hn
    have he := log_le_log (by positivity) h'
    rw [log_pow] at he
    norm_num only [Nat.cast_ofNat] at he
    have hb := h.seven x hx hf
    unfold L at hb
    linarith only [he,hb,log_two_gt_d9]

end
end SignedNL
