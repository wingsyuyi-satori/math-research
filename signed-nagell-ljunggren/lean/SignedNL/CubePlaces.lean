import SignedNL.ComplexLift

/-! Estimates at one complex place and at the pair of places together. -/
namespace SignedNL.Frame
open Complex
open scoped ComplexConjugate
variable {O : Type} [CommRing O] (P : Frame O)

private theorem one_place {d b c r s l : ℝ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hl : 0 ≤ l) (hr : l ≤ r) (hs : s ≤ 2)
    (hc : 3*b^2 ≤ c+d^2) (he : d*c*r = s*b^3) (sm : d ≤ b) :
    d*l ≤ b := by
  rcases hb.eq_or_lt with h|h
  · rw [← h,show d=0 by linarith,zero_mul]
  have h₂ : 2*b^2 ≤ c := by nlinarith
  have eq : d*l*(2*b^2) ≤ b*(2*b^2) := calc
    _ = d*(2*b^2)*l := by ring
    _ ≤ d*c*r := mul_le_mul (mul_le_mul_of_nonneg_left h₂ hd) hr hl
          (mul_nonneg hd (by linarith [sq_nonneg b]))
    _ = s*b^3 := he
    _ ≤ 2*b^3 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring
  exact le_of_mul_le_mul_right eq (by positivity)

theorem short_chord (e : O →+* ℂ) {x : ℤ} {u a : O}
    (hx : 1 ≤ (x.natAbs:ℝ)) (hr : P.bar u = u) (h : (x:O) - P.z = u*a^3)
    (sm : ‖e (a-P.bar a)‖ ≤ ‖e a‖) :
    ‖e (a-P.bar a)‖ * ((x.natAbs:ℝ)-1) ≤ ‖e a‖ := by
  let d := a-P.bar a
  let t := d^2 + 3*(a*P.bar a)
  have hc : 3*‖e a‖^2 ≤ ‖e t‖+‖e d‖^2 := by
    have eq : 3*‖e a‖^2 = ‖e (t-d^2)‖ := by
      dsimp only [t]
      rw [add_sub_cancel_left,map_mul,map_ofNat,map_mul,complex_bar,
          _root_.norm_mul,_root_.norm_mul,Complex.norm_conj]
      norm_num [sq]
    rw [eq,map_sub,← _root_.norm_pow,← map_pow]
    exact norm_sub_le _ _
  have hs : ‖e (P.z-P.bar P.z)‖ ≤ 2 := by
    simpa [root_norm] using P.chord e P.z
  have he := congrArg (fun v => ‖e v‖) (P.cube_identity hr h)
  change ‖e (d*t*((x:O)-P.z))‖ = ‖e (-(P.z-P.bar P.z)*a^3)‖ at he
  rw [map_mul,map_mul,_root_.norm_mul,_root_.norm_mul,map_mul,map_neg,
      map_pow,_root_.norm_mul,norm_neg,_root_.norm_pow] at he
  exact one_place (norm_nonneg _) (norm_nonneg _) (by linarith)
    (P.arch_left e x) hs hc he sm

private theorem pair_est {d₁ d₂ b₁ b₂ l : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hb₁ : 0 ≤ b₁) (_hb₂ : 0 ≤ b₂) (hl : 0 ≤ l)
    (prod : 1 ≤ (d₁*d₂)^2) (sm : d₁*l ≤ b₁) (ch : d₂ ≤ 2*b₂) :
    l^2 ≤ 4*(b₁*b₂)^2 := by
  have h : d₁*d₂*l ≤ 2*(b₁*b₂) := by
    calc
      _ = (d₁*l)*d₂ := by ring
      _ ≤ b₁*(2*b₂) := mul_le_mul sm ch hd₂ hb₁
      _ = _ := by ring
  calc
    _ ≤ (d₁*d₂)^2*l^2 := le_mul_of_one_le_left (sq_nonneg _) prod
    _ = (d₁*d₂*l)^2 := (mul_pow _ _ _).symm
    _ ≤ (2*(b₁*b₂))^2 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by ring

theorem both_places [CharZero O] {x : ℤ} {y : ℕ} {u a : O}
    (hx : 1 ≤ (x.natAbs:ℝ)) (hy : 5 ≤ (y:ℝ))
    (hr : P.bar u = u) (h : (x:O) - P.z = u*a^3) (hn : P.norm a = (y:O)) :
    ((x.natAbs:ℝ)-1)^2 ≤ 4*y := by
  obtain ⟨e⟩ := P.complex_point
  let g := e.comp P.σ
  let d := a-P.bar a
  obtain ⟨k,hk,hk5⟩ := P.delta_dvd hr h
  have hkn : k.natAbs ∣ 5 := Int.natAbs_dvd_natAbs.mpr hk5
  have hkle : (k.natAbs:ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 5) hkn
  have hklo : 1 ≤ (k.natAbs:ℝ) := by
    have hp := Nat.pos_of_dvd_of_pos hkn (by decide : 0 < 5)
    exact_mod_cast (show 1 ≤ k.natAbs by omega)
  have ha : (‖e a‖ * ‖g a‖)^2 = (y:ℝ) := by
    rw [show g = e.comp P.σ from rfl,← complex_norm,hn,map_natCast]
    simp
  have hd : (‖e d‖ * ‖g d‖)^2 = (k.natAbs:ℝ) := by
    rw [show g = e.comp P.σ from rfl,← complex_norm,hk,map_intCast,norm_int]
  rw [← hd] at hklo hkle
  rw [← ha] at hy ⊢
  by_cases h₁ : ‖e d‖ ≤ ‖e a‖
  · exact pair_est (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (by linarith) hklo (P.short_chord e hx hr h h₁) (P.chord g a)
  by_cases h₂ : ‖g d‖ ≤ ‖g a‖
  · rw [mul_comm ‖e a‖]
    rw [mul_comm ‖e d‖] at hklo
    exact pair_est (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (by linarith) hklo (P.short_chord g hx hr h h₂) (P.chord e a)
  have ht := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (lt_of_not_ge h₁).le
    (lt_of_not_ge h₂) (norm_nonneg (g a)) ((norm_nonneg _).trans_lt (lt_of_not_ge h₁))
  have := pow_lt_pow_left₀ ht (by positivity) (by decide : (2:ℕ) ≠ 0)
  linarith
end SignedNL.Frame
