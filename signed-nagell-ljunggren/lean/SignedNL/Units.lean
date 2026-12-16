import SignedNL.Phase

/-! Real-unit descent. For the application it suffices to keep the
exponent of the golden ratio modulo five. -/
namespace SignedNL.Frame
variable {O : Type} [CommRing O] (P : Frame O)

def class5 (v : O) := ∃ (j : ℕ) (t : O), j < 5 ∧ v = P.φ^j * t^5

theorem phi_inv : P.φ * (P.φ-1) = 1 := by linear_combination P.gold

theorem class5_phi {v : O} (h : P.class5 v) : P.class5 (P.φ*v) := by
  obtain ⟨j,t,hj,rfl⟩ := h
  by_cases hj' : j = 4
  · subst j
    exact ⟨0,P.φ*t,by decide,by ring⟩
  · exact ⟨j+1,t,by omega,by ring⟩

theorem class5_inv {v : O} (h : P.class5 v) : P.class5 ((P.φ-1)*v) := by
  obtain ⟨j,t,hj,rfl⟩ := h
  cases j with
  | zero =>
    refine ⟨4,(P.φ-1)*t,by decide,?_⟩
    calc
      _ = (P.φ*(P.φ-1))^4 * ((P.φ-1)*t^5) := by rw [phi_inv,one_pow,one_mul,pow_zero,one_mul]
      _ = _ := by ring
  | succ i =>
    refine ⟨i,t,by omega,?_⟩
    rw [pow_succ',mul_assoc,← mul_assoc,mul_comm (P.φ-1),P.phi_inv,one_mul]

private theorem dec_pos {a b : ℤ} (h : -1 ≤ quad a b ∧ quad a b ≤ 1)
    (hab : 0 < a*b) : (b-a).natAbs + a.natAbs < a.natAbs + b.natAbs := by
  unfold quad at h
  have hsq : a^2 ≤ b^2 := by linarith
  rcases mul_pos_iff.mp hab with ⟨ha,hb⟩|⟨ha,hb⟩
  · have : a ≤ b := by nlinarith
    omega
  · have : b ≤ a := by nlinarith
    omega

private theorem dec_neg {a b : ℤ} (h : -1 ≤ quad a b ∧ quad a b ≤ 1)
    (hab : a*b < 0) : b.natAbs + (a+b).natAbs < a.natAbs + b.natAbs := by
  unfold quad at h
  have hsq : b^2 ≤ a^2 := by linarith
  rcases mul_neg_iff.mp hab with ⟨ha,hb⟩|⟨ha,hb⟩
  · have : 0 ≤ a+b := by nlinarith
    omega
  · have : a+b ≤ 0 := by nlinarith
    omega

private theorem quad_sign {a : ℤ} (h : a^2 = 1) : a = 1 ∨ a = -1 := by
  have : (a-1)*(a+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h'|h' <;> omega

theorem descent (a b : ℤ) (h : quad a b = 1 ∨ quad a b = -1) :
    P.class5 ((a:O)+b*P.φ) := by
  have bd : -1 ≤ quad a b ∧ quad a b ≤ 1 := by omega
  rcases lt_trichotomy (a*b) 0 with hn|hz|hp
  · have step : quad b (a+b) = -quad a b := by unfold quad; ring
    have hh := P.class5_inv (descent b (a+b) (by omega))
    have eq : (P.φ-1)*((b:O)+((a+b:ℤ):O)*P.φ) = (a:O)+b*P.φ := by
      push_cast
      linear_combination ((a:O)+b)*P.gold
    rwa [eq] at hh
  · unfold quad at h
    rcases mul_eq_zero.mp hz with rfl|rfl
    · have hb : b = 1 ∨ b = -1 := quad_sign (by rcases h with h|h <;> nlinarith)
      rcases hb with rfl|rfl
      · exact ⟨1,1,by decide,by simp⟩
      · exact ⟨1,-1,by decide,by simp; ring⟩
    · have ha : a = 1 ∨ a = -1 := quad_sign (by rcases h with h|h <;> nlinarith)
      rcases ha with rfl|rfl
      · exact ⟨0,1,by decide,by simp⟩
      · exact ⟨0,-1,by decide,by simp; ring⟩
  · have step : quad (b-a) a = -quad a b := by unfold quad; ring
    have hh := P.class5_phi (descent (b-a) a (by omega))
    have eq : P.φ*(((b-a:ℤ):O)+a*P.φ) = (a:O)+b*P.φ := by
      push_cast
      linear_combination (a:O)*P.gold
    rwa [eq] at hh
termination_by a.natAbs + b.natAbs
decreasing_by
  · exact dec_neg bd hn
  · exact dec_pos bd hp

theorem real_class5 [CharZero O] {v : O} (hv : IsUnit v) (hr : P.bar v = v) :
    P.class5 v := by
  obtain ⟨a,b,he⟩ := P.real_form hr
  have hn := P.norm_unit hv
  have h : P.norm v = ((quad a b:O))^2 := by
    rw [norm, hr, map_mul, he, ← quad_eq]
    ring
  rw [h] at hn
  have hq : (quad a b)^2 = 1 ∨ (quad a b)^2 = -1 := by exact_mod_cast hn
  rw [he]
  exact P.descent a b (quad_sign (by rcases hq with h'|h' <;> nlinarith))

theorem unit_class [CharZero O] {η : O} (hη : IsUnit η) :
    ∃ (i j : ℕ) (t : O), i < 5 ∧ j < 5 ∧ η = P.z^i * P.φ^j * t^5 := by
  obtain ⟨i,v,hi,hv,hr,h⟩ := P.unit_real hη
  obtain ⟨j,t,hj,h'⟩ := P.real_class5 hv hr
  exact ⟨i,j,t,hi,hj,by rw [h,h',mul_assoc]⟩

end SignedNL.Frame
