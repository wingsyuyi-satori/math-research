import Seven.Residues

namespace Seven.Lift

/- A uniform stronger estimate from four small rational approximations.
   The multiplier need only be coprime to 30 to make these denominators units. -/

private theorem cutoff {q b e : ℤ} (d w : ℤ) (hd : 0 < d) (hq : d ≤ q) (hb : 0 ≤ b)
    (he : 500*|e| ≤ w*q)
    (hc : 15*(500*b*w*d^3+(d+2)*(250000*b^2+w^2*d^2)) < 7*250000*d^3) :
    Safe 15 7 q b e := by
  have hq0 : 0 < q := by omega
  have hs : 250000*d^2*(b^2+|e|^2) ≤ (250000*b^2+w^2*d^2)*q^2 := by
    have t := mul_le_mul_of_nonneg_left
      (mul_self_le_mul_self (by positivity : 0 ≤ 500*|e|) he) (sq_nonneg d)
    have h := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hd.le hq) (sq_nonneg b)
    linarith only [t,h]
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ d*(q+2) by positivity)
  have hv := mul_le_mul_of_nonneg_right (show d*(q+2) ≤ (d+2)*q by linarith)
    (show 0 ≤ (250000*b^2+w^2*d^2)*q^2 by positivity)
  have hl := mul_le_mul_of_nonneg_left he (show 0 ≤ 500*d^3*b*q^2 by positivity)
  have ht := mul_lt_mul_of_pos_right hc (show 0 < q^3 by positivity)
  unfold Safe energy
  rw [abs_of_nonneg hb]
  norm_num only [Nat.cast_ofNat]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 250000*d^3 by positivity)
  linarith only [ht,hl,hv,hs']

def Approx (p q : ℤ) : Prop :=
  ∃ b : ℕ, b ∣ 30 ∧ ∃ a : ℤ, Safe 15 7 q b (b*p-a*q)

theorem Approx.reflect {p q : ℤ} (h : Approx (q-p) q) : Approx p q := by
  obtain ⟨b,hb,a,ha⟩ := h
  refine ⟨b,hb,b-a,?_⟩
  rw [show (b:ℤ)*p-(b-a)*q = -((b:ℤ)*(q-p)-a*q) by ring]
  unfold Safe energy at ha ⊢
  rwa [abs_neg]

private theorem lower_half {p q : ℤ} (hp : 0 < p) (hh : 2*p ≤ q)
    (hq : q=7 ∨ q=49 ∨ 56 ≤ q) : Approx p q := by
  have h1 : (1:ℕ) ∣ 30 := by decide
  have h2 : (2:ℕ) ∣ 30 := by decide
  have h3 : (3:ℕ) ∣ 30 := by decide
  have h5 : (5:ℕ) ∣ 30 := by decide
  rcases hq with rfl|hq
  · by_cases ht : p ≤ 2
    · refine ⟨1,h1,0,cutoff 7 143 (by decide) (by decide) (by decide) ?_ (by decide)⟩
      norm_num; rw [abs_eq_max_neg]; omega
    · refine ⟨2,h2,1,cutoff 7 72 (by decide) (by decide) (by decide) ?_ (by decide)⟩
      norm_num; rw [abs_eq_max_neg]; omega
  have low : 49 ≤ q := by omega
  by_cases ha : 500*p ≤ 170*q
  · refine ⟨1,h1,0,cutoff 49 170 (by decide) low (by decide) ?_ (by decide)⟩
    norm_num; rw [abs_eq_max_neg]; omega
  by_cases hb : 500*p ≤ 191*q
  · refine ⟨3,h3,1,cutoff 49 73 (by decide) low (by decide) ?_ (by decide)⟩
    norm_num; rw [abs_eq_max_neg]; omega
  by_cases hc : 500*p ≤ 200*q
  · rcases hq with rfl|h
    · refine ⟨5,h5,2,cutoff 49 42 (by decide) low (by decide) ?_ (by decide)⟩
      norm_num; rw [abs_eq_max_neg]; omega
    · refine ⟨5,h5,2,cutoff 56 45 (by decide) h (by decide) ?_ (by decide)⟩
      norm_num; rw [abs_eq_max_neg]; omega
  · refine ⟨2,h2,1,cutoff 49 100 (by decide) low (by decide) ?_ (by decide)⟩
    norm_num; rw [abs_eq_max_neg]; omega

theorem Base.sharp {p q : ℤ} {m : ℕ} (h : Base m p q) (hm : Nat.Coprime 30 m)
    (hq : q=7 ∨ q=49 ∨ 56 ≤ q) : Seed 15 7 m p q := by
  have hp := h.pos
  have hl := h.lt
  have hex : Approx p q := by
    by_cases hh : 2*p ≤ q
    · exact lower_half hp hh hq
    · exact Approx.reflect (lower_half (by omega) (by omega) hq)
  obtain ⟨b,hb,a,ha⟩ := hex
  refine ⟨b,a,?_,ha⟩
  rw [Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime b m).mpr (hm.of_dvd_left hb)

end Seven.Lift
