module

public import PaperIIExplicit

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Quota

variable {a b n x y k z R₀ R m : ℕ}

theorem at_step (hk : 0 < k) (hu : n ≤ k) (hl : ¬n ≤ k-1) : n = k := by omega

theorem exact_bits (hn : 0 < n) (hk : 0 < k)
    (hl : 2^(k-1) < n) (hu : n ≤ 2^k) : bits n = k :=
  at_step hk ((bits_iff hn k).mpr hu) (fun h => not_le.mpr hl ((bits_iff hn _).mp h))

theorem exact_rounds {c t : ℝ} (ha : 0 < b) (hb : b < a) (hx : 0 < x) (hy : 0 < y)
    (hc : c = (a:ℝ)/b) (ht : t = (x:ℝ)/y) (hk : 0 < k)
    (hl : a^(k-1)*y < x*b^(k-1)) (hu : x*b^k ≤ a^k*y) : rounds c t = k := by
  have ha' : (0:ℝ) < b := by positivity
  have he : 1 < c := by rw [hc,one_lt_div ha'];exact_mod_cast hb
  have ht' : 0 < t := by rw [ht];positivity
  have hh (j : ℕ) : rounds c t ≤ j ↔ x*b^j ≤ a^j*y := by
    rw [rounds_iff he ht',hc,ht,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  exact at_step hk ((hh k).mpr hu) (fun h => not_le.mpr hl ((hh _).mp h))

theorem exact_radius (hk : 0 < R) (hr : R₀ ≤ R)
    (hl : 4^(R-1)*3^z < 7^z) (hu : 7^z ≤ 4^R*3^z) :
    radius R₀ z (4/7) = R := by
  have hh (j : ℕ) : radius R₀ z (4/7) ≤ j ↔ R₀ ≤ j ∧ 7^z ≤ 4^j*3^z := by
    rw [radius_iff (by norm_num : (4:ℝ)/7 < 1),show (1:ℝ)-4/7=3/7 by norm_num,
      div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    norm_cast
  exact at_step hk ((hh R).mpr ⟨hr,hu⟩) (fun h => not_le.mpr hl ((hh _).mp h).2)

theorem exact_height {s t H : ℕ} (ht : 0 < t) (hs : s < 4*t) (hh : 0 < H)
    (hl : (H-1)^2*(4*t-s) < 6400*t) (hu : 6400*t ≤ H^2*(4*t-s)) : height s t = H := by
  have hp : (0:ℝ) < t := by positivity
  have hq : (0:ℝ) < 4-(s:ℝ)/t := by
    rw [sub_pos,div_lt_iff₀ hp]
    exact_mod_cast hs
  have he (j : ℕ) : height s t ≤ j ↔ 6400*t ≤ j^2*(4*t-s) := by
    rw [height,Nat.ceil_le,div_le_iff₀ (by positivity),← sq_le_sq₀ (by norm_num) (by positivity),
      mul_pow,Real.sq_sqrt hq.le,← mul_le_mul_iff_left₀ hp,mul_assoc,sub_mul,div_mul_cancel₀ _ hp.ne',
      show (80:ℝ)^2=6400 by norm_num]
    have ht' : s ≤ 4*t := hs.le
    rw [← Nat.cast_le (α:=ℝ) (m:=6400*t),Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht']
    push_cast
    rfl
  exact at_step hh ((he H).mpr hu) (fun h => not_le.mpr hl ((he _).mp h))

end
end PaperII.Packed
