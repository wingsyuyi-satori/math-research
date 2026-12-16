module

public import PaperIIPackedTen
public import PaperIIPackedCutoff

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Quota

def firstData : Data := ⟨399999999,100000000,64,27,800000,14,800,1442,882,23289,993⟩
def secondData : Data := ⟨997,1000000000,64,30,41,15,4,223,137,320,157⟩

theorem gain_first : gain 27 29 (tau₀ 100000000) = 14 := by
  rw [show 100000000 = 10^8 by rfl,tau_ten (by decide),gain,
    exact_bits (k:=12) (by decide) (by decide) (by decide) (by decide)]
  decide

theorem gain_second : gain 30 10 (tau₀ 1000000000) = 15 := by
  rw [show 1000000000 = 10^9 by rfl,tau_ten (by decide),gain,
    exact_bits (k:=11) (by decide) (by decide) (by decide) (by decide)]
  decide

theorem exact_root {s t k : ℕ} (ht : 0 < t) (hk : 0 < k)
    (hl : (k-1)^4*t < s^2) (hu : s^2 ≤ k^4*t) :
    ⌈Real.sqrt (Real.sqrt ((s:ℝ)^2/t))⌉₊ = k := by
  have hh (j : ℕ) : ⌈Real.sqrt (Real.sqrt ((s:ℝ)^2/t))⌉₊ ≤ j ↔ s^2 ≤ j^4*t := by
    rw [Nat.ceil_le,Real.sqrt_le_iff,Real.sqrt_le_iff,and_iff_right (by positivity),
      and_iff_right (by positivity),← pow_mul,div_le_iff₀ (by positivity)]
    norm_cast
  exact at_step hk ((hh k).mpr hu) (fun h => not_le.mpr hl ((hh _).mp h))

theorem level_first : level 399999999 100000000 29 710 = 800 := by
  rw [level,exact_root (k:=200) (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
  norm_num

theorem level_second : level 997 1000000000 10 1 = 4 := by
  rw [level,exact_root (k:=1) (by decide) (by decide) (by decide) (by decide)]
  norm_num

theorem assemble {s t u v b h g R₀ z R I J : ℕ}
    (hu : bits (t+1) = u) (hv : bits s = v) (hb : seed s t 64 = b)
    (hh : height s t = h) (hg : gain u v (tau₀ t) = g)
    (hl : level s t v b = R₀) (hz : window b u (4/7) = z)
    (hr : radius R₀ z (4/7) = R)
    (hi : rounds (1+(g:ℝ)*(1/((8*(2*R₀+u):ℕ):ℝ))) (128*(u:ℝ)^2*(h+1)) = I)
    (hj : rounds ((1-2/(z:ℝ))⁻¹) (((2*u+1:ℝ)/g)+1/(u:ℝ)) = J) :
    setup s t 64 (4/7) = ⟨s,t,64,u,h,g,R₀,z,R,I,J⟩ := by
  simp only [setup,hu,hv,hb,hh,hg,hl,hz,hr,Data.factor,Data.E,Data.target,Data.α,
    Data.β,Data.τ,hi,hj]

end
end PaperII.Packed
