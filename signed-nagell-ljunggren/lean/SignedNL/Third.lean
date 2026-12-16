import SignedNL.Ordinary
import SignedNL.Dyadic

/-! Logarithmic precision in the distance from a sign. At three,
the divided cubic improves the weak sixth-root estimate. -/
namespace SignedNL.Jets
noncomputable section
variable {E : Type} [Field E] [CharZero E] {p : ℕ} {v : Place E p}
variable (J : Jets v) {Z w : E} {M d e : ℝ} {T : ℤ}

theorem cube_derivative (hz : v.Exact Z 0) (ht : Z^6=(T:E))
    (h : v.Exact (Z^6-1) M) (hm : p=2 → 2 ≤ M) :
    J.D (Z^3) 0 := by
  by_cases hp : p=2
  · have dz := J.dyadic_integral hp hz ht h (hm hp)
    have dz2 := J.prod hz.atLeast hz.atLeast dz dz le_rfl
    rw [pow_succ,sq]
    exact J.prod (by simpa using hz.atLeast.mul hz.atLeast : v.At (Z*Z) 0)
      hz.atLeast dz2 dz le_rfl
  have h2 : v.Exact ((2:ℕ):E) 0 := by simpa [hp] using v.two
  have h3 : v.Exact (Z^3) 0 := by simpa using hz.pow 3
  apply J.extract h3 h2 (by decide)
  · rw [← pow_mul,show 3*2=(6:ℕ) by decide,ht]
    exact J.down (J.int T) (by norm_num)
  norm_num

theorem log_distance (hz : v.Exact Z 0) (ht : Z^6=(T:E))
    (h : v.Exact (Z^6-1) (M+d)) (hd : v.Exact 2 d)
    (h1 : v.Exact (Z^3-1) M) (hm : d ≤ M) :
    J.D (Z^3-1) (M-1) := by
  have hd' := hd.eq v.two
  have hq : v.Exact ((T-1:ℤ):E) (M+d) := by simpa [ht] using h
  have dq := J.rational hq
  have dm : J.D ((Z^3-1)*(Z^3+1)) (M+d-1) := by
    rw [show (Z^3-1)*(Z^3+1)=Z^6-1 by ring,ht]
    simpa only [Int.cast_sub,Int.cast_one] using dq
  have hp : v.Exact (Z^3+1) d := by
    have ht' := h
    rw [show Z^6-1=(Z^3+1)*(Z^3-1) by ring] at ht'
    exact ht'.peel h1 (by ring)
  have hle : d ≤ 1 := by rw [hd']; split <;> norm_num
  have ht2 : p=2 → 2 ≤ M+d := by
    intro he
    simp [he] at hd'
    linarith
  have d3 := J.cube_derivative hz ht h ht2
  have h3 : v.At (Z^3) 0 := by simpa using (hz.pow 3).atLeast
  have dp := J.add h3 v.one.atLeast d3 J.one le_rfl
  exact J.peel h1 hp rfl dm (J.down dp (by linarith))

theorem third_lift (hp : p=3) (hw : Eisen w)
    (hz : v.Exact Z 0) (ht : Z^6=(T:E))
    (h1 : v.Exact (Z-1) (M-1)) (hm : 2 ≤ M)
    (d3 : J.D (Z^3-1) (M-1)) : J.D Z (-1/2) := by
  subst p
  let r := w-w^2
  have r2 : r^2= -(3:E) := by
    unfold Eisen at hw
    dsimp [r]
    linear_combination (w^2-3*w+3)*hw
  have vr : v.Exact r (1/2) := by simpa [r] using v.rho_order hw
  have dr : J.D r (-1/2) := by simpa [r,neg_div] using J.rho hw
  have dZ : J.D Z (-1) := by simpa using J.sixth_unit hz ht
  let z := (Z-1)/r
  have hzz : v.Exact z (M-1-1/2) := h1.div vr
  have hzp := hzz.lower (b:=1/2) (by linarith)
  have hi := hzp.lower (b:=0) (by norm_num)
  have dz : J.D z (-3/2) := by
    apply J.div h1.atLeast vr
    · exact J.down (J.diff_one hz.atLeast dZ (by norm_num)) (by norm_num)
    · exact J.down dr (by linarith)
    linarith
  have vr3 : v.Exact (r^3) (3/2) := by
    convert vr.pow 3 using 1
    norm_num
  have dr2 : J.D (r^2) 0 := by rw [r2]; simpa using J.int (-3)
  have vr2 : v.Exact (r^2) 1 := by rw [r2]; simpa using v.three.neg
  have dr3 : J.D (r^3) (1/2) := by
    rw [pow_succ]
    exact J.mul vr2.atLeast vr.atLeast (J.down dr2 (by norm_num))
      (J.down dr (by norm_num)) (by norm_num)
  have vz3 : v.At (Z^3-1) M := by
    have eq : Z^3-1=(Z-1)*(3+3*(Z-1)+(Z-1)^2) := by ring
    have v3 : v.At (3:E) 1 := by simpa using v.three.atLeast
    have vg : v.At (3+3*(Z-1)+(Z-1)^2) 1 :=
      (v3.add ((v3.mul h1.atLeast).lower (by linarith))).add
        ((h1.pow 2).lower (by push_cast; linarith))
    rw [eq]
    exact (h1.atLeast.mul vg).lower (by linarith)
  have dq : J.D ((Z^3-1)/r^3) (-1/2) :=
    J.div vz3 vr3 (J.down d3 (by linarith)) (J.down dr3 (by linarith)) (by linarith)
  have h3 : v.Exact ((3:ℕ):E) 1 := by simpa using v.three
  have dz3 : J.D (z^3) (-1/2) :=
    J.raise hzp h3 (by decide) (J.down dz (by norm_num)) (by norm_num)
  have dz2 : J.D (z^2) (-1) := by
    rw [sq]
    exact J.mul hzp hzp (J.down dz (by norm_num)) (J.down dz (by norm_num)) (by norm_num)
  have vz2 : v.At (z^2) 1 := (hzp.pow 2).lower (by norm_num)
  have dt : J.D (r*z^2) (-1/2) :=
    J.mul vr.atLeast vz2 (J.down dr (by norm_num)) (J.down dz2 (by norm_num)) (by norm_num)
  have vz3' : v.At (z^3) 0 := by simpa using hi.pow 3
  have vt : v.At (r*z^2) 0 := (vr.atLeast.mul vz2).lower (by norm_num)
  have vq : v.At ((Z^3-1)/r^3) 0 := by
    have vv : v.At ((r^3)⁻¹) (0-3/2) := by simpa using (v.one.div vr3).atLeast
    rw [div_eq_mul_inv]
    exact (vz3.mul vv).lower (by linarith)
  have eq : z^3-r*z^2-(Z^3-1)/r^3=z := by
    dsimp [z]
    field_simp [vr.1]
    linear_combination -(Z-1)*Z*r2
  have dz' := J.sub (vz3'.sub vt) vq (J.sub vz3' vt dz3 dt (by norm_num)) dq (by norm_num)
  rw [eq] at dz'
  have hri := vr.lower (b:=0) (by norm_num)
  have dx := J.prod hri hi dr dz' (by norm_num)
  have he : 1+r*z=Z := by
    dsimp [z]
    rw [mul_div_cancel₀ _ vr.1,add_sub_cancel]
  have d := J.add v.one.atLeast (by simpa using hri.mul hi : v.At (r*z) 0)
    (J.down J.one (by norm_num : (-1/2:ℝ) ≤ 0)) dx (by norm_num)
  rwa [he] at d

end
end SignedNL.Jets
