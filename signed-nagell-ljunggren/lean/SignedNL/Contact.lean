import SignedNL.Geometry
import SignedNL.Third

/-! A uniform flag contact with its differential lower bound. The
calculation applies after either choice of a sign. -/
namespace SignedNL
noncomputable section
namespace Jets
variable {E : Type} [Field E] [CharZero E] {p : ℕ} {v : Place E p}
variable (J : Jets v) {U w Z : E} {M d e : ℝ} {T : ℤ}

omit [CharZero E] in
@[simp] theorem neg_sixth (A : E) : (-A)^6=A^6 := by ring

theorem near_derivative (hw : Eisen w) (hr : v.Exact (w-w^2) e)
    (hz : v.Exact Z 0) (ht : Z^6=(T:E)) (h : v.Exact (Z^6-1) (M+d))
    (hd : v.Exact 2 d) (h3 : v.Exact (Z^3-1) M)
    (h1 : v.Exact (Z-1) (M-2*e)) (hm : d ≤ M) (big : 3*e < M)
    (tri : p=3 → 2 ≤ M) : J.D Z (-e) ∧ J.D (Z-1) (M-2*e-1) := by
  have d3 := J.log_distance hz ht h hd h3 hm
  have hd' := hd.eq v.two
  have he := hr.eq (v.rho_order hw)
  have hn : 0 ≤ e ∧ e ≤ 1/2 := by rw [he]; split <;> norm_num
  have dz : J.D Z (-e) := by
    by_cases hp : p=3
    · norm_num [hp] at he
      rw [he] at h1 ⊢
      norm_num at h1
      rw [← neg_div]
      exact J.third_lift hp hw hz ht h1 (tri hp) d3
    simp only [ite_eq_right hp] at he
    rw [he,neg_zero]
    by_cases h2 : p=2
    · simp only [ite_eq_left h2] at hd'
      exact J.dyadic_integral h2 hz ht h (by linarith)
    simpa [h2,hp] using J.sixth_unit hz ht
  have hw0 := (v.eisen_order hw).atLeast
  have hw2 : v.At (w^2) 0 := by simpa using ((v.eisen_order hw).pow 2).atLeast
  have dw := J.eisen hw
  rw [← he] at dw
  have dw2 : J.D (w^2) (-e) := by
    rw [sq]
    exact J.prod hw0 hw0 dw dw (by linarith)
  have d1 := J.sub hz.atLeast hw0 dz dw (by linarith)
  have d2 := J.sub hz.atLeast hw2 dz dw2 (by linarith)
  obtain ⟨h4,h5⟩ := Place.outside_distances hw hr h1 (by linarith)
  have dp := J.times h4 h5 (J.down d1 (by linarith)) (J.down d2 (by linarith))
  rw [← split_cube hw] at d3
  exact ⟨dz,J.peel h1 (h4.mul h5) (by linarith) d3 dp⟩

theorem contact (hw : Eisen w) (hr : v.Exact (w-w^2) e)
    (hu : v.Exact U 0) (ht : U^6=(T:E)) (h : v.Exact (U^6-1) (M+d))
    (hd : v.Exact 2 d) (j : Bool) (h3 : v.Exact ((signed j U)^3-1) M)
    (hm : d ≤ M) (big : 3*e < M) (tri : p=3 → 2 ≤ M) :
    ∃ i : Ray, Chart J (mark w U) (i.flag j) (leadOrder j e)
      (M-2*e+slopeOrder j e-leadOrder j e)
      (M-2*e+slopeOrder j e-leadOrder j e-1) := by
  obtain ⟨i,Z,hu',hz3,hz1⟩ := Place.nearest hw hr h3 big
  have hz6 : Z^6 = U^6 := by
    rw [show 6=3*2 by decide,pow_mul,hz3,← pow_mul]
    cases j <;> simp [signed]
  have ht' := hz6.trans ht
  have h' : v.Exact (Z^6-1) (M+d) := by rwa [hz6]
  have hz : v.Exact Z 0 := by
    apply Place.of_pow (n:=6) (a:=0) (by decide) _ (by simp)
    rw [hz6]; simpa using hu.pow 6
  have hh : v.Exact (Z^3-1) M := by rwa [hz3]
  obtain ⟨dz,dx⟩ := J.near_derivative hw hr hz ht' h' hd hh hz1 hm big tri
  have he := hr.eq (v.rho_order hw)
  have hn : 0 ≤ e ∧ e ≤ 1/2 := by rw [he]; split <;> norm_num
  have hl : leadOrder j e ≤ e := by unfold leadOrder; split <;> linarith
  have hk : slopeOrder j e ≤ e := by unfold slopeOrder; split <;> linarith
  have hω := v.rays hw i
  have dω := J.ray hw hr i
  have du' : J.D (signed j U) (-e) := by
    rw [hu']
    exact J.prod hz.atLeast hω.atLeast dz dω (by linarith)
  have du : J.D U (-e) := by
    cases j
    · exact du'
    · have hj := J.neg hu.neg.atLeast du' (by linarith)
      rwa [neg_neg] at hj
  let u₀ := signed j (i.root w)
  have ex : U-u₀ = signed j ((Z-1)*i.root w) := by
    cases j <;> simp [u₀,signed] at hu' ⊢
    · linear_combination hu'
    linear_combination -hu'
  have hv : v.Exact (U-u₀) (M-2*e) := by
    have hv' : v.Exact ((Z-1)*i.root w) (M-2*e) := by simpa using hz1.mul hω
    rw [ex]
    cases j
    · exact hv'
    · exact hv'.neg
  have dd : J.D (U-u₀) (M-2*e-1) := by
    have dy := J.times hz1 hω dx (J.down dω (by linarith))
    rw [add_zero] at dy
    rw [ex]
    cases j
    · exact dy
    exact J.neg ((hz1.mul hω).lower (b:=M-2*e) (by linarith)) dy (by linarith)
  have vl := Place.lead_near hw hr i j hv (by linarith)
  have dl := J.lead_bound hw hr (i.flag j) hu du
  have vk := Place.slope_order hw hr i j
  have dk := J.slope_bound hw hr (i.flag j)
  have vt := vk.mul hv
  have dt := J.times vk hv (J.down dk (by linarith)) dd
  have eq : (i.flag j).tail (mark w U) = (i.flag j).slope w * (U-u₀) :=
    twist_tail hw U i j
  rw [← eq] at vt dt
  refine ⟨i,vl,vt.lower (by linarith),?_⟩
  exact J.down (J.divided vt vl dt (J.down dl (by linarith))) (by linarith)

end Jets
end
end SignedNL
