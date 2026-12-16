import SignedNL.Jets

/-! At two the separable equation Z²+Z=(T-1)/4 gives an integral
first-order coefficient without an assumption on ramification. -/
namespace SignedNL.Jets
noncomputable section
variable {E : Type} [Field E] [CharZero E] {p : ℕ} {v : Place E p}
variable (J : Jets v) {U z : E} {m : ℝ} {T : ℤ}

theorem square_lift (hp : p=2) (hz : v.At z 0)
    (dz : J.D z (-2)) (h : z^2 + z = (T:E)) : J.D z 0 := by
  have h2 : v.Exact ((2:ℕ):E) 1 := by simpa [hp] using v.two
  have e : z = (T:E)-z^2 := by linear_combination h
  have hv : v.At (z^2) 0 := by simpa using hz.pow 2
  have lift (r : ℝ) (hr : r ≤ 0) (d : J.D z (r-1)) : J.D z r := by
    have d' : J.D (z^2) r :=
      J.raise hz h2 (by decide) (J.down d (by linarith)) (by linarith)
    rw [e]
    exact J.sub (v.ints T) hv (J.down (J.int T) hr) d' hr
  have d1 := lift (-1) (by norm_num) (J.down dz (by norm_num))
  exact lift 0 le_rfl (by simpa using d1)

theorem dyadic_integral (hp : p=2) (hu : v.Exact U 0) (ht : U^6=(T:E))
    (h : v.Exact (U^6-1) m) (hm : 2 ≤ m) : J.D U 0 := by
  subst p
  have h2 : v.Exact (2:E) 1 := by simpa using v.two
  have h3 : v.Exact ((3:ℕ):E) 0 := by simpa using v.three
  have hT : v.Exact ((T-1:ℤ):E) m := by simpa [ht] using h
  have nz : T-1 ≠ 0 := fun e => hT.1 (by rw [e,Int.cast_zero])
  have hm' : 2 ≤ (T-1).natAbs.factorization 2 := by
    have eq := hT.eq (v.int nz)
    rw [eq] at hm
    exact_mod_cast hm
  have hd : (4:ℤ) ∣ T-1 := by
    rw [← Int.natAbs_dvd_natAbs]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr nz)).mpr hm'
  obtain ⟨k,hk⟩ := hd
  have e : U^6-1=4*(k:E) := by
    rw [ht]; exact_mod_cast hk
  have ha : v.Exact (U^3) 0 := by simpa using hu.pow 3
  have ha1 : v.At (U^3-1) 1 := by
    rcases Place.orient h h2 (by linarith) with ⟨h1,_⟩|⟨_,h1⟩
    · exact h1.lower (by linarith)
    exact h1.atLeast
  have dn : J.D (U^3) (-1) := by
    have hk2 : v.Exact ((2:ℕ):E) 1 := by simpa using h2
    apply J.extract ha hk2 (by decide)
    · rw [← pow_mul,show 3*2=(6:ℕ) by decide,ht]
      exact J.down (J.int T) (by norm_num)
    norm_num
  let z := (U^3-1)/2
  have nz' : U^3-1 ≠ 0 := by
    intro eq
    apply h.1
    rw [show U^6-1=(U^3-1)*(U^3+1) by ring,eq,zero_mul]
  have hz : v.At z 0 := by
    have hc : v.Exact (U^3-1) (v.ord (U^3-1)) := ⟨nz',rfl⟩
    exact (hc.div h2).lower (by linarith [hc.ge ha1])
  have d2 : J.D 2 0 := by simpa using J.int 2
  have dz : J.D z (-2) :=
    J.div ha1 h2 (J.down (J.diff_one ha.atLeast dn (by norm_num)) (by norm_num))
      (J.down d2 (by norm_num)) (by norm_num)
  have he : z^2+z=(k:E) := by
    dsimp [z]
    linear_combination e/4
  have dz0 := J.square_lift rfl hz dz he
  have d3 : J.D (U^3) 0 := by
    have hi := h2.lower (by norm_num : (0:ℝ) ≤ 1)
    have tt : v.At (2*z) 0 := by simpa using hi.mul hz
    rw [show U^3=2*z+1 by dsimp [z]; ring]
    exact J.add tt v.one.atLeast (J.prod hi hz d2 dz0 le_rfl) J.one le_rfl
  apply J.extract hu h3 (by decide)
  · exact J.down d3 (by norm_num)
  norm_num

end
end SignedNL.Jets
