import SignedNL.PairRate

/-! Every one of the numerical tests is available, using the two
opposite marks. The proof does not use a fullness hypothesis. -/
namespace SignedNL
noncomputable section
namespace Jets
variable {E : Type} [Field E] [CharZero E] {p : ℕ} {v : Place E p}
variable (J : Jets v) {U w : E} {T : ℤ} {n t m : ℕ} {a : Profile} {y : ℝ}

theorem good_place (a : Profile) (hp : 3 < p) (hw : Eisen w)
    (hu : v.Exact U 0) (ht : U^6=(T:E)) : Rated J (mark w U) a 0 := by
  have h3 : p ≠ 3 := by omega
  have h2 : p ≠ 2 := by omega
  have du : J.D U 0 := by simpa [h2,h3] using J.sixth_unit hu ht
  obtain ⟨f,hf⟩ := J.any_chart hw h3 hu.atLeast du le_rfl
  exact Rated.zero a hf

theorem even_unit (a : Profile) (hp : p=2) (hw : Eisen w)
    (hu : v.Exact U 0) (ht : U^6=(T:E)) : Rated J (mark w U) a (a.off 2 1) := by
  subst p
  have du : J.D U (-1) := by simpa using J.sixth_unit hu ht
  obtain ⟨f,hf⟩ := J.any_chart hw (by decide) hu.atLeast du (by norm_num)
  simpa using Rated.off (l:=1) a hf (by norm_num)

theorem even_regular (a : Profile) (hp : p=2) (hw : Eisen w)
    (hu : v.Exact U 0) (ht : U^6=(T:E)) (h : v.Exact (U^6-1) (m:ℝ)) (hm : 2 ≤ m) :
    Rated J (mark w U) a 0 := by
  have du := J.dyadic_integral hp hu ht h (by exact_mod_cast hm)
  obtain ⟨f,hf⟩ := J.any_chart hw (by omega) hu.atLeast du le_rfl
  exact Rated.zero a hf

theorem third_unit (a : Profile) (hp : p=3) (hw : Eisen w)
    (hu : v.Exact U 0) (ht : U^6=(T:E)) (h : v.Exact (U^3-1) 0) :
    Rated J (mark w U) a (a.off 3 (1/2)) := by
  subst p
  have hr : v.Exact (w-w^2) (1/2) := by simpa using v.rho_order hw
  have du : J.D U (-1) := by simpa using J.sixth_unit hu ht
  have hf := J.standard (l:=1/2) hw hr (Place.one_unit hu h) du
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  simpa using Rated.off (l:=1/2) a hf (by norm_num)

theorem third_pair (a : Profile) (hp : p=3) (hw : Eisen w)
    (hu : v.Exact U 0) (ht : U^6=(T:E)) (h : v.Exact (U^3-1) 1)
    (g : v.Exact ((-U)^3-1) 0) :
    PairRate J w U a ((a.off 3 (7/6)+1/3+a.off 3 (1/2))/2) := by
  subst p
  have hr : v.Exact (w-w^2) (1/2) := by simpa using v.rho_order hw
  have du : J.D U (-1) := by simpa using J.sixth_unit hu ht
  have he := Place.short_distance hw hr h (by norm_num)
  have hf := J.standard (l:=7/6) hw hr he du
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,Rated.off (l:=7/6) a hf (by norm_num),
    J.third_unit (T:=T) a rfl hw hu.neg (by simpa using ht) g,le_rfl⟩

theorem realize (hw : Eisen w) (hu : v.Exact U (fiberOrder n t)) (ht : U^6=(T:E))
    (h : v.Exact (U^6-1) (m:ℝ)) (hn : 5 ≤ n)
    (test : Test a n p t m y) : PairRate J w U a y := by
  have hz (he : t=0) : v.Exact U 0 := by simpa [fiberOrder,he] using hu
  have ht' : (-U)^6=(T:E) := by simpa using ht
  have h' : v.Exact ((-U)^6-1) (m:ℝ) := by simpa using h
  cases test with
  | atBase gt lo =>
    have hl : 0 ≤ loss n p t := by
      unfold loss
      split
      · exact le_max_left _ _
      split
      · exact le_trans (by norm_num) (le_max_left _ _)
      exact le_max_left _ _
    have h1 := Rated.off a (J.at_base hw hu ht hn gt) hl
    have h2 := Rated.off a (J.at_base hw hu.neg ht' hn gt) hl
    exact PairRate.same h1 h2 (by simpa)
  | tameZero hp he lo =>
    exact PairRate.same (J.good_place a hp hw (hz he) ht)
      (J.good_place a hp hw (hz he).neg ht') lo
  | tameActive hp he hm r ha lo =>
    have h2 : p ≠ 2 := by omega
    have h3 : p ≠ 3 := by omega
    have hr : v.Exact (w-w^2) 0 := by simpa [h3] using v.rho_order hw
    have hd : v.Exact 2 0 := by simpa [h2] using v.two
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    subst a
    apply J.with_faces hw hr (hz he) ht h hd (by linarith) (by linarith) (by omega)
    intro V hv
    rw [sub_zero] at hv
    exact hv.away r hm'.le lo
  | twoUnit hp he lo =>
    exact PairRate.same (J.even_unit a hp hw (hz he) ht)
      (J.even_unit a hp hw (hz he).neg ht') lo
  | twoUnramified hp he hm lo =>
    exact PairRate.same (J.even_regular a hp hw (hz he) ht h hm)
      (J.even_regular a hp hw (hz he).neg ht' h' hm) lo
  | twoActive hp he hm r ha lo =>
    subst p a
    have hr : v.Exact (w-w^2) 0 := by simpa using v.rho_order hw
    have hd : v.Exact 2 1 := by simpa using v.two
    have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
    apply J.with_faces hw hr (hz he) ht h hd (by linarith) (by linarith) (by omega)
    intro V hv
    exact hv.away r (by linarith) (by rw [show (m:ℝ)-1-1=m-2 by ring]; exact lo)
  | threeZero hp he hm lo =>
    subst m
    rw [Nat.cast_zero] at h h'
    exact PairRate.same (J.third_unit a hp hw (hz he) ht (Place.cube_unit (hz he) h))
      (J.third_unit a hp hw (hz he).neg ht' (Place.cube_unit (hz he).neg h')) lo
  | threeOne hp he hm lo =>
    subst p m
    have hd : v.Exact 2 0 := by simpa using v.two
    rw [Nat.cast_one] at h
    have hh := Place.orient h hd (by norm_num)
    rw [sub_zero] at hh
    rcases hh with ⟨h1,h0⟩|⟨h1,h0⟩
    · exact (J.third_pair a rfl hw (hz he) ht h1 h0).lower lo
    exact ((J.third_pair a rfl hw (hz he).neg ht' h1 (by simpa using h0)).swap).lower lo
  | threeUnweighted hp he hm lo =>
    subst p
    have hr : v.Exact (w-w^2) (1/2) := by simpa using v.rho_order hw
    have hd : v.Exact 2 0 := by simpa using v.two
    have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    apply J.with_faces hw hr (hz he) ht h hd (by linarith) (by linarith) (by intro; linarith)
    intro V hv
    rw [sub_zero] at hv
    exact hv.three_zero hm' lo
  | threeActive hp he hm r ha lo =>
    subst p a
    have hr : v.Exact (w-w^2) (1/2) := by simpa using v.rho_order hw
    have hd : v.Exact 2 0 := by simpa using v.two
    have hm' : 4 ≤ (m:ℝ) := by exact_mod_cast hm
    apply J.with_faces hw hr (hz he) ht h hd (by linarith) (by linarith) (by intro; linarith)
    intro V hv
    rw [sub_zero] at hv
    exact hv.three_active r hm' lo

end Jets
end
end SignedNL
