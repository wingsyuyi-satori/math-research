import SignedNL.Contact

/-! Swapping opposite roots lets each local place orient its signs
independently. Each root still has a single flag and weight. -/
namespace SignedNL
noncomputable section
variable {E : Type} [Field E] {p : ℕ} {v : Place E p} {J : Jets v}
variable {w U : E} {a : Profile} {x y z t e m d : ℝ}

def PairRate (J : Jets v) (w U : E) (a : Profile) (y : ℝ) : Prop :=
  ∃ r s, Rated J (mark w U) a r ∧ Rated J (mark w (-U)) a s ∧ y ≤ (r+s)/2

namespace PairRate
theorem swap (h : PairRate J w (-U) a y) : PairRate J w U a y := by
  obtain ⟨r,s,hr,hs,hy⟩ := h
  rw [neg_neg] at hs
  exact ⟨s,r,hs,hr,by linarith⟩

theorem lower (h : PairRate J w U a y) (hx : x ≤ y) : PairRate J w U a x := by
  obtain ⟨r,s,hr,hs,hy⟩ := h
  exact ⟨r,s,hr,hs,hx.trans hy⟩

theorem same (h : Rated J (mark w U) a x) (h' : Rated J (mark w (-U)) a x)
    (hy : y ≤ x) : PairRate J w U a y := ⟨x,x,h,h',by linarith⟩

theorem row (r : Row) {i k : Ray} {c : ℝ}
    (h : Chart J (mark w U) (i.flag false) e c d)
    (g : Chart J (mark w (-U)) (k.flag true) 0 c d)
    (hc : 0 ≤ c) (hd : d ≤ c) (hy : y ≤ r.pair c d + e/2) :
    PairRate J w U r.a y := by
  have h1 := Rated.active (a:=r.a) h hc hd (c*Row.w false r)
    (mul_nonneg hc (r.weight_nonneg false))
  have h2 := Rated.active (a:=r.a) g hc hd (c*Row.w true r)
    (mul_nonneg hc (r.weight_nonneg true))
  refine ⟨_,_,h1,h2,?_⟩
  unfold Row.pair at hy
  linarith
end PairRate

def Faces (J : Jets v) (w U : E) (M e : ℝ) : Prop :=
  ∃ i k : Ray, Chart J (mark w U) (i.flag false) e (M-3*e) (M-3*e-1) ∧
    Chart J (mark w (-U)) (k.flag true) 0 (M-e) (M-e-1)

namespace Jets
variable [CharZero E] {T : ℤ} (J : Jets v)

theorem faces (hw : Eisen w) (hr : v.Exact (w-w^2) e)
    (hu : v.Exact U 0) (ht : U^6=(T:E)) (h : v.Exact (U^6-1) m)
    (hd : v.Exact 2 d) (hg : v.Exact (U^3-1) (m-d))
    (hm : 2*d ≤ m) (big : 3*e < m-d) (tri : p=3 → 2 ≤ m-d) :
    Faces J w U (m-d) e := by
  have h' : v.Exact (U^6-1) (m-d+d) := by simpa using h
  have hn : v.Exact ((-U)^6-1) (m-d+d) := by simpa using h
  have ht' : (-U)^6=(T:E) := by simpa using ht
  have hg' : v.Exact ((signed true (-U))^3-1) (m-d) := by simpa [signed] using hg
  obtain ⟨i,hi⟩ := J.contact hw hr hu ht h' hd false hg (by linarith) big tri
  obtain ⟨k,hk⟩ := J.contact hw hr hu.neg ht' hn hd true hg' (by linarith) big tri
  norm_num [leadOrder,slopeOrder] at hi hk
  exact ⟨i,k,hi.weaken (by linarith) (by linarith),hk.weaken (by linarith) (by linarith)⟩

theorem with_faces (hw : Eisen w) (hr : v.Exact (w-w^2) e)
    (hu : v.Exact U 0) (ht : U^6=(T:E)) (h : v.Exact (U^6-1) m)
    (hd : v.Exact 2 d) (hm : 2*d ≤ m) (big : 3*e < m-d) (tri : p=3 → 2 ≤ m-d)
    (f : ∀ V : E, Faces J w V (m-d) e → PairRate J w V a y) :
    PairRate J w U a y := by
  rcases Place.orient h hd hm with ⟨hg,_⟩|⟨hg,_⟩
  · exact f U (J.faces hw hr hu ht h hd hg hm big tri)
  have hn : v.Exact ((-U)^6-1) m := by simpa using h
  have ht' : (-U)^6=(T:E) := by simpa using ht
  exact (f (-U) (J.faces hw hr hu.neg ht' hn hd hg hm big tri)).swap
end Jets

namespace Faces
theorem away (h : Faces J w U m 0) (r : Row) (hm : 0 ≤ m)
    (hy : y ≤ r.pair m (m-1)) : PairRate J w U r.a y := by
  obtain ⟨i,k,hi,hk⟩ := h
  norm_num at hi hk
  exact PairRate.row r hi hk hm (by linarith) (by simpa)

theorem three_active (h : Faces J w U m (1/2)) (r : Row) (hm : 4 ≤ m)
    (hy : y ≤ r.pair (m/2) (m/4)+1/4) : PairRate J w U r.a y := by
  obtain ⟨i,k,hi,hk⟩ := h
  apply PairRate.row (c:=m/2) (d:=m/4) r
    (hi.weaken (by linarith) (by linarith)) (hk.weaken (by linarith) (by linarith))
    (by linarith) (by linarith)
  linarith

theorem three_zero (h : Faces J w U m (1/2)) (hm : 2 ≤ m)
    (hy : y ≤ (1/2-a.W*max 0 (5/2-m))/2) : PairRate J w U a y := by
  obtain ⟨i,k,hi,hk⟩ := h
  have hl : 5/2-m ≤ max 0 (5/2-m) := le_max_right _ _
  have h1 := Rated.basic (l:=max 0 (5/2-m)) a
    (hi.weaken (by linarith) (by linarith)) (le_max_left _ _)
  have h2 := Rated.zero a (hk.weaken (by linarith) (by linarith))
  exact ⟨_,_,h1,h2,by linarith⟩

end Faces
end
end SignedNL
