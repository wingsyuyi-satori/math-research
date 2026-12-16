import SignedNL.Chart
import SignedNL.Nearest

/-! Zero-weight coordinate choices. At three we keep the order of
the numerator of the correction term ρ/(1-U). -/
namespace SignedNL
noncomputable section
namespace Jets
variable {E : Type} [Field E] [CharZero E] {p : ℕ} {v : Place E p} (J : Jets v)
variable {w U : E} {r l e h : ℝ}

theorem eisen_sq (hw : Eisen w) (hr : v.Exact (w-w^2) e) :
    J.D (w^2) (-e) := by
  have he := hr.eq (v.rho_order hw)
  have hn : 0 ≤ e := by rw [he]; split <;> norm_num
  have dw := J.eisen hw
  rw [← he] at dw
  rw [sq]
  exact J.prod (v.eisen_order hw).atLeast (v.eisen_order hw).atLeast dw dw (by linarith)

theorem standard (hw : Eisen w) (hr : v.Exact (w-w^2) e)
    (ha : v.Exact (1-U) h) (du : J.D U r)
    (hh : 0 ≤ h) (hh' : h ≤ e) (hl : e+h ≤ l) (hl' : -l+2*h-e ≤ r) :
    Chart J (mark w U) .std h 0 (-l) := by
  have he := hr.eq (v.rho_order hw)
  have hvw : v.At (w^2) 0 := by simpa using ((v.eisen_order hw).pow 2).atLeast
  have hu : v.At U 0 := by simpa using v.one.atLeast.sub (ha.lower hh)
  have hs := hr.div ha
  have ht : v.At (w-w^2*U) h := by
    rw [show w-w^2*U=(w-w^2)+w^2*(1-U) by ring]
    exact (hr.lower hh').add (by simpa using hvw.mul ha.atLeast)
  have ds : J.D ((w-w^2)/(1-U)) (-l) := by
    apply J.div hr.atLeast ha
    · have dr := J.rho hw
      rw [← he] at dr
      exact J.down dr (by linarith)
    · exact J.diff_left hu (J.down du hl') (by linarith)
    linarith
  have eq : (w-w^2*U)/(1-U)=w^2+(w-w^2)/(1-U) := by
    field_simp [ha.1]
    ring
  constructor
  · simpa [Basis2.std,Basis2.lead,mark] using ha
  · simpa [Basis2.std,Basis2.tail,mark] using ht
  · simp only [Basis2.chart,Basis2.std,Basis2.tail,Basis2.lead,mark,Int.cast_one,
      Int.cast_zero,one_mul,zero_mul,sub_zero]
    rw [eq]
    exact J.add hvw (hs.lower (by linarith)) (J.down (J.eisen_sq hw hr) (by linarith))
      ds (by linarith)

theorem any_chart (hw : Eisen w) (hp : p ≠ 3) (hu : v.At U 0) (du : J.D U r)
    (hh : r ≤ 0) : ∃ f : Basis2, Chart J (mark w U) f 0 0 r := by
  have ha := v.one.atLeast.sub hu
  have vw := (v.eisen_order hw).atLeast
  have vw2 : v.At (w^2) 0 := by simpa using ((v.eisen_order hw).pow 2).atLeast
  have hb : v.At (w-w^2*U) 0 := vw.sub (by simpa using vw2.mul hu)
  have dw : J.D w 0 := by simpa [hp] using J.eisen hw
  have d2 : J.D (w^2) 0 := by simpa [sq] using J.prod vw vw dw dw le_rfl
  have da := J.diff_left hu du hh
  have db := J.sub vw (by simpa using vw2.mul hu : v.At (w^2*U) 0)
    (J.down dw hh) (J.prod vw2 hu (J.down d2 hh) du hh) hh
  by_cases hau : v.Exact (1-U) 0
  · refine ⟨.std,?_⟩
    constructor
    · simpa [Basis2.std,Basis2.lead,mark] using hau
    · simpa [Basis2.std,Basis2.tail,mark] using hb
    simpa [Basis2.std,Basis2.lead,Basis2.tail,Basis2.chart,mark] using J.quotient hb hau db da hh
  have pos : ∃ s : ℝ, 0 < s ∧ v.At (1-U) s := by
    by_cases h : 1-U=0
    · exact ⟨1,one_pos,.inl h⟩
    exact ⟨_,lt_of_le_of_ne (ha.resolve_left h) (fun he => hau ⟨h,he.symm⟩),.inr le_rfl⟩
  obtain ⟨s,hs,ht⟩ := pos
  have hr : v.Exact (w-w^2) 0 := by simpa [hp] using v.rho_order hw
  have hbu : v.Exact (w-w^2*U) 0 := by
    rw [show w-w^2*U=(w-w^2)+w^2*(1-U) by ring]
    exact hr.add_high (vw2.mul ht) (by linarith)
  refine ⟨.rot,?_⟩
  constructor
  · simpa [Basis2.rot,Basis2.lead,mark] using hbu
  · simpa [Basis2.rot,Basis2.tail,mark] using ha.neg
  simpa [Basis2.rot,Basis2.lead,Basis2.tail,Basis2.chart,mark] using
    J.quotient ha.neg hbu (J.neg ha da hh) db hh

theorem at_base {n t : ℕ} {T : ℤ}
    (hw : Eisen w) (hu : v.Exact U (fiberOrder n t)) (ht : U^6=(T:E))
    (hn : 5 ≤ n) (ht' : 0 < t) :
    Chart J (mark w U) .std 0 0 (-loss n p t) := by
  have hnz : 0 < n := by omega
  have hb : 0 < fiberOrder n t := by unfold fiberOrder; positivity
  have ha := v.one.sub_high hu.atLeast hb
  apply J.standard hw (v.rho_order hw) ha (J.sixth hu ht) le_rfl
  · split <;> norm_num
  all_goals
    by_cases h2 : p=2
    · subst p
      norm_num [loss] <;> linarith [le_max_left (0:ℝ) (2-fiberOrder n t),
        le_max_right (0:ℝ) (2-fiberOrder n t)]
    by_cases h3 : p=3
    · subst p
      norm_num [loss] <;> linarith [le_max_left (1/2:ℝ) (3/2-fiberOrder n t),
        le_max_right (1/2:ℝ) (3/2-fiberOrder n t)]
    simp only [loss,ite_eq_right h2,ite_eq_right h3]
    linarith [le_max_left (0:ℝ) (1-fiberOrder n t),le_max_right (0:ℝ) (1-fiberOrder n t)]
end Jets
end
end SignedNL
