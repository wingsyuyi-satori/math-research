import SignedNL.Signs
import SignedNL.Flags

/-! The three distances over a chosen sign. Rotating the nearest root
of unity to 1 keeps the third power fixed. -/
namespace SignedNL
noncomputable section
variable {E : Type} [Field E] {w U : E}

theorem split_cube (hw : Eisen w) (U : E) :
    (U-1) * ((U-w)*(U-w^2)) = U^3-1 := by
  have he := hw.cube
  unfold Eisen at hw
  linear_combination (U-1)*he - U*(U-1)*hw

namespace Place
variable {p : ℕ} {v : Place E p} {a b M e : ℝ}

theorem rays (v : Place E p) (hw : Eisen w) (i : Ray) :
    v.Exact (i.root w) 0 := by
  apply of_pow (n:=3) (a:=0) (by decide) _ (by simp)
  rw [Ray.root_cube hw]
  exact v.one

theorem separated (hw : Eisen w) (hr : v.Exact (w-w^2) e) :
    v.Exact (1-w) e ∧ v.Exact (1-w^2) e := by
  have h : v.Exact (1-w) e := by
    rw [show w-w^2=(1-w)*w by ring] at hr
    exact hr.peel (v.eisen_order hw) (by ring)
  have hs : v.Exact (w^2) 0 := by simpa using (v.eisen_order hw).pow 2
  rw [show 1-w^2=(1-w)*(-w^2) by linear_combination -hw.cube]
  exact ⟨h,by simpa using h.mul hs.neg⟩

theorem outside_distances (hw : Eisen w) (hr : v.Exact (w-w^2) e)
    (h : v.Exact (U-1) a) (ha : e < a) :
    v.Exact (U-w) e ∧ v.Exact (U-w^2) e := by
  obtain ⟨h1,h2⟩ := separated hw hr
  rw [show U-w=(1-w)+(U-1) by ring,show U-w^2=(1-w^2)+(U-1) by ring]
  exact ⟨h1.add_high h.atLeast ha,h2.add_high h.atLeast ha⟩

theorem nearest (hw : Eisen w) (hr : v.Exact (w-w^2) e)
    (h : v.Exact (U^3-1) M) (big : 3*e < M) :
    ∃ i : Ray, ∃ Z : E, U=Z*i.root w ∧ Z^3=U^3 ∧ v.Exact (Z-1) (M-2*e) := by
  have hprod := h
  rw [← split_cube hw] at hprod
  obtain ⟨h₀,h₁₂,s⟩ := hprod.split
  obtain ⟨h₁,h₂,t⟩ := h₁₂.split
  have hev : ∃ i : Ray, ∃ r : ℝ, v.Exact (U-i.root w) r ∧ e < r := by
    by_cases h0 : e < v.ord (U-1)
    · exact ⟨.r0,_,h₀,h0⟩
    by_cases h1 : e < v.ord (U-w)
    · exact ⟨.r1,_,h₁,h1⟩
    exact ⟨.r2,_,h₂,by linarith⟩
  obtain ⟨i,r,hi,hle⟩ := hev
  have hi0 := v.rays hw i
  let Z := U / i.root w
  have eq : Z^3 = U^3 := by rw [show Z=U/i.root w from rfl,div_pow,Ray.root_cube hw,div_one]
  have hz : v.Exact (Z-1) r := by
    dsimp only [Z]
    rw [div_sub_one hi0.1]
    simpa using hi.div hi0
  obtain ⟨h₃,h₄⟩ := outside_distances hw hr hz hle
  have hval := hz.mul (h₃.mul h₄)
  rw [split_cube hw,eq] at hval
  exact ⟨i,Z,(div_mul_cancel₀ U hi0.1).symm,eq,⟨hz.1,by linarith only [hz.2,hval.eq h]⟩⟩

theorem short_distance (hw : Eisen w) (hr : v.Exact (w-w^2) e)
    (h : v.Exact (U^3-1) M) (small : M < 3*e) : v.Exact (1-U) (M/3) := by
  obtain ⟨h1,h2⟩ := separated hw hr
  rw [← split_cube hw] at h
  obtain ⟨h₀,h₁₂,s⟩ := h.split
  have eq1 : U-w=(U-1)+(1-w) := by ring
  have eq2 : U-w^2=(U-1)+(1-w^2) := by ring
  have lt : v.ord (U-1) < e := by
    by_contra! he
    have ht1 : v.At (U-w) e := eq1.symm ▸ (h₀.lower he).add h1.atLeast
    have ht2 : v.At (U-w^2) e := eq2.symm ▸ (h₀.lower he).add h2.atLeast
    linarith [h₁₂.ge (ht1.mul ht2)]
  have hy := (h₀.add_high h1.atLeast lt).mul (h₀.add_high h2.atLeast lt)
  rw [← eq1,← eq2] at hy
  rw [← neg_sub U 1]
  exact ⟨h₀.neg.1,by rw [h₀.neg.2]; linarith [hy.eq h₁₂]⟩

theorem one_unit (hu : v.Exact U 0) (h : v.Exact (U^3-1) 0) :
    v.Exact (1-U) 0 := by
  have h₂ : v.At (U^2) 0 := by simpa using (hu.pow 2).atLeast
  rw [show U^3-1=(U-1)*(U^2+U+1) by ring] at h
  have h0 := h.unit_of_product (hu.atLeast.sub v.one.atLeast)
    ((h₂.add hu.atLeast).add v.one.atLeast)
  simpa only [neg_sub] using h0.neg

theorem cube_unit (hu : v.Exact U 0) (h : v.Exact (U^6-1) 0) :
    v.Exact (U^3-1) 0 := by
  have h₃ : v.At (U^3) 0 := by simpa using (hu.pow 3).atLeast
  rw [show U^6-1=(U^3-1)*(U^3+1) by ring] at h
  exact h.unit_of_product (h₃.sub v.one.atLeast) (h₃.add v.one.atLeast)
end Place
end
end SignedNL
