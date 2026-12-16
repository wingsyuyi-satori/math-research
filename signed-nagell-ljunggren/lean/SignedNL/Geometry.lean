import SignedNL.Ordinary

/-! Determinant and denominator after choosing a primitive flag.
The two complementary orders add to the order of ρ. -/
namespace SignedNL
noncomputable section
variable {E : Type} [Field E] {p : ℕ} {v : Place E p}
variable {w U : E} {e b : ℝ}

def Basis2.slope (f : Basis2) (w : E) : E := f.b-f.a*w^2
def leadOrder (j : Bool) (e : ℝ) := if j then 0 else e
def slopeOrder (j : Bool) (e : ℝ) := if j then e else 0

namespace Place
theorem slope_order (hw : Eisen w) (hr : v.Exact (w-w^2) e) (i : Ray) (j : Bool) :
    v.Exact ((i.flag j).slope w) (slopeOrder j e) := by
  obtain ⟨h1,h2⟩ := separated hw hr
  have h0 := v.eisen_order hw
  have hs : v.Exact (w^2) 0 := by simpa using h0.pow 2
  unfold Eisen at hw
  cases j <;> cases i <;> norm_num [Ray.flag,Basis2.slope,Basis2.rot,Basis2.std,slopeOrder]
  · exact v.one
  · convert h0 using 1
    linear_combination -hw
  · exact hs.neg
  · convert hr using 1
    linear_combination -hw
  · exact h2
  · rw [show -2-w^2= -(1-w) by linear_combination -hw]
    exact h1.neg

theorem lead_root (hw : Eisen w) (hr : v.Exact (w-w^2) e) (i : Ray) (j : Bool) :
    v.Exact ((i.flag j).lead (mark w (signed j (i.root w)))) (leadOrder j e) := by
  obtain ⟨h1,h2⟩ := separated hw hr
  have h0 := v.eisen_order hw
  have hs : v.Exact (w^2) 0 := by simpa using h0.pow 2
  unfold Eisen at hw
  cases j <;> cases i <;>
    norm_num [Ray.flag,Ray.root,Basis2.lead,Basis2.rot,Basis2.std,leadOrder,signed,mark]
  · exact hr
  · exact h1
  · exact h2
  · convert v.one using 1
    linear_combination -hw
  · convert hs.neg using 1
    linear_combination hw
  · convert h0.neg using 1
    linear_combination hw

variable [CharZero E]

theorem lead_near (hw : Eisen w) (hr : v.Exact (w-w^2) e) (i : Ray) (j : Bool)
    (hu : v.Exact (U-signed j (i.root w)) b) (big : leadOrder j e < b) :
    v.Exact ((i.flag j).lead (mark w U)) (leadOrder j e) := by
  have hs : v.At (w^2) 0 := by simpa using ((v.eisen_order hw).pow 2).atLeast
  let y := signed j (i.root w)
  let f := i.flag j
  have hx : v.At ((f.c*w^2 - f.d)*(U-y)) b := by
    have hi : v.At ((f.c:E)*w^2) 0 := by simpa using (v.ints f.c).mul hs
    simpa using (hi.sub (v.ints f.d)).mul hu.atLeast
  have eq : f.lead (mark w U) = f.lead (mark w y) + (f.c*w^2 - f.d)*(U-y) := by
    simp only [Basis2.lead,mark]
    ring
  rw [eq]
  exact (lead_root hw hr i j).add_high hx big
end Place

namespace Jets
variable [CharZero E] (J : Jets v)

theorem ray (hw : Eisen w) (hr : v.Exact (w-w^2) e) (i : Ray) :
    J.D (i.root w) (-e) := by
  have he := hr.eq (v.rho_order hw)
  cases i with
  | r0 => exact J.down J.one (by rw [he]; split <;> norm_num)
  | r1 => rw [he]; exact J.eisen hw
  | r2 => exact J.eisen_sq hw hr

theorem slope_bound (hw : Eisen w) (hr : v.Exact (w-w^2) e) (f : Basis2) :
    J.D (f.slope w) (-e) := by
  have he := hr.eq (v.rho_order hw)
  have hn : -e ≤ 0 := by rw [he]; split <;> norm_num
  have hs : v.At (w^2) 0 := by simpa using ((v.eisen_order hw).pow 2).atLeast
  have h := J.prod (v.ints f.a) hs (J.down (J.int f.a) hn) (J.eisen_sq hw hr) hn
  exact J.sub (v.ints f.b) (by simpa using (v.ints f.a).mul hs : v.At ((f.a:E)*w^2) 0)
    (J.down (J.int f.b) hn) h hn

theorem lead_bound (hw : Eisen w) (hr : v.Exact (w-w^2) e) (f : Basis2)
    (hu : v.Exact U 0) (du : J.D U (-e)) :
    J.D (f.lead (mark w U)) (-e) := by
  have he := hr.eq (v.rho_order hw)
  have hn : -e ≤ 0 := by rw [he]; split <;> norm_num
  have hs : v.At (w^2) 0 := by simpa using ((v.eisen_order hw).pow 2).atLeast
  have hw' := (v.eisen_order hw).atLeast
  have dw : J.D w (-e) := by rw [he]; exact J.eisen hw
  have hv : v.At (w^2*U) 0 := by simpa using hs.mul hu.atLeast
  have va := v.one.atLeast.sub hu.atLeast
  have vb := hw'.sub hv
  have da := J.diff_left hu.atLeast du hn
  have db := J.sub hw' hv dw (J.prod hs hu.atLeast (J.eisen_sq hw hr) du hn) hn
  have vc : v.At ((f.c:E)*(w-w^2*U)) 0 := by simpa using (v.ints f.c).mul vb
  have vd : v.At ((f.d:E)*(1-U)) 0 := by simpa using (v.ints f.d).mul va
  exact J.sub vd vc (J.prod (v.ints f.d) va (J.down (J.int f.d) hn) da hn)
    (J.prod (v.ints f.c) vb (J.down (J.int f.c) hn) db hn) hn
end Jets
end
end SignedNL
