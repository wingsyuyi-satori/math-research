import SignedNL.Order
import SignedNL.Arch
import SignedNL.LocalTests

/-! Real orders on a pair of opposite roots. The orientation can depend
on the place. At two we retain the common factor of order one. -/
namespace SignedNL
noncomputable section
namespace Place
variable {E : Type} [Field E] [CharZero E] {p : ℕ} {v : Place E p}
variable {U w : E} {m d : ℝ}

omit [CharZero E] in
theorem eisen_order (v : Place E p) (hw : Eisen w) : v.Exact w 0 := by
  apply of_pow (n:=3) (a:=0) (by decide) _ (by simp)
  rw [hw.cube]
  exact v.one

theorem rho_order (v : Place E p) (hw : Eisen w) :
    v.Exact (w-w^2) (if p=3 then 1/2 else 0) := by
  have eq : (w-w^2)^2 = -(3:E) := by
    unfold Eisen at hw
    linear_combination (w^2-3*w+3)*hw
  apply of_pow (n:=2) (a:=if p=3 then 1 else 0) (by decide)
  · rw [eq]; exact v.three.neg
  split <;> norm_num

omit [CharZero E] in
theorem signs_general {x y : E} (h : v.Exact (x*y) m) (hd : v.Exact (x-y) d)
    (hm : 2*d ≤ m) :
    (v.Exact x (m-d) ∧ v.Exact y d) ∨ (v.Exact y (m-d) ∧ v.Exact x d) := by
  obtain ⟨hx,hy,eq⟩ := h.split
  rcases lt_trichotomy (v.ord x) (v.ord y) with hlt|he|hgt
  · have hh := (hx.sub_high hy.atLeast hlt).eq hd
    right
    exact ⟨⟨hy.1,by linarith⟩,⟨hx.1,hh⟩⟩
  · have hxy : v.At y (v.ord x) := hy.lower he.le
    have hh := hd.ge (hx.atLeast.sub hxy)
    left
    exact ⟨⟨hx.1,by linarith⟩,⟨hy.1,by linarith⟩⟩
  · have hh := (hy.rev_sub hx.atLeast hgt).eq hd
    left
    exact ⟨⟨hx.1,by linarith⟩,⟨hy.1,hh⟩⟩

omit [CharZero E] in
theorem orient (h : v.Exact (U^6-1) m)
    (hd : v.Exact 2 d) (hm : 2*d ≤ m) :
    (v.Exact (U^3-1) (m-d) ∧ v.Exact ((-U)^3-1) d) ∨
    (v.Exact ((-U)^3-1) (m-d) ∧ v.Exact (U^3-1) d) := by
  have he : v.Exact ((U^3-1)*(U^3+1)) m := by
    rw [show (U^3-1)*(U^3+1) = U^6-1 by ring]
    exact h
  have hg : v.Exact ((U^3-1)-(U^3+1)) d := by
    rw [show U^3-1-(U^3+1) = -2 by ring]
    exact hd.neg
  rw [show (-U)^3-1 = -(U^3+1) by ring]
  rcases signs_general he hg hm with ⟨h1,h2⟩|⟨h2,h1⟩
  · exact .inl ⟨h1,h2.neg⟩
  · exact .inr ⟨h2.neg,h1⟩

theorem sixth_orders (v : Place E p) {x : ℤ} {n : ℕ}
    (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) (hu : U^6 = (x:E)^n) :
    v.Exact U (fiberOrder n (x.natAbs.factorization p)) ∧
    v.Exact (U^6-1) ((B x n).factorization p) := by
  constructor
  · apply of_pow (n:=6) (a:=(n:ℝ)*x.natAbs.factorization p) (by decide)
    · rw [hu]
      exact (v.int (k:=x) (by omega)).pow n
    unfold fiberOrder
    push_cast
    ring
  have h : x^n-1 ≠ 0 := by
    have hb := (B_lower hx hn).1
    unfold B at hb
    omega
  rw [hu]
  simpa only [Int.cast_sub,Int.cast_pow,Int.cast_one,B] using v.int h

end Place
end
end SignedNL
