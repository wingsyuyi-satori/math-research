import SignedNL.Signs

/-! Valuation bounds obtained from the first-order rules. D x r means
v(∂x) ≥ r. Compatible multiplication is exact up to a change of roots
whose logarithmic coefficient is integral. Addition is only used on
integral arguments and at nonpositive precision. -/
namespace SignedNL
noncomputable section
variable {E : Type} [Field E] {p : ℕ}

structure Jets (v : Place E p) where
  D : E → ℝ → Prop
  down : ∀ {x a b}, D x a → b ≤ a → D x b
  int : ∀ k : ℤ, D k 0
  rational : ∀ {k : ℤ} {t}, v.Exact k t → D k (t-1)
  sub : ∀ {x y r}, v.At x 0 → v.At y 0 → D x r → D y r → r ≤ 0 → D (x-y) r
  mul : ∀ {x y a b r}, v.At x a → v.At y b → D x (r-b) → D y (r-a) →
    r ≤ a+b → D (x*y) r
  div : ∀ {x y a b r}, v.At x a → v.Exact y b → D x (r+b) → D y (r+2*b-a) →
    r ≤ a-b → D (x/y) r
  raise : ∀ {x a r} {k : ℕ} {t}, v.At x a → v.Exact (k:E) t → 1 ≤ k →
    D x (r-((k:ℝ)-1)*a-t) → r ≤ k*a → D (x^k) r
  extract : ∀ {x a r} {k : ℕ} {t}, v.Exact x a → v.Exact (k:E) t → 1 ≤ k →
    D (x^k) (r+((k:ℝ)-1)*a+t) → r ≤ a-t → D x r

namespace Jets
variable {v : Place E p} (J : Jets v)
variable {x y : E} {a b r : ℝ}

theorem one : J.D 1 0 := by simpa only [Int.cast_one] using J.int 1
theorem zero : J.D 0 0 := by simpa only [Int.cast_zero] using J.int 0

theorem neg (hx : v.At x a) (dx : J.D x r) (h : r ≤ a) : J.D (-x) r := by
  rw [← neg_one_mul]
  apply J.mul v.one.neg.atLeast hx
  · exact J.down (by simpa using J.int (-1) : J.D (-1) 0) (by linarith)
  · simpa
  linarith

theorem add (hx : v.At x 0) (hy : v.At y 0) (dx : J.D x r) (dy : J.D y r)
    (h : r ≤ 0) : J.D (x+y) r := by
  simpa only [sub_neg_eq_add] using J.sub hx hy.neg dx (J.neg hy dy h) h

theorem prod (hx : v.At x 0) (hy : v.At y 0) (dx : J.D x r) (dy : J.D y r)
    (h : r ≤ 0) : J.D (x*y) r := by
  exact J.mul hx hy (by simpa) (by simpa) (by linarith)

theorem quotient (hx : v.At x 0) (hy : v.Exact y 0) (dx : J.D x r) (dy : J.D y r)
    (h : r ≤ 0) : J.D (x/y) r := by
  exact J.div hx hy (by simpa) (by simpa) (by linarith)

theorem diff_one (hx : v.At x 0) (dx : J.D x r) (hr : r ≤ 0) : J.D (x-1) r :=
  J.sub hx v.one.atLeast dx (J.down J.one hr) hr

theorem diff_left (hx : v.At x 0) (dx : J.D x r) (hr : r ≤ 0) : J.D (1-x) r :=
  J.sub v.one.atLeast hx (J.down J.one hr) dx hr

theorem divided (h : v.Exact x a) (hy : v.Exact y b) (dx : J.D x (a-1))
    (dy : J.D y (b-1)) : J.D (x/y) (a-b-1) :=
  J.div h.atLeast hy (J.down dx (by linarith)) (J.down dy (by linarith)) (by linarith)

theorem times (h : v.Exact x a) (hy : v.Exact y b) (dx : J.D x (a-1))
    (dy : J.D y (b-1)) : J.D (x*y) (a+b-1) :=
  J.mul h.atLeast hy.atLeast (J.down dx (by linarith)) (J.down dy (by linarith)) (by linarith)

theorem peel {c : ℝ} (hx : v.Exact x a) (hy : v.Exact y b) (h : c=a+b)
    (dxy : J.D (x*y) (c-1)) (dy : J.D y (b-1)) : J.D x (a-1) := by
  have h' : v.Exact (x*y) c := by rw [h]; exact hx.mul hy
  have d := J.divided h' hy dxy dy
  rw [mul_div_cancel_right₀ x hy.1] at d
  exact J.down d (by linarith)

variable [CharZero E]

theorem sixth (h : v.Exact x a) {T : ℤ} (ht : x^6=(T:E)) :
    J.D x (a-1-(if p=2 then 1 else 0)-(if p=3 then 1 else 0)) := by
  have h6 := v.two.mul v.three
  norm_num only [show (2:E)*3=6 by norm_num] at h6
  have h6' : v.Exact ((6:ℕ):E) ((if p=2 then 1 else 0)+(if p=3 then 1 else 0)) := by
    simpa using h6
  have hT : v.Exact (T:E) ((6:ℕ)*a) := ht ▸ h.pow 6
  apply J.extract h h6' (by decide)
  · rw [ht]
    exact J.down (J.rational hT) (by push_cast; linarith)
  linarith

theorem sixth_unit (h : v.Exact x 0) {T : ℤ} (ht : x^6=(T:E)) :
    J.D x (-(if p=2 then 1 else 0)-(if p=3 then 1 else 0)) := by
  have h6 := v.two.mul v.three
  have h6' : v.Exact ((6:ℕ):E) ((if p=2 then 1 else 0)+(if p=3 then 1 else 0)) := by
    norm_num at h6 ⊢
    exact h6
  apply J.extract h h6' (by decide)
  · rw [ht]
    exact J.down (J.int T) (by linarith)
  linarith

theorem rho {w : E} (hw : Eisen w) :
    J.D (w-w^2) (-(if p=3 then 1/2 else 0)) := by
  by_cases hp : p=3
  · have hr := v.rho_order hw
    have h₂ : v.Exact ((2:ℕ):E) 0 := by simpa [hp] using v.two
    have hρ : (w-w^2)^2= -(3:E) := by
      unfold Eisen at hw
      linear_combination (w^2-3*w+3)*hw
    apply J.extract hr h₂ (by decide)
    · rw [hρ]
      exact J.down (by simpa using J.int (-3) : J.D (-3) 0) (by norm_num [hp])
    norm_num [hp]
  have hw' := v.eisen_order hw
  have h₃ : v.Exact ((3:ℕ):E) 0 := by simpa [hp] using v.three
  have dw : J.D w 0 := by
    apply J.extract hw' h₃ (by decide)
    · rw [hw.cube]
      exact J.down J.one (by norm_num)
    norm_num
  have dw2 := J.prod hw'.atLeast hw'.atLeast dw dw le_rfl
  rw [← sq] at dw2
  simp only [ite_eq_right hp,neg_zero]
  exact J.sub hw'.atLeast (by simpa using (hw'.pow 2).atLeast) dw dw2 le_rfl

theorem eisen {w : E} (hw : Eisen w) :
    J.D w (-(if p=3 then 1/2 else 0)) := by
  by_cases hp : p=3
  · have h₂ : v.Exact 2 0 := by simpa [hp] using v.two
    have he : w = (w-w^2-1)/2 := by
      unfold Eisen at hw
      apply (eq_div_iff (by norm_num : (2:E) ≠ 0)).mpr
      linear_combination hw
    have hr := v.rho_order hw
    have hri := hr.lower (b:=0) (by norm_num [hp])
    have hh := J.diff_one hri (J.rho hw) (by norm_num [hp])
    rw [he]
    apply J.quotient (hri.sub v.one.atLeast) h₂ hh _ (by norm_num [hp])
    exact J.down (by simpa using J.int 2 : J.D 2 0) (by norm_num [hp])
  have h₃ : v.Exact ((3:ℕ):E) 0 := by simpa [hp] using v.three
  apply J.extract (v.eisen_order hw) h₃ (by decide)
  · rw [hw.cube]
    exact J.down J.one (by norm_num [hp])
  norm_num [hp]

end Jets
end
end SignedNL
