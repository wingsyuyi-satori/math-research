module

public import LyndonUllman.Base

@[expose] public section

/-! A finite coordinate grid for matrices with a common denominator. -/

namespace LU
namespace GridProof

private theorem shifted (z : ℤ) (L : ℕ) (h : |z| ≤ (L:ℤ)) :
    ∃ v : Fin (2*L+1), (v.val:ℤ) = z + L := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  exact ⟨⟨(z + (L:ℤ)).toNat, by omega⟩, by simp; omega⟩

private theorem encode (t n D : ℕ) (x : ℝ) (int : ∃ z : ℤ, (t:ℝ)^n*x = z)
    (bound : 2*|x| ≤ (D:ℝ)) :
    ∃ v : Fin (2*D*t^n+1), (v.val:ℝ) = (t:ℝ)^n*x + (D:ℝ)*(t:ℝ)^n := by
  obtain ⟨z,hz⟩ := int
  have h : |x| ≤ (D:ℝ) := by linarith [abs_nonneg x]
  have h₀ : |(z:ℝ)| ≤ (D:ℝ)*(t:ℝ)^n := by
    rw [← hz, mul_comm ((t:ℝ)^n), abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^n)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have h₁ : |z| ≤ ((D*t^n:ℕ):ℤ) := by exact_mod_cast h₀
  rw [mul_assoc]
  obtain ⟨v,eq⟩ := shifted z (D*t^n) h₁
  refine ⟨v, ?_⟩
  rw [hz]
  exact_mod_cast eq

private theorem assign (t n D : ℕ) (X : Mat) :
    ∃ f : Fin 2 → Fin 2 → Fin (2*D*t^n+1),
      Den t n X → Bound D X →
       ∀ i j, ((f i j).val:ℝ) = (t:ℝ)^n*X i j + (D:ℝ)*(t:ℝ)^n := by
  classical
  by_cases h : Den t n X ∧ Bound D X
  · have H := fun i j => encode t n D (X i j) (h.1 i j) (h.2 i j)
    exact ⟨fun i j => (H i j).choose, fun _ _ i j => (H i j).choose_spec⟩
  · exact ⟨fun _ _ => 0, fun h₀ h₁ => False.elim (h ⟨h₀,h₁⟩)⟩

end GridProof

open GridProof

theorem grid_cap (t n D : ℕ) (ht : 0<t) (hD : 0<D) :
    ∃ f : Mat → Fin ((2*D*t^n+1)^4), ∀ X Y : Mat,
      Den t n X → Den t n Y → Bound D X → Bound D Y → f X = f Y → X=Y := by
  classical
  have _ := hD
  have hc : Fintype.card (Fin 2 → Fin 2 → Fin (2*D*t^n+1)) = (2*D*t^n+1)^4 := by
    simp only [Fintype.card_fun,Fintype.card_fin]
    rw [← pow_mul]
  let e := Fintype.equivFinOfCardEq hc
  let f := fun X : Mat => (assign t n D X).choose
  refine ⟨fun X => e (f X), fun X Y dx dy bx by' eq => ?_⟩
  have h : f X = f Y := e.injective eq
  ext i j
  have cx : ((f X i j).val:ℝ) = (t:ℝ)^n*X i j + (D:ℝ)*(t:ℝ)^n :=
    (assign t n D X).choose_spec dx bx i j
  have cy : ((f Y i j).val:ℝ) = (t:ℝ)^n*Y i j + (D:ℝ)*(t:ℝ)^n :=
    (assign t n D Y).choose_spec dy by' i j
  rw [h,cy] at cx
  exact mul_left_cancel₀ (by positivity : (t:ℝ)^n ≠ 0) (add_right_cancel cx.symm)

end LU
