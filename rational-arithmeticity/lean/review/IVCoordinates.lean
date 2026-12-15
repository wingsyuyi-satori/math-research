module

public import IVMatch

@[expose] public section

/-!
# The other normalization and an executable membership test

These are the two consequences following Theorem A in the paper. The
test takes an arbitrary determinant-one rational matrix as input.
-/

namespace PaperIV.Statement

open LU.Arithmetic.Greenberg

def diagonal (x : ℚ) : M := !![x,0;0,1]

theorem invertible {x y : ℚ} (h0 : 0 < |x*y|) : (diagonal x).det ≠ 0 := by
  have hx : x ≠ 0 := left_ne_zero_of_mul (abs_pos.mp h0)
  simpa [diagonal, Matrix.det_fin_two] using hx

theorem normalize {x y : ℚ} (h0 : 0 < |x*y|) :
    (pair x y).map (basis (diagonal x) (invertible h0)).toMonoidHom = pair 1 (x*y) := by
  let f := (basis (diagonal x) (invertible h0)).toMonoidHom
  have hu : f (upper x) = upper 1 := by
    apply (basis_eq _ _ _ _).mpr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal, upper, Matrix.mul_apply, Fin.sum_univ_two]
  have hl : f (lower y) = lower (x*y) := by
    apply (basis_eq _ _ _ _).mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonal, lower, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  change (pair x y).map f = _
  rw [pair, MonoidHom.map_closure, Set.image_pair, hu, hl]
  rfl

theorem two_parameters (x y : ℚ) (h0 : 0 < |x*y|) (h4 : |x*y| < 4) :
    let H := (pair x y).map (basis (diagonal x) (invertible h0)).toMonoidHom
    (∀ g : SL, g ∈ H ↔ fixesColumn (x*y) g) ∧ indexFormula (x*y) H := by
  dsimp only
  rw [normalize h0]
  exact theoremA (x*y) h0 h4

/-- This computation only examines reduced denominators. -/
def test (q : ℚ) (g : SL) : Bool :=
  decide ((∀ i j, (g.val i j).den.primeFactors ⊆ q.den.primeFactors) ∧
    (∀ i, ((g.val i 0 - (1 : M) i 0) / (q.num : ℚ)).den.primeFactors ⊆ q.den.primeFactors))

theorem test_correct (q : ℚ) (h0 : 0 < |q|) (h4 : |q| < 4) (g : SL) :
    test q g = true ↔ g ∈ pair 1 q := by
  have hn : (q.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr (abs_pos.mp h0)
  rw [test,decide_eq_true_iff,(theoremA q h0 h4).1,fixesColumn,ambient_eq]
  have hr (x : ℚ) : x.den.primeFactors ⊆ q.den.primeFactors ↔
      x ∈ Claim.IV.rationalsAt q.den := by
    rw [Certified.IV.rat_ring q.den_pos, loc_prime_support q.den_pos]
  apply and_congr
  · simp_rw [hr]
    rfl
  apply forall_congr'
  intro i
  rw [hr]
  constructor
  · intro h
    exact ⟨_,h,(mul_div_cancel₀ _ hn).symm⟩
  · rintro ⟨x,hx,he⟩
    rw [he,mul_div_cancel_left₀ _ hn]
    exact hx

#print axioms two_parameters
#print axioms test_correct

end PaperIV.Statement
