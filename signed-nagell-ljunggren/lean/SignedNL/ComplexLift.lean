import SignedNL.CubeAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Positivity
open Complex
open scoped ComplexConjugate

namespace SignedNL.Frame
variable {O : Type} [CommRing O] (P : Frame O)

include P in
theorem complex_point : Nonempty (O →+* ℂ) := by
  have hp := Complex.isPrimitiveRoot_exp 5 (by decide)
  have h := hp.geom_sum_eq_zero (by decide : 1 < 5)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at h
  obtain ⟨e,_⟩ := P.lift (Complex.exp (2 * (Real.pi:ℂ) * Complex.I / (5:ℕ))) (by
    unfold F
    linear_combination h)
  exact ⟨e⟩

theorem root_norm (e : O →+* ℂ) : ‖e P.z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (5:ℕ) ≠ 0)).mp
  rw [← _root_.norm_pow,← map_pow,fifth,map_one]
  simp

theorem complex_bar (e : O →+* ℂ) (v : O) : e (P.bar v) = conj (e v) := by
  have hw := P.root_norm e
  have hn : e P.z ≠ 0 := by intro hh; simp [hh] at hw
  have he : e (P.bar P.z) = conj (e P.z) := by
    apply mul_left_cancel₀ hn
    rw [bar_z,← map_mul,← pow_succ',P.fifth,map_one,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one]
  obtain ⟨a,b,c,d,rfl⟩ := P.span v
  simp only [block,map_add,map_mul,map_pow,map_intCast,he]

theorem complex_norm (e : O →+* ℂ) (v : O) :
    ‖e (P.norm v)‖ = (‖e v‖ * ‖(e.comp P.σ) v‖)^2 := by
  simp only [norm,map_mul,RingHom.comp_apply,← bar_sigma,complex_bar,
    _root_.norm_mul,Complex.norm_conj]
  ring

theorem chord (e : O →+* ℂ) (v : O) : ‖e (v-P.bar v)‖ ≤ 2*‖e v‖ := by
  rw [map_sub, complex_bar]
  simpa [two_mul] using norm_sub_le (e v) (conj (e v))

theorem norm_int (x : ℤ) : ‖(x:ℂ)‖ = (x.natAbs:ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem arch_left (e : O →+* ℂ) (x : ℤ) :
    (x.natAbs:ℝ)-1 ≤ ‖e ((x:O)-P.z)‖ := by
  rw [map_sub,map_intCast,← norm_int,← P.root_norm e]
  exact norm_sub_norm_le _ _

theorem arch_right (e : O →+* ℂ) (x : ℤ) :
    ‖e ((x:O)-P.z)‖ ≤ (x.natAbs:ℝ)+1 := by
  rw [map_sub,map_intCast,← norm_int,← P.root_norm e]
  exact norm_sub_le _ _

end SignedNL.Frame
