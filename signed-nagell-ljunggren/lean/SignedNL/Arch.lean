import SignedNL.Metrics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! The two rows of the Möbius transformation in the hexagonal metric.
We use a nonzero skew product to witness nonrationality at every
embedding. -/
namespace SignedNL
open Real
open scoped ComplexConjugate
noncomputable section

structure Point (E : Type) where
  a : E
  b : E

def mark {E : Type} [Field E] (w U : E) : Point E :=
  ⟨1-U, w-w^2*U⟩

def Eisen {E : Type} [Field E] (w : E) : Prop := w^2+w+1=0

theorem Eisen.cube {E : Type} [Field E] {w : E} (h : Eisen w) : w^3=1 := by
  unfold Eisen at h
  linear_combination (w-1)*h

theorem Eisen.nonzero {E : Type} [Field E] {w : E} (h : Eisen w) : w ≠ 0 := by
  intro e
  simpa [e] using h.cube

def hex (a b : ℂ) : ℝ :=
  ‖a‖^2 + ‖b‖^2 + (a * conj b).re

def archHeight (a b : ℂ) : ℝ :=
  log (2/√3 * hex a b)/2

def OffReal (a b : ℂ) : Prop := a * conj b ≠ conj a * b

theorem Eisen.conjugate {w : ℂ} (hw : Eisen w) : conj w = w^2 := by
  have h : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
    rw [← norm_pow,hw.cube,norm_one,one_pow]
  apply mul_left_cancel₀ hw.nonzero
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one,
    ← pow_succ',hw.cube]

theorem hex_twist {w U : ℂ} (hw : Eisen w) :
    2 * hex (1-U) (w-w^2*U) = 3 * (1 + ‖U‖^2) := by
  have h2 : w^2 = -1-w := by unfold Eisen at hw; linear_combination hw
  have hb := hw.conjugate.trans h2
  rw [h2]
  unfold hex
  rw [mul_add, mul_add]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← Complex.add_conj]
  simp only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj']
  simp only [map_mul,map_sub,map_neg,map_one,starRingEnd_self_apply,hb]
  unfold Eisen at hw
  linear_combination -2*(1+U)*(1+conj U)*hw

theorem offReal_twist {w U : ℂ} (hw : Eisen w) (hu : 1 < ‖U‖^2) :
    OffReal (1-U) (w-w^2*U) := by
  have h2 : w^2 = -1-w := by unfold Eisen at hw; linear_combination hw
  have hb := hw.conjugate.trans h2
  have hn : 1+2*w ≠ 0 := by
    intro eq
    unfold Eisen at hw
    have : (3:ℂ)=0 := by linear_combination 4*hw-(1+2*w)*eq
    norm_num at this
  have he : U * conj U ≠ 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one]
    exact fun h => hu.ne' (Complex.ofReal_injective h)
  intro e
  rw [h2] at e
  simp only [map_mul,map_sub,map_neg,map_one,hb] at e
  apply mul_ne_zero hn (sub_ne_zero.mpr he)
  linear_combination e

theorem sixth_norm {x : ℤ} {n : ℕ} {U : ℂ}
    (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) (hu : U^6=(x:ℂ)^n) :
    1 < ‖U‖^2 ∧ ‖U‖^2 = exp ((n:ℝ)/3*L x) := by
  have hpos : (0:ℝ) < x.natAbs := by exact_mod_cast (by omega : 0 < x.natAbs)
  have ht : (‖U‖^2)^3 = (x.natAbs:ℝ)^n := by
    rw [← pow_mul, ← norm_pow, show 2*3 = (6:ℕ) by decide, hu, norm_pow,
      Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have hl : 0 < (n:ℝ)/3*L x := by
    have hn' : 0 < n := by omega
    have lx : 0 < L x := by linarith [L_lower hx]
    positivity
  have eq : ‖U‖^2 = exp ((n:ℝ)/3*L x) := by
    apply (pow_left_inj₀ (sq_nonneg _) (exp_pos _).le (by decide : (3:ℕ) ≠ 0)).mp
    rw [ht,← exp_nat_mul,show (3:ℕ) * ((n:ℝ)/3*L x) = (n:ℝ)*L x by push_cast; ring,
      exp_nat_mul,L,exp_log hpos]
  exact ⟨by rw [eq]; exact one_lt_exp_iff.mpr hl,eq⟩

theorem arch_twist {x : ℤ} {n : ℕ} {U w : ℂ}
    (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) (hw : Eisen w) (hu : U^6=(x:ℂ)^n) :
    OffReal (1-U) (w-w^2*U) ∧ archHeight (1-U) (w-w^2*U) = archCost x n := by
  obtain ⟨hlt,eq⟩ := sixth_norm hx hn hu
  refine ⟨offReal_twist hw hlt,?_⟩
  have hr : 2/√3 * hex (1-U) (w-w^2*U) =
      √3 * (exp ((n:ℝ)/3*L x) * (1+exp (-((n:ℝ)/3)*L x))) := by
    rw [neg_mul,exp_neg,mul_add,mul_one,mul_inv_cancel₀ (exp_pos _).ne',← eq]
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    rw [hex_twist hw]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      congrArg (fun y : ℝ => y * ‖U‖^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  rw [archHeight,hr,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_sqrt (by norm_num),archCost]
  ring

theorem mark_bounds {E : Type} [Field E] {x : ℤ} {n : ℕ} {U w : E}
    (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) (hw : Eisen w) (hu : U^6=(x:E)^n)
    (σ : E →+* ℂ) :
    OffReal (σ (mark w U).a) (σ (mark w U).b) ∧
    archHeight (σ (mark w U).a) (σ (mark w U).b) = archCost x n := by
  have hh : Eisen (σ w) := by
    unfold Eisen at *
    simpa using congrArg σ hw
  have ht : (σ U)^6=(x:ℂ)^n := by simpa using congrArg σ hu
  simpa only [mark,map_sub,map_one,map_mul,map_pow] using arch_twist hx hn hh ht

end
end SignedNL
