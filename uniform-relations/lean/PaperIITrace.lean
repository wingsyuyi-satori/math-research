module

public import LUPlus.Trace.Algebraic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# Square divisibility for rational relations

A cyclically combined word on two generator types has an even number
of syllables. The bound applies directly to any such representative,
independently of where it is cut between successive syllables.
-/

namespace PaperII.Trace
noncomputable section
open LU LU.Continuant LU.Simultaneous LU.Trace Polynomial

def linear (q : ℚ) : ℤ[X] := C (q.den:ℤ) * X - C q.num

theorem primitive (q : ℚ) : (linear q).IsPrimitive := by
  intro r hr
  rw [linear,C_dvd_iff_dvd_coeff] at hr
  apply q.isCoprime_num_den.isUnit_of_dvd'
  · simpa using hr 0
  have he := hr 1
  rw [coeff_sub,coeff_C_mul,coeff_X_one,coeff_C] at he
  simpa using he

theorem lead (q : ℚ) : (linear q).leadingCoeff = q.den := by
  have hd : (q.den:ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (linear q).natDegree = 1 := by
    rw [linear,sub_eq_add_neg,← map_neg,natDegree_add_C,natDegree_C_mul_X _ hd]
  rw [leadingCoeff,he,linear]
  rw [coeff_sub,coeff_C_mul,coeff_X_one,coeff_C]
  simp

theorem lift_linear (q : ℚ) : (linear q).map (Int.castRingHom ℚ) =
    C (q.den:ℚ) * (X - C q) := by
  have he : (q.num:ℚ) = (q.den:ℚ)*q := by
    conv => rhs; rhs; rw [← q.num_div_den]
    have hd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
  rw [linear,Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,map_X,mul_sub,← map_mul]
  simp only [Int.coe_castRingHom,Int.cast_natCast,he]

theorem denominator {q : ℚ} {f : ℤ[X]}
    (h : (X - C q)^2 ∣ f.map (Int.castRingHom ℚ)) :
    (q.den:ℤ)^2 ∣ f.leadingCoeff := by
  have hp : (linear q ^ 2).IsPrimitive := by
    rw [pow_two]
    exact (primitive q).mul (primitive q)
  have hd : (linear q)^2 ∣ f := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp).mpr
    rw [Polynomial.map_pow,lift_linear,mul_pow]
    have hu : IsUnit ((C (q.den:ℚ))^2) :=
      (isUnit_C.mpr (show (q.den:ℚ) ≠ 0 by exact_mod_cast q.den_ne_zero).isUnit).pow 2
    simpa only [one_mul] using (mul_dvd_mul (show _ ∣ (1:ℚ[X]) from hu.dvd) h)
  have hl := leadingCoeff_dvd_leadingCoeff hd
  rwa [leadingCoeff_pow,lead] at hl

abbrev ZMat := Matrix (Fin 2) (Fin 2) ℤ[X]

def intLetter : Letter → ZMat
  | .a => !![1, 0; X, 1]
  | .ai => !![1, 0; -X, 1]
  | .b => !![1, 1; 0, 1]
  | .bi => !![1, -1; 0, 1]

def toRat : ℤ[X] →+* ℚ[X] := mapRingHom (Int.castRingHom ℚ)

theorem letter (x : Letter) : toRat.mapMatrix (intLetter x) = symbolicLetter x := by
  ext i j
  cases x <;> fin_cases i <;> fin_cases j <;> simp [intLetter,symbolicLetter,toRat]

theorem matrix_lift (w : Word) : ∃ A : ZMat, toRat.mapMatrix A = symbolic w := by
  induction w with
  | nil => exact ⟨1,by rw [map_one,symbolic_nil]⟩
  | cons x w ih =>
    obtain ⟨A,hA⟩ := ih
    exact ⟨intLetter x * A,by rw [map_mul,letter,hA,symbolic_cons]⟩

theorem trace_lift (w : Word) : ∃ f : ℤ[X], f.map (Int.castRingHom ℚ) =
    gap (symbolic w) := by
  obtain ⟨A,hA⟩ := matrix_lift w
  refine ⟨A.trace - 2,?_⟩
  change toRat (A.trace - 2) = _
  rw [← hA,gap,Matrix.trace_fin_two,Matrix.trace_fin_two]
  simp [map_ofNat]

theorem cyclic_product {q : ℚ} {w : Word} {k : ℕ}
    (hr : Reduced w) (hn : w ≠ []) (hk : syllableCount w = 2*k)
    (hv : LU.eval (q:ℝ) w = 1) : (q.den:ℤ)^2 ∣ (powers w).prod := by
  have he : (gap (symbolic w)).leadingCoeff = ((powers w).prod : ℚ) :=
    (gap_even_word hr hn hk).2.2
  obtain ⟨f,hf⟩ := trace_lift w
  have hl : f.leadingCoeff = (powers w).prod := by
    rw [← hf,leadingCoeff_map_of_injective (f := Int.castRingHom ℚ)
      (by exact Int.cast_injective)] at he
    exact Int.cast_injective (α := ℚ) he
  rw [← hl]
  apply denominator
  rw [hf]
  exact gap_square (symbolic_initial hv)

end
end PaperII.Trace
