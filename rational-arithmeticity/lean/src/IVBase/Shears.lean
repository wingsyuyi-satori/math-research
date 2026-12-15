module

public import IVBase.Language

@[expose] public section

/-!
# Paper IV. Shears

The declaration selection and original modules are recorded in provenance/.
-/

-- From LUPlus.Continuant.Syllables
section
namespace LU.Continuant

abbrev QMat := Matrix (Fin 2) (Fin 2) ℚ

def block (q : ℚ) (b : Bool) (n : ℤ) : QMat :=
  if b then !![1, (n : ℚ); 0, 1] else !![1, 0; (n : ℚ)*q, 1]

def alt (q : ℚ) : Bool → List ℤ → QMat
  | _, [] => 1
  | b, n :: ns => block q b n * alt q (!b) ns

def Nonzero (ns : List ℤ) : Prop := ∀ n ∈ ns, n ≠ 0

@[simp] theorem nonzero_cons (n : ℤ) (ns : List ℤ) :
    Nonzero (n :: ns) ↔ n ≠ 0 ∧ Nonzero ns := by
  simp [Nonzero]

theorem block_add (q : ℚ) (b : Bool) (n m : ℤ) :
    block q b (n+m) = block q b n * block q b m := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end LU.Continuant
end

-- From LyndonUllman.FreeGroupQ
section
namespace LU

abbrev SL2Q := Matrix.SpecialLinearGroup (Fin 2) ℚ

end LU
end

-- From Next.FixedTransfer
section
namespace LU.Continuant.Fixed

open Set

noncomputable section

abbrev Mat (F : Type*) := Matrix (Fin 2) (Fin 2) F

variable {F : Type*} [Field F]

end

noncomputable section

variable {F : Type*} [RCLike F]

end

end LU.Continuant.Fixed
end

-- From Next.FixedBlocks
section
namespace LU.Continuant.Fixed

noncomputable section

variable {F : Type*} [Field F]

def powerBlock (q : F) (b : Bool) (n : ℤ) : Mat F :=
  if b then !![1, (n : F); 0, 1] else !![1, 0; (n : F)*q, 1]

variable [CharZero F]

end

end LU.Continuant.Fixed
end

-- From Next.FullSpectrumWords
section
namespace LU.Arithmetic.Spectrum

open LU.Continuant LU.Continuant.Fixed Matrix.SpecialLinearGroup

noncomputable section

variable {F : Type*} [Field F] {z : F}

abbrev SL (F : Type*) [Field F] := Matrix.SpecialLinearGroup (Fin 2) F

def single (z : F) (b : Bool) (n : ℤ) : SL F :=
  ⟨powerBlock z b n,by cases b <;> simp [powerBlock,Matrix.det_fin_two]⟩

def pair (z : F) : Subgroup (SL F) :=
  Subgroup.closure {single z false 1, single z true 1}

theorem pair_explicit (z : F) :
    pair z = Subgroup.closure
      ({⟨!![1,0;z,1],by simp [Matrix.det_fin_two]⟩,
        ⟨!![1,1;0,1],by simp [Matrix.det_fin_two]⟩} : Set (SL F)) := by
  simp [pair,single,powerBlock]

variable [CharZero F]

end

end LU.Arithmetic.Spectrum
end

-- From Next.FullSpectrumInner
section
namespace LU.Arithmetic.Spectrum

open LU.Continuant LU.Continuant.Fixed

noncomputable section

variable {F : Type*} [Field F] {z x : F}

def shift (x : F) : SL F := ⟨!![1,x;0,1],by simp [Matrix.det_fin_two]⟩

variable [CharZero F]

end

end LU.Arithmetic.Spectrum
end

-- From Next.SpectrumExtraField
section
namespace LU.Arithmetic.Coefficient

open LU.Arithmetic.Spectrum Matrix.SpecialLinearGroup

noncomputable section

variable {F : Type*} [Field F] {z x y : F} {g : SL F}

def down (x : F) : SL F := ⟨!![1,0;x,1],by simp [Matrix.det_fin_two]⟩

@[simp] theorem shift_val (x : F) : (shift x).val = !![1,x;0,1] := rfl

@[simp] theorem down_val (x : F) : (down x).val = !![1,0;x,1] := rfl

theorem det (g : SL F) : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

theorem shift_add (x y : F) : shift (x+y) = shift x * shift y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

@[simp] theorem shift_zero : shift (0:F) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem down_zero : down (0:F) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem shift_neg (x : F) : shift (-x) = (shift x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← shift_add,neg_add_cancel,shift_zero]

def shifts (H : Subgroup (SL F)) : AddSubgroup F where
  carrier := {x | shift x ∈ H}
  zero_mem' := by change shift 0 ∈ H; simp
  add_mem' := by
    intro x y hx hy
    change shift (x+y) ∈ H
    rw [shift_add]
    exact H.mul_mem hx hy
  neg_mem' := by
    intro x hx
    change shift (-x) ∈ H
    rw [shift_neg]
    exact H.inv_mem hx

theorem pair_eq (z : F) : pair z = Subgroup.closure {down z,shift 1} :=
  pair_explicit z

theorem A (z : F) : down z ∈ pair z := by
  rw [pair_eq]
  exact Subgroup.subset_closure (by simp)

theorem B (z : F) : shift 1 ∈ pair z := by
  rw [pair_eq]
  exact Subgroup.subset_closure (by simp)

end

end LU.Arithmetic.Coefficient
end

-- From Next.SpectrumExtraHalf
section
namespace LU.Arithmetic.Coefficient

open LU.Arithmetic.Spectrum Matrix.SpecialLinearGroup

noncomputable section

variable {F : Type*} [Field F] {z x : F} {g : SL F} {m : ℤ}

theorem upper_conj (g : SL F) (u : F) :
    (g⁻¹ * shift u * g).val =
    !![1+u*g.val 1 0*g.val 1 1,u*(g.val 1 1)^2;
       -u*(g.val 1 0)^2,1-u*g.val 1 0*g.val 1 1] := by
  rw [coe_mul,coe_mul,coe_inv,Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination det g
  · ring
  · ring
  · linear_combination det g

end

end LU.Arithmetic.Coefficient
end
