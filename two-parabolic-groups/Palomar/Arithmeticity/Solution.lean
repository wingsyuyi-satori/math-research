module

public import Statement
public import LUPlus.Arithmetic.Translations
public import LUPlus.Arithmetic.Lifting
public import LUPlus.Arithmetic.Spectrum
public import LUPlus.Arithmetic.Short
public import LUPlus.Squares.Degree
public import LUPlus.Bridge.Reduction

public section

namespace Audit
open LU

private theorem alt_eq (q : ℚ) (b : Bool) (w : List ℤ) :
    Statement.alternating q b w = LU.Continuant.alt q b w := by
  induction w generalizing b with
  | nil => rfl
  | cons n w ih => rw [Statement.alternating, LU.Continuant.alt, ih]; rfl

theorem squareTranslation : Statement.squareTranslation := LU.Arithmetic.square_translation
theorem integralTarget : Statement.integralTarget := LU.Arithmetic.integral_target

theorem denominatorLifting : Statement.denominatorLifting := LU.Arithmetic.signed_lifting
theorem allShifts : Statement.allShifts := LU.Arithmetic.local_shifts
theorem prescribedTarget : Statement.prescribedTarget := LU.Arithmetic.prescribed_target

private theorem backward_eq (q : ℚ) : Statement.backward q = LU.Continuant.ratRev q := by
  funext ns
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [Statement.backward,LU.Continuant.ratRev,ih]

theorem innerSpectrum : Statement.innerSpectrum := by
  intro q x hq
  rw [backward_eq q]
  exact LU.Arithmetic.inner_spectrum q x hq

theorem exactEven : Statement.exactEven := by
  intro s t k hs ht hc hk hd
  rw [backward_eq]
  exact LU.Arithmetic.exact_even s t k hs ht hc hk hd

theorem shortestShift : Statement.shortestShift := by
  intro n hn q hq
  simp_rw [alt_eq]
  exact LU.Arithmetic.square_minimum n hn q hq

theorem shortestZero : Statement.shortestZero := by
  intro n hn q hq
  rw [backward_eq]
  exact LU.Squares.minimum n hn q hq

theorem shortestDegree : Statement.shortestDegree := LU.Squares.minimum_degree

theorem parabolicReduction : Statement.parabolicReduction := LU.Bridge.presentation

end Audit
