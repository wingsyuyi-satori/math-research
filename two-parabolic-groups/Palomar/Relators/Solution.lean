module

public import Statement
public import LUPlus.Continuant.Interval
public import LUPlus.Continuant.Atlas22
public import LUPlus.Arithmetic.Returns

public section

namespace Audit
open LU

theorem continuants : Statement.continuants := LU.Continuant.rational_root_iff

private theorem alt_eq (q : ℚ) (b : Bool) (w : List ℤ) :
    Statement.alternating q b w = LU.Continuant.alt q b w := by
  induction w generalizing b with
  | nil => rfl
  | cons n w ih => rw [Statement.alternating, LU.Continuant.alt, ih]; rfl

theorem atlas22 : Statement.atlas22 := by
  intro s t hs ht ht' hs' hc u hu
  obtain ⟨z,w,hn,hz,ho,_,hk,_,hne,hwn,hw,he,hm⟩ :=
    LU.Continuant.atlas22 s t hs ht ht' hs' hc u hu
  exact ⟨z,w,hn,hz,ho,hk,hne,hwn,hw,he,(alt_eq _ _ _).trans hm⟩

theorem fractional22 : Statement.fractional22 := LU.Arithmetic.fractional22

theorem denominator22 : Statement.denominator22 := LU.Arithmetic.denominator22

end Audit
