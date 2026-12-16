import SignedNL.Statement
import SignedNL.Fifth
import SignedNL.Cube

/-! The final argument uses the signed classical reduction and the
explicit arithmetic consequences of the two height profiles. -/
namespace SignedNL

theorem length_five {x y : ℤ} {q : ℕ} (hx : 10000 ≤ x.natAbs) (hy : 1 < y.natAbs)
    (hq : 3 ≤ q) (odd : Odd q)
    (h5 : Full 5 (N x 5) → x.natAbs < 2^140)
    (h7 : Full 7 (N x 5) → x.natAbs < 2^21)
    (e : repunit x 5 = y^q) : False := by
  have ht := congrArg Int.natAbs e
  rw [repunit_five, Int.natAbs_pow] at ht
  have e' : phi5 x = (y.natAbs:ℤ)^q := by
    have hn : 0 ≤ phi5 x := le_trans (by decide : (0:ℤ) ≤ 5^3) (quartic_lower hx)
    rw [← Int.natCast_pow,← ht,Int.natCast_natAbs,abs_of_nonneg hn]
  obtain ⟨m,hm⟩ := odd
  rcases (show q=3 ∨ q=5 ∨ 7≤q by omega) with rfl|rfl|hq'
  · exact no_cube hx e'
  · exact no_fifth (by omega) (h5 (full_of_power e le_rfl)) e'
  · exact high_exp (by omega) hy hq' (h7 (full_of_power e hq')) e'

theorem classification_of_size (bl : BennettLevin) (sizes : SizeBounds) : Classification := by
  intro x y n q hx hy hn hq
  refine ⟨fun e => ?_,known_solves⟩
  by_contra h
  obtain ⟨hq',odd,hn',cop,hx'⟩ := bl x y n q hx hy hn hq e h
  have ne : n ≠ 6 := by intro he; subst n; exact (by decide : ¬ Nat.Coprime 6 6) cop
  rcases (show n=5 ∨ 7≤n by omega) with rfl|large
  · exact length_five hx' hy hq' odd (sizes.five x hx') (sizes.seven x hx') e
  · exact sizes.long x n hx' large cop (full_of_power e hq')

#print axioms length_five
#print axioms classification_of_size
end SignedNL
