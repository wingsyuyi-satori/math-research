import SignedNL.Factor
import SignedNL.Realization
import SignedNL.Frobenius
import SignedNL.Units
import SignedNL.DiagonalData

/-! The fifth-power obstruction, including the implication from a
putative solution to the simultaneous congruences. -/
namespace SignedNL

theorem fifth_condition {x : ℤ} {y : ℕ} (e : phi5 x = (y:ℤ)^5) :
    FifthCondition x 0 ∨ FifthCondition x (-1) := by
  apply withFrame
  intro O _ _ _ _ P
  obtain ⟨η,α,hη,h⟩ := P.split (by decide : 2 ≤ 5) e
  obtain ⟨i,j,t,hi,hj,he⟩ := P.unit_class hη
  rw [he,mul_assoc (P.z^i * P.φ^j),← mul_pow] at h
  rcases P.classify hi hj h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    refine P.proj (b:= -(t*α)) ?_
    rw [h]
    push_cast
    ring
  · right
    refine P.proj (b:=t*α) ?_
    rw [h,pow_one,P.zphi]
    simp

theorem no_fifth {x : ℤ} {y : ℕ} (hu : 1 < x.natAbs) (bu : x.natAbs < 2^140)
    (e : phi5 x = (y:ℤ)^5) : False :=
  no_diagonal_residues hu bu (fifth_condition e)

#print axioms no_fifth
end SignedNL
