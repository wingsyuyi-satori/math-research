import SignedNL.Frame
import Mathlib.RingTheory.Int.Basic

/-! A single Bézout identity with the derivative suffices to split the
cyclotomic factor. -/
namespace SignedNL
open Check

theorem coprime_five {x : ℤ} {y q : ℕ} (hq : 2 ≤ q)
    (e : phi5 x = (y : ℤ)^q) : IsCoprime (phi5 x) 5 := by
  have no25 : ¬ (25 : ℤ) ∣ phi5 x := by
    intro h
    have checks : allLT 25 (fun t => decide (res 25 (phi5 t) ≠ 0)) = true := by
      decide +kernel
    have hne := of_decide_eq_true (all_ok (f := fun t => decide (res 25 (phi5 t) ≠ 0))
      checks (res_lt (m:=25) (by decide) x))
    rw [← res_eq (phi5_congr (res_congr (m:=25) (by decide) x))] at hne
    exact hne (by unfold res; simp [Int.emod_eq_zero_of_dvd h])
  have no5 : ¬ 5 ∣ y := by
    intro h
    have hd : (5:ℤ) ∣ y := by exact_mod_cast h
    apply no25
    rw [e, show (25:ℤ) = 5^2 by decide]
    exact dvd_trans (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow _ hq)
  rw [e]
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact (Nat.prime_five.coprime_iff_not_dvd.mpr no5).symm

namespace Frame
variable {O : Type} [CommRing O] (P : Frame O)

/-- The element x - ζ is a q-th power up to a unit. -/
theorem split [IsDomain O] [IsPrincipalIdealRing O] {x : ℤ} {y q : ℕ}
    (hq : 2 ≤ q) (e : phi5 x = (y : ℤ)^q) :
    ∃ (η α : O), IsUnit η ∧ (x:O) - P.z = η * α^q := by
  let z := P.z
  let t := (x:O)
  let b := t^3 + (z+1)*t^2 + (z^2+z+1)*t + (z^3+z^2+z+1)
  let c := t^2+t*z+z^2+(z+1)*(t+z)+z^2+z+1
  have rel : z^4 + z^3 + z^2 + z + 1 = 0 := P.eq_zero
  have factor : (t-z)*b = (phi5 x:O) := by
    unfold phi5
    push_cast
    dsimp only [b, t]
    linear_combination -rel
  have deriv : 5 = (z^2-z)*b - (z^2-z)*c*(t-z) := by
    dsimp only [b,c]
    linear_combination (5-4*z)*rel
  have cop : IsCoprime (phi5 x:O) 5 := by
    simpa using (coprime_five hq e).map (Int.castRingHom O)
  obtain ⟨r,s,hs⟩ := cop
  have co : IsCoprime (t-z) b := by
    refine ⟨r*b-s*(z^2-z)*c,s*(z^2-z),?_⟩
    rw [← factor, deriv] at hs
    linear_combination hs
  have fact : (t-z)*b = (y:O)^q := by
    rw [factor,e]
    push_cast
    rfl
  obtain ⟨α,η,hη⟩ := exists_associated_pow_of_mul_eq_pow' co fact
  exact ⟨η,α,η.isUnit,hη.symm.trans (mul_comm _ _)⟩
end Frame
end SignedNL
