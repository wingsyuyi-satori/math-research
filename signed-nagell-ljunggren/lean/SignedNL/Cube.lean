import SignedNL.CubePlaces
import SignedNL.Realization
import SignedNL.Quartic

/-! The signed cube case at length five, with no spectral input. -/
namespace SignedNL

theorem no_cube {x : ℤ} {y : ℕ} (hx : 10000 ≤ x.natAbs)
    (e : phi5 x = (y:ℤ)^3) : False := by
  have hy : 5 ≤ (y:ℤ) := by
    have h := quartic_lower hx
    rw [e] at h
    exact (pow_le_pow_iff_left₀ (by decide : (0:ℤ) ≤ 5) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp h
  apply withFrame
  intro O _ _ _ _ P
  obtain ⟨u,a,hu,hr,h⟩ := P.cube_split e
  have h1 : 1 ≤ (x.natAbs:ℝ) := by exact_mod_cast (show 1 ≤ x.natAbs by omega)
  have h2 := P.both_places h1 (by exact_mod_cast hy : 5 ≤ (y:ℝ)) hr h (P.cube_norm e hu hr h)
  have h3 : ((x.natAbs:ℤ)-1)^2 ≤ 4*(y:ℤ) := by exact_mod_cast h2
  have h4 := cube_growth (by omega : 10000 ≤ (x.natAbs:ℤ)) h3
  rw [← e] at h4
  exact (not_lt.mpr h4) (quartic_upper (by omega))

#print axioms no_cube
end SignedNL
