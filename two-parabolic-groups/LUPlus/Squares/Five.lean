module

public import LUPlus.Squares.FiveFinite
public import LUPlus.Squares.FiveLarge

@[expose] public section

/-!
# No five-term zero in the long odd case
-/

namespace LU.Squares

open LU.Arithmetic

private theorem not_equal {n a b c d e : ℤ} (hn : 1 < |n|) (ho : n%2 = 1)
    (h3 : n ≠ 3) (h5 : n ≠ 5) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hz : zeroFive n a b c d e) : a*b ≠ d*e := by
  intro hab
  have hx : X n a b = X n d e := by unfold X; rw [mul_assoc _ a, hab, mul_assoc _ d]
  have hh := hz.entry
  rw [hx] at hh
  have ht := mul_right_cancel₀ (X_ne n d e ho) hh
  apply five_excluded n hn ho h3 h5 a b c d ha hb hc hd ⟨e,hab⟩
  rw [Int.abs_eq_natAbs] at hn
  have hi : n^2*(a*b+c*d+a*d)+(n-1)^2*a*b*c*d = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show n-1 ≠ 0 by omega))
    unfold H X at ht
    linear_combination ht
  have hr := congrArg (Int.cast : ℤ → ℚ) hi
  push_cast at hr
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  unfold square
  field_simp
  linear_combination hr

/-- Both signs of n are included. The exceptional negative input is -3. -/
theorem excludeFive {n a b c d e : ℤ} (hn : 1 < |n|) (ho : n%2 = 1)
    (h3 : n ≠ 3) (hm3 : n ≠ -3) (h5 : n ≠ 5)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hz : zeroFive n a b c d e) : False := by
  have hne := not_equal hn ho h3 h5 ha hb hc hd hz
  rcases lt_or_ge |n| 18000 with hu|hu
  · have hs : 7 ≤ |n| ∨ n = -5 := by
      rw [Int.abs_eq_natAbs] at hn ⊢
      omega
    exact five_finite hs hu ho ha hb hc hd he hz hne
  · exact five_large hu ho ha hb hc hd he hz hne

end LU.Squares
