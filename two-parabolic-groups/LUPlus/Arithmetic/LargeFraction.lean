module

public import LUPlus.Arithmetic.Inner

@[expose] public section

/-!
# Three signed unit fractions with large square denominator

For odd `n` of absolute value at least thirteen, the reduced denominator
of `(n-1)^2/n^2` already exceeds the possible products of the small
denominators. We handle a pair of denominators of absolute value two
separately by an explicit Bézout identity.
-/

namespace LU.Arithmetic

private theorem largeFraction_sign {k z : ℤ} (h : k ≤ |z|) :
    k ≤ z ∨ z ≤ -k := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz] at h
    exact Or.inl h
  · rw [abs_of_nonpos hz] at h
    exact Or.inr (by omega)

private theorem largeFraction_lower {n : ℤ} (hn : 13 ≤ |n|) :
    (144:ℚ)/169 ≤ ((n:ℚ)-1)^2 / (n:ℚ)^2 := by
  have hn0 : (n:ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from abs_ne_zero.mp (by omega))
  apply (div_le_div_iff₀ (by norm_num) (sq_pos_of_ne_zero hn0)).mpr
  rcases largeFraction_sign hn with h | h
  · have h' : (13:ℚ) ≤ n := by exact_mod_cast h
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℚ)-13 by linarith)
      (show 0 ≤ 25*(n:ℚ)-13 by linarith)]
  · have h' : (n:ℚ) ≤ -13 := by exact_mod_cast h
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show (n:ℚ)-13 ≤ 0 by linarith)
      (show 25*(n:ℚ)-13 ≤ 0 by linarith)]

private theorem largeFraction_upper {k z : ℤ} (hk : 0 < k) (hz : k ≤ |z|) :
    -(1/(z:ℚ)) ≤ 1/(k:ℚ) := by
  apply le_trans (le_abs_self _)
  rw [abs_neg, abs_div, abs_one, ← Int.cast_abs]
  exact one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hz)

private theorem largeFraction_cancel {n d : ℤ} (ho : n % 2 = 1)
    (hd : n^2 ∣ 2*d) : n^2 ∣ d := by
  obtain ⟨w,hw⟩ := hd
  obtain ⟨k,hk⟩ : ∃ k : ℤ, n = 2*k+1 := ⟨n/2,by omega⟩
  subst n
  refine ⟨d-2*k*(k+1)*w, ?_⟩
  linear_combination -(2*k*(k+1))*hw

private theorem largeFraction_sorted (n a b c : ℤ) (hn : 13 ≤ |n|)
    (ho : n % 2 = 1) (ha : 2 ≤ |a|) (hab : |a| ≤ |b|) (hbc : |b| ≤ |c|)
    (hs : ((n:ℚ)-1)^2 / (n:ℚ)^2 = -1 / (a:ℚ) - 1 / (b:ℚ) - 1 / (c:ℚ)) :
    False := by
  have hp : 0 < |a| := by omega
  have hp' : 0 < |b| := by omega
  have hp'' : 0 < |c| := by omega
  have he : (n-1)^2*(a*b*c) = n^2 * (-(b*c+a*c+a*b)) := by
    have hn0 : (n:ℚ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 from abs_ne_zero.mp (by omega))
    have ha0 : (a:ℚ) ≠ 0 := by exact_mod_cast (abs_ne_zero.mp hp.ne')
    have hb0 : (b:ℚ) ≠ 0 := by exact_mod_cast (abs_ne_zero.mp hp'.ne')
    have hc0 : (c:ℚ) ≠ 0 := by exact_mod_cast (abs_ne_zero.mp hp''.ne')
    have he' : ((n:ℚ)-1)^2*(a*b*c) = (n:ℚ)^2 * (-(b*c+a*c+a*b)) := by
      calc
        _ = ((((n:ℚ)-1)^2 / (n:ℚ)^2) * (n:ℚ)^2) * (a*b*c) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn0)]
        _ = _ := by rw [hs]; field_simp; ring
    exact_mod_cast he'
  have hd : n^2 ∣ |a| * |b| * |c| := by
    have hd' : n^2 ∣ a*b*c := by
      refine ⟨-(2*n+1)*(b*c+a*c+a*b)-(2*n-3)*(a*b*c),?_⟩
      linear_combination (2*n+1)*he
    obtain ⟨k,hk⟩ := hd'
    refine ⟨|k|, ?_⟩
    rw [← abs_mul, ← abs_mul, hk, abs_mul, abs_of_nonneg (sq_nonneg n)]
  have hN : 169 ≤ n^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 13) hn 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  have hq := largeFraction_lower hn
  rw [neg_div] at hs
  have forbid (i j k : ℤ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
      (hai : i ≤ |a|) (hbj : j ≤ |b|) (hck : k ≤ |c|)
      (hu : 1/(i:ℚ)+1/(j:ℚ)+1/(k:ℚ) < 144/169) : False := by
    linarith only [hs,hq,hu,largeFraction_upper hi hai,largeFraction_upper hj hbj,
      largeFraction_upper hk hck]
  have hA : |a| = 2 := by
    by_contra h
    have hC : |c| ≤ 5 := by
      by_contra hc
      exact forbid 3 3 6 (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by norm_num)
    have hprod : |a| * |b| * |c| ≤ 5*5*5 :=
      mul_le_mul (mul_le_mul (by omega) (by omega) hp'.le (by decide)) hC hp''.le (by decide)
    have hmin := hN.trans (Int.le_of_dvd (mul_pos (mul_pos hp hp') hp'') hd)
    omega
  rw [hA, mul_assoc] at hd
  have hmin := hN.trans (Int.le_of_dvd (mul_pos hp' hp'') (largeFraction_cancel ho hd))
  by_cases hB : |b| = 2
  · have hu (z : ℤ) (hz : 2 ≤ |z|) : -(1/(z:ℚ)) ≤ 1/2 := by
      simpa using largeFraction_upper (by decide : (0:ℤ) < 2) hz
    have hua := hu a ha
    have hub := hu b (by omega)
    have huc := hu c (by omega)
    have ha2 : a = -2 := by
      have h := abs_le.mp hA.le
      rcases largeFraction_sign ha with h' | h'
      · exfalso
        rw [show a = 2 by omega, Int.cast_ofNat] at hs
        linarith only [hs,hq,hub,huc]
      · omega
    have hb2 : b = -2 := by
      have h := abs_le.mp hB.le
      rcases largeFraction_sign hB.ge with h' | h'
      · exfalso
        rw [show b = 2 by omega, Int.cast_ofNat] at hs
        linarith only [hs,hq,hua,huc]
      · omega
    rw [ha2,hb2] at he
    have hw : (2*n-1)*(4*c-(2*n+1)) = 1 := by linear_combination -he
    have hl : |2*n-1| ≤ 1 :=
      Int.le_of_dvd (by decide) ⟨|4*c-(2*n+1)|, by rw [← abs_mul, hw, abs_one]⟩
    have h := abs_le.mp hl
    rcases largeFraction_sign hn with h' | h' <;> omega
  by_cases hB3 : |b| = 3
  · have hC : |c| ≤ 53 := by
      by_contra hc
      exact forbid 2 3 54 (by decide) (by decide) (by decide)
        ha hB3.ge (by omega) (by norm_num)
    rw [hB3] at hmin
    omega
  have hC : |c| ≤ 9 := by
    by_contra hc
    exact forbid 2 4 10 (by decide) (by decide) (by decide)
      ha (by omega) (by omega) (by norm_num)
  have hprod : |b| * |c| ≤ 9*9 := mul_le_mul (by omega) hC hp''.le (by decide)
  omega

/-- No signed sum of three proper unit fractions equals this square
for odd parameters of absolute value at least thirteen. -/
theorem no_large_fraction (n a b c : ℤ) (hn : 13 ≤ |n|) (ho : n % 2 = 1)
    (ha : 2 ≤ |a|) (hb : 2 ≤ |b|) (hc : 2 ≤ |c|)
    (hs : ((n:ℚ)-1)^2 / (n:ℚ)^2 = -1 / (a:ℚ) - 1 / (b:ℚ) - 1 / (c:ℚ)) :
    False := by
  have first (x y z : ℤ) (hx : 2 ≤ |x|) (hy : |x| ≤ |y|) (hz : |x| ≤ |z|)
      (he : ((n:ℚ)-1)^2 / (n:ℚ)^2 = -1 / (x:ℚ) - 1 / (y:ℚ) - 1 / (z:ℚ)) :
      False := by
    rcases le_total |y| |z| with h | h
    · exact largeFraction_sorted n x y z hn ho hx hy h he
    · exact largeFraction_sorted n x z y hn ho hx hz h (by rw [he]; ring)
  rcases le_total |a| |b| with hab | hba
  · rcases le_total |a| |c| with hac | hca
    · exact first a b c ha hab hac hs
    · exact first c a b hc hca (hca.trans hab) (by rw [hs]; ring)
  · rcases le_total |b| |c| with hbc | hcb
    · exact first b a c hb hba hbc (by rw [hs]; ring)
    · exact first c a b hc (hcb.trans hba) hcb (by rw [hs]; ring)

end LU.Arithmetic
