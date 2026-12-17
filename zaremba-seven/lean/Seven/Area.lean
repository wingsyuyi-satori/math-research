import Seven.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Ring.Abs

/-!
A lower bound for the area of any nonzero integral approximation vector.
This uses the division steps directly, with no appeal to a real continued
fraction theorem or to a best-approximation convention.
-/

namespace Seven

private theorem next_width_pos {E D H J u v d : ℤ}
    (hn : 0 < D) (he : d*D ≤ E) (hE : 0 ≤ E) (hh : 0 ≤ H) (hj : 0 < J)
    (hu : 0 < u) (short : |u*E-v*D| < D) :
    H+d*J ≤ |u*H+v*J| := by
  have uv := (abs_lt.mp short).2
  have hi : d ≤ v := by
    have hen := mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) hE
    by_contra! lt
    have := mul_le_mul_of_nonneg_right (show v+1 ≤ d by omega) hn.le
    linarith
  apply le_trans _ (le_abs_self _)
  have hu' := mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) hh
  have hv' := mul_le_mul_of_nonneg_right hi hj.le
  linarith

private theorem next_width {E D H J u v d : ℤ}
    (hn : 0 < D) (he : d*D ≤ E) (hE : 0 ≤ E) (hh : 0 ≤ H) (hj : 0 < J)
    (hne : u*E-v*D ≠ 0) (short : |u*E-v*D| < D) :
    H+d*J ≤ |u*H+v*J| := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have ht : |(-u)*E-(-v)*D| < D := by
      rw [show (-u)*E-(-v)*D = -(u*E-v*D) by ring,abs_neg]
      exact short
    have := next_width_pos hn he hE hh hj (neg_pos.mpr hu) ht
    rwa [show (-u)*H+(-v)*J = -(u*H+v*J) by ring,abs_neg] at this
  · subst u
    simp only [zero_mul,zero_sub,abs_neg,abs_mul,abs_of_pos hn] at short
    have hv : v ≠ 0 := by intro h; simp [h] at hne
    have h1 : 1 ≤ |v| := by
      have := abs_pos.mpr hv
      omega
    have := mul_le_mul_of_nonneg_right h1 hn.le
    linarith
  · exact next_width_pos hn he hE hh hj hu short

private theorem rectangle {K n a : ℕ} (st : Steps K n a)
    (H J u v : ℤ) (hh : 0 ≤ H) (hj : 0 < J) (hle : H ≤ J)
    (hb : J ≤ |u*H+v*J|) (he : u*n-v*a ≠ 0) :
    (n:ℤ)*J+(a:ℤ)*H < ((K:ℤ)+2)*|u*H+v*J| * |u*n-v*a| := by
  induction st generalizing H J u v with
  | stop n =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero,add_zero] at he ⊢
    have hu : u ≠ 0 := fun h => he (by simp [h])
    have h1 : 1 ≤ |u| := by have := abs_pos.mpr hu; omega
    have hn : (0:ℤ)<n := by
      have hn : n ≠ 0 := by intro h; simp [h] at he
      omega
    have he' : (n:ℤ) ≤ |u*n| := by
      rw [abs_mul,abs_of_pos hn]
      simpa using mul_le_mul_of_nonneg_right h1 hn.le
    calc
      _ = 1*J*(n:ℤ) := by ring
      _ < ((K:ℤ)+2)*J*(n:ℤ) := by gcongr; omega
      _ ≤ _ := by gcongr
  | @step n a ha h1 hK _ ih =>
    let d : ℤ := (n/a:ℕ)
    let r : ℤ := (n%a:ℕ)
    have hd : 1 ≤ d := by unfold d; exact_mod_cast h1
    have hda : d ≤ (K:ℤ) := by unfold d; exact_mod_cast hK
    have hD : (0:ℤ) < a := by omega
    have hr : 0 ≤ r := by unfold r; exact_mod_cast Nat.zero_le (n%a)
    have hr' : r < (a:ℤ) := by unfold r; exact_mod_cast Nat.mod_lt n ha
    have heq : (n:ℤ) = d*a+r := by
      unfold d r
      rw [mul_comm]
      exact_mod_cast (Nat.div_add_mod n a).symm
    by_cases short : |u*n-v*a| < (a:ℤ)
    · have hn' : d*a ≤ (n:ℤ) := by omega
      have hw := next_width hD hn' (by omega) hh hj he short
      have hJ := mul_le_mul_of_nonneg_right hd hj.le
      have hle' : J ≤ H+d*J := by linarith
      have hwid : (v-d*u)*J+u*(H+d*J) = u*H+v*J := by ring
      have herr : (v-d*u)*a-u*r = -(u*n-v*a) := by rw [heq]; ring
      have he' : (v-d*u)*a-u*r ≠ 0 := by rw [herr]; exact neg_ne_zero.mpr he
      have hi := ih J (H+d*J) (v-d*u) u hj.le (by omega) hle' (by rwa [hwid]) he'
      change (a:ℤ)*(H+d*J)+r*J < ((K:ℤ)+2)*|(v-d*u)*J+u*(H+d*J)| * |(v-d*u)*a-u*r| at hi
      rw [hwid,herr,abs_neg] at hi
      rw [show (n:ℤ)*J+(a:ℤ)*H = (a:ℤ)*(H+d*J)+r*J by rw [heq]; ring]
      exact hi
    · have hge : (a:ℤ) ≤ |u*n-v*a| := by omega
      have h0 := mul_le_mul_of_nonneg_right hda hD.le
      have hn' : (n:ℤ) < ((K:ℤ)+1)*a := by linarith
      calc
        _ < (((K:ℤ)+1)*a)*J+(a:ℤ)*J :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hn' hj)
            (mul_le_mul_of_nonneg_left hle hD.le)
        _ = ((K:ℤ)+2)*J*(a:ℤ) := by ring
        _ ≤ _ := by gcongr

theorem Steps.area {K n a : ℕ} (st : Steps K n a)
    {b t : ℤ} (hb : b ≠ 0) (he : b*a-t*n ≠ 0) :
    (n:ℤ) < ((K:ℤ)+2)*|b| * |b*a-t*n| := by
  have h1 : 1 ≤ |b| := by have := abs_pos.mpr hb; omega
  have h := rectangle st 0 1 t b (by decide) (by decide) (by decide)
    (by simpa using h1) (by simpa only [ne_eq,sub_eq_zero,eq_comm] using he)
  simpa only [mul_one,mul_zero,zero_add,add_zero,abs_sub_comm (t*n)] using h

end Seven
