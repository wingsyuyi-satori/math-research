module

public import LUPlus.Arithmetic.Inner
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace LU.Squares.Prefix

private theorem edge (n a b c d : ℤ) (hn : 21 ≤ n) (hab : a*b = -1)
    (hz : n^2 * (a*b+c*d) + (n^2+(n-1)^2*b*c)*a*d = -n^2-2*n-3) :
    False := by
  have he : d*((2*n-1)*c+n^2*a) = -(2*n+3) := by
    linear_combination hz - (n^2 + (n-1)^2*c*d)*hab
  have hd : a*d ∣ 2*n+3 := by
    refine ⟨b*((2*n-1)*c+n^2*a),?_⟩
    linear_combination -d*((2*n-1)*c+n^2*a)*hab + he
  have hw : 2*n-1 ∣ a*d + 16 := by
    refine ⟨-((2*n+1)*a*d+4*c*d+4),?_⟩
    linear_combination 4*he
  have hl := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
  have hl1 : -(2*n+3) ≤ a*d ∧ a*d ≤ 2*n+3 := by omega
  obtain ⟨s,hs⟩ := hw
  have hs0 : s = 0 ∨ s = 1 := by
    by_contra hh
    have hv : s ≤ -1 ∨ s ≥ 2 := by omega
    rcases hv with hv|hv
    · have ht := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*n-1 by omega)
      linarith
    · have ht := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*n-1 by omega)
      linarith
  rcases hs0 with rfl|rfl
  · have : a*d = -16 := by linarith
    rw [this] at hd
    obtain ⟨k,hk⟩ := hd
    omega
  · have h20 : a*d ∣ 20 := by
      have : (2*n+3)-a*d=20 := by linarith
      rw [← this]
      exact dvd_sub hd (dvd_refl _)
    have hb := Int.le_of_dvd (by norm_num : (0:ℤ) < 20) h20
    linarith

private theorem factor_lower (n x : ℤ) (hn : 21 ≤ n) (hx : x ≠ 0) (hm : x ≠ -1) :
    2*n^2*|x| ≤ 5*|n^2+(n-1)^2*x| := by
  have ht : 9*n^2 ≤ 10*(n-1)^2 := by nlinarith [sq_nonneg (n-21)]
  have hh := sq_nonneg n
  rcases lt_or_gt_of_ne hx with h|h
  · rw [abs_of_neg h]
    have h' : 2 ≤ -x := by omega
    have h1 := mul_le_mul_of_nonneg_right ht (show 0 ≤ -x by omega)
    have h2 := mul_le_mul_of_nonneg_left h' hh
    linarith only [h1,h2,neg_le_abs (n^2+(n-1)^2*x)]
  · rw [abs_of_pos h]
    have h1 := mul_le_mul_of_nonneg_right ht h.le
    have h2 := mul_nonneg hh h.le
    linarith only [hh,h1,h2,le_abs_self (n^2+(n-1)^2*x)]

theorem centralBound (n a b c d : ℤ) (hn : 21 ≤ n) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hz : n^2 * (a*b+c*d) + (n^2+(n-1)^2*b*c)*a*d = -n^2-2*n-3) :
    |b*c| ≤ 12 := by
  have hA : a*b ≠ -1 := fun h => edge n a b c d hn h hz
  have hB : c*d ≠ -1 := by
    intro h
    exact edge n d c b a hn (by rwa [mul_comm]) (by linear_combination hz)
  let T := n^2
  let S := (n-1)^2
  have hp : 0 < T := by unfold T; positivity
  have hq : 0 ≤ S := sq_nonneg _
  have hst : S ≤ T := by unfold S T; nlinarith
  have hH : |4*n-3| ≤ T^2 := by
    rw [abs_of_pos (by omega : 0 < 4*n-3)]
    have hh : 4*n-3 ≤ T := by unfold T; nlinarith [sq_nonneg (n-2)]
    exact hh.trans (by nlinarith)
  have he : (T+S*(a*b))*(T+S*(c*d)) = (4*n-3) - S*T*(a*d) := by
    unfold T S
    linear_combination (n-1)^2 * hz
  have ha' : 1 ≤ |a*d| := abs_pos.mpr (mul_ne_zero ha hd)
  have hm : |(T+S*(a*b))*(T+S*(c*d))| ≤ 2*T^2 * |a*d| := by
    rw [he]
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg hq,abs_of_pos hp]
    have h1 := mul_le_mul_of_nonneg_left ha' (sq_nonneg T)
    have h2 := mul_le_mul_of_nonneg_right hst hp.le
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (a*d))
    linarith
  have h1 := factor_lower n (a*b) hn (mul_ne_zero ha hb) hA
  have h2 := factor_lower n (c*d) hn (mul_ne_zero hc hd) hB
  have hu : (T^2*|a*d|)*(4*|b*c|) ≤ (T^2*|a*d|)*50 := by
    calc
      _ = (2*T*|a*b|)*(2*T*|c*d|) := by simp only [abs_mul]; ring
      _ ≤ (5*|T+S*(a*b)|)*(5*|T+S*(c*d)|) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 25*|(T+S*(a*b))*(T+S*(c*d))| := by rw [abs_mul]; ring
      _ ≤ _ := by linarith only [hm]
  have hm0 : 0 < T^2*|a*d| := mul_pos (by positivity) (by omega)
  have ht := le_of_mul_le_mul_left hu hm0
  omega

end LU.Squares.Prefix
