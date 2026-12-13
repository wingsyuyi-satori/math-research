module

public import LUPlus.Squares.CentralEqual

@[expose] public section

/-!
# Reduction of a length-five zero to the asymmetric central triple

The central estimate and the classification below are stated over
the integers, so no real or rational division is needed.
-/

namespace LU.Squares

namespace Central

structure Five (n a b c d e : ℤ) : Prop where
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  hd : d ≠ 0
  he : e ≠ 0
  links : Links n (a*b) (d*e)
  eqn : c*coord n (a*b)*coord n (d*e) + a*n^2*coord n (d*e) +
    e*n^2*coord n (a*b) = 0

variable {n a b c d e : ℤ}

theorem Five.reverse (h : Five n a b c d e) : Five n e d c b a := by
  refine ⟨h.he,h.hd,h.hc,h.hb,h.ha,?_,?_⟩
  · rw [mul_comm e d, mul_comm b a]
    exact h.links.symm
  · rw [mul_comm e d, mul_comm b a]
    linear_combination h.eqn

theorem Five.negate (h : Five n a b c d e) : Five n (-a) (-b) (-c) (-d) (-e) := by
  refine ⟨neg_ne_zero.mpr h.ha, neg_ne_zero.mpr h.hb, neg_ne_zero.mpr h.hc,
    neg_ne_zero.mpr h.hd, neg_ne_zero.mpr h.he, ?_, ?_⟩
  · rw [neg_mul_neg,neg_mul_neg]
    exact h.links
  · rw [neg_mul_neg,neg_mul_neg]
    linear_combination -h.eqn

theorem Five.normalize (h : Five n a b c d e) :
    ∃ A B C D E : ℤ, Five n A B C D E ∧ 1 ≤ B ∧ B ≤ |D| := by
  have orient {i j k l m : ℤ} (w : Five n i j k l m) (hs : |j| ≤ |l|) :
      ∃ A B C D E : ℤ, Five n A B C D E ∧ 1 ≤ B ∧ B ≤ |D| := by
    rcases lt_or_gt_of_ne w.hb with hneg | hpos
    · refine ⟨_,_,_,_,_, w.negate, by omega, ?_⟩
      rwa [abs_neg, ← abs_of_neg hneg]
    · exact ⟨_,_,_,_,_, w, by omega, by rwa [← abs_of_pos hpos]⟩
  rcases le_total |b| |d| with hl | hr
  · exact orient h hl
  · exact orient h.reverse hr

private theorem endpoint_estimate {p : ℤ} (hn : 18000 ≤ |n|) (hp : 41 ≤ |p|) :
    39 * |coord n p - p*n^2| < |coord n p| := by
  have hw : |2*n-1| ≤ 3*|n| := by
    rw [abs_le]
    have h1 := neg_le_abs n
    have h2 := le_abs_self n
    omega
  have he : |coord n p - p*n^2| ≤ n^2+|p| * (3*|n|) := by
    rw [show coord n p - p*n^2 = n^2-p*(2*n-1) by unfold coord; ring]
    have h1 := abs_sub (n^2) (p*(2*n-1))
    rw [abs_sq,abs_mul] at h1
    exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hw (abs_nonneg p)) _)
  have h1 : 4920*|n| < n^2 := by linarith only [scale_square hn, hn]
  have h2 := mul_lt_mul_of_pos_left h1 (show 0 < |p| by omega)
  have h3 := mul_le_mul_of_nonneg_right hp (sq_nonneg n)
  have ht : |p| * n^2 ≤ |coord n p| + |coord n p - p*n^2| := by
    have h4 := abs_sub (coord n p) (coord n p - p*n^2)
    rwa [sub_sub_cancel, abs_mul, abs_sq] at h4
  linarith only [he,h2,h3,ht]

private theorem triple_estimate {X Y : ℤ} (hb : b ≠ 0) (hd : d ≠ 0)
    (he : c*X*Y+a*n^2*Y+e*n^2*X = 0)
    (hx : 39*|X-a*b*n^2| < |X|) (hy : 39*|Y-d*e*n^2| < |Y|) :
    39*|c*b*d+b+d| < |b|+|d| := by
  have hz : (c*b*d+b+d)*(X*Y) = (X-a*b*n^2)*d*Y + (Y-d*e*n^2)*b*X := by
    linear_combination b*d*he
  have ht := abs_add_le ((X-a*b*n^2)*d*Y) ((Y-d*e*n^2)*b*X)
  rw [← hz] at ht
  simp only [abs_mul] at ht
  have hx0 : 0 < |X| := lt_of_le_of_lt (by positivity) hx
  have hy0 : 0 < |Y| := lt_of_le_of_lt (by positivity) hy
  have h1 := mul_lt_mul_of_pos_right hx (mul_pos (abs_pos.mpr hd) hy0)
  have h2 := mul_lt_mul_of_pos_right hy (mul_pos (abs_pos.mpr hb) hx0)
  apply lt_of_mul_lt_mul_right _ (mul_nonneg (abs_nonneg X) (abs_nonneg Y))
  linarith only [ht,h1,h2]

private theorem small_middle (hb : 1 ≤ b) (hc : c ≠ 0) (hs : b ≤ |d|)
    (he : 39*|c*b*d+b+d| < b+|d|) : b = 1 ∨ b = 2 ∧ |d| = 2 := by
  by_contra h
  have hb' : 2 ≤ b := by omega
  have hd' : 3 ≤ |d| := by omega
  have hu : b*|d| ≤ |c*b*d| := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < b by omega)]
    have hc' : 1 ≤ |c| := by have := abs_pos.mpr hc; omega
    have hh := mul_le_mul_of_nonneg_right hc' (show 0 ≤ b*|d| by positivity)
    linarith only [hh]
  have h1 := abs_sub (c*b*d+b+d) d
  have h2 := abs_sub (c*b*d+b) b
  rw [add_sub_cancel_right] at h1 h2
  rw [abs_of_pos (show 0 < b by omega)] at h2
  have h3 := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hd')
  linarith only [h1,h2,h3,he,hu,hb',hd']

private theorem classify_middle (hb : 1 ≤ b) (hc : c ≠ 0) (hs : b ≤ |d|)
    (he : 39*|c*b*d+b+d| < |b|+|d|) :
    (b = d ∧ b*c = -2) ∨ (b = 1 ∧ c = -1 ∧ 39 ≤ |d|) := by
  rw [abs_of_pos (show 0 < b by omega)] at he
  have hsmall := small_middle hb hc hs he
  by_cases hsame : |d| = b
  · have h0 : c*b*d+b+d = 0 := by
      apply abs_eq_zero.mp
      have := abs_nonneg (c*b*d+b+d)
      omega
    rcases (abs_eq (show 0 ≤ b by omega)).mp hsame with hd | hd
    · subst d
      left
      refine ⟨rfl, ?_⟩
      apply mul_left_cancel₀ (show b ≠ 0 by omega)
      linear_combination h0
    · subst d
      have hb0 : b ≠ 0 := by omega
      have h1 : c*b*(-b) = 0 := by linear_combination h0
      exact (mul_ne_zero (mul_ne_zero hc hb0) (neg_ne_zero.mpr hb0) h1).elim
  have hb1 : b = 1 := by omega
  subst b
  rw [mul_one] at he
  have hc1 : c = -1 := by
    by_contra h
    have hh : 1 ≤ |c+1| := by
      have := abs_pos.mpr (show c+1 ≠ 0 by omega)
      omega
    have ha := mul_le_mul_of_nonneg_right hh (abs_nonneg d)
    rw [one_mul, ← abs_mul, show (c+1)*d = c*d+1+d-1 by ring] at ha
    have hz := abs_sub (c*d+1+d) 1
    rw [abs_one] at hz
    omega
  rw [hc1, show (-1:ℤ)*d+1+d = 1 by ring, abs_one] at he
  exact Or.inr ⟨rfl,hc1,by omega⟩

private theorem Five.no_equal (h : Five n a b c d e) (hn : 18000 ≤ |n|)
    (ho : n % 2 = 1) (hbd : b = d) (hbc : b*c = -2) : False := by
  subst d
  apply h.links.not_equal_middle hn ho
  have hx : coord n (a*b) = n^2 + (n-1)^2*(a*b) := rfl
  have hy : coord n (b*e) = n^2 + (n-1)^2*(b*e) := rfl
  linear_combination (n-1)^2*b*h.eqn - (n-1)^2*coord n (a*b)*coord n (b*e)*hbc +
    n^2*coord n (b*e)*hx + n^2*coord n (a*b)*hy

theorem Five.asymmetric (h : Five n a b c d e) (hn : 18000 ≤ |n|)
    (ho : n % 2 = 1) :
    ∃ A D E : ℤ, 41 ≤ |A| ∧ 39 ≤ |D| ∧ E ≠ 0 ∧ Five n A 1 (-1) D E := by
  obtain ⟨A,B,C,D,E,w,hb,hs⟩ := h.normalize
  have hab := w.links.large hn ho (mul_ne_zero w.ha w.hb)
  have hde := w.links.symm.large hn ho (mul_ne_zero w.hd w.he)
  have he := triple_estimate w.hb w.hd w.eqn (endpoint_estimate hn hab)
    (endpoint_estimate hn hde)
  rcases classify_middle hb w.hc hs he with ⟨hbd,hbc⟩ | ⟨rfl,rfl,hd⟩
  · exact (w.no_equal hn ho hbd hbc).elim
  · rw [mul_one] at hab
    exact ⟨A,D,E,hab,hd,w.he,w⟩

end Central

/-- Large odd square parameters reduce to the asymmetric central triple
    after reversal and a simultaneous sign change if needed. -/
theorem reduceFive (n a b c d e : ℤ) (hn : 18000 ≤ |n|) (ho : n % 2 = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hz : let X := n^2+(n-1)^2*a*b
          let Y := n^2+(n-1)^2*d*e
          c*X*Y+a*n^2*Y+e*n^2*X = 0)
    (hne : a*b ≠ d*e)
    (hdiv : (n^2+(n-1)^2*a*b) ∣ n^4*(n^2+(n-1)^2*d*e))
    (hrev : (n^2+(n-1)^2*d*e) ∣ n^4*(n^2+(n-1)^2*a*b)) :
    ∃ A D E : ℤ, 41 ≤ |A| ∧ 39 ≤ |D| ∧ E ≠ 0 ∧
      (let X := n^2+(n-1)^2*A
       let Y := n^2+(n-1)^2*D*E;
       -X*Y+A*n^2*Y+E*n^2*X = 0 ∧ X ∣ n^4*Y ∧ Y ∣ n^4*X) := by
  have w : Central.Five n a b c d e := by
    refine ⟨ha,hb,hc,hd,he,⟨hne,?_,?_⟩,?_⟩
    · simpa only [Central.coord, mul_assoc] using hdiv
    · simpa only [Central.coord, mul_assoc] using hrev
    · simpa only [Central.coord, mul_assoc] using hz
  obtain ⟨A,D,E,hA,hD,hE,w'⟩ := w.asymmetric hn ho
  refine ⟨A,D,E,hA,hD,hE,?_⟩
  simpa only [Central.coord, mul_one, one_mul, neg_mul, mul_assoc] using
    And.intro w'.eqn (And.intro w'.links.fwd w'.links.bwd)

end LU.Squares
