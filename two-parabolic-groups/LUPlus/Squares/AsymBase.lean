module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Auxiliary bounds for the asymmetric triple

We work over the integers throughout. All finite checks reduce in the
kernel. The polynomial identities use the signed parameter h.
-/
namespace LU.Squares.Asym

theorem absAdd {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le _ _).trans (add_le_add hx hy)

theorem absSub {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x-y| ≤ a+b := (abs_sub _ _).trans (add_le_add hx hy)

theorem absMul {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem oneAbs {z : ℤ} (hz : z ≠ 0) : 1 ≤ |z| := by
  have := abs_pos.mpr hz
  omega

theorem absLeDvd {x y : ℤ} (hd : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| := by
  obtain ⟨k,hk⟩ := hd
  exact Int.le_of_dvd (abs_pos.mpr hy) ⟨|k|, by rw [hk, abs_mul]⟩

theorem hBounds {h : ℤ} (hn : 18000 ≤ |h|) :
    h ≠ 0 ∧ h+1 ≠ 0 ∧ 2*h+1 ≠ 0 := by
  have h0 : h ≠ 0 := abs_ne_zero.mp (by omega)
  refine ⟨h0, ?_, by omega⟩
  intro he
  have := show h = -1 by omega
  norm_num [this] at hn

theorem absDiff {h u H : ℤ} (hH : H = u*(h+1)^2-4*h-3) :
    |H-u*h^2| ≤ 2 * |u| * |h| + |u| + 4 * |h| + 3 := by
  rw [show H-u*h^2 = 2*u*h+u-4*h-3 by rw [hH]; ring]
  apply absSub _ (by norm_num)
  apply absSub _ (by norm_num [abs_mul])
  exact abs_add_le _ _ |>.trans (by norm_num [abs_mul])

theorem absH {h u H : ℤ} (hn : 18000 ≤ |h|) (hu : 1 ≤ |u|)
    (hH : H = u*(h+1)^2-4*h-3) :
    99 * |u| * |h|^2 ≤ 100 * |H| ∧ |H| ≤ 2 * |u| * |h|^2 := by
  have hd : |H-u*h^2| ≤ 7 * |u| * |h| := by
    apply (absDiff hH).trans
    nlinarith only [hn, hu, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hn)]
  have he := abs_le.mp ((abs_abs_sub_abs_le H (u*h^2)).trans hd)
  rw [abs_mul,abs_pow] at he
  have hmul := mul_le_mul_of_nonneg_right hn (show 0 ≤ |u| * |h| by positivity)
  constructor <;> linarith only [he.1,he.2,hmul,mul_nonneg (abs_nonneg u) (abs_nonneg h)]

private theorem reducePower {H h a b : ℤ} {k : ℕ}
    (hd : H ∣ h^k) (he : a = H + b*h) : H ∣ a^k := by
  have heq : a ≡ b*h [ZMOD H] := Int.modEq_of_dvd ⟨-1,by rw [he]; ring⟩
  apply (heq.pow k).dvd_iff.mpr
  rw [mul_pow]
  exact dvd_mul_of_dvd_right hd _

/-- A small divisor of h^8 in the required residue class must still
have a large leading coefficient. -/
theorem uLower {h u H : ℤ} (hn : 18000 ≤ |h|) (hd : H ∣ h^8)
    (hH : H = u*(h+1)^2-4*h-3) : 11 ≤ |u| := by
  have hd' : H ∣ (u-3)^8 :=
    reducePower (b := 4-u*(h+2)) hd (by rw [hH]; ring)
  by_cases hz : u = 0
  · subst u
    have hs := absLeDvd hd' (by decide)
    norm_num at hs
    have hb := abs_le.mp hs
    have h' : |h| ≤ 2000 := by rw [hH] at hb; apply abs_le.mpr; constructor <;> omega
    omega
  by_cases hu3 : u = 3
  · subst u
    have hfac : H = h*(3*h+2) := by rw [hH]; ring
    obtain ⟨k,hk⟩ := hd
    have hdiv : 3*h+2 ∣ h^7 := by
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ (hBounds hn).1
      rw [hfac] at hk
      linear_combination hk
    have hd2 := reducePower (a := 2) (b := -3) hdiv (by ring)
    have hs := absLeDvd hd2 (by decide)
    norm_num at hs
    have hb := abs_le.mp hs
    have h' : |h| ≤ 100 := by apply abs_le.mpr; constructor <;> omega
    omega
  have hu := oneAbs hz
  have hl := (absH hn hu hH).1
  have hx := absLeDvd hd' (pow_ne_zero 8 (sub_ne_zero.mpr hu3))
  rw [abs_pow] at hx
  by_contra h
  have hsmall : |u-3| ≤ |u|+3 := absSub le_rfl (by norm_num)
  have hup : |u-3|^8 ≤ 13^7 * (4*|u|) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by omega) 7) (by omega)
      (abs_nonneg _) (by decide)
  have hl' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 18000) hn 2) (abs_nonneg u)
  linarith only [hl,hl',hx,hup,hu]

/-- The exceptional product of the two middle parameters equal to one. -/
theorem unitEquation {h e : ℤ} (hn : 18000 ≤ |h|) (he : e ≠ 0)
    (hq : (h+1)*e^2-(6*h^2+4*h+2)*e+4*h^2*(h+1)=0) : False := by
  let t := e^2-(6*h-2)*e+4*h^2
  have ht : 4*e=(h+1)*t := by dsimp [t]; linear_combination -hq
  have hp := (hBounds hn).2.1
  have ht0 : t ≠ 0 := by intro hz; rw [hz] at ht; simp [he] at ht
  have heq : (h+1)^2*t^2-(24*h^2+16*h+8)*t+64*h^2=0 := by
    have hq' : (h+1)*(4*e)^2-(24*h^2+16*h+8)*(4*e)+64*h^2*(h+1)=0 := by
      linear_combination 16*hq
    rw [ht] at hq'
    apply mul_left_cancel₀ hp
    linear_combination hq'
  have hc : |24*h^2+16*h+8| ≤ 25*|h|^2 := by
    have hc' : |24*h^2+16*h+8| ≤ 24*|h|^2+16*|h|+8 :=
      absAdd (absAdd (by norm_num [abs_mul,abs_pow]) (by norm_num [abs_mul])) (by norm_num)
    nlinarith only [hc',hn,mul_le_mul_of_nonneg_right hn (abs_nonneg h)]
  have hl : |h+1|^2 * |t|^2 ≤ 25*|h|^2*|t|+64*|h|^2 := by
    rw [← abs_pow, ← abs_pow, ← abs_mul,
      show (h+1)^2*t^2=(24*h^2+16*h+8)*t-64*h^2 by linarith only [heq]]
    exact absSub (absMul hc le_rfl) (by norm_num [abs_mul,abs_pow])
  have hrel : |h| ≤ 2*|h+1| := by
    have hab := abs_sub_abs_le_abs_sub h (h+1)
    rw [show h-(h+1)=-1 by ring] at hab
    norm_num at hab
    omega
  have hu : |t| < 120 := by
    have hmul := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hrel 2) (sq_nonneg |t|)
    have hsmall : |t|^2 ≤ 100*|t|+256 := by
      apply le_of_mul_le_mul_left _ (show 0 < |h|^2 by
        exact sq_pos_of_ne_zero (by omega))
      linarith only [hl,hmul]
    by_contra h
    nlinarith only [hsmall, show 120 ≤ |t| by omega]
  have hd : h ∣ t*(t-8) :=
    ⟨-(h*(t^2-24*t+64)+(2*t^2-16*t)),by linear_combination heq⟩
  have hz : t*(t-8) = 0 := by
    by_contra hne
    have hs := absLeDvd hd hne
    have hsub : |t-8| ≤ |t|+8 := absSub le_rfl (by norm_num)
    have hmax : |t*(t-8)| ≤ 119*127 := absMul (by omega) (by omega)
    omega
  have ht8 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht0)
  rw [ht8] at heq
  have hz' : h^2 = 0 := by linarith only [heq]
  exact pow_ne_zero 2 (hBounds hn).1 hz'

end LU.Squares.Asym
