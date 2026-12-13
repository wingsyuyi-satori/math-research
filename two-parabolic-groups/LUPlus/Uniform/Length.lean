module

public import LUPlus.Uniform.DegreeLaw
public import LUPlus.Continuant.Gap

@[expose] public section

/-!
# Content obstruction and the two-sided length theorem

The integer evaluations at either endpoint give an elementary bound
even when the constraint is a constant. No division in the tested
rings is involved.
-/
namespace LU.Uniform
open LU.Continuant LU.Simultaneous Polynomial
noncomputable section

variable {p : ℤ[X]} {w : Word} {t : ℤ}

private theorem off_bound {a e b : ℤ} (ha : 2 * |a| + 1 ≤ b) (he : 4 * |e| + 1 ≤ b)
    (ht : |t| = 4) :
    2 * |a+1+t*e| + 1 ≤ b*3 ∧ 2 * |a-1-t*e| + 1 ≤ b*3 := by
  have hb := abs_add_le (a+1) (t*e)
  have hc := abs_sub (a-1) (t*e)
  have hd := abs_add_le a 1
  have hf := abs_sub a 1
  rw [abs_mul,ht] at hb hc
  rw [abs_one] at hd hf
  constructor <;> linarith

private theorem diag_bound {a b d : ℤ} (ha : 2 * |a| + 1 ≤ b) (hd : 4 * |d| + 1 ≤ b) :
    4 * |d+a| + 1 ≤ b*3 ∧ 4 * |d-a| + 1 ≤ b*3 := by
  constructor <;> linarith [abs_add_le d a,abs_sub d a]

theorem coeff_bound (ht : |t| = 4) (w : Word) :
    2 * |atZ t (coeffs w).lo| + 1 ≤ 3^w.length ∧
    2 * |atZ t (coeffs w).up| + 1 ≤ 3^w.length ∧
    4 * |atZ t (coeffs w).lu| + 1 ≤ 3^w.length ∧
    4 * |atZ t (coeffs w).ul| + 1 ≤ 3^w.length := by
  induction w with
  | nil => simp [coeffs]
  | cons i w ih =>
    obtain ⟨hl,hu,hd,he⟩ := ih
    have h₁ := off_bound hl he ht
    have h₂ := off_bound hu hd ht
    have h₃ := diag_bound hu hd
    have h₄ := diag_bound hl he
    have h₅ : 0 ≤ (3:ℤ)^w.length := by positivity
    cases i <;> simp only [coeffs,prepend,List.length_cons,pow_succ,
      map_add,map_sub,map_mul,map_one,atZ_X] <;>
      refine ⟨?_,?_,?_,?_⟩ <;> linarith

private theorem atZ_real (t : ℤ) (f : ℤ[X]) :
    atZ (t:ℝ) f = (atZ t f : ℝ) := by
  have h := atZ_hom ((Int.castRingHom ℝ).comp (atZ t)) f
  simpa using h

private theorem endpoint_nonzero (ht : |t| = 4) (hw : Reduced w) (hne : w ≠ []) :
    ¬ (atZ t (coeffs w).lo = 0 ∧ atZ t (coeffs w).up = 0 ∧
       atZ t (coeffs w).lu = 0 ∧ atZ t (coeffs w).ul = 0) := by
  rintro ⟨hl,hu,hd,he⟩
  have hn : |(t:ℚ)| = 4 := by exact_mod_cast ht
  have hz : (t:ℚ) ≠ 0 := by intro h; norm_num [h] at hn
  have hv : LU.eval ((t:ℚ):ℝ) w = 1 := by
    rw [real_form]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atZ_real,hl,hu,hd,he]
  have hh := syllable_gap hz hw hne hv
  rw [hn] at hh
  norm_num at hh

theorem endpoint_lower (ht : |t| = 4) (hw : Reduced w) (hne : w ≠ [])
    (hc : DividesCoeffs p w) : 2 * |atZ t p| + 1 ≤ 3^w.length := by
  by_contra h
  have vanishes (a : ℤ[X]) (ha : p ∣ a) (hb : 2 * |atZ t a| + 1 ≤ 3^w.length) :
      atZ t a = 0 := by
    obtain ⟨r,hr⟩ := ha
    rw [hr,map_mul] at hb ⊢
    by_contra hn
    have he : atZ t r ≠ 0 := right_ne_zero_of_mul hn
    have hh : 1 ≤ |atZ t r| := by have := abs_pos.mpr he; omega
    rw [abs_mul] at hb
    exact h (by nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (atZ t p))])
  obtain ⟨hl,hu,hd,he⟩ := coeff_bound ht w
  exact endpoint_nonzero ht hw hne ⟨vanishes _ hc.1 hl,vanishes _ hc.2.1 hu,
    vanishes _ hc.2.2.1 (by linarith [abs_nonneg (atZ t (coeffs w).lu)]),
    vanishes _ hc.2.2.2 (by linarith [abs_nonneg (atZ t (coeffs w).ul)])⟩

theorem length_lower (hp : p ≠ 0) (h₁ : p ≠ 1) (h₂ : p ≠ -1)
    {m : ℕ} (hm : 0 < m) (hw : Reduced w) (hne : w ≠ [])
    (hc : DividesCoeffs (p^m) w) : m < 2*w.length := by
  by_cases hd : p.natDegree = 0
  · obtain ⟨c,rfl⟩ : ∃ c : ℤ, p = C c := ⟨_,eq_C_of_natDegree_eq_zero hd⟩
    have h₀ : c ≠ 0 := fun h => hp (by rw [h,map_zero])
    have hpos : c ≠ 1 := fun h => h₁ (by rw [h,map_one])
    have hneg : c ≠ -1 := fun h => h₂ (by rw [h,map_neg,map_one])
    have hc₂ : 2 ≤ |c| := by
      rcases le_total 0 c with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have hb := endpoint_lower (show |(4:ℤ)| = 4 by decide) hw hne hc
    rw [map_pow,atZ_C,Int.cast_id,abs_pow] at hb
    by_contra! he
    have hm' : (3:ℤ)^w.length ≤ |c|^m := by
      calc
        _ ≤ ((2:ℤ)^2)^w.length := pow_le_pow_left₀ (by decide) (by decide) _
        _ = 2^(2*w.length) := (pow_mul _ _ _).symm
        _ ≤ 2^m := pow_le_pow_right₀ (by decide) he
        _ ≤ _ := pow_le_pow_left₀ (by decide) hc₂ _
    linarith [show (0:ℤ) ≤ |c|^m by positivity]
  · have hh := Nat.mul_le_mul_left m (show 1 ≤ p.natDegree by omega)
    have ha := polynomial_syllables (p:=p^m) (by
      rw [natDegree_pow]; exact Nat.mul_pos hm (by omega)) hw hne hc
    rw [natDegree_pow] at ha
    have := syllableCount_le hw
    omega

/-- Both quantifiers are essential. Every witness has the lower bound,
and a single constant gives short witnesses at all positive orders. -/
theorem length_window (p : ℤ[X]) (hp : p ≠ 0) (h₁ : p ≠ 1) (h₂ : p ≠ -1)
    (h : ∀ z : ℂ, atZ z p = 0 → Related z) :
    ∃ C₀ : ℕ, ∀ m : ℕ, 0 < m →
      (∀ w : Word, Reduced w → w ≠ [] → DividesCoeffs (p^m) w → m < 2*w.length) ∧
      (∃ w : Word, Reduced w ∧ w ≠ [] ∧ DividesCoeffs (p^m) w ∧ w.length ≤ C₀*m) := by
  obtain ⟨v,hv,hne,hu⟩ := polynomial_law.{0} p hp h
  refine ⟨8*(v.length+5),?_⟩
  intro m hm
  obtain ⟨w,hw,hl,hd⟩ := lift_linear hp hv hne ((universal_iff_coeffs p hp v).mp hu) m hm
  exact ⟨fun _ hr hn hc => length_lower hp h₁ h₂ hm hr hn hc,
    w,hw.reduced, hw.ne_nil,hd,hl⟩

end
end LU.Uniform
