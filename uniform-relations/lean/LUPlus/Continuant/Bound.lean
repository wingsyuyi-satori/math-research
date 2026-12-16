module

public import LUPlus.Continuant.Extract
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# A length bound from a positive sine comparison

If K has k nonzero integer parameters and vanishes at u, then
‖u‖ ≤ 2 cos(π/(k+1)). The proof compares consecutive absolute values with
the sine solution of the constant-coefficient recurrence. It only uses
the scalar three-term recursion and the integer lower bound |nᵢ| ≥ 1.
-/
namespace LU.Continuant

private noncomputable def v (u : ℂ) (ns : List ℤ) : ℝ :=
  ‖(K ns).eval₂ (Int.castRingHom ℂ) u‖

private noncomputable def p (u : ℂ) (ns : List ℤ) : ℝ :=
  ‖(prevK ns).eval₂ (Int.castRingHom ℂ) u‖

private theorem v_step (u : ℂ) (ns : List ℤ) (n : ℤ) (hn : n ≠ 0) :
    ‖u‖ * v u ns ≤ v u (ns ++ [n]) + p u ns := by
  let x := (K ns).eval₂ (Int.castRingHom ℂ) u
  let y := (prevK ns).eval₂ (Int.castRingHom ℂ) u
  have h : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn
  unfold v p
  rw [K_snoc, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Int.coe_castRingHom]
  calc
    ‖u‖ * ‖x‖ ≤ ‖(n : ℂ)‖ * (‖u‖ * ‖x‖) :=
      le_mul_of_one_le_left (by positivity) h
    _ = ‖(n : ℂ) * (u * x)‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖(n : ℂ) * (u * x) - y‖ + ‖y‖ := by
      linarith only [norm_sub_norm_le ((n : ℂ) * (u * x)) y]

private theorem sin_step (x θ : ℝ) :
    Real.sin (x + θ) + Real.sin (x - θ) = 2 * Real.cos θ * Real.sin x := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private theorem compare_step {a b c l r s t z : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hs : 0 ≤ s) (hz : z < t) (he : s + l = z * r)
    (hrec : t * a ≤ c + b) (hi : b * r ≤ a * l) :
    0 < c ∧ a * s ≤ c * r := by
  have h1 := mul_lt_mul_of_pos_right hz (mul_pos ha hr)
  have h2 := mul_le_mul_of_nonneg_right hrec hr.le
  have h3 := congrArg (fun x : ℝ => a * x) he
  have h4 : a * s < c * r := by linarith only [h1, h2, h3, hi]
  exact ⟨pos_of_mul_pos_left ((mul_nonneg ha.le hs).trans_lt h4) hr.le, h4.le⟩

private theorem positive_prefix (u : ℂ) (θ : ℝ) (hθ : 0 < θ)
    (hu : 2 * Real.cos θ < ‖u‖) (ns : List ℤ) (hn : Nonzero ns)
    (hπ : (ns.length + 1 : ℝ) * θ ≤ Real.pi) :
    0 < v u ns ∧ p u ns * Real.sin ((ns.length + 1 : ℝ) * θ) ≤
      v u ns * Real.sin ((ns.length : ℝ) * θ) := by
  induction ns using List.reverseRecOn with
  | nil => simp [v, p]
  | append_singleton ns n ih =>
    obtain ⟨hn', hn0⟩ := (nonzero_snoc _ _).mp hn
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hπ ⊢
    let x := (ns.length + 1 : ℝ) * θ
    have hx : 0 < x := by unfold x; positivity
    have hxπ : x + θ ≤ Real.pi := by unfold x; linarith only [hπ]
    have hm : x < Real.pi := by linarith only [hxπ, hθ]
    obtain ⟨hpos, hle⟩ := ih hn' hm.le
    have hr := Real.sin_pos_of_pos_of_lt_pi hx hm
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (add_pos hx hθ).le hxπ
    have hsine := sin_step x θ
    rw [show x - θ = (ns.length : ℝ) * θ by unfold x; ring] at hsine
    have hres := compare_step hpos hr hs hu hsine (v_step u ns n hn0) hle
    rw [show ((ns.length : ℝ) + 1 + 1) * θ = x + θ by unfold x; ring]
    simpa only [p, prevK_snoc, v] using hres

/-- The degree-dependent spectral bound for all complex continuant roots. -/
theorem root_bound {u : ℂ} {ns : List ℤ} (hn : Nonzero ns)
    (hz : (K ns).eval₂ (Int.castRingHom ℂ) u = 0) :
    ‖u‖ ≤ 2 * Real.cos (Real.pi / (ns.length + 1 : ℝ)) := by
  by_contra! h
  have hp : 0 < Real.pi / (ns.length + 1 : ℝ) := by positivity
  have hh : (ns.length + 1 : ℝ) * (Real.pi / (ns.length + 1 : ℝ)) ≤ Real.pi := by
    have hh' : (ns.length + 1 : ℝ) ≠ 0 := by positivity
    exact le_of_eq (by field_simp)
  have hpos := (positive_prefix u _ hp h ns hn hh).1
  simp [v, hz] at hpos

theorem rational_degree_bound {q : ℚ} {ns : List ℤ} {m : ℕ} (hn : Nonzero ns)
    (hl : ns.length = 2*m+1) (hd : D q ns = 0) :
    |(q : ℝ)| ≤ 4 * Real.cos (Real.pi / (ns.length + 1 : ℝ)) ^ 2 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(q : ℂ)) (by decide : 0 < 2)
  have h := root_bound hn (K_root_of_D hl hd u hu)
  have he : ‖u‖^2 = |(q : ℝ)| := by
    rw [← norm_pow, hu, norm_neg, Complex.norm_ratCast]
  rw [← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

theorem odd_chebyshev_with_bound (q : ℚ) (hq : q ≠ 0) (hb : |q| < 4) :
    ∃ (ns : List ℤ) (m : ℕ), Nonzero ns ∧ 2 ≤ m ∧ ns.length = 2*m+1 ∧
      (K ns).natDegree = 2*m+1 ∧ (K ns).leadingCoeff = ns.prod ∧
      |(q : ℝ)| ≤ 4 * Real.cos (Real.pi / (ns.length + 1 : ℝ)) ^ 2 ∧
      D q ns = 0 ∧ prevD q ns = 1 ∧
      ∀ u : ℂ, u^2 = -(q : ℂ) →
        (K ns).eval₂ (Int.castRingHom ℂ) u = 0 ∧
        (prevK ns).eval₂ (Int.castRingHom ℂ) u = (-1 : ℂ)^m := by
  obtain ⟨ns, m, hn, hm, hl, hdeg, hlc, hd, hp, hu⟩ := odd_chebyshev q hq hb
  exact ⟨ns, m, hn, hm, hl, hdeg, hlc, rational_degree_bound hn hl hd, hd, hp, hu⟩

end LU.Continuant
