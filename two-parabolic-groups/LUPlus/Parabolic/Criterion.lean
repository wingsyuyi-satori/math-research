module

public import LUPlus.Parabolic.NormalForm
public import LUPlus.Parabolic.PingPong
public import LUPlus.Parabolic.Elliptic

@[expose] public section

/-!
# The rational one-parabolic criterion

The trace progression is an arithmetic progression. The boundary values
±2 belong on the free side of the test when the entire progression avoids
the open elliptic interval and its step is nonzero.
-/
namespace LU.Parabolic
open Matrix.SpecialLinearGroup

theorem upper_neg (d : ℚ) : upper (-d) = (upper d)⁻¹ := by
  apply Subtype.ext
  rw [coe_inv,Matrix.adjugate_fin_two]
  simp

theorem upper_pow (x : ℚ) (n : ℕ) : upper x ^ n = upper (n*x) := by
  induction n with
  | zero =>
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ,ih]
    apply Subtype.ext
    rw [coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    ring

theorem upper_zpow (d : ℚ) (n : ℤ) : upper d ^ n = upper (n*d) := by
  cases n with
  | ofNat n => simp [upper_pow]
  | negSucc n =>
    rw [zpow_negSucc,upper_pow,← upper_neg]
    congr 1
    push_cast
    ring

theorem shifted (t d : ℚ) (hd : d ≠ 0) (n : ℤ) :
    Marked (standard t) (upper d) ↔ Marked (standard (t+n*d)) (upper d) := by
  have hy : tr (upper d) = 2 := by norm_num [tr,Matrix.trace_fin_two]
  have ht : tr (standard t * upper d ^ n) = t+n*d := by
    rw [upper_zpow]
    simp [tr,Matrix.trace_fin_two]
  have hδ : delta (standard t * upper d ^ n) (upper d) = d := by
    rw [upper_zpow]
    simp [delta,tr,Matrix.trace_fin_two]
  have hh := standard_iff (standard t * upper d ^ n) (upper d) hy (by rwa [hδ])
  rwa [ht,hδ,marked_shift] at hh

theorem strip_at_ceil (t d : ℚ) (hd : 0 < d) (h : ∀ n : ℤ, 2 ≤ |t+n*d|) :
    let n := ⌈(2-t)/d⌉
    2 ≤ t+n*d ∧ t+n*d+2 ≤ d := by
  let n := ⌈(2-t)/d⌉
  have hi : 2-t ≤ n*d := (div_le_iff₀ hd).mp (Int.le_ceil _)
  have hl : (n:ℚ)-1 < (2-t)/d := by
    have hx : (n:ℚ) < (2-t)/d + 1 := Int.ceil_lt_add_one _
    linarith
  have hu := (lt_div_iff₀ hd).mp hl
  have hh := h (n-1)
  push_cast at hh
  change 2 ≤ t+n*d ∧ t+n*d+2 ≤ d
  refine ⟨by linarith,?_⟩
  by_contra! he
  exact (not_lt.mpr hh) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem strip (t d : ℚ) (hd : 0 < d) (h : ∀ n : ℤ, 2 ≤ |t+n*d|) :
    ∃ n : ℤ, 2 ≤ t+n*d ∧ t+n*d+2 ≤ d :=
  ⟨⌈(2-t)/d⌉,strip_at_ceil t d hd h⟩

theorem standard_criterion (t d : ℚ) (hd : d ≠ 0) :
    Marked (standard t) (upper d) ↔ ∀ n : ℤ, 2 ≤ |t+n*d| := by
  constructor
  · intro h n
    by_contra! he
    exact elliptic _ d he ((shifted t d hd n).mp h)
  · intro h
    have pos (u : ℚ) (hu : 0 < u) (hh : ∀ n : ℤ, 2 ≤ |t+n*u|) :
        Marked (standard t) (upper u) := by
      obtain ⟨n,hn,hs⟩ := strip t u hu hh
      exact (shifted t u hu.ne' n).mpr (free_strip hn hs)
    rcases lt_or_gt_of_ne hd with hn|hp
    · rw [← marked_flip,← upper_neg]
      exact pos (-d) (neg_pos.mpr hn) (fun n => by simpa using h (-n))
    · exact pos d hp h

/-- A trace-only test with no basis or normal form as a hypothesis. -/
theorem criterion (X Y : SL2Q) (hy : tr Y = 2) :
    Marked X Y ↔ delta X Y ≠ 0 ∧ ∀ n : ℤ, 2 ≤ |tr X + n * delta X Y| := by
  by_cases hd : delta X Y = 0
  · exact iff_of_false (degenerate X Y hy hd) (fun h => h.1 hd)
  rw [standard_iff X Y hy hd,standard_criterion _ _ hd, and_iff_right hd]

/-- Only the two consecutive terms bracketing the elliptic interval
need to be checked. -/
theorem finite_test (X Y : SL2Q) (hy : tr Y = 2) :
    Marked X Y ↔ ∃ n : ℤ, 2 ≤ tr X + n * |delta X Y| ∧
      tr X + n * |delta X Y| + 2 ≤ |delta X Y| := by
  rw [criterion X Y hy]
  constructor
  · rintro ⟨hd,h⟩
    apply strip _ _ (abs_pos.mpr hd)
    intro n
    rcases lt_or_gt_of_ne hd with hn|hp
    · rw [abs_of_neg hn]; simpa using h (-n)
    · rw [abs_of_pos hp]; exact h n
  · rintro ⟨n,h₀,h₁⟩
    have ha : 0 < |delta X Y| := by linarith
    have h (k : ℤ) : 2 ≤ |tr X + k * abs (delta X Y)| := by
      by_cases hk : n ≤ k
      · have he := mul_le_mul_of_nonneg_right (show (n:ℚ) ≤ k by exact_mod_cast hk) ha.le
        exact le_trans (by linarith) (le_abs_self _)
      · have hk' : (k:ℚ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
        have he := mul_le_mul_of_nonneg_right hk' ha.le
        exact le_trans (by linarith) (neg_le_abs _)
    refine ⟨abs_pos.mp ha,?_⟩
    intro k
    rcases lt_or_gt_of_ne (abs_pos.mp ha) with hn|hp
    · simpa [abs_of_neg hn] using h (-k)
    · simpa [abs_of_pos hp] using h k

/-- Executable version. Division by zero can be skipped and returns false. -/
def test (t d : ℚ) : Bool :=
  if d = 0 then false else
    let n := ⌈(2-t)/ |d|⌉
    decide (2 ≤ t+n * |d| ∧ t+n * |d| + 2 ≤ |d|)

theorem test_iff (X Y : SL2Q) (hy : tr Y = 2) :
    test (tr X) (delta X Y) = true ↔ Marked X Y := by
  by_cases hd : delta X Y = 0
  · simp [test,hd,degenerate X Y hy hd]
  simp only [test,ite_eq_right hd,decide_eq_true_eq]
  constructor
  · intro h
    exact (finite_test X Y hy).mpr ⟨⌈(2-tr X)/ |delta X Y|⌉,h⟩
  · intro h
    have hh := ((criterion X Y hy).mp h).2
    apply strip_at_ceil _ _ (abs_pos.mpr hd)
    intro n
    rcases lt_or_gt_of_ne hd with hn|hp
    · rw [abs_of_neg hn]; simpa using hh (-n)
    · rw [abs_of_pos hp]; exact hh n

def deformation (q : ℚ) : SL2Q := upper 2 * lower q

/-- The entire rational family in Yaari's question (3), including the
boundary, periodic under q ↦ q+2. -/
theorem yaari (q : ℚ) :
    Marked (deformation q) (lower 2) ↔ ∃ m : ℤ, q = 2*m := by
  have hy : tr (lower 2) = 2 := by norm_num [tr,Matrix.trace_fin_two]
  have ht : tr (deformation q) = 2+2*q := by
    simp [tr,deformation,Matrix.trace_fin_two]
    ring
  have hd : delta (deformation q) (lower 2) = 4 := by
    simp [delta,tr,deformation,Matrix.trace_fin_two]
    ring
  rw [finite_test _ _ hy, ht, hd, abs_of_pos (show (0:ℚ) < 4 by norm_num)]
  constructor
  · rintro ⟨n,hl,hr⟩
    exact ⟨-n,by push_cast; linarith⟩
  · rintro ⟨m,rfl⟩
    exact ⟨-m,by push_cast; linarith,by push_cast; linarith⟩

end LU.Parabolic
