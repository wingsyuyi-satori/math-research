module

public import LUPlus.Parabolic.Conjugate

@[expose] public section

/-!
# A rational return argument for an elliptic element

Only the first column is needed. It lies on a positive definite conic.
A repeated square in a finite rational grid gives a small determinant.
The periodic case, including zero return, requires no exception.
-/

namespace LU.Parabolic
open Matrix.SpecialLinearGroup

private theorem bound_column (t : ℚ) (ht : |t| < 2) :
    ∃ M : ℚ, 0 < M ∧ ∀ (n : ℕ) (i : Fin 2), |(standard t ^ n).val i 0| ≤ M := by
  have hq : 0 < 4-t^2 := by nlinarith [sq_abs t, abs_nonneg t]
  have he (n : ℕ) :
      let x := (standard t ^ n).val 0 0
      let y := (standard t ^ n).val 1 0
      x^2 - t*x*y + y^2 = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp [pow_succ',coe_mul,Matrix.mul_apply,Fin.sum_univ_two] at ih ⊢
      linear_combination ih
  have hcap (v : ℚ) (hv : (4-t^2)*v^2 ≤ 4) : |v| ≤ 1 + 4/(4-t^2) := by
    have hh := (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact hv : v^2 * (4-t^2) ≤ 4)
    nlinarith [sq_nonneg (|v|-1),sq_abs v]
  refine ⟨1+4/(4-t^2),by positivity,?_⟩
  intro n i
  have h : ((standard t ^ n).val 0 0)^2 -
      t*(standard t ^ n).val 0 0*(standard t ^ n).val 1 0 +
      ((standard t ^ n).val 1 0)^2 = 1 := he n
  apply hcap
  fin_cases i
  · change (4-t^2)*((standard t ^ n).val 0 0)^2 ≤ 4
    nlinarith only [h, sq_nonneg (t*(standard t ^ n).val 0 0 - 2*(standard t ^ n).val 1 0)]
  · change (4-t^2)*((standard t ^ n).val 1 0)^2 ≤ 4
    nlinarith only [h, sq_nonneg (t*(standard t ^ n).val 1 0 - 2*(standard t ^ n).val 0 0)]

private theorem small_square (X : ℕ → Fin 2 → ℚ) {M ε : ℚ} (hε : 0 < ε)
    (hb : ∀ n i, |X n i| ≤ M) :
    ∃ i j : ℕ, i < j ∧ ∀ k, |X j k-X i k| ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*M/ε)
  let y := fun (n : ℕ) (i : Fin 2) => (X n i + M)/ε
  have hy (n i) : 0 ≤ y n i := div_nonneg (by linarith [(abs_le.mp (hb n i)).1]) hε.le
  have hlt (n i) : ⌊y n i⌋₊ < N := by
    rw [Nat.floor_lt (hy n i)]
    apply lt_of_le_of_lt _ hN
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hb n i)).2]) hε.le
  let f := fun (n : ℕ) (i : Fin 2) => (⟨⌊y n i⌋₊,hlt n i⟩ : Fin N)
  obtain ⟨a,b,hab,he⟩ : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a,b,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.symm⟩
  refine ⟨a,b,hab,?_⟩
  intro i
  have hn : ⌊y a i⌋₊ = ⌊y b i⌋₊ := congrArg (fun g => ((g i):Fin N).val) he
  have h₁ := Nat.floor_le (hy a i)
  have h₂ := Nat.lt_floor_add_one (y a i)
  have h₃ := Nat.floor_le (hy b i)
  have h₄ := Nat.lt_floor_add_one (y b i)
  rw [hn] at h₁ h₂
  have hd : |y b i-y a i| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hmul := mul_le_mul_of_nonneg_right hd hε.le
  have hmul' := abs_mul (y b i-y a i) ε
  rw [abs_of_pos hε] at hmul'
  rw [one_mul, ← hmul'] at hmul
  have hh : (y b i-y a i)*ε = X b i-X a i := by
    dsimp [y]
    rw [sub_mul,div_mul_cancel₀ _ hε.ne',div_mul_cancel₀ _ hε.ne']
    ring
  rwa [hh] at hmul

theorem small_return (t d : ℚ) (ht : |t| < 2) :
    ∃ n : ℕ, 0 < n ∧ |d*(standard t ^ n).val 1 0| < 2 := by
  obtain ⟨M,hM,hb⟩ := bound_column t ht
  let ε := 1/(M*(1+|d|))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨i,j,hij,hc⟩ :=
    small_square (fun n k => (standard t ^ n).val k 0) hε hb
  have he : standard t ^ (j-i) = (standard t ^ i)⁻¹ * standard t ^ j := by
    apply eq_inv_mul_iff_mul_eq.mpr
    rw [← pow_add,Nat.add_sub_cancel' hij.le]
  let X := (standard t ^ i).val
  let Y := (standard t ^ j).val
  have hr : (standard t ^ (j-i)).val 1 0 =
      X 0 0*(Y 1 0-X 1 0) - X 1 0*(Y 0 0-X 0 0) := by
    rw [he,coe_mul,coe_inv,Matrix.adjugate_fin_two]
    simp [X,Y,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  refine ⟨j-i,by omega,?_⟩
  rw [hr,abs_mul]
  have hh (a b : Fin 2) : |X a 0*(Y b 0-X b 0)| ≤ M*ε := by
    rw [abs_mul]
    exact mul_le_mul (hb i a) (hc b) (abs_nonneg _) hM.le
  calc
    _ ≤ |d| * (M*ε+M*ε) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hh 0 1) (hh 1 0)))
        (abs_nonneg _)
    _ = 2*|d|/(1+|d|) := by dsimp [ε]; field_simp; ring
    _ < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith

theorem elliptic (t d : ℚ) (ht : |t| < 2) : ¬ Marked (standard t) (upper d) := by
  intro h
  obtain ⟨n,hn,he⟩ := small_return t d ht
  exact (not_le.mpr he) ((conjugate_test _ _).mp (marked_conjugate h hn))

end LU.Parabolic
