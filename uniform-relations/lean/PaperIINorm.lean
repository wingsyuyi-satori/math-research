module

public import PaperIIReturns

@[expose] public section
/-! Column norm and two-sided estimates for actual integral blocks. -/
namespace PaperII.Blocks
open LU Columns Residues Finset
noncomputable section

def Small (r : ℝ) (X : Mat) := ∀ j, |X 0 j|+|X 1 j| ≤ r

variable {q ρ r s : ℝ} {X Y : Mat} {i : ℤ} {M R : ℕ}

theorem Small.one : Small 1 1 := by
  intro j
  fin_cases j <;> simp [Matrix.one_apply]

theorem Small.pos (h : Small r X) : 0 ≤ r :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h 0)

theorem entry_le (X Y : Mat) (i j : Fin 2) :
    |(X*Y) i j| ≤ |X i 0| * |Y 0 j|+|X i 1| * |Y 1 j| := by
  rw [Matrix.mul_apply,Fin.sum_univ_two,← abs_mul,← abs_mul]
  exact abs_add_le _ _

theorem Small.mul (hX : Small r X) (hY : Small s Y) : Small (r*s) (X*Y) := by
  intro j
  apply (add_le_add (entry_le X Y 0 j) (entry_le X Y 1 j)).trans
  have h := mul_le_mul_of_nonneg_left (hY j) hX.pos
  linarith only [h,mul_le_mul_of_nonneg_right (hX 0) (abs_nonneg (Y 0 j)),
    mul_le_mul_of_nonneg_right (hX 1) (abs_nonneg (Y 1 j))]

theorem Small.mono (hX : Small r X) (hrs : r ≤ s) : Small s X :=
  fun j => (hX j).trans hrs

theorem Small.height (hY : Small s Y) (hr : 0 ≤ r) (hX : ∀ i j, 2*|X i j| ≤ r) :
    ∀ i j, 2*|(X*Y) i j| ≤ r*s := by
  intro i j
  linarith only [entry_le X Y i j,mul_le_mul_of_nonneg_left (hY j) hr,
    mul_le_mul_of_nonneg_right (hX i 0) (abs_nonneg (Y 0 j)),
    mul_le_mul_of_nonneg_right (hX i 1) (abs_nonneg (Y 1 j))]

theorem upper_small (j : ℤ) : Small (factor 1 j) (upper j) := by
  intro k
  fin_cases k <;> simp [factor,upper,add_comm]

theorem lower_small (hq : 0 ≤ q) (i : ℤ) : Small (factor q i) (A (i*q)) := by
  intro k
  fin_cases k <;> simp [factor,A,abs_mul,abs_of_nonneg hq,mul_comm]
  positivity

theorem word_small (hq : 0 ≤ q) (ps : Pairs) :
    Small (size q ps) (eval q (word ps)) := by
  induction ps with
  | nil => simpa [size,word] using Small.one
  | cons p ps ih =>
    obtain ⟨j,i⟩ := p
    rw [word_cons,size]
    exact ((upper_small j).mul (lower_small hq i)).mul ih

theorem reverse_small (hq : 0 ≤ q) (ps : Pairs) :
    Small (size q ps) (eval q (word ps).reverse) := by
  induction ps with
  | nil => simpa [size,word] using Small.one
  | cons p ps ih =>
    obtain ⟨j,i⟩ := p
    have he (i) : (wordA i).reverse = wordA i := by simp [wordA]
    have he' (j) : (wordB j).reverse = wordB j := by simp [wordB]
    rw [word,List.reverse_append,List.reverse_append,he,he',eval_append,eval_append,
      evalA,evalB,size,mul_comm (factor 1 j),mul_comm _ (size q ps)]
    exact ih.mul ((lower_small hq i).mul (upper_small j))

theorem ordered_small (hq : 0 ≤ q) (o : Bool) (ps : Pairs) :
    Small (size q ps) (eval q (ordered o ps)) := by
  cases o
  · exact reverse_small hq ps
  exact word_small hq ps

theorem choice_range (h : i ∈ choices ρ R) : cutoff ρ ≤ i.natAbs ∧ i.natAbs < cutoff ρ*2^R := by
  rcases mem_union.mp h with h | h
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simpa using mem_Ico.mp hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  simpa using mem_Ico.mp hj

theorem factor_lower (hρ : 0 < ρ) (h : i ∈ choices ρ R) : 2 ≤ factor ρ i := by
  have he : (cutoff ρ:ℝ) ≤ i.natAbs := by exact_mod_cast (choice_range h).1
  unfold factor
  linarith [(cutoff_bounds hρ).1,mul_le_mul_of_nonneg_left he hρ.le]

theorem factor_upper_one (h : i ∈ choices 1 R) : factor 1 i ≤ 2^R := by
  have he := (choice_range h).2
  norm_num [cutoff] at he
  simp only [factor,one_mul,add_comm (1:ℝ)]
  exact_mod_cast he

theorem factor_upper (hρ : 0 < ρ) (hr : ρ ≤ 4) (h : i ∈ choices ρ R) :
    factor ρ i ≤ 4*2^R := by
  have hi : (i.natAbs:ℝ)+1 ≤ (cutoff ρ:ℝ)*2^R := by exact_mod_cast (choice_range h).2
  have hp : (1:ℝ) ≤ 2^R := one_le_pow₀ (by norm_num)
  unfold factor
  by_cases hx : 1 ≤ ρ
  · have he : cutoff ρ = 1 := by
      have he' : cutoff ρ ≤ 1 := Nat.ceil_le.mpr (by simpa using (one_div_le_one_div_of_le zero_lt_one hx))
      have := cutoff_pos hρ
      omega
    rw [he,Nat.cast_one,one_mul] at hi
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hi hρ.le,
    mul_le_mul_of_nonneg_right (cutoff_bounds hρ).2.le (show (0:ℝ) ≤ 2^R by positivity)]

end
end PaperII.Blocks
