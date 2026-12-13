module

public import LUPlus.Parabolic.Pair

@[expose] public section

/-!
# Four intervals on the real line

Rational test points suffice. Open intervals make both tangencies harmless.
-/

namespace LU.Parabolic

private def region (t : ℚ) : Letter → ℚ → Prop
  | .a, x => |x-t| < 1
  | .ai, x => |x| < 1
  | .b, x => t+1 < x
  | .bi, x => x < -1

variable {t d x y z : ℚ}

private theorem disjoint (ht : 2 ≤ t) (i j : Letter) (hne : i ≠ j)
    (hi : region t i x) (hj : region t j x) : False := by
  cases i <;> cases j <;> simp [region,abs_lt] at hi hj hne <;> linarith

private theorem inhabited_region (t : ℚ) (i : Letter) : ∃ x, region t i x := by
  cases i with
  | a => exact ⟨t,by norm_num [region]⟩
  | ai => exact ⟨0,by norm_num [region]⟩
  | b => exact ⟨t+2,by simp [region]⟩
  | bi => exact ⟨-2,by norm_num [region]⟩

/-- Homogeneous equation for the fractional linear action on finite points. -/
private def Moves (M : R) (x y : ℚ) :=
  M 0 0 * x + M 0 1 = y * (M 1 0 * x + M 1 1)

private theorem move_mul {M N : R} (h : Moves M y z) (g : Moves N x y) :
    Moves (M*N) x z := by
  unfold Moves at *
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  linear_combination (N 1 0*x + N 1 1) * h + (M 0 0-z*M 1 0) * g

private theorem move_letter (ht : 2 ≤ t) (hd : t+2 ≤ d)
    (i j : Letter) (hne : j ≠ i.inv) (hj : region t j x) :
    ∃ y, region t i y ∧ Moves (pair (standard t) (upper d) (freeWord [i])).val x y := by
  cases i with
  | a =>
    have hh : 1 < |x| := by
      cases j <;> simp [region,abs_lt,lt_abs,Letter.inv] at hne hj ⊢ <;>
        first | left; linarith | right; linarith
    have hx : x ≠ 0 := by intro h; norm_num [h] at hh
    refine ⟨t-x⁻¹,?_,?_⟩
    · simp only [region,sub_right_comm t x⁻¹,sub_self,zero_sub,abs_neg,abs_inv]
      exact inv_lt_one_of_one_lt₀ hh
    · change Moves (pair (standard t) (upper d) a).val x _
      simp [Moves]
      field_simp
      ring
  | ai =>
    have hh : 1 < |t-x| := by
      cases j <;> simp [region,abs_lt,lt_abs,Letter.inv] at hne hj ⊢ <;>
        first | left; linarith | right; linarith
    have hx : t-x ≠ 0 := by intro h; norm_num [h] at hh
    refine ⟨(t-x)⁻¹,?_,?_⟩
    · rw [region,abs_inv]
      exact inv_lt_one_of_one_lt₀ hh
    · have he : freeWord [.ai] = a⁻¹ := rfl
      rw [he,map_inv,pair_a,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
      simp [Moves]
      field_simp
      ring
  | b =>
    have hh : -1 < x := by
      cases j <;> simp [region,abs_lt,Letter.inv] at hne hj <;> linarith
    refine ⟨x+d,by rw [region]; linarith,?_⟩
    change Moves (pair (standard t) (upper d) b).val x _
    simp [Moves]
  | bi =>
    have hh : x < t+1 := by
      cases j <;> simp [region,abs_lt,Letter.inv] at hne hj <;> linarith
    refine ⟨x-d,by rw [region]; linarith,?_⟩
    have he : freeWord [.bi] = b⁻¹ := rfl
    rw [he,map_inv,pair_b,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    simp [Moves,sub_eq_add_neg]

private theorem move_word (ht : 2 ≤ t) (hd : t+2 ≤ d)
    (i : Letter) (w : Word) (hw : Reduced (i :: w)) :
    ∃ last : Letter, ∀ (j : Letter), j ≠ last.inv → ∀ x, region t j x →
      ∃ y, region t i y ∧ Moves (pair (standard t) (upper d) (freeWord (i :: w))).val x y := by
  induction w generalizing i with
  | nil => exact ⟨i,fun j hj _ hx => move_letter ht hd i j hj hx⟩
  | cons k w ih =>
    rw [Reduced,List.isChain_cons_cons] at hw
    obtain ⟨last,hl⟩ := ih k hw.2
    refine ⟨last,?_⟩
    intro j hj x hx
    obtain ⟨y,hy,hg⟩ := hl j hj x hx
    obtain ⟨z,hz,hf⟩ := move_letter ht hd i k hw.1 hy
    refine ⟨z,hz,?_⟩
    rw [← List.singleton_append,Relative.fw_mul,map_mul,Matrix.SpecialLinearGroup.coe_mul]
    exact move_mul hf hg

private theorem third (i l : Letter) : ∃ j : Letter, j ≠ i ∧ j ≠ l := by
  cases i <;> cases l <;>
    first | exact ⟨.a,by decide⟩ | exact ⟨.ai,by decide⟩ | exact ⟨.b,by decide⟩

theorem free_strip (ht : 2 ≤ t) (hd : t+2 ≤ d) : Marked (standard t) (upper d) := by
  apply marked_of_kernel
  intro g hg
  by_contra hn
  obtain ⟨w,hw,hne,rfl⟩ := reduced_representative hn
  cases w with
  | nil => contradiction
  | cons i w =>
    obtain ⟨last,hl⟩ := move_word ht hd i w hw
    obtain ⟨j,hj,hj'⟩ := third i last.inv
    obtain ⟨x,hx⟩ := inhabited_region t j
    obtain ⟨y,hy,hm⟩ := hl j hj' x hx
    rw [hg] at hm
    have he : x = y := by simpa [Moves] using hm
    exact disjoint ht j i hj hx (he.symm ▸ hy)

end LU.Parabolic
