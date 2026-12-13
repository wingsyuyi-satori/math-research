module

public import LUPlus.Arithmetic.Lifting
public import LUPlus.Continuant.Extract

@[expose] public section

/-!
# From a continuant to a nonintegral translation

Use the lower initial block, so that a zero gives an upper triangular
return. The diagonal action provides two reciprocal translations.
-/
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup
open LU.Continuant hiding upper

theorem alt_mem (q : ℚ) (b : Bool) (ns : List ℤ) :
    ∃ g ∈ group q, g.val = alt q b ns := by
  induction ns generalizing b with
  | nil => exact ⟨1,(group q).one_mem,rfl⟩
  | cons n ns ih =>
    obtain ⟨g,hg,he⟩ := ih (!b)
    cases b
    · refine ⟨lower (n*q)*g,(group q).mul_mem (lower_mem q n) hg,?_⟩
      rw [coe_mul,he]; rfl
    · refine ⟨upper n*g,(group q).mul_mem (upper_mem q n) hg,?_⟩
      rw [coe_mul,he]; rfl

private theorem conjugate_translation {q : ℚ} {g : SL2Q}
    (hg : g ∈ group q) (hc : g.val 1 0 = 0) :
    upper ((g.val 0 0)^2) ∈ group q := by
  have he : g * upper 1 * g⁻¹ = upper ((g.val 0 0)^2) := by
    apply Subtype.ext
    rw [conjugate_form,hc]
    simp
  rw [← he]
  exact (group q).mul_mem ((group q).mul_mem hg (by simpa using upper_mem q 1))
    ((group q).inv_mem hg)

private theorem sq_ge_one (x : ℚ) (hx : x ≠ 0) (h : ∃ n : ℤ, x^2 = n) :
    1 ≤ x^2 := by
  obtain ⟨n,hn⟩ := h
  have hp : (0:ℚ) < n := hn ▸ sq_pos_of_ne_zero hx
  have hpn : (0:ℤ) < n := by exact_mod_cast hp
  rw [hn]
  exact_mod_cast (show (1:ℤ) ≤ n by omega)

theorem fractional_of_triangular {q : ℚ} {g : SL2Q}
    (hg : g ∈ group q) (hc : g.val 1 0 = 0)
    (hd : (g.val 1 1)^2 ≠ 1 ∨
      g.val 1 1 = 1 ∧ ∀ n : ℤ, g.val 0 1 ≠ (n:ℚ)) :
    fractional q := by
  have det := det_eq g
  rw [hc,mul_zero,sub_zero] at det
  rcases hd with h|⟨h,hn⟩
  · have hu := conjugate_translation hg hc
    have hv := conjugate_translation ((group q).inv_mem hg)
      (by rw [coe_inv,Matrix.adjugate_fin_two]; simp [hc])
    rw [coe_inv,Matrix.adjugate_fin_two] at hv
    change upper ((g.val 1 1)^2) ∈ group q at hv
    by_contra hf
    have integral (x : ℚ) (hx : upper x ∈ group q) : ∃ n : ℤ, x = (n:ℚ) := by
      by_contra! hh
      exact hf ⟨x,hh,hx⟩
    have ha := sq_ge_one _ (left_ne_zero_of_mul (show g.val 0 0 * g.val 1 1 ≠ 0 by rw [det]; exact one_ne_zero))
      (integral _ hu)
    have hb := sq_ge_one _ (right_ne_zero_of_mul (show g.val 0 0 * g.val 1 1 ≠ 0 by rw [det]; exact one_ne_zero))
      (integral _ hv)
    apply h
    refine le_antisymm ?_ hb
    calc
      (g.val 1 1)^2 ≤ (g.val 0 0)^2 * (g.val 1 1)^2 :=
        le_mul_of_one_le_left (sq_nonneg _) ha
      _ = 1 := by rw [← mul_pow,det,one_pow]
  · rw [h,mul_one] at det
    refine ⟨_,hn,?_⟩
    have he : g = upper (g.val 0 1) := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [det,hc,h]
    rwa [← he]

theorem prev_drop (q : ℚ) {ns : List ℤ} (h : ns ≠ []) :
    prevD q ns = D q ns.dropLast := by
  induction ns using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ns n _ => simp

theorem fractional_of_zero {q : ℚ} {ns : List ℤ}
    (ho : ns.length % 2 = 1) (hz : D q ns = 0)
    (hu : (prevD q ns)^2 ≠ 1 ∨ prevD q ns = 1 ∧
      ∀ n : ℤ, D q ns.tail.dropLast ≠ (n:ℚ)) :
    fractional q := by
  obtain ⟨g,hg,he⟩ := alt_mem q false ns
  have hr := (alt_row q false ns).2 ho
  simp only [row, Bool.not_false, ↓reduceIte, Bool.false_eq_true,hz,mul_zero] at hr
  apply fractional_of_triangular hg
  · rw [he,hr.2]
  rw [he,hr.1]
  rcases hu with h|⟨h,hn⟩
  · exact Or.inl h
  right
  refine ⟨h,?_⟩
  have hne : ns.tail ≠ [] := by
    intro hnil
    apply hn 1
    simp [hnil]
  have ht := (alt_row q true ns.tail).1 (by rw [List.length_tail]; omega)
  rw [prev_drop q hne] at ht
  cases ns with
  | nil => contradiction
  | cons n ns =>
    have hm := alt_tail_row q false n ns 1
    simp only [List.tail_cons, row, scale, Bool.not_false,Bool.not_true, ↓reduceIte,
      Bool.false_eq_true,one_mul] at ht hm hn
    rw [hm,ht.2]
    exact hn

end LU.Arithmetic
