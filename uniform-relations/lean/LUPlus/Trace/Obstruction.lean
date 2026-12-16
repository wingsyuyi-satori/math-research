module

public import LUPlus.Trace.Cyclic
public import LUPlus.Simultaneous.Tower

@[expose] public section

/-!
# A lower bound for simultaneous matrix congruences

For any nonempty reduced word with symbolic matrix equal to the identity
modulo P, the trace minus two is divisible by P². The extra factor X is
independent when P(0) ≠ 0. Together with the degree computation this
bounds the multiplicity in terms of the syllables of the original word.
-/

namespace LU.Trace
open LU.Continuant LU.Simultaneous Polynomial
noncomputable section

variable {P : ℚ[X]} {w : Word}

theorem gap_zero (w : Word) : (gap (symbolic w)).eval 0 = 0 := by
  have hz : (symbolic w 0 0).eval 0 = 1 ∧ (symbolic w 1 0).eval 0 = 0 ∧
      (symbolic w 1 1).eval 0 = 1 := by
    induction w with
    | nil => simp
    | cons x w ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih
      rw [symbolic_cons]
      cases x <;>
        simp [symbolicLetter, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, h₃]
  rw [gap, Matrix.trace_fin_two, eval_sub, eval_add, hz.1, hz.2.2]
  norm_num

theorem gap_square (hm : Multiple P (symbolic w - 1)) : P^2 ∣ gap (symbolic w) := by
  have h := symbolic_det w
  have hid : gap (symbolic w) = -(symbolic w - 1).det := by
    rw [Matrix.det_fin_two] at h
    rw [gap, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [Matrix.sub_apply]
    linear_combination h
  rw [hid, Matrix.det_fin_two, pow_two]
  exact dvd_neg.mpr (dvd_sub (mul_dvd_mul (hm 0 0) (hm 1 1))
    (mul_dvd_mul (hm 0 1) (hm 1 0)))

theorem degree_bound (hw : Reduced w) (hne : w ≠ [])
    (hp : P.eval 0 ≠ 0) (hd : 0 < P.natDegree) (hm : Multiple P (symbolic w - 1)) :
    4 * P.natDegree + 2 ≤ syllableCount w := by
  obtain ⟨b,hz,hne',he⟩ := compressed_form hw hne
  have h := gap_of_congruence b hz hne' hp hd (he ▸ hm)
  rw [← he] at h
  have h₂ := extra_degree (P:=P^2) (by rw [eval_pow]; exact pow_ne_zero _ hp)
    (gap_zero w) h.1 (gap_square hm)
  rw [natDegree_pow] at h₂
  unfold syllableCount
  omega

theorem simultaneous_lower {S : Finset ℚ} (hs : ∀ q ∈ S, q ≠ 0) (hS : S.Nonempty)
    {m : ℕ} (hm : 0 < m) (hw : Reduced w) (hne : w ≠ [])
    (hc : Multiple (parameterPolynomial S ^ m) (symbolic w - 1)) :
    4 * (m * S.card) + 2 ≤ syllableCount w := by
  have hp : (parameterPolynomial S ^ m).eval 0 ≠ 0 := by
    rw [eval_pow, parameterPolynomial, eval_prod]
    apply pow_ne_zero
    refine Finset.prod_ne_zero_iff.mpr (fun q hq => ?_)
    simp [hs q hq]
  have hed : (parameterPolynomial S ^ m).natDegree = m * S.card := by
    rw [natDegree_pow, parameterPolynomial, natDegree_prod S (fun q => X - C q)
      (fun q _ => X_sub_C_ne_zero q)]
    simp
  rw [← hed]
  apply degree_bound hw hne hp _ hc
  rw [hed]
  exact Nat.mul_pos hm (Finset.card_pos.mpr hS)

/-- Two-sided linear control, for every positive order with the same set. -/
theorem linear_window (S : Finset ℚ) (hS : Admissible S) (h₀ : S.Nonempty) :
    ∃ C₀ : ℕ, ∀ m : ℕ, 0 < m → ∃ w : Word, Reduced w ∧ w ≠ [] ∧
      Multiple (parameterPolynomial S ^ m) (symbolic w - 1) ∧
      4 * (m * S.card) + 2 ≤ syllableCount w ∧ syllableCount w ≤ w.length ∧
      w.length ≤ C₀*m := by
  obtain ⟨C₀,h⟩ := linear_multiplicity S hS
  refine ⟨C₀,fun m hm => ?_⟩
  obtain ⟨w,hf,hl,hp⟩ := h m hm
  exact ⟨w,hf.reduced,hf.ne_nil,hp,
    simultaneous_lower (fun q hq => abs_pos.mp (hS q hq).1) h₀ hm hf.reduced hf.ne_nil hp,
    syllableCount_le hf.reduced,hl⟩

end
end LU.Trace
