module

public import PaperIIPackedSim
public import PaperIIGlobal

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Finset

variable {p e d n h M : ℕ}

theorem weight_eq (hp : 0 < p) (h : ℕ) (i : Fin (e+1)) :
    (weight p h i.val:ℝ) = p*Paths.step (1-(p:ℝ)⁻¹) h i := by
  unfold weight Paths.step
  split_ifs
  · simp
  · simp
  rw [Nat.cast_sub hp,Nat.cast_one,mul_sub,mul_one,mul_inv_cancel₀ (by positivity)]

theorem profile_eq (hp : 0 < p) (e n h : ℕ) :
    ((profile p e n).1 h:ℝ) = (p:ℝ)^n * Paths.W e (1-(p:ℝ)⁻¹) (p:ℝ)⁻¹ n h := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    cases n with
    | zero => simp [profile]
    | succ n =>
      rw [Paths.recurrence,profile_recurrence,Nat.cast_add,Nat.cast_sum,mul_add,Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_mul,weight_eq hp,ih n (by omega),pow_succ]
        ring
      split_ifs
      · simp
      · rw [Nat.cast_mul,ih (n-1) (by omega),show n+1 = (n-1)+2 by omega,pow_add]
        field_simp
      simp

theorem local_eq (hp : 0 < p) (ht : size p e^(2*M) < 2^d) :
    Columns.localW p e M = value d p e (2*M)/(p:ℝ)^(2*M) := by
  rw [value_profile hp ht,profile_eq hp,Columns.localW,mul_div_cancel_left₀ _
    (by positivity)]

theorem unreachable (p e n h : ℕ) (hh : e*n < h) : (profile p e n).1 h = 0 := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    cases n with
    | zero => simp [profile,show h ≠ 0 by simpa using Nat.ne_of_gt hh]
    | succ n =>
      rw [Nat.mul_succ] at hh
      rw [profile_recurrence]
      have he (i : Fin (e+1)) (_hi : i ∈ (univ : Finset (Fin (e+1)))) :
          weight p h i.val * (profile p e n).1 (h+e-2*i.val) = 0 := by
        rw [ih n (by omega) _ (by omega),mul_zero]
      rw [Finset.sum_eq_zero he,zero_add]
      split_ifs
      · rfl
      · rw [ih (n-1) (by omega) _ (lt_of_le_of_lt (Nat.mul_le_mul_left e
          (Nat.sub_le _ _)) (by omega)),mul_zero]
      rfl

end
end PaperII.Packed
