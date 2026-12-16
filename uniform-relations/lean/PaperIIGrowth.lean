module

public import PaperIIWeights

@[expose] public section

/-!
# Two-sided bounds on the exact local recursion

The proof of the lower bound uses the square of the free weight
at half time. There is no estimate on the number of distinct paths
in a given congruence class in this module.
-/
namespace PaperII.Paths
noncomputable section
open Finset
variable {e n : ℕ} {f b ρ : ℝ}

theorem weighted (r : Rates e f b ρ) (n h : ℕ) :
    W e f b n h ≤ ρ^n * potential ρ h := by
  have hf := r.fpos
  have hb := r.bpos
  have hg := r.growth
  have hp := r.positive
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    cases n with
    | zero =>
      rw [W_zero,pow_zero,one_mul,potential]
      split <;> linarith
    | succ n =>
      rw [recurrence]
      have h₁ : (∑ i : Fin (e+1), step f h i * W e f b n (h+e-2*i.val)) ≤
          ρ^n * ∑ i : Fin (e+1), step f h i * potential ρ (h+e-2*i.val) := by
        rw [Finset.mul_sum]
        refine sum_le_sum (fun i _ => ?_)
        rw [mul_left_comm (ρ^n)]
        exact mul_le_mul_of_nonneg_left (ih n (by omega) _) (step_nonneg hf.le _ _)
      have h₂ : (if n = 0 then 0 else if e < h then b*W e f b (n-1) h else 0) ≤
          ρ^n * (if e < h then b else 0) := by
        by_cases he : e < h
        · rw [ite_eq_left he]
          split
          · positivity
          · next hn =>
            rw [mul_comm (ρ^n)]
            apply mul_le_mul_of_nonneg_left _ hb.le
            apply (ih (n-1) (by omega) h).trans
            rw [potential,ite_eq_right (by omega),← pow_succ,Nat.sub_add_cancel (by omega)]
        simp [he]
      apply (add_le_add h₁ h₂).trans
      rw [← mul_add,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (row r h) (by positivity)

theorem upper_return (r : Rates e f b ρ) (n : ℕ) : W e f b n 0 ≤ ρ^n := by
  simpa [potential] using weighted r n 0

theorem free_recurrence (e n : ℕ) (f b : ℝ) :
    total e (n+1) f b = (e+1:ℝ)*f*total e n f b +
      if n = 0 then 0 else b*total e (n-1) f b := by
  unfold total
  rw [split]
  simp only [mass_cons,charge,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  rw [mul_left_comm f]

theorem free_lower (r : Rates e f b ρ) (n : ℕ) :
    5/7*ρ^n ≤ total e n f b := by
  have hf := r.fpos
  have hb := r.bpos
  have hp := r.positive
  induction n using Nat.twoStepInduction with
  | zero => norm_num [total,paths_zero]
  | one =>
    rw [free_recurrence,ite_eq_left rfl,pow_one]
    have h : total e 0 f b = 1 := by simp [total,paths_zero]
    rw [h,mul_one,add_zero]
    linarith only [r.ratio]
  | more n i j =>
    rw [free_recurrence,ite_eq_right (by omega),Nat.add_sub_cancel]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left j (by positivity))
      (mul_le_mul_of_nonneg_left i hb.le))
    rw [pow_add,r.root,pow_succ ρ n]
    exact le_of_eq (by ring)

theorem free_square (r : Rates e f b ρ) (n : ℕ) :
    ρ^(2*n) ≤ 2*(total e n f b)^2 := by
  have hp := r.positive
  have hs := pow_le_pow_left₀ (show 0 ≤ 5/7*ρ^n by positivity) (free_lower r n) 2
  rw [mul_comm 2 n,pow_mul]
  nlinarith only [hs,sq_nonneg (ρ^n)]

theorem excursions_lower (r : Rates e f b ρ) (hn : 0 < n) :
    ρ^(2*n) ≤ 2*(↑(2*n) : ℝ)*((↑(2*n) : ℝ)*e+1) *
      ∑ w ∈ excursions e (2*n), mass f b w := by
  have he := (free_square r n).trans (mul_le_mul_of_nonneg_left
    (centered r.fpos.le r.bpos.le e n) (by norm_num : (0:ℝ) ≤ 2))
  have hr := rotation r.fpos.le r.bpos.le e (show 0 < 2*n by omega)
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
    (show (0:ℝ) ≤ ↑(2*n*e+1) by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Nat.cast_add,Nat.cast_mul (2*n) e,Nat.cast_one]
  exact le_of_eq (by ring)

def edge (e : ℕ) : Move e := some (Fin.last e)
def liftWalk (w : Walk e) : Walk e := some 0 :: some 0 :: (w ++ [edge e,edge e])

theorem lift_inj (e : ℕ) : Function.Injective (liftWalk (e := e)) := by
  intro x y h
  simpa [liftWalk] using h

theorem lift_time (w : Walk e) : time (liftWalk w) = time w + 4 := by
  simp [liftWalk,edge,duration]
  omega

private theorem along (r : Rates e f b ρ) (w : Walk e) (h : ℕ)
    (he : (h:ℤ)+drift w = 2*e)
    (hs : ∀ a c, w = a++c → 2*(e:ℤ) ≤ h + drift a) :
    actual f b h (w++[edge e,edge e]) = mass f b w * f := by
  have h₀ := hs [] w rfl
  rw [drift_nil] at h₀
  have hp := r.pos
  induction w generalizing h with
  | nil =>
    rw [drift_nil] at he
    have h' : h = 2*e := by omega
    simp [actual,step,edge,h',show 2*e ≠ e by omega,show ¬2*e < e by omega,
      show 2*e+e-2*e = e by omega,show e+e-2*e = 0 by omega]
  | cons v w ih =>
    rw [List.cons_append,mass_cons,mul_assoc]
    have htail (h' : ℕ) (hh : (h':ℤ) = h + delta v) :
        actual f b h' (w++[edge e,edge e]) = mass f b w*f := by
      have ha : ∀ a c, w = a++c → 2*(e:ℤ) ≤ h' + drift a := by
        intro a c hc
        have h₁ := hs (v::a) c (by rw [hc,List.cons_append])
        rw [drift_cons] at h₁
        omega
      rw [drift_cons] at he
      exact ih h' (by omega) ha (by simpa using ha [] w rfl)
    cases v with
    | none =>
      rw [actual,ite_eq_left (by omega),htail h (by simp [delta]),charge]
    | some i =>
      rw [actual,step,ite_eq_right (by omega),ite_eq_right (by omega),charge,
        htail _ (by rw [delta]; omega)]

theorem lift_mass (r : Rates e f b ρ) {w : Walk e} (hd : drift w = 0) (hs : Safe w) :
    actual f b 0 (liftWalk w) = f^2*mass f b w := by
  have h₁ := along r w (2*e) (by simp [hd]) (by
    intro a c he
    have := hs a c he
    omega)
  have hp := r.pos
  simp only [liftWalk,actual,step,Fin.val_zero,lt_self_iff_false,ite_false,ite_true,
    zero_add,mul_zero,Nat.sub_zero,one_mul,show e ≠ 0 by omega,Nat.not_lt_zero,
    ← two_mul e,h₁]
  ring

theorem lift_le (r : Rates e f b ρ) (n : ℕ) :
    f^2*(∑ w ∈ excursions e n, mass f b w) ≤ W e f b (n+4) 0 := by
  have hi : (excursions e n).image liftWalk ⊆ paths e (n+4) := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact mem_paths.mpr (by rw [lift_time,(mem_excursions.mp hu).1.1])
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi
    (fun w _ _ => actual_nonneg r.fpos.le r.bpos.le 0 w))
  rw [Finset.mul_sum,sum_image (lift_inj e).injOn]
  exact sum_le_sum fun _ hw => le_of_eq
    (lift_mass r (mem_excursions.mp hw).1.2 (mem_excursions.mp hw).2).symm

theorem lower_return (r : Rates e f b ρ) (hn : 0 < n) :
    f^2*ρ^(2*n) / (2*(↑(2*n) : ℝ)*((↑(2*n) : ℝ)*e+1)) ≤ W e f b (2*n+4) 0 := by
  let d := 2*(↑(2*n) : ℝ)*((↑(2*n) : ℝ)*e+1)
  have hd : 0 < d := by unfold d; positivity
  rw [div_le_iff₀ hd]
  apply (mul_le_mul_of_nonneg_left (excursions_lower r hn) (sq_nonneg f)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (lift_le r (2*n)) hd.le)
  exact le_of_eq (by unfold d; ring)

theorem growth (p e M : ℕ) (hp : 2 ≤ p) (he : 0 < e) (hM : 3 ≤ M) :
    let f := 1-(p:ℝ)⁻¹
    let n := 2*M-4
    let totalReturn := W e f (p:ℝ)⁻¹ (2*M) 0
    f^2*(rate e p)^n/(2*(n:ℝ)*((n:ℝ)*e+1)) ≤ totalReturn ∧
      totalReturn ≤ (rate e p)^(2*M) := by
  have hr := prime_rate e p he hp
  have hl := lower_return hr (show 0 < M-2 by omega)
  rw [show 2*(M-2) = 2*M-4 by omega,show 2*M-4+4 = 2*M by omega] at hl
  exact ⟨hl,upper_return hr (2*M)⟩

end
end PaperII.Paths
