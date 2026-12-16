module

public import PaperIIRotation
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Local returns at a prime power

The two-step transition is a single symbol. The function W sums all
paths of exactly the given duration that end at zero, with the
one-step and two-step weights of the paper. This is the recursion read
backwards, starting at an arbitrary height.
-/
namespace PaperII.Paths
noncomputable section
open Finset

structure Rates (e : ℕ) (f b ρ : ℝ) : Prop where
  pos : 0 < e
  half : 1/2 ≤ f
  bpos : 0 < b
  sum : f+b = 1
  growth : 1 < ρ
  root : ρ^2 = (e+1:ℝ)*f*ρ + b

variable {e n : ℕ} {f b ρ : ℝ}

def rate (e p : ℕ) : ℝ :=
  let a := (e+1:ℝ)*(1-(p:ℝ)⁻¹)
  (a+Real.sqrt (a^2+4*(p:ℝ)⁻¹))/2

theorem prime_rate (e p : ℕ) (he : 0 < e) (hp : 2 ≤ p) :
    Rates e (1-(p:ℝ)⁻¹) (p:ℝ)⁻¹ (rate e p) := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have hp0 : 0 < (p:ℝ) := by linarith
  have hi : 0 < (p:ℝ)⁻¹ := by positivity
  have h2 : (p:ℝ)⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hp'
  let a := (e+1:ℝ)*(1-(p:ℝ)⁻¹)
  have ha : 1 ≤ a := by
    unfold a
    nlinarith
  have hd : 0 ≤ a^2+4*(p:ℝ)⁻¹ := by positivity
  have hs := Real.sq_sqrt hd
  have hl : a < Real.sqrt (a^2+4*(p:ℝ)⁻¹) := by
    nlinarith [Real.sqrt_nonneg (a^2+4*(p:ℝ)⁻¹)]
  refine ⟨he,by linarith,hi,by ring,?_,?_⟩
  · change 1 < (a+Real.sqrt (a^2+4*(p:ℝ)⁻¹))/2
    linarith
  change ((a+Real.sqrt (a^2+4*(p:ℝ)⁻¹))/2)^2 =
    a*((a+Real.sqrt (a^2+4*(p:ℝ)⁻¹))/2)+(p:ℝ)⁻¹
  linarith only [hs]

theorem Rates.fpos (r : Rates e f b ρ) : 0 < f := by linarith [r.half]
theorem Rates.positive (r : Rates e f b ρ) : 0 < ρ := by linarith [r.growth]
theorem Rates.mul (r : Rates e f b ρ) : 1 ≤ (e+1:ℝ)*f := by
  have he : (1:ℝ) ≤ e := by exact_mod_cast r.pos
  nlinarith [r.half]
theorem Rates.ratio (r : Rates e f b ρ) : 5*ρ ≤ 7*((e+1:ℝ)*f) := by
  let a := (e+1:ℝ)*f
  have ha : 1 ≤ a := r.mul
  have hρ : 1 < ρ := r.growth
  have he : ρ^2 = a*ρ+b := r.root
  by_contra! h
  change 7*a < 5*ρ at h
  have := mul_lt_mul_of_pos_left (show 2/5 < ρ-a by linarith) r.positive
  nlinarith [r.half,r.sum]

def step (f : ℝ) (h : ℕ) (i : Fin (e+1)) : ℝ :=
  if h < i.val then 0 else if h = i.val then 1 else f

def actual (f b : ℝ) : ℕ → Walk e → ℝ
  | h, [] => if h = 0 then 1 else 0
  | h, none::w => if e < h then b*actual f b h w else 0
  | h, some i::w => step f h i * actual f b (h+e-2*i.val) w

def W (e : ℕ) (f b : ℝ) (n h : ℕ) := ∑ w ∈ paths e n, actual f b h w

theorem step_nonneg (hf : 0 ≤ f) (h : ℕ) (i : Fin (e+1)) :
    0 ≤ step f h i := by unfold step; split_ifs <;> first | assumption | norm_num

theorem actual_nonneg (hf : 0 ≤ f) (hb : 0 ≤ b) (h : ℕ) (w : Walk e) :
    0 ≤ actual f b h w := by
  induction w generalizing h with
  | nil => simp only [actual]; split <;> norm_num
  | cons v w ih =>
    cases v with
    | none => rw [actual]; split; exact mul_nonneg hb (ih h); exact le_rfl
    | some i => rw [actual]; exact mul_nonneg (step_nonneg hf _ _) (ih _)

@[simp] theorem W_zero (e : ℕ) (f b : ℝ) (h : ℕ) :
    W e f b 0 h = if h = 0 then 1 else 0 := by simp [W,paths_zero,actual]

theorem recurrence (e : ℕ) (f b : ℝ) (n h : ℕ) :
    W e f b (n+1) h =
      (∑ i : Fin (e+1), step f h i * W e f b n (h+e-2*i.val)) +
      if n = 0 then 0 else if e < h then b*W e f b (n-1) h else 0 := by
  unfold W
  rw [split]
  congr 1
  · refine sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    simp only [actual]
  split
  · rfl
  split <;> simp_all [actual,Finset.mul_sum]

def potential (ρ : ℝ) (h : ℕ) : ℝ := if h = 0 then 1 else ρ

theorem potential_le (r : Rates e f b ρ) (h : ℕ) : potential ρ h ≤ ρ := by
  rw [potential]
  split
  · exact r.growth.le
  exact le_rfl

theorem row (r : Rates e f b ρ) (h : ℕ) :
    (∑ i : Fin (e+1), step f h i * potential ρ (h+e-2*i.val)) +
      (if e < h then b else 0) ≤ ρ * potential ρ h := by
  have hf := r.fpos
  have hg := r.growth
  have hb := r.bpos
  have hr := r.root
  by_cases hz : h = 0
  · subst h
    have he := r.pos
    rw [sum_eq_single_of_mem (0 : Fin (e+1)) (mem_univ _) ]
    · simp [step,potential,he.ne']
    intro i _ hi
    have hi' : 0 < i.val := by
      by_contra! hi'
      exact hi (Fin.ext (Nat.eq_zero_of_le_zero hi'))
    simp [step,hi']
  rw [show potential ρ h = ρ from ite_eq_right hz,← pow_two,hr]
  by_cases hh : e < h
  · rw [ite_eq_left hh]
    apply add_le_add_left
    calc
      _ ≤ ∑ _i : Fin (e+1), f*ρ := by
        apply sum_le_sum
        intro i _
        have he : step f h i = f := by
          rw [step,ite_eq_right (by omega),ite_eq_right (by omega)]
        rw [he]
        exact mul_le_mul_of_nonneg_left (potential_le r _) hf.le
      _ = _ := by simp; ring
  rw [ite_eq_right hh,add_zero]
  let j : Fin (e+1) := ⟨h,by omega⟩
  let k : Fin (e+1) := Fin.last e
  have hj : j.val = h := rfl
  have hk : k.val = e := rfl
  by_cases he : h = e
  · calc
      _ ≤ ∑ i : Fin (e+1), (f*ρ + if i = k then b else 0) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i = k
        · subst i
          rw [ite_eq_left rfl,step,hk,he,ite_eq_right (by omega),ite_eq_left rfl,show e+e-2*e = 0 by omega]
          simp only [potential,ite_eq_left,one_mul]
          nlinarith [r.sum]
        rw [ite_eq_right hi,add_zero]
        have hx : i.val < h := by
          have : i.val ≠ k.val := fun hf => hi (Fin.ext hf)
          omega
        rw [step,ite_eq_right (by omega),ite_eq_right (by omega)]
        exact mul_le_mul_of_nonneg_left (potential_le r _) hf.le
      _ = _ := by rw [sum_add_distrib]; simp; ring
  calc
    _ ≤ ∑ i : Fin (e+1), (f*ρ + (if i = j then f*ρ else 0) -
        (if i = k then f*ρ else 0)) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i = k
      · subst i
        have hkj : k ≠ j := by intro hk'; have := congrArg Fin.val hk'; omega
        rw [ite_eq_left rfl,ite_eq_right hkj,step,hk,ite_eq_left (by omega)]
        ring_nf
        exact le_rfl
      rw [ite_eq_right hi,sub_zero]
      by_cases hu : i = j
      · subst i
        rw [ite_eq_left rfl,step,hj,ite_eq_right (by omega),ite_eq_left rfl,one_mul]
        exact (potential_le r _).trans (by nlinarith [r.half])
      have he' : i.val ≠ h := fun h' => hu (Fin.ext h')
      rw [ite_eq_right hu,add_zero,step]
      split
      · rw [zero_mul]
        exact mul_nonneg hf.le r.positive.le
      rw [ite_eq_right (Ne.symm he')]
      exact mul_le_mul_of_nonneg_left (potential_le r _) hf.le
    _ ≤ _ := by rw [sum_sub_distrib,sum_add_distrib]; simp; nlinarith

end
end PaperII.Paths
