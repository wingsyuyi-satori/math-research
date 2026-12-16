module

public import PaperIIDivisor
public import PaperIILocalScale

@[expose] public section

namespace PaperII.Quota
open Columns
open scoped Classical
noncomputable section

def ScaleOK (s t M b : ℕ) := 0 < b ∧ (s:ℝ)^M ≤ (b:ℝ)^(2*M)*Dval t M

variable {s t M b u v : ℕ}

theorem scale_ok (ht : 0 < t) (hM : 2 ≤ M) (hb : 0 < b) (he : (s:ℝ) ≤ (b:ℝ)^2) :
    ScaleOK s t M b := by
  refine ⟨hb,?_⟩
  have hh := pow_le_pow_left₀ (by positivity) he M
  rw [← pow_mul] at hh
  exact hh.trans (le_mul_of_one_le_right (by positivity) (exact_gain ht hM).2)

theorem scale_exists (s : ℕ) (ht : 0 < t) (hM : 2 ≤ M) : ∃ b, ScaleOK s t M b :=
  ⟨s+1,scale_ok ht hM (by omega) (by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) s])⟩

def seed (s t M : ℕ) := if h : 0 < t ∧ 2 ≤ M then Nat.find (scale_exists s h.1 h.2) else 0

theorem seed_least (s : ℕ) (ht : 0 < t) (hM : 2 ≤ M) :
    IsLeast {b | ScaleOK s t M b} (seed s t M) := by
  rw [seed,dite_eq_left ⟨ht,hM⟩]
  exact ⟨Nat.find_spec _,fun _ hb => Nat.find_min' _ hb⟩

theorem seed_small (hs : 0 < s) (ht : 0 < t) (hM : 2 ≤ M) :
    seed s t M ≤ ⌈Real.sqrt s⌉₊ := by
  have hh := Real.sqrt_pos.mpr (by positivity : (0:ℝ) < s)
  apply (seed_least s ht hM).2
  exact scale_ok ht hM (Nat.ceil_pos.mpr hh)
    ((Real.sq_sqrt (by positivity : (0:ℝ) ≤ s)).symm.le.trans
      (pow_le_pow_left₀ hh.le (Nat.le_ceil _) 2))

def height (s t : ℕ) := ⌈80 / Real.sqrt (4-s/(t:ℝ))⌉₊

theorem height_bounds (ht : 0 < t) (hs : s < 4*t) (hu : t ≤ 2^u) :
    80 ≤ (height s t:ℝ)*Real.sqrt (4-s/(t:ℝ)) ∧ height s t+1 ≤ 2^(7+u) := by
  have ht' : (0:ℝ) < t := by positivity
  have h : (s:ℝ)+1 ≤ 4*t := by exact_mod_cast hs
  have hh : 1 ≤ (t:ℝ)*(4-s/(t:ℝ)) := by
    rw [mul_sub,mul_div_cancel₀ _ ht'.ne']
    linarith
  have hp : 0 < 4-(s:ℝ)/t := pos_of_mul_pos_right (by linarith only [hh]) ht'.le
  have hd := Real.sqrt_pos.mpr hp
  refine ⟨(div_le_iff₀ hd).mp (Nat.le_ceil _),?_⟩
  have hl : 1 ≤ (t:ℝ)*Real.sqrt (4-s/(t:ℝ)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [one_pow,mul_pow,Real.sq_sqrt hp.le,sq,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast ht) hh
  have hb : height s t ≤ 80*t := by
    rw [height,Nat.ceil_le,div_le_iff₀ hd]
    push_cast
    linarith only [hl]
  rw [pow_add]
  omega

def level (s t v b : ℕ) := 4*max ⌈Real.sqrt (Real.sqrt ((s:ℝ)^2/t))⌉₊
  ⌈(b:ℝ)/(1+v)⌉₊

theorem level_bounds (hs : 0 < s) (ht : 0 < t) (v b : ℕ) :
    4 ≤ level s t v b ∧ 256*s^2 ≤ (level s t v b)^4*t ∧
      4*b ≤ level s t v b*(1+v) := by
  let X := Real.sqrt (Real.sqrt ((s:ℝ)^2/t))
  let r := max ⌈X⌉₊ ⌈(b:ℝ)/(1+v)⌉₊
  have hx : 0 < X := by unfold X; positivity
  have hr : ⌈X⌉₊ ≤ r := le_max_left _ _
  have h : level s t v b = 4*r := rfl
  have hh : X^4 = (s:ℝ)^2/t := by
    rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have he := pow_le_pow_left₀ hx.le ((Nat.le_ceil X).trans (Nat.cast_le.mpr hr : (↑⌈X⌉₊:ℝ) ≤ r)) 4
  rw [hh,div_le_iff₀ (by positivity : (0:ℝ)<t)] at he
  have hb : ⌈(b:ℝ)/(1+v)⌉₊ ≤ r := le_max_right _ _
  rw [Nat.ceil_le,div_le_iff₀ (by positivity)] at hb
  have h1 : s^2 ≤ r^4*t := by exact_mod_cast he
  have h2 : b ≤ r*(1+v) := by exact_mod_cast hb
  rw [h]
  refine ⟨by have := Nat.ceil_pos.mpr hx; omega,?_,by linarith only [h2]⟩
  linarith only [h1]

end
end PaperII.Quota
