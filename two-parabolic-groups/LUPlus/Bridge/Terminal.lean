module

public import LUPlus.Arithmetic.Lifting

@[expose] public section

/-!
# A terminal entry after enlarging one denominator

The endpoint is explicit. Euler's theorem supplies a positive exponent
with `p^h = 1 + s*C`, and the two elementary factors below have bottom
right entry `1/p^h` at the enlarged denominator.
-/

namespace LU.Bridge

open LU.Arithmetic LU.Parabolic Matrix.SpecialLinearGroup

theorem terminal (s t p : ℕ) (hs : 0 < s) (ht : 1 < t) (hp : p.Prime)
    (hc : s.Coprime t) (hd : p ∣ t) :
    ∃ j k : ℕ, 0 < k ∧ ∃ g ∈ group (((s:ℚ)/t)/(p:ℚ)^(2*j)),
      (p:ℚ)^k * g.val 1 1 = 1 := by
  let h := s.totient
  have hh : 0 < h := Nat.totient_pos.mpr hs
  have hu : 1 < p^h := Nat.one_lt_pow hh.ne' hp.one_lt
  have hdv : s ∣ p^h - 1 := (Nat.modEq_iff_dvd' hu.le).mp
    (Nat.ModEq.pow_totient (hc.of_dvd_right hd).symm).symm
  obtain ⟨C,hC⟩ := hdv
  have he : p^h = 1+s*C := by omega
  have he' : (p:ℚ)^h = 1+(s:ℚ)*C := by exact_mod_cast he
  have ht' : (t:ℚ) ≠ 0 := by positivity
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let y := ((s:ℚ)/t)/(p:ℚ)^(2*h)
  refine ⟨h,h,hh,_,(group y).mul_mem (lower_mem y (-((C:ℤ)*t*p^h))) (upper_mem y 1),?_⟩
  rw [coe_mul]
  simp [Matrix.mul_apply,Fin.sum_univ_two,y,two_mul,pow_add]
  field_simp
  linear_combination he'

theorem small_input : upper (1/(2:ℚ)) ∈ group ((3:ℚ)/2) := by
  have hg := (group ((3:ℚ)/2)).mul_mem (lower_mem _ (-1)) (upper_mem _ 1)
  have hu := reciprocal_shift (by norm_num) hg 4 (by
    rw [coe_mul]
    norm_num [Matrix.mul_apply,Fin.sum_univ_two])
  apply divisor_shift (t := 4) (by decide) (by decide)
  norm_num at hu ⊢
  exact hu

end LU.Bridge
