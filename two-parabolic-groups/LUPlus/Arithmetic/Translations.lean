module

public import LUPlus.Parabolic.Criterion

@[expose] public section

/-!
# Fractional translations in rational two-parabolic groups

An element is certified directly in the subgroup closure of the two
matrices. The congruence subgroup consequences use a separate argument
in the manuscript.
-/
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup

def group (q : ℚ) : Subgroup SL2Q := Subgroup.closure {lower q, upper 1}

theorem lower_neg (x : ℚ) : lower (-x) = (lower x)⁻¹ := by
  apply Subtype.ext
  rw [coe_inv,Matrix.adjugate_fin_two]
  simp

theorem lower_zpow (q : ℚ) (n : ℤ) : lower q ^ n = lower (n*q) := by
  cases n with
  | ofNat n => simp [lower_pow]
  | negSucc n =>
    rw [zpow_negSucc,lower_pow,← lower_neg]
    congr 1
    push_cast
    ring

theorem lower_mem (q : ℚ) (n : ℤ) : lower (n*q) ∈ group q := by
  rw [← lower_zpow]
  exact (group q).zpow_mem (Subgroup.subset_closure (by simp)) _

theorem upper_mem (q : ℚ) (n : ℤ) : upper n ∈ group q := by
  have h : upper 1 ∈ group q := Subgroup.subset_closure (by simp)
  simpa [upper_zpow] using (group q).zpow_mem h n

theorem add_upper (x y : ℚ) : upper x * upper y = upper (x+y) := by
  apply Subtype.ext
  rw [coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem add_lower (x y : ℚ) : lower x * lower y = lower (x+y) := by
  apply Subtype.ext
  rw [coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

def square (x : ℚ) := (x-1)^2/x^2

theorem even_identity {x : ℚ} (hx : x ≠ 0) :
    lower (-(x^2)*square x) * upper 1 * lower (-square x) *
      upper (-(x/2)) * lower (2*x*square x) = upper (1/(2*x)) := by
  apply Subtype.ext
  simp only [coe_mul, upper_val, lower_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two,square] <;> field_simp <;> ring

theorem odd_identity {x : ℚ} (hx : x ≠ 0) :
    lower (-x*square x) * upper x * lower (((x+1)/2)*square x) *
      upper 1 * lower (-square x) * upper (-(x^2)) * lower (((x+1)/2)*square x)
       = upper (1/x) := by
  apply Subtype.ext
  simp only [coe_mul, upper_val, lower_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two,square] <;> field_simp <;> ring

/-- Both signs and both parities of n are permitted. -/
theorem square_translation (n : ℤ) (hn : n ≠ 0) :
    upper (1/(n:ℚ)) ∈ group (square n) := by
  have hx : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  let q := square (n:ℚ)
  have lo : lower (-q) ∈ group q := by simpa using lower_mem q (-1)
  have up : upper 1 ∈ group q := by simpa using upper_mem q 1
  let k := n / 2
  rcases (show n = 2*k ∨ n = 2*k+1 by unfold k; omega) with he|ho
  · have hc : (n:ℚ) = 2*k := by exact_mod_cast he
    have hc' : -((n:ℚ)/2) = ((-k:ℤ) : ℚ) := by push_cast; linarith
    have h : upper (1/(2*(n:ℚ))) ∈ group q := by
      rw [← even_identity hx]
      refine (group q).mul_mem ((group q).mul_mem ((group q).mul_mem
        ((group q).mul_mem ?_ up) lo) ?_) ?_
      · simpa [sq,q] using lower_mem q (-(n*n))
      · rw [hc']
        exact upper_mem q _
      · simpa using lower_mem q (2*n)
    have ht := (group q).mul_mem h h
    rwa [add_upper, show (1:ℚ)/(2*n) + 1/(2*n) = 1/n by ring] at ht
  · have hc : (n:ℚ) = 2*k+1 := by exact_mod_cast ho
    have hc' : ((n:ℚ)+1)/2 = ((k+1:ℤ) : ℚ) := by push_cast; linarith
    have mid : lower ((((n:ℚ)+1)/2)*q) ∈ group q := by
      rw [hc']
      exact lower_mem q _
    rw [← odd_identity hx]
    refine (group q).mul_mem ((group q).mul_mem ((group q).mul_mem
      ((group q).mul_mem ((group q).mul_mem ((group q).mul_mem ?_ (upper_mem q n)) mid)
        up) lo) ?_) mid
    · simpa using lower_mem q (-n)
    · simpa [sq] using upper_mem q (-(n*n))

/-- The denominator-prime change uses this exact identity. -/
theorem change_prime_identity (x y P : ℚ) (hp : P ≠ 0)
    (he : P = 1+x*(1+y)) :
    upper x * lower y * upper 1 * lower (-x*y/P) = lower (y/P) * upper P := by
  apply Subtype.ext
  simp only [coe_mul,upper_val,lower_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> rw [he] <;> ring

/-- Reduce a fractional translation to membership of one integral matrix. -/
theorem integral_target (s t c d a : ℤ) (ht : t ≠ 0)
    (hd : 1+s*c=t*d) (ha : c-1-d=t*a) :
    (upper (1/(t:ℚ)) ∈ group (s/t) ↔
      ∃ g ∈ group (s/t), g.val = !![1+(s:ℚ)*a,1+d;(s:ℚ)*(c-d),1+(s:ℚ)*c]) := by
  have ht' : (t:ℚ) ≠ 0 := by exact_mod_cast ht
  have hd' : 1+(s:ℚ)*c=(t:ℚ)*d := by exact_mod_cast hd
  have ha' : (c:ℚ)-1-d=(t:ℚ)*a := by exact_mod_cast ha
  let q : ℚ := (s:ℚ)/t
  let y := upper (1/(t:ℚ))
  let g := lower ((s:ℚ)*c) * upper 1 * lower (-q)
  have hg : g ∈ group q := by
    refine (group q).mul_mem ((group q).mul_mem ?_ ?_) ?_
    · rw [show (s:ℚ)*c = (((t*c:ℤ):ℚ)*q) by dsimp [q]; push_cast; field_simp]
      exact lower_mem q _
    · simpa using upper_mem q 1
    · simpa using lower_mem q (-1)
  have he : (y*g).val = !![1+(s:ℚ)*a,1+d;(s:ℚ)*(c-d),1+(s:ℚ)*c] := by
    have hu : (y * (lower ((s:ℚ)*c) * upper 1)).val =
        !![1+(s:ℚ)*c/t,1+d;(s:ℚ)*c,1+(s:ℚ)*c] := by
      simp only [y,coe_mul,upper_val,lower_val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
        field_simp <;> first | ring1 | linear_combination hd'
    rw [show g = lower ((s:ℚ)*c) * upper 1 * lower (-q) from rfl,← mul_assoc,coe_mul,hu]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,q] <;>
      field_simp <;> first | linear_combination (s:ℚ) * ha' | linear_combination -(s:ℚ) * hd'
  constructor
  · intro h
    exact ⟨y*g,(group q).mul_mem h hg,he⟩
  · rintro ⟨w,hw,hw'⟩
    have h : y*g = w := Subtype.ext (he.trans hw'.symm)
    have hwg : y*g ∈ group q := h.symm ▸ hw
    simpa only [mul_assoc,mul_inv_cancel,mul_one] using (group q).mul_mem hwg ((group q).inv_mem hg)

end LU.Arithmetic
