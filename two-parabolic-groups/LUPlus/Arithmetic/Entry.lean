module

public import LUPlus.Arithmetic.Translations

@[expose] public section

/-!
# A single diagonal entry is enough

If the square of the lower right entry is the reciprocal of a nonzero
integer m, a translation by 1/m is in the generated group. Over the
rationals, a positive power of any upper unipotent is an integral shift.
This gives a direct proof of the inverse-conjugation step.
-/
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup

private theorem preserves {q : ℚ} {F : SL2Q →* SL2Q}
    (ha : F (lower q) ∈ group q) (hb : F (upper 1) ∈ group q)
    {g : SL2Q} (hg : g ∈ group q) : F g ∈ group q := by
  have le : group q ≤ (group q).comap F := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ha
    · exact hb
  exact le hg

def exchange (q : ℚ) (hq : q ≠ 0) : SL2Q →* SL2Q where
  toFun g := ⟨!![g.val 1 1,g.val 1 0/q;q*g.val 0 1,g.val 0 0],by
    simp [Matrix.det_fin_two]
    field_simp
    linear_combination det_eq g⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    apply Subtype.ext
    change !![(g*h).val 1 1,(g*h).val 1 0/q;q*(g*h).val 0 1,(g*h).val 0 0] =
      !![g.val 1 1,g.val 1 0/q;q*g.val 0 1,g.val 0 0] *
        !![h.val 1 1,h.val 1 0/q;q*h.val 0 1,h.val 0 0]
    rw [coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring

theorem exchange_val (q : ℚ) (hq : q ≠ 0) (g : SL2Q) :
    (exchange q hq g).val = !![g.val 1 1,g.val 1 0/q;q*g.val 0 1,g.val 0 0] := rfl

theorem exchange_shift {q x : ℚ} (hq : q ≠ 0) :
    lower (q*x) ∈ group q ↔ upper x ∈ group q := by
  have hl (u : ℚ) : exchange q hq (lower (q*u)) = upper u := by
    apply Subtype.ext
    rw [exchange_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq]
  have hu (u : ℚ) : exchange q hq (upper u) = lower (q*u) := by
    apply Subtype.ext
    rw [exchange_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have ha : exchange q hq (lower q) ∈ group q := by
    have he : exchange q hq (lower q) = upper 1 := by simpa using hl 1
    rw [he]
    simpa using upper_mem q 1
  have hb : exchange q hq (upper 1) ∈ group q := by
    rw [hu]
    simpa using lower_mem q 1
  constructor
  · intro h
    rw [← hl x]
    exact preserves ha hb h
  · intro h
    rw [← hu x]
    exact preserves ha hb h

theorem lower_conjugate (g : SL2Q) (u : ℚ) :
    (g * lower u * g⁻¹).val =
    !![1+u*g.val 0 1*g.val 1 1, -u*(g.val 0 1)^2;
       u*(g.val 1 1)^2,1-u*g.val 0 1*g.val 1 1] := by
  rw [coe_mul,coe_mul,coe_inv,Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination det_eq g
  · ring
  · ring
  · linear_combination det_eq g

private theorem descend {q x : ℚ} {y : SL2Q}
    (ha : upper x * lower q * (upper x)⁻¹ ∈ group q)
    (hy : upper x * y * (upper x)⁻¹ ∈ group q) : y ∈ group q := by
  let X := upper x
  let F : SL2Q →* SL2Q := (MulAut.conj X).toMonoidHom
  have hb : F (upper 1) ∈ group q := by
    change upper x * upper 1 * (upper x)⁻¹ ∈ group q
    rw [← upper_neg,add_upper,add_upper,show x+1 + -x = 1 by ring]
    simpa using upper_mem q 1
  have step : ∀ n : ℕ, X^n * X * y * (X^n * X)⁻¹ ∈ group q := by
    intro n
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      have h := preserves (F:=F) ha hb ih
      change X * (X^n * X * y * (X^n * X)⁻¹) * X⁻¹ ∈ group q at h
      simpa only [pow_succ' X n, mul_inv_rev,mul_assoc] using h
  have hp := step (x.den-1)
  rw [pow_sub_one_mul x.den_pos.ne' X] at hp
  have hx : X^x.den ∈ group q := by
    rw [show X = upper x from rfl,upper_pow,Rat.den_mul_eq_num]
    exact upper_mem q _
  have h := (group q).mul_mem ((group q).inv_mem hx) ((group q).mul_mem hp hx)
  simpa only [mul_assoc,inv_mul_cancel, mul_one,inv_mul_cancel_left] using h

/-- A single shifted conjugate suffices for normalization. The reverse
inclusion uses the integral power of every rational translation. -/
theorem shift_normalizes {q x : ℚ} :
    upper x ∈ Subgroup.normalizer (group q : Set SL2Q) ↔
      upper x * lower q * (upper x)⁻¹ ∈ group q := by
  constructor
  · intro hn
    exact (Subgroup.mem_normalizer_iff.mp hn _).mp (by simpa using lower_mem q 1)
  · intro ha
    rw [Subgroup.mem_normalizer_iff]
    intro y
    refine ⟨?_,descend ha⟩
    intro hy
    let F := (MulAut.conj (upper x)).toMonoidHom
    have hb : F (upper 1) ∈ group q := by
      change upper x * upper 1 * (upper x)⁻¹ ∈ group q
      rw [← upper_neg,add_upper,add_upper,show x+1 + -x = 1 by ring]
      simpa using upper_mem q 1
    exact preserves (F:=F) ha hb hy

theorem exchange_mem {q : ℚ} (hq : q ≠ 0) (y : SL2Q) :
    exchange q hq y ∈ group q ↔ y ∈ group q := by
  have ha : exchange q hq (lower q) = upper 1 := by
    apply Subtype.ext
    rw [exchange_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq]
  have hb : exchange q hq (upper 1) = lower q := by
    apply Subtype.ext
    rw [exchange_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have he (g : SL2Q) (hg : g ∈ group q) : exchange q hq g ∈ group q :=
    preserves (F:=exchange q hq) (by rw [ha]; simpa using upper_mem q 1)
      (by rw [hb]; simpa using lower_mem q 1) hg
  refine ⟨?_,he y⟩
  intro hy
  have h2 : exchange q hq (exchange q hq y) = y := by
    apply Subtype.ext
    rw [exchange_val,exchange_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq]
    field_simp
  simpa only [h2] using he _ hy

/-- Only the conjugate of the lower generator is used here. -/
theorem conjugate_reciprocal {q : ℚ} (hq : q ≠ 0) {g : SL2Q}
    (hy : g * lower q * g⁻¹ ∈ group q)
    (m : ℤ) (hd : (m:ℚ)*(g.val 1 1)^2 = 1) : upper (1/(m:ℚ)) ∈ group q := by
  have hn : (m:ℚ) ≠ 0 := left_ne_zero_of_mul (show (m:ℚ)*(g.val 1 1)^2 ≠ 0 by
    rw [hd]; exact one_ne_zero)
  have hd0 : g.val 1 1 ≠ 0 := by
    intro he
    rw [he] at hd
    norm_num at hd
  let x := g.val 0 1 / g.val 1 1
  have he : g * lower q * g⁻¹ =
      upper x * lower (q*(g.val 1 1)^2) * (upper x)⁻¹ := by
    apply Subtype.ext
    rw [lower_conjugate,lower_conjugate,upper_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x] <;> field_simp
  rw [he] at hy
  have hm := (group q).zpow_mem hy m
  rw [conj_zpow,lower_zpow,show (m:ℚ)*(q*(g.val 1 1)^2) = q by
    linear_combination q * hd] at hm
  rw [← exchange_shift hq,show 1/(m:ℚ) = (g.val 1 1)^2 by
    field_simp; linear_combination -hd]
  exact descend hm hy

theorem reciprocal_shift {q : ℚ} (hq : q ≠ 0) {g : SL2Q} (hg : g ∈ group q)
    (m : ℤ) (hd : (m:ℚ)*(g.val 1 1)^2 = 1) : upper (1/(m:ℚ)) ∈ group q := by
  have ha : lower q ∈ group q := by simpa using lower_mem q 1
  exact conjugate_reciprocal hq
    ((group q).mul_mem ((group q).mul_mem hg ha) ((group q).inv_mem hg)) m hd

/-- A single reciprocal translation divides every available shift by m. -/
theorem divide_shift {q x : ℚ} (hq : q ≠ 0) {m : ℕ} (hm : m ≠ 0)
    (h : upper (1/(m:ℚ)) ∈ group q) (hx : upper x ∈ group q) :
    upper (x/(m:ℚ)) ∈ group q := by
  have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm
  let F := exchange (q*m) (mul_ne_zero hq hm')
  have hl (u : ℚ) : F (lower (q*u)) = upper (u/(m:ℚ)) := by
    apply Subtype.ext
    unfold F
    rw [exchange_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  have hb : F (upper 1) ∈ group q := by
    have he : F (upper 1) = lower ((m:ℚ)*q) := by
      apply Subtype.ext
      unfold F
      rw [exchange_val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_comm]
    rw [he]
    simpa using lower_mem q (m:ℤ)
  have ha : F (lower q) ∈ group q := by
    have he : F (lower q) = upper (1/(m:ℚ)) := by simpa using hl 1
    rwa [he]
  rw [← hl x]
  exact preserves ha hb ((exchange_shift hq).mpr hx)

theorem powered_shift {q : ℚ} (hq : q ≠ 0) {m : ℕ} (hm : m ≠ 0)
    (h : upper (1/(m:ℚ)) ∈ group q) (a : ℤ) (k : ℕ) :
    upper ((a:ℚ)/(m:ℚ)^k) ∈ group q := by
  induction k with
  | zero => simpa using upper_mem q a
  | succ k ih =>
    rw [pow_succ,← div_div]
    exact divide_shift hq hm h ih

end LU.Arithmetic
