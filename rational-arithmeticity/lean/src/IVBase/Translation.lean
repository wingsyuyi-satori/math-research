module

public import IVBase.Shears

@[expose] public section

/-!
# Paper IV. Translation

The declaration selection and original modules are recorded in provenance/.
-/

-- From LUPlus.Parabolic.Pair
section
namespace LU.Parabolic

abbrev R := Matrix (Fin 2) (Fin 2) ℚ

section

variable {G : Type*} [Group G]

end

def upper (d : ℚ) : SL2Q := ⟨!![1,d;0,1],by simp [Matrix.det_fin_two]⟩

def lower (d : ℚ) : SL2Q := ⟨!![1,0;d,1],by simp [Matrix.det_fin_two]⟩

def standard (t : ℚ) : SL2Q := ⟨!![t,-1;1,0],by simp [Matrix.det_fin_two]⟩

@[simp] theorem upper_val (d : ℚ) : (upper d).val = !![1,d;0,1] := rfl

@[simp] theorem lower_val (d : ℚ) : (lower d).val = !![1,0;d,1] := rfl

@[simp] theorem standard_val (t : ℚ) : (standard t).val = !![t,-1;1,0] := rfl

end LU.Parabolic
end

-- From LUPlus.Parabolic.Conjugate
section
namespace LU.Parabolic

open Matrix.SpecialLinearGroup

variable {X Y X' Y' : SL2Q} {D : R}

theorem det_eq (X : SL2Q) :
    X.val 0 0 * X.val 1 1 - X.val 0 1 * X.val 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using X.property

theorem conjugate_form (X : SL2Q) (d : ℚ) :
    (X * upper d * X⁻¹).val =
    !![1-X.val 0 0 * X.val 1 0 * d, (X.val 0 0)^2*d;
       -(X.val 1 0)^2*d, 1+X.val 0 0 * X.val 1 0 * d] := by
  rw [coe_mul,coe_mul,coe_inv, Matrix.adjugate_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination det_eq X
  · ring
  · ring
  · linear_combination det_eq X

theorem lower_pow (x : ℚ) (n : ℕ) : lower x ^ n = lower (n*x) := by
  induction n with
  | zero =>
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ,ih]
    apply Subtype.ext
    rw [coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    ring

end LU.Parabolic
end

-- From LUPlus.Parabolic.NormalForm
section
namespace LU.Parabolic

open Matrix.SpecialLinearGroup

def tr (X : SL2Q) : ℚ := X.val.trace

end LU.Parabolic
end

-- From LUPlus.Parabolic.Elliptic
section
namespace LU.Parabolic

open Matrix.SpecialLinearGroup

private theorem bound_column (t : ℚ) (ht : |t| < 2) :
    ∃ M : ℚ, 0 < M ∧ ∀ (n : ℕ) (i : Fin 2), |(standard t ^ n).val i 0| ≤ M := by
  have hq : 0 < 4-t^2 := by nlinarith [sq_abs t, abs_nonneg t]
  have he (n : ℕ) :
      let x := (standard t ^ n).val 0 0
      let y := (standard t ^ n).val 1 0
      x^2 - t*x*y + y^2 = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp [pow_succ',coe_mul,Matrix.mul_apply,Fin.sum_univ_two] at ih ⊢
      linear_combination ih
  have hcap (v : ℚ) (hv : (4-t^2)*v^2 ≤ 4) : |v| ≤ 1 + 4/(4-t^2) := by
    have hh := (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact hv : v^2 * (4-t^2) ≤ 4)
    nlinarith [sq_nonneg (|v|-1),sq_abs v]
  refine ⟨1+4/(4-t^2),by positivity,?_⟩
  intro n i
  have h : ((standard t ^ n).val 0 0)^2 -
      t*(standard t ^ n).val 0 0*(standard t ^ n).val 1 0 +
      ((standard t ^ n).val 1 0)^2 = 1 := he n
  apply hcap
  fin_cases i
  · change (4-t^2)*((standard t ^ n).val 0 0)^2 ≤ 4
    nlinarith only [h, sq_nonneg (t*(standard t ^ n).val 0 0 - 2*(standard t ^ n).val 1 0)]
  · change (4-t^2)*((standard t ^ n).val 1 0)^2 ≤ 4
    nlinarith only [h, sq_nonneg (t*(standard t ^ n).val 1 0 - 2*(standard t ^ n).val 0 0)]

private theorem small_square (X : ℕ → Fin 2 → ℚ) {M ε : ℚ} (hε : 0 < ε)
    (hb : ∀ n i, |X n i| ≤ M) :
    ∃ i j : ℕ, i < j ∧ ∀ k, |X j k-X i k| ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*M/ε)
  let y := fun (n : ℕ) (i : Fin 2) => (X n i + M)/ε
  have hy (n i) : 0 ≤ y n i := div_nonneg (by linarith [(abs_le.mp (hb n i)).1]) hε.le
  have hlt (n i) : ⌊y n i⌋₊ < N := by
    rw [Nat.floor_lt (hy n i)]
    apply lt_of_le_of_lt _ hN
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hb n i)).2]) hε.le
  let f := fun (n : ℕ) (i : Fin 2) => (⟨⌊y n i⌋₊,hlt n i⟩ : Fin N)
  obtain ⟨a,b,hab,he⟩ : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a,b,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.symm⟩
  refine ⟨a,b,hab,?_⟩
  intro i
  have hn : ⌊y a i⌋₊ = ⌊y b i⌋₊ := congrArg (fun g => ((g i):Fin N).val) he
  have h₁ := Nat.floor_le (hy a i)
  have h₂ := Nat.lt_floor_add_one (y a i)
  have h₃ := Nat.floor_le (hy b i)
  have h₄ := Nat.lt_floor_add_one (y b i)
  rw [hn] at h₁ h₂
  have hd : |y b i-y a i| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hmul := mul_le_mul_of_nonneg_right hd hε.le
  have hmul' := abs_mul (y b i-y a i) ε
  rw [abs_of_pos hε] at hmul'
  rw [one_mul, ← hmul'] at hmul
  have hh : (y b i-y a i)*ε = X b i-X a i := by
    dsimp [y]
    rw [sub_mul,div_mul_cancel₀ _ hε.ne',div_mul_cancel₀ _ hε.ne']
    ring
  rwa [hh] at hmul

theorem small_return (t d : ℚ) (ht : |t| < 2) :
    ∃ n : ℕ, 0 < n ∧ |d*(standard t ^ n).val 1 0| < 2 := by
  obtain ⟨M,hM,hb⟩ := bound_column t ht
  let ε := 1/(M*(1+|d|))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨i,j,hij,hc⟩ :=
    small_square (fun n k => (standard t ^ n).val k 0) hε hb
  have he : standard t ^ (j-i) = (standard t ^ i)⁻¹ * standard t ^ j := by
    apply eq_inv_mul_iff_mul_eq.mpr
    rw [← pow_add,Nat.add_sub_cancel' hij.le]
  let X := (standard t ^ i).val
  let Y := (standard t ^ j).val
  have hr : (standard t ^ (j-i)).val 1 0 =
      X 0 0*(Y 1 0-X 1 0) - X 1 0*(Y 0 0-X 0 0) := by
    rw [he,coe_mul,coe_inv,Matrix.adjugate_fin_two]
    simp [X,Y,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  refine ⟨j-i,by omega,?_⟩
  rw [hr,abs_mul]
  have hh (a b : Fin 2) : |X a 0*(Y b 0-X b 0)| ≤ M*ε := by
    rw [abs_mul]
    exact mul_le_mul (hb i a) (hc b) (abs_nonneg _) hM.le
  calc
    _ ≤ |d| * (M*ε+M*ε) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hh 0 1) (hh 1 0)))
        (abs_nonneg _)
    _ = 2*|d|/(1+|d|) := by dsimp [ε]; field_simp; ring
    _ < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith

end LU.Parabolic
end

-- From LUPlus.Parabolic.Criterion
section
namespace LU.Parabolic

open Matrix.SpecialLinearGroup

theorem upper_neg (d : ℚ) : upper (-d) = (upper d)⁻¹ := by
  apply Subtype.ext
  rw [coe_inv,Matrix.adjugate_fin_two]
  simp

theorem upper_pow (x : ℚ) (n : ℕ) : upper x ^ n = upper (n*x) := by
  induction n with
  | zero =>
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ,ih]
    apply Subtype.ext
    rw [coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    ring

theorem upper_zpow (d : ℚ) (n : ℤ) : upper d ^ n = upper (n*d) := by
  cases n with
  | ofNat n => simp [upper_pow]
  | negSucc n =>
    rw [zpow_negSucc,upper_pow,← upper_neg]
    congr 1
    push_cast
    ring

end LU.Parabolic
end

-- From LUPlus.Arithmetic.Translations
section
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

theorem change_prime_identity (x y P : ℚ) (hp : P ≠ 0)
    (he : P = 1+x*(1+y)) :
    upper x * lower y * upper 1 * lower (-x*y/P) = lower (y/P) * upper P := by
  apply Subtype.ext
  simp only [coe_mul,upper_val,lower_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> rw [he] <;> ring

end LU.Arithmetic
end

-- From LUPlus.Arithmetic.Entry
section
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
end

-- From LUPlus.Arithmetic.Powers
section
namespace LU.Arithmetic

private theorem expand_power (r z n : ℕ) :
    ∃ w : ℕ, (1+r^2*z)^n = 1 + r^2*z*(n + r^2*w) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨w+z*(n+r^2*w),by rw [pow_succ,hw]; ring⟩

private theorem raise_exact {p r : ℕ} (hr : r.Prime) {k a x : ℕ}
    (h : p^k = 1+r^(a+2)*x) (hx : ¬ r ∣ x) (i : ℕ) :
    ∃ k' X : ℕ, p^k' = 1 + r^(a+2+i)*X ∧ ¬r ∣ X := by
  induction i with
  | zero => exact ⟨k,x,h,hx⟩
  | succ i ih =>
    obtain ⟨u,y,hu,hy⟩ := ih
    have he : p^u = 1+r^2*(r^(a+i)*y) := by
      rw [hu,show a+2+i = a+i+2 by omega,pow_add]
      ring
    obtain ⟨w,hw⟩ := expand_power r (r^(a+i)*y) r
    refine ⟨u*r,y*(1+r*w),?_,?_⟩
    · rw [pow_mul,he,hw,show a+2+i.succ = a+i+3 by omega,pow_add]
      ring
    · rw [hr.dvd_mul]
      exact not_or_intro hy (fun hd => hr.not_dvd_one
        ((Nat.dvd_add_left (Nat.dvd_mul_right r w)).mp (by simpa [add_comm] using hd)))

theorem choose_powers {p r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hs : 0 < s) (hcs : r.Coprime s) :
    ∃ k b X C : ℕ, p^k = 1+r^b*X ∧ r^(b+1) = 1+s*C ∧ r.Coprime X := by
  let u := (r^2).totient
  have hu : 0 < u := Nat.totient_pos.mpr (Nat.pow_pos hr.pos)
  have ha : 1 < p^u := Nat.one_lt_pow hu.ne' hp.one_lt
  have hd : r^2 ∣ p^u-1 := (Nat.modEq_iff_dvd' ha.le).mp
    (Nat.ModEq.pow_totient (((Nat.coprime_primes hp hr).mpr hne).pow_right 2)).symm
  obtain ⟨z,hz⟩ := hd
  have hn : z ≠ 0 := by
    intro he
    rw [he,mul_zero] at hz
    omega
  obtain ⟨a,x,hx,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn r hr.ne_one
  have h : p^u = 1 + r^(a+2)*x := by
    rw [he] at hz
    calc
      p^u = 1 + r^2*(r^a*x) := by omega
      _ = _ := by rw [pow_add]; ring
  let i := s.totient*(a+3) - (a+3)
  have hi : a+2+i+1 = s.totient*(a+3) := by
    have hle := Nat.le_mul_of_pos_left (a+3) (Nat.totient_pos.mpr hs)
    unfold i
    omega
  obtain ⟨k,X,hk,hX⟩ := raise_exact hr h hx i
  have hd' : s ∣ r^(a+2+i+1)-1 := by
    apply (Nat.modEq_iff_dvd' (Nat.pow_pos hr.pos)).mp
    rw [hi,pow_mul]
    simpa using ((Nat.ModEq.pow_totient hcs).pow (a+3)).symm
  obtain ⟨C,hC⟩ := hd'
  refine ⟨k,a+2+i,X,C,hk,?_,hr.coprime_iff_not_dvd.mpr hX⟩
  have hp' : 0 < r^(a+2+i+1) := Nat.pow_pos hr.pos
  omega

end LU.Arithmetic
end

-- From LUPlus.Arithmetic.Transport
section
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup

theorem bezout_shift {q : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (hc : a.natAbs.Coprime b) (h : upper ((a:ℚ)/b) ∈ group q) :
    upper (1/(b:ℚ)) ∈ group q := by
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  let u := a.gcdA b
  let v := a.gcdB b
  have eg := Int.gcd_eq_gcd_ab a b
  rw [Int.gcd_def,Int.natAbs_natCast,hc.gcd_eq_one] at eg
  have he : (1:ℚ) = a*(u:ℚ) + b*(v:ℚ) := by exact_mod_cast eg
  have hu := (group q).mul_mem ((group q).zpow_mem h u) (upper_mem q v)
  rw [upper_zpow,add_upper,show (u:ℚ) * (a / (b:ℚ)) + v = 1 / b by
    field_simp
    linear_combination -he] at hu
  exact hu

theorem divisor_shift {q : ℚ} {t m : ℕ} (ht : t ≠ 0) (hd : m ∣ t)
    (h : upper (1/(t:ℚ)) ∈ group q) :
    upper (1/(m:ℚ)) ∈ group q := by
  obtain ⟨v,rfl⟩ := hd
  have hn : (v:ℚ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul ht
  have hu := (group q).pow_mem h v
  rw [upper_pow, Nat.cast_mul, show (v:ℚ) * (1/((m:ℚ)*v)) = 1/m by
    rw [← div_div]; field_simp] at hu
  exact hu

private theorem solve_upper {q x y P : ℚ} (hp : P ≠ 0)
    (he : P = 1+x*(1+y))
    (ha : lower y ∈ group q)
    (hb : lower (-x*y/P) ∈ group q)
    (hc : lower (y/P) ∈ group q)
    (hd : upper P ∈ group q) : upper x ∈ group q := by
  have hi : upper 1 ∈ group q := by simpa using upper_mem q 1
  have hw : upper x * lower y * upper 1 * lower (-x*y/P) ∈ group q := by
    rw [change_prime_identity x y P hp he]
    exact (group q).mul_mem hc hd
  have cancel {g h : SL2Q} (hw : g*h ∈ group q) (hh : h ∈ group q) :
      g ∈ group q := by
    simpa using (group q).mul_mem hw ((group q).inv_mem hh)
  exact cancel (cancel (cancel hw hb) hi) ha

theorem change_prime {s t p r : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hp : p.Prime) (hr : r.Prime) (hd : r ∣ t)
    (h : upper (1/(p:ℚ)) ∈ group (s/t)) :
    upper (1/(r:ℚ)) ∈ group (s/t) := by
  by_cases hpr : p = r
  · exact hpr ▸ h
  obtain ⟨k,b,X,C,hk,hC,hX⟩ := choose_powers hp hr hpr hs (hc.of_dvd_right hd).symm
  obtain ⟨v,hv⟩ := hd
  have ht' : (t:ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hr' : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hq : (s:ℚ)/t ≠ 0 := div_ne_zero (by exact_mod_cast hs.ne') ht'
  have hpk : (p:ℚ)^k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  have h1 : (p:ℚ)^k = 1+(r:ℚ)^b*X := by exact_mod_cast hk
  have h2 : (r:ℚ)^(b+1) = 1+(s:ℚ)*C := by exact_mod_cast hC
  have h3 : (t:ℚ) = (r:ℚ)*v := by exact_mod_cast hv
  have ha := lower_mem ((s:ℚ)/t) ((C:ℤ)*t)
  have hb := (exchange_shift hq).mpr (powered_shift hq hp.ne_zero h (-((X:ℤ)*C*v)) k)
  have hd' := (exchange_shift hq).mpr (powered_shift hq hp.ne_zero h ((C:ℤ)*t) k)
  have hg := upper_mem ((s:ℚ)/t) ((p:ℤ)^k)
  push_cast at ha hb hd' hg
  apply bezout_shift (a:=X) hr.ne_zero (by simpa using hX.symm)
  rw [Int.cast_natCast]
  apply solve_upper (y := (s:ℚ)*C) hpk _ _ _ _ hg
  · rw [h1,← h2,pow_succ]
    field_simp
  · convert ha using 2
    field_simp
  · convert hb using 2
    field_simp
    rw [h3]
    ring
  · convert hd' using 2
    field_simp

theorem transport {s t p : ℕ} (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hp : p.Prime) (h : upper (1/(p:ℚ)) ∈ group (s/t)) :
    upper (1/(t:ℚ)) ∈ group (s/t) := by
  have hq : (s:ℚ)/t ≠ 0 := div_ne_zero (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne')
  refine Nat.recOnMul (motive := fun m => m ∣ t → upper (1/(m:ℚ)) ∈ group (s/t))
    ?_ ?_ ?_ ?_ t (dvd_refl t)
  · intro h0
    exact (ht.ne' (Nat.eq_zero_of_zero_dvd h0)).elim
  · intro _
    simpa using upper_mem ((s:ℚ)/t) 1
  · intro r hr hd
    exact change_prime hs ht hc hp hr hd h
  · intro a b ha hb hd
    have hda := dvd_trans (Nat.dvd_mul_right a b) hd
    have hdb := dvd_trans (Nat.dvd_mul_left b a) hd
    have hn := ne_zero_of_dvd_ne_zero ht.ne' hdb
    rw [Nat.cast_mul,← div_div]
    exact divide_shift hq hn (hb hdb) (ha hda)

end LU.Arithmetic
end

-- From LUPlus.Arithmetic.Lifting
section
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup

def fractional (q : ℚ) : Prop :=
  ∃ x : ℚ, (∀ n : ℤ, x ≠ (n:ℚ)) ∧ upper x ∈ group q

theorem prime_of_fractional {q : ℚ} (h : fractional q) :
    ∃ p : ℕ, p.Prime ∧ upper (1/(p:ℚ)) ∈ group q := by
  obtain ⟨x,hx,hu⟩ := h
  have hd : x.den ≠ 1 := by
    intro he
    apply hx x.num
    simpa only [he,Nat.cast_one,div_one] using (Rat.num_div_den x).symm
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hd
  refine ⟨p,hp,divisor_shift x.den_pos.ne' hdiv ?_⟩
  exact bezout_shift x.den_pos.ne' x.reduced (by rwa [Rat.num_div_den])

theorem fractional_of_reciprocal {q : ℚ} {t : ℕ} (ht : 1 < t)
    (h : upper (1/(t:ℚ)) ∈ group q) : fractional q := by
  refine ⟨_,?_,h⟩
  intro n hn
  have ht' : (1:ℚ) < t := by exact_mod_cast ht
  have hp : (0:ℚ) < 1/t := by positivity
  have hlt : (1:ℚ)/t < 1 := (div_lt_one (by positivity)).mpr ht'
  rw [hn] at hp hlt
  have hpos : 0 < n := by exact_mod_cast hp
  have hneg : n < 1 := by exact_mod_cast hlt
  omega

theorem lifting (s t : ℕ) (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t) :
    fractional (s/t) ↔ upper (1/(t:ℚ)) ∈ group (s/t) := by
  refine ⟨?_,fractional_of_reciprocal ht⟩
  intro h
  obtain ⟨p,hp,hu⟩ := prime_of_fractional h
  exact transport hs (by omega) hc hp hu

theorem group_neg (q : ℚ) : group (-q) = group q := by
  have le (x : ℚ) : group (-x) ≤ group x := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl
    · simpa using lower_mem x (-1)
    · simpa using upper_mem x 1
  exact le_antisymm (le q) (by simpa using le (-q))

theorem group_natAbs (s : ℤ) (t : ℕ) :
    group ((s:ℚ)/t) = group ((s.natAbs:ℚ)/t) := by
  cases s with
  | ofNat n => simp
  | negSucc n =>
    have h : ((Int.negSucc n):ℚ) = -(((Int.negSucc n).natAbs:ℕ):ℚ) := by simp
    rw [h,neg_div,group_neg]

theorem signed_lifting (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 1 < t)
    (hc : s.natAbs.Coprime t) :
    fractional (s/t) ↔ upper (1/(t:ℚ)) ∈ group (s/t) := by
  unfold fractional
  rw [group_natAbs]
  exact lifting _ _ (Int.natAbs_pos.mpr hs) ht hc

theorem local_shifts (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 1 < t)
    (hc : s.natAbs.Coprime t) (h : fractional (s/t)) (a : ℤ) (k : ℕ) :
    upper ((a:ℚ)/(t:ℚ)^k) ∈ group (s/t) ∧
    lower ((s:ℚ)*a/(t:ℚ)^k) ∈ group (s/t) := by
  have ht0 : t ≠ 0 := by omega
  have ht' : (t:ℚ) ≠ 0 := by exact_mod_cast ht0
  have hq : (s:ℚ)/t ≠ 0 := div_ne_zero (by exact_mod_cast hs) ht'
  have hu := (signed_lifting s t hs ht hc).mp h
  refine ⟨powered_shift hq ht0 hu a k,?_⟩
  have hl := (exchange_shift hq).mpr (powered_shift hq ht0 hu (a*t) k)
  push_cast at hl
  convert hl using 2
  field_simp

end LU.Arithmetic
end

-- From LUPlus.Arithmetic.FromZero
section
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup

open LU.Continuant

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

end LU.Arithmetic
end

-- From LUPlus.Arithmetic.NormalForm
section
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup

open LU.Continuant

private def form (q : ℚ) (M : QMat) : Prop :=
  ∃ b ns, Nonzero ns ∧ M = alt q b ns

private theorem prepend {q : ℚ} {M : QMat} (b : Bool) (n : ℤ) (hn : n ≠ 0)
    (h : form q M) : form q (block q b n * M) := by
  obtain ⟨c,ns,hs,rfl⟩ := h
  cases ns with
  | nil => exact ⟨b,[n],by simp [Nonzero,hn],rfl⟩
  | cons m ns =>
    by_cases hc : c = b
    · subst c
      rw [alt,← mul_assoc,← block_add]
      by_cases he : n+m = 0
      · refine ⟨!b,ns,((nonzero_cons _ _).mp hs).2,?_⟩
        have h0 : block q b 0 = 1 := by
          ext i j
          cases b <;> fin_cases i <;> fin_cases j <;> simp [block]
        rw [he,h0,one_mul]
      · exact ⟨b,(n+m)::ns,(nonzero_cons _ _).mpr ⟨he,((nonzero_cons _ _).mp hs).2⟩,rfl⟩
    · have hne : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      exact ⟨b,n::m::ns,(nonzero_cons _ _).mpr ⟨hn,hs⟩,rfl⟩

theorem as_alt {q : ℚ} {g : SL2Q} (hg : g ∈ group q) :
    ∃ b ns, Nonzero ns ∧ g.val = alt q b ns := by
  change form q g.val
  unfold group at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨false,[],by simp [Nonzero],rfl⟩
  | mul_left x hx y _ ih =>
    rw [coe_mul]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · simpa [block] using prepend false 1 one_ne_zero ih
    · simpa [block] using prepend true 1 one_ne_zero ih
  | inv_mul_cancel x hx y _ ih =>
    rw [coe_mul]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · rw [← lower_neg]
      simpa [block] using prepend false (-1) (by decide) ih
    · rw [← upper_neg]
      simpa [block] using prepend true (-1) (by decide) ih

end LU.Arithmetic
end
