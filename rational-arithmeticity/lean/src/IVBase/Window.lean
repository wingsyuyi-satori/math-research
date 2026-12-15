module

public import IVBase.Index

@[expose] public section

/-!
# Paper IV. Window

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.CuspTransfer
section
namespace LU.Arithmetic.Propagation

open LU.Parabolic Matrix.SpecialLinearGroup

theorem upper_fixed (x y : ℚ) :
    upper x * upper y * (upper x)⁻¹ = upper y := by
  rw [← upper_neg,add_upper,add_upper,show x+y + -x = y by ring]

theorem parabolic_form (P : SL2Q) (hP : tr P = 2) (hc : P.val 1 0 ≠ 0) :
    let x := (P.val 0 0-1) / P.val 1 0
    upper x * lower (P.val 1 0) * (upper x)⁻¹ = P := by
  apply Subtype.ext
  rw [lower_conjugate]
  rw [tr,Matrix.trace_fin_two] at hP
  have hdet := det_eq P
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · field_simp
    ring
  · field_simp
    linear_combination hdet - P.val 0 0 * hP
  · field_simp
    linarith

theorem shift_from_parabolic {H : Subgroup SL2Q} (hB : upper 1 ∈ H)
    {P : SL2Q} (h : P ∈ H) (hP : tr P = 2) (hc : P.val 1 0 ≠ 0)
    {y : ℚ} (hy : upper y ∈ group (P.val 1 0)) :
    upper y ∈ H := by
  let x := (P.val 0 0-1) / P.val 1 0
  let f := (MulAut.conj (upper x)).toMonoidHom
  have hin : group (P.val 1 0) ≤ H.comap f := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    change upper x * g * (upper x)⁻¹ ∈ H
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · have hform := parabolic_form P hP hc
      change upper x * lower _ * (upper x)⁻¹ = P at hform
      rwa [hform]
    · rwa [upper_fixed]
  have h' : upper x * upper y * (upper x)⁻¹ ∈ H := hin hy
  rwa [upper_fixed] at h'

theorem shift_from_square {H : Subgroup SL2Q} (hB : upper 1 ∈ H)
    {g : SL2Q} (hg : g ∈ H) (hc : g.val 1 0 ≠ 0)
    {y : ℚ} (hy : upper y ∈ group ((g.val 1 0)^2)) : upper y ∈ H := by
  let P := g * upper 1 * g⁻¹
  have hp : P ∈ H := H.mul_mem (H.mul_mem hg hB) (H.inv_mem hg)
  have hc' : P.val 1 0 = -(g.val 1 0)^2 := by
    unfold P
    rw [conjugate_form]
    simp
  have ht : tr P = 2 := by
    unfold P tr
    rw [conjugate_form,Matrix.trace_fin_two]
    simp
    ring
  exact shift_from_parabolic hB hp ht (by rw [hc']; exact neg_ne_zero.mpr (pow_ne_zero _ hc))
    (by rwa [hc',group_neg])

theorem upper_one (q : ℚ) : upper 1 ∈ group q := by simpa using upper_mem q 1

theorem lower_self (q : ℚ) : lower q ∈ group q := by simpa using lower_mem q 1

theorem fractional_square {q : ℚ} {g : SL2Q} (hg : g ∈ group q) (hc : g.val 1 0 ≠ 0)
    (hf : fractional ((g.val 1 0)^2)) : fractional q := by
  obtain ⟨v,hv,hu⟩ := hf
  exact ⟨v,hv,shift_from_square (upper_one _) hg hc hu⟩

theorem from_square {q : ℚ} (hq : q ≠ 0) (hf : fractional (q^2)) : fractional q :=
  fractional_square (g:=lower q) (lower_self q) hq hf

theorem from_dyadic_power {q : ℚ} (hq : q ≠ 0) (n : ℕ)
    (hf : fractional (q^(2^n))) : fractional q := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ, pow_mul] at hf
    exact ih (from_square (pow_ne_zero _ hq) hf)

theorem from_multiple {q : ℚ} (m : ℤ) (hf : fractional (m*q)) : fractional q := by
  have le : group (m*q) ≤ group q := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl
    · exact lower_mem q m
    · exact upper_one q
  obtain ⟨v,hv,hu⟩ := hf
  exact ⟨v,hv,le hu⟩

theorem fractional_neg (q : ℚ) : fractional (-q) ↔ fractional q := by
  simp only [fractional, group_neg]

theorem fractional_abs (q : ℚ) : fractional |q| ↔ fractional q := by
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, fractional_neg]

end LU.Arithmetic.Propagation
end

-- From Next.EllipticReturns
section
namespace LU.Arithmetic.Propagation

open LU.Parabolic Matrix.SpecialLinearGroup

def turn (q : ℚ) : SL2Q := lower q * upper (-1)

theorem turn_mem (q : ℚ) : turn q ∈ group q := by
  exact (group _).mul_mem (by simpa using lower_mem q 1) (by simpa using upper_mem q (-1))

theorem turn_val (q : ℚ) : (turn q).val = !![1,-1;q,1-q] := by
  rw [turn,coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem turn_link (q : ℚ) (n : ℕ) :
    (turn q ^ n).val 1 0 = q * (standard (2-q)^n).val 1 0 := by
  let T : R := !![1,q-1;0,q]
  have h : (turn q).val * T = T * (standard (2-q)).val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn_val,T,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hpow : (turn q ^ n).val * T = T * (standard (2-q)^n).val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',coe_mul,coe_mul,mul_assoc,ih,← mul_assoc,h,mul_assoc]
  have hh := congrArg (fun M : R => M 1 0) hpow
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at hh
  simpa [T] using hh

private theorem clear_column (s : ℤ) (t : ℕ) (ht : 0 < t)
    (hc : IsCoprime s (t:ℤ)) (n : ℕ) :
    ∃ x y : ℤ, (t:ℤ) ∣ x ∧ IsCoprime y (t:ℤ) ∧
      (turn (s/t) ^ (n+1)).val 0 0 = (x:ℚ)/(t:ℚ)^(n+1) ∧
      (turn (s/t) ^ (n+1)).val 1 0 = (y:ℚ)/(t:ℚ)^(n+1) := by
  have h0 : (t:ℚ) ≠ 0 := by positivity
  induction n with
  | zero => exact ⟨t,s,dvd_refl _,hc,by simp [turn_val,h0],by simp [turn_val]⟩
  | succ n ih =>
    obtain ⟨x,y,hx,hy,hA,hC⟩ := ih
    refine ⟨(t:ℤ)*(x-y), s*x+((t:ℤ)-s)*y,dvd_mul_right _ _,?_,?_,?_⟩
    · obtain ⟨w,rfl⟩ := hx
      rw [show s*((t:ℤ)*w)+(t-s)*y = -(s*y)+t*(s*w+y) by ring]
      exact (hc.mul_left hy).neg_left.add_mul_left_left _
    · rw [pow_succ', coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hC, turn_val]
      simp
      field_simp
      ring
    · rw [pow_succ', coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hC, turn_val]
      simp
      field_simp
      ring

theorem den_mk {s : ℤ} {t : ℕ} (ht : 0 < t) (hc : IsCoprime s (t:ℤ)) :
    ((s:ℚ)/t).den = t := by
  have h : s.natAbs.Coprime (t:ℤ).natAbs := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def] at hc
    exact hc
  have hr := Rat.den_div_eq_of_coprime (a:=s) (b:=(t:ℤ)) (by omega) h
  push_cast at hr
  exact_mod_cast hr

theorem turn_den (q : ℚ) (n : ℕ) : ((turn q ^ n).val 1 0).den = q.den^n := by
  cases n with
  | zero => simp
  | succ n =>
    have hc : IsCoprime q.num (q.den:ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
      exact q.reduced
    obtain ⟨x,y,_,hy,_,hC⟩ := clear_column q.num q.den q.den_pos hc n
    rw [Rat.num_div_den,← Nat.cast_pow] at hC
    rw [hC]
    apply den_mk (pow_pos q.den_pos _)
    rw [Nat.cast_pow]
    exact hy.pow_right

theorem turn_nonzero {q : ℚ} (hd : 1 < q.den) {n : ℕ} (hn : 0 < n) :
    (turn q ^ n).val 1 0 ≠ 0 := by
  intro hz
  have hgt : 1 < ((turn q ^ n).val 1 0).den := by
    rw [turn_den]
    exact one_lt_pow₀ hd hn.ne'
  rw [hz] at hgt
  simp at hgt

theorem turn_small {q : ℚ} (hq : 0 < q) (hu : q < 4)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ |(turn q ^ n).val 1 0| < ε := by
  have ht : |2-q| < 2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  obtain ⟨n,hn,h⟩ := small_return (2-q) (2*q/ε) ht
  refine ⟨n,hn,?_⟩
  rw [turn_link]
  rw [show 2*q/ε*(standard (2-q)^n).val 1 0 =
    2*(q*(standard (2-q)^n).val 1 0)/ε by ring,
    abs_div,abs_mul,abs_of_pos hε,abs_of_pos (show (0:ℚ)<2 by decide),
    div_lt_iff₀ hε] at h
  linarith

end LU.Arithmetic.Propagation
end

-- From Next.WindowReduction
section
namespace LU.Arithmetic.Propagation

open LU.Parabolic Matrix.SpecialLinearGroup

private theorem scale_den {d : ℚ} {m : ℤ} (hc : IsCoprime m (d.den : ℤ)) :
    ((m:ℚ)*d).den = d.den := by
  have hd : IsCoprime d.num (d.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def,Int.natAbs_natCast]
    exact d.reduced
  have h := den_mk d.den_pos (hc.mul_left hd)
  rw [Int.cast_mul,mul_div_assoc,Rat.num_div_den] at h
  exact h

private theorem mesh {a b d : ℚ} (hd : 0 < d)
    {t : ℕ} (ht : 0 < t) (hsmall : (t+1:ℚ)*d < b-a)
    {r : ℕ} (hden : d.den = t^r) :
    ∃ m : ℤ, a < m*d ∧ m*d < b ∧ ((m:ℚ)*d).den = d.den := by
  let k : ℤ := ⌊a / (t*d)⌋
  have htd : 0 < (t:ℚ)*d := by positivity
  have hk : (k:ℚ)*(t*d) ≤ a := (le_div_iff₀ htd).mp (Int.floor_le _)
  have hk' : a < (k+1:ℚ)*(t*d) := (div_lt_iff₀ htd).mp (Int.lt_floor_add_one _)
  refine ⟨1+(t:ℤ)*(k+1),?_,?_,?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · apply scale_den
    rw [hden,Nat.cast_pow]
    exact (isCoprime_one_left.add_mul_left_left (k+1)).pow_right

theorem transport_window {q : ℚ} (hq : 0 < q) (hu : q < 4) (ht : 1 < q.den)
    {a b : ℚ} (hb : a < b) (k : ℕ) :
    ∃ x : ℚ, a < x ∧ x < b ∧
      (∃ n : ℕ, 0 < n ∧ x.den = q.den^(n * 2^(k+1))) ∧
      (fractional x → fractional q) := by
  let ε := min 1 ((b-a)/((q.den:ℚ)+1))
  have hε : 0 < ε := lt_min (by decide) (div_pos (by linarith) (by positivity))
  obtain ⟨n,hn,hs⟩ := turn_small hq hu hε
  let g := turn q ^ n
  let c := g.val 1 0
  have hc : c ≠ 0 := turn_nonzero ht hn
  have h1 : |c| < 1 := hs.trans_le (min_le_left _ _)
  have h2 : |c| < (b-a)/((q.den:ℚ)+1) := hs.trans_le (min_le_right _ _)
  let d := (c^2)^(2^k)
  have hd : 0 < d := pow_pos (sq_pos_of_ne_zero hc) _
  have hd' : d ≤ |c| := by
    have hs' : c^2 ≤ |c| := by nlinarith [sq_abs c,abs_nonneg c]
    exact (pow_le_of_le_one (sq_nonneg c) (hs'.trans h1.le) (by positivity : 2^k ≠ 0)).trans hs'
  have hsm : ((q.den:ℚ)+1)*d < b-a := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < (q.den:ℚ)+1)).mp (lt_of_le_of_lt hd' h2)
  have hD : d.den = q.den ^ (n * 2^(k+1)) := by
    dsimp only [d,c,g]
    rw [Rat.den_pow,Rat.den_pow,turn_den,← pow_mul,← pow_mul,
      ← pow_succ']
  obtain ⟨m,hm,hm',he⟩ := mesh hd q.den_pos hsm hD
  refine ⟨m*d,hm,hm',⟨n,hn,he.trans hD⟩,?_⟩
  intro hf
  have hfd : fractional d := from_multiple m hf
  have hfc := from_dyadic_power (q:=c^2) (pow_ne_zero _ hc) k hfd
  exact fractional_square (g:=g) ((group _).pow_mem (turn_mem _) n) hc hfc

def InteriorShifts : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 → 1 < q.den → fractional q

def WindowSquares (a b : ℚ) (k : ℕ) : Prop :=
  ∀ x : ℚ, a < x → x < b →
    (∃ t : ℕ, 1 < t ∧ x.den = t^(2^(k+1))) → fractional (x^2)

theorem square_window_iff {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (k : ℕ) : InteriorShifts ↔ WindowSquares a b k := by
  constructor
  · intro hall x hl hr hex
    have hx : 0 < x := lt_of_le_of_lt ha hl
    have h2 : x < 2 := lt_of_lt_of_le hr hb
    obtain ⟨t,ht,hd⟩ := hex
    have hd' : 1 < x.den := by rw [hd]; exact one_lt_pow₀ ht (by positivity)
    apply hall
    · exact abs_pos.mpr (pow_ne_zero _ hx.ne')
    · rw [abs_of_pos (sq_pos_of_pos hx)]
      nlinarith
    · rw [Rat.den_pow]
      exact one_lt_pow₀ hd' (by decide)
  · intro h q hq hu ht
    have ht' : 1 < |q|.den := by
      rcases le_total 0 q with hp | hn
      · rwa [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn]
        exact ht
    obtain ⟨x,h1,h2,⟨n,hn,hden⟩,htransfer⟩ := transport_window hq hu ht' hab k
    have hx := h x h1 h2 ⟨|q|.den^n,one_lt_pow₀ ht' hn.ne',by rw [← pow_mul,hden]⟩
    exact (fractional_abs q).mp (htransfer (from_square (lt_of_le_of_lt ha h1).ne' hx))

end LU.Arithmetic.Propagation
end

-- From Next.NormalizerReduction
section
namespace LU.Arithmetic.Propagation

open LU.Parabolic Matrix.SpecialLinearGroup

def ArithmeticInterval : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 →
    (group q).IsFiniteRelIndex (Local.ambient q.den)

def CongruenceInterval : Prop :=
  ∀ q : ℚ, 0 < |q| → |q| < 4 → group q = Local.level q.num q.den

theorem arithmetic_iff_congruence : ArithmeticInterval ↔ CongruenceInterval := by
  have hp (q : ℚ) (hq : 0 < |q|) :
      (group q).IsFiniteRelIndex (Local.ambient q.den) ↔
        group q = Local.level q.num q.den := by
    simpa only [Rat.num_div_den] using
      Local.global_finite_iff_level _ _ (Rat.num_ne_zero.mpr (abs_pos.mp hq)) q.den_pos q.reduced
  exact ⟨fun h q hq hu => (hp q hq).mp (h q hq hu),
    fun h q hq hu => (hp q hq).mpr (h q hq hu)⟩

theorem congruence_iff_shifts : CongruenceInterval ↔ InteriorShifts := by
  constructor
  · intro h q hq hu ht
    have hiff := Local.level_iff_fractional (Rat.num_ne_zero.mpr (abs_pos.mp hq)) ht q.reduced
    rw [Rat.num_div_den] at hiff
    exact hiff.mp (h q hq hu)
  · intro h q hq hu
    have hs := Rat.num_ne_zero.mpr (abs_pos.mp hq)
    have hiff := Local.global_level_iff _ _ hs q.den_pos q.reduced
    rw [Rat.num_div_den] at hiff
    apply hiff.mpr
    refine ⟨hu.le,?_⟩
    by_cases ht : q.den = 1
    · rw [ht,Nat.cast_one,div_one]
      exact upper_one q
    · have ht' := q.den_pos
      have h1 : 1 < q.den := by omega
      have hh := signed_lifting _ _ hs h1 q.reduced
      rw [Rat.num_div_den] at hh
      exact hh.mp (h q hq hu h1)

theorem arithmetic_iff_shifts : ArithmeticInterval ↔ InteriorShifts :=
  arithmetic_iff_congruence.trans congruence_iff_shifts

end LU.Arithmetic.Propagation
end

-- From Next.CertifiedIV
section
namespace Certified.IV

open LU.Arithmetic Claim.IV

theorem rat_ring {t : ℕ} (ht : 0 < t) : rationalsAt t = Local.loc t := by
  have hn : (t:ℚ) ≠ 0 := by positivity
  apply le_antisymm
  · apply Subring.closure_le.mpr
    rintro _ (rfl : _ = _)
    exact ⟨1,1,by simp [hn]⟩
  · rintro x ⟨a,n,ha⟩
    have h : (t:ℚ)⁻¹ ∈ rationalsAt t := Subring.subset_closure (Set.mem_singleton _)
    have he : x = (a:ℚ)*((t:ℚ)⁻¹)^n := by
      rw [inv_pow,← div_eq_mul_inv]
      exact (eq_div_iff (pow_ne_zero _ hn)).mpr ha
    rw [he]
    exact (rationalsAt t).mul_mem (intCast_mem _ _) ((rationalsAt t).pow_mem h _)

theorem rational : RationalCriterion := by
  intro q hq
  dsimp only
  unfold Claim.IV.level
  rw [rat_ring q.den_pos]
  have h := Local.global_classification _ _ (Rat.num_ne_zero.mpr hq) q.den_pos q.reduced
  dsimp only at h
  rw [Rat.num_div_den] at h
  have he : (LU.Arithmetic.group q : Set (SL ℚ)) = Local.level q.num q.den ↔
      LU.Arithmetic.group q = Local.level q.num q.den :=
    ⟨fun hh => SetLike.coe_injective hh,congrArg _⟩
  exact ⟨h.1.trans he.symm,h.1.trans h.2.1,fun hf => h.2.2 (h.1.mp hf)⟩

theorem interval_iff : Interval ↔ Propagation.ArithmeticInterval := by
  unfold Interval Propagation.ArithmeticInterval
  apply forall_congr'
  intro q
  rw [rat_ring q.den_pos]
  rfl

end Certified.IV
end
