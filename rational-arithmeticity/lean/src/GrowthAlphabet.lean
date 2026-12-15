module

public import SeedBound
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

-- Source module CoreCleared
section

/-!
# A common denominator and its primitive layers
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Return Finset

variable {q : ℚ} {D p : ℕ} {x : Mat} {G : Subgroup Mat}

def clearedLayer (G : Subgroup Mat) (D : ℕ) : Finset Mat :=
  D.divisors.biUnion (exactLayer G)

theorem mem_cleared (hd : D ≠ 0) :
    x ∈ clearedLayer G D ↔ x ∈ G ∧ Clears D x ∧ Box x := by
  constructor
  · intro hx
    obtain ⟨d,hd',he⟩ := mem_biUnion.mp hx
    obtain ⟨hg,hx,hb⟩ := mem_exact.mp he
    exact ⟨hg,(hx.2 _).mpr (Nat.dvd_of_mem_divisors hd'),hb⟩
  · rintro ⟨hx,hc,hb⟩
    exact mem_biUnion.mpr ⟨_,Nat.mem_divisors.mpr ⟨((exact_den x).2 _).mp hc,hd⟩,
      mem_exact.mpr ⟨hx,exact_den x,hb⟩⟩

theorem cleared_cover (hd : D ≠ 0) (A : Finset Mat) (h : ∀ x ∈ A, x ∈ G ∧ Clears D x) :
    A.card ≤ (clearedLayer G (D*D)).card * (A.image zone).card := by
  refine fiber_bound _ zone (clearedLayer G (D*D)) (fun x y => x⁻¹*y) ?_
    (fun _ _ _ _ => mul_left_cancel)
  intro x hx y hy he
  obtain ⟨hg,hc⟩ := h x hx
  obtain ⟨hg',hc'⟩ := h y hy
  exact (mem_cleared (mul_ne_zero hd hd)).mpr ⟨G.mul_mem (G.inv_mem hg) hg',
    clears_mul (clears_inv hc) hc',zone_box he.symm⟩

theorem cleared_le (G : Subgroup Mat) (D : ℕ) :
    (clearedLayer G D).card ≤ ∑ d ∈ D.divisors, (exactLayer G d).card := card_biUnion_le

theorem extract_layer (G : Subgroup Mat) (hd : D ≠ 0) :
    ∃ d ∈ D.divisors,
      (clearedLayer G D).card ≤ D.divisors.card * (exactLayer G d).card := by
  have hn : D.divisors.Nonempty := ⟨D,Nat.mem_divisors.mpr ⟨dvd_refl _,hd⟩⟩
  obtain ⟨d,hd',hm⟩ := exists_max_image D.divisors (fun i => (exactLayer G i).card) hn
  refine ⟨d,hd',(cleared_le G D).trans ?_⟩
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum hm : (∑ i ∈ D.divisors, (exactLayer G i).card) ≤
      ∑ _ ∈ D.divisors, (exactLayer G d).card)

theorem Least.cleared_le (h : Least q) (hp : p ∈ q.den.primeFactors)
    (hd : D ≠ 0) :
    (clearedLayer (Γ q) D).card ≤ fiberCost * (4*p^(2*D.factorization p)) := by
  let A := clearedLayer (Γ q) D
  have ha : ∀ x ∈ A, x ∈ Γ q ∧ Box x := fun _ hx =>
    ⟨((mem_cleared hd).mp hx).1,((mem_cleared hd).mp hx).2.2⟩
  have he : ∀ x ∈ A, Place.e p x ≤ D.factorization p := by
    intro x hx
    exact (Nat.factorization_le_iff_dvd (exact_den x).1.ne' hd).mpr
      (((exact_den x).2 _).mp ((mem_cleared hd).mp hx).2.1) p
  refine le_trans ?_ (Nat.mul_le_mul_left _
    (Place.ball_bound (Nat.mem_primeFactors.mp hp).1 _ he))
  refine card_le_mul_card_image _ _ ?_
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact (h.fibers ha p hp x hx).1

end Route.Core
end
end

-- Source module SeedLower
section

/-!
# Exponential finite-place growth at one fixed base

Pigeonholing distinct words in real boxes is enough. The output
counts all exact denominator divisors of a fixed power.
-/

namespace Route.Core

open Claim.IV Claim.Greenberg Arch

variable {q : ℚ} {k : ℕ}

theorem Least.seed (h : Least q) (hk : 8 ≤ k) :
    2^(2*k) ≤ (clearedLayer (Γ q) (q.den^(16*k))).card := by
  let A := words q (8*k)
  have hb := zone_size A (n := k+5) (fun _ hx => h.word_height hx)
  have hc := cleared_cover (G := Γ q) (pow_ne_zero (8*k) q.den_ne_zero) A
    (fun _ hx => words_group hx)
  rw [←pow_add,show 8*k+8*k=16*k by omega] at hc
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^21*2^(2*(k+5)))
  refine le_trans ?_ (hc.trans (Nat.mul_le_mul_left _ hb))
  unfold A
  rw [words_card h.large_den,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Least.seed_layer (h : Least q) (hk : 8 ≤ k) :
    ∃ d ∈ (q.den^(16*k)).divisors,
      2^(2*k) ≤ (q.den^(16*k)).divisors.card * (exactLayer (Γ q) d).card := by
  obtain ⟨d,hd,he⟩ := extract_layer (Γ q) (pow_ne_zero (16*k) q.den_ne_zero)
  exact ⟨d,hd,(h.seed hk).trans he⟩

end Route.Core
end

-- Source module SpecDivisor
section

/-! Elementary, uniform divisor and logarithm bounds in integer powers. -/

namespace Route.Spec

open Finset

variable {A q : ℕ}

theorem exponent_cost (hA : 0 < A) (e : ℕ) :
    (e+1)^A ≤ A^A * 2^e := by
  have h : e + 1 ≤ A * (e/A+1) := by
    rw [mul_add,mul_one]
    have hd := Nat.mod_add_div e A
    have hr := Nat.mod_lt e hA
    omega
  calc
    _ ≤ (A*(2^(e/A)))^A := Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_left _
      (show e / A + 1 ≤ 2^(e/A) from Nat.lt_two_pow_self))) _
    _ = A^A * 2^(e/A*A) := by rw [mul_pow,pow_mul]
    _ ≤ A^A * 2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.div_mul_le_self _ _))

theorem prime_local_cost (hA : 0 < A) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e+1)^A ≤ (if p < 2^A then A^A else 1) * p^e := by
  split
  · exact (exponent_cost hA e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _))
  next h =>
    rw [one_mul]
    calc
      _ ≤ (2^e)^A := Nat.pow_le_pow_left (show e+1 ≤ 2^e from Nat.lt_two_pow_self) _
      _ = (2^A)^e := by rw [←pow_mul,←pow_mul,mul_comm e]
      _ ≤ _ := Nat.pow_le_pow_left (not_lt.mp h) e

def divisorConstant (A : ℕ) := (A^A)^(2^A)

theorem divisor_power (hA : 0 < A) (hq : q ≠ 0) :
    q.divisors.card ^ A ≤ divisorConstant A * q := by
  have hc : (q.primeFactors.filter fun p => p < 2^A).card ≤ 2^A := by
    conv_rhs => rw [←card_range (2^A)]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  calc
    _ = ∏ p ∈ q.primeFactors, (q.factorization p+1)^A := by
      rw [Nat.card_divisors hq,prod_pow]
    _ ≤ ∏ p ∈ q.primeFactors, (if p < 2^A then A^A else 1)*p^(q.factorization p) :=
      Finset.prod_le_prod fun p hp => prime_local_cost hA (Nat.prime_of_mem_primeFactors hp) _
    _ = (A^A)^((q.primeFactors.filter fun p => p < 2^A).card) * q := by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hq]
      congr 1
      rw [←prod_filter _ (fun _ => A^A), prod_const]
    _ ≤ divisorConstant A * q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hc)

theorem log_power (hA : 0 < A) (hq : q ≠ 0) :
    (Nat.log 2 q + 1) ^ A ≤ divisorConstant A * q := by
  have ha : A^A ≤ divisorConstant A :=
    Nat.le_self_pow (by positivity : 2^A ≠ 0) _
  exact (exponent_cost hA _).trans (Nat.mul_le_mul ha (Nat.pow_log_le_self _ hq))

theorem combined_power (hA : 0 < A) (hq : q ≠ 0) :
    (max q.divisors.card (Nat.log 2 q + 1)) ^ A ≤ divisorConstant A * q := by
  rcases le_total q.divisors.card (Nat.log 2 q + 1) with h | h
  · rw [max_eq_right h]
    exact log_power hA hq
  · rw [max_eq_left h]
    exact divisor_power hA hq

end Route.Spec
end

-- Source module GrowthPeak
section

/-!
# Near-maximal growth on a single ray of denominators

If every index admitted a multiple with an exponential improvement,
a finite iteration would violate the fixed exponential upper bound.
No convergence of a counting exponent is needed.
-/

namespace Route.Growth

open Claim.IV Claim.Greenberg Core Finset

variable {q : ℚ} {k T R : ℕ}

theorem peak (F : ℕ → ℕ) (T N : ℕ) (hN : 1 ≤ N)
    (hl : 1 ≤ F N) (hu : ∀ k ≥ N, F k ≤ 2^(T*k)) :
    ∃ k ≥ N, ∀ j : ℕ, 0 < j → F (j*k) ≤ (F k * 2^k)^j := by
  by_contra! hf
  have grow (i : ℕ) : ∃ k ≥ N, 2^(i*k) ≤ F k := by
    induction i with
    | zero => exact ⟨N,le_rfl,by simpa⟩
    | succ i ih =>
      obtain ⟨k,hk,hf'⟩ := ih
      obtain ⟨j,hj,hj'⟩ := hf k hk
      refine ⟨j*k,hk.trans (Nat.le_mul_of_pos_left k hj),?_⟩
      refine le_trans ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hf') j |>.trans hj'.le)
      rw [←pow_add,←pow_mul,show (i+1)*(j*k) = (i*k+k)*j by ring]
  obtain ⟨k,hk,h⟩ := grow (T+1)
  exact (not_lt_of_ge (h.trans (hu k hk))) (Nat.pow_lt_pow_right (by decide) (by
    rw [Nat.succ_mul];omega))

def common (q : ℚ) (k : ℕ) : ℕ := q.den^(16*k)

noncomputable def count (q : ℚ) (k : ℕ) : ℕ := (clearedLayer (Γ q) (common q k)).card

theorem common_ne (q : ℚ) (k : ℕ) : common q k ≠ 0 := pow_ne_zero _ q.den_ne_zero

theorem common_mul (q : ℚ) (j k : ℕ) : common q (j*k) = common q k ^ j := by
  rw [common,common,←pow_mul,show 16*(j*k)=16*k*j by ring]

theorem fixed_prime (h : Least q) : q.den.primeFactors.Nonempty :=
  Nat.nonempty_primeFactors.mpr h.bad.2.2.1

theorem count_upper (h : Least q) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ k : ℕ, 1 ≤ k → common q k ≤ 2^(T*k) ∧ count q k ≤ 2^(T*k) := by
  let L := 16*q.den
  let C := fiberCost*4
  refine ⟨C+2*L+1,by omega,?_⟩
  intro k hk
  have hb : common q k ≤ 2^(L*k) := by
    unfold common L
    rw [show 16*q.den*k=q.den*(16*k) by ring,pow_mul (2:ℕ) q.den]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have ht : L*k ≤ (C+2*L+1)*k := Nat.mul_le_mul_right _ (by omega)
  refine ⟨hb.trans (Nat.pow_le_pow_right (by decide) ht),?_⟩
  obtain ⟨p,hp⟩ := fixed_prime h
  have h1 : p^((common q k).factorization p) ≤ common q k :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (common_ne _ _)) (Nat.ordProj_dvd _ _)
  have hc : C ≤ 2^(C*k) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right C hk))
  refine (h.cleared_le hp (common_ne q k)).trans ?_
  rw [←mul_assoc,mul_comm 2,pow_mul]
  refine (Nat.mul_le_mul hc (Nat.pow_le_pow_left (h1.trans hb) _)).trans ?_
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by rw [add_mul,add_mul];nlinarith)

theorem count_peak (h : Least q) (hu : ∀ k : ℕ, 1 ≤ k → count q k ≤ 2^(T*k))
    (R N : ℕ) (hN : 8 ≤ N) :
    ∃ k ≥ N, ∀ j : ℕ, 0 < j → count q (j*k)^R ≤ (count q k ^ R * 2^k)^j := by
  refine peak (fun k => count q k ^ R) (T*R) N (by omega) ?_ ?_
  · have hs : 0 < count q N := (show 0 < 2^(2*N) by positivity).trans_le (h.seed hN)
    exact Nat.one_le_pow _ _ hs
  intro k hk
  rw [show T*R*k=T*k*R by ring,pow_mul]
  exact Nat.pow_le_pow_left (hu k (by omega)) R

theorem divisor_loss (hT : 1 ≤ T) (hR : 1 ≤ R) (C : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, common q k ≤ 2^(T*k) →
      (C * (common q k).divisors.card)^R ≤ 2^k := by
  let J := R*(2*T)
  let N := C^J * Spec.divisorConstant J
  refine ⟨N,?_⟩
  intro k hk hu
  have hJ : 0 < J := by unfold J; positivity
  have hτ := Spec.divisor_power hJ (common_ne q k)
  have hc : N ≤ 2^k := hk.trans Nat.lt_two_pow_self.le
  by_contra! hgt
  apply (Nat.pow_lt_pow_left hgt (by positivity : 2*T ≠ 0)).not_ge
  rw [←pow_mul,←pow_mul,mul_pow]
  calc
    _ ≤ C^J * (Spec.divisorConstant J * common q k) := Nat.mul_le_mul_left _ hτ
    _ = N * common q k := (mul_assoc _ _ _).symm
    _ ≤ 2^k * 2^(T*k) := Nat.mul_le_mul hc hu
    _ ≤ _ := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by nlinarith)

end Route.Growth
end

-- Source module RealTurn
section

/-!
# A finite set of integral connecting matrices

One of I, U, L, UL makes the height of a product at least a fifth
of the product of the two heights. The choice may depend on the pair.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic LU.Arithmetic.Greenberg.Denominator
open Arch Matrix.SpecialLinearGroup

variable {q : ℚ} {x y : Mat} {s M : ℚ}

def links (q : ℚ) : Finset Mat := {1,U 1,L (q.num:ℚ),U 1*L (q.num:ℚ)}

theorem L_member (q : ℚ) : L (q.num:ℚ) ∈ Γ q := by
  have h := lower_mem q (q.den:ℤ)
  rw [Int.cast_natCast,mul_comm,Rat.mul_den_eq_num] at h
  exact h

theorem L_clears (s : ℤ) : Clears 1 (L (s:ℚ)) := by
  rw [clear_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [L]

theorem U_clears (s : ℤ) : Clears 1 (U (s:ℚ)) := by
  rw [clear_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U]

theorem link_integral (hx : x ∈ links q) : x ∈ Γ q ∧ Clears 1 x := by
  have hu : U 1 ∈ Γ q := Propagation.upper_one q
  have hc : Clears 1 (U (1:ℚ)) := by simpa using U_clears 1
  simp only [links,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨(Γ q).one_mem,clears_self exact_one⟩
  · exact ⟨hu,hc⟩
  · exact ⟨L_member q,L_clears _⟩
  · exact ⟨(Γ q).mul_mem hu (L_member q),integral_mul hc (L_clears _)⟩

theorem lower_factor (hs : 1 ≤ |s|) (x : ℚ) : |x| ≤ |s*x| := by
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) hs

theorem link_scalar (hs : 1 ≤ |s|) (hM : 0 < M)
    {a b c d : ℚ}
    (h₀ : |a*c+b*d| < M) (h₁ : |a*c+(a+b)*d| < M)
    (h₂ : |(a+b*s)*c+b*d| < M) (h₃ : |(a*(1+s)+b*s)*c+(a+b)*d| < M) :
    |a*c| < 5*M ∧ |a*d| < 5*M ∧ |b*c| < 5*M ∧ |b*d| < 5*M := by
  rw [abs_lt] at h₀ h₁ h₂ h₃
  have h₄ : |a*c| < 4*M := by
    refine (lower_factor hs _).trans_lt ?_
    rw [abs_lt]
    constructor <;> linarith only [h₀,h₁,h₂,h₃]
  refine ⟨by linarith,?_,?_,?_⟩
  · rw [abs_lt]
    constructor <;> linarith only [h₀,h₁,hM]
  · refine (lower_factor hs _).trans_lt ?_
    rw [abs_lt]
    constructor <;> linarith only [h₀,h₂,hM]
  · rw [abs_lt] at h₄ ⊢
    constructor <;> linarith only [h₀,h₄]

theorem link_entries (hs : 1 ≤ |(q.num:ℚ)|) (hM : 0 < M)
    (h : ∀ w ∈ links q, height (x*w*y) < M)
    (i j u v : Idx) : |x.val i u*y.val v j| < 5*M := by
  have h₀ := (entry_le _ i j).trans_lt (h 1 (by simp [links]))
  have h₁ := (entry_le _ i j).trans_lt (h (U 1) (by simp [links]))
  have h₂ := (entry_le _ i j).trans_lt (h (L (q.num:ℚ)) (by simp [links]))
  have h₃ := (entry_le _ i j).trans_lt (h (U 1*L (q.num:ℚ)) (by simp [links]))
  rw [mul_one,coe_mul,Matrix.mul_apply,Fin.sum_univ_two] at h₀
  rw [coe_mul,coe_mul] at h₁ h₂
  rw [coe_mul,coe_mul,coe_mul] at h₃
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂ h₃
  simp [U,L] at h₁ h₂ h₃
  obtain ⟨h₄,h₅,h₆,h₇⟩ := link_scalar hs hM h₀ h₁ h₂ h₃
  fin_cases u <;> fin_cases v
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇

theorem link_exists (hq : q ≠ 0) (x y : Mat) :
    ∃ w ∈ links q, height x * height y ≤ 5*height (x*w*y) := by
  by_contra! h
  have hs : 1 ≤ |(q.num:ℚ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |q.num| from abs_pos.mpr (Rat.num_ne_zero.mpr hq))
  let M := height x * height y / 5
  have hp : 0 < M := div_pos (mul_pos (height_pos _) (height_pos _)) (by norm_num)
  have h₀ : ∀ w ∈ links q, height (x*w*y) < M := fun w hw => by
    unfold M
    linarith only [h w hw]
  have hb := link_entries hs hp h₀ (row x) (col y) (col x) (row y)
  rw [abs_mul,pivot,pivot] at hb
  unfold M at hb
  linarith

end Route.Core
end
end

-- Source module PlaceGrowth
section

/-!
# Counting possible common multipliers

The input for integral growth can be any finite set covering the
indicated height ball. The multiplier denominator need only divide D.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Finset Arch

variable {p n D C : ℕ} {S : Finset ℕ} {x : SL ℚ} {G : Subgroup (SL ℚ)}
  {A B : Finset (SL ℚ)} {L : ℚ} {s : ℤ}

theorem Representatives.matrix (hr : Representatives S G C) (hd : D ≠ 0)
    (hS : D.primeFactors ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p) (hx : Clears D x) :
    ∃ z ∈ G, Clears D z ∧ height z ≤ (D:ℚ)^C ∧ tuple S z = tuple S x := by
  have hv := ((exact_den x).2 D).mp hx
  have hs := (Nat.primeFactors_mono hv hd).trans hS
  have hw : weight S (fun _ => x) = denominator x := prod_primes (exact_den x).1.ne' hs
  obtain ⟨z,hz,hz',hb,ht⟩ := hr (fun _ => x)
  rw [hw] at hz' hb
  refine ⟨z,hz,((exact_den _).2 _).mpr ((((exact_den _).2 _).mp hz').trans hv),?_,?_⟩
  · exact hb.trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hv)) _)
  funext p
  exact (vertex_eq (hp p p.property)).mpr (ht p p.property)

theorem clears_card_of_reps (hr : Representatives S G C) (hd : D ≠ 0)
    (hS : D.primeFactors ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ x ∈ A, x ∈ G ∧ Clears D x ∧ height x ≤ L)
    (hb : ∀ x ∈ G, Clears 1 x → height x ≤ 2*(D:ℚ)^C*L → x ∈ B) :
    A.card ≤ 4^S.card * D^2 * B.card := by
  let F := fun i => A.filter fun x => tuple S x = i
  have hF (i) (hi : i ∈ A.image (tuple S)) : (F i).card ≤ B.card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,hz',hc,he⟩ := hr.matrix hd hS hp (ha x hx).2.1
    apply card_le_card_of_injOn (fun y => z⁻¹*y)
    · intro y hy
      obtain ⟨hy,ht⟩ := mem_filter.mp hy
      obtain ⟨hg,hclear,hheight⟩ := ha y hy
      apply hb _ (G.mul_mem (G.inv_mem hz) hg)
      · exact (tuple_eq hd hS hp hz' hclear).mp (he.trans ht.symm)
      refine (height_mul _ _).trans ?_
      rw [height_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hheight
        (height_nonneg y) (by positivity)
    exact fun _ _ _ _ h => mul_left_cancel h
  have hsub : A ⊆ (A.image (tuple S)).biUnion F := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hF).trans ?_)
  exact Nat.mul_le_mul_right _ (tuple_ball hd hS hp A fun x hx => (ha x hx).2.1)

theorem clears_card (h : Steps S s G) :
    ∃ C : ℕ, ∀ (D : ℕ), D ≠ 0 → D.primeFactors ⊆ S →
      ∀ (L : ℚ) (A B : Finset (SL ℚ)),
        (∀ x ∈ A, x ∈ G ∧ Clears D x ∧ height x ≤ L) →
        (∀ x ∈ G, Clears 1 x → height x ≤ 2*(D:ℚ)^C*L → x ∈ B) →
        A.card ≤ 4^S.card * D^2 * B.card := by
  obtain ⟨C,hr⟩ := representatives h
  exact ⟨C,fun _ hd hS _ _ _ ha hb => clears_card_of_reps hr hd hS h.prime ha hb⟩

end Route.Place
end
end

-- Source module GrowthLetters
section

/-!
# A uniform alphabet extracted from any large primitive layer

The number of available left multipliers and their heights are fixed
before the layer is selected. The local coding is simultaneous.
-/

noncomputable section
namespace Route.Growth

open Claim.IV Claim.Greenberg LU.Arithmetic LU.Arithmetic.Greenberg.Denominator
open Core Arch Finset

variable {q : ℚ} {D : ℕ}

theorem steps (q : ℚ) : Place.Steps q.den.primeFactors q.num (Γ q) := by
  apply Place.steps_of_divisors (Nat.pos_of_ne_zero q.den_ne_zero) q.reduced.symm
    (Propagation.upper_one q) _ Subset.rfl
  rw [Rat.num_div_den]
  have h := lower_mem q (1:ℤ)
  rw [Int.cast_one,one_mul] at h
  exact h

def cost (q : ℚ) : ℕ :=
  (Place.base q.den.primeFactors)^4 *
    (q.den.primeFactors.card * (fiberCost+fiberCost)+1) + 1

def heightCost (q : ℚ) : ℕ :=
  let r := range (Place.base q.den.primeFactors)
  (r ×ˢ r).sup (fun z => stage (Place.turn q.num z.1 z.2)) + 3

theorem turn_bound {i j : ℕ}
    (hi : i < Place.base q.den.primeFactors)
    (hj : j < Place.base q.den.primeFactors) {x : Mat} (hx : Return.Box x) :
    height (Place.turn q.num i j * x) ≤ 2^heightCost q := by
  let r := range (Place.base q.den.primeFactors)
  let f := fun z : ℕ × ℕ => stage (Place.turn q.num z.1 z.2)
  have hz : (i,j) ∈ r ×ˢ r := mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩
  have hf : f (i,j) ≤ (r ×ˢ r).sup f := Finset.le_sup (f:=f) hz
  have ht := (stage_height (Place.turn q.num i j)).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hf)
  refine (height_mul _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num))
    (box_iff.mp hx) (height_nonneg _) (by positivity)).trans_eq ?_
  change _ = 2^((r ×ˢ r).sup f + 3)
  rw [pow_add]
  ring

theorem large_primes (h : Least q)
    (hb : fiberCost * 2 < (exactLayer (Γ q) D).card) :
    D.primeFactors = q.den.primeFactors ∧ 1 < D := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hb)
  have he := (mem_exact.mp hx).2.1
  have hsub : q.den.primeFactors ⊆ D.primeFactors := by
    intro p hp
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,?_,he.1.ne'⟩
    by_contra hn
    have hl := h.layer_le hp D
    have hz : 2*p^(2*D.factorization p) = 2 := by
      rw [Nat.factorization_eq_zero_of_not_dvd hn,mul_zero,pow_zero,mul_one]
    exact hb.not_ge (hl.trans_eq (congrArg (fiberCost * ·) hz))
  exact ⟨Subset.antisymm (support_mono (mem_exact.mp hx).1 he) hsub,
    Nat.nonempty_primeFactors.mp ((fixed_prime h).mono hsub)⟩

theorem large_letters (h : Least q)
    (hb : fiberCost * 2 < (exactLayer (Γ q) D).card) :
    1 < D ∧ ∃ A : Finset Mat, Place.Code D A ∧
      (∀ x ∈ A, x ∈ Γ q ∧ height x ≤ 2^heightCost q) ∧
      (exactLayer (Γ q) D).card ≤ cost q * A.card := by
  obtain ⟨he,hd⟩ := large_primes h hb
  let U := exactLayer (Γ q) D
  have ha : U.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt hb)
  have hm : Place.Multiplicity D.primeFactors fiberCost U := by
    rw [he]
    exact h.fibers fun _ hx => ⟨(mem_exact.mp hx).1,(mem_exact.mp hx).2.2⟩
  obtain ⟨i,hi,j,hj,B,hB,hc,hA⟩ := Place.choose_code (s:=q.num) ha
    (fun _ hx => (mem_exact.mp hx).2.1) (by rw [he];exact (steps q).unit) hm
  rw [he] at hi hj hc
  refine ⟨hd,_,hA,fun x hx => ⟨?_,?_⟩,?_⟩
  · exact Place.turned_mem (Propagation.upper_one q) (L_member q)
      (fun _ hy => (mem_exact.mp (hB hy)).1) hx
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact turn_bound hi hj (mem_exact.mp (hB hy)).2.2
  · refine hc.trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end Route.Growth
end
end

-- Source module GrowthAlphabet
section

/-!
# A base adapted simultaneously to the alphabet and the quotient bound
-/

noncomputable section
namespace Route.Growth

open Claim.IV Claim.Greenberg Core Arch Finset

variable {q : ℚ} {T k D R : ℕ} {A : Finset Mat}

structure Base (q : ℚ) (T k D R : ℕ) (A : Finset Mat) : Prop where
  index : 8 ≤ k
  nontrivial : 1 < D
  divides : D ∣ common q k
  size : 2^k ≤ A.card
  ceiling : D ≤ 2^(T*k)
  code : Place.Code D A
  member : ∀ x ∈ A, x ∈ Γ q ∧ height x ≤ 2^heightCost q
  bound : ∀ j : ℕ, 0 < j → count q (j*k)^R ≤ (A.card^R * 2^(2*k))^j

theorem exponential_subquotient {c y z : ℕ}
    (hl : 2^(2*k) ≤ z) (hh : z ≤ c*y) (hc : c ≤ 2^k) : 2^k ≤ y := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^k)
  rw [←pow_add,←two_mul]
  exact hl.trans (hh.trans (Nat.mul_le_mul_right _ hc))

theorem extract_base (h : Least q) (hT : 1 ≤ T)
    (ht : ∀ k : ℕ, 1 ≤ k → common q k ≤ 2^(T*k) ∧ count q k ≤ 2^(T*k))
    (hR : 1 ≤ R) (M : ℕ) :
    ∃ k ≥ M, ∃ (D : ℕ) (A : Finset Mat), Base q T k D R A := by
  let C := cost q
  obtain ⟨N,hN⟩ := divisor_loss (q:=q) hT hR C
  obtain ⟨k,hk,hj⟩ := count_peak h (fun k hk => (ht k hk).2) R
    (8+M+N+fiberCost*2) (by omega)
  have hk₈ : 8 ≤ k := by omega
  have hP := (ht k (by omega)).1
  let τ := (common q k).divisors.card
  have ht' : (C*τ)^R ≤ 2^k := hN k (by omega) hP
  have hct : C * τ ≤ 2^k := (Nat.le_self_pow (by omega : R ≠ 0) _).trans ht'
  have hτ : τ ≤ 2^k :=
    (Nat.le_mul_of_pos_left _ (show 0 < C by unfold C cost;omega)).trans hct
  have hs : 2^(2*k) ≤ count q k := h.seed hk₈
  obtain ⟨D,hD,hL⟩ := extract_layer (Γ q) (common_ne q k)
  have hl := exponential_subquotient hs hL hτ
  have hlt : fiberCost*2 < (exactLayer (Γ q) D).card :=
    (show fiberCost*2 < 2^k from lt_of_le_of_lt (by omega) Nat.lt_two_pow_self).trans_le hl
  obtain ⟨hd,A,hA,ha,hc⟩ := large_letters h hlt
  have hr : count q k ≤ (C*τ)*A.card := by
    rw [mul_comm C,mul_assoc]
    exact hL.trans (Nat.mul_le_mul_left _ hc)
  have hv := Nat.dvd_of_mem_divisors hD
  refine ⟨k,by omega,D,A,hk₈,hd,hv,exponential_subquotient hs hr hct,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (common_ne q k)) hv).trans hP,hA,ha,?_⟩
  intro j hpos
  refine (hj j hpos).trans (Nat.pow_le_pow_left ?_ _)
  have hr' := Nat.pow_le_pow_left hr R
  rw [mul_pow] at hr'
  refine (Nat.mul_le_mul_right _ (hr'.trans (Nat.mul_le_mul_right _ ht'))).trans_eq ?_
  rw [two_mul,pow_add,mul_comm (2^k),mul_assoc]

theorem Base.prime_factors (h : Base q T k D R A) :
    D.primeFactors ⊆ q.den.primeFactors := by
  have hp := Nat.primeFactors_mono h.divides (common_ne q k)
  have := h.index
  rwa [common,Nat.primeFactors_pow _ (by omega : 16*k ≠ 0)] at hp

theorem Base.alphabet (h : Base q T k D R A) :
    ∃ p d : ℕ, Place.Alphabet p d A := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.nontrivial.ne'
  exact ⟨p,_,h.code.localCode p hp hd⟩

end Route.Growth
end
end
