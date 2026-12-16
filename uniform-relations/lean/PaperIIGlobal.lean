module

public import PaperIICRT
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-! The scaled return probability and its exact product formula. -/

namespace PaperII.Columns
open Finset Paths
open scoped Classical
noncomputable section

variable {P D M e t : ℕ} {f b : ℝ}

def scaled (D : ℕ) (t : ℤ) (n : ℕ) : ℝ := (D:ℝ) * prob D D t n idBlock

def Dval (t M : ℕ) : ℝ := scaled (t^M) t (2*M)

def localW (P e M : ℕ) : ℝ := W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ (2*M) 0

theorem scaled_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (t : ℤ) (n : ℕ) : scaled (a*b) t n = scaled a t n * scaled b t n := by
  rw [scaled,scaled,scaled,prob_crt ha hb hc,Nat.cast_mul]
  ring

theorem scaled_one (t : ℤ) (n : ℕ) : scaled 1 t n = 1 := by
  have he (G : Block) : prob 1 1 t n G = 1 := by
    induction n generalizing G with
    | zero => simp [prob,Divides]
    | succ n ih => simp [prob,ih]
  simp [scaled,he]

theorem prime_data (h : P ∈ t.primeFactors) :
    P.Prime ∧ 0 < t.factorization P ∧ Exact P (t.factorization P) t := by
  obtain ⟨hp,hd,ht⟩ := Nat.mem_primeFactors.mp h
  have hs := Nat.pow_succ_factorization_not_dvd ht hp
  have he : 0 < t.factorization P := Nat.pos_of_ne_zero (fun h' => hs (by simpa [h'] using hd))
  have hu : P ^ t.factorization P ∣ t := by
    calc P ^ t.factorization P ∣ ∏ p ∈ t.primeFactors, p ^ t.factorization p := dvd_prod_of_mem _ h
         _ = t := (Nat.prod_primeFactors_pow_factorization ht).symm
  refine ⟨hp,he,?_,?_⟩
  · exact_mod_cast hu
  exact_mod_cast hs

theorem scaled_prod (hM : 2 ≤ M) (s : Finset ℕ) (hs : s ⊆ t.primeFactors) :
    scaled (∏ p ∈ s, p^(t.factorization p*M)) t (2*M) =
      ∏ p ∈ s, localW p (t.factorization p) M := by
  induction s using Finset.induction_on with
  | empty => simp [scaled_one]
  | @insert p s hp ih =>
    have hs' : s ⊆ t.primeFactors := (subset_insert _ _).trans hs
    obtain ⟨hpr,he,ht⟩ := prime_data (hs (mem_insert_self _ _))
    have hq (q) (hq : q ∈ s) := (prime_data (hs' hq)).1
    rw [prod_insert hp,prod_insert hp,scaled_mul,ih hs']
    · congr 1
      rw [scaled,Nat.cast_pow]
      exact local_identity hpr he ht hM
    · exact pow_pos hpr.pos _
    · exact prod_pos fun q h => pow_pos (hq q h).pos _
    exact Nat.coprime_prod_right_iff.mpr fun q h =>
      Nat.coprime_pow_primes _ _ hpr (hq q h) (ne_of_mem_of_not_mem h hp).symm

theorem product_formula (ht : 0 < t) (hM : 2 ≤ M) :
    Dval t M = ∏ p ∈ t.primeFactors, localW p (t.factorization p) M := by
  have h := scaled_prod (t := t) hM t.primeFactors (Subset.refl _)
  simp_rw [pow_mul] at h
  rw [Finset.prod_pow,← Nat.prod_primeFactors_pow_factorization ht.ne'] at h
  exact h

theorem W_nonneg (hf : 0 ≤ f) (hb : 0 ≤ b) (n h : ℕ) :
    0 ≤ W e f b n h := sum_nonneg fun _ _ => actual_nonneg hf hb _ _

theorem take_step (hf : 0 ≤ f) (hb : 0 ≤ b) (n h : ℕ) (i : Fin (e+1)) :
    step f h i * W e f b n (h+e-2*i.val) ≤ W e f b (n+1) h := by
  rw [recurrence]
  apply le_add_of_le_of_nonneg
  · exact single_le_sum (fun j _ => mul_nonneg (step_nonneg hf h j) (W_nonneg (e := e) hf hb n (h+e-2*j.val)))
      (mem_univ i)
  split_ifs <;> first | exact le_rfl | exact mul_nonneg hb (W_nonneg hf hb _ _)

theorem W_at_least_one (hf : 0 ≤ f) (hb : 0 ≤ b) (e M : ℕ) :
    1 ≤ W e f b (2*M) 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ]
    have h1 := take_step hf hb (2*M+1) 0 (⟨0,by omega⟩ : Fin (e+1))
    have h2 := take_step hf hb (2*M) e (⟨e,by omega⟩ : Fin (e+1))
    simp [step,show e+e-2*e = 0 by omega] at h1 h2
    exact ih.trans (h2.trans h1)

theorem exact_gain (ht : 0 < t) (hM : 2 ≤ M) :
    Dval t M = (∏ p ∈ t.primeFactors, localW p (t.factorization p) M) ∧ 1 ≤ Dval t M := by
  refine ⟨product_formula ht hM,?_⟩
  rw [product_formula ht hM]
  conv_lhs => rw [← Finset.prod_const_one (s := t.primeFactors)]
  apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
  intro p hp
  obtain ⟨hpr,he,_⟩ := prime_data hp
  have r := prime_rate _ _ he hpr.two_le
  exact W_at_least_one r.fpos.le r.bpos.le _ _

end
end PaperII.Columns
