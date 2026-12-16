module

public import PaperIIPeriod

@[expose] public section

/-!
# Conditional completion after an arbitrary actual prefix

The only parameter passed by the prefix is a determinant condition.
There are no restrictions on the size or signs of the chosen exponents.
-/
namespace PaperII.Columns
open Finset Paths
open scoped Classical
noncomputable section

variable {P N n m e h t M : ℕ} {x y : ℤ} {g : Block}

def Budget (t M n : ℕ) (g : Block) : Prop :=
  ∀ p ∈ t.primeFactors, ∃ h, Exact p h g.det ∧
    h+t.factorization p*n = 2*(t.factorization p*M)

theorem start_budget (t M : ℕ) : Budget t M (2*M) idBlock := by
  intro p hp
  exact ⟨0,(initial (Nat.prime_iff_prime_int.mp (prime_data hp).1)).height,by ring⟩

theorem Budget.push (hg : Budget t M (n+1) g) (x : ℤ) : Budget t M n (g.push t x) := by
  intro p hp
  obtain ⟨h,hh,hm⟩ := hg p hp
  obtain ⟨hp,_,ht⟩ := prime_data hp
  refine ⟨h+t.factorization p,push_exact (Nat.prime_iff_prime_int.mp hp) ht hh _,?_⟩
  rw [Nat.mul_succ] at hm
  omega

theorem prob_one (t : ℤ) (n : ℕ) (g : Block) : prob 1 1 t n g = 1 := by
  induction n generalizing g with
  | zero => simp [prob,Divides]
  | succ n ih => simp [prob,ih]

theorem period_prod (hM : 2 ≤ M) (hg : Budget t M (n+1) g)
    (hxy : x ≡ y [ZMOD (t:ℤ)^2]) (s : Finset ℕ) (hs : s ⊆ t.primeFactors) :
    let D := ∏ p ∈ s, p^(t.factorization p*M)
    prob D D t n (g.push t x) = prob D D t n (g.push t y) := by
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp [prob_one]
  | @insert p s hp ih =>
    have hs' : s ⊆ t.primeFactors := (subset_insert _ _).trans hs
    have hin := hs (mem_insert_self _ _)
    obtain ⟨hpr,he,ht⟩ := prime_data hin
    have hq (q) (hq : q ∈ s) := (prime_data (hs' hq)).1
    let E := ∏ q ∈ s, q^(t.factorization q*M)
    have hE : 0 < E := prod_pos fun q h => pow_pos (hq q h).pos _
    have hc : (p^(t.factorization p*M)).Coprime E :=
      Nat.coprime_prod_right_iff.mpr fun q h =>
        Nat.coprime_pow_primes _ _ hpr (hq q h) (ne_of_mem_of_not_mem h hp).symm
    have hd : 0 < p^(t.factorization p*M) := pow_pos hpr.pos _
    have hdiv : (p:ℤ)^(t.factorization p+1) ∣ (t:ℤ)^2 := by
      apply dvd_trans _ (pow_dvd_pow_of_dvd ht.1 2)
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
    obtain ⟨h,hh,hm⟩ := hg p hin
    have hn : t.factorization p < t.factorization p*M := by nlinarith
    rw [prod_insert hp,prob_crt hd hE hc,prob_crt hd hE hc,
      local_period hpr hn ht hh hm (hxy.of_dvd hdiv),ih hs']

theorem completion_period (ht : 0 < t) (hM : 2 ≤ M) (hg : Budget t M (n+1) g)
    (hxy : x ≡ y [ZMOD (t:ℤ)^2]) :
    prob (t^M) (t^M) t n (g.push t x) = prob (t^M) (t^M) t n (g.push t y) := by
  have h := period_prod hM hg hxy t.primeFactors (Subset.refl _)
  dsimp only at h
  simp_rw [pow_mul] at h
  rw [Finset.prod_pow,← Nat.prod_primeFactors_pow_factorization ht.ne'] at h
  exact h

theorem prob_nonneg (D N : ℕ) (t : ℤ) (n : ℕ) (g : Block) : 0 ≤ prob N D t n g := by
  induction n generalizing g with
  | zero => rw [prob]; split <;> norm_num
  | succ n ih =>
    rw [prob]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => ih _)

end
end PaperII.Columns
