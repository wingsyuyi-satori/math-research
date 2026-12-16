import SignedNL.Metrics
import Mathlib.Data.ZMod.Basic

/-! Prime support, orders at 2 and 3, and logarithmic summation. -/
namespace SignedNL
open Real
noncomputable section

theorem not_two_three {x : ℤ} {n p : ℕ} (hc : Nat.Coprime n 6) (hp : p=2 ∨ p=3)
    (hn : 5 ≤ n) : ¬p ∣ N x n := by
  have h2 : ¬ 2 ∣ n := fun h => (by decide : ¬(2:ℕ) ∣ 1)
    (hc.gcd_eq_one ▸ Nat.dvd_gcd h (by decide : 2 ∣ 6))
  have h3 : ¬ 3 ∣ n := fun h => (by decide : ¬(3:ℕ) ∣ 1)
    (hc.gcd_eq_one ▸ Nat.dvd_gcd h (by decide : 3 ∣ 6))
  have hodd : Odd n := ⟨n/2,by omega⟩
  intro hd
  have hdi : (p:ℤ) ∣ repunit x n := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hd
  have he : (repunit x n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdi
  have e := congrArg (Int.castRingHom (ZMod p)) (repunit_mul x n)
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_one,
    he, zero_mul] at e
  have e1 : (x:ZMod p)^n = 1 := sub_eq_zero.mp e.symm
  have hne : (x:ZMod p) ≠ 1 := by
    intro eq
    unfold repunit at he
    rw [Int.cast_sum] at he
    simp [eq] at he
    have hg := (ZMod.natCast_eq_zero_iff n p).mp he
    rcases hp with rfl|rfl
    · exact h2 hg
    · exact h3 hg
  have hz : (x:ZMod p) ≠ 0 := by
    intro ht
    rw [ht,zero_pow (by omega : n ≠ 0)] at e1
    rcases hp with rfl|rfl <;> exact zero_ne_one e1
  rcases hp with rfl|rfl
  · exact (by decide : ∀ t : ZMod 2, t ≠ 1 → t ≠ 0 → False) _ hne hz
  · have minus := (by decide : ∀ t : ZMod 3, t ≠ 1 → t ≠ 0 → t= -1) _ hne hz
    rw [minus, hodd.neg_one_pow] at e1
    exact (by decide : (-1:ZMod 3) ≠ 1) e1

theorem ord_small {x : ℤ} {n p : ℕ} (hc : Nat.Coprime n 6) (hp : p=2 ∨ p=3)
    (hn : 5 ≤ n) : (N x n).factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (not_two_three hc hp hn)

theorem ord_B {x : ℤ} {n : ℕ} (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) (p : ℕ) :
    (B x n).factorization p = (N x n).factorization p + (D x).factorization p := by
  rw [B_factor,Nat.factorization_mul (N_pos hx hn).ne' (D_pos hx).ne',Finsupp.add_apply]

theorem disjoint_orders {x : ℤ} {n p : ℕ} (hp : p.Prime) (hn : 5 ≤ n)
    (hu : x.natAbs.factorization p ≠ 0) : (B x n).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  have hd : p ∣ x.natAbs := by
    by_contra h
    exact hu (Nat.factorization_eq_zero_of_not_dvd h)
  have hd' : (p:ℤ) ∣ x := by rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]; exact hd
  intro hb
  have hb' : (p:ℤ) ∣ x^n-1 := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hb
  have hpow := dvd_pow hd' (by omega : n ≠ 0)
  have hd1 : (p:ℤ) ∣ 1 := by simpa using dvd_sub hpow hb'
  have hd1' : p ∣ 1 := by exact_mod_cast hd1
  exact hp.not_dvd_one hd1'

def support (x : ℤ) (n : ℕ) : Finset ℕ :=
  insert 2 (insert 3 ((N x n).primeFactors ∪ (D x).primeFactors ∪ x.natAbs.primeFactors))

theorem support_prime {p : ℕ} {x : ℤ} {n : ℕ} (h : p ∈ support x n) : p.Prime := by
  simp only [support, Finset.mem_insert,Finset.mem_union] at h
  rcases h with rfl|rfl|((h|h)|h)
  · decide
  · decide
  all_goals exact (Nat.mem_primeFactors.mp h).1

theorem order_log {x : ℤ} {n m : ℕ} (hm : 0 < m)
    (sub : m.primeFactors ⊆ support x n) :
    ∑ p ∈ support x n, (m.factorization p:ℝ)*log p = log m := by
  have pr : (∏ p ∈ support x n, p^m.factorization p) = m := by
    refine (Finset.prod_subset (f := fun p => p ^ m.factorization p) sub ?_).symm.trans
      (Nat.prod_primeFactors_pow_factorization hm.ne').symm
    intro p hp h
    have hd : ¬p ∣ m := fun hd => h (Nat.mem_primeFactors.mpr ⟨support_prime hp,hd,hm.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]
  have le := congrArg (fun v : ℕ => log (v:ℝ)) pr
  push_cast at le
  rw [log_prod] at le
  · simpa only [log_pow] using le
  · intro p hp
    have := (support_prime hp).pos
    positivity

end
end SignedNL
