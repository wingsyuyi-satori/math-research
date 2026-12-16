import SignedNL.Residue
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The precise signed statement, classical reduction, and elementary
consequences of the height bounds. -/
namespace SignedNL

def repunit (x : ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, x^i
def N (x : ℤ) (n : ℕ) : ℕ := (repunit x n).natAbs
def Full (k a : ℕ) : Prop := ∀ p : ℕ, a.factorization p ≠ 0 → k ≤ a.factorization p

def Known (x y : ℤ) (n q : ℕ) : Prop :=
  (x = 3 ∧ (y = 11 ∨ y = -11) ∧ n = 5 ∧ q = 2) ∨
  (x = 7 ∧ (y = 20 ∨ y = -20) ∧ n = 4 ∧ q = 2) ∨
  (x = 18 ∧ y = 7 ∧ n = 3 ∧ q = 3) ∨
  (x = -19 ∧ y = 7 ∧ n = 3 ∧ q = 3)

/-- Precisely the portion of Bennett--Levin, Proposition 1, used here. -/
def BennettLevin : Prop :=
  ∀ (x y : ℤ) (n q : ℕ), 1 < x.natAbs → 1 < y.natAbs → 2 < n → 2 ≤ q →
    repunit x n = y^q → ¬ Known x y n q →
    3 ≤ q ∧ Odd q ∧ 5 ≤ n ∧ Nat.Coprime n 6 ∧ 10000 ≤ x.natAbs

/-- A discrete corollary of Theorem 1.2. It is NOT the spectral hypothesis. -/
structure SizeBounds : Prop where
  long : ∀ (x : ℤ) (n : ℕ), 10000 ≤ x.natAbs → 7 ≤ n → Nat.Coprime n 6 →
    ¬ Full 3 (N x n)
  five : ∀ (x : ℤ), 10000 ≤ x.natAbs → Full 5 (N x 5) → x.natAbs < 2^140
  seven : ∀ (x : ℤ), 10000 ≤ x.natAbs → Full 7 (N x 5) → x.natAbs < 2^21

def Classification : Prop := ∀ (x y : ℤ) (n q : ℕ),
  1 < x.natAbs → 1 < y.natAbs → 2 < n → 2 ≤ q →
  (repunit x n = y^q ↔ Known x y n q)

theorem repunit_five (x : ℤ) : repunit x 5 = phi5 x := by
  simp [repunit,Finset.sum_range_succ,phi5]
  ring

theorem repunit_mul (x : ℤ) (n : ℕ) : repunit x n * (x-1) = x^n-1 :=
  geom_sum_mul x n

theorem known_solves {x y : ℤ} {n q : ℕ} (h : Known x y n q) :
    repunit x n = y^q := by
  rcases h with ⟨rfl,h|h,rfl,rfl⟩|⟨rfl,h|h,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    first | (subst h; decide +kernel) | decide +kernel

theorem full_of_power {x y : ℤ} {n q k : ℕ} (e : repunit x n = y^q) (hk : k ≤ q) :
    Full k (N x n) := by
  intro p
  rw [N,e,Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  intro h
  exact hk.trans (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h)))

end SignedNL
