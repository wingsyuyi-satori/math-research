import Shuffle.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace Shuffle

private theorem parity_table {a b c : ℕ} (h : a^2+b^2=c^2) (co : a.Coprime b) :
    (2 ∣ a ∨ 2 ∣ b) ∧ (2 ∣ a → 4 ∣ a) ∧ (2 ∣ b → 4 ∣ b) ∧ ¬2 ∣ c ∧
    (3 ∣ a ∨ 3 ∣ b) ∧ ¬3 ∣ c := by
  have small : ∀ x y z : Fin 8,
      (x.val^2 + y.val^2)%8=z.val^2%8 →
      ¬(2 ∣ x.val ∧ 2 ∣ y.val) →
      (2 ∣ x.val ∨ 2 ∣ y.val) ∧ (2 ∣ x.val → 4 ∣ x.val) ∧
      (2 ∣ y.val → 4 ∣ y.val) ∧ ¬2 ∣ z.val := by decide +kernel
  have oth : ∀ x y z : Fin 3,
      (x.val^2+y.val^2)%3=z.val^2%3 → ¬(3 ∣ x.val ∧ 3 ∣ y.val) →
      (3 ∣ x.val ∨ 3 ∣ y.val) ∧ ¬3 ∣ z.val := by decide +kernel
  have aux : ∀ q : ℕ, ((a%q)^2+(b%q)^2)%q=(c%q)^2%q := by
    intro q
    have hh := congrArg (fun t => t % q) h
    rw [Nat.add_mod,Nat.pow_mod a,Nat.pow_mod b,Nat.pow_mod c] at hh
    rw [Nat.add_mod]
    exact hh
  have h2 := small ⟨_,Nat.mod_lt a (by decide : 0<8)⟩ ⟨_,Nat.mod_lt b (by decide : 0<8)⟩
    ⟨_,Nat.mod_lt c (by decide : 0<8)⟩ (aux 8)
  have h3 := oth ⟨_,Nat.mod_lt a (by decide : 0<3)⟩ ⟨_,Nat.mod_lt b (by decide : 0<3)⟩
    ⟨_,Nat.mod_lt c (by decide : 0<3)⟩ (aux 3)
  dsimp only at h2 h3
  have h2' : ¬(2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨x,y⟩
    exact (by decide : 2 ≠ 1) (Nat.eq_one_of_dvd_coprimes co x y)
  have h3' : ¬(3 ∣ a ∧ 3 ∣ b) := by
    rintro ⟨x,y⟩
    exact (by decide : 3 ≠ 1) (Nat.eq_one_of_dvd_coprimes co x y)
  omega

variable {S L W : ℕ}
theorem Frame.residue (t : Frame S L W) :
    (2 ∣ S ∨ 2 ∣ L ∨ 2 ∣ W) ∧ (3 ∣ S ∨ 3 ∣ L ∨ 3 ∣ W) ∧
    (2 ∣ S → 4 ∣ S) ∧ (2 ∣ L → 4 ∣ L) ∧ (2 ∣ W → 4 ∣ W) ∧
    (2 ∣ L → ¬3 ∣ W) := by
  rcases t.tri with h|h
  · have h' := parity_table h t.swco
    omega
  · have h' := parity_table h t.slco
    omega

theorem order_two {a : ℕ} (ha : 0 < a) (h : 4 ∣ a) : 2 ≤ a.factorization 2 := by
  have h1 : (4:ℕ).factorization ≤ a.factorization :=
    (Nat.factorization_le_iff_dvd (by decide) ha.ne').mpr h
  have hn := h1 2
  have hval : (4:ℕ).factorization 2 = 2 := by
    rw [show (4:ℕ)=2^2 by decide, Nat.factorization_pow]
    simp [Nat.Prime.factorization_self Nat.prime_two]
  rwa [hval] at hn

end Shuffle
