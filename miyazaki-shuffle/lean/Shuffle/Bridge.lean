import Shuffle.Main

namespace Shuffle

/-- Type of OAI.NumberTheory.Beal.conjecture at openai/math d8a83e95. -/
def CommonPrimeStatement : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

theorem of_common_prime (h : CommonPrimeStatement) : BealInput := by
  intro a b c x y z ha hb hc co hx hy hz eq
  obtain ⟨p,hp,hpa,hpb,_⟩ := h a b c x y z ha hb hc hx hy hz eq
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes co hpa hpb)

theorem shuffle_from_common_prime (h : CommonPrimeStatement) (spec : DihedralInput)
    {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    c^x + b^y = a^z ↔ c = b+1 ∧ x=1 ∧ y=1 ∧ z=2 :=
  shuffled_classification (of_common_prime h) spec ha hb ht co hx hy hz

/-- Miyazaki's Conjecture 1.2, including both alternatives in his statement. -/
theorem miyazaki (beal : BealInput) (spec : DihedralInput)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (_even : 2 ∣ b) :
    (c = b+1 → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
       (c^x + b^y = a^z ↔ x=1 ∧ y=1 ∧ z=2)) ∧
    (b+1 < c → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → c^x+b^y ≠ a^z) := by
  constructor
  · intro hc x y z hx hy hz
    rw [shuffled_classification beal spec ha hb ht co hx hy hz]
    simp [hc]
  · intro hc x y z hx hy hz eq
    have h := (shuffled_classification beal spec ha hb ht co hx hy hz).mp eq
    omega

end Shuffle
