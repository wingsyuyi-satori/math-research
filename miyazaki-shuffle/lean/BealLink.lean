import Shuffle
import OAI.NumberTheory.Beal.Main
namespace Shuffle
theorem bealLocal : BealInput :=
  of_common_prime OAI.NumberTheory.Beal.conjecture

theorem with_height (h : DihedralInput)
    {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    c^x + b^y = a^z ↔ c = b+1 ∧ x=1 ∧ y=1 ∧ z=2 :=
  shuffled_classification bealLocal h ha hb ht co hx hy hz

#print axioms Shuffle.with_height
#print axioms Shuffle.bealLocal
end Shuffle
