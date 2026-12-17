import Slots
import BealLink
namespace Shuffle
theorem miyazaki_from_single_slot (spectral : THL.SingleSlot)
    {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    c^x + b^y = a^z ↔ c = b+1 ∧ x=1 ∧ y=1 ∧ z=2 :=
  with_height (THL.from_slots spectral) ha hb ht co hx hy hz

theorem positions_from_single_slot (spectral : THL.SingleSlot)
    {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (a^x + b^y = c^z ↔ x=2 ∧ y=2 ∧ z=2) ∧
    (c^x + b^y = a^z ↔ c=b+1 ∧ x=1 ∧ y=1 ∧ z=2) ∧
    (c^x + a^y = b^z ↔ c=a+1 ∧ x=1 ∧ y=1 ∧ z=2) :=
  all_positions bealLocal (THL.from_slots spectral) ha hb ht co hx hy hz

#check Shuffle.miyazaki_from_single_slot
#print axioms Shuffle.miyazaki_from_single_slot
#print axioms Shuffle.positions_from_single_slot
end Shuffle
