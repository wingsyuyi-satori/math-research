module

public import LUPlus.Arithmetic.Inner

@[expose] public section

/-!
# Excluding a diagonal at the three exceptional denominators

At these parameters the required diagonal of the length-four prefix
already has no solution. We reduce the equation to a product and
enumerate the smaller factor in both orientations.
-/
namespace LU.Squares.Prefix

def signed (f : ℤ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f ((k:ℤ)+1) && f (-((k:ℤ)+1)) && signed f k

def possibleA (T J L b c a : ℤ) : Bool :=
  decide ((L-T*a*b) % (J*a+T*c) ≠ 0)

def checkBC (n b c : ℤ) : Bool :=
  let T := n^2
  let S := (n-1)^2
  let L := -T-2*n-3
  let J := T+S*b*c
  let R := T*L+(4*n-3)*b*c
  decide (12 < |b*c|) ||
    (decide (J ≠ 0 ∧ |R| ≤ 4*T^2) &&
     signed (possibleA T J L b c) ((2*T+T*|c|)/|J|).natAbs)

def check (n : ℤ) := signed (fun b => signed (checkBC n b) 12) 12

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem first_check : check 21 = true := by decide +kernel
theorem second_check : check 183 = true := by decide +kernel
theorem third_check : check 1641 = true := by decide +kernel

end LU.Squares.Prefix
