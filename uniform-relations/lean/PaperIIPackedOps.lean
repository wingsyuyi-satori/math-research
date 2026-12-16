module


@[expose] public section

namespace PaperII.Packed
section

/-- The code stores the whole height profile in one natural number with
d bits per entry, including the correction at the bottom of each shift. -/
def term (d p e a r : Nat) : Nat :=
  let v := a >>> (d*(e-r))
  ((p-1)*v + v % 2^d) <<< (d*r)

def terms (d p e a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => terms d p e a i + term d p e a i

def step (d p e a b : Nat) : Nat :=
  terms d p e a (e+1) + p*((b >>> (d*(e+1))) <<< (d*(e+1)))

def run (d p e : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 =>
    let z := run d p e n
    (step d p e z.1 z.2,z.1)

def value (d p e n : Nat) := (run d p e n).1 % 2^d

end
end PaperII.Packed
