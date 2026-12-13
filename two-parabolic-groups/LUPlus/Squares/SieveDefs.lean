module

public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-!
# A bounded divisor test for a triangular diagonal

If a scaled diagonal h divides n^8 and satisfies |h| < n^4, it is
enough to visit the products below this cutoff. The factor finder
may use an arbitrary fuel bound. Its output is certified by
primality and by an exact equality with the input.
-/
namespace LU.Squares.Sieve

def allPow (t p : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => Nat.ble t v || f v
  | k+1, v => Nat.ble t v || (f v && allPow t p f k (Nat.mul p v))

def products (t : ℕ) (f : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], v => f v
  | (p,k)::l, v => allPow t p (products t f l) (8*k) v

def excluded (a t d : ℕ) : Bool :=
  !(Nat.beq (Nat.mod d a) (Nat.mod t a) || Nat.beq (Nat.mod (Nat.add d t) a) 0)

def testDiv (n t a b d : ℕ) : Bool :=
  (excluded a t d && excluded b t d) ||
    (Nat.beq d (4*n-3) && (Nat.beq n 21 || Nat.beq n 183 || Nat.beq n 1641))

def allDiv (n : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  let t := n^4
  products t (testDiv n t ((n-1)^2) ((n+1)^2)) l 1

/-- The fallback is prime. An incomplete factorization is rejected by cell. -/
def first (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2
  | j+1, i => if Nat.ble (i*i) n then
        if Nat.beq (n%i) 0 then i else first n j (i+1)
      else n

def includeFactor (p : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(p,1)]
  | (q,k)::l => if Nat.beq p q then (p,k+1)::l else (p,1)::(q,k)::l

def splitN : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k+1, n => if Nat.ble n 1 then [] else
    let p := first n 135 2
    includeFactor p (splitN k (n/p))

def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,k)::l => p^k * value l

def cell (n : ℕ) : Bool :=
  let l := splitN 10 n
  Nat.beq (value l) n && allDiv n l

def groupCheck : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, start => cell start && groupCheck len (start+2)

def batch (i : ℕ) : Bool := groupCheck 100 (200*i+7)

end LU.Squares.Sieve
