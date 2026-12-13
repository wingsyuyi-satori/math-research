module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace LU

inductive Letter
  | a | ai | b | bi
  deriving DecidableEq, Repr

def Letter.inv : Letter → Letter
  | .a => .ai
  | .ai => .a
  | .b => .bi
  | .bi => .b

abbrev Word := List Letter
def invWord (w : Word) : Word := w.reverse.map Letter.inv
def Reduced (w : Word) : Prop := List.IsChain (fun x y : Letter => y ≠ x.inv) w
def AStart (w : Word) : Prop := w.head? = some .a ∨ w.head? = some .ai
def BEnd (w : Word) : Prop := w.getLast? = some .b ∨ w.getLast? = some .bi
def Shaped (w : Word) : Prop := Reduced w ∧ AStart w ∧ BEnd w
def Good (S : Finset Word) (d : ℕ) : Prop := ∀ w ∈ S, w.length = d ∧ Shaped w

def seqs (S : Finset Word) : ℕ → Finset Word
  | 0 => {[]}
  | m+1 => (S ×ˢ seqs S m).image fun z => z.1 ++ z.2

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def adj (X : Mat) : Mat := !![X 1 1, -X 0 1; -X 1 0, X 0 0]
def Bound (D : ℕ) (M : Mat) : Prop := ∀ i j, 2 * |M i j| ≤ (D : ℝ)
def Den (t n : ℕ) (M : Mat) : Prop :=
  ∀ i j, ∃ z : ℤ, (t : ℝ)^n * M i j = (z : ℝ)
def A (q : ℝ) : Mat := !![1, 0; q, 1]
def B : Mat := !![1, 1; 0, 1]
def mat (q : ℝ) : Letter → Mat
  | .a => A q
  | .ai => A (-q)
  | .b => B
  | .bi => !![1, -1; 0, 1]

def eval (q : ℝ) (w : Word) : Mat := (w.map (mat q)).prod

end LU
