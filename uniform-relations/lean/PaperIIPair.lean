module

public import PaperIIResidues
public import PaperIITail
public import LyndonUllman.Algebra
public import LyndonUllman.Words

@[expose] public section

/-!
# The matrix of a block of actual signed powers

We return to the elementary generators of the paper. The first member of
each pair is the exponent of the upper shear.
-/
namespace PaperII.Blocks
open LU Columns Residues Finset
noncomputable section

abbrev Pair := ℤ × ℤ
abbrev Pairs := List Pair

def wordA (i : ℤ) : Word :=
  List.replicate i.natAbs (if 0 ≤ i then Letter.a else Letter.ai)
def wordB (j : ℤ) : Word :=
  List.replicate j.natAbs (if 0 ≤ j then Letter.b else Letter.bi)

def word : Pairs → Word
  | [] => []
  | (j,i)::ps => wordB j ++ wordA i ++ word ps

def upper (x : ℝ) : Mat := !![1,x;0,1]

theorem evalB (q : ℝ) (i : ℤ) : eval q (wordB i) = upper i := by
  cases i with
  | ofNat i => simpa [wordB,upper] using eval_replicate_b q i
  | negSucc i =>
    have he : wordB (.negSucc i) = invWord (List.replicate (i+1) .b) := by
      simp [wordB,invWord,Letter.inv]
    rw [he,eval_invWord,eval_replicate_b]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [adj,upper]

theorem evalA (q : ℝ) (i : ℤ) : eval q (wordA i) = A (i*q) := by
  cases i with
  | ofNat i => simpa [wordA] using eval_replicate_a q i
  | negSucc i =>
    have he : wordA (.negSucc i) = invWord (List.replicate (i+1) .a) := by
      simp [wordA,invWord,Letter.inv]
    rw [he,eval_invWord,eval_replicate_a]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [adj,A]
    ring

theorem word_cons (q : ℝ) (j i : ℤ) (ps : Pairs) :
    eval q (word ((j,i)::ps)) = upper j * A (i*q) * eval q (word ps) := by
  rw [word,eval_append,eval_append,evalA,evalB]

def matrix (g : Block) : Mat := !![g.a,g.b;g.c,g.d]
def F (t x : ℤ) : Mat := !![x,t;1,0]

theorem push (g : Block) (t x : ℤ) : matrix (g.push t x) = matrix g * F t x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,Block.push,F,Matrix.mul_apply,Fin.sum_univ_two]

theorem F_pair (s t : ℕ) (ht : 0 < t) (j i : ℤ) :
    F t j * F t (s*i) = (t:ℝ) • (upper j * A (i*(s/(t:ℝ)))) := by
  have ht' : (t:ℝ) ≠ 0 := by positivity
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [F,upper,A,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp
  ring

def pushPairs (s t : ℕ) : Block → Pairs → Block
  | g, [] => g
  | g, (j,i)::ps => pushPairs s t ((g.push t j).push t (s*i)) ps

theorem matrix_pushPairs (s t : ℕ) (ht : 0 < t) (g : Block) (ps : Pairs) :
    matrix (pushPairs s t g ps) =
      (t:ℝ)^ps.length • (matrix g * eval (s/(t:ℝ)) (word ps)) := by
  induction ps generalizing g with
  | nil => simp [pushPairs,word]
  | cons p ps ih =>
    rcases p with ⟨j,i⟩
    rw [pushPairs,ih,push,push,mul_assoc (matrix g),F_pair s t ht j i,word_cons,
      mul_smul_comm,smul_mul_assoc,smul_smul,List.length_cons,pow_succ,mul_assoc]

theorem to_entries (D : ℕ) (g : Block) :
    Divides D g ↔ ∀ i j, ∃ b : ℤ, matrix g i j = (D:ℝ)*b := by
  have hv (z : ℤ) : (D:ℤ) ∣ z ↔ ∃ b : ℤ, (z:ℝ) = (D:ℝ)*b := by
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b,by exact_mod_cast hb⟩
    rintro ⟨b,hb⟩
    exact ⟨b,by exact_mod_cast hb⟩
  simp only [Divides,hv]
  constructor
  · rintro ⟨a,b,c,d⟩ i j
    fin_cases i <;> fin_cases j
    · exact a
    · exact b
    · exact c
    exact d
  exact fun h => ⟨h 0 0,h 0 1,h 1 0,h 1 1⟩

theorem matrix_id : matrix idBlock = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix,idBlock]

theorem integral_iff (s t : ℕ) (ht : 0 < t) (ps : Pairs) :
    Divides ↑(t^ps.length:ℕ) (pushPairs s t idBlock ps) ↔
      Den t 0 (eval (s/(t:ℝ)) (word ps)) := by
  have hn : (t:ℝ)^ps.length ≠ 0 := by positivity
  rw [to_entries,matrix_pushPairs s t ht,matrix_id,one_mul,Den]
  simp only [Nat.cast_pow,Matrix.smul_apply,smul_eq_mul,mul_right_inj' hn,pow_zero,one_mul]

end
end PaperII.Blocks
