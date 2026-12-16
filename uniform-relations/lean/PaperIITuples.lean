module

public import PaperIIPair

@[expose] public section

/-! Re-express the finite weighted sums as sums over exponent lists. -/
namespace PaperII.Blocks
open LU Columns Residues Finset
open scoped Classical
noncomputable section

def tuples (B A : Law) : ℕ → Finset Pairs
  | 0 => {[]}
  | k+1 => ((B.choices ×ˢ A.choices) ×ˢ tuples B A k).image (fun r => r.1 :: r.2)

def product (B A : Law) : Pairs → ℝ
  | [] => 1
  | (j,i)::ps => B.weight j * A.weight i * product B A ps

variable {k s t M : ℕ} {B A : Law} {ps : Pairs}

theorem tuples_iff : ps ∈ tuples B A k ↔
    ps.length = k ∧ ∀ p ∈ ps, p.1 ∈ B.choices ∧ p.2 ∈ A.choices := by
  induction k generalizing ps with
  | zero => cases ps <;> simp [tuples]
  | succ k ih =>
    cases ps with
    | nil => simp [tuples]
    | cons p ps =>
      simp only [tuples,mem_image,Prod.exists,mem_product,List.cons.injEq,ih,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      rcases p with ⟨j,i⟩
      simp
      tauto

theorem cons_injective : Function.Injective (fun r : Pair × Pairs => r.1 :: r.2) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

theorem tuple_sum (s t M : ℕ) (B A : Law) (k : ℕ) (g : Block) :
    mass t M s B A k g =
      ∑ ps ∈ tuples B A k,
        if Divides ↑(t^M:ℕ) (pushPairs s t g ps) then product B A ps else 0 := by
  induction k generalizing g with
  | zero =>
    simp [mass,tuples,finish,prob,product,pushPairs]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  | succ k ih =>
    rw [mass,tuples,sum_image cons_injective.injOn,sum_product,sum_product]
    simp only [Law.step,ih,Finset.mul_sum,product,pushPairs,Nat.cast_one,one_mul]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro u _
    rw [mul_ite,mul_ite,mul_zero,mul_zero,← mul_assoc]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

def ordered (forward : Bool) (ps : Pairs) : Word :=
  if forward then word ps else (word ps).reverse

def reflect (X : Mat) : Mat := !![X 1 1,X 0 1;X 1 0,X 0 0]

theorem reflect_mul (X Y : Mat) : reflect (X*Y) = reflect Y * reflect X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflect,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem reflect_letter (q : ℝ) (x : Letter) : reflect (mat q x) = mat q x := by
  ext i j
  cases x <;> fin_cases i <;> fin_cases j <;> simp [reflect,mat,A,LU.B]

theorem eval_reversed (q : ℝ) (w : Word) : eval q w.reverse = reflect (eval q w) := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflect]
  | cons x w ih => simp [ih,reflect_mul,reflect_letter]

theorem reflect_den {X : Mat} (h : Den t 0 X) : Den t 0 (reflect X) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact h 0 1
  · exact h 1 0
  exact h 0 0

theorem ordered_integral (s t : ℕ) (ht : 0 < t) (o : Bool) (ps : Pairs) :
    Divides ↑(t^ps.length:ℕ) (pushPairs s t idBlock ps) ↔
      Den t 0 (eval (s/(t:ℝ)) (ordered o ps)) := by
  rw [integral_iff s t ht,ordered]
  split
  · rfl
  rw [eval_reversed]
  have he (X : Mat) : reflect (reflect X) = X := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  exact ⟨reflect_den,fun h => by simpa only [he] using reflect_den h⟩

def integral (s t : ℕ) (o : Bool) (B A : Law) (M : ℕ) :=
  {ps ∈ tuples B A M | Den t 0 (eval (s/(t:ℝ)) (ordered o ps))}

theorem weighted_sum (s t M : ℕ) (ht : 0 < t) (o : Bool) (B A : Law) :
    (∑ ps ∈ integral s t o B A M, product B A ps) = mass t M s B A M idBlock := by
  rw [integral,sum_filter,tuple_sum]
  apply sum_congr rfl
  intro ps hp
  rw [← ordered_integral s t ht o ps,(tuples_iff.mp hp).1]

end
end PaperII.Blocks
