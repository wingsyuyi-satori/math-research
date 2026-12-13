module

public import LyndonUllman.Algebra
public import LyndonUllman.Words

@[expose] public section

/-!
# Compressing an ordinary reduced relation into nonzero powers

The two letters of positive sign are Y_q = A(q) and X = B.
A block with flag true is an upper unipotent Xⁿ. A block with flag false
is a lower unipotent Y_qⁿ. All block computations take place over ℚ.
-/
namespace LU.Continuant

abbrev QMat := Matrix (Fin 2) (Fin 2) ℚ

def upper : Letter → Bool
  | .a | .ai => false
  | .b | .bi => true

def sign : Letter → ℤ
  | .a | .b => 1
  | .ai | .bi => -1

def block (q : ℚ) (b : Bool) (n : ℤ) : QMat :=
  if b then !![1, (n : ℚ); 0, 1] else !![1, 0; (n : ℚ)*q, 1]

def alt (q : ℚ) : Bool → List ℤ → QMat
  | _, [] => 1
  | b, n :: ns => block q b n * alt q (!b) ns

def Nonzero (ns : List ℤ) : Prop := ∀ n ∈ ns, n ≠ 0

def weight (ns : List ℤ) : ℕ := (ns.map Int.natAbs).sum

@[simp] theorem weight_nil : weight [] = 0 := rfl

@[simp] theorem weight_cons (n : ℤ) (ns : List ℤ) :
    weight (n :: ns) = n.natAbs + weight ns := by simp [weight]

theorem Nonzero.length_le {ns : List ℤ} (hn : Nonzero ns) : ns.length ≤ weight ns := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have h := Int.natAbs_pos.mpr (hn n (by simp))
    have h' := ih (fun m hm => hn m (by simp [hm]))
    rw [weight_cons, List.length_cons]
    omega

@[simp] theorem nonzero_cons (n : ℤ) (ns : List ℤ) :
    Nonzero (n :: ns) ↔ n ≠ 0 ∧ Nonzero ns := by
  simp [Nonzero]

theorem block_add (q : ℚ) (b : Bool) (n m : ℤ) :
    block q b (n+m) = block q b n * block q b m := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem block_letter (q : ℚ) (x : Letter) :
    (Rat.castHom ℝ).mapMatrix (block q (upper x) (sign x)) = mat (q : ℝ) x := by
  ext i j
  cases x <;> fin_cases i <;> fin_cases j <;>
    simp [block, upper, sign, mat, A, B, RingHom.mapMatrix_apply]

private theorem sign_nonzero (x : Letter) : sign x ≠ 0 := by cases x <;> decide

private theorem weight_sign (x : Letter) : (sign x).natAbs = 1 := by cases x <;> rfl

private theorem sign_pos (x : Letter) : 0 < sign x * sign x := by cases x <;> decide

private theorem same_sign {x : Letter} {n : ℤ} (h : 0 < sign x * n) :
    0 < sign x * (sign x + n) ∧ sign x + n ≠ 0 ∧ (sign x + n).natAbs = n.natAbs + 1 := by
  cases x <;> simp [sign] at * <;> omega

private theorem same_letter {x y : Letter} (hu : upper x = upper y) (hr : y ≠ x.inv) :
    x = y := by
  cases x <;> cases y <;> simp [upper, Letter.inv] at *

/-- Run-length compression with a signed count for each maximal block. -/
def powers : Word → List ℤ
  | [] => []
  | [x] => [sign x]
  | x :: y :: ys =>
    if upper x = upper y then (powers (y :: ys)).modifyHead (sign x + ·)
    else sign x :: powers (y :: ys)

/-- Keep the longest odd prefix after removing the initial block. -/
def extract (w : Word) : List ℤ :=
  let t := (powers w).tail
  if t.length % 2 = 0 then t.dropLast else t

/-- No cancellation occurs during compression. In particular the absolute
sum of exponents is the exact length of the uncompressed relation. -/
theorem compress_exact (q : ℚ) (x : Letter) (w : Word) (hw : Reduced (x :: w)) :
    ∃ (n : ℤ) (ns : List ℤ), powers (x :: w) = n :: ns ∧ 0 < sign x * n ∧ Nonzero (n :: ns) ∧
      weight (n :: ns) = (x :: w).length ∧
      (Rat.castHom ℝ).mapMatrix (alt q (upper x) (n :: ns)) = eval (q : ℝ) (x :: w) := by
  induction w generalizing x with
  | nil =>
    refine ⟨sign x, [], rfl, sign_pos _, ?_, ?_, ?_⟩
    · exact (nonzero_cons _ _).mpr ⟨sign_nonzero _, by simp [Nonzero]⟩
    · simp [weight_sign]
    · simp only [alt, mul_one, block_letter, eval_cons, eval_nil]
  | cons y ys ih =>
    rw [Reduced, List.isChain_cons_cons] at hw
    obtain ⟨n, ns, hpow, hn, hnz, hlen, he⟩ := ih y hw.2
    by_cases heq : upper x = upper y
    · have hxy := same_letter heq hw.1
      subst y
      obtain ⟨hp, hne, hab⟩ := same_sign hn
      refine ⟨sign x+n, ns, ?_, hp, (nonzero_cons _ _).mpr ⟨hne, (nonzero_cons _ _).mp hnz |>.2⟩,
        ?_, ?_⟩
      · rw [powers, ite_eq_left heq, hpow, List.modifyHead_cons]
      · rw [weight_cons] at hlen
        rw [weight_cons, hab, List.length_cons, ← hlen]
        omega
      · rw [alt, block_add, mul_assoc, ← alt, map_mul, block_letter, he]
        simp only [eval_cons]
    · have hy : (!upper x) = upper y := (Bool.eq_not_of_ne (Ne.symm heq)).symm
      refine ⟨sign x, n :: ns, ?_, sign_pos _, (nonzero_cons _ _).mpr ⟨sign_nonzero _, hnz⟩,
        ?_, ?_⟩
      · rw [powers, ite_eq_right heq, hpow]
      · simp only [weight_cons, weight_sign, hlen, List.length_cons, Nat.add_comm]
      · rw [alt, hy, map_mul, block_letter, he]
        simp only [eval_cons]

theorem compress (q : ℚ) (x : Letter) (w : Word) (hw : Reduced (x :: w)) :
    ∃ (n : ℤ) (ns : List ℤ), 0 < sign x * n ∧ Nonzero (n :: ns) ∧
      weight (n :: ns) = (x :: w).length ∧
      (Rat.castHom ℝ).mapMatrix (alt q (upper x) (n :: ns)) = eval (q : ℝ) (x :: w) := by
  obtain ⟨n, ns, _, h⟩ := compress_exact q x w hw
  exact ⟨n, ns, h⟩

theorem alt_of_relation_exact {q : ℚ} {w : Word} (hw : Reduced w) (hne : w ≠ [])
    (he : eval (q : ℝ) w = 1) :
    ∃ (b : Bool) (n : ℤ) (ns : List ℤ), powers w = n :: ns ∧ Nonzero (n :: ns) ∧
      weight (n :: ns) = w.length ∧ alt q b (n :: ns) = 1 := by
  cases w with
  | nil => contradiction
  | cons x t =>
    obtain ⟨n, ns, hp, _, hn, hl, ha⟩ := compress_exact q x t hw
    refine ⟨upper x, n, ns, hp, hn, hl, ?_⟩
    have hc : (Rat.castHom ℝ).mapMatrix (alt q (upper x) (n :: ns)) =
        (Rat.castHom ℝ).mapMatrix 1 := ha.trans (he.trans (map_one _).symm)
    ext i j
    have hi := congrArg (fun M : Mat => M i j) hc
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hi
    exact Rat.cast_inj.mp hi

theorem alt_of_relation {q : ℚ} {w : Word} (hw : Reduced w) (hne : w ≠ [])
    (he : eval (q : ℝ) w = 1) :
    ∃ (b : Bool) (n : ℤ) (ns : List ℤ), Nonzero (n :: ns) ∧
      weight (n :: ns) = w.length ∧ alt q b (n :: ns) = 1 := by
  obtain ⟨b, n, ns, _, h⟩ := alt_of_relation_exact hw hne he
  exact ⟨b, n, ns, h⟩

end LU.Continuant
