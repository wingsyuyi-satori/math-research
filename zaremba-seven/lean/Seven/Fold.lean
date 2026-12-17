import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.GCD.Basic

/-!
A direct proof of the doubling construction for ordinary Euclidean quotients.
A word [a₁,...,aᵣ] represents [0; a₁,...,aᵣ]. The first column of its
matrix is (denominator, numerator).
-/

namespace Seven

/-- Euclid's algorithm, including every quotient through the last division. -/
inductive Steps (K : ℕ) : ℕ → ℕ → Prop
  | stop (n : ℕ) : Steps K n 0
  | step {n a : ℕ} : 0 < a → 1 ≤ n/a → n/a ≤ K → Steps K a (n%a) → Steps K n a

def HasNumerator (K q : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧ Steps K q p

structure Mat where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def digit (x : ℕ) : Mat := ⟨x,1,1,0⟩
def mul (X Y : Mat) : Mat :=
  ⟨X.a*Y.a+X.b*Y.c,X.a*Y.b+X.b*Y.d,X.c*Y.a+X.d*Y.c,X.c*Y.b+X.d*Y.d⟩
def tr (X : Mat) : Mat := ⟨X.a,X.c,X.b,X.d⟩
def mat : List ℕ → Mat
  | [] => ⟨1,0,0,1⟩
  | i::w => mul (digit i) (mat w)

private theorem assoc (X Y Z : Mat) : mul (mul X Y) Z = mul X (mul Y Z) := by
  simp only [mul,Mat.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem mat_append (u w : List ℕ) : mat (u++w) = mul (mat u) (mat w) := by
  induction u with
  | nil => simp [mat,mul]
  | cons a u ih => simp only [List.cons_append,mat,ih,assoc]

theorem mat_rev (w : List ℕ) : mat w.reverse = tr (mat w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons,mat_append,ih]
    simp [mat,mul,tr,digit, Nat.mul_comm,Nat.add_comm]

/-- The central two entries of the normalized 1-fold are d+1 and d-1. -/
theorem folded_den (u : List ℕ) (d : ℕ) (hd : 1 ≤ d) :
    (mat (u ++ [d+1,d-1] ++ u.reverse)).a = (mat (u ++ [d])).a ^ 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [mat_append,mat_append,mat_rev,mat_append]
  simp only [mat,mul,tr,digit,Nat.add_sub_cancel_left]
  ring

def Valid (K : ℕ) (w : List ℕ) : Prop := ∀ z ∈ w, 1 ≤ z ∧ z ≤ K

variable {K q p n : ℕ}

private theorem prepend (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ K)
    (hp : 0 < p) (hl : p < q) (hc : p.Coprime q) (hs : Steps K q p) :
    0 < q ∧ q < i*q+p ∧ q.Coprime (i*q+p) ∧ Steps K (i*q+p) q := by
  have hq : 0 < q := by omega
  have hd : (i*q+p)/q=i := by
    rw [mul_comm i q,Nat.mul_add_div hq,Nat.div_eq_of_lt hl,add_zero]
  have hm : (i*q+p)%q=p := by rw [mul_comm i q,Nat.mul_add_mod,Nat.mod_eq_of_lt hl]
  refine ⟨hq,by have := Nat.le_mul_of_pos_left q hi; omega,?_,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hm]; exact hc.gcd_eq_one
  · apply Steps.step hq (by omega) (by omega)
    rwa [hm]

theorem euclid {w : List ℕ} {d : ℕ} (h : Valid K w) (hd : 2 ≤ d) (hk : d ≤ K) :
    let M := mat (w++[d])
    0 < M.c ∧ M.c < M.a ∧ M.c.Coprime M.a ∧ Steps K M.a M.c := by
  induction w with
  | nil =>
    simp only [List.nil_append,mat,mul,digit,mul_one,mul_zero,zero_add,add_zero]
    refine ⟨by decide,hd,Nat.coprime_one_left _,?_⟩
    exact Steps.step (by decide) (by simpa using (show 1 ≤ d by omega)) (by simpa using hk)
      (by rw [Nat.mod_one]; exact Steps.stop _)
  | cons z w ih =>
    have hz := h z (by simp)
    obtain ⟨hp,hl,hc,hs⟩ := ih (fun i hi => h i (by simp [hi]))
    simp only [List.cons_append,mat,mul,digit,one_mul,zero_mul,add_zero]
    exact prepend z hz.1 hz.2 hp hl hc hs

/-- A canonical word with both outer digits in [2,K-1]. -/
def Strong (K q : ℕ) : Prop :=
  ∃ (a d : ℕ) (w : List ℕ), 2 ≤ a ∧ a < K ∧ 2 ≤ d ∧ d < K ∧
    Valid K w ∧ (mat ((a::w)++[d])).a=q

theorem Strong.hasNumerator (h : Strong K q) : HasNumerator K q := by
  obtain ⟨a,d,w,ha,hak,hd,hdk,hw,rfl⟩ := h
  have hv : Valid K (a::w) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨by omega,by omega⟩
    · exact hw _ hi
  exact ⟨_,euclid hv hd hdk.le⟩

theorem Strong.mono {J : ℕ} (h : Strong K q) (hle : K ≤ J) : Strong J q := by
  obtain ⟨a,d,w,ha,hak,hd,hdk,hw,hh⟩ := h
  exact ⟨a,d,w,ha,by omega,hd,by omega,fun i hi =>
    ⟨(hw i hi).1, le_trans (hw i hi).2 hle⟩,hh⟩

theorem Strong.fold (h : Strong K q) : Strong K (q^2) := by
  obtain ⟨a,d,w,ha,hak,hd,hdk,hw,rfl⟩ := h
  refine ⟨a,a,w++[d+1,d-1]++w.reverse,ha,hak,ha,hak,?_,?_⟩
  · intro i hi
    simp only [List.mem_append,List.mem_reverse,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (hi | hi | hi) | hi
    · exact hw _ hi
    · omega
    · omega
    · exact hw _ hi
  · have he := folded_den (a::w) d (by omega)
    simpa only [List.reverse_cons,List.cons_append,List.append_assoc] using he

theorem Strong.tower (h : Strong K (7^n)) (j : ℕ) : HasNumerator K (7^(n*2^j)) := by
  apply Strong.hasNumerator
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ,←mul_assoc,pow_mul 7 _ 2]; exact ih.fold

end Seven
