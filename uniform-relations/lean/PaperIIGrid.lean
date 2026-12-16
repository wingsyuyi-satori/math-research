module

public import PaperIIGridSum
public import PaperIICostLaw

@[expose] public section

/-! Both grid bounds in exponential form. -/
namespace PaperII.Grid
open LU Columns Finset
noncomputable section

def round (T : ℕ) (X : Mat) (i j : Fin 2) : ℤ := ⌊(T:ℝ)*X i j⌋
def scaled (T : ℕ) (X : Mat) : Block :=
  ⟨round T X 0 0,round T X 0 1,round T X 1 0,round T X 1 1⟩

variable {s t M n u : ℕ} {X Y : Mat} {A : Finset Word}

theorem round_eq (h : Den t n X) (i j : Fin 2) :
    (round (t^n) X i j : ℝ) = (t:ℝ)^n * X i j := by
  obtain ⟨a,ha⟩ := h i j
  rw [round,Nat.cast_pow,ha,Int.floor_intCast]

theorem scaled_eq (h : Den t n X) (i j : Fin 2) :
    Blocks.matrix (scaled (t^n) X) i j = (t:ℝ)^n*X i j := by
  fin_cases i <;> fin_cases j <;> exact round_eq h _ _

theorem scaled_inj (ht : 0 < t) (hx : Den t n X) (hy : Den t n Y)
    (he : scaled (t^n) X = scaled (t^n) Y) : X = Y := by
  ext i j
  apply mul_left_cancel₀ (show (t:ℝ)^n ≠ 0 by positivity)
  rw [← scaled_eq hx,← scaled_eq hy,he]

theorem scaled_regular (h : Den t n X) (hb : Bound 10 X) (hd : X.det = 1) :
    Regular (5*t^n) (((t^n : ℕ) : ℤ)^2) (scaled (t^n) X) := by
  have hn (i j) : (round (t^n) X i j).natAbs ≤ 5*t^n := by
    have he := hb i j
    norm_num at he
    have hh : ((round (t^n) X i j).natAbs:ℝ) ≤ 5*(t:ℝ)^n := by
      rw [Nat.cast_natAbs,Int.cast_abs,round_eq h,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (t:ℝ)^n)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact_mod_cast hh
  refine ⟨?_,hn 0 0,hn 0 1,hn 1 0,hn 1 1⟩
  rw [Block.det,← Int.cast_inj (α := ℝ)]
  simp only [scaled,Int.cast_sub,Int.cast_mul,round_eq h,Int.cast_pow,Int.cast_natCast,Nat.cast_pow]
  rw [Matrix.det_fin_two] at hd
  calc
    _ = ((t:ℝ)^n)^2*(X 0 0*X 1 1-X 0 1*X 1 0) := by ring
    _ = _ := by rw [hd,mul_one]

theorem denom_mono {m : ℕ} (hm : m ≤ n) (h : Den t m X) : Den t n X := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  intro i j
  obtain ⟨b,hb⟩ := h i j
  refine ⟨(t:ℤ)^k*b,?_⟩
  rw [pow_add,mul_comm ((t:ℝ)^m),mul_assoc,hb]
  push_cast
  rfl

theorem sharp_power (n u : ℕ) (t : ℕ) (ht : t ≤ 2^u) :
    600*(↑(t^n:ℕ):ℝ)^2*(3+↑(u*n:ℕ)) ≤
      (2:ℝ)^((2*u+1)*n+11)*(1+u) := by
  have h1 : (↑(t^n:ℕ):ℝ) ≤ 2^(u*n) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left ht n
  have h2 : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have h3 : 3+↑(u*n:ℕ) ≤ 3*(1+(u:ℝ))*2^n := by
    push_cast
    have h := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 3*(1+u) by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) u,Nat.cast_nonneg (α := ℝ) n]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2)
    (by norm_num : (0:ℝ) ≤ 600)) h3 (by positivity) (by positivity)).trans
  rw [show (2*u+1)*n+11 = (u*n)*2+n+11 by ring,pow_add _ _ 11,pow_add _ _ n,pow_mul _ (u*n) 2]
  have hp : (0:ℝ) ≤ (2^(u*n))^2*(1+u)*2^n := by positivity
  linarith only [hp]

theorem rough_power (n u : ℕ) (t : ℕ) (ht : t ≤ 2^u) (hu : 1 ≤ u) :
    (2*(5*t^n)+1)^4 ≤ 2^(4*u*(n+4)) := by
  have hx : t^n ≤ 2^(u*n) := by rw [pow_mul]; exact Nat.pow_le_pow_left ht n
  have he : 2*(5*t^n)+1 ≤ 2^(u*(n+4)) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show u*n+4 ≤ u*(n+4) by rw [Nat.mul_add]; omega))
    rw [pow_add]
    have h : 0 < 2^(u*n) := by positivity
    omega
  rw [show 4*u*(n+4) = (u*(n+4))*4 by ring,pow_mul]
  exact Nat.pow_le_pow_left he _

theorem grid (ht : 0 < t) (hu : 1 ≤ u) (htu : t ≤ 2^u)
    (hM : 0 < M) (hb : ∀ w ∈ A, Bound 10 (eval (s/(t:ℝ)) w))
    (hc : ∀ w ∈ A, Cost.cost s t M w ≤ n)
    (hi : Set.InjOn (eval (s/(t:ℝ))) ↑A) :
    #A ≤ 2^(4*u*(n+4)) ∧ (#A:ℝ) ≤ (2:ℝ)^((2*u+1)*n+11)*(1+u) := by
  let G := fun w : Word => scaled (t^n) (eval (s/(t:ℝ)) w)
  have hden w hw := denom_mono (hc w hw) (Cost.denominator s ht hM w)
  have hr : ∀ w ∈ A, Regular (5*t^n) (((t^n:ℕ):ℤ)^2) (G w) :=
    fun w hw => scaled_regular (hden w hw) (hb w hw) (det_eval _ _)
  have hinj : Set.InjOn G ↑A := fun x hx y hy he =>
    hi hx hy (scaled_inj ht (hden _ hx) (hden _ hy) he)
  have he : t^n ≤ 2^(u*n) := by rw [pow_mul]; exact Nat.pow_le_pow_left htu n
  exact ⟨(raw_grid hr hinj).trans (rough_power _ _ t htu hu),
    (sharp_grid rfl he (by positivity) hr hinj).trans (sharp_power _ _ t htu)⟩

end
end PaperII.Grid
