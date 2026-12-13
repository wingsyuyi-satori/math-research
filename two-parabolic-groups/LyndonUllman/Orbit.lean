module

public import LyndonUllman.Algebra
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-! Short arbitrary products of powers of two cyclically shifted elliptic words.
We use a positive quadratic form, finite coordinate bins and entrywise estimates.
There is no assumption on freeness or on the order of the elliptic matrix. -/

namespace LU

def P (q : ℝ) : Mat := A q * adj B
def Q (q : ℝ) : Mat := adj B * A q

namespace OrbitProof

private def Small (c : ℝ) (X : Mat) := ∀ i j, |X i j| ≤ c

private theorem smul {X Y : Mat} {a b : ℝ} (hx : Small a X) (hy : Small b Y) :
    Small (2*a*b) (X*Y) := by
  intro i j
  have ha : 0 ≤ a := le_trans (abs_nonneg _) (hx 0 0)
  have h₀ := mul_le_mul (hx i 0) (hy 0 j) (abs_nonneg _) ha
  have h₁ := mul_le_mul (hx i 1) (hy 1 j) (abs_nonneg _) ha
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  linarith

private theorem sadd {X Y : Mat} {a b : ℝ} (hx : Small a X) (hy : Small b Y) :
    Small (a+b) (X+Y) := by
  intro i j
  rw [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hx i j) (hy i j))

private theorem sadj {X : Mat} {a : ℝ} (hx : Small a X) : Small a (adj X) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adj] <;> apply hx

private theorem smono {X : Mat} {a b : ℝ} (hx : Small a X) (hle : a ≤ b) :
    Small b X := fun i j => (hx i j).trans hle

private theorem sone : Small 1 1 := by
  intro i j
  rw [Matrix.one_apply]
  split <;> norm_num

private theorem sb : Small 1 B := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [B]

private theorem detB : B.det = 1 := by
  simp [B, Matrix.det_fin_two]

private theorem detP (q : ℝ) : (P q).det = 1 := by
  simp [P, A, B, adj, Matrix.det_fin_two]

private theorem conjugate (q : ℝ) (n : ℕ) :
    (Q q)^n = adj B * (P q)^n * B := by
  induction n with
  | zero => simp [adj_times detB]
  | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      have h : B * Q q = P q * B := by
        rw [Q, ← mul_assoc, times_adj detB, one_mul, P, mul_assoc, adj_times detB, mul_one]
      simp only [mul_assoc, h]

private def quad (q x y : ℝ) := q*x^2 - q*x*y + y^2

private theorem invariant (q : ℝ) (X : Mat) (j : Fin 2) :
    quad q ((P q * X) 0 j) ((P q * X) 1 j) = quad q (X 0 j) (X 1 j) := by
  simp [quad, P, A, B, adj, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem invariant_pow (q : ℝ) (n : ℕ) (j : Fin 2) :
    quad q (((P q)^n) 0 j) (((P q)^n) 1 j) = quad q ((1:Mat) 0 j) ((1:Mat) 1 j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', invariant, ih]

private theorem scalar_bound {u x : ℝ} (hu : 0<u) (hx : u*x^2 ≤ 16) :
    |x| ≤ 16/u + 1 := by
  have hh : x^2 ≤ 16/u := (le_div_iff₀ hu).mpr (by linarith)
  have h₀ : |x|^2 = x^2 := sq_abs x
  linarith [sq_nonneg (|x| - 1),sq_nonneg x]

private theorem bounded_powers (q : ℝ) (hq : 0<q) (hq' : q<4) :
    ∃ M : ℝ, 0<M ∧ ∀ n : ℕ, Small M ((P q)^n) := by
  have h₀ : 0 < 4-q := by linarith
  have h₁ : 0 < q*(4-q) := by positivity
  refine ⟨16/(q*(4-q)) + 16/(4-q) + 1, by positivity, ?_⟩
  intro n i j
  have h : quad q (((P q)^n) 0 j) (((P q)^n) 1 j) ≤ 4 := by
    rw [invariant_pow]
    fin_cases j <;> simp [quad, Matrix.one_apply]; linarith
  let x := ((P q)^n) 0 j
  let y := ((P q)^n) 1 j
  change q*x^2-q*x*y+y^2 ≤ 4 at h
  have h₂ : q*(4-q)*x^2 ≤ 16 := by linarith [sq_nonneg (q*x-2*y)]
  have h₃ : (4-q)*y^2 ≤ 16 := by linarith [mul_nonneg hq.le (sq_nonneg (2*x-y))]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · exact (scalar_bound h₁ h₂).trans (by linarith [show 0<16/(4-q) by positivity])
  · exact (scalar_bound h₀ h₃).trans (by linarith [show 0<16/(q*(4-q)) by positivity])

private theorem close_pair (X : ℕ → Mat) {M ε : ℝ} (hε : 0<ε) (hb : ∀ n, Small M (X n)) :
    ∃ i j : ℕ, i<j ∧ Small ε (X j - X i) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*M/ε)
  let y := fun (n : ℕ) (i j : Fin 2) => ((X n) i j + M)/ε
  have hy : ∀ n i j, 0 ≤ y n i j := by
    intro n i j
    exact div_nonneg (by linarith [(abs_le.mp (hb n i j)).1]) hε.le
  have hlt : ∀ n i j, ⌊y n i j⌋₊ < N := by
    intro n i j
    rw [Nat.floor_lt (hy n i j)]
    apply lt_of_le_of_lt _ hN
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hb n i j)).2]) hε.le
  let f := fun (n : ℕ) (i j : Fin 2) => (⟨⌊y n i j⌋₊,hlt n i j⟩ : Fin N)
  obtain ⟨a,b,hab,he⟩ : ∃ a b, a<b ∧ f a = f b := by
    obtain ⟨a,b,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.symm⟩
  refine ⟨a,b,hab,?_⟩
  intro i j
  have hn : ⌊y a i j⌋₊ = ⌊y b i j⌋₊ := congrArg (fun g => ((g i j):Fin N).val) he
  have h₁ := Nat.floor_le (hy a i j)
  have h₂ := Nat.lt_floor_add_one (y a i j)
  have h₃ := Nat.floor_le (hy b i j)
  have h₄ := Nat.lt_floor_add_one (y b i j)
  rw [hn] at h₁ h₂
  have hd : |y b i j - y a i j| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hmul := mul_le_mul_of_nonneg_right hd hε.le
  have hmul' := abs_mul (y b i j - y a i j) ε
  rw [abs_of_pos hε] at hmul'
  rw [one_mul, ← hmul'] at hmul
  have hh : (y b i j - y a i j) * ε = (X b - X a) i j := by
    dsimp [y]
    rw [sub_mul,div_mul_cancel₀ _ hε.ne',div_mul_cancel₀ _ hε.ne']
    ring
  rw [hh] at hmul
  exact hmul

private theorem p_near (q : ℝ) (hq : 0<q) (hq' : q<4) {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℕ, 0<r ∧ Small ε ((P q)^r-1) := by
  obtain ⟨M,hM,hb⟩ := bounded_powers q hq hq'
  obtain ⟨i,j,hlt,ha⟩ := close_pair (fun n => (P q)^n)
    (show 0<ε/(2*M) from by positivity) hb
  have hm := smul (sadj (hb i)) ha
  have hd : ((P q)^i).det = 1 := by simp [Matrix.det_pow, detP]
  have he : adj ((P q)^i) * (P q)^j = (P q)^(j-i) := by
    calc
      _ = adj ((P q)^i) * ((P q)^i * (P q)^(j-i)) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      _ = _ := by rw [← mul_assoc, adj_times hd, one_mul]
  rw [Matrix.mul_sub, he, adj_times hd, mul_div_cancel₀ _ (by positivity : 2*M≠0)] at hm
  exact ⟨j-i,by omega,hm⟩

private theorem both_near (q : ℝ) (hq : 0<q) (hq' : q<4) {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℕ, 0<r ∧ Small ε ((P q)^r-1) ∧ Small ε ((Q q)^r-1) := by
  obtain ⟨r,hr,hp⟩ := p_near q hq hq' (show 0<ε/4 by positivity)
  have hq₁ := smul (smul (sadj sb) hp) sb
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_one (adj B), adj_times detB, ← conjugate] at hq₁
  exact ⟨r,hr,smono hp (by linarith),smono hq₁ (by linarith)⟩

private theorem short_product (m : ℕ) (ε : ℝ) (he : 0<ε) (hε : 4*ε*m ≤ 1)
    (l : List Mat) (hl : l.length ≤ m) (hh : ∀ X ∈ l, Small ε (X-1)) :
    Small (4*ε*l.length) (l.prod - 1) := by
  induction l with
  | nil => intro i j; simp
  | cons X l ih =>
    simp only [List.length_cons] at hl
    have hv := ih (by omega) (by intro Y hy; exact hh Y (by simp [hy]))
    have hw := sadd hv sone
    rw [sub_add_cancel] at hw
    have hlen : (l.length:ℝ) ≤ m := by exact_mod_cast (show l.length ≤ m by omega)
    have hy : Small 2 l.prod :=
      smono hw (by linarith [mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 4*ε)])
    have hx := hh X (by simp)
    have hz := sadd (smul hx hy) hv
    rw [Matrix.sub_mul,one_mul,sub_add_sub_cancel] at hz
    rw [List.prod_cons, List.length_cons]
    exact smono hz (by push_cast; linarith)

end OrbitProof

open OrbitProof

theorem orbit_seed (q : ℝ) (hq : 0 < q) (hq' : q < 4) (m : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∀ l : List Mat, l.length = m →
    (∀ X ∈ l, X = (P q)^r ∨ X = (Q q)^r) → Bound 4 l.prod := by
  let ε := 1 / (4*((m:ℝ)+1))
  have he : 0<ε := by dsimp [ε]; positivity
  have hε : 4*ε*m ≤ 1 := by
    have ha : 4*ε*((m:ℝ)+1) = 1 := by
      dsimp [ε]
      field_simp
    linarith
  obtain ⟨r,hr,hp,hq₁⟩ := both_near q hq hq' he
  refine ⟨r,hr,?_⟩
  intro l hl hh
  have hs := short_product m ε he hε l hl.le (by
    intro X hx
    rcases hh X hx with rfl|rfl
    · exact hp
    · exact hq₁)
  have hy := sadd hs sone
  rw [sub_add_cancel, hl] at hy
  intro i j
  norm_num
  linarith [hy i j]

end LU
