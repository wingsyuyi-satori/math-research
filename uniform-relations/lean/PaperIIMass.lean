module

public import PaperIIAverages

@[expose] public section

/-! A lower bound and the uniform identity for pairs of actual exponents. -/
namespace PaperII.Columns
open Finset
open scoped Classical
noncomputable section

structure Law where
  choices : Finset ℤ
  weight : ℤ → ℝ

def Law.Dominates (L : Law) (T : ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ (∀ x ∈ L.choices, 0 ≤ L.weight x) ∧ Lower L.choices L.weight T a

def Law.step (L : Law) (t s : ℕ) (f : Block → ℝ) (g : Block) : ℝ :=
  ∑ x ∈ L.choices, L.weight x * f (g.push t (s*x))

def finish (t M n : ℕ) (g : Block) : ℝ := prob (t^M) (t^M) t n g

def mass (t M s : ℕ) (B A : Law) : ℕ → Block → ℝ
  | 0, g => finish t M 0 g
  | k+1, g => B.step t 1 (A.step t s (mass t M s B A k)) g

variable {s t M n : ℕ} {g : Block} {a b c : ℝ} {B A L : Law}

theorem Law.comparison (ht : 0 < t) (hM : 2 ≤ M) (hs : t.Coprime s)
    (hL : L.Dominates (t^2) a)
    (hg : Budget t M (n+1) g) :
    a*finish t M (n+1) g ≤ L.step t s (finish t M n) g := by
  let F := fun x : ℤ => finish t M n (g.push t x)
  have hp : Period (t^2) F := by
    intro x y h
    rw [Nat.cast_pow] at h
    exact completion_period ht hM hg h
  rw [finish,prob]
  exact average_lower (by positivity) (pow_pos ht M) (pow_dvd_pow _ hM) (hs.pow_left 2)
    hp (fun x => prob_nonneg _ _ _ _ _) hL.2.2

theorem Law.induction_step (ht : 0 < t) (hM : 2 ≤ M) (hs : t.Coprime s)
    (hL : L.Dominates (t^2) a) (hc : 0 ≤ c) {F : Block → ℝ}
    (hf : ∀ G, Budget t M n G → c*finish t M n G ≤ F G)
    (hg : Budget t M (n+1) g) :
    a*c*finish t M (n+1) g ≤ L.step t s F g := by
  rw [mul_comm a,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (Law.comparison ht hM hs hL hg) hc).trans
  rw [Law.step,Law.step,Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf _ (hg.push _)) (hL.2.1 x hx)

theorem mass_lower (ht : 0 < t) (hM : 2 ≤ M) (hs : t.Coprime s)
    (hB : B.Dominates (t^2) b) (hA : A.Dominates (t^2) a)
    (k : ℕ) (hg : Budget t M (2*k) g) :
    (b*a)^k * finish t M (2*k) g ≤ mass t M s B A k g := by
  induction k generalizing g with
  | zero => simp [mass]
  | succ k ih =>
    have hc := pow_nonneg (mul_nonneg hB.1 hA.1) k
    rw [Nat.mul_succ] at hg
    rw [mass,Nat.mul_succ,pow_succ',mul_assoc b]
    exact Law.induction_step ht hM (Nat.coprime_one_right _) hB (mul_nonneg hA.1 hc)
      (fun _ hg => Law.induction_step ht hM hs hA hc (fun _ => ih) hg) hg

theorem mass_initial (ht : 0 < t) (hM : 2 ≤ M) (hs : t.Coprime s)
    (hB : B.Dominates (t^2) b) (hA : A.Dominates (t^2) a) :
    Dval t M * (b*a/t)^M ≤ mass t M s B A M idBlock := by
  have h := mass_lower ht hM hs hB hA M (start_budget t M)
  rw [Dval,scaled,div_pow,Nat.cast_pow]
  have hne : (t:ℝ)^M ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht.ne')
  rw [mul_comm ((t:ℝ)^M),mul_assoc,mul_div_cancel₀ _ hne,mul_comm]
  exact h

def uniform (D : ℕ) : Law :=
  ⟨(range D).image (fun i : ℕ => (i:ℤ)),fun _ => (D:ℝ)⁻¹⟩

theorem uniform_step (ht : 0 < t) (hs : t.Coprime s) (M n : ℕ) (g : Block) :
    (uniform (t^M)).step t s (finish t M n) g = finish t M (n+1) g := by
  let D := t^M
  let F := fun x : ℤ => finish t M n (g.push t x)
  have hp : Period D F := fun _ _ h => ((Same.refl _ g).push h t).prob _ _ n
  have hi : Function.Injective (fun i : ℕ => (i:ℤ)) := fun _ _ h => Int.natCast_inj.mp h
  rw [Law.step,uniform]
  simp only [sum_image hi.injOn,← Finset.mul_sum]
  conv_rhs => rw [finish,prob]
  exact congrArg ((D:ℝ)⁻¹ * ·) (permute_classes (pow_pos ht M) (hs.pow_left M) hp)

theorem mass_uniform (ht : 0 < t) (hs : t.Coprime s) (M k : ℕ) :
    mass t M s (uniform (t^M)) (uniform (t^M)) k = finish t M (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext g
    rw [mass,Nat.mul_succ,ih,funext (uniform_step ht hs M (2*k))]
    exact uniform_step ht (Nat.coprime_one_right _) _ _ _

end
end PaperII.Columns
