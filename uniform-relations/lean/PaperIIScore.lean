module

public import PaperIILayers
public import PaperIIGrowth

@[expose] public section

/-!
# Scaled probabilities for products of F(x)

Each letter is independent and uniform in [0,N). The target is divisibility
of every entry by D. During a local recursion D decreases but N stays fixed.
-/
namespace PaperII.Columns
open Finset Paths
open scoped Classical
noncomputable section

def prob (N D : ℕ) (t : ℤ) : ℕ → Block → ℝ
  | 0, G => if Divides D G then 1 else 0
  | n+1, G => (N:ℝ)⁻¹ * ∑ x ∈ range N, prob N D t n (G.push t x)

def gain (P N : ℕ) (t : ℤ) (m n : ℕ) (G : Block) : ℝ :=
  (P:ℝ)^m * prob (P^N) (P^m) t n G

variable {P N m n r e h : ℕ} {g : Block} {t : ℤ}

theorem prob_scale (a D N : ℕ) (ha : a ≠ 0) (t : ℤ) (n : ℕ) (G : Block) :
    prob N (a*D) t n (G.scale a) = prob N D t n G := by
  induction n generalizing G with
  | zero =>
    have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast ha
    have he : Divides (↑(a*D:ℕ)) (G.scale a) = Divides D G := by
      simp only [Divides,Block.scale,Nat.cast_mul,mul_dvd_mul_iff_left ha']
    simp only [prob,he]
  | succ n ih =>
    simp only [prob,push_scale,ih]

theorem gain_scale (hp : P.Prime) (hr : r ≤ m) (N : ℕ) (t : ℤ) (n : ℕ) (G : Block) :
    gain P N t m n (G.scale ((P:ℤ)^r)) = (P:ℝ)^r * gain P N t (m-r) n G := by
  have he (R : Type) [Monoid R] (p : R) : p^m = p^r*p^(m-r) := by
    rw [← pow_add,Nat.add_sub_of_le hr]
  rw [gain,gain,he ℝ,he ℕ,← Nat.cast_pow (α := ℤ),prob_scale _ _ _ (pow_ne_zero _ hp.ne_zero),mul_assoc]

theorem gain_next (hp : P.Prime) (N : ℕ) (t : ℤ) (m n : ℕ) (G : Block) :
    (P:ℝ)^N * gain P N t m (n+1) G =
      ∑ x ∈ range (P^N), gain P N t m n (G.push t x) := by
  have hn : (P:ℝ)^N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  simp only [gain,prob,Nat.cast_pow,← Finset.mul_sum]
  rw [mul_left_comm,mul_inv_cancel_left₀ hn]

theorem gain_zero (hg : Good P h g) (hm : h = 2*m) :
    gain P N t m 0 g = W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ 0 h := by
  subst h
  by_cases hm : m = 0
  · simp [gain,prob,hm,Divides]
  have hc : (P:ℤ) ∣ ↑(P^m:ℕ) := by
    rw [Nat.cast_pow]
    exact dvd_pow_self _ hm
  have hd : ¬Divides ↑(P^m:ℕ) g :=
    fun hd => hg.first ⟨hc.trans hd.1,hc.trans hd.2.2.1⟩
  rw [Nat.cast_pow] at hd
  simp [gain,prob,hd,hm]

theorem sum_gain_constant (F : ℕ → ℝ) (A : Finset ℕ) (w : ℝ)
    (he : ∀ x ∈ A, F x = w) : ∑ x ∈ A, F x = (#A:ℝ)*w := by
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem gain_base (hp : P.Prime) (hg : Good P h g) (ht : Exact P e t)
    (hm : h+e = 2*m) {x : ℤ} (hx : Hit P (e+1) g x) :
    gain P N t m 0 (g.push t x) = 0 := by
  have hd := unfinished (Nat.prime_iff_prime_int.mp hp) ht hg hx hm
  simp [gain,prob,hd]

end
end PaperII.Columns
