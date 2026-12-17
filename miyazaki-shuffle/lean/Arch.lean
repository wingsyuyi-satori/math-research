import Credits
noncomputable section
namespace Shuffle.THL
open Real
set_option maxHeartbeats 1000000
lemma arch_bound {a t z n b c r : ℝ}
    (ha : 0 < a) (hn : 1 < n) (small : n*a ≤ 1)
    (ht : t^3 = a^2) (hz : 0 < z) (cubic : z^3 = 4-2*a+3*t*z)
    (hb : 0 < b) (hb3 : 1 ≤ n^2*b^3) (hc : 0 < c)
    (hc3 : 4+3*b*c < c^3) (hc2 : b < c^2)
    (cap : log c/2 + 0.1527/(n-1) < r) :
    log z / 2 - 0.1527 * log (1-a) < r := by
  have na : 0 < n := by linarith
  have u : 0 < 1-a := by nlinarith
  have tb : t ≤ b := by
    by_contra! big
    have pos : 0 < t := hb.trans big
    have h : b^3 < t^3 := pow_lt_pow_left₀ big hb.le (by decide)
    have h' := mul_lt_mul_of_pos_left h (sq_pos_of_pos na)
    rw [ht, ← mul_pow] at h'
    nlinarith [mul_pos na ha]
  have zc : z < c := by
    by_contra! large
    have diff : 0 ≤ (z-c)*(z^2+z*c+c^2-3*b) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right large hc.le]
    nlinarith [mul_le_mul_of_nonneg_right tb hz.le]
  have j : 1/(1-a) ≤ n/(n-1) := by
    rw [div_le_div_iff₀ u (by linarith)]
    nlinarith
  have v := one_sub_inv_le_log_of_pos u
  rw [one_div] at j
  have k : n/(n-1) = 1+1/(n-1) := by
    have hn' : n-1 ≠ 0 := by linarith
    field_simp
    <;> ring
  rw [k] at j
  rw [show (0.1527:ℝ)/(n-1) = 0.1527*(1/(n-1)) by ring] at cap
  linarith only [cap,j,v,log_lt_log hz zc]

lemma cap125 : log 1.613/2 + (0.1527:ℝ)/(125-1) < 0.2405 := by
  have j := (abs_le.mp (abs_log_sub_add_sum_range_le
    (show |(1:ℝ)-1.0616| < 1 by norm_num) 5)).2
  rw [show (1:ℝ)-(1-1.0616)=1.0616 by norm_num] at j
  have k := log_lt_log (by norm_num : (0:ℝ) < 1.613)
    (show (1.613:ℝ) < 1.0616^8 by norm_num)
  rw [log_pow] at k
  norm_num [Finset.sum_range_succ] at j k ⊢
  linarith
lemma cap17 : log 1.591/2 + (0.1527:ℝ)/(131072-1) < 0.2331 := by
  have j := (abs_le.mp (abs_log_sub_add_sum_range_le
    (show |(1:ℝ)-1.0598| < 1 by norm_num) 5)).2
  rw [show (1:ℝ)-(1-1.0598)=1.0598 by norm_num] at j
  have k := log_lt_log (by norm_num : (0:ℝ) < 1.591)
    (show (1.591:ℝ) < 1.0598^8 by norm_num)
  rw [log_pow] at k
  norm_num [Finset.sum_range_succ] at j k ⊢
  linarith

-- External comparison with the exact cubic of Proposition 4.3.
def CubicComparison : Prop :=
  ∀ X Y D : ℕ, 0 < X → 0 < Y → 0 < D →
  X.Coprime Y → X.Coprime D → Y.Coprime D →
  (X=Y+D ∨ Y=X+D) → D ≤ min X Y →
  2 ∈ Relevant X Y D → 3 ∈ Relevant X Y D →
  ∀ g : ℕ → ℝ,
  (∀ p ∈ X.primeFactors, AtB (gain s₀) p (X.factorization p) (g p)) →
  (∀ p ∈ Y.primeFactors, AtC (gain s₁) p (Y.factorization p) (g p)) →
  (∀ p ∈ D.primeFactors, AtA p (D.factorization p) (g p)) →
  let a := (D : ℝ) / (max X Y : ℕ)
  ∃ t z : ℝ, t^3 = a^2 ∧ 0 < z ∧ z^3 = 4-2*a+3*t*z ∧
    (∑ p ∈ Relevant X Y D, g p * log p) <
    log (max X Y : ℕ) / 6 + log z/2 + log 3 / 4 - 0.371

theorem from_cubic (H : CubicComparison) : DihedralInput := by
  apply from_comparison
  intro X Y D hx hy hd hxy hxd hyd e mn size two three g bx cy ad
  obtain ⟨t,z,ht,hz,eq,f⟩ := H X Y D hx hy hd hxy hxd hyd e mn two three g bx cy ad
  refine ⟨log z/2,f,?_⟩
  have hm : (0:ℝ) < (max X Y : ℕ) := by exact_mod_cast (show 0 < max X Y by omega)
  have ha : 0 < (D:ℝ)/(max X Y : ℕ) := by positivity
  have rel : (min X Y : ℕ) + D = max X Y := by omega
  have er : ((min X Y : ℕ) : ℝ) / (max X Y : ℕ) = 1 - (D:ℝ)/(max X Y : ℕ) := by
    field_simp
    linarith [show ((min X Y : ℕ) : ℝ)+D = (max X Y : ℕ) by exact_mod_cast rel]
  rw [er]
  unfold arch
  split
  · rename_i small
    have w : (131072:ℝ)*((D:ℝ)/(max X Y : ℕ)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ hm,one_mul]; exact_mod_cast small
    exact arch_bound (b:=0.0047) ha (by norm_num) w ht hz eq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cap17
  · have w : (125:ℝ)*((D:ℝ)/(max X Y : ℕ)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ hm,one_mul]; exact_mod_cast size
    exact arch_bound (b:=0.04) ha (by norm_num) w ht hz eq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cap125
#print axioms Shuffle.THL.from_cubic
end Shuffle.THL
