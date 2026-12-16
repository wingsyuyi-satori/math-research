module

public import PaperIITuples

@[expose] public section

/-!
# Actual signed shear products and the integral block inequality

Counting takes place on the raw tuples of exponents. The first identity
also holds when M is zero or one. The local product and the weighted
bound use the hypothesis M ≥ 2.
-/
namespace PaperII.Blocks
open LU Columns Residues Finset
open scoped Classical
noncomputable section

variable {s t M u R z : ℕ} {q β b y : ℝ}

def count (s t M : ℕ) (o : Bool) : ℕ :=
  #(integral s t o (uniform (t^M)) (uniform (t^M)) M)

def probability (s t M : ℕ) (o : Bool) : ℝ :=
  (count s t M o : ℝ)/((t:ℝ)^M)^(2*M)

theorem product_uniform (D : ℕ) (ps : Pairs) :
    product (uniform D) (uniform D) ps = ((D:ℝ)⁻¹)^(2*ps.length) := by
  induction ps with
  | nil => simp [product]
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    rw [product,ih,List.length_cons,Nat.mul_succ,pow_add,pow_two]
    exact mul_comm _ _

theorem probability_eq (ht : 0 < t) (hc : t.Coprime s) (M : ℕ) (o : Bool) :
    probability s t M o = prob (t^M) (t^M) t (2*M) idBlock := by
  have he := weighted_sum s t M ht o (uniform (t^M)) (uniform (t^M))
  rw [mass_uniform ht hc] at he
  refine Eq.trans ?_ he
  have h : ∀ ps ∈ integral s t o (uniform (t^M)) (uniform (t^M)) M,
      product (uniform (t^M)) (uniform (t^M)) ps = ((t:ℝ)^M)⁻¹ ^ (2*M) := by
    intro ps hp
    rw [product_uniform,(tuples_iff.mp (mem_filter.mp hp).1).1,Nat.cast_pow]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,inv_pow]
  exact div_eq_mul_inv _ _

theorem exact_return (ht : 0 < t) (hc : t.Coprime s) (hM : 2 ≤ M) (o : Bool) :
    (t:ℝ)^M * probability s t M o =
      (∏ p ∈ t.primeFactors, localW p (t.factorization p) M) ∧
    1 ≤ (t:ℝ)^M * probability s t M o := by
  rw [probability_eq ht hc,← Nat.cast_pow]
  exact exact_gain ht hM

def size (q : ℝ) : Pairs → ℝ
  | [] => 1
  | (j,i)::ps => (factor 1 j * factor q i) * size q ps

theorem factor_pos (hq : 0 < q) (i : ℤ) : 0 < factor q i := by unfold factor; positivity

theorem size_pos (hq : 0 < q) (ps : Pairs) : 0 < size q ps := by
  induction ps with
  | nil => exact one_pos
  | cons p ps ih => exact mul_pos (mul_pos (factor_pos one_pos _) (factor_pos hq _)) ih

theorem product_size (hq : 0 < q) (R : ℕ) (β : ℝ) (ps : Pairs) :
    product (law 1 β R) (law q β R) ps = size q ps ^ (-1-β) := by
  induction ps with
  | nil => simp [size,product]
  | cons p ps ih =>
    obtain ⟨j,i⟩ := p
    rw [product,ih,size,Real.mul_rpow
      (mul_pos (factor_pos one_pos j) (factor_pos hq i)).le (size_pos hq ps).le,
      Real.mul_rpow (factor_pos one_pos j).le (factor_pos hq i).le]
    rfl

def family (s t M R : ℕ) (o : Bool) : Finset Pairs :=
  integral s t o (law 1 0 R) (law (s/(t:ℝ)) 0 R) M

theorem same_family (s t M R : ℕ) (o : Bool) (β : ℝ) :
    family s t M R o = integral s t o (law 1 β R) (law (s/(t:ℝ)) β R) M := by
  ext ps
  simp only [family,integral,mem_filter,tuples_iff,law]

theorem block_mass (ht : 0 < t) (hs : 0 < s) (hst : s < 4*t) (hc : t.Coprime s)
    (hM : 2 ≤ M) (hu : t ≤ 2^u) (hz : 0 < z) (hy : y < 1)
    (hz' : b+4*u+6 ≤ (z:ℝ)*y) (hR : 1 ≤ (4:ℝ)^R*(1-y)^z)
    (hbp : 0 ≤ b) (hbmin : (s:ℝ)^M ≤ b^(2*M)*Dval t M) (o : Bool) :
    1 ≤ ∑ ps ∈ family s t M R o, size (s/(t:ℝ)) ps ^ (-1-2/(z:ℝ)) := by
  have h := block_one ht hs hst hc hM (by positivity) hbp (tail_bound ht hu hz hy hz' hR) hbmin
  rw [← weighted_sum _ _ _ ht o] at h
  rw [same_family s t M R o (2/z)]
  simp_rw [product_size (by positivity : 0 < (s:ℝ)/t)] at h
  exact h

end
end PaperII.Blocks
