module

public import PaperIIMass
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Residue lower bounds by a discrete primitive

The elementary inequality log(1+u) ≤ u provides the left endpoint
Riemann bound, with the same constants as the integral in Paper II.
-/
namespace PaperII.Residues
open Finset Columns
noncomputable section
variable {β x d ρ a b : ℝ}

theorem primitive_step (hx : 0 < x) (hd : 0 < d) (hb : 0 < β) :
    x^(-β) - (x+d)^(-β) ≤ β*d*x^(-1-β) := by
  have hpos : 0 < 1+d/x := by positivity
  have hlog : Real.log (1+d/x) ≤ d/x := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hlow : 1-(1+d/x)^(-β) ≤ β*(d/x) := by
    rw [Real.rpow_def_of_pos hpos]
    nlinarith [Real.add_one_le_exp (Real.log (1+d/x)* -β)]
  calc
    _ = x^(-β)*(1-(1+d/x)^(-β)) := by
      have he : x+d = x*(1+d/x) := by field_simp
      rw [he,Real.mul_rpow hx.le hpos.le]
      ring
    _ ≤ x^(-β)*(β*(d/x)) := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by
      rw [show -1-β = -β+(-1) by ring,Real.rpow_add hx,Real.rpow_neg_one]
      ring

theorem telescope (hx : 0 < x) (hd : 0 < d) (hb : 0 < β)
    (k : ℕ) (ha : x ≤ a) (hb' : 0 < b) (hk : b ≤ x+k*d) :
    a^(-β)-b^(-β) ≤ β*d*∑ i ∈ range k, (x+i*d)^(-1-β) := by
  have ha' := Real.rpow_le_rpow_of_nonpos hx ha (neg_nonpos.mpr hb.le)
  have hu := Real.rpow_le_rpow_of_nonpos hb' hk (neg_nonpos.mpr hb.le)
  apply (sub_le_sub ha' hu).trans
  let f := fun i : ℕ => (x+i*d)^(-β)
  have hf := sum_range_sub' f k
  have he : f 0 = x^(-β) := by simp [f]
  rw [he] at hf
  rw [← hf,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  unfold f
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
  exact primitive_step (by positivity) hd hb

def cutoff (ρ : ℝ) : ℕ := ⌈1/ρ⌉₊

theorem cutoff_pos (hρ : 0 < ρ) : 0 < cutoff ρ := Nat.ceil_pos.mpr (by positivity)

theorem cutoff_bounds (hρ : 0 < ρ) : 1 ≤ ρ*cutoff ρ ∧ ρ*(cutoff ρ-1) < 1 := by
  have h : 0 < 1/ρ := by positivity
  rw [mul_comm,mul_comm ρ,← div_le_iff₀ hρ,← lt_div_iff₀ hρ]
  exact ⟨Nat.le_ceil _,sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one h.le)⟩

def factor (ρ : ℝ) (i : ℤ) := 1+ρ*(i.natAbs:ℝ)
def weight (ρ β : ℝ) (i : ℤ) := (factor ρ i)^(-1-β)
def tail (T R : ℕ) (β : ℝ) : ℝ := (2+4*(T:ℝ))^(-β)-((2:ℝ)^R)^(-β)

def positives (ρ : ℝ) (R : ℕ) : Finset ℤ :=
  (Ico (cutoff ρ) (cutoff ρ*2^R)).image fun i : ℕ => (i:ℤ)

def choices (ρ : ℝ) (R : ℕ) : Finset ℤ :=
  positives ρ R ∪ (positives ρ R).image (fun i => -i)

def law (ρ β : ℝ) (R : ℕ) : Law := ⟨choices ρ R,weight ρ β⟩

theorem weight_nonneg (hρ : 0 < ρ) (β : ℝ) (i : ℤ) : 0 ≤ weight ρ β i := by
  unfold weight factor
  positivity

theorem mem_positives {i : ℕ} {R : ℕ} :
    (i:ℤ) ∈ positives ρ R ↔ cutoff ρ ≤ i ∧ i < cutoff ρ*2^R := by
  simp [positives]

theorem positives_pos (hρ : 0 < ρ) {i : ℤ} {R : ℕ}
    (hi : i ∈ positives ρ R) : 0 < i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact_mod_cast (cutoff_pos hρ).trans_le (mem_Ico.mp hx).1

end
end PaperII.Residues
