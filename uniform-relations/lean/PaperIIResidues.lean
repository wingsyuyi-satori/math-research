module

public import PaperIIProgression

@[expose] public section
/-! The two signs contribute equally after changing the target residue. -/
namespace PaperII.Residues
open Finset Columns
noncomputable section

variable {T R : ℕ} {ρ β b : ℝ}

theorem signs (hρ : 0 < ρ) (β : ℝ) (T R : ℕ) (v : ℤ) :
    classSum (choices ρ R) (weight ρ β) T v =
      classSum (positives ρ R) (weight ρ β) T v +
      classSum (positives ρ R) (weight ρ β) T (-v) := by
  have hd : Disjoint (positives ρ R) ((positives ρ R).image fun i => -i) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hm,rfl⟩ := mem_image.mp hy
    have h1 : 0 < -y := positives_pos hρ (R := R) (i := -y) hx
    have h2 : 0 < y := positives_pos hρ (R := R) (i := y) hm
    omega
  have he : {i ∈ (positives ρ R).image (fun j => -j) | i ≡ v [ZMOD T]} =
      {i ∈ positives ρ R | i ≡ -v [ZMOD T]}.image (fun j => -j) := by
    ext i
    rw [mem_filter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hv⟩
      exact ⟨j,mem_filter.mpr ⟨hj,by simpa using hv.neg⟩,rfl⟩
    rintro ⟨j,hj,rfl⟩
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact ⟨⟨j,h1,rfl⟩,by simpa using h2.neg⟩
  unfold classSum choices
  rw [filter_union,sum_union (hd.mono (filter_subset _ _) (filter_subset _ _)),he,
    sum_image (neg_injective.injOn)]
  simp [weight,factor]

theorem residue_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 4) (hb : 0 < β)
    (hT : 0 < T) (h : b*β ≤ 2*tail T R β) :
    Lower (choices ρ R) (weight ρ β) T (b/ρ) := by
  intro v
  rw [signs hρ]
  have h1 := one_side hρ hρ' hb hT R v
  have h2 := one_side hρ hρ' hb hT R (-v)
  rw [div_le_iff₀ (by positivity),div_le_iff₀ hρ]
  apply le_of_mul_le_mul_right _ hb
  linarith only [h,h1,h2]

theorem dominates (hρ : 0 < ρ) (hρ' : ρ ≤ 4) (hb : 0 < β) (hT : 0 < T)
    (hbp : 0 ≤ b) (h : b*β ≤ 2*tail T R β) :
    (law ρ β R).Dominates T (b/ρ) :=
  ⟨div_nonneg hbp hρ.le,fun x _ => weight_nonneg hρ β x,residue_bound hρ hρ' hb hT h⟩

theorem block_bound {t s M : ℕ} (ht : 0 < t) (hs : 0 < s) (hst : s < 4*t)
    (hc : t.Coprime s) (hM : 2 ≤ M) (hb : 0 < β)
    (hbp : 0 ≤ b) (h : b*β ≤ 2*tail (t^2) R β) :
    Dval t M * (b^2/(s:ℝ))^M ≤
      mass t M s (law 1 β R) (law (s/(t:ℝ)) β R) M idBlock := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hq : (s:ℝ)/t ≤ 4 := (div_le_iff₀ ht').mpr (by exact_mod_cast hst.le)
  have h1 := dominates (ρ := 1) (by norm_num) (by norm_num) hb (by positivity) hbp h
  have h2 := dominates (by positivity) hq hb (by positivity) hbp h
  have he : b/1 * (b/(s/(t:ℝ))) / t = b^2/(s:ℝ) := by
    have hs' : (0:ℝ) < s := by exact_mod_cast hs
    field_simp
  rw [← he]
  exact mass_initial ht hM hc h1 h2

theorem block_one {t s M : ℕ} (ht : 0 < t) (hs : 0 < s) (hst : s < 4*t)
    (hc : t.Coprime s) (hM : 2 ≤ M) (hb : 0 < β)
    (hbp : 0 ≤ b) (h : b*β ≤ 2*tail (t^2) R β)
    (hbmin : (s:ℝ)^M ≤ b^(2*M)*Dval t M) :
    1 ≤ mass t M s (law 1 β R) (law (s/(t:ℝ)) β R) M idBlock := by
  apply le_trans _ (block_bound ht hs hst hc hM hb hbp h)
  rw [div_pow,← pow_mul,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_comm]
  exact hbmin

end
end PaperII.Residues
