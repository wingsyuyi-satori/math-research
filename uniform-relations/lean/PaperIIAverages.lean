module

public import PaperIICompletion

@[expose] public section

/-!
# Weighted residue averages with a unit multiplier

The modulus of the weight test can be much smaller than the number
of residues used in the original probability space.
-/
namespace PaperII.Columns
open Finset
open scoped Classical
noncomputable section

variable {T D s : ℕ} {a : ℝ} {F : ℤ → ℝ} {S : Finset ℤ} {w : ℤ → ℝ}

def Period (T : ℕ) (F : ℤ → ℝ) : Prop :=
  ∀ x y, x ≡ y [ZMOD T] → F x = F y

def classSum (S : Finset ℤ) (w : ℤ → ℝ) (T : ℕ) (v : ℤ) : ℝ :=
  ∑ x ∈ S with x ≡ v [ZMOD T], w x

def Lower (S : Finset ℤ) (w : ℤ → ℝ) (T : ℕ) (a : ℝ) : Prop :=
  ∀ v : ℤ, a / T ≤ classSum S w T v

theorem period_shift (hF : Period T F) (s : ℕ) :
    Period T (fun x => F (s*x)) :=
  fun _ _ h => hF _ _ (h.mul_left _)

theorem split_classes (hT : 0 < T) (hF : Period T F) (S : Finset ℤ) (w : ℤ → ℝ) :
    (∑ x ∈ S, w x * F x) =
      ∑ v ∈ range T, classSum S w T v * F v := by
  let r (x : ℤ) := (x%T).toNat
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hr (x : ℤ) : (r x : ℤ) = x%T := Int.toNat_of_nonneg (Int.emod_nonneg _ ht.ne')
  have hr' (x) (_ : x ∈ S) : r x ∈ range T := by
    rw [mem_range]
    have := hr x
    have := Int.emod_lt_of_pos x ht
    omega
  rw [← sum_fiberwise_of_maps_to hr']
  apply sum_congr rfl
  intro v hv
  have he : {x ∈ S | r x = v} = {x ∈ S | x ≡ (v:ℤ) [ZMOD T]} := by
    have hv' : (v:ℤ) < T := by exact_mod_cast mem_range.mp hv
    ext x
    rw [mem_filter,mem_filter,← Int.natCast_inj (m := r x),hr,Int.ModEq,
      Int.emod_eq_of_lt (Int.natCast_nonneg v) hv']
  rw [he,classSum,Finset.sum_mul]
  exact sum_congr rfl fun x hx => congrArg _ (hF x _ (mem_filter.mp hx).2)

theorem permute_classes (hT : 0 < T) (hs : T.Coprime s) (hF : Period T F) :
    (∑ i ∈ range T, F ((s:ℤ)*i)) = ∑ i ∈ range T, F i := by
  let u := fun i : ℕ => s*i%T
  have hi : Set.InjOn u ↑(range T) := by
    intro x hx y hy h
    have h' : s*x ≡ s*y [MOD T] := h
    exact (Nat.ModEq.cancel_left_of_coprime hs h').eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hu : (range T).image u = range T := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hT)
    rw [card_image_iff.mpr hi]
  have h := sum_image (f := fun i : ℕ => F i) hi
  rw [hu] at h
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro i _
  apply hF
  rw [← Nat.cast_mul]
  exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _).symm

theorem uniform_sum (hT : 0 < T) (hF : Period T F) (k : ℕ) :
    (∑ x ∈ range (T*k), F x) = (k:ℝ)*∑ v ∈ range T, F v := by
  have hr (x) (_ : x ∈ range (T*k)) : x%T ∈ range T := mem_range.mpr (Nat.mod_lt _ hT)
  rw [← sum_fiberwise_of_maps_to hr,Finset.mul_sum]
  apply sum_congr rfl
  intro v hv
  have he : {x ∈ range (T*k) | x%T = v} =
      {x ∈ range (T*k) | (T:ℤ) ∣ ((x:ℕ):ℤ)-(v:ℤ)} := by
    ext x
    rw [mem_filter,mem_filter,← Nat.modEq_iff_dvd,Nat.ModEq,
      Nat.mod_eq_of_lt (mem_range.mp hv),eq_comm (a := v)]
  rw [he]
  conv_rhs => rw [← card_residue_mul T k hT v]
  apply sum_gain_constant
  intro x hx
  exact hF _ _ (Int.modEq_iff_dvd.mpr (mem_filter.mp hx).2).symm

theorem uniform_average (hT : 0 < T) (hD : 0 < D) (hTD : T ∣ D)
    (hF : Period T F) :
    (D:ℝ)⁻¹ * (∑ x ∈ range D, F x) = (T:ℝ)⁻¹ * ∑ v ∈ range T, F v := by
  obtain ⟨k,rfl⟩ := hTD
  have hk : (k:ℝ) ≠ 0 := by
    have h : k ≠ 0 := by intro h; simp [h] at hD
    exact_mod_cast h
  rw [uniform_sum hT hF,Nat.cast_mul,mul_inv_rev,mul_comm (k:ℝ)⁻¹,
    mul_assoc,inv_mul_cancel_left₀ hk]

theorem average_lower (hT : 0 < T) (hD : 0 < D) (hTD : T ∣ D)
    (hs : T.Coprime s) (hF : Period T F) (hn : ∀ x, 0 ≤ F x)
    (hw : Lower S w T a) :
    a*((D:ℝ)⁻¹ * (∑ x ∈ range D, F x)) ≤ ∑ x ∈ S, w x * F (s*x) := by
  rw [uniform_average hT hD hTD hF,← permute_classes hT hs hF,← mul_assoc,
    ← div_eq_mul_inv,Finset.mul_sum,split_classes hT (period_shift hF s)]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hn _)

end
end PaperII.Columns
