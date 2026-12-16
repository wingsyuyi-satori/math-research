module

public import PaperIITelescope

@[expose] public section
/-! One sign of a prescribed congruence class. -/
namespace PaperII.Residues
open Finset Columns
noncomputable section

variable {T R m x : ℕ} {β ρ : ℝ}

theorem first_residue (hT : 0 < T) (m : ℕ) (v : ℤ) :
    ∃ x : ℕ, m ≤ x ∧ x < m+T ∧ (x:ℤ) ≡ v [ZMOD T] := by
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  let a := (v-m) % T
  have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (Int.emod_nonneg _ ht.ne')
  have halt : a < T := Int.emod_lt_of_pos _ ht
  refine ⟨m+a.toNat,by omega,by omega,?_⟩
  rw [Nat.cast_add,ha]
  have he : a ≡ v-m [ZMOD T] := Int.emod_emod _ _
  simpa using (Int.ModEq.refl (n := T) (m:ℤ)).add he

theorem last_residue (hT : 0 < T) (x y : ℕ) :
    ∃ k : ℕ, y ≤ x+k*T ∧ ∀ j < k, x+j*T < y := by
  have h : ∃ k : ℕ, y ≤ x+k*T := ⟨y, by nlinarith⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hj => lt_of_not_ge (Nat.find_min h hj)⟩

theorem progression_estimate (hρ : 0 < ρ) (hρ' : ρ ≤ 4) (hb : 0 < β)
    (hT : 0 < T) (hx : x < cutoff ρ+T) {k : ℕ}
    (hk : cutoff ρ*2^R ≤ x+k*T) :
    tail T R β ≤ β*(ρ*T)*∑ j ∈ range k, weight ρ β (↑(x+j*T:ℕ)) := by
  have ha : 1+ρ*x ≤ 2+4*(T:ℝ) := by
    have hx' : (x:ℝ)+1 ≤ (cutoff ρ:ℝ)+T := by exact_mod_cast hx
    nlinarith [(cutoff_bounds hρ).2,mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg T)]
  have he : (2:ℝ)^R ≤ (1+ρ*x)+k*(ρ*T) := by
    have hk' : (cutoff ρ:ℝ)*2^R ≤ (x:ℝ)+k*T := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left hk' hρ.le,
      mul_le_mul_of_nonneg_right (cutoff_bounds hρ).1 (show (0:ℝ) ≤ 2^R by positivity)]
  apply (telescope (by positivity) (by positivity) hb k ha (by positivity) he).trans
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [weight,factor,Int.natAbs_natCast]
  simp only [Nat.cast_add,Nat.cast_mul]
  congr 1
  ring

theorem one_side (hρ : 0 < ρ) (hρ' : ρ ≤ 4) (hb : 0 < β)
    (hT : 0 < T) (R : ℕ) (v : ℤ) :
    tail T R β ≤ β*(ρ*T)*classSum (positives ρ R) (weight ρ β) T v := by
  obtain ⟨x,hx,hx',hv⟩ := first_residue hT (cutoff ρ) v
  obtain ⟨k,hk,hl⟩ := last_residue hT x (cutoff ρ*2^R)
  apply (progression_estimate hρ hρ' hb hT hx' hk).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let u (i : ℕ) : ℤ := ↑(x+i*T:ℕ)
  have hi : Function.Injective u := by
    intro i j hij
    have h := Nat.add_left_cancel (Int.natCast_inj.mp hij)
    exact Nat.eq_of_mul_eq_mul_right hT h
  have hs : (range k).image u ⊆ {i ∈ positives ρ R | i ≡ v [ZMOD T]} := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨mem_positives.mpr ⟨by omega,hl _ (mem_range.mp hj)⟩,?_⟩
    apply Int.ModEq.trans _ hv
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    unfold u
    rw [Nat.cast_add,Nat.cast_mul,add_sub_cancel_left]
    exact dvd_mul_left _ _
  rw [classSum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => weight_nonneg hρ β i))
  rw [sum_image hi.injOn]

end
end PaperII.Residues
