import SignedNL.Global
import SignedNL.ArchForms

/-! The scalar correction summed over all positive prime powers.
In reciprocal frequency x, the second slot is evaluated at r*x. -/
namespace SignedNL
open Real MeasureTheory Set
noncomputable section

def Cell.overlap (r : ℝ) (i j : Cell) :=
  i.b*j.b * ∫ x : ℝ, ({x : ℝ | x ∈ Ioc i.l i.h ∧ r*x ∈ Ioc j.l j.h} : Set ℝ).indicator 1 x

theorem Cell.overlap_eq {r : ℝ} (hr : 0 < r) (i j : Cell) :
    Cell.overlap r i j = Cell.contact r i j := by
  have eq : {x : ℝ | x ∈ Ioc i.l i.h ∧ r*x ∈ Ioc j.l j.h} =
      Ioc (max i.l (j.l/r)) (min i.h (j.h/r)) := by
    ext x
    simp only [mem_ofPred_eq,mem_Ioc,max_lt_iff,le_min_iff,div_lt_iff₀ hr,le_div_iff₀ hr,
      mul_comm r x]
    tauto
  rw [overlap,eq,integral_indicator_one measurableSet_Ioc,Real.volume_real_Ioc,contact,max_comm]

namespace Profile

def scalarAt (a : Profile) (p : ℕ) :=
  ∑' k : ℕ, Cell.pairs (Cell.overlap ((p:ℝ)^(k+1))) a.cells

theorem scalar_terms (a : Profile) {p : ℕ} (hp : p.Prime) :
    a.scalarAt p =
      (if p=2 then Cell.pairs (Cell.contact 2) a.cells + Cell.pairs (Cell.contact 4) a.cells else 0) +
      (if p=3 then Cell.pairs (Cell.contact 3) a.cells else 0) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0:ℝ) < p := by linarith
  have he (k : ℕ) : Cell.pairs (Cell.overlap ((p:ℝ)^(k+1))) a.cells =
      Cell.pairs (Cell.contact ((p:ℝ)^(k+1))) a.cells :=
    Cell.pairs_congr a.cells fun i _ j _ => Cell.overlap_eq (by positivity) i j
  have vanish (k : ℕ) (hk : k ∉ Finset.range 2) :
      Cell.pairs (Cell.overlap ((p:ℝ)^(k+1))) a.cells = 0 := by
    rw [he]
    apply a.no_contacts
    rw [Finset.mem_range] at hk
    calc
      (5:ℝ) ≤ 2^3 := by norm_num
      _ ≤ (p:ℝ)^3 := by gcongr
      _ ≤ (p:ℝ)^(k+1) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [scalarAt,tsum_eq_sum vanish]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,he,pow_one]
  by_cases h : p=2
  · subst p; norm_num
  by_cases g : p=3
  · subst p
    norm_num
    exact a.no_contacts (by norm_num)
  have h4 : p ≠ 4 := by intro z; subst p; exact (by decide : ¬Nat.Prime 4) hp
  have h5 : 5 ≤ (p:ℝ) := by exact_mod_cast (show 5 ≤ p by have := hp.two_le; omega)
  rw [a.no_contacts h5, a.no_contacts (show 5 ≤ (p:ℝ)^(1+1) by norm_num; nlinarith)]
  simp [h,g]

theorem scalar_total (a : Profile) {S : Finset ℕ} {q : Places}
    (hs : ∀ p ∈ S, Nat.Prime p) (ht : 2 ∈ S) (hr : 3 ∈ S) (hq : Normalized S q) :
    volumeSum S q (fun p _ => a.scalarAt p) = a.contacts := by
  unfold volumeSum
  rw [Finset.sum_congr (s₂:=S) (g:=fun p =>
      ((if p=2 then Cell.pairs (Cell.contact 2) a.cells + Cell.pairs (Cell.contact 4) a.cells else 0) +
      (if p=3 then Cell.pairs (Cell.contact 3) a.cells else 0)) * log p) rfl (by
    intro p hp
    rw [← Finset.sum_mul,hq p hp,one_mul,a.scalar_terms (hs p hp)])]
  simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
  simp [ht,hr,contacts]
  ring

end Profile
end
end SignedNL
