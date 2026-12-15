module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU019
public import XU021
public import XU022
public import XU037
public import XU038
public import XUCommon

@[expose] public section

-- Source module Erdos821.P6Off.PreCauchySeparation
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

def slotPhase (D : BandData) {x : ℝ} {jstar : ℕ} (z : D.Lists x jstar)
    (nu : ProcessedIndex D x jstar → ℝ) : ℂ :=
  ∏ i, Erdos821.Blueprint.Analytic.mellin (z (processedSlot D x jstar i)).val (nu i)

theorem sum_slot_fibers {ι : Type*} [Fintype ι] (s : Finset ℕ) (p : ι → Prop) [DecidablePred p]
    (v : ι → ℕ) (w : ι → ℂ) :
    (∑ e ∈ s, ∑ z : ι, if p z ∧ v z = e then w z else 0) =
      ∑ z : ι, if p z ∧ v z ∈ s then w z else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : p z
  · simp only [hp, true_and]
    rw [Finset.sum_ite_eq]
  · simp [hp]

theorem mellin_nat_factor (u e : ℕ) (rho : ℝ) (hu : 0 < u) (he : 0 < e) (hd : e ∣ u) :
    Erdos821.Blueprint.Analytic.mellin e rho * Erdos821.Blueprint.Analytic.mellin (u/e:ℕ) rho =
      Erdos821.Blueprint.Analytic.mellin u rho := by
  have hq : 0 < u/e := Nat.div_pos (Nat.le_of_dvd hu hd) he
  have hprod : (e:ℝ)*(u/e:ℕ) = u := by exact_mod_cast Nat.mul_div_cancel' hd
  have hep : (0:ℝ) < e := by exact_mod_cast he
  have hqp : (0:ℝ) < (u/e:ℕ) := by exact_mod_cast hq
  have hlog : Real.log (u:ℝ) = Real.log (e:ℝ)+Real.log (u/e:ℕ) := by
    calc
      _ = Real.log ((e:ℝ)*(u/e:ℕ)) := congrArg Real.log hprod.symm
      _ = _ := Real.log_mul hep.ne' hqp.ne'
  unfold Erdos821.Blueprint.Analytic.mellin
  rw [← Complex.exp_add, hlog]
  congr 1
  push_cast
  ring

def slotBranchValue (D : BandData) (x : ℝ) (jstar : ℕ) (Cs K0 U V : ℝ)
    (alpha beta : ℕ → ℂ) (delta : ProcessedIndex D x jstar → Bool)
    (xi : ProcessedIndex D x jstar → ℝ) (t : ℝ) : ℂ :=
  let E := U*L x^(-K0)
  e (Real.log E*∑ i, xi i/processedScale D x jstar i)*e (-t*Real.log x)*
    pairSum U V (fun u => (factorialNormalization D x : ℂ)*
      Erdos821.Blueprint.Analytic.mellin u (2*Real.pi*t)*
        ∑ z : D.Lists x jstar,
          if D.listProduct z = groupFreePart (D.groups x) u ∧
            processedFactor D z delta ∈ Finset.Icc ⌈E*L x^(-Cs)⌉₊ ⌊E⌋₊ then
            (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℂ)*
              slotPhase D z (branchFrequency D x jstar delta xi)
          else 0) alpha beta

theorem branchSeparatedValue_eq_slotBranchValue (hsplit : SlotCoefficientSplitTask)
    (D : BandData) (x : ℝ) (jstar : ℕ) (Cs K0 U V : ℝ)
    (alpha beta : ℕ → ℂ) (delta : ProcessedIndex D x jstar → Bool)
    (xi : ProcessedIndex D x jstar → ℝ) (t : ℝ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (hdisjoint : ∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g))
    (hfree : ∀ p : ℕ, rough (W x) p → GroupFree (D.groups x) p)
    (hepos : ∀ e ∈ Finset.Icc ⌈U*L x^(-K0)*L x^(-Cs)⌉₊ ⌊U*L x^(-K0)⌋₊, 0 < e) :
    branchSeparatedValue D x jstar Cs K0 U V alpha beta delta xi t =
      slotBranchValue D x jstar Cs K0 U V alpha beta delta xi t := by
  let E := U*L x^(-K0)
  let se := Finset.Icc ⌈E*L x^(-Cs)⌉₊ ⌊E⌋₊
  let nu := branchFrequency D x jstar delta xi
  have hcoeff (u : ℕ) (hu : 0 < u) :
      (∑ e ∈ se, if e ∣ u then
        (factorialNormalization D x : ℂ)*Erdos821.Blueprint.Analytic.mellin e (2*Real.pi*t)*
          processedCoefficient D x jstar delta true nu e *
          hCoefficient D.geometry (D.groups x) x
            (Real.exp (D.c₁*D.scale x jstar)) (Real.exp (D.c₂*D.scale x jstar))
            (2*Real.pi*t) 0 (processedCoefficient D x jstar delta false nu) (u/e)
        else 0) =
      (factorialNormalization D x : ℂ)*Erdos821.Blueprint.Analytic.mellin u (2*Real.pi*t)*
        ∑ z : D.Lists x jstar,
          if D.listProduct z = groupFreePart (D.groups x) u ∧ processedFactor D z delta ∈ se then
            (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℂ)*slotPhase D z nu else 0 := by
    refine Eq.trans ?_ (congrArg
      (fun c : ℂ => (factorialNormalization D x : ℂ)*Erdos821.Blueprint.Analytic.mellin u (2*Real.pi*t)*c)
      (sum_slot_fibers se (fun z : D.Lists x jstar => D.listProduct z = groupFreePart (D.groups x) u)
      (fun z => processedFactor D z delta)
      (fun z => (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℂ)*slotPhase D z nu)))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hep : 0 < e := hepos e he
    have hs := hsplit D x jstar hj hr hdisjoint hfree delta nu u e hu hep
    change _ = (factorialNormalization D x : ℂ)*Erdos821.Blueprint.Analytic.mellin u (2*Real.pi*t)*
      (∑ z : D.Lists x jstar, if D.listProduct z = groupFreePart (D.groups x) u ∧ processedFactor D z delta = e then
        (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℂ)*
          ∏ i, Erdos821.Blueprint.Analytic.mellin (z (processedSlot D x jstar i)).val (nu i) else 0)
    rw [hs]
    by_cases hd : e ∣ u
    · simp only [if_pos hd, hCoefficient]
      have hm := mellin_nat_factor u e (2*Real.pi*t) hu hep hd
      calc
        _ = (factorialNormalization D x : ℂ)*
            (Erdos821.Blueprint.Analytic.mellin e (2*Real.pi*t)*
              Erdos821.Blueprint.Analytic.mellin (u/e:ℕ) (2*Real.pi*t))*
            (processedCoefficient D x jstar delta true nu e*
              (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) (u/e) : ℂ)*
              roughCore x (Real.exp (D.c₁*D.scale x jstar)) (Real.exp (D.c₂*D.scale x jstar)) 0
                (processedCoefficient D x jstar delta false nu) (groupFreePart (D.groups x) (u/e))) := by ring
        _ = _ := by rw [hm]
    · simp [hd]
  unfold branchSeparatedValue slotBranchValue
  dsimp only
  congr 1
  rw [separatedSum_as_pairSum _ _ _ _ _ _ _ _ hepos]
  unfold pairSum
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs with hgate
  · exact congrArg (fun c : ℂ => c*alpha m*beta n)
      (hcoeff _ (odd_shift_identity _ hgate.1 hgate.2).1)
  · rfl


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.PreCauchyIntegration
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

theorem pairSum_integral {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω)
    (U V : ℝ) (H : ℕ → Ω → ℂ) (alpha beta : ℕ → ℂ)
    (hH : ∀ u, Integrable (H u) mu) :
    pairSum U V (fun u => ∫ y, H u y ∂mu) alpha beta =
      ∫ y, pairSum U V (fun u => H u y) alpha beta ∂mu := by
  have hterm (m n : ℕ) : Integrable (fun y =>
      if Odd (m*n) ∧ 1 < m*n then H ((m*n-1)/2) y*alpha m*beta n else 0) mu := by
    split_ifs
    · exact ((hH _).mul_const _).mul_const _
    · exact integrable_zero _ _ _
  unfold pairSum
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hterm m n))]
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral_finsetSum _ (fun n _ => hterm m n)]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs
  · rw [integral_mul_const, integral_mul_const]
  · simp

theorem pairSum_const_mul (U V : ℝ) (H alpha beta : ℕ → ℂ) (c : ℂ) :
    pairSum U V (fun u => c*H u) alpha beta = c*pairSum U V H alpha beta := by
  unfold pairSum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> ring

theorem pairSum_mul_const (U V : ℝ) (H alpha beta : ℕ → ℂ) (c : ℂ) :
    pairSum U V (fun u => H u*c) alpha beta = pairSum U V H alpha beta*c := by
  simpa only [mul_comm] using pairSum_const_mul U V H alpha beta c

theorem pairSum_finsetSum {ι : Type*} (s : Finset ι) (U V : ℝ)
    (H : ι → ℕ → ℂ) (alpha beta : ℕ → ℂ) :
    pairSum U V (fun u => ∑ i ∈ s, H i u) alpha beta =
      ∑ i ∈ s, pairSum U V (H i) alpha beta := by
  unfold pairSum
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> simp

def allocationAtomPhase (D : BandData) {x : ℝ} {jstar : ℕ} (z : D.Lists x jstar)
    (E : ℝ) (delta : ProcessedIndex D x jstar → Bool) (xi : ProcessedIndex D x jstar → ℝ) : ℂ :=
  e (Real.log E*∑ i, xi i/processedScale D x jstar i)*
    slotPhase D z (branchFrequency D x jstar delta xi)

theorem allocationAtomPhase_norm (D : BandData) {x : ℝ} {jstar : ℕ} (z : D.Lists x jstar)
    (E : ℝ) (delta : ProcessedIndex D x jstar → Bool) (xi : ProcessedIndex D x jstar → ℝ) :
    ‖allocationAtomPhase D z E delta xi‖ = 1 := by
  simp only [allocationAtomPhase, slotPhase, norm_mul, norm_prod, Erdos821.S56Core.norm_e,
    Erdos821.P5Core.norm_mellin, Finset.prod_const_one, mul_one]

theorem allocationAtomPhase_continuous (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (E : ℝ) (delta : ProcessedIndex D x jstar → Bool) :
    Continuous (allocationAtomPhase D z E delta) := by
  unfold allocationAtomPhase slotPhase branchFrequency Erdos821.S56.slotFrequency e
    Erdos821.Blueprint.Analytic.mellin
  fun_prop

theorem integrable_branch_atom (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (E : ℝ) (delta : ProcessedIndex D x jstar → Bool)
    (a : Bool → ℝ → ℂ) (ha : ∀ b, Integrable (a b)) :
    Integrable (fun xi => branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
      allocationAtomPhase D z E delta xi) :=
  (branch_coefficient_integrable _ a ha delta).mul_bdd
    (allocationAtomPhase_continuous D z E delta).aestronglyMeasurable
      (Eventually.of_forall (fun xi => (allocationAtomPhase_norm D z E delta xi).le))

theorem truncatedBranch_eq_atom_integral (D : BandData) {x : ℝ} {jstar : ℕ}
    (z : D.Lists x jstar) (E : ℝ) (delta : ProcessedIndex D x jstar → Bool)
    (a : Bool → ℝ → ℂ) :
    truncatedBranch (pureIndices D x jstar).card a (L x) (Real.log E)
      (processedLog D z) (processedScale D x jstar) delta =
    ∫ xi in {xi : ProcessedIndex D x jstar → ℝ | ∀ i, ‖xi i‖ ≤ L x},
      branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
        allocationAtomPhase D z E delta xi := by
  rw [truncatedBranch]
  simp only [truncatedTransition]
  rw [truncated_branch_fourier_identity]
  apply integral_congr_ae
  filter_upwards with xi
  rw [processed_phase_mellin]
  simp only [allocationAtomPhase, slotPhase, branchFrequency, mul_assoc]

def slotFrequencyValue (D : BandData) (x : ℝ) (jstar : ℕ) (emin E : ℝ) (u : ℕ)
    (delta : ProcessedIndex D x jstar → Bool) (xi : ProcessedIndex D x jstar → ℝ) : ℂ :=
  (factorialNormalization D x*markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℝ)*
    ∑ z : D.Lists x jstar,
      if D.listProduct z = groupFreePart (D.groups x) u ∧
        processedFactor D z delta ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊ then
        allocationAtomPhase D z E delta xi else 0

theorem integrable_branch_slot (D : BandData) (x : ℝ) (jstar : ℕ) (emin E : ℝ) (u : ℕ)
    (delta : ProcessedIndex D x jstar → Bool) (a : Bool → ℝ → ℂ)
    (ha : ∀ b, Integrable (a b)) :
    Integrable (fun xi => branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
      slotFrequencyValue D x jstar emin E u delta xi) := by
  simp only [slotFrequencyValue, Finset.mul_sum, mul_ite, mul_zero]
  apply integrable_finsetSum
  intro z _
  split_ifs
  · simpa only [mul_left_comm] using (integrable_branch_atom D z E delta a ha).const_mul
      (factorialNormalization D x*markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℝ)
  · exact integrable_zero _ _ _

theorem truncatedAllocatedWeight_eq_integral (D : BandData) (x : ℝ) (jstar : ℕ)
    (emin E : ℝ) (a : Bool → ℝ → ℂ) (ha : ∀ b, Integrable (a b)) (u : ℕ) :
    truncatedAllocatedWeight D x jstar emin E a u =
      ∑ delta : ProcessedIndex D x jstar → Bool,
        ∫ xi in {xi : ProcessedIndex D x jstar → ℝ | ∀ i, ‖xi i‖ ≤ L x},
          branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
            slotFrequencyValue D x jstar emin E u delta xi := by
  let c : ℂ := (factorialNormalization D x*markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℝ)
  let P := fun (z : D.Lists x jstar) (delta : ProcessedIndex D x jstar → Bool) =>
    D.listProduct z = groupFreePart (D.groups x) u ∧ processedFactor D z delta ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊
  have hleft : truncatedAllocatedWeight D x jstar emin E a u =
      ∑ delta : ProcessedIndex D x jstar → Bool, ∑ z : D.Lists x jstar,
        if P z delta then c*truncatedBranch (pureIndices D x jstar).card a (L x) (Real.log E)
          (processedLog D z) (processedScale D x jstar) delta else 0 := by
    unfold truncatedAllocatedWeight truncatedAllocationMass
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : D.listProduct z = groupFreePart (D.groups x) u
    · simp only [hz, ite_true, Finset.mul_sum, P, true_and, mul_ite, mul_zero, c]
    · simp [hz, P]
  rw [hleft]
  apply Finset.sum_congr rfl
  intro delta _
  have hi (z : D.Lists x jstar) : Integrable (fun xi =>
      if P z delta then c*(branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
        allocationAtomPhase D z E delta xi) else 0) := by
    split_ifs
    · exact (integrable_branch_atom D z E delta a ha).const_mul c
    · exact integrable_zero _ _ _
  have hid : (fun xi => branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
        slotFrequencyValue D x jstar emin E u delta xi) =
      (fun xi => ∑ z : D.Lists x jstar, if P z delta then
        c*(branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
          allocationAtomPhase D z E delta xi) else 0) := by
    funext xi
    simp only [slotFrequencyValue, Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp only [c, P] at * <;> ring
  rw [hid, integral_finsetSum _ (fun z _ => (hi z).integrableOn)]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with hp
  · rw [integral_const_mul, ← truncatedBranch_eq_atom_integral]
  · simp

theorem cutoff_mellin_phase (x : ℝ) (u : ℕ) (t : ℝ) :
    e (-t*Real.log x)*Erdos821.Blueprint.Analytic.mellin u (2*Real.pi*t) =
      e (t*(Real.log (u:ℝ)-Real.log x)) := by
  unfold e Erdos821.Blueprint.Analytic.mellin
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem slotBranchValue_as_frequency (D : BandData) (x : ℝ) (jstar : ℕ) (Cs K0 U V : ℝ)
    (alpha beta : ℕ → ℂ) (delta : ProcessedIndex D x jstar → Bool)
    (xi : ProcessedIndex D x jstar → ℝ) (t : ℝ) :
    slotBranchValue D x jstar Cs K0 U V alpha beta delta xi t =
      pairSum U V (fun u => e (t*(Real.log (u:ℝ)-Real.log x))*
        slotFrequencyValue D x jstar (U*L x^(-K0)*L x^(-Cs)) (U*L x^(-K0)) u delta xi) alpha beta := by
  unfold slotBranchValue slotFrequencyValue allocationAtomPhase
  dsimp only
  simp only [pairSum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs
  · simp only [Complex.ofReal_mul, Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs
    · rw [← cutoff_mellin_phase]
      ring
    · ring
  · ring

theorem preCauchyExpansion_eq_pairSum (hsplit : SlotCoefficientSplitTask)
    (D : BandData) (x : ℝ) (jstar : ℕ) (Cs K0 U V : ℝ)
    (a : Bool → ℝ → ℂ) (f : ℝ → ℂ) (alpha beta : ℕ → ℂ)
    (ha : ∀ b, Integrable (a b)) (hf : Integrable f)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (hdisjoint : ∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g))
    (hfree : ∀ p : ℕ, rough (W x) p → GroupFree (D.groups x) p)
    (hepos : ∀ e ∈ Finset.Icc ⌈U*L x^(-K0)*L x^(-Cs)⌉₊ ⌊U*L x^(-K0)⌋₊, 0 < e) :
    preCauchyExpansion D x jstar Cs K0 U V a f alpha beta =
      pairSum U V (fun u => truncatedAllocatedWeight D x jstar
        (U*L x^(-K0)*L x^(-Cs)) (U*L x^(-K0)) a u*truncatedCutoff f (L x) x u) alpha beta := by
  let E := U*L x^(-K0)
  let emin := E*L x^(-Cs)
  let box := {xi : ProcessedIndex D x jstar → ℝ | ∀ i, ‖xi i‖ ≤ L x}
  let ball := {t : ℝ | ‖t‖ ≤ L x}
  have hi (u : ℕ) : Integrable (fun t => f t*e (t*(Real.log (u:ℝ)-Real.log x))) := by
    have hp : Continuous (fun t : ℝ => e (t*(Real.log (u:ℝ)-Real.log x))) := by unfold e; fun_prop
    exact hf.mul_bdd hp.aestronglyMeasurable
      (Eventually.of_forall (fun _ => (Erdos821.S56Core.norm_e _).le))
  have hinner (delta : ProcessedIndex D x jstar → Bool) (xi : ProcessedIndex D x jstar → ℝ) :
      (∫ t in ball, f t*branchSeparatedValue D x jstar Cs K0 U V alpha beta delta xi t) =
        pairSum U V (fun u => slotFrequencyValue D x jstar emin E u delta xi*truncatedCutoff f (L x) x u) alpha beta := by
    simp_rw [branchSeparatedValue_eq_slotBranchValue hsplit D x jstar Cs K0 U V alpha beta delta xi
      _ hj hr hdisjoint hfree hepos, slotBranchValue_as_frequency]
    simp_rw [← pairSum_const_mul]
    rw [← pairSum_integral (volume.restrict ball) U V
      (fun u t => f t*(e (t*(Real.log (u:ℝ)-Real.log x))*slotFrequencyValue D x jstar emin E u delta xi))
      alpha beta (fun u => by simpa only [IntegrableOn, mul_assoc] using
        ((hi u).mul_const (slotFrequencyValue D x jstar emin E u delta xi)).integrableOn (s := ball))]
    congr 1
    funext u
    rw [truncatedCutoff, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    ring
  have houter (delta : ProcessedIndex D x jstar → Bool) :
      (∫ xi in box, branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
        pairSum U V (fun u => slotFrequencyValue D x jstar emin E u delta xi*truncatedCutoff f (L x) x u) alpha beta) =
      pairSum U V (fun u =>
        (∫ xi in box, branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
          slotFrequencyValue D x jstar emin E u delta xi)*truncatedCutoff f (L x) x u) alpha beta := by
    simp_rw [← pairSum_const_mul]
    rw [← pairSum_integral (volume.restrict box) U V
      (fun u xi => branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
        (slotFrequencyValue D x jstar emin E u delta xi*truncatedCutoff f (L x) x u)) alpha beta
      (fun u => by simpa only [IntegrableOn, mul_assoc] using
        ((integrable_branch_slot D x jstar emin E u delta a ha).mul_const (truncatedCutoff f (L x) x u)).integrableOn (s := box))]
    congr 1
    funext u
    simp only [← mul_assoc, integral_mul_const]
  change (∑ delta : ProcessedIndex D x jstar → Bool, ∫ xi in box,
    branchFourierCoefficient (pureIndices D x jstar).card a delta xi *
      ∫ t in ball, f t*branchSeparatedValue D x jstar Cs K0 U V alpha beta delta xi t) = _
  simp_rw [hinner, houter]
  rw [← pairSum_finsetSum]
  congr 1
  funext u
  rw [← Finset.sum_mul, ← truncatedAllocatedWeight_eq_integral D x jstar emin E a ha u]


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.PreCauchyBounds
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

theorem pairSum_sub (U V : ℝ) (F H alpha beta : ℕ → ℂ) :
    pairSum U V F alpha beta-pairSum U V H alpha beta =
      pairSum U V (fun u => F u-H u) alpha beta := by
  unfold pairSum
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> ring

theorem pairSum_weighted_stability (D : BandData) (x : ℝ) (jstar : ℕ) (U V eps M : ℝ)
    (F H alpha beta : ℕ → ℂ) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hFH : ∀ u, 0 < u → ‖F u-H u‖ ≤ eps*D.weight x jstar u)
    (ha : ∀ m, ‖alpha m‖ ≤ M) (hb : ∀ n, ‖beta n‖ ≤ M) :
    ‖pairSum U V F alpha beta-pairSum U V H alpha beta‖ ≤
      eps*M^2*weightedPairMass D x jstar U V := by
  rw [pairSum_sub]
  unfold pairSum
  calc
    _ ≤ ∑ m ∈ dyad U, ∑ n ∈ dyad V,
      ‖if Odd (m*n) ∧ 1 < m*n then (F ((m*n-1)/2)-H ((m*n-1)/2))*alpha m*beta n else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ m ∈ dyad U, ∑ n ∈ dyad V,
      eps*M^2*(if Odd (m*n) ∧ 1 < m*n then D.weight x jstar ((m*n-1)/2) else 0) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      split_ifs with h
      · have hw := band_weight_nonneg D x jstar ((m*n-1)/2)
        have h1 := mul_le_mul (hFH _ (odd_shift_identity _ h.1 h.2).1) (ha m)
          (norm_nonneg _) (mul_nonneg heps hw)
        have h2 := mul_le_mul h1 (hb n) (norm_nonneg _) (mul_nonneg (mul_nonneg heps hw) hM)
        simpa only [norm_mul, pow_two, mul_assoc, mul_comm, mul_left_comm] using h2
      · simp
    _ = _ := by simp only [weightedPairMass, Finset.mul_sum]

theorem cutoff_norm_le_mass (psi : ℝ → ℝ) (f : ℝ → ℂ) (hf : Integrable f)
    (hrep : ∀ z, (psi (Real.exp z) : ℂ) = ∫ t, f t*e (t*z))
    (y : ℝ) (hy : 0 < y) : ‖(psi y : ℂ)‖ ≤ ∫ t, ‖f t‖ := by
  rw [← Real.exp_log hy, hrep]
  apply le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with t
  simp only [norm_mul, Erdos821.S56Core.norm_e, mul_one]

theorem cutoff_truncation_polylog (psi : ℝ → ℝ) (f : ℝ → ℂ) (hf : Integrable f)
    (hm : ∀ k, Integrable (fun t => ‖t‖^k*‖f t‖))
    (hrep : ∀ z, (psi (Real.exp z) : ℂ) = ∫ t, f t*e (t*z)) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ u : ℕ, 0 < u →
      ‖(psi ((u:ℝ)/x) : ℂ)-truncatedCutoff f (L x) x u‖ ≤ K*L x^(-A) := by
  obtain ⟨k, hk⟩ := exists_nat_gt A
  let K := (∫ t, ‖t‖^k*‖f t‖)+1
  have hK : 0 < K := by
    have hi : 0 ≤ ∫ t, ‖t‖^k*‖f t‖ := integral_nonneg (fun _ => by positivity)
    change 0 < (∫ t, ‖t‖^k*‖f t‖)+1
    exact add_pos_of_nonneg_of_pos hi zero_lt_one
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_L.eventually (eventually_ge_atTop 1)] with x hx hL
  intro u hu
  have hup : (0:ℝ) < u := by exact_mod_cast hu
  have hid : Real.exp (Real.log (u:ℝ)-Real.log x) = (u:ℝ)/x := by
    rw [Real.exp_sub, Real.exp_log hup, Real.exp_log hx]
  have hraw := fixed_fourier_truncation (fun z => (psi (Real.exp z) : ℂ)) f hf hrep k
    (hm k) (L x) (zero_lt_one.trans_le hL) (Real.log (u:ℝ)-Real.log x)
  rw [hid] at hraw
  change ‖(psi ((u:ℝ)/x) : ℂ)-truncatedCutoff f (L x) x u‖ ≤ _ at hraw
  have hKbound : (∫ t, ‖t‖^k*‖f t‖) ≤ K := by dsimp [K]; linarith
  have hpower : (L x^k)⁻¹ ≤ L x^(-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hL)]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  exact hraw.trans (by
    have h := mul_le_mul hpower hKbound (integral_nonneg (fun _ => by positivity))
      (Real.rpow_nonneg (zero_le_one.trans hL) (-A))
    simpa only [mul_comm] using h)

theorem discarded_rough_pair_mass_bound (D : BandData) (x : ℝ) (jstar : ℕ)
    (U V sigma : ℝ) (hx : 5 ≤ x) :
    (∑ m ∈ dyad U, ∑ n ∈ dyad V,
      if Odd (m*n) ∧ 1 < m*n ∧ rough (W x) m ∧ (m*n-1)/2 ≤ ⌊2*x⌋₊ then
        (if x^sigma < (groupPart (D.groups x) ((m*n-1)/2) : ℝ) then D.weight x jstar ((m*n-1)/2) else 0)
      else 0) ≤
      Real.exp (2*Real.sqrt (L x)) * ∑ u ∈ Finset.Icc 1 ⌊2*x⌋₊,
        if x^sigma < (groupPart (D.groups x) u : ℝ) then D.weight x jstar u else 0 := by
  let H := fun u => if x^sigma < (groupPart (D.groups x) u : ℝ) then D.weight x jstar u else 0
  have hH : ∀ u, 0 ≤ H u := by
    intro u
    dsimp [H]
    split_ifs
    · exact band_weight_nonneg D x jstar u
    · exact le_rfl
  apply (sum_shifted_rough_pairs_le (dyad U) (dyad V) ⌊2*x⌋₊ (W x) H hH).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  have hulo := (Finset.mem_Icc.mp hu).1
  have huhi := (Finset.mem_Icc.mp hu).2
  have hux : (u:ℝ) ≤ 2*x := (by exact_mod_cast huhi : (u:ℝ) ≤ ⌊2*x⌋₊).trans (Nat.floor_le (by linarith))
  have hsize : ((2*u+1:ℕ):ℝ) ≤ 5*x := by push_cast; linarith
  exact mul_le_mul_of_nonneg_right (rough_divisor_exp_bound x hx (2*u+1) (by omega) hsize) (hH u)

theorem pairSum_allocation_tail_bound (D : BandData) (x : ℝ) (jstar : ℕ)
    (emin E U V sigma M Mf : ℝ) (psi : ℝ → ℝ) (alpha beta : ℕ → ℂ)
    (hx : 5 ≤ x) (hM : 0 ≤ M) (hMf : 0 ≤ Mf)
    (hsupp : Function.support psi ⊆ Set.Icc 1 2)
    (hpsi : ∀ y, 0 < y → ‖(psi y : ℂ)‖ ≤ Mf)
    (hgood : ∀ u : ℕ, x ≤ (u:ℝ) → (groupPart (D.groups x) u : ℝ) ≤ x^sigma →
      allocatedWeight D x jstar emin E u = D.weight x jstar u)
    (ha : ∀ m, ‖alpha m‖ ≤ M) (hb : ∀ n, ‖beta n‖ ≤ M)
    (hrough : ∀ m, alpha m ≠ 0 → rough (W x) m) :
    ‖pairSum U V (fun u => (D.weight x jstar u*psi ((u:ℝ)/x) : ℝ)) alpha beta-
      pairSum U V (fun u => (allocatedWeight D x jstar emin E u*psi ((u:ℝ)/x) : ℝ)) alpha beta‖ ≤
    Mf*M^2*Real.exp (2*Real.sqrt (L x))*∑ u ∈ Finset.Icc 1 ⌊2*x⌋₊,
      if x^sigma < (groupPart (D.groups x) u : ℝ) then D.weight x jstar u else 0 := by
  have hxpos : 0 < x := by linarith
  have hpoint (u : ℕ) (hu : 0 < u) :
      ‖(D.weight x jstar u*psi ((u:ℝ)/x) : ℝ)-
        (allocatedWeight D x jstar emin E u*psi ((u:ℝ)/x) : ℝ)‖ ≤
      Mf*(if u ≤ ⌊2*x⌋₊ then
        (if x^sigma < (groupPart (D.groups x) u : ℝ) then D.weight x jstar u else 0) else 0) := by
    by_cases hpsiz : psi ((u:ℝ)/x) = 0
    · simp only [hpsiz, mul_zero, sub_self, norm_zero]
      have hw0 := band_weight_nonneg D x jstar u
      split_ifs <;> positivity
    · have hs := hsupp hpsiz
      have hux : x ≤ (u:ℝ) := by
        have h := (le_div_iff₀ hxpos).mp hs.1
        simpa using h
      have huN : u ≤ ⌊2*x⌋₊ := Nat.le_floor ((div_le_iff₀ hxpos).mp hs.2)
      rw [if_pos huN]
      by_cases hbad : x^sigma < (groupPart (D.groups x) u : ℝ)
      · rw [if_pos hbad]
        obtain ⟨haw0, haw⟩ := allocatedWeight_bounds D x jstar emin E u
        have hdiff0 : 0 ≤ D.weight x jstar u-allocatedWeight D x jstar emin E u := sub_nonneg.mpr haw
        have hdiff : D.weight x jstar u-allocatedWeight D x jstar emin E u ≤ D.weight x jstar u := by linarith
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hdiff0]
        have hup : (0:ℝ) < u := by exact_mod_cast hu
        have hp := hpsi ((u:ℝ)/x) (div_pos hup hxpos)
        have hmul := mul_le_mul hdiff hp (norm_nonneg _) (band_weight_nonneg D x jstar u)
        simpa only [Complex.norm_real, mul_comm] using hmul
      · rw [if_neg hbad, hgood u hux (le_of_not_gt hbad)]
        simp
  rw [pairSum_sub]
  unfold pairSum
  let B := fun u => if x^sigma < (groupPart (D.groups x) u : ℝ) then D.weight x jstar u else 0
  have hB : ∀ u, 0 ≤ B u := by
    intro u
    dsimp [B]
    split_ifs
    · exact band_weight_nonneg D x jstar u
    · exact le_rfl
  calc
    _ ≤ ∑ m ∈ dyad U, ∑ n ∈ dyad V,
      ‖if Odd (m*n) ∧ 1 < m*n then
        ((D.weight x jstar ((m*n-1)/2)*psi (((m*n-1)/2:ℕ)/x) : ℝ)-
          (allocatedWeight D x jstar emin E ((m*n-1)/2)*psi (((m*n-1)/2:ℕ)/x) : ℝ))*alpha m*beta n else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ m ∈ dyad U, ∑ n ∈ dyad V,
      Mf*M^2*(if Odd (m*n) ∧ 1 < m*n ∧ rough (W x) m ∧ (m*n-1)/2 ≤ ⌊2*x⌋₊ then B ((m*n-1)/2) else 0) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      by_cases hgate : Odd (m*n) ∧ 1 < m*n
      · rw [if_pos hgate]
        by_cases ham : alpha m = 0
        · have hB0 := hB ((m*n-1)/2)
          simp only [ham, mul_zero, zero_mul, norm_zero]
          split_ifs <;> positivity
        · have hr := hrough m ham
          have hp := hpoint ((m*n-1)/2) (odd_shift_identity _ hgate.1 hgate.2).1
          by_cases huN : (m*n-1)/2 ≤ ⌊2*x⌋₊
          · rw [if_pos huN] at hp
            have hc : Odd (m*n) ∧ 1 < m*n ∧ rough (W x) m ∧ (m*n-1)/2 ≤ ⌊2*x⌋₊ :=
              ⟨hgate.1, hgate.2, hr, huN⟩
            rw [if_pos hc, norm_mul, norm_mul]
            have h1 := mul_le_mul hp (ha m) (norm_nonneg _) (mul_nonneg hMf (hB _))
            have h2 := mul_le_mul h1 (hb n) (norm_nonneg _) (mul_nonneg (mul_nonneg hMf (hB _)) hM)
            simpa only [B, pow_two, mul_assoc, mul_comm, mul_left_comm,
              ← Complex.ofReal_sub, Complex.norm_real] using h2
          · rw [if_neg huN, mul_zero] at hp
            have hc : ¬(Odd (m*n) ∧ 1 < m*n ∧ rough (W x) m ∧ (m*n-1)/2 ≤ ⌊2*x⌋₊) := fun h => huN h.2.2.2
            rw [if_neg hc]
            simp only [mul_zero]
            rw [norm_mul, norm_mul]
            have hnzero := le_antisymm hp (norm_nonneg _)
            simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, hnzero, zero_mul, le_refl]
      · have hc : ¬(Odd (m*n) ∧ 1 < m*n ∧ rough (W x) m ∧ (m*n-1)/2 ≤ ⌊2*x⌋₊) :=
          fun h => hgate ⟨h.1, h.2.1⟩
        simp only [ite_eq_right hgate, ite_eq_right hc, norm_zero, mul_zero, le_refl]
    _ = Mf*M^2*∑ m ∈ dyad U, ∑ n ∈ dyad V,
      if Odd (m*n) ∧ 1 < m*n ∧ rough (W x) m ∧ (m*n-1)/2 ≤ ⌊2*x⌋₊ then B ((m*n-1)/2) else 0 :=
      by simp only [Finset.mul_sum]
    _ ≤ Mf*M^2*(Real.exp (2*Real.sqrt (L x))*∑ u ∈ Finset.Icc 1 ⌊2*x⌋₊, B u) :=
      mul_le_mul_of_nonneg_left (discarded_rough_pair_mass_bound D x jstar U V sigma hx) (by positivity)
    _ = _ := by ring


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.PreCauchyProof
section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators ContDiff
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.P6Off

set_option maxHeartbeats 1800000 in
theorem PreCauchyApproximationTask_proof : PreCauchyApproximationTask := by
  intro hsplit hc D hD psi hpsi hsupp a f ha ham harep hf hfm hfrep
  obtain ⟨Cs, hCs, halloc⟩ := smooth_allocation D hD
  obtain ⟨Cm, Km, hCm, hKm, hmass⟩ := weighted_pair_mass_polylog hc D hD
  let Mf := ∫ t, ‖f t‖
  have hMf : 0 ≤ Mf := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨Cs, hCs, ?_⟩
  intro b C0 hb hC0 jstar heta A K0 hA hK0
  let S := A+Cm+2*C0
  obtain ⟨Ka, hKa, hbranch⟩ := branch_truncation_polylog D hD (argumentRadius D) a ha harep ham S
  obtain ⟨Kf, hKf, hcut⟩ := cutoff_truncation_polylog psi f hf hfm hfrep S
  let K := Km*(Kf+Mf*Ka)+2*Mf+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  have hdata := hD
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, hcmin, hcmax, hvalid⟩ := hdata
  have hsig : 0 < b/4 := by positivity
  filter_upwards [halloc b hb jstar heta K0 hK0.le, hmass jstar,
    hbranch, hcut, discarded_mass_saving hc D hD (b/4) 2 (2*C0) A hsig,
    eventually_exceptional_present D hD jstar, hvalid,
    eventually_rough_groupFree D.geometry,
    eventually_ge_atTop 5, tendsto_L.eventually (eventually_ge_atTop 1)]
    with x halloc hm hbranch hcut htail hj hvalid hfree hx hL
  intro U V alpha beta hUVlo hUVhi hUlo hUhi hVlo hVhi hab hrough
  have hxpos : 0 < x := by linarith
  have hLp : 0 < L x := zero_lt_one.trans_le hL
  have hUpos : 0 < U := (Real.rpow_pos_of_pos hxpos b).trans_le hUlo
  have hVpos : 0 < V := (Real.rpow_pos_of_pos hxpos b).trans_le hVlo
  have hx1 : 1 ≤ x := by linarith
  have hxb : 1 ≤ x^b := Real.one_le_rpow hx1 hb.le
  have hU1 : 1 ≤ U := hxb.trans hUlo
  have hV1 : 1 ≤ V := hxb.trans hVlo
  let E := U*L x^(-K0)
  let emin := E*L x^(-Cs)
  have hE : 0 < E := mul_pos hUpos (Real.rpow_pos_of_pos hLp _)
  have hemin : 0 < emin := mul_pos hE (Real.rpow_pos_of_pos hLp _)
  have hepos : ∀ e ∈ Finset.Icc ⌈emin⌉₊ ⌊E⌋₊, 0 < e := by
    intro e he
    have hge := Nat.ceil_le.mp (Finset.mem_Icc.mp he).1
    have hcast : (0:ℝ) < e := hemin.trans_le hge
    exact_mod_cast hcast
  have hgood (u : ℕ) (hu : x ≤ (u:ℝ))
      (hgp : (groupPart (D.groups x) u : ℝ) ≤ x^(b/4)) :
      allocatedWeight D x jstar emin E u = D.weight x jstar u := by
    apply allocatedWeight_eq_of_partition
    intro z hz
    obtain ⟨hp, hr⟩ := halloc U u z hUlo hUhi hu hz hgp
    exact allocationMass_eq_one D z emin E hE.le hp hr
  let F := fun u : ℕ => (allocatedWeight D x jstar emin E u*psi ((u:ℝ)/x) : ℂ)
  let H := fun u : ℕ => truncatedAllocatedWeight D x jstar emin E a u*truncatedCutoff f (L x) x u
  let eps := (Kf+Mf*Ka)*L x^(-S)
  have heps : 0 ≤ eps := by dsimp [eps]; positivity
  have hM : 0 ≤ L x^C0 := Real.rpow_nonneg hLp.le _
  have hpoint (u : ℕ) (hu : 0 < u) : ‖F u-H u‖ ≤ eps*D.weight x jstar u := by
    have hea : 0 ≤ Ka*L x^(-S) := by positivity
    have hef : 0 ≤ Kf*L x^(-S) := by positivity
    have hae := allocatedWeight_truncation_error D x jstar emin E (Ka*L x^(-S)) a u
      (fun z => allocationMass_truncation_error D z emin E _ a
        (hbranch jstar (Real.log E) (processedLog D z) (processedScale D x jstar)))
    have hfmass : ‖truncatedCutoff f (L x) x u‖ ≤ Mf :=
      fourier_truncated_norm_le_mass f hf (L x) (Real.log (u:ℝ)-Real.log x)
    have hbnd := allocated_cutoff_error D x jstar emin E (Ka*L x^(-S)) (Kf*L x^(-S)) Mf
      a f psi u hea hef hMf hae (hcut u hu) hfmass
    simp only [Complex.ofReal_mul] at hbnd
    apply hbnd.trans_eq
    dsimp [eps]
    ring
  have htrunc := pairSum_weighted_stability D x jstar U V eps (L x^C0) F H alpha beta
    heps hM hpoint (fun n => (hab n).1) (fun n => (hab n).2)
  have htruncfinal : ‖pairSum U V F alpha beta-pairSum U V H alpha beta‖ ≤
      Km*(Kf+Mf*Ka)*x*L x^(-A) := by
    apply htrunc.trans
    calc
      _ ≤ eps*(L x^C0)^2*(Km*x*L x^Cm) :=
        mul_le_mul_of_nonneg_left (hm U V hU1 hV1 hUVhi) (by positivity)
      _ = _ := by
        dsimp [eps]
        rw [pow_two]
        calc
          _ = Km*(Kf+Mf*Ka)*x*(L x^(-S)*L x^C0*L x^C0*L x^Cm) := by ring
          _ = _ := by
            rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_add hLp]
            congr 1
            congr 1
            dsimp [S]
            ring
  have horig : typeIISum D x jstar U V psi alpha beta =
      pairSum U V (fun u => (D.weight x jstar u*psi ((u:ℝ)/x) : ℂ)) alpha beta := by
    simp only [typeIISum, pairSum, dyad, Complex.ofReal_mul]
  have hdiscard := pairSum_allocation_tail_bound D x jstar emin E U V (b/4) (L x^C0) Mf
    psi alpha beta hx hM hMf hsupp (fun y hy => cutoff_norm_le_mass psi f hf hfrep y hy)
    hgood (fun n => (hab n).1) (fun n => (hab n).2) hrough
  simp only [Complex.ofReal_mul] at hdiscard
  have hdiscardfinal : ‖typeIISum D x jstar U V psi alpha beta-pairSum U V F alpha beta‖ ≤
      2*Mf*x*L x^(-A) := by
    rw [horig]
    apply hdiscard.trans
    have hpow : (L x^C0)^2 = L x^(2*C0) := by
      rw [pow_two, ← Real.rpow_add hLp]
      congr 1
      ring
    rw [hpow]
    calc
      _ = Mf*(L x^(2*C0)*Real.exp (2*Real.sqrt (L x))*
          ∑ u ∈ Finset.Icc 1 ⌊2*x⌋₊,
            if x^(b/4) < (groupPart (D.groups x) u : ℝ) then D.weight x jstar u else 0) := by ring
      _ ≤ Mf*((⌊2*x⌋₊:ℝ)*L x^(-A)) := mul_le_mul_of_nonneg_left (htail jstar ⌊2*x⌋₊) hMf
      _ ≤ Mf*(2*x*L x^(-A)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)) hMf
      _ = _ := by ring
  have hexact := preCauchyExpansion_eq_pairSum hsplit D x jstar Cs K0 U V a f alpha beta ha hf
    hj hD.1 hvalid.2.2.2.2 (hfree (D.groups x) hvalid.1) hepos
  rw [hexact]
  apply (norm_sub_le_norm_sub_add_norm_sub (typeIISum D x jstar U V psi alpha beta)
    (pairSum U V F alpha beta) (pairSum U V H alpha beta)).trans
  apply (add_le_add hdiscardfinal htruncfinal).trans
  dsimp [K]
  have hxL : 0 ≤ x*L x^(-A) := by positivity
  nlinarith


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.TypeIISplitAssembly
section
namespace Erdos821.S56Core
open Erdos821.Blueprint

/-- The pre-Cauchy reconstruction is now discharged. The only remaining
input is the exact finite slot coefficient split. -/
theorem typeII_of_slot_split (hc : ClassicalInputs) (hshift : ShiftEstimate)
    (hSplit : SlotCoefficientSplitTask) : TypeIIEstimate :=
  typeII_of_two_tasks hc hshift hSplit PreCauchyApproximationTask_proof

example (hSplit : SlotCoefficientSplitTask) : Erdos821.Blueprint.typeII_estimate_statement :=
  fun hc hshift => typeII_of_slot_split hc hshift hSplit

end Erdos821.S56Core

end

-- Source module Erdos821.S56.GroupFreeDivision
section
noncomputable section

namespace Erdos821.S56Core
open Erdos821.Blueprint.Analytic

/-- Removing a positive group-free divisor removes the same factor from the
outside part. This is the quotient form used by the finite slot split. -/
theorem groupFreePart_divisor_mul (G : PrimeGroups) (u e : ℕ)
    (hu : 0 < u) (he : 0 < e) (hd : e ∣ u) (hfree : GroupFree G e) :
    groupFreePart G u = e * groupFreePart G (u/e) := by
  have hh : 0 < u/e := Nat.div_pos (Nat.le_of_dvd hu hd) he
  simpa only [Nat.mul_div_cancel' hd] using groupFreePart_mul G e (u/e) he hh hfree

theorem groupFreePart_divisor (G : PrimeGroups) (u e : ℕ)
    (hu : 0 < u) (he : 0 < e) (hd : e ∣ u) (hfree : GroupFree G e) :
    groupFreePart G (u/e) = groupFreePart G u / e := by
  rw [groupFreePart_divisor_mul G u e hu he hd hfree, Nat.mul_div_right _ he]

theorem markWeight_divisor (G : PrimeGroups) (u e : ℕ)
    (hd : e ∣ u) (hfree : GroupFree G e) (q : ℝ) (t : Fin G.size → ℕ) :
    markWeight G q t u = markWeight G q t (u/e) := by
  simpa only [Nat.mul_div_cancel' hd] using markWeight_mul G e (u/e) hfree q t


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.SumCoefficientTask
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core

/-- The coordinate family over a disjoint sum is finite in each fiber. -/
abbrev sumCoordinateFintype {ι κ : Type} (A : ι → Type) (B : κ → Type)
    [∀ i, Fintype (A i)] [∀ j, Fintype (B j)] (s : ι ⊕ κ) :
    Fintype (Sum.elim A B s) := by
  cases s with
  | inl i =>
      change Fintype (A i)
      infer_instance
  | inr j =>
      change Fintype (B j)
      infer_instance

attribute [local instance] sumCoordinateFintype

/-- Direct convolution for a sum of coordinate types. This avoids transporting
the positive and negative subtype fibers in `product_coefficient_split`. -/
def SumCoefficientTask : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : ι → Type) (B : κ → Type) [∀ i, Fintype (A i)] [∀ j, Fintype (B j)]
    (valA : ∀ i, A i → ℕ) (valB : ∀ j, B j → ℕ)
    (weightA : ∀ i, A i → ℂ) (weightB : ∀ j, B j → ℂ),
    (∀ i a, 0 < valA i a) → (∀ j b, 0 < valB j b) → ∀ t : ℕ,
      productCoefficient (Sum.elim A B)
        (fun i => match i with
          | Sum.inl a => valA a
          | Sum.inr b => valB b)
        (fun i => match i with
          | Sum.inl a => weightA a
          | Sum.inr b => weightB b) t =
      ∑ pr ∈ t.divisorsAntidiagonal,
        productCoefficient A valA weightA pr.1 * productCoefficient B valB weightB pr.2

end Erdos821.S56Core

end
end

-- Source module Erdos821.P6Sum.SumCoefficientTask
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Sum

private lemma sum_ite_and_mul {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (f : α → ℂ) (g : β → ℂ) :
    (∑ a, ∑ b, if P a ∧ Q b then f a * g b else 0) =
      (∑ a, if P a then f a else 0) * (∑ b, if Q b then g b else 0) := by
  classical
  have h (a : α) (b : β) :
      (if P a ∧ Q b then f a * g b else 0) =
        (if P a then f a else 0) * (if Q b then g b else 0) := by
    by_cases hp : P a <;> by_cases hq : Q b <;> simp [hp, hq]
  simp_rw [h]
  calc
    (∑ a, ∑ b, (if P a then f a else 0) * (if Q b then g b else 0)) =
        ∑ a, (if P a then f a else 0) * (∑ b, if Q b then g b else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum]
    _ = _ := by rw [Finset.sum_mul]

theorem sumCoefficientTask_proof : Erdos821.S56Core.SumCoefficientTask := by
  intro ι κ _ _ _ _ A B _ _ valA valB weightA weightB hvalA hvalB t
  letI : ∀ s : ι ⊕ κ, Fintype (Sum.elim A B s) :=
    fun s => Erdos821.S56Core.sumCoordinateFintype A B s
  let val : ∀ s : ι ⊕ κ, Sum.elim A B s → ℕ := fun s =>
    match s with
    | Sum.inl i => valA i
    | Sum.inr j => valB j
  let weight : ∀ s : ι ⊕ κ, Sum.elim A B s → ℂ := fun s =>
    match s with
    | Sum.inl i => weightA i
    | Sum.inr j => weightB j
  let e : (∀ s : ι ⊕ κ, Sum.elim A B s) ≃
      ((∀ i, A i) × (∀ j, B j)) :=
    Equiv.sumPiEquivProdPi (Sum.elim A B)
  change Erdos821.S56Core.productCoefficient (Sum.elim A B) val weight t = _
  have he_left (z : (∀ i, A i) × (∀ j, B j)) (i : ι) :
      e.symm z (Sum.inl i) = z.1 i := by
    exact congrFun (congrArg Prod.fst (e.apply_symm_apply z)) i
  have he_right (z : (∀ i, A i) × (∀ j, B j)) (j : κ) :
      e.symm z (Sum.inr j) = z.2 j := by
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply z)) j
  have hprod (z : (∀ i, A i) × (∀ j, B j)) :
      (∏ s : ι ⊕ κ, val s (e.symm z s)) =
        (∏ i, valA i (z.1 i)) * ∏ j, valB j (z.2 j) := by
    rw [Fintype.prod_sum_type]
    simp only [val]
    simp_rw [he_left, he_right]
  have hweight (z : (∀ i, A i) × (∀ j, B j)) :
      (∏ s : ι ⊕ κ, weight s (e.symm z s)) =
        (∏ i, weightA i (z.1 i)) * ∏ j, weightB j (z.2 j) := by
    rw [Fintype.prod_sum_type]
    simp only [weight]
    simp_rw [he_left, he_right]
  have hposA (z : ∀ i, A i) : 0 < ∏ i, valA i (z i) :=
    Finset.prod_pos (fun i _ => hvalA i (z i))
  have hposB (z : ∀ j, B j) : 0 < ∏ j, valB j (z j) :=
    Finset.prod_pos (fun j _ => hvalB j (z j))
  conv_lhs => unfold Erdos821.S56Core.productCoefficient
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  simp_rw [hprod, hweight]
  calc
    _ = ∑ zA : (∀ i, A i), ∑ zB : (∀ j, B j),
        ∑ pr ∈ t.divisorsAntidiagonal,
          if pr.1 = ∏ i, valA i (zA i) ∧ pr.2 = ∏ j, valB j (zB j)
          then (∏ i, weightA i (zA i)) * ∏ j, weightB j (zB j) else 0 := by
      apply Finset.sum_congr rfl
      intro zA _
      apply Finset.sum_congr rfl
      intro zB _
      exact (Erdos821.S56Core.select_divisor_pair t _ _ (hposA zA) (hposB zB)
        ((∏ i, weightA i (zA i)) * ∏ j, weightB j (zB j))).symm
    _ = ∑ zA : (∀ i, A i), ∑ pr ∈ t.divisorsAntidiagonal,
        ∑ zB : (∀ j, B j),
          if pr.1 = ∏ i, valA i (zA i) ∧ pr.2 = ∏ j, valB j (zB j)
          then (∏ i, weightA i (zA i)) * ∏ j, weightB j (zB j) else 0 := by
      apply Finset.sum_congr rfl
      intro zA _
      exact Finset.sum_comm
    _ = ∑ pr ∈ t.divisorsAntidiagonal,
        ∑ zA : (∀ i, A i), ∑ zB : (∀ j, B j),
          if pr.1 = ∏ i, valA i (zA i) ∧ pr.2 = ∏ j, valB j (zB j)
          then (∏ i, weightA i (zA i)) * ∏ j, weightB j (zB j) else 0 := by
      exact Finset.sum_comm
    _ = ∑ pr ∈ t.divisorsAntidiagonal,
        (∑ zA : (∀ i, A i),
          if pr.1 = ∏ i, valA i (zA i) then ∏ i, weightA i (zA i) else 0) *
        (∑ zB : (∀ j, B j),
          if pr.2 = ∏ j, valB j (zB j) then ∏ j, weightB j (zB j) else 0) := by
      apply Finset.sum_congr rfl
      intro pr _
      exact sum_ite_and_mul
        (P := fun zA : ∀ i, A i => pr.1 = ∏ i, valA i (zA i))
        (Q := fun zB : ∀ j, B j => pr.2 = ∏ j, valB j (zB j))
        (f := fun zA : ∀ i, A i => ∏ i, weightA i (zA i))
        (g := fun zB : ∀ j, B j => ∏ j, weightB j (zB j))
    _ = _ := by simp only [Erdos821.S56Core.productCoefficient, eq_comm]


end Erdos821.P6Sum

end
end

-- Source module Erdos821.P6Split.Basic
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable
attribute [local instance] Erdos821.S56Core.sumCoordinateFintype

namespace Erdos821.P6Split
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

abbrev ProcessedValue (D : BandData) (x : ℝ) (jstar : ℕ)
    (i : Erdos821.S56Core.ProcessedIndex D x jstar) :=
  {p : ℕ // p ∈ D.band x (Erdos821.S56Core.processedSlot D x jstar i).1.val}

def processedCoefficient (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) (take : Bool)
    (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ) (v : ℕ) : ℂ :=
  Erdos821.S56Core.productCoefficient
    (fun i : {i // delta i = take} => ProcessedValue D x jstar i.val)
    (fun _ p => p.val)
    (fun i p => Erdos821.Blueprint.Analytic.mellin p.val (nu i.val)) v

def SlotCoefficientSplitTask : Prop :=
  ∀ (D : BandData) (x : ℝ) (jstar : ℕ),
    jstar ≤ D.last x → 1 ≤ D.r₀ →
    (∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g)) →
    (∀ p : ℕ, rough (W x) p → Erdos821.S56Core.GroupFree (D.groups x) p) →
    ∀ (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
      (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ)
      (u e : ℕ), 0 < u → 0 < e →
      (∑ z : D.Lists x jstar,
        if D.listProduct z =
            groupFreePart (D.groups x) u ∧
            Erdos821.S56Core.processedFactor D z delta = e then
          (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℂ) *
            ∏ i, Erdos821.Blueprint.Analytic.mellin
              (z (Erdos821.S56Core.processedSlot D x jstar i)).val (nu i)
        else 0) =
      if e ∣ u then
        processedCoefficient D x jstar delta true nu e *
          (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) (u / e) : ℂ) *
            Erdos821.S56Core.roughCore x (Real.exp (D.c₁ * D.scale x jstar))
              (Real.exp (D.c₂ * D.scale x jstar)) 0
              (processedCoefficient D x jstar delta false nu)
              (groupFreePart (D.groups x) (u / e))
      else 0

-- sanity: our copy agrees with the lead's statement
example : SlotCoefficientSplitTask = Erdos821.S56Core.SlotCoefficientSplitTask :=
  rfl

/-- `mellin n 0 = 1`. -/
theorem mellin_zero (n : ℝ) : Erdos821.Blueprint.Analytic.mellin n 0 = 1 := by
  unfold Erdos821.Blueprint.Analytic.mellin
  simp

theorem processedSlot_ne_exc (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (i : Erdos821.S56Core.ProcessedIndex D x jstar) :
    Erdos821.S56Core.processedSlot D x jstar i ≠
      Erdos821.S56Core.exceptionalSlot D x jstar hj hr := by
  intro h
  have hne := Erdos821.S56Core.processed_not_exceptional D x jstar i
  have h1 : (Erdos821.S56Core.processedSlot D x jstar i).1.val = jstar :=
    congrArg (fun s : D.Slot x => s.1.val) h |>
      fun hh => hh.trans (by rfl)
  have h2 : (Erdos821.S56Core.processedSlot D x jstar i).2.val = 0 :=
    congrArg (fun s : D.Slot x => s.2.val) h |>
      fun hh => hh.trans (by rfl)
  exact hne ⟨h1, h2⟩

/-- The exceptional slot uses the rough interval, not the prime band. -/
theorem slotValues_exc (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀) :
    D.slotValues x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr) =
      (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x jstar)⌉₊
        ⌊Real.exp (D.c₂ * D.scale x jstar)⌋₊).filter (rough (W x)) := by
  unfold BandData.slotValues
  have hcond : ((Erdos821.S56Core.exceptionalSlot D x jstar hj hr).1.val = jstar ∧
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr).2.val = 0) :=
    ⟨by rfl, by rfl⟩
  simp only [hcond, and_self, ite_true]

/-- Membership in the exceptional slotValues in analytic form. -/
theorem mem_slotValues_exc_iff (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀) (v : ℕ) :
    v ∈ D.slotValues x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr) ↔
      Real.exp (D.c₁ * D.scale x jstar) ≤ (v : ℝ) ∧ (v : ℝ) ≤
        Real.exp (D.c₂ * D.scale x jstar) ∧ rough (W x) v := by
  rw [slotValues_exc D x jstar hj hr]
  constructor
  · intro hv
    obtain ⟨hmem, hrough⟩ := Finset.mem_filter.mp hv
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
    refine ⟨Nat.ceil_le.mp hlo, ?_, hrough⟩
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hhi
  · rintro ⟨hlo, hhi, hrough⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, ?_⟩, hrough⟩
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hhi

/-- Non-exceptional slots use the prime band. -/
theorem slotValues_eq_band_of_ne (D : BandData) (x : ℝ) (jstar : ℕ)
    (s : D.Slot x) (hne : ¬(s.1.val = jstar ∧ s.2.val = 0)) :
    D.slotValues x jstar s = D.band x s.1.val := by
  unfold BandData.slotValues
  simp only [hne, ite_false]

/-- A single band prime is group-free under disjointness. -/
theorem single_band_GroupFree (D : BandData) (x : ℝ) (s : D.Slot x) (v : ℕ)
    (hv : v ∈ D.band x s.1.val)
    (hdisj : ∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g)) :
    Erdos821.S56Core.GroupFree (D.groups x) v := by
  have hzprime : v.Prime := (Finset.mem_filter.mp hv).2
  have hsle : s.1.val ≤ D.last x := Nat.le_of_lt_succ s.1.isLt
  intro p hp hdiv
  obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
  have hprime_g := (D.groups x).prime g p hpg
  have heq : p = v := (Nat.prime_dvd_prime_iff_eq hprime_g hzprime).mp hdiv
  subst heq
  exact Finset.disjoint_left.mp (hdisj s.1.val hsle g) hv hpg

/-- Every processed slot value is group-free. -/
theorem processed_value_GroupFree (D : BandData) (x : ℝ) (jstar : ℕ)
    (hdisj : ∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g))
    (z : D.Lists x jstar) (i : Erdos821.S56Core.ProcessedIndex D x jstar) :
    Erdos821.S56Core.GroupFree (D.groups x)
      (z (Erdos821.S56Core.processedSlot D x jstar i)).val := by
  have hne : ¬((Erdos821.S56Core.processedSlot D x jstar i).1.val = jstar ∧
      (Erdos821.S56Core.processedSlot D x jstar i).2.val = 0) :=
    Erdos821.S56Core.processed_not_exceptional D x jstar i
  have h_eq : D.slotValues x jstar (Erdos821.S56Core.processedSlot D x jstar i) =
      D.band x (Erdos821.S56Core.processedSlot D x jstar i).1.val :=
    slotValues_eq_band_of_ne D x jstar _ hne
  have hprop : (z (Erdos821.S56Core.processedSlot D x jstar i)).val ∈
      D.slotValues x jstar (Erdos821.S56Core.processedSlot D x jstar i) :=
    (z _).property
  have hmem : (z (Erdos821.S56Core.processedSlot D x jstar i)).val ∈
      D.band x (Erdos821.S56Core.processedSlot D x jstar i).1.val :=
    Eq.subst (motive := fun (t : Finset ℕ) =>
      (z (Erdos821.S56Core.processedSlot D x jstar i)).val ∈ t) h_eq hprop
  exact single_band_GroupFree D x _ _ hmem hdisj

/-- The take factor is group-free. -/
theorem processedFactor_GroupFree (D : BandData) (x : ℝ) (jstar : ℕ)
    (hdisj : ∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g))
    (z : D.Lists x jstar)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) :
    Erdos821.S56Core.GroupFree (D.groups x)
      (Erdos821.S56Core.processedFactor D z delta) := by
  unfold Erdos821.S56Core.processedFactor
  apply Erdos821.S56Core.groupFree_prod
  intro i _
  by_cases hd : delta i = true
  · rw [hd]
    simp only [↓reduceIte]
    exact processed_value_GroupFree D x jstar hdisj z i
  · have hd' : delta i = false := Bool.eq_false_iff.mpr hd
    rw [hd']
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro p hp hdiv
    obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
    exact ((D.groups x).prime g p hpg).not_dvd_one hdiv

/-- Any take-assignment product is group-free. -/
theorem takeProduct_GroupFree (D : BandData) (x : ℝ) (jstar : ℕ)
    (hdisj : ∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g))
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) (take : Bool)
    (w : (i : {i // delta i = take}) → ProcessedValue D x jstar i.val) :
    Erdos821.S56Core.GroupFree (D.groups x) (∏ i, (w i).val) := by
  apply Erdos821.S56Core.groupFree_prod
  intro i _
  exact single_band_GroupFree D x
    (Erdos821.S56Core.processedSlot D x jstar i.val) _ (w i).property hdisj

/-- Take coefficient vanishes on non-group-free targets. -/
theorem takeCoeff_eq_zero_of_not_GroupFree (D : BandData) (x : ℝ) (jstar : ℕ)
    (hdisj : ∀ j ≤ D.last x, ∀ g, Disjoint (D.band x j) ((D.groups x).primes g))
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ)
    (e : ℕ) (hfree : ¬Erdos821.S56Core.GroupFree (D.groups x) e) :
    processedCoefficient D x jstar delta true nu e = 0 := by
  unfold processedCoefficient Erdos821.S56Core.productCoefficient
  apply Finset.sum_eq_zero
  intro w _
  have hprod_free := takeProduct_GroupFree D x jstar hdisj delta true w
  have hne : ∏ i, (fun (i : {i // delta i = true}) => (w i).val) i ≠ e := by
    intro heq
    exact hfree (heq ▸ hprod_free)
  simp only [hne, ite_false]

/-- The take factor divides the full list product. -/
theorem processedFactor_dvd_listProduct (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (z : D.Lists x jstar)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) :
    Erdos821.S56Core.processedFactor D z delta ∣ D.listProduct z := by
  have hprod := Erdos821.S56Core.processed_factor_product D z delta
  have hexc := Erdos821.S56Core.pure_product_exceptional D z hj hr
  use (Erdos821.S56Core.processedFactor D z (fun i => !(delta i)) *
    (z (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)).val)
  calc D.listProduct z
      = Erdos821.S56Core.pureProduct D z *
        (z (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)).val :=
        hexc.symm
    _ = (Erdos821.S56Core.processedFactor D z delta *
        Erdos821.S56Core.processedFactor D z (fun i => !(delta i))) *
        (z (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)).val := by
        rw [← hprod]
    _ = Erdos821.S56Core.processedFactor D z delta *
        (Erdos821.S56Core.processedFactor D z (fun i => !(delta i)) *
          (z (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)).val) := by
        ring

/-- Every non-exceptional slot is a processed slot. -/
theorem processedSlot_surjective_complement (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀) (s : D.Slot x)
    (hne : s ≠ Erdos821.S56Core.exceptionalSlot D x jstar hj hr) :
    ∃ i : Erdos821.S56Core.ProcessedIndex D x jstar,
      Erdos821.S56Core.processedSlot D x jstar i = s := by
  let q : Erdos821.S56Core.AllSlotIndex D x :=
    (Erdos821.S56Core.decodeSlot D x).symm s
  let qexc : Erdos821.S56Core.AllSlotIndex D x :=
    (Erdos821.S56Core.decodeSlot D x).symm
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)
  have hq_ne : q ≠ qexc := by
    intro heq
    apply hne
    have hs : Erdos821.S56Core.decodeSlot D x q = s :=
      (Erdos821.S56Core.decodeSlot D x).apply_symm_apply s
    have hexc : Erdos821.S56Core.decodeSlot D x qexc =
        Erdos821.S56Core.exceptionalSlot D x jstar hj hr :=
      (Erdos821.S56Core.decodeSlot D x).apply_symm_apply _
    rw [← hs, ← hexc, heq]
  have hq_mem : q ∈ Erdos821.S56Core.pureIndices D x jstar := by
    rw [Erdos821.S56Core.pure_indices_erase D x jstar hj hr]
    exact Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_univ q⟩
  let iso := (Erdos821.S56Core.pureIndices D x jstar).orderIsoOfFin rfl
  let i : Erdos821.S56Core.ProcessedIndex D x jstar := iso.symm ⟨q, hq_mem⟩
  use i
  have hi : iso i = ⟨q, hq_mem⟩ := OrderIso.apply_symm_apply iso ⟨q, hq_mem⟩
  have hval : ((Erdos821.S56Core.pureIndices D x jstar).orderIsoOfFin rfl i).val = q := by
    have hsub := congrArg Subtype.val hi
    simpa [iso] using hsub
  have hdecode : Erdos821.S56Core.decodeSlot D x
      (((Erdos821.S56Core.pureIndices D x jstar).orderIsoOfFin rfl i).val) = s := by
    rw [hval]
    show Erdos821.S56Core.decodeSlot D x q = s
    exact (Erdos821.S56Core.decodeSlot D x).apply_symm_apply s
  simpa [Erdos821.S56Core.processedSlot] using hdecode

/-- From a slot different from exceptional, recover the processed index. -/
def indexOf (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀) (s : D.Slot x)
    (hne : s ≠ Erdos821.S56Core.exceptionalSlot D x jstar hj hr) :
    Erdos821.S56Core.ProcessedIndex D x jstar :=
  Classical.choose (processedSlot_surjective_complement D x jstar hj hr s hne)

theorem indexOf_spec (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀) (s : D.Slot x)
    (hne : s ≠ Erdos821.S56Core.exceptionalSlot D x jstar hj hr) :
    Erdos821.S56Core.processedSlot D x jstar (indexOf D x jstar hj hr s hne) = s :=
  Classical.choose_spec (processedSlot_surjective_complement D x jstar hj hr s hne)

/-- Band membership of a processed slot value. -/
theorem processed_band_mem (D : BandData) (x : ℝ) (jstar : ℕ)
    (z : D.Lists x jstar) (i : Erdos821.S56Core.ProcessedIndex D x jstar) :
    (z (Erdos821.S56Core.processedSlot D x jstar i)).val ∈
      D.band x (Erdos821.S56Core.processedSlot D x jstar i).1.val := by
  have hne : ¬((Erdos821.S56Core.processedSlot D x jstar i).1.val = jstar ∧
      (Erdos821.S56Core.processedSlot D x jstar i).2.val = 0) :=
    Erdos821.S56Core.processed_not_exceptional D x jstar i
  have h_eq : D.slotValues x jstar (Erdos821.S56Core.processedSlot D x jstar i) =
      D.band x (Erdos821.S56Core.processedSlot D x jstar i).1.val :=
    slotValues_eq_band_of_ne D x jstar _ hne
  have hprop : (z (Erdos821.S56Core.processedSlot D x jstar i)).val ∈
      D.slotValues x jstar (Erdos821.S56Core.processedSlot D x jstar i) :=
    (z _).property
  exact Eq.subst (motive := fun (t : Finset ℕ) =>
    (z (Erdos821.S56Core.processedSlot D x jstar i)).val ∈ t) h_eq hprop

/-- Project a full list to its triple components. -/
def toTriple (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (z : D.Lists x jstar) :
    (D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)) ×
    ((i : {i // delta i = true}) → ProcessedValue D x jstar i.val) ×
    ((i : {i // delta i = false}) → ProcessedValue D x jstar i.val) :=
  (z (Erdos821.S56Core.exceptionalSlot D x jstar hj hr),
    (fun i => ⟨(z (Erdos821.S56Core.processedSlot D x jstar i.val)).val,
      processed_band_mem D x jstar z i.val⟩),
    (fun i => ⟨(z (Erdos821.S56Core.processedSlot D x jstar i.val)).val,
      processed_band_mem D x jstar z i.val⟩))

/-- Reassemble a list from triple components (constructive via `indexOf`). -/
def ofTriple (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (t : (D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)) ×
      ((i : {i // delta i = true}) → ProcessedValue D x jstar i.val) ×
      ((i : {i // delta i = false}) → ProcessedValue D x jstar i.val))
    (s : D.Slot x) : D.SlotValue x jstar s := by
  by_cases hs : s = Erdos821.S56Core.exceptionalSlot D x jstar hj hr
  · subst hs
    exact t.1
  · have hne_vals : ¬(s.1.val = jstar ∧ s.2.val = 0) := by
      intro hcon
      apply hs
      have hj1 : s.1.val = jstar := hcon.1
      have hj2 : s.2.val = 0 := hcon.2
      have h1 : s.1 =
          (Erdos821.S56Core.exceptionalSlot D x jstar hj hr).1 := by
        apply Fin.ext
        show s.1.val = _
        rw [hj1]
        rfl
      have h2 : s.2 =
          (Erdos821.S56Core.exceptionalSlot D x jstar hj hr).2 := by
        apply Fin.ext
        show s.2.val = _
        rw [hj2]
        rfl
      exact Prod.ext h1 h2
    have h_eq : D.slotValues x jstar s = D.band x s.1.val :=
      slotValues_eq_band_of_ne D x jstar s hne_vals
    let ii := indexOf D x jstar hj hr s hs
    have hii : Erdos821.S56Core.processedSlot D x jstar ii = s :=
      indexOf_spec D x jstar hj hr s hs
    by_cases hdelta : delta ii = true
    · have hmem : (t.2.1 ⟨ii, hdelta⟩).val ∈ D.slotValues x jstar s := by
        have hband : (t.2.1 ⟨ii, hdelta⟩).val ∈ D.band x s.1.val := by
          have hprop : (t.2.1 ⟨ii, hdelta⟩).val ∈
              D.band x (Erdos821.S56Core.processedSlot D x jstar ii).1.val :=
            (t.2.1 ⟨ii, hdelta⟩).property
          have hband_eq : D.band x
              (Erdos821.S56Core.processedSlot D x jstar ii).1.val =
              D.band x s.1.val := by rw [hii]
          exact Eq.subst (motive := fun (tt : Finset ℕ) =>
            (t.2.1 ⟨ii, hdelta⟩).val ∈ tt) hband_eq hprop
        exact Eq.subst (motive := fun (tt : Finset ℕ) =>
          (t.2.1 ⟨ii, hdelta⟩).val ∈ tt) h_eq.symm hband
      exact ⟨(t.2.1 ⟨ii, hdelta⟩).val, hmem⟩
    · have hfalse : delta ii = false := Bool.eq_false_iff.mpr (fun h => hdelta h)
      have hmem : (t.2.2 ⟨ii, hfalse⟩).val ∈ D.slotValues x jstar s := by
        have hband : (t.2.2 ⟨ii, hfalse⟩).val ∈ D.band x s.1.val := by
          have hprop : (t.2.2 ⟨ii, hfalse⟩).val ∈
              D.band x (Erdos821.S56Core.processedSlot D x jstar ii).1.val :=
            (t.2.2 ⟨ii, hfalse⟩).property
          have hband_eq : D.band x
              (Erdos821.S56Core.processedSlot D x jstar ii).1.val =
              D.band x s.1.val := by rw [hii]
          exact Eq.subst (motive := fun (tt : Finset ℕ) =>
            (t.2.2 ⟨ii, hfalse⟩).val ∈ tt) hband_eq hprop
        exact Eq.subst (motive := fun (tt : Finset ℕ) =>
          (t.2.2 ⟨ii, hfalse⟩).val ∈ tt) h_eq.symm hband
      exact ⟨(t.2.2 ⟨ii, hfalse⟩).val, hmem⟩

/-- `indexOf` recovers the original index on processed slots. -/
theorem indexOf_processedSlot (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (i : Erdos821.S56Core.ProcessedIndex D x jstar) :
    indexOf D x jstar hj hr (Erdos821.S56Core.processedSlot D x jstar i)
      (processedSlot_ne_exc D x jstar hj hr i) = i := by
  apply Erdos821.S56Core.processedSlot_injective D x jstar
  exact indexOf_spec D x jstar hj hr _ _

/-- Reassembling the projection recovers the list. -/
theorem ofTriple_toTriple (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (z : D.Lists x jstar) :
    (fun s => ofTriple D x jstar hj hr delta (toTriple D x jstar hj hr delta z) s) = z := by
  funext s
  apply Subtype.ext
  show ((ofTriple D x jstar hj hr delta (toTriple D x jstar hj hr delta z) s).val) = _
  unfold ofTriple toTriple
  by_cases hs : s = Erdos821.S56Core.exceptionalSlot D x jstar hj hr
  · subst hs
    simp only [dite_true]
  · simp only [hs, dite_false]
    have hii : Erdos821.S56Core.processedSlot D x jstar
        (indexOf D x jstar hj hr s hs) = s :=
      indexOf_spec D x jstar hj hr s hs
    by_cases hdelta : delta (indexOf D x jstar hj hr s hs) = true
    · simp only [hdelta, dite_true]
      have heq : (z (Erdos821.S56Core.processedSlot D x jstar
          (indexOf D x jstar hj hr s hs))).val = (z s).val := by rw [hii]
      exact heq
    · have hfalse : delta (indexOf D x jstar hj hr s hs) = false :=
        Bool.eq_false_iff.mpr (fun h => hdelta h)
      simp only [hfalse]
      -- the inner dite in ofTriple is on `delta ii = true`, now false;
      -- need to show skip branch equals
      have heq : (z (Erdos821.S56Core.processedSlot D x jstar
          (indexOf D x jstar hj hr s hs))).val = (z s).val := by rw [hii]
      -- After simp, goal should be this equality up to unfolding take/skip funs
      simpa using heq

/-- Projecting the reassembly recovers the triple. -/
theorem toTriple_ofTriple (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (t : (D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)) ×
      ((i : {i // delta i = true}) → ProcessedValue D x jstar i.val) ×
      ((i : {i // delta i = false}) → ProcessedValue D x jstar i.val)) :
    toTriple D x jstar hj hr delta (fun s => ofTriple D x jstar hj hr delta t s) = t := by
  obtain ⟨ve, wt, ws⟩ := t
  simp only [toTriple]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- exceptional part
    apply Subtype.ext
    show ((ofTriple D x jstar hj hr delta (ve, wt, ws)
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)).val) = _
    unfold ofTriple
    simp only [dite_true]
  · -- take part
    funext i
    apply Subtype.ext
    show (((ofTriple D x jstar hj hr delta (ve, wt, ws)
      (Erdos821.S56Core.processedSlot D x jstar i.val)).val)) = _
    have hne : Erdos821.S56Core.processedSlot D x jstar i.val ≠
        Erdos821.S56Core.exceptionalSlot D x jstar hj hr := by
      apply processedSlot_ne_exc
    have hii : indexOf D x jstar hj hr
        (Erdos821.S56Core.processedSlot D x jstar i.val) hne = i.val := by
      apply indexOf_processedSlot
    have hdelta_true : delta (indexOf D x jstar hj hr
        (Erdos821.S56Core.processedSlot D x jstar i.val) hne) = true := by
      rw [hii]; exact i.property
    have hsub : ((⟨indexOf D x jstar hj hr
        (Erdos821.S56Core.processedSlot D x jstar i.val) hne,
        hdelta_true⟩ : {i // delta i = true})) = i := Subtype.ext hii
    have heq : ((wt ⟨indexOf D x jstar hj hr
        (Erdos821.S56Core.processedSlot D x jstar i.val) hne,
        hdelta_true⟩).val : ℕ) = (wt i).val := by rw [hsub]
    unfold ofTriple
    simp only [hne, dite_false, hdelta_true, dite_true]
    exact heq
  · -- skip part
    funext i
    apply Subtype.ext
    show (((ofTriple D x jstar hj hr delta (ve, wt, ws)
      (Erdos821.S56Core.processedSlot D x jstar i.val)).val)) = _
    have hne : Erdos821.S56Core.processedSlot D x jstar i.val ≠
        Erdos821.S56Core.exceptionalSlot D x jstar hj hr := by
      apply processedSlot_ne_exc
    have hii : indexOf D x jstar hj hr
        (Erdos821.S56Core.processedSlot D x jstar i.val) hne = i.val := by
      apply indexOf_processedSlot
    have hfalse : delta (indexOf D x jstar hj hr
        (Erdos821.S56Core.processedSlot D x jstar i.val) hne) = false := by
      rw [hii]; exact i.property
    have hsub : ((⟨indexOf D x jstar hj hr
        (Erdos821.S56Core.processedSlot D x jstar i.val) hne,
        hfalse⟩ : {i // delta i = false})) = i := Subtype.ext hii
    have heq : ((ws ⟨indexOf D x jstar hj hr
        (Erdos821.S56Core.processedSlot D x jstar i.val) hne,
        hfalse⟩).val : ℕ) = (ws i).val := by rw [hsub]
    unfold ofTriple
    simp only [hne, dite_false, hfalse]
    exact heq

/-- The triple decomposition as an explicit equivalence. -/
def tripleEquiv (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) :
    D.Lists x jstar ≃
      ((D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)) ×
        ((i : {i // delta i = true}) → ProcessedValue D x jstar i.val) ×
        ((i : {i // delta i = false}) → ProcessedValue D x jstar i.val)) :=
  { toFun := toTriple D x jstar hj hr delta
    invFun := fun t s => ofTriple D x jstar hj hr delta t s
    left_inv := fun z => by
      have h := ofTriple_toTriple D x jstar hj hr delta z
      simpa using h
    right_inv := fun t => toTriple_ofTriple D x jstar hj hr delta t }

/-- `processedFactor` equals the take-subtype product. -/
theorem processedFactor_eq_takeProd (D : BandData) (x : ℝ) (jstar : ℕ)
    (z : D.Lists x jstar)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) :
    Erdos821.S56Core.processedFactor D z delta =
      ∏ i : {i // delta i = true},
        (z (Erdos821.S56Core.processedSlot D x jstar i.val)).val := by
  have hfilter : (∏ i : Erdos821.S56Core.ProcessedIndex D x jstar,
      if delta i = true then
        (z (Erdos821.S56Core.processedSlot D x jstar i)).val else 1) =
      ∏ i : {i // delta i = true},
        (z (Erdos821.S56Core.processedSlot D x jstar i.val)).val := by
    have h1 : (∏ i : Erdos821.S56Core.ProcessedIndex D x jstar,
        if delta i = true then
          (z (Erdos821.S56Core.processedSlot D x jstar i)).val else 1) =
        ∏ i ∈ Finset.univ.filter (fun i => delta i = true),
          (z (Erdos821.S56Core.processedSlot D x jstar i)).val := by
      rw [← Finset.prod_filter]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i => delta i = true),
        (z (Erdos821.S56Core.processedSlot D x jstar i)).val) =
        ∏ i : {i // delta i = true},
          (z (Erdos821.S56Core.processedSlot D x jstar i.val)).val := by
      apply Finset.prod_subtype
      intro i
      simp
    rw [h1, h2]
  -- `if delta i then ...` is `if delta i = true then ...` after elaboration
  exact hfilter

/-- Values of the reassembled list at the exceptional slot. -/
theorem ofTriple_exc_val (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (ve : D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
    (wt : (i : {i // delta i = true}) → ProcessedValue D x jstar i.val)
    (ws : (i : {i // delta i = false}) → ProcessedValue D x jstar i.val) :
    ((ofTriple D x jstar hj hr delta (ve, wt, ws)
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)).val) = ve.val := by
  have h := toTriple_ofTriple D x jstar hj hr delta (ve, wt, ws)
  have h1 : (toTriple D x jstar hj hr delta
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)).1 = ve := by
    rw [h]
  have h2 : ((toTriple D x jstar hj hr delta
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)).1).val = ve.val := by
    rw [h1]
  simpa [toTriple] using h2

/-- Values of the reassembled list at take slots. -/
theorem ofTriple_take_val (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (ve : D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
    (wt : (i : {i // delta i = true}) → ProcessedValue D x jstar i.val)
    (ws : (i : {i // delta i = false}) → ProcessedValue D x jstar i.val)
    (i : {i // delta i = true}) :
    ((ofTriple D x jstar hj hr delta (ve, wt, ws)
      (Erdos821.S56Core.processedSlot D x jstar i.val)).val) = (wt i).val := by
  have h := toTriple_ofTriple D x jstar hj hr delta (ve, wt, ws)
  have htake : (toTriple D x jstar hj hr delta
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)).2.1 = wt := by
    rw [h]
  have hi : (toTriple D x jstar hj hr delta
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)).2.1 i = wt i :=
    congrFun htake i
  have hval : ((((toTriple D x jstar hj hr delta
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)).2.1 i).val)) =
      (wt i).val := congrArg Subtype.val hi
  simpa [toTriple] using hval

/-- Values of the reassembled list at skip slots. -/
theorem ofTriple_skip_val (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (ve : D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
    (wt : (i : {i // delta i = true}) → ProcessedValue D x jstar i.val)
    (ws : (i : {i // delta i = false}) → ProcessedValue D x jstar i.val)
    (i : {i // delta i = false}) :
    ((ofTriple D x jstar hj hr delta (ve, wt, ws)
      (Erdos821.S56Core.processedSlot D x jstar i.val)).val) = (ws i).val := by
  have h := toTriple_ofTriple D x jstar hj hr delta (ve, wt, ws)
  have hskip : (toTriple D x jstar hj hr delta
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)).2.2 = ws := by
    rw [h]
  have hi : (toTriple D x jstar hj hr delta
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)).2.2 i = ws i :=
    congrFun hskip i
  have hval : ((((toTriple D x jstar hj hr delta
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)).2.2 i).val)) =
      (ws i).val := congrArg Subtype.val hi
  simpa [toTriple] using hval

/-- Split a processed product into take × skip (any commutative monoid). -/
theorem pureProduct_split {M : Type*} [CommMonoid M]
    (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (f : Erdos821.S56Core.ProcessedIndex D x jstar → M) :
    (∏ i, f i) =
      (∏ i : {i // delta i = true}, f i.val) *
      (∏ i : {i // delta i = false}, f i.val) := by
  have htake : (∏ i : {i // delta i = true}, f i.val) =
      ∏ i ∈ Finset.univ.filter (fun i => delta i = true), f i := by
    symm
    apply Finset.prod_subtype
    intro i
    simp
  have hskip : (∏ i : {i // delta i = false}, f i.val) =
      ∏ i ∈ Finset.univ.filter (fun i => ¬(delta i = true)), f i := by
    symm
    apply Finset.prod_subtype
    intro i
    constructor
    · intro hmem
      obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hmem
      exact Bool.eq_false_iff.mpr hnot
    · intro hfalse
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hfalse]
      decide
  rw [htake, hskip]
  have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Erdos821.S56Core.ProcessedIndex D x jstar => delta i = true) f
  -- hsplit : (∏ filter true) * (∏ filter ¬true) = ∏ univ
  rw [hsplit]

/-- List product of a reassembled triple. -/
theorem listProduct_ofTriple (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (ve : D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
    (wt : (i : {i // delta i = true}) → ProcessedValue D x jstar i.val)
    (ws : (i : {i // delta i = false}) → ProcessedValue D x jstar i.val) :
    D.listProduct (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s) =
      ve.val * (∏ i : {i // delta i = true}, (wt i).val) *
        (∏ i : {i // delta i = false}, (ws i).val) := by
  have hexc := Erdos821.S56Core.pure_product_exceptional
    (D := D) (x := x) (jstar := jstar)
    (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s) hj hr
  have hpure : Erdos821.S56Core.pureProduct D
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s) =
      (∏ i : {i // delta i = true}, (wt i).val) *
        (∏ i : {i // delta i = false}, (ws i).val) := by
    unfold Erdos821.S56Core.pureProduct
    have hsplit := pureProduct_split (M := ℕ) D x jstar delta
      (fun i => ((ofTriple D x jstar hj hr delta (ve, wt, ws)
        (Erdos821.S56Core.processedSlot D x jstar i)).val))
    rw [hsplit]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      exact ofTriple_take_val D x jstar hj hr delta ve wt ws i
    · apply Finset.prod_congr rfl
      intro i _
      exact ofTriple_skip_val D x jstar hj hr delta ve wt ws i
  have hexc_val : ((fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)).val = ve.val := by
    have h := ofTriple_exc_val D x jstar hj hr delta ve wt ws
    simpa using h
  calc D.listProduct (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)
      = Erdos821.S56Core.pureProduct D
          (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s) *
        ((fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)
          (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)).val := hexc.symm
    _ = _ := by rw [hpure, hexc_val]; ring

/-- Take factor of a reassembled triple. -/
theorem processedFactor_ofTriple (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (ve : D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
    (wt : (i : {i // delta i = true}) → ProcessedValue D x jstar i.val)
    (ws : (i : {i // delta i = false}) → ProcessedValue D x jstar i.val) :
    Erdos821.S56Core.processedFactor D
      (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s) delta =
      ∏ i : {i // delta i = true}, (wt i).val := by
  have htake := processedFactor_eq_takeProd D x jstar
    (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s) delta
  rw [htake]
  apply Finset.prod_congr rfl
  intro i _
  exact ofTriple_take_val D x jstar hj hr delta ve wt ws i

/-- Mellin product of a reassembled triple splits. -/
theorem mellinProd_ofTriple (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ)
    (ve : D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
    (wt : (i : {i // delta i = true}) → ProcessedValue D x jstar i.val)
    (ws : (i : {i // delta i = false}) → ProcessedValue D x jstar i.val) :
    (∏ i : Erdos821.S56Core.ProcessedIndex D x jstar,
      Erdos821.Blueprint.Analytic.mellin
        ((fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)
          (Erdos821.S56Core.processedSlot D x jstar i)).val (nu i)) =
      (∏ i : {i // delta i = true},
        Erdos821.Blueprint.Analytic.mellin (wt i).val (nu i.val)) *
      (∏ i : {i // delta i = false},
        Erdos821.Blueprint.Analytic.mellin (ws i).val (nu i.val)) := by
  have hsplit := pureProduct_split (M := ℂ) D x jstar delta
    (fun i => Erdos821.Blueprint.Analytic.mellin
      ((fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)
        (Erdos821.S56Core.processedSlot D x jstar i)).val (nu i))
  rw [hsplit]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hval := ofTriple_take_val D x jstar hj hr delta ve wt ws i
    -- hval : ((ofTriple ...) ...).val = (wt i).val as ℕ; need mellin equality
    have heq : ((fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)
        (Erdos821.S56Core.processedSlot D x jstar i.val)).val = (wt i).val :=
      hval
    rw [heq]
  · apply Finset.prod_congr rfl
    intro i _
    have hval := ofTriple_skip_val D x jstar hj hr delta ve wt ws i
    have heq : ((fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)
        (Erdos821.S56Core.processedSlot D x jstar i.val)).val = (ws i).val :=
      hval
    rw [heq]

/-- Single-value coefficient with weight 1 is the membership indicator. -/
theorem singleCoeff_eq_indicator (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀) (a : ℕ) :
    Erdos821.S56Core.productCoefficient
      (fun _ : Unit => D.SlotValue x jstar
        (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
      (fun _ v => v.val) (fun _ _ => (1 : ℂ)) a =
      if a ∈ D.slotValues x jstar
        (Erdos821.S56Core.exceptionalSlot D x jstar hj hr) then 1 else 0 := by
  unfold Erdos821.S56Core.productCoefficient
  let hbij : (∀ _ : Unit,
      D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)) ≃
      D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr) :=
    { toFun := fun f => f ()
      invFun := fun v _ => v
      left_inv := fun f => by funext u; cases u; rfl
      right_inv := fun v => rfl }
  have htrans : (∑ f : ∀ _ : Unit, D.SlotValue x jstar
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr),
      if (∏ _ : Unit, (f ()).val) = a then (∏ _ : Unit, (1 : ℂ)) else 0) =
      (∑ v : D.SlotValue x jstar
        (Erdos821.S56Core.exceptionalSlot D x jstar hj hr),
        if v.val = a then (1 : ℂ) else 0) := by
    apply Fintype.sum_equiv hbij
    intro f
    have hb : hbij f = f () := rfl
    simp [hb]
  rw [htrans]
  by_cases hmem : a ∈ D.slotValues x jstar
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)
  · obtain ⟨v0, hv0⟩ : ∃ v : D.SlotValue x jstar
        (Erdos821.S56Core.exceptionalSlot D x jstar hj hr), v.val = a :=
      ⟨⟨a, hmem⟩, rfl⟩
    have hsingle : (Finset.univ.filter
        (fun v : D.SlotValue x jstar
          (Erdos821.S56Core.exceptionalSlot D x jstar hj hr) => v.val = a)) =
        {v0} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro heq
        apply Subtype.ext
        show v.val = v0.val
        rw [heq, hv0]
      · intro heq
        rw [Subtype.ext_iff.mp heq, hv0]
    have hsum : (∑ v : D.SlotValue x jstar
        (Erdos821.S56Core.exceptionalSlot D x jstar hj hr),
        if v.val = a then (1 : ℂ) else 0) = 1 := by
      rw [← Finset.sum_filter, hsingle, Finset.sum_singleton]
    rw [hsum]
    simp [hmem]
  · simp only [hmem, ite_false]
    apply Finset.sum_eq_zero
    intro v _
    split_ifs with heq
    · exfalso
      exact hmem (heq ▸ v.property)
    · rfl

/-- Residual index: exceptional (left) plus skip (right). -/
abbrev RIdx (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) :=
  Unit ⊕ {i : Erdos821.S56Core.ProcessedIndex D x jstar // delta i = false}

abbrev RA (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    : RIdx D x jstar delta → Type :=
  Sum.elim (fun _ : Unit => D.SlotValue x jstar
    (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
    (fun j : {i : Erdos821.S56Core.ProcessedIndex D x jstar // delta i = false} =>
      ProcessedValue D x jstar j.val)

def Rval (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) :
    ∀ i : RIdx D x jstar delta, RA D x jstar hj hr delta i → ℕ :=
  fun i => match i with
  | Sum.inl _ => fun ve => ve.val
  | Sum.inr _ => fun ws => ws.val

def Rweight (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ) :
    ∀ i : RIdx D x jstar delta, RA D x jstar hj hr delta i → ℂ :=
  fun i => match i with
  | Sum.inl _ => fun _ => 1
  | Sum.inr j => fun ws => Erdos821.Blueprint.Analytic.mellin ws.val (nu j.val)

/-- Residual sum over exceptional + skip assignments. -/
def residualSum (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ)
    (t : ℕ) : ℂ :=
  ∑ p : (D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)) ×
      ((i : {i // delta i = false}) → ProcessedValue D x jstar i.val),
    if p.1.val * (∏ i, (p.2 i).val) = t then
      ∏ i, Erdos821.Blueprint.Analytic.mellin (p.2 i).val (nu i.val)
    else 0

/-- Product over a sum splits. -/
theorem prod_sum_split {M : Type*} [CommMonoid M]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α ⊕ β)]
    (f : α ⊕ β → M) :
    (∏ i : α ⊕ β, f i) =
      (∏ a : α, f (Sum.inl a)) * (∏ b : β, f (Sum.inr b)) :=
  Fintype.prod_sum_type f

set_option maxHeartbeats 1200000 in
/-- Product over residual indices equals the residual sum. -/
theorem productCoeff_R_eq_residual (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ)
    (t : ℕ) :
    Erdos821.S56Core.productCoefficient
      (RA D x jstar hj hr delta) (Rval D x jstar hj hr delta)
      (Rweight D x jstar hj hr delta nu) t =
      residualSum D x jstar hj hr delta nu t := by
  unfold Erdos821.S56Core.productCoefficient residualSum
  -- unit equiv (as in singleCoeff, with let for transparency)
  let unitEquiv : (∀ _ : Unit, D.SlotValue x jstar
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)) ≃
      D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr) :=
    { toFun := fun f => f ()
      invFun := fun v _ => v
      left_inv := fun f => by funext u; cases u; rfl
      right_inv := fun v => rfl }
  let e : (∀ i : RIdx D x jstar delta, RA D x jstar hj hr delta i) ≃
      ((D.SlotValue x jstar (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)) ×
        ((i : {i // delta i = false}) → ProcessedValue D x jstar i.val)) :=
    (Equiv.sumPiEquivProdPi (RA D x jstar hj hr delta)).trans
      (Equiv.prodCongr unitEquiv (Equiv.refl _))
  apply Fintype.sum_equiv e
  intro w
  have hprod_val : (∏ i : RIdx D x jstar delta,
      Rval D x jstar hj hr delta i (w i)) =
      (e w).1.val * (∏ i : {i // delta i = false}, ((e w).2 i).val) := by
    have hsplit := prod_sum_split (M := ℕ)
      (fun i : RIdx D x jstar delta => Rval D x jstar hj hr delta i (w i))
    have hunit : (∏ _ : Unit,
        Rval D x jstar hj hr delta (Sum.inl ()) (w (Sum.inl ()))) =
        (e w).1.val := by
      rw [Fintype.prod_unique]
      rfl
    have hskip : (∏ i : {i // delta i = false},
        Rval D x jstar hj hr delta (Sum.inr i) (w (Sum.inr i))) =
        (∏ i : {i // delta i = false}, ((e w).2 i).val) := by
      apply Finset.prod_congr rfl
      intro i _
      rfl
    rw [hsplit, hunit, hskip]
  have hprod_weight : (∏ i : RIdx D x jstar delta,
      Rweight D x jstar hj hr delta nu i (w i)) =
      ∏ i : {i // delta i = false},
        Erdos821.Blueprint.Analytic.mellin (((e w).2 i).val) (nu i.val) := by
    have hsplit := prod_sum_split (M := ℂ)
      (fun i : RIdx D x jstar delta => Rweight D x jstar hj hr delta nu i (w i))
    have hunit : (∏ _ : Unit,
        Rweight D x jstar hj hr delta nu (Sum.inl ()) (w (Sum.inl ()))) = 1 := by
      rw [Fintype.prod_unique]
      rfl
    have hskip : (∏ i : {i // delta i = false},
        Rweight D x jstar hj hr delta nu (Sum.inr i) (w (Sum.inr i))) =
        (∏ i : {i // delta i = false},
          Erdos821.Blueprint.Analytic.mellin (((e w).2 i).val) (nu i.val)) := by
      apply Finset.prod_congr rfl
      intro i _
      rfl
    rw [hsplit, hunit, hskip, one_mul]
  rw [hprod_val, hprod_weight]

set_option maxHeartbeats 1200000 in
/-- Residual sum equals the rough core with skip coefficients. -/
theorem residualSum_eq_roughCore (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ)
    (t : ℕ) :
    residualSum D x jstar hj hr delta nu t =
      Erdos821.S56Core.roughCore x (Real.exp (D.c₁ * D.scale x jstar))
        (Real.exp (D.c₂ * D.scale x jstar)) 0
        (processedCoefficient D x jstar delta false nu) t := by
  have hR := productCoeff_R_eq_residual D x jstar hj hr delta nu t
  rw [← hR]
  -- Split the residual product into exceptional × skip via the generic
  -- sum convolution on `Unit ⊕ skip` (no subtype transports).
  have hvalA : ∀ (_ : Unit) (a : D.SlotValue x jstar
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr)), 0 < a.val := by
    intro _ a
    have hmem : a.val ∈ D.slotValues x jstar
        (Erdos821.S56Core.exceptionalSlot D x jstar hj hr) := a.property
    have hmem' : a.val ∈
        (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x jstar)⌉₊
          ⌊Real.exp (D.c₂ * D.scale x jstar)⌋₊).filter (rough (W x)) := by
      have heq := slotValues_exc D x jstar hj hr
      exact Eq.subst (motive := fun (tt : Finset ℕ) => a.val ∈ tt) heq hmem
    have hlo : ⌈Real.exp (D.c₁ * D.scale x jstar)⌉₊ ≤ a.val :=
      (Finset.mem_filter.mp hmem').1 |> Finset.mem_Icc.mp |>.1
    have hexp : (0 : ℝ) < Real.exp (D.c₁ * D.scale x jstar) := Real.exp_pos _
    have hceil : (0 : ℝ) < (⌈Real.exp (D.c₁ * D.scale x jstar)⌉₊ : ℕ) := by
      rw [Nat.cast_pos]
      exact Nat.ceil_pos.mpr hexp
    have hpos : (0 : ℝ) < (a.val : ℝ) :=
      lt_of_lt_of_le hceil (Nat.cast_le.mpr hlo)
    exact_mod_cast hpos
  have hvalB : ∀ (j : {i : Erdos821.S56Core.ProcessedIndex D x jstar // delta i = false})
      (b : ProcessedValue D x jstar j.val), 0 < b.val := by
    intro j b
    have hmem : b.val ∈ D.band x
        (Erdos821.S56Core.processedSlot D x jstar j.val).1.val := b.property
    have hprime : b.val.Prime := (Finset.mem_filter.mp hmem).2
    exact hprime.pos
  have hConv := Erdos821.P6Sum.sumCoefficientTask_proof
    (ι := Unit)
    (κ := {i : Erdos821.S56Core.ProcessedIndex D x jstar // delta i = false})
    (A := fun _ : Unit => D.SlotValue x jstar
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
    (B := fun j : {i : Erdos821.S56Core.ProcessedIndex D x jstar // delta i = false} =>
      ProcessedValue D x jstar j.val)
    (valA := fun _ v => v.val) (valB := fun _ q => q.val)
    (weightA := fun _ _ => (1 : ℂ))
    (weightB := fun j w => Erdos821.Blueprint.Analytic.mellin w.val (nu j.val))
    hvalA hvalB t
  -- Transport the convolution across the definitional identification of
  -- `RA/Rval/Rweight` with the `Sum.elim` family.
  have hTrans : Erdos821.S56Core.productCoefficient
      (RA D x jstar hj hr delta) (Rval D x jstar hj hr delta)
      (Rweight D x jstar hj hr delta nu) t =
      (∑ pr ∈ t.divisorsAntidiagonal,
        Erdos821.S56Core.productCoefficient
          (fun _ : Unit => D.SlotValue x jstar
            (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
          (fun _ v => v.val) (fun _ _ => (1 : ℂ)) pr.1 *
        Erdos821.S56Core.productCoefficient
          (fun j : {i : Erdos821.S56Core.ProcessedIndex D x jstar // delta i = false} =>
            ProcessedValue D x jstar j.val)
          (fun _ q => q.val)
          (fun j w => Erdos821.Blueprint.Analytic.mellin w.val (nu j.val)) pr.2) := by
    convert hConv using 1 <;> congr 1 <;> funext i <;> cases i <;> rfl
  rw [hTrans]
  -- Exceptional factor is the membership indicator (proved above).
  have hA : ∀ a : ℕ,
      Erdos821.S56Core.productCoefficient
        (fun _ : Unit => D.SlotValue x jstar
          (Erdos821.S56Core.exceptionalSlot D x jstar hj hr))
        (fun _ v => v.val) (fun _ _ => (1 : ℂ)) a =
      (if a ∈ D.slotValues x jstar
        (Erdos821.S56Core.exceptionalSlot D x jstar hj hr) then (1 : ℂ) else 0) :=
    fun a => singleCoeff_eq_indicator D x jstar hj hr a
  -- Skip factor is the processed coefficient by definition.
  have hB : ∀ b : ℕ,
      Erdos821.S56Core.productCoefficient
        (fun j : {i : Erdos821.S56Core.ProcessedIndex D x jstar // delta i = false} =>
          ProcessedValue D x jstar j.val)
        (fun _ q => q.val)
        (fun j w => Erdos821.Blueprint.Analytic.mellin w.val (nu j.val)) b =
      processedCoefficient D x jstar delta false nu b :=
    fun _ => rfl
  simp_rw [hA, hB]
  -- The resulting divisor sum is `roughCore` by definition.
  unfold Erdos821.S56Core.roughCore
  apply Finset.sum_congr rfl
  intro pr _
  have hmem := mem_slotValues_exc_iff D x jstar hj hr pr.1
  simp only [hmem, mellin_zero, ite_mul, one_mul, zero_mul]

/-- Separating the take assignments factors the exact finite list sum. -/
theorem listCoefficient_split (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 1 ≤ D.r₀)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool)
    (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ)
    (e t : ℕ) (he : 0 < e) (M : ℂ) :
    (∑ z : D.Lists x jstar,
      if D.listProduct z = e * t ∧
          Erdos821.S56Core.processedFactor D z delta = e then
        M * ∏ i, Erdos821.Blueprint.Analytic.mellin
          (z (Erdos821.S56Core.processedSlot D x jstar i)).val (nu i)
      else 0) =
    processedCoefficient D x jstar delta true nu e * M *
      residualSum D x jstar hj hr delta nu t := by
  let T := (i : {i // delta i = true}) → ProcessedValue D x jstar i.val
  let R := D.SlotValue x jstar
      (Erdos821.S56Core.exceptionalSlot D x jstar hj hr) ×
      ((i : {i // delta i = false}) → ProcessedValue D x jstar i.val)
  let reindex : (T × R) ≃ D.Lists x jstar :=
    { toFun := fun p => (tripleEquiv D x jstar hj hr delta).symm
        (p.2.1, p.1, p.2.2)
      invFun := fun z =>
        let p := tripleEquiv D x jstar hj hr delta z
        (p.2.1, p.1, p.2.2)
      left_inv := fun p => by
        simp only [Equiv.apply_symm_apply, Prod.mk.eta]
      right_inv := fun z => by
        simp only [Prod.mk.eta, Equiv.symm_apply_apply] }
  calc
    _ = ∑ p : T × R,
        (if (∏ i, (p.1 i).val) = e then
          ∏ i, Erdos821.Blueprint.Analytic.mellin (p.1 i).val (nu i.val)
        else 0) * M *
        (if p.2.1.val * (∏ i, (p.2.2 i).val) = t then
          ∏ i, Erdos821.Blueprint.Analytic.mellin (p.2.2 i).val (nu i.val)
        else 0) := by
      symm
      apply Fintype.sum_equiv reindex
      rintro ⟨wt, ve, ws⟩
      change _ = if D.listProduct
          (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s) = e * t ∧
          Erdos821.S56Core.processedFactor D
            (fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s) delta = e then
          M * ∏ i, Erdos821.Blueprint.Analytic.mellin
            ((fun s => ofTriple D x jstar hj hr delta (ve, wt, ws) s)
              (Erdos821.S56Core.processedSlot D x jstar i)).val (nu i)
        else 0
      rw [listProduct_ofTriple, processedFactor_ofTriple, mellinProd_ofTriple]
      by_cases hw : (∏ i, (wt i).val) = e
      · have hc : ve.val * (∏ i, (wt i).val) * (∏ i, (ws i).val) = e * t ↔
            ve.val * (∏ i, (ws i).val) = t := by
          rw [hw]
          have hh : ve.val * e * (∏ i, (ws i).val) =
              e * (ve.val * (∏ i, (ws i).val)) := by ring
          rw [hh]
          exact Nat.mul_left_cancel_iff he
        simp only [hc]
        by_cases hs : ve.val * (∏ i, (ws i).val) = t
        · simp only [hw, hs, and_self, ite_true]
          ring
        · simp only [hw, hs, and_true, ite_true, ite_false, mul_zero]
      · simp only [hw, and_false, ite_false, zero_mul]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold processedCoefficient Erdos821.S56Core.productCoefficient residualSum
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl

/-- Main split: exact finite coefficient factorization. -/
theorem SlotCoefficientSplitTask_proof : SlotCoefficientSplitTask := by
  intro D x jstar hj hr hdisj hrough delta nu u e hu he
  by_cases hdiv : e ∣ u
  · by_cases hfree : Erdos821.S56Core.GroupFree (D.groups x) e
    · -- e ∣ u and GroupFree: main identity via triple equiv + residual = roughCore
      have hFu_eq : groupFreePart (D.groups x) u =
          e * groupFreePart (D.groups x) (u / e) :=
        Erdos821.S56Core.groupFreePart_divisor_mul _ u e hu he hdiv hfree
      have hM_eq : markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u =
          markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) (u / e) :=
        Erdos821.S56Core.markWeight_divisor _ u e hdiv hfree _ _
      rw [if_pos hdiv, hFu_eq, hM_eq]
      rw [listCoefficient_split D x jstar hj hr delta nu e
        (groupFreePart (D.groups x) (u / e)) he]
      rw [residualSum_eq_roughCore]
    · -- e ∣ u but not GroupFree: both sides 0 (takeCoeff vanishes, LHS empty)
      have hLHS : (∑ z : D.Lists x jstar,
          if D.listProduct z = groupFreePart (D.groups x) u ∧
            Erdos821.S56Core.processedFactor D z delta = e then
            (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℂ) *
              ∏ i, Erdos821.Blueprint.Analytic.mellin
                (z (Erdos821.S56Core.processedSlot D x jstar i)).val (nu i)
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        have hfree_z := processedFactor_GroupFree D x jstar hdisj z delta
        have hne : Erdos821.S56Core.processedFactor D z delta ≠ e := by
          intro heq
          exact hfree (heq ▸ hfree_z)
        have hcond : ¬(D.listProduct z = groupFreePart (D.groups x) u ∧
            Erdos821.S56Core.processedFactor D z delta = e) := by
          intro hcon
          exact hne hcon.2
        simp [hcond]
      have hRHS_take : processedCoefficient D x jstar delta true nu e = 0 :=
        takeCoeff_eq_zero_of_not_GroupFree D x jstar hdisj delta nu e hfree
      simp [hdiv, hLHS, hRHS_take]
  · -- ¬(e ∣ u): both sides 0 (LHS empty via dvd_trans, RHS via if_neg)
    have hLHS : (∑ z : D.Lists x jstar,
        if D.listProduct z = groupFreePart (D.groups x) u ∧
          Erdos821.S56Core.processedFactor D z delta = e then
          (markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) u : ℂ) *
            ∏ i, Erdos821.Blueprint.Analytic.mellin
              (z (Erdos821.S56Core.processedSlot D x jstar i)).val (nu i)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      have hdvd : Erdos821.S56Core.processedFactor D z delta ∣ D.listProduct z :=
        processedFactor_dvd_listProduct D x jstar hj hr z delta
      have hFu_dvd : groupFreePart (D.groups x) u ∣ u :=
        Erdos821.S56Core.groupFreePart_dvd _ u hu
      by_cases hcon : D.listProduct z = groupFreePart (D.groups x) u ∧
          Erdos821.S56Core.processedFactor D z delta = e
      · exfalso
        obtain ⟨hlist, htake⟩ := hcon
        have he_dvd_Fu : e ∣ groupFreePart (D.groups x) u := by
          rw [← htake, ← hlist]
          exact hdvd
        exact hdiv (he_dvd_Fu.trans hFu_dvd)
      · simp [hcon]
    simp [hdiv, hLHS]

/-- The proof has exactly the lead task's frozen type. -/
example : Erdos821.S56Core.SlotCoefficientSplitTask := SlotCoefficientSplitTask_proof


end Erdos821.P6Split

end
end

-- Source module Erdos821.S56.TypeIIProof
section
namespace Erdos821.S56Core

theorem slot_coefficient_split : SlotCoefficientSplitTask := by
  change Erdos821.P6Split.SlotCoefficientSplitTask
  exact Erdos821.P6Split.SlotCoefficientSplitTask_proof

end Erdos821.S56Core

namespace Erdos821.Blueprint

/-- Section 5 Type II estimate, with shifted cancellation as its input. -/
theorem typeII_estimate_proof (hc : ClassicalInputs) (hshift : ShiftEstimate) :
    TypeIIEstimate :=
  S56Core.typeII_of_slot_split hc hshift S56Core.slot_coefficient_split

example : Erdos821.Blueprint.typeII_estimate_statement := @typeII_estimate_proof

end Erdos821.Blueprint

end

-- Source module Erdos821.P9.PairSieve
section
open scoped BigOperators

namespace Erdos821.P9Core

noncomputable section

/-- The two local bad events for the product of two variables. -/
theorem pair_bad_residue_counts (p : ℕ) [NeZero p] (hp : p.Prime) :
    (Finset.univ.filter (fun v : ZMod p × ZMod p => v.1 * v.2 = 0)).card = 2 * p - 1 ∧
    (Finset.univ.filter (fun v : ZMod p × ZMod p => v.1 * v.2 = 1)).card = p - 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let leftAxis : Finset (ZMod p × ZMod p) := Finset.univ.image fun y => (0, y)
  let rightAxis : Finset (ZMod p × ZMod p) := Finset.univ.image fun x => (x, 0)
  have hleft : leftAxis.card = p := by
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      exact congrArg Prod.snd hab)]
    simp [ZMod.card]
  have hright : rightAxis.card = p := by
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      exact congrArg Prod.fst hab)]
    simp [ZMod.card]
  have hzero : Finset.univ.filter (fun v : ZMod p × ZMod p => v.1 * v.2 = 0) =
      leftAxis ∪ rightAxis := by
    ext v
    rcases v with ⟨x, y⟩
    simp [leftAxis, rightAxis, mul_eq_zero, eq_comm]
  have hinter : leftAxis ∩ rightAxis = {(0, 0)} := by
    ext v
    rcases v with ⟨x, y⟩
    simp [leftAxis, rightAxis, Prod.mk.injEq, and_comm, eq_comm]
  have hzeroCard : (Finset.univ.filter (fun v : ZMod p × ZMod p => v.1 * v.2 = 0)).card = 2 * p - 1 := by
    have hcard := Finset.card_union_add_card_inter leftAxis rightAxis
    rw [hleft, hright, hinter, Finset.card_singleton] at hcard
    rw [hzero]
    omega
  let unitGraph : Finset (ZMod p × ZMod p) :=
    Finset.univ.image fun u : (ZMod p)ˣ => ((u : ZMod p), ((u⁻¹ : (ZMod p)ˣ) : ZMod p))
  have hone : Finset.univ.filter (fun v : ZMod p × ZMod p => v.1 * v.2 = 1) = unitGraph := by
    ext v
    constructor
    · intro hv
      have hxy := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨Units.mkOfMulEqOne v.1 v.2 hxy, Finset.mem_univ _, by cases v; rfl⟩
    · intro hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.val_inv⟩
  have hgraph : unitGraph.card = p - 1 := by
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      apply Units.ext
      exact congrArg Prod.fst hab)]
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  exact ⟨hzeroCard, by rw [hone, hgraph]⟩

def pairNu (p : ℕ) (belowW banned : Bool) : ℝ :=
  (if belowW then 2 * (p : ℝ) - 1 else 0) +
    (if banned then (p : ℝ) - 1 else 0)

def pairDensity (p : ℕ) (belowW banned : Bool) : ℝ :=
  (pairNu p belowW banned : ℝ) / (p : ℝ) ^ 2

theorem pair_density_bound (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (a b : Bool) :
    0 ≤ pairDensity p a b ∧ pairDensity p a b ≤ 3 / (p : ℝ) ∧
      pairDensity p a b ≤ 7 / 9 := by
  have hp0 : 0 < p := hp.pos
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hpR3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hprod : 0 ≤ ((p : ℝ) - 3) * (7 * p - 6) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hnu : 0 ≤ pairNu p a b := by
    cases a <;> cases b <;> simp [pairNu] <;> linarith
  have hupper : pairNu p a b ≤ 3 * p := by
    cases a <;> cases b <;> simp [pairNu] <;> linarith
  have hsmall : pairNu p a b ≤ (7 / 9 : ℝ) * p ^ 2 := by
    cases a <;> cases b <;> simp [pairNu] <;> nlinarith [hprod]
  constructor
  · exact div_nonneg hnu (sq_nonneg _)
  constructor
  · have h := div_le_div_of_nonneg_right hupper (sq_nonneg (p : ℝ))
    calc
      pairNu p a b / (p : ℝ) ^ 2 ≤ (3 * p) / (p : ℝ) ^ 2 := h
      _ = 3 / (p : ℝ) := by field_simp [ne_of_gt hpR]
  · have h' : (pairNu p a b : ℝ) / (p : ℝ) ^ 2 ≤ (7 / 9 : ℝ) := by
      calc
        pairNu p a b / (p : ℝ) ^ 2 ≤ ((7 / 9 : ℝ) * p ^ 2) / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hsmall (sq_nonneg (p : ℝ))
        _ = 7 / 9 := by field_simp [ne_of_gt hpR]
    simpa [pairDensity] using h'

theorem mask_factor (p : ℕ) (hp : p.Prime) (q : ℝ) :
    1 - q + q / (1 - 1 / (p : ℝ)) = 1 + q / ((p : ℝ) - 1) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR1 : (p : ℝ) - 1 ≠ 0 := by
    have hp2 : 2 ≤ p := hp.two_le
    exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (by omega : 1 < p)))
  field_simp [hpR, hpR1]
  <;> ring

theorem banned_factor_bound (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    1 - pairDensity p true true ≤ (1 - 1 / (p : ℝ)) ^ 3 ∧
      1 - pairDensity p false true ≤
        (1 - 1 / (p : ℝ)) * (1 + 2 / (p : ℝ) ^ 2) := by
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  constructor
  · have h : pairDensity p true true = (3 * p - 2) / (p : ℝ) ^ 2 := by
      simp [pairDensity, pairNu]
      <;> ring
    rw [h]
    have hineq : 1 - (3 * (p : ℝ) - 2) / (p : ℝ) ^ 2 ≤
        (1 - 1 / (p : ℝ)) ^ 3 := by
      have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hp1 : (p : ℝ) ≠ 0 := ne_of_gt hpR
      field_simp [hp1]
      nlinarith [hp3R]
    exact hineq
  · have h : pairDensity p false true = ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
      simp [pairDensity, pairNu]
      <;> ring
    rw [h]
    have hineq : 1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤
        (1 - 1 / (p : ℝ)) * (1 + 2 / (p : ℝ) ^ 2) := by
      have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hp1 : (p : ℝ) ≠ 0 := ne_of_gt hpR
      field_simp [hp1]
      nlinarith [hp3R]
    exact hineq


end

end Erdos821.P9Core

end

-- Source module Erdos821.P9.MaskEuler
section
open scoped BigOperators

namespace Erdos821.P9Core

noncomputable section

def maskTerm (P : Finset ℕ) (q : ℝ) (A : Finset ℕ) : ℝ :=
  q ^ A.card * (1 - q) ^ (P.card - A.card) *
    ∏ p ∈ A, (1 - 1 / (p : ℝ))⁻¹

def maskSum (P : Finset ℕ) (q : ℝ) : ℝ :=
  ∑ A ∈ P.powerset, maskTerm P q A

theorem mask_expectation (P : Finset ℕ) (q : ℝ) :
    maskSum P q = ∏ p ∈ P, (1 - q + q / (1 - 1 / (p : ℝ))) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [maskSum, maskTerm]
  | @insert p P hp ih =>
      have hdisj : Disjoint P.powerset (P.powerset.image (insert p)) := by
        refine Finset.disjoint_left.mpr ?_
        intro A hA hImage
        obtain ⟨B, hB, hEq⟩ := Finset.mem_image.mp hImage
        have hnot : p ∉ A := Finset.notMem_of_mem_powerset_of_notMem hA hp
        have hmem : p ∈ A := by rw [← hEq]; simp
        exact hnot hmem
      have hsumImage (f : Finset ℕ → ℝ) :
          (∑ A ∈ P.powerset.image (insert p), f A) =
            ∑ A ∈ P.powerset, f (insert p A) := by
        rw [Finset.sum_image (by
          intro A hA B hB hEq
          have hnotA : p ∉ A := Finset.notMem_of_mem_powerset_of_notMem hA hp
          have hnotB : p ∉ B := Finset.notMem_of_mem_powerset_of_notMem hB hp
          apply Finset.ext
          intro n
          by_cases hnp : n = p
          · subst n
            simp [hnotA, hnotB]
          · have hx := congrArg (fun s : Finset ℕ => n ∈ s) hEq
            simpa [Finset.mem_insert, hnp] using hx)]
      have hfirst :
          (∑ A ∈ P.powerset, maskTerm (insert p P) q A) =
            (1 - q) * maskSum P q := by
        calc
          (∑ A ∈ P.powerset, maskTerm (insert p P) q A) =
              ∑ A ∈ P.powerset, (1 - q) * maskTerm P q A := by
            apply Finset.sum_congr rfl
            intro A hA
            have hAcard : A.card ≤ P.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
            have hexp : P.card + 1 - A.card = (P.card - A.card) + 1 := by omega
            have hnot : p ∉ A := Finset.notMem_of_mem_powerset_of_notMem hA hp
            simp [maskTerm, Finset.card_insert_of_notMem hp, hexp, hnot, pow_succ]
            ring
          _ = (1 - q) * maskSum P q := by simp [maskSum, Finset.mul_sum]
      have hsecond :
          (∑ A ∈ P.powerset.image (insert p), maskTerm (insert p P) q A) =
            (q * (1 - 1 / (p : ℝ))⁻¹) * maskSum P q := by
        rw [hsumImage]
        calc
          (∑ A ∈ P.powerset, maskTerm (insert p P) q (insert p A)) =
              ∑ A ∈ P.powerset,
                (q * (1 - 1 / (p : ℝ))⁻¹) * maskTerm P q A := by
            apply Finset.sum_congr rfl
            intro A hA
            have hAcard : A.card ≤ P.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
            have hAcard' : (insert p A).card = A.card + 1 := Finset.card_insert_of_notMem
              (Finset.notMem_of_mem_powerset_of_notMem hA hp)
            have hPcard : (insert p P).card = P.card + 1 := Finset.card_insert_of_notMem hp
            have hexp : P.card + 1 - (A.card + 1) = P.card - A.card := by omega
            have hnot : p ∉ A := Finset.notMem_of_mem_powerset_of_notMem hA hp
            simp [maskTerm, hPcard, hAcard', hexp, Finset.prod_insert, hnot, pow_succ]
            ring
          _ = (q * (1 - 1 / (p : ℝ))⁻¹) * maskSum P q := by
            simp [maskSum, Finset.mul_sum]
      rw [maskSum, Finset.powerset_insert, Finset.sum_union hdisj,
        hfirst, hsecond, ih, Finset.prod_insert hp]
      ring


abbrev PermissionIndex (P : Finset ℕ) := {p // p ∈ P}

def permissionEventTerm (P : Finset ℕ) (q : ℝ) (n : ℕ)
    (allow : PermissionIndex P → Bool) : ℝ :=
  ∏ p : PermissionIndex P,
    (if allow p then q else 1 - q) *
      (if allow p then 1 else if p.val ∣ n then 0 else 1)

def permissionEventSum (P : Finset ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  ∑ allow : PermissionIndex P → Bool, permissionEventTerm P q n allow

theorem permission_event_sum_eq (P : Finset ℕ) (q : ℝ) (n : ℕ) :
    permissionEventSum P q n =
      q ^ (P.filter fun p => p ∣ n).card := by
  classical
  calc
    permissionEventSum P q n =
        ∏ p : PermissionIndex P,
          ∑ b : Bool,
            (if b then q else 1 - q) *
              (if b then 1 else if p.val ∣ n then 0 else 1) := by
      unfold permissionEventSum permissionEventTerm
      exact (Fintype.prod_sum
        (κ := fun _ : PermissionIndex P => Bool)
        (f := fun p b =>
          (if b then q else 1 - q) *
            (if b then 1 else if p.val ∣ n then 0 else 1))).symm
    _ = ∏ p : PermissionIndex P, (if p.val ∣ n then q else 1) := by
      apply Fintype.prod_congr
      intro p
      by_cases hp : p.val ∣ n <;> simp [hp] <;> ring
    _ = ∏ p ∈ P, (if p ∣ n then q else 1) := by
      exact Finset.prod_coe_sort P (fun p => if p ∣ n then q else 1)
    _ = q ^ (P.filter fun p => p ∣ n).card := by
      rw [← Finset.prod_filter (s := P) (p := fun p : ℕ => p ∣ n)
        (f := fun _ => q)]
      simp


def permissionGroupEuler (P : Finset ℕ) (q : ℝ) : ℝ :=
  ∏ p ∈ P, (1 + q / ((p : ℝ) - 1))

def permissionMarkedEuler (P : Finset ℕ) (q : ℝ) : ℝ :=
  permissionGroupEuler P q *
    (∑ p ∈ P, 1 / ((p : ℝ) - 1 + q)) / (∑ p ∈ P, 1 / (p : ℝ))

/-- The marked harmonic factor dominates the permission Euler product. -/
theorem permission_euler_le_marked (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (hne : P.Nonempty) :
    permissionGroupEuler P q ≤ permissionMarkedEuler P q := by
  classical
  have hp1 (p : ℕ) (hp : p ∈ P) : (1 : ℝ) < p := by
    exact_mod_cast (hP p hp).one_lt
  have hV : 0 < ∑ p ∈ P, 1 / (p : ℝ) := by
    apply Finset.sum_pos
    · intro p hp
      exact one_div_pos.mpr (lt_trans zero_lt_one (hp1 p hp))
    · exact hne
  have hsum : (∑ p ∈ P, 1 / (p : ℝ)) ≤
      ∑ p ∈ P, 1 / ((p : ℝ) - 1 + q) := by
    apply Finset.sum_le_sum
    intro p hp
    have hden : 0 < (p : ℝ) - 1 + q := by linarith [hp1 p hp]
    exact one_div_le_one_div_of_le hden (by linarith [hp1 p hp, hq'])
  have hF : 0 ≤ permissionGroupEuler P q := by
    apply Finset.prod_nonneg
    intro p hp
    have hden : 0 < (p : ℝ) - 1 := by linarith [hp1 p hp]
    exact add_nonneg zero_le_one (div_nonneg hq hden.le)
  unfold permissionMarkedEuler
  exact (le_div_iff₀ hV).mpr (mul_le_mul_of_nonneg_left hsum hF)


end

end Erdos821.P9Core

end
