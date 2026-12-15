module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU008
public import XU012
public import XU021
public import XU022
public import XU023
public import XUCommon

@[expose] public section

-- Source module Erdos821.S56.WeightBound
section
noncomputable section
open Filter
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem aQ_nonneg (D : BandData) (x : ℝ) (jstar v : ℕ) : 0 ≤ D.aQ x jstar v := by
  unfold BandData.aQ
  positivity

theorem band_weight_nonneg (D : BandData) (x : ℝ) (jstar u : ℕ) : 0 ≤ D.weight x jstar u :=
  mul_nonneg (aQ_nonneg D x jstar _) (markWeight_nonneg _ _ D.geometry.damping.1.le _ u)

theorem band_weight_bound (D : BandData) (hD : D.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop, ∀ u : ℕ,
      D.weight x jstar u ≤ L x ^ C * ((groupFreePart (D.groups x) u).divisors.card : ℝ) := by
  obtain ⟨C, hC, hmark⟩ := Erdos821.P6Sq.markWeight_log_bound D.geometry
  refine ⟨C, hC, ?_⟩
  intro jstar
  have hslot := Erdos821.P6Slot.slotMultiplicityTask_proof D hD jstar
  have hdata := hD
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, hcmin, hcmax, hevent⟩ := hdata
  filter_upwards [hslot, hmark, hevent] with x hx hm hvalid
  intro u
  have hm0 := markWeight_nonneg (D.groups x) D.geometry.q D.geometry.damping.1.le
    (fun _ => D.geometry.ell) u
  have ha0 := aQ_nonneg D x jstar (groupFreePart (D.groups x) u)
  have h := mul_le_mul (hx _) (hm (D.groups x) hvalid.1 u) hm0
    (Nat.cast_nonneg (groupFreePart (D.groups x) u).divisors.card :
      (0 : ℝ) ≤ (groupFreePart (D.groups x) u).divisors.card)
  simpa only [BandData.weight, mul_comm] using h

theorem band_weight_divisor_bound (D : BandData) (hD : D.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop, ∀ u : ℕ, 0 < u →
      D.weight x jstar u ≤ L x ^ C * (u.divisors.card : ℝ) := by
  obtain ⟨C, hC, hx⟩ := band_weight_bound D hD
  refine ⟨C, hC, ?_⟩
  intro jstar
  filter_upwards [hx jstar, tendsto_L.eventually (eventually_gt_atTop 0)] with x hx hL
  intro u hu
  have hcard : ((groupFreePart (D.groups x) u).divisors.card : ℝ) ≤ u.divisors.card := by
    exact_mod_cast Finset.card_le_card
      (Nat.divisors_subset_of_dvd hu.ne' (groupFreePart_dvd (D.groups x) u hu))
  exact (hx u).trans (mul_le_mul_of_nonneg_left hcard (Real.rpow_nonneg hL.le _))


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.GroupTailFinite
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- The positive group/free decomposition is an injective finite change of
variables. Multiplying harmonic mass by N bounds ordinary mass up to N. -/
theorem finite_group_tail_bound (G : PrimeGroups) (q : ℝ) (hq : 0 ≤ q)
    (t : Fin G.size → ℕ) (w : ℕ → ℝ) (hw : ∀ v, 0 ≤ w v)
    (N : ℕ) (Y : ℝ) (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 N)
    (hbad : ∀ u ∈ s, Y < (groupPart G u : ℝ)) :
    (∑ u ∈ s, w (groupFreePart G u) * markWeight G q t u) ≤
      (N : ℝ) * (∑ v ∈ Finset.Icc 1 N, w v / v) *
        ∑ r ∈ Finset.Icc 1 N,
          if groupFreePart G r = 1 ∧ Y < (r : ℝ) then markWeight G q t r / r else 0 := by
  let f : ℕ → ℕ × ℕ := fun u => (groupFreePart G u, groupPart G u)
  let R := (Finset.Icc 1 N).filter (fun r => groupFreePart G r = 1 ∧ Y < (r : ℝ))
  let A : ℕ × ℕ → ℝ := fun p => (w p.1 / p.1) * (markWeight G q t p.2 / p.2)
  have hpos (u : ℕ) (hu : u ∈ s) : 0 < u := (Finset.mem_Icc.mp (hs hu)).1
  have hsub : s.image f ⊆ (Finset.Icc 1 N) ×ˢ R := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    have hu0 := hpos u hu
    obtain ⟨hprod, hpure, hweight⟩ := group_components G u hu0 q t
    have hulo := (Finset.mem_Icc.mp (hs hu)).2
    have hvN := (Nat.le_of_dvd hu0 (groupFreePart_dvd G u hu0)).trans hulo
    have hrN := (Nat.le_of_dvd hu0 (groupPart_dvd G u hu0)).trans hulo
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨groupFreePart_pos G u, hvN⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨groupPart_pos G u, hrN⟩, hpure, hbad u hu⟩⟩
  have hinj : Set.InjOn f s := by
    intro u hu v hv heq
    have he1 := congrArg Prod.fst heq
    have he2 := congrArg Prod.snd heq
    change groupFreePart G u = groupFreePart G v at he1
    change groupPart G u = groupPart G v at he2
    have hu' := (group_components G u (hpos u hu) q t).1
    have hv' := (group_components G v (hpos v hv) q t).1
    calc
      u = groupFreePart G u * groupPart G u := hu'.symm
      _ = groupFreePart G v * groupPart G v := by rw [he1, he2]
      _ = v := hv'
  have hA (p : ℕ × ℕ) : 0 ≤ A p :=
    mul_nonneg (div_nonneg (hw _) (Nat.cast_nonneg _))
      (div_nonneg (markWeight_nonneg G q hq t _) (Nat.cast_nonneg _))
  have hpoint (u : ℕ) (hu : u ∈ s) :
      w (groupFreePart G u) * markWeight G q t u ≤ (N : ℝ) * A (f u) := by
    obtain ⟨hprod, hpure, hweight⟩ := group_components G u (hpos u hu) q t
    have hv : (0 : ℝ) < groupFreePart G u := by exact_mod_cast groupFreePart_pos G u
    have hr : (0 : ℝ) < groupPart G u := by exact_mod_cast groupPart_pos G u
    have hprodR : (u : ℝ) = (groupFreePart G u : ℝ) * (groupPart G u : ℝ) := by
      exact_mod_cast hprod.symm
    have heq : w (groupFreePart G u) * markWeight G q t u = (u : ℝ) * A (f u) := by
      rw [hweight, hprodR]
      dsimp [A, f]
      field_simp [hv.ne', hr.ne']
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ (hA _)
    exact_mod_cast (Finset.mem_Icc.mp (hs hu)).2
  calc
    _ ≤ ∑ u ∈ s, (N : ℝ) * A (f u) := Finset.sum_le_sum (fun u hu => hpoint u hu)
    _ = (N : ℝ) * ∑ u ∈ s, A (f u) := (Finset.mul_sum _ _ _).symm
    _ = (N : ℝ) * ∑ p ∈ s.image f, A p := by rw [Finset.sum_image hinj]
    _ ≤ (N : ℝ) * ∑ p ∈ (Finset.Icc 1 N) ×ˢ R, A p :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hA p))
        (Nat.cast_nonneg N)
    _ = (N : ℝ) * (∑ v ∈ Finset.Icc 1 N, w v / v) *
        ∑ r ∈ R, markWeight G q t r / r := by
      simp only [A, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    _ = _ := by rw [Finset.sum_filter]

theorem band_group_tail_bound (D : BandData) (x : ℝ) (jstar N : ℕ) (Y : ℝ) :
    (∑ u ∈ Finset.Icc 1 N,
      if Y < (groupPart (D.groups x) u : ℝ) then D.weight x jstar u else 0) ≤
      (N : ℝ) * D.harmonicQ x jstar *
        ∑ r ∈ Finset.Icc 1 N,
          if groupFreePart (D.groups x) r = 1 ∧ Y < (r : ℝ) then
            markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) r / r else 0 := by
  let s := (Finset.Icc 1 N).filter (fun u => Y < (groupPart (D.groups x) u : ℝ))
  have h := finite_group_tail_bound (D.groups x) D.geometry.q D.geometry.damping.1.le
    (fun _ => D.geometry.ell) (D.aQ x jstar) (aQ_nonneg D x jstar) N Y s
    (Finset.filter_subset _ _) (fun u hu => (Finset.mem_filter.mp hu).2)
  rw [← Finset.sum_filter]
  refine h.trans ?_
  have htail0 : 0 ≤ ∑ r ∈ Finset.Icc 1 N,
      if groupFreePart (D.groups x) r = 1 ∧ Y < (r : ℝ) then
        markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) r / r else 0 := by
    apply Finset.sum_nonneg
    intro r _
    split_ifs
    · exact div_nonneg (markWeight_nonneg _ _ D.geometry.damping.1.le _ _) (Nat.cast_nonneg r)
    · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ htail0
  exact mul_le_mul_of_nonneg_left (harmonic_aQ_le D x jstar N) (Nat.cast_nonneg N)


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.GroupTail
section
noncomputable section
open Filter
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem tilted_group_mass : TiltedGroupMassTask :=
  Erdos821.P6Mass.TiltedGroupMassTask_proof

example : TiltedGroupMassTask = Erdos821.P6Mass.TiltedGroupMassTask := rfl

/-- The paper's discarded group part has exponentially small ordinary mass.
The log power is independent of splitting precision and of the rough band. -/
theorem ordinary_group_tail (hc : ClassicalInputs) (D : BandData) (hD : D.Valid)
    (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ, ∀ N : ℕ,
      (∑ u ∈ Finset.Icc 1 N,
        if x ^ sigma < (groupPart (D.groups x) u : ℝ) then D.weight x jstar u else 0) ≤
        (N : ℝ) * L x ^ C * Real.exp (-sigma * L x ^ (1 - D.geometry.d)) := by
  obtain ⟨CQ, hCQ, hQ⟩ := harmonicQ_polylog hc D hD
  obtain ⟨CP, hP⟩ := group_tail_of_tilted tilted_group_mass D.geometry sigma hsigma
  have hdata := hD
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, hcmin, hcmax, hvalid⟩ := hdata
  refine ⟨CQ + CP, ?_⟩
  filter_upwards [hQ, hP, hvalid, tendsto_L.eventually (eventually_gt_atTop 0)] with x hQ hP hx hL
  intro jstar N
  have htail := hP (D.groups x) hx.1 N
  have hraw := band_group_tail_bound D x jstar N (x ^ sigma)
  have htail0 : 0 ≤ ∑ r ∈ Finset.Icc 1 N,
      if groupFreePart (D.groups x) r = 1 ∧ x ^ sigma < (r : ℝ) then
        markWeight (D.groups x) D.geometry.q (fun _ => D.geometry.ell) r / r else 0 := by
    apply Finset.sum_nonneg
    intro r _
    split_ifs
    · exact div_nonneg (markWeight_nonneg _ _ D.geometry.damping.1.le _ _) (Nat.cast_nonneg r)
    · exact le_rfl
  have hmul := mul_le_mul
    (mul_le_mul_of_nonneg_left (hQ jstar) (Nat.cast_nonneg N)) htail htail0
    (mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hL.le _))
  calc
    _ ≤ _ := hraw
    _ ≤ (N : ℝ) * L x ^ CQ *
        (Real.exp (-sigma * L x ^ (1 - D.geometry.d)) * L x ^ CP) := hmul
    _ = _ := by rw [Real.rpow_add hL]; ring


end Erdos821.S56Core

end
end

-- Source module Erdos821.S56.TailSaving
section
noncomputable section
open Filter
open scoped BigOperators

namespace Erdos821.S56Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- A Rankin exponential with exponent above one half absorbs the rough
divisor loss exp(A sqrt L) and every fixed logarithmic power. -/
theorem exponential_tail_saving (r sigma A C D : ℝ)
    (hr : 1/2 < r) (hsigma : 0 < sigma) :
    ∀ᶠ t : ℝ in atTop,
      t^C * Real.exp (-sigma*t^r + A*Real.sqrt t) ≤ t^(-D) := by
  let a := |A|+1
  let c := |C+D|+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hr0 : 0 < r := by linarith
  have heps : 0 < sigma/(2*c) := by positivity
  have hlog := (isLittleO_log_rpow_atTop hr0).def heps
  have hpower := (tendsto_rpow_atTop (by linarith : 0 < r-1/2)).eventually_ge_atTop (2*a/sigma)
  filter_upwards [hlog, hpower, eventually_ge_atTop 1] with t hlog hpower ht
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have ht0 : 0 ≤ t := htpos.le
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hpow0 : 0 ≤ t^r := Real.rpow_nonneg ht0 _
  have hsqrt0 : 0 ≤ t^(1/2:ℝ) := Real.rpow_nonneg ht0 _
  have hC : C+D ≤ c := by dsimp [c]; linarith [le_abs_self (C+D)]
  have hA : A ≤ a := by dsimp [a]; linarith [le_abs_self A]
  have hlog' : Real.log t ≤ sigma/(2*c)*t^r := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hpow0] using hlog
  have hlogbound : (C+D)*Real.log t ≤ (sigma/2)*t^r := by
    have h := mul_le_mul_of_nonneg_left hlog' hc.le
    have hid : c*(sigma/(2*c)) = sigma/2 := by field_simp
    have h' := mul_le_mul_of_nonneg_right hC hlog0
    rw [← mul_assoc, hid] at h
    exact h'.trans h
  have hpowid : t^r = t^(1/2:ℝ)*t^(r-1/2) := by
    rw [← Real.rpow_add htpos]
    congr 1
    ring
  have hpower' : a ≤ (sigma/2)*t^(r-1/2) := by
    have h := (div_le_iff₀ hsigma).mp hpower
    nlinarith
  have hsqrtbound : A*Real.sqrt t ≤ (sigma/2)*t^r := by
    rw [Real.sqrt_eq_rpow, hpowid]
    exact (mul_le_mul_of_nonneg_right hA hsqrt0).trans
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right hpower' hsqrt0)
  rw [Real.rpow_def_of_pos htpos C, Real.rpow_def_of_pos htpos (-D), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem group_exponential_tail_saving (P : Geometry) (sigma A C D : ℝ)
    (hsigma : 0 < sigma) :
    ∀ᶠ x : ℝ in atTop,
      L x^C * Real.exp (-sigma*L x^(1-P.d) + A*Real.sqrt (L x)) ≤ L x^(-D) := by
  have hd := P.ordered.2.2.2.2
  exact tendsto_L.eventually (exponential_tail_saving (1-P.d) sigma A C D (by linarith) hsigma)

/-- The ordinary discarded mass still saves any log power after paying the
rough-divisor factor, uniformly in the exceptional band and finite cutoff. -/
theorem discarded_mass_saving (hc : ClassicalInputs) (D : BandData) (hD : D.Valid)
    (sigma A C Dsave : ℝ) (hsigma : 0 < sigma) :
    ∀ᶠ x : ℝ in atTop, ∀ jstar N : ℕ,
      L x^C * Real.exp (A*Real.sqrt (L x)) *
        (∑ u ∈ Finset.Icc 1 N,
          if x^sigma < (groupPart (D.groups x) u : ℝ) then D.weight x jstar u else 0) ≤
        (N:ℝ)*L x^(-Dsave) := by
  obtain ⟨Ct, ht⟩ := ordinary_group_tail hc D hD sigma hsigma
  filter_upwards [ht, group_exponential_tail_saving D.geometry sigma A (C+Ct) Dsave hsigma,
    tendsto_L.eventually (eventually_gt_atTop 0)] with x ht hs hL
  intro jstar N
  have hraw := mul_le_mul_of_nonneg_left (ht jstar N)
    (by positivity : 0 ≤ L x^C * Real.exp (A*Real.sqrt (L x)))
  have hid : L x^C * Real.exp (A*Real.sqrt (L x)) *
      ((N:ℝ)*L x^Ct*Real.exp (-sigma*L x^(1-D.geometry.d))) =
      (N:ℝ)*(L x^(C+Ct)*Real.exp (-sigma*L x^(1-D.geometry.d)+A*Real.sqrt (L x))) := by
    rw [Real.rpow_add hL, Real.exp_add]
    ring
  rw [hid] at hraw
  exact hraw.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N))


end Erdos821.S56Core

end
end

-- Source module Erdos821.P7.HarmonicPTruncation
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem tsum_head_add_tail (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r)
    (hs : Summable f) (Y : ℝ) :
    (∑' r : ℕ, if (r : ℝ) ≤ Y then f r else 0) +
      (∑' r : ℕ, if Y < (r : ℝ) then f r else 0) = ∑' r, f r := by
  have hhead : Summable (fun r : ℕ => if (r : ℝ) ≤ Y then f r else 0) := by
    apply Summable.of_nonneg_of_le _ _ hs
    · intro r; split_ifs; exact hf r; exact le_rfl
    · intro r; split_ifs; exact le_rfl; exact hf r
  have htail : Summable (fun r : ℕ => if Y < (r : ℝ) then f r else 0) := by
    apply Summable.of_nonneg_of_le _ _ hs
    · intro r; split_ifs; exact hf r; exact le_rfl
    · intro r; split_ifs; exact le_rfl; exact hf r
  rw [← hhead.tsum_add htail]
  apply tsum_congr
  intro r
  by_cases hr : (r : ℝ) ≤ Y
  · simp [hr, not_lt_of_ge hr]
  · simp [hr, lt_of_not_ge hr]

/-- After any fixed positive logarithmic truncation, at least half the P
harmonic mass remains. The constants precede the exceptional Q-slot. -/
theorem harmonicP_small_mass (D : BandData) (hD : D.Valid)
    (hell : D.geometry.ell = 1) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∀ᶠ x : ℝ in atTop,
      D.harmonicP x / 2 ≤
        ∑' r : ℕ, if (r : ℝ) ≤ x ^ sigma then
          groupHarmonicTerm D.geometry (D.groups x) r else 0 := by
  obtain ⟨CP, htail⟩ := harmonicP_tail D hD sigma hsigma
  obtain ⟨_, hsum⟩ := harmonicP_summable_polylog D hD
  filter_upwards [harmonicP_ge_one D hD hell, hsum, htail,
    Erdos821.S56Core.group_exponential_tail_saving D.geometry sigma 0 CP 1 hsigma,
    Erdos821.S56Core.tendsto_L.eventually (eventually_ge_atTop 2)]
    with x hP hs ht hsave hL
  have htailhalf : (∑' r : ℕ, if x ^ sigma < (r : ℝ) then
      groupHarmonicTerm D.geometry (D.groups x) r else 0) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-sigma * L x ^ (1 - D.geometry.d)) * L x ^ CP := ht
      _ ≤ L x ^ (-1 : ℝ) := by
        simpa only [zero_mul, add_zero, mul_comm] using hsave
      _ ≤ 1 / 2 := by
        rw [Real.rpow_neg_one]
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hL
  have heq := tsum_head_add_tail (groupHarmonicTerm D.geometry (D.groups x))
    (groupHarmonicTerm_nonneg D.geometry (D.groups x)) hs.1 (x ^ sigma)
  change _ + _ = D.harmonicP x at heq
  linarith

theorem geometry_harmonicP_small_mass (C : CandidateData) (δ : ℝ) (hC : C.Geometry δ)
    (sigma : ℝ) (hsigma : 0 < sigma) :
    ∀ᶠ x : ℝ in atTop,
      C.bands.harmonicP x / 2 ≤
        ∑' r : ℕ, if (r : ℝ) ≤ x ^ sigma then
          groupHarmonicTerm C.bands.geometry (C.bands.groups x) r else 0 := by
  rcases hC with ⟨hD, _, _, _, _, _, _, _, _, _, hell, _⟩
  exact harmonicP_small_mass C.bands hD hell sigma hsigma

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.PrefixHarmonicTask
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- The fixed prefix event retains a fixed fraction of the Q harmonic
measure, independently of the rough slot in the tail. No proof is assumed.

Proof outline: each prefix coordinate other than the chosen free slot has
its value restricted to the prime interval with log endpoints
`((c₁+c₂)/2 ± epsilon)*scale`. The epsilon assumptions put these endpoints
strictly inside its band. A sharp Mertens interval estimate gives a fixed
positive reciprocal mass for this smaller interval. The accepted uniform
band harmonic upper bound gives a fixed upper mass for the full prime slot.
Their ratio is a fixed positive constant. Every such coordinate is a pure
prime slot because `jstar ≥ j₀ > prefixLen`.

Use finite product-sum factorization to express the event sum as a product
of the restricted slot masses and all remaining unrestricted masses. Bound
the number of restricted coordinates by `r₀*(prefixLen+1)`, a fixed number;
replace each ratio by its minimum with one. The factorial normalization is
absent from both sides and cancels in the consuming probability inequality.
The free coordinate is unrestricted, as are all tail coordinates.

Reuse a sharp Mertens interval lemma from the P7Band or Q-lower helper when
available. This task concerns neither product placement nor P mass nor the
PNT free-slot window estimate. -/
def PrefixHarmonicTask : Prop :=
  ClassicalInputs → ∀ (δ : ℝ) (C : CandidateData), C.Geometry δ →
    ∀ epsilon : ℝ, 0 < epsilon → epsilon < (C.bands.c₂ - C.bands.c₁) / 4 →
      ∃ c : ℝ, 0 < c ∧ ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
        ∀ s : C.bands.Slot x, s.1.val = 0 → s.2.val = 0 →
          c * (∑ z : C.bands.Lists x jstar, (C.bands.listProduct z : ℝ)⁻¹) ≤
            ∑ z : C.bands.Lists x jstar,
              if prefixMidpointEvent C epsilon s z then (C.bands.listProduct z : ℝ)⁻¹
              else 0

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.WindowAverage
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem freeWindow_average_upper (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2)
    (x : ℝ) (hx : 0 < x) (jstar : ℕ) (s : C.bands.Slot x)
    (v : ℕ) (hv : 0 < v) (K : ℝ)
    (hsum : Summable (groupHarmonicTerm C.bands.geometry (C.bands.groups x)))
    (hupper : ∀ r : ℕ, 0 < r → freeWindowKernel C x jstar s v r ≤ K) :
    (∑' r : ℕ, groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
      freeWindowKernel C x jstar s v r) ≤ K * C.bands.harmonicP x := by
  calc
    _ ≤ ∑' r : ℕ, groupHarmonicTerm C.bands.geometry (C.bands.groups x) r * K := by
      apply Summable.tsum_le_tsum _
        (freeWindow_weighted_summable C hpsi x hx jstar s v hv _) (hsum.mul_right K)
      intro r
      by_cases hr : 0 < r
      · exact mul_le_mul_of_nonneg_left (hupper r hr)
          (groupHarmonicTerm_nonneg _ _ r)
      · have hr0 : r = 0 := by omega
        simp [hr0, groupHarmonicTerm]
    _ = K * C.bands.harmonicP x := by
      rw [tsum_mul_right]
      change C.bands.harmonicP x * K = _
      ring

theorem freeWindow_average_lower (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2) (hpsi0 : ∀ y, 0 ≤ C.psi y)
    (x : ℝ) (hx : 0 < x) (jstar : ℕ) (s : C.bands.Slot x)
    (v : ℕ) (hv : 0 < v) (K Y : ℝ) (hK : 0 ≤ K)
    (hsum : Summable (groupHarmonicTerm C.bands.geometry (C.bands.groups x)))
    (hhead : C.bands.harmonicP x / 2 ≤ ∑' r : ℕ,
      if (r : ℝ) ≤ Y then groupHarmonicTerm C.bands.geometry (C.bands.groups x) r else 0)
    (hlower : ∀ r : ℕ, 0 < r → (r : ℝ) ≤ Y → K ≤ freeWindowKernel C x jstar s v r) :
    K * (C.bands.harmonicP x / 2) ≤
      ∑' r : ℕ, groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
        freeWindowKernel C x jstar s v r := by
  have hheadsum : Summable (fun r : ℕ => if (r : ℝ) ≤ Y then
      groupHarmonicTerm C.bands.geometry (C.bands.groups x) r else 0) := by
    apply Summable.of_nonneg_of_le _ _ hsum
    · intro r; split_ifs; exact groupHarmonicTerm_nonneg _ _ r; exact le_rfl
    · intro r; split_ifs; exact le_rfl; exact groupHarmonicTerm_nonneg _ _ r
  calc
    _ ≤ K * (∑' r : ℕ, if (r : ℝ) ≤ Y then
        groupHarmonicTerm C.bands.geometry (C.bands.groups x) r else 0) :=
      mul_le_mul_of_nonneg_left hhead hK
    _ = ∑' r : ℕ, (if (r : ℝ) ≤ Y then
        groupHarmonicTerm C.bands.geometry (C.bands.groups x) r else 0) * K := by
      rw [tsum_mul_right]
      ring
    _ ≤ _ := by
      apply Summable.tsum_le_tsum _ (hheadsum.mul_right K)
        (freeWindow_weighted_summable C hpsi x hx jstar s v hv _)
      intro r
      by_cases hsmall : (r : ℝ) ≤ Y
      · rw [if_pos hsmall]
        by_cases hr : 0 < r
        · exact mul_le_mul_of_nonneg_left (hlower r hr hsmall)
            (groupHarmonicTerm_nonneg _ _ r)
        · have hr0 : r = 0 := by omega
          simp [hr0, groupHarmonicTerm]
      · rw [if_neg hsmall, zero_mul]
        exact mul_nonneg (groupHarmonicTerm_nonneg _ _ r)
          (freeWindowKernel_nonneg C hpsi0 x jstar s v r)

theorem mass_rest_upper (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2)
    (x : ℝ) (hx : 0 < x) (jstar : ℕ) (s : C.bands.Slot x) (K : ℝ)
    (hsum : Summable (groupHarmonicTerm C.bands.geometry (C.bands.groups x)))
    (hmass : C.mass x jstar =
      ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        ∑ z : RestLists C.bands x jstar s, (restProduct C.bands z : ℝ)⁻¹ *
          ∑' r : ℕ, groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
            freeWindowKernel C x jstar s (restProduct C.bands z) r)
    (hupper : ∀ z : RestLists C.bands x jstar s, ∀ r : ℕ, 0 < r →
      freeWindowKernel C x jstar s (restProduct C.bands z) r ≤ K) :
    C.mass x jstar ≤
      ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        restHarmonic C.bands x jstar s * K * C.bands.harmonicP x := by
  rw [hmass]
  calc
    _ ≤ ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        ∑ z : RestLists C.bands x jstar s,
          (restProduct C.bands z : ℝ)⁻¹ * (K * C.bands.harmonicP x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_left
        (freeWindow_average_upper C hpsi x hx jstar s _ (restProduct_pos C.bands z)
          K hsum (hupper z)) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul]
      simp only [restHarmonic]
      ring

theorem mass_rest_lower (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2) (hpsi0 : ∀ y, 0 ≤ C.psi y)
    (x : ℝ) (hx : 0 < x) (jstar : ℕ) (s : C.bands.Slot x)
    (epsilon c K Y : ℝ) (hK : 0 ≤ K)
    (hsum : Summable (groupHarmonicTerm C.bands.geometry (C.bands.groups x)))
    (hmass : C.mass x jstar =
      ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        ∑ z : RestLists C.bands x jstar s, (restProduct C.bands z : ℝ)⁻¹ *
          ∑' r : ℕ, groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
            freeWindowKernel C x jstar s (restProduct C.bands z) r)
    (hprefix : c * restHarmonic C.bands x jstar s ≤
      ∑ z : RestLists C.bands x jstar s,
        if restPrefixEvent C epsilon s z then (restProduct C.bands z : ℝ)⁻¹ else 0)
    (hhead : C.bands.harmonicP x / 2 ≤ ∑' r : ℕ,
      if (r : ℝ) ≤ Y then groupHarmonicTerm C.bands.geometry (C.bands.groups x) r else 0)
    (hlower : ∀ z : RestLists C.bands x jstar s, restPrefixEvent C epsilon s z →
      ∀ r : ℕ, 0 < r → (r : ℝ) ≤ Y →
        K ≤ freeWindowKernel C x jstar s (restProduct C.bands z) r) :
    ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
      (c * restHarmonic C.bands x jstar s) * (K * (C.bands.harmonicP x / 2)) ≤
        C.mass x jstar := by
  have hP : 0 ≤ C.bands.harmonicP x := tsum_nonneg (groupHarmonicTerm_nonneg _ _)
  have hKP : 0 ≤ K * (C.bands.harmonicP x / 2) := by positivity
  rw [hmass]
  calc
    _ ≤ ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        (∑ z : RestLists C.bands x jstar s,
          if restPrefixEvent C epsilon s z then (restProduct C.bands z : ℝ)⁻¹ else 0) *
            (K * (C.bands.harmonicP x / 2)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprefix (by positivity)) hKP
    _ = ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        ∑ z : RestLists C.bands x jstar s,
          if restPrefixEvent C epsilon s z then
            (restProduct C.bands z : ℝ)⁻¹ * (K * (C.bands.harmonicP x / 2)) else 0 := by
      rw [mul_assoc, Finset.sum_mul]
      simp only [ite_mul, zero_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : restPrefixEvent C epsilon s z
      · rw [if_pos hz]
        exact mul_le_mul_of_nonneg_left
          (freeWindow_average_lower C hpsi hpsi0 x hx jstar s _
            (restProduct_pos C.bands z) K Y hK hsum hhead (hlower z hz)) (by positivity)
      · rw [if_neg hz]
        apply mul_nonneg (by positivity)
        exact tsum_nonneg (fun r => mul_nonneg (groupHarmonicTerm_nonneg _ _ r)
          (freeWindowKernel_nonneg C hpsi0 x jstar s _ r))

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.MassComparison
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem normalize_mass_comparison (N R S P X mass c kmin kmax k M : ℝ)
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hP : 0 ≤ P) (hX : 0 ≤ X)
    (hc : 0 < c) (hmin : 0 < kmin) (hmax : 0 < kmax)
    (hk : 0 < k) (hM : 0 < M) (hslot : k ≤ S ∧ S ≤ M)
    (hlower : N * (c * R) * ((kmin * X) * (P / 2)) ≤ mass)
    (hupper : mass ≤ N * R * (kmax * X) * P) :
    (c * kmin / (2 * M)) * X * (N * R * S) * P ≤ mass ∧
      mass ≤ (kmax / k) * X * (N * R * S) * P := by
  constructor
  · apply le_trans _ hlower
    calc
      _ = (N * R * c * kmin * X * P / 2) * (S / M) := by ring
      _ ≤ (N * R * c * kmin * X * P / 2) * 1 := by
        apply mul_le_mul_of_nonneg_left ((div_le_one hM).mpr hslot.2)
        positivity
      _ = _ := by ring
  · apply le_trans hupper
    calc
      _ = (N * R * kmax * X * P) * 1 := by ring
      _ ≤ (N * R * kmax * X * P) * (S / k) := by
        apply mul_le_mul_of_nonneg_left ((one_le_div hk).mpr hslot.1)
        positivity
      _ = _ := by ring

/-- The remaining analytic helper inputs imply the two-sided candidate
mass comparison. All comparison constants are chosen before jstar. -/
theorem candidate_mass_comparison_of_tasks
    (hwindow : FreeWindowBoundsTask) (hprime : PrimeWindowHarmonicTask)
    (hplace : CandidatePlacementTask) (hprefix : PrefixHarmonicTask)
    (hc : ClassicalInputs) (δ : ℝ) (C : CandidateData) (hC : C.Geometry δ) :
    ∃ cmin cmax : ℝ, 0 < cmin ∧ 0 < cmax ∧
      ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
        cmin * (x / L x) * C.bands.harmonicQ x jstar * C.bands.harmonicP x ≤
          C.mass x jstar ∧
        C.mass x jstar ≤
          cmax * (x / L x) * C.bands.harmonicQ x jstar * C.bands.harmonicP x := by
  obtain ⟨epsilon, sigma, kmin, kmax, heps, hepslt, hsigma, hmin, hmax, hwin⟩ :=
    hwindow hprime hplace hc δ C hC
  obtain ⟨c, hcp, hpre⟩ := hprefix hc δ C hC epsilon heps hepslt
  obtain ⟨k, M, hk, hM, hslot⟩ := free_slot_harmonic_bounds hc C δ hC
  obtain ⟨_, hsum⟩ := harmonicP_summable_polylog C.bands hC.1
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hpsi : Function.support C.psi ⊆ Set.Icc 1 2 := by
    rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hp, _, _⟩
    exact hp
  have hpsi0 : ∀ y, 0 ≤ C.psi y := by
    rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hp, _⟩
    exact hp
  refine ⟨c * kmin / (2 * M), kmax / k, by positivity, by positivity, ?_⟩
  intro jstar hj
  filter_upwards [hwin jstar hj, hpre jstar hj, hslot, hsum,
    geometry_harmonicP_small_mass C δ hC sigma hsigma,
    eventually_candidate_mass_free_window C δ hC, eventually_gt_atTop 0,
    Erdos821.S56Core.tendsto_L.eventually (eventually_gt_atTop 0)]
    with x hw hp hs hPsum hhead hmass hx hL
  let s : C.bands.Slot x := (⟨0, Nat.zero_lt_succ _⟩, ⟨0, hC.1.1⟩)
  have hs0 : s.1.val = 0 := rfl
  have hs1 : s.2.val = 0 := rfl
  have hS := hs jstar hj s hs0
  have hrest := prefix_fraction_rest C epsilon c x jstar s (hk.trans_le hS.1)
    (hp s hs0 hs1)
  have hupper := mass_rest_upper C hpsi x hx jstar s (kmax * (x / L x))
    hPsum.1 (hmass jstar s) (fun z r hr => (hw s hs0 hs1 z r hr).1)
  have hlower := mass_rest_lower C hpsi hpsi0 x hx jstar s epsilon c
    (kmin * (x / L x)) (x ^ sigma) (by positivity) hPsum.1 (hmass jstar s)
    hrest hhead (fun z hz r hr hsmall => (hw s hs0 hs1 z r hr).2 hz hsmall)
  have hR : 0 ≤ restHarmonic C.bands x jstar s := by
    apply Finset.sum_nonneg
    intro z _
    positivity
  have hP : 0 ≤ C.bands.harmonicP x := tsum_nonneg (groupHarmonicTerm_nonneg _ _)
  have hcomp := normalize_mass_comparison
    (((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹)
    (restHarmonic C.bands x jstar s) (slotHarmonic C.bands x jstar s)
    (C.bands.harmonicP x) (x / L x) (C.mass x jstar) c kmin kmax k M
    (by positivity) hR hP (by positivity) hcp hmin hmax hk hMpos hS hlower hupper
  simpa only [← harmonicQ_free_split C.bands x jstar s] using hcomp

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.HarmonicQLowerTask
section
noncomputable section
open Filter

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

def HarmonicQLowerTask : Prop :=
  ClassicalInputs → ∀ (D : BandData), D.Valid →
    ∃ C : ℝ, 0 < C ∧ ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop,
      L x ^ (-C) ≤ D.harmonicQ x jstar

end Erdos821.P7Core

end
end

-- Source module Erdos821.P6Off.Task
section
noncomputable section
open scoped BigOperators ContDiff
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- The post-Cauchy half of §5. K₀ is fixed data here. Exact signed determinant
reconstruction, character congruence, and Fourier separation in log m, log m',
log z turn this literal off-diagonal sum into ShiftEstimate correlations.
All cutoff derivative constants and powers are fixed before B. -/
def OffDiagonalShiftTask : Prop :=
  ClassicalInputs → ShiftEstimate →
  ∀ (P : Geometry) (A b C Cs K0 tau eta : ℝ) (bounds : ℕ → ℝ),
    0 < A → 0 < b → 0 < C → 0 < Cs → 0 < K0 →
    0 < tau → tau < eta → eta < 1 / 4 → eta < b / 4 →
    (∀ j, 0 ≤ bounds j) →
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (U V lo hi rho sigma : ℝ)
        (c alpha : ℕ → ℂ) (etae etan : ℝ → ℝ),
        Admissible P x G → x / 8 ≤ U * V → U * V ≤ 8 * x →
        x ^ b ≤ U → U ≤ x ^ (1 - b) → x ^ b ≤ V → V ≤ x ^ (1 - b) →
        x ^ tau ≤ lo → lo ≤ hi → hi ≤ x ^ eta →
        |rho| ≤ L x ^ C → |sigma| ≤ L x ^ C →
        (∀ n, ‖alpha n‖ ≤ L x ^ C ∧ ‖c n‖ ≤ L x ^ C) →
        (∀ n, alpha n ≠ 0 → rough (W x) n) →
        discrepancy x B (restricted U alpha) →
        ContDiff ℝ ∞ etae → ContDiff ℝ ∞ etan →
        Function.support etae ⊆ Set.Icc (L x ^ (-Cs) / 2) 2 →
        Function.support etan ⊆ Set.Icc (1 / 2) 4 →
        (∀ j y, ‖iteratedDeriv j etae y‖ ≤ bounds j * L x ^ (C * (j + 1)) ∧
          ‖iteratedDeriv j etan y‖ ≤ bounds j * L x ^ (C * (j + 1))) →
        ‖offDiagonalSum (U * L x ^ (-K0)) U V etae etan
          (hCoefficient P G x lo hi rho sigma c) alpha‖ ≤ K * x * L x ^ (-A)


example : OffDiagonalShiftTask = Erdos821.S56Core.OffDiagonalShiftTask := rfl

end Erdos821.P6Off

end
end

-- Source module Erdos821.S56.Determinant
section
/-! Exact integer determinant identities for §5's Type II parametrization. -/

namespace Erdos821.S56

/-- The forward identities, with the architect's increment hypothesis. -/
theorem determinant_forward_of_increment (m m' n e h h' k : ℤ)
    (hm : m * n = 2 * e * h + 1) (hm' : m' * n = 2 * e * h' + 1)
    (he : e ≠ 0) (hk : m' - m = 2 * e * k) :
    h' - h = k * n ∧ m * h' - m' * h = k := by
  have hc : (2 * e) * (h' - h - k * n) = 0 := by
    linear_combination hm - hm' + n * hk
  have he₂ : 2 * e ≠ 0 := mul_ne_zero (by norm_num) he
  have hd : h' - h = k * n := by
    have hz := (mul_eq_zero.mp hc).resolve_left he₂
    linarith
  refine ⟨hd, ?_⟩
  linear_combination m * hd - h * hk + k * hm


end Erdos821.S56

end

-- Source module Erdos821.S56.DeterminantExistence
section
namespace Erdos821.S56

/-- The common factor equations produce the nonzero signed shift used in §5. -/
theorem determinant_shift_exists (m m' n e h h' : ℤ)
    (he : 0 < e) (hm : m * n = 2 * e * h + 1)
    (hm' : m' * n = 2 * e * h' + 1) (hne : m ≠ m') :
    ∃ k : ℤ, k ≠ 0 ∧ m' - m = 2 * e * k ∧ h' - h = k * n ∧ m * h' - m' * h = k := by
  have hcop : IsCoprime (2 * e) n := by
    refine ⟨-h, m, ?_⟩
    linear_combination hm
  have hdiv : 2 * e ∣ (m' - m) * n := by
    refine ⟨h' - h, ?_⟩
    linear_combination hm' - hm
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right hdiv
  have hk0 : k ≠ 0 := by
    intro hz
    have heq : m' - m = 0 := by simpa [hz] using hk
    exact hne (sub_eq_zero.mp heq).symm
  exact ⟨k, hk0, hk, determinant_forward_of_increment m m' n e h h' k hm hm' he.ne' hk⟩


end Erdos821.S56

end

-- Source module Erdos821.S56.DeterminantConverse
section
/-! Converse reconstruction for §5. Coprimality retains exact divisibility. -/

namespace Erdos821.S56

/-- A determinant representation reconstructs exactly one positive common factor.
The shift may be zero; the algebraic reconstruction does not need that restriction. -/
theorem determinant_converse_unique (m m' e h h' k : ℤ)
    (hm : 0 < m) (he : 0 < e) (hh : 0 < h)
    (hdelta : m' - m = 2 * e * k) (hcross : m * h' - m' * h = k)
    (hcop : IsCoprime m k) :
    ∃! n : ℤ, 0 < n ∧ m * n = 2 * e * h + 1 ∧ m' * n = 2 * e * h' + 1 := by
  have hidentity : m * (h' - h) = k * (2 * e * h + 1) := by
    linear_combination hcross + h * hdelta
  have hdiv : m ∣ 2 * e * h + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨h' - h, hidentity.symm⟩
  obtain ⟨n, hn⟩ := hdiv
  have hfirst : m * n = 2 * e * h + 1 := hn.symm
  have hnpos : 0 < n := by
    by_contra hn0
    have hnonpos : m * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_gt hn0)
    have hprod : 0 < 2 * e * h + 1 := by positivity
    linarith
  have hincrement : h' - h = k * n := by
    apply mul_left_cancel₀ hm.ne'
    rw [hidentity, hn]
    ring
  have hsecond : m' * n = 2 * e * h' + 1 := by
    linear_combination n * hdelta - (2 * e) * hincrement + hfirst
  refine ⟨n, ⟨hnpos, hfirst, hsecond⟩, ?_⟩
  intro n' hn'
  apply mul_left_cancel₀ hm.ne'
  exact hn'.2.1.trans hfirst.symm


end Erdos821.S56

end

-- Source module Erdos821.S56.CharacterCongruence
section
namespace Erdos821.S56
open scoped BigOperators

/-- Character orthogonality imposes the determinant's congruence exactly on units. -/
theorem character_congruence_proved (r : ℕ) [NeZero r] (m m' : ℕ)
    (hm : IsUnit (m : ZMod r)) (hm' : IsUnit (m' : ZMod r)) :
    (if (m : ZMod r) = (m' : ZMod r) then (1 : ℂ) else 0) =
      (∑ χ : DirichletCharacter ℂ r, χ (m : ZMod r) * star (χ (m' : ZMod r))) /
        (r.totient : ℂ) := by
  classical
  have hstar (χ : DirichletCharacter ℂ r) : χ (m' : ZMod r)⁻¹ = star (χ (m' : ZMod r)) := by
    have hnorm : ‖χ (m' : ZMod r)‖ = 1 := by
      simpa only [hm'.unit_spec] using χ.unit_norm_eq_one hm'.unit
    have hmul : χ (m' : ZMod r)⁻¹ * χ (m' : ZMod r) = 1 := by
      rw [← map_mul, (m' : ZMod r).inv_mul_of_unit hm', map_one]
    rw [eq_inv_of_mul_eq_one_left hmul, Complex.inv_eq_conj hnorm]
    rfl
  have hsum : (∑ χ : DirichletCharacter ℂ r, χ (m : ZMod r) * star (χ (m' : ZMod r))) =
      if (m' : ZMod r) = (m : ZMod r) then (r.totient : ℂ) else 0 := by
    have hh := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm' (m : ZMod r)
    convert hh using 1
    apply Finset.sum_congr rfl
    intro χ _
    rw [hstar]
    ring
  have hphi : (r.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  rw [hsum]
  by_cases h : (m : ZMod r) = (m' : ZMod r)
  · simp [h, hphi]
  · have h' : (m' : ZMod r) ≠ (m : ZMod r) := Ne.symm h
    simp [h, h']


end Erdos821.S56

end

-- Source module Erdos821.P6Off.Determinant
section
noncomputable section
open scoped BigOperators

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- Turn the exact natural quotient used in offDiagonalSum back into its
factor equation. The strict lower bound protects natural subtraction. -/
theorem quotient_factor_equation (e m n : ℕ) (hlarge : 1 < m * n)
    (hdiv : 2 * e ∣ m * n - 1) :
    m * n = 2 * e * ((m * n - 1) / (2 * e)) + 1 := by
  rw [Nat.mul_div_cancel' hdiv]
  omega

/-- The h index in a nonzero off-diagonal term is positive. -/
theorem quotient_factor_pos (e m n : ℕ) (he : 0 < e) (hlarge : 1 < m * n)
    (hdiv : 2 * e ∣ m * n - 1) : 0 < (m * n - 1) / (2 * e) := by
  apply Nat.div_pos
  · exact Nat.le_of_dvd (by omega) hdiv
  · omega

/-- Signed determinant extracted from precisely the guards in offDiagonalSum.
No congruence or divisibility is inferred from truncated subtraction. -/
theorem offDiagonal_determinant (e n m m' : ℕ) (he : 0 < e)
    (hne : m ≠ m') (hm : 1 < m * n) (hm' : 1 < m' * n)
    (hd : 2 * e ∣ m * n - 1) (hd' : 2 * e ∣ m' * n - 1) :
    ∃ k : ℤ, k ≠ 0 ∧ (m' : ℤ) - m = 2 * e * k ∧
      (((m' * n - 1) / (2 * e) : ℕ) : ℤ) -
        ((m * n - 1) / (2 * e) : ℕ) = k * n ∧
      (m : ℤ) * ((m' * n - 1) / (2 * e) : ℕ) -
        (m' : ℤ) * ((m * n - 1) / (2 * e) : ℕ) = k := by
  apply Erdos821.S56.determinant_shift_exists
  · exact_mod_cast he
  · exact_mod_cast quotient_factor_equation e m n hm hd
  · exact_mod_cast quotient_factor_equation e m' n hm' hd'
  · exact_mod_cast hne

/-- Coprimality used by the converse, expressed for the literal blueprint roughness. -/
theorem rough_coprime_natAbs (y : ℝ) (m : ℕ) (k : ℤ) (hm : rough y m)
    (hk : k ≠ 0) (hsmall : (k.natAbs : ℝ) ≤ y) : Nat.Coprime m k.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpk
  have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hle : (p : ℝ) ≤ k.natAbs := by exact_mod_cast Nat.le_of_dvd hkpos hpk
  exact (not_lt_of_ge (hle.trans hsmall)) (hm.2 p hp hpm)

/-- Positive natural reconstruction from the signed determinant. -/
theorem determinant_converse_nat (m m' e h h' : ℕ) (k : ℤ)
    (hm : 0 < m) (he : 0 < e) (hh : 0 < h)
    (hdelta : (m' : ℤ) - m = 2 * e * k)
    (hcross : (m : ℤ) * h' - (m' : ℤ) * h = k)
    (hcop : Nat.Coprime m k.natAbs) :
    ∃! n : ℕ, 0 < n ∧ m * n = 2 * e * h + 1 ∧
      m' * n = 2 * e * h' + 1 := by
  have hcop' : IsCoprime (m : ℤ) k := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop
  obtain ⟨n, hn, huniq⟩ := Erdos821.S56.determinant_converse_unique
    m m' e h h' k (by exact_mod_cast hm) (by exact_mod_cast he)
    (by exact_mod_cast hh) hdelta hcross hcop'
  refine ⟨n.toNat, ?_, ?_⟩
  · have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.1.le
    refine ⟨by omega, ?_, ?_⟩
    · exact_mod_cast (show (m : ℤ) * n.toNat = 2 * e * h + 1 by rw [hcast]; exact hn.2.1)
    · exact_mod_cast (show (m' : ℤ) * n.toNat = 2 * e * h' + 1 by rw [hcast]; exact hn.2.2)
  · intro n' hn'
    have heq : (n' : ℤ) = n := huniq n'
      ⟨by exact_mod_cast hn'.1, by exact_mod_cast hn'.2.1, by exact_mod_cast hn'.2.2⟩
    exact_mod_cast heq.trans (Int.toNat_of_nonneg hn.1.le).symm


end Erdos821.P6Off

end
end

-- Source module Erdos821.P6Off.Rough
section
noncomputable section
open Filter

namespace Erdos821.P6Off
open Erdos821.Blueprint Erdos821.Blueprint.Analytic Erdos821.S56Core

/-- Every admissible group prime is below the roughness threshold once L≥1. -/
theorem group_prime_le_W (P : Geometry) (x : ℝ) (G : PrimeGroups)
    (hx : 1 ≤ L x) (hG : Admissible P x G)
    (g : Fin G.size) (p : ℕ) (hp : p ∈ G.primes g) : (p : ℝ) ≤ W x := by
  have hpd : (p : ℝ) ≤ Real.exp (L x ^ P.d) := by
    have hbound := hG.2.2.2.1 g p hp
    by_cases hg : g ∈ G.small
    · rw [if_pos hg] at hbound
      exact hbound.2.trans (Real.exp_le_exp.mpr
        (Real.rpow_le_rpow_of_exponent_le hx
          (le_of_lt (P.ordered.2.2.1.trans P.ordered.2.2.2.1))))
    · rw [if_neg hg] at hbound
      exact hbound.2
  apply hpd.trans
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [P.ordered.2.2.2.2])

theorem rough_groupFree (P : Geometry) (x : ℝ) (G : PrimeGroups)
    (hx : 1 ≤ L x) (hG : Admissible P x G) (m : ℕ) (hm : rough (W x) m) :
    GroupFree G m := by
  intro p hp hpm
  obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
  exact (not_lt_of_ge (group_prime_le_W P x G hx hG g p hpg))
    (hm.2 p (G.prime g p hpg) hpm)

/-- The rough cutoff dominates every fixed logarithmic power. -/
theorem eventually_log_rpow_le_W (C : ℝ) : ∀ᶠ x : ℝ in atTop, L x ^ C ≤ W x := by
  have hsmall := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ))
    (by norm_num)).const_mul_left (max C 1)
  have hbound : ∀ᶠ t : ℝ in atTop, ‖max C 1 * Real.log t‖ ≤ ‖t ^ (1 / 2 : ℝ)‖ :=
    by simpa using hsmall.bound (c := 1) zero_lt_one
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hL.eventually hbound, hL.eventually (eventually_ge_atTop 1)] with x hb hx
  have hpos : 0 < L x := lt_of_lt_of_le zero_lt_one hx
  have hlog : 0 ≤ Real.log (L x) := Real.log_nonneg hx
  have hc : C * Real.log (L x) ≤ Real.sqrt (L x) := by
    calc
      C * Real.log (L x) ≤ max C 1 * Real.log (L x) := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog
      _ ≤ |max C 1 * Real.log (L x)| := le_abs_self _
      _ ≤ |L x ^ (1 / 2 : ℝ)| := hb
      _ = Real.sqrt (L x) := by rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), Real.sqrt_eq_rpow]
  rw [Real.rpow_def_of_pos hpos, W]
  exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hc)


end Erdos821.P6Off

end
end

-- Source module Erdos821.S34.Core
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34.Core

noncomputable section

def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

structure PrimeGroups where
  size : ℕ
  primes : Fin size → Finset ℕ
  small : Finset (Fin size)
  prime : ∀ g p, p ∈ primes g → p.Prime
  disjoint : ∀ g h, g ≠ h → Disjoint (primes g) (primes h)

def mass (G : PrimeGroups) (g : Fin G.size) : ℝ := ∑ p ∈ G.primes g, 1 / (p : ℝ)
def mu (G : PrimeGroups) (g : Fin G.size) (p : ℕ) : ℝ := 1 / (mass G g * p)
def Label (G : PrimeGroups) (g : Fin G.size) := {p : ℕ // p ∈ G.primes g}
def Tuple (G : PrimeGroups) (k : Fin G.size → ℕ) := ∀ g, Fin (k g) → Label G g

instance (G : PrimeGroups) (g : Fin G.size) : Fintype (Label G g) :=
  inferInstanceAs (Fintype ↥(G.primes g))
instance (G : PrimeGroups) (k : Fin G.size → ℕ) : Fintype (Tuple G k) :=
  inferInstanceAs (Fintype (∀ g, Fin (k g) → Label G g))

def product (G : PrimeGroups) (k : Fin G.size → ℕ) (z : Tuple G k) : ℕ :=
  ∏ g, ∏ j, (z g j).val
def tupleWeight (G : PrimeGroups) (k : Fin G.size → ℕ) (z : Tuple G k) : ℝ :=
  ∏ g, ∏ j, mu G g (z g j).val
def expect (G : PrimeGroups) (k : Fin G.size → ℕ) (f : Tuple G k → ℂ) : ℂ :=
  ∑ z, (tupleWeight G k z : ℂ) * f z
def tupleNorm (G : PrimeGroups) (k : Fin G.size → ℕ) (f : Tuple G k → ℂ) : ℝ :=
  Real.sqrt (∑ z, tupleWeight G k z * ‖f z‖ ^ 2)
def rho (G : PrimeGroups) (k : Fin G.size → ℕ) (n : ℕ) : ℝ :=
  ∑ z, if product G k z = n then tupleWeight G k z else 0
def collapse (G : PrimeGroups) (k : Fin G.size → ℕ)
    (f : Tuple G k → ℂ) (n : ℕ) : ℂ :=
  expect G k (fun z => if product G k z = n then f z else 0)
def sqNorm (s : Finset ℕ) (c : ℕ → ℂ) : ℝ := ∑ n ∈ s, ‖c n‖ ^ 2

end
end Erdos821.S34.Core

end

-- Source module Erdos821.S34.Probability
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34.Proofs

theorem norm_weighted_sum_sq {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (f : α → ℂ) :
    ‖∑ x, (w x : ℂ) * f x‖ ^ 2 ≤ (∑ x, w x) * (∑ x, w x * ‖f x‖ ^ 2) := by
  have hn : ‖∑ x, (w x : ℂ) * f x‖ ≤ ∑ x, w x * ‖f x‖ := by
    calc
      _ ≤ ∑ x, ‖(w x : ℂ) * f x‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        simp [abs_of_nonneg (hw x)]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x * ‖f x‖) (f := w) (g := fun x => w x * ‖f x‖ ^ 2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc

theorem finite_collapse_l2 {α β : Type*} [Fintype α] [DecidableEq β]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P : α → β) (f : α → ℂ)
    (s : Finset β) (R : ℝ) (hR : 0 ≤ R)
    (hρ : ∀ n ∈ s, (∑ x, if P x = n then w x else 0) ≤ R) :
    (∑ n ∈ s, ‖∑ x, if P x = n then (w x : ℂ) * f x else 0‖ ^ 2) ≤
      R * (∑ x, w x * ‖f x‖ ^ 2) := by
  have hcs (n : β) :
      ‖∑ x, if P x = n then (w x : ℂ) * f x else 0‖ ^ 2 ≤
        (∑ x, if P x = n then w x else 0) *
          (∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) := by
    have h := norm_weighted_sum_sq (fun x => if P x = n then w x else 0)
      (fun x => by split_ifs <;> first | exact hw x | exact le_rfl) f
    simpa [apply_ite, ite_mul] using h
  have henergy :
      (∑ n ∈ s, ∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) ≤
        ∑ x, w x * ‖f x‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    have hwf : 0 ≤ w x * ‖f x‖ ^ 2 := mul_nonneg (hw x) (sq_nonneg _)
    by_cases hx : P x ∈ s
    · simp [hx]
    · simp [hx, hwf]
  calc
    _ ≤ ∑ n ∈ s, R * (∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro n hn
      exact (hcs n).trans (mul_le_mul_of_nonneg_right (hρ n hn)
        (Finset.sum_nonneg (fun x _ => by
          split_ifs
          · exact mul_nonneg (hw x) (sq_nonneg _)
          · exact le_rfl)))
    _ = R * (∑ n ∈ s, ∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy hR

theorem mass_nonneg (G : Core.PrimeGroups) (g : Fin G.size) : 0 ≤ Core.mass G g := by
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem mu_nonneg (G : Core.PrimeGroups) (g : Fin G.size) (p : ℕ) : 0 ≤ Core.mu G g p := by
  have h := mass_nonneg G g
  unfold Core.mu
  positivity

theorem tupleWeight_nonneg (G : Core.PrimeGroups) (k : Fin G.size → ℕ) (z : Core.Tuple G k) :
    0 ≤ Core.tupleWeight G k z := by
  exact Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun j _ => mu_nonneg G g (z g j).val

theorem tupleNorm_sq (G : Core.PrimeGroups) (k : Fin G.size → ℕ) (f : Core.Tuple G k → ℂ) :
    Core.tupleNorm G k f ^ 2 = ∑ z, Core.tupleWeight G k z * ‖f z‖ ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun z _ =>
    mul_nonneg (tupleWeight_nonneg G k z) (sq_nonneg _))

/-- §3's fiber collapse bound for a test on the entire ordered tuple. -/
theorem collapse_l2 (G : Core.PrimeGroups) (k : Fin G.size → ℕ)
    (f : Core.Tuple G k → ℂ) (s : Finset ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hρ : ∀ n ∈ s, Core.rho G k n ≤ R) :
    Core.sqNorm s (Core.collapse G k f) ≤ R * (Core.tupleNorm G k f) ^ 2 := by
  rw [tupleNorm_sq]
  have h := finite_collapse_l2 (Core.tupleWeight G k) (tupleWeight_nonneg G k)
    (Core.product G k) f s R hR hρ
  simpa [Core.sqNorm, Core.collapse, Core.expect, mul_ite] using h

end Erdos821.S34.Proofs

end

-- Source module Erdos821.S34.ProductLaws
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34Core

noncomputable section

theorem group_law_sum (G : S34.Core.PrimeGroups) (g : Fin G.size)
    (hV : 0 < S34.Core.mass G g) :
    (∑ p : S34.Core.Label G g, S34.Core.mu G g p.val) = 1 := by
  simp only [S34.Core.mu, one_div, mul_inv_rev]
  rw [← Finset.sum_mul]
  have hs : (∑ p : S34.Core.Label G g, (p.val : ℝ)⁻¹) = S34.Core.mass G g := by
    change (∑ p : ↥(G.primes g), (p.val : ℝ)⁻¹) = _
    simp [S34.Core.mass, one_div]
    exact Finset.sum_attach (G.primes g) (fun p : ℕ => (p : ℝ)⁻¹)
  rw [hs, mul_inv_cancel₀ hV.ne']

theorem tuple_law_sum (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)
    (hV : ∀ g, 0 < S34.Core.mass G g) :
    (∑ z : S34.Core.Tuple G k, S34.Core.tupleWeight G k z) = 1 := by
  have hrow (g : Fin G.size) :
      (∑ row : Fin (k g) → S34.Core.Label G g, ∏ j, S34.Core.mu G g (row j).val) = 1 := by
    calc
      _ = ∏ j : Fin (k g), ∑ p : S34.Core.Label G g, S34.Core.mu G g p.val :=
        (Fintype.prod_sum (fun _j : Fin (k g) => fun p : S34.Core.Label G g => S34.Core.mu G g p.val)).symm
      _ = 1 := by simp [group_law_sum G g (hV g)]
  change (∑ z : ∀ g, Fin (k g) → S34.Core.Label G g,
    ∏ g, ∏ j, S34.Core.mu G g (z g j).val) = 1
  calc
    _ = ∏ g, ∑ row : Fin (k g) → S34.Core.Label G g,
        ∏ j, S34.Core.mu G g (row j).val :=
      (Fintype.prod_sum (fun g => fun row : Fin (k g) → S34.Core.Label G g =>
        ∏ j, S34.Core.mu G g (row j).val)).symm
    _ = 1 := by simp only [hrow, Finset.prod_const_one]

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.Hoeffding
section
set_option autoImplicit false

open scoped BigOperators

namespace Erdos821.S34.Proofs

/-- The fraction of cardinality-j subsets containing m probes and omitting ell
coordinates. All divisions are real divisions. -/
theorem hoeffding_fraction (M m ell j : ℕ) (hml : m + ell ≤ M)
    (hmj : m ≤ j) (hje : j + ell ≤ M) :
    (Nat.choose (M - m - ell) (j - m) : ℝ) / Nat.choose M j =
      ((Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell) /
        Nat.descFactorial M (m + ell) := by
  have hjM : j ≤ M := by omega
  have he : ell ≤ M - j := by omega
  have hsub : j - m ≤ M - m - ell := by omega
  have hdiff : M - m - ell - (j - m) = M - j - ell := by omega
  have hdiff' : M - (m + ell) = M - m - ell := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial hsub
  rw [hdiff] at hc
  have hM := Nat.factorial_mul_descFactorial hml
  rw [hdiff'] at hM
  have hj := Nat.factorial_mul_descFactorial hmj
  have hl := Nat.factorial_mul_descFactorial he
  have hcM := Nat.choose_mul_factorial_mul_factorial hjM
  have hcross :
      Nat.choose (M - m - ell) (j - m) * Nat.descFactorial M (m + ell) =
        Nat.choose M j * Nat.descFactorial j m * Nat.descFactorial (M - j) ell := by
    apply Nat.mul_right_cancel
      (Nat.mul_pos (Nat.factorial_pos (j - m)) (Nat.factorial_pos (M - j - ell)))
    calc
      _ = Nat.descFactorial M (m + ell) *
          (Nat.choose (M - m - ell) (j - m) *
            Nat.factorial (j - m) * Nat.factorial (M - j - ell)) := by ring
      _ = Nat.descFactorial M (m + ell) * Nat.factorial (M - m - ell) := by rw [hc]
      _ = Nat.factorial M := by simpa [Nat.mul_comm] using hM
      _ = Nat.choose M j * (Nat.factorial (j - m) * Nat.descFactorial j m) *
          (Nat.factorial (M - j - ell) * Nat.descFactorial (M - j) ell) := by
        rw [hj, hl]
        exact hcM.symm
      _ = _ := by ring
  have hchoose : (Nat.choose M j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hjM).ne'
  have hfall : (Nat.descFactorial M (m + ell) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hml).ne'
  apply (div_eq_div_iff hchoose hfall).mpr
  have hcross' :
      (Nat.choose (M - m - ell) (j - m) : ℝ) * Nat.descFactorial M (m + ell) =
        Nat.choose M j * Nat.descFactorial j m * Nat.descFactorial (M - j) ell := by
    exact_mod_cast hcross
  calc
    _ = _ := hcross'
    _ = _ := by ring

private theorem prod_one_sub_lower {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (h₀ : ∀ i ∈ s, 0 ≤ a i)
    (h₁ : ∀ i ∈ s, a i ≤ 1) :
    1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx₀ := h₀ x (Finset.mem_insert_self x s)
    have hx₁ := h₁ x (Finset.mem_insert_self x s)
    have hs₀ : ∀ i ∈ s, 0 ≤ a i := fun i hi => h₀ i (Finset.mem_insert_of_mem hi)
    have hs₁ : ∀ i ∈ s, a i ≤ 1 := fun i hi => h₁ i (Finset.mem_insert_of_mem hi)
    have hs := Finset.sum_nonneg hs₀
    have hi := ih hs₀ hs₁
    simp only [Finset.sum_insert hx, Finset.prod_insert hx]
    calc
      1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by
        nlinarith
      _ ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
        mul_le_mul_of_nonneg_left hi (by linarith)

/-- Half of M^k is a lower bound for the falling factorial when the total
excluded fraction is at most one half. -/
theorem descFactorial_half (M k : ℕ) (hk : 2 ≤ k) (hM : k * (k - 1) ≤ M) :
    (M : ℝ) ^ k / 2 ≤ (Nat.descFactorial M k : ℝ) := by
  have hkM : k ≤ M := calc
    k = k * 1 := by simp
    _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    _ ≤ M := hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hsum : (∑ i ∈ Finset.range k, (i : ℝ)) * 2 =
      (k : ℝ) * (k - 1 : ℕ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two k)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using h
  have hM' : (k : ℝ) * (k - 1 : ℕ) ≤ M := by exact_mod_cast hM
  have hsum_div : (∑ i ∈ Finset.range k, (i : ℝ) / M) ≤ 1 / 2 := by
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hMpos).mpr
    nlinarith
  have hprod : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) := by
    have hp := prod_one_sub_lower (Finset.range k) (fun i => (i : ℝ) / M)
      (fun i _ => by positivity) (fun i hi => (div_le_one hMpos).mpr (by
        exact_mod_cast (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hkM)))
    linarith
  have hfall : (Nat.descFactorial M k : ℝ) =
      (M : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) := by
    calc
      _ = ∏ i ∈ Finset.range k, ((M : ℝ) - i) := by
        simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro i hi
        exact Nat.cast_sub (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hkM)
      _ = ∏ i ∈ Finset.range k, ((M : ℝ) * (1 - (i : ℝ) / M)) := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  calc
    (M : ℝ) ^ k / 2 = (M : ℝ) ^ k * (1 / 2) := by ring
    _ ≤ (M : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := hfall.symm

private theorem rpow_weight_pow (p w : ℝ) (hp : 0 ≤ p) (k j : ℕ)
    (he : w * (k : ℝ) = j) : (p ^ w) ^ k = p ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp, he, Real.rpow_natCast]

/-- The elementary beta-function maximum needed for probe suppression,
obtained from weighted AM–GM. -/
theorem beta_power_bound (m ell : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ^ m * (1 - t) ^ ell ≤ (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by
  let S : ℝ := (m : ℝ) + ell
  let wm : ℝ := (m : ℝ) / S
  let we : ℝ := (ell : ℝ) / S
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hepos : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell by omega)
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hwmpos : 0 < wm := div_pos hmpos hSpos
  have hwepos : 0 < we := div_pos hepos hSpos
  have hw : wm + we = 1 := by
    dsimp [wm, we]
    rw [← add_div]
    exact div_self (ne_of_gt hSpos)
  have hp₁ : 0 ≤ t / wm := div_nonneg ht₀ hwmpos.le
  have hp₂ : 0 ≤ (1 - t) / we := div_nonneg (by linarith) hwepos.le
  have harith : wm * (t / wm) + we * ((1 - t) / we) = 1 := by
    field_simp [ne_of_gt hwmpos, ne_of_gt hwepos]
    <;> ring
  have ham : (t / wm) ^ wm * ((1 - t) / we) ^ we ≤ 1 :=
    (Real.geom_mean_le_arith_mean2_weighted hwmpos.le hwepos.le hp₁ hp₂ hw).trans_eq harith
  have hexpm : wm * ((m + ell : ℕ) : ℝ) = m := by
    simp only [Nat.cast_add]
    change ((m : ℝ) / S) * S = m
    exact div_mul_cancel₀ _ (ne_of_gt hSpos)
  have hexpe : we * ((m + ell : ℕ) : ℝ) = ell := by
    simp only [Nat.cast_add]
    change ((ell : ℝ) / S) * S = ell
    exact div_mul_cancel₀ _ (ne_of_gt hSpos)
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg hp₁ wm) (Real.rpow_nonneg hp₂ we)) ham (m + ell)
  rw [mul_pow, rpow_weight_pow _ _ hp₁ _ _ hexpm,
    rpow_weight_pow _ _ hp₂ _ _ hexpe, one_pow] at hpow
  rw [div_pow t wm m, div_pow (1 - t) we ell, div_mul_div_comm] at hpow
  have hbeta : t ^ m * (1 - t) ^ ell ≤ wm ^ m * we ^ ell :=
    (div_le_one (mul_pos (pow_pos hwmpos m) (pow_pos hwepos ell))).mp hpow
  have hwm : wm ≤ 1 := (div_le_one hSpos).mpr (by dsimp [S]; linarith)
  have hwe : we ≤ (ell : ℝ) / m :=
    div_le_div_of_nonneg_left hepos.le hmpos (by dsimp [S]; linarith)
  have hbound := mul_le_mul (pow_le_one₀ (n := m) hwmpos.le hwm)
    (pow_le_pow_left₀ hwepos.le hwe ell) (pow_nonneg hwepos.le ell) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [one_mul, div_pow] using hbeta.trans hbound

/-- The suppression bound for a symmetric component containing all m probes
and excluding all ell averaged coordinates. -/
theorem hoeffding_fraction_bound (M m ell j : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell)
    (hM : (m + ell) * (m + ell - 1) ≤ M) (hj : j ≤ M) :
    ((Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell) /
      Nat.descFactorial M (m + ell) ≤ 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by
  have hk : 2 ≤ m + ell := by omega
  have hkM : m + ell ≤ M := calc
    m + ell = (m + ell) * 1 := by simp
    _ ≤ (m + ell) * (m + ell - 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ M := hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hdpos : 0 < (Nat.descFactorial M (m + ell) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hkM
  let c : ℝ := (ell : ℝ) ^ ell / (m : ℝ) ^ ell
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb := beta_power_bound m ell hm he ((j : ℝ) / M)
    (by positivity) ((div_le_one hMpos).mpr (by exact_mod_cast hj))
  have hscale : ((j : ℝ) / M) ^ m * (1 - (j : ℝ) / M) ^ ell =
      ((j : ℝ) ^ m * (M - j : ℕ) ^ ell) / (M : ℝ) ^ (m + ell) := by
    rw [Nat.cast_sub hj, pow_add]
    have hsub : 1 - (j : ℝ) / M = ((M : ℝ) - j) / M := by
      field_simp
    rw [hsub, div_pow, div_pow, div_mul_div_comm]
  rw [hscale] at hb
  have hnpow : (j : ℝ) ^ m * (M - j : ℕ) ^ ell ≤ c * (M : ℝ) ^ (m + ell) :=
    (div_le_iff₀ (pow_pos hMpos (m + ell))).mp hb
  have hjpow : (Nat.descFactorial j m : ℝ) ≤ (j : ℝ) ^ m := by
    exact_mod_cast Nat.descFactorial_le_pow j m
  have hepow : (Nat.descFactorial (M - j) ell : ℝ) ≤ (M - j : ℕ) ^ ell := by
    exact_mod_cast Nat.descFactorial_le_pow (M - j) ell
  have hnum := mul_le_mul hjpow hepow (by positivity) (by positivity)
  have hn := hnum.trans hnpow
  have hd := mul_le_mul_of_nonneg_left (descFactorial_half M (m + ell) hk hM) hc
  apply (div_le_iff₀ hdpos).mpr
  have hfinal : (Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell ≤
      2 * c * Nat.descFactorial M (m + ell) := by
    nlinarith [hn, hd]
  simpa only [c, div_eq_mul_inv, mul_assoc] using hfinal

end Erdos821.S34.Proofs

end

-- Source module Erdos821.S34.Bilinear
section
set_option autoImplicit false

open scoped BigOperators

namespace Erdos821.S34.Proofs

/-- Rational approximation gives circular separation on every integer block
of diameter at most r/2. This is the spacing input to the additive large sieve. -/
theorem rational_frequency_separation (α β : ℝ) (u d q : ℤ) (r : ℕ)
    (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hα : α = (u : ℝ) / r + β) (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (hd : d ≠ 0) (hspan : |(d : ℝ)| ≤ (r : ℝ) / 2) :
    1 / (2 * (r : ℝ)) ≤ |α * d - q| := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  have hdabs : d.natAbs < r := by
    have h : |(d : ℝ)| < (r : ℝ) := by linarith
    have hi : |d| < (r : ℤ) := by exact_mod_cast h
    have hi' : (d.natAbs : ℤ) < r := by simpa only [Int.natCast_natAbs] using hi
    exact_mod_cast hi'
  have hnum : u * d - q * (r : ℤ) ≠ 0 := by
    intro hz
    have hdiv : (r : ℤ) ∣ u * d := ⟨q, by nlinarith [hz]⟩
    have hdiv' : r ∣ u.natAbs * d.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv
    have hrd := hu.symm.dvd_of_dvd_mul_left hdiv'
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hrd
    omega
  have hnumabs : (1 : ℝ) ≤ |((u * d - q * (r : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hnum
  have hbase : 1 / (r : ℝ) ≤ |(u : ℝ) / r * d - q| := by
    have heq : (u : ℝ) / r * d - q = ((u * d - q * (r : ℤ) : ℤ) : ℝ) / r := by
      push_cast
      field_simp
    rw [heq, abs_div, abs_of_pos hrpos]
    exact div_le_div_of_nonneg_right hnumabs hrpos.le
  have herror : |β * (d : ℝ)| ≤ 1 / (2 * (r : ℝ)) := by
    calc
      _ = |β| * |(d : ℝ)| := abs_mul _ _
      _ ≤ (1 / (r : ℝ) ^ 2) * ((r : ℝ) / 2) :=
        mul_le_mul hβ hspan (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have heq : (u : ℝ) / r * d - q = (α * d - q) - β * d := by rw [hα]; ring
  rw [heq] at hbase
  have htri : |α * d - q - β * d| ≤ |α * d - q| + |β * d| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (α * d - q) 0 (β * d)
  have hhalf : 1 / (r : ℝ) = 2 * (1 / (2 * (r : ℝ))) := by field_simp
  linarith

end Erdos821.S34.Proofs

end

-- Source module Erdos821.S34.IntegerLargeSieve
section
set_option autoImplicit false

open scoped BigOperators Classical
open OAI.LargePrimeGaps

namespace Erdos821.S34.Proofs

/-- Extend a sequence by zero into an integer interval, without changing its
sum. The origin lo is unrestricted. -/
theorem sum_interval_extension {E : Type*} [AddCommMonoid E]
    (s : Finset ℤ) (lo : ℤ) (N : ℕ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) (f : ℤ → E) :
    (∑ i : Fin N, if lo + (i : ℤ) ∈ s then f (lo + (i : ℤ)) else 0) =
      ∑ n ∈ s, f n := by
  let index : Fin N → ℤ := fun i => lo + (i : ℤ)
  have hinj : Function.Injective index := by
    intro i j h
    apply Fin.ext
    dsimp [index] at h
    exact_mod_cast add_left_cancel h
  have him : s ⊆ Finset.univ.image index := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hs n hn
    refine Finset.mem_image.mpr ⟨⟨(n - lo).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp [index]
    omega
  calc
    _ = ∑ n ∈ Finset.univ.image index, if n ∈ s then f n else 0 :=
      (Finset.sum_image (f := fun n => if n ∈ s then f n else 0)
        (fun i _ j _ h => hinj h)).symm
    _ = ∑ n ∈ s, f n := by
      symm
      calc
        _ = ∑ n ∈ s, if n ∈ s then f n else 0 := by
          apply Finset.sum_congr rfl
          intro n hn
          simp [hn]
        _ = _ := Finset.sum_subset him (fun n _ hn => by simp [hn])

/-- The prebuilt additive large sieve on an arbitrary integer interval, with
arbitrary holes in the coefficient support. -/
theorem integer_additive_large_sieve {ι : Type*} (frequencies : Finset ι) (θ : ι → ℝ)
    (D : ℕ) (hD : 0 < D)
    (hsep : ∀ i ∈ frequencies, ∀ j ∈ frequencies, i ≠ j →
      ∀ m : ℤ, 1 / (D : ℝ) ≤ |θ i - θ j - m|)
    (s : Finset ℤ) (lo : ℤ) (N : ℕ) (a : ℤ → ℂ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) :
    (∑ i ∈ frequencies, ‖∑ n ∈ s, a n * bvExp ((n : ℝ) * θ i)‖ ^ 2) ≤
      ((N : ℝ) + (D : ℝ) * (harmonic D : ℝ)) * (∑ n ∈ s, ‖a n‖ ^ 2) := by
  let a' : Fin N → ℂ := fun i => if lo + (i : ℤ) ∈ s then a (lo + (i : ℤ)) else 0
  have hsq : (∑ i : Fin N, ‖a' i‖ ^ 2) = ∑ n ∈ s, ‖a n‖ ^ 2 := by
    simpa [a', apply_ite] using sum_interval_extension s lo N hs (fun n => ‖a n‖ ^ 2)
  have hsum (t : ℝ) : (∑ n ∈ s, a n * bvExp ((n : ℝ) * t)) =
      bvExp ((lo : ℝ) * t) * (∑ i : Fin N, a' i * bvExp (((i : ℕ) : ℝ) * t)) := by
    calc
      _ = ∑ i : Fin N, a' i * bvExp (((lo + (i : ℤ) : ℤ) : ℝ) * t) := by
        symm
        simpa [a', ite_mul] using
          sum_interval_extension s lo N hs (fun n => a n * bvExp ((n : ℝ) * t))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        rw [add_mul, bvExp_add]
        ring
  calc
    _ = ∑ i ∈ frequencies, ‖∑ n : Fin N, a' n * bvExp (((n : ℕ) : ℝ) * θ i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hsum, norm_mul]
      simp
    _ ≤ _ := additive_large_sieve frequencies θ hD hsep N a'
    _ = _ := by rw [hsq]

end Erdos821.S34.Proofs

end

-- Source module Erdos821.S34.BilinearBlocks
section
set_option autoImplicit false

open scoped BigOperators Classical
open OAI.LargePrimeGaps

namespace Erdos821.S34.Proofs

def shortBlockStep (r : ℕ) : ℕ := (r + 1) / 2
def shortBlock (start : ℤ) (r : ℕ) (t : ℤ) : ℕ :=
  (t - start).toNat / shortBlockStep r

theorem shortBlockStep_pos (r : ℕ) (hr : 1 ≤ r) : 0 < shortBlockStep r := by
  unfold shortBlockStep
  omega

theorem shortBlock_span (start i j : ℤ) (r : ℕ) (hr : 1 ≤ r)
    (hi : start ≤ i) (hj : start ≤ j) (hblock : shortBlock start r i = shortBlock start r j) :
    |((i - j : ℤ) : ℝ)| ≤ (r : ℝ) / 2 := by
  have hstep := shortBlockStep_pos r hr
  have hmi := Nat.mod_lt (i - start).toNat hstep
  have hmj := Nat.mod_lt (j - start).toNat hstep
  have hdi := Nat.mod_add_div (i - start).toNat (shortBlockStep r)
  have hdj := Nat.mod_add_div (j - start).toNat (shortBlockStep r)
  change (i - start).toNat / shortBlockStep r = (j - start).toNat / shortBlockStep r at hblock
  rw [hblock] at hdi
  have hpi : (i : ℝ) - j ≤ (shortBlockStep r : ℝ) - 1 := by
    exact_mod_cast (show i - j ≤ (shortBlockStep r : ℤ) - 1 by omega)
  have hpj : (j : ℝ) - i ≤ (shortBlockStep r : ℝ) - 1 := by
    exact_mod_cast (show j - i ≤ (shortBlockStep r : ℤ) - 1 by omega)
  have hu : 2 * shortBlockStep r ≤ r + 1 := by unfold shortBlockStep; omega
  have hu' : 2 * (shortBlockStep r : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hu
  push_cast
  apply abs_le.mpr
  constructor <;> linarith

theorem shortBlock_count (s : Finset ℤ) (start : ℤ) (r : ℕ) (hr : 1 ≤ r)
    (A : ℝ) (hA : 0 ≤ A)
    (hs : ∀ t ∈ s, start ≤ t ∧ (t : ℝ) - start ≤ A) :
    ((s.image (shortBlock start r)).card : ℝ) ≤ 2 * A / r + 1 := by
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlow : r ≤ 2 * shortBlockStep r := by unfold shortBlockStep; omega
  have hlow' : (r : ℝ) ≤ 2 * (shortBlockStep r : ℝ) := by exact_mod_cast hlow
  have hindex (t : ℤ) (ht : t ∈ s) : (shortBlock start r t : ℝ) ≤ 2 * A / r := by
    obtain ⟨hstart, hbound⟩ := hs t ht
    have hoff : ((t - start).toNat : ℝ) = (t : ℝ) - start := by
      exact_mod_cast (show ((t - start).toNat : ℤ) = t - start by omega)
    have hquot : (shortBlock start r t : ℝ) * (shortBlockStep r : ℝ) ≤ A := by
      have h : (shortBlock start r t : ℝ) * (shortBlockStep r : ℝ) ≤
          ((t - start).toNat : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (t - start).toNat (shortBlockStep r)
      exact h.trans (hoff ▸ hbound)
    have hmul := mul_le_mul_of_nonneg_left hlow' (Nat.cast_nonneg (shortBlock start r t))
    apply (le_div_iff₀ hrpos).mpr
    nlinarith
  have hsub : s.image (shortBlock start r) ⊆ Finset.range (⌊2 * A / r⌋₊ + 1) := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have h := Nat.le_floor (hindex t ht)
    exact Finset.mem_range.mpr (by omega)
  have hcard : ((s.image (shortBlock start r)).card : ℝ) ≤ (⌊2 * A / r⌋₊ : ℝ) + 1 := by
    exact_mod_cast (by simpa only [Finset.card_range] using Finset.card_le_card hsub)
  have hfloor := Nat.floor_le (show 0 ≤ 2 * A / (r : ℝ) by positivity)
  linarith

theorem sum_filter_partition {ι κ E : Type*} [DecidableEq κ] [AddCommMonoid E]
    (s : Finset ι) (index : ι → κ) (f : ι → E) :
    (∑ i ∈ s, f i) = ∑ b ∈ s.image index, ∑ i ∈ s.filter (fun i => index i = b), f i := by
  calc
    _ = ∑ b ∈ s.image index, ∑ i ∈ s, if index i = b then f i else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have hb := Finset.mem_image_of_mem index hi
      simp [hb]
    _ = _ := by simp only [Finset.sum_filter]

theorem norm_sum_mul_sq {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2) := by
  have h : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun i => a i * b i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖))

/-- The squared frequency estimate underlying §3's integer bilinear bound. -/
theorem rational_block_large_sieve (α β : ℝ) (u : ℤ) (r : ℕ)
    (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hα : α = (u : ℝ) / r + β) (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (t : Finset ℤ) (start : ℤ) (A : ℝ) (hA : 0 ≤ A)
    (ht : ∀ v ∈ t, start ≤ v ∧ (v : ℝ) - start ≤ A)
    (s : Finset ℤ) (lo : ℤ) (N : ℕ) (a : ℤ → ℂ)
    (hs : ∀ n ∈ s, lo ≤ n ∧ n < lo + N) :
    (∑ v ∈ t, ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2) ≤
      (2 * A / r + 1) * ((N : ℝ) + 2 * r * (harmonic (2 * r) : ℝ)) *
        (∑ n ∈ s, ‖a n‖ ^ 2) := by
  let K : ℝ := (N : ℝ) + 2 * r * (harmonic (2 * r) : ℝ)
  let E : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2
  have hH : 0 ≤ (harmonic (2 * r) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg (fun _ _ => by
      simp only [Rat.cast_inv, Rat.cast_natCast]
      positivity)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hblock (b : ℕ) :
      (∑ v ∈ t.filter (fun v => shortBlock start r v = b),
        ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2) ≤ K * E := by
    have hsep : ∀ i ∈ t.filter (fun v => shortBlock start r v = b),
        ∀ j ∈ t.filter (fun v => shortBlock start r v = b), i ≠ j →
        ∀ q : ℤ, 1 / ((2 * r : ℕ) : ℝ) ≤ |α * i - α * j - q| := by
      intro i hi j hj hij q
      obtain ⟨hi, hbi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, hbj⟩ := Finset.mem_filter.mp hj
      have hspan := shortBlock_span start i j r hr (ht i hi).1 (ht j hj).1
        (hbi.trans hbj.symm)
      have h := rational_frequency_separation α β u (i - j) q r hr hu hα hβ
        (sub_ne_zero.mpr hij) hspan
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub, mul_sub] using h
    have h := integer_additive_large_sieve
      (t.filter (fun v => shortBlock start r v = b)) (fun v => α * (v : ℝ))
      (2 * r) (by omega) hsep s lo N a hs
    convert h using 1
    · apply Finset.sum_congr rfl
      intro v _
      congr 2
      apply Finset.sum_congr rfl
      intro n _
      congr 2
      ring
    · simp only [K, E, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = ∑ b ∈ t.image (shortBlock start r),
        ∑ v ∈ t.filter (fun v => shortBlock start r v = b),
          ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2 :=
      sum_filter_partition t (shortBlock start r) _
    _ ≤ ∑ _ ∈ t.image (shortBlock start r), K * E :=
      Finset.sum_le_sum fun b _ => hblock b
    _ = ((t.image (shortBlock start r)).card : ℝ) * (K * E) := by simp
    _ ≤ (2 * A / r + 1) * (K * E) :=
      mul_le_mul_of_nonneg_right (shortBlock_count t start r hr A hA ht) (mul_nonneg hK hE)
    _ = _ := by dsimp [K, E]; ring

end Erdos821.S34.Proofs

end

-- Source module Erdos821.S34.BilinearEstimate
section
set_option autoImplicit false

open scoped BigOperators Classical
open OAI.LargePrimeGaps

namespace Erdos821.S34.Proofs

theorem e_eq_bvExp (t : ℝ) : Core.e t = bvExp t := by
  unfold Core.e bvExp
  congr 1
  push_cast
  ring

private theorem interval_from_real_bounds (s : Finset ℤ) (X H : ℝ) (hH : 0 ≤ H)
    (hs : ∀ n ∈ s, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H) :
    ∀ n ∈ s, ⌈X⌉ ≤ n ∧ n < ⌈X⌉ + (⌊H⌋₊ + 1 : ℕ) := by
  intro n hn
  have hlo : ⌈X⌉ ≤ n := Int.ceil_le.mpr (hs n hn).1
  have hceil : X ≤ (⌈X⌉ : ℝ) := Int.le_ceil X
  have hoff : ((n - ⌈X⌉).toNat : ℝ) = (n : ℝ) - ⌈X⌉ := by
    exact_mod_cast (show ((n - ⌈X⌉).toNat : ℤ) = n - ⌈X⌉ by omega)
  have hnat : (n - ⌈X⌉).toNat ≤ ⌊H⌋₊ := Nat.le_floor (by rw [hoff]; linarith [(hs n hn).2])
  exact ⟨hlo, by omega⟩

/-- §3 integer bilinear estimate, including intervals with arbitrary origins
and coefficients with arbitrary holes in their support. -/
theorem integer_bilinear (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U V N M α β : ℝ) (u : ℤ) (r : ℕ)
      (s t : Finset ℤ) (a b : ℤ → ℂ),
      1 ≤ U → 1 ≤ V → 1 ≤ r → Nat.Coprime u.natAbs r →
      α = (u : ℝ) / r + β → |β| ≤ (r : ℝ) ^ (-2 : ℤ) →
      (∀ n ∈ s, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ N + C * U) →
      (∀ v ∈ t, M ≤ (v : ℝ) ∧ (v : ℝ) ≤ M + C * V) →
      ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)‖ ≤
        K * Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) * Real.sqrt (∑ v ∈ t, ‖b v‖ ^ 2) *
          Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  let B : ℝ := max (C + 1) (2 * (1 + (Real.log 2)⁻¹))
  let K₂ : ℝ := (2 * C + 1) * B
  have hB₁ : C + 1 ≤ B := le_max_left _ _
  have hB₂ : 2 * (1 + (Real.log 2)⁻¹) ≤ B := le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le (by linarith) hB₁
  have hKpos : 0 < K₂ := mul_pos (by linarith) hBpos
  refine ⟨Real.sqrt K₂, Real.sqrt_pos.mpr hKpos, ?_⟩
  intro U V N M α β u r s t a b hU hV hr hu hα hβ hs ht
  have hUpos : 0 < U := by linarith
  have hVpos : 0 < V := by linarith
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hβ' : |β| ≤ 1 / (r : ℝ) ^ 2 := by
    simpa only [zpow_neg, zpow_ofNat, one_div] using hβ
  have hti : ∀ v ∈ t, ⌈M⌉ ≤ v ∧ (v : ℝ) - ⌈M⌉ ≤ C * V := by
    intro v hv
    exact ⟨Int.ceil_le.mpr (ht v hv).1, by linarith [(ht v hv).2, Int.le_ceil M]⟩
  have hsi := interval_from_real_bounds s N (C * U) (by positivity) hs
  let Ea : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2
  let Eb : ℝ := ∑ v ∈ t, ‖b v‖ ^ 2
  let F : ℝ := U + (1 + V / r) * (U + r * Real.log (2 * r))
  have hEa : 0 ≤ Ea := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEb : 0 ≤ Eb := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2 * (r : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogpos : 0 < Real.log (2 * (r : ℝ)) := hlog₂.trans_le hlog
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hcount : 2 * (C * V) / r + 1 ≤ (2 * C + 1) * (1 + V / r) := by
    have hvr : 0 ≤ V / (r : ℝ) := by positivity
    rw [show 2 * (C * V) / (r : ℝ) = 2 * C * (V / r) by ring]
    nlinarith
  have hlen : ((⌊C * U⌋₊ + 1 : ℕ) : ℝ) ≤ B * U := by
    have hf := Nat.floor_le (show 0 ≤ C * U by positivity)
    have hcu : (C + 1) * U ≤ B * U := mul_le_mul_of_nonneg_right hB₁ hUpos.le
    push_cast
    linarith
  have hH : (harmonic (2 * r) : ℝ) ≤ 1 + Real.log (2 * (r : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using harmonic_le_one_add_log (2 * r)
  have hlogcost : 1 + Real.log (2 * (r : ℝ)) ≤
      (1 + (Real.log 2)⁻¹) * Real.log (2 * (r : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlog₂.le)
    rw [inv_mul_cancel₀ (ne_of_gt hlog₂)] at hh
    nlinarith
  have hHbound : 2 * (r : ℝ) * (harmonic (2 * r) : ℝ) ≤
      B * ((r : ℝ) * Real.log (2 * (r : ℝ))) := by
    have hh := mul_le_mul_of_nonneg_left (hH.trans hlogcost) (show 0 ≤ 2 * (r : ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_right hB₂
      (show 0 ≤ (r : ℝ) * Real.log (2 * (r : ℝ)) by positivity)
    nlinarith
  have hkernel : ((⌊C * U⌋₊ + 1 : ℕ) : ℝ) + 2 * r * (harmonic (2 * r) : ℝ) ≤
      B * (U + r * Real.log (2 * r)) := by
    nlinarith [hlen, hHbound]
  have henergy : (∑ v ∈ t, ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2) ≤ K₂ * F * Ea := by
    have he := rational_block_large_sieve α β u r hr hu hα hβ' t ⌈M⌉ (C * V)
      (by positivity) hti s ⌈N⌉ (⌊C * U⌋₊ + 1) a hsi
    calc
      _ ≤ (2 * (C * V) / r + 1) *
          (((⌊C * U⌋₊ + 1 : ℕ) : ℝ) + 2 * r * (harmonic (2 * r) : ℝ)) * Ea := he
      _ ≤ (2 * (C * V) / r + 1) * (B * (U + r * Real.log (2 * r))) * Ea := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkernel (by positivity)) hEa
      _ ≤ ((2 * C + 1) * (1 + V / r)) * (B * (U + r * Real.log (2 * r))) * Ea := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcount (by positivity)) hEa
      _ = K₂ * ((1 + V / r) * (U + r * Real.log (2 * r))) * Ea := by dsimp [K₂]; ring
      _ ≤ K₂ * F * Ea := by
        apply mul_le_mul_of_nonneg_right _ hEa
        apply mul_le_mul_of_nonneg_left _ hKpos.le
        dsimp [F]
        linarith
  have heq : (∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)) =
      ∑ v ∈ t, b v * (∑ n ∈ s, a n * bvExp (α * n * v)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [e_eq_bvExp]
    ring
  have hsq : ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)‖ ^ 2 ≤ K₂ * Ea * Eb * F := by
    rw [heq]
    have hc := norm_sum_mul_sq t b (fun v => ∑ n ∈ s, a n * bvExp (α * n * v))
    have he := mul_le_mul_of_nonneg_left henergy hEb
    have hh := hc.trans he
    convert hh using 1 <;> dsimp [Eb] <;> ring
  have hrhs : 0 ≤ Real.sqrt K₂ * Real.sqrt Ea * Real.sqrt Eb * Real.sqrt F := by positivity
  have hrhssq : (Real.sqrt K₂ * Real.sqrt Ea * Real.sqrt Eb * Real.sqrt F) ^ 2 = K₂ * Ea * Eb * F := by
    simp only [mul_pow, Real.sq_sqrt hKpos.le, Real.sq_sqrt hEa, Real.sq_sqrt hEb, Real.sq_sqrt hF]
  change ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)‖ ≤
    Real.sqrt K₂ * Real.sqrt Ea * Real.sqrt Eb * Real.sqrt F
  apply (sq_le_sq₀ (norm_nonneg _) hrhs).mp
  simpa only [hrhssq] using hsq

end Erdos821.S34.Proofs

end

-- Source module Erdos821.S34.OwnedLeafProofs
section
set_option autoImplicit false

namespace Erdos821.S34Core

/-- The earlier standalone finite data has the same fields as the shared
analytic interface. This conversion reduces definitionally on every field. -/
def coreGroups (G : Blueprint.Analytic.PrimeGroups) : S34.Core.PrimeGroups where
  size := G.size
  primes := G.primes
  small := G.small
  prime := G.prime
  disjoint := G.disjoint

end Erdos821.S34Core

namespace Erdos821.Blueprint.Analytic

theorem hoeffding_fraction_proof : Erdos821.Blueprint.Analytic.hoeffding_fraction_statement :=
  @Erdos821.S34.Proofs.hoeffding_fraction

example : Erdos821.Blueprint.Analytic.hoeffding_fraction_statement := @hoeffding_fraction_proof

theorem hoeffding_fraction_bound_proof : Erdos821.Blueprint.Analytic.hoeffding_fraction_bound_statement :=
  @Erdos821.S34.Proofs.hoeffding_fraction_bound

example : Erdos821.Blueprint.Analytic.hoeffding_fraction_bound_statement := @hoeffding_fraction_bound_proof

theorem integer_bilinear_proof : Erdos821.Blueprint.Analytic.integer_bilinear_statement :=
  @Erdos821.S34.Proofs.integer_bilinear

example : Erdos821.Blueprint.Analytic.integer_bilinear_statement := @integer_bilinear_proof

theorem collapse_l2_proof : Erdos821.Blueprint.Analytic.collapse_l2_statement := by
  intro G k f s R hR hρ
  exact Erdos821.S34.Proofs.collapse_l2 (Erdos821.S34Core.coreGroups G) k f s R hR hρ

example : Erdos821.Blueprint.Analytic.collapse_l2_statement := @collapse_l2_proof

end Erdos821.Blueprint.Analytic

end

-- Source module Erdos821.S34.ProductSupport
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem tuple_product_pos (G : PrimeGroups) (k : Fin G.size → ℕ) (z : Tuple G k) :
    0 < product G k z := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro j _
  exact (G.prime g (z g j).val (z g j).property).pos

theorem log_tuple_product (G : PrimeGroups) (k : Fin G.size → ℕ) (z : Tuple G k) :
    Real.log (product G k z) = ∑ g, ∑ j, Real.log (z g j).val := by
  simp only [product, Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro g _
    rw [Real.log_prod]
    intro j _
    exact_mod_cast (G.prime g (z g j).val (z g j).property).ne_zero
  · intro g _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (G.prime g (z g j).val (z g j).property).ne_zero

theorem slot_count_bound (G : PrimeGroups) (k : Fin G.size → ℕ) (m : ℕ)
    (hk : bigSlots G k m) : (∑ g, k g) ≤ m * G.big.card := by
  calc
    _ = ∑ g ∈ G.big, k g := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro g _ hg
      apply (hk.2 g).2
      simpa [PrimeGroups.big] using hg
    _ ≤ ∑ _g ∈ G.big, m := Finset.sum_le_sum fun g _ => (hk.2 g).1
    _ = _ := by simp [mul_comm]

theorem log_product_bounds (P : Geometry) (x : ℝ) (G : PrimeGroups)
    (hL : 0 ≤ L x) (hG : Admissible P x G) (k : Fin G.size → ℕ) (m : ℕ)
    (hk : bigSlots G k m) (z : Tuple G k) :
    L x ^ P.c ≤ Real.log (product G k z) ∧
      Real.log (product G k z) ≤ (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
  have hlabel (g : Fin G.size) (j : Fin (k g)) :
      L x ^ P.c ≤ Real.log (z g j).val ∧ Real.log (z g j).val ≤ L x ^ P.d := by
    have hbig : g ∉ G.small := by
      intro hg
      have hz := (hk.2 g).2 hg
      have hj := j.isLt
      omega
    have hp := hG.2.2.2.1 g (z g j).val (z g j).property
    rw [if_neg hbig] at hp
    have hpos : (0 : ℝ) < (z g j).val := by
      exact_mod_cast (G.prime g (z g j).val (z g j).property).pos
    constructor
    · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hp.1
    · simpa only [Real.log_exp] using Real.log_le_log hpos hp.2
  rw [log_tuple_product]
  have hnonneg (g : Fin G.size) (j : Fin (k g)) : 0 ≤ Real.log (z g j).val :=
    Real.log_natCast_nonneg _
  constructor
  · have hex : ∃ g, 0 < k g := by
      by_contra! h
      have hz : (∑ g, k g) = 0 := Finset.sum_eq_zero fun g _ => Nat.eq_zero_of_le_zero (h g)
      have hspos := hk.1
      omega
    obtain ⟨g, hg⟩ := hex
    let j : Fin (k g) := ⟨0, hg⟩
    exact (hlabel g j).1.trans ((Finset.single_le_sum (fun j _ => hnonneg g j)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun g => ∑ j, Real.log (z g j).val)
        (fun g _ => Finset.sum_nonneg fun j _ => hnonneg g j) (Finset.mem_univ g)))
  · calc
      _ ≤ ∑ g, ∑ _j : Fin (k g), L x ^ P.d :=
        Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun j _ => (hlabel g j).2
      _ = (∑ g, (k g : ℝ)) * L x ^ P.d := by simp [← Finset.sum_mul]
      _ ≤ ((m : ℝ) * (G.big.card : ℝ)) * L x ^ P.d := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL _)
        exact_mod_cast slot_count_bound G k m hk
      _ ≤ _ := by
        have hb := hG.2.1.2
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hd : 0 ≤ L x ^ P.d := Real.rpow_nonneg hL _
        nlinarith [mul_le_mul_of_nonneg_left hb hm,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hm) hd]

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.ScaleGrowth
section
set_option autoImplicit false
open Filter

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem eventually_power_le_label_scale (A c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, L x ^ A ≤ ε * Real.exp (L x ^ c) := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have ht : Tendsto (fun x => L x ^ c) atTop atTop := (tendsto_rpow_atTop hc).comp hL
  have ho := (isLittleO_rpow_exp_atTop (A / c)).comp_tendsto ht
  have hb := ho.bound hε
  filter_upwards [hb, hL.eventually_gt_atTop 0] with x hx hLx
  have he : (L x ^ c) ^ (A / c) = L x ^ A := by
    rw [← Real.rpow_mul hLx.le]
    congr 1
    field_simp
  change ‖(L x ^ c) ^ (A / c)‖ ≤ ε * ‖Real.exp (L x ^ c)‖ at hx
  rw [he] at hx
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLx A),
    abs_of_pos (Real.exp_pos _)] using hx

theorem eventually_log_count_bound (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * T x + 1 ≤ L x := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).comp_tendsto hL
  have hε : 0 < 1 / (2 * (C + 1)) := by positivity
  filter_upwards [hsmall.bound hε, hL.eventually_ge_atTop 2] with x hx hLx
  have ht : 0 ≤ T x := Real.log_nonneg (by linarith : 1 ≤ L x)
  have hLpos : 0 < L x := by linarith
  have hb : T x ≤ (1 / (2 * (C + 1))) * L x := by
    change ‖T x‖ ≤ (1 / (2 * (C + 1))) * ‖L x ^ (1 : ℝ)‖ at hx
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_pos hLpos] using hx
  have hm := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp (by
    simpa only [one_div_mul_eq_div] using hb)
  nlinarith

end
end Erdos821.S34Core

end

-- Source module Erdos821.P7.Support
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem exists_list_of_coefficient_ne_zero (D : BandData) (x : ℝ) (jstar v : ℕ)
    (hv : D.aQ x jstar v ≠ 0) : ∃ z : D.Lists x jstar, D.listProduct z = v := by
  unfold BandData.aQ at hv
  have hcard : (Finset.univ.filter (fun z : D.Lists x jstar => D.listProduct z = v)).card ≠ 0 := by
    exact_mod_cast (mul_ne_zero_iff.mp hv).2
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
  exact ⟨z, (Finset.mem_filter.mp hz).2⟩

theorem prime_dvd_group_or_free (G : PrimeGroups) (u : ℕ) (hu : 0 < u)
    (p : ℕ) (hp : p.Prime) (hpu : p ∣ u) :
    p ∈ Erdos821.S56Core.groupPrimes G ∨ p ∣ groupFreePart G u := by
  rw [← Erdos821.S56Core.groupPart_mul_freePart G u hu] at hpu
  rcases hp.dvd_mul.mp hpu with hpart | hfree
  · left
    unfold Erdos821.S56Core.groupPart at hpart
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpart
    have hprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1
    have heq : p = q := Nat.prime_eq_prime_of_dvd_pow hp hprime hpq
    exact heq ▸ (Finset.mem_inter.mp hq).2
  · exact Or.inr hfree

theorem eventually_exp_log_rpow_le (d δ : ℝ) (hd : d < 1) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (L x ^ d) ≤ x ^ δ := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp
    Erdos821.S56Core.tendsto_L
  filter_upwards [ht.eventually (eventually_lt_nhds hδ), eventually_gt_atTop (1 : ℝ)]
    with x hx hx1
  have hL : 0 < L x := Real.log_pos hx1
  have hpow : L x ^ (d - 1) ≤ δ := by
    convert hx.le using 1 <;> congr 1 <;> ring
  have hpower : L x ^ d ≤ δ * L x := by
    rw [Real.rpow_sub_one hL.ne'] at hpow
    exact (div_le_iff₀ hL).mp hpow
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx1)]
  exact Real.exp_le_exp.mpr (by simpa only [L, mul_comm] using hpower)

theorem band_scale_exp_upper (D : BandData) (hD : D.Valid) (δ x : ℝ)
    (hδ : D.c₂ * D.s' < δ) (hx : 1 < x) (j : ℕ) :
    Real.exp (D.c₂ * D.scale x j) ≤ x ^ δ := by
  have hL : 0 < L x := Real.log_pos hx
  have hc₂ : 0 < D.c₂ := hD.2.1.trans hD.2.2.1
  have hscale := Erdos821.S56Core.scale_antitone D hD x hL 0 j (Nat.zero_le j)
  simp only [BandData.scale, pow_zero, div_one] at hscale
  have hnum : D.c₂ * D.scale x j ≤ (D.c₂ * D.s') * L x := by
    have h := mul_le_mul_of_nonneg_left hscale hc₂.le
    simpa only [BandData.scale, mul_assoc] using h
  calc
    _ ≤ Real.exp ((D.c₂ * D.s') * L x) := Real.exp_le_exp.mpr hnum
    _ = x ^ (D.c₂ * D.s') := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hx)]
      congr 1
      dsimp [L]
      ring
    _ ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_le hx.le hδ.le

theorem logpower_eq_exp (x : ℝ) (hL : 0 < L x) :
    L x ^ (20 : ℕ) = Real.exp (20 * T x) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL]
  simp only [T, Nat.cast_ofNat]
  congr 1
  ring

/-- The support condition holds uniformly in the slot index, including indices
past the last band, when all actual slots are pure primes. -/
theorem candidate_support_bounds (δ : ℝ) (C : CandidateData) (hC : C.Geometry δ) :
    ∀ᶠ x : ℝ in atTop, ∀ jstar u : ℕ, C.weighted x jstar u ≠ 0 →
      x ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * x ∧
        ∀ p : ℕ, p.Prime → p ∣ u → L x ^ (20 : ℕ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ^ δ := by
  rcases hC with ⟨hD, _, _, _, _, hδ, hlast, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hsupp, _, _⟩
  let P := C.bands.geometry
  have hδpos : 0 < δ :=
    (mul_pos (hD.2.1.trans hD.2.2.1) hD.2.2.2.1).trans hδ
  have hPlo := Erdos821.S34Core.eventually_power_le_label_scale 20 P.a 1 P.ordered.1 zero_lt_one
  have hPup := eventually_exp_log_rpow_le P.d δ
    (by linarith [P.ordered.2.2.2.2]) hδpos
  have hW := Erdos821.P6Off.eventually_log_rpow_le_W 20
  have hDcopy := hD
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, _, _, hdata⟩ := hDcopy
  filter_upwards [hlast, hdata, hPlo, hPup, hW, eventually_gt_atTop (1 : ℝ),
    eventually_ge_atTop (Real.exp (Erdos821.P6Mass.thresh P))]
    with x ht hd hpl hpu hw hx hthreshold
  have hL : 0 < L x := Real.log_pos hx
  have hpl' : L x ^ (20 : ℕ) ≤ Real.exp (L x ^ P.a) := by
    norm_num only [one_mul, Real.rpow_ofNat] at hpl
    exact hpl
  have hw' : L x ^ (20 : ℕ) ≤ W x := by
    norm_num only [Real.rpow_ofNat] at hw
    exact hw
  intro jstar u hu
  obtain ⟨hux, hxu⟩ := weighted_interval_support C hsupp x (zero_lt_one.trans hx) jstar u hu
  have hu0 : 0 < u := by exact_mod_cast (zero_lt_one.trans hx).trans_le hux
  have hcoef : C.bands.aQ x jstar (groupFreePart (C.bands.groups x) u) ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).1).1
  obtain ⟨z, hz⟩ := exists_list_of_coefficient_ne_zero C.bands x jstar _ hcoef
  refine ⟨hux, hxu, ?_⟩
  intro p hp hdiv
  rcases prime_dvd_group_or_free (C.bands.groups x) u hu0 p hp hdiv with hgroup | hfree
  · obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hgroup
    exact ⟨hpl'.trans (Erdos821.P6Mass.prime_ge_exp_a hthreshold hd.1 hpg),
      (Erdos821.P6Mass.prime_le_exp_d hthreshold hd.1 hpg).trans hpu⟩
  · rw [← hz] at hfree
    obtain ⟨s, _, hps⟩ := hp.prime.exists_mem_finset_dvd hfree
    have hslot := Erdos821.S56Core.slot_value_bounds C.bands z s
    have hup : ((z s).val : ℝ) ≤ x ^ δ := hslot.2.trans
      (band_scale_exp_upper C.bands hD δ x hδ hx s.1.val)
    have hps' : (p : ℝ) ≤ (z s).val := by
      exact_mod_cast Nat.le_of_dvd (Erdos821.S56Core.slot_value_pos C.bands z s) hps
    refine ⟨?_, hps'.trans hup⟩
    have hmem := (z s).property
    by_cases he : s.1.val = jstar ∧ s.2.val = 0
    · simp only [BandData.slotValues, he, ite_true] at hmem
      exact hw'.trans ((Finset.mem_filter.mp hmem).2.2 p hp hps).le
    · simp only [BandData.slotValues, he, ite_false] at hmem
      have hprime : ((z s).val).Prime := (Finset.mem_filter.mp hmem).2
      have heq : p = (z s).val := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hps
      have hs : C.bands.scale x (C.bands.last x) ≤ C.bands.scale x s.1.val :=
        Erdos821.S56Core.scale_antitone C.bands hD x hL s.1.val (C.bands.last x)
          (Nat.le_of_lt_succ s.1.isLt)
      have hlog : 20 * T x ≤ C.bands.c₁ * C.bands.scale x s.1.val :=
        ht.1.trans (mul_le_mul_of_nonneg_left hs hD.2.1.le)
      rw [logpower_eq_exp x hL, heq]
      exact (Real.exp_le_exp.mpr hlog).trans hslot.1

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.BoundsAssembly
section
noncomputable section
open Filter

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- The remaining mass estimates, without repeating the already proved
pointwise and prime-factor support controls. No proof is assumed here. -/
def CandidateMassTask : Prop :=
  ClassicalInputs → ∀ (δ : ℝ) (C : CandidateData), C.Geometry δ →
    ∃ CA cmin cmax : ℝ, 0 < cmin ∧ 0 < cmax ∧
      ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
        x * L x ^ (-CA) ≤ C.mass x jstar ∧
        cmin * (x / L x) * C.bands.harmonicQ x jstar * C.bands.harmonicP x ≤ C.mass x jstar ∧
        C.mass x jstar ≤ cmax * (x / L x) * C.bands.harmonicQ x jstar * C.bands.harmonicP x

theorem candidate_bounds_of_massTask (hmass : CandidateMassTask) :
    Erdos821.Blueprint.candidate_bounds_statement := by
  intro hc δ C hC
  obtain ⟨CA, cmin, cmax, hmin, hmax, hm⟩ := hmass hc δ C hC
  obtain ⟨K, hK, hp⟩ := candidate_pointwise_bound δ C hC
  refine ⟨K, CA, cmin, cmax, hK, hmin, hmax, ?_⟩
  intro jstar hj
  filter_upwards [hm jstar hj, hp jstar, candidate_support_bounds δ C hC]
    with x hm hp hs
  exact ⟨hm.1, hm.2.1, hm.2.2, geometry_weighted_nonneg C δ hC x jstar,
    hp, hs jstar⟩

example (hmass : CandidateMassTask) : Erdos821.Blueprint.candidate_bounds_statement :=
  candidate_bounds_of_massTask hmass

end Erdos821.P7Core

end
end
