module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU023
public import XU046
public import XU047
public import XU050
public import XU052
public import XUCommon

@[expose] public section

-- Source module Erdos821.P3Edge.LargeX
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {x : ℝ}

/-- Logarithmic scale exceeds one from `x ≥ 3`. -/
lemma one_lt_L (hx : 3 ≤ x) : 1 < L x := by
  unfold L
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
  calc (1 : ℝ) = Real.log (Real.exp 1) := h1
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he
    _ ≤ Real.log x := Real.log_le_log (by norm_num) hx

lemma V_pos_of_adm {x : ℝ} (hP : P.Admissible F x) (g : P.Group) : 0 < P.V g :=
  lt_of_lt_of_le F.vMin_pos ((hP.2.2.2.2.1 g).1)

lemma V_le_of_adm {x : ℝ} (hP : P.Admissible F x) (g : P.Group) : P.V g ≤ F.vMax :=
  ((hP.2.2.2.2.1 g).2)

/-- Big primes are large: from admissibility. -/
lemma big_prime_ge {x : ℝ} (hP : P.Admissible F x)
    (g : P.BigGroup) (p : P.Prime g.val) : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) := by
  have h := hP.2.2.2.2.2 g.val p.val p.property
  -- hP.2.2.2 : ∀ g p, p ∈ primes g → if big g then ... ; g.val has big = true
  have hb : P.big g.val = true := g.property
  rw [hb] at h
  simpa using h.1

/-- `N x + 1` grows at most linearly in `L x` once `1 ≤ L x`. -/
lemma Nx_add_one_le (hx : 1 ≤ L x) : ((N x + 1 : ℕ) : ℝ) ≤ 5 * L x := by
  have hL0 : 0 ≤ L x := le_trans zero_le_one hx
  have hrpow52 : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by
    have h1 : ((52 : ℝ) / 100) ≤ 1 := by norm_num
    calc (L x) ^ ((52 : ℝ) / 100) ≤ (L x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx h1
      _ = L x := Real.rpow_one _
  have hR : ((R x : ℕ) : ℝ) ≤ (L x) ^ ((52 : ℝ) / 100) + 1 := by
    have h := Nat.ceil_lt_add_one (a := (L x) ^ ((52 : ℝ) / 100))
      (Real.rpow_nonneg hL0 ((52 : ℝ) / 100))
    -- h : ↑⌈(Lx)^0.52⌉₊ < (Lx)^0.52 + 1 ; R x is exactly that ceil
    simpa [R] using le_of_lt h
  have hN : ((N x : ℕ) : ℝ) ≤ 4 * L x := by
    have : ((N x : ℕ) : ℝ) = 2 * ((R x : ℕ) : ℝ) := by simp [N]
    rw [this]
    calc 2 * ((R x : ℕ) : ℝ) ≤ 2 * ((L x) ^ ((52 : ℝ) / 100) + 1) := by
            apply mul_le_mul_of_nonneg_left hR (by norm_num)
      _ ≤ 2 * (L x + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            linarith [hrpow52]
      _ ≤ 4 * L x := by linarith [hx]
  push_cast
  linarith [hN, hx]

/-- Exponential of a positive power dominates: single Taylor term. -/
lemma exp_ge_pow_div (y : ℝ) (hy : 0 ≤ y) (k : ℕ) :
    y ^ k / (k.factorial : ℝ) ≤ Real.exp y := by
  have hnn : ∀ i ∈ Finset.range (k + 1), (0:ℝ) ≤ y ^ i / (i.factorial : ℝ) := by
    intro i _
    apply div_nonneg (pow_nonneg hy _)
    positivity
  calc y ^ k / (k.factorial : ℝ)
      ≤ ∑ i ∈ Finset.range (k + 1), y ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_self k))
    _ ≤ Real.exp y := Real.sum_le_exp_of_nonneg hy (k + 1)

/-- Fixed-data constant: how many Taylor terms dominate `L x`. -/
def taylorTerms (F : FixedData) : ℕ := ⌈2 / F.c⌉₊ + 1

lemma taylorTerms_pos_c (F : FixedData) : 0 < F.c :=
  lt_trans (lt_trans F.a_pos F.ab) F.bc

lemma taylorTerms_mul (F : FixedData) :
    2 ≤ F.c * (taylorTerms F : ℝ) := by
  have hc : 0 < F.c := taylorTerms_pos_c F
  unfold taylorTerms
  have h1 : (2 / F.c : ℝ) ≤ ((⌈2 / F.c⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : ((⌈2 / F.c⌉₊ : ℕ) : ℝ) ≤ ((⌈2 / F.c⌉₊ + 1 : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    omega
  have h3 : F.c * (2 / F.c) = 2 := by field_simp
  calc (2:ℝ) = F.c * (2 / F.c) := h3.symm
    _ ≤ F.c * ((⌈2 / F.c⌉₊ + 1 : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hc)
        calc (2 / F.c : ℝ) ≤ ((⌈2 / F.c⌉₊ : ℕ) : ℝ) := h1
          _ ≤ ((⌈2 / F.c⌉₊ + 1 : ℕ) : ℝ) := h2

/-- For large `L x`, primes exceed twice the auxiliary sum. -/
lemma exp_pow_ge_ten_mul (hx : 1 ≤ L x)
    (hL : 10 * ((taylorTerms F).factorial : ℝ) ≤ L x) :
    10 * L x ≤ Real.exp ((L x) ^ F.c) := by
  have hc : 0 < F.c := taylorTerms_pos_c F
  set k := taylorTerms F with hk
  have hy0 : (0:ℝ) ≤ (L x) ^ F.c := Real.rpow_nonneg (le_trans zero_le_one hx) _
  have hterm := exp_ge_pow_div ((L x) ^ F.c) hy0 k
  -- ((Lx)^c)^k = (Lx)^(c*k), and c*k ≥ 2 so (Lx)^(c*k) ≥ (Lx)^2
  have hpow : ((L x) ^ F.c) ^ k = (L x) ^ (F.c * (k : ℝ)) := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (le_trans zero_le_one hx)]
  have hck : (2:ℝ) ≤ F.c * k := taylorTerms_mul F
  have hL2 : (L x) ^ (2:ℝ) ≤ (L x) ^ (F.c * k) :=
    Real.rpow_le_rpow_of_exponent_le hx hck
  have hL2eq : (L x) ^ (2:ℝ) = (L x) * L x := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_two]
  have hkpos : (0:ℝ) < (k.factorial : ℝ) := by positivity
  have hLx_pos : 0 < L x := lt_of_lt_of_le zero_lt_one hx
  have hterm2 : (L x) ^ (F.c * k) / (k.factorial : ℝ) ≤ Real.exp ((L x) ^ F.c) := by
    have h2 : ((L x) ^ F.c) ^ k / (k.factorial : ℝ) ≤ Real.exp ((L x) ^ F.c) := by
      have h3 := exp_ge_pow_div ((L x) ^ F.c)
        (Real.rpow_nonneg (le_of_lt hLx_pos) _) k
      linarith [h3]
    rwa [hpow] at h2
  have hstep : (L x) ^ (2:ℝ) / (k.factorial : ℝ) ≤ Real.exp ((L x) ^ F.c) := by
    have hdiv : (L x) ^ (2:ℝ) / (k.factorial : ℝ)
        ≤ (L x) ^ (F.c * k) / (k.factorial : ℝ) := by
      gcongr
    exact le_trans hdiv hterm2
  have hfin : 10 * L x ≤ (L x) * L x / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hkpos]
    have hmul := mul_le_mul_of_nonneg_right hL (le_of_lt hLx_pos)
    nlinarith [hmul]
  calc 10 * L x ≤ (L x) * L x / (k.factorial : ℝ) := hfin
    _ = (L x) ^ (2:ℝ) / (k.factorial : ℝ) := by rw [hL2eq]
    _ ≤ Real.exp ((L x) ^ F.c) := hstep

/-- Auxiliary sum is at most `n+1`. -/
lemma eta_sum_le (n : ℕ) : ∑ i : Fin (n + 1), eta F n i ≤ ((n + 1 : ℕ) : ℝ) := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => eta F n i) (1:ℝ)
    (fun i _ => le_of_lt (eta_lt_one F n i))
  simpa [Finset.card_univ] using h

/-- Baseline is at least one half for large `x`. -/
lemma baseline_ge_half {x : ℝ} (hx1 : 1 ≤ L x)
    (hP : P.Admissible F x) (n : ℕ) (hn : n = N x)
    (hL : 10 * ((taylorTerms F).factorial : ℝ) ≤ L x)
    (g : P.BigGroup) (p : P.Prime g.val) :
    (1:ℝ)/2 ≤ baselinePrime F n p.val := by
  have hc : 0 < F.c := lt_trans (lt_trans F.a_pos F.ab) F.bc
  have hS : ∑ i : Fin (n + 1), eta F n i ≤ 5 * L x := by
    have h1 : ∑ i : Fin (n + 1), eta F n i ≤ ((n + 1 : ℕ) : ℝ) := eta_sum_le n
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ 5 * L x := by
      rw [hn]; exact Nx_add_one_le hx1
    linarith
  have hpge := big_prime_ge hP g p
  have hexp := exp_pow_ge_ten_mul hx1 hL
  have hppos : 0 < (p.val : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hpge
  have h2S : 2 * (∑ i : Fin (n + 1), eta F n i) ≤ (p.val : ℝ) := by linarith
  have hSp : (∑ i : Fin (n + 1), eta F n i) / (p.val : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hppos]
    linarith
  have hdiv : ((p.val : ℝ))⁻¹ * (∑ i : Fin (n + 1), eta F n i)
      = (∑ i : Fin (n + 1), eta F n i) / (p.val : ℝ) := by
    rw [div_eq_mul_inv, mul_comm]
  have h2 : (1:ℝ) - 1/2 = 1/2 := by norm_num
  rw [← h2]
  unfold baselinePrime
  rw [hdiv]
  exact sub_le_sub_left hSp 1

/-- Tilted densities are positive for large `x`. -/
lemma tiltedMu_pos {x : ℝ} (hx1 : 1 ≤ L x)
    (hP : P.Admissible F x) (n : ℕ) (hn : n = N x)
    (hL : 10 * ((taylorTerms F).factorial : ℝ) ≤ L x)
    (g : P.BigGroup) (p : P.Prime g.val) : 0 < tiltedMu F P n g.val p := by
  unfold tiltedMu
  apply inv_pos.mpr
  apply mul_pos
  · apply mul_pos
    · exact V_pos_of_adm hP g.val
    · have h := (P.prime g.val p.val p.property).pos
      exact_mod_cast h
  · have hb := baseline_ge_half hx1 hP n hn hL g p
    linarith

/-- Fresh tilted mass per big group is at most two for large `x`. -/
lemma tiltedMu_sum_le_two {x : ℝ} (hx1 : 1 ≤ L x)
    (hP : P.Admissible F x) (n : ℕ) (hn : n = N x)
    (hL : 10 * ((taylorTerms F).factorial : ℝ) ≤ L x)
    (g : P.BigGroup) : ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2 := by
  have hb : ∀ p : P.Prime g.val, (1:ℝ)/2 ≤ baselinePrime F n p.val :=
    fun p => baseline_ge_half hx1 hP n hn hL g p
  have hinv : ∀ p : P.Prime g.val, (baselinePrime F n p.val)⁻¹ ≤ 2 := by
    intro p
    have hbp : 0 < baselinePrime F n p.val := lt_of_lt_of_le (by norm_num) (hb p)
    have h2 : (2:ℝ) = (1/2)⁻¹ := by norm_num
    rw [h2]
    exact (inv_le_inv₀ hbp (by norm_num)).mpr (hb p)
  calc ∑ p : P.Prime g.val, tiltedMu F P n g.val p
      = ∑ p : P.Prime g.val, P.mu g.val p * (baselinePrime F n p.val)⁻¹ := by
        apply Finset.sum_congr rfl
        intro p _
        unfold tiltedMu PrimeGroups.mu
        rw [mul_inv]
    _ ≤ ∑ _p : P.Prime g.val, P.mu g.val _p * 2 := by
        apply Finset.sum_le_sum
        intro p _
        apply mul_le_mul_of_nonneg_left (hinv p)
        exact (mu_pos_of_V_pos g.val (V_pos_of_adm hP g.val) p).le
    _ = 2 := by
        rw [← Finset.sum_mul, mu_sum_eq_one g.val (ne_of_gt (V_pos_of_adm hP g.val)),
          one_mul]

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.Absolute
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

lemma memoryWeight_pos (r : MemoryParameters F) (z : P.MemoryState (J + F.ell)) :
    0 < P.memoryWeight r.v z := by
  unfold PrimeGroups.memoryWeight
  exact pow_pos (lt_trans zero_lt_one r.v_gt) _

lemma memoryWeight_nonneg (r : MemoryParameters F) (z : P.MemoryState (J + F.ell)) :
    0 ≤ P.memoryWeight r.v z :=
  (memoryWeight_pos r z).le

lemma absoluteMemoryEdgeKernel_nonneg (A : Model F P J m) (n : ℕ) (rho theta : ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell)) :
    0 ≤ absoluteMemoryEdgeKernel A n rho theta i .all s t := by
  unfold absoluteMemoryEdgeKernel
  apply mul_nonneg (edgeSymmetryFactor_nonneg P _)
  apply Finset.sum_nonneg
  intro c _
  split_ifs with hc
  · exact norm_nonneg _
  · exact le_refl 0

lemma norm_cast_absolute (A : Model F P J m) (n : ℕ) (rho theta : ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell)) :
    ‖((absoluteMemoryEdgeKernel A n rho theta i .all s t : ℝ) : ℂ)‖ =
      absoluteMemoryEdgeKernel A n rho theta i .all s t := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (absoluteMemoryEdgeKernel_nonneg A n rho theta i s t)]

-- Coefficient norms: oscillation (pattern coeff * imaginaryPower, phase) has
-- modulus ≤ patternMass; rawEdgeWeight carries all masses/dampings.
lemma edgeChoiceCoefficient_norm_le (A : Model F P J m) (n : ℕ) (rho theta : ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    ‖edgeChoiceCoefficient A n rho theta i s t c‖ ≤
      A.patternMass * |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1
        (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2| := by
  classical
  unfold edgeChoiceCoefficient
  simp only []
  -- Decompose: (raw:ℂ) * (z or zr) * phase.
  have hphase : ‖phase (theta * ((edgeDelta A (A.pattern c.2.2.1) (edgeForward i)
      (permuteActive c.1 s).2.1 c.2.2.2.1 : ℤ) : ℝ))‖ = 1 :=
    norm_phase _
  have hcoeff : ∀ (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J),
      ‖(A.pattern c.2.2.1).coefficient a b u * imaginaryPower
        ((A.pattern c.2.2.1).D (permuteActive c.1 s).2.1 c.2.2.2.1) A.zeta‖ ≤
        A.patternMass := by
    intro a b u
    calc ‖(A.pattern c.2.2.1).coefficient a b u * imaginaryPower _ _‖
        = ‖(A.pattern c.2.2.1).coefficient a b u‖ * 1 := by
          rw [norm_mul, norm_imaginaryPower, mul_one]
      _ ≤ A.patternMass := by
          have h := coeff_le_patternMass A c.2.2.1 a b u
          linarith [norm_nonneg ((A.pattern c.2.2.1).coefficient a b u)]
  by_cases hf : edgeForward i = true
  · simp only [hf, ite_true] at ⊢
    rw [hf] at hphase
    have hz := hcoeff (P.restrictBig (permuteActive c.1 s).2.1)
      (P.restrictBig (permuteActive c.2.1 t).2.1) (fun g => c.2.2.2.1 g.val)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase, mul_one,
      mul_comm A.patternMass _]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  · rw [if_neg hf] at ⊢
    have hz := hcoeff (P.restrictBig (permuteActive c.2.1 t).2.1)
      (P.restrictBig (permuteActive c.1 s).2.1) (fun g => c.2.2.2.1 g.val)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      hphase, mul_one, mul_comm A.patternMass _]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.RowSupport
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def targetSmall (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) : P.SmallResidues :=
  translateSmallResidues
    (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
    (permuteActive c.1 s).1

def targetMem (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (g : P.BigGroup) : P.Memory (g : P.Group) :=
  translateMemory
    (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
    (deleteMemoryIndices ((permuteActive c.1 s).2.2 g) (retrievedIndices c.2.2.2.2 g) +
      storedMemory ((permuteActive c.1 s).2.1 (g : P.Group)) (c.2.2.2.2.1 g))

lemma valid_target_small (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (h : edgeChoiceValid A .all i s t c) :
    t.1 = targetSmall A i s c := by
  have h2 : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
      (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 := by
    simpa [edgeChoiceValid] using h.1
  have h3 := h2.2.2.2.2.1
  have ht : ((permuteActive c.2.1 t).1) = t.1 := rfl
  rw [ht] at h3
  unfold targetSmall
  exact h3

lemma valid_target_mem (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (h : edgeChoiceValid A .all i s t c) (g : P.BigGroup) :
    t.2.2 g = targetMem A i s c g := by
  have h2 : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
      (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 := by
    simpa [edgeChoiceValid] using h.1
  have hmem := ((h2.2.2.2.2.2 g).2.2.2.2)
  have ht : ((permuteActive c.2.1 t).2.2 g) = t.2.2 g := rfl
  rw [ht] at hmem
  unfold targetMem
  exact hmem

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.RowFinite
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def mkTarget (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s : P.MemoryState (J + F.ell)) :
    EdgeChoice A s × P.Labels (J + F.ell) → P.MemoryState (J + F.ell) :=
  fun p => (targetSmall A i s p.1, p.2, fun g => targetMem A i s p.1 g)

lemma mkTarget_eq (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (h : edgeChoiceValid A .all i s t c) :
    t = mkTarget A i s (c, t.2.1) := by
  have h1 : t.1 = targetSmall A i s c := valid_target_small A i s t c h
  have h3 : t.2.2 = fun g => targetMem A i s c g := by
    funext g
    exact valid_target_mem A i s t c h g
  simp only [mkTarget]
  apply Prod.ext
  · exact h1
  · apply Prod.ext
    · rfl
    · exact h3

lemma row_valid_set_finite (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s : P.MemoryState (J + F.ell)) :
    Set.Finite {t : P.MemoryState (J + F.ell) | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} := by
  classical
  have hsub : {t : P.MemoryState (J + F.ell) | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} ⊆
      Set.image (mkTarget A i s) Set.univ := by
    intro t ht
    obtain ⟨c, hc⟩ := ht
    exact ⟨(c, t.2.1), Set.mem_univ _, (mkTarget_eq A i s t c hc).symm⟩
  exact (Set.finite_univ.image _).subset hsub

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.RowSummable
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

lemma edgeSymmetryFactor_pos (P : PrimeGroups) (M : ℕ) :
    0 < edgeSymmetryFactor P M := by
  unfold edgeSymmetryFactor
  have hcard : 0 < (Fintype.card (P.Permutations M) : ℝ) := by
    have h1 : 0 < Fintype.card (P.Permutations M) := Fintype.card_pos
    exact Nat.cast_pos.mpr h1
  positivity

lemma edgeSymmetryFactor_ne_zero (P : PrimeGroups) (M : ℕ) :
    edgeSymmetryFactor P M ≠ 0 :=
  ne_of_gt (edgeSymmetryFactor_pos P M)

lemma absKernel_eq (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    absoluteMemoryEdgeKernel A n rho theta i .all s t =
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
        if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := rfl

lemma row_kernel_support_subset (A : Model F P J m) {n : ℕ} (rho theta : ℝ) (i : Fin n)
    (s : P.MemoryState (J + F.ell)) :
    {t | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} ⊆
      {t | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} := by
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ⊢
  rw [absKernel_eq] at ht
  have hfac := edgeSymmetryFactor_ne_zero P (J + F.ell)
  have hsum : (∑ c : EdgeChoice A s, if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) ≠ 0 := by
    intro h0
    apply ht
    rw [h0, mul_zero]
  by_contra hnone
  push Not at hnone
  have hall : ∀ c : EdgeChoice A s, (if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    intro c
    have hn := hnone c
    simp [hn]
  have hsum0 : (∑ c : EdgeChoice A s, if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    simp [hall]
  exact hsum hsum0

lemma row_kernel_set_finite (A : Model F P J m) {n : ℕ} (rho theta : ℝ) (i : Fin n)
    (s : P.MemoryState (J + F.ell)) :
    Set.Finite {t | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} := by
  exact (row_valid_set_finite A i s).subset (row_kernel_support_subset A rho theta i s)

lemma row_summable (F : FixedData) (r : MemoryParameters F)
    (A : Model F P J m) (n : ℕ) (theta : ℝ) (i : Fin n)
    (s : P.MemoryState (J + F.ell)) :
    Summable (fun t => ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t) := by
  classical
  have hfin := row_kernel_set_finite A r.rho theta i s
  have hw : ∀ t : P.MemoryState (J + F.ell), P.memoryWeight r.v t ≠ 0 := by
    intro t
    unfold PrimeGroups.memoryWeight
    apply pow_ne_zero
    have hv : 0 < r.v := lt_trans zero_lt_one r.v_gt
    exact ne_of_gt hv
  have hsup : Function.support (fun t => ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t) ⊆
      {t | absoluteMemoryEdgeKernel A n r.rho theta i .all s t ≠ 0} := by
    intro t ht
    simp only [Function.support, Set.mem_setOf_eq] at ht ⊢
    intro h0
    apply ht
    rw [h0]
    simp
  have hfin2 : Function.HasFiniteSupport (fun t => ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t) :=
    hfin.subset hsup
  exact summable_of_hasFiniteSupport hfin2

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.SmallZeros
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

-- Small physical states have at least M zeros per small group.
lemma small_zeros_ge (P : PrimeGroups) {M : ℕ} (y : P.SmallResidues) (a : P.Labels M)
    (hphys : P.smallPhysical y a) (g : P.SmallGroup) :
    M ≤ ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) := by
  classical
  -- a g.val : Fin M → Prime, injective with y=0
  obtain ⟨hinj, hzero⟩ := hphys g
  -- Range of a is subset of zeros, card range = M (since injective, Fintype Fin M)
  have hsub : Finset.image (a g.val) Finset.univ ⊆ Finset.univ.filter (fun p : P.Prime g.val => y g p = 0) := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hzero i
  have hcard_range : (Finset.image (a g.val) Finset.univ).card = M := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  calc M = (Finset.image (a g.val) Finset.univ).card := hcard_range.symm
    _ ≤ ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) := Finset.card_le_card hsub

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.SmallDamp
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

lemma smallDamping_le_one {P : PrimeGroups} {F : FixedData} {J : ℕ}
    (y : P.SmallResidues) (a : P.Labels (J + F.ell))
    (hphys : P.smallPhysical y a) :
    smallDamping F J y ≤ 1 := by
  classical
  unfold smallDamping
  -- Exponent in definition is ((omega:ℝ) - (↑J+↑ell)*↑card)/2 (with separate casts, as elaborated for ℝ ops)
  -- Prove it nonneg.
  have hexp_nonneg : (0:ℝ) ≤ (((smallOmega y : ℝ) - ((J : ℝ) + (F.ell : ℝ)) * (Fintype.card P.SmallGroup : ℝ)) / 2) := by
    have hge : (((J : ℝ) + (F.ell : ℝ)) * (Fintype.card P.SmallGroup : ℝ) ≤ (smallOmega y : ℝ)) := by
      have h1 : ∀ g : P.SmallGroup, (((J : ℝ) + (F.ell : ℝ))) ≤
          ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ) := by
        intro g
        have hle : J + F.ell ≤ (Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card :=
          small_zeros_ge P y a hphys g
        have hcast : (((J + F.ell : ℕ)) : ℝ) = ((J : ℝ) + (F.ell : ℝ)) := by
          push_cast
          ring_nf
        rw [← hcast]
        exact Nat.cast_le.mpr hle
      have hsum : ∑ _g : P.SmallGroup, (((J : ℝ) + (F.ell : ℝ))) ≤ ∑ g : P.SmallGroup,
          ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro g _
        exact h1 g
      have lhs_eq : ∑ _g : P.SmallGroup, (((J : ℝ) + (F.ell : ℝ)))
          = (((J : ℝ) + (F.ell : ℝ))) * (Fintype.card P.SmallGroup : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have rhs_eq : ∑ g : P.SmallGroup,
          ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ)
          = (smallOmega y : ℝ) := by
        unfold smallOmega
        rw [Nat.cast_sum]
      rw [lhs_eq, rhs_eq] at hsum
      exact hsum
    linarith
  have hq0 : (0:ℝ) ≤ F.q := F.q_pos.le
  have hq1 : F.q ≤ 1 := F.q_lt.le
  -- Need to match exponent form in goal (which uses separate casts as in definition, same as hexp_nonneg)
  -- smallDamping unfolds to F.q ^ (((omega:ℝ) - (↑J+↑ell)*↑card)/2) (with separate casts), same as hexp_nonneg. Good!
  exact Real.rpow_le_one hq0 hq1 hexp_nonneg

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.PowRho
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

lemma pow_mul_rho_bound_aux (rho : ℝ) (hrho0 : 0 < rho) (hrho1 : rho < 1) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, (z : ℝ) ^ A * rho ^ z ≤ C := by
  classical
  have hlog : Real.log rho < 0 := by
    have h1 : Real.log rho < Real.log 1 := Real.log_lt_log hrho0 hrho1
    simpa using h1
  let δ : ℝ := -Real.log rho / 2
  have hδ : 0 < δ := by
    unfold δ
    linarith
  let e1 : ℝ := Real.exp 1
  have he1 : 1 < e1 := by
    have h := Real.add_one_le_exp 1
    norm_num at h
    linarith
  have he1pos : 0 < e1 := lt_trans zero_lt_one he1
  let C0 : ℝ := (A / (e1 * δ)) ^ A
  have hC0pos : 0 < C0 := by
    unfold C0
    apply pow_pos
    apply div_pos
    · exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hA)
    · exact mul_pos he1pos hδ
  have key : ∀ z : ℕ, (z : ℝ) ^ A ≤ C0 * Real.exp (δ * z) := by
    intro z
    have hy : (δ * z / (A : ℝ)) ≤ Real.exp (δ * z / A - 1) := by
      have h := Real.add_one_le_exp (δ * (z : ℝ) / A - 1)
      have heq : (δ * (z : ℝ) / (A : ℝ) - 1) + 1 = δ * z / (A : ℝ) := by ring_nf
      rw [heq] at h
      exact h
    have hexp : Real.exp (δ * (z : ℝ) / (A : ℝ) - 1) = Real.exp (δ * z / (A : ℝ)) / e1 := by
      rw [Real.exp_sub]
    rw [hexp] at hy
    have hApos : (0:ℝ) < (A : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hA)
    have hz_le : (z : ℝ) ≤ (A / (e1 * δ)) * Real.exp (δ * z / (A : ℝ)) := by
      have h1 : ((A : ℝ) / δ) * (δ * (z : ℝ) / (A : ℝ)) ≤ ((A : ℝ) / δ) * (Real.exp (δ * z / (A : ℝ)) / e1) := by
        apply mul_le_mul_of_nonneg_left hy
        apply div_nonneg hApos.le hδ.le
      have lhs : ((A : ℝ) / δ) * (δ * (z : ℝ) / (A : ℝ)) = (z : ℝ) := by
        field_simp
      have rhs : ((A : ℝ) / δ) * (Real.exp (δ * z / (A : ℝ)) / e1) = (A / (e1 * δ)) * Real.exp (δ * z / (A : ℝ)) := by
        field_simp
      rw [lhs, rhs] at h1
      exact h1
    have hz_nonneg : (0:ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
    have hC_nonneg : (0:ℝ) ≤ (A / (e1 * δ)) * Real.exp (δ * (z : ℝ) / (A : ℝ)) := by
      apply mul_nonneg
      · apply div_nonneg hApos.le (mul_nonneg he1pos.le hδ.le)
      · exact (Real.exp_pos _).le
    have hpow := pow_le_pow_left₀ hz_nonneg hz_le A
    have hexpA : ((A / (e1 * δ)) * Real.exp (δ * (z : ℝ) / (A : ℝ))) ^ A =
        C0 * Real.exp (δ * (z : ℝ)) := by
      unfold C0
      rw [mul_pow]
      congr 1
      have h2 := Real.exp_nat_mul (δ * (z : ℝ) / (A : ℝ)) A
      have heq : (A : ℝ) * (δ * (z : ℝ) / (A : ℝ)) = δ * (z : ℝ) := by
        field_simp
      rw [heq] at h2
      exact h2.symm
    rw [hexpA] at hpow
    exact hpow
  have rho_eq : ∀ z : ℕ, rho ^ z = Real.exp (Real.log rho * (z : ℝ)) := by
    intro z
    have h1 : rho ^ ((z : ℝ)) = Real.exp (Real.log rho * (z : ℝ)) := Real.rpow_def_of_pos hrho0 _
    have h2 : rho ^ ((z : ℝ)) = rho ^ z := Real.rpow_natCast rho z
    rw [h2] at h1
    -- h1 : rho^z (Nat pow, via rpow_natCast? Actually h2 says rpow = Nat pow, so rw h2 at h1 replaces rpow with Nat pow? Wait h1 LHS is rpow, h2 LHS is rpow, RHS Nat pow. rw h2 at h1 replaces rpow in h1 with Nat pow, giving Nat pow = exp. Good.
    exact h1
  -- Combine: z^A * rho^z ≤ C0 * exp(δz) * exp(log rho * z) = C0 * exp((δ+log rho)z) = C0 * exp(log rho/2 * z) ≤ C0
  refine ⟨C0, hC0pos, fun z => ?_⟩
  have hz := key z
  have hr := rho_eq z
  calc (z : ℝ) ^ A * rho ^ z
      = (z : ℝ) ^ A * Real.exp (Real.log rho * z) := by rw [hr]
    _ ≤ (C0 * Real.exp (δ * z)) * Real.exp (Real.log rho * z) := by
        apply mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
    _ = C0 * (Real.exp (δ * z) * Real.exp (Real.log rho * z)) := by ring_nf
    _ = C0 * Real.exp ((δ + Real.log rho) * z) := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
    _ ≤ C0 * 1 := by
        apply mul_le_mul_of_nonneg_left _ hC0pos.le
        -- exp((δ+log rho)z) ≤ 1 since (δ+log rho) = log rho/2 <0 and z≥0 => exponent ≤0
        have hexp_nonpos : (δ + Real.log rho) * (z : ℝ) ≤ 0 := by
          have hsum : δ + Real.log rho = Real.log rho / 2 := by
            unfold δ
            ring_nf
          rw [hsum]
          apply mul_nonpos_of_nonpos_of_nonneg
          · linarith
          · exact Nat.cast_nonneg _
        have hle : Real.exp ((δ + Real.log rho) * z) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr hexp_nonpos
        exact hle
    _ = C0 := by ring_nf

lemma pow_mul_rho_bound (rho : ℝ) (hrho0 : 0 < rho) (hrho1 : rho < 1) (Amax : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (_ : a ≤ Amax) (z : ℕ), (z : ℝ) ^ a * rho ^ z ≤ C := by
  classical
  -- Handle a=0 separately (1*rho^z ≤1), and a≥1 via aux with A=a (need uniform C over a≤Amax)
  -- Since Amax finite, take max over a≤Amax of individual bounds.
  -- For each a, get C_a; then take max +1 to ensure positivity and uniform.
  -- To avoid max over many, use bound with A=Amax: z^a ≤ max(1, z^Amax)? Since a≤Amax.
  -- Simpler: prove uniform bound via Amax directly: z^a ≤ 1 + z^Amax? Since for z≥1, z^a ≤ z^Amax; for z=0, 0^a ≤1? Need careful for a=0 (0^0=1).
  -- Use: z^a ≤ 1 + z^Amax for all z,a≤Amax? Check: If z=0, LHS is 0^a (0 if a>0, 1 if a=0) ≤1 ≤1+z^Amax. Good. If z≥1, z^a ≤ z^Amax (since a≤Amax and z≥1, monotonic). So z^a ≤ z^Amax ≤1+z^Amax. Good. Then z^a*rho^z ≤ (1+z^Amax)*rho^z = rho^z + z^Amax*rho^z ≤1 + C_Amax (since rho^z≤1 and second term bounded by aux). Good!
  -- Need aux bound for Amax (if Amax≥1; if Amax=0, then a=0 only, bound by 1).
  by_cases hMax : Amax = 0
  · subst hMax
    refine ⟨1, zero_lt_one, fun a ha z => ?_⟩
    have ha0 : a = 0 := Nat.le_zero.mp ha
    subst ha0
    simp
    -- 1*rho^z ≤1 since rho^z ≤1 (as 0<rho≤1? Actually rho<1, rho^z ≤1)
    have hrho_le : rho ^ z ≤ (1:ℝ) := pow_le_one₀ hrho0.le hrho1.le
    simpa using hrho_le
  · -- Amax ≥1
    have hAmax_pos : 1 ≤ Amax := Nat.one_le_iff_ne_zero.mpr hMax
    obtain ⟨Cmax, hCmax_pos, hCmax⟩ := pow_mul_rho_bound_aux rho hrho0 hrho1 Amax hAmax_pos
    refine ⟨1 + Cmax, by linarith, fun a ha z => ?_⟩
    have hz_a_le : (z : ℝ) ^ a ≤ 1 + (z : ℝ) ^ Amax := by
      by_cases hz0 : (z : ℝ) = 0
      · -- z=0: LHS is 0^a (0 or 1) ≤1 ≤1+...
        have h0a : (z : ℝ) ^ a ≤ (1:ℝ) := by
          rw [hz0]
          exact pow_le_one₀ le_rfl zero_le_one
        have hnonneg : (0:ℝ) ≤ (z : ℝ) ^ Amax := pow_nonneg (Nat.cast_nonneg _) _
          -- Actually z=0 here, but still nonneg; use generic nonneg with hz0? No, (z:ℝ)=0, so (z)^Amax ≥0 via pow_nonneg of 0? Still holds via Nat.cast_nonneg? Wait (z:ℝ)=0, but pow_nonneg needs 0≤base, which holds since base=0 (via hz0? Actually base is (z:ℝ)=0, 0≤0 true). Use le_of_eq hz0.symm? Simpler: exact pow_nonneg _ _ with base nonneg via le_of_eq? Let's just use positivity of 1+...: 1+... ≥1 ≥0^a? Actually h0a gives ≤1, and 1 ≤1+... since ...≥0? Need ...≥0 to get 1 ≤1+... . ... = (z)^Amax ≥0 (since base≥0? Base is (z:ℝ), which could be 0, still ≥0? Since (z:ℝ)≥0 always via Nat.cast_nonneg, even if =0, still ≥0. Good, so ...≥0 via pow_nonneg of Nat.cast_nonneg, independent of hz0. Good.
        have h1A : (0:ℝ) ≤ (z : ℝ) ^ Amax := pow_nonneg (Nat.cast_nonneg _) _
        linarith
      · -- z≠0, so z≥1 as Nat? Actually (z:ℝ)≠0 => z≠0 => z≥1 => (z:ℝ)≥1
        have hz_ge : (1:ℝ) ≤ (z : ℝ) := by
          have hzn : 1 ≤ z := Nat.one_le_iff_ne_zero.mpr (fun h => hz0 (by simp [h]))
          exact Nat.one_le_cast.mpr hzn
        have hpow_le : (z : ℝ) ^ a ≤ (z : ℝ) ^ Amax := pow_le_pow_right₀ hz_ge ha
        have h1A : (0:ℝ) ≤ (z : ℝ) ^ Amax := pow_nonneg (Nat.cast_nonneg _) _
        linarith
    have hrho_le_one : rho ^ z ≤ (1:ℝ) := pow_le_one₀ hrho0.le hrho1.le
    calc (z : ℝ) ^ a * rho ^ z
        ≤ (1 + (z : ℝ) ^ Amax) * rho ^ z := by
          apply mul_le_mul_of_nonneg_right hz_a_le (pow_nonneg hrho0.le _)
      _ = rho ^ z + (z : ℝ) ^ Amax * rho ^ z := by ring_nf
      _ ≤ 1 + Cmax := by
          apply add_le_add hrho_le_one (hCmax z)

lemma descFactorial_le_pow (z a : ℕ) : ((z.descFactorial a : ℕ) : ℝ) ≤ (z : ℝ) ^ a := by
  have h := Nat.descFactorial_le_pow z a
  have hcast : ((z.descFactorial a : ℕ) : ℝ) ≤ (((z ^ a : ℕ)) : ℝ) := Nat.cast_le.mpr h
  rwa [Nat.cast_pow] at hcast

end Erdos821.P3Edge

end
end

-- Source module Erdos821.Leaves.Damped
section
open scoped BigOperators
open Filter Topology

attribute [local instance] Classical.propDecidable

namespace Erdos821.GraphLemmas

theorem tendsto_pow_mul_geometric (k : ℕ) (r : ℝ) (hr : ‖r‖ < 1) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) atTop (𝓝 0) := by
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr
  have hco : Tendsto (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) Filter.cofinite (𝓝 0) :=
    hsumm.tendsto_cofinite_zero
  rwa [Nat.cofinite_eq_atTop] at hco

theorem bounded_pow_mul_geometric (k : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C, ∀ n : ℕ, ((n : ℝ) ^ k * r ^ n) ≤ C := by
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have htend := tendsto_pow_mul_geometric k r hr_norm
  have hbdd : Bornology.IsBounded (Set.range (fun n : ℕ => ((n : ℝ) ^ k * r ^ n))) :=
    Metric.isBounded_range_of_tendsto _ htend
  rw [Metric.isBounded_range_iff] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C + (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ)), ?_⟩
  intro n
  have hdist := hC n 0
  have hle : ((n : ℝ) ^ k * r ^ n) - (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ)) ≤ C := by
    calc ((n : ℝ) ^ k * r ^ n) - (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ))
        ≤ |((n : ℝ) ^ k * r ^ n) - (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ))| := le_abs_self _
      _ = dist (((n : ℝ) ^ k * r ^ n)) (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ)) := by
          rw [Real.dist_eq]
      _ ≤ C := hdist
  linarith

theorem sqrt_pow_eq (q : ℝ) (hq : 0 < q) (z : ℕ) :
    q ^ (((z : ℕ) : ℝ) / 2) = (Real.sqrt q) ^ z := by
  have hq0 : 0 ≤ q := le_of_lt hq
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
  congr 1
  ring

theorem vinv_bound (v V : ℝ) (hv : 0 < v) (hV : v ≤ V) (t tMax : ℕ) (ht : t ≤ tMax) :
    V ^ (-(t : ℤ)) ≤ max 1 ((v⁻¹) ^ tMax) := by
  have hVpos : 0 < V := lt_of_lt_of_le hv hV
  have hVt : 0 < V ^ t := pow_pos hVpos t
  have hvt : 0 < v ^ t := pow_pos hv t
  have hle : v ^ t ≤ V ^ t := pow_le_pow_left₀ (le_of_lt hv) hV t
  have hVinv : V ^ (-(t : ℤ)) = ((V ^ t)⁻¹) := by
    rw [zpow_neg, zpow_natCast]
  have hvinv : ((V ^ t)⁻¹) ≤ ((v ^ t)⁻¹) := by
    rw [inv_le_inv₀ hVt hvt]
    exact hle
  have hvinv2 : ((v ^ t)⁻¹) = (v⁻¹) ^ t := by
    rw [inv_pow]
  rw [hvinv2] at hvinv
  rw [hVinv]
  -- now goal (V^t)⁻¹ ≤ max..., with hvinv : (V^t)⁻¹ ≤ (v⁻¹)^t
  have hmax : (v⁻¹) ^ t ≤ max 1 ((v⁻¹) ^ tMax) := by
    by_cases hge : 1 ≤ v⁻¹
    · have hmono : (v⁻¹) ^ t ≤ (v⁻¹) ^ tMax :=
        pow_le_pow_right₀ hge ht
      calc (v⁻¹) ^ t ≤ (v⁻¹) ^ tMax := hmono
        _ ≤ max 1 ((v⁻¹) ^ tMax) := le_max_right _ _
    · have hlt : v⁻¹ < 1 := lt_of_not_ge hge
      have hv0 : 0 ≤ v⁻¹ := le_of_lt (inv_pos.mpr hv)
      have hle1 : (v⁻¹) ^ t ≤ 1 := pow_le_one₀ hv0 (le_of_lt hlt)
      calc (v⁻¹) ^ t ≤ 1 := hle1
        _ ≤ max 1 ((v⁻¹) ^ tMax) := le_max_left _ _
  exact le_trans hvinv hmax

theorem desc_le (z t tMax : ℕ) (ht : t ≤ tMax) :
    (z + t).descFactorial t ≤ (z + tMax) ^ tMax := by
  have h1 : (z + t).descFactorial t ≤ (z + t) ^ t :=
    Nat.descFactorial_le_pow _ _
  have h2 : (z + t) ^ t ≤ (z + tMax) ^ t := by
    apply Nat.pow_le_pow_left
    exact Nat.add_le_add_left ht z
  have h3 : (z + tMax) ^ t ≤ (z + tMax) ^ tMax := by
    by_cases hb : 1 ≤ z + tMax
    · exact Nat.pow_le_pow_right hb ht
    · have h0 : z + tMax = 0 := Nat.lt_one_iff.mp (lt_of_not_ge hb)
      have hz : z = 0 := by omega
      have htM : tMax = 0 := by omega
      subst hz; subst htM
      have ht0 : t = 0 := Nat.le_zero.mp ht
      subst ht0
      simp
  exact le_trans (le_trans h1 h2) h3

theorem bounded_shifted (tMax : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C, ∀ z : ℕ, ((((z + tMax : ℕ) : ℝ) ^ tMax) * r ^ z) ≤ C := by
  choose C hC using fun m => bounded_pow_mul_geometric m r hr0 hr1
  refine ⟨∑ m ∈ Finset.range (tMax + 1),
    ((tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ) * C m), ?_⟩
  intro z
  have hexpand : ((((z + tMax : ℕ) : ℝ) ^ tMax)) =
      ∑ m ∈ Finset.range (tMax + 1),
        ((z : ℝ) ^ m * (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ)) := by
    rw [Nat.cast_add, add_pow]
  rw [hexpand, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  have hbound := hC m z
  have hnonneg : 0 ≤ (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ) := by
    positivity
  calc ((z : ℝ) ^ m * (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ)) * r ^ z
      = ((z : ℝ) ^ m * r ^ z) * ((tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ)) := by ring
    _ ≤ C m * ((tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ)) :=
        mul_le_mul_of_nonneg_right hbound hnonneg
    _ = (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ) * C m := by ring

end Erdos821.GraphLemmas

namespace Erdos821.Blueprint.Graph

theorem damped_factorial_bound (q v : ℝ) (hq : 0 < q) (hq' : q < 1) (hv : 0 < v)
    (tMax : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (t z : ℕ) (V : ℝ), t ≤ tMax → v ≤ V →
      V ^ (-(t : ℤ)) * ((z + t).descFactorial t : ℝ) * q ^ ((z : ℝ) / 2) ≤ C := by
  -- r = sqrt q
  set r : ℝ := Real.sqrt q with hr_def
  have hr0 : 0 ≤ r := Real.sqrt_nonneg q
  have hr1 : r < 1 := by
    have hlt : Real.sqrt q < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (le_of_lt hq) hq'
    rwa [Real.sqrt_one] at hlt
  have hr_pow : ∀ z : ℕ, q ^ (((z : ℕ) : ℝ) / 2) = r ^ z :=
    fun z => Erdos821.GraphLemmas.sqrt_pow_eq q hq z
  obtain ⟨C0, hC0⟩ := Erdos821.GraphLemmas.bounded_shifted tMax r hr0 hr1
  -- C_v for V part
  set Cv : ℝ := max 1 ((v⁻¹) ^ tMax) with hCv_def
  have hCv_pos : 0 < Cv := lt_max_iff.mpr (Or.inl one_pos)
  have hCv_ge : ∀ t : ℕ, t ≤ tMax → ∀ V : ℝ, v ≤ V → V ^ (-(t : ℤ)) ≤ Cv := by
    intro t ht V hV
    have hle := Erdos821.GraphLemmas.vinv_bound v V hv hV t tMax ht
    rw [hCv_def]
    exact hle
  -- C0 may not be positive; take max with 0? Actually terms nonnegative, so C0 ≥ 0?
  -- For safety, final C = max 1 (Cv * max 0 C0)? Simpler: C = max 1 (Cv * C0) with C0 possibly negative?
  -- Since C0 bounds nonnegative terms, C0 ≥ 0? Let's ensure final C > 0 and bounds.
  -- First, show C0 ≥ 0? Since term at z=0 is nonnegative and ≤ C0, C0 ≥ term ≥ 0.
  have hC0_nonneg : 0 ≤ C0 := by
    have h0 := hC0 0
    have hterm_nonneg : 0 ≤ ((((0 + tMax : ℕ) : ℝ) ^ tMax) * r ^ (0 : ℕ)) := by
      positivity
    linarith
  refine ⟨max 1 (Cv * C0), lt_max_iff.mpr (Or.inl one_pos), ?_⟩
  intro t z V ht hV
  have hVle := hCv_ge t ht V hV
  have hdesc_nat : (z + t).descFactorial t ≤ (z + tMax) ^ tMax :=
    Erdos821.GraphLemmas.desc_le z t tMax ht
  have hdescR : (((z + t).descFactorial t : ℕ) : ℝ) ≤ ((((z + tMax : ℕ)) : ℝ) ^ tMax) := by
    exact_mod_cast hdesc_nat
  have hr_eq := hr_pow z
  have hshift := hC0 z
  -- nonnegativity
  have hVpos : 0 < V := lt_of_lt_of_le hv hV
  have hVpow_pos : 0 < V ^ (-(t : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact inv_pos.mpr (pow_pos hVpos t)
  have hdesc_nonneg : 0 ≤ (((z + t).descFactorial t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq_nonneg : 0 ≤ q ^ (((z : ℕ) : ℝ) / 2) := le_of_lt (Real.rpow_pos_of_pos hq _)
  have hr_pow_nonneg : 0 ≤ r ^ z := pow_nonneg hr0 z
  -- rewrite q^... to r^z
  rw [hr_eq]
  -- V^(-t) * desc * r^z = V^(-t) * (desc * r^z) ≤ Cv * C0 ≤ max...
  have hdesc_r : (((z + t).descFactorial t : ℕ) : ℝ) * r ^ z ≤ ((((z + tMax : ℕ)) : ℝ) ^ tMax) * r ^ z := by
    apply mul_le_mul_of_nonneg_right hdescR hr_pow_nonneg
  have hdesc_r_bound : (((z + t).descFactorial t : ℕ) : ℝ) * r ^ z ≤ C0 := le_trans hdesc_r hshift
  have hV_nonneg : 0 ≤ V ^ (-(t : ℤ)) := le_of_lt hVpow_pos
  have hprod_nonneg : 0 ≤ (((z + t).descFactorial t : ℕ) : ℝ) * r ^ z :=
    mul_nonneg hdesc_nonneg hr_pow_nonneg
  calc V ^ (-(t : ℤ)) * (((z + t).descFactorial t : ℕ) : ℝ) * r ^ z
      = V ^ (-(t : ℤ)) * ((((z + t).descFactorial t : ℕ) : ℝ) * r ^ z) := by ring
    _ ≤ Cv * C0 := mul_le_mul hVle hdesc_r_bound hprod_nonneg (le_trans (by positivity : (0:ℝ) ≤ 1) (le_max_left _ _))
    _ ≤ max 1 (Cv * C0) := le_max_right _ _

example : @Erdos821.Blueprint.Graph.damped_factorial_bound =
    @Erdos821.Blueprint.Graph.damped_factorial_bound := rfl

end Erdos821.Blueprint.Graph

end

-- Source module Erdos821.P3Edge.SmallFresh
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

/-- Small fresh-label counts against `q` damping, uniformly in the
remaining-zero count. This is the small-group analogue of
`eq:promotion-count`, with fixed `ell` in place of `a ≤ ell+m`. -/
lemma small_count_damp (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (ell : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, ell ≤ Y →
      (Y : ℝ) ^ ell * q ^ ((((Y - ell : ℕ)) : ℝ) / 2) ≤ C := by
  classical
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq0.le hq1
    simpa using h
  obtain ⟨C₀, hC₀pos, hC₀⟩ := pow_mul_rho_bound (Real.sqrt q) hsq0 hsq1 ell
  refine ⟨C₀ / (Real.sqrt q) ^ ell, div_pos hC₀pos (pow_pos hsq0 _), fun Y hY => ?_⟩
  have hsq : q ^ ((((Y - ell : ℕ)) : ℝ) / 2) = (Real.sqrt q) ^ (Y - ell) :=
    Erdos821.GraphLemmas.sqrt_pow_eq q hq0 (Y - ell)
  have hnum : (Y : ℝ) ^ ell * (Real.sqrt q) ^ Y ≤ C₀ := hC₀ ell (le_refl _) Y
  have hpow : (Real.sqrt q) ^ (Y - ell) * (Real.sqrt q) ^ ell
      = (Real.sqrt q) ^ Y := by
    have hY2 : Y - ell + ell = Y := Nat.sub_add_cancel hY
    calc (Real.sqrt q) ^ (Y - ell) * (Real.sqrt q) ^ ell
        = (Real.sqrt q) ^ ((Y - ell) + ell) := by rw [pow_add]
      _ = (Real.sqrt q) ^ Y := by rw [hY2]
  have hfin : (Y : ℝ) ^ ell * (Real.sqrt q) ^ (Y - ell) ≤ C₀ / (Real.sqrt q) ^ ell := by
    rw [le_div_iff₀ (pow_pos hsq0 _)]
    have heq : (Y : ℝ) ^ ell * (Real.sqrt q) ^ (Y - ell) * (Real.sqrt q) ^ ell
        = (Y : ℝ) ^ ell * (Real.sqrt q) ^ Y := by
      calc _ = (Y : ℝ) ^ ell * ((Real.sqrt q) ^ (Y - ell) * (Real.sqrt q) ^ ell) := by
              ring
        _ = _ := by rw [hpow]
    rw [heq]
    exact hnum
  calc (Y : ℝ) ^ ell * q ^ ((((Y - ell : ℕ)) : ℝ) / 2)
      = (Y : ℝ) ^ ell * (Real.sqrt q) ^ (Y - ell) := by rw [hsq]
    _ ≤ C₀ / (Real.sqrt q) ^ ell := hfin

end Erdos821.P3Edge

end
end

-- Source module Erdos821.Leaves.Ghost
section
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace Erdos821.GraphLemmas

theorem tail_filter (n j : ℕ) (hj : j < n) :
    ((Finset.range (n + 1)).filter (fun i => j < i))
    = insert n ((Finset.range n).filter (fun i => j < i)) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  simp [hj]

theorem tail_interval_eq (n j : ℕ) :
    ((Finset.range (n + 1)).filter (fun t => j < t ∧ t < n))
    = ((Finset.range n).filter (fun t => j < t)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem interval_stable_eq (n j i : ℕ) (hi : i < n) :
    ((Finset.range (n + 1)).filter (fun t => j < t ∧ t < i))
    = ((Finset.range n).filter (fun t => j < t ∧ t < i)) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  have hneg : ¬ (j < n ∧ n < i) := by omega
  simp [hneg]

theorem inner_empty_eq (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun i => n < i)) = ∅ := by
  ext t
  simp

end Erdos821.GraphLemmas

namespace Erdos821.Blueprint.Graph

/-- §2 prefix ghost identity, by induction (new element is maximal). -/
theorem prefix_ghost {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    (∏ i ∈ Finset.range n, (1 - f i)) =
      1 - ∑ j ∈ Finset.range n, f j * ∏ i ∈ Finset.range n with j < i, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htail : ∀ j ∈ Finset.range n,
        (∏ i ∈ Finset.range (n + 1) with j < i, (1 - f i))
        = (∏ i ∈ Finset.range n with j < i, (1 - f i)) * (1 - f n) := by
      intro j hj
      have hjlt : j < n := Finset.mem_range.mp hj
      have hfilter := Erdos821.GraphLemmas.tail_filter n j hjlt
      have hnm : n ∉ (Finset.range n).filter (fun i => j < i) :=
        Finset.notMem_mono (Finset.filter_subset _ _) Finset.notMem_range_self
      show ∏ i ∈ (Finset.range (n+1)).filter (fun i => j < i), (1 - f i) = _
      rw [hfilter, Finset.prod_insert hnm, mul_comm]
    have hempty : (∏ i ∈ Finset.range (n + 1) with n < i, (1 - f i)) = 1 := by
      rw [Erdos821.GraphLemmas.inner_empty_eq]
      exact Finset.prod_empty
    have hprod : ∏ i ∈ Finset.range (n + 1), (1 - f i)
        = (∏ i ∈ Finset.range n, (1 - f i)) * (1 - f n) :=
      Finset.prod_range_succ _ n
    have hsum : (∑ j ∈ Finset.range (n + 1), f j * ∏ i ∈ Finset.range (n + 1) with j < i, (1 - f i))
        = (∑ j ∈ Finset.range n, f j * (∏ i ∈ Finset.range n with j < i, (1 - f i))) * (1 - f n)
          + f n := by
      rw [Finset.sum_range_succ, hempty, mul_one]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [htail j hj, mul_assoc]
    rw [hprod, hsum, ih]
    ring

example : @Erdos821.Blueprint.Graph.prefix_ghost =
    @Erdos821.Blueprint.Graph.prefix_ghost := rfl

/-- §2 suffix ghost identity: exactly `Finset.prod_one_sub_ordered`. -/
theorem suffix_ghost {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    (∏ i ∈ Finset.range n, (1 - f i)) =
      1 - ∑ j ∈ Finset.range n, f j * ∏ i ∈ Finset.range n with i < j, (1 - f i) :=
  Finset.prod_one_sub_ordered _ _

example : @Erdos821.Blueprint.Graph.suffix_ghost =
    @Erdos821.Blueprint.Graph.suffix_ghost := rfl

/-- §2 orphan polynomial: earliest/latest grouping, by induction using prefix. -/
theorem orphan_polynomial {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    (∏ i ∈ Finset.range n, (1 - f i)) =
      1 - (∑ i ∈ Finset.range n, f i) +
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n with j < i,
          f j * f i * ∏ t ∈ Finset.range n with j < t ∧ t < i, (1 - f t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod : ∏ i ∈ Finset.range (n + 1), (1 - f i)
        = (∏ i ∈ Finset.range n, (1 - f i)) * (1 - f n) :=
      Finset.prod_range_succ _ n
    have hS : (∑ i ∈ Finset.range (n + 1), f i)
        = (∑ i ∈ Finset.range n, f i) + f n :=
      Finset.sum_range_succ _ n
    have hinner : ∀ j ∈ Finset.range n,
        (∑ i ∈ Finset.range (n + 1) with j < i,
          f j * f i * ∏ t ∈ Finset.range (n + 1) with j < t ∧ t < i, (1 - f t))
        = (∑ i ∈ Finset.range n with j < i,
          f j * f i * ∏ t ∈ Finset.range n with j < t ∧ t < i, (1 - f t))
          + f j * f n * ∏ t ∈ Finset.range n with j < t, (1 - f t) := by
      intro j hj
      have hjlt : j < n := Finset.mem_range.mp hj
      have hfilter : (Finset.range (n + 1)).filter (fun i => j < i)
          = insert n ((Finset.range n).filter (fun i => j < i)) :=
        Erdos821.GraphLemmas.tail_filter n j hjlt
      have hnm : n ∉ (Finset.range n).filter (fun i => j < i) :=
        Finset.notMem_mono (Finset.filter_subset _ _) Finset.notMem_range_self
      have hrew : (∑ i ∈ Finset.range (n+1) with j < i,
          f j * f i * ∏ t ∈ Finset.range (n+1) with j < t ∧ t < i, (1 - f t))
          = ∑ i ∈ insert n ((Finset.range n).filter (fun i => j < i)),
            f j * f i * ∏ t ∈ (Finset.range (n+1)).filter (fun t => j < t ∧ t < i), (1 - f t) := by
        rw [← hfilter]
      rw [hrew, Finset.sum_insert hnm, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        have hi_lt : i < n := hi.1
        rw [Erdos821.GraphLemmas.interval_stable_eq n j i hi_lt]
      · rw [Erdos821.GraphLemmas.tail_interval_eq n j]
    have hempty_inner : (∑ i ∈ Finset.range (n + 1) with n < i,
        f n * f i * ∏ t ∈ Finset.range (n + 1) with n < t ∧ t < i, (1 - f t)) = 0 := by
      have hfil : (Finset.range (n+1)).filter (fun i => n < i) = ∅ :=
        Erdos821.GraphLemmas.inner_empty_eq n
      have hconv : (∑ i ∈ Finset.range (n+1) with n < i,
        f n * f i * ∏ t ∈ Finset.range (n+1) with n < t ∧ t < i, (1 - f t))
        = ∑ i ∈ (Finset.range (n+1)).filter (fun i => n < i),
          f n * f i * ∏ t ∈ (Finset.range (n+1)).filter (fun t => n < t ∧ t < i), (1 - f t) := rfl
      rw [hconv, hfil]
      exact Finset.sum_empty
    have hD : (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1) with j < i,
          f j * f i * ∏ t ∈ Finset.range (n + 1) with j < t ∧ t < i, (1 - f t))
        = (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n with j < i,
          f j * f i * ∏ t ∈ Finset.range n with j < t ∧ t < i, (1 - f t))
          + f n * (∑ j ∈ Finset.range n, f j * ∏ t ∈ Finset.range n with j < t, (1 - f t)) := by
      rw [Finset.sum_range_succ, hempty_inner, add_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hinner j hj]
      ring
    have hpref := prefix_ghost n f
    have htailsum : (∑ j ∈ Finset.range n, f j * ∏ i ∈ Finset.range n with j < i, (1 - f i))
        = 1 - ∏ i ∈ Finset.range n, (1 - f i) := by
      rw [hpref]
      ring
    rw [hprod, hS, hD, htailsum, ih]
    ring

example : @Erdos821.Blueprint.Graph.orphan_polynomial =
    @Erdos821.Blueprint.Graph.orphan_polynomial := rfl

end Erdos821.Blueprint.Graph

end

-- Source module Erdos821.Leaves.Counting
section
open scoped BigOperators
open Filter

attribute [local instance] Classical.propDecidable

namespace Erdos821.GraphLemmas

theorem sum_powerset_neg_one {ι : Type*} [DecidableEq ι] (U : Finset ι) :
    ∑ A ∈ U.powerset, (-1 : ℤ) ^ A.card = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction with
  | empty => simp
  | insert a s has =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint (s.powerset) (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA himg
      have hAsub : A ⊆ s := Finset.mem_powerset.mp hA
      obtain ⟨B, _, hB⟩ := Finset.mem_image.mp himg
      have haA : a ∈ A := by rw [← hB]; exact Finset.mem_insert_self a B
      exact has (hAsub haA)
    rw [Finset.sum_union hdisj]
    have himg : ∑ A ∈ s.powerset.image (insert a), (-1 : ℤ) ^ A.card
        = - ∑ A ∈ s.powerset, (-1 : ℤ) ^ A.card := by
      rw [Finset.sum_image]
      · rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro A hA
        have hAsub : A ⊆ s := Finset.mem_powerset.mp hA
        have haA : a ∉ A := fun h => has (hAsub h)
        rw [Finset.card_insert_of_notMem haA, pow_succ]
        ring
      · intro A hA B hB hab
        have hAsub : A ⊆ s := Finset.mem_powerset.mp hA
        have hBsub : B ⊆ s := Finset.mem_powerset.mp hB
        have haA : a ∉ A := fun h => has (hAsub h)
        have haB : a ∉ B := fun h => has (hBsub h)
        have hcon : Finset.erase (insert a A) a = Finset.erase (insert a B) a :=
          congrArg (·.erase a) hab
        simp [Finset.erase_insert haA, Finset.erase_insert haB] at hcon
        exact hcon
    rw [himg, add_neg_cancel]
    simp

end Erdos821.GraphLemmas

namespace Erdos821.Blueprint.Analytic

/-- §3 alternating nonempty free subsets cancel: sum = -1. -/
theorem inclusion_exclusion {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (hU : U.Nonempty) :
    ∑ A ∈ U.powerset.erase ∅, (-1 : ℤ) ^ A.card = -1 := by
  have hne : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hU
  have hsum : ∑ A ∈ U.powerset, (-1 : ℤ) ^ A.card = 0 := by
    rw [Erdos821.GraphLemmas.sum_powerset_neg_one]
    simp [hne]
  have hmem : (∅ : Finset ι) ∈ U.powerset := Finset.empty_mem_powerset U
  have hadd := Finset.add_sum_erase (s := U.powerset)
    (f := fun A => (-1 : ℤ) ^ A.card) hmem
  have h0 : (-1 : ℤ) ^ (∅ : Finset ι).card = 1 := by simp
  have hadd2 : (1 : ℤ) + ∑ A ∈ U.powerset.erase ∅, (-1 : ℤ) ^ A.card
      = ∑ A ∈ U.powerset, (-1 : ℤ) ^ A.card := by
    rw [← h0]
    exact hadd
  linarith

example : @Erdos821.Blueprint.Analytic.inclusion_exclusion =
    @Erdos821.Blueprint.Analytic.inclusion_exclusion := rfl

end Erdos821.Blueprint.Analytic

namespace Erdos821.Blueprint.Graph

/-- §2 omission injection: at most one U per pending index (field argument). -/
theorem omission_congruence_unique (p : ℕ) (hp : Nat.Prime p)
    (r A : ZMod p) (hA : A ≠ 0) (U₁ U₂ : ℕ)
    (h₁ : 0 < U₁) (h₁p : U₁ < p) (h₂ : 0 < U₂) (h₂p : U₂ < p)
    (hc₁ : r * (U₁ : ZMod p) + A = 0) (hc₂ : r * (U₂ : ZMod p) + A = 0) :
    U₁ = U₂ := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have _h₁ : 0 < U₁ := h₁
  have _h₂ : 0 < U₂ := h₂
  have hr : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hc₁
    exact hA hc₁
  have e1 : r * (U₁ : ZMod p) = -A := eq_neg_of_add_eq_zero_left hc₁
  have e2 : r * (U₂ : ZMod p) = -A := eq_neg_of_add_eq_zero_left hc₂
  have hmul : r * (U₁ : ZMod p) = r * (U₂ : ZMod p) := by rw [e1, e2]
  have hcast : (U₁ : ZMod p) = (U₂ : ZMod p) := mul_left_cancel₀ hr hmul
  have hv1 : ((U₁ : ZMod p).val) = U₁ := ZMod.val_natCast_of_lt h₁p
  have hv2 : ((U₂ : ZMod p).val) = U₂ := ZMod.val_natCast_of_lt h₂p
  have hval : ((U₁ : ZMod p).val) = ((U₂ : ZMod p).val) := congrArg ZMod.val hcast
  rw [hv1, hv2] at hval
  exact hval

example : @Erdos821.Blueprint.Graph.omission_congruence_unique =
    @Erdos821.Blueprint.Graph.omission_congruence_unique := rfl

/-- §2 large-J gain needs ell > 0: log choose → ∞. -/
theorem omission_number_grows (ell : ℕ) (h : 0 < ell) :
    Tendsto (fun J : ℕ => Real.log (Nat.choose (J + ell) ell)) atTop atTop := by
  have h1ell : 1 ≤ ell := h
  have hbound : ∀ J : ℕ, J + 1 ≤ Nat.choose (J + ell) ell := by
    intro J
    have hle : J + 1 ≤ J + ell := Nat.add_le_add_left h1ell J
    have hmono : (J + 1).choose J ≤ (J + ell).choose J :=
      Nat.choose_le_choose J hle
    have hsucc : (J + 1).choose J = J + 1 := Nat.choose_succ_self_right J
    have hsymm : (J + ell).choose J = (J + ell).choose ell := Nat.choose_symm_add
    omega
  have hboundR : ∀ J : ℕ, ((J + 1 : ℕ) : ℝ) ≤ ((Nat.choose (J + ell) ell : ℕ) : ℝ) := by
    intro J
    exact Nat.cast_le.mpr (hbound J)
  have hcast : Tendsto (fun J : ℕ => ((J : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hplus1 : Tendsto (fun J : ℕ => ((J : ℕ) : ℝ) + 1) atTop atTop := by
    apply Filter.tendsto_atTop_mono (fun J => le_add_of_nonneg_right zero_le_one)
    exact hcast
  have hchoose : Tendsto (fun J : ℕ => ((Nat.choose (J + ell) ell : ℕ) : ℝ)) atTop atTop := by
    apply Filter.tendsto_atTop_mono _ hplus1
    intro J
    simpa using hboundR J
  exact Real.tendsto_log_atTop.comp hchoose

example : @Erdos821.Blueprint.Graph.omission_number_grows =
    @Erdos821.Blueprint.Graph.omission_number_grows := rfl

end Erdos821.Blueprint.Graph

end

-- Source module Erdos821.Leaves.Fourier
section
open scoped BigOperators
open MeasureTheory intervalIntegral

attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint.Graph

/-- §1 phase orthogonality on [0,1]: integral is 1 at h=0, else 0. -/
theorem return_fourier (h : ℤ) :
    (∫ θ : ℝ in (0 : ℝ)..1, phase (θ * h)) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst hh
    simp [phase]
  · simp only [hh, ite_false]
    set c : ℂ := 2 * Real.pi * (h : ℂ) * Complex.I with hc_def
    have hc_ne : c ≠ 0 := by
      rw [hc_def]
      apply mul_ne_zero
      apply mul_ne_zero
      apply mul_ne_zero
      · norm_num
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hh
      · exact Complex.I_ne_zero
    have hintegrand : (fun θ : ℝ => phase (θ * (h : ℝ)))
        = (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) := by
      funext θ
      simp only [phase, hc_def]
      congr 1
      push_cast
      ring
    have hexp1 : Complex.exp c = 1 := by
      rw [hc_def]
      have hrew : (2 : ℂ) * Real.pi * (h : ℂ) * Complex.I
          = (h : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [hrew]
      exact Complex.exp_int_mul_two_pi_mul_I h
    rw [hintegrand, integral_exp_mul_complex hc_ne]
    simp [hexp1]

example : @Erdos821.Blueprint.Graph.return_fourier =
    @Erdos821.Blueprint.Graph.return_fourier := rfl

end Erdos821.Blueprint.Graph

end

-- Source module Erdos821.Leaves
section


end

-- Source module Erdos821.P3Edge.TransferBounds
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Non-shared slots fit in `t_g = ell + changed`. -/
lemma nonshared_card_le (ν : Pattern P J F.ell m) (g : P.Group) :
    (Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g i)).card
      ≤ ν.t g := by
  classical
  have hslot_inj : Function.Injective ν.slot := by
    intro a b h
    have hval : (ν.slot a).val = (ν.slot b).val := congrArg Fin.val h
    have hval2 : a.val = b.val := hval
    exact Fin.ext hval2
  have himg_card : (((Finset.univ \ ν.changed g).map
      ⟨ν.slot, hslot_inj⟩)).card = J - (ν.changed g).card := by
    rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hsub : (((Finset.univ \ ν.changed g).map
      ⟨ν.slot, hslot_inj⟩)) ⊆
      Finset.univ.filter (fun i : Fin (J + F.ell) => ν.shared g i) := by
    intro i hi
    simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, rfl, hj⟩
  have hcard := Finset.card_le_card hsub
  rw [himg_card] at hcard
  have htot : (Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g i)).card +
      (Finset.univ.filter (fun i : Fin (J + F.ell) => ν.shared g i)).card
      = J + F.ell := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (J + F.ell)))) (fun i => ν.shared g i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    linarith
  have htb : (ν.changed g).card ≤ m := ν.bound g
  unfold Pattern.t
  omega

lemma prom_card_le (ν : Pattern P J F.ell m) (g : P.BigGroup)
    (B : Finset (Fin (J + F.ell))) (hB : ∀ i ∈ B, ¬ ν.shared g.val i) :
    B.card ≤ F.ell + m := by
  have h1 : B.card ≤ (Finset.univ.filter
    (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hB i hi
  have h2 := nonshared_card_le ν g.val
  have h3 : (ν.changed g.val).card ≤ m := ν.bound g.val
  unfold Pattern.t at h2
  omega

/-- Transfer subset pairs live in a `J`-independent powerset. -/
lemma transfer_pairs_card_le (ν : Pattern P J F.ell m) (g : P.BigGroup) :
    ((Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset ×ˢ
      (Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset).card
      ≤ 4 ^ (F.ell + m) := by
  have htg : (Finset.univ.filter
      (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).card ≤ F.ell + m := by
    have h2 := nonshared_card_le ν g.val
    have h3 : (ν.changed g.val).card ≤ m := ν.bound g.val
    unfold Pattern.t at h2
    omega
  calc ((Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset ×ˢ
        (Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset).card
      = 2 ^ (Finset.univ.filter _).card * 2 ^ (Finset.univ.filter _).card := by
        rw [Finset.card_product, Finset.card_powerset]
    _ ≤ 2 ^ (F.ell + m) * 2 ^ (F.ell + m) :=
        Nat.mul_le_mul (pow_le_pow_right₀ (by norm_num) htg)
          (pow_le_pow_right₀ (by norm_num) htg)
    _ = 4 ^ (F.ell + m) := by
        calc 2 ^ (F.ell+m) * 2 ^ (F.ell+m)
            = (2 * 2) ^ (F.ell+m) := (mul_pow (2:Nat) 2 (F.ell+m)).symm
          _ = 4 ^ (F.ell+m) := by
              have h44 : (2:Nat) * 2 = 4 := by norm_num
              rw [h44]

/-- Promotion coefficients are bounded via `vMin`, uniformly for `a ≤ ell+m`. -/
lemma Vinv_pow_le (hv : 0 < F.vMin) (V : ℝ) (hV : F.vMin ≤ V)
    (a : ℕ) (ha : a ≤ F.ell + m) :
    V ^ (-(a : ℤ)) ≤ max 1 (F.vMin⁻¹ ^ (F.ell + m)) :=
  Erdos821.GraphLemmas.vinv_bound F.vMin V hv hV a (F.ell + m) ha

/-- Column reversal factor per group, uniformly for `a,b ≤ ell+m`. -/
lemma V_pow_sub_le (hv : 0 < F.vMin) (V : ℝ) (hVlo : F.vMin ≤ V) (hVhi : V ≤ F.vMax)
    (a b : ℕ) (ha : a ≤ F.ell + m) (hb : b ≤ F.ell + m) :
    V ^ ((b : ℤ) - (a : ℤ)) ≤ max 1 (max (F.vMax ^ (F.ell + m)) ((F.vMin⁻¹) ^ (F.ell + m))) := by
  have hVpos : 0 < V := lt_of_lt_of_le hv hVlo
  by_cases h : a ≤ b
  · have he : ((b:ℤ) - (a:ℤ)) = (((b - a : ℕ)):ℤ) := by omega
    rw [he, zpow_natCast]
    by_cases hV1 : 1 ≤ V
    · have h1max : 1 ≤ F.vMax := le_trans hV1 hVhi
      calc V ^ (b - a) ≤ F.vMax ^ (b - a) :=
              pow_le_pow_left₀ hVpos.le hVhi _
        _ ≤ F.vMax ^ (F.ell + m) :=
              pow_le_pow_right₀ h1max (Nat.le_trans (Nat.sub_le b a) hb)
        _ ≤ max 1 (max (F.vMax ^ (F.ell + m)) ((F.vMin⁻¹) ^ (F.ell + m))) :=
              le_max_of_le_right (le_max_left _ _)
    · have hVlt : V < 1 := lt_of_not_ge hV1
      calc V ^ (b - a) ≤ 1 := pow_le_one₀ hVpos.le hVlt.le
        _ ≤ max 1 (max (F.vMax ^ (F.ell + m)) ((F.vMin⁻¹) ^ (F.ell + m))) :=
              le_max_left _ _
  · push Not at h
    have hba : b < a := by exact_mod_cast h
    have he : ((b:ℤ) - (a:ℤ)) = -(((a - b : ℕ)):ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast, ← inv_pow]
    have hVinv : V⁻¹ ≤ F.vMin⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le hv hVlo
    have hVinv_pos : 0 < V⁻¹ := inv_pos.mpr hVpos
    have hsub : a - b ≤ F.ell + m := Nat.le_trans (Nat.sub_le a b) ha
    by_cases h1 : 1 ≤ V⁻¹
    · have h1max : 1 ≤ F.vMin⁻¹ := le_trans h1 hVinv
      calc (V⁻¹) ^ (a - b) ≤ (F.vMin⁻¹) ^ (a - b) :=
              pow_le_pow_left₀ hVinv_pos.le hVinv _
        _ ≤ (F.vMin⁻¹) ^ (F.ell + m) := pow_le_pow_right₀ h1max hsub
        _ ≤ max 1 (max (F.vMax ^ (F.ell + m)) ((F.vMin⁻¹) ^ (F.ell + m))) :=
              le_max_of_le_right (le_max_right _ _)
    · have hlt : V⁻¹ < 1 := lt_of_not_ge h1
      calc (V⁻¹) ^ (a - b) ≤ 1 := pow_le_one₀ hVinv_pos.le hlt.le
        _ ≤ max 1 (max (F.vMax ^ (F.ell + m)) ((F.vMin⁻¹) ^ (F.ell + m))) :=
              le_max_left _ _

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.SmallFibres
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {g : P.Group}

def smallPrefixFibre (J ell : ℕ) (y : (p : P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) : Finset (Fin (J + ell) → P.Prime g) :=
  Finset.univ.filter (fun a => Function.Injective a ∧ (∀ i, y (a i) = 0) ∧
    ∀ j : Fin J, a (Fin.castAdd ell j) = d j)

theorem smallPrefixFibre_nonempty (J ell : ℕ) (y : (p : P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) (h : (smallPrefixFibre J ell y d).Nonempty) :
    Function.Injective d ∧ (∀ j, y (d j) = 0) ∧
      J + ell ≤ (Finset.univ.filter (fun p : P.Prime g => y p = 0)).card := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨hinj, hzero, hprefix⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hh := congrArg Fin.val (hinj ((hprefix i).trans (hij.trans (hprefix j).symm)))
    exact hh
  · intro j
    rw [← hprefix j]
    exact hzero _
  · have hcard : (Finset.univ.image a).card = J + ell := by
      rw [Finset.card_image_of_injective _ hinj]
      simp
    rw [← hcard]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩

theorem smallPrefixFibre_card (J ell : ℕ) (y : (p : P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) (hd : Function.Injective d) (hy : ∀ j, y (d j) = 0) :
    (smallPrefixFibre J ell y d).card ≤
      ((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card - J).descFactorial ell := by
  classical
  let Z := Finset.univ.filter (fun p : P.Prime g => y p = 0)
  let D := Finset.univ.image d
  let B := Z \ D
  have hDZ : D ⊆ Z := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy j⟩
  have hD : D.card = J := by
    rw [Finset.card_image_of_injective _ hd]
    simp
  have hB : B.card = Z.card - J := by
    rw [Finset.card_sdiff_of_subset hDZ, hD]
  let suffix : {a // a ∈ smallPrefixFibre J ell y d} → (Fin ell ↪ {p // p ∈ B}) :=
    fun a => {
      toFun := fun i => ⟨a.val (Fin.natAdd J i), by
        obtain ⟨ha, hzero, hprefix⟩ := (Finset.mem_filter.mp a.property).2
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩, ?_⟩
        intro hp
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
        have heq : Fin.castAdd ell j = Fin.natAdd J i := ha ((hprefix j).trans hj)
        have hv := congrArg Fin.val heq
        simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hv
        omega⟩
      inj' := by
        intro i j hij
        obtain ⟨ha, _, _⟩ := (Finset.mem_filter.mp a.property).2
        have hh := ha (congrArg Subtype.val hij)
        apply Fin.ext
        have hv := congrArg Fin.val hh
        simp only [Fin.coe_natAdd] at hv
        omega
    }
  have hinj : Function.Injective suffix := by
    intro a b hab
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have ha := ((Finset.mem_filter.mp a.property).2).2.2 j
      have hb := ((Finset.mem_filter.mp b.property).2).2.2 j
      exact ha.trans hb.symm
    · exact congrArg Subtype.val (congrArg (fun f : Fin ell ↪ {p // p ∈ B} => f j) hab)
  have hc := Fintype.card_le_of_injective suffix hinj
  simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, hB] using hc

/-- Per-small-group damped weight. -/
def smallGroupWeight (F : FixedData) (J : ℕ) (g : P.SmallGroup)
    (y : (p : P.Prime g.val) → ZMod p.val) : ℝ :=
  (P.V g.val) ^ (-(F.ell : ℤ)) *
    F.q ^ ((((Finset.univ.filter (fun p : P.Prime g.val => y p = 0)).card : ℝ) -
      ((J : ℝ) + (F.ell : ℝ))) / 2)

lemma smallGroupWeight_nonneg (F : FixedData) (J : ℕ) (g : P.SmallGroup)
    (hV : 0 < P.V g.val) (y : (p : P.Prime g.val) → ZMod p.val) :
    0 ≤ smallGroupWeight F J g y := by
  unfold smallGroupWeight
  exact mul_nonneg (zpow_nonneg hV.le _) (Real.rpow_nonneg F.q_pos.le _)

/-- The product of `smallGroupWeight` over all small groups equals
`smallTargetFactor F * smallDamping F J y`. -/
lemma prod_smallGroupWeight_eq (F : FixedData) (J : ℕ) (y : P.SmallResidues) :
    (∏ g : P.SmallGroup, smallGroupWeight F J g (y g)) =
      smallTargetFactor (P := P) F * smallDamping F J y := by
  unfold smallGroupWeight smallTargetFactor smallDamping smallOmega
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos F.q_pos]
  congr 2
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Nat.cast_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Unconditional bound on the small-group fiber sum for one small group `g`. -/
lemma smallPrefixFibre_sum_le (F : FixedData) (J m : ℕ) (Csmall0 : ℝ)
    (hCsmall0_pos : 0 < Csmall0)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0)
    (g : P.SmallGroup) (hVlo : F.vMin ≤ P.V g.val)
    (y : (p : P.Prime g.val) → ZMod p.val) (d : Fin J → P.Prime g.val) :
    (∑ b : Fin (J + F.ell) → P.Prime g.val,
      if b ∈ smallPrefixFibre J F.ell y d then smallGroupWeight F J g y else 0) ≤
      max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) := by
  classical
  have hsum : (∑ b : Fin (J + F.ell) → P.Prime g.val,
      if b ∈ smallPrefixFibre J F.ell y d then smallGroupWeight F J g y else 0) =
      ((smallPrefixFibre J F.ell y d).card : ℝ) * smallGroupWeight F J g y := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  rcases Finset.eq_empty_or_nonempty (smallPrefixFibre J F.ell y d) with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact le_trans zero_le_one (le_max_left _ _)
  · obtain ⟨hd, hy, hZ⟩ := smallPrefixFibre_nonempty J F.ell y d hne
    set Z := (Finset.univ.filter (fun p : P.Prime g.val => y p = 0)).card
    have hcard_R : ((smallPrefixFibre J F.ell y d).card : ℝ) ≤ ((Z - J : ℕ) : ℝ) ^ F.ell :=
      le_trans (Nat.cast_le.mpr (smallPrefixFibre_card J F.ell y d hd hy))
        (descFactorial_le_pow (Z - J) F.ell)
    have hY : F.ell ≤ Z - J := by omega
    have hexp_eq : ((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2 =
        ((((Z - J) - F.ell : ℕ) : ℝ) / 2) := by
      have h1 : (Z - J) - F.ell = Z - (J + F.ell) := Nat.sub_sub Z J F.ell
      rw [h1, Nat.cast_sub hZ, Nat.cast_add]
    have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
    have hVinv : (P.V g.val) ^ (-(F.ell : ℤ)) ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) :=
      Vinv_pow_le F.vMin_pos (P.V g.val) hVlo F.ell (Nat.le_add_right _ _)
    have hdamp : ((Z - J : ℕ) : ℝ) ^ F.ell *
        F.q ^ ((((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2)) ≤ Csmall0 := by
      rw [hexp_eq]
      exact hCsmall0 (Z - J) hY
    have hwg_nn : 0 ≤ smallGroupWeight F J g y := smallGroupWeight_nonneg F J g hVpos y
    calc ((smallPrefixFibre J F.ell y d).card : ℝ) * smallGroupWeight F J g y
        ≤ ((Z - J : ℕ) : ℝ) ^ F.ell * smallGroupWeight F J g y :=
          mul_le_mul_of_nonneg_right hcard_R hwg_nn
      _ = (P.V g.val) ^ (-(F.ell : ℤ)) *
          (((Z - J : ℕ) : ℝ) ^ F.ell *
            F.q ^ (((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2)) := by
          unfold smallGroupWeight
          ring
      _ ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0 := by
          apply mul_le_mul hVinv hdamp
          · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg F.q_pos.le _)
          · exact le_trans zero_le_one (le_max_left _ _)
      _ ≤ max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) := le_max_right _ _

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.PromoBound
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

/-- Ordered-retrieval counts against input damping, uniformly for `a ≤ Amax`.
This is `eq:promotion-count`: `(Z')_a ρ^{Z'-a}` is majorized by all maps
`Z'^a` times the same damping, and the supremum over all `Z'` is finite
independently of `J`. -/
lemma promo_allmaps_bound (rho : ℝ) (hrho0 : 0 < rho) (hrho1 : rho < 1) (Amax : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z' a : ℕ), a ≤ Amax →
      (Z' : ℝ) ^ a * rho ^ (Z' - a) ≤ C := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := pow_mul_rho_bound rho hrho0 hrho1 Amax
  refine ⟨max (C₀ / rho ^ Amax) (((Amax : ℕ) : ℝ) ^ Amax), ?_, fun Z' a ha => ?_⟩
  · exact lt_of_lt_of_le (div_pos hC₀pos (pow_pos hrho0 _)) (le_max_left _ _)
  · by_cases hZa : a ≤ Z'
    · have hZX : a + (Z' - a) = Z' := Nat.add_sub_cancel' hZa
      have h1 : (Z' : ℝ) ^ a * rho ^ Z' ≤ C₀ := hC₀ a ha Z'
      have h2 : rho ^ Amax ≤ rho ^ a :=
        pow_le_pow_of_le_one hrho0.le hrho1.le ha
      have h3 : ((Z' : ℝ) ^ a * rho ^ Z') / rho ^ a ≤ C₀ / rho ^ Amax := by
        have h4 : ((Z' : ℝ) ^ a * rho ^ Z') / rho ^ a ≤ C₀ / rho ^ a :=
          div_le_div_of_nonneg_right h1 (pow_nonneg hrho0.le _)
        have h5 : C₀ / rho ^ a ≤ C₀ / rho ^ Amax := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ hC₀pos.le
          exact (inv_le_inv₀ (pow_pos hrho0 _) (pow_pos hrho0 _)).mpr h2
        exact le_trans h4 h5
      have hN : (Z' : ℝ) ^ a * rho ^ (Z' - a)
          = ((Z' : ℝ) ^ a * rho ^ Z') / rho ^ a := by
        have hpow : rho ^ Z' = rho ^ a * rho ^ (Z' - a) := by
          conv_lhs => rw [← hZX]
          rw [pow_add]
        rw [eq_div_iff (pow_ne_zero _ (ne_of_gt hrho0)), hpow]
        ring
      rw [hN]
      exact le_trans h3 (le_max_left _ _)
    · push Not at hZa
      have hle : Z' ≤ Amax := le_trans (le_of_lt hZa) ha
      have hsub : Z' - a = 0 := Nat.sub_eq_zero_of_le (le_of_lt hZa)
      rw [hsub, pow_zero, mul_one]
      have h1 : (Z' : ℝ) ^ a ≤ ((Amax : ℕ) : ℝ) ^ a :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) _
      have h2 : ((Amax : ℕ) : ℝ) ^ a ≤ ((Amax : ℕ) : ℝ) ^ Amax := by
        by_cases hA : Amax = 0
        · subst hA
          have ha0 : a = 0 := Nat.le_zero.mp ha
          subst ha0
          simp
        · exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA) ha
      exact le_trans (le_trans h1 h2) (le_max_right _ _)

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.BigFibres
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph hiding ResiduePath ResiduePath.source ResiduePath.step edgeForward edgeDelta BirthAddress ghostChoiceWeight zeroMemoryIndices MemoryHistory.addressPerformed MemoryHistory.addressValue permuteActive ResiduePath.target deleteMemoryIndices memoryEntry zeroBirthBatch absoluteMemoryEdgeKernel EdgeChoice edgeChoiceCoefficient edgeChoiceValid edgeSymmetryFactor smallDamping smallTargetFactor storedMemory TransferMode TransferMode.all translateMemory rawEdgeValid rawEdgeWeight retrievedIndices smallOmega translateParticle translateSmallResidues
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Translated-zero indices in one big group (source memory with `+delta = 0`). -/
def transZeroSet {g : P.BigGroup} (z : P.Memory g.val) (delta : ℤ) :
    Finset (Fin z.card) :=
  Finset.univ.filter (fun i => (memoryEntry z i).2 + (delta : ZMod (memoryEntry z i).1.val) = 0)

/-- Deleting a subset `R` of indices and adding `w` leaves at least
`(transZeroSet z delta).card - R.card` zero-residue particles after translation by `delta`. -/
lemma zeroMemoryIndices_translate_delete_add_ge {g : P.BigGroup}
    (z : P.Memory g.val) (delta : ℤ) (R : Finset (Fin z.card)) (w : P.Memory g.val) :
    (transZeroSet z delta).card - R.card ≤
      (zeroMemoryIndices (translateMemory delta (deleteMemoryIndices z R + w))).card := by
  classical
  have hmap_add : translateMemory delta (deleteMemoryIndices z R + w) =
      translateMemory delta (deleteMemoryIndices z R) + translateMemory delta w := by
    unfold translateMemory
    exact Multiset.map_add _ _ _
  rw [hmap_add, zeroMemoryIndices_add_card]
  have hdel : (zeroMemoryIndices (translateMemory delta (deleteMemoryIndices z R))).card =
      ((transZeroSet z delta) \ R).card := by
    rw [zeroMemoryIndices_card]
    unfold translateMemory
    rw [deleteMemoryIndices_eq_map, Multiset.map_map, Multiset.filter_map, Multiset.card_map]
    have hfilt : (Finset.univ \ R).filter
        (fun i : Fin z.card => (translateParticle delta (memoryEntry z i)).2 = 0) =
        (transZeroSet z delta) \ R := by
      ext i
      unfold transZeroSet translateParticle
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    change ((Finset.univ \ R).filter
      (fun i : Fin z.card => (translateParticle delta (memoryEntry z i)).2 = 0)).card = _
    rw [hfilt]
  have hsdiff : (transZeroSet z delta).card - R.card ≤ ((transZeroSet z delta) \ R).card :=
    Finset.le_card_sdiff R (transZeroSet z delta)
  omega

/-- Target zero-memory damping is bounded by `rho ^ ((transZeroSet z delta).card - A_g.card)`
for any retrieval map `f_g : {idx // idx ∈ A_g} → Fin z.card`. -/
lemma target_rho_pow_le {g : P.BigGroup} (r : MemoryParameters F)
    (z : P.Memory g.val) (delta : ℤ) (A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z.card) (w : P.Memory g.val) :
    r.rho ^ (zeroMemoryIndices (translateMemory delta
      (deleteMemoryIndices z (Finset.univ.image f_g) + w))).card ≤
      r.rho ^ ((transZeroSet z delta).card - A_g.card) := by
  have hcard_img : (Finset.univ.image f_g).card ≤ A_g.card := by
    calc (Finset.univ.image f_g).card
        ≤ (Finset.univ : Finset {idx : Fin (J + F.ell) // idx ∈ A_g}).card :=
          Finset.card_image_le
      _ = A_g.card := by simp
  have hge : (transZeroSet z delta).card - A_g.card ≤
      (zeroMemoryIndices (translateMemory delta
        (deleteMemoryIndices z (Finset.univ.image f_g) + w))).card := by
    have h1 := zeroMemoryIndices_translate_delete_add_ge z delta (Finset.univ.image f_g) w
    omega
  exact pow_le_pow_of_le_one r.rho_pos.le r.rho_lt.le hge

/-- Fresh sums over arbitrary finite index. -/
lemma fresh_sum_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (w : α → ℝ) :
    ∑ a : ι → α, ∏ i, w (a i) = (∑ a, w a) ^ (Fintype.card ι) := by
  classical
  have h1 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset α))
    (fun _ : ι => fun a : α => w a)
  have lhs : (∏ _i : ι, ∑ _j : α, w _j) = (∑ a, w a) ^ (Fintype.card ι) := by
    rw [Finset.prod_const, Finset.card_univ]
  have rhs : (∑ x ∈ Fintype.piFinset (fun _ : ι => (Finset.univ : Finset α)), ∏ i, w (x i))
      = ∑ a : ι → α, ∏ i, w (a i) := by
    rw [Fintype.piFinset_univ]
  have h1' : (∏ _i : ι, ∑ _j : α, w _j)
      = (∑ x ∈ Fintype.piFinset (fun _ : ι => (Finset.univ : Finset α)), ∏ i, w (x i)) := h1
  rw [lhs, rhs] at h1'
  exact h1'.symm

/-- Summing a product over functions `b : ι → α` constrained to equal `b₀` on `{i | P i}`
and weighted by `w (b i)` on `{i | ¬ P i}` yields `(∑ a, w a) ^ card {i // ¬ P i}`. -/
lemma sum_fixed_outside_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Q : ι → Prop) [DecidablePred Q] (b₀ : ι → α) (w : α → ℝ) :
    (∑ b : ι → α, if (∀ i, Q i → b i = b₀ i) then (∏ i : ι, if Q i then 1 else w (b i)) else 0) =
      (∑ a : α, w a) ^ (Fintype.card {i : ι // ¬ Q i}) := by
  classical
  rw [← fresh_sum_eq_card {i : ι // ¬ Q i} w, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (φ : {i : ι // ¬ Q i} → α) _ =>
    fun i : ι => if h : Q i then b₀ i else φ ⟨i, h⟩)
  · intro φ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact dif_pos hi
  · intro φ₁ _ φ₂ _ h
    funext j
    have hj := congrArg (fun f : ι → α => f j.val) h
    simpa [dif_neg j.property] using hj
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨fun j => b j.val, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : Q i
    · rw [dif_pos hi, hb i hi]
    · rw [dif_neg hi]
  · intro φ _
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    apply Finset.prod_bij (fun (j : {i : ι // ¬ Q i}) _ => j.val)
    · intro j _
      simp [j.property]
    · intro j₁ _ j₂ _ h
      exact Subtype.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      simp [dif_neg j.property]

/-- Row per-entry weight ratio from Schur weights (big groups only). -/
lemma weight_ratio_le (r : MemoryParameters F)
    (a b : ℕ) (_ha : a ≤ F.ell + m) (hb : b ≤ F.ell + m) :
    (r.v ^ b / r.v ^ a) ≤ r.v ^ (F.ell + m) := by
  have hv : 1 < r.v := r.v_gt
  have hpos : 0 < r.v ^ a := pow_pos (lt_trans zero_lt_one hv) _
  calc r.v ^ b / r.v ^ a ≤ r.v ^ b := by
        rw [div_le_iff₀ hpos]
        have h1 : r.v ^ b ≤ r.v ^ b * r.v ^ a := by
          have ha1 : 1 ≤ r.v ^ a := one_le_pow₀ hv.le
          calc r.v ^ b = r.v ^ b * 1 := (mul_one _).symm
            _ ≤ r.v ^ b * r.v ^ a :=
              mul_le_mul_of_nonneg_left ha1 (pow_nonneg (le_of_lt (lt_trans zero_lt_one hv)) _)
        linarith [h1]
    _ ≤ r.v ^ (F.ell + m) := pow_le_pow_right₀ hv.le hb

/-- Per-big-group constant (≥1, J-independent) combining transfer counts,
promo sup, V powers, Schur weight, fresh mass. -/
def bigGroupConst (F : FixedData) (r : MemoryParameters F) (m : ℕ)
    (Cprom : ℝ) : ℝ :=
  max 1 ((4 : ℝ) ^ (F.ell + m) * max 1 Cprom *
    max 1 (max ((F.vMax) ^ (F.ell + m)) ((F.vMin⁻¹) ^ (F.ell + m))) *
    (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m)))

lemma bigGroupConst_ge_one (F : FixedData) (r : MemoryParameters F) (m : ℕ)
    (Cprom : ℝ) : 1 ≤ bigGroupConst F r m Cprom := le_max_left _ _

lemma bigGroupConst_pos (F : FixedData) (r : MemoryParameters F) (m : ℕ)
    (Cprom : ℝ) : 0 < bigGroupConst F r m Cprom :=
  lt_of_lt_of_le zero_lt_one (bigGroupConst_ge_one F r m Cprom)

/-- Relaxed per-big-group validity predicate for row summation. -/
def bigGroupValid (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card)
    (b_g : Fin (J + F.ell) → P.Prime g.val) : Prop :=
  (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
  (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
  (∀ j : Fin J, j ∉ ν.changed g.val → b_g (ν.slot j) = a_g (ν.slot j)) ∧
  (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
    (memoryEntry z_g (f_g idx)).1 = b_g idx.val ∧
    (memoryEntry z_g (f_g idx)).2 + (delta : ZMod (memoryEntry z_g (f_g idx)).1.val) = 0)

/-- Per-big-group weight factor in the row sum. -/
def bigGroupWeight (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card)
    (b_g : Fin (J + F.ell) → P.Prime g.val) : ℝ :=
  (∏ idx : Fin (J + F.ell),
    if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) *
  (P.V g.val) ^ (-(A_g.card : ℤ)) *
  r.rho ^ (zeroMemoryIndices (translateMemory delta
    (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
  (r.v ^ B_g.card / r.v ^ A_g.card)

lemma bigGroupWeight_nonneg (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (hV : 0 < P.V g.val) (htilted : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card)
    (b_g : Fin (J + F.ell) → P.Prime g.val) :
    0 ≤ bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g := by
  unfold bigGroupWeight
  have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
  apply mul_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · apply Finset.prod_nonneg
        intro idx _
        split_ifs
        · exact zero_le_one
        · exact htilted _
      · exact zpow_nonneg hV.le _
    · exact pow_nonneg r.rho_pos.le _
  · exact div_nonneg (pow_nonneg hvpos.le _) (pow_nonneg hvpos.le _)

/-- Sum of `freshBigFactor` over target labels `b_g` for fixed `(B_g, A_g, f_g)` is at most
`2 ^ (F.ell + m)`. -/
lemma bigGroup_label_sum_le (F : FixedData) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (htilted_nn : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card) :
    (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
      if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
        (∏ idx : Fin (J + F.ell),
          if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
      else 0) ≤
    if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
       (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
       (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta)
    then (2 : ℝ) ^ (F.ell + m) else 0 := by
  classical
  by_cases hcond : (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
      (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
      (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta)
  · rw [if_pos hcond]
    obtain ⟨hB, hA, hzero⟩ := hcond
    let Q : Fin (J + F.ell) → Prop := fun idx => ν.shared g.val idx ∨ idx ∈ A_g
    let b₀ : Fin (J + F.ell) → P.Prime g.val :=
      fun idx => if h : idx ∈ A_g then (memoryEntry z_g (f_g ⟨idx, h⟩)).1 else a_g idx
    have hle : (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
        if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
        else 0) ≤
        ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
          if (∀ idx, Q idx → b_g idx = b₀ idx) then
            (∏ idx : Fin (J + F.ell),
              if Q idx then 1 else tiltedMu F P n g.val (b_g idx))
          else 0 := by
      apply Finset.sum_le_sum
      intro b_g _
      by_cases hval : bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g
      · have hfix : ∀ idx, Q idx → b_g idx = b₀ idx := by
          intro idx hQ
          rcases hQ with hsh | hmem
          · have hnotA : idx ∉ A_g := fun hm => hA idx hm hsh
            simp only [b₀, dif_neg hnotA]
            obtain ⟨j, rfl, hj⟩ := hsh
            exact hval.2.2.1 j hj
          · simp only [b₀, dif_pos hmem]
            exact (hval.2.2.2 ⟨idx, hmem⟩).1.symm
        rw [if_pos hval, if_pos hfix]
      · rw [if_neg hval]
        split_ifs
        · apply Finset.prod_nonneg
          intro idx _
          split_ifs
          · exact zero_le_one
          · exact htilted_nn _
        · exact le_refl 0
    have heq := sum_fixed_outside_eq Q b₀ (fun p => tiltedMu F P n g.val p)
    have hcard_le : Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx} ≤ F.ell + m := by
      have hsub : Finset.univ.filter (fun idx : Fin (J + F.ell) => ¬ Q idx) ⊆
          Finset.univ.filter (fun idx : Fin (J + F.ell) => ¬ ν.shared g.val idx) := by
        intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, not_or] at hidx ⊢
        exact hidx.1
      have h1 : Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx} =
          (Finset.univ.filter (fun idx : Fin (J + F.ell) => ¬ Q idx)).card :=
        Fintype.card_subtype _
      have h2 := Finset.card_le_card hsub
      have h3 := nonshared_card_le ν g.val
      have h4 : (ν.changed g.val).card ≤ m := ν.bound g.val
      unfold Pattern.t at h3
      omega
    have hsum_nn : 0 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p :=
      Finset.sum_nonneg (fun p _ => htilted_nn p)
    calc (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
          if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
            (∏ idx : Fin (J + F.ell),
              if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
          else 0)
        ≤ (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ^
            (Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx}) := by
          rw [← heq]
          convert hle using 3
      _ ≤ (2 : ℝ) ^ (Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx}) :=
          pow_le_pow_left₀ hsum_nn htilted_sum _
      _ ≤ (2 : ℝ) ^ (F.ell + m) :=
          pow_le_pow_right₀ (by norm_num) hcard_le
  · rw [if_neg hcond]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro b_g _
    rw [if_neg]
    intro hval
    apply hcond
    refine ⟨hval.1, hval.2.1, fun idx => ?_⟩
    simp only [transZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hval.2.2.2 idx).2

/-- Sum over retrieval maps `f_g` of the target zero-damping is bounded by `max 1 Cprom`. -/
lemma bigGroup_retrieval_sum_le (r : MemoryParameters F) (m : ℕ)
    (Cprom : ℝ) (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell))) (hA : ∀ idx ∈ A_g, ¬ ν.shared g.val idx) :
    (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
      if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
        r.rho ^ (zeroMemoryIndices (translateMemory delta
          (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card
      else 0) ≤ max 1 Cprom := by
  classical
  set Z' := (transZeroSet z_g delta).card
  have hle_const : (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
      if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
        r.rho ^ (zeroMemoryIndices (translateMemory delta
          (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card
      else 0) ≤
      ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
        if f_g ∈ Fintype.piFinset (fun _ : {idx : Fin (J + F.ell) // idx ∈ A_g} =>
            transZeroSet z_g delta) then
          r.rho ^ (Z' - A_g.card)
        else 0 := by
    apply Finset.sum_le_sum
    intro f_g _
    have hmem_iff : (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
        f_g idx ∈ transZeroSet z_g delta) ↔
        f_g ∈ Fintype.piFinset (fun _ : {idx : Fin (J + F.ell) // idx ∈ A_g} =>
          transZeroSet z_g delta) := by
      rw [Fintype.mem_piFinset]
    by_cases hf : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta
    · rw [if_pos hf, if_pos (hmem_iff.mp hf)]
      exact target_rho_pow_le r z_g delta A_g f_g (storedMemory a_g B_g)
    · rw [if_neg hf, if_neg (mt hmem_iff.mpr hf)]
  have hpi_card : (Fintype.piFinset (fun _ : {idx : Fin (J + F.ell) // idx ∈ A_g} =>
      transZeroSet z_g delta)).card = Z' ^ A_g.card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hsum_const : (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
      if f_g ∈ Fintype.piFinset (fun _ : {idx : Fin (J + F.ell) // idx ∈ A_g} =>
          transZeroSet z_g delta) then
        r.rho ^ (Z' - A_g.card)
      else 0) = (Z' : ℝ) ^ A_g.card * r.rho ^ (Z' - A_g.card) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, hpi_card, nsmul_eq_mul]
    push_cast
    rfl
  have hA_card : A_g.card ≤ F.ell + m := prom_card_le ν g A_g hA
  calc (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
        if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
          r.rho ^ (zeroMemoryIndices (translateMemory delta
            (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card
        else 0)
      ≤ (Z' : ℝ) ^ A_g.card * r.rho ^ (Z' - A_g.card) := by
        rw [← hsum_const]
        exact hle_const
    _ ≤ Cprom := hCprom Z' A_g.card hA_card
    _ ≤ max 1 Cprom := le_max_right _ _

/-- Full single-big-group sum bound over `(B_g, A_g, f_g, b_g)`. -/
lemma bigGroup_sum_le (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (Cprom : ℝ) (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (hVlo : F.vMin ≤ P.V g.val)
    (htilted_nn : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val) :
    (∑ B_g : Finset (Fin (J + F.ell)),
      ∑ A_g : Finset (Fin (J + F.ell)),
        ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
          ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
            if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
              bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
            else 0) ≤
      bigGroupConst F r m Cprom := by
  classical
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
  have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
  let CV : ℝ := max 1 (max ((F.vMax) ^ (F.ell + m)) ((F.vMin⁻¹) ^ (F.ell + m)))
  have hCV_pos : 0 < CV := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Step 1: For fixed B_g, A_g, bound the inner sum over f_g and b_g.
  have hinner_BA : ∀ B_g A_g : Finset (Fin (J + F.ell)),
      (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
        ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
          if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
            bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
          else 0) ≤
      if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ A_g, ¬ ν.shared g.val idx) then
        max 1 Cprom * CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))
      else 0 := by
    intro B_g A_g
    by_cases hBA : (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ A_g, ¬ ν.shared g.val idx)
    · rw [if_pos hBA]
      obtain ⟨hB, hA⟩ := hBA
      have hB_card : B_g.card ≤ F.ell + m := prom_card_le ν g B_g hB
      have hA_card : A_g.card ≤ F.ell + m := prom_card_le ν g A_g hA
      have hV_le : (P.V g.val) ^ (-(A_g.card : ℤ)) ≤ CV := by
        calc (P.V g.val) ^ (-(A_g.card : ℤ))
            ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) :=
              Vinv_pow_le F.vMin_pos (P.V g.val) hVlo A_g.card hA_card
          _ ≤ CV := by
              apply max_le (le_max_left _ _)
              exact le_max_of_le_right (le_max_right _ _)
      have hw_le : (r.v ^ B_g.card / r.v ^ A_g.card) ≤ r.v ^ (F.ell + m) :=
        weight_ratio_le r A_g.card B_g.card hA_card hB_card
      have hf_step : ∀ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
          (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
            if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
              bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
            else 0) ≤
          (if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
            r.rho ^ (zeroMemoryIndices (translateMemory delta
              (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card
          else 0) * (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) := by
        intro f_g
        have hpull : (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
            if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
              bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
            else 0) =
            (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                (∏ idx : Fin (J + F.ell),
                  if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
              else 0) *
            ((P.V g.val) ^ (-(A_g.card : ℤ)) *
              r.rho ^ (zeroMemoryIndices (translateMemory delta
                (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
              (r.v ^ B_g.card / r.v ^ A_g.card)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b_g _
          split_ifs
          · unfold bigGroupWeight
            ring
          · ring
        rw [hpull]
        have hbl := bigGroup_label_sum_le F n ν delta g htilted_nn htilted_sum a_g z_g B_g A_g f_g
        by_cases hf : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta
        · have hcond_pos : (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
              (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
              (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) :=
            ⟨hB, hA, hf⟩
          rw [if_pos hcond_pos] at hbl
          rw [if_pos hf]
          have hrho_nn : 0 ≤ r.rho ^ (zeroMemoryIndices (translateMemory delta
              (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card :=
            pow_nonneg r.rho_pos.le _
          have hV_nn : 0 ≤ (P.V g.val) ^ (-(A_g.card : ℤ)) := zpow_nonneg hVpos.le _
          have hw_nn : 0 ≤ r.v ^ B_g.card / r.v ^ A_g.card :=
            div_nonneg (pow_nonneg hvpos.le _) (pow_nonneg hvpos.le _)
          calc (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
                if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                  (∏ idx : Fin (J + F.ell),
                    if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
                else 0) *
              ((P.V g.val) ^ (-(A_g.card : ℤ)) *
                r.rho ^ (zeroMemoryIndices (translateMemory delta
                  (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
                (r.v ^ B_g.card / r.v ^ A_g.card))
              ≤ ((2 : ℝ) ^ (F.ell + m)) *
                (CV *
                  r.rho ^ (zeroMemoryIndices (translateMemory delta
                    (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
                  (r.v ^ (F.ell + m))) := by
                apply mul_le_mul hbl
                · apply mul_le_mul
                  · exact mul_le_mul_of_nonneg_right hV_le hrho_nn
                  · exact hw_le
                  · exact hw_nn
                  · exact mul_nonneg hCV_pos.le hrho_nn
                · exact mul_nonneg (mul_nonneg hV_nn hrho_nn) hw_nn
                · positivity
            _ = r.rho ^ (zeroMemoryIndices (translateMemory delta
                  (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card *
                (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) := by ring
        · have hcond_neg : ¬ ((∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
              (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
              (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta)) :=
            fun hc => hf hc.2.2
          rw [if_neg hcond_neg] at hbl
          rw [if_neg hf, zero_mul]
          have hsum_nn : 0 ≤ ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                (∏ idx : Fin (J + F.ell),
                  if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
              else 0 := by
            apply Finset.sum_nonneg
            intro b_g _
            split_ifs
            · apply Finset.prod_nonneg
              intro idx _
              split_ifs
              · exact zero_le_one
              · exact htilted_nn _
            · exact le_refl 0
          have hsum_zero : (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                (∏ idx : Fin (J + F.ell),
                  if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
              else 0) = 0 := le_antisymm hbl hsum_nn
          rw [hsum_zero, zero_mul]
      calc (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
            ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
              else 0)
          ≤ ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
              (if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
                r.rho ^ (zeroMemoryIndices (translateMemory delta
                  (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card
              else 0) * (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) :=
            Finset.sum_le_sum (fun f_g _ => hf_step f_g)
        _ = (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
              if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
                r.rho ^ (zeroMemoryIndices (translateMemory delta
                  (deleteMemoryIndices z_g (Finset.univ.image f_g) + storedMemory a_g B_g))).card
              else 0) * (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) := by
            rw [← Finset.sum_mul]
        _ ≤ max 1 Cprom * (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) := by
            apply mul_le_mul_of_nonneg_right
              (bigGroup_retrieval_sum_le r m Cprom hCprom ν delta g a_g z_g B_g A_g hA)
            exact mul_nonneg (mul_nonneg hCV_pos.le (pow_nonneg hvpos.le _)) (by positivity)
        _ = max 1 Cprom * CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m)) := by ring
    · rw [if_neg hBA]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro f_g _
      apply Finset.sum_eq_zero
      intro b_g _
      rw [if_neg]
      intro hval
      exact hBA ⟨hval.1, hval.2.1⟩
  -- Step 2: Sum over B_g and A_g.
  let S_non := (Finset.univ.filter (fun idx : Fin (J + F.ell) => ¬ ν.shared g.val idx)).powerset
  let C_inner := max 1 Cprom * CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))
  have hC_inner_nn : 0 ≤ C_inner := by
    dsimp [C_inner]
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hCV_pos.le)
      (pow_nonneg hvpos.le _)) (by positivity)
  have hBA_sum : (∑ B_g : Finset (Fin (J + F.ell)),
      ∑ A_g : Finset (Fin (J + F.ell)),
        if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ A_g, ¬ ν.shared g.val idx) then
          C_inner
        else 0) = ((S_non ×ˢ S_non).card : ℝ) * C_inner := by
    rw [← Finset.sum_product']
    have hfilt : (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Finset (Fin (J + F.ell)) × Finset (Fin (J + F.ell)) =>
          (∀ idx ∈ p.1, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ p.2, ¬ ν.shared g.val idx)) =
        S_non ×ˢ S_non := by
      ext ⟨B_g, A_g⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        S_non, Finset.mem_powerset, Finset.subset_iff]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  have hcard_4 : ((S_non ×ˢ S_non).card : ℝ) ≤ (4 : ℝ) ^ (F.ell + m) := by
    have h := transfer_pairs_card_le ν g
    exact_mod_cast h
  calc (∑ B_g : Finset (Fin (J + F.ell)),
        ∑ A_g : Finset (Fin (J + F.ell)),
          ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
            ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
              else 0)
      ≤ ∑ B_g : Finset (Fin (J + F.ell)),
          ∑ A_g : Finset (Fin (J + F.ell)),
            if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ A_g, ¬ ν.shared g.val idx) then
              C_inner
            else 0 :=
        Finset.sum_le_sum (fun B_g _ => Finset.sum_le_sum (fun A_g _ => hinner_BA B_g A_g))
    _ = ((S_non ×ˢ S_non).card : ℝ) * C_inner := hBA_sum
    _ ≤ (4 : ℝ) ^ (F.ell + m) * C_inner :=
        mul_le_mul_of_nonneg_right hcard_4 hC_inner_nn
    _ = (4 : ℝ) ^ (F.ell + m) * max 1 Cprom * CV *
          (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m)) := by
        dsimp [C_inner]
        ring
    _ ≤ bigGroupConst F r m Cprom := le_max_right _ _

end Erdos821.P3Edge

end
end

-- Source module Erdos821.P3Edge.Polylog
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

lemma pow_groups_le_rpow (C : ℝ) (hC : 0 < C) (cardGroups : ℕ) (C0 L K : ℝ)
    (_hC0 : 0 < C0) (hL1 : 1 < L) (hK0 : 0 ≤ K) (hK : C0 * Real.log C ≤ K)
    (hcard : (cardGroups : ℝ) ≤ C0 * Real.log L) :
    C ^ cardGroups ≤ L ^ K := by
  classical
  have hLpos : 0 < L := lt_trans zero_lt_one hL1
  have hlogL_nonneg : 0 ≤ Real.log L := le_of_lt (Real.log_pos hL1)
  by_cases hC1 : 1 ≤ C
  · -- C ≥ 1, log C ≥ 0, use exp monotonic with card bound (preserves direction since log C ≥ 0)
    have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC1
    have hCpow_eq : C ^ cardGroups = Real.exp (Real.log C * (cardGroups : ℝ)) := by
      have h1 : C ^ ((cardGroups : ℝ)) = Real.exp (Real.log C * (cardGroups : ℝ)) :=
        (Real.rpow_def_of_pos hC _).symm ▸ rfl
      -- Actually rpow_def: C^(card:ℝ) (rpow) = exp(log C * card). And rpow_natCast: C^(card:ℝ) (rpow) = C^card (Nat pow). Good!
      have h2 : C ^ ((cardGroups : ℝ)) = C ^ cardGroups := Real.rpow_natCast C cardGroups
      rw [h2] at h1
      -- h1 : C^card (Nat) = exp(...)? Wait h1 after rw? Let's be careful:
      -- h1 originally: C^(card:ℝ) (rpow) = exp(...). h2: C^(card:ℝ) (rpow) = C^card (Nat). So rw h2 at h1 replaces LHS rpow with Nat pow? Actually h1 LHS is rpow, h2 LHS is rpow, RHS Nat pow. rw h2 at h1 replaces rpow in h1 with Nat pow, giving Nat pow = exp. Good!
      exact h1
    have hLpow_eq : L ^ K = Real.exp (K * Real.log L) := by
      have h1 : L ^ K = Real.exp (Real.log L * K) := Real.rpow_def_of_pos hLpos K
      rw [mul_comm] at h1
      exact h1
      -- Actually rpow_def: L^K = exp(log L * K). Need K*log L vs log L*K? Same via mul_comm. Good!
    rw [hCpow_eq, hLpow_eq]
    apply Real.exp_le_exp.mpr
    -- Need log C * card ≤ K * log L
    have h1 : Real.log C * (cardGroups : ℝ) ≤ Real.log C * (C0 * Real.log L) := by
      apply mul_le_mul_of_nonneg_left hcard hlogC_nonneg
    have h2 : Real.log C * (C0 * Real.log L) = (C0 * Real.log C) * Real.log L := by
      ring_nf
    have h3 : (C0 * Real.log C) * Real.log L ≤ K * Real.log L := by
      apply mul_le_mul_of_nonneg_right hK hlogL_nonneg
    linarith
  · -- C < 1 (with 0<C<1), bound LHS ≤1 ≤ RHS (since K≥0, L>1 ⇒ L^K ≥1)
    push Not at hC1
    have hC_le_one : C ≤ 1 := le_of_lt hC1
    have hLHS_le_one : C ^ cardGroups ≤ (1:ℝ) := pow_le_one₀ hC.le hC_le_one
    have hRHS_ge_one : (1:ℝ) ≤ L ^ K := by
      -- 1^K =1 ≤ L^K since 1≤L and 0≤K (rpow monotonic in base? Need Real.one_le_rpow?)
      have h1 : (1:ℝ) ^ K = 1 := Real.one_rpow K
      have h2 : (1:ℝ) ^ K ≤ L ^ K := Real.rpow_le_rpow zero_le_one hL1.le hK0
      rwa [h1] at h2
    linarith

end Erdos821.P3Edge

end
end
