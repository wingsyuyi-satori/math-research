module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU019
public import XU024
public import XU027
public import XU028
public import XUCommon

@[expose] public section

-- Source module Erdos821.S34.MajorPointwise
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section

theorem product_reproduction_error (a b A B : ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hA : ‖A - a‖ ≤ ε) (hB : ‖B - b‖ ≤ ε) : ‖A * B - a * b‖ ≤ 3 * ε := by
  have hnA : ‖A‖ ≤ 1 + ε := by
    have hn : ‖A‖ ≤ ‖A - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (A - a) a
    linarith
  have he : A * B - a * b = (A - a) * b + A * (B - b) := by ring
  rw [he]
  calc
    _ ≤ ‖(A - a) * b‖ + ‖A * (B - b)‖ := norm_add_le _ _
    _ = ‖A - a‖ * ‖b‖ + ‖A‖ * ‖B - b‖ := by simp only [norm_mul]
    _ ≤ ε * 1 + (1 + ε) * ε := add_le_add
      (mul_le_mul hA hb (norm_nonneg _) hε)
      (mul_le_mul hnA hB (norm_nonneg _) (by linarith))
    _ ≤ _ := by nlinarith

theorem finite_character_reproduction_error {γ : Type} [Fintype γ]
    (coeff a b A B : γ → ℂ) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : ∀ c, ‖a c‖ ≤ 1) (hb : ∀ c, ‖b c‖ ≤ 1)
    (hA : ∀ c, ‖A c - a c‖ ≤ ε) (hB : ∀ c, ‖B c - b c‖ ≤ ε) :
    ‖(∑ c, coeff c * A c * B c) - ∑ c, coeff c * a c * b c‖ ≤
      3 * ε * (∑ c, ‖coeff c‖) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, ‖coeff c * A c * B c - coeff c * a c * b c‖ := norm_sum_le _ _
    _ ≤ ∑ c, 3 * ε * ‖coeff c‖ := by
      apply Finset.sum_le_sum
      intro c _
      have he : coeff c * A c * B c - coeff c * a c * b c =
          coeff c * (A c * B c - a c * b c) := by ring
      rw [he, norm_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (product_reproduction_error _ _ _ _ ε hε hε1 (ha c) (hb c) (hA c) (hB c)) (norm_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

theorem kernel_multiplier_freeze {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (K : α → ℂ) (H : β → ℂ) (M phase : α → β → ℂ) (M₀ : ℂ)
    (E CA CB : ℝ) (hE : 0 ≤ E) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hK : (∑ x, w x * ‖K x‖) ≤ CA) (hH : (∑ y, v y * ‖H y‖) ≤ CB)
    (hphase : ∀ x y, ‖phase x y‖ ≤ 1)
    (hM : ∀ x y, K x ≠ 0 → H y ≠ 0 → ‖M x y - M₀‖ ≤ E) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * K x * H y *
        (M x y - M₀) * phase x y‖ ≤ E * CA * CB := by
  calc
    _ ≤ ∑ x, ∑ y, ‖(w x : ℂ) * (v y : ℂ) * K x * H y * (M x y - M₀) * phase x y‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    _ ≤ ∑ x, ∑ y, E * (w x * ‖K x‖) * (v y * ‖H y‖) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases hk : K x = 0
      · simp [hk, mul_nonneg hE (hw x)]
      by_cases hh : H y = 0
      · simp [hh]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw x), abs_of_nonneg (hv y)]
      have hn : 0 ≤ w x * v y * ‖K x‖ * ‖H y‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (hw x) (hv y)) (norm_nonneg _)) (norm_nonneg _)
      have ht := mul_le_mul
        (mul_le_mul_of_nonneg_left (hM x y hk hh) hn) (hphase x y)
        (norm_nonneg _) (mul_nonneg hn hE)
      convert ht using 1 <;> ring
    _ = E * (∑ x, w x * ‖K x‖) * (∑ y, v y * ‖H y‖) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hK hE) hH
      (Finset.sum_nonneg fun y _ => mul_nonneg (hv y) (norm_nonneg _)) (mul_nonneg hE hCA)

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.MajorCharacter
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem sum_triple_reorder {α β γ M : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [AddCommMonoid M] (F : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem finite_character_kernel_integral {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (w : α → ℝ) (v : β → ℝ) (K : α → ℂ) (H : β → ℂ)
    (coeff : γ → ℂ) (χ : γ → α → ℂ) (ψ : γ → β → ℂ) :
    (∑ D, ∑ E, (w D : ℂ) * (v E : ℂ) * K D * H E *
      (∑ c, coeff c * χ c D * ψ c E)) =
      ∑ c, coeff c * (∑ D, (w D : ℂ) * K D * χ c D) *
        (∑ E, (v E : ℂ) * H E * ψ c E) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_triple_reorder]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  apply Finset.sum_congr rfl
  intro D _
  ring

theorem rational_kernel_reproduction (hfourier : RationalFourierTask)
    (hind : PrimitiveInductionTask) (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q r : ℕ) (u : ℤ) (h ξ ε : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (X : Tuple G a) (Y : Tuple G b)
    (hcopA : ∀ D : Tuple G a, Nat.Coprime (product G a D) r)
    (hcopB : ∀ E : Tuple G b, Nat.Coprime (product G b E) r)
    (hrepA : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G a Q h ξ (fun D => charValue χ (product G a D)) X - charValue χ (product G a X)‖ ≤ ε)
    (hrepB : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G b Q h ξ (fun E => charValue χ (product G b E)) Y - charValue χ (product G b Y)‖ ≤ ε) :
    ‖expect G a (fun D => expect G b (fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) *
        e ((u : ℝ) * (product G a D * product G b E) / r))) -
      e ((u : ℝ) * (product G a X * product G b Y) / r)‖ ≤
        3 * ε * Real.sqrt (r.totient : ℝ) := by
  obtain ⟨coeff, hcoeff, hexp⟩ := hfourier r u hr
  let A := fun ψ : DirichletCharacter ℂ r =>
    expect G a (fun D => cellKernel G a Q h ξ (product G a D) (product G a X) * ψ (product G a D : ZMod r))
  let B := fun ψ : DirichletCharacter ℂ r =>
    expect G b (fun E => cellKernel G b Q h ξ (product G b E) (product G b Y) * ψ (product G b E : ZMod r))
  let vA := fun ψ : DirichletCharacter ℂ r => ψ (product G a X : ZMod r)
  let vB := fun ψ : DirichletCharacter ℂ r => ψ (product G b Y : ZMod r)
  have ha (ψ : DirichletCharacter ℂ r) : ‖A ψ - vA ψ‖ ≤ ε := by
    obtain ⟨χ, hχ, hψ⟩ := hind Q r hr hrQ ψ
    have he (D : Tuple G a) : charValue χ (product G a D) = ψ (product G a D : ZMod r) := hψ _ (hcopA D)
    have ht := hrepA χ hχ
    simpa only [cellApply, A, vA, he] using ht
  have hb (ψ : DirichletCharacter ℂ r) : ‖B ψ - vB ψ‖ ≤ ε := by
    obtain ⟨χ, hχ, hψ⟩ := hind Q r hr hrQ ψ
    have he (E : Tuple G b) : charValue χ (product G b E) = ψ (product G b E : ZMod r) := hψ _ (hcopB E)
    have ht := hrepB χ hχ
    simpa only [cellApply, B, vB, he] using ht
  have hphase (D : Tuple G a) (E : Tuple G b) :
      e ((u : ℝ) * (product G a D * product G b E) / r) =
        ∑ ψ, coeff ψ * ψ (product G a D : ZMod r) * ψ (product G b E : ZMod r) := by
    have ht := hexp (product G a D * product G b E) ((hcopA D).mul_left (hcopB E))
    simpa only [Nat.cast_mul, map_mul, mul_assoc] using ht
  have hraw : e ((u : ℝ) * (product G a X * product G b Y) / r) = ∑ ψ, coeff ψ * vA ψ * vB ψ := hphase X Y
  have hintegral : expect G a (fun D => expect G b (fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) *
      e ((u : ℝ) * (product G a D * product G b E) / r))) = ∑ ψ, coeff ψ * A ψ * B ψ := by
    simp only [hphase, expect, Finset.mul_sum]
    have ht := finite_character_kernel_integral (tupleWeight G a) (tupleWeight G b)
      (fun D => cellKernel G a Q h ξ (product G a D) (product G a X))
      (fun E => cellKernel G b Q h ξ (product G b E) (product G b Y))
      coeff (fun ψ D => ψ (product G a D : ZMod r)) (fun ψ E => ψ (product G b E : ZMod r))
    simpa only [A, B, expect, Finset.mul_sum, mul_assoc] using ht
  rw [hintegral, hraw]
  exact (finite_character_reproduction_error coeff vA vB A B ε hε hε1
    (fun ψ => ψ.norm_le_one _) (fun ψ => ψ.norm_le_one _) ha hb).trans
      (mul_le_mul_of_nonneg_left hcoeff (by positivity))

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.LogMultiplier
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

def unitPhase (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

theorem norm_unitPhase (t : ℝ) : ‖unitPhase t‖ = 1 := by
  simp [unitPhase, Complex.norm_exp]

theorem unitPhase_add (s t : ℝ) : unitPhase (s + t) = unitPhase s * unitPhase t := by
  simp only [unitPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem norm_unitPhase_sub (s t : ℝ) : ‖unitPhase s - unitPhase t‖ ≤ |s - t| := by
  have he : unitPhase s - unitPhase t = unitPhase t * (unitPhase (s - t) - 1) := by
    rw [mul_sub, ← unitPhase_add]
    congr 1
    · congr 1
      ring
    · ring
  rw [he, norm_mul, norm_unitPhase, one_mul]
  simpa only [unitPhase, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t))

def logMultiplier (ζ β v : ℝ) : ℂ := unitPhase (ζ * v + 2 * Real.pi * β * Real.exp v)

theorem norm_logMultiplier (ζ β v : ℝ) : ‖logMultiplier ζ β v‖ = 1 := norm_unitPhase _

theorem exp_difference_bound (u v H : ℝ) (hu : u ≤ H) (hv : v ≤ H) :
    |Real.exp v - Real.exp u| ≤ Real.exp H * |v - u| := by
  have hb : ∀ t ∈ Set.Iic H, ‖deriv Real.exp t‖ ≤ Real.exp H := by
    intro t ht
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact Real.exp_le_exp.mpr ht
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t (_ht : t ∈ Set.Iic H) => Real.differentiableAt_exp) hb
      (convex_Iic H) hu hv)

theorem logMultiplier_difference (ζ β u v H : ℝ) (hu : u ≤ H) (hv : v ≤ H) :
    ‖logMultiplier ζ β v - logMultiplier ζ β u‖ ≤
      (|ζ| + 2 * Real.pi * |β| * Real.exp H) * |v - u| := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hβ : 0 ≤ 2 * Real.pi * |β| := by positivity
  calc
    _ ≤ |(ζ * v + 2 * Real.pi * β * Real.exp v) -
          (ζ * u + 2 * Real.pi * β * Real.exp u)| := norm_unitPhase_sub _ _
    _ = |ζ * (v - u) + (2 * Real.pi * β) * (Real.exp v - Real.exp u)| := by congr 1; ring
    _ ≤ |ζ * (v - u)| + |(2 * Real.pi * β) * (Real.exp v - Real.exp u)| := abs_add_le _ _
    _ = |ζ| * |v - u| + (2 * Real.pi * |β|) * |Real.exp v - Real.exp u| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hπ]
    _ ≤ |ζ| * |v - u| + (2 * Real.pi * |β|) * (Real.exp H * |v - u|) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (exp_difference_bound u v H hu hv) hβ)
    _ = _ := by ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.RationalPhase
section
set_option autoImplicit false

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp]

theorem rational_phase_split (n θ β ζ : ℝ) (u : ℤ) (r : ℕ)
    (hn : 0 < n) (hθ : θ = (u : ℝ) / r + β) :
    mellin n ζ * e (θ * n) = logMultiplier ζ β (Real.log n) * e ((u : ℝ) * n / r) := by
  unfold Blueprint.Analytic.mellin e logMultiplier unitPhase
  rw [Real.exp_log hn, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hθ]
  push_cast
  ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.DyadicMultiplier
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

theorem dyadic_log_multiplier_error (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ U V S β ζ : ℝ) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 ≤ S) (hβ : |β| * (U * V) ≤ 2 * S)
    (X D : Tuple G a) (Y E : Tuple G b)
    (hX : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hY : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
    (hK : cellKernel G a Q h ξ (product G a D) (product G a X) ≠ 0)
    (hH : cellKernel G b Q h ξ (product G b E) (product G b Y) ≠ 0) :
    ‖logMultiplier ζ β (Real.log (product G a D * product G b E)) -
        logMultiplier ζ β (Real.log (product G a X * product G b Y))‖ ≤
      2 * h * (|ζ| + 64 * Real.pi * S) := by
  have hD := kernel_dyadic_localization G a Q h ξ U hh hh2 _ _
    (tuple_product_pos G a D) (tuple_product_pos G a X) hX.1 hX.2 hK
  have hE := kernel_dyadic_localization G b Q h ξ V hh hh2 _ _
    (tuple_product_pos G b E) (tuple_product_pos G b Y) hY.1 hY.2 hH
  have ppos (k : Fin G.size → ℕ) (z : Tuple G k) : (0 : ℝ) < product G k z := by
    exact_mod_cast tuple_product_pos G k z
  have hprodD : (product G a D : ℝ) * product G b E ≤ 16 * (U * V) := by
    have ht := mul_le_mul hD.2 hE.2 (ppos b E).le (by positivity : 0 ≤ 4 * U)
    nlinarith
  have hprodX : (product G a X : ℝ) * product G b Y ≤ 16 * (U * V) := by
    have ht := mul_le_mul hX.2 hY.2 (ppos b Y).le (by positivity : 0 ≤ 2 * U)
    nlinarith
  have htop : 0 < 16 * (U * V) := by positivity
  have hlogD : Real.log (product G a D * product G b E) ≤ Real.log (16 * (U * V)) :=
    Real.log_le_log (mul_pos (ppos a D) (ppos b E)) hprodD
  have hlogX : Real.log (product G a X * product G b Y) ≤ Real.log (16 * (U * V)) :=
    Real.log_le_log (mul_pos (ppos a X) (ppos b Y)) hprodX
  have hlogdist : |Real.log (product G a D * product G b E) -
      Real.log (product G a X * product G b Y)| ≤ 2 * h := by
    rw [Real.log_mul (ppos a D).ne' (ppos b E).ne', Real.log_mul (ppos a X).ne' (ppos b Y).ne']
    have hlA := (kernel_log_localization G a Q h ξ hh _ _ hK).le
    have hlB := (kernel_log_localization G b Q h ξ hh _ _ hH).le
    calc
      _ = |(Real.log (product G a D) - Real.log (product G a X)) +
        (Real.log (product G b E) - Real.log (product G b Y))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * h := by linarith
  have hcoeff : |ζ| + 2 * Real.pi * |β| * Real.exp (Real.log (16 * (U * V))) ≤
      |ζ| + 64 * Real.pi * S := by
    rw [Real.exp_log htop]
    have ht := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 32 * Real.pi)
    nlinarith
  have ht := logMultiplier_difference ζ β _ _ (Real.log (16 * (U * V))) hlogX hlogD
  have he := mul_le_mul hcoeff hlogdist (abs_nonneg _) (by positivity : 0 ≤ |ζ| + 64 * Real.pi * S)
  exact ht.trans (by convert he using 1 <;> ring)

theorem dyadic_multiplier_freeze (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ U V S β ζ : ℝ) (u : ℤ) (r : ℕ)
    (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 ≤ S) (hβ : |β| * (U * V) ≤ 2 * S)
    (X : Tuple G a) (Y : Tuple G b)
    (hX : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hY : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V) :
    ‖expect G a (fun D => expect G b (fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) *
      (logMultiplier ζ β (Real.log (product G a D * product G b E)) -
        logMultiplier ζ β (Real.log (product G a X * product G b Y))) *
      e ((u : ℝ) * (product G a D * product G b E) / r)))‖ ≤
      (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) := by
  have hwa := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a
  have hwb := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b
  have ht := kernel_multiplier_freeze (tupleWeight G a) (tupleWeight G b) hwa hwb
    (fun D => cellKernel G a Q h ξ (product G a D) (product G a X))
    (fun E => cellKernel G b Q h ξ (product G b E) (product G b Y))
    (fun D E => logMultiplier ζ β (Real.log (product G a D * product G b E)))
    (fun D E => e ((u : ℝ) * (product G a D * product G b E) / r))
    (logMultiplier ζ β (Real.log (product G a X * product G b Y)))
    (2 * h * (|ζ| + 64 * Real.pi * S)) ((Q : ℝ) ^ 2) ((Q : ℝ) ^ 2)
    (by positivity) (sq_nonneg _) (sq_nonneg _)
    (kernel_l1_bound G a Q h ξ hξ _) (kernel_l1_bound G b Q h ξ hξ _)
    (fun D E => (norm_e _).le)
    (fun D E hK hH => dyadic_log_multiplier_error G a b Q h ξ U V S β ζ hh hh2 hU hV hS hβ X D Y E hX hY hK hH)
  convert ht using 1
  · simp only [expect, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro E _
    ring
  · ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.MajorRetained
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

def comparisonScalar (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ : ℝ) (X : Tuple G a) (Y : Tuple G b) : ℂ :=
  expect G a (fun D => expect G b (fun E =>
    cellKernel G a Q h ξ (product G a D) (product G a X) *
    cellKernel G b Q h ξ (product G b E) (product G b Y) * tuplePhase G a b θ ζ D E))

theorem major_retained_comparison (hfourier : RationalFourierTask) (hind : PrimitiveInductionTask)
    (G : PrimeGroups) (a b : Fin G.size → ℕ) (Q r : ℕ) (u : ℤ)
    (h ξ U V S θ β ζ ε : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 ≤ S)
    (hθ : θ = (u : ℝ) / r + β) (hβ : |β| * (U * V) ≤ 2 * S)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (X : Tuple G a) (Y : Tuple G b)
    (hX : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hY : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
    (hcopA : ∀ D : Tuple G a, Nat.Coprime (product G a D) r)
    (hcopB : ∀ E : Tuple G b, Nat.Coprime (product G b E) r)
    (hrepA : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G a Q h ξ (fun D => charValue χ (product G a D)) X - charValue χ (product G a X)‖ ≤ ε)
    (hrepB : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G b Q h ξ (fun E => charValue χ (product G b E)) Y - charValue χ (product G b Y)‖ ≤ ε) :
    ‖tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y‖ ≤
      (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) + 3 * ε * Real.sqrt (r.totient : ℝ) := by
  let rational := fun D : Tuple G a => fun E : Tuple G b =>
    e ((u : ℝ) * (product G a D * product G b E) / r)
  let M := fun D : Tuple G a => fun E : Tuple G b =>
    logMultiplier ζ β (Real.log (product G a D * product G b E))
  let I := expect G a (fun D => expect G b (fun E =>
    cellKernel G a Q h ξ (product G a D) (product G a X) *
    cellKernel G b Q h ξ (product G b E) (product G b Y) * rational D E))
  have hsplit (D : Tuple G a) (E : Tuple G b) : tuplePhase G a b θ ζ D E = M D E * rational D E := by
    have hD : (0 : ℝ) < product G a D := by exact_mod_cast tuple_product_pos G a D
    have hE : (0 : ℝ) < product G b E := by exact_mod_cast tuple_product_pos G b E
    simpa only [tuplePhase, M, rational, mul_assoc] using
      rational_phase_split ((product G a D : ℝ) * product G b E) θ β ζ u r (mul_pos hD hE) hθ
  have hfreeze_eq : comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I =
      expect G a (fun D => expect G b (fun E =>
        cellKernel G a Q h ξ (product G a D) (product G a X) *
        cellKernel G b Q h ξ (product G b E) (product G b Y) *
        (M D E - M X Y) * rational D E)) := by
    simp only [comparisonScalar, I, expect, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro E _
    rw [hsplit]
    ring
  have hfreeze : ‖comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I‖ ≤
      (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) := by
    rw [hfreeze_eq]
    exact dyadic_multiplier_freeze G a b Q h ξ U V S β ζ u r hh hh2 hξ hU hV hS hβ X Y hX hY
  have hrepro : ‖I - rational X Y‖ ≤ 3 * ε * Real.sqrt (r.totient : ℝ) :=
    rational_kernel_reproduction hfourier hind G a b Q r u h ξ ε hr hrQ hε hε1 X Y hcopA hcopB hrepA hrepB
  have heq : tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y =
      M X Y * (rational X Y - I) - (comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I) := by
    rw [hsplit]
    ring
  rw [heq]
  have hnM : ‖M X Y‖ = 1 := norm_logMultiplier _ _ _
  calc
    _ ≤ ‖M X Y * (rational X Y - I)‖ + ‖comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I‖ := norm_sub_le _ _
    _ = ‖I - rational X Y‖ + ‖comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I‖ := by
      rw [norm_mul, hnM, one_mul, norm_sub_rev]
    _ ≤ _ := by linarith [hrepro, hfreeze]

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.EventPairing
section
set_option autoImplicit false
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

namespace Erdos821.S34Core
noncomputable section

theorem weighted_event_pairing {α : Type} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (event : α → Prop) (F : α → ℂ) :
    ‖∑ x, if event x then (w x : ℂ) * F x else 0‖ ≤
      Real.sqrt (∑ x, if event x then w x else 0) * weightedFrameNorm w F := by
  let v := fun x => if event x then w x else 0
  have hv (x : α) : 0 ≤ v x := by dsimp [v]; split_ifs <;> first | exact hw x | exact le_rfl
  have hc := Erdos821.S34.Proofs.norm_weighted_sum_sq v hv F
  have he : (∑ x, v x * ‖F x‖ ^ 2) ≤ ∑ x, w x * ‖F x‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    dsimp [v]
    split_ifs
    · rfl
    · simpa only [zero_mul] using mul_nonneg (hw x) (sq_nonneg ‖F x‖)
  have hm : 0 ≤ ∑ x, v x := Finset.sum_nonneg fun x _ => hv x
  have he0 : 0 ≤ ∑ x, w x * ‖F x‖ ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hsq := hc.trans (mul_le_mul_of_nonneg_left he hm)
  have hn : ‖∑ x, (v x : ℂ) * F x‖ ≤ Real.sqrt ((∑ x, v x) * (∑ x, w x * ‖F x‖ ^ 2)) := by
    have hs := Real.sq_sqrt (mul_nonneg hm he0)
    nlinarith [Real.sqrt_nonneg ((∑ x, v x) * (∑ x, w x * ‖F x‖ ^ 2))]
  rw [Real.sqrt_mul hm] at hn
  simpa only [v, apply_ite, Complex.ofReal_zero, ite_mul, zero_mul, weightedFrameNorm] using hn

theorem independent_event_pairing {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hwprob : ∑ x, w x = 1) (hvprob : ∑ y, v y = 1)
    (EA : α → Prop) (EB : β → Prop) (f : β → ℂ) (g : α → ℂ)
    (R : α → β → ℂ) (hR : ∀ x y, ‖R x y‖ ≤ 1) :
    ‖∑ x, ∑ y, if EA x ∨ EB y then
      (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y else 0‖ ≤
      Real.sqrt ((∑ x, if EA x then w x else 0) + (∑ y, if EB y then v y else 0)) *
        weightedFrameNorm w g * weightedFrameNorm v f := by
  let W := fun p : α × β => w p.1 * v p.2
  let F := fun p : α × β => star (f p.2) * g p.1 * R p.1 p.2
  have hW (p : α × β) : 0 ≤ W p := mul_nonneg (hw p.1) (hv p.2)
  have hmass : (∑ p : α × β, if EA p.1 ∨ EB p.2 then W p else 0) ≤
      (∑ x, if EA x then w x else 0) + (∑ y, if EB y then v y else 0) := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ x, ∑ y, ((if EA x then w x else 0) * v y + w x * (if EB y then v y else 0)) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        dsimp [W]
        by_cases ha : EA x <;> by_cases hb : EB y <;>
          simp [ha, hb, mul_nonneg (hw x) (hv y)]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hwprob, hvprob]
        ring
  have henergy : (∑ p : α × β, W p * ‖F p‖ ^ 2) ≤
      (∑ x, w x * ‖g x‖ ^ 2) * (∑ y, v y * ‖f y‖ ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    change w x * v y * ‖star (f y) * g x * R x y‖ ^ 2 ≤
      w x * ‖g x‖ ^ 2 * (v y * ‖f y‖ ^ 2)
    rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow]
    have hs : ‖R x y‖ ^ 2 ≤ 1 := by nlinarith [hR x y, norm_nonneg (R x y)]
    have hm := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (mul_nonneg (hw x) (hv y)) (mul_nonneg (sq_nonneg ‖f y‖) (sq_nonneg ‖g x‖)))
    convert hm using 1 <;> ring
  have ht := weighted_event_pairing W hW (fun p => EA p.1 ∨ EB p.2) F
  have hmask : (∑ p : α × β, @ite ℝ (EA p.1 ∨ EB p.2)
      (Classical.propDecidable _) (W p) 0) =
      ∑ p : α × β, if EA p.1 ∨ EB p.2 then W p else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : EA p.1 ∨ EB p.2 <;> simp [hp]
  rw [hmask] at ht
  have hnorm : weightedFrameNorm W F ≤ weightedFrameNorm w g * weightedFrameNorm v f := by
    unfold weightedFrameNorm
    calc
      _ ≤ Real.sqrt ((∑ x, w x * ‖g x‖ ^ 2) * (∑ y, v y * ‖f y‖ ^ 2)) := Real.sqrt_le_sqrt henergy
      _ = _ := Real.sqrt_mul (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)) _
  have hb := ht.trans (mul_le_mul (Real.sqrt_le_sqrt hmass) hnorm
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simp only [Fintype.sum_prod_type, W, F, Complex.ofReal_mul] at hb
  convert hb using 1 <;>
    simp only [mul_assoc]

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.FiniteComparison
section
set_option autoImplicit false
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

namespace Erdos821.S34Core
noncomputable section

theorem finite_comparison_of_pointwise {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hwprob : ∑ x, w x = 1) (hvprob : ∑ y, v y = 1)
    (EA : α → Prop) (EB : β → Prop) (raw comparison : α → β → ℂ)
    (E : ℝ) (hE : 0 ≤ E) (hraw : ∀ x y, ‖raw x y‖ ≤ 1)
    (hzero : ∀ x y, EA x ∨ EB y → comparison x y = 0)
    (hpoint : ∀ x y, ¬ EA x → ¬ EB y → ‖raw x y - comparison x y‖ ≤ E)
    (f : β → ℂ) (g : α → ℂ) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x *
        (raw x y - comparison x y)‖ ≤
      (Real.sqrt ((∑ x, if EA x then w x else 0) + (∑ y, if EB y then v y else 0)) + E) *
        weightedFrameNorm w g * weightedFrameNorm v f := by
  let R := fun x y => if EA x ∨ EB y then 0 else raw x y - comparison x y
  have hR (x : α) (y : β) : ‖R x y‖ ≤ E := by
    dsimp [R]
    split_ifs with he
    · simpa only [norm_zero] using hE
    · exact hpoint x y (fun hx => he (Or.inl hx)) (fun hy => he (Or.inr hy))
  have hbad := independent_event_pairing w v hw hv hwprob hvprob EA EB f g raw hraw
  have hgood := independent_pairing_bound w v hw hv hwprob hvprob f g R E hE hR
  change ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ ≤
    E * weightedFrameNorm w g * weightedFrameNorm v f at hgood
  have heq : (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * (raw x y - comparison x y)) =
      (∑ x, ∑ y, if EA x ∨ EB y then
        (w x : ℂ) * (v y : ℂ) * star (f y) * g x * raw x y else 0) +
      (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : EA x ∨ EB y
    · simp [R, he, hzero x y he]
    · simp [R, he]
  rw [heq]
  have hn := (norm_add_le _ _).trans (add_le_add hbad hgood)
  convert hn using 1 <;> ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.DiscardedCells
section
set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos821.S34Core

theorem discarded_cell_mass {α κ : Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (ξ : ℝ) (hξ : 0 ≤ ξ) :
    (∑ x, if frameCellMass w cell (cell x) < ξ then w x else 0) ≤
      ((Finset.univ.image cell).card : ℝ) * ξ := by
  rw [Erdos821.S34.Proofs.sum_filter_partition Finset.univ cell]
  calc
    _ ≤ ∑ _ ∈ Finset.univ.image cell, ξ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : frameCellMass w cell j < ξ
      · calc
          _ = ∑ x ∈ Finset.univ.filter (fun x => cell x = j), w x := by
            apply Finset.sum_congr rfl
            intro x hx
            have heq := (Finset.mem_filter.mp hx).2
            simp [heq, hj]
          _ = frameCellMass w cell j := by rw [Finset.sum_filter]; rfl
          _ ≤ ξ := hj.le
      · have hz : (∑ x ∈ Finset.univ.filter (fun x => cell x = j),
            if frameCellMass w cell (cell x) < ξ then w x else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have heq := (Finset.mem_filter.mp hx).2
          simp [heq, hj]
        rw [hz]
        exact hξ
    _ = _ := by simp

theorem comparison_parameter_choices (A d κ C₄ : ℝ) :
    ∃ B q s h ξ D : ℝ,
      A + 2 * (d + 1) + 10 < B ∧
      2 * (B + κ + 10) + d + 1 < q ∧
      2 * (B + κ + 10) + d + 1 < s ∧
      4 * q + max s C₄ + B + 10 < h ∧
      2 * B + d + 1 + h + 10 < ξ ∧
      B + ξ + (5 / 2 : ℝ) * q + 10 < D := by
  let B := A + 2 * (d + 1) + 11
  let q := 2 * (B + κ + 10) + d + 2
  let s := q
  let h := 4 * q + max s C₄ + B + 11
  let ξ := 2 * B + d + 1 + h + 11
  let D := B + ξ + (5 / 2 : ℝ) * q + 11
  exact ⟨B, q, s, h, ξ, D, by dsimp [B]; linarith,
    by dsimp [q]; linarith, by dsimp [s, q]; linarith,
    by dsimp [h]; linarith, by dsimp [ξ]; linarith, by dsimp [D]; linarith⟩

end Erdos821.S34Core

end

-- Source module Erdos821.S34.MajorDyadic
section
set_option autoImplicit false
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

def occupiedProductCells (G : PrimeGroups) (k : Fin G.size → ℕ) (h : ℝ) : ℕ :=
  (Finset.univ.image (fun z : Tuple G k => cell h (product G k z))).card

theorem discarded_tuple_mass_bound (G : PrimeGroups) (k : Fin G.size → ℕ)
    (h ξ : ℝ) (hξ : 0 ≤ ξ) :
    (∑ z, if cellMass G k h (cell h (product G k z)) < ξ then tupleWeight G k z else 0) ≤
      (occupiedProductCells G k h : ℝ) * ξ := by
  exact discarded_cell_mass (tupleWeight G k) (fun z => cell h (product G k z)) ξ hξ

theorem comparisonScalar_zero_discarded (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ : ℝ) (X : Tuple G a) (Y : Tuple G b)
    (hdisc : cellMass G a h (cell h (product G a X)) < ξ ∨
      cellMass G b h (cell h (product G b Y)) < ξ) :
    comparisonScalar G a b Q h ξ θ ζ X Y = 0 := by
  rcases hdisc with ha | hb
  · have hnot := not_le_of_gt ha
    simp [comparisonScalar, cellKernel, expect, hnot]
  · have hnot := not_le_of_gt hb
    simp [comparisonScalar, cellKernel, expect, hnot]

theorem comparison_error_scalar_pairing (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ) :
    comparisonError G a b Q h ξ θ ζ f g =
      ∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * star (f Y) * g X *
        (tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y) := by
  simp only [comparisonError, comparisonScalar, tuplePhase, expect, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring

theorem dyadic_major_comparison (hfourier : RationalFourierTask) (hind : PrimitiveInductionTask)
    (G : PrimeGroups) (a b : Fin G.size → ℕ) (Q r : ℕ) (u : ℤ)
    (h ξ U V S θ β ζ δ : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hS : 0 ≤ S)
    (hθ : θ = (u : ℝ) / r + β) (hβ : |β| * (U * V) ≤ 2 * S)
    (hδ : 0 ≤ δ) (hε1 : (Q : ℝ) ^ 2 * δ / ξ ≤ 1)
    (hMass : ∀ g, 0 < mass G g)
    (hPrimeA : ∀ g, 0 < a g → ∀ p ∈ G.primes g, Q < p)
    (hPrimeB : ∀ g, 0 < b g → ∀ p ∈ G.primes g, Q < p)
    (hGramA : ∀ j χ ψ, χ ∈ primitiveCharacters Q → ψ ∈ primitiveCharacters Q → χ ≠ ψ →
      ‖expect G a (fun z => if cell h (product G a z) = j then
        star (charValue χ (product G a z)) * charValue ψ (product G a z) else 0)‖ ≤ δ)
    (hGramB : ∀ j χ ψ, χ ∈ primitiveCharacters Q → ψ ∈ primitiveCharacters Q → χ ≠ ψ →
      ‖expect G b (fun z => if cell h (product G b z) = j then
        star (charValue χ (product G b z)) * charValue ψ (product G b z) else 0)‖ ≤ δ)
    (f : Tuple G b → ℂ) (g : Tuple G a → ℂ)
    (hg : ∀ X, g X ≠ 0 → U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hf : ∀ Y, f Y ≠ 0 → V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      (Real.sqrt (((occupiedProductCells G a h : ℝ) + occupiedProductCells G b h) * ξ) +
        (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) +
        3 * ((Q : ℝ) ^ 2 * δ / ξ) * Real.sqrt (Q : ℝ)) * tupleNorm G b f * tupleNorm G a g := by
  let EA := fun X : Tuple G a => cellMass G a h (cell h (product G a X)) < ξ
  let EB := fun Y : Tuple G b => cellMass G b h (cell h (product G b Y)) < ξ
  let valid := fun X : Tuple G a => fun Y : Tuple G b =>
    (U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U) ∧
    (V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
  let raw := fun X Y => if valid X Y then tuplePhase G a b θ ζ X Y else 0
  let comp := fun X Y => if valid X Y then comparisonScalar G a b Q h ξ θ ζ X Y else 0
  let ε := (Q : ℝ) ^ 2 * δ / ξ
  let E := (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) + 3 * ε * Real.sqrt (Q : ℝ)
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg (sq_nonneg _) hδ) hξ.le
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have cop (k : Fin G.size → ℕ) (hp : ∀ g, 0 < k g → ∀ p ∈ G.primes g, Q < p)
      (s : ℕ) (hs : 1 ≤ s) (hsQ : s ≤ Q) (z : Tuple G k) : Nat.Coprime (product G k z) s := by
    apply tuple_product_coprime G k s (by omega) _ z
    intro g hg p hpg
    exact lt_of_le_of_lt hsQ (hp g hg p hpg)
  have repA (X : Tuple G a) (hX : ¬ EA X) (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q) :
      ‖cellApply G a Q h ξ (fun D => charValue χ (product G a D)) X - charValue χ (product G a X)‖ ≤ ε := by
    apply cell_character_reproduction G a Q h ξ δ hξ hδ χ hχ
    · intro D
      have hl := χ.1.isLt
      exact cop a hPrimeA (χ.1.val + 1) (by omega) (by omega) D
    · intro j _ ψ hψ hne
      exact hGramA j ψ χ hψ hχ hne
    · exact le_of_not_gt hX
  have repB (Y : Tuple G b) (hY : ¬ EB Y) (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q) :
      ‖cellApply G b Q h ξ (fun D => charValue χ (product G b D)) Y - charValue χ (product G b Y)‖ ≤ ε := by
    apply cell_character_reproduction G b Q h ξ δ hξ hδ χ hχ
    · intro D
      have hl := χ.1.isLt
      exact cop b hPrimeB (χ.1.val + 1) (by omega) (by omega) D
    · intro j _ ψ hψ hne
      exact hGramB j ψ χ hψ hχ hne
    · exact le_of_not_gt hY
  have hraw (X : Tuple G a) (Y : Tuple G b) : ‖raw X Y‖ ≤ 1 := by
    dsimp [raw]
    split_ifs
    · simp only [tuplePhase, norm_mul, Erdos821.P5Core.norm_mellin, norm_e, one_mul, le_refl]
    · simp
  have hzero (X : Tuple G a) (Y : Tuple G b) (hd : EA X ∨ EB Y) : comp X Y = 0 := by
    dsimp [comp]
    split_ifs
    · exact comparisonScalar_zero_discarded G a b Q h ξ θ ζ X Y hd
    · rfl
  have hpoint (X : Tuple G a) (Y : Tuple G b) (hX : ¬ EA X) (hY : ¬ EB Y) : ‖raw X Y - comp X Y‖ ≤ E := by
    by_cases hv : valid X Y
    · simp only [raw, comp, if_pos hv]
      have ht := major_retained_comparison hfourier hind G a b Q r u h ξ U V S θ β ζ ε hr hrQ
        hh hh2 hξ (by linarith) (by linarith) hS hθ hβ hε hε1 X Y hv.1 hv.2
        (cop a hPrimeA r hr hrQ) (cop b hPrimeB r hr hrQ) (repA X hX) (repB Y hY)
      apply ht.trans
      have htot : (r.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Nat.totient_le r).trans hrQ
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htot) (by positivity))
    · simp only [raw, comp, if_neg hv, sub_self, norm_zero]
      exact hE
  have hprobA : (∑ X, tupleWeight G a X) = 1 := tuple_law_sum (coreGroups G) a hMass
  have hprobB : (∑ Y, tupleWeight G b Y) = 1 := tuple_law_sum (coreGroups G) b hMass
  have hwA := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a
  have hwB := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b
  have ht := finite_comparison_of_pointwise (tupleWeight G a) (tupleWeight G b) hwA hwB hprobA hprobB
    EA EB raw comp E hE hraw hzero hpoint f g
  have heq : comparisonError G a b Q h ξ θ ζ f g =
      ∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * star (f Y) * g X * (raw X Y - comp X Y) := by
    rw [comparison_error_scalar_pairing]
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    by_cases hx : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U
    · by_cases hy : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V
      · simp [raw, comp, valid, hx, hy]
      · have hz : f Y = 0 := by by_contra hn; exact hy (hf Y hn)
        simp [hz]
    · have hz : g X = 0 := by by_contra hn; exact hx (hg X hn)
      simp [hz]
  rw [← heq] at ht
  change ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
    (Real.sqrt ((∑ X, if EA X then tupleWeight G a X else 0) + (∑ Y, if EB Y then tupleWeight G b Y else 0)) + E) *
      tupleNorm G a g * tupleNorm G b f at ht
  have hmass := add_le_add (discarded_tuple_mass_bound G a h ξ hξ.le) (discarded_tuple_mass_bound G b h ξ hξ.le)
  have hmass' : ((∑ X, if EA X then tupleWeight G a X else 0) + (∑ Y, if EB Y then tupleWeight G b Y else 0)) ≤
      ((occupiedProductCells G a h : ℝ) + occupiedProductCells G b h) * ξ := by
    convert hmass using 1 <;> ring
  have hn := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add (Real.sqrt_le_sqrt hmass') (le_refl E)) (tuple_norm_nonneg G a g))
    (tuple_norm_nonneg G b f))
  convert hn using 1 <;> dsimp [E, ε] <;> ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.DyadicPartition
section
set_option autoImplicit false
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic

def occupiedDyads (G : PrimeGroups) (k : Fin G.size → ℕ) : Finset ℤ :=
  Finset.univ.image (fun z : Tuple G k => dyadIndex (product G k z))

def dyadRestriction (G : PrimeGroups) (k : Fin G.size → ℕ) (j : ℤ)
    (f : Tuple G k → ℂ) (z : Tuple G k) : ℂ :=
  if dyadIndex (product G k z) = j then f z else 0

theorem dyadRestriction_norm_le (G : PrimeGroups) (k : Fin G.size → ℕ)
    (j : ℤ) (f : Tuple G k → ℂ) :
    tupleNorm G k (dyadRestriction G k j f) ≤ tupleNorm G k f := by
  unfold tupleNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro z _
  unfold dyadRestriction
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    exact mul_nonneg (Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k z) (sq_nonneg _)

theorem dyadRestriction_support (G : PrimeGroups) (k : Fin G.size → ℕ)
    (j : ℤ) (f : Tuple G k → ℂ) (z : Tuple G k) (hne : dyadRestriction G k j f z ≠ 0) :
    dyadScale j ≤ (product G k z : ℝ) ∧ (product G k z : ℝ) ≤ 2 * dyadScale j := by
  have heq : dyadIndex (product G k z) = j := by
    by_contra hn
    simp [dyadRestriction, hn] at hne
  have hs := product_in_dyad _ (tuple_product_pos G k z)
  rw [heq] at hs
  exact ⟨hs.1, hs.2.le⟩

theorem sum_quad_finset_reorder {α β γ δ M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ) (F : α → β → γ → δ → M) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, F a b c d) =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, F a b c d := by
  calc
    _ = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ v, F a b c d :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, F a b c d := Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, F a b c d :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem scalar_pairing_partition {α β κ η : Type} [Fintype α] [Fintype β]
    [DecidableEq κ] [DecidableEq η] (w : α → ℝ) (v : β → ℝ)
    (c : α → κ) (d : β → η) (f : β → ℂ) (g : α → ℂ) (R : α → β → ℂ) :
    (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y) =
      ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d,
        ∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (if d y = k then f y else 0) *
          (if c x = j then g x else 0) * R x y := by
  symm
  calc
    _ = ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d, ∑ x, ∑ y,
        if c x = j ∧ d y = k then (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hc : c x = j <;> by_cases hd : d y = k <;> simp [hc, hd]
    _ = ∑ x, ∑ y, ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d,
        if c x = j ∧ d y = k then (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y else 0 :=
      sum_quad_finset_reorder _ _ _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hc := Finset.mem_image_of_mem c (Finset.mem_univ x)
      have hd := Finset.mem_image_of_mem d (Finset.mem_univ y)
      simp [ite_and, hc, hd]

theorem comparison_dyadic_partition (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ) :
    comparisonError G a b Q h ξ θ ζ f g =
      ∑ j ∈ occupiedDyads G a, ∑ k ∈ occupiedDyads G b,
        comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g) := by
  simp only [comparison_error_scalar_pairing, occupiedDyads, dyadRestriction]
  exact scalar_pairing_partition (tupleWeight G a) (tupleWeight G b)
    (fun X => dyadIndex (product G a X)) (fun Y => dyadIndex (product G b Y)) f g
    (fun X Y => tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y)

theorem comparison_bound_from_dyads (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ E : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ)
    (hE : 0 ≤ E)
    (hdyad : ∀ j ∈ occupiedDyads G a, ∀ k ∈ occupiedDyads G b,
      ‖comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g)‖ ≤
        E * tupleNorm G b (dyadRestriction G b k f) * tupleNorm G a (dyadRestriction G a j g)) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      ((occupiedDyads G a).card : ℝ) * (occupiedDyads G b).card * E * tupleNorm G b f * tupleNorm G a g := by
  rw [comparison_dyadic_partition]
  calc
    _ ≤ ∑ j ∈ occupiedDyads G a, ∑ k ∈ occupiedDyads G b,
        ‖comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j ∈ occupiedDyads G a, ∑ _k ∈ occupiedDyads G b, E * tupleNorm G b f * tupleNorm G a g := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      apply (hdyad j hj k hk).trans
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (dyadRestriction_norm_le G b k f) hE)
        (dyadRestriction_norm_le G a j g) (tuple_norm_nonneg G a (dyadRestriction G a j g))
        (mul_nonneg hE (tuple_norm_nonneg G b f))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end
end Erdos821.S34Core

end

-- Source module Erdos821.S34.DirichletApproximation
section
set_option autoImplicit false

namespace Erdos821.S34Core

theorem scaled_dirichlet_approximation (α Z S : ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (hZS : 1 ≤ Z / S) :
    ∃ (u : ℤ) (r : ℕ) (β : ℝ),
      1 ≤ r ∧ Nat.Coprime u.natAbs r ∧ (r : ℝ) ≤ Z / S ∧
      α = (u : ℝ) / r + β ∧ |β| ≤ (r : ℝ) ^ (-2 : ℤ) ∧ |β| * Z ≤ 2 * S / r := by
  let N := ⌊Z / S⌋₊
  have hN : 0 < N := by
    have hn : 1 ≤ N := Nat.le_floor (by simpa using hZS)
    omega
  obtain ⟨q, hq, hqr⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  have hr : 0 < (q.den : ℝ) := by exact_mod_cast Rat.pos q
  have hNle : (q.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqr
  have hNfloor : (N : ℝ) ≤ Z / S := Nat.floor_le (by positivity)
  have hNnext : Z / S < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcast : (q : ℝ) = (q.num : ℝ) / q.den := by exact Rat.cast_def q
  refine ⟨q.num, q.den, α - q, by exact_mod_cast Rat.pos q,
    q.reduced, hNle.trans hNfloor, ?_, ?_, ?_⟩
  · rw [← hcast]
    ring
  · calc
      _ ≤ 1 / (((N : ℝ) + 1) * q.den) := hq
      _ ≤ 1 / (q.den : ℝ) ^ 2 := by
        apply one_div_le_one_div_of_le (sq_pos_of_pos hr)
        nlinarith
      _ = _ := by simp [zpow_neg, zpow_natCast, one_div]
  · have hmul : Z ≤ ((N : ℝ) + 1) * S := ((div_lt_iff₀ hS).mp hNnext).le
    have hden : 0 < ((N : ℝ) + 1) * q.den := by positivity
    calc
      _ ≤ (1 / (((N : ℝ) + 1) * q.den)) * Z := mul_le_mul_of_nonneg_right hq hZ.le
      _ = Z / (((N : ℝ) + 1) * q.den) := by ring
      _ ≤ S / q.den := by
        apply (div_le_iff₀ hden).mpr
        field_simp
        nlinarith
      _ ≤ 2 * S / q.den := by
        apply div_le_div_of_nonneg_right _ hr.le
        linarith

end Erdos821.S34Core

end

-- Source module Erdos821.S34.ComparisonKernel
section
set_option autoImplicit false
open scoped BigOperators Classical
open Filter

namespace Erdos821.Blueprint.Analytic
noncomputable section
open Erdos821.S34Core

theorem comparison_kernel_proof : Erdos821.Blueprint.Analytic.comparison_kernel_statement := by
  intro P m A C₄ hA hC₄
  have hd : 0 < P.d := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  let κ := atomExponent P m
  let B := A + 2 * (P.d + 1) + 20
  let q := comparisonPowerQ B κ P.d
  let hExp := comparisonPowerH B q C₄
  let ξExp := comparisonPowerXi B P.d hExp
  let DExp := comparisonPowerD B q ξExp
  have hκ : 0 ≤ κ := atomExponent_nonneg P m
  have hB : 0 < B := by dsimp [B]; linarith
  have hq1 : 1 ≤ q := by dsimp [q, comparisonPowerQ]; linarith
  have hq : 0 < q := by linarith
  have hhExp : 0 < hExp := by dsimp [hExp, comparisonPowerH]; linarith
  have hξExp : 0 < ξExp := by dsimp [ξExp, comparisonPowerXi]; linarith
  have hDExp : 0 < DExp := by dsimp [DExp, comparisonPowerD]; linarith
  obtain ⟨K, hK, hCharacter⟩ := characterCellTask_proof Blueprint.classical_inputs.harmonic P m q DExp hq hDExp
  let threshold := 3 + 60 * integerBilinearConstant + 3 * K + 2 * (1 + 64 * Real.pi)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  refine ⟨q, hExp, ξExp, hq, hhExp, hξExp, ?_⟩
  filter_upwards [product_atom_bound_proof P m,
    cell_operator_norm_eventual P m q ξExp hq hξExp, hCharacter,
    eventually_product_cell_count P m hExp hhExp,
    eventually_product_dyad_count P m, eventually_product_dyad_scale P m q,
    eventually_dyad_denominator_log P m, eventually_big_prime_power P q,
    eventually_cell_width hExp hhExp, hL.eventually_ge_atTop threshold]
    with x hAtom hFrame hGram hCells hDyads hScales hLog hPrimes hWidth hx
  have hL3 : 3 ≤ L x := by dsimp [threshold] at hx; linarith [integerBilinearConstant_pos, Real.pi_pos]
  have hL1 : 1 ≤ L x := by linarith
  have hLp : 0 < L x := by linarith
  have hIntK : 60 * integerBilinearConstant ≤ L x := by dsimp [threshold] at hx; linarith [Real.pi_pos]
  have hCharK : 3 * K ≤ L x := by dsimp [threshold] at hx; linarith [integerBilinearConstant_pos, Real.pi_pos]
  have hπ : 2 * (1 + 64 * Real.pi) ≤ L x := by dsimp [threshold] at hx; linarith [integerBilinearConstant_pos]
  intro G hG a b ha hb θ ζ f g hζ
  let Q := ⌊L x ^ q⌋₊
  let h := L x ^ (-hExp)
  let ξ := L x ^ (-ξExp)
  let S := L x ^ q
  let δ := K * L x ^ (-DExp)
  have hQ : (Q : ℝ) ≤ L x ^ q := Nat.floor_le (Real.rpow_nonneg hLp.le _)
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hLp _
  have hδ : 0 ≤ δ := mul_nonneg hK.le (Real.rpow_nonneg hLp.le _)
  have hS : 0 < S := Real.rpow_pos_of_pos hLp _
  have hS1 : 1 ≤ S := Real.one_le_rpow hL1 hq.le
  have hρa (n : ℕ) (hn : 0 < n) : rho G a n ≤ L x ^ κ / n := hAtom G hG a ha n hn
  have hρb (n : ℕ) (hn : 0 < n) : rho G b n ≤ L x ^ κ / n := hAtom G hG b hb n hn
  have hMass (j : Fin G.size) : 0 < mass G j := P.positive.2.2.1.trans_le (hG.2.2.1 j).1
  have primeCap (k : Fin G.size → ℕ) (hk : bigSlots G k m) (j : Fin G.size)
      (hj : 0 < k j) (p : ℕ) (hp : p ∈ G.primes j) : Q < p := by
    have hs : j ∉ G.small := by intro hs; have hz := (hk.2 j).2 hs; omega
    have hjB : j ∈ G.big := by simp [PrimeGroups.big, hs]
    exact_mod_cast hQ.trans_lt (hPrimes G hG j hjB p hp)
  have Gram (k : Fin G.size → ℕ) (hk : bigSlots G k m) (j : ℤ) (χ ψ : CharacterIndex Q)
      (hχ : χ ∈ primitiveCharacters Q) (hψ : ψ ∈ primitiveCharacters Q) (hne : χ ≠ ψ) :
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤ δ :=
    hGram G hG k hk Q h j χ ψ hQ hWidth.1 hχ hψ hne
  have hCA : (occupiedProductCells G a h : ℝ) ≤ L x ^ (P.d + 1 + hExp) := hCells G hG a ha
  have hCB : (occupiedProductCells G b h : ℝ) ≤ L x ^ (P.d + 1 + hExp) := hCells G hG b hb
  have hmajorPower := major_power_precision (L x) K B q P.d C₄ hExp ξExp DExp ζ
    (occupiedProductCells G a h) (occupiedProductCells G b h) Q
    hL3 hK hCharK hπ hB.le hq.le hd.le hC₄ rfl rfl rfl hQ hζ hCA hCB
  have hE : 0 ≤ L x ^ (-B) := Real.rpow_nonneg hLp.le _
  have hdyadic : ∀ j ∈ occupiedDyads G a, ∀ k ∈ occupiedDyads G b,
      ‖comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g)‖ ≤
        L x ^ (-B) * tupleNorm G b (dyadRestriction G b k f) * tupleNorm G a (dyadRestriction G a j g) := by
    intro j hj k hk
    obtain ⟨X, _, hX⟩ := Finset.mem_image.mp hj
    obtain ⟨Y, _, hY⟩ := Finset.mem_image.mp hk
    let U := dyadScale j
    let V := dyadScale k
    have hU : L x ^ q ≤ U := by simpa only [hX, U] using hScales G hG a ha X
    have hV : L x ^ q ≤ V := by simpa only [hY, V] using hScales G hG b hb Y
    have hU1 : 1 ≤ U := hS1.trans hU
    have hV1 : 1 ≤ V := hS1.trans hV
    have hUp : 0 < U := hS.trans_le hU
    have hVp : 0 < V := hS.trans_le hV
    have hUV : 0 < U * V := mul_pos hUp hVp
    have hZS : 1 ≤ U * V / S := by
      apply (le_div_iff₀ hS).mpr
      have hm := mul_le_mul hU hV hS.le hUp.le
      nlinarith
    obtain ⟨u, r, β, hr, hcop, hrS, hθ, hβ, hβZ⟩ := scaled_dirichlet_approximation θ (U * V) S hUV hS hZS
    have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    have hrp : 0 < (r : ℝ) := by linarith
    have hf := dyadRestriction_support G b k f
    have hg := dyadRestriction_support G a j g
    by_cases hrQ : r ≤ Q
    · have hβZ' : |β| * (U * V) ≤ 2 * S := by
        apply hβZ.trans
        exact (div_le_iff₀ hrp).mpr (by nlinarith)
      have hm := dyadic_major_comparison rationalFourierTask_proof primitiveInductionTask_proof
        G a b Q r u h ξ U V S θ β ζ δ hr hrQ hWidth.1 hWidth.2 hξ
        hU1 hV1 hS.le hθ hβZ' hδ hmajorPower.1 hMass
        (primeCap a ha) (primeCap b hb) (Gram a ha) (Gram b hb)
        (dyadRestriction G b k f) (dyadRestriction G a j g) hg hf
      exact hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmajorPower.2 (tuple_norm_nonneg G b (dyadRestriction G b k f)))
        (tuple_norm_nonneg G a (dyadRestriction G a j g)))
    · have hrQ' : (Q : ℝ) < r := by exact_mod_cast (Nat.lt_of_not_ge hrQ)
      have hrUV : (r : ℝ) ≤ U * V := hrS.trans (div_le_self hUV.le hS1)
      have hlog : Real.log (2 * r) ≤ L x ^ (P.d + 1) := by
        have ht := hLog G hG a b ha hb X Y r hrR
        apply ht
        simpa only [hX, hY, U, V] using hrUV
      have hm := dyadic_comparison_bilinear G a b Q h ξ U V (L x ^ κ) θ β ζ u r
        (dyadRestriction G b k f) (dyadRestriction G a j g)
        hU1 hV1 (Real.rpow_nonneg hLp.le _) hr hcop hθ hβ hWidth.1 hWidth.2 hg hf hρa hρb
        (fun F => (hFrame G hG a ha Q h hQ hWidth.1 F).2)
        (fun F => (hFrame G hG b hb Q h hQ hWidth.1 F).2)
      have hcost := minor_power_precision (L x) integerBilinearConstant B κ P.d U V r
        (by linarith) integerBilinearConstant_pos hIntK hB.le hκ hd.le hU hV hrR hrQ' hrS hlog
      have hcost' : 20 * integerBilinearConstant * L x ^ κ * Real.sqrt (bilinearDecay U V r) ≤ L x ^ (-B) :=
        hcost.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
      exact hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcost' (tuple_norm_nonneg G b (dyadRestriction G b k f)))
        (tuple_norm_nonneg G a (dyadRestriction G a j g)))
  have hbound := comparison_bound_from_dyads G a b Q h ξ θ ζ (L x ^ (-B)) f g hE hdyadic
  have hNA : ((occupiedDyads G a).card : ℝ) ≤ L x ^ (P.d + 1) := hDyads G hG a ha
  have hNB : ((occupiedDyads G b).card : ℝ) ≤ L x ^ (P.d + 1) := hDyads G hG b hb
  have hcard := mul_le_mul hNA hNB (Nat.cast_nonneg _) (Real.rpow_nonneg hLp.le _)
  have hcost : ((occupiedDyads G a).card : ℝ) * (occupiedDyads G b).card * L x ^ (-B) ≤ L x ^ (-A) := by
    calc
      _ ≤ (L x ^ (P.d + 1) * L x ^ (P.d + 1)) * L x ^ (-B) := mul_le_mul_of_nonneg_right hcard hE
      _ = L x ^ (2 * (P.d + 1) - B) := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B]; linarith)
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (tuple_norm_nonneg G b f)) (tuple_norm_nonneg G a g))

example : Erdos821.Blueprint.Analytic.comparison_kernel_statement := @comparison_kernel_proof

end
end Erdos821.Blueprint.Analytic

end

-- Source module Erdos821.S34.ProbeTasks
section
set_option autoImplicit false

namespace Erdos821.S34Core

/-- Pure symmetric-probe construction after the analytic comparison is given.
Choose m from the Hoeffding suppression, then comparison accuracy paying 3^P,
then kernel parameters and C1, finally J0. Build the raw-plus-all-nonempty
probe-subset family. Coordinate averages give the orthogonal Efron–Stein
decomposition; symmetry counts the retained fraction per group. Alternate
subset signs cancel every pair with both missing sets nonempty. Bound the
two full-block exceptions before taking individual subset norms.
Proved factorial bounds are in the lead's S34/Hoeffding.lean; use those
proofs or reproduce them, never the owned blueprint placeholders. -/
def SymmetricProbeTask : Prop :=
  Blueprint.ComparisonEstimate → Blueprint.Graph.IdealConstruction

end Erdos821.S34Core

end

-- Source module Erdos821.S34.IdealAssembly
section
set_option autoImplicit false

namespace Erdos821.S34Core

theorem comparisonEstimate_proof : Blueprint.ComparisonEstimate :=
  @Blueprint.Analytic.comparison_kernel_proof

theorem ideal_inputs_of_probe (hprobe : SymmetricProbeTask) : Blueprint.IdealInputs :=
  ⟨comparisonEstimate_proof, hprobe comparisonEstimate_proof⟩

end Erdos821.S34Core

end

-- Source module Erdos821.P4Probe.Family
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

lemma selectedProduct_aux_ext (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (u v : P.BigAux J)
    (huv : ∀ g i, i ∈ ν.changed g.val → u g i = v g i) :
    selectedProduct ν block side u = selectedProduct ν block side v := by
  unfold selectedProduct
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  split_ifs with h
  · rw [huv g i h.2]
  · rfl

def ProbeChoice (P : PrimeGroups) (m : ℕ) (block : P.BigGroup → Bool) :=
  {c : P.BigGroup → Finset (Fin m) //
    ∀ side : Bool, ∃ g : P.BigGroup, block g = side ∧ (c g).Nonempty}

instance (P : PrimeGroups) (m : ℕ) (block : P.BigGroup → Bool) :
    Fintype (ProbeChoice P m block) :=
  inferInstanceAs (Fintype {c : P.BigGroup → Finset (Fin m) //
    ∀ side : Bool, ∃ g : P.BigGroup, block g = side ∧ (c g).Nonempty})

instance (P : PrimeGroups) (m : ℕ) (block : P.BigGroup → Bool) :
    DecidableEq (ProbeChoice P m block) := Classical.decEq _

def liftChoice (hj : m ≤ J) (c : P.BigGroup → Finset (Fin m))
    (g : P.Group) : Finset (Fin J) :=
  if hg : P.big g = true then (c ⟨g, hg⟩).image (Fin.castLE hj) else ∅

@[simp] lemma liftChoice_big (hj : m ≤ J) (c : P.BigGroup → Finset (Fin m))
    (g : P.BigGroup) :
    liftChoice hj c g.val = (c g).image (Fin.castLE hj) := by
  simp [liftChoice, g.property]

lemma liftChoice_small (hj : m ≤ J) (c : P.BigGroup → Finset (Fin m))
    (g : P.Group) (hg : P.big g = false) : liftChoice hj c g = ∅ := by
  simp [liftChoice, hg]

lemma liftChoice_bound (hj : m ≤ J) (c : P.BigGroup → Finset (Fin m))
    (g : P.Group) : (liftChoice hj c g).card ≤ m := by
  unfold liftChoice
  split_ifs
  · exact Finset.card_image_le.trans (by simpa using Finset.card_le_univ (c ⟨g, by assumption⟩))
  · simp

lemma liftChoice_probe (hj : m ≤ J) (c : P.BigGroup → Finset (Fin m))
    (g : P.Group) (i : Fin J) (hi : i ∈ liftChoice hj c g) : i.val < m := by
  unfold liftChoice at hi
  split_ifs at hi with hg
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.isLt
  · simp at hi

def rawPattern (P : PrimeGroups) (J ell m : ℕ) : Pattern P J ell m where
  changed := fun _ => ∅
  small := by intros; rfl
  bound := by intros; simp
  coefficient := fun _ _ _ => 1
  coefficient_aux_ext := by intros; rfl

def choiceBase (hj : m ≤ J) (c : P.BigGroup → Finset (Fin m)) :
    Pattern P J ell m where
  changed := liftChoice hj c
  small := liftChoice_small hj c
  bound := liftChoice_bound hj c
  coefficient := fun _ _ _ => 0
  coefficient_aux_ext := by intros; rfl

def signedPattern (hj : m ≤ J) (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ : ℝ) (c : ProbeChoice P m block) : Pattern P J ell m :=
  let ν : Pattern P J ell m := choiceBase hj c.val
  { ν with
    coefficient := fun a b u =>
      -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
      selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
        (selectedEndpoint ν block false b) *
      selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
        (selectedEndpoint ν block true a)
    coefficient_aux_ext := by
      intro a b u v huv
      rw [selectedProduct_aux_ext ν block false u v huv,
        selectedProduct_aux_ext ν block true u v huv] }

def probeFamily (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) : Family F P J m where
  count := Fintype.card (Option (ProbeChoice P m block))
  pattern := fun v =>
    match (Fintype.equivFin (Option (ProbeChoice P m block))).symm v with
    | none => rawPattern P J F.ell m
    | some c => signedPattern hj block Q h ξ c

theorem probeFamily_residual (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) :
    (probeFamily F P J m hj block Q h ξ).Residual Q h ξ := by
  let e := Fintype.equivFin (Option (ProbeChoice P m block))
  refine ⟨e none, block, ?_, ?_, ?_⟩
  · intro g
    simp [probeFamily, e, rawPattern]
  · intro a b u
    simp [probeFamily, e, rawPattern]
  · intro v hv
    have hn : e.symm v ≠ none := by
      intro he
      apply hv
      apply e.symm.injective
      simpa using he
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hn
    have hp : (probeFamily F P J m hj block Q h ξ).pattern v =
        signedPattern hj block Q h ξ c := by
      change (match e.symm v with
        | none => rawPattern P J F.ell m
        | some c => signedPattern hj block Q h ξ c) = _
      rw [hc]
    rw [hp]
    refine ⟨?_, ?_, ?_⟩
    · intro g i hi
      exact liftChoice_probe hj c.val g i hi
    · intro side
      obtain ⟨g, hg, hc⟩ := c.property side
      refine ⟨g, hg, ?_⟩
      simpa [signedPattern, choiceBase] using hc.image (Fin.castLE hj)
    · intro a b u
      rfl

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.ProjectionTasks
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.P4Probe

noncomputable section

abbrev ProbeSample {s : ℕ} (α : Fin s → Type) (M : ℕ) :=
  ∀ g, Fin M → α g

def sampleWeight {s M : ℕ} {α : Fin s → Type}
    (w : ∀ g, α g → ℝ) (x : ProbeSample α M) : ℝ :=
  ∏ g, ∏ i, w g (x g i)

def sampleSqNorm {s M : ℕ} {α : Fin s → Type} [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (f : ProbeSample α M → ℂ) : ℝ :=
  ∑ x, sampleWeight w x * ‖f x‖ ^ 2

def replaceCoords {s M : ℕ} {α : Fin s → Type}
    (I : Finset (Fin s × Fin M)) (x y : ProbeSample α M) : ProbeSample α M :=
  fun g i => if (g, i) ∈ I then y g i else x g i

def averageCoords {s M : ℕ} {α : Fin s → Type} [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (I : Finset (Fin s × Fin M))
    (f : ProbeSample α M → ℂ) (x : ProbeSample α M) : ℂ :=
  ∑ y, (sampleWeight w y : ℂ) * f (replaceCoords I x y)

/-- Projection onto components involving every coordinate in I, after
averaging the disjoint tail. This is ∏(1-E_i) E_tail, expressed finitely. -/
def fullProbeComponent {s M : ℕ} {α : Fin s → Type} [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (tail I : Finset (Fin s × Fin M))
    (f : ProbeSample α M → ℂ) (x : ProbeSample α M) : ℂ :=
  ∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card * averageCoords w (tail ∪ U) f x

/-- Pure finite weighted symmetry estimate used at eq:ideal-full-component.
All labels in a row have the same probability law. The source vector may
couple every row; resolve joint cardinality tuples rather than assuming it
is a tensor product. Genuine scalar Hoeffding bounds are in S34/Hoeffding. -/
def SymmetricFullComponentTask : Prop :=
  ∀ (s J ell m : ℕ) (α : Fin s → Type) [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (block : Finset (Fin s))
    (f : ProbeSample α (J + ell) → ℂ),
    (∀ g x, 0 ≤ w g x) → (∀ g, ∑ x, w g x = 1) →
    1 ≤ m → 1 ≤ ell → m ≤ J →
    (m + ell) * (m + ell - 1) ≤ J + ell →
    (∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) x,
      f (fun g i => x g (π g i)) = f x) →
    let tail := Finset.univ.filter (fun z : Fin s × Fin (J + ell) => J ≤ z.2.val)
    let I := Finset.univ.filter
      (fun z : Fin s × Fin (J + ell) => z.1 ∈ block ∧ z.2.val < m)
    sampleSqNorm w (fullProbeComponent w tail I f) ≤
      (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card * sampleSqNorm w f

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.CancellationTasks
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

def analyticGroups (P : PrimeGroups) : Blueprint.Analytic.PrimeGroups where
  size := P.count
  primes := P.primes
  small := P.smallGroups
  prime := P.prime
  disjoint := P.disjoint

/-- Uniform finite comparison hypothesis. No limiting or admissibility
assumption enters the finite cancellation lemma. -/
def LocalComparison (P : PrimeGroups) (m Q : ℕ) (h ξ ζ ε : ℝ) : Prop :=
  let G := analyticGroups P
  ∀ a b, Blueprint.Analytic.bigSlots G a m → Blueprint.Analytic.bigSlots G b m →
    ∀ (α : ℝ) (f : Blueprint.Analytic.Tuple G b → ℂ)
      (g : Blueprint.Analytic.Tuple G a → ℂ),
      ‖Blueprint.Analytic.comparisonError G a b Q h ξ α ζ f g‖ ≤
        ε * Blueprint.Analytic.tupleNorm G b f * Blueprint.Analytic.tupleNorm G a g

/-- Pure finite all-pattern cancellation, conditional on the independent
symmetric projection task. Use asymmetric freed coordinates, condition on
all shared labels, and apply LocalComparison with α=θ*C. Sum the two full
exceptions before norms; their costs are sqrt(theta^block-size), with no
subset count. At most 3^(m*#big-groups) triples pay the comparison error.
The target is the literal Graph idealKernel, including both permutation
averages; all unselected auxiliary labels integrate to one. -/
def FiniteProbeCancellationTask : Prop :=
  SymmetricFullComponentTask →
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ ε : ℝ),
    (∀ g, 0 < P.V g) → 1 ≤ m →
    (m + F.ell) * (m + F.ell - 1) ≤ J + F.ell →
    0 ≤ ε → LocalComparison P m Q h ξ ζ ε →
    let beta := 2 * (F.ell : ℝ) ^ F.ell / (m : ℝ) ^ F.ell
    let b₁ := (Finset.univ.filter (fun g : P.BigGroup => block g = false)).card
    let b₂ := (Finset.univ.filter (fun g : P.BigGroup => block g = true)).card
    NormBound (P.idealMass (M := J + F.ell))
      (((probeFamily F P J m hj block Q h ξ).model 1 ζ).idealKernel θ)
      (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
        (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε)

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.Bridge
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

/-- Verbatim task definition; the lead bridges by definitional equality. -/
def SymmetricProbeTask : Prop :=
  Blueprint.ComparisonEstimate → Blueprint.Graph.IdealConstruction

def analyticGeometry (F : FixedData) : Blueprint.Analytic.Geometry where
  a := F.a
  b := F.b
  c := F.c
  d := F.d
  c₀ := F.c₀
  C₀ := F.C₀
  vmin := F.vMin
  vmax := max F.vMin F.vMax
  q := F.q
  ell := F.ell
  ordered := ⟨F.a_pos, F.ab, F.bc, F.cd, by convert F.d_lt using 1 <;> norm_num⟩
  positive := ⟨F.c₀_pos, F.C₀_pos, F.vMin_pos, le_max_left ..⟩
  damping := ⟨F.q_pos, F.q_lt⟩
  marks := F.ell_pos

@[simp] lemma analyticGroups_mass (P : PrimeGroups) (g : P.Group) :
    Blueprint.Analytic.mass (analyticGroups P) g = P.V g := by
  simp [Blueprint.Analytic.mass, PrimeGroups.V, analyticGroups, one_div]

@[simp] lemma analyticGroups_big (P : PrimeGroups) :
    (analyticGroups P).big = P.bigGroups := by
  change Finset.univ \ P.smallGroups = P.bigGroups
  ext g
  simp only [PrimeGroups.smallGroups, PrimeGroups.bigGroups,
    Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Bool.not_eq_false]

@[simp] lemma bigGroup_card (P : PrimeGroups) :
    Fintype.card P.BigGroup = P.bigGroups.card := by
  exact (Fintype.card_subtype _).trans (by
    simp only [PrimeGroups.bigGroups])

lemma admissible_analytic (F : FixedData) (P : PrimeGroups) (x : ℝ)
    (hP : P.Admissible F x) (hint : intervalBigGroups P) :
    Blueprint.Analytic.Admissible (analyticGeometry F) x (analyticGroups P) := by
  unfold Blueprint.Analytic.Admissible
  dsimp only [analyticGroups, analyticGeometry, Blueprint.Analytic.PrimeGroups.big]
  have hbig : Finset.univ \ P.smallGroups = P.bigGroups := analyticGroups_big P
  rw [hbig]
  refine ⟨⟨hP.1, hP.2.1⟩, ⟨hP.2.2.1, hP.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro g
    change F.vMin ≤ (∑ p ∈ P.primes g, 1 / (p : ℝ)) ∧
      (∑ p ∈ P.primes g, 1 / (p : ℝ)) ≤ max F.vMin F.vMax
    simp only [one_div]
    exact ⟨(hP.2.2.2.2.1 g).1,
      (hP.2.2.2.2.1 g).2.trans (le_max_right F.vMin F.vMax)⟩
  · intro g p hp
    change (if g ∈ P.smallGroups then
      Real.exp (L x ^ F.a) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ F.b)
      else Real.exp (L x ^ F.c) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ F.d))
    have h := hP.2.2.2.2.2 g p hp
    have hsmall : g ∈ P.smallGroups ↔ P.big g = false := by
      exact Finset.mem_filter.trans (by simp only [Finset.mem_univ, true_and])
    simp only [hsmall]
    cases hb : P.big g <;>
      simpa only [hb, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false, Blueprint.Analytic.L, L] using h
  · intro g hg
    have hb : P.big g = true := (Finset.mem_filter.mp hg).2
    exact hint ⟨g, hb⟩

lemma localComparison_of_estimate (F : FixedData) (m : ℕ) (A C₄ : ℝ)
    (hA : 0 < A) (hC₄ : 0 ≤ C₄) (hc : Blueprint.ComparisonEstimate) :
    ∃ qexp hexp ξexp : ℝ, 0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ P : PrimeGroups, P.Admissible F x → intervalBigGroups P →
          ∀ ζ : ℝ, |ζ| ≤ L x ^ C₄ →
            LocalComparison P m ⌊L x ^ qexp⌋₊ (L x ^ (-hexp))
              (L x ^ (-ξexp)) ζ (L x ^ (-A)) := by
  obtain ⟨q, h, ξ, hq, hh, hξ, he⟩ := hc (analyticGeometry F) m A C₄ hA hC₄
  refine ⟨q, h, ξ, hq, hh, hξ, ?_⟩
  filter_upwards [he] with x hx
  intro P hP hint ζ hζ a b ha hb α f g
  exact hx (analyticGroups P) (admissible_analytic F P x hP hint) a b ha hb
    α ζ f g hζ

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.Blocks
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

lemma balanced_blocks {α : Type*} [Fintype α] [DecidableEq α] :
    ∃ block : α → Bool,
      (Finset.univ.filter (fun g => block g = false)).card = Fintype.card α / 2 ∧
      (Finset.univ.filter (fun g => block g = true)).card =
        Fintype.card α - Fintype.card α / 2 := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset α))
    (show Fintype.card α / 2 ≤ Finset.univ.card by simp; omega)
  let block : α → Bool := fun g => if g ∈ s then false else true
  have hfalse : Finset.univ.filter (fun g => block g = false) = s := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, block]
    by_cases hg : g ∈ s <;> simp [hg]
  have htrue : Finset.univ.filter (fun g => block g = true) = Finset.univ \ s := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, block]
    by_cases hg : g ∈ s <;> simp [hg]
  exact ⟨block, hfalse ▸ hcard, by rw [htrue, Finset.card_sdiff_of_subset hs]; simp [hcard]⟩

lemma balanced_block_lower {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 3 ≤ Fintype.card α) :
    ∃ block : α → Bool, ∀ side : Bool,
      (Fintype.card α : ℝ) / 3 ≤
        ((Finset.univ.filter (fun g => block g = side)).card : ℝ) := by
  obtain ⟨block, hfalse, htrue⟩ := balanced_blocks (α := α)
  refine ⟨block, ?_⟩
  intro side
  cases side
  · rw [hfalse]
    have h : Fintype.card α ≤ 3 * (Fintype.card α / 2) := by omega
    have h' : (Fintype.card α : ℝ) ≤ 3 * (Fintype.card α / 2 : ℕ) := by exact_mod_cast h
    linarith
  · rw [htrue]
    have h : Fintype.card α ≤ 3 * (Fintype.card α - Fintype.card α / 2) := by omega
    have h' : (Fintype.card α : ℝ) ≤ 3 * (Fintype.card α - Fintype.card α / 2 : ℕ) := by exact_mod_cast h
    linarith

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.Costs
section
set_option autoImplicit false
open scoped BigOperators Classical

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

lemma selectedKernel_bound {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (Q : ℕ) (h ξ : ℝ)
    (hξ : 0 < ξ) (D X : ℕ) :
    ‖selectedKernel ν block side Q h ξ D X‖ ≤ (Q : ℝ) ^ 2 / ξ := by
  let v := selectedCellMass ν block side h (Blueprint.Analytic.cell h X)
  have hs : ‖∑ χ ∈ Blueprint.Analytic.primitiveCharacters Q,
      star (Blueprint.Analytic.charValue χ D) * Blueprint.Analytic.charValue χ X‖ ≤
      (Q : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ χ ∈ Blueprint.Analytic.primitiveCharacters Q,
          ‖star (Blueprint.Analytic.charValue χ D) * Blueprint.Analytic.charValue χ X‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Blueprint.Analytic.primitiveCharacters Q, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro χ _
        rw [norm_mul, norm_star]
        simpa using mul_le_mul (Erdos821.P4Char.norm_part Q χ D)
          (Erdos821.P4Char.norm_part Q χ X) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ (Q : ℝ) ^ 2 := by
        simpa using (Nat.cast_le (α := ℝ)).mpr (Erdos821.P4Char.count_part Q)
  unfold selectedKernel
  dsimp only
  split_ifs with hc
  · have hv : 0 < v := hξ.trans_le hc.2
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv]
    calc
      _ ≤ v⁻¹ * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hv.le)
      _ ≤ ξ⁻¹ * (Q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_le_inv₀ hv hξ |>.mpr hc.2) (sq_nonneg _)
      _ = _ := by ring
  · simp only [norm_zero]
    positivity

lemma signedPattern_bound {P : PrimeGroups} {J ell m : ℕ} (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (c : ProbeChoice P m block) (a b : P.BigLabels (J + ell)) (u : P.BigAux J) :
    ‖(signedPattern hj block Q h ξ c).coefficient a b u‖ ≤
      ((Q : ℝ) ^ 2 / ξ) ^ 2 := by
  dsimp [signedPattern]
  rw [norm_mul, norm_mul, norm_neg, norm_pow]
  norm_num only [norm_neg, norm_one, one_pow, one_mul]
  have hb : 0 ≤ (Q : ℝ) ^ 2 / ξ := by positivity
  simpa [pow_two] using mul_le_mul
    (selectedKernel_bound (choiceBase hj c.val) block false Q h ξ hξ _ _)
    (selectedKernel_bound (choiceBase hj c.val) block true Q h ξ hξ _ _)
    (norm_nonneg _) hb

lemma probeChoice_card_le (P : PrimeGroups) (m : ℕ) (block : P.BigGroup → Bool) :
    Fintype.card (ProbeChoice P m block) ≤ 2 ^ (m * Fintype.card P.BigGroup) := by
  calc
    _ ≤ Fintype.card (P.BigGroup → Finset (Fin m)) := Fintype.card_subtype_le _
    _ = _ := by simp [Fintype.card_pi, ← pow_mul]

lemma probeFamily_count_le (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) :
    (probeFamily F P J m hj block Q h ξ).count ≤
      2 ^ (m * Fintype.card P.BigGroup) + 1 := by
  simpa [probeFamily, Fintype.card_option] using
    Nat.add_le_add_right (probeChoice_card_le P m block) 1

lemma sSup_range_le_nonneg {α : Type*} (f : α → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ a, f a ≤ C) : sSup (Set.range f) ≤ C := by
  rcases (Set.range f).eq_empty_or_nonempty with he | hn
  · simp [he, hC]
  · exact csSup_le hn (by rintro _ ⟨a, rfl⟩; exact hf a)

lemma probeFamily_patternMass_le (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ) :
    ((probeFamily F P J m hj block Q h ξ).model 1 0).patternMass ≤
      ((2 : ℝ) ^ (m * Fintype.card P.BigGroup) + 1) *
        max 1 (((Q : ℝ) ^ 2 / ξ) ^ 2) := by
  let C : ℝ := max 1 (((Q : ℝ) ^ 2 / ξ) ^ 2)
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left ..)
  have hp (v : Fin (probeFamily F P J m hj block Q h ξ).count)
      (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
      ‖((probeFamily F P J m hj block Q h ξ).pattern v).coefficient a b u‖ ≤ C := by
    dsimp [probeFamily]
    split
    · simp only [rawPattern, norm_one]
      exact le_max_left ..
    · exact (signedPattern_bound hj block Q h ξ hξ _ a b u).trans (le_max_right ..)
  calc
    _ ≤ ∑ _v : Fin (probeFamily F P J m hj block Q h ξ).count, C := by
      apply Finset.sum_le_sum
      intro v _
      exact sSup_range_le_nonneg _ C hC (fun z => hp v z.1 z.2.1 z.2.2)
    _ = ((probeFamily F P J m hj block Q h ξ).count : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast probeFamily_count_le F P J m hj block Q h ξ) hC

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.Parameters
section
set_option autoImplicit false
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

def probeBeta (ell m : ℕ) : ℝ := 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell

lemma exists_small_probe_beta (ell : ℕ) (hell : 1 ≤ ell) (c₀ E : ℝ)
    (hc₀ : 0 < c₀) (hE : 0 < E) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < probeBeta ell m ∧ probeBeta ell m < 1 ∧
      (c₀ / 6) * Real.log (probeBeta ell m) ≤ -(E + 2) := by
  let delta := Real.exp (-6 * (E + 2) / c₀)
  have hd : 0 < delta := Real.exp_pos _
  have hd1 : delta < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by nlinarith) hc₀
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (2 * (ell : ℝ) ^ ell / delta))
  have hm1 : 1 < (m : ℝ) := (le_max_left ..).trans_lt hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hmn : 1 ≤ m := by exact_mod_cast hm1.le
  have hp : 0 < probeBeta ell m := by
    unfold probeBeta
    have : 0 < (ell : ℝ) := by exact_mod_cast hell
    positivity
  have hbd : probeBeta ell m < delta := by
    have hpow : (m : ℝ) ≤ (m : ℝ) ^ ell := le_self_pow₀ hm1.le (by omega)
    have hfrac : 2 * (ell : ℝ) ^ ell / delta < (m : ℝ) :=
      (le_max_right ..).trans_lt hm
    have hnum : 2 * (ell : ℝ) ^ ell < delta * (m : ℝ) :=
      by simpa only [mul_comm] using (div_lt_iff₀ hd).mp hfrac
    unfold probeBeta
    apply (div_lt_iff₀ (pow_pos hmpos ell)).mpr
    exact hnum.trans_le (mul_le_mul_of_nonneg_left hpow hd.le)
  refine ⟨m, hmn, hp, hbd.trans hd1, ?_⟩
  have hl : Real.log (probeBeta ell m) ≤ -6 * (E + 2) / c₀ := by
    have := Real.log_le_log hp hbd.le
    simpa only [delta, Real.log_exp] using this
  calc
    _ ≤ (c₀ / 6) * (-6 * (E + 2) / c₀) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by field_simp

lemma sqrt_beta_power_le (beta c₀ E L : ℝ) (b : ℕ)
    (hb : 0 < beta) (hb1 : beta < 1) (hc : 0 < c₀) (hL : 1 ≤ L)
    (hlog : c₀ / 6 * Real.log beta ≤ -(E + 2))
    (hsize : c₀ * Real.log L / 3 ≤ (b : ℝ)) :
    Real.sqrt (beta ^ b) ≤ L ^ (-(E + 2)) := by
  have hlb : Real.log beta < 0 := Real.log_neg hb hb1
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsq : Real.sqrt (beta ^ b) = Real.exp (Real.log beta * (b : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le,
      Real.rpow_def_of_pos hb]
    congr 1
    ring
  rw [hsq, Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ Real.log beta * (c₀ * Real.log L / 3) / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonpos_left hsize hlb.le) (by norm_num)
    _ = (c₀ / 6 * Real.log beta) * Real.log L := by ring
    _ ≤ -(E + 2) * Real.log L := mul_le_mul_of_nonneg_right hlog hlL
    _ = _ := by ring

lemma probe_power_le (a C : ℝ) (m n : ℕ) (L : ℝ)
    (ha : 1 ≤ a) (hL : 1 ≤ L) (hn : (n : ℝ) ≤ C * Real.log L) :
    a ^ (m * n) ≤ L ^ ((m : ℝ) * C * Real.log a) := by
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hapos, Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hn
    (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg ha))
  simpa only [Nat.cast_mul] using (show Real.log a * ((m : ℝ) * (n : ℝ)) ≤
    Real.log L * ((m : ℝ) * C * Real.log a) by nlinarith [h])

lemma three_errors_le (L E : ℝ) (hL : 2 ≤ L) :
    3 * L ^ (-(E + 2)) ≤ L ^ (-E) := by
  have hp : 0 < L := by linarith
  have hLp : 0 ≤ L := hp.le
  have hpow : (3 : ℝ) ≤ L ^ (2 : ℕ) := by nlinarith
  calc
    _ ≤ L ^ (2 : ℕ) * L ^ (-(E + 2)) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hLp _)
    _ = L ^ (-E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp]
      congr 1
      norm_num <;> ring

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.CostParameters
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

lemma kernel_cost_power (L q ξ : ℝ) (hL : 1 ≤ L) (hq : 0 < q) (hξ : 0 < ξ) :
    max 1 ((((⌊L ^ q⌋₊ : ℕ) : ℝ) ^ 2 / (L ^ (-ξ))) ^ 2) ≤
      L ^ (4 * q + 2 * ξ) := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hf : ((⌊L ^ q⌋₊ : ℕ) : ℝ) ≤ L ^ q := Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hb : (((⌊L ^ q⌋₊ : ℕ) : ℝ) ^ 2 / (L ^ (-ξ))) ^ 2 ≤
      ((L ^ q) ^ (2 : ℕ) / L ^ (-ξ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2)
        (Real.rpow_nonneg hp.le _)) 2
  have he : ((L ^ q) ^ (2 : ℕ) / L ^ (-ξ)) ^ (2 : ℕ) =
      L ^ (4 * q + 2 * ξ) := by
    rw [← Real.rpow_natCast (L ^ q) 2, ← Real.rpow_mul hp.le,
      ← Real.rpow_sub hp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le]
    congr 1
    norm_num
    ring
  apply max_le
  · exact Real.one_le_rpow hL (by positivity)
  · exact hb.trans_eq he

lemma family_cost_power (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (x q h ξ : ℝ)
    (hL : 2 ≤ L x) (hq : 0 < q) (hξ : 0 < ξ)
    (hn : (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x) :
    ((probeFamily F P J m hj block ⌊L x ^ q⌋₊ (L x ^ (-h))
      (L x ^ (-ξ))).model 1 0).patternMass ≤
        L x ^ ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ + 1) := by
  have hp : 0 < L x := by linarith
  have hL1 : 1 ≤ L x := by linarith
  have hC₀ : 0 < F.C₀ := F.C₀_pos
  have hcost := probeFamily_patternMass_le F P J m hj block ⌊L x ^ q⌋₊
    (L x ^ (-h)) (L x ^ (-ξ)) (Real.rpow_pos_of_pos hp _)
  have hnum := probe_power_le 2 F.C₀ m (Fintype.card P.BigGroup) (L x)
    (by norm_num) hL1 hn
  have hkernel := kernel_cost_power (L x) q ξ hL1 hq hξ
  calc
    _ ≤ ((2 : ℝ) ^ (m * Fintype.card P.BigGroup) + 1) *
        max 1 ((((⌊L x ^ q⌋₊ : ℕ) : ℝ) ^ 2 / L x ^ (-ξ)) ^ 2) := hcost
    _ ≤ (L x ^ ((m : ℝ) * F.C₀ * Real.log 2) + 1) *
        L x ^ (4 * q + 2 * ξ) :=
      mul_le_mul (add_le_add hnum le_rfl) hkernel
        (le_trans zero_le_one (le_max_left ..))
        (by positivity)
    _ ≤ (2 * L x ^ ((m : ℝ) * F.C₀ * Real.log 2)) *
        L x ^ (4 * q + 2 * ξ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
      have hone : 1 ≤ L x ^ ((m : ℝ) * F.C₀ * Real.log 2) :=
        Real.one_le_rpow hL1 (mul_nonneg (by positivity)
          (Real.log_nonneg (by norm_num)))
      linarith
    _ = 2 * L x ^ ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) := by
      rw [mul_assoc, ← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ L x * L x ^ ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) :=
      mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hp.le _)
    _ = _ := by
      rw [Real.rpow_add hp ((m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ) 1,
        Real.rpow_one]
      ring

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.Construction
section
set_option autoImplicit false
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe
open Blueprint.Graph

noncomputable section

lemma normBound_mono {α : Type*} (mass : α → ℝ) (K : α → α → ℂ)
    {C D : ℝ} (hK : NormBound mass K C) (hCD : C ≤ D) : NormBound mass K D := by
  intro s t f g
  exact (hK s t f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

lemma eventual_group_bounds (F : FixedData) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ L x ∧
      ∀ P : PrimeGroups, P.Admissible F x →
        3 ≤ Fintype.card P.BigGroup ∧
        (∀ g, 0 < P.V g) ∧
        (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hT : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [hL.eventually_ge_atTop 2, hT.eventually_ge_atTop (3 / F.c₀)] with x hx htx
  refine ⟨hx, ?_⟩
  intro P hP
  have hn : (3 : ℝ) ≤ (Fintype.card P.BigGroup : ℝ) := by
    rw [bigGroup_card]
    calc
      _ = F.c₀ * (3 / F.c₀) := by field_simp [F.c₀_pos.ne']
      _ ≤ F.c₀ * T x := mul_le_mul_of_nonneg_left htx F.c₀_pos.le
      _ ≤ _ := hP.2.2.1
  exact ⟨by exact_mod_cast hn,
    fun g => F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1,
    by simpa only [bigGroup_card] using hP.2.2.2.1⟩

/-- Assembly of the exact construction once the two pure finite tasks are
proved. Parameters and C1 precede J0, as required by thm:ideal. -/
theorem symmetricProbeTask_of_finite (hsym : SymmetricFullComponentTask)
    (hcancel : FiniteProbeCancellationTask) : SymmetricProbeTask := by
  intro hc F E C₄ hE hC₄
  obtain ⟨m, hm, hbpos, hb1, hblog⟩ :=
    exists_small_probe_beta F.ell F.ell_pos F.c₀ E F.c₀_pos hE
  let A : ℝ := E + 2 + (m : ℝ) * F.C₀ * Real.log 3
  have hC₀ : 0 < F.C₀ := F.C₀_pos
  have hA : 0 < A := by
    have : 0 ≤ (m : ℝ) * F.C₀ * Real.log 3 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    dsimp [A]
    linarith
  obtain ⟨q, h, ξ, hq, hh, hξ, hcomp⟩ :=
    localComparison_of_estimate F m A C₄ hA hC₄ hc
  let J₀ := m + (m + F.ell) * (m + F.ell - 1)
  let C₁ : ℝ := (m : ℝ) * F.C₀ * Real.log 2 + 4 * q + 2 * ξ + 1
  refine ⟨m, J₀, C₁, q, h, ξ, hq, hh, hξ, ?_⟩
  intro J hJ
  have hmJ : m ≤ J := by dsimp [J₀] at hJ; omega
  have hlarge : (m + F.ell) * (m + F.ell - 1) ≤ J + F.ell := by
    dsimp [J₀] at hJ
    omega
  filter_upwards [hcomp, eventual_group_bounds F] with x hx hbounds
  intro P hP hint
  obtain ⟨hn, hv, hnupper⟩ := hbounds.2 P hP
  obtain ⟨block, hblock⟩ := balanced_block_lower (α := P.BigGroup) hn
  let B := probeFamily F P J m hmJ block ⌊L x ^ q⌋₊ (L x ^ (-h)) (L x ^ (-ξ))
  refine ⟨B, probeFamily_residual F P J m hmJ block _ _ _, ?_, ?_⟩
  · exact family_cost_power F P J m hmJ block x q h ξ hbounds.1 hq hξ hnupper
  · intro θ ζ hζ
    have hB := hcancel hsym F P J m hmJ block ⌊L x ^ q⌋₊
      (L x ^ (-h)) (L x ^ (-ξ)) θ ζ (L x ^ (-A)) hv hm hlarge
      (Real.rpow_nonneg (by linarith [hbounds.1]) _) (hx P hP hint ζ hζ)
    apply normBound_mono _ _ hB
    have hfull (side : Bool) :
        Real.sqrt (probeBeta F.ell m ^
          (Finset.univ.filter (fun g : P.BigGroup => block g = side)).card) ≤
        L x ^ (-(E + 2)) := by
      apply sqrt_beta_power_le _ F.c₀ E _ _ hbpos hb1 F.c₀_pos
        (by linarith [hbounds.1]) hblog
      calc
        _ ≤ (Fintype.card P.BigGroup : ℝ) / 3 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          simpa only [bigGroup_card, T] using hP.2.2.1
        _ ≤ _ := hblock side
    have herr : (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * L x ^ (-A) ≤
        L x ^ (-(E + 2)) := by
      have hpow := probe_power_le 3 F.C₀ m (Fintype.card P.BigGroup) (L x)
        (by norm_num) (by linarith [hbounds.1]) hnupper
      calc
        _ ≤ L x ^ ((m : ℝ) * F.C₀ * Real.log 3) * L x ^ (-A) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by linarith [hbounds.1]) _)
        _ = _ := by
          rw [← Real.rpow_add (by linarith [hbounds.1] : 0 < L x)]
          congr 1
          dsimp [A]
          ring
    have hsum := add_le_add (add_le_add (hfull false) (hfull true)) herr
    exact hsum.trans (by
      convert three_errors_le (L x) E hbounds.1 using 1 <;> ring)

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.ProductAverages
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

abbrev ProductSample (α : ι → Type*) := ∀ i, α i

def productWeight (w : ∀ i, α i → ℝ) (x : ProductSample α) : ℝ := ∏ i, w i (x i)

def mixCoords (S : Finset ι) (x y : ProductSample α) : ProductSample α :=
  fun i => if i ∈ S then y i else x i

def productAverage (w : ∀ i, α i → ℝ) (S : Finset ι)
    (f : ProductSample α → ℂ) (x : ProductSample α) : ℂ :=
  ∑ y, (productWeight w y : ℂ) * f (mixCoords S x y)

lemma mixCoords_involution (S : Finset ι) (x y : ProductSample α) :
    mixCoords S (mixCoords S x y) (mixCoords S y x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [mixCoords, hi]

def swapCoords (S : Finset ι) :
    ProductSample α × ProductSample α ≃ ProductSample α × ProductSample α where
  toFun z := (mixCoords S z.1 z.2, mixCoords S z.2 z.1)
  invFun z := (mixCoords S z.1 z.2, mixCoords S z.2 z.1)
  left_inv z := by ext <;> simp only [mixCoords_involution]
  right_inv z := by ext <;> simp only [mixCoords_involution]

lemma productWeight_swap (w : ∀ i, α i → ℝ) (S : Finset ι)
    (x y : ProductSample α) :
    productWeight w (mixCoords S x y) * productWeight w (mixCoords S y x) =
      productWeight w x * productWeight w y := by
  unfold productWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [mixCoords, hi, mul_comm]

lemma productWeight_total (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1) :
    ∑ x : ProductSample α, productWeight w x = 1 := by
  change (∑ x : ProductSample α, ∏ i, w i (x i)) = 1
  trans ∏ i, ∑ a : α i, w i a
  · exact (Fintype.prod_sum w).symm
  · simp only [hsum, Finset.prod_const_one]

lemma mixCoords_union (A B : Finset ι) (x y z : ProductSample α) :
    mixCoords B (mixCoords A x y) z = mixCoords (A ∪ B) x (mixCoords B y z) := by
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [mixCoords, ha, hb]

lemma productAverage_union (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (A B : Finset ι) (f : ProductSample α → ℂ) (x : ProductSample α) :
    productAverage w A (productAverage w B f) x = productAverage w (A ∪ B) f x := by
  have htotal : ∑ y : ProductSample α, (productWeight w y : ℂ) = 1 := by
    exact_mod_cast productWeight_total w hsum
  let H : ProductSample α × ProductSample α → ℂ := fun z =>
    (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) * f (mixCoords (A ∪ B) x z.1)
  have heq : (∑ y : ProductSample α, ∑ z : ProductSample α,
      (productWeight w y : ℂ) * (productWeight w z : ℂ) *
        f (mixCoords B (mixCoords A x y) z)) = ∑ z, H z := by
    rw [← Fintype.sum_prod_type (fun z : ProductSample α × ProductSample α =>
      (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) *
        f (mixCoords B (mixCoords A x z.1) z.2))]
    apply Fintype.sum_equiv (swapCoords B)
    intro z
    dsimp [H, swapCoords]
    rw [mixCoords_union]
    have hw : (productWeight w (mixCoords B z.1 z.2) : ℂ) *
        (productWeight w (mixCoords B z.2 z.1) : ℂ) =
        (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) := by
      exact_mod_cast productWeight_swap w B z.1 z.2
    rw [hw]
  unfold productAverage
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [heq, Fintype.sum_prod_type]
  dsimp [H]
  apply Finset.sum_congr rfl
  intro y _
  calc
    (∑ z : ProductSample α, (productWeight w y : ℂ) * (productWeight w z : ℂ) *
        f (mixCoords (A ∪ B) x y)) =
      (productWeight w y : ℂ) * f (mixCoords (A ∪ B) x y) *
        ∑ z : ProductSample α, (productWeight w z : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [htotal, mul_one]

lemma productAverage_duality (w : ∀ i, α i → ℝ) (S : Finset ι)
    (f g : ProductSample α → ℂ) :
    (∑ x, (productWeight w x : ℂ) * star (f x) * productAverage w S g x) =
      ∑ x, (productWeight w x : ℂ) * star (productAverage w S f x) * g x := by
  let R : ProductSample α × ProductSample α → ℂ := fun z =>
    (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) *
      star (f (mixCoords S z.1 z.2)) * g z.1
  have heq : (∑ x : ProductSample α, ∑ y : ProductSample α,
      (productWeight w x : ℂ) * (productWeight w y : ℂ) *
        star (f x) * g (mixCoords S x y)) = ∑ z, R z := by
    rw [← Fintype.sum_prod_type (fun z : ProductSample α × ProductSample α =>
      (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) *
        star (f z.1) * g (mixCoords S z.1 z.2))]
    apply Fintype.sum_equiv (swapCoords S)
    intro z
    dsimp [R, swapCoords]
    rw [mixCoords_involution]
    have hw : (productWeight w (mixCoords S z.1 z.2) : ℂ) *
        (productWeight w (mixCoords S z.2 z.1) : ℂ) =
        (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) := by
      exact_mod_cast productWeight_swap w S z.1 z.2
    rw [hw]
  unfold productAverage
  simp_rw [Finset.mul_sum]
  have hleft : (∑ x : ProductSample α, ∑ y : ProductSample α,
      (productWeight w x : ℂ) * star (f x) *
        ((productWeight w y : ℂ) * g (mixCoords S x y))) =
      ∑ x : ProductSample α, ∑ y : ProductSample α,
        (productWeight w x : ℂ) * (productWeight w y : ℂ) *
          star (f x) * g (mixCoords S x y) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hleft, heq, Fintype.sum_prod_type]
  simp only [R, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.AverageOrthogonality
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

def productPair (w : ∀ i, α i → ℝ) (f g : ProductSample α → ℂ) : ℂ :=
  ∑ x, (productWeight w x : ℂ) * star (f x) * g x

def productSqNorm (w : ∀ i, α i → ℝ) (f : ProductSample α → ℂ) : ℝ :=
  ∑ x, productWeight w x * ‖f x‖ ^ 2

lemma productPair_self_re (w : ∀ i, α i → ℝ) (f : ProductSample α → ℂ) :
    (productPair w f f).re = productSqNorm w f := by
  unfold productPair productSqNorm
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_assoc, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simpa only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Complex.normSq_apply] using Complex.normSq_eq_norm_sq (f x)

lemma productPair_sub_sub (w : ∀ i, α i → ℝ) (f g : ProductSample α → ℂ) :
    productPair w (fun x => f x - g x) (fun x => f x - g x) =
      productPair w f f - productPair w f g - productPair w g f + productPair w g g := by
  unfold productPair
  simp only [star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

lemma productAverage_idempotent (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productAverage w S (productAverage w S f) = productAverage w S f := by
  funext x
  simpa only [Finset.union_self] using productAverage_union w hsum S S f x

lemma productAverage_pair_self (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productPair w f (productAverage w S f) =
      productPair w (productAverage w S f) (productAverage w S f) := by
  have h := productAverage_duality w S f (productAverage w S f)
  rw [productAverage_idempotent w hsum S f] at h
  exact h

lemma productAverage_energy_split (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productAverage w S f x) +
        productSqNorm w (productAverage w S f) = productSqNorm w f := by
  have hfg := productAverage_pair_self w hsum S f
  have hgf : productPair w (productAverage w S f) f =
      productPair w (productAverage w S f) (productAverage w S f) := by
    exact (productAverage_duality w S f f).symm.trans hfg
  have h := productPair_sub_sub w f (productAverage w S f)
  rw [hfg, hgf] at h
  have hre := congrArg Complex.re h
  simp only [productPair_self_re, Complex.sub_re, Complex.add_re] at hre
  linarith

lemma productSqNorm_nonneg (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (f : ProductSample α → ℂ) : 0 ≤ productSqNorm w f := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (sq_nonneg _)
  exact Finset.prod_nonneg (fun i _ => hw i (x i))

lemma productAverage_sqNorm_le (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (productAverage w S f) ≤ productSqNorm w f := by
  have he := productAverage_energy_split w hsum S f
  have hn := productSqNorm_nonneg w hw (fun x => f x - productAverage w S f x)
  linarith

lemma productComplement_sqNorm_le (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productAverage w S f x) ≤ productSqNorm w f := by
  have he := productAverage_energy_split w hsum S f
  have hn := productSqNorm_nonneg w hw (productAverage w S f)
  linarith

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.AlternatingProjections
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

lemma productAverage_empty (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (f : ProductSample α → ℂ) : productAverage w ∅ f = f := by
  funext x
  have ht : ∑ y : ProductSample α, (productWeight w y : ℂ) = 1 := by
    exact_mod_cast productWeight_total w hsum
  have hm (y : ProductSample α) : mixCoords (∅ : Finset ι) x y = x := by
    funext i
    simp [mixCoords]
  simp only [productAverage, hm]
  rw [← Finset.sum_mul, ht, one_mul]

lemma productAverage_sum {β : Type*} (w : ∀ i, α i → ℝ) (S : Finset ι)
    (V : Finset β) (c : β → ℂ) (f : β → ProductSample α → ℂ) (x : ProductSample α) :
    productAverage w S (fun y => ∑ v ∈ V, c v * f v y) x =
      ∑ v ∈ V, c v * productAverage w S (f v) x := by
  unfold productAverage
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro y _
  ring

def productFull (w : ∀ i, α i → ℝ) (I : Finset ι)
    (f : ProductSample α → ℂ) (x : ProductSample α) : ℂ :=
  ∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card * productAverage w U f x

lemma productFull_empty (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (f : ProductSample α → ℂ) : productFull w ∅ f = f := by
  funext x
  simp only [productFull, Finset.powerset_empty, Finset.sum_singleton,
    Finset.card_empty, pow_zero, one_mul, productAverage_empty w hsum f]

lemma productFull_insert (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (I : Finset ι) (i : ι) (hi : i ∉ I) (f : ProductSample α → ℂ) :
    productFull w (insert i I) f =
      fun x => productFull w I f x - productAverage w {i} (productFull w I f) x := by
  funext x
  unfold productFull
  rw [Finset.sum_powerset_insert hi, productAverage_sum]
  have ht : (∑ U ∈ I.powerset, (-1 : ℂ) ^ (insert i U).card *
      productAverage w (insert i U) f x) =
      -(∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card *
        productAverage w {i} (productAverage w U f) x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro U hU
    have hiU : i ∉ U := fun h => hi (Finset.mem_powerset.mp hU h)
    rw [Finset.card_insert_of_notMem hiU,
      productAverage_union w hsum {i} U, Finset.singleton_union, pow_succ]
    ring
  rw [ht]
  ring

lemma productFull_sqNorm_le (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (productFull w I f) ≤ productSqNorm w f := by
  induction I using Finset.induction_on with
  | empty => rw [productFull_empty w hsum]
  | @insert i I hi hI =>
      rw [productFull_insert w hsum I i hi]
      exact (productComplement_sqNorm_le w hw hsum {i} (productFull w I f)).trans hI

lemma productFull_average_commute (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (f : ProductSample α → ℂ) :
    productFull w I (productAverage w S f) = productAverage w S (productFull w I f) := by
  funext x
  unfold productFull
  rw [productAverage_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [productAverage_union w hsum U S, productAverage_union w hsum S U,
    Finset.union_comm]

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.FullProjection
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

lemma productAverage_sub (w : ∀ i, α i → ℝ) (S : Finset ι)
    (f g : ProductSample α → ℂ) :
    productAverage w S (fun x => f x - g x) =
      fun x => productAverage w S f x - productAverage w S g x := by
  funext x
  simp only [productAverage, mul_sub, Finset.sum_sub_distrib]

lemma productAverage_zero (w : ∀ i, α i → ℝ) (S : Finset ι) :
    productAverage w S (fun _ : ProductSample α => 0) = (fun _ => 0) := by
  funext x
  simp [productAverage]

lemma productFull_mean_zero (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (I : Finset ι) (i : ι) (hi : i ∈ I) (f : ProductSample α → ℂ) :
    productAverage w {i} (productFull w I f) = (fun _ => 0) := by
  rw [← Finset.insert_erase hi, productFull_insert w hsum (I.erase i) i (by simp)]
  rw [productAverage_sub, productAverage_idempotent w hsum {i}]
  funext x
  simp

lemma productFull_average_subset_zero (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I U : Finset ι) (hU : U ⊆ I)
    (hn : U.Nonempty) (f : ProductSample α → ℂ) :
    productAverage w U (productFull w I f) = (fun _ => 0) := by
  obtain ⟨i, hi⟩ := hn
  have hu : U ∪ {i} = U := by
    apply Finset.union_eq_left.mpr
    simpa only [Finset.singleton_subset_iff] using hi
  have h : productAverage w U (productAverage w {i} (productFull w I f)) =
      productAverage w U (productFull w I f) := by
    funext x
    rw [productAverage_union w hsum U {i}, hu]
  rw [productFull_mean_zero w hsum I i (hU hi), productAverage_zero] at h
  exact h.symm

lemma productFull_idempotent (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productFull w I (productFull w I f) = productFull w I f := by
  funext x
  change (∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card *
    productAverage w U (productFull w I f) x) = _
  rw [Finset.sum_eq_single ∅]
  · simp only [Finset.card_empty, pow_zero, one_mul, productAverage_empty w hsum]
  · intro U hU hne
    rw [productFull_average_subset_zero w hsum I U (Finset.mem_powerset.mp hU)
      (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
  · simp

lemma productFull_duality (w : ∀ i, α i → ℝ) (I : Finset ι)
    (f g : ProductSample α → ℂ) :
    productPair w f (productFull w I g) = productPair w (productFull w I f) g := by
  unfold productPair productFull
  simp only [star_sum, star_mul, star_pow, star_neg, star_one]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := I.powerset),
    Finset.sum_comm (s := Finset.univ) (t := I.powerset)]
  apply Finset.sum_congr rfl
  intro U _
  have h := productAverage_duality w U f g
  have hleft : (∑ x : ProductSample α,
      (productWeight w x : ℂ) * star (f x) *
        ((-1 : ℂ) ^ U.card * productAverage w U g x)) =
      (-1 : ℂ) ^ U.card *
        ∑ x, (productWeight w x : ℂ) * star (f x) * productAverage w U g x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hright : (∑ x : ProductSample α,
      (productWeight w x : ℂ) *
        (star (productAverage w U f x) * (-1 : ℂ) ^ U.card) * g x) =
      (-1 : ℂ) ^ U.card *
        ∑ x, (productWeight w x : ℂ) * star (productAverage w U f x) * g x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hleft, hright, h]

lemma productFull_pair_self (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productPair w f (productFull w I f) =
      productPair w (productFull w I f) (productFull w I f) := by
  have h := productFull_duality w I f (productFull w I f)
  rw [productFull_idempotent w hsum I f] at h
  exact h

lemma productFull_energy_split (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productFull w I f x) +
        productSqNorm w (productFull w I f) = productSqNorm w f := by
  have hfg := productFull_pair_self w hsum I f
  have hgf : productPair w (productFull w I f) f =
      productPair w (productFull w I f) (productFull w I f) :=
    (productFull_duality w I f f).symm.trans hfg
  have h := productPair_sub_sub w f (productFull w I f)
  rw [hfg, hgf] at h
  have hre := congrArg Complex.re h
  simp only [productPair_self_re, Complex.sub_re, Complex.add_re] at hre
  linarith

lemma productFull_complement_sqNorm_le (w : ∀ i, α i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productFull w I f x) ≤ productSqNorm w f := by
  have he := productFull_energy_split w hsum I f
  have hn := productSqNorm_nonneg w hw (productFull w I f)
  linarith

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.Anova
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

def productAnova (w : ∀ i, α i → ℝ) (I S : Finset ι)
    (f : ProductSample α → ℂ) : ProductSample α → ℂ :=
  productFull w S (productAverage w (I \ S) f)

lemma productAnova_empty (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (f : ProductSample α → ℂ) : productAnova w ∅ ∅ f = f := by
  rw [productAnova, Finset.sdiff_empty, productAverage_empty w hsum,
    productFull_empty w hsum]

lemma productAnova_insert_unselected (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (i : ι)
    (hi : i ∉ I) (hS : S ⊆ I) (f : ProductSample α → ℂ) :
    productAnova w (insert i I) S f = productAverage w {i} (productAnova w I S f) := by
  have hiS : i ∉ S := fun h => hi (hS h)
  have hdiff : insert i I \ S = {i} ∪ (I \ S) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi, hiS]
    · simp [hj]
  have havg : productAverage w (insert i I \ S) f =
      productAverage w {i} (productAverage w (I \ S) f) := by
    funext x
    rw [productAverage_union w hsum {i} (I \ S), hdiff]
  unfold productAnova
  rw [havg, productFull_average_commute w hsum S {i}]

lemma productAnova_insert_selected (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (i : ι)
    (hi : i ∉ I) (hS : S ⊆ I) (f : ProductSample α → ℂ) :
    productAnova w (insert i I) (insert i S) f =
      fun x => productAnova w I S f x - productAverage w {i} (productAnova w I S f) x := by
  have hiS : i ∉ S := fun h => hi (hS h)
  have hdiff : insert i I \ insert i S = I \ S := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi, hiS]
    · simp [hj]
  unfold productAnova
  rw [hdiff, productFull_insert w hsum S i hiS]

lemma productAnova_sum (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (I : Finset ι) (f : ProductSample α → ℂ) :
    (fun x => ∑ S ∈ I.powerset, productAnova w I S f x) = f := by
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.powerset_empty, Finset.sum_singleton, productAnova_empty w hsum]
  | @insert i I hi hI =>
      funext x
      rw [Finset.sum_powerset_insert hi]
      have hleft : (∑ S ∈ I.powerset, productAnova w (insert i I) S f x) =
          ∑ S ∈ I.powerset, productAverage w {i} (productAnova w I S f) x := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [productAnova_insert_unselected w hsum I S i hi (Finset.mem_powerset.mp hS)]
      have hright : (∑ S ∈ I.powerset, productAnova w (insert i I) (insert i S) f x) =
          ∑ S ∈ I.powerset,
            (productAnova w I S f x - productAverage w {i} (productAnova w I S f) x) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [productAnova_insert_selected w hsum I S i hi (Finset.mem_powerset.mp hS)]
      rw [hleft, hright, Finset.sum_sub_distrib]
      have hx := congrFun hI x
      change (∑ S ∈ I.powerset, productAnova w I S f x) = f x at hx
      rw [← hx]
      ring

lemma productAnova_energy (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (I : Finset ι) (f : ProductSample α → ℂ) :
    (∑ S ∈ I.powerset, productSqNorm w (productAnova w I S f)) = productSqNorm w f := by
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.powerset_empty, Finset.sum_singleton, productAnova_empty w hsum]
  | @insert i I hi hI =>
      rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
      trans ∑ S ∈ I.powerset, productSqNorm w (productAnova w I S f)
      · apply Finset.sum_congr rfl
        intro S hS
        rw [productAnova_insert_unselected w hsum I S i hi (Finset.mem_powerset.mp hS),
          productAnova_insert_selected w hsum I S i hi (Finset.mem_powerset.mp hS)]
        have he := productAverage_energy_split w hsum {i} (productAnova w I S f)
        linarith
      · exact hI

lemma productAnova_mean_zero (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (i : ι)
    (hi : i ∈ S) (f : ProductSample α → ℂ) :
    productAverage w {i} (productAnova w I S f) = (fun _ => 0) :=
  productFull_mean_zero w hsum S i hi _

lemma productAnova_independent (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (i : ι)
    (hi : i ∈ I) (hiS : i ∉ S) (f : ProductSample α → ℂ) :
    productAverage w {i} (productAnova w I S f) = productAnova w I S f := by
  have hin : i ∈ I \ S := Finset.mem_sdiff.mpr ⟨hi, hiS⟩
  have hu : {i} ∪ (I \ S) = I \ S := by
    apply Finset.union_eq_right.mpr
    simpa only [Finset.singleton_subset_iff] using hin
  unfold productAnova
  rw [← productFull_average_commute w hsum S {i}]
  congr 1
  funext x
  rw [productAverage_union w hsum {i} (I \ S), hu]

lemma productPair_star_swap (w : ∀ i, α i → ℝ) (f g : ProductSample α → ℂ) :
    star (productPair w f g) = productPair w g f := by
  unfold productPair
  simp only [star_sum, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro x _
  change star (g x) * (star (star (f x)) * (productWeight w x : ℂ)) =
    (productWeight w x : ℂ) * star (g x) * f x
  rw [star_star]
  ring

lemma productAnova_pair_zero_of_mem (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S T : Finset ι) (hT : T ⊆ I)
    (i : ι) (hi : i ∈ S) (hiI : i ∈ I) (hiT : i ∉ T) (f g : ProductSample α → ℂ) :
    productPair w (productAnova w I S f) (productAnova w I T g) = 0 := by
  have h := productAverage_duality w {i} (productAnova w I S f) (productAnova w I T g)
  rw [productAnova_independent w hsum I T i hiI hiT,
    productAnova_mean_zero w hsum I S i hi] at h
  simpa only [productPair, star_zero, mul_zero, zero_mul, Finset.sum_const_zero] using h

lemma productAnova_pairwise_orthogonal (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S T : Finset ι) (hS : S ⊆ I) (hT : T ⊆ I)
    (hne : S ≠ T) (f g : ProductSample α → ℂ) :
    productPair w (productAnova w I S f) (productAnova w I T g) = 0 := by
  by_cases hST : S ⊆ T
  · have hTS : ¬T ⊆ S := fun h => hne (Finset.Subset.antisymm hST h)
    obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hTS
    have hrev := productAnova_pair_zero_of_mem w hsum I T S hS i hiT (hT hiT) hiS g f
    have h := congrArg star hrev
    simpa only [productPair_star_swap, star_zero] using h
  · obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hST
    exact productAnova_pair_zero_of_mem w hsum I S T hT i hiS (hS hiS) hiT f g

lemma productAnova_component_sqNorm_le (w : ∀ i, α i → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hsum : ∀ i, ∑ a, w i a = 1)
    (I S : Finset ι) (hS : S ⊆ I) (f : ProductSample α → ℂ) :
    productSqNorm w (productAnova w I S f) ≤ productSqNorm w f := by
  calc
    _ ≤ ∑ T ∈ I.powerset, productSqNorm w (productAnova w I T f) :=
      Finset.single_le_sum (fun T _ => productSqNorm_nonneg w hw _) (Finset.mem_powerset.mpr hS)
    _ = _ := productAnova_energy w hsum I f

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.ProjectionSelector
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

lemma productFull_zero (w : ∀ i, α i → ℝ) (I : Finset ι) :
    productFull w I (fun _ : ProductSample α => 0) = (fun _ => 0) := by
  funext x
  simp [productFull, productAverage]

lemma productFull_anova_eq (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (I S : Finset ι) (hIS : I ⊆ S) (f : ProductSample α → ℂ) :
    productFull w I (productAnova w Finset.univ S f) = productAnova w Finset.univ S f := by
  induction I using Finset.induction_on with
  | empty => exact productFull_empty w hsum _
  | @insert i I hi hI =>
      have hiS : i ∈ S := hIS (Finset.mem_insert_self _ _)
      have hIS' : I ⊆ S := fun j hj => hIS (Finset.mem_insert_of_mem hj)
      rw [productFull_insert w hsum I i hi, hI hIS',
        productAnova_mean_zero w hsum Finset.univ S i hiS]
      funext x
      simp

lemma productFull_anova_zero (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (I S : Finset ι) (hIS : ¬I ⊆ S) (f : ProductSample α → ℂ) :
    productFull w I (productAnova w Finset.univ S f) = (fun _ => 0) := by
  obtain ⟨i, hiI, hiS⟩ := Finset.not_subset.mp hIS
  calc
    _ = productFull w I (productAverage w {i} (productAnova w Finset.univ S f)) := by
      rw [productAnova_independent w hsum Finset.univ S i (Finset.mem_univ _) hiS]
    _ = productAverage w {i} (productFull w I (productAnova w Finset.univ S f)) :=
      productFull_average_commute w hsum I {i} _
    _ = _ := productFull_mean_zero w hsum I i hiI _

lemma productAverage_anova_eq (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (A S : Finset ι) (hAS : Disjoint A S) (f : ProductSample α → ℂ) :
    productAverage w A (productAnova w Finset.univ S f) = productAnova w Finset.univ S f := by
  induction A using Finset.induction_on with
  | empty => exact productAverage_empty w hsum _
  | @insert i A hi hA =>
      have hiS : i ∉ S := fun h => Finset.disjoint_left.mp hAS
        (Finset.mem_insert_self _ _) h
      have hAS' : Disjoint A S := hAS.mono_left (Finset.subset_insert _ _)
      have havg : productAverage w (insert i A) (productAnova w Finset.univ S f) =
          productAverage w {i} (productAverage w A (productAnova w Finset.univ S f)) := by
        funext x
        rw [productAverage_union w hsum {i} A, Finset.singleton_union]
      rw [havg, hA hAS']
      exact productAnova_independent w hsum Finset.univ S i (Finset.mem_univ _) hiS f

lemma productAverage_anova_zero (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (A S : Finset ι) (hAS : ¬Disjoint A S) (f : ProductSample α → ℂ) :
    productAverage w A (productAnova w Finset.univ S f) = (fun _ => 0) := by
  obtain ⟨i, hiA, hiS⟩ := Finset.not_disjoint_iff.mp hAS
  have hu : A ∪ {i} = A := by
    apply Finset.union_eq_left.mpr
    simpa only [Finset.singleton_subset_iff] using hiA
  have havg : productAverage w A (productAverage w {i} (productAnova w Finset.univ S f)) =
      productAverage w A (productAnova w Finset.univ S f) := by
    funext x
    rw [productAverage_union w hsum A {i}, hu]
  rw [productAnova_mean_zero w hsum Finset.univ S i hiS, productAverage_zero] at havg
  exact havg.symm

lemma productFull_sum {β : Type*} (w : ∀ i, α i → ℝ) (I : Finset ι)
    (V : Finset β) (c : β → ℂ) (f : β → ProductSample α → ℂ) (x : ProductSample α) :
    productFull w I (fun y => ∑ v ∈ V, c v * f v y) x =
      ∑ v ∈ V, c v * productFull w I (f v) x := by
  unfold productFull
  simp_rw [productAverage_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := I.powerset) (t := V)]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro U _
  ring

lemma productFull_full_commute (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (f : ProductSample α → ℂ) :
    productFull w I (productFull w S f) = productFull w S (productFull w I f) := by
  funext x
  change productFull w I
    (fun y => ∑ U ∈ S.powerset, (-1 : ℂ) ^ U.card * productAverage w U f y) x = _
  rw [productFull_sum]
  change (∑ U ∈ S.powerset, (-1 : ℂ) ^ U.card *
    productFull w I (productAverage w U f) x) =
      ∑ U ∈ S.powerset, (-1 : ℂ) ^ U.card * productAverage w U (productFull w I f) x
  apply Finset.sum_congr rfl
  intro U _
  rw [productFull_average_commute w hsum I U]

lemma productAverage_commute (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (f : ProductSample α → ℂ) :
    productAverage w I (productAverage w S f) = productAverage w S (productAverage w I f) := by
  funext x
  rw [productAverage_union w hsum I S, productAverage_union w hsum S I,
    Finset.union_comm]

def productProbeProjection (w : ∀ i, α i → ℝ) (tail I : Finset ι)
    (f : ProductSample α → ℂ) : ProductSample α → ℂ :=
  productFull w I (productAverage w tail f)

lemma productAnova_probe_commute (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I S : Finset ι) (f : ProductSample α → ℂ) :
    productAnova w Finset.univ S (productProbeProjection w tail I f) =
      productProbeProjection w tail I (productAnova w Finset.univ S f) := by
  unfold productAnova productProbeProjection
  rw [← productFull_average_commute w hsum I (Finset.univ \ S),
    productFull_full_commute w hsum S I,
    productAverage_commute w hsum (Finset.univ \ S) tail,
    productFull_average_commute w hsum S tail]

lemma productAnova_probe_selector (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I S : Finset ι) (f : ProductSample α → ℂ) :
    productAnova w Finset.univ S (productProbeProjection w tail I f) =
      if I ⊆ S ∧ Disjoint tail S then productAnova w Finset.univ S f else (fun _ => 0) := by
  rw [productAnova_probe_commute w hsum tail I S]
  unfold productProbeProjection
  by_cases ht : Disjoint tail S
  · rw [productAverage_anova_eq w hsum tail S ht]
    by_cases hI : I ⊆ S
    · rw [productFull_anova_eq w hsum I S hI]
      simp [hI, ht]
    · rw [productFull_anova_zero w hsum I S hI]
      simp [hI]
  · rw [productAverage_anova_zero w hsum tail S ht, productFull_zero]
    simp [ht]

lemma productProbeProjection_energy (w : ∀ i, α i → ℝ)
    (hsum : ∀ i, ∑ a, w i a = 1) (tail I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (productProbeProjection w tail I f) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        if I ⊆ S ∧ Disjoint tail S then productSqNorm w (productAnova w Finset.univ S f) else 0 := by
  rw [← productAnova_energy w hsum Finset.univ (productProbeProjection w tail I f)]
  apply Finset.sum_congr rfl
  intro S _
  rw [productAnova_probe_selector w hsum tail I S]
  split_ifs
  · rfl
  · simp [productSqNorm]

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.RowBridge
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {s M : ℕ} {α : Fin s → Type} [∀ g, Fintype (α g)]

abbrev RowSite (s M : ℕ) := Fin s × Fin M
abbrev FlatAlphabet (α : Fin s → Type) (M : ℕ) : RowSite s M → Type := fun z => α z.1

local instance rowSiteDecidableEq (s M : ℕ) : DecidableEq (RowSite s M) := Classical.decEq _

def flattenRows : ProbeSample α M ≃ ProductSample (FlatAlphabet α M) where
  toFun x := fun z => x z.1 z.2
  invFun x := fun g i => x (g, i)
  left_inv _ := rfl
  right_inv _ := rfl

def flatWeight (w : ∀ g, α g → ℝ) : ∀ z : RowSite s M, FlatAlphabet α M z → ℝ :=
  fun z => w z.1

lemma flatWeight_eq (w : ∀ g, α g → ℝ) (x : ProbeSample α M) :
    productWeight (flatWeight w) (flattenRows x) = sampleWeight w x := by
  exact Fintype.prod_prod_type (fun z : RowSite s M => w z.1 (x z.1 z.2))

lemma flatSqNorm_eq (w : ∀ g, α g → ℝ) (f : ProbeSample α M → ℂ) :
    productSqNorm (flatWeight w) (fun x => f (flattenRows.symm x)) = sampleSqNorm w f := by
  unfold productSqNorm sampleSqNorm
  symm
  apply Fintype.sum_equiv flattenRows
  intro x
  rw [flatWeight_eq]
  simp [flattenRows]

lemma flat_replace (I : Finset (RowSite s M)) (x y : ProbeSample α M) :
    flattenRows.symm (mixCoords I (flattenRows x) (flattenRows y)) = replaceCoords I x y := by
  funext g i
  by_cases hi : (g, i) ∈ I <;> simp [flattenRows, mixCoords, replaceCoords, hi]

lemma flat_average (w : ∀ g, α g → ℝ) (I : Finset (RowSite s M))
    (f : ProbeSample α M → ℂ) (x : ProbeSample α M) :
    productAverage (flatWeight w) I (fun y => f (flattenRows.symm y)) (flattenRows x) =
      averageCoords w I f x := by
  unfold productAverage averageCoords
  symm
  apply Fintype.sum_equiv flattenRows
  intro y
  simp only [flatWeight_eq, flat_replace]

lemma flat_fullProbe (w : ∀ g, α g → ℝ) (hsum : ∀ g, ∑ a, w g a = 1)
    (tail I : Finset (RowSite s M)) (f : ProbeSample α M → ℂ) (x : ProbeSample α M) :
    productProbeProjection (flatWeight w) tail I (fun y => f (flattenRows.symm y)) (flattenRows x) =
      fullProbeComponent w tail I f x := by
  unfold productProbeProjection productFull fullProbeComponent
  apply Finset.sum_congr rfl
  intro U _
  rw [productAverage_union (flatWeight w) (fun z => hsum z.1) U tail]
  rw [Finset.union_comm U tail, flat_average]
  congr!

lemma flat_fullProbe_energy (w : ∀ g, α g → ℝ) (hsum : ∀ g, ∑ a, w g a = 1)
    (tail I : Finset (RowSite s M)) (f : ProbeSample α M → ℂ) :
    sampleSqNorm w (fullProbeComponent w tail I f) =
      ∑ S ∈ (Finset.univ : Finset (RowSite s M)).powerset,
        if I ⊆ S ∧ Disjoint tail S then
          productSqNorm (flatWeight w)
            (productAnova (flatWeight w) Finset.univ S (fun y => f (flattenRows.symm y))) else 0 := by
  have hfun : (fun y => fullProbeComponent w tail I f (flattenRows.symm y)) =
      productProbeProjection (flatWeight w) tail I (fun y => f (flattenRows.symm y)) := by
    funext y
    have h := flat_fullProbe w hsum tail I f (flattenRows.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm
  rw [← flatSqNorm_eq, hfun]
  convert productProbeProjection_energy (flatWeight w) (fun z => hsum z.1) tail I
    (fun y => f (flattenRows.symm y)) using 1 <;> congr! 2

end
end Erdos821.P4Probe

end

-- Source module Erdos821.P4Probe.CountingTasks
section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

def rowPermutation (s M : ℕ) (π : Fin s → Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin s × Fin M) where
  toFun z := (z.1, π z.1 z.2)
  invFun z := (z.1, (π z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

/-- Pure cardinality part of symmetric probe suppression. E is any nonnegative
energy attached to coordinate subsets, invariant under independent row
permutations. Resolve row-cardinality tuples; each class has product choose
counts, and requiring m probes plus ell omissions retains the genuine
Hoeffding fraction in each block row. The energy may couple all rows.
The genuine fraction identity/bound are in S34/Hoeffding.lean, not the
owned blueprint placeholders. All ANOVA/projection algebra is already proved
in P4Probe/Anova and ProjectionSelector; this task needs no label spaces. -/
def ProbeCountingTask : Prop :=
  ∀ (s J ell m : ℕ) (block : Finset (Fin s))
    (E : Finset (Fin s × Fin (J + ell)) → ℝ),
    1 ≤ m → 1 ≤ ell → m ≤ J →
    (m + ell) * (m + ell - 1) ≤ J + ell →
    (∀ S, 0 ≤ E S) →
    (∀ (π : Fin s → Equiv.Perm (Fin (J + ell))) S,
      E (S.map (rowPermutation s (J + ell) π).toEmbedding) = E S) →
    let tail := Finset.univ.filter (fun z : Fin s × Fin (J + ell) => J ≤ z.2.val)
    let I := Finset.univ.filter
      (fun z : Fin s × Fin (J + ell) => z.1 ∈ block ∧ z.2.val < m)
    (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset,
      if I ⊆ S ∧ Disjoint tail S then E S else 0) ≤
        (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset, E S

end
end Erdos821.P4Probe

end
