module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU019
public import XU023
public import XU050
public import XU067
public import XU068
public import XU070
public import XUCommon

@[expose] public section

-- Source module Erdos821.P5Minor.MinorArcTask
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P5Minor
open Erdos821.Blueprint.Analytic

lemma exp_log_dominates (δ M : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, L x ^ M ≤ Real.exp (L x ^ δ) := by
  have hL : Tendsto (fun x : ℝ => L x) atTop atTop := by
    simpa [L] using Real.tendsto_log_atTop
  have hY := (tendsto_rpow_atTop hδ).comp hL
  have hratio := (tendsto_exp_div_rpow_atTop (M / δ)).comp hY
  filter_upwards [hratio.eventually_ge_atTop 1, hL.eventually_gt_atTop 0] with x hx hpos
  have hpow : (L x ^ δ) ^ (M / δ) = L x ^ M := by
    calc
      (L x ^ δ) ^ (M / δ) = L x ^ (δ * (M / δ)) := by
        symm
        exact Real.rpow_mul hpos.le δ (M / δ)
      _ = L x ^ M := by congr 1 <;> field_simp
  have hden : 0 < L x ^ M := Real.rpow_pos_of_pos hpos _
  change 1 ≤ Real.exp (L x ^ δ) / (L x ^ δ) ^ (M / δ) at hx
  rw [hpow] at hx
  simpa using (le_div_iff₀ hden).1 hx


lemma dirichlet_approximation (α Qarg : ℝ) (hQ : 1 ≤ Qarg) :
    ∃ u : ℤ, ∃ r : ℕ, ∃ β : ℝ,
      1 ≤ r ∧ (r : ℝ) ≤ Qarg ∧ Nat.Coprime u.natAbs r ∧
        α = (u : ℝ) / r + β ∧ |β| ≤ (r : ℝ) ^ (-2 : ℤ) ∧
        |β| ≤ 1 / Qarg := by
  have hQarg : 0 ≤ Qarg := by linarith
  let Q : ℕ := ⌊Qarg⌋₊
  have hQpos : 0 < Q := by
    have hQone : 1 ≤ Q := by
      dsimp [Q]
      exact (Nat.one_le_floor_iff Qarg).2 hQ
    omega
  obtain ⟨q, happrox, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQpos
  let u : ℤ := q.num
  let r : ℕ := q.den
  let β : ℝ := α - (q : ℝ)
  have hrpos : 0 < r := by exact Rat.pos q
  have hrone : 1 ≤ r := by omega
  have hrarg : (r : ℝ) ≤ Qarg := by
    calc
      (r : ℝ) ≤ Q := by exact_mod_cast hden
      _ ≤ Qarg := by
        dsimp [Q]
        exact Nat.floor_le hQarg
  have hrep : (q : ℝ) = (u : ℝ) / r := by
    dsimp [u, r]
    exact Rat.cast_def q
  have heq : α = (u : ℝ) / r + β := by
    rw [← hrep]
    dsimp [β]
    ring
  have happrox' : |β| ≤ 1 / (((Q : ℝ) + 1) * (r : ℝ)) := by
    dsimp [β]
    simpa [Q, r, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using happrox
  have hdenom : (r : ℝ) * (r : ℝ) ≤ ((Q : ℝ) + 1) * (r : ℝ) := by
    exact mul_le_mul_of_nonneg_right (by
      have : (r : ℝ) ≤ Q := by exact_mod_cast hden
      linarith) (by positivity)
  have hrecip : 1 / (((Q : ℝ) + 1) * (r : ℝ)) ≤
      1 / ((r : ℝ) * (r : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hdenom
  have hbeta : |β| ≤ (r : ℝ) ^ (-2 : ℤ) := by
    have hz : (r : ℝ) ^ (-2 : ℤ) = 1 / ((r : ℝ) * (r : ℝ)) := by
      rw [zpow_neg, zpow_ofNat, pow_two]
      simp [div_eq_mul_inv]
    rw [hz]
    exact happrox'.trans hrecip
  have happroxQ : |β| ≤ 1 / ((Q : ℝ) + 1) := by
    exact happrox'.trans (one_div_le_one_div_of_le (by positivity) (by
      have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hrone
      nlinarith))
  have hQlt : Qarg < (Q : ℝ) + 1 := by
    dsimp [Q]
    exact Nat.lt_floor_add_one Qarg
  have hsmall : |β| ≤ 1 / Qarg := by
    exact happroxQ.trans (one_div_lt_one_div_of_lt (by linarith) hQlt).le
  refine ⟨u, r, β, hrone, hrarg, ?_, heq, hbeta, hsmall⟩
  simpa [u, r] using q.reduced

lemma scaled_fraction (k u : ℤ) (r : ℕ) (hk : k ≠ 0) (hr : 0 < r) :
    ((-(u * k.sign) : ℤ) : ℝ) / ((r * k.natAbs : ℕ) : ℝ) =
      -((u : ℝ) / (r : ℝ)) / (k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hsignZ : k.sign * k = (k.natAbs : ℤ) := Int.sign_mul_self_eq_natAbs k
  have hsign : (k.sign : ℝ) * (k : ℝ) = (k.natAbs : ℝ) := by
    calc
      (k.sign : ℝ) * (k : ℝ) = ((k.sign * k : ℤ) : ℝ) := by norm_cast
      _ = ((k.natAbs : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hsignZ
      _ = (k.natAbs : ℝ) := by simp [Int.natCast_natAbs]
  have hmul := congrArg (fun z : ℝ => -(u : ℝ) * z) hsign
  push_cast
  field_simp [hkR, hrR]
  ring_nf at hmul ⊢
  linarith

lemma large_denominator_of_minor_arc
    (C Cp Carc L H θ : ℝ) (k u : ℤ) (r : ℕ) (β : ℝ)
    (hL : 1 ≤ L) (hLpos : 0 < L) (hC : 0 ≤ C) (hCp : 0 ≤ Cp)
    (hCarc : C + Cp ≤ Carc) (hH : 0 < H)
    (hk : k ≠ 0) (hkbound : |(k : ℝ)| ≤ L ^ C)
    (hr : 1 ≤ r) (hrbound : (r : ℝ) ≤ H / L ^ Cp)
    (hphase : -(k : ℝ) * θ = (u : ℝ) / (r : ℝ) + β)
    (hbeta : |β| ≤ L ^ Cp / H)
    (harc : ∀ (q : ℕ) (v : ℤ), 1 ≤ q → (q : ℝ) ≤ L ^ Carc →
      L ^ Carc / H < |θ - (v : ℝ) / (q : ℝ)|) :
    L ^ Cp < (r : ℝ) := by
  by_contra hnot
  have hrsmall : (r : ℝ) ≤ L ^ Cp := le_of_not_gt hnot
  let d : ℕ := r * k.natAbs
  let v : ℤ := -(u * k.sign)
  have hkabsNat : 1 ≤ k.natAbs := by
    have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    omega
  have hdpos : 1 ≤ d := by
    dsimp [d]
    nlinarith [hr, hkabsNat]
  have hkabs : (k.natAbs : ℝ) = |(k : ℝ)| := by
    simp
  have hdbound : (d : ℝ) ≤ L ^ Carc := by
    have hkabsbound : (k.natAbs : ℝ) ≤ L ^ C := by simpa [hkabs] using hkbound
    have hprod : (r : ℝ) * (k.natAbs : ℝ) ≤ L ^ Cp * L ^ C :=
      mul_le_mul hrsmall hkabsbound (by positivity) (by positivity)
    have hpow : L ^ Cp * L ^ C = L ^ (Cp + C) := by
      rw [Real.rpow_add hLpos Cp C]
    have hexp : Cp + C ≤ Carc := by linarith
    have hmono : L ^ (Cp + C) ≤ L ^ Carc :=
      Real.rpow_le_rpow_of_exponent_le hL hexp
    calc
      (d : ℝ) = (r : ℝ) * (k.natAbs : ℝ) := by simp [d, Nat.cast_mul]
      _ ≤ L ^ Cp * L ^ C := hprod
      _ = L ^ (Cp + C) := hpow
      _ ≤ L ^ Carc := hmono
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hcenter : (v : ℝ) / (d : ℝ) =
      -((u : ℝ) / (r : ℝ)) / (k : ℝ) := by
    dsimp [v, d]
    exact scaled_fraction k u r hk (by omega)
  have hlin : (k : ℝ) * θ + (u : ℝ) / (r : ℝ) = -β := by
    linarith [hphase]
  have htheta : θ + ((u : ℝ) / (r : ℝ)) / (k : ℝ) = -β / (k : ℝ) := by
    calc
      θ + ((u : ℝ) / (r : ℝ)) / (k : ℝ) =
          ((k : ℝ) * θ + (u : ℝ) / (r : ℝ)) / (k : ℝ) := by
            field_simp [hkR]
      _ = -β / (k : ℝ) := by rw [hlin]
  have hdist : |θ - (v : ℝ) / (d : ℝ)| = |β| / |(k : ℝ)| := by
    calc
      |θ - (v : ℝ) / (d : ℝ)| = |θ + ((u : ℝ) / (r : ℝ)) / (k : ℝ)| := by
        rw [hcenter]
        congr 1 <;> ring
      _ = |-β / (k : ℝ)| := by rw [← htheta]
      _ = |β| / |(k : ℝ)| := by simp [abs_div]
  have hkabsone : 1 ≤ |(k : ℝ)| := by
    have hnat : 1 ≤ k.natAbs := hkabsNat
    rw [← hkabs]
    exact_mod_cast hnat
  have hbetaDiv : |β| / |(k : ℝ)| ≤ |β| := by
    apply (div_le_iff₀ (abs_pos.mpr hkR)).2
    calc
      |β| = |β| * 1 := by ring
      _ ≤ |β| * |(k : ℝ)| :=
        mul_le_mul_of_nonneg_left hkabsone (abs_nonneg β)
  have hdistSmall : |θ - (v : ℝ) / (d : ℝ)| ≤ L ^ Cp / H :=
    (hdist ▸ hbetaDiv).trans hbeta
  have hpowArc : L ^ Cp ≤ L ^ Carc :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hthreshold : L ^ Cp / H ≤ L ^ Carc / H :=
    div_le_div_of_nonneg_right hpowArc (le_of_lt hH)
  have hArc := harc d v hdpos hdbound
  linarith

lemma bilinear_factor_bound
    (C A L U V r ell : ℝ)
    (hL : 9 ≤ L) (hLpos : 0 < L) (hC : 0 < C) (hA : 0 < A)
    (hU : L ^ (2 * C + 2 * A + 10) ≤ U)
    (hV : L ^ (2 * C + 2 * A + 10) ≤ V)
    (hrlo : L ^ (4 * C + 4 * A + 20) < r)
    (hrhi : r ≤ U * V / L ^ (4 * C + 4 * A + 20))
    (hell : 0 ≤ ell) (hellhi : ell ≤ 3 * L) :
    (L ^ C / U) * (L ^ C / V) *
      (U + (1 + V / r) * (U + r * ell)) ≤ L ^ (-2 * A) := by
  let m : ℝ := 2 * C + 2 * A
  let Cp : ℝ := 4 * C + 4 * A + 20
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hCpEq : Cp = 2 * m + 20 := by dsimp [Cp, m]; ring
  have hUEq : 2 * C + 2 * A + 10 = m + 10 := by dsimp [m]
  have hVpowpos : 0 < L ^ (m + 10) := Real.rpow_pos_of_pos hLpos _
  have hUpowle : L ^ (m + 10) ≤ U := by simpa [← hUEq] using hU
  have hVpowle : L ^ (m + 10) ≤ V := by simpa [← hUEq] using hV
  have hUpos : 0 < U := lt_of_lt_of_le hVpowpos hUpowle
  have hVpos : 0 < V := lt_of_lt_of_le hVpowpos hVpowle
  have hCpPos : 0 < Cp := by dsimp [Cp]; positivity
  have hRpowpos : 0 < L ^ Cp := Real.rpow_pos_of_pos hLpos Cp
  have hRpowone : 1 ≤ L ^ Cp := by
    apply Real.one_le_rpow (by linarith) (by linarith)
  have hrpos : 0 < r := lt_trans hRpowpos hrlo
  have hHpos : 0 < U * V := mul_pos hUpos hVpos
  have hHbound : 0 < U * V / L ^ Cp := div_pos hHpos hRpowpos
  have hm9leCp : m + 9 ≤ Cp := by rw [hCpEq]; linarith [hm]
  have hm10leCp : m + 10 ≤ Cp := by rw [hCpEq]; linarith [hm]
  have hpowm9 : L ^ (m + 9) ≤ L ^ Cp :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hm9leCp
  have hpowm10 : L ^ (m + 10) ≤ L ^ Cp :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hm10leCp
  have hpow9le10 : L ^ (m + 9) ≤ L ^ (m + 10) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hInvUstrong : 1 / U ≤ 1 / L ^ (m + 10) :=
    one_div_le_one_div_of_le hVpowpos hUpowle
  have hInvVstrong : 1 / V ≤ 1 / L ^ (m + 10) :=
    one_div_le_one_div_of_le hVpowpos hVpowle
  have hInvU : 1 / U ≤ 1 / L ^ (m + 9) :=
    hInvUstrong.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _)
      hpow9le10)
  have hInvV : 1 / V ≤ 1 / L ^ (m + 9) :=
    hInvVstrong.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _)
      hpow9le10)
  have hInvR : 1 / r ≤ 1 / L ^ (m + 9) := by
    have hpowr : L ^ Cp ≤ r := hrlo.le
    exact (one_div_le_one_div_of_le hRpowpos hpowr).trans
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _) hpowm9)
  have hRdiv : r / (U * V) ≤ 1 / L ^ Cp := by
    apply (div_le_iff₀ hHpos).2
    calc
      r ≤ U * V / L ^ Cp := hrhi
      _ = (1 / L ^ Cp) * (U * V) := by ring
  have hcross : r * ell / (U * V) ≤ ell / L ^ Cp := by
    calc
      r * ell / (U * V) = (r / (U * V)) * ell := by ring
      _ ≤ (1 / L ^ Cp) * ell :=
        mul_le_mul_of_nonneg_right hRdiv hell
      _ = ell / L ^ Cp := by ring
  have hcross' : r * ell / (U * V) ≤ 3 / L ^ (m + 9) := by
    have hInvCp : 1 / L ^ Cp ≤ 1 / L ^ (m + 10) :=
      one_div_le_one_div_of_le hVpowpos hpowm10
    calc
      r * ell / (U * V) ≤ ell / L ^ Cp := hcross
      _ ≤ (3 * L) / L ^ Cp :=
        div_le_div_of_nonneg_right hellhi (le_of_lt hRpowpos)
      _ = (3 * L) * (1 / L ^ Cp) := by ring
      _ ≤ (3 * L) * (1 / L ^ (m + 10)) :=
        mul_le_mul_of_nonneg_left hInvCp (by positivity)
      _ = (3 * L) / L ^ (m + 10) := by ring
      _ = 3 / L ^ (m + 9) := by
        have hpow : L ^ (m + 10) = L ^ (m + 9) * L := by
          calc
            L ^ (m + 10) = L ^ ((m + 9) + 1) := by congr 1 <;> ring
            _ = L ^ (m + 9) * L ^ (1 : ℝ) := Real.rpow_add hLpos _ _
            _ = L ^ (m + 9) * L := by rw [Real.rpow_one]
        rw [hpow]
        field_simp
  have hlogterm : ell / U ≤ 3 / L ^ (m + 9) := by
    calc
      ell / U = ell * (1 / U) := by ring
      _ ≤ (3 * L) * (1 / U) :=
        mul_le_mul_of_nonneg_right hellhi (by positivity)
      _ ≤ (3 * L) * (1 / L ^ (m + 10)) :=
        mul_le_mul_of_nonneg_left hInvUstrong (by positivity)
      _ = 3 / L ^ (m + 9) := by
        have hpow : L ^ (m + 10) = L ^ (m + 9) * L := by
          calc
            L ^ (m + 10) = L ^ ((m + 9) + 1) := by congr 1 <;> ring
            _ = L ^ (m + 9) * L ^ (1 : ℝ) := Real.rpow_add hLpos _ _
            _ = L ^ (m + 9) * L := by rw [Real.rpow_one]
        rw [div_eq_mul_inv]
        rw [hpow]
        field_simp
  let B : ℝ := 2 / V + 1 / r + ell / U + r * ell / (U * V)
  have hB : B ≤ 9 / L ^ (m + 9) := by
    dsimp [B]
    have h1 : 2 / V ≤ 2 / L ^ (m + 9) := by
      calc
        2 / V = 2 * (1 / V) := by ring
        _ ≤ 2 * (1 / L ^ (m + 9)) :=
          mul_le_mul_of_nonneg_left hInvV (by norm_num)
        _ = 2 / L ^ (m + 9) := by ring
    have h2 : 1 / r ≤ 1 / L ^ (m + 9) := hInvR
    calc
      2 / V + 1 / r + ell / U + r * ell / (U * V) ≤
          2 / L ^ (m + 9) + 1 / L ^ (m + 9) +
            3 / L ^ (m + 9) + 3 / L ^ (m + 9) :=
        add_le_add (add_le_add (add_le_add h1 h2) hlogterm) hcross'
      _ = 9 / L ^ (m + 9) := by ring
  have hL9 : 9 ≤ L ^ (9 : ℝ) := by
    have hpow : L = L ^ (1 : ℝ) := by rw [Real.rpow_one]
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (by norm_num : (1 : ℝ) ≤ 9)
    rw [← hpow] at h
    linarith
  have hBgoal : B ≤ 1 / L ^ m := by
    have hrecip : 9 / L ^ (9 : ℝ) ≤ 1 := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)).2
      nlinarith [hL9]
    calc
      B ≤ 9 / L ^ (m + 9) := hB
      _ = (1 / L ^ m) * (9 / L ^ (9 : ℝ)) := by
        rw [Real.rpow_add hLpos m 9]
        field_simp
      _ ≤ (1 / L ^ m) * 1 :=
        mul_le_mul_of_nonneg_left hrecip (by positivity)
      _ = 1 / L ^ m := by ring
  have hpowC : L ^ C * L ^ C = L ^ (2 * C) := by
    calc
      L ^ C * L ^ C = L ^ (C + C) := (Real.rpow_add hLpos C C).symm
      _ = L ^ (2 * C) := by congr 1 <;> ring
  have hfactor :
      (L ^ C / U) * (L ^ C / V) *
        (U + (1 + V / r) * (U + r * ell)) =
          L ^ (2 * C) * B := by
    calc
      (L ^ C / U) * (L ^ C / V) *
          (U + (1 + V / r) * (U + r * ell)) =
          (L ^ C * L ^ C) *
            (2 / V + 1 / r + ell / U + r * ell / (U * V)) := by
              field_simp [ne_of_gt hUpos, ne_of_gt hVpos, ne_of_gt hrpos]
              ring
      _ = L ^ (2 * C) * B := by rw [hpowC]
  have hpowm : L ^ m = L ^ (2 * C) * L ^ (2 * A) := by
    rw [show m = 2 * C + 2 * A by rfl, Real.rpow_add hLpos]
  have hlast : L ^ (2 * C) * (1 / L ^ m) = L ^ (-2 * A) := by
    rw [hpowm]
    rw [show -2 * A = -(2 * A) by ring]
    rw [Real.rpow_neg (le_of_lt hLpos) (2 * A)]
    field_simp
  calc
    (L ^ C / U) * (L ^ C / V) *
        (U + (1 + V / r) * (U + r * ell)) = L ^ (2 * C) * B := hfactor
    _ ≤ L ^ (2 * C) * (1 / L ^ m) :=
      mul_le_mul_of_nonneg_left hBgoal (by positivity)
    _ = L ^ (-2 * A) := hlast

end Erdos821.P5Minor

namespace Erdos821.P5Core

open Erdos821.Blueprint.Analytic

theorem minorArcTask_proof : MinorArcTask := by
  intro hbil C δ A hC hδ hA
  obtain ⟨K₀, hK₀, hbil⟩ := hbil 2 (by norm_num)
  let Cp : ℝ := 4 * C + 4 * A + 20
  let Carc : ℝ := C + Cp + 1
  have hCpPos : 0 < Cp := by dsimp [Cp]; positivity
  have hCarcPos : 0 < Carc := by dsimp [Carc]; positivity
  have hCpHalf : Cp / 2 = 2 * C + 2 * A + 10 := by dsimp [Cp]; ring
  have hExpAbsorb := Erdos821.P5Minor.exp_log_dominates δ (Cp / 2) hδ
  have hXevent : ∀ᶠ x : ℝ in atTop, Real.exp 9 ≤ x :=
    Filter.eventually_ge_atTop (Real.exp 9)
  refine ⟨Carc, K₀, hCarcPos, hK₀, ?_⟩
  filter_upwards [hExpAbsorb, hXevent] with x hExp hx
  intro U V θ k s t a b hUexp hVexp hUV hk hkbound hs ht hsa hsb harc
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 9) hx
  have hL : 9 ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos 9) hx
    simpa [L, Real.log_exp] using hlog
  have hLpos : 0 < L x := by linarith
  have hLone : 1 ≤ L x := by linarith
  have hCpNonneg : 0 ≤ Cp := le_of_lt hCpPos
  have hLpPos : 0 < L x ^ Cp := Real.rpow_pos_of_pos hLpos Cp
  have hLpOne : 1 ≤ L x ^ Cp := Real.one_le_rpow hLone hCpNonneg
  have hPowHalf : L x ^ (2 * C + 2 * A + 10) ≤
      Real.exp (L x ^ δ) := by
    simpa [hCpHalf] using hExp
  have hUlow : L x ^ (2 * C + 2 * A + 10) ≤ U :=
    hPowHalf.trans hUexp
  have hVlow : L x ^ (2 * C + 2 * A + 10) ≤ V :=
    hPowHalf.trans hVexp
  have hLδone : 1 ≤ L x ^ δ := Real.one_le_rpow hLone hδ.le
  have hexpOne : 1 ≤ Real.exp (L x ^ δ) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hUone : 1 ≤ U := hexpOne.trans hUexp
  have hVone : 1 ≤ V := hexpOne.trans hVexp
  have hUpos : 0 < U := lt_of_lt_of_le (by norm_num) hUone
  have hVpos : 0 < V := lt_of_lt_of_le (by norm_num) hVone
  let H : ℝ := U * V
  have hHpos : 0 < H := by dsimp [H]; exact mul_pos hUpos hVpos
  have hPowSplit : L x ^ Cp =
      L x ^ (Cp / 2) * L x ^ (Cp / 2) := by
    calc
      L x ^ Cp = L x ^ (Cp / 2 + Cp / 2) := by congr 1 <;> ring
      _ = L x ^ (Cp / 2) * L x ^ (Cp / 2) :=
        Real.rpow_add hLpos _ _
  have hProductLow : L x ^ Cp ≤ H := by
    calc
      L x ^ Cp = L x ^ (Cp / 2) * L x ^ (Cp / 2) := hPowSplit
      _ ≤ U * V := by
        apply mul_le_mul
        · simpa [hCpHalf] using hUlow
        · simpa [hCpHalf] using hVlow
        · positivity
        · positivity
      _ = H := by rfl
  have hArgOne : 1 ≤ H / (L x ^ Cp) := by
    apply (le_div_iff₀ hLpPos).2
    simpa using hProductLow
  let α : ℝ := -(k : ℝ) * θ
  obtain ⟨u, r, β, hrone, hrarg, hcoprime, hphase, hbeta, hbetaSmall⟩ :=
    Erdos821.P5Minor.dirichlet_approximation α (H / (L x ^ Cp)) hArgOne
  have hbetaArc : |β| ≤ L x ^ Cp / H := by
    calc
      |β| ≤ 1 / (H / L x ^ Cp) := hbetaSmall
      _ = L x ^ Cp / H := by field_simp [ne_of_gt hHpos, ne_of_gt hLpPos]
  have hCarcBound : C + Cp ≤ Carc := by dsimp [Carc]; linarith
  have hlarge : L x ^ Cp < (r : ℝ) :=
    Erdos821.P5Minor.large_denominator_of_minor_arc
      C Cp Carc (L x) H θ k u r β hLone hLpos hC.le hCpNonneg
      hCarcBound hHpos hk hkbound hrone hrarg hphase hbetaArc harc
  let ell : ℝ := Real.log (2 * (r : ℝ))
  have hrRealOne : 1 ≤ (r : ℝ) := by exact_mod_cast hrone
  have hellNonneg : 0 ≤ ell := by
    dsimp [ell]
    apply Real.log_nonneg
    nlinarith
  have hrleH : (r : ℝ) ≤ H := by
    have hdiv : H / L x ^ Cp ≤ H := by
      apply (div_le_iff₀ hLpPos).2
      calc
        H = 1 * H := by ring
        _ ≤ L x ^ Cp * H :=
          mul_le_mul_of_nonneg_right hLpOne hHpos.le
        _ = H * L x ^ Cp := by ring
    exact hrarg.trans hdiv
  have hrleXsq : (r : ℝ) ≤ x ^ (2 : ℕ) := by
    calc
      (r : ℝ) ≤ H := hrleH
      _ = U * V := by rfl
      _ ≤ x ^ (2 : ℕ) := hUV
  have hLogArgLe : 2 * (r : ℝ) ≤ 2 * x ^ 2 := by nlinarith
  have hLogMono : Real.log (2 * (r : ℝ)) ≤ Real.log (2 * x ^ 2) :=
    Real.log_le_log (by nlinarith [hrRealOne]) hLogArgLe
  have hLogExpand : Real.log (2 * x ^ 2) = Real.log 2 + 2 * L x := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hxpos.ne'), Real.log_pow]
    simp [L]
  have hLogTwo : Real.log 2 ≤ 1 := by
    calc
      Real.log 2 ≤ (2 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
      _ = 1 := by norm_num
  have hellBound : ell ≤ 3 * L x := by
    dsimp [ell]
    rw [hLogExpand] at hLogMono
    linarith
  have hFactor :=
    Erdos821.P5Minor.bilinear_factor_bound C A (L x) U V (r : ℝ) ell
      hL hLpos hC hA hUlow hVlow (by simpa [Cp] using hlarge)
      (by simpa [H, Cp] using hrarg) hellNonneg hellBound
  have hIntervals : ∀ n ∈ s,
      U ≤ (n : ℝ) ∧ (n : ℝ) ≤ U + (2 : ℝ) * U := by
    intro n hn
    rcases hs n hn with ⟨hnlo, hnhi⟩
    exact ⟨hnlo, by linarith [hUpos]⟩
  have hIntervals' : ∀ n ∈ t,
      V ≤ (n : ℝ) ∧ (n : ℝ) ≤ V + (2 : ℝ) * V := by
    intro n hn
    rcases ht n hn with ⟨hnlo, hnhi⟩
    exact ⟨hnlo, by linarith [hVpos]⟩
  have hBilinear :=
    hbil U V U V α β u r s t a b hUone hVone hrone hcoprime hphase hbeta
      hIntervals hIntervals'
  have hsa0 : 0 ≤ (∑ n ∈ s, ‖a n‖ ^ 2) := by
    apply Finset.sum_nonneg
    intro n hn
    positivity
  have hsb0 : 0 ≤ (∑ n ∈ t, ‖b n‖ ^ 2) := by
    apply Finset.sum_nonneg
    intro n hn
    positivity
  let S : ℝ := U + (1 + V / (r : ℝ)) * (U + (r : ℝ) * ell)
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    positivity
  let T : ℝ :=
    Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) *
      Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2) * Real.sqrt S
  have hTnonneg : 0 ≤ T := by positivity [T]
  have hTargetNonneg : 0 ≤ (L x) ^ (-A) :=
    Real.rpow_nonneg (le_of_lt hLpos) _
  have hTargetSq : (L x ^ (-A)) ^ 2 = (L x) ^ (-2 * A) := by
    rw [pow_two]
    calc
      L x ^ (-A) * L x ^ (-A) = L x ^ ((-A) + (-A)) :=
        (Real.rpow_add hLpos (-A) (-A)).symm
      _ = L x ^ (-2 * A) := by congr 1 <;> ring
  have hTle : T ≤ (L x) ^ (-A) := by
    apply (sq_le_sq₀ hTnonneg hTargetNonneg).1
    have hTidentity : T ^ 2 =
        (∑ n ∈ s, ‖a n‖ ^ 2) * (∑ n ∈ t, ‖b n‖ ^ 2) * S := by
      dsimp [T]
      rw [show (Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) *
          Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2) * Real.sqrt S) ^ 2 =
          (Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2)) ^ 2 *
            (Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2)) ^ 2 * (Real.sqrt S) ^ 2 by ring,
        Real.sq_sqrt hsa0, Real.sq_sqrt hsb0, Real.sq_sqrt hSnonneg]
    calc
      T ^ 2 = (∑ n ∈ s, ‖a n‖ ^ 2) *
          (∑ n ∈ t, ‖b n‖ ^ 2) * S := hTidentity
      _ ≤ (L x ^ C / U) * (L x ^ C / V) * S := by
        apply mul_le_mul_of_nonneg_right
        exact mul_le_mul hsa hsb hsb0 (by positivity)
        exact hSnonneg
      _ ≤ (L x) ^ (-2 * A) := hFactor
      _ = (L x ^ (-A)) ^ 2 := hTargetSq.symm
  calc
    ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * e (α * n * v)‖ ≤ K₀ * T := by
      simpa [T, mul_assoc] using hBilinear
    _ ≤ K₀ * (L x) ^ (-A) :=
      mul_le_mul_of_nonneg_left hTle hK₀.le

end Erdos821.P5Core

example : Erdos821.P5Core.MinorArcTask :=
  @Erdos821.P5Core.minorArcTask_proof

end
end

-- Source module Erdos821.P5.SmoothCellCancellation
section
noncomputable section
open scoped BigOperators Classical
open Filter MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- Complete cancellation on one actual smooth comparison cell, conditional
only on the assigned Fourier, minor adapter, marked energy and square tasks.
Square costs precede the minor saving and Carc; energy and discrepancy are
chosen afterwards. No bound on the number of patterns is used. -/
theorem eventual_smooth_comparison_cell_cancellation
    (hfourier : FourierArcTask) (hadapter : ComparisonMinorArcAdapterTask)
    (henergy : MarkedEndpointEnergyTask) (hsquare : SmoothEndpointSquareTask)
    (P : Geometry) (m : ℕ) (D C Cv τ η lo hi hexp : ℝ)
    (hD : 0 < D) (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi) (hh : 0 < hexp) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups) (J Q : ℕ) (ν : Pattern G.graph J P.ell m)
          (block : G.graph.BigGroup → Bool) (j : ℤ × ℤ)
          (χA χB : CharacterIndex Q) (z : SharedDraw ν)
          (E H : Endpoint) (Z a₁ a₂ v : ℝ) (k : ℤ),
          Admissible P x G →
          (∀ side : Bool, ∃ g : G.graph.BigGroup,
            block g = side ∧ (ν.changed g.val).Nonempty) →
          j ∈ comparisonCells ν block (L x ^ (-hexp)) →
          EndpointBound x C τ η E → EndpointBound x C τ η H →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
          x * L x ^ (-C) ≤ Z → Z ≤ x * L x ^ C →
          |a₁| ≤ L x ^ C → |v| ≤ L x ^ Cv → discrepancy x B E.alpha →
          ‖smoothComparisonCellCorrelation ν block (L x ^ (-hexp)) j χA χB
            x (Z * comparisonJointScale (L x ^ (-hexp)) j) a₁ a₂ v lo hi hlo hhi E H k‖ ≤
            K * L x ^ (-D) := by
  obtain ⟨C₂, Ks, hC₂, hKs, hsq⟩ := hsquare P m C τ η lo hi hC hlo hhi
  obtain ⟨Carc, Km, hCarc, hKm, hminor⟩ := eventual_comparison_finite_minor_arcs
    hadapter minorArcTask_proof P m C (D + C₂) hexp hC (by linarith) hh
  let Ae := 2 * D + 4 * Carc + C₂
  have hAe : 0 < Ae := by dsimp only [Ae]; positivity
  obtain ⟨B, Ke, hB, hKe, hmajor⟩ := eventual_comparison_major_arc_energy henergy
    P m C Cv τ η lo hi hexp Carc Ae hC hlo hhi hh hCarc hAe
  refine ⟨B, Km * Ks + 4 * Real.sqrt (Ke * Ks), hB, by positivity, ?_⟩
  filter_upwards [hsq, hminor, hmajor,
    eventual_comparison_arc_scales P m hexp Carc hh hCarc,
    eventual_comparisonY_range P m hexp C (0.01 : ℝ) hh (by norm_num),
    eventual_comparison_double_cell_width hexp hh,
    eventual_comparison_shift_margin C lo hlo] with x hsq hminor hmajor hscale hYr hwidth hmargin
  intro G J Q ν block j χA χB z E H Z a₁ a₂ v k hG hne hj hE hH hk hkb hZlo hZhi ha hv hdisc
  let Y := Z * comparisonJointScale (L x ^ (-hexp)) j
  let centers := rationalArcCenters ⌊L x ^ Carc⌋₊
  let Δ := L x ^ Carc / comparisonJointScale (L x ^ (-hexp)) j
  obtain ⟨hZ, hk8⟩ := hmargin Z k hZlo hkb
  have hY : 0 < Y := mul_pos hZ (comparisonJointScale_pos _ _)
  have hL : 0 < L x := by linarith [hscale.2.1]
  have hsc := hscale.2.2 G J P.ell ν block j hG hne hj
  have hr := hYr G J P.ell ν block j Z hG hne hj hZlo hZhi
  norm_num only at hr
  have hsa := (hsq G J Q ν block (L x ^ (-hexp)) j.2 χB E Y a₁ v hlo hhi hG hE
    (by norm_num only; exact hr.1) (by norm_num only; exact hr.2)).1
  have hsb := (hsq G J Q ν block (L x ^ (-hexp)) j.1 χA H Y a₂ v hlo hhi hG hH
    (by norm_num only; exact hr.1) (by norm_num only; exact hr.2)).2
  have hbound := smoothComparisonCellCorrelation_arc_bound hfourier ν block _ hwidth.1 hwidth.2
    j χA χB z x Z a₁ a₂ v lo hi E H k hlo hhi hZ hk8 hG centers Δ
    (Ks * Y * L x ^ C₂) (Ks * Y * L x ^ C₂)
    (Ke * Y * L x ^ (-Ae)) (Km * L x ^ (-(D + C₂)))
    hsc.1.le (by positivity) (by positivity) (by positivity) (by positivity) hsa hsb
    (fun θ hθ haway => hminor G J P.ell Q ν block j χA χB a₁ a₂ v k θ
      hG hne hj hk hkb hθ haway)
    (fun c hc => hmajor G J Q ν block j χB E Z a₁ v hG hne hj hE hZlo hZhi ha hv hdisc c hc)
  exact hbound.trans (comparison_arc_log_bound Y (L x) D C₂ Carc Ks Ke Km
    (centers.card : ℝ) hY hL hKs.le hKe.le hsc.2.2.2.2)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SmoothCellIntegrability
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem smooth_comparison_cell_integrable
    {P : Geometry} {G : PrimeGroups} {J m Q : ℕ}
    (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
    (h : ℝ) (j : ℤ × ℤ) (χA χB : CharacterIndex Q)
    (x Y a₁ a₂ lo hi : ℝ) (hlo : 0 < lo) (hhi : lo < hi)
    (E H : Endpoint) (k : ℤ) (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α) :
    Integrable (fun ξ => α ξ * smoothComparisonCellCorrelation ν block h j χA χB
      x Y a₁ a₂ (mellinFrequency ξ) lo hi hlo hhi E H k) := by
  let c := fun u : FreeDraw ν => (freeDrawLaw ν u : ℂ) *
    star (charValue χA (comparisonFreeProduct ν block false u)) *
    star (charValue χB (comparisonFreeProduct ν block true u))
  let f := fun (u : FreeDraw ν) (n : ℕ) (ξ : Fin 1 → ℝ) =>
    smoothComparisonTerm G x Y (comparisonCellScale h j.1) (comparisonCellScale h j.2)
      a₁ a₂ (mellinFrequency ξ) lo hi hlo hhi E H
      (comparisonMarkedEndpoint ν block true h j.2 χB)
      (comparisonMarkedEndpoint ν block false h j.1 χA) n
      ((n : ℤ) + k * (freeDrawProduct ν u : ℤ)).toNat
      (comparisonFreeProduct ν block false u) (comparisonFreeProduct ν block true u)
  have hiF (u : FreeDraw ν) (n : ℕ) : Integrable (fun ξ => α ξ * f u n ξ) :=
    smoothComparisonTerm_integrable G x Y _ _ a₁ a₂ lo hi hlo hhi E H _ _ n _ _ _ α hα
  have hsum := integrable_finsetSum
    (Finset.univ.filter (fun u : FreeDraw ν => comparisonCellPair ν block h u = j))
    (fun u hu => (integrable_finsetSum (comparisonCommonRoots lo hi Y)
      (fun n hn => hiF u n)).const_mul (c u))
  convert hsum using 1
  funext ξ
  unfold smoothComparisonCellCorrelation
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro n hn
  dsimp only [c, f]
  ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.SmoothComparisonSeparation
section
noncomputable section
open scoped BigOperators Classical
open Filter MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- Quantitative smooth endpoint separation with all cell-width and signed
shift gates discharged eventually. Its fixed frequency/mass costs precede
the requested tail saving and the lift depth. -/
theorem comparison_smooth_cutoff_separation (hsep : Blueprint.FourierSeparation)
    (C lo hi hexp : ℝ) (bounds : ℕ → ℝ)
    (hC : 0 < C) (hlo : 0 < lo) (hhi : lo < hi) (hh : 0 < hexp)
    (hb : ∀ j, 0 ≤ bounds j) :
    ∃ Cf K : ℝ, 0 < Cf ∧ 0 < K ∧
      ∀ A : ℝ, 0 < A → ∃ KA : ℝ, 0 < KA ∧
        ∀ᶠ x : ℝ in atTop, ∀ Ψ : ℝ → ℂ,
          CutoffBound x C lo hi Ψ bounds →
          ∃ α : (Fin 1 → ℝ) → ℂ,
            Integrable α ∧ (∫ ξ, ‖α ξ‖) ≤ L x ^ K ∧
            (∫ ξ in {ξ : Fin 1 → ℝ | L x ^ Cf < ‖ξ‖}, ‖α ξ‖) ≤ KA * L x ^ (-A) ∧
            ∀ (P : Geometry) (G : PrimeGroups) (J m Q : ℕ)
              (ν : Pattern G.graph J P.ell m) (block : G.graph.BigGroup → Bool)
              (j : ℤ × ℤ) (χA χB : CharacterIndex Q) (z : SharedDraw ν)
              (Z a₁ a₂ : ℝ) (E H : Endpoint) (k : ℤ),
              x * L x ^ (-C) ≤ Z → |(k : ℝ)| ≤ L x ^ C →
              comparisonCellCorrelation ν block (L x ^ (-hexp)) j χA χB x Z a₁ a₂ E H Ψ k
                (fun u => cutoffRoots lo hi Z (freeDrawProduct ν u)) =
                ∫ ξ, α ξ * smoothComparisonCellCorrelation ν block (L x ^ (-hexp)) j χA χB
                  x (Z * comparisonJointScale (L x ^ (-hexp)) j) a₁ a₂ (mellinFrequency ξ)
                  lo hi hlo hhi E H k := by
  obtain ⟨Cf, K, hCf, hK, hsepA⟩ := mellinCutoffTask_proof hsep C lo hi bounds hC hlo hhi hb
  refine ⟨Cf, K, hCf, hK, ?_⟩
  intro A hA
  obtain ⟨KA, hKA, hcut⟩ := hsepA A hA
  refine ⟨KA, hKA, ?_⟩
  filter_upwards [hcut, eventual_comparison_double_cell_width hexp hh,
    eventual_comparison_shift_margin C lo hlo] with x hx hwidth hmargin
  intro Ψ hΨ
  obtain ⟨α, hα, hmass, hrep, htail⟩ := hx Ψ hΨ
  refine ⟨α, hα, hmass, htail, ?_⟩
  intro P G J m Q ν block j χA χB z Z a₁ a₂ E H k hZ hk
  obtain ⟨hZpos, hk8⟩ := hmargin Z k hZ hk
  exact comparisonCellCorrelation_eq_smooth_integral ν block _ hwidth.1 hwidth.2 j χA χB z
    x Z a₁ a₂ lo hi E H Ψ k hlo hhi hZpos hk8 hΨ.2.1 α hα hrep

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MellinFamilySum
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

def gatedFamilySum {F : FixedData} {G : Blueprint.Graph.PrimeGroups} {J m : ℕ}
    (B : Family F G J m) (k : ℤ) (ζ : ℝ) (S T : Finset ℤ)
    (f g : ℤ → ℂ) (weight : ℤ → ℕ → ℂ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v)) : ℂ :=
  ∑ v : Fin B.count, ∑ u : FreeDraw (B.pattern v), (freeDrawLaw (B.pattern v) u : ℂ) *
    ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
      gatedPatternTerm (B.model k ζ) (B.pattern v) (assembleAux (B.pattern v) u (unused v))
        T f g weight n a b

theorem gatedPatternTerm_aux_ext {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (ν : Pattern G J F.ell m) (u u' : G.Aux J)
    (T : Finset ℤ) (f g : ℤ → ℂ) (weight : ℤ → ℕ → ℂ)
    (n : ℤ) (a b : A.Labels) (hu : ∀ g i, i ∈ ν.changed g → u g i = u' g i) :
    gatedPatternTerm A ν u T f g weight n a b =
      gatedPatternTerm A ν u' T f g weight n a b := by
  have ht : patternTarget A ν u n a = patternTarget A ν u' n a := by
    rw [patternTarget, patternTarget, pattern_D_aux_ext ν a u u' hu]
  unfold gatedPatternTerm
  rw [pattern_D_aux_ext ν a u u' hu, ht,
    physicalPatternBody_aux_ext A ν u u' n (patternTarget A ν u' n a) a b hu]

/-- The unweighted family sum is the actual graph pairing. The unused
auxiliary coordinates may be filled by any shared draws. -/
theorem gatedFamilySum_eq_pairing {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ X : ℝ) (T : Finset ℤ)
    (f g : ℤ → ℂ) (hV : ∀ g, G.V g ≠ 0)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v)) :
    gatedFamilySum B k ζ (dyad X) T f g (fun _ _ => 1) unused =
      (B.model k ζ).pairing X (T.product Finset.univ) f (fun z => g z.1) := by
  rw [pairing_shift_expansion (B.model k ζ) hV X T f g]
  simp only [show (B.model k ζ).pattern = B.pattern from rfl]
  unfold gatedFamilySum
  simp_rw [Finset.mul_sum]
  let H := fun v u n => ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
    (freeDrawLaw (B.pattern v) u : ℂ) *
      gatedPatternTerm (B.model k ζ) (B.pattern v) (assembleAux (B.pattern v) u (unused v))
        T f g (fun _ _ => 1) n a b
  have hswap : (∑ v : Fin B.count, ∑ u : FreeDraw (B.pattern v), ∑ n ∈ dyad X, H v u n) =
      ∑ n ∈ dyad X, ∑ v : Fin B.count, ∑ u : FreeDraw (B.pattern v), H v u n := by
    calc
      _ = ∑ v : Fin B.count, ∑ n ∈ dyad X, ∑ u : FreeDraw (B.pattern v), H v u n :=
        Finset.sum_congr rfl (fun v hv => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hswap]
  dsimp only [H]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [gatedPatternTerm_aux_ext (B.model k ζ) (B.pattern v)
    (assembleAux (B.pattern v) u (unused v))
    (assembleAux (B.pattern v) u (unusedAuxDraw (B.pattern v) hV)) T f g
    (fun _ _ => 1) n a b (fun g i hi => by
      rw [assembleAux_free (B.pattern v) u (unused v) g ⟨i, hi⟩,
        assembleAux_free (B.pattern v) u (unusedAuxDraw (B.pattern v) hV) g ⟨i, hi⟩])]
  unfold gatedPatternTerm
  dsimp only [Family.model]
  simp only [one_mul, mul_assoc]
  rfl

theorem integrable_family_sum {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (S : Finset ℤ)
    (H : (v : Fin B.count) → FreeDraw (B.pattern v) → ℤ →
      G.Labels (J + F.ell) → G.Labels (J + F.ell) → (Fin 1 → ℝ) → ℂ)
    (hH : ∀ v u n, n ∈ S → ∀ a b, Integrable (H v u n a b)) :
    Integrable (fun ξ => ∑ v : Fin B.count, ∑ u : FreeDraw (B.pattern v),
      (freeDrawLaw (B.pattern v) u : ℂ) *
      ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell), H v u n a b ξ) := by
  apply integrable_finsetSum
  intro v hv
  apply integrable_finsetSum
  intro u hu
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro n hn
  apply integrable_finsetSum
  intro a ha
  exact integrable_finsetSum _ (fun b hb => hH v u n hn a b)

theorem integral_family_sum {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (S : Finset ℤ)
    (H : (v : Fin B.count) → FreeDraw (B.pattern v) → ℤ →
      G.Labels (J + F.ell) → G.Labels (J + F.ell) → (Fin 1 → ℝ) → ℂ)
    (hH : ∀ v u n, n ∈ S → ∀ a b, Integrable (H v u n a b)) :
    (∫ ξ, ∑ v : Fin B.count, ∑ u : FreeDraw (B.pattern v),
      (freeDrawLaw (B.pattern v) u : ℂ) *
      ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell), H v u n a b ξ) =
    ∑ v : Fin B.count, ∑ u : FreeDraw (B.pattern v), (freeDrawLaw (B.pattern v) u : ℂ) *
      ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell), ∫ ξ, H v u n a b ξ := by
  have hab v u n hn a : Integrable (fun ξ => ∑ b : G.Labels (J + F.ell), H v u n a b ξ) :=
    integrable_finsetSum _ (fun b hb => hH v u n hn a b)
  have ha v u n hn : Integrable (fun ξ => ∑ a : G.Labels (J + F.ell),
      ∑ b : G.Labels (J + F.ell), H v u n a b ξ) :=
    integrable_finsetSum _ (fun a ha => hab v u n hn a)
  have hn v u : Integrable (fun ξ => ∑ n ∈ S, ∑ a : G.Labels (J + F.ell),
      ∑ b : G.Labels (J + F.ell), H v u n a b ξ) :=
    integrable_finsetSum _ (fun n hn => ha v u n hn)
  have hu v : Integrable (fun ξ => ∑ u : FreeDraw (B.pattern v),
      (freeDrawLaw (B.pattern v) u : ℂ) * ∑ n ∈ S, ∑ a : G.Labels (J + F.ell),
      ∑ b : G.Labels (J + F.ell), H v u n a b ξ) :=
    integrable_finsetSum _ (fun u hu => (hn v u).const_mul _)
  rw [integral_finsetSum _ (fun v hv => hu v)]
  apply Finset.sum_congr rfl
  intro v hv
  rw [integral_finsetSum _ (fun u hu => (hn v u).const_mul _)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [integral_const_mul, integral_finsetSum _ (fun n hn => ha v u n hn)]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn'
  rw [integral_finsetSum _ (fun a ha => hab v u n hn' a)]
  apply Finset.sum_congr rfl
  intro a ha'
  exact integral_finsetSum _ (fun b hb => hH v u n hn' a b)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MellinPairingIntegral
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

/-- Exact finite-family inversion before any estimates or pattern stripping. -/
theorem gatedFamilySum_cutoff_integral {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ X Z : ℝ) (S T : Finset ℤ)
    (f g : ℤ → ℂ) (unused : (v : Fin B.count) → SharedDraw (B.pattern v))
    (hX : X ≠ 0) (hZ : 0 < Z) (hS : ∀ n ∈ S, 0 < (n : ℝ))
    (Ψ : ℝ → ℂ) (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    Integrable (fun ξ => α ξ * (X : ℂ)⁻¹ *
      gatedFamilySum B k (ζ - mellinFrequency ξ) S T
        (mellinPairingSource X Z f (mellinFrequency ξ)) g (fun _ _ => 1) unused) ∧
    gatedFamilySum B k ζ S T f g (harmonicCutoff Ψ Z) unused =
      ∫ ξ, α ξ * (X : ℂ)⁻¹ *
        gatedFamilySum B k (ζ - mellinFrequency ξ) S T
          (mellinPairingSource X Z f (mellinFrequency ξ)) g (fun _ _ => 1) unused := by
  let H := fun v u n a b ξ => α ξ * mellinGatedTerm B k ζ X Z (B.pattern v)
    (assembleAux (B.pattern v) u (unused v)) T f g (mellinFrequency ξ) n a b
  have hH v u n (hn : n ∈ S) a b : Integrable (H v u n a b) :=
    mellin_gated_integrable B k ζ X Z (B.pattern v)
      (assembleAux (B.pattern v) u (unused v)) T f g n a b hX hZ (hS n hn) α hα
  have heq : (fun ξ => α ξ * (X : ℂ)⁻¹ *
      gatedFamilySum B k (ζ - mellinFrequency ξ) S T
        (mellinPairingSource X Z f (mellinFrequency ξ)) g (fun _ _ => 1) unused) =
      (fun ξ => ∑ v : Fin B.count, ∑ u : FreeDraw (B.pattern v),
        (freeDrawLaw (B.pattern v) u : ℂ) *
        ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell), H v u n a b ξ) := by
    funext ξ
    unfold gatedFamilySum
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    dsimp only [H, mellinGatedTerm]
    ring
  constructor
  · rw [heq]
    exact integrable_family_sum B S H hH
  · rw [heq, integral_family_sum B S H hH]
    unfold gatedFamilySum
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro u hu
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    exact gated_cutoff_eq_mellin_integral B k ζ X Z (B.pattern v)
      (assembleAux (B.pattern v) u (unused v)) T f g n a b hX hZ (hS n hn) Ψ α hrep

/-- The cutoff-bearing physical lift on a dyad is an integral of actual P3
pairings, with every product dependence inside the shifted model. -/
theorem dyadic_cutoff_eq_pairing_integral {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ X Z : ℝ) (T : Finset ℤ)
    (f g : ℤ → ℂ) (unused : (v : Fin B.count) → SharedDraw (B.pattern v))
    (hV : ∀ g, G.V g ≠ 0) (hX : 0 < X) (hZ : 0 < Z)
    (Ψ : ℝ → ℂ) (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    Integrable (fun ξ => α ξ * (X : ℂ)⁻¹ *
      (B.model k (ζ - mellinFrequency ξ)).pairing X (T.product Finset.univ)
        (mellinPairingSource X Z f (mellinFrequency ξ)) (fun z => g z.1)) ∧
    gatedFamilySum B k ζ (dyad X) T f g (harmonicCutoff Ψ Z) unused =
      ∫ ξ, α ξ * (X : ℂ)⁻¹ *
        (B.model k (ζ - mellinFrequency ξ)).pairing X (T.product Finset.univ)
          (mellinPairingSource X Z f (mellinFrequency ξ)) (fun z => g z.1) := by
  have hS : ∀ n ∈ dyad X, 0 < (n : ℝ) := by
    intro n hn
    exact hX.trans_le ((Int.ceil_le.mp (Finset.mem_Ico.mp hn).1))
  have h := gatedFamilySum_cutoff_integral B k ζ X Z (dyad X) T f g unused
    hX.ne' hZ hS Ψ α hα hrep
  simp_rw [gatedFamilySum_eq_pairing B k _ X T _ g hV unused] at h
  exact h

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FullMellinLift
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem fullResidualLift_eq_gatedFamilySum {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (x Y Z a₁ a₂ : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v)) :
    fullResidualLift B x Y Z a₁ a₂ E H Ψ k ζ unused =
      gatedFamilySum B k ζ (positiveRoots Y) (positiveRoots Y)
        (liftedEndpoint (B.model k ζ) x E (-a₁)) (liftedEndpoint (B.model k ζ) x H a₂)
        (harmonicCutoff Ψ Z) unused := rfl

/-- Exact inversion of the full lift on its original finite positive-root
sets. Dyadic partitioning may now be performed on this finite family. -/
theorem fullResidualLift_mellin_integral {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Blueprint.Graph.Family P.graph G.graph J m) (x Y X Z a₁ a₂ : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v))
    (hX : X ≠ 0) (hZ : 0 < Z) (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    Integrable (fun ξ => α ξ * (X : ℂ)⁻¹ *
      gatedFamilySum B k (ζ - mellinFrequency ξ) (positiveRoots Y) (positiveRoots Y)
        (mellinPairingSource X Z (liftedEndpoint (B.model k ζ) x E (-a₁)) (mellinFrequency ξ))
        (liftedEndpoint (B.model k ζ) x H a₂) (fun _ _ => 1) unused) ∧
    fullResidualLift B x Y Z a₁ a₂ E H Ψ k ζ unused =
      ∫ ξ, α ξ * (X : ℂ)⁻¹ *
        gatedFamilySum B k (ζ - mellinFrequency ξ) (positiveRoots Y) (positiveRoots Y)
          (mellinPairingSource X Z (liftedEndpoint (B.model k ζ) x E (-a₁)) (mellinFrequency ξ))
          (liftedEndpoint (B.model k ζ) x H a₂) (fun _ _ => 1) unused := by
  rw [fullResidualLift_eq_gatedFamilySum]
  exact gatedFamilySum_cutoff_integral B k ζ X Z (positiveRoots Y) (positiveRoots Y)
    (liftedEndpoint (B.model k ζ) x E (-a₁)) (liftedEndpoint (B.model k ζ) x H a₂) unused
    hX hZ (fun n hn => by exact_mod_cast ((mem_positiveRoots Y n).mp hn).1) Ψ α hα hrep

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointSupport
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem endpoint_eq_zero_of_groupFreePart_lt_lo (G : PrimeGroups) (x : ℝ)
    (E : Endpoint) (n : ℕ) (h : (groupFreePart G n : ℝ) < E.lo) :
    endpoint G x E n = 0 := by
  unfold endpoint
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro r hr
  have hpR : (p : ℝ) ≤ groupFreePart G n := by exact_mod_cast (Finset.mem_Icc.mp hp).2
  have hlo : ¬ E.lo ≤ (p : ℝ) := not_le.mpr (hpR.trans_lt h)
  simp only [hlo, false_and, and_false, ite_false]

/-- A positive endpoint root must be at least the lower prime-factor scale. -/
theorem endpoint_eq_zero_of_lt_lo (G : PrimeGroups) (x : ℝ) (E : Endpoint)
    (n : ℕ) (hn : 0 < n) (hlo : (n : ℝ) < E.lo) : endpoint G x E n = 0 := by
  apply endpoint_eq_zero_of_groupFreePart_lt_lo
  have hle : groupFreePart G n ≤ n := Nat.le_of_dvd hn (groupFreePart_dvd G n)
  exact (by exact_mod_cast hle : (groupFreePart G n : ℝ) ≤ n).trans_lt hlo

theorem liftedEndpoint_eq_zero_of_lt_lo {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m) (x : ℝ) (E : Endpoint) (t : ℝ)
    (n : ℤ) (hn : 0 < n) (hlo : (n : ℝ) < E.lo) : liftedEndpoint A x E t n = 0 := by
  have hnN : 0 < n.toNat := by omega
  have hcast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hloN : (n.toNat : ℝ) < E.lo := by
    rwa [hcast]
  simp only [liftedEndpoint, endpoint_eq_zero_of_lt_lo G x E n.toNat hnN hloN,
    mul_zero, zero_mul]

theorem liftedEndpoint_eq_zero_below_scale {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (A : Blueprint.Graph.Model P.graph G.graph J m) (x C τ η : ℝ) (E : Endpoint)
    (hE : EndpointBound x C τ η E) (t : ℝ) (n : ℤ)
    (hn : 0 < n) (hlo : (n : ℝ) < x ^ τ) : liftedEndpoint A x E t n = 0 := by
  exact liftedEndpoint_eq_zero_of_lt_lo A x E t n hn
    (hlo.trans_le hE.2.2.2.2.2.2.2.2.1)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EdgePropagation
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T

def edgeList {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (a : G.Labels (J + ell)) (u : G.Aux J) : G.Labels J :=
  fun g i => if i ∈ ν.changed g then u g i else a g (ν.slot i)

theorem pattern_D_eq_listProduct {G : Blueprint.Graph.PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (a : G.Labels (J + ell)) (u : G.Aux J) :
    ν.D a u = listProduct G (edgeList ν a u) := by
  unfold Pattern.D listProduct edgeList
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> rfl

/-- Polylogarithmic shifts times a fixed-depth edge product are subpower,
uniformly in the family, frequency, probe count and selected slots. -/
theorem eventual_edge_displacement_le (P : Geometry) (J : ℕ) (C γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ L x ∧
      ∀ (G : Blueprint.Analytic.PrimeGroups), Admissible P x G →
        ∀ (ell m : ℕ) (ν : Pattern G.graph J ell m) (a : G.graph.Labels (J + ell))
          (u : G.graph.Aux J) (k : ℤ), |(k : ℝ)| ≤ L x ^ C →
          |(k : ℝ)| * (ν.D a u : ℝ) ≤ x ^ γ := by
  filter_upwards [eventual_listProduct_le P J (γ / 2) (by linarith),
    eventual_constant_log_power_le_power (γ / 2) C 1 (by linarith)] with x hlist hlog
  refine ⟨hlog.1, hlist.1, ?_⟩
  intro G hG ell m ν a u k hk
  have hD : (ν.D a u : ℝ) ≤ x ^ (γ / 2) := by
    rw [pattern_D_eq_listProduct]
    exact hlist.2 G hG (edgeList ν a u)
  have hpow : x ^ (γ / 2) * x ^ (γ / 2) = x ^ γ := by
    rw [← Real.rpow_add (by linarith : 0 < x)]
    congr 1
    ring
  calc
    _ ≤ L x ^ C * x ^ (γ / 2) :=
      mul_le_mul hk hD (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
    _ ≤ x ^ (γ / 2) * x ^ (γ / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hlog.1) _)
      simpa only [one_mul] using hlog.2.2
    _ = _ := hpow

theorem physicalRaw_eq_zero_of_far {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (Δ : ℝ)
    (hD : ∀ v a u, |(A.k : ℝ)| * ((A.pattern v).D a u : ℝ) ≤ Δ)
    (absolute : Bool) (n n' : ℤ) (a b : A.Labels) (hfar : Δ < |(n' : ℝ) - n|) :
    A.physicalRaw absolute (n, a) (n', b) = 0 := by
  have hshift (v : Fin A.patternCount) (u : G.Aux J) :
      n' ≠ n + A.k * ((A.pattern v).D a u : ℤ) := by
    intro hs
    have hsR : (n' : ℝ) - n = (A.k : ℝ) * ((A.pattern v).D a u : ℝ) := by
      rw [hs]
      push_cast
      ring
    have h := hD v a u
    have habsD : |((A.pattern v).D a u : ℝ)| = ((A.pattern v).D a u : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [hsR, abs_mul, habsD] at hfar
    exact (not_lt_of_ge h) hfar
  unfold Model.physicalRaw
  by_cases hp : G.physical (J + F.ell) n a ∧ G.physical (J + F.ell) n' b
  · simp only [hp, true_and, ite_true]
    apply Finset.sum_eq_zero
    intro v hv
    apply Finset.sum_eq_zero
    intro u hu
    simp only [hshift v u, and_false, ite_false]
  · simp only [hp, ite_false]

theorem physicalKernel_eq_zero_of_far {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (Δ : ℝ)
    (hD : ∀ v a u, |(A.k : ℝ)| * ((A.pattern v).D a u : ℝ) ≤ Δ)
    (absolute : Bool) (n n' : ℤ) (a b : A.Labels) (hfar : Δ < |(n' : ℝ) - n|) :
    A.physicalKernel absolute (n, a) (n', b) = 0 := by
  unfold Model.physicalKernel
  simp_rw [physicalRaw_eq_zero_of_far A Δ hD absolute n n' _ _ hfar]
  simp

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparableTargets
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

def comparableRoots (X : ℝ) : Finset ℤ := Finset.Ico ⌈X / 2⌉ ⌈4 * X⌉

theorem mem_comparableRoots (X : ℝ) (n : ℤ) :
    n ∈ comparableRoots X ↔ X / 2 ≤ (n : ℝ) ∧ (n : ℝ) < 4 * X := by
  simp only [comparableRoots, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

theorem mem_graph_dyad (X : ℝ) (n : ℤ) :
    n ∈ dyad X ↔ X ≤ (n : ℝ) ∧ (n : ℝ) < 2 * X := by
  simp only [dyad, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

theorem comparableRoots_eq_three_dyads (X : ℝ) (hX : 0 ≤ X) :
    comparableRoots X = (dyad (X / 2) ∪ dyad X) ∪ dyad (2 * X) := by
  unfold comparableRoots dyad
  rw [show 2 * (X / 2) = X by ring, show 2 * (2 * X) = 4 * X by ring,
    Finset.Ico_union_Ico_eq_Ico (Int.ceil_mono (by linarith : X / 2 ≤ X))
      (Int.ceil_mono (by linarith : X ≤ 2 * X)),
    Finset.Ico_union_Ico_eq_Ico (Int.ceil_mono (by linarith : X / 2 ≤ 2 * X))
      (Int.ceil_mono (by linarith : 2 * X ≤ 4 * X))]

theorem physicalKernel_eq_zero_outside_comparable {F : FixedData}
    {G : Blueprint.Graph.PrimeGroups} {J m : ℕ} (A : Model F G J m)
    (X : ℝ) (hX : 0 < X)
    (hD : ∀ v a u, |(A.k : ℝ)| * ((A.pattern v).D a u : ℝ) ≤ X / 2)
    (absolute : Bool) (n n' : ℤ) (a b : A.Labels)
    (hn : n ∈ dyad X) (hn' : n' ∉ comparableRoots X) :
    A.physicalKernel absolute (n, a) (n', b) = 0 := by
  obtain ⟨hnlo, hnhi⟩ := (mem_graph_dyad X n).mp hn
  have hout : ¬(X / 2 ≤ (n' : ℝ) ∧ (n' : ℝ) < 4 * X) :=
    fun h => hn' ((mem_comparableRoots X n').mpr h)
  apply physicalKernel_eq_zero_of_far A (X / 2) hD absolute n n' a b
  rcases not_and_or.mp hout with hlow | hhigh
  · have hlow' : (n' : ℝ) < X / 2 := lt_of_not_ge hlow
    rw [abs_of_neg (by linarith : (n' : ℝ) - n < 0)]
    linarith
  · have hhigh' : 4 * X ≤ (n' : ℝ) := le_of_not_gt hhigh
    rw [abs_of_nonneg (by linarith : 0 ≤ (n' : ℝ) - n)]
    linarith

/-- Exact target restriction by finite propagation; it applies to every
Fourier integrand without retaining the original cutoff support. -/
theorem pairing_eq_restrict_comparable {F : FixedData}
    {G : Blueprint.Graph.PrimeGroups} {J m : ℕ} (A : Model F G J m)
    (X : ℝ) (hX : 0 < X)
    (hD : ∀ v a u, |(A.k : ℝ)| * ((A.pattern v).D a u : ℝ) ≤ X / 2)
    (T : Finset ℤ) (f g : ℤ → ℂ) :
    A.pairing X (T.product Finset.univ) f (fun z => g z.1) =
      A.pairing X ((T ∩ comparableRoots X).product Finset.univ) f (fun z => g z.1) := by
  unfold Model.pairing
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro a ha
  symm
  apply Finset.sum_subset
  · intro z hz
    obtain ⟨hzt, hzu⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hzt).1, hzu⟩
  · intro z hz hznot
    obtain ⟨hzT, hzU⟩ := Finset.mem_product.mp hz
    have hzC : z.1 ∉ comparableRoots X := by
      intro h
      exact hznot (Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hzT, h⟩, hzU⟩)
    have hk := physicalKernel_eq_zero_outside_comparable A X hX hD false n z.1 a z.2 hn hzC
    simpa only [Prod.eta, mul_zero, zero_mul] using congrArg
      (fun q : ℂ => (A.stateMass (n, a) : ℂ) * star (f n) * q * g z.1) hk

theorem dyadic_cutoff_eq_restricted_pairing_integral {F : FixedData}
    {G : Blueprint.Graph.PrimeGroups} {J m : ℕ} (B : Family F G J m)
    (k : ℤ) (ζ X Z : ℝ) (T : Finset ℤ) (f g : ℤ → ℂ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v))
    (hV : ∀ g, G.V g ≠ 0) (hX : 0 < X) (hZ : 0 < Z)
    (hD : ∀ v a u, |(k : ℝ)| * ((B.pattern v).D a u : ℝ) ≤ X / 2)
    (Ψ : ℝ → ℂ) (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    Integrable (fun ξ => α ξ * (X : ℂ)⁻¹ *
      (B.model k (ζ - mellinFrequency ξ)).pairing X
        ((T ∩ comparableRoots X).product Finset.univ)
        (mellinPairingSource X Z f (mellinFrequency ξ)) (fun z => g z.1)) ∧
    gatedFamilySum B k ζ (dyad X) T f g (harmonicCutoff Ψ Z) unused =
      ∫ ξ, α ξ * (X : ℂ)⁻¹ *
        (B.model k (ζ - mellinFrequency ξ)).pairing X
          ((T ∩ comparableRoots X).product Finset.univ)
          (mellinPairingSource X Z f (mellinFrequency ξ)) (fun z => g z.1) := by
  have h := dyadic_cutoff_eq_pairing_integral B k ζ X Z T f g unused hV hX hZ Ψ α hα hrep
  simp_rw [pairing_eq_restrict_comparable (B.model k _) X hX hD T _ g] at h
  exact h

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.DyadicSourcePartition
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T

def sourceDyadicCount (Y : ℝ) : ℕ := Nat.log 2 ⌊Y⌋₊ + 1

theorem mem_power_dyad_iff (i : ℕ) (n : ℤ) :
    n ∈ dyad ((2 : ℝ) ^ i) ↔ 0 < n ∧ Nat.log 2 n.toNat = i := by
  rw [mem_graph_dyad]
  constructor
  · intro h
    have hpos : 0 < (n : ℝ) := (pow_pos (by norm_num) i).trans_le h.1
    have hn : 0 < n := by exact_mod_cast hpos
    have hcast : (n.toNat : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn.le
    have hlo : 2 ^ i ≤ n.toNat := by exact_mod_cast (hcast.symm ▸ h.1)
    have hhi : n.toNat < 2 ^ (i + 1) := by
      have : (n.toNat : ℝ) < (2 : ℝ) ^ (i + 1) := by
        rw [hcast, pow_succ]
        nlinarith [h.2]
      exact_mod_cast this
    exact ⟨hn, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi⟩
  · rintro ⟨hn, hi⟩
    have hnN : n.toNat ≠ 0 := by omega
    have hcast : (n.toNat : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn.le
    have hlo := Nat.pow_log_le_self 2 hnN
    have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) n.toNat
    rw [hi] at hlo hhi
    constructor
    · rw [← hcast]
      exact_mod_cast hlo
    · have : (n.toNat : ℝ) < (2 : ℝ) ^ (i + 1) := by exact_mod_cast hhi
      rw [hcast, pow_succ] at this
      nlinarith

theorem power_dyads_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (dyad ((2 : ℝ) ^ i)) (dyad ((2 : ℝ) ^ j)) := by
  apply Finset.disjoint_left.mpr
  intro n hi hj
  exact hij (((mem_power_dyad_iff i n).mp hi).2.symm.trans
    ((mem_power_dyad_iff j n).mp hj).2)

theorem positiveRoots_eq_dyadic_union (Y : ℝ) :
    positiveRoots Y = (Finset.range (sourceDyadicCount Y)).biUnion
      (fun i => positiveRoots Y ∩ dyad ((2 : ℝ) ^ i)) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hnpos, hnY⟩ := (mem_positiveRoots Y n).mp hn
    have hcast : (n.toNat : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnpos.le
    have hfloor : n.toNat ≤ ⌊Y⌋₊ := Nat.le_floor (hcast.symm ▸ hnY)
    apply Finset.mem_biUnion.mpr
    refine ⟨Nat.log 2 n.toNat, ?_, Finset.mem_inter.mpr ⟨hn, ?_⟩⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hfloor))
    · exact (mem_power_dyad_iff _ n).mpr ⟨hnpos, rfl⟩
  · intro hn
    obtain ⟨i, hi, hn⟩ := Finset.mem_biUnion.mp hn
    exact (Finset.mem_inter.mp hn).1

theorem sum_positiveRoots_dyadic (Y : ℝ) (f : ℤ → ℂ) :
    (∑ n ∈ positiveRoots Y, f n) =
      ∑ i ∈ Finset.range (sourceDyadicCount Y),
        ∑ n ∈ positiveRoots Y ∩ dyad ((2 : ℝ) ^ i), f n := by
  conv_lhs => rw [positiveRoots_eq_dyadic_union Y]
  apply Finset.sum_biUnion
  intro i hi j hj hij
  exact (power_dyads_disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right

/-- A logarithmic bound for the number of source dyads, including the
last partial dyad. No estimate is inferred from a sampled range. -/
theorem sourceDyadicCount_le_log (Y : ℝ) (hY : 1 ≤ Y) :
    (sourceDyadicCount Y : ℝ) ≤ Real.log Y / Real.log 2 + 1 := by
  have hfloor : ⌊Y⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
    omega
  have hpow : (2 : ℝ) ^ Nat.log 2 ⌊Y⌋₊ ≤ Y := by
    exact (by exact_mod_cast Nat.pow_log_le_self 2 hfloor :
      (2 : ℝ) ^ Nat.log 2 ⌊Y⌋₊ ≤ (⌊Y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hlog := Real.log_le_log (pow_pos (by norm_num) _) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (le_div_iff₀ hlog2).mpr hlog
  dsimp only [sourceDyadicCount]
  push_cast
  linarith

theorem sourceDyadicCount_square_le (x : ℝ) (hx : 1 ≤ x) (hL : 1 ≤ L x) :
    (sourceDyadicCount (x ^ (2 : ℕ)) : ℝ) ≤ (2 / Real.log 2 + 1) * L x := by
  have h := sourceDyadicCount_le_log (x ^ (2 : ℕ)) (by nlinarith)
  rw [Real.log_pow] at h
  have halg : (2 : ℝ) * Real.log x / Real.log 2 = (2 / Real.log 2) * Real.log x := by ring
  norm_num only [Nat.cast_ofNat] at h
  rw [halg] at h
  change (sourceDyadicCount (x ^ (2 : ℕ)) : ℝ) ≤ (2 / Real.log 2 + 1) * Real.log x
  change 1 ≤ Real.log x at hL
  nlinarith

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointRangeNorms
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- The physical endpoint norm exponent is chosen before J and the probe bound. -/
theorem eventual_physical_endpoint_norm_any_power (P : Geometry) (C : ℝ) :
    ∃ C₃ : ℝ, ∀ (J m : ℕ) (γ r : ℝ), 0 < γ → 0 ≤ r →
      ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups)
        (A : Blueprint.Graph.Model P.graph G.graph J m) (X τ η : ℝ) (E : Endpoint)
        (f : A.State → ℂ),
        Admissible P x G → EndpointBound x C τ η E →
        x ^ γ ≤ X → X ≤ x ^ r →
        (∀ n ∈ Blueprint.Graph.dyad X, ∀ a : A.Labels,
          G.graph.physical (J + P.ell) n a → ‖f (n, a)‖ ≤ ‖endpoint G x E n.toNat‖) →
        A.normOn ((Blueprint.Graph.dyad X).product Finset.univ) f ≤
          Real.sqrt X * L x ^ C₃ := by
  obtain ⟨c, K, hc, hK, hm⟩ := physical_endpoint_square_sum
  refine ⟨2 * C + c / 2 + 1, ?_⟩
  intro J m γ r hγ hr
  let R := Real.log 4 + r
  have hR : 0 < R := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    dsimp [R]
    linarith
  let K₀ := K * R ^ c
  have hK₀ : 0 < K₀ := mul_pos hK (Real.rpow_pos_of_pos hR c)
  filter_upwards [eventual_listProduct_le P (J + P.ell) γ hγ,
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop K₀] with x hx hxx hKx
  intro G A X τ η E f hG hE hXlo hXhi hf
  have hL : 0 < L x := by linarith [hx.1]
  have hxpos : 0 < x := by linarith
  have hX : 1 ≤ X := (Real.one_le_rpow hxx hγ.le).trans hXlo
  have hXpos : 0 < X := by linarith
  have hsum := hm G x C τ η X E hx.1 hE hX
    (fun g => lt_of_lt_of_le P.positive.2.2.1 (hG.2.2.1 g).1)
    P.graph J m A (fun a => (hx.2 G hG a).trans hXlo)
  have hdom : (∑ z ∈ (Blueprint.Graph.dyad X).product Finset.univ,
      A.stateMass z * ‖f z‖ ^ 2) ≤
      ∑ z ∈ (Blueprint.Graph.dyad X).product Finset.univ,
        A.stateMass z * ‖endpoint G x E z.1.toNat‖ ^ 2 := by
    apply Finset.sum_le_sum
    rintro ⟨n, a⟩ hz
    have hn := (Finset.mem_product.mp hz).1
    by_cases hp : G.graph.physical (J + P.ell) n a
    · apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf n hn a hp) 2)
      simpa only [Blueprint.Graph.Model.stateMass, if_pos hp] using
        markMass_nonneg G.graph (J + P.ell)
          (fun g => by rw [graph_mass]; exact lt_of_lt_of_le P.positive.2.2.1 (hG.2.2.1 g).1)
    · simp only [Blueprint.Graph.Model.stateMass, if_neg hp, zero_mul, le_refl]
  have hlogX : Real.log X ≤ r * L x := by
    apply (Real.log_le_log hXpos hXhi).trans
    rw [Real.log_rpow hxpos]
    simp only [L, mul_comm, le_refl]
  have hlog : Real.log (4 * X) ≤ R * L x := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hXpos.ne']
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h := mul_le_mul_of_nonneg_left hx.1 hlog4
    dsimp [R]
    nlinarith
  have hlogpow : Real.log (4 * X) ^ c ≤ R ^ c * L x ^ c := by
    calc
      _ ≤ (R * L x) ^ c := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hc
      _ = _ := Real.mul_rpow hR.le hL.le
  have hKpow : K₀ ≤ L x ^ (2 : ℕ) := by
    have hKx' : K₀ ≤ L x := hKx
    nlinarith [hx.1, hKx']
  have hmain : K * X * L x ^ (4 * C) * Real.log (4 * X) ^ c ≤
      X * L x ^ (4 * C + c + 2) := by
    calc
      _ ≤ K * X * L x ^ (4 * C) * (R ^ c * L x ^ c) :=
        mul_le_mul_of_nonneg_left hlogpow (by positivity)
      _ = K₀ * X * L x ^ (4 * C + c) := by
        rw [Real.rpow_add hL]; dsimp [K₀]; ring
      _ ≤ L x ^ (2 : ℕ) * X * L x ^ (4 * C + c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKpow hXpos.le) (by positivity)
      _ = _ := by rw [Real.rpow_add hL (4 * C + c) 2, Real.rpow_two]; ring
  change Real.sqrt _ ≤ _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hexp : (2 * C + c / 2 + 1) * (2 : ℝ) = 4 * C + c + 2 := by ring
  rw [mul_pow, Real.sq_sqrt hXpos.le,
    ← Real.rpow_mul_natCast hL.le (2 * C + c / 2 + 1) 2]
  simp only [Nat.cast_ofNat]
  rw [hexp]
  exact hdom.trans (hsum.trans hmain)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ComparableNorms
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T

theorem graph_stateMass_nonneg {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (hV : ∀ g, 0 < G.V g) (z : A.State) :
    0 ≤ A.stateMass z := by
  unfold Model.stateMass
  split_ifs
  · exact markMass_nonneg G (J + F.ell) hV
  · exact le_rfl

theorem graph_normOn_sq {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (hV : ∀ g, 0 < G.V g)
    (s : Finset A.State) (f : A.State → ℂ) :
    A.normOn s f ^ 2 = ∑ z ∈ s, A.stateMass z * ‖f z‖ ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg (fun z hz =>
    mul_nonneg (graph_stateMass_nonneg A hV z) (sq_nonneg _)))

theorem graph_normOn_sq_le_of_subset {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (hV : ∀ g, 0 < G.V g)
    (s t : Finset A.State) (f : A.State → ℂ) (hst : s ⊆ t) :
    A.normOn s f ^ 2 ≤ A.normOn t f ^ 2 := by
  rw [graph_normOn_sq A hV, graph_normOn_sq A hV]
  exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun z hz hnot =>
    mul_nonneg (graph_stateMass_nonneg A hV z) (sq_nonneg _))

/-- The target interval is the disjoint union of exactly three comparable
dyads, so no extra factor depending on the family or its pattern count occurs. -/
theorem comparable_normOn_sq_eq {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (hV : ∀ g, 0 < G.V g)
    (X : ℝ) (hX : 0 < X) (f : A.State → ℂ) :
    A.normOn ((comparableRoots X).product Finset.univ) f ^ 2 =
      A.normOn ((dyad (X / 2)).product Finset.univ) f ^ 2 +
      A.normOn ((dyad X).product Finset.univ) f ^ 2 +
      A.normOn ((dyad (2 * X)).product Finset.univ) f ^ 2 := by
  have hd₁ : Disjoint (dyad (X / 2)) (dyad X) := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have ha := ((mem_graph_dyad (X / 2) n).mp hn).2
    have hb := ((mem_graph_dyad X n).mp hn').1
    linarith
  have hd₂ : Disjoint (dyad (X / 2) ∪ dyad X) (dyad (2 * X)) := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have hb := ((mem_graph_dyad (2 * X) n).mp hn').1
    rcases Finset.mem_union.mp hn with hn | hn
    · have ha := ((mem_graph_dyad (X / 2) n).mp hn).2
      linarith
    · have ha := ((mem_graph_dyad X n).mp hn).2
      linarith
  simp only [graph_normOn_sq A hV, Finset.product_eq_sprod, Finset.sum_product]
  rw [comparableRoots_eq_three_dyads X hX.le, Finset.sum_union hd₂, Finset.sum_union hd₁]

theorem comparable_normOn_le {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (hV : ∀ g, 0 < G.V g)
    (X R : ℝ) (hX : 0 < X) (hR : 0 ≤ R) (T : Finset ℤ) (f : A.State → ℂ)
    (h₀ : A.normOn ((dyad (X / 2)).product Finset.univ) f ≤ Real.sqrt (X / 2) * R)
    (h₁ : A.normOn ((dyad X).product Finset.univ) f ≤ Real.sqrt X * R)
    (h₂ : A.normOn ((dyad (2 * X)).product Finset.univ) f ≤ Real.sqrt (2 * X) * R) :
    A.normOn ((T ∩ comparableRoots X).product Finset.univ) f ≤ 2 * Real.sqrt X * R := by
  have hs : (T ∩ comparableRoots X).product (Finset.univ : Finset A.Labels) ⊆
      (comparableRoots X).product Finset.univ := by
    intro z hz
    obtain ⟨hn, ha⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hn).2, ha⟩
  have hsq := graph_normOn_sq_le_of_subset A hV _ _ f hs
  rw [comparable_normOn_sq_eq A hV X hX f] at hsq
  have hsq₀ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₀ 2
  have hsq₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
  have hsq₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ 2
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ X / 2)] at hsq₀
  rw [mul_pow, Real.sq_sqrt hX.le] at hsq₁
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * X)] at hsq₂
  change A.normOn ((dyad (X / 2)).product Finset.univ) f ^ 2 ≤ X / 2 * R ^ 2 at hsq₀
  change A.normOn ((dyad X).product Finset.univ) f ^ 2 ≤ X * R ^ 2 at hsq₁
  change A.normOn ((dyad (2 * X)).product Finset.univ) f ^ 2 ≤ 2 * X * R ^ 2 at hsq₂
  have hnonneg : 0 ≤ A.normOn ((T ∩ comparableRoots X).product Finset.univ) f :=
    Real.sqrt_nonneg _
  have htarget : 0 ≤ 2 * Real.sqrt X * R := by positivity
  have htargetSq : (2 * Real.sqrt X * R) ^ 2 = 4 * X * R ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hX.le]
    ring
  apply (sq_le_sq₀ hnonneg htarget).mp
  rw [htargetSq]
  nlinarith [sq_nonneg R]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.RoughDivisorTask
section
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- §4 pointwise rough-divisor count for the physical endpoint sup bound.
A rough divisor chooses exponents only at prime factors of N exceeding y.
Its count is the product of (e_p+1) over those primes, at most 2^(sum e_p).
Their prime-power product is at most N, while each prime is greater than y,
so sum e_p ≤ log(N)/log(y). All logs and divisions are real.
This is an elementary finite-factorization task and needs no P1 interface. -/
def RoughDivisorCountTask : Prop :=
  ∀ (y : ℝ) (N : ℕ), 1 < y → 0 < N →
    (((N.divisors.filter (rough y)).card : ℕ) : ℝ) ≤
      Real.exp (Real.log 2 * Real.log (N : ℝ) / Real.log y)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointRoughBounds
section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

theorem roughDivisorCountTask_proof : RoughDivisorCountTask := by
  exact Erdos821.P5Div.RoughDivisorCountTask_proof

def roughFactorTriples (y : ℝ) (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (factorTriples N).filter (fun u => rough y u.1 ∧ rough y u.2.1)

theorem roughFactorTriples_card_le (y : ℝ) (N : ℕ) :
    (roughFactorTriples y N).card ≤ (N.divisors.filter (rough y)).card ^ 2 := by
  classical
  let s := N.divisors.filter (rough y)
  have hmap (u : ℕ × ℕ × ℕ) (hu : u ∈ roughFactorTriples y N) :
      (u.1, u.2.1) ∈ s.product s := by
    obtain ⟨huT, hrough⟩ := Finset.mem_filter.mp hu
    obtain ⟨hm, hp, hr, hfact⟩ := factorTriples_info N u huT
    have hN : N ≠ 0 := by
      have h : 0 < N := by rw [← hfact]; positivity
      omega
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨⟨u.2.1 * u.2.2, by rw [← hfact]; ring⟩, hN⟩, hrough.1⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨⟨u.1 * u.2.2, by rw [← hfact]; ring⟩, hN⟩, hrough.2⟩
  have hinj : (roughFactorTriples y N : Set (ℕ × ℕ × ℕ)).InjOn (fun u => (u.1, u.2.1)) := by
    intro u hu v hv heq
    obtain ⟨hm, hp, hr, hfact⟩ := factorTriples_info N u (Finset.mem_filter.mp hu).1
    have hfactv := (factorTriples_info N v (Finset.mem_filter.mp hv).1).2.2.2
    have hmEq : u.1 = v.1 := congrArg (fun w : ℕ × ℕ => w.1) heq
    have hpEq : u.2.1 = v.2.1 := congrArg (fun w : ℕ × ℕ => w.2) heq
    have hfactv' : u.1 * u.2.1 * v.2.2 = N := by simpa only [hmEq, hpEq] using hfactv
    have hrEq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hp) (hfact.trans hfactv'.symm)
    exact Prod.ext hmEq (Prod.ext hpEq hrEq)
  have hcard := Finset.card_le_card_of_injOn (fun u : ℕ × ℕ × ℕ => (u.1, u.2.1)) hmap hinj
  simpa only [Finset.product_eq_sprod, Finset.card_product, pow_two] using hcard

theorem endpoint_rough_factorization (G : PrimeGroups) (x C τ η : ℝ) (E : Endpoint)
    (hE : EndpointBound x C τ η E) (n : ℕ) :
    endpoint G x E n = ∑ u ∈ roughFactorTriples (W x) (groupFreePart G n),
      if E.lo ≤ (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ E.hi then
        E.alpha u.1 * E.chi (u.1 : ZMod E.modulus) * mellin u.1 E.sigma₀ *
          mellin u.2.1 E.sigma₁ * E.residual u.2.2 else 0 := by
  rw [endpoint_factorization]
  simp only [roughFactorTriples, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hα : E.alpha u.1 = 0
  · simp [hα]
  · have hm := hE.2.2.2.2.1 u.1 hα
    by_cases hp : rough (W x) u.2.1 <;> simp [hm, hp]

theorem endpoint_term_norm_le (x C τ η : ℝ) (E : Endpoint)
    (hL : 1 ≤ L x) (hE : EndpointBound x C τ η E) (m p r : ℕ) :
    ‖E.alpha m * E.chi (m : ZMod E.modulus) * mellin m E.sigma₀ *
      mellin p E.sigma₁ * E.residual r‖ ≤ L x ^ (2 * C) := by
  have hLpos : 0 < L x := by linarith
  have hcoeff := hE.2.2.2.1
  simp only [norm_mul, norm_mellin, mul_one]
  calc
    _ ≤ L x ^ C * 1 * L x ^ C :=
      mul_le_mul (mul_le_mul (hcoeff m).1 (E.chi.norm_le_one _) (norm_nonneg _)
        (Real.rpow_nonneg hLpos.le C)) (hcoeff r).2 (norm_nonneg _) (by positivity)
    _ = _ := by simp only [mul_one]; rw [← Real.rpow_add hLpos]; congr 1; ring

/-- Count only the rough m,p pairs; the unrestricted divisor count does not give
the exponential-in-sqrt(log x) bound required by transference. -/
theorem endpoint_norm_rough_divisors_le (G : PrimeGroups) (x C τ η : ℝ) (E : Endpoint)
    (hL : 1 ≤ L x) (hE : EndpointBound x C τ η E) (n : ℕ) :
    ‖endpoint G x E n‖ ≤ L x ^ (2 * C) *
      (((groupFreePart G n).divisors.filter (rough (W x))).card : ℝ) ^ 2 := by
  classical
  rw [endpoint_rough_factorization G x C τ η E hE]
  calc
    _ ≤ ∑ u ∈ roughFactorTriples (W x) (groupFreePart G n),
        ‖if E.lo ≤ (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ E.hi then
          E.alpha u.1 * E.chi (u.1 : ZMod E.modulus) * mellin u.1 E.sigma₀ *
            mellin u.2.1 E.sigma₁ * E.residual u.2.2 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ roughFactorTriples (W x) (groupFreePart G n), L x ^ (2 * C) := by
      apply Finset.sum_le_sum
      intro u hu
      split_ifs
      · exact endpoint_term_norm_le x C τ η E hL hE _ _ _
      · simp only [norm_zero]; positivity
    _ = ((roughFactorTriples (W x) (groupFreePart G n)).card : ℝ) * L x ^ (2 * C) := by simp
    _ ≤ (((groupFreePart G n).divisors.filter (rough (W x))).card : ℝ) ^ 2 * L x ^ (2 * C) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith : 0 ≤ L x) _)
      exact_mod_cast roughFactorTriples_card_le (W x) (groupFreePart G n)
    _ = _ := mul_comm _ _

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointSup
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Any fixed logarithmic power is eventually absorbed by exp(sqrt(log x)). -/
theorem eventual_log_rpow_le_exp_sqrt (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ L x ∧ L x ^ A ≤ Real.exp (Real.sqrt (L x)) := by
  let v := |A| + 1
  have hv : 0 < v := by dsimp [v]; positivity
  have he := Real.tendsto_log_atTop.eventually
    (eventual_log_le_rpow_mul (1 / 2) v⁻¹ (by norm_num) (inv_pos.mpr hv))
  filter_upwards [he] with x hx
  have hL : 0 < L x := lt_of_lt_of_le zero_lt_one hx.1
  refine ⟨hx.1, ?_⟩
  have hlog : Real.log (L x) ≤ v⁻¹ * Real.sqrt (L x) := by
    simpa only [L, Real.sqrt_eq_rpow] using hx.2
  have hc : |A| * v⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hv]
    dsimp [v]
    linarith
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  calc
    Real.log (L x) * A ≤ Real.log (L x) * |A| :=
      mul_le_mul_of_nonneg_left (le_abs_self A) (Real.log_nonneg hx.1)
    _ ≤ (v⁻¹ * Real.sqrt (L x)) * |A| := mul_le_mul_of_nonneg_right hlog (abs_nonneg A)
    _ = (|A| * v⁻¹) * Real.sqrt (L x) := by ring
    _ ≤ 1 * Real.sqrt (L x) := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
    _ = _ := one_mul _

theorem endpoint_norm_exp_le (G : PrimeGroups) (x C τ η : ℝ) (E : Endpoint)
    (hL : 1 ≤ L x) (hE : EndpointBound x C τ η E) (n : ℕ) :
    ‖endpoint G x E n‖ ≤ L x ^ (2 * C) *
      Real.exp (2 * Real.log 2 * Real.log (groupFreePart G n : ℝ) / Real.sqrt (L x)) := by
  have hLpos : 0 < L x := by linarith
  have hW : 1 < W x := by
    unfold W
    exact Real.one_lt_exp_iff.mpr (Real.sqrt_pos.mpr hLpos)
  have hd := roughDivisorCountTask_proof (W x) (groupFreePart G n) hW (groupFreePart_pos G n)
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _ : 0 ≤
      (((groupFreePart G n).divisors.filter (rough (W x))).card : ℝ)) hd 2
  have hexp : (Real.exp (Real.log 2 * Real.log (groupFreePart G n : ℝ) / Real.log (W x))) ^ 2 =
      Real.exp (2 * Real.log 2 * Real.log (groupFreePart G n : ℝ) / Real.sqrt (L x)) := by
    rw [pow_two, ← Real.exp_add]
    simp only [W, Real.log_exp]
    congr 1
    ring
  apply (endpoint_norm_rough_divisors_le G x C τ η E hL hE n).trans
  rw [← hexp]
  exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hLpos.le _)

theorem endpoint_log_exponent_le (G : PrimeGroups) (x r : ℝ) (n : ℕ)
    (hx : 1 ≤ x) (hL : 1 ≤ L x) (hn : 0 < n) (hnx : (n : ℝ) ≤ x ^ r) :
    2 * Real.log 2 * Real.log (groupFreePart G n : ℝ) / Real.sqrt (L x) ≤
      (2 * r * Real.log 2) * Real.sqrt (L x) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hLpos : 0 < L x := by linarith
  have hs : 0 < Real.sqrt (L x) := Real.sqrt_pos.mpr hLpos
  have hNpos : 0 < (groupFreePart G n : ℝ) := by exact_mod_cast groupFreePart_pos G n
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hNle : (groupFreePart G n : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd hn (groupFreePart_dvd G n)
  have hlogN : Real.log (groupFreePart G n : ℝ) ≤ r * L x := by
    calc
      _ ≤ Real.log (n : ℝ) := Real.log_le_log hNpos hNle
      _ ≤ Real.log (x ^ r) := Real.log_le_log hnpos hnx
      _ = _ := by rw [Real.log_rpow hxpos]; rfl
  apply (div_le_iff₀ hs).mpr
  have heq : (2 * r * Real.log 2) * Real.sqrt (L x) * Real.sqrt (L x) =
      2 * Real.log 2 * (r * L x) := by
    calc
      _ = (2 * r * Real.log 2) * (Real.sqrt (L x)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hLpos.le]; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hlogN (by positivity)

/-- Uniform pointwise endpoint bound for positive integers of bounded power size. -/
theorem eventual_endpoint_sup (C r : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ L x ∧
      ∀ (G : PrimeGroups) (τ η : ℝ) (E : Endpoint), EndpointBound x C τ η E →
        ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x ^ r →
          ‖endpoint G x E n‖ ≤ Real.exp ((1 + 2 * r * Real.log 2) * Real.sqrt (L x)) := by
  filter_upwards [eventual_log_rpow_le_exp_sqrt (2 * C), eventually_ge_atTop (1 : ℝ)] with x hx hxx
  refine ⟨hx.1, ?_⟩
  intro G τ η E hE n hn hnx
  have harg := endpoint_log_exponent_le G x r n hxx hx.1 hn hnx
  calc
    _ ≤ L x ^ (2 * C) *
        Real.exp (2 * Real.log 2 * Real.log (groupFreePart G n : ℝ) / Real.sqrt (L x)) :=
      endpoint_norm_exp_le G x C τ η E hx.1 hE n
    _ ≤ Real.exp (Real.sqrt (L x)) * Real.exp ((2 * r * Real.log 2) * Real.sqrt (L x)) :=
      mul_le_mul hx.2 (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.EndpointVectorSup
section
noncomputable section
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic

/-- Off physical states damping may exceed one, but its loss is only a fixed
logarithmic power. This is needed for P3's pointwise bound on every root. -/
theorem damping_le_log_power (P : Geometry) (G : PrimeGroups) (x : ℝ) (J m : ℕ)
    (A : Blueprint.Graph.Model P.graph G.graph J m) (hL : 1 ≤ L x)
    (hG : Admissible P x G) (n : ℤ) :
    A.damping n ≤ L x ^ ((-Real.log P.q) * ((J + P.ell : ℕ) : ℝ) * P.C₀) := by
  have hLpos : 0 < L x := by linarith
  have hlogq : Real.log P.q < 0 := Real.log_neg P.damping.1 P.damping.2
  have hω : 0 ≤ (G.graph.omega n : ℝ) := Nat.cast_nonneg _
  have hM : 0 ≤ ((J + P.ell : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdrop : Real.log P.q * (((G.graph.omega n : ℝ) -
      ((J + P.ell : ℕ) : ℝ) * G.size) / 2) ≤
      (-Real.log P.q) * ((J + P.ell : ℕ) : ℝ) * G.size / 2 := by
    have hneg := mul_nonpos_of_nonpos_of_nonneg hlogq.le hω
    nlinarith
  have hβ : 0 ≤ (-Real.log P.q) * ((J + P.ell : ℕ) : ℝ) / 2 :=
    div_nonneg (mul_nonneg (neg_nonneg.mpr hlogq.le) hM) (by norm_num)
  have hscale := mul_le_mul_of_nonneg_left (admissible_count_le P G x hG) hβ
  unfold Blueprint.Graph.Model.damping
  rw [Real.rpow_def_of_pos P.damping.1, Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (-Real.log P.q) * ((J + P.ell : ℕ) : ℝ) * G.size / 2 := by
      convert hdrop using 1 <;> push_cast <;> ring
    _ ≤ (-Real.log P.q) * ((J + P.ell : ℕ) : ℝ) * P.C₀ * T x := by
      convert hscale using 1 <;> ring
    _ = _ := by unfold T; ring

theorem eventual_damping_sup (P : Geometry) (J m : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups)
      (A : Blueprint.Graph.Model P.graph G.graph J m), Admissible P x G →
        ∀ n : ℤ, A.damping n ≤ Real.exp (Real.sqrt (L x)) := by
  filter_upwards [eventual_log_rpow_le_exp_sqrt
    ((-Real.log P.q) * ((J + P.ell : ℕ) : ℝ) * P.C₀)] with x hx
  intro G A hG n
  exact (damping_le_log_power P G x J m A hx.1 hG n).trans hx.2

theorem graph_dyad_nat_le_cube {x X : ℝ} (hx : 2 ≤ x) (hX : 1 ≤ X)
    (hXx : X ≤ x ^ (2 : ℕ)) {n : ℤ} (hn : n ∈ Blueprint.Graph.dyad X) :
    0 < n.toNat ∧ (n.toNat : ℝ) ≤ x ^ (3 : ℕ) := by
  have hnpos := graph_dyad_positive hX hn
  have hcast : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hnpos.le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnat : 0 < n.toNat := Nat.cast_pos.mp (by rwa [hcast])
  have hhi : (n : ℝ) < 2 * X := Int.lt_ceil.mp (Finset.mem_Ico.mp hn).2
  have hcube : 2 * x ^ (2 : ℕ) ≤ x ^ (3 : ℕ) := by
    calc
      _ ≤ x * x ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = _ := by ring
  refine ⟨hnat, ?_⟩
  rw [hcast]
  exact (hhi.le.trans (mul_le_mul_of_nonneg_left hXx (by norm_num))).trans hcube

/-- The exact mark-independent lift vector satisfies P3's sup hypothesis on
the entire root dyad, including roots with no admissible mark list. -/
theorem eventual_liftedEndpoint_sup (P : Geometry) (C : ℝ) (J m : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups)
      (A : Blueprint.Graph.Model P.graph G.graph J m) (X τ η : ℝ) (E : Endpoint) (t : ℝ),
      Admissible P x G → EndpointBound x C τ η E → 1 ≤ X → X ≤ x ^ (2 : ℕ) →
      ∀ n ∈ Blueprint.Graph.dyad X,
        ‖liftedEndpoint A x E t n‖ ≤ Real.exp ((2 + 6 * Real.log 2) * Real.sqrt (L x)) := by
  filter_upwards [eventual_endpoint_sup C 3, eventual_damping_sup P J m,
    eventually_ge_atTop (2 : ℝ)] with x he hd hxx
  intro G A X τ η E t hG hE hX hXx n hn
  obtain ⟨hnpos, hnX⟩ := graph_dyad_nat_le_cube hxx hX hXx hn
  have he' := he.2 G τ η E hE n.toNat hnpos (by simpa only [Real.rpow_ofNat] using hnX)
  have hd' := hd G A hG n
  have hd0 : 0 ≤ A.damping n := Real.rpow_nonneg P.damping.1.le _
  simp only [liftedEndpoint, norm_mul, norm_mellin, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hd0]
  calc
    _ ≤ Real.exp ((1 + 2 * 3 * Real.log 2) * Real.sqrt (L x)) * Real.exp (Real.sqrt (L x)) :=
      mul_le_mul he' hd' hd0 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.DyadicEndpointNorms
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T

def rootMask (S : Finset ℤ) (f : ℤ → ℂ) (n : ℤ) : ℂ := if n ∈ S then f n else 0

theorem rootMask_norm_le (S : Finset ℤ) (f : ℤ → ℂ) (n : ℤ) :
    ‖rootMask S f n‖ ≤ ‖f n‖ := by
  unfold rootMask
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (f n)

theorem eventual_half_dyad_displacement (P : Geometry) (J : ℕ) (C γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, ∀ (G : Blueprint.Analytic.PrimeGroups) (m : ℕ)
      (A : Model P.graph G.graph J m) (X : ℝ),
      Admissible P x G → |(A.k : ℝ)| ≤ L x ^ C → x ^ γ ≤ X →
      ∀ v a u, |(A.k : ℝ)| * ((A.pattern v).D a u : ℝ) ≤ X / 2 := by
  filter_upwards [eventual_edge_displacement_le P J C (γ / 2) (by linarith),
    (tendsto_rpow_atTop (by linarith : 0 < γ / 2)).eventually_ge_atTop (2 : ℝ)]
    with x hedge hhalf
  intro G m A X hG hk hX v a u
  have hpow : x ^ (γ / 2) * x ^ (γ / 2) = x ^ γ := by
    rw [← Real.rpow_add (by linarith [hedge.1] : 0 < x)]
    congr 1
    ring
  have hsmall : 2 * x ^ (γ / 2) ≤ x ^ γ := by
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg (zero_le_one.trans hedge.1) _)
  have h := hedge.2.2 G hG P.ell m (A.pattern v) a u A.k hk
  linarith

/-- All P3 endpoint bounds for the exact Mellin source and its restricted
target. The norm exponent and pointwise exponent precede J and m. -/
theorem eventual_dyadic_endpoint_bounds (P : Geometry) (C : ℝ) :
    ∃ C₃ : ℝ, ∀ (J m : ℕ) (γ : ℝ), 0 < γ →
      ∀ᶠ x : ℝ in atTop, ∀ (G : Blueprint.Analytic.PrimeGroups)
        (A : Model P.graph G.graph J m) (X Z τ η a₁ a₂ v : ℝ)
        (E H : Endpoint) (S T : Finset ℤ),
        Admissible P x G → EndpointBound x C τ η E → EndpointBound x C τ η H →
        x ^ γ ≤ X → X ≤ x ^ (2 : ℕ) →
        (∀ n ∈ dyad X,
          ‖mellinPairingSource X Z (rootMask S (liftedEndpoint A x E (-a₁))) v n‖ ≤
            Real.exp ((2 + 6 * Real.log 2) * Real.sqrt (L x))) ∧
        A.normOn ((dyad X).product Finset.univ)
          (fun z => mellinPairingSource X Z (rootMask S (liftedEndpoint A x E (-a₁))) v z.1) ≤
            Real.sqrt X * L x ^ C₃ ∧
        A.normOn ((T ∩ comparableRoots X).product Finset.univ)
          (fun z => liftedEndpoint A x H a₂ z.1) ≤ Real.sqrt X * L x ^ C₃ := by
  obtain ⟨c, hc⟩ := eventual_physical_endpoint_norm_any_power P C
  refine ⟨c + 1, ?_⟩
  intro J m γ hγ
  filter_upwards [hc J m (γ / 2) 3 (by linarith) (by norm_num),
    eventual_liftedEndpoint_sup P C J m, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < γ / 2)).eventually_ge_atTop (2 : ℝ)]
    with x hnorm hsup hx hL hhalf
  intro G A X Z τ η a₁ a₂ v E H S T hG hE hH hXlo hXhi
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by change 2 ≤ L x at hL; linarith
  have hXpos : 0 < X := (Real.rpow_pos_of_pos hxpos γ).trans_le hXlo
  have hX1 : 1 ≤ X := (Real.one_le_rpow (by linarith) hγ.le).trans hXlo
  have hpow : x ^ (γ / 2) * x ^ (γ / 2) = x ^ γ := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have hXhalf : x ^ (γ / 2) ≤ X / 2 := by
    have hsmall : 2 * x ^ (γ / 2) ≤ x ^ γ := by
      rw [← hpow]
      exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hxpos.le _)
    linarith
  have hXcube : 2 * X ≤ x ^ (3 : ℝ) := by
    rw [Real.rpow_ofNat]
    nlinarith [sq_nonneg x]
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  have hsource (n : ℤ) (hn : n ∈ dyad X) :
      ‖mellinPairingSource X Z (rootMask S (liftedEndpoint A x E (-a₁))) v n‖ ≤
        ‖liftedEndpoint A x E (-a₁) n‖ :=
    (mellinPairingSource_norm_le X Z _ v hXpos n ((mem_graph_dyad X n).mp hn).1).trans
      (rootMask_norm_le S _ n)
  have hsrc := hnorm G A X τ η E
    (fun z => mellinPairingSource X Z (rootMask S (liftedEndpoint A x E (-a₁))) v z.1)
    hG hE (by linarith) (by linarith)
    (fun n hn a ha => (hsource n hn).trans (liftedEndpoint_norm_le A x E (-a₁) a ha))
  have htarget (Y : ℝ) (hYlo : x ^ (γ / 2) ≤ Y) (hYhi : Y ≤ x ^ (3 : ℝ)) :
      A.normOn ((dyad Y).product Finset.univ) (fun z => liftedEndpoint A x H a₂ z.1) ≤
        Real.sqrt Y * L x ^ c :=
    hnorm G A Y τ η H _ hG hH hYlo hYhi
      (fun n hn a ha => liftedEndpoint_norm_le A x H a₂ a ha)
  have htgt := comparable_normOn_le A hV X (L x ^ c) hXpos
    (Real.rpow_nonneg hLpos.le _) T (fun z => liftedEndpoint A x H a₂ z.1)
    (htarget (X / 2) hXhalf (by linarith))
    (htarget X (by linarith) (by linarith))
    (htarget (2 * X) (by linarith) hXcube)
  have hloggrow : L x ^ c ≤ L x ^ (c + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by change 2 ≤ L x at hL; linarith) (by linarith)
  have htwo : 2 * L x ^ c ≤ L x ^ (c + 1) := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
    calc
      _ ≤ L x * L x ^ c := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hLpos.le _)
      _ = _ := mul_comm _ _
  refine ⟨?_, hsrc.trans (mul_le_mul_of_nonneg_left hloggrow (Real.sqrt_nonneg _)), ?_⟩
  · intro n hn
    exact (hsource n hn).trans (hsup G A X τ η E (-a₁) hG hE hX1 hXhi n hn)
  · calc
      _ ≤ 2 * Real.sqrt X * L x ^ c := htgt
      _ = Real.sqrt X * (2 * L x ^ c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htwo (Real.sqrt_nonneg _)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.RootMaskAlgebra
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Analytic Blueprint.Graph

theorem gatedPatternTerm_rootMask {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (ν : Pattern G J F.ell m) (u : G.Aux J)
    (S T : Finset ℤ) (f g : ℤ → ℂ) (w : ℤ → ℕ → ℂ) (n : ℤ) (a b : A.Labels) :
    gatedPatternTerm A ν u T (rootMask S f) g w n a b =
      if n ∈ S then gatedPatternTerm A ν u T f g w n a b else 0 := by
  by_cases hn : n ∈ S <;> simp [rootMask, gatedPatternTerm, hn]

theorem gatedFamilySum_rootMask {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ : ℝ) (S R T : Finset ℤ)
    (f g : ℤ → ℂ) (w : ℤ → ℕ → ℂ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v)) :
    gatedFamilySum B k ζ (S ∩ R) T f g w unused =
      gatedFamilySum B k ζ R T (rootMask S f) g w unused := by
  unfold gatedFamilySum
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  simp_rw [gatedPatternTerm_rootMask, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp [and_comm]

theorem gatedFamilySum_eq_zero_source {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ : ℝ) (S T : Finset ℤ)
    (f g : ℤ → ℂ) (w : ℤ → ℕ → ℂ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v))
    (hf : ∀ n ∈ S, f n = 0) : gatedFamilySum B k ζ S T f g w unused = 0 := by
  unfold gatedFamilySum
  apply Finset.sum_eq_zero
  intro v hv
  apply Finset.sum_eq_zero
  intro u hu
  suffices (∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
      gatedPatternTerm (B.model k ζ) (B.pattern v) (assembleAux (B.pattern v) u (unused v))
        T f g w n a b) = 0 by rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro n hn
  simp [gatedPatternTerm, hf n hn]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.DyadicLiftPartition
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem gatedFamilySum_source_dyadic {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (B : Family F G J m) (k : ℤ) (ζ Y : ℝ) (T : Finset ℤ)
    (f g : ℤ → ℂ) (w : ℤ → ℕ → ℂ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v)) :
    gatedFamilySum B k ζ (positiveRoots Y) T f g w unused =
      ∑ i ∈ Finset.range (sourceDyadicCount Y),
        gatedFamilySum B k ζ (dyad ((2 : ℝ) ^ i)) T
          (rootMask (positiveRoots Y) f) g w unused := by
  simp_rw [← gatedFamilySum_rootMask]
  unfold gatedFamilySum
  let Q : (v : Fin B.count) → FreeDraw (B.pattern v) → ℕ → ℂ := fun v u i =>
    (freeDrawLaw (B.pattern v) u : ℂ) *
      ∑ n ∈ positiveRoots Y ∩ dyad ((2 : ℝ) ^ i),
        ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
          gatedPatternTerm (B.model k ζ) (B.pattern v)
            (assembleAux (B.pattern v) u (unused v)) T f g w n a b
  calc
    _ = ∑ v : Fin B.count, ∑ u : FreeDraw (B.pattern v),
        ∑ i ∈ Finset.range (sourceDyadicCount Y), Q v u i := by
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro u hu
      rw [sum_positiveRoots_dyadic, Finset.mul_sum]
    _ = ∑ v : Fin B.count, ∑ i ∈ Finset.range (sourceDyadicCount Y),
        ∑ u : FreeDraw (B.pattern v), Q v u i := by
      apply Finset.sum_congr rfl
      intro v hv
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

def retainedSourceDyads (x τ : ℝ) : Finset ℕ :=
  (Finset.range (sourceDyadicCount (x ^ (2 : ℕ)))).filter
    (fun i => x ^ (τ / 2) ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i ≤ x ^ (2 : ℕ))

theorem mem_retainedSourceDyads (x τ : ℝ) (i : ℕ) :
    i ∈ retainedSourceDyads x τ ↔
      i < sourceDyadicCount (x ^ (2 : ℕ)) ∧
        x ^ (τ / 2) ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i ≤ x ^ (2 : ℕ) := by
  simp [retainedSourceDyads]

theorem retainedSourceDyads_card_le (x τ : ℝ) :
    (retainedSourceDyads x τ).card ≤ sourceDyadicCount (x ^ (2 : ℕ)) := by
  unfold retainedSourceDyads
  simpa only [Finset.card_range] using Finset.card_le_card
    (Finset.filter_subset (fun i => x ^ (τ / 2) ≤ (2 : ℝ) ^ i ∧
      (2 : ℝ) ^ i ≤ x ^ (2 : ℕ)) (Finset.range (sourceDyadicCount (x ^ (2 : ℕ)))))

theorem retainedSourceDyads_transfer_range (x τ : ℝ) (hx : 1 ≤ x)
    (hτ : 0 < τ) (hτhi : τ ≤ 1) (i : ℕ) (hi : i ∈ retainedSourceDyads x τ) :
    x ^ (τ / 2) ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i ≤ x ^ (τ / 2)⁻¹ := by
  obtain ⟨hirange, hilo, hihi⟩ := (mem_retainedSourceDyads x τ i).mp hi
  refine ⟨hilo, hihi.trans ?_⟩
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hx
  have hpos : 0 < τ / 2 := by linarith
  have hinv : (τ / 2) * (τ / 2)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have hinvpos : 0 < (τ / 2)⁻¹ := inv_pos.mpr hpos
  norm_num only [Nat.cast_ofNat]
  nlinarith

theorem rootMask_liftedEndpoint_zero_on_low_dyad {P : Geometry} {G : PrimeGroups}
    {J m : ℕ} (A : Model P.graph G.graph J m) (x C τ η X : ℝ) (E : Endpoint)
    (hE : EndpointBound x C τ η E) (t : ℝ) (S : Finset ℤ)
    (hX : 0 < X) (hlo : X < x ^ (τ / 2))
    (hsmall : 2 * x ^ (τ / 2) ≤ x ^ τ) :
    ∀ n ∈ dyad X, rootMask S (liftedEndpoint A x E t) n = 0 := by
  intro n hn
  obtain ⟨hnlo, hnhi⟩ := (mem_graph_dyad X n).mp hn
  have hnpos : 0 < n := by exact_mod_cast hX.trans_le hnlo
  have hnscale : (n : ℝ) < x ^ τ := by linarith
  have hzero := liftedEndpoint_eq_zero_below_scale A x C τ η E hE t n hnpos hnscale
  simp [rootMask, hzero]

theorem rootMask_positiveRoots_zero_on_high_dyad (Y X : ℝ) (f : ℤ → ℂ)
    (hhi : Y < X) : ∀ n ∈ dyad X, rootMask (positiveRoots Y) f n = 0 := by
  intro n hn
  have hnlo := ((mem_graph_dyad X n).mp hn).1
  have hnot : n ∉ positiveRoots Y := by
    intro h
    have hnhi := ((mem_positiveRoots Y n).mp h).2
    linarith
  simp [rootMask, hnot]

/-- The original finite root mask is retained on the last partial dyad.
The discarded low dyads vanish by the actual endpoint support. -/
theorem fullResidualLift_eq_retained_dyadic {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Family P.graph G.graph J m) (x Z a₁ a₂ C τ η : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v))
    (hE : EndpointBound x C τ η E) (hsmall : 2 * x ^ (τ / 2) ≤ x ^ τ) :
    fullResidualLift B x (x ^ (2 : ℕ)) Z a₁ a₂ E H Ψ k ζ unused =
      ∑ i ∈ retainedSourceDyads x τ,
        gatedFamilySum B k ζ (dyad ((2 : ℝ) ^ i)) (positiveRoots (x ^ (2 : ℕ)))
          (rootMask (positiveRoots (x ^ (2 : ℕ)))
            (liftedEndpoint (B.model k ζ) x E (-a₁)))
          (liftedEndpoint (B.model k ζ) x H a₂) (harmonicCutoff Ψ Z) unused := by
  rw [fullResidualLift_eq_gatedFamilySum, gatedFamilySum_source_dyadic]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hnot
  have hfail : ¬(x ^ (τ / 2) ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i ≤ x ^ (2 : ℕ)) := by
    intro h
    exact hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
  apply gatedFamilySum_eq_zero_source
  by_cases hlo : x ^ (τ / 2) ≤ (2 : ℝ) ^ i
  · have hhi : x ^ (2 : ℕ) < (2 : ℝ) ^ i := lt_of_not_ge (fun h => hfail ⟨hlo, h⟩)
    exact rootMask_positiveRoots_zero_on_high_dyad _ _ _ hhi
  · exact rootMask_liftedEndpoint_zero_on_low_dyad (B.model k ζ) x C τ η _ E hE
      (-a₁) _ (pow_pos (by norm_num) _) (lt_of_not_ge hlo) hsmall

theorem eventual_low_dyad_separation (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 2 * x ^ (τ / 2) ≤ x ^ τ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < τ / 2)).eventually_ge_atTop (2 : ℝ)]
    with x hx hhalf
  refine ⟨hx, ?_⟩
  have hpow : x ^ (τ / 2) * x ^ (τ / 2) = x ^ τ := by
    rw [← Real.rpow_add (by linarith : 0 < x)]
    congr 1
    ring
  rw [← hpow]
  exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg (by linarith) _)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.DyadicLiftIntegral
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

def dyadicMellinPairing {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Family P.graph G.graph J m) (x Z a₁ a₂ : ℝ) (E H : Endpoint)
    (k : ℤ) (ζ : ℝ) (i : ℕ) (v : ℝ) : ℂ :=
  (((2 : ℝ) ^ i : ℝ) : ℂ)⁻¹ *
    (B.model k (ζ - v)).pairing ((2 : ℝ) ^ i)
      ((positiveRoots (x ^ (2 : ℕ)) ∩ comparableRoots ((2 : ℝ) ^ i)).product Finset.univ)
      (mellinPairingSource ((2 : ℝ) ^ i) Z
        (rootMask (positiveRoots (x ^ (2 : ℕ))) (liftedEndpoint (B.model k ζ) x E (-a₁))) v)
      (fun z => liftedEndpoint (B.model k ζ) x H a₂ z.1)

/-- Exact finite dyadic inversion of the full lift. Both the original
source mask and the comparable target restriction survive inversion. -/
theorem fullResidualLift_dyadic_mellin_integral {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Family P.graph G.graph J m) (x Z a₁ a₂ C τ η : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v))
    (hE : EndpointBound x C τ η E) (hsmall : 2 * x ^ (τ / 2) ≤ x ^ τ)
    (hV : ∀ g, G.graph.V g ≠ 0) (hZ : 0 < Z)
    (hD : ∀ i ∈ retainedSourceDyads x τ, ∀ v a u,
      |(k : ℝ)| * ((B.pattern v).D a u : ℝ) ≤ (2 : ℝ) ^ i / 2)
    (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ)) :
    Integrable (fun ξ => α ξ * ∑ i ∈ retainedSourceDyads x τ,
      dyadicMellinPairing B x Z a₁ a₂ E H k ζ i (mellinFrequency ξ)) ∧
    fullResidualLift B x (x ^ (2 : ℕ)) Z a₁ a₂ E H Ψ k ζ unused =
      ∫ ξ, α ξ * ∑ i ∈ retainedSourceDyads x τ,
        dyadicMellinPairing B x Z a₁ a₂ E H k ζ i (mellinFrequency ξ) := by
  let I := fun i ξ => α ξ * dyadicMellinPairing B x Z a₁ a₂ E H k ζ i (mellinFrequency ξ)
  have hdy (i : ℕ) (hi : i ∈ retainedSourceDyads x τ) :=
    dyadic_cutoff_eq_restricted_pairing_integral B k ζ ((2 : ℝ) ^ i) Z
      (positiveRoots (x ^ (2 : ℕ)))
      (rootMask (positiveRoots (x ^ (2 : ℕ))) (liftedEndpoint (B.model k ζ) x E (-a₁)))
      (liftedEndpoint (B.model k ζ) x H a₂) unused hV (pow_pos (by norm_num) _)
      hZ (hD i hi) Ψ α hα hrep
  have hI (i : ℕ) (hi : i ∈ retainedSourceDyads x τ) : Integrable (I i) := by
    simpa only [I, dyadicMellinPairing, mul_assoc] using (hdy i hi).1
  constructor
  · simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ hI
  · calc
      _ = ∑ i ∈ retainedSourceDyads x τ, ∫ ξ, I i ξ := by
        rw [fullResidualLift_eq_retained_dyadic B x Z a₁ a₂ C τ η E H Ψ k ζ unused hE hsmall]
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [I, dyadicMellinPairing, mul_assoc] using (hdy i hi).2
      _ = ∫ ξ, ∑ i ∈ retainedSourceDyads x τ, I i ξ :=
        (integral_finsetSum _ hI).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with ξ
        simp only [I, Finset.mul_sum]

theorem eventual_retainedSourceDyads_bounds (P : Geometry) (J : ℕ) (C τ : ℝ)
    (hτ : 0 < τ) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ x ∧ 2 * x ^ (τ / 2) ≤ x ^ τ ∧
      ((retainedSourceDyads x τ).card : ℝ) ≤ (2 / Real.log 2 + 1) * L x ∧
      ∀ (G : PrimeGroups) (m : ℕ) (B : Family P.graph G.graph J m) (k : ℤ),
        Admissible P x G → |(k : ℝ)| ≤ L x ^ C →
        ∀ i ∈ retainedSourceDyads x τ, ∀ v a u,
          |(k : ℝ)| * ((B.pattern v).D a u : ℝ) ≤ (2 : ℝ) ^ i / 2 := by
  filter_upwards [eventual_low_dyad_separation τ hτ,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventual_half_dyad_displacement P J C (τ / 2) (by linarith)]
    with x hlow hL hD
  refine ⟨hlow.1, hlow.2, ?_, ?_⟩
  · exact (by exact_mod_cast retainedSourceDyads_card_le x τ :
      ((retainedSourceDyads x τ).card : ℝ) ≤ sourceDyadicCount (x ^ (2 : ℕ))).trans
        (sourceDyadicCount_square_le x hlow.1 hL)
  · intro G m B k hG hk i hi
    exact hD G m (B.model k 0) _ hG hk ((mem_retainedSourceDyads x τ i).mp hi).2.1

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.DyadicTransference
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem norm_normalized_pairing_le (X K R : ℝ) (w : ℂ) (hX : 0 < X)
    (hw : ‖w‖ ≤ K * X * R) : ‖(X : ℂ)⁻¹ * w‖ ≤ K * R := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  calc
    _ ≤ X⁻¹ * (K * X * R) := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hX.le)
    _ = _ := by field_simp

/-- A normalized dyadic saving from P3, conditional on the actual ideal
kernel at the shifted Mellin frequency. The endpoint exponent is chosen
before the requested saving, ideal accuracy, probes and J. -/
theorem dyadic_mellin_transference (ht : TransferencePairing)
    (P : Geometry) (C τ η : ℝ) (hC : 0 < C) (hτ : 0 < τ) (hτhi : τ ≤ 1)
    (D : ℝ) (hD : 0 < D) :
    ∃ Eid : ℝ, 0 < Eid ∧ ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ,
      ∀ J : ℕ, J₀ ≤ J → ∃ K : ℝ, 0 < K ∧
        ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups) (B : Family P.graph G.graph J m)
          (E H : Endpoint) (k : ℤ) (Z a₁ a₂ ζ v : ℝ) (i : ℕ),
          Admissible P x G → EndpointBound x C τ η E → EndpointBound x C τ η H →
          (B.model 1 0).patternMass ≤ L x ^ C₁ →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
          (∀ θ : ℝ, NormBound (G.graph.idealMass (M := J + P.ell))
            ((B.model 1 (ζ - v)).idealKernel θ) (L x ^ (-Eid))) →
          i ∈ retainedSourceDyads x τ →
          ‖dyadicMellinPairing B x Z a₁ a₂ E H k ζ i v‖ ≤ K * L x ^ (-D) := by
  obtain ⟨c, hc⟩ := eventual_dyadic_endpoint_bounds P C
  let saving : ℝ := D + 2 * |c|
  have hsaving : 0 < saving := by dsimp [saving]; positivity
  obtain ⟨Eid, hEid, htransfer⟩ := ht P.graph saving hsaving
  refine ⟨Eid, hEid, ?_⟩
  intro m C₁
  obtain ⟨J₀, hJ₀⟩ := htransfer m C₁
  refine ⟨J₀, ?_⟩
  intro J hJ
  obtain ⟨K, hK, hpair⟩ := hJ₀ J hJ (τ / 2) C c (2 + 6 * Real.log 2) (by linarith) hC
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpair, hc J m (τ / 2) (by linarith),
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with x hpair hnorm hx hL
  intro G B E H k Z a₁ a₂ ζ v i hG hE hH hmass hk hkbound hideal hi
  have hscale := (mem_retainedSourceDyads x τ i).mp hi
  have hrange := retainedSourceDyads_transfer_range x τ hx hτ hτhi i hi
  have hnorms := hnorm G (B.model k (ζ - v)) ((2 : ℝ) ^ i) Z τ η a₁ a₂ v E H
    (positiveRoots (x ^ (2 : ℕ))) (positiveRoots (x ^ (2 : ℕ))) hG hE hH
    hscale.2.1 hscale.2.2
  have hp := hpair G.graph (B.model k (ζ - v)) ((2 : ℝ) ^ i)
    ((positiveRoots (x ^ (2 : ℕ)) ∩ comparableRoots ((2 : ℝ) ^ i)).product Finset.univ)
    (mellinPairingSource ((2 : ℝ) ^ i) Z
      (rootMask (positiveRoots (x ^ (2 : ℕ))) (liftedEndpoint (B.model k ζ) x E (-a₁))) v)
    (fun z => liftedEndpoint (B.model k ζ) x H a₂ z.1)
    (graph_admissible P x G hG) hmass hk hkbound hideal hrange.1 hrange.2
    hnorms.1 hnorms.2.1 hnorms.2.2
  have hnormal := norm_normalized_pairing_le ((2 : ℝ) ^ i) K (L x ^ (-saving + 2 * c)) _
    (pow_pos (by norm_num) _) hp
  have hexp : -saving + 2 * c ≤ -D := by
    dsimp [saving]
    linarith [le_abs_self c]
  exact hnormal.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL hexp) hK.le)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MellinFrequencyBounds
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem graph_intervalBigGroups (P : Geometry) (x : ℝ) (G : PrimeGroups)
    (hG : Admissible P x G) : intervalBigGroups G.graph := by
  intro g
  apply hG.2.2.2.2 g.val
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, of_decide_eq_true g.property⟩

theorem eventual_mellin_shift_frequency_bound (C Cf : ℝ) (hC : 0 < C) :
    0 ≤ max C Cf + 1 ∧ ∀ᶠ x : ℝ in atTop, ∀ (a₁ a₂ ζ : ℝ) (ξ : Fin 1 → ℝ),
      |a₁| ≤ L x ^ C → |a₂| ≤ L x ^ C → ζ = -a₁ - a₂ → ‖ξ‖ ≤ L x ^ Cf →
      |ζ - mellinFrequency ξ| ≤ L x ^ (max C Cf + 1) := by
  refine ⟨by linarith [le_max_left C Cf], ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 + 2 * Real.pi)] with x hL hlarge
  change 1 ≤ L x at hL
  change 2 + 2 * Real.pi ≤ L x at hlarge
  intro a₁ a₂ ζ ξ ha₁ ha₂ hζ hξ
  have hz : |ζ| ≤ 2 * L x ^ C := by
    rw [hζ, show -a₁ - a₂ = -(a₁ + a₂) by ring, abs_neg]
    exact (abs_add_le a₁ a₂).trans (by linarith)
  have hcoordinate : |ξ 0| ≤ L x ^ Cf := by
    have hcoord : |ξ 0| ≤ ‖ξ‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm ξ 0
    exact hcoord.trans hξ
  have hv : |mellinFrequency ξ| ≤ 2 * Real.pi * L x ^ Cf := by
    unfold mellinFrequency
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left hcoordinate (by positivity)
  have hCgrow := Real.rpow_le_rpow_of_exponent_le hL (le_max_left C Cf)
  have hFgrow := Real.rpow_le_rpow_of_exponent_le hL (le_max_right C Cf)
  have hs : |ζ - mellinFrequency ξ| ≤ (2 + 2 * Real.pi) * L x ^ (max C Cf) := by
    have htri : |ζ - mellinFrequency ξ| ≤ |ζ| + |mellinFrequency ξ| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le ζ 0 (mellinFrequency ξ)
    nlinarith [Real.pi_pos]
  calc
    _ ≤ (2 + 2 * Real.pi) * L x ^ (max C Cf) := hs
    _ ≤ L x * L x ^ (max C Cf) :=
      mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg (by linarith : 0 ≤ L x) _)
    _ = _ := by rw [Real.rpow_add (by linarith : 0 < L x), Real.rpow_one]; ring

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.PhysicalKernelDomination
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

theorem pattern_auxMass_nonneg {G : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (u : G.Aux J) (hV : ∀ g, 0 ≤ G.V g) :
    0 ≤ ν.auxMass u := listLaw_nonneg G u hV

theorem physicalRaw_true_eq_norm_patterns {F : FixedData} {G : PrimeGroups} {J m : ℕ}
    (A : Model F G J m) (hV : ∀ g, 0 ≤ G.V g) (n n' : ℤ) (a b : A.Labels) :
    A.physicalRaw true (n, a) (n', b) =
      ((∑ v : Fin A.patternCount, ∑ u : G.Aux J,
        (A.pattern v).auxMass u * ‖physicalPatternBody A (A.pattern v) u n n' a b‖ : ℝ) : ℂ) := by
  by_cases hp : G.physical (J + F.ell) n a ∧ G.physical (J + F.ell) n' b
  · simp only [Model.physicalRaw, hp, true_and, ite_true, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro u hu
    have hmass : 0 ≤ (A.pattern v).physicalTargetMass := physicalTargetMass_nonneg (A.pattern v) hV
    have hdn : 0 ≤ A.damping n := Real.rpow_nonneg F.q_pos.le _
    have hdn' : 0 ≤ A.damping n' := Real.rpow_nonneg F.q_pos.le _
    unfold physicalPatternBody
    simp only [hp, true_and]
    split_ifs <;> simp only [norm_mul, imaginaryPower_eq_mellin, norm_mellin,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hmass, Real.norm_of_nonneg hdn,
      Real.norm_of_nonneg hdn', Complex.ofReal_mul, Complex.ofReal_zero,
      norm_zero, mul_zero] <;> ring
  · simp only [Model.physicalRaw, hp, ite_false, physicalPatternBody, false_and,
      ite_false, norm_zero, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero]

theorem physicalRaw_true_eq_norm {F : FixedData} {G : PrimeGroups} {J m : ℕ}
    (A : Model F G J m) (hV : ∀ g, 0 ≤ G.V g) (z z' : A.State) :
    A.physicalRaw true z z' = (‖A.physicalRaw true z z'‖ : ℝ) := by
  rw [physicalRaw_true_eq_norm_patterns A hV z.1 z'.1 z.2 z'.2]
  have hs : 0 ≤ ∑ v : Fin A.patternCount, ∑ u : G.Aux J,
      (A.pattern v).auxMass u * ‖physicalPatternBody A (A.pattern v) u z.1 z'.1 z.2 z'.2‖ :=
    Finset.sum_nonneg (fun v hv => Finset.sum_nonneg (fun u hu =>
      mul_nonneg (pattern_auxMass_nonneg (A.pattern v) u hV) (norm_nonneg _)))
  rw [Complex.norm_real, Real.norm_of_nonneg hs]

theorem physicalRaw_norm_le_absolute {F : FixedData} {G : PrimeGroups} {J m : ℕ}
    (A : Model F G J m) (hV : ∀ g, 0 ≤ G.V g) (z z' : A.State) :
    ‖A.physicalRaw false z z'‖ ≤ ‖A.physicalRaw true z z'‖ := by
  rw [physicalRaw_false_eq_patterns A z.1 z'.1 z.2 z'.2,
    physicalRaw_true_eq_norm_patterns A hV z.1 z'.1 z.2 z'.2]
  have hs : 0 ≤ ∑ v : Fin A.patternCount, ∑ u : G.Aux J,
      (A.pattern v).auxMass u * ‖physicalPatternBody A (A.pattern v) u z.1 z'.1 z.2 z'.2‖ :=
    Finset.sum_nonneg (fun v hv => Finset.sum_nonneg (fun u hu =>
      mul_nonneg (pattern_auxMass_nonneg (A.pattern v) u hV) (norm_nonneg _)))
  rw [Complex.norm_real, Real.norm_of_nonneg hs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v hv => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u hu => ?_))
  simp only [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pattern_auxMass_nonneg (A.pattern v) u hV)]
  exact le_rfl

theorem physicalKernel_norm_le_absolute {F : FixedData} {G : PrimeGroups} {J m : ℕ}
    (A : Model F G J m) (hV : ∀ g, 0 ≤ G.V g) (z z' : A.State) :
    ‖A.physicalKernel false z z'‖ ≤ ‖A.physicalKernel true z z'‖ := by
  have hs : 0 ≤ ∑ π : G.Permutations (J + F.ell), ∑ τ : G.Permutations (J + F.ell),
      ‖A.physicalRaw true (z.1, G.act π z.2) (z'.1, G.act τ z'.2)‖ :=
    Finset.sum_nonneg (fun π hπ => Finset.sum_nonneg (fun τ hτ => norm_nonneg _))
  have htrue : (∑ π : G.Permutations (J + F.ell), ∑ τ : G.Permutations (J + F.ell),
      A.physicalRaw true (z.1, G.act π z.2) (z'.1, G.act τ z'.2)) =
      ((∑ π : G.Permutations (J + F.ell), ∑ τ : G.Permutations (J + F.ell),
        ‖A.physicalRaw true (z.1, G.act π z.2) (z'.1, G.act τ z'.2)‖ : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun π hπ => Finset.sum_congr rfl
      (fun τ hτ => physicalRaw_true_eq_norm A hV _ _))
  unfold Model.physicalKernel
  rw [norm_mul, norm_mul, htrue, Complex.norm_real, Real.norm_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun π hπ => ?_))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun τ hτ =>
    physicalRaw_norm_le_absolute A hV _ _))

theorem physicalKernel_zero_of_not_physical {F : FixedData} {G : PrimeGroups} {J m : ℕ}
    (A : Model F G J m) (absolute : Bool) (z z' : A.State)
    (h : ¬ G.physical (J + F.ell) z.1 z.2 ∨ ¬ G.physical (J + F.ell) z'.1 z'.2) :
    A.physicalKernel absolute z z' = 0 := by
  rcases h with h | h <;>
    simp [Model.physicalKernel, Model.physicalRaw, physical_act_iff, h]

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.PhysicalKernelSupport
section
noncomputable section
open scoped BigOperators Classical

namespace Erdos821.P5Core
open Blueprint.Graph

theorem pattern_D_le_sup_pow {G : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern G J ell m) (a : G.Labels (J + ell)) (u : G.Aux J) :
    ν.D a u ≤ (G.allPrimes.sup id) ^ (J * G.count) := by
  unfold Pattern.D
  calc
    _ ≤ ∏ g : G.Group, ∏ _i : Fin J, G.allPrimes.sup id := by
      apply Finset.prod_le_prod
      intro g hg
      apply Finset.prod_le_prod
      intro i hi
      apply Finset.le_sup (f := id)
      apply Finset.mem_biUnion.mpr
      refine ⟨g, Finset.mem_univ g, ?_⟩
      change (if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val) ∈ G.primes g
      split_ifs <;> exact Subtype.property _
    _ = _ := by simp [← pow_mul]

theorem physicalKernel_zero_outside_neighbors {F : FixedData} {G : PrimeGroups} {J m : ℕ}
    (A : Model F G J m) (absolute : Bool) (z z' : A.State)
    (hnot : z' ∉ A.neighbors z.1) : A.physicalKernel absolute z z' = 0 := by
  have hD : ∀ v a u, |(A.k : ℝ)| * ((A.pattern v).D a u : ℝ) ≤ (A.stepBound : ℝ) := by
    intro v a u
    unfold Model.stepBound
    rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast pattern_D_le_sup_pow (A.pattern v) a u)
      (abs_nonneg _)
  have hfar : (A.stepBound : ℝ) < |(z'.1 : ℝ) - z.1| := by
    by_contra h
    have habs := abs_le.mp (le_of_not_gt h)
    have hlo : z.1 - (A.stepBound : ℤ) ≤ z'.1 := by
      have : (z.1 : ℝ) - A.stepBound ≤ (z'.1 : ℝ) := by linarith [habs.1]
      exact_mod_cast this
    have hhi : z'.1 ≤ z.1 + (A.stepBound : ℤ) := by
      have : (z'.1 : ℝ) ≤ (z.1 : ℝ) + A.stepBound := by linarith [habs.2]
      exact_mod_cast this
    exact hnot (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, Finset.mem_univ _⟩)
  exact physicalKernel_eq_zero_of_far A _ hD absolute z.1 z'.1 z.2 z'.2 hfar

theorem physicalKernel_zero_outside_reverse_neighbors {F : FixedData} {G : PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (absolute : Bool) (z z' : A.State)
    (hnot : z ∉ A.neighbors z'.1) : A.physicalKernel absolute z z' = 0 := by
  apply physicalKernel_zero_outside_neighbors A absolute z z'
  intro hz
  obtain ⟨hn, ha⟩ := Finset.mem_product.mp hz
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  apply hnot
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_univ _⟩

theorem norm_sum_le_of_support {α : Type*} (s t : Finset α) (f : α → ℂ)
    (h : ∀ a, a ∉ t → f a = 0) : (∑ a ∈ s, ‖f a‖) ≤ ∑ a ∈ t, ‖f a‖ := by
  have heq : (∑ a ∈ s, ‖f a‖) = ∑ a ∈ s ∩ t, ‖f a‖ := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro a ha hnot
    have hat : a ∉ t := fun ht => hnot (Finset.mem_inter.mpr ⟨ha, ht⟩)
    rw [h a hat, norm_zero]
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun a ha hnot => norm_nonneg _)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.PhysicalSchurPairing
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem stateMass_mul_kernel_norm {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (z z' : A.State) :
    A.stateMass z * ‖A.physicalKernel false z z'‖ =
      A.stateMass z' * ‖A.physicalKernel false z z'‖ := by
  by_cases hz : G.physical (J + F.ell) z.1 z.2
  · by_cases hz' : G.physical (J + F.ell) z'.1 z'.2
    · simp only [Model.stateMass, hz, hz', ite_true]
    · rw [physicalKernel_zero_of_not_physical A false z z' (Or.inr hz'), norm_zero, mul_zero, mul_zero]
  · rw [physicalKernel_zero_of_not_physical A false z z' (Or.inl hz), norm_zero, mul_zero, mul_zero]

theorem physical_normBound_of_neighbor_bounds {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (hV : ∀ g, 0 < G.V g) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ z, (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z z'‖) ≤ R)
    (hcol : ∀ z, (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z' z‖) ≤ R) :
    NormBound A.stateMass (A.physicalKernel false) R := by
  have hrow' (z : A.State) (t : Finset A.State) :
      (∑ z' ∈ t, ‖A.physicalKernel false z z'‖) ≤ R := by
    calc
      _ ≤ ∑ z' ∈ t, ‖A.physicalKernel true z z'‖ := Finset.sum_le_sum
        (fun z' hz' => physicalKernel_norm_le_absolute A (fun g => (hV g).le) z z')
      _ ≤ ∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z z'‖ :=
        norm_sum_le_of_support t _ _ (fun z' hz' => physicalKernel_zero_outside_neighbors A true z z' hz')
      _ ≤ R := hrow z
  have hcol' (z : A.State) (s : Finset A.State) :
      (∑ z' ∈ s, A.stateMass z' * ‖A.physicalKernel false z' z‖) ≤ R * A.stateMass z := by
    simp_rw [stateMass_mul_kernel_norm, ← Finset.mul_sum]
    calc
      _ ≤ A.stateMass z * (∑ z' ∈ s, ‖A.physicalKernel true z' z‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum
          (fun z' hz' => physicalKernel_norm_le_absolute A (fun g => (hV g).le) z' z))
          (graph_stateMass_nonneg A hV z)
      _ ≤ A.stateMass z * (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z' z‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_support s _ _
          (fun z' hz' => physicalKernel_zero_outside_reverse_neighbors A true z' z hz'))
          (graph_stateMass_nonneg A hV z)
      _ ≤ A.stateMass z * R := mul_le_mul_of_nonneg_left (hcol z) (graph_stateMass_nonneg A hV z)
      _ = _ := mul_comm _ _
  have h := S2Core.finite_support_schur A.stateMass (fun _ => 1) (A.physicalKernel false) R R
    (graph_stateMass_nonneg A hV) (fun _ => zero_lt_one) hR hR
    (fun z t => by simpa only [mul_one] using hrow' z t)
    (fun z s => by simpa only [mul_one] using hcol' z s)
  simpa only [Real.sqrt_mul_self hR] using h

theorem pairing_le_of_normBound {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (R X : ℝ) (t : Finset A.State)
    (f : ℤ → ℂ) (g : A.State → ℂ)
    (h : NormBound A.stateMass (A.physicalKernel false) R) :
    ‖A.pairing X t f g‖ ≤ R * A.normOn ((dyad X).product Finset.univ) (fun z => f z.1) *
      A.normOn t g := by
  have hb := h ((dyad X).product Finset.univ) t (fun z => f z.1) g
  simpa only [Model.pairing, Model.normOn, dyad, Finset.product_eq_sprod,
    Finset.sum_product] using hb

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.DyadicAbsoluteBound
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem normalized_schur_pairing_le {F : FixedData} {G : Blueprint.Graph.PrimeGroups}
    {J m : ℕ} (A : Model F G J m) (X Q c Cabs : ℝ) (hX : 0 < X) (hQ : 0 < Q)
    (t : Finset A.State) (f : ℤ → ℂ) (g : A.State → ℂ)
    (h : NormBound A.stateMass (A.physicalKernel false) (Q ^ Cabs))
    (hf : A.normOn ((dyad X).product Finset.univ) (fun z => f z.1) ≤ Real.sqrt X * Q ^ c)
    (hg : A.normOn t g ≤ Real.sqrt X * Q ^ c) :
    ‖(X : ℂ)⁻¹ * A.pairing X t f g‖ ≤ Q ^ (Cabs + 2 * c) := by
  have hp := pairing_le_of_normBound A (Q ^ Cabs) X t f g h
  have hnorm : 0 ≤ A.normOn t g := Real.sqrt_nonneg _
  have hmain : ‖A.pairing X t f g‖ ≤ 1 * X * Q ^ (Cabs + 2 * c) := by
    calc
      _ ≤ Q ^ Cabs * A.normOn ((dyad X).product Finset.univ) (fun z => f z.1) *
          A.normOn t g := hp
      _ ≤ Q ^ Cabs * (Real.sqrt X * Q ^ c) * (Real.sqrt X * Q ^ c) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hQ.le _)) hg hnorm
          (mul_nonneg (Real.rpow_nonneg hQ.le _) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hQ.le _)))
      _ = _ := by
        rw [show Cabs + 2 * c = (Cabs + c) + c by ring,
          Real.rpow_add hQ, Real.rpow_add hQ]
        calc
          _ = (Real.sqrt X) ^ 2 * (Q ^ Cabs * Q ^ c * Q ^ c) := by ring
          _ = _ := by rw [Real.sq_sqrt hX.le]; ring
  simpa only [one_mul] using norm_normalized_pairing_le X 1 (Q ^ (Cabs + 2 * c)) _ hX hmain

/-- The absolute dyadic pairing estimate is uniform over every Mellin
frequency; its cost is fixed after the probe count and before J. -/
theorem eventual_dyadic_mellin_absolute_bound (ha : AbsolutePhysicalBounds)
    (P : Geometry) (C τ η : ℝ) (hτ : 0 < τ) :
    ∃ c : ℝ, ∀ (m : ℕ) (C₁ : ℝ), ∃ Cabs : ℝ, ∀ J : ℕ,
      ∀ᶠ x : ℝ in atTop, ∀ (G : PrimeGroups) (B : Family P.graph G.graph J m)
        (E H : Endpoint) (k : ℤ) (Z a₁ a₂ ζ v : ℝ) (i : ℕ),
        Admissible P x G → EndpointBound x C τ η E → EndpointBound x C τ η H →
        (B.model 1 0).patternMass ≤ L x ^ C₁ → i ∈ retainedSourceDyads x τ →
        ‖dyadicMellinPairing B x Z a₁ a₂ E H k ζ i v‖ ≤ L x ^ (Cabs + 2 * c) := by
  obtain ⟨c, hc⟩ := eventual_dyadic_endpoint_bounds P C
  refine ⟨c, ?_⟩
  intro m C₁
  obtain ⟨Cabs, hCabs⟩ := ha P.graph m C₁
  refine ⟨Cabs, ?_⟩
  intro J
  filter_upwards [hCabs J, hc J m (τ / 2) (by linarith),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x habs hnorm hL
  change 1 ≤ L x at hL
  intro G B E H k Z a₁ a₂ ζ v i hG hE hH hmass hi
  have hV (g : Fin G.size) : 0 < G.graph.V g := by
    rw [graph_mass]
    exact P.positive.2.2.1.trans_le (hG.2.2.1 g).1
  have hscale := (mem_retainedSourceDyads x τ i).mp hi
  have hb := habs G.graph (B.model k (ζ - v)) (graph_admissible P x G hG) hmass
  have hschur := physical_normBound_of_neighbor_bounds (B.model k (ζ - v)) hV
    (L x ^ Cabs) (Real.rpow_nonneg (by linarith : 0 ≤ L x) _) hb.1 hb.2
  have hnorms := hnorm G (B.model k (ζ - v)) ((2 : ℝ) ^ i) Z τ η a₁ a₂ v E H
    (positiveRoots (x ^ (2 : ℕ))) (positiveRoots (x ^ (2 : ℕ))) hG hE hH hscale.2.1 hscale.2.2
  exact normalized_schur_pairing_le (B.model k (ζ - v)) ((2 : ℝ) ^ i) (L x) c Cabs
    (pow_pos (by norm_num) _) (by linarith)
    ((positiveRoots (x ^ (2 : ℕ)) ∩ comparableRoots ((2 : ℝ) ^ i)).product Finset.univ)
    (mellinPairingSource ((2 : ℝ) ^ i) Z
      (rootMask (positiveRoots (x ^ (2 : ℕ))) (liftedEndpoint (B.model k ζ) x E (-a₁))) v)
    (fun z => liftedEndpoint (B.model k ζ) x H a₂ z.1) hschur hnorms.2.1 hnorms.2.2

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.ResidualFamilyMainBound
section
noncomputable section
open scoped BigOperators Classical
open Filter

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

/-- An actual residual family, chosen independently of endpoints and
frequencies, satisfies P3 on the whole main Mellin frequency ball. -/
theorem residual_family_main_dyadic_bound (ht : TransferencePairing) (hid : IdealConstruction)
    (P : Geometry) (C τ η Cf D : ℝ) (hC : 0 < C) (hτ : 0 < τ) (hτhi : τ ≤ 1)
    (hD : 0 < D) :
    ∃ m J₀ : ℕ, ∃ C₁ qexp hexp ξexp : ℝ,
      0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ J : ℕ, J₀ ≤ J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
        ∀ (G : PrimeGroups), Admissible P x G → ∃ B : Family P.graph G.graph J m,
          B.Residual ⌊L x ^ qexp⌋₊ (L x ^ (-hexp)) (L x ^ (-ξexp)) ∧
          (B.model 1 0).patternMass ≤ L x ^ C₁ ∧
          ∀ (E H : Endpoint) (k : ℤ) (Z a₁ a₂ ζ : ℝ) (ξ : Fin 1 → ℝ) (i : ℕ),
            EndpointBound x C τ η E → EndpointBound x C τ η H →
            k ≠ 0 → |(k : ℝ)| ≤ L x ^ C → |a₁| ≤ L x ^ C → |a₂| ≤ L x ^ C →
            ζ = -a₁ - a₂ → ‖ξ‖ ≤ L x ^ Cf → i ∈ retainedSourceDyads x τ →
            ‖dyadicMellinPairing B x Z a₁ a₂ E H k ζ i (mellinFrequency ξ)‖ ≤ K * L x ^ (-D) := by
  obtain ⟨Eid, hEid, htransfer⟩ := dyadic_mellin_transference ht P C τ η hC hτ hτhi D hD
  have hfreq := eventual_mellin_shift_frequency_bound C Cf hC
  obtain ⟨m, Jid, C₁, qexp, hexp, ξexp, hq, hh, hξ, hideal⟩ :=
    hid P.graph Eid (max C Cf + 1) hEid hfreq.1
  obtain ⟨Jtransfer, hJtransfer⟩ := htransfer m C₁
  refine ⟨m, max Jid Jtransfer, C₁, qexp, hexp, ξexp, hq, hh, hξ, ?_⟩
  intro J hJ
  have hJid : Jid ≤ J := (le_max_left _ _).trans hJ
  have hJtrans : Jtransfer ≤ J := (le_max_right _ _).trans hJ
  obtain ⟨K, hK, hpair⟩ := hJtransfer J hJtrans
  refine ⟨K, hK, ?_⟩
  filter_upwards [hideal J hJid, hpair, hfreq.2] with x hid hpair hfreq
  intro G hG
  obtain ⟨B, hres, hmass, hkernel⟩ := hid G.graph (graph_admissible P x G hG)
    (graph_intervalBigGroups P x G hG)
  refine ⟨B, hres, hmass, ?_⟩
  intro E H k Z a₁ a₂ ζ ξ i hE hH hk hkbound ha₁ ha₂ hζ hξ hi
  exact hpair G B E H k Z a₁ a₂ ζ (mellinFrequency ξ) i hG hE hH hmass hk hkbound
    (fun θ => hkernel θ (ζ - mellinFrequency ξ) (hfreq a₁ a₂ ζ ξ ha₁ ha₂ hζ hξ)) hi

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.MellinIntegralBound
section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace Erdos821.P5Core
open Blueprint.Analytic
open Blueprint.Graph hiding L T PrimeGroups

theorem mellin_main_tail_integral_bound (α F : (Fin 1 → ℝ) → ℂ)
    (hα : Integrable α) (hI : Integrable (fun ξ => α ξ * F ξ))
    (S : Set (Fin 1 → ℝ)) (hS : MeasurableSet S) (M R : ℝ) (hM : 0 ≤ M)
    (hmain : ∀ ξ ∈ S, ‖F ξ‖ ≤ M) (hall : ∀ ξ, ‖F ξ‖ ≤ R) :
    ‖∫ ξ, α ξ * F ξ‖ ≤ (∫ ξ, ‖α ξ‖) * M + (∫ ξ in Sᶜ, ‖α ξ‖) * R := by
  rw [← integral_add_compl hS hI]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ∫ ξ in S, ‖α ξ‖ * M := norm_integral_le_of_norm_le
        (hα.norm.integrableOn.mul_const M) (by
          filter_upwards [ae_restrict_mem hS] with ξ hξ
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hmain ξ hξ) (norm_nonneg _))
      _ = (∫ ξ in S, ‖α ξ‖) * M := integral_mul_const M _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (setIntegral_le_integral hα.norm (Filter.Eventually.of_forall (fun ξ => norm_nonneg _))) hM
  · calc
      _ ≤ ∫ ξ in Sᶜ, ‖α ξ‖ * R := norm_integral_le_of_norm_le
        (hα.norm.integrableOn.mul_const R) (Filter.Eventually.of_forall (fun ξ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hall ξ) (norm_nonneg _)))
      _ = _ := integral_mul_const R _

/-- Main-frequency and absolute dyadic estimates pass to the actual full
lift, with exactly one factor equal to the number of retained dyads. -/
theorem fullResidualLift_norm_le_main_tail {P : Geometry} {G : PrimeGroups} {J m : ℕ}
    (B : Family P.graph G.graph J m) (x Z a₁ a₂ C τ η : ℝ)
    (E H : Endpoint) (Ψ : ℝ → ℂ) (k : ℤ) (ζ : ℝ)
    (unused : (v : Fin B.count) → SharedDraw (B.pattern v))
    (hE : EndpointBound x C τ η E) (hsmall : 2 * x ^ (τ / 2) ≤ x ^ τ)
    (hV : ∀ g, G.graph.V g ≠ 0) (hZ : 0 < Z)
    (hD : ∀ i ∈ retainedSourceDyads x τ, ∀ v a u,
      |(k : ℝ)| * ((B.pattern v).D a u : ℝ) ≤ (2 : ℝ) ^ i / 2)
    (α : (Fin 1 → ℝ) → ℂ) (hα : Integrable α)
    (hrep : ∀ y : ℝ, 0 < y → Ψ y = ∫ ξ, α ξ * mellin y (mellinFrequency ξ))
    (S : Set (Fin 1 → ℝ)) (hS : MeasurableSet S) (M R : ℝ) (hM : 0 ≤ M)
    (hmain : ∀ ξ ∈ S, ∀ i ∈ retainedSourceDyads x τ,
      ‖dyadicMellinPairing B x Z a₁ a₂ E H k ζ i (mellinFrequency ξ)‖ ≤ M)
    (hall : ∀ ξ, ∀ i ∈ retainedSourceDyads x τ,
      ‖dyadicMellinPairing B x Z a₁ a₂ E H k ζ i (mellinFrequency ξ)‖ ≤ R) :
    ‖fullResidualLift B x (x ^ (2 : ℕ)) Z a₁ a₂ E H Ψ k ζ unused‖ ≤
      (retainedSourceDyads x τ).card *
        ((∫ ξ, ‖α ξ‖) * M + (∫ ξ in Sᶜ, ‖α ξ‖) * R) := by
  have hfull := fullResidualLift_dyadic_mellin_integral B x Z a₁ a₂ C τ η E H Ψ k ζ unused
    hE hsmall hV hZ hD α hα hrep
  let F := fun ξ => ∑ i ∈ retainedSourceDyads x τ,
    dyadicMellinPairing B x Z a₁ a₂ E H k ζ i (mellinFrequency ξ)
  have hmain' (ξ : Fin 1 → ℝ) (hξ : ξ ∈ S) :
      ‖F ξ‖ ≤ (retainedSourceDyads x τ).card * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ retainedSourceDyads x τ, M := Finset.sum_le_sum (fun i hi => hmain ξ hξ i hi)
      _ = _ := by simp
  have hall' (ξ : Fin 1 → ℝ) : ‖F ξ‖ ≤ (retainedSourceDyads x τ).card * R := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ retainedSourceDyads x τ, R := Finset.sum_le_sum (fun i hi => hall ξ i hi)
      _ = _ := by simp
  rw [hfull.2]
  have hb := mellin_main_tail_integral_bound α F hα hfull.1 S hS
    ((retainedSourceDyads x τ).card * M) ((retainedSourceDyads x τ).card * R)
    (mul_nonneg (Nat.cast_nonneg _) hM) hmain' hall'
  exact hb.trans_eq (by ring)

end Erdos821.P5Core

end
end

-- Source module Erdos821.P5.FullLiftNumerics
section
noncomputable section

namespace Erdos821.P5Core

/-- The main Fourier mass, tail precision and dyad count are combined
without allowing the absolute-frequency cost to affect the main cutoff. -/
theorem logarithmic_main_tail_bound (Q N I U Cdyad Kmain KA Kcost Rcost D : ℝ)
    (hQ : 1 ≤ Q) (hN : 0 ≤ N) (hK : 0 ≤ Kmain) (hKA : 0 ≤ KA)
    (hcount : N ≤ Cdyad * Q) (hmass : I ≤ Q ^ Kcost)
    (htail : U ≤ KA * Q ^ (-(D + |Rcost| + 1))) :
    N * (I * (Kmain * Q ^ (-(D + Kcost + 1))) + U * Q ^ Rcost) ≤
      Cdyad * (Kmain + KA) * Q ^ (-D) := by
  have hQpos : 0 < Q := by linarith
  have hpow : Q ^ Kcost * Q ^ (-(D + Kcost + 1)) = Q ^ (-D - 1) := by
    rw [← Real.rpow_add hQpos]
    congr 1
    ring
  have hmain : I * (Kmain * Q ^ (-(D + Kcost + 1))) ≤ Kmain * Q ^ (-D - 1) := by
    calc
      _ ≤ Q ^ Kcost * (Kmain * Q ^ (-(D + Kcost + 1))) :=
        mul_le_mul_of_nonneg_right hmass (mul_nonneg hK (Real.rpow_nonneg hQpos.le _))
      _ = _ := by rw [← mul_assoc, mul_comm (Q ^ Kcost) Kmain, mul_assoc, hpow]
  have htailpow : Q ^ (-(D + |Rcost| + 1)) * Q ^ Rcost ≤ Q ^ (-D - 1) := by
    rw [← Real.rpow_add hQpos]
    apply Real.rpow_le_rpow_of_exponent_le hQ
    linarith [le_abs_self Rcost]
  have htail' : U * Q ^ Rcost ≤ KA * Q ^ (-D - 1) := by
    calc
      _ ≤ (KA * Q ^ (-(D + |Rcost| + 1))) * Q ^ Rcost :=
        mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg hQpos.le _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htailpow hKA
  have hsum : I * (Kmain * Q ^ (-(D + Kcost + 1))) + U * Q ^ Rcost ≤
      (Kmain + KA) * Q ^ (-D - 1) := by linarith
  have hcancel : Q * Q ^ (-D - 1) = Q ^ (-D) := by
    conv_lhs => lhs; rw [← Real.rpow_one Q]
    rw [← Real.rpow_add hQpos]
    congr 1
    ring
  calc
    _ ≤ N * ((Kmain + KA) * Q ^ (-D - 1)) := mul_le_mul_of_nonneg_left hsum hN
    _ ≤ (Cdyad * Q) * ((Kmain + KA) * Q ^ (-D - 1)) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg (add_nonneg hK hKA) (Real.rpow_nonneg hQpos.le _))
    _ = Cdyad * (Kmain + KA) * (Q * Q ^ (-D - 1)) := by ring
    _ = _ := by rw [hcancel]

end Erdos821.P5Core

end
end
