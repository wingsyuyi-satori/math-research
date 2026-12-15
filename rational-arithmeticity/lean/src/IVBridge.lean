module

public import WindowSieve
public import PrimeSpectrum
public import ScaleIteration
public import Mathlib.Data.Nat.Find

@[expose] public section

-- Source module PrunePool
section

/-!
# Removing the primes dividing the chosen numerator

At most t^104 primes are lost. We compare with the inducing
primitive character only on primes left after the deletion.
-/

namespace Route.Line

set_option exponentiation.threshold 512

open Finset Moment Characters Smooth Spectrum DirichletCharacter

variable {t p m v : ℕ} {P : Finset ℕ}

def kept (P : Finset ℕ) (v : ℕ) := P.filter fun l => ¬ l ∣ v

def cut (P : Finset ℕ) (v : ℕ) := P.filter fun l => l ∣ v

theorem cut_card (P : Finset ℕ) (v : ℕ) :
    (cut P v).card + (kept P v).card = P.card := by
  rw [kept,cut,card_filter_add_card_filter_not]

theorem kept_coprime (hp : ∀ l ∈ P, l.Prime) {l : ℕ} (hl : l ∈ kept P v) :
    l.Coprime (v^2) :=
  ((hp l (mem_filter.mp hl).1).coprime_iff_not_dvd.mpr (mem_filter.mp hl).2).pow_right _

theorem prune (hp : ∀ l ∈ P, l.Prime) (hv : 0 < v)
    (hm : m ∣ v^2) (hcut : 7*(cut P v).card ≤ P.card)
    (ha : ∀ d, d ∣ v^2 → ¬ d ∣ m → ¬ Exc P d)
    (χ : Characters.Char (v^2)) (hn : ¬χ.FactorsThrough m) :
    meanSum (kept P v) χ ≤ 3/4*((kept P v).card:ℝ) := by
  let _ : NeZero (v^2) := ⟨by positivity⟩
  have hnd : ¬χ.conductor ∣ m := fun hd =>
    hn ((χ.mem_conductorSet_iff_conductor_dvd hm).mpr hd)
  have hs : ¬ Exceptional P χ.primitiveCharacter :=
    fun h => ha _ χ.conductor_dvd_level hnd ⟨_,χ.primitiveCharacter_isPrimitive,h⟩
  unfold Exceptional at hs
  have hsum : (∑ l ∈ kept P v, χ l) =
      (∑ l ∈ P, χ.primitiveCharacter l) - ∑ l ∈ cut P v, χ.primitiveCharacter l := by
    have hc : ∑ l ∈ kept P v, χ l = ∑ l ∈ kept P v, χ.primitiveCharacter l := by
      apply sum_congr rfl
      intro l hl
      have he := change_value χ.primitiveCharacter χ.conductor_dvd_level (kept_coprime hp hl)
      rw [χ.changeLevel_primitiveCharacter] at he
      exact he
    rw [hc,eq_sub_iff_add_eq,add_comm]
    exact sum_filter_add_sum_filter_not P _ _
  have h₁ : ‖∑ l ∈ cut P v, χ.primitiveCharacter l‖ ≤ ((cut P v).card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _l ∈ cut P v, (1:ℝ) := sum_le_sum fun l _ => χ.primitiveCharacter.norm_le_one l
      _ = _ := by simp
  have h₂ : ((cut P v).card:ℝ)+((kept P v).card:ℝ) = P.card := by exact_mod_cast cut_card P v
  have h₃ : 7*((cut P v).card:ℝ) ≤ P.card := by exact_mod_cast hcut
  unfold meanSum
  rw [←Complex.re_sum]
  apply (Complex.re_le_norm _).trans
  rw [hsum]
  apply (norm_sub_le _ _).trans
  linarith only [not_le.mp hs,h₁,h₂,h₃]

theorem plenty {N M : ℕ} (ht : 2 ≤ t) (hN : 1320*t^329 ≤ N)
    (hM : M ≤ t^104) : 7*M ≤ N ∧ 48*t^104 + M < N := by
  have h₁ : t^104 ≤ t^329 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ := pow_pos (show 0 < t by omega) 104
  omega

theorem size_bound {N : ℕ} (hv : v ≤ X t) (hm : m ≤ t^104)
    (hN : 48*t^104 < N) :
    (2:ℝ)^m * ((v^2:ℕ):ℝ) < Real.exp ((N:ℝ)/16) := by
  have hv' : ((v^2:ℕ):ℝ) ≤ 2^(t^104*2) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hv 2
  have h2 : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (2:ℝ)^m * 2^(t^104*2) := mul_le_mul_of_nonneg_left hv' (by positivity)
    _ = (2:ℝ)^(m+t^104*2) := (pow_add ..).symm
    _ ≤ (Real.exp 1)^(m+t^104*2) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (((m+t^104*2:ℕ):ℝ)*1) := (Real.exp_nat_mul _ _).symm
    _ < _ := by
      apply Real.exp_lt_exp.mpr
      rw [mul_one,lt_div_iff₀ (by norm_num : (0:ℝ) < 16)]
      exact_mod_cast (show (m+t^104*2)*16 < N by omega)

theorem pool (L : Grid t) (ht : 660 ≤ t) (hp : p.Prime) (hpt : p ≤ t)
    (hc : p.Coprime L.h) (hP : ∀ l ∈ P, Good p (t^330) (t^98) l)
    (hN : 1320*t^329 ≤ P.card) (hV : Correlation t) :
    ∃ j < rows t, Pool p (L.h^2) t (L.v j) (kept P (L.v j)) := by
  have hpr := fun l hl => (hP l hl).1
  obtain ⟨j,hj,ha⟩ := avoid L ht hpr (fun l hl => (hP l hl).2.2.1) hN hV
  have hbound := L.bound (by omega) hj
  have hcut : (cut P (L.v j)).card ≤ t^104 := prime_count hpr (L.pos _) hbound
  obtain ⟨hsmall,hlarge⟩ := plenty (by omega) hN hcut
  have hd : L.h^2 ∣ (L.v j)^2 := pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  have hh : L.h^2 ≤ t^104 :=
    (Nat.pow_le_pow_left L.hl _).trans (Nat.pow_le_pow_right (by omega) (by decide))
  refine ⟨j,hj,L.pos j,pow_pos L.hp _,hd,L.coprime hp hpt hc j,?_,?_,prune hpr (L.pos j) hd hsmall ha⟩
  · intro l hl
    exact ⟨hP l (mem_filter.mp hl).1,kept_coprime hpr hl⟩
  · apply size_bound hbound hh
    have he := cut_card P (L.v j)
    omega

end Route.Line
end

-- Source module AnalyticSupply
section

/-!
# A single envelope joining the two parts of the argument

The scale is the largest t with 2^(t^100) ≤ n. The resulting cap is
2^(t^103). This is smaller than the envelope in the manuscript's
smooth-prime lemma but still dominates the output with exponent 1.02.
-/

namespace Route.Line

set_option exponentiation.threshold 512

open Smooth Spectrum Claim.IV Claim.Greenberg

/-- The only input concerning the number of shifted-smooth primes. -/
def ShiftedPrimes : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, ∀ p : ℕ, ∃ P : Finset ℕ,
    1320*t^329 ≤ P.card ∧ ∀ l ∈ P, Good p (t^330) (t^98) l

def Correlations : Prop := ∃ T : ℕ, ∀ t ≥ T, Correlation t

def tick (n : ℕ) := Nat.findGreatest (fun t => 2^(t^100) ≤ n) n

def cap (n : ℕ) := 2^((tick n)^103)

variable {t n : ℕ}

theorem tick_le (hn : 1 ≤ n) : 2^((tick n)^100) ≤ n :=
  Nat.findGreatest_spec (P:=fun t => 2^(t^100) ≤ n) (Nat.zero_le n) (by simpa using hn)

theorem le_tick (ht : 0 < t) (hn : 2^(t^100) ≤ n) : t ≤ tick n := by
  have h₁ : t ≤ t^100 := le_self_pow₀ ht (by decide : (100:ℕ) ≠ 0)
  have h₂ : t^100 < 2^(t^100) := Nat.lt_two_pow_self
  exact Nat.le_findGreatest (P:=fun t => 2^(t^100) ≤ n) (by omega) hn

theorem tick_lt (n : ℕ) : n < 2^((tick n+1)^100) :=
  lt_of_not_ge fun h => (Nat.lt_succ_self _).not_ge (le_tick (Nat.succ_pos _) h)

theorem supply (hsmooth : ShiftedPrimes) (hcorr : Correlations) : Supply cap := by
  obtain ⟨T,hT⟩ := hsmooth
  obtain ⟨U,hU⟩ := hcorr
  intro s p hs hp hsp
  let K := 660+T+U+p+s.natAbs^2
  refine ⟨2^(K^100),?_⟩
  intro n hn A u hc hu hb
  let t := tick n
  have hkt : K ≤ t := le_tick (by unfold K;omega) hn
  unfold K at hkt
  have ht : 660 ≤ t := by omega
  have ht₀ : 0 < t := by omega
  have htn : 2^(t^100) ≤ n :=
    tick_le (le_trans (show 1 ≤ 2^(K^100) from pow_pos (by decide : (0:ℕ) < 2) (K^100)) hn)
  obtain ⟨P,hN,hP⟩ := hT t (by omega) p
  obtain ⟨L,hd,hall⟩ := make (t:=t) (by omega) (by omega) hs hu hb hc
  obtain ⟨i,_,hpool⟩ := pool L ht hp (by omega) ((hsp.symm.pow_right _).of_dvd_right hd)
    hP hN (hU t (by omega))
  obtain ⟨k,hk⟩ := hall i
  refine ⟨k,t,L.v i,L.h^2,kept P (L.v i),ht,htn,?_,hk,hpool⟩
  exact (Nat.pow_le_pow_left L.hl 2).trans
    ((Nat.pow_le_pow_right ht₀ (by decide : (2:ℕ) ≤ 100)).trans
      ((show t^100 < 2^(t^100) from Nat.lt_two_pow_self).le.trans htn))

theorem congruences (hsmooth : ShiftedPrimes) (hcorr : Correlations) :
    Transfer.Congruences cap := Spectrum.congruences (supply hsmooth hcorr)

end Route.Line
end

-- Source module IVBridge
section

/-!
# The size threshold for first-column extraction
-/

noncomputable section
namespace Route.Bridge

open Claim.IV Claim.Greenberg Scale Line Return

def rate (p : ℕ) (S : ℕ → Finset (SL ℚ)) (n : ℕ) : ℝ :=
  ((S n).card:ℝ) / ((p:ℝ)^n)^2

variable {t n p : ℕ}

theorem cap_big (ht : 660 ≤ t) (hn : 2^(t^100) ≤ n) :
    5000 * 2^(t^102) < cap n := by
  have ht₀ : 0 < t := by omega
  have h₁ : t^102+13 ≤ t^103 := by
    have hp := pow_pos ht₀ 102
    have h₂ : 660*t^102 ≤ t^103 := by
      rw [pow_succ' t 102]
      exact Nat.mul_le_mul_right _ ht
    omega
  calc
    5000 * 2^(t^102) < 2^13 * 2^(t^102) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^(t^102+13) := by rw [←pow_add,add_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (h₁.trans (Nat.pow_le_pow_left (le_tick ht₀ hn) _))

theorem small_exponent (ht : 660 ≤ t) : t^103 < 2^(t^100) := by
  have ht₀ : 0 < t := by omega
  calc
    t^103 ≤ (2^t)^103 := Nat.pow_le_pow_left (show t < 2^t from Nat.lt_two_pow_self).le _
    _ < _ := by
      rw [←pow_mul]
      apply Nat.pow_lt_pow_right (by decide)
      calc
        t*103 < t*t := Nat.mul_lt_mul_of_pos_left (by omega) ht₀
        _ = t^2 := (sq _).symm
        _ ≤ _ := Nat.pow_le_pow_right ht₀ (by decide)

theorem cap_small (hp : p.Prime) (ht : 660 ≤ t) (hn : 2^(t^100) ≤ n) : cap n < p^n := by
  have h₁ := ht.trans (le_tick (by omega) hn)
  have h₂ : 1 ≤ n := (show 1 ≤ 2^(t^100) from pow_pos (by decide : (0:ℕ) < 2) (t^100)).trans hn
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    ((small_exponent h₁).trans_le (tick_le h₂))).trans_le (Nat.pow_le_pow_left hp.two_le n)

theorem translate_size {S : ℕ → Finset (SL ℚ)} (hp : p.Prime) (ht : 660 ≤ t)
    (hn : 2^(t^100) ≤ n) (h : 1 ≤ (2:ℝ)^(t^102)*rate p S n) :
    5000*(p^n)^2 < (S n).card * cap n := by
  have hp₀ := hp.pos
  rw [rate,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h
  have hc : (p^n)^2 ≤ 2^(t^102)*(S n).card := by exact_mod_cast h
  have hpos : 0 < (S n).card := Nat.pos_of_ne_zero fun hz => by
    rw [hz,mul_zero] at hc
    exact (pow_pos (pow_pos hp₀ _) _).not_ge hc
  calc
    _ ≤ 5000*(2^(t^102)*(S n).card) := Nat.mul_le_mul_left _ hc
    _ = (S n).card*(5000*2^(t^102)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (cap_big ht hn) hpos

end Route.Bridge
end
end
