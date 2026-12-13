module

public import LUPlus.Arithmetic.Lifting
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-!
# Perturbations preserving the least prime of the denominator

For a reduced fraction in the open interval (2,4), one of the two
multiplicative perturbations stays in that interval. Cancellation
cannot remove the least prime of the original denominator.
-/

namespace LU.Bridge

private theorem reduceNear (t u k : ℕ) (ht : 1 < t) (hn : ¬ t.minFac ∣ u)
    (hl : 2*(t*t.minFac^k) < u) (hu : u < 4*(t*t.minFac^k)) :
    ∃ a b : ℕ, 1 < b ∧ a.Coprime b ∧ 2*b < a ∧ a < 4*b ∧ b.minFac = t.minFac ∧
      (a:ℚ)/b = (u:ℚ)/(↑(t*t.minFac^k) : ℚ) := by
  let d := t*t.minFac^k
  let g := u.gcd d
  let a := u/g
  let b := d/g
  have hp := Nat.minFac_prime (show t ≠ 1 by omega)
  have hd : 0 < d := Nat.mul_pos (by omega) (pow_pos hp.pos _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right u hd
  have hau : a*g = u := Nat.div_mul_cancel (Nat.gcd_dvd_left u d)
  have hbd : b*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right u d)
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right u d)) hg
  have hpb : t.minFac ∣ b := by
    have hpd : t.minFac ∣ d := dvd_mul_of_dvd_left (Nat.minFac_dvd _) _
    rw [← hbd] at hpd
    exact (hp.dvd_mul.mp hpd).resolve_right fun hpg =>
      hn (dvd_trans hpg (Nat.gcd_dvd_left u d))
  have hb' : 1 < b := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hb hpb)
  refine ⟨a,b,hb',Nat.coprime_div_gcd_div_gcd hg,?_,?_,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := g)
    rw [mul_assoc,hbd,hau]
    exact hl
  · apply Nat.lt_of_mul_lt_mul_right (a := g)
    rw [hau,mul_assoc,hbd]
    exact hu
  · refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le hpb) ?_
    have hq := Nat.minFac_prime (show b ≠ 1 by omega)
    have hqd : b.minFac ∣ t*t.minFac^k :=
      dvd_trans (Nat.minFac_dvd b) (show b ∣ d from ⟨g,hbd.symm⟩)
    rcases hq.dvd_mul.mp hqd with hqt | hqp
    · exact Nat.minFac_le_of_dvd hq.two_le hqt
    · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)).symm.le
  · have hg' : (g:ℚ) ≠ 0 := by positivity
    have ha' : (a:ℚ)*g = u := by exact_mod_cast hau
    have hbq : (b:ℚ)*g = d := by exact_mod_cast hbd
    change (a:ℚ)/b = (u:ℚ)/d
    rw [← ha',← hbq,mul_div_mul_right _ _ hg']

theorem near (s t j : ℕ) (ht : 1 < t) (hc : s.Coprime t)
    (hl : 2*t < s) (hu : s < 4*t) (hj : 0 < j) :
    ∃ a b : ℕ, 1 < b ∧ a.Coprime b ∧ 2*b < a ∧ a < 4*b ∧ b.minFac = t.minFac ∧
      ((a:ℚ)/b = (s:ℚ)/t + ((s:ℚ)/t)/(t.minFac:ℚ)^(2*j) ∨
       (a:ℚ)/b = (s:ℚ)/t - ((s:ℚ)/t)/(t.minFac:ℚ)^(2*j)) := by
  let M := t.minFac^(2*j)
  have hp := Nat.minFac_prime (show t ≠ 1 by omega)
  have hs : ¬ t.minFac ∣ s := fun h =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt h (Nat.minFac_dvd _) hc
  have hm : 4 ≤ M :=
    le_trans (Nat.pow_le_pow_left hp.two_le 2) (Nat.pow_le_pow_right hp.pos (by omega))
  have hm0 : 0 < M := by omega
  have hd : t.minFac ∣ M := by
    dsimp only [M]
    rw [show 2*j = (2*j-1)+1 by omega,pow_succ]
    exact dvd_mul_left _ _
  have htq : (t:ℚ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have hpq : (t.minFac:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases h : s ≤ 3*t
  · have hn : ¬ t.minFac ∣ s*(M+1) := by
      intro hdiv
      have hh := (hp.dvd_mul.mp hdiv).resolve_left hs
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hh)
    have h1 : 2*(t*M) < s*(M+1) := by
      linarith only [Nat.mul_lt_mul_of_pos_right hl hm0, Nat.zero_le s]
    have h2 : s*(M+1) < 4*(t*M) := by
      linarith only [hu,Nat.mul_le_mul_right M h,Nat.mul_le_mul_left t hm]
    obtain ⟨a,b,hb,hab,ha1,ha2,hmin,he⟩ := reduceNear t _ (2*j) ht hn h1 h2
    refine ⟨a,b,hb,hab,ha1,ha2,hmin,Or.inl ?_⟩
    rw [he]
    dsimp only [M]
    push_cast
    field_simp
  · have hn : ¬ t.minFac ∣ s*(M-1) := by
      intro hdiv
      have hh := (hp.dvd_mul.mp hdiv).resolve_left hs
      have hsub := Nat.dvd_sub hd hh
      rw [show M-(M-1) = 1 by omega] at hsub
      exact hp.not_dvd_one hsub
    have h1 : 2*(t*M) < s*(M-1) := by
      have h' : 3*t < s := by omega
      have hlt : 2*(t*M)+s < s*M := by
        linarith only [hu,Nat.mul_lt_mul_of_pos_right h' hm0,Nat.mul_le_mul_left t hm]
      rw [Nat.mul_sub,Nat.mul_one]
      omega
    have h2 : s*(M-1) < 4*(t*M) := by
      apply lt_of_le_of_lt (Nat.mul_le_mul_left s (Nat.sub_le M 1))
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hu hm0
    obtain ⟨a,b,hb,hab,ha1,ha2,hmin,he⟩ := reduceNear t _ (2*j) ht hn h1 h2
    refine ⟨a,b,hb,hab,ha1,ha2,hmin,Or.inr ?_⟩
    rw [he,Nat.cast_mul, Nat.cast_sub (show 1 ≤ M by omega)]
    dsimp only [M]
    push_cast
    field_simp

end LU.Bridge
