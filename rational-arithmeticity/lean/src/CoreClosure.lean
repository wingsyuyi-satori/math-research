module

public import AngleEnergy
public import SpecCombine
public import XuSupply

@[expose] public section

/-!
# Arithmetic contradiction using only the least obstruction

Both second moments are proved unconditionally. The only group
estimates used here are the two concrete lower growth bounds.
-/

namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic LU.Arithmetic.Greenberg.Denominator
open Return Scale Line Bridge Arch

variable {p K B : ℕ} {q : ℚ}

theorem obstruct (h : Least q) (hp : p.Prime) (hpd : p ∣ q.den)
    (hf : Seeds (loss (finiteRate (Γ q) p))) (hg : Blocks (realRate (Γ q)))
    (hk : threshold ≤ K) (hB : 0 < B)
    (htree : TreeMoment (Γ q) p K B) (hreal : FarMoment (Γ q) p K)
    (hs : Transfer.Congruences cap) : False := by
  have hr := h.rigid
  obtain ⟨N,hN⟩ := hs q.num p (Rat.num_ne_zero.mpr h.bad.1.ne') hp (q.reduced.of_dvd_right hpd)
  obtain ⟨T,hT⟩ := asymmetric_density hp hf hg hk hB htree hreal
  let t := T+N+660
  have ht : 660 ≤ t := by unfold t;omega
  have ht₀ : 0 < t := by omega
  obtain ⟨n,hn,hb⟩ := hT t (by unfold t;omega)
  have hN' : N ≤ n := calc
    N ≤ t := by unfold t;omega
    _ ≤ t^100 := le_self_pow₀ ht₀ (by decide : (100:ℕ) ≠ 0)
    _ ≤ 2^(t^100) := (show t^100 < 2^(t^100) from Nat.lt_two_pow_self).le
    _ ≤ _ := hn
  have hS : ∀ x ∈ layer (Γ q) p n, x ∈ Γ q ∧ Box x ∧ Clears (p^n) x := by
    intro x hx
    obtain ⟨hm,he,hb⟩ := mem_layer.mp hx
    exact ⟨hm,hb,clears_self he⟩
  have hcard := translate_size hp ht hn hb
  have hbp := cap_small hp ht hn
  have hpos : 0 < cap n := by unfold cap;positivity
  obtain ⟨g,hg,A,u,D,hD,hd,hcop,hu,hub,ha,hu'⟩ :=
    count_to_column hp hpos hbp hr hS hcard
  obtain ⟨k,v,R,j,E,hj,hE,hfit,he,hv,hmod,hR⟩ := hN n hN' A u hcop hu hub
  have hL : L (q.num:ℚ) ∈ Γ q := by
    have h := lower_mem q (q.den:ℤ)
    rw [Int.cast_natCast,mul_comm,Rat.mul_den_eq_num] at h
    exact h
  obtain ⟨b,_,_,hm,hne⟩ := Smooth.prime_powers (Propagation.upper_one q)
    hL hg ha hu' hD.ne' (by exact_mod_cast hp.one_lt) hd hj hE hfit he hv hmod hR
  exact h.bad.2.2.2 ⟨_,hne,hm⟩

theorem obstruct_growth (h : Least q) (hp : p.Prime) (hpd : p ∣ q.den)
    (hf : Seeds (loss (finiteRate (Γ q) p))) (hg : Blocks (realRate (Γ q)))
    (hs : Xu.Supply) : False := by
  obtain ⟨k,hk⟩ := Spec.regular_eventually hp
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt Angular.energyConstant (by norm_num : (1:ℝ) < 2)
  let K := k + threshold + 20 + j
  have hc : Angular.energyConstant ≤ (2:ℝ)^K :=
    hj.le.trans (pow_le_pow_right₀ (by norm_num) (by unfold K; omega))
  exact obstruct h hp hpd hf hg (by unfold K; omega) (by decide : 0 < 100)
    (Place.tree_moment hp (hk k le_rfl) (by unfold K; omega))
    (Angular.far_moment _ hp (by unfold K; omega) hc) (Xu.congruences hs)

def JointGrowth : Prop :=
  ∀ q : ℚ, Least q →
    Blocks (realRate (Γ q)) ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ q.den ∧ Seeds (loss (finiteRate (Γ q) p))

theorem interval (h : JointGrowth) (hs : Xu.Supply) : Interval := by
  by_contra hn
  obtain ⟨r,hr⟩ := minimal_failure hn
  obtain ⟨hg,p,hp,hd,hf⟩ := h r hr
  exact obstruct_growth hr hp hd hf hg hs

theorem exact_group (h : JointGrowth) (hs : Xu.Supply)
    {q : ℚ} (h0 : 0 < |q|) (hl : |q| < 4) :
    (Γ q : Set (SL ℚ)) = level q.num q.den ∧
      (Γ q).IsFiniteRelIndex (SL₂ (rationalsAt q.den)) ∧
      ((Γ q).relIndex (SL₂ (rationalsAt q.den)) : ℚ) = (q.num:ℚ)^2 *
        ∏ p ∈ q.num.natAbs.primeFactors, (1 - 1/(p:ℚ)^2) := by
  have hf := interval h hs q h0 hl
  have hd := Certified.IV.rational q (abs_pos.mp h0)
  exact ⟨hd.1.mp hf,hf,hd.2.2 hf⟩

#print axioms obstruct
#print axioms obstruct_growth
#print axioms interval
#print axioms exact_group

end Route.Core
