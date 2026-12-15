module

public import GrowthCompare
public import CoreReduce

@[expose] public section

/-!
# Real growth from the finite slab estimate

The order of choices is important. The error and the stretch bound
precede the base. The alphabet precedes the arbitrarily large real
shell. Both moments of the quotient map use these very same samples.
-/

noncomputable section
namespace Route.Growth

open Claim.IV Claim.Greenberg LU.Arithmetic
open Arch Core Scale Finset Filter

variable {q : ℚ} {A : Finset Mat} {n m u k D T B J : ℕ} {α : ℝ}

theorem to_window (b : Base q T k D (4*B*J) A)
    (hJ : 0 < J) (hk : (heightCost q+1)*B*J ≤ k)
    (hu : 10 ≤ u) (hp : Padding J n u) (hku : k ≤ u)
    (hlo : 1 < α) (hhi : α+lossRate J < 2)
    (hd : 2^40*(compact 4).card ≤ 2^u)
    (hb : ∀ r : ℕ, ((ball (Γ q) r).card:ℝ) ≤ (2:ℝ)^u*E ((α+lossRate J)*r))
    (hl : E ((α-lossRate J)*n) ≤ ((band (Γ q) n).card:ℝ))
    (hm : n ≤ k*m) (hm' : k*m ≤ B*n) (hs : Slab A (lossRate J) n m) :
    Window (Γ q) A D n m (cut k u) u (α+lossRate J) (lossRate J) := by
  have hk' : 0 < k := by have := b.index;omega
  obtain ⟨hr,_,hh⟩ := length_bounds hp hk' hku hm
  have hε : 0 ≤ lossRate J := by unfold lossRate;positivity
  have he := rate_room hp hJ
  refine ⟨by linarith,hhi.le,hu,hp.small,hp.terms,hd,?_,b.nontrivial,b.code,
    fun _ hx => (b.member _ hx).1,b.words (word_room hp hJ hk' hk hm'),
    hh,b.split_size hr,?_,hb,hs⟩
  · linarith [mul_nonneg hε (Nat.cast_nonneg n)]
  exact (Emono (by linarith : (α+lossRate J)*n-u ≤ (α-lossRate J)*n)).trans hl

theorem components {a b c d u : ℕ} (h : 10+a+b+c+d ≤ u) :
    10 ≤ u ∧ a ≤ u ∧ b ≤ u ∧ c ≤ 2^u ∧ d ≤ 2^u := by
  have h₂ : u ≤ 2^u := Nat.lt_two_pow_self.le
  omega

theorem real_growth (hflat : Estimate) : Core.RealGrowth := by
  intro q h
  by_contra hn
  obtain ⟨α,ha,ha',hα⟩ := exponent h.bad.1.ne' hn
  obtain ⟨T,hT,ht⟩ := count_upper h
  obtain ⟨C,_,hc⟩ := counting q
  obtain ⟨J,hJ,hε,hhi,hgap⟩ := choose_scale ha ha' C T
  have hj : 0 < J := by omega
  obtain ⟨⟨c,_,hball⟩,hbig⟩ := hα (lossRate J) hε
  obtain ⟨B,hB,hflat'⟩ := hflat (lossRate J) ((2:ℚ)^heightCost q) T hε
    (one_le_pow₀ (by norm_num)) hT
  obtain ⟨M,hM⟩ := eventually_atTop.1 hflat'
  have hR : 0 < 4*B*J := by positivity
  obtain ⟨k,hk,D,A,b⟩ := extract_base h hT ht hR (M+(heightCost q+1)*B*J)
  have hs := hM k (by omega) A D b.size b.ceiling b.nontrivial b.code
    (fun _ hx => (b.member _ hx).2)
  obtain ⟨V,hV⟩ := eventually_atTop.1 hs
  obtain ⟨U,hU⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ) < 2)
  let F := 4^q.den.primeFactors.card
  let Z := 2^40*(compact 4).card
  let W := 10+k+U+F+Z
  obtain ⟨n,hn,hlo⟩ := hbig (V+J*(3*J+1)+J*W)
  let u := pad J n
  have hp : Padding J n u := padding hJ (by omega)
  have hw : W ≤ u := padding_big hj (by omega)
  have hvar : 10+k+U+F+Z ≤ u := hw
  obtain ⟨hu,hku,hu',hS,hd⟩ := components hvar
  have hb (r : ℕ) : ((ball (Γ q) r).card:ℝ) ≤ (2:ℝ)^u*E ((α+lossRate J)*r) := by
    exact (hball r).trans (mul_le_mul_of_nonneg_right (hU.le.trans
      (pow_le_pow_right₀ (by norm_num) hu')) (Epos _).le)
  obtain ⟨m,hm,hm',hs⟩ := hV n (by omega)
  have hk' : 0 < k := by have := b.index;omega
  obtain ⟨_,hcut,_⟩ := length_bounds hp hk' hku hm
  have hm0 : 0 < m := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hm
    have := hp.small
    omega
  have w := to_window b hj (by omega) hu hp hku ha hhi hd hb hlo hm hm' hs
  exact finite_contradiction hc b w hS hR.ne' hm0 (power_room hp hm') hp hj hcut hgap

theorem from_estimates (hf : Estimate) (hs : Xu.Supply)
    {q : ℚ} (h0 : 0 < |q|) (hl : |q| < 4) :
    (Γ q : Set (SL ℚ)) = level q.num q.den ∧
      (Γ q).IsFiniteRelIndex (SL₂ (rationalsAt q.den)) ∧
      ((Γ q).relIndex (SL₂ (rationalsAt q.den)) : ℚ) = (q.num:ℚ)^2 *
        ∏ p ∈ q.num.natAbs.primeFactors, (1 - 1/(p:ℚ)^2) :=
  Core.reduced (real_growth hf) hs h0 hl

#print axioms real_growth
#print axioms from_estimates

end Route.Growth
