module

public import CoreRates
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Factors

@[expose] public section

-- Source module SpecScaleChoice
section

/-! Choosing a large real shell for an arbitrary denominator. The
loss from its density and the divisor count of D² together cost
one power of D after raising to any prescribed integer power R. -/

noncomputable section
namespace Route.Spec

open Finset Scale

variable {g : ℕ → ℝ} {w c D R : ℕ}

theorem choose_product (hD : 0 < D) (hw : 0 < w) (hc : 180*R*c ≤ w) :
    ∃ j : ℕ, 0 < j ∧ D^30 ≤ 2^(j*w) ∧
      ((2:ℕ)^(j*c))^(6*R) ≤ ((2:ℕ)^c)^(6*R)*D := by
  have hex : ∃ j : ℕ, D^30 ≤ 2^(j*w) :=
    ⟨D^30,Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hw))⟩
  let m := Nat.find hex
  let k := m-1
  have hm : D^30 ≤ 2^(m*w) := Nat.find_spec hex
  have hk : 2^(k*w) ≤ D^30 := by
    rcases Nat.eq_zero_or_pos m with hz | hz
    · have h0 : k = 0 := by unfold k;omega
      rw [h0,zero_mul,pow_zero]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · exact (lt_of_not_ge (Nat.find_min hex (show k < m by unfold k;omega))).le
  have ht : ((2:ℕ)^(k*c))^(6*R) ≤ D := by
    apply (Nat.pow_le_pow_iff_left (by decide : 30 ≠ 0)).mp
    rw [←pow_mul,←pow_mul]
    refine le_trans ?_ hk
    apply Nat.pow_le_pow_right (by decide)
    exact (show k*c*(6*R*30) = k*(180*R*c) by ring).le.trans (Nat.mul_le_mul_left _ hc)
  refine ⟨k+1,Nat.succ_pos _,hm.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold k;omega))),?_⟩
  rw [Nat.succ_mul,pow_add,mul_pow,mul_comm]
  exact Nat.mul_le_mul_left _ ht

theorem divisor_shell_cost {a U : ℕ} (hR : 0 < R) (hD : 0 < D)
    (he : ((2:ℕ)^a)^(6*R) ≤ U*D) :
    (((2:ℕ)^a)^3 * (D^2).divisors.card)^R ≤
      (1+U^2*divisorConstant (4*R))*D := by
  have ht := divisor_power (by positivity : 0 < 4*R) (by positivity : D^2 ≠ 0)
  have hu : U^2 * divisorConstant (4*R) ≤ (1+U^2 * divisorConstant (4*R))^4 :=
    (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ = (((2:ℕ)^a)^(6*R))^2 * (D^2).divisors.card^(4*R) := by
      rw [←pow_mul,mul_pow,←pow_mul,←pow_mul]
      rw [show 3*(R*4) = 6*R*2 by ring,mul_comm R 4,pow_mul 2 a, pow_mul (2^a)]
    _ ≤ (U*D)^2 * (divisorConstant (4*R)*D^2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left he 2) ht
    _ = U^2 * divisorConstant (4*R) * D^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hu
    _ = _ := (mul_pow _ _ _).symm

theorem density_gain (hg : Products (loss g)) (hR : 0 < R) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ D : ℕ, 0 < D → ∃ t a : ℕ,
      D^30 ≤ 2^t ∧ loss g t a ∧
      (((2:ℝ)^a)^3 * (D^2).divisors.card)^R ≤ U*D := by
  obtain ⟨w,c,hw,_,hc,hprod⟩ := hg (180*R)
  let W := ((2:ℕ)^c)^(6*R)
  let U := 1+W^2*divisorConstant (4*R)
  refine ⟨U,Nat.cast_nonneg _,?_⟩
  intro D hD
  obtain ⟨j,hj,hl,he⟩ := choose_product hD hw hc
  obtain ⟨t,ht,hg'⟩ := hprod j hj
  refine ⟨t,j*c,hl.trans (Nat.pow_le_pow_right (by decide) ht),hg',?_⟩
  have hu : (((2:ℕ)^(j*c))^3 * (D^2).divisors.card)^R ≤ U*D := divisor_shell_cost hR hD he
  exact_mod_cast hu

end Route.Spec
end
end

-- Source module SpecGrowth
section

/-! Descent for denominator-layer growth by integer exponents. -/

noncomputable section
namespace Route.Spec

open Finset Scale

def Growth (A : ℕ → ℝ) (R k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℕ, 0 < D → A D ^ R ≤ C * (D:ℝ)^k

def MultiBound (A g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ D t : ℕ, 0 < D → D^30 ≤ 2^t →
    A D * (g t)^3 ≤ C * ∑ d ∈ (D^2).divisors, A d / (d:ℝ)

def Spread (Q : ℕ) (A : ℕ → ℝ) : Prop :=
  ∀ k ≥ 8, ∃ d ∈ (Q^(16*k)).divisors,
    (2:ℝ)^(2*k) ≤ (Q^(16*k)).divisors.card * A d

variable {A g : ℕ → ℝ} {Q R k D : ℕ}

theorem growth_mono {j : ℕ} (h : Growth A R k) (hk : k ≤ j) : Growth A R j := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun d hd => (h d hd).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d from hd)) hk) hC

theorem peak_layer (A : ℕ → ℝ) (hD : 0 < D) :
    ∃ d ∈ (D^2).divisors, (∑ t ∈ (D^2).divisors, A t / (t:ℝ)) ≤
      (D^2).divisors.card * (A d / (d:ℝ)) := by
  have hi : (D^2).divisors.Nonempty :=
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by positivity⟩⟩
  obtain ⟨d,hd,ht⟩ := exists_max_image (D^2).divisors (fun i => A i / (i:ℝ)) hi
  refine ⟨d,hd,?_⟩
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum ht

theorem layer_quotient {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hd : d ∈ (D^2).divisors) (hb : A d ^ R ≤ C * (d:ℝ)^k) :
    (A d / (d:ℝ)) ^ R ≤ C * (D:ℝ)^(2*(k-R)) := by
  have hp : 0 < d := Nat.pos_of_mem_divisors hd
  have hl : (d:ℝ) ≤ (D:ℝ)^2 := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.dvd_of_mem_divisors hd)
  have hk : (d:ℝ)^k ≤ (d:ℝ)^(k-R+R) :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d from hp)) (by omega)
  rw [pow_add] at hk
  rw [div_pow,div_le_iff₀ (by positivity),pow_mul]
  refine hb.trans ((mul_le_mul_of_nonneg_left hk hC).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hl _) hC) (by positivity)

theorem growth_step (ha : ∀ D, 0 ≤ A D) (hm : MultiBound A g)
    (hg : Products (loss g)) (hR : 0 < R) (hb : Growth A R k) :
    Growth A R (2*(k-R)+1) := by
  obtain ⟨C,hC,hc⟩ := hm
  obtain ⟨B,hB,ht⟩ := hb
  obtain ⟨U,hU,hu⟩ := density_gain hg hR
  refine ⟨C^R*U*B,by positivity,?_⟩
  intro D hD
  obtain ⟨t,a,hscale,hl,he⟩ := hu D hD
  obtain ⟨d,hd,hmax⟩ := peak_layer A hD
  have hh : A D ≤ C * (((2:ℝ)^a)^3 * (D^2).divisors.card) * (A d / (d:ℝ)) := by
    calc
      _ ≤ A D * ((2:ℝ)^a*g t)^3 := le_mul_of_one_le_right (ha D) (one_le_pow₀ hl)
      _ = (A D * (g t)^3) * ((2:ℝ)^a)^3 := by ring
      _ ≤ (C * ((D^2).divisors.card * (A d / (d:ℝ)))) * ((2:ℝ)^a)^3 :=
        mul_le_mul_of_nonneg_right
          ((hc D t hD hscale).trans (mul_le_mul_of_nonneg_left hmax hC)) (by positivity)
      _ = _ := by ring
  have hq := layer_quotient hB hd (ht d (Nat.pos_of_mem_divisors hd))
  have hn := ha d
  refine (pow_le_pow_left₀ (ha D) hh R).trans ?_
  rw [mul_pow,mul_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he (pow_nonneg hC R)) hq
    (by positivity) (by positivity)).trans_eq (by rw [pow_succ (D:ℝ)];ring)

theorem growth_collapse (ha : ∀ D, 0 ≤ A D) (hm : MultiBound A g)
    (hg : Products (loss g)) (hR : 0 < R) (hk : k ≤ 2*R-2) (hb : Growth A R k) :
    Growth A R 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases le_or_gt k 1 with hu | hu
    · exact growth_mono hb hu
    have hs : 2*(k-R)+1 < k := by omega
    exact ih _ hs (hs.le.trans hk) (growth_step ha hm hg hR hb)

theorem spread_excludes (hQ : Q ≠ 0) (ha : ∀ D, 0 ≤ A D)
    (hs : Spread Q A) (hR : 16*Q+1 ≤ R) (hb : Growth A R 1) : False := by
  obtain ⟨C,hC,h⟩ := hb
  let B := (divisorConstant R:ℝ)*C
  obtain ⟨k₀,hk₀⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 2)
  let k := k₀+8
  have hk : B < (2:ℝ)^k := hk₀.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  let T := Q^(16*k)
  have ht : 0 < T := by unfold T;positivity
  obtain ⟨d,hd,hu⟩ := hs k (Nat.le_add_left _ _)
  have hp : 0 < d := Nat.pos_of_mem_divisors hd
  have hT : (T:ℝ) ≤ (2:ℝ)^(Q*(16*k)) := by
    have hh : Q ≤ 2^Q := Nat.lt_two_pow_self.le
    unfold T
    rw [pow_mul (2:ℝ) Q]
    exact_mod_cast Nat.pow_le_pow_left hh (16*k)
  have hc : A d ^ R ≤ C * (T:ℝ) := by
    have he := h d hp
    rw [pow_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_of_dvd ht (Nat.dvd_of_mem_divisors hd))) hC)
  have hv : (T.divisors.card:ℝ)^R ≤ divisorConstant R * (T:ℝ) := by
    exact_mod_cast divisor_power (by omega : 0 < R) ht.ne'
  have hh : k+Q*(16*k)+Q*(16*k) ≤ 2*k*R := by
    nlinarith only [Nat.mul_le_mul_left k hR,Nat.zero_le k]
  have ha' := ha d
  have halt : (2:ℝ)^(2*k*R) < 2^(2*k*R) := by
    calc
      _ ≤ ((T.divisors.card:ℝ)*A d)^R := by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) hu _
      _ ≤ (divisorConstant R * (T:ℝ))*(C*T) := by
        rw [mul_pow]
        exact mul_le_mul hv hc (by positivity) (by positivity)
      _ = B*(T:ℝ)*(T:ℝ) := by unfold B;ring
      _ < (2:ℝ)^k*T*T := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hk (by positivity))
        (by positivity)
      _ ≤ (2:ℝ)^k*2^(Q*(16*k))*2^(Q*(16*k)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (by positivity)) hT (by positivity) (by positivity)
      _ ≤ _ := by rw [←pow_add,←pow_add]; exact pow_le_pow_right₀ (by norm_num) hh
  exact lt_irrefl _ halt

end Route.Spec
end
end

-- Source module SpecFull
section

/-! Rigidity of the denominator support and full growth at a single
finite place, given the mixed incidence inequality. -/

noncomputable section
namespace Route.Spec

open Finset Claim.IV Claim.Greenberg Core Arch Scale
open LU.Arithmetic.Greenberg.Denominator

variable {q : ℚ} {p r R D : ℕ}

def countLayer (q : ℚ) (D : ℕ) : ℝ := (exactLayer (Γ q) D).card

theorem countLayer_nonneg (q : ℚ) (D : ℕ) : 0 ≤ countLayer q D := Nat.cast_nonneg _

theorem seed_spread (h : Least q) : Spread q.den (countLayer q) := by
  intro k hk
  obtain ⟨d,hd,hb⟩ := h.seed_layer hk
  refine ⟨d,hd,?_⟩
  unfold countLayer
  exact_mod_cast hb

theorem count_two_primes (h : Least q) (hp : p ∈ q.den.primeFactors)
    (hr : r ∈ q.den.primeFactors) (hne : p ≠ r) (hD : 0 < D) :
    (exactLayer (Γ q) D).card ≤ fiberCost * (2*D) := by
  let u := p^(D.factorization p)
  let v := r^(D.factorization r)
  have hco : u.Coprime v := (((Nat.coprime_primes
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hr)).mpr hne).pow_left
    _).pow_right _
  have hd : u*v ≤ D := Nat.le_of_dvd hD (hco.mul_dvd_of_dvd_of_dvd
    (Nat.ordProj_dvd D p) (Nat.ordProj_dvd D r))
  rcases le_total u v with he | he
  · refine (h.layer_le hp D).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    rw [two_mul,pow_add]
    exact (Nat.mul_le_mul_left u he).trans hd
  · refine (h.layer_le hr D).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    rw [two_mul,pow_add]
    exact (Nat.mul_le_mul_right v he).trans hd

theorem two_prime_growth (h : Least q) (hp : p ∈ q.den.primeFactors)
    (hr : r ∈ q.den.primeFactors) (hne : p ≠ r) (R : ℕ) :
    Growth (countLayer q) R R := by
  refine ⟨((fiberCost:ℝ)*2)^R,by positivity,?_⟩
  intro D hD
  have hh : countLayer q D ≤ (fiberCost:ℝ)*2*D := by
    rw [mul_assoc]
    unfold countLayer
    exact_mod_cast count_two_primes h hp hr hne hD
  rw [←mul_pow]
  exact pow_le_pow_left₀ (countLayer_nonneg q D) hh R

theorem exact_prime (hp : p.Prime) {e : ℕ} (he : q.den = p^e)
    (hx : (exactLayer (Γ q) D).Nonempty) : ∃ n : ℕ, D = p^n := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨hg,hd,_⟩ := mem_exact.mp hx
  obtain ⟨m,hm⟩ := member_clears hg
  have hh := (hd.2 _).mp hm
  rw [he,←pow_mul] at hh
  obtain ⟨n,_,h⟩ := (Nat.dvd_prime_pow hp).mp hh
  exact ⟨n,h⟩

theorem deficient_prime (hp : p.Prime) {e : ℕ} (he : q.den = p^e)
    (hn : ¬ Seeds (loss (finiteRate (Γ q) p))) :
    ∃ R ≥ 16*q.den+1, Growth (countLayer q) R (2*R-2) := by
  obtain ⟨R₀,hb⟩ := Place.no_seed_growth hp hn
  let R := 16*q.den+1+R₀
  obtain ⟨C,hC,h⟩ := hb R (Nat.le_add_left _ _)
  refine ⟨R,Nat.le_add_right _ _,C,hC,?_⟩
  intro D _
  rcases (exactLayer (Γ q) D).eq_empty_or_nonempty with hz | hx
  · have hR : R ≠ 0 := by unfold R;omega
    rw [countLayer,hz,card_empty,Nat.cast_zero,zero_pow hR]
    positivity
  obtain ⟨n,rfl⟩ := exact_prime hp he hx
  rw [countLayer,Nat.cast_pow]
  exact h n

theorem full_growth (h : Least q) (hb : Blocks (realRate (Γ q)))
    (hm : MultiBound (countLayer q) (realRate (Γ q))) (hR : 16*q.den+1 ≤ R)
    {k : ℕ} (hk : k ≤ 2*R-2) (hg : Growth (countLayer q) R k) : False := by
  have hprod := blocks_products (bound_real (Γ q) le_rfl) hb
  have hf := growth_collapse (countLayer_nonneg q) hm hprod (by omega : 0 < R) hk hg
  exact spread_excludes q.den_ne_zero (countLayer_nonneg q) (seed_spread h) hR hf

theorem forced_prime_power (h : Least q) (hb : Blocks (realRate (Γ q)))
    (hm : MultiBound (countLayer q) (realRate (Γ q))) (hp : p.Prime) (hd : p ∣ q.den) :
    q.den = p^q.den.primeFactorsList.length := by
  apply Nat.eq_prime_pow_of_unique_prime_dvd q.den_ne_zero
  intro r hr hrq
  by_contra hne
  let R := 16*q.den+2
  have hgr := two_prime_growth h
    (Nat.mem_primeFactors.mpr ⟨hr,hrq,q.den_ne_zero⟩)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,q.den_ne_zero⟩) hne R
  exact full_growth h hb hm (by unfold R;omega) (by unfold R;omega) hgr

theorem prime_seeds (h : Least q) (hb : Blocks (realRate (Γ q)))
    (hm : MultiBound (countLayer q) (realRate (Γ q))) (hp : p.Prime) (hd : p ∣ q.den) :
    Seeds (loss (finiteRate (Γ q) p)) := by
  have he := forced_prime_power h hb hm hp hd
  by_contra hn
  obtain ⟨R,hR,hg⟩ := deficient_prime hp he hn
  exact full_growth h hb hm hR le_rfl hg

end Route.Spec
end
end
