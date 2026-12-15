module

public import AngleCensus

@[expose] public section

-- Source module PowerScale
section

/-!
# Arbitrary positive power savings in the two moment bounds

The same factor B works for both scales after decreasing the smaller
exponent if needed. Constants in the integer bootstrap may depend on B.
-/

namespace Route.Core

open Scale Incidence

/-- Denominators have been cleared so zero densities cause no problem. -/
def PowerMidpoint (f g : ℕ → ℝ) (K B : ℕ) : Prop :=
  ∀ n ≥ K, ∀ t ≥ K,
    (2:ℝ)^(2*n)*(g t)^3*(f n)^2 ≤
      2^K*(f n+1/2^(t/B))*mass f (2*n+K)

variable {f g : ℕ → ℝ} {n a t d K B : ℕ}

theorem power_error (hB : 0 < B) (ha : loss f n a) (ht : B*a ≤ t) :
    1/(2:ℝ)^(t/B) ≤ f n := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact ha.mono (show a ≤ t/B by rw [Nat.le_div_iff_mul_le hB,mul_comm];exact ht)

theorem reduce_power (hB : 0 < B) (hf : Bounded f K) (hmid : PowerMidpoint f g K B)
    (hn : K ≤ n) (ht : K ≤ t) (ha : loss f n a) (hd : loss g t d)
    (hscale : B*a ≤ t) :
    (2:ℝ)^(2*n) ≤ 2^(a+3*d+K+1)*mass f (2*n+K) := by
  let W := mass f (2*n+K)
  have hw : 0 ≤ W := mass_nonneg hf _
  have h₀ : 1 ≤ (2:ℝ)^(a+3*d)*((g t)^3*f n) := by
    have h₁ : 1 ≤ ((2:ℝ)^d*g t)^3 := one_le_pow₀ hd
    have h₂ : 1 ≤ ((2:ℝ)^a*f n)*((2:ℝ)^d*g t)^3 := one_le_mul_of_one_le_of_one_le ha h₁
    rw [pow_add,mul_comm 3 d,pow_mul]
    rw [mul_pow] at h₂
    exact h₂.trans_eq (by ring)
  have ht₁ : (2:ℝ)^(2*n)*((g t)^3*f n) ≤ 2^(K+1)*W := by
    apply le_of_mul_le_mul_right _ ha.pos
    calc
      _ = (2:ℝ)^(2*n)*(g t)^3*(f n)^2 := by ring
      _ ≤ _ := hmid n hn t ht
      _ ≤ 2^K*(f n+f n)*W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (f n)) (power_error hB ha hscale)) (by positivity)) hw
      _ = _ := by rw [pow_succ];ring
  calc
    (2:ℝ)^(2*n) ≤ 2^(2*n)*(2^(a+3*d)*((g t)^3*f n)) := le_mul_of_one_le_right (by positivity) h₀
    _ = 2^(a+3*d)*(2^(2*n)*((g t)^3*f n)) := by ring
    _ ≤ 2^(a+3*d)*(2^(K+1)*W) := mul_le_mul_of_nonneg_left ht₁ (by positivity)
    _ = _ := by rw [←mul_assoc,←pow_add,←add_assoc]

theorem power_step (hB : 0 < B) (hf : Bounded f K) (hmid : PowerMidpoint f g K B) :
    Step (loss f) (loss g) (B+2*K+7) := by
  intro n a ha hn ha₀ t d hd ht hd₀
  have hk := Nat.le_mul_of_pos_right (B+2*K+7) ha₀
  have ht' : B*a ≤ t := (Nat.mul_le_mul_right _ (by omega : B ≤ B+2*K+7)).trans ht
  obtain ⟨m,h₁,h₂,h₃⟩ := nearby hf (reduce_power hB hf hmid (by omega) (by omega) ha hd ht')
  have he : a+3*d+K+1+K+3 ≤ a+(B+2*K+7)*d := by
    have hh := Nat.le_mul_of_pos_right (B+2*K+4) hd₀
    rw [show (B+2*K+7)*d = (B+2*K+4)*d+3*d by ring]
    omega
  have h₄ := Nat.le_mul_of_pos_left a (by omega : 0 < B+2*K+7)
  exact ⟨m,by rw [mul_add (B+2*K+7)];omega,by omega,h₃.mono he⟩

def Incidences (G : Type*) [Group G] [DecidableEq G] (f g : ℕ → ℝ) (K B : ℕ) : Prop :=
  ∀ n ≥ K, ∀ t ≥ K,
    Configuration G (f n) (g t) (1/(2:ℝ)^(t/B))
      (mass f (2*n+K)/2^(2*n)) (2^K)

variable {G : Type*} [Group G] [DecidableEq G]

theorem incidence_bound (hf : Bounded f K) (hg : Bounded g K)
    (h : Incidences G f g K B) : PowerMidpoint f g (6*K) B := by
  intro n hn t ht
  have hn' : K ≤ n := by omega
  have ht' : K ≤ t := by omega
  have h₁ := amplify (h n hn' t ht') (hf n).1 (hg t).1 (by positivity)
    (div_nonneg (mass_nonneg hf _) (by positivity)) (by positivity)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),←pow_mul,mul_comm K 6] at h₁
  rw [mul_assoc ((2:ℝ)^(2*n)),mul_comm ((2:ℝ)^(2*n))]
  exact h₁.trans (mul_le_mul_of_nonneg_left (mass_mono hf (by omega))
    (mul_nonneg (by positivity) (add_nonneg (hf n).1 (by positivity))))

theorem power_density (hB : 0 < B) (hf : Bounded f K) (hg : Bounded g K)
    (hs : Seeds (loss f)) (hb : Blocks g)
    (h₁ : Incidences G f g K B) (h₂ : Incidences G g f K B) :
    ∃ T : ℕ, ∀ u ≥ T, ∃ j ≥ 2^(u^100), 1 ≤ (2:ℝ)^(u^102)*f j := by
  have htree := power_step hB (enlarge hf) (incidence_bound hf hg h₁)
  have hreal := power_step hB (enlarge hg) (incidence_bound hg hf h₂)
  have hprod := blocks_products hg hb
  have hcurve := bootstrap (by omega) hs (products_seeds hprod) hprod htree hreal htree
  obtain ⟨T,hT⟩ := iterate_at_scale hs hcurve
  refine ⟨T,?_⟩
  intro u hu
  obtain ⟨j,a,hf,hj,_,ha⟩ := hT u hu
  exact ⟨j,hj,hf.mono ha⟩

end Route.Core
end

-- Source module FarCross
section

/-!
# The reverse step needs only the range t ≥ K n

Before a real step allow a larger loss A so that the auxiliary cost
is at most A/1000. This preserves the upper envelope for the
hundredth power. Only the finite-place step needs t near the loss.
-/

namespace Route.Core

open Scale

variable {F : Family} {g : ℕ → ℝ} {K C M n a d v : ℕ}

def FarStep (D F : Family) (K : ℕ) : Prop :=
  ∀ n a, D n a → K ≤ n → 0 < a → a ≤ n → ∀ t d, F t d → K*n ≤ t → 0 < d →
    ∃ m, 2*n ≤ m+K*(a+d) ∧ m ≤ 2*n+K ∧ D m (a+K*d)

def start (K C : ℕ) : ℕ := (4*K*(1000*K))^100*(C*K)

theorem start_le (hn : 0 < n) (hl : start K C ≤ n)
    (hd : d^100 ≤ C*(K*n)) : 4*K*(1000*K*d) ≤ n := by
  have h : (4*K*(1000*K*d))^100 ≤ n^100 := by
    calc
      _ = (4*K*(1000*K))^100*d^100 := by rw [←mul_assoc,mul_pow]
      _ ≤ (4*K*(1000*K))^100*(C*(K*n)) := Nat.mul_le_mul_left _ hd
      _ = start K C*n := by unfold start;ring
      _ ≤ n*n := Nat.mul_le_mul_right _ hl
      _ = n^2 := (sq n).symm
      _ ≤ _ := Nat.pow_le_pow_right hn (by decide)
  by_contra! he
  exact (Nat.pow_lt_pow_left he (by decide : (100:ℕ) ≠ 0)).not_ge h

theorem far_hop (hK : 0 < K) (hr : FarStep (loss g) F K)
    (hf : ∀ v : ℕ, 0 < v → ∃ t d, F t d ∧ v ≤ t ∧ 0 < d ∧ d^100 ≤ C*v)
    (hM : (1000*K)^100*(C*K) ≤ M)
    (hg : loss g n a) (ha : 0 < a) (hn : 4*K*a ≤ n) (hl : start K C ≤ n)
    (hm : a^100 ≤ M*n) :
    ∃ m b, loss g m b ∧ 3*n ≤ 2*m ∧ m ≤ 3*n ∧ 0 < b ∧ 4*K*b ≤ m ∧ b^100 ≤ M*m := by
  have h₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨t,d,ht,hs,hd,hc⟩ := hf (K*n) (by positivity)
  let A := max a (1000*K*d)
  have ha' : a ≤ A := le_max_left _ _
  have hA := ha.trans_le ha'
  have hn' : 4*K*A ≤ n := by
    unfold A
    rcases le_total a (1000*K*d) with e|e
    · rw [max_eq_right e]
      exact start_le h₀ hl hc
    · rwa [max_eq_left e]
  have h₁ : A^100 ≤ M*n := by
    rcases le_total a (1000*K*d) with he|he
    · rw [show A = 1000*K*d from max_eq_right he,mul_pow]
      exact (Nat.mul_le_mul_left _ hc).trans
        ((show (1000*K)^100*(C*(K*n)) = (1000*K)^100*(C*K)*n by ring).le.trans
          (Nat.mul_le_mul_right _ hM))
    · rwa [show A = a from max_eq_left he]
  have h₂ := (Nat.le_mul_of_pos_right (4*K) hA).trans hn'
  have h₃ := (Nat.le_mul_of_pos_left A (by positivity : 0 < 4*K)).trans hn'
  obtain ⟨m,h₄,h₅,h₆⟩ := hr n A (hg.mono ha') (by omega) hA h₃ t d ht hs hd
  have hhop := step_hop hK hA hn' (le_max_right a (1000*K*d)) h₄ h₅ h₆
  exact ⟨m,_,hhop.mem,hhop.grow,hhop.upper,hA.trans_le hhop.old,
    hhop.propagate hn',hhop.power h₁⟩

theorem far_reach (hK : 0 < K) (hr : FarStep (loss g) F K)
    (hf : ∀ v : ℕ, 0 < v → ∃ t d, F t d ∧ v ≤ t ∧ 0 < d ∧ d^100 ≤ C*v)
    (hM : (1000*K)^100*(C*K) ≤ M)
    (A : ℕ) (hA : 3 ≤ A) (k : ℕ)
    (hg : loss g n a) (ha : 0 < a) (hn : 4*K*a ≤ n) (hl : start K C ≤ n)
    (hm : a^100 ≤ M*n) (hu : n ≤ A*v) (hk : v ≤ n+k) :
    ∃ r d, loss g r d ∧ v ≤ r ∧ 0 < d ∧ d^100 ≤ (M*A)*v := by
  induction k generalizing n a with
  | zero =>
    rw [Nat.add_zero] at hk
    exact ⟨n,a,hg,hk,ha,hm.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hu)⟩
  | succ k ih =>
    by_cases h : v ≤ n
    · exact ⟨n,a,hg,h,ha,hm.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hu)⟩
    obtain ⟨m,b,hb,h₁,h₂,h₃,h₄,h₅⟩ := far_hop hK hr hf hM hg ha hn hl hm
    have h₆ : m ≤ A*v := h₂.trans (Nat.mul_le_mul hA (by omega))
    have h₇ : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact ih hb h₃ h₄ (by omega) h₅ h₆ (by omega)

theorem far_cross (hK : 0 < K) (hr : FarStep (loss g) F K)
    (hf : Cross F) (hg : Seeds (loss g)) : Cross (loss g) := by
  obtain ⟨C,_,hc⟩ := hf
  obtain ⟨n,a,he,hl,hn⟩ := hg (4*K) (start K C+1)
  let M := (1000*K)^100*(C*K)+a^100
  have ha : 0 < a := by omega
  have h₀ := (Nat.le_mul_of_pos_left a (by positivity : 0 < 4*K)).trans hn
  have h₁ : 0 < n := ha.trans_le h₀
  have hm : a^100 ≤ M*n := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right M h₁)
  have hp : 0 < M := lt_of_lt_of_le (by positivity : 0 < a^100) (Nat.le_add_left _ _)
  refine ⟨M*(3+n),by positivity,?_⟩
  intro v hv
  exact far_reach hK hr hc (Nat.le_add_right _ _) (3+n) (by omega) v he ha hn
    (by omega) hm ((show n ≤ 3+n by omega).trans (Nat.le_mul_of_pos_right _ hv)) (by omega)

theorem asymmetric (hK : 0 < K) (hf : Seeds F) (hg : Products (loss g))
    (ht : Step F (loss g) K) (hr : FarStep (loss g) F K) : Curved F := by
  have hfirst := cross hf (slow_of_small hK ht (products_small hK hg))
  exact curved_of_cross hK ht (far_cross hK hr hfirst (products_seeds hg))

end Route.Core
end

-- Source module CoreMoments
section

/-!
# From two concrete second moments to the required denominator counts

All locations, bins, and sets are fixed functions of the group and the
two integer scales. No existential witness for quotient sets is required.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg Arch Return Finset Scale Collision

variable {G : Subgroup Mat} {p n t K B : ℕ}

def TreeMoment (G : Subgroup Mat) (p K B : ℕ) : Prop :=
  ∀ n ≥ K, ∀ t ≥ K,
    energy (mix (layer G p n) (band G t)) (Place.location p) ≤
      2^K*(p:ℝ)^(2*n)*(2^(2*t))^2 * finiteRate G p n *
        (finiteRate G p n + 1/2^(t/B))

def RealMoment (G : Subgroup Mat) (p K B : ℕ) : Prop :=
  ∀ n ≥ K, ∀ t ≥ K,
    energy (mix (band G n) (layer G p t)) (Arch.location n) ≤
      2^K*(2:ℝ)^(2*n)*((p:ℝ)^(2*t))^2 * realRate G n *
        (realRate G n + 1/2^(t/B))

theorem tree_incidence (hp : p.Prime) (hk : threshold ≤ K) (hm : TreeMoment G p K B) :
    Incidences Mat (finiteRate G p) (realRate G) K B := by
  intro n hn t ht
  let S := mix (layer G p n) (band G t)
  have hp₀ := hp.pos
  have hs : ∀ x ∈ S, Place.e p x = n := fun _ hx => Place.e_shell hp (left_data hx).2.1
  have hw : ∀ x ∈ S, Wide t x := fun _ hx => (left_data hx).2.2
  refine ⟨S, Place.location p,bucket t,(p:ℝ)^(2*n),2^(2*t),by positivity,by positivity,
    left_measure G hp hk n t,?_,hm n hn t ht,?_⟩
  · have h : ((S.image (bucket t)).card:ℝ) ≤ 2^20*2^(2*t) := by
      exact_mod_cast bucket_size S hw
    exact h.trans (mul_le_mul_of_nonneg_right (constant_le hk (by decide)) (by positivity))
  · refine (Place.support_mass hp S (bucket t) hs (layer G p)
      (fun _ hx _ hv => left_quot hp hx hv) K).trans ?_
    have hn₀ := mass_nonneg (bound_finite G hp hk) (2*n+K)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (two_le hk) (sq_nonneg _)) (div_nonneg hn₀ (by positivity))

theorem real_incidence (hp : p.Prime) (hk : threshold ≤ K) (hm : RealMoment G p K B) :
    Incidences Mat (realRate G) (finiteRate G p) K B := by
  intro n hn t ht
  let S := mix (band G n) (layer G p t)
  have hp₀ := hp.pos
  have hs : ∀ x ∈ S, Place.e p x = t := fun _ hx => Place.e_shell hp (right_data hx).2.1
  have hw : ∀ x ∈ S, Wide n x := fun _ hx => (right_data hx).2.2
  refine ⟨S,Arch.location n,Place.vertex p,2^(2*n),(p:ℝ)^(2*t),by positivity,by positivity,
    right_measure G hp hk n t,?_,hm n hn t ht,?_⟩
  · have h : ((S.image (Place.vertex p)).card:ℝ) ≤ 2*p^(2*t) := by
      exact_mod_cast Place.vertex_bound hp S hs
    exact h.trans (mul_le_mul_of_nonneg_right (two_le hk) (by positivity))
  · have hk₀ := threshold_large hk
    refine (Arch.support_mass S (Place.vertex p) hw (band G)
      (fun _ _ hy => (mem_band.mp hy).2.2.1)
      (fun _ hx _ hv => right_quot hp hx hv) (by omega : 9 ≤ K)).trans ?_
    have hn₀ := mass_nonneg (bound_real G hk) (2*n+K)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (constant_le hk le_rfl) (sq_nonneg _))
      (div_nonneg hn₀ (by positivity))

theorem dense_layers (hp : p.Prime)
    (hs : Seeds (loss (finiteRate G p))) (hb : Blocks (realRate G))
    (hk : threshold ≤ K) (hB : 0 < B)
    (ht : TreeMoment G p K B) (hr : RealMoment G p K B) :
    ∃ T : ℕ, ∀ u ≥ T, ∃ j ≥ 2^(u^100), 1 ≤ (2:ℝ)^(u^102)*finiteRate G p j :=
  power_density hB (bound_finite G hp hk) (bound_real G hk) hs hb
    (tree_incidence hp hk ht) (real_incidence hp hk hr)

end Route.Core
end
end

-- Source module FarMoments
section

/-!
# One-way use of the angular bound

For the real midpoint the denominator need only be large relative to
the entire shell radius. In this range an upper bound per location
suffices and there is no small-scale angular error term.
-/

namespace Route.Core

open Arch Scale Collision Incidence

variable {G : Subgroup Mat} {p n t a d K B : ℕ}

def FarMoment (G : Subgroup Mat) (p K : ℕ) : Prop :=
  ∀ n ≥ K, ∀ t ≥ K*n,
    energy (mix (band G n) (layer G p t)) (Arch.location n) ≤
      2^K*(2:ℝ)^(2*n)*((p:ℝ)^(2*t))^2 * realRate G n * realRate G n

theorem far_incidence (hp : p.Prime) (hk : threshold ≤ K) (hm : FarMoment G p K)
    (hn : K ≤ n) (ht : K*n ≤ t) :
    Configuration Mat (realRate G n) (finiteRate G p t) 0
      (mass (realRate G) (2*n+K)/2^(2*n)) (2^K) := by
  let S := mix (band G n) (layer G p t)
  have hp₀ := hp.pos
  have hs : ∀ x ∈ S, Place.e p x = t := fun _ hx => Place.e_shell hp (right_data hx).2.1
  have hw : ∀ x ∈ S, Wide n x := fun _ hx => (right_data hx).2.2
  refine ⟨S,Arch.location n,Place.vertex p,2^(2*n),(p:ℝ)^(2*t),by positivity,by positivity,
    right_measure G hp hk n t,?_,by rw [add_zero];exact hm n hn t ht,?_⟩
  · have h : ((S.image (Place.vertex p)).card:ℝ) ≤ 2*p^(2*t) := by
      exact_mod_cast Place.vertex_bound hp S hs
    exact h.trans (mul_le_mul_of_nonneg_right (two_le hk) (by positivity))
  · have hk₀ := threshold_large hk
    refine (Arch.support_mass S (Place.vertex p) hw (band G)
      (fun _ _ hy => (mem_band.mp hy).2.2.1)
      (fun _ hx _ hv => right_quot hp hx hv) (by omega : 9 ≤ K)).trans ?_
    have hn₀ := mass_nonneg (bound_real G hk) (2*n+K)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (constant_le hk le_rfl) (sq_nonneg _))
      (div_nonneg hn₀ (by positivity))

theorem incidence_mass {f g : ℕ → ℝ} (hf : Bounded f K) (ha : loss f n a) (hd : loss g t d)
    (h : Configuration Mat (f n) (g t) 0 (mass f (2*n+K)/2^(2*n)) (2^K)) :
    (2:ℝ)^(2*n) ≤ 2^(a+3*d+6*K)*mass f (2*n+K) := by
  have he := amplify h ha.pos.le hd.pos.le le_rfl
    (div_nonneg (mass_nonneg hf _) (by positivity)) (by positivity)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),←pow_mul,mul_comm K 6,add_zero] at he
  have h₀ : 1 ≤ (2:ℝ)^(a+3*d)*((g t)^3*f n) := by
    have h₁ : 1 ≤ ((2:ℝ)^d*g t)^3 := one_le_pow₀ hd
    have h₂ : 1 ≤ ((2:ℝ)^a*f n)*((2:ℝ)^d*g t)^3 := one_le_mul_of_one_le_of_one_le ha h₁
    rw [pow_add,mul_comm 3 d,pow_mul]
    rw [mul_pow] at h₂
    exact h₂.trans_eq (by ring)
  have h₃ : (g t)^3*f n*2^(2*n) ≤ 2^(6*K)*mass f (2*n+K) := by
    apply le_of_mul_le_mul_right _ ha.pos
    calc
      _ = (g t)^3*(f n)^2*2^(2*n) := by ring
      _ ≤ _ := he
      _ = _ := by ring
  calc
    _ ≤ 2^(a+3*d)*((g t)^3*f n)*2^(2*n) := le_mul_of_one_le_left (by positivity) h₀
    _ = 2^(a+3*d)*((g t)^3*f n*2^(2*n)) := by ring
    _ ≤ 2^(a+3*d)*(2^(6*K)*mass f (2*n+K)) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by rw [←mul_assoc,←pow_add]

theorem far_step (hp : p.Prime) (hk : threshold ≤ K) (hm : FarMoment G p K) (B : ℕ) :
    FarStep (loss (realRate G)) (loss (finiteRate G p)) (B+2*(6*K)+7) := by
  intro n a ha hn _ _ t d hd ht hd₀
  have ht' : K*n ≤ t := (Nat.mul_le_mul_right n (by omega : K ≤ B+2*(6*K)+7)).trans ht
  have h := far_incidence hp hk hm (by omega : K ≤ n) ht'
  have hf := bound_real G hk
  obtain ⟨m,h₁,h₂,h₃⟩ := nearby hf (incidence_mass hf ha hd h)
  have he : a+3*d+6*K+K+3 ≤ a+(B+2*(6*K)+7)*d := by
    have hh := Nat.le_mul_of_pos_right (B+2*(6*K)+4) hd₀
    rw [show (B+2*(6*K)+7)*d = (B+2*(6*K)+4)*d+3*d by ring]
    omega
  have h₄ := Nat.le_mul_of_pos_left a (by omega : 0 < B+2*(6*K)+7)
  exact ⟨m,by rw [mul_add (B+2*(6*K)+7)];omega,by omega,h₃.mono he⟩

theorem asymmetric_density (hp : p.Prime)
    (hs : Seeds (loss (finiteRate G p))) (hb : Blocks (realRate G))
    (hk : threshold ≤ K) (hB : 0 < B)
    (ht : TreeMoment G p K B) (hr : FarMoment G p K) :
    ∃ T : ℕ, ∀ u ≥ T, ∃ j ≥ 2^(u^100), 1 ≤ (2:ℝ)^(u^102)*finiteRate G p j := by
  have hf := bound_finite G hp hk
  have hg := bound_real G hk
  have h₁ := power_step hB (enlarge hf) (incidence_bound hf hg (tree_incidence hp hk ht))
  have h₂ := far_step hp hk hr B
  have hc := asymmetric (by omega) hs (blocks_products hg hb) h₁ h₂
  obtain ⟨T,hT⟩ := iterate_at_scale hs hc
  refine ⟨T,?_⟩
  intro u hu
  obtain ⟨j,a,hf,hj,_,ha⟩ := hT u hu
  exact ⟨j,hj,hf.mono ha⟩

end Route.Core
end
