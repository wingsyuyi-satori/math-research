module

public import PlaceMoment
public import SpecLattice
public import SpecGrowth

@[expose] public section

-- Source module PlaceLatticeFibers
section

/-!
# Low-conductor point fibers in the integral shell
-/

noncomputable section

namespace Route.Place

open Claim.Greenberg Core Arch Finset Spec
open scoped Classical

variable {D t : ℕ} {T : Finset integral}

def shellBudget (t : ℕ) := 4*latticeConstant*(2:ℝ)^(2*t)

theorem shellBudget_nonneg (t : ℕ) : 0 ≤ shellBudget t :=
  mul_nonneg (mul_nonneg (by norm_num) latticeConstant_nonneg) (by positivity)

theorem shellBudget_eq (t : ℕ) :
    latticeConstant * (((2^(t+1):ℕ):ℝ))^2 = shellBudget t := by
  push_cast
  rw [shellBudget,Nat.mul_comm 2 t,pow_mul,pow_succ]
  ring

theorem transporter_cancel {x d b : ℝ} (hd : 0 < d) (h : x*(d^2)^3 ≤ d^4*b) :
    x ≤ b/d^2 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < d^4 by positivity)
  exact (le_of_eq (by ring : d^4*(x*d^2) = x*(d^2)^3)).trans h

theorem shell_transport [NeZero D] (ht : D^30 ≤ 2^t)
    (hT : ∀ u ∈ T, u.val ∈ compact (2^(t+1))) (x y : Sphere D) :
    ((T.filter fun u => u • x = y).card:ℝ) ≤ shellBudget t/(D:ℝ)^2 := by
  let V := T.filter fun u => u • x = y
  let W := transport (SLMod (D^2)) x y
  let f := reduce (D^2)
  have hm : ∀ u ∈ V, f u ∈ W := by
    intro u hu
    rw [mem_transport]
    exact (reduce_smul u x).trans (mem_filter.mp hu).2
  have hD : (D^2)^15 ≤ 2^(t+1) := by
    rw [←pow_mul]
    exact ht.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))
  have hf (g) (_hg : g ∈ W) :
      ((V.filter fun u => f u = g).card:ℝ) * ((D:ℝ)^2)^3 ≤ shellBudget t := by
    rw [←Nat.cast_pow,←shellBudget_eq]
    apply lattice_reduction _ (NeZero.ne (D^2)) hD
    · intro u hu
      exact hT u (mem_filter.mp (mem_filter.mp hu).1).1
    intro u hu v hv
    exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  have hsize : (W.card:ℝ) ≤ (D:ℝ)^4 := by exact_mod_cast transport_bound x y
  apply transporter_cancel (Nat.cast_pos.mpr (NeZero.pos D))
  change (V.card:ℝ) * ((D:ℝ)^2)^3 ≤ _
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum,sum_mul]
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hsize (shellBudget_nonneg t)

end Route.Place
end
end

-- Source module PlaceLattice
section

/-!
# Second moment at an arbitrary denominator of low conductor

A point of the finite sphere has at most the transporter budget
for each possible first factor. This argument uses no primality
condition on the denominator or size restriction on the first factor.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg Arch Core Finset Collision Return Spec
open scoped Classical

variable {D t : ℕ} {S H : Finset Mat}

theorem shell_compact (hh : ∀ h ∈ H, Clears 1 h ∧ Shell t h) :
    H ⊆ compact (2^(t+1)) := by
  intro x hx
  refine mem_compact.mpr ⟨(hh x hx).1,?_⟩
  push_cast
  exact (hh x hx).2.2.le

theorem shell_count (hh : ∀ h ∈ H, Clears 1 h ∧ Shell t h) :
    (H.card:ℝ) ≤ shellBudget t := by
  rw [←shellBudget_eq]
  exact (Nat.cast_le.mpr (card_le_card (shell_compact hh))).trans (compact_bound _)

theorem mix_count (S : Finset Mat) (hh : ∀ h ∈ H, Clears 1 h ∧ Shell t h) :
    ((mix S H).card:ℝ) ≤ (S.card:ℝ)*shellBudget t := by
  have h : (mix S H).card ≤ S.card*H.card := by
    unfold mix
    exact card_image_le.trans (by rw [card_product])
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (shell_count hh) (by positivity)

theorem mix_population_lattice [NeZero D] (ht : D^30 ≤ 2^t)
    (hs : ∀ x ∈ S, ExactDen D x) (hh : ∀ h ∈ H, Clears 1 h ∧ Shell t h) (u : Sphere D) :
    population (mix S H) u ≤ (S.card:ℝ)*(shellBudget t/(D:ℝ)^2) := by
  let F := fun x : Mat =>
    ((asIntegral H).filter fun h => h • u = spot D x).image (fun h => x*h.val)
  have hsub : (mix S H).filter (fun y => spot D y = u) ⊆ S.biUnion F := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨x,hx,v,hv,rfl⟩ := mem_mix.mp hy
    let g : integral := ⟨v,Cartan.integral_iff.mpr (hh v hv).1⟩
    refine mem_biUnion.mpr ⟨x,hx,mem_image.mpr
      ⟨g,mem_filter.mpr ⟨mem_asIntegral.mpr hv,?_⟩,rfl⟩⟩
    rw [←he,show v = g.val from rfl,spot_mul (hs x hx),smul_inv_smul]
  have hc (x : Mat) (_hx : x ∈ S) : ((F x).card:ℝ) ≤ shellBudget t/(D:ℝ)^2 := by
    refine (Nat.cast_le.mpr card_image_le).trans (shell_transport ht ?_ u (spot D x))
    exact fun _ h => shell_compact hh (mem_asIntegral.mp h)
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum hc).trans (by rw [sum_const,nsmul_eq_mul])

theorem mix_lattice_exact (hd : D ≠ 0) (ht : D^30 ≤ 2^t)
    (hs : ∀ x ∈ S, ExactDen D x) (hh : ∀ h ∈ H, Clears 1 h ∧ Shell t h) :
    energy (mix S H) (packed D) ≤
      (4*latticeConstant)^2*((2:ℝ)^(2*t))^2*(S.card:ℝ)^2/(D:ℝ)^2 := by
  let : NeZero D := ⟨hd⟩
  have hden := fun x (hx : x ∈ mix S H) => mix_exact hs (fun _ h => (hh _ h).1) hx
  let c := (S.card:ℝ)*(shellBudget t/(D:ℝ)^2)
  have hc : 0 ≤ c :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (shellBudget_nonneg t) (sq_nonneg _))
  calc
    _ ≤ ∑ u : Sphere D, (population (mix S H) u)^2 :=
      energy_spots _ _ (fun x hx y hy => (spot_packed (hden x hx) (hden y hy)).mp)
    _ ≤ ∑ u : Sphere D, c * population (mix S H) u := by
      refine sum_le_sum fun u _ => ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mix_population_lattice ht hs hh u) (population_nonneg _ _)
    _ = c * ((mix S H).card:ℝ) := by rw [←mul_sum,population_sum]
    _ ≤ c * ((S.card:ℝ)*shellBudget t) := mul_le_mul_of_nonneg_left (mix_count S hh) hc
    _ = _ := by unfold c shellBudget; ring

theorem mix_lattice (hd : D ≠ 0) (ht : D^30 ≤ 2^t)
    (hs : ∀ x ∈ S, Box x ∧ ExactDen D x) (hh : ∀ h ∈ H, Clears 1 h ∧ Shell t h) :
    energy (mix S H) (packed D) ≤
      (4*latticeConstant)^2*((2:ℝ)^(2*t))^2*(S.card:ℝ)^2/(D:ℝ)^2 :=
  mix_lattice_exact hd ht (fun x h => (hs x h).2) hh

end Route.Place
end
end

-- Source module CoreTuple
section

/-!
# A finite-place midpoint estimate at an arbitrary denominator
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Return Finset Collision
open scoped Classical

variable {D : ℕ} {S : Finset Mat}

theorem packed_midpoint (hd : D ≠ 0) (A : Finset Mat) (Y : Mat)
    (ha : ∀ x ∈ A, ExactDen D x ∧ ExactDen D (x*Y⁻¹))
    (hy : Clears (D^2) Y) :
    (A.image (Place.packed D)).card * denominator Y ≤
      2^D.primeFactors.card * D^2 := by
  let P := D.primeFactors
  let F := fun p : P => A.image (Place.location p.val)
  let f := fun x : Mat => Place.tuple P x⁻¹
  have hsub : A.image f ⊆ Fintype.piFinset F := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    refine Fintype.mem_piFinset.mpr fun p => mem_image.mpr ⟨x,hx,?_⟩
    simp [f, Place.tuple, Place.vertex]
  have hcard : (A.image (Place.packed D)).card ≤ ∏ p : P, (F p).card := by
    rw [← Fintype.card_piFinset]
    have he : A.image (Place.packed D) = (A.image f).image Encodable.encode := by
      rw [image_image]
      rfl
    rw [he]
    exact card_image_le.trans (card_le_card hsub)
  have hdy := (exact_den Y).1.ne'
  have hdv := ((exact_den Y).2 _).mp hy
  have hprime : (denominator Y).primeFactors ⊆ P := by
    have h := Nat.primeFactors_mono hdv (pow_ne_zero 2 hd)
    rwa [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)] at h
  have hbudget (p : P) : (F p).card * p.val^(Place.e p.val Y) ≤
      2 * (p.val^(D.factorization p.val))^2 := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    have he : Place.e p.val Y ≤ 2*D.factorization p.val := by
      simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Place.e] using
        (Nat.factorization_le_iff_dvd hdy (pow_ne_zero 2 hd)).mpr hdv p.val
    have h0 := Place.midpoint (n:=D.factorization p.val) hp A Y (fun x hx => by
      obtain ⟨h₁,h₂⟩ := ha x hx
      simp only [Place.e,Place.den_eq h₁,Place.den_eq h₂,and_self])
    refine (Nat.mul_le_mul_right _ h0).trans_eq ?_
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel he,←pow_mul,mul_comm 2 (D.factorization _)]
  calc
    _ ≤ (∏ p : P, (F p).card) * denominator Y := Nat.mul_le_mul_right _ hcard
    _ = ∏ p : P, (F p).card * p.val^(Place.e p.val Y) := by
      rw [prod_mul_distrib,prod_coe_sort P (fun p => p^(Place.e p Y))]
      exact congrArg _ (Place.prod_primes hdy hprime).symm
    _ ≤ ∏ p : P, 2 * (p.val^(D.factorization p.val))^2 :=
      prod_le_prod fun p _ => hbudget p
    _ = _ := by
      rw [prod_coe_sort P (fun p => 2 * (p^(D.factorization p))^2),
        prod_mul_distrib,prod_const,prod_pow,Place.prod_primes hd (by exact Subset.rfl)]

end Route.Core
end
end

-- Source module CoreSupport
section

/-!
# Summing quotient incidences over the divisors of a common square
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Return Finset Collision
open scoped Classical

variable {D t : ℕ} {S : Finset Mat} {G : Subgroup Mat}

def indices (S : Finset Mat) (D : ℕ) (b : Mat → ℕ) (Y : Mat) :=
  (S.image (Place.packed D)).filter fun i => Y ∈ quotients S (Place.packed D) b i

theorem indices_le (hd : D ≠ 0) (b : Mat → ℕ)
    (hs : ∀ x ∈ S, ExactDen D x) (Y : Mat) (hy : Clears (D^2) Y) :
    (indices S D b Y).card * denominator Y ≤ 2^D.primeFactors.card * D^2 := by
  let A := S.filter fun x => x*Y⁻¹ ∈ S
  have ha (x) (hx : x ∈ A) : ExactDen D x ∧ ExactDen D (x*Y⁻¹) :=
    ⟨hs x (mem_filter.mp hx).1,hs _ (mem_filter.mp hx).2⟩
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (packed_midpoint hd A Y ha hy)
  intro i hi
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp (mem_filter.mp hi).2
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hv'⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa using (mem_filter.mp hv).1⟩,hv'⟩

theorem packed_count (D : ℕ) (S Q : Finset Mat) (b : Mat → ℕ)
    (hq : ∀ x ∈ S, ∀ v ∈ S, b x = b v → v⁻¹*x ∈ Q) :
    support S (Place.packed D) b = ∑ Y ∈ Q, ((indices S D b Y).card:ℝ) := by
  have hi : ∀ i, quotients S (Place.packed D) b i ⊆ Q := by
    intro i Y h
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact hq x (mem_filter.mp hx).1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.symm
  calc
    _ = ∑ i ∈ S.image (Place.packed D), ∑ Y ∈ Q,
        if Y ∈ quotients S (Place.packed D) b i then (1:ℝ) else 0 := by
      unfold support
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,show Q.filter (· ∈ quotients S (Place.packed D) b i) =
          quotients S (Place.packed D) b i by
            ext Y
            exact mem_filter.trans (and_iff_right_of_imp fun h => hi i h)]
      simp
    _ = ∑ Y ∈ Q, ((indices S D b Y).card:ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro Y _
      rw [← sum_filter]
      simp [indices]

theorem packed_support (hd : D ≠ 0)
    (hs : ∀ x ∈ S, x ∈ G ∧ ExactDen D x ∧ Wide t x) :
    support S (Place.packed D) (bucket t) ≤
      2^D.primeFactors.card * (D:ℝ)^2 *
        ∑ d ∈ (D^2).divisors, ((exactLayer G d).card:ℝ)/(d:ℝ) := by
  have hd' := pow_ne_zero 2 hd
  have hq (x) (hx : x ∈ S) (v) (hv : v ∈ S) (he : bucket t x = bucket t v) :
      v⁻¹*x ∈ clearedLayer G (D^2) := by
    obtain ⟨hx,hc,hw⟩ := hs x hx
    obtain ⟨hv,hc',hw'⟩ := hs v hv
    refine (mem_cleared hd').mpr ⟨G.mul_mem (G.inv_mem hv) hx,?_,
      quotient_box hw hw' (code_inj he)⟩
    rw [sq]
    exact clears_mul (clears_inv (clears_self hc')) (clears_self hc)
  have hdis : (↑(D^2).divisors : Set ℕ).PairwiseDisjoint (exactLayer G) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun Y h₁ h₂ =>
      hne ((Place.den_eq (mem_exact.mp h₁).2.1).symm.trans (Place.den_eq (mem_exact.mp h₂).2.1))
  rw [packed_count D _ _ _ hq,clearedLayer,sum_biUnion hdis,mul_sum]
  refine sum_le_sum fun d hdv => ?_
  have hpos : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hdv
  calc
    _ ≤ ∑ _Y ∈ exactLayer G d, (2:ℝ)^D.primeFactors.card * D^2 / d := by
      refine sum_le_sum fun Y hy => (le_div_iff₀ hpos).mpr ?_
      have he := (mem_exact.mp hy).2.1
      have h := indices_le hd (bucket t) (fun x hx => (hs x hx).2.1) Y
        ((he.2 _).mpr (Nat.dvd_of_mem_divisors hdv))
      rw [Place.den_eq he] at h
      exact_mod_cast h
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

end Route.Core
end
end

-- Source module CoreLarge
section

/-!
# A uniform large-scale estimate for all exact denominators

The finite sphere, the lattice count, and the real bins are combined
before choosing a prime. The squared denominator cancels exactly.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Return Finset Collision

variable {q : ℚ}

theorem cancel_large {a b c d v m l w r s e i : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hw : 0 ≤ w)
    (hr : 0 ≤ r) (he : 0 ≤ e) (hi : 0 ≤ i)
    (h₁ : a*b ≤ c*m) (h₂ : m^3 ≤ s*e*i)
    (h₃ : s ≤ r*d^2*w) (h₄ : e ≤ l^2*v^2*a^2/d^2) (h₅ : i ≤ 2^20*v) :
    a*b^3 ≤ c^3*r*l^2*2^20*v^3*w := by
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  calc
    _ = (a*b)^3 := by ring
    _ ≤ (c*m)^3 := pow_le_pow_left₀ (mul_nonneg ha.le hb) h₁ _
    _ = c^3*m^3 := mul_pow _ _ _
    _ ≤ c^3*(s*e*i) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ c^3*((r*d^2*w)*(l^2*v^2*a^2/d^2)*(2^20*v)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul h₃ h₄ he (by positivity)) h₅ hi (by positivity)
    _ = _ := by field_simp

theorem large_scale (_h : Least q) : ∃ C : ℕ, ∀ (D t : ℕ), 0 < D → D^30 ≤ 2^t →
    ((exactLayer (Γ q) D).card:ℝ) * ((band (Γ q) t).card:ℝ)^3 ≤
      (C:ℝ) * ((2:ℝ)^(2*t))^3 *
        ∑ d ∈ (D^2).divisors, ((exactLayer (Γ q) d).card:ℝ)/(d:ℝ) := by
  let c := ((compact 32).card:ℝ)
  let l := 4*Spec.latticeConstant
  obtain ⟨C,hC⟩ := exists_nat_gt (c^3 * 2^q.den.primeFactors.card * l^2 * 2^20)
  refine ⟨C,?_⟩
  intro D t hd ht
  let U := exactLayer (Γ q) D
  let H := band (Γ q) t
  let S := mix U H
  let w := ∑ d ∈ (D^2).divisors, ((exactLayer (Γ q) d).card:ℝ)/(d:ℝ)
  have hw : 0 ≤ w := sum_nonneg fun _ _ => by positivity
  rcases U.eq_empty_or_nonempty with hU|hU
  · change (U.card:ℝ)*_ ≤ _*w
    rw [hU,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨x,hx⟩ := hU
  have hr := card_le_card (support_mono (mem_exact.mp hx).1 (mem_exact.mp hx).2.1)
  have hs (x) (hx : x ∈ S) : x ∈ Γ q ∧ ExactDen D x ∧ Wide t x := by
    obtain ⟨u,hu,y,hy,rfl⟩ := mem_mix.mp hx
    obtain ⟨h₁,h₂,h₃⟩ := mem_exact.mp hu
    obtain ⟨h₄,h₅,h₆⟩ := mem_band.mp hy
    exact ⟨(Γ q).mul_mem h₁ h₄,exact_left h₂ h₅,box_shell h₃ h₆⟩
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hu : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have h₁ : (U.card:ℝ)*H.card ≤ c*S.card := by
    unfold c S
    exact_mod_cast card_left (A:=U) (B:=H) (fun _ h => (mem_exact.mp h).2.2)
      (fun _ h => (mem_band.mp h).2.1)
  have h₃ := packed_support hd.ne' hs
  have h₄ := Place.mix_lattice_exact (S:=U) (H:=H) hd.ne' ht
    (fun _ h => (mem_exact.mp h).2.1) (fun _ h => (mem_band.mp h).2)
  have h₅ : ((S.image (bucket t)).card:ℝ) ≤ 2^20*(2:ℝ)^(2*t) := by
    exact_mod_cast bucket_size S (fun x hx => (hs x hx).2.2)
  have he : 0 ≤ energy S (Place.packed D) := sum_nonneg fun _ _ => sq_nonneg _
  refine (cancel_large hu (Nat.cast_nonneg _) hc (by positivity)
    hw (by positivity) he (Nat.cast_nonneg _) h₁ (bound S _ _) h₃ h₄ h₅).trans ?_
  apply mul_le_mul_of_nonneg_right _ hw
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (by gcongr; norm_num) hC.le

end Route.Core
end
end

-- Source module SpecFullPlace
section

/-! A least obstruction with real blocks has prime-power denominator
and full growth at its unique finite place. -/

noncomputable section
namespace Route.Spec

open Finset Claim.IV Claim.Greenberg Core Arch Scale

variable {q : ℚ} {p : ℕ}

theorem mixed_exact (h : Least q) : MultiBound (countLayer q) (realRate (Γ q)) := by
  obtain ⟨C,hc⟩ := Core.large_scale h
  refine ⟨C,Nat.cast_nonneg _,?_⟩
  intro D t hd ht
  have hh := hc D t hd ht
  rw [Core.realRate,Arch.density,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact hh.trans_eq (by unfold countLayer; ring)

theorem denominator_prime_power (h : Least q) (hb : Blocks (realRate (Γ q)))
    (hp : p.Prime) (hd : p ∣ q.den) : q.den = p^q.den.primeFactorsList.length :=
  forced_prime_power h hb (mixed_exact h) hp hd

theorem full_place (h : Core.Least q) (hb : Scale.Blocks (Core.realRate (Γ q))) :
    ∃ p : ℕ, p.Prime ∧ p ∣ q.den ∧ Scale.Seeds (Scale.loss (Core.finiteRate (Γ q) p)) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.bad.2.2.1.ne'
  exact ⟨p,hp,hd,prime_seeds h hb (mixed_exact h) hp hd⟩

end Route.Spec
end
end
