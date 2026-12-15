module

public import DenseStatement

@[expose] public section

-- Source module DenseRing
section

/-!
# Rational localizations with arbitrary prime support
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV LU.Arithmetic LU.Arithmetic.Greenberg Finset

variable {S T : Set ℕ} {F : Finset ℕ} {x : ℚ}

theorem ring_mono (h : S ⊆ T) : ringOf S ≤ ringOf T :=
  Subring.closure_mono (Set.image_mono h)

theorem inverse_mem {p : ℕ} (hp : p ∈ S) : (p:ℚ)⁻¹ ∈ ringOf S :=
  Subring.subset_closure ⟨p,hp,rfl⟩

theorem product_mem (h : ∀ p ∈ F, p ∈ S) :
    ((∏ p ∈ F, p : ℕ) : ℚ)⁻¹ ∈ ringOf S := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hp ih =>
    rw [prod_insert hp,Nat.cast_mul,mul_inv_rev]
    exact (ringOf S).mul_mem (ih fun q hq => h q (mem_insert_of_mem hq))
      (inverse_mem (h p (mem_insert_self _ _)))

theorem finite_ring (hs : Primes S) (hf : S.Finite) :
    ringOf S = rationalsAt (∏ p ∈ hf.toFinset, p) := by
  let t := ∏ p ∈ hf.toFinset, p
  have ht : 0 < t := prod_pos fun p hp => (hs p (hf.mem_toFinset.mp hp)).pos
  apply le_antisymm
  · rw [Certified.IV.rat_ring ht]
    apply Subring.closure_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have hv : p ∣ t := dvd_prod_of_mem (fun i => i) (hf.mem_toFinset.mpr hp)
    apply loc_of_dvd hv
    rw [←Certified.IV.rat_ring (hs p hp).pos]
    exact Subring.subset_closure (Set.mem_singleton _)
  apply Subring.closure_le.mpr
  exact Set.singleton_subset_iff.mpr (product_mem fun _ hp => hf.mem_toFinset.mp hp)

theorem finite_loc (hs : Primes S) (h : ∀ p ∈ F, p ∈ S) :
    Local.loc (∏ p ∈ F, p) ≤ ringOf S := by
  have ht : 0 < ∏ p ∈ F, p := prod_pos fun p hp => (hs p (h p hp)).pos
  rw [←Certified.IV.rat_ring ht]
  exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (product_mem h))

theorem factors_loc (x : ℚ) : x ∈ Local.loc (∏ p ∈ x.den.primeFactors, p) := by
  have ht : 0 < ∏ p ∈ x.den.primeFactors, p :=
    prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply (loc_prime_support ht).mpr
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    dvd_prod_of_mem (fun i => i) hp,ht.ne'⟩

theorem mem_ring (hs : Primes S) :
    x ∈ ringOf S ↔ ∀ p : ℕ, p.Prime → p ∣ x.den → p ∈ S := by
  constructor
  · intro hx
    unfold ringOf at hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨q,hq,rfl⟩ := hx
      intro p hp hd
      rw [Rat.inv_natCast_den_of_pos (hs q hq).pos] at hd
      exact ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hd).symm ▸ hq
    | zero =>
      intro p hp hd
      rw [Rat.den_zero] at hd
      exact (hp.not_dvd_one hd).elim
    | one =>
      intro p hp hd
      rw [Rat.den_one] at hd
      exact (hp.not_dvd_one hd).elim
    | add x y _ _ ih jh =>
      intro p hp hd
      exact (hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd x y))).elim (ih p hp) (jh p hp)
    | neg x _ ih => simpa using ih
    | mul x y _ _ ih jh =>
      intro p hp hd
      exact (hp.dvd_mul.mp (hd.trans (Rat.mul_den_dvd x y))).elim (ih p hp) (jh p hp)
  intro h
  apply finite_loc hs _ (factors_loc x)
  intro p hp
  exact h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1

end Route.DenseIV
end
end

-- Source module DenseRoots
section

/-!
# A single normalized group, with no finite generation assumption
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV Claim.Greenberg LU.Arithmetic LU.Arithmetic.Greenberg LU.Parabolic
open Local Matrix.SpecialLinearGroup Finset

variable {G : Subgroup (SL ℚ)} {g : SL ℚ}

def bottom (G : Subgroup (SL ℚ)) : Set ℕ :=
  {p | p.Prime ∧ ∃ g ∈ G, p ∣ (g.val 1 0).den}

theorem bottom_primes (G : Subgroup (SL ℚ)) : Primes (bottom G) := fun _ h => h.1

theorem bottom_mem (hg : g ∈ G) : g.val 1 0 ∈ ringOf (bottom G) :=
  (mem_ring (bottom_primes G)).mpr fun _ hp hd => ⟨hp,g,hg,hd⟩

theorem bottom_nonempty (hs : SmallEntry G) : (bottom G).Nonempty := by
  obtain ⟨g,hg,hp,hl⟩ := hs
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (Certified.Greenberg.den_gt hp hl).ne'
  exact ⟨p,hp',g,hg,hd⟩

theorem upper_ring (h : Interval) (hu : U 1 ∈ G) (hs : SmallEntry G) :
    ∀ y ∈ ringOf (bottom G), U y ∈ G := by
  intro y hy
  have ha := all_lower h hu hs
  have h₀ := ha 1 G.one_mem
  have hz : ((1 : SL ℚ).val 1 0).den = 1 := by simp
  rw [hz] at h₀
  have hh (p) (hp : p ∈ y.den.primeFactors) : ∀ z ∈ loc p, z ∈ Coefficient.shifts G := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨_,g,hg,hd'⟩ := (mem_ring (bottom_primes G)).mp hy p hp hd
    exact fun z hq => ha g hg z (loc_of_dvd hd' hq)
  exact loc_product (A:=Coefficient.shifts G) h₀ y.den.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) hh y (factors_loc y)

theorem pivot {c : ℚ} (hc : c = g.val 0 0 / g.val 1 0) (hn : g.val 1 0 ≠ 0)
    (hp : (U c).val.det ≠ 0) :
    (basis (U c).val hp g).val 0 0 = 0 ∧
      (basis (U c).val hp g).val 1 0 = g.val 1 0 := by
  let z := basis (U c).val hp g
  have he : g.val * (U c).val = (U c).val * z.val := (basis_eq _ _ _ _).mp rfl
  have h₁ := congrArg (fun a => a 1 0) he
  have h₂ := congrArg (fun a => a 0 0) he
  simp [Matrix.mul_apply,Fin.sum_univ_two,U] at h₁ h₂
  have hz : z.val 1 0 = g.val 1 0 := h₁.symm
  have hf : c * g.val 1 0 = g.val 0 0 := by rw [hc,div_mul_cancel₀ _ hn]
  refine ⟨?_,hz⟩
  change z.val 0 0 = 0
  rw [hz,hf] at h₂
  linarith

theorem upper_fixed (c : ℚ) (hp : (U c).val.det ≠ 0) :
    basis (U c).val hp (U 1) = U 1 := by
  apply (basis_eq _ _ _ _).mpr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,U,add_comm]

theorem pivot_pair (hu : U 1 ∈ G) (hg : g ∈ G) (h₀ : g.val 0 0 = 0)
    {y : ℚ} (hy : U y ∈ G) :
    Γ (-(g.val 1 0)^2 * y) ≤ G := by
  have he : g * U y * g⁻¹ = L (-(g.val 1 0)^2 * y) := by
    apply Subtype.ext
    change (g * upper y * g⁻¹).val = _
    rw [conjugate_form,h₀]
    simp [L]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · have h := G.mul_mem (G.mul_mem hg hy) (G.inv_mem hg)
    rw [he] at h
    exact h
  exact hu

end Route.DenseIV
end
end

-- Source module DenseLevel
section

/-!
# Uniformity of the principal congruence level over all finite supports

A matrix in a principal level is defined over a finite localization.
The proposed level is fixed before that localization is selected.
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV Claim.Greenberg LU.Arithmetic LU.Arithmetic.Greenberg
open Local Finset

variable {S : Set ℕ} {R : Subring ℚ} {g : SL ℚ} {m : ℕ} {r : ℚ}

theorem finite_witness (hs : Primes S) (hne : S.Nonempty)
    (hg : Principal (ringOf S) m g) :
    ∃ t : ℕ, 1 < t ∧ loc t ≤ ringOf S ∧ Principal (loc t) m g := by
  obtain ⟨p,hp⟩ := hne
  choose x hx he using hg
  let L := fun i j => (x i j).den.primeFactors
  let F := insert p (univ.biUnion fun i => univ.biUnion (L i))
  have hf (q) (hq : q ∈ F) : q ∈ S := by
    rcases mem_insert.mp hq with rfl|h
    · exact hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    obtain ⟨j,_,h⟩ := mem_biUnion.mp h
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp h
    exact (mem_ring hs).mp (hx i j) q h₁ h₂
  let t := ∏ q ∈ F, q
  have ht : 0 < t := prod_pos fun q hq => (hs q (hf q hq)).pos
  have hpd : p ∣ t := dvd_prod_of_mem (fun q => q) (mem_insert_self _ _)
  refine ⟨t,(hs p hp).one_lt.trans_le (Nat.le_of_dvd ht hpd),finite_loc hs hf,?_⟩
  intro i j
  refine ⟨x i j,(loc_prime_support ht).mpr ?_,he i j⟩
  intro q hq
  have hq' : q ∈ F := mem_insert_of_mem (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,hq⟩⟩)
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
    dvd_prod_of_mem (fun z => z) hq',ht.ne'⟩

theorem principal_level (hg : Principal R m g) (hr : R ≤ rationalsAt r.den)
    {w : ℚ} (hw : w ∈ rationalsAt r.den) (he : (m:ℚ) = (r.num:ℚ)*w) :
    g ∈ Claim.IV.level r.num r.den := by
  choose x hx h using hg
  let A := rationalsAt r.den
  have hv (i j) : w*x i j ∈ A := A.mul_mem hw (hr (hx i j))
  refine ⟨w*x 0 0,(r.num:ℚ)*(w*x 0 1),w*x 1 0,w*x 1 1,hv _ _,
    A.mul_mem (intCast_mem A _) (hv _ _),hv _ _,hv _ _,?_⟩
  apply Matrix.ext
  intro i j
  rw [h i j,he,mul_assoc]
  fin_cases i <;> fin_cases j <;> simp

theorem level_factor {z : ℚ} {t k : ℕ} (ht : 1 < t)
    (he : r = -z^2 * (1/(t:ℚ)^k)) :
    ∃ w ∈ rationalsAt r.den, (((z^2).num.natAbs:ℕ):ℚ) = (r.num:ℚ)*w := by
  let A := rationalsAt r.den
  let w := -((r.den:ℚ)⁻¹) * (t:ℚ)^k * ((z^2).den:ℚ)
  have h₁ : (r.den:ℚ)⁻¹ ∈ A := Subring.subset_closure (Set.mem_singleton _)
  refine ⟨w,A.mul_mem (A.mul_mem (A.neg_mem h₁) (A.pow_mem (natCast_mem A t) k))
    (natCast_mem A _),?_⟩
  have hpos : 0 ≤ (z^2).num := Rat.num_nonneg.mpr (sq_nonneg _)
  have hcast : (((z^2).num.natAbs:ℕ):ℚ) = ((z^2).num:ℚ) := by
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg hpos]
  have ht' : (t:ℚ) ≠ 0 := by positivity
  have hden : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  unfold w
  rw [hcast,←Rat.mul_den_eq_num,←Rat.mul_den_eq_num]
  calc
    _ = (-r * (t:ℚ)^k) * (z^2).den := by
      rw [he]
      field_simp
    _ = _ := by field_simp

end Route.DenseIV
end
end
