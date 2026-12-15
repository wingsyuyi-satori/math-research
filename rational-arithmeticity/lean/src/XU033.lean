module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU032
public import XUCommon

@[expose] public section

-- Source module Erdos821.Prelim.SieveProduct
section
/-!
# Sieve products: weighted support sums factorize (`lem:sieve`)

For disjoint blocks `B_j`, `j ∈ J`, with caps `e_j` and densities `g`,
`∑_{d} (-1)^{|d|} ∏_d g = ∏_j S_j` where `S_j` is the one-block signed sum
(`PrelimLemmas.blockExpS`, via `blockExpS_eq_symm`). Induction as in
`Prelim.BlockSieve.sieveSupport_sum_eq` (image decomposition
`d = (d∩B_a) ∪ (d\\B_a)`, `InjOn`, double sums with `pow_add` for `(-1)`
and `prod_union` for `∏ g`), with ambient `J.biUnion B` (so base `J=∅`
gives `{∅}`).
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821
namespace PrelimLemmas

/-- Weighted support sum factorizes as a product of block expectations. -/
theorem support_weighted_sum_eq (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (g : ℕ → ℝ)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) :
    (∑ d ∈ Prelim.BlockSieve.SieveSupport (J.biUnion B) J B e,
      (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p)
      = ∏ j ∈ J, blockExpS (B j) g (e j) := by
  induction J using Finset.induction with
  | empty =>
    have hset : Prelim.BlockSieve.SieveSupport ((∅ : Finset ℕ).biUnion B) ∅ B e
        = {∅} := by
      ext d
      simp only [Prelim.BlockSieve.SieveSupport, Finset.mem_filter,
        Finset.mem_powerset, Finset.mem_singleton, Finset.biUnion_empty]
      constructor
      · rintro ⟨hsub, -⟩
        exact Finset.subset_empty.mp hsub
      · intro heq
        subst heq
        exact ⟨Finset.empty_subset _, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    rw [hset, Finset.sum_singleton, Finset.prod_empty]
    simp
  | @insert a s has ih =>
    have hdisj' : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) :=
      fun j₁ h1 j₂ h2 hne =>
        hdisj j₁ (Finset.mem_insert_of_mem h1) j₂ (Finset.mem_insert_of_mem h2) hne
    have ih' := ih hdisj'
    -- unions
    have hP : (insert a s).biUnion B = B a ∪ s.biUnion B := Finset.biUnion_insert
    have hdisjPs : Disjoint (B a) (s.biUnion B) := by
      rw [Finset.disjoint_left]
      intro p hpa hpP
      rw [Finset.mem_biUnion] at hpP
      obtain ⟨j, hjJ, hjB⟩ := hpP
      have hne : a ≠ j := fun heq => has (heq ▸ hjJ)
      exact (Finset.disjoint_left.mp
        (hdisj a (Finset.mem_insert_self a s) j
          (Finset.mem_insert_of_mem hjJ) hne)) hpa hjB
    -- one-block factor is `blockExpS`
    have ha_side : (∑ u ∈ (B a).powerset.filter (fun u => u.card ≤ e a),
          (-1 : ℝ) ^ u.card * ∏ p ∈ u, g p)
        = blockExpS (B a) g (e a) :=
      (blockExpS_eq_symm (B a) g (e a)).symm
    have hprod : (∏ j ∈ insert a s, blockExpS (B j) g (e j))
        = blockExpS (B a) g (e a) * ∏ j ∈ s, blockExpS (B j) g (e j) := by
      rw [Finset.prod_insert has]
    -- decomposition as image
    have hdecomp : Prelim.BlockSieve.SieveSupport ((insert a s).biUnion B)
          (insert a s) B e
        = ((((B a).powerset.filter (fun u => u.card ≤ e a)) ×ˢ
            (Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e)).image
            (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)) := by
      ext d
      simp only [Finset.mem_image]
      constructor
      · intro hd
        rw [Prelim.BlockSieve.mem_sieveSupport] at hd
        obtain ⟨hdP, hcon⟩ := hd
        refine ⟨(d ∩ B a, d \ B a), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr
            (Finset.inter_subset_right), hcon a (Finset.mem_insert_self a s)⟩
        · rw [Prelim.BlockSieve.mem_sieveSupport]
          refine ⟨?_, fun j hj => ?_⟩
          · intro p hp
            have hpm := Finset.mem_sdiff.mp hp
            have hdPp := hdP hpm.1
            rw [hP] at hdPp
            simp only [Finset.mem_union, Finset.mem_biUnion] at hdPp ⊢
            cases hdPp with
            | inl hpa => exact absurd hpa hpm.2
            | inr hrest => exact hrest
          · have hinter : (d \ B a) ∩ B j = d ∩ B j := by
              ext p
              simp only [Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro ⟨⟨hpd, -⟩, hpj⟩
                exact ⟨hpd, hpj⟩
              · rintro ⟨hpd, hpj⟩
                refine ⟨⟨hpd, ?_⟩, hpj⟩
                intro hpa
                have hdisjaj : Disjoint (B a) (B j) :=
                  hdisj a (Finset.mem_insert_self a s) j
                    (Finset.mem_insert_of_mem hj)
                    (fun heq => has (heq.symm ▸ hj))
                exact Prelim.BlockSieve.disjoint_mem_false hdisjaj hpa hpj
            rw [hinter]
            exact hcon j (Finset.mem_insert_of_mem hj)
        · show d ∩ B a ∪ d \ B a = d
          ext p
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
      · intro hd
        obtain ⟨uv, huv, heq⟩ := hd
        rw [Finset.mem_product] at huv
        obtain ⟨huU, huV⟩ := huv
        subst d
        rw [Prelim.BlockSieve.mem_sieveSupport] at huV ⊢
        obtain ⟨huVP, huVcon⟩ := huV
        rw [Finset.mem_filter] at huU
        obtain ⟨huUp, huC⟩ := huU
        have huB : uv.1 ⊆ B a := Finset.mem_powerset.mp huUp
        have hvD : Disjoint uv.2 (B a) := by
          rw [Finset.disjoint_left]
          intro p hpv hpa
          have hPp : p ∈ s.biUnion B := huVP hpv
          rw [Finset.mem_biUnion] at hPp
          obtain ⟨j, hjJ, hjB⟩ := hPp
          have hdisjaj : Disjoint (B a) (B j) :=
            hdisj a (Finset.mem_insert_self a s) j
              (Finset.mem_insert_of_mem hjJ)
              (fun heq => has (heq.symm ▸ hjJ))
          exact Prelim.BlockSieve.disjoint_mem_false hdisjaj hpa hjB
        refine ⟨?_, ?_⟩
        · intro p hp
          rw [Finset.mem_union] at hp
          cases hp with
          | inl hpu => rw [hP]; exact Finset.mem_union.mpr (Or.inl (huB hpu))
          | inr hpv =>
            have := huVP hpv
            rw [hP]
            exact Finset.mem_union.mpr (Or.inr this)
        · intro j hj
          rw [Finset.mem_insert] at hj
          cases hj with
          | inl hja =>
            subst j
            have hinter_a : (uv.1 ∪ uv.2) ∩ B a = uv.1 := by
              ext p
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hp | hp, hpa⟩
                · exact hp
                · exact False.elim
                    (Prelim.BlockSieve.disjoint_mem_false hvD hp hpa)
              · intro hp
                exact ⟨Or.inl hp, huB hp⟩
            rw [hinter_a]
            exact huC
          | inr hjs =>
            have hdisjaj : Disjoint (B a) (B j) :=
              hdisj a (Finset.mem_insert_self a s) j
                (Finset.mem_insert_of_mem hjs)
                (fun heq => has (heq.symm ▸ hjs))
            have hinter_j : (uv.1 ∪ uv.2) ∩ B j = uv.2 ∩ B j := by
              ext p
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hp | hp, hpj⟩
                · exact False.elim
                    (Prelim.BlockSieve.disjoint_mem_false hdisjaj (huB hp) hpj)
                · exact ⟨hp, hpj⟩
              · rintro ⟨hpv, hpj⟩
                exact ⟨Or.inr hpv, hpj⟩
            rw [hinter_j]
            exact huVcon j hjs
    have hinj : Set.InjOn (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)
        ↑((((B a).powerset.filter (fun u => u.card ≤ e a)) ×ˢ
          (Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e))) := by
      intro uv huv uv' huv' heq
      have heq' : uv.1 ∪ uv.2 = uv'.1 ∪ uv'.2 := heq
      obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv)
      obtain ⟨hu1', hu2'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv')
      have huB : uv.1 ⊆ B a := by
        have hsub : uv.1 ⊆ B a :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp hu1).1
        exact hsub
      have huB' : uv'.1 ⊆ B a := by
        have hsub : uv'.1 ⊆ B a :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp hu1').1
        exact hsub
      have hvP : uv.2 ⊆ s.biUnion B :=
        (Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp hu2 |>.1
      have hvP' : uv'.2 ⊆ s.biUnion B :=
        (Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp hu2' |>.1
      have hvD : Disjoint uv.2 (B a) := by
        rw [Finset.disjoint_left]
        intro p hpv hpa
        have hPp : p ∈ s.biUnion B := hvP hpv
        rw [Finset.mem_biUnion] at hPp
        obtain ⟨j, hjJ, hjB⟩ := hPp
        have hdisjaj : Disjoint (B a) (B j) :=
          hdisj a (Finset.mem_insert_self a s) j
            (Finset.mem_insert_of_mem hjJ) (fun heq => has (heq.symm ▸ hjJ))
        exact Prelim.BlockSieve.disjoint_mem_false hdisjaj hpa hjB
      have hvD' : Disjoint uv'.2 (B a) := by
        rw [Finset.disjoint_left]
        intro p hpv hpa
        have hPp : p ∈ s.biUnion B := hvP' hpv
        rw [Finset.mem_biUnion] at hPp
        obtain ⟨j, hjJ, hjB⟩ := hPp
        have hdisjaj : Disjoint (B a) (B j) :=
          hdisj a (Finset.mem_insert_self a s) j
            (Finset.mem_insert_of_mem hjJ) (fun heq => has (heq.symm ▸ hjJ))
        exact Prelim.BlockSieve.disjoint_mem_false hdisjaj hpa hjB
      have rec1 : uv.1 = (uv.1 ∪ uv.2) ∩ B a := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hp
          exact ⟨Or.inl hp, huB hp⟩
        · rintro ⟨hp | hp, hpa⟩
          · exact hp
          · exact False.elim (Prelim.BlockSieve.disjoint_mem_false hvD hp hpa)
      have rec1' : uv'.1 = (uv'.1 ∪ uv'.2) ∩ B a := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hp
          exact ⟨Or.inl hp, huB' hp⟩
        · rintro ⟨hp | hp, hpa⟩
          · exact hp
          · exact False.elim (Prelim.BlockSieve.disjoint_mem_false hvD' hp hpa)
      have rec2 : uv.2 = (uv.1 ∪ uv.2) \ B a := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro hp
          exact ⟨Or.inr hp, fun h => Prelim.BlockSieve.disjoint_mem_false hvD hp h⟩
        · rintro ⟨hp | hp, hnb⟩
          · exact absurd (huB hp) hnb
          · exact hp
      have rec2' : uv'.2 = (uv'.1 ∪ uv'.2) \ B a := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro hp
          exact ⟨Or.inr hp, fun h => Prelim.BlockSieve.disjoint_mem_false hvD' hp h⟩
        · rintro ⟨hp | hp, hnb⟩
          · exact absurd (huB' hp) hnb
          · exact hp
      have e1 : uv.1 = uv'.1 := by rw [rec1, rec1', heq']
      have e2 : uv.2 = uv'.2 := by rw [rec2, rec2', heq']
      exact Prod.ext e1 e2
    have himg : (∑ d ∈ ((((B a).powerset.filter (fun u => u.card ≤ e a)) ×ˢ
            (Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e)).image
            (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)),
          (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p)
        = ∑ uv ∈ ((B a).powerset.filter (fun u => u.card ≤ e a)) ×ˢ
          (Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e),
          (-1 : ℝ) ^ (uv.1 ∪ uv.2).card * ∏ p ∈ uv.1 ∪ uv.2, g p :=
      Finset.sum_image hinj
    have hdouble : (∑ uv ∈ ((B a).powerset.filter (fun u => u.card ≤ e a)) ×ˢ
            (Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e),
          (-1 : ℝ) ^ (uv.1 ∪ uv.2).card * ∏ p ∈ uv.1 ∪ uv.2, g p)
        = (∑ u ∈ (B a).powerset.filter (fun u => u.card ≤ e a),
            (-1 : ℝ) ^ u.card * ∏ p ∈ u, g p)
          * (∑ v ∈ Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e,
            (-1 : ℝ) ^ v.card * ∏ p ∈ v, g p) := by
      have eprod : (∑ uv ∈ ((B a).powerset.filter (fun u => u.card ≤ e a)) ×ˢ
              (Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e),
            (-1 : ℝ) ^ (uv.1 ∪ uv.2).card * ∏ p ∈ uv.1 ∪ uv.2, g p)
          = ∑ u ∈ (B a).powerset.filter (fun u => u.card ≤ e a),
            ∑ v ∈ Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e,
            (-1 : ℝ) ^ (u ∪ v).card * ∏ p ∈ u ∪ v, g p :=
        Finset.sum_product _ _ _
      have emul : (∑ u ∈ (B a).powerset.filter (fun u => u.card ≤ e a),
            (-1 : ℝ) ^ u.card * ∏ p ∈ u, g p)
          * (∑ v ∈ Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e,
            (-1 : ℝ) ^ v.card * ∏ p ∈ v, g p)
          = ∑ u ∈ (B a).powerset.filter (fun u => u.card ≤ e a),
            ∑ v ∈ Prelim.BlockSieve.SieveSupport (s.biUnion B) s B e,
            ((-1 : ℝ) ^ u.card * ∏ p ∈ u, g p) *
              ((-1 : ℝ) ^ v.card * ∏ p ∈ v, g p) :=
        Finset.sum_mul_sum _ _ _ _
      rw [eprod, emul]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      have huB : u ⊆ B a :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
      have hvP : v ⊆ s.biUnion B :=
        (Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp hv |>.1
      have hvD : Disjoint v (B a) := by
        rw [Finset.disjoint_left]
        intro p hpv hpa
        have hPp : p ∈ s.biUnion B := hvP hpv
        rw [Finset.mem_biUnion] at hPp
        obtain ⟨j, hjJ, hjB⟩ := hPp
        have hdisjaj : Disjoint (B a) (B j) :=
          hdisj a (Finset.mem_insert_self a s) j
            (Finset.mem_insert_of_mem hjJ) (fun heq => has (heq.symm ▸ hjJ))
        exact Prelim.BlockSieve.disjoint_mem_false hdisjaj hpa hjB
      have hdisjuv : Disjoint u v :=
        Finset.disjoint_left.mpr (fun p hpu hpv =>
          Prelim.BlockSieve.disjoint_mem_false hvD hpv (huB hpu))
      rw [Finset.card_union_of_disjoint hdisjuv, pow_add,
        Finset.prod_union hdisjuv]
      ring
    rw [hdecomp, himg, hdouble, ha_side, ih', hprod]

end PrelimLemmas
end Erdos821

end
end

-- Source module Erdos821.Prelim.SieveTransfer
section
/-!
# Sieve transfer: finset prime sets ↔ squarefree divisors (`lem:sieve`)

For `S.primes` (all `Nat.Prime`), `s ↦ ∏ s` maps finsets `s ⊆ S.primes` to
squarefree `d` with `d.primeFactors ⊆ S.primes`, and `d ↦ d.primeFactors`
is the inverse (via `Nat.prod_primeFactors_of_squarefree`). This bridges
`Prelim.BlockSieve`/`SieveExpectation` (finsets) with `Blueprint.Sieve`
(`ℕ` divisors, `products`, `polynomial`, `remainderSum`).
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821
namespace PrelimLemmas

/-- A prime is squarefree. -/
theorem prime_squarefree {p : ℕ} (hp : p.Prime) : Squarefree p := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hxx
  have hxdvd : x ∣ p := dvd_trans (dvd_mul_right x x) hxx
  have heq : x = p := (Nat.prime_dvd_prime_iff_eq hx hp).mp hxdvd
  rw [heq] at hxx
  have hle : p * p ≤ p := Nat.le_of_dvd hp.pos hxx
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- A prime does not divide a product of other distinct primes. -/
theorem prime_not_dvd_prod {s : Finset ℕ} {q : ℕ}
    (hq : q.Prime) (hs : ∀ p ∈ s, p.Prime) (hqout : q ∉ s) :
    ¬ q ∣ ∏ p ∈ s, p := by
  intro hdvd
  have hqPrime : Prime q := Nat.prime_iff.mp hq
  have hex : ∃ p ∈ s, q ∣ p := by
    have h := (Prime.dvd_finsetProd_iff hqPrime (fun p => p)).mp hdvd
    simpa using h
  obtain ⟨p, hpmem, hqp⟩ := hex
  have hp : p.Prime := hs p hpmem
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  subst heq
  exact hqout hpmem

/-- Product of distinct primes is squarefree. -/
theorem prod_primes_squarefree (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert q s₀ has ih =>
    have hq : q.Prime := hs q (Finset.mem_insert_self q s₀)
    have hs₀ : ∀ p ∈ s₀, p.Prime := fun p hp =>
      hs p (Finset.mem_insert_of_mem hp)
    have ihSq := ih hs₀
    have hqSq := prime_squarefree hq
    have hcop : Nat.Coprime q (∏ p ∈ s₀, p) := by
      rw [hq.coprime_iff_not_dvd]
      exact prime_not_dvd_prod hq hs₀ has
    have hiff : Squarefree (q * ∏ p ∈ s₀, p) ↔
        Nat.Coprime q (∏ p ∈ s₀, p) ∧ Squarefree q ∧
          Squarefree (∏ p ∈ s₀, p) :=
      Nat.squarefree_mul_iff
    -- `Squarefree (q * ∏ s₀) ↔ ...`; rewrite `∏ insert` as `q * ∏`
    have hprod : ∏ p ∈ insert q s₀, p = q * ∏ p ∈ s₀, p :=
      Finset.prod_insert has
    rw [hprod]
    exact hiff.mpr ⟨hcop, hqSq, ihSq⟩

/-- Prime factors of a product of distinct primes recover the set. -/
theorem primeFactors_prod_eq (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) : (∏ p ∈ s, p).primeFactors = s := by
  have hprod_ne : ∏ p ∈ s, p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hpmem
    have hp := hs p hpmem
    exact hp.ne_zero
  ext q
  constructor
  · intro hqmem
    have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqdvd : q ∣ ∏ p ∈ s, p := Nat.dvd_of_mem_primeFactors hqmem
    have hqGen : Prime q := Nat.prime_iff.mp hqPrime
    have hex : ∃ p ∈ s, q ∣ p := by
      have h := (Prime.dvd_finsetProd_iff hqGen (fun p => p)).mp hqdvd
      simpa using h
    obtain ⟨p, hpmem, hqp⟩ := hex
    have hp : p.Prime := hs p hpmem
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqPrime hp).mp hqp
    subst heq
    exact hpmem
  · intro hqmem
    have hq : q.Prime := hs q hqmem
    have hqdvd : q ∣ ∏ p ∈ s, p := Finset.dvd_prod_of_mem _ hqmem
    exact hq.mem_primeFactors hqdvd hprod_ne

end PrelimLemmas
end Erdos821

end
end

-- Source module Erdos821.Prelim.SieveLevel
section
/-!
# Sieve level: support products are `≤ z^{4h+2}` (`lem:sieve`)

For `z > 1`, blocks `B_j = Block S z j` (`Z_{j+1} < p ≤ Z_j` with
`Z_j = z^{1/2^j}`), caps `e_j = (j+1)*h`, and `J = range N`, every
`d ∈ SieveSupport (J.biUnion B) J B e` satisfies
`(∏ p ∈ d, (p:ℝ)) ≤ z^{4h+2}`. Per-block `∏_{d∩B_j} ≤ Z_j^{e_j}`
(`Block_le_Z` + `Zscale ≥ 1`), product over `j` via disjoint
decomposition (as in `sieve_prod_le`), then
`∏ Z_j^{e_j} = z^{∑ e_j/2^j} ≤ z^{4h}` via `rpow` + `level_sum_le`,
and `z^{4h} ≤ z^{4h+2}`.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821
namespace PrelimLemmas

/-- `Z_j^{e} = z^{(e:ℝ)/2^j}` via `rpow`. -/
theorem Zscale_pow_eq (z : ℝ) (hz : 0 ≤ z) (j e : ℕ) :
    (Zscale z j) ^ e = z ^ (((e : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
  unfold Zscale
  have h1 : ((z ^ ((1 : ℝ) / (2 : ℝ) ^ j)) ^ e : ℝ)
      = z ^ (((1 : ℝ) / (2 : ℝ) ^ j) * ((e : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast _ e, ← Real.rpow_mul hz]
  rw [h1]
  congr 1
  ring

/-- Product of `z`-rpow factors is `z` to the sum. -/
theorem rpow_prod_eq (z : ℝ) (hz : 0 < z) (J : Finset ℕ) (a : ℕ → ℝ) :
    ∏ j ∈ J, z ^ (a j) = z ^ (∑ j ∈ J, a j) := by
  induction J using Finset.induction with
  | empty => simp [Real.rpow_zero]
  | @insert k s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ih,
      ← Real.rpow_add hz]

/-- Upper support level bound (real product). -/
theorem support_level_le (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (h N : ℕ) (d : Finset ℕ)
    (hd : d ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range N).biUnion (fun j => Block α S z j))
      (Finset.range N) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    ∏ p ∈ d, (p : ℝ) ≤ z ^ (4 * h + 2 : ℕ) := by
  have hz0 : (0 : ℝ) < z := lt_trans one_pos hz
  have hz1le : (1 : ℝ) ≤ z := le_of_lt hz
  -- unpack support
  have hdm := (Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp hd
  obtain ⟨hdP, hcon⟩ := hdm
  have hdisj : ∀ j₁ ∈ Finset.range N, ∀ j₂ ∈ Finset.range N, j₁ ≠ j₂ →
      Disjoint (Block α S z j₁) (Block α S z j₂) := by
    intro j₁ _ j₂ _ hne
    exact Block_disjoint α S z hz hne
  -- decomposition `d = J.biUnion (d ∩ B ·)`
  have hdecomp : (Finset.range N).biUnion (fun j => d ∩ Block α S z j) = d := by
    apply le_antisymm
    · intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨j, _, hj⟩ := hp
      exact (Finset.mem_inter.mp hj).1
    · intro p hp
      have hpp := hdP hp
      rw [Finset.mem_biUnion] at hpp ⊢
      obtain ⟨j, hjJ, hjB⟩ := hpp
      exact ⟨j, hjJ, Finset.mem_inter.mpr ⟨hp, hjB⟩⟩
  have hPD : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      (fun j => d ∩ Block α S z j) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe] at hj₁ hj₂
    simp only [Function.onFun]
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hdisj j₁ hj₁ j₂ hj₂ hne)
  -- per-block real bound `∏_{d∩B_j} ≤ Z_j^{e_j}`
  have hinner : ∀ j ∈ Finset.range N,
      ∏ p ∈ d ∩ Block α S z j, (p : ℝ) ≤ (Zscale z j) ^ ((j + 1) * h) := by
    intro j hj
    have hZ1 : (1 : ℝ) ≤ Zscale z j := le_of_lt (Zscale_gt_one hz j)
    have hcard : (d ∩ Block α S z j).card ≤ (j + 1) * h := hcon j hj
    calc ∏ p ∈ d ∩ Block α S z j, (p : ℝ)
        ≤ ∏ _p ∈ d ∩ Block α S z j, Zscale z j := by
          apply Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _)
          intro p hp
          exact Block_le_Z α S z j p (Finset.mem_inter.mp hp).2
      _ = (Zscale z j) ^ ((d ∩ Block α S z j).card) := Finset.prod_const _
      _ ≤ (Zscale z j) ^ ((j + 1) * h) :=
          pow_le_pow_right₀ hZ1 hcard
  -- assemble `∏_d = ∏_j ∏_{d∩B_j} ≤ ∏_j Z_j^{e_j}`
  have hprod_eq : ∏ p ∈ d, (p : ℝ)
      = ∏ j ∈ Finset.range N, ∏ p ∈ d ∩ Block α S z j, (p : ℝ) := by
    conv_lhs => rw [← hdecomp]
    rw [Finset.prod_biUnion hPD]
  have hprod_le : ∏ p ∈ d, (p : ℝ)
      ≤ ∏ j ∈ Finset.range N, (Zscale z j) ^ ((j + 1) * h) := by
    rw [hprod_eq]
    apply Finset.prod_le_prod₀
    · intro j hj
      apply Finset.prod_nonneg
      intro p _
      exact Nat.cast_nonneg _
    · intro j hj
      exact hinner j hj
  -- rewrite each `Z_j^{e_j}` as `z`-rpow
  have hZeq : ∀ j ∈ Finset.range N,
      (Zscale z j) ^ ((j + 1) * h)
        = z ^ ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j) :=
    fun j _ => Zscale_pow_eq z hz0.le j ((j + 1) * h)
  have hprod_rpow : ∏ j ∈ Finset.range N, (Zscale z j) ^ ((j + 1) * h)
      = z ^ (∑ j ∈ Finset.range N, ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j)) := by
    have : ∏ j ∈ Finset.range N, (Zscale z j) ^ ((j + 1) * h)
        = ∏ j ∈ Finset.range N, z ^ ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hZeq j hj
    rw [this]
    exact rpow_prod_eq z hz0 _ _
  -- exponent sum `≤ 4h`
  have hexp_le : ∑ j ∈ Finset.range N,
      ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j) ≤ ((4 * h : ℕ) : ℝ) := by
    have hsum : ∑ j ∈ Finset.range N,
        ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j)
        = (h : ℝ) * ∑ j ∈ Finset.range N, (((j : ℝ) + 1) / (2 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    rw [hsum]
    have h4 : ∑ j ∈ Finset.range N, (((j : ℝ) + 1) / (2 : ℝ) ^ j) ≤ 4 :=
      Prelim.SieveCalculus.level_sum_le N
    calc (h : ℝ) * ∑ j ∈ Finset.range N, (((j : ℝ) + 1) / (2 : ℝ) ^ j)
        ≤ (h : ℝ) * 4 := by
          apply mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = (((4 * h : ℕ) : ℝ)) := by push_cast; ring
  have hmain : ∏ j ∈ Finset.range N, (Zscale z j) ^ ((j + 1) * h)
      ≤ z ^ (((4 * h : ℕ) : ℝ)) := by
    rw [hprod_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hz1le hexp_le
  have hnat_eq : z ^ (((4 * h : ℕ) : ℝ)) = z ^ (4 * h : ℕ) := by
    rw [Real.rpow_natCast]
  have hle4 : z ^ (4 * h : ℕ) ≤ z ^ (4 * h + 2 : ℕ) := by
    apply pow_le_pow_right₀ hz1le
    omega
  calc ∏ p ∈ d, (p : ℝ) ≤ ∏ j ∈ Finset.range N, (Zscale z j) ^ ((j + 1) * h) :=
        hprod_le
    _ ≤ z ^ (((4 * h : ℕ) : ℝ)) := hmain
    _ = z ^ (4 * h : ℕ) := hnat_eq
    _ ≤ z ^ (4 * h + 2 : ℕ) := hle4

/-- Correction support level: one block has `e+1` instead of `≤e`;
still `≤ z^{4h+2}` since the extra `1/2^{j₀} ≤ 1`. -/
theorem corr_level_le (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (h N j₀ : ℕ) (hj₀ : j₀ ∈ Finset.range N)
    (d : Finset ℕ)
    (hdP : d ⊆ (Finset.range N).biUnion (fun j => Block α S z j))
    (hcon_le : ∀ j ∈ Finset.range N, j ≠ j₀ → (d ∩ Block α S z j).card ≤ (j + 1) * h)
    (hcon_eq : (d ∩ Block α S z j₀).card = (j₀ + 1) * h + 1) :
    ∏ p ∈ d, (p : ℝ) ≤ z ^ (4 * h + 2 : ℕ) := by
  have hz0 : (0 : ℝ) < z := lt_trans one_pos hz
  have hz1le : (1 : ℝ) ≤ z := le_of_lt hz
  have hdisj : ∀ j₁ ∈ Finset.range N, ∀ j₂ ∈ Finset.range N, j₁ ≠ j₂ →
      Disjoint (Block α S z j₁) (Block α S z j₂) := by
    intro j₁ _ j₂ _ hne
    exact Block_disjoint α S z hz hne
  have hdecomp : (Finset.range N).biUnion (fun j => d ∩ Block α S z j) = d := by
    apply le_antisymm
    · intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨j, _, hj⟩ := hp
      exact (Finset.mem_inter.mp hj).1
    · intro p hp
      have hpp := hdP hp
      rw [Finset.mem_biUnion] at hpp ⊢
      obtain ⟨j, hjJ, hjB⟩ := hpp
      exact ⟨j, hjJ, Finset.mem_inter.mpr ⟨hp, hjB⟩⟩
  have hPD : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      (fun j => d ∩ Block α S z j) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe] at hj₁ hj₂
    simp only [Function.onFun]
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hdisj j₁ hj₁ j₂ hj₂ hne)
  -- caps with one extra in `j₀`
  have hcap : ∀ j ∈ Finset.range N,
      (d ∩ Block α S z j).card ≤ (j + 1) * h + (if j = j₀ then 1 else 0) := by
    intro j hj
    by_cases heq : j = j₀
    · subst heq
      rw [if_pos rfl, hcon_eq]
    · rw [if_neg heq]
      exact hcon_le j hj heq
  have hinner : ∀ j ∈ Finset.range N,
      ∏ p ∈ d ∩ Block α S z j, (p : ℝ)
        ≤ (Zscale z j) ^ ((j + 1) * h + (if j = j₀ then 1 else 0)) := by
    intro j hj
    have hZ1 : (1 : ℝ) ≤ Zscale z j := le_of_lt (Zscale_gt_one hz j)
    have hcard := hcap j hj
    calc ∏ p ∈ d ∩ Block α S z j, (p : ℝ)
        ≤ ∏ _p ∈ d ∩ Block α S z j, Zscale z j := by
          apply Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _)
          intro p hp
          exact Block_le_Z α S z j p (Finset.mem_inter.mp hp).2
      _ = (Zscale z j) ^ ((d ∩ Block α S z j).card) := Finset.prod_const _
      _ ≤ (Zscale z j) ^ ((j + 1) * h + (if j = j₀ then 1 else 0)) :=
          pow_le_pow_right₀ hZ1 hcard
  have hprod_eq : ∏ p ∈ d, (p : ℝ)
      = ∏ j ∈ Finset.range N, ∏ p ∈ d ∩ Block α S z j, (p : ℝ) := by
    conv_lhs => rw [← hdecomp]
    rw [Finset.prod_biUnion hPD]
  have hprod_le : ∏ p ∈ d, (p : ℝ)
      ≤ ∏ j ∈ Finset.range N,
        (Zscale z j) ^ ((j + 1) * h + (if j = j₀ then 1 else 0)) := by
    rw [hprod_eq]
    apply Finset.prod_le_prod₀
    · intro j hj
      apply Finset.prod_nonneg
      intro p _
      exact Nat.cast_nonneg _
    · intro j hj
      exact hinner j hj
  have hZeq : ∀ j ∈ Finset.range N,
      (Zscale z j) ^ ((j + 1) * h + (if j = j₀ then 1 else 0))
        = z ^ (((((j + 1) * h + (if j = j₀ then 1 else 0) : ℕ)) : ℝ)
          / (2 : ℝ) ^ j) :=
    fun j _ => Zscale_pow_eq z hz0.le j _
  have hprod_rpow : ∏ j ∈ Finset.range N,
      (Zscale z j) ^ ((j + 1) * h + (if j = j₀ then 1 else 0))
      = z ^ (∑ j ∈ Finset.range N,
        (((((j + 1) * h + (if j = j₀ then 1 else 0) : ℕ)) : ℝ)
          / (2 : ℝ) ^ j)) := by
    have : ∏ j ∈ Finset.range N,
        (Zscale z j) ^ ((j + 1) * h + (if j = j₀ then 1 else 0))
        = ∏ j ∈ Finset.range N, z ^
          (((((j + 1) * h + (if j = j₀ then 1 else 0) : ℕ)) : ℝ)
            / (2 : ℝ) ^ j) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hZeq j hj
    rw [this]
    exact rpow_prod_eq z hz0 _ _
  -- exponent `≤ 4h+1`
  have hexp_le : ∑ j ∈ Finset.range N,
      (((((j + 1) * h + (if j = j₀ then 1 else 0) : ℕ)) : ℝ) / (2 : ℝ) ^ j)
      ≤ (((4 * h + 1 : ℕ)) : ℝ) := by
    have hsplit : ∀ j ∈ Finset.range N,
        (((((j + 1) * h + (if j = j₀ then 1 else 0) : ℕ)) : ℝ) / (2 : ℝ) ^ j)
        = ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j)
          + ((if j = j₀ then (1 : ℝ) else 0) / (2 : ℝ) ^ j) := by
      intro j _
      by_cases heq : j = j₀
      · subst heq
        simp only [if_pos rfl]
        push_cast
        ring
      · simp only [if_neg heq]
        push_cast
        ring
    have hsum_eq : ∑ j ∈ Finset.range N,
        (((((j + 1) * h + (if j = j₀ then 1 else 0) : ℕ)) : ℝ) / (2 : ℝ) ^ j)
        = (∑ j ∈ Finset.range N, ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j))
          + (∑ j ∈ Finset.range N, ((if j = j₀ then (1 : ℝ) else 0) / (2 : ℝ) ^ j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      exact hsplit j hj
    rw [hsum_eq]
    have hbase : ∑ j ∈ Finset.range N, ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j)
        ≤ ((4 * h : ℕ) : ℝ) := by
      have hsum : ∑ j ∈ Finset.range N,
          ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j)
          = (h : ℝ) * ∑ j ∈ Finset.range N, (((j : ℝ) + 1) / (2 : ℝ) ^ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      rw [hsum]
      have h4 : ∑ j ∈ Finset.range N, (((j : ℝ) + 1) / (2 : ℝ) ^ j) ≤ 4 :=
        Prelim.SieveCalculus.level_sum_le N
      calc (h : ℝ) * ∑ j ∈ Finset.range N, (((j : ℝ) + 1) / (2 : ℝ) ^ j)
          ≤ (h : ℝ) * 4 := by
            apply mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
        _ = (((4 * h : ℕ) : ℝ)) := by push_cast; ring
    have hextra : ∑ j ∈ Finset.range N,
        ((if j = j₀ then (1 : ℝ) else 0) / (2 : ℝ) ^ j) ≤ 1 := by
      have hsingle : ∑ j ∈ Finset.range N,
          ((if j = j₀ then (1 : ℝ) else 0) / (2 : ℝ) ^ j)
          = (1 : ℝ) / (2 : ℝ) ^ j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hjne
          simp [hjne]
        · intro hcon
          exact absurd hj₀ hcon
      rw [hsingle]
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ :=
        one_le_pow₀ (by norm_num)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ j₀ := pow_pos (by norm_num) _
      rw [div_le_one hpos]
      exact hpow1
    calc (∑ j ∈ Finset.range N, ((((j + 1) * h : ℕ) : ℝ) / (2 : ℝ) ^ j))
          + (∑ j ∈ Finset.range N, ((if j = j₀ then (1 : ℝ) else 0) / (2 : ℝ) ^ j))
        ≤ ((4 * h : ℕ) : ℝ) + 1 := add_le_add hbase hextra
      _ = ((((4 * h + 1 : ℕ)) : ℝ)) := by push_cast; ring
  have hmain : ∏ j ∈ Finset.range N,
      (Zscale z j) ^ ((j + 1) * h + (if j = j₀ then 1 else 0))
      ≤ z ^ ((((4 * h + 1 : ℕ)) : ℝ)) := by
    rw [hprod_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hz1le hexp_le
  have hnat_eq : z ^ ((((4 * h + 1 : ℕ)) : ℝ)) = z ^ (4 * h + 1 : ℕ) := by
    rw [Real.rpow_natCast]
  have hle : z ^ (4 * h + 1 : ℕ) ≤ z ^ (4 * h + 2 : ℕ) := by
    apply pow_le_pow_right₀ hz1le
    omega
  calc ∏ p ∈ d, (p : ℝ)
      ≤ ∏ j ∈ Finset.range N,
        (Zscale z j) ^ ((j + 1) * h + (if j = j₀ then 1 else 0)) := hprod_le
    _ ≤ z ^ ((((4 * h + 1 : ℕ)) : ℝ)) := hmain
    _ = z ^ (4 * h + 1 : ℕ) := hnat_eq
    _ ≤ z ^ (4 * h + 2 : ℕ) := hle

end PrelimLemmas
end Erdos821

end
end

-- Source module Erdos821.Prelim.SieveCounting
section
/-!
# Sieve counting, upper part (`lem:sieve`, `eq:block-sieve`)

For `S : SieveData`, `z > 1`, `Jmax` with `Z_Jmax < 2`, `J = range Jmax`,
`B j = Block S z j`, `e j = (j+1)*h` (`h` even), `g = S.density`:
`sifted ≤ ∑ weight·Uval ≤ X·∏S + remainderSum`, where `∏S = ∏ blockExpS`
(`support_weighted_sum_eq`) and the remainder is bounded via transfer
(`primeFactors_prod_eq`, `prod_primes_squarefree`) + level
(`support_level_le`) so the support image lies in `S.products D`
(`D = z^{4h+2}`).
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821
namespace PrelimLemmas

/-- Bad prime set of an object. -/
def badFinset (α : Type) (S : Erdos821.Blueprint.SieveData α) (a : α) : Finset ℕ :=
  S.primes.filter (fun p => S.bad p a)

/-- `badFinset` is the filter; membership. -/
theorem mem_badFinset (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (a : α) (p : ℕ) :
    p ∈ badFinset α S a ↔ p ∈ S.primes ∧ S.bad p a := by
  simp [badFinset]

/-- Covering: every bad prime lies in some block. -/
theorem badFinset_covered (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C) (a : α) :
    badFinset α S a ⊆ (Finset.range Jmax).biUnion (fun j => Block α S z j) := by
  intro p hp
  have hpmem : p ∈ S.primes := (Finset.mem_filter.mp hp).1
  have hple : (p : ℝ) ≤ z := (hdb.2.2.1 p hpmem).1
  obtain ⟨j, hjJ, hjB⟩ := Block_cover α S z hz Jmax hJ p hpmem hple
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, hjB⟩

/-- Sifted indicator equals `badFinset = ∅` indicator. -/
theorem sifted_term_eq (α : Type) (S : Erdos821.Blueprint.SieveData α) (a : α) :
    (if ∀ p ∈ S.primes, ¬ S.bad p a then S.weight a else 0)
      = S.weight a * (if badFinset α S a = ∅ then (1 : ℝ) else 0) := by
  by_cases h : ∀ p ∈ S.primes, ¬ S.bad p a
  · have hempty : badFinset α S a = ∅ := by
      unfold badFinset
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      exact h p hp
    have hif : (if badFinset α S a = ∅ then (1 : ℝ) else 0) = 1 :=
      if_pos hempty
    rw [if_pos h, hif, mul_one]
  · have hne : badFinset α S a ≠ ∅ := by
      intro hempty
      apply h
      intro p hp
      have : p ∉ badFinset α S a := hempty ▸ Finset.notMem_empty p
      simp [badFinset] at this
      exact this hp
    have hif : (if badFinset α S a = ∅ then (1 : ℝ) else 0) = 0 :=
      if_neg hne
    rw [if_neg h, hif, mul_zero]

/-- Pointwise upper: sifted term `≤ weight·Uval`. -/
theorem sifted_term_le_Uval (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C)
    (h : ℕ) (he : Even h) (a : α) (ha : a ∈ S.objects) :
    (if ∀ p ∈ S.primes, ¬ S.bad p a then S.weight a else 0)
      ≤ S.weight a * Prelim.BlockSieve.Uval (Finset.range Jmax)
        (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a) := by
  rw [sifted_term_eq]
  have hcov := badFinset_covered α S z hz Jmax hJ η C hdb a
  have heJ : ∀ j ∈ Finset.range Jmax, Even ((j + 1) * h) :=
    fun j _ => he.mul_left _
  have hUI := Prelim.BlockSieve.Uval_ge_avoid (Finset.range Jmax)
    (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a) hcov heJ
  have hw := S.nonneg a ha
  by_cases hempty : badFinset α S a = ∅
  · have hif : (if badFinset α S a = ∅ then (1 : ℝ) else 0) = 1 :=
      if_pos hempty
    have hUI1 : (1 : ℝ) ≤ Prelim.BlockSieve.Uval (Finset.range Jmax)
        (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a) := by
      have h2 := hUI
      rw [hif] at h2
      exact h2
    have hgoal : S.weight a * (if badFinset α S a = ∅ then (1 : ℝ) else 0)
        = S.weight a * 1 := by rw [hif]
    rw [hgoal]
    exact mul_le_mul_of_nonneg_left hUI1 hw
  · have hif : (if badFinset α S a = ∅ then (1 : ℝ) else 0) = 0 :=
      if_neg hempty
    have hgoal : S.weight a * (if badFinset α S a = ∅ then (1 : ℝ) else 0)
        = 0 := by rw [hif, mul_zero]
    rw [hgoal]
    exact mul_nonneg hw (Prelim.BlockSieve.Uval_nonneg _ _ _ _ heJ)

/-- Global upper: `sifted ≤ ∑ weight·Uval`. -/
theorem sifted_le_sum_Uval (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C)
    (h : ℕ) (he : Even h) :
    S.sifted ≤ ∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Uval
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) (badFinset α S a) := by
  unfold Erdos821.Blueprint.SieveData.sifted
  apply Finset.sum_le_sum
  intro a ha
  exact sifted_term_le_Uval α S z hz Jmax hJ η C hdb h he a ha

/-- `Uval` equals the real signed support sum (cast of `sieveSupport_sum_eq`). -/
theorem Uval_eq_support_sum (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C)
    (h : ℕ) (a : α) :
    Prelim.BlockSieve.Uval (Finset.range Jmax)
      (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
      = ∑ s ∈ (Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).filter
        (· ⊆ badFinset α S a), (-1 : ℝ) ^ s.card := by
  have hcov := badFinset_covered α S z hz Jmax hJ η C hdb a
  have hdisj : ∀ j₁ ∈ Finset.range Jmax, ∀ j₂ ∈ Finset.range Jmax, j₁ ≠ j₂ →
      Disjoint (Block α S z j₁) (Block α S z j₂) := by
    intro j₁ _ j₂ _ hne
    exact Block_disjoint α S z hz hne
  have hint := Prelim.BlockSieve.sieveSupport_sum_eq
    ((Finset.range Jmax).biUnion (fun j => Block α S z j))
    (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)
    (badFinset α S a) hcov hcov hdisj
  have hUval_cast : Prelim.BlockSieve.Uval (Finset.range Jmax)
      (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
      = ((∏ j ∈ Finset.range Jmax,
        Prelim.SieveCalculus.blockUpper ((j + 1) * h)
          ((badFinset α S a ∩ Block α S z j).card) : ℤ) : ℝ) := by
    unfold Prelim.BlockSieve.Uval Prelim.BlockSieve.blkU
    rw [Int.cast_prod]
  have hsum_cast : (∑ s ∈ (Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).filter
      (· ⊆ badFinset α S a), (-1 : ℝ) ^ s.card)
      = ((∑ s ∈ (Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).filter
        (· ⊆ badFinset α S a), (-1 : ℤ) ^ s.card : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hUval_cast, hsum_cast, hint]

/-- Blocks cover primes: `J.biUnion B ⊆ primes`. -/
theorem biUnion_subset_primes (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax : ℕ) :
    (Finset.range Jmax).biUnion (fun j => Block α S z j) ⊆ S.primes := by
  intro p hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨j, _, hjB⟩ := hp
  exact Block_subset α S z j hjB

/-- Support sets consist of primes. -/
theorem support_subset_primes (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    s ⊆ S.primes :=
  ((Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp hs).1.trans
    (biUnion_subset_primes α S z Jmax)

/-- Support sets have prime elements. -/
theorem support_prime (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h))
    (p : ℕ) (hp : p ∈ s) : p.Prime :=
  S.prime p (support_subset_primes α S z Jmax h s hs hp)

/-- `∏ s` recovers `s` as prime factors. -/
theorem support_prod_primeFactors (α : Type)
    (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    (∏ q ∈ s, q).primeFactors = s :=
  primeFactors_prod_eq s (fun p hp => support_prime α S z Jmax h s hs p hp)

/-- Monomial at `∏ s` equals the subset indicator. -/
theorem monomial_eq_subset (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h))
    (a : α) :
    S.monomial (∏ q ∈ s, q) a
      = (if s ⊆ badFinset α S a then (1 : ℝ) else 0) := by
  have hpf := support_prod_primeFactors α S z Jmax h s hs
  unfold Erdos821.Blueprint.SieveData.monomial
  have hequiv : (∀ p ∈ (∏ q ∈ s, q).primeFactors, S.bad p a)
      ↔ s ⊆ badFinset α S a := by
    constructor
    · intro hall p hpmem
      have hmem : p ∈ (∏ q ∈ s, q).primeFactors := hpf.symm ▸ hpmem
      have hbad := hall p hmem
      rw [mem_badFinset]
      exact ⟨support_subset_primes α S z Jmax h s hs hpmem, hbad⟩
    · intro hsub p hpmem
      have hmem : p ∈ s := hpf ▸ hpmem
      have hmem2 := hsub hmem
      exact (mem_badFinset α S a p).mp hmem2 |>.2
  simp only [hequiv]

/-- Density at `∏ s` factorizes. -/
theorem g_prod_eq (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    S.g (∏ q ∈ s, q) = ∏ p ∈ s, S.density p := by
  unfold Erdos821.Blueprint.SieveData.g
  rw [support_prod_primeFactors α S z Jmax h s hs]

/-- Weighted upper sum as a double sum (interchange preparation). -/
theorem sum_Uval_eq_double (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C) (h : ℕ) :
    ∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Uval
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) (badFinset α S a)
    = ∑ s ∈ Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
      ∑ a ∈ S.objects,
        (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0) := by
  have hUval : ∀ a ∈ S.objects,
      S.weight a * Prelim.BlockSieve.Uval (Finset.range Jmax)
        (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
      = ∑ s ∈ Prelim.BlockSieve.SieveSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0) := by
    intro a _
    rw [Uval_eq_support_sum α S z hz Jmax hJ η C hdb h a, Finset.mul_sum]
    exact Finset.sum_filter (fun s => s ⊆ badFinset α S a)
      (fun s => S.weight a * (-1 : ℝ) ^ s.card)
  have hstep : ∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Uval
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) (badFinset α S a)
      = ∑ a ∈ S.objects, ∑ s ∈ Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0) :=
    Finset.sum_congr rfl (fun a ha => hUval a ha)
  rw [hstep]
  exact Finset.sum_comm

/-- Inner sum equals `(-1)^{|s|}·(X·g + r)`. -/
theorem inner_sum_eq (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    ∑ a ∈ S.objects,
      (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0)
    = (-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q) + S.remainder (∏ q ∈ s, q)) := by
  have hmon : ∀ a ∈ S.objects,
      (if s ⊆ badFinset α S a then S.weight a else 0)
      = S.weight a * S.monomial (∏ q ∈ s, q) a := by
    intro a _
    rw [monomial_eq_subset α S z Jmax h s hs a]
    by_cases hsub : s ⊆ badFinset α S a <;> simp [hsub]
  have hG : ∀ a ∈ S.objects,
      (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0)
      = (-1 : ℝ) ^ s.card * (if s ⊆ badFinset α S a then S.weight a else 0) := by
    intro a _
    by_cases hsub : s ⊆ badFinset α S a <;> simp [hsub, mul_comm]
  have hsum1 : ∑ a ∈ S.objects,
      (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0)
      = (-1 : ℝ) ^ s.card * ∑ a ∈ S.objects,
        (if s ⊆ badFinset α S a then S.weight a else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    exact hG a ha
  have hsum2 : ∑ a ∈ S.objects,
      (if s ⊆ badFinset α S a then S.weight a else 0)
      = ∑ a ∈ S.objects, S.weight a * S.monomial (∏ q ∈ s, q) a := by
    apply Finset.sum_congr rfl
    intro a ha
    exact hmon a ha
  have hsum3 : ∑ a ∈ S.objects, S.weight a * S.monomial (∏ q ∈ s, q) a
      = S.X * S.g (∏ q ∈ s, q) + S.remainder (∏ q ∈ s, q) := by
    have hdef : S.remainder (∏ q ∈ s, q)
        = (∑ a ∈ S.objects, S.weight a * S.monomial (∏ q ∈ s, q) a)
          - S.X * S.g (∏ q ∈ s, q) := rfl
    linarith
  rw [hsum1, hsum2, hsum3]

/-- Support product map is injective on prime sets. -/
theorem support_prod_injOn (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) :
    Set.InjOn (fun s : Finset ℕ => ∏ q ∈ s, q)
      ↑(Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) := by
  intro s hs t ht heq
  have hs' := support_prod_primeFactors α S z Jmax h s
    (Finset.mem_coe.mp hs)
  have ht' := support_prod_primeFactors α S z Jmax h t
    (Finset.mem_coe.mp ht)
  have heq' : (∏ q ∈ s, q) = (∏ q ∈ t, q) := heq
  calc s = (∏ q ∈ s, q).primeFactors := hs'.symm
    _ = (∏ q ∈ t, q).primeFactors := by rw [heq']
    _ = t := ht'

/-- Support image lies in `products D` (`D = z^{4h+2}`). -/
theorem support_image_subset (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax h : ℕ)
    (D : ℝ) (hD : D = z ^ (4 * h + 2 : ℕ)) :
    (Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).image
      (fun s : Finset ℕ => ∏ q ∈ s, q)
    ⊆ S.products D := by
  intro d hd
  rw [Finset.mem_image] at hd
  obtain ⟨s, hs, rfl⟩ := hd
  have hsq := prod_primes_squarefree s
    (fun p hp => support_prime α S z Jmax h s hs p hp)
  have hpf := support_prod_primeFactors α S z Jmax h s hs
  have hprimes : (∏ q ∈ s, q).primeFactors ⊆ S.primes := by
    rw [hpf]
    exact support_subset_primes α S z Jmax h s hs
  have hz0 : (0 : ℝ) < z := lt_trans one_pos hz
  have hDpos : (0 : ℝ) < D := by rw [hD]; positivity
  have hlevel : ((∏ q ∈ s, q : ℕ) : ℝ) ≤ D := by
    have hle := support_level_le α S z hz h Jmax s hs
    have hcast : ((∏ q ∈ s, q : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := Nat.cast_prod _ _
    rw [hcast, hD]
    exact hle
  have hd1 : 1 ≤ ∏ q ∈ s, q := by
    apply Finset.one_le_prod
    intro p hp
    exact (support_prime α S z Jmax h s hs p hp).pos
  have hdle : ∏ q ∈ s, q ≤ ⌊D⌋₊ :=
    Nat.le_floor hlevel
  unfold Erdos821.Blueprint.SieveData.products
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hd1, hdle⟩, hsq, hprimes⟩

/-- Upper counting: `sifted ≤ X·∏S + remainderSum`. -/
theorem sifted_le_main_add_remainder (α : Type)
    (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C)
    (h : ℕ) (he : Even h) :
    S.sifted ≤ S.X * (∏ j ∈ Finset.range Jmax,
        blockExpS (Block α S z j) S.density ((j + 1) * h))
      + S.remainderSum (z ^ (4 * h + 2 : ℕ)) := by
  have hsupp_le := sifted_le_sum_Uval α S z hz Jmax hJ η C hdb h he
  have hdouble := sum_Uval_eq_double α S z hz Jmax hJ η C hdb h
  -- rewrite `∑ w·Uval` as `∑_s ∑_a`
  have hsupp : Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)
      = Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h) := rfl
  -- main term via weighted support sum
  have hmain : ∑ s ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
      (-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q))
      = S.X * (∏ j ∈ Finset.range Jmax,
        blockExpS (Block α S z j) S.density ((j + 1) * h)) := by
    have hweighted := support_weighted_sum_eq (Finset.range Jmax)
      (fun j => Block α S z j) (fun j => (j + 1) * h) S.density
      (fun j₁ _ j₂ _ hne => Block_disjoint α S z hz hne)
    have hg : ∀ s ∈ Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        S.g (∏ q ∈ s, q) = ∏ p ∈ s, S.density p := by
      intro s hs
      exact g_prod_eq α S z Jmax h s hs
    have hsum_eq : ∑ s ∈ Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q))
        = S.X * ∑ s ∈ Prelim.BlockSieve.SieveSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
          ((-1 : ℝ) ^ s.card * ∏ p ∈ s, S.density p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [hg s hs]
      ring
    rw [hsum_eq, ← hweighted]
  -- combine inner sums
  have hcombine : ∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Uval
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) (badFinset α S a)
      = S.X * (∏ j ∈ Finset.range Jmax,
        blockExpS (Block α S z j) S.density ((j + 1) * h))
        + ∑ s ∈ Prelim.BlockSieve.SieveSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
          (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q) := by
    rw [hdouble]
    have hinner : ∀ s ∈ Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        ∑ a ∈ S.objects,
          (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0)
        = (-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q))
          + (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q) := by
      intro s hs
      have h1 := inner_sum_eq α S z Jmax h s hs
      rw [h1, mul_add]
    have h1 : ∑ s ∈ Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        ∑ a ∈ S.objects,
          (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0)
        = ∑ s ∈ Prelim.BlockSieve.SieveSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
          ((-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q))
            + (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q)) :=
      Finset.sum_congr rfl (fun s hs => hinner s hs)
    rw [h1, Finset.sum_add_distrib, hmain]
  -- remainder part `≤ remainderSum`
  have hrem_le : ∑ s ∈ Prelim.BlockSieve.SieveSupport
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
      (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q)
      ≤ S.remainderSum (z ^ (4 * h + 2 : ℕ)) := by
    have hterm : ∀ s ∈ Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q)
        ≤ |S.remainder (∏ q ∈ s, q)| := by
      intro s _
      rcases neg_one_pow_eq_or (R := ℝ) s.card with h1 | h1
      · rw [h1, one_mul]
        exact le_abs_self _
      · rw [h1, neg_one_mul]
        exact neg_le_abs _
    have hsum_abs : ∑ s ∈ Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q)
        ≤ ∑ s ∈ Prelim.BlockSieve.SieveSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
          |S.remainder (∏ q ∈ s, q)| := by
      apply Finset.sum_le_sum
      intro s hs
      exact hterm s hs
    have himage_eq : ∑ s ∈ Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        |S.remainder (∏ q ∈ s, q)|
        = ∑ d ∈ (Prelim.BlockSieve.SieveSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).image
          (fun s : Finset ℕ => ∏ q ∈ s, q),
          |S.remainder d| := by
      rw [Finset.sum_image]
      intro s hs t ht heq
      exact support_prod_injOn α S z Jmax h
        (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr ht) heq
    have hsub := support_image_subset α S z hz Jmax h
      (z ^ (4 * h + 2 : ℕ)) rfl
    have hle_image : ∑ d ∈ (Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).image
        (fun s : Finset ℕ => ∏ q ∈ s, q), |S.remainder d|
        ≤ ∑ d ∈ S.products (z ^ (4 * h + 2 : ℕ)), |S.remainder d| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d _ _
      exact abs_nonneg _
    have hremainder : S.remainderSum (z ^ (4 * h + 2 : ℕ))
        = ∑ d ∈ S.products (z ^ (4 * h + 2 : ℕ)), |S.remainder d| := rfl
    linarith [hsum_abs, himage_eq, hle_image, hremainder]
  linarith [hsupp_le, hcombine, hrem_le]

end PrelimLemmas
end Erdos821

end
end

-- Source module Erdos821.Prelim.SieveErrors
section
/-!
# Sieve errors: `R_h` decay and product expectations (`lem:sieve`)

For blocks `j ∈ range N` with `e_j = (j+1)*h`, densities `0 ≤ g ≤ 1-η`
and block mass `≤ C`, `R_h = ∑ e_j/a_j ≤ K·e^{-h}` uniformly in `N`
(via `tailTerm` + `block_avoidance_ge` + `exists_tailSum_bound`), and
`∏S - ∏A ≤ E_corr` via `prod_telescope_le` (using `blockExp_bounds`
for even `h`). `e^{R}` avoided: `∏S-∏A ≤ E_corr ≤ …` directly with
`R ≤ 1/2` from `1+h ≤ e^{h}`.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821
namespace PrelimLemmas

/-- Per-block `1/a_j ≤ e^{C/η}` from avoidance lower bound. -/
theorem inv_avoidance_le (B : Finset ℕ) (g : ℕ → ℝ) (η C : ℝ)
    (hη : 0 < η)
    (hg0 : ∀ p ∈ B, 0 ≤ g p) (hg1 : ∀ p ∈ B, g p ≤ 1 - η)
    (hsum : ∑ p ∈ B, g p ≤ C) :
    1 / blockExpA B g ≤ Real.exp (C / η) := by
  have ha := Prelim.SieveCalculus.block_avoidance_ge B g η C hη hg0 hg1 hsum
  have hexp : (0 : ℝ) < Real.exp (-C / η) := Real.exp_pos _
  have h1 : (1 : ℝ) / blockExpA B g ≤ 1 / Real.exp (-C / η) :=
    one_div_le_one_div_of_le hexp ha
  have h2 : (1 : ℝ) / Real.exp (-C / η) = Real.exp (C / η) := by
    rw [neg_div, Real.exp_neg, one_div, inv_inv]
  rw [h2] at h1
  exact h1

/-- Uniform `R_h` bound `∑ e_j/a_j ≤ K·e^{-h}` over `range N`
(independent of `N`, hence of `z`). -/
theorem exists_R_bound (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ m₀ : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ (h N : ℕ), m₀ ≤ h → 1 ≤ h →
        ∀ (B : ℕ → Finset ℕ) (g : ℕ → ℝ),
        (∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η) →
        (∀ j ∈ Finset.range N, ∑ p ∈ B j, g p ≤ C) →
        ∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
          ≤ K * Real.exp (-((h : ℕ) : ℝ)) := by
  obtain ⟨m₀, K₀, hK0, hden0, hbound⟩ :=
    Prelim.SieveCalculus.exists_tailSum_bound C hC
  refine ⟨m₀, Real.exp (C / η) * K₀, mul_pos (Real.exp_pos _) hK0, ?_⟩
  intro h N hh0 hh1 B g hgB hsumB
  have hexpC : (0 : ℝ) < Real.exp (C / η) := Real.exp_pos _
  have hterm : ∀ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
      ≤ Real.exp (C / η) * Prelim.SieveCalculus.tailTerm C ((j + 1) * h) := by
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 - η := fun p hp => (hgB j hj p hp).2
    have hsum : ∑ p ∈ B j, g p ≤ C := hsumB j hj
    have he_le := blockExpE_le_tail (B j) g ((j + 1) * h) C hg0 hsum
    have ha_le := inv_avoidance_le (B j) g η C hη hg0 hg1 hsum
    have he_nn : (0 : ℝ) ≤ blockExpE (B j) g ((j + 1) * h) := by
      unfold blockExpE
      apply Finset.sum_nonneg
      intro T hT
      have hP := trialProb_nonneg (B j) g
        (fun p hp => hg0 p hp)
        (fun p hp => by
          have := hg1 p hp
          linarith [hη]) T (Finset.mem_powerset.mp hT)
      have hE : (0 : ℝ) ≤ blockEval ((j + 1) * h) T := by
        unfold blockEval
        exact Nat.cast_nonneg _
      exact mul_nonneg hP hE
    have ha_nn : (0 : ℝ) ≤ 1 / blockExpA (B j) g := by
      apply one_div_nonneg.mpr
      have ha := Prelim.SieveCalculus.block_avoidance_ge (B j) g η C
        hη hg0 hg1 hsum
      have hexp : (0 : ℝ) < Real.exp (-C / η) := Real.exp_pos _
      exact le_of_lt (lt_of_lt_of_le hexp ha)
    have htail_nn : (0 : ℝ) ≤ Prelim.SieveCalculus.tailTerm C ((j + 1) * h) :=
      Prelim.SieveCalculus.tailTerm_nonneg hC _
    calc blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
        = blockExpE (B j) g ((j + 1) * h) * (1 / blockExpA (B j) g) := by
          rw [div_eq_mul_one_div]
      _ ≤ Prelim.SieveCalculus.tailTerm C ((j + 1) * h)
          * Real.exp (C / η) :=
          mul_le_mul he_le ha_le ha_nn htail_nn
      _ = Real.exp (C / η) * Prelim.SieveCalculus.tailTerm C ((j + 1) * h) := by
          ring
  calc ∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
      ≤ ∑ j ∈ Finset.range N,
        Real.exp (C / η) * Prelim.SieveCalculus.tailTerm C ((j + 1) * h) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hterm j hj
    _ = Real.exp (C / η) * ∑ j ∈ Finset.range N,
        Prelim.SieveCalculus.tailTerm C ((j + 1) * h) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (C / η) * (K₀ * Real.exp (-((h : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hexpC.le
        exact hbound h hh0 hh1 N
    _ = Real.exp (C / η) * K₀ * Real.exp (-((h : ℕ) : ℝ)) := by
        ring

/-- Correction sum `E_corr = ∑ e_j ∏_{k≠j} S_k` dominates `∏S-∏A`
via telescoping (needs even `h` for per-block `0≤S-A≤e`). -/
noncomputable def corrExp (N : ℕ) (B : ℕ → Finset ℕ) (g : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N,
    blockExpE (B j) g ((j + 1) * h) *
      ∏ k ∈ (Finset.range N).erase j, blockExpS (B k) g ((k + 1) * h)

theorem prod_sub_le_corr (N : ℕ) (B : ℕ → Finset ℕ) (g : ℕ → ℝ) (h : ℕ)
    (he : Even h)
    (hg : ∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1) :
    (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
      - (∏ j ∈ Finset.range N, blockExpA (B j) g)
      ≤ corrExp N B g h := by
  have hej : ∀ j ∈ Finset.range N, Even ((j + 1) * h) :=
    fun j _ => he.mul_left _
  have hI : ∀ j ∈ Finset.range N, 0 ≤ blockExpA (B j) g := by
    intro j hj
    unfold blockExpA
    apply Finset.prod_nonneg
    intro p hp
    have hg1 : g p ≤ 1 := (hg j hj p hp).2
    linarith
  -- `A_j ≤ S_j` and `S_j-A_j ≤ e_j` from `blockExp_bounds` (even truncation)
  have hIU : ∀ j ∈ Finset.range N,
      blockExpA (B j) g ≤ blockExpS (B j) g ((j + 1) * h) := by
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hg j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 := fun p hp => (hg j hj p hp).2
    have hb := blockExp_bounds (B j) g ((j + 1) * h) (hej j hj) hg0 hg1
    linarith [hb.1]
  have hUE : ∀ j ∈ Finset.range N,
      blockExpS (B j) g ((j + 1) * h) - blockExpA (B j) g
        ≤ blockExpE (B j) g ((j + 1) * h) := by
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hg j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 := fun p hp => (hg j hj p hp).2
    have hb := blockExp_bounds (B j) g ((j + 1) * h) (hej j hj) hg0 hg1
    exact hb.2
  have htele := Prelim.SieveCalculus.prod_telescope_le (Finset.range N)
    (fun j => blockExpA (B j) g) (fun j => blockExpS (B j) g ((j + 1) * h))
    (fun j => blockExpE (B j) g ((j + 1) * h)) hI hIU hUE
  unfold corrExp
  exact htele

/-- `1/(1-R) ≤ 1+2R` for `0 ≤ R ≤ 1/2` (avoids `e^{R}`). -/
theorem one_div_one_sub_le (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ 1 / 2) :
    1 / (1 - R) ≤ 1 + 2 * R := by
  have h1R : (0 : ℝ) < 1 - R := by linarith
  rw [div_le_iff₀ h1R]
  have hkey : (1 : ℝ) ≤ (1 + 2 * R) * (1 - R) := by
    have : (1 + 2 * R) * (1 - R) - 1 = R * (1 - 2 * R) := by ring
    have hnn : (0 : ℝ) ≤ R * (1 - 2 * R) :=
      mul_nonneg hR0 (by linarith)
    linarith
  linarith [hkey]

/-- `E_corr = (∏S)·R'` with `R' = ∑ e_j/S_j`. -/
theorem corr_eq_prod_mul (N : ℕ) (B : ℕ → Finset ℕ) (g : ℕ → ℝ) (h : ℕ)
    (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C) (he : Even h)
    (hgB : ∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η)
    (hsumB : ∀ j ∈ Finset.range N, ∑ p ∈ B j, g p ≤ C) :
    corrExp N B g h
      = (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
        (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) /
            blockExpS (B j) g ((j + 1) * h)) := by
  have hej : ∀ j ∈ Finset.range N, Even ((j + 1) * h) :=
    fun j _ => he.mul_left _
  -- positivity `S_j > 0` via `A_j ≥ e^{-C/η} > 0` and `S_j ≥ A_j`
  have hSpos : ∀ j ∈ Finset.range N,
      0 < blockExpS (B j) g ((j + 1) * h) := by
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 - η := fun p hp => (hgB j hj p hp).2
    have hsum : ∑ p ∈ B j, g p ≤ C := hsumB j hj
    have ha_ge := Prelim.SieveCalculus.block_avoidance_ge (B j) g η C
      hη hg0 hg1 hsum
    have hexp : (0 : ℝ) < Real.exp (-C / η) := Real.exp_pos _
    have ha_pos : (0 : ℝ) < blockExpA (B j) g :=
      lt_of_lt_of_le hexp ha_ge
    have hg0' : ∀ p ∈ B j, 0 ≤ g p := hg0
    have hg1' : ∀ p ∈ B j, g p ≤ 1 := fun p hp => by
      have := hg1 p hp
      linarith [hη]
    have hb := blockExp_bounds (B j) g ((j + 1) * h) (hej j hj) hg0' hg1'
    have hSA : blockExpA (B j) g ≤ blockExpS (B j) g ((j + 1) * h) := by
      linarith [hb.1]
    exact lt_of_lt_of_le ha_pos hSA
  have hSne : ∀ j ∈ Finset.range N,
      blockExpS (B j) g ((j + 1) * h) ≠ 0 := fun j hj =>
    ne_of_gt (hSpos j hj)
  unfold corrExp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hprod : blockExpS (B j) g ((j + 1) * h) *
      ∏ k ∈ (Finset.range N).erase j, blockExpS (B k) g ((k + 1) * h)
      = ∏ k ∈ Finset.range N, blockExpS (B k) g ((k + 1) * h) :=
    Finset.mul_prod_erase (Finset.range N)
      (fun k => blockExpS (B k) g ((k + 1) * h)) hj
  have hne := hSne j hj
  field_simp [hprod]
  linear_combination blockExpE (B j) g ((j + 1) * h) * hprod

/-- `R' = ∑ e_j/S_j ≤ R_h = ∑ e_j/A_j` via `S_j ≥ A_j > 0` and `e_j ≥ 0`. -/
theorem R'_le_R (N : ℕ) (B : ℕ → Finset ℕ) (g : ℕ → ℝ) (h : ℕ)
    (η C : ℝ) (hη : 0 < η) (he : Even h)
    (hgB : ∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η)
    (hsumB : ∀ j ∈ Finset.range N, ∑ p ∈ B j, g p ≤ C) :
    (∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) /
        blockExpS (B j) g ((j + 1) * h))
      ≤ (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) := by
  have hej : ∀ j ∈ Finset.range N, Even ((j + 1) * h) :=
    fun j _ => he.mul_left _
  apply Finset.sum_le_sum
  intro j hj
  have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
  have hg1η : ∀ p ∈ B j, g p ≤ 1 - η := fun p hp => (hgB j hj p hp).2
  have hsum : ∑ p ∈ B j, g p ≤ C := hsumB j hj
  have ha_ge := Prelim.SieveCalculus.block_avoidance_ge (B j) g η C
    hη hg0 hg1η hsum
  have hexp : (0 : ℝ) < Real.exp (-C / η) := Real.exp_pos _
  have ha_pos : (0 : ℝ) < blockExpA (B j) g :=
    lt_of_lt_of_le hexp ha_ge
  have hg0' : ∀ p ∈ B j, 0 ≤ g p := hg0
  have hg1' : ∀ p ∈ B j, g p ≤ 1 := fun p hp => by
    have := hg1η p hp
    linarith [hη]
  have hb := blockExp_bounds (B j) g ((j + 1) * h) (hej j hj) hg0' hg1'
  have hSA : blockExpA (B j) g ≤ blockExpS (B j) g ((j + 1) * h) := by
    linarith [hb.1]
  have hS_pos : (0 : ℝ) < blockExpS (B j) g ((j + 1) * h) :=
    lt_of_lt_of_le ha_pos hSA
  have he_nn : (0 : ℝ) ≤ blockExpE (B j) g ((j + 1) * h) := by
    unfold blockExpE
    apply Finset.sum_nonneg
    intro T hT
    have hP := trialProb_nonneg (B j) g hg0'
      (fun p hp => by
        have := hg1η p hp
        linarith [hη]) T (Finset.mem_powerset.mp hT)
    have hE : (0 : ℝ) ≤ blockEval ((j + 1) * h) T := by
      unfold blockEval
      exact Nat.cast_nonneg _
    exact mul_nonneg hP hE
  have hdiv : blockExpE (B j) g ((j + 1) * h) /
        blockExpS (B j) g ((j + 1) * h)
      = blockExpE (B j) g ((j + 1) * h) * (1 / blockExpS (B j) g ((j + 1) * h)) := by
    rw [div_eq_mul_one_div]
  have hdiv2 : blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
      = blockExpE (B j) g ((j + 1) * h) * (1 / blockExpA (B j) g) := by
    rw [div_eq_mul_one_div]
  rw [hdiv, hdiv2]
  have hinv : (1 : ℝ) / blockExpS (B j) g ((j + 1) * h)
      ≤ 1 / blockExpA (B j) g :=
    one_div_le_one_div_of_le ha_pos hSA
  exact mul_le_mul_of_nonneg_left hinv he_nn

/-- Final product error `∏S-∏A ≤ K·e^{-h}·∏A` for large even `h`. -/
theorem exists_prod_error_bound (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ m₀ : ℕ, ∃ K' : ℝ, 0 < K' ∧
      ∀ (h N : ℕ), m₀ ≤ h → Even h →
        ∀ (B : ℕ → Finset ℕ) (g : ℕ → ℝ),
        (∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η) →
        (∀ j ∈ Finset.range N, ∑ p ∈ B j, g p ≤ C) →
        (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
          - (∏ j ∈ Finset.range N, blockExpA (B j) g)
          ≤ K' * Real.exp (-((h : ℕ) : ℝ)) *
            (∏ j ∈ Finset.range N, blockExpA (B j) g) := by
  obtain ⟨m₀R, KR, hKR, hRbound⟩ := exists_R_bound η C hη hC
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * KR)
  refine ⟨max m₀R (max n₁ 1), 2 * KR, mul_pos (by norm_num) hKR, ?_⟩
  intro h N hh0 he B g hgB hsumB
  have hm₀R : m₀R ≤ h :=
    le_trans (le_max_left m₀R (max n₁ 1)) hh0
  have hn₁le : n₁ ≤ h :=
    le_trans (le_trans (le_max_left n₁ 1)
      (le_max_right m₀R (max n₁ 1))) hh0
  -- `le_max_left/right`? Actually `max m₀R (max n₁ 1) ≥ m₀R` via `le_max_left`,
  -- `≥ n₁` via `le_trans (le_max_left n₁ 1) (le_max_right m₀R _)`? Since
  -- `max m₀R (max n₁ 1) ≥ max n₁ 1` via `le_max_right`, and `max n₁ 1 ≥ n₁`
  -- via `le_max_left`. Good! Similarly `≥1` via `le_trans ... (le_max_right _ _)`.
  have hh1 : 1 ≤ h :=
    le_trans (le_trans (le_max_right n₁ 1)
      (le_max_right m₀R (max n₁ 1))) hh0
  have hR := hRbound h N hm₀R hh1 B g hgB hsumB
  -- `R_h ≤ 1/2` from `1+h ≤ e^{h}` + `(h:ℝ) ≥ 2*KR`
  have hRnn : (0 : ℝ) ≤ ∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g := by
    apply Finset.sum_nonneg
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 - η := fun p hp => (hgB j hj p hp).2
    have hsum : ∑ p ∈ B j, g p ≤ C := hsumB j hj
    have he_nn : (0 : ℝ) ≤ blockExpE (B j) g ((j + 1) * h) := by
      unfold blockExpE
      apply Finset.sum_nonneg
      intro T hT
      have hP := trialProb_nonneg (B j) g hg0
        (fun p hp => by
          have := hg1 p hp
          linarith [hη]) T (Finset.mem_powerset.mp hT)
      have hE : (0 : ℝ) ≤ blockEval ((j + 1) * h) T := by
        unfold blockEval
        exact Nat.cast_nonneg _
      exact mul_nonneg hP hE
    have ha_pos : (0 : ℝ) < blockExpA (B j) g := by
      have ha := Prelim.SieveCalculus.block_avoidance_ge (B j) g η C
        hη hg0 hg1 hsum
      have hexp : (0 : ℝ) < Real.exp (-C / η) := Real.exp_pos _
      exact lt_of_lt_of_le hexp ha
    exact div_nonneg he_nn ha_pos.le
  have hRhalf : ∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g ≤ 1 / 2 := by
    have hKRpos : (0 : ℝ) < KR := hKR
    have hn₁R : (2 : ℝ) * KR < ((n₁ : ℕ) : ℝ) := hn₁
    have hhR : ((n₁ : ℕ) : ℝ) ≤ ((h : ℕ) : ℝ) :=
      Nat.cast_le.mpr hn₁le
    have hh2KR : (2 : ℝ) * KR ≤ ((h : ℕ) : ℝ) :=
      le_trans (le_of_lt hn₁R) hhR
    have h1h : ((h : ℕ) : ℝ) + 1 ≤ Real.exp ((h : ℕ) : ℝ) :=
      Real.add_one_le_exp _
    have hexp_ge : (2 : ℝ) * KR ≤ Real.exp ((h : ℕ) : ℝ) :=
      le_trans (by linarith) h1h
    have hexp_pos : (0 : ℝ) < Real.exp ((h : ℕ) : ℝ) := Real.exp_pos _
    have hKR_exp : KR * Real.exp (-((h : ℕ) : ℝ)) ≤ 1 / 2 := by
      have hexp_neg : Real.exp (-((h : ℕ) : ℝ))
          = 1 / Real.exp ((h : ℕ) : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div]
      rw [hexp_neg, mul_one_div, div_le_iff₀ hexp_pos]
      linarith [hexp_ge]
    calc ∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
        ≤ KR * Real.exp (-((h : ℕ) : ℝ)) := hR
      _ ≤ 1 / 2 := hKR_exp
  -- final `∏S-∏A ≤ 2·R_h·∏A ≤ K'·e^{-h}·∏A` via telescoping + `R'` + `1/(1-R)`
  have hg1 : ∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 := by
    intro j hj p hp
    have h1 := (hgB j hj p hp).1
    have h2 := (hgB j hj p hp).2
    exact ⟨h1, by linarith [hη]⟩
  have htele := prod_sub_le_corr N B g h he hg1
  have hcorr := corr_eq_prod_mul N B g h η C hη hC he hgB hsumB
  have hR' := R'_le_R N B g h η C hη he hgB hsumB
  -- `∏S ≥ 0` via `Prob≥0`, `U≥0` (even truncation, case `card=0` vs `≥1`)
  have hSnn : (0 : ℝ) ≤ ∏ j ∈ Finset.range N,
      blockExpS (B j) g ((j + 1) * h) := by
    apply Finset.prod_nonneg
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1' : ∀ p ∈ B j, g p ≤ 1 := fun p hp => by
      have := (hgB j hj p hp).2
      linarith [hη]
    have hej : Even ((j + 1) * h) := he.mul_left _
    unfold blockExpS
    apply Finset.sum_nonneg
    intro T hT
    have hP := trialProb_nonneg (B j) g hg0 hg1'
      T (Finset.mem_powerset.mp hT)
    have hU : (0 : ℝ) ≤ blockUval ((j + 1) * h) T := by
      unfold blockUval
      by_cases h0 : T.card = 0
      · have hz := Prelim.SieveCalculus.blockUpper_zero ((j + 1) * h)
        rw [h0, hz]
        simp
      · have h1 : 1 ≤ T.card := Nat.pos_of_ne_zero h0
        have hle := Prelim.SieveCalculus.blockUpper_nonneg_of_even
          ((j + 1) * h) T.card hej h1
        exact_mod_cast hle
    exact mul_nonneg hP hU
  -- `∏A ≥ 0` via `1-g ≥ 0`
  have hAnn : (0 : ℝ) ≤ ∏ j ∈ Finset.range N,
      blockExpA (B j) g := by
    apply Finset.prod_nonneg
    intro j hj
    unfold blockExpA
    apply Finset.prod_nonneg
    intro p hp
    have := (hgB j hj p hp).2
    linarith [hη]
  -- `E_corr ≤ (∏S)·R_h` via `R'≤R_h` + `∏S≥0`
  have hcorr_le : corrExp N B g h
      ≤ (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
        (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) := by
    rw [hcorr]
    apply mul_le_mul_of_nonneg_left _ hSnn
    exact hR'
  -- `∏S-∏A ≤ (∏S)·R_h` via telescoping + above
  have hprod_le : (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
      - (∏ j ∈ Finset.range N, blockExpA (B j) g)
      ≤ (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
        (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) :=
    le_trans htele hcorr_le
  -- `∏A ≥ 0` already have `hAnn`; `R_h ≥ 0` is `hRnn`; `R_h ≤ 1/2` is `hRhalf`
  have hR_le : (∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
      ≤ KR * Real.exp (-((h : ℕ) : ℝ)) := hR
  have hRhalf' : (∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) ≤ 1 / 2 :=
    hRhalf
  -- `∏A ≥ 0` already have `hAnn`; `∏S ≥ 0` is `hSnn`
  have hA_nn := hAnn
  have hS_nn := hSnn
  -- final `∏S-∏A ≤ ∏A·2R_h ≤ K'·e^{-h}·∏A` via `1/(1-R)` + `R≤1/2`
  have h1Rpos : (0 : ℝ) <
      1 - (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) := by
    linarith [hRhalf]
  have hSmul : (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
      (1 - (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g))
      ≤ (∏ j ∈ Finset.range N, blockExpA (B j) g) := by
    have heq : (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
        (1 - (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g))
        = (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
          - (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
            (∑ j ∈ Finset.range N,
              blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) := by
      ring
    rw [heq]
    linarith [hprod_le]
  have hInv := one_div_one_sub_le _ hRnn hRhalf
  have hS_div : (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
      ≤ (∏ j ∈ Finset.range N, blockExpA (B j) g) /
        (1 - (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) :=
    (le_div_iff₀ h1Rpos).mpr hSmul
  have hPA_le : (∏ j ∈ Finset.range N, blockExpA (B j) g) /
      (1 - (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g))
      ≤ (∏ j ∈ Finset.range N, blockExpA (B j) g) *
        (1 + 2 * (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hInv hAnn
  have hS_le : (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
      ≤ (∏ j ∈ Finset.range N, blockExpA (B j) g) *
        (1 + 2 * (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) :=
    le_trans hS_div hPA_le
  have hPSR_le : (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
      (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
      ≤ ((∏ j ∈ Finset.range N, blockExpA (B j) g) *
        (1 + 2 * (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g))) *
        (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) :=
    mul_le_mul_of_nonneg_right hS_le hRnn
  have h12 : 1 + 2 * (∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) ≤ 2 := by
    linarith [hRhalf]
  have hstep1 : (1 + 2 * (∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) *
      (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
      ≤ 2 * (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) :=
    mul_le_mul_of_nonneg_right h12 hRnn
  have hstep2 : 2 * (∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
      ≤ 2 * (KR * Real.exp (-((h : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left hR_le (by norm_num)
  have hmid : (1 + 2 * (∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) *
      (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
      ≤ 2 * (KR * Real.exp (-((h : ℕ) : ℝ))) :=
    le_trans hstep1 hstep2
  have hPA_mid : (∏ j ∈ Finset.range N, blockExpA (B j) g) *
      ((1 + 2 * (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) *
        (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g))
      ≤ (∏ j ∈ Finset.range N, blockExpA (B j) g) *
        (2 * (KR * Real.exp (-((h : ℕ) : ℝ)))) :=
    mul_le_mul_of_nonneg_left hmid hAnn
  calc (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
        - (∏ j ∈ Finset.range N, blockExpA (B j) g)
      ≤ (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
        (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) :=
        hprod_le
    _ ≤ ((∏ j ∈ Finset.range N, blockExpA (B j) g) *
        (1 + 2 * (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g))) *
        (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) :=
        hPSR_le
    _ = (∏ j ∈ Finset.range N, blockExpA (B j) g) *
        ((1 + 2 * (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) *
          (∑ j ∈ Finset.range N,
            blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) := by
        ring
    _ ≤ (∏ j ∈ Finset.range N, blockExpA (B j) g) *
        (2 * (KR * Real.exp (-((h : ℕ) : ℝ)))) :=
        hPA_mid
    _ = 2 * KR * Real.exp (-((h : ℕ) : ℝ)) *
        (∏ j ∈ Finset.range N, blockExpA (B j) g) := by
        ring

/-- Fixed-`h` tail sum bound (constant, for `h = 2` upper; splits at `m₀`). -/
theorem exists_tailSum_fixed_bound (C : ℝ) (hC : 0 ≤ C) (h : ℕ) (hh : 1 ≤ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
      ∑ j ∈ Finset.range N,
        Prelim.SieveCalculus.tailTerm C ((j + 1) * h) ≤ K := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (Real.exp 1 * C - 2)
  have hden0 : Real.exp 1 * C ≤ (m₀ : ℝ) + 2 := by linarith
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have hq := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hr0 : (0 : ℝ) ≤ (Real.exp 1)⁻¹ := inv_nonneg.mpr hexp_pos.le
  have hr1 : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ he1
  have hrpos : (0 : ℝ) < (Real.exp 1)⁻¹ := inv_pos.mpr hexp_pos
  set r : ℝ := (Real.exp 1)⁻¹ with hrdef
  have hrm0 : (0 : ℝ) < r ^ m₀ := pow_pos hrpos _
  -- small sum over `range m₀`
  set Ksmall : ℝ := ∑ j ∈ Finset.range m₀,
    Prelim.SieveCalculus.tailTerm C ((j + 1) * h) with hKsmall
  have hKsmall_nn : 0 ≤ Ksmall :=
    Finset.sum_nonneg (fun j _ =>
      Prelim.SieveCalculus.tailTerm_nonneg hC _)
  -- geometric constant for large `j`
  have hrh_lt : r ^ h < 1 := by
    calc r ^ h ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le hh
      _ = r := pow_one r
      _ < 1 := hr1
  have hrh_nn : (0 : ℝ) ≤ r ^ h := pow_nonneg hr0 _
  have h1rh : (0 : ℝ) < 1 - r ^ h := by linarith [hrh_lt]
  have htail0_nn : (0 : ℝ) ≤ Prelim.SieveCalculus.tailTerm C m₀ :=
    Prelim.SieveCalculus.tailTerm_nonneg hC _
  have hpos_div : (0 : ℝ) ≤ Prelim.SieveCalculus.tailTerm C m₀ / r ^ m₀ :=
    div_nonneg htail0_nn (pow_nonneg hr0 _)
  set C0 : ℝ := Prelim.SieveCalculus.tailTerm C m₀ / r ^ m₀ with hC0
  -- per-`j` geometric bound for `j ≥ m₀`
  have hterm : ∀ j : ℕ, m₀ ≤ j →
      Prelim.SieveCalculus.tailTerm C ((j + 1) * h)
        ≤ C0 * (r ^ h) ^ (j + 1) := by
    intro j hj
    have hmh : m₀ ≤ (j + 1) * h := by
      calc m₀ ≤ j := hj
        _ ≤ j + 1 := Nat.le_succ _
        _ ≤ (j + 1) * h := Nat.le_mul_of_pos_right _ hh
    have hgeo := Prelim.SieveCalculus.tailTerm_le_geometric hC m₀
      ((j + 1) * h) hden0 hmh
    have hsub_add : m₀ + ((j + 1) * h - m₀) = (j + 1) * h :=
      Nat.add_sub_cancel' hmh
    have hpow_eq : r ^ ((j + 1) * h)
        = r ^ m₀ * r ^ ((j + 1) * h - m₀) := by
      rw [← pow_add, hsub_add]
    have hpow_eq2 : r ^ ((j + 1) * h) = (r ^ h) ^ (j + 1) := by
      rw [← pow_mul, mul_comm]
    have hdiv : r ^ ((j + 1) * h - m₀)
        = r ^ ((j + 1) * h) / r ^ m₀ := by
      rw [eq_div_iff (ne_of_gt hrm0), hpow_eq, mul_comm]
    rw [← hrdef] at hgeo
    calc Prelim.SieveCalculus.tailTerm C ((j + 1) * h)
        ≤ Prelim.SieveCalculus.tailTerm C m₀ * r ^ ((j + 1) * h - m₀) := hgeo
      _ = Prelim.SieveCalculus.tailTerm C m₀
          * (r ^ ((j + 1) * h) / r ^ m₀) := by rw [hdiv]
      _ = (Prelim.SieveCalculus.tailTerm C m₀ / r ^ m₀)
          * r ^ ((j + 1) * h) := by ring
      _ = C0 * (r ^ h) ^ (j + 1) := by rw [hC0, hpow_eq2]
  have hgeom_total : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, C0 * (r ^ h) ^ (j + 1)
        ≤ C0 * ((r ^ h) / (1 - r ^ h)) := by
    intro N
    have hle := Prelim.SieveCalculus.geom_succ_sum_le hrh_nn hrh_lt N
    calc ∑ j ∈ Finset.range N, C0 * (r ^ h) ^ (j + 1)
        = C0 * ∑ j ∈ Finset.range N, (r ^ h) ^ (j + 1) := by
          rw [Finset.mul_sum]
      _ ≤ C0 * ((r ^ h) / (1 - r ^ h)) :=
          mul_le_mul_of_nonneg_left hle hpos_div
  refine ⟨Ksmall + C0 * ((r ^ h) / (1 - r ^ h)) + 1, by positivity, fun N => ?_⟩
  by_cases hN : N ≤ m₀
  · calc ∑ j ∈ Finset.range N,
          Prelim.SieveCalculus.tailTerm C ((j + 1) * h)
        ≤ ∑ j ∈ Finset.range m₀,
          Prelim.SieveCalculus.tailTerm C ((j + 1) * h) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            simp only [Finset.mem_range] at hx ⊢
            omega
          · intro j _ _
            exact Prelim.SieveCalculus.tailTerm_nonneg hC _
      _ = Ksmall := rfl
      _ ≤ Ksmall + C0 * ((r ^ h) / (1 - r ^ h)) + 1 := by
          have : (0 : ℝ) ≤ C0 * ((r ^ h) / (1 - r ^ h)) + 1 := by
            have hnn : (0 : ℝ) ≤ C0 * ((r ^ h) / (1 - r ^ h)) :=
              mul_nonneg hpos_div (div_nonneg hrh_nn h1rh.le)
            linarith
          linarith
  · push Not at hN
    have hleN : m₀ ≤ N := le_of_lt hN
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j => Prelim.SieveCalculus.tailTerm C ((j + 1) * h)) hleN
    -- `∑ range N = ∑ range m₀ + ∑ Ico m₀ N`
    have hIco_sub : Finset.Ico m₀ N ⊆ Finset.range N := by
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hlarge_le : ∑ j ∈ Finset.Ico m₀ N,
        Prelim.SieveCalculus.tailTerm C ((j + 1) * h)
        ≤ C0 * ((r ^ h) / (1 - r ^ h)) := by
      calc ∑ j ∈ Finset.Ico m₀ N,
            Prelim.SieveCalculus.tailTerm C ((j + 1) * h)
          ≤ ∑ j ∈ Finset.Ico m₀ N, C0 * (r ^ h) ^ (j + 1) := by
            apply Finset.sum_le_sum
            intro j hj
            simp only [Finset.mem_Ico] at hj
            exact hterm j hj.1
        _ ≤ ∑ j ∈ Finset.range N, C0 * (r ^ h) ^ (j + 1) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hIco_sub
            intro j _ _
            exact mul_nonneg hpos_div (pow_nonneg hrh_nn _)
        _ ≤ C0 * ((r ^ h) / (1 - r ^ h)) := hgeom_total N
    linarith [hsplit, hlarge_le]

/-- Fixed-`h` uniform `R` bound (constant, for `h = 2` upper). -/
theorem exists_R_bound_fixed (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (B : ℕ → Finset ℕ) (g : ℕ → ℝ),
      (∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η) →
      (∀ j ∈ Finset.range N, ∑ p ∈ B j, g p ≤ C) →
      ∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g ≤ K := by
  obtain ⟨Ktail, hKtail, htailbound⟩ :=
    exists_tailSum_fixed_bound C hC h hh
  refine ⟨Real.exp (C / η) * Ktail, mul_pos (Real.exp_pos _) hKtail, ?_⟩
  intro N B g hgB hsumB
  have hexpC : (0 : ℝ) < Real.exp (C / η) := Real.exp_pos _
  have hterm : ∀ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
      ≤ Real.exp (C / η) * Prelim.SieveCalculus.tailTerm C ((j + 1) * h) := by
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 - η := fun p hp => (hgB j hj p hp).2
    have hsum : ∑ p ∈ B j, g p ≤ C := hsumB j hj
    have he_le := blockExpE_le_tail (B j) g ((j + 1) * h) C hg0 hsum
    have ha_le := inv_avoidance_le (B j) g η C hη hg0 hg1 hsum
    have he_nn : (0 : ℝ) ≤ blockExpE (B j) g ((j + 1) * h) := by
      unfold blockExpE
      apply Finset.sum_nonneg
      intro T hT
      have hP := trialProb_nonneg (B j) g hg0
        (fun p hp => by
          have := hg1 p hp
          linarith [hη]) T (Finset.mem_powerset.mp hT)
      have hE : (0 : ℝ) ≤ blockEval ((j + 1) * h) T := by
        unfold blockEval
        exact Nat.cast_nonneg _
      exact mul_nonneg hP hE
    have ha_nn : (0 : ℝ) ≤ 1 / blockExpA (B j) g := by
      apply one_div_nonneg.mpr
      have ha := Prelim.SieveCalculus.block_avoidance_ge (B j) g η C
        hη hg0 hg1 hsum
      have hexp : (0 : ℝ) < Real.exp (-C / η) := Real.exp_pos _
      exact le_of_lt (lt_of_lt_of_le hexp ha)
    have htail_nn : (0 : ℝ) ≤ Prelim.SieveCalculus.tailTerm C ((j + 1) * h) :=
      Prelim.SieveCalculus.tailTerm_nonneg hC _
    calc blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
        = blockExpE (B j) g ((j + 1) * h) * (1 / blockExpA (B j) g) := by
          rw [div_eq_mul_one_div]
      _ ≤ Prelim.SieveCalculus.tailTerm C ((j + 1) * h)
          * Real.exp (C / η) :=
          mul_le_mul he_le ha_le ha_nn htail_nn
      _ = Real.exp (C / η) * Prelim.SieveCalculus.tailTerm C ((j + 1) * h) := by
          ring
  calc ∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
      ≤ ∑ j ∈ Finset.range N,
        Real.exp (C / η) * Prelim.SieveCalculus.tailTerm C ((j + 1) * h) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hterm j hj
    _ = Real.exp (C / η) * ∑ j ∈ Finset.range N,
        Prelim.SieveCalculus.tailTerm C ((j + 1) * h) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (C / η) * Ktail := by
        apply mul_le_mul_of_nonneg_left _ hexpC.le
        exact htailbound N

/-- Fixed even-`h` product upper bound `∏S ≤ K·∏A`
(via `S ≤ A+e`, `1+R ≤ e^R`, `∏(1+R) ≤ e^{∑R}`). -/
theorem exists_prod_upper_fixed (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C)
    (h : ℕ) (hh : 1 ≤ h) (he : Even h) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (B : ℕ → Finset ℕ) (g : ℕ → ℝ),
      (∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η) →
      (∀ j ∈ Finset.range N, ∑ p ∈ B j, g p ≤ C) →
      (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
        ≤ K * (∏ j ∈ Finset.range N, blockExpA (B j) g) := by
  obtain ⟨KR, hKR, hRbound⟩ := exists_R_bound_fixed η C hη hC h hh
  refine ⟨Real.exp KR, Real.exp_pos _, fun N B g hgB hsumB => ?_⟩
  have hej : ∀ j ∈ Finset.range N, Even ((j + 1) * h) :=
    fun j _ => he.mul_left _
  -- positivity/nonneg facts
  have hApos : ∀ j ∈ Finset.range N, 0 < blockExpA (B j) g := by
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 - η := fun p hp => (hgB j hj p hp).2
    have hsum : ∑ p ∈ B j, g p ≤ C := hsumB j hj
    have ha := Prelim.SieveCalculus.block_avoidance_ge (B j) g η C
      hη hg0 hg1 hsum
    have hexp : (0 : ℝ) < Real.exp (-C / η) := Real.exp_pos _
    exact lt_of_lt_of_le hexp ha
  have hAnn : (0 : ℝ) ≤ ∏ j ∈ Finset.range N, blockExpA (B j) g :=
    Finset.prod_nonneg (fun j hj => (hApos j hj).le)
  have he_nn : ∀ j ∈ Finset.range N,
      (0 : ℝ) ≤ blockExpE (B j) g ((j + 1) * h) := by
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1η : ∀ p ∈ B j, g p ≤ 1 - η := fun p hp => (hgB j hj p hp).2
    unfold blockExpE
    apply Finset.sum_nonneg
    intro T hT
    have hP := trialProb_nonneg (B j) g hg0
      (fun p hp => by
        have := hg1η p hp
        linarith [hη]) T (Finset.mem_powerset.mp hT)
    have hE : (0 : ℝ) ≤ blockEval ((j + 1) * h) T := by
      unfold blockEval
      exact Nat.cast_nonneg _
    exact mul_nonneg hP hE
  have hRnn : ∀ j ∈ Finset.range N, (0 : ℝ) ≤
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g :=
    fun j hj => div_nonneg (he_nn j hj) (hApos j hj).le
  have hR := hRbound N B g hgB hsumB
  -- `S_j ≤ A_j + e_j`
  have hSA_le : ∀ j ∈ Finset.range N,
      blockExpS (B j) g ((j + 1) * h)
        ≤ blockExpA (B j) g + blockExpE (B j) g ((j + 1) * h) := by
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 := fun p hp => by
      have := (hgB j hj p hp).2
      linarith [hη]
    have hb := blockExp_bounds (B j) g ((j + 1) * h) (hej j hj) hg0 hg1
    linarith [hb.2]
  have hSnn : ∀ j ∈ Finset.range N,
      (0 : ℝ) ≤ blockExpS (B j) g ((j + 1) * h) := by
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 := fun p hp => by
      have := (hgB j hj p hp).2
      linarith [hη]
    have hej' := hej j hj
    unfold blockExpS
    apply Finset.sum_nonneg
    intro T hT
    have hP := trialProb_nonneg (B j) g hg0 hg1 T (Finset.mem_powerset.mp hT)
    have hU : (0 : ℝ) ≤ blockUval ((j + 1) * h) T := by
      unfold blockUval
      by_cases h0 : T.card = 0
      · have hz := Prelim.SieveCalculus.blockUpper_zero ((j + 1) * h)
        rw [h0, hz]
        simp
      · have h1 : 1 ≤ T.card := Nat.pos_of_ne_zero h0
        have hle := Prelim.SieveCalculus.blockUpper_nonneg_of_even
          ((j + 1) * h) T.card hej' h1
        exact_mod_cast hle
    exact mul_nonneg hP hU
  -- `A+e = A*(1+R)`
  have hAe_eq : ∀ j ∈ Finset.range N,
      blockExpA (B j) g + blockExpE (B j) g ((j + 1) * h)
        = blockExpA (B j) g *
          (1 + blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) := by
    intro j hj
    have hne : blockExpA (B j) g ≠ 0 := ne_of_gt (hApos j hj)
    field_simp
  have h1R_le : ∀ j ∈ Finset.range N,
      1 + blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g
        ≤ Real.exp (blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) := by
    intro j hj
    have hq := Real.add_one_le_exp
      (blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
    linarith
  have hprod_S_le : (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
      ≤ ∏ j ∈ Finset.range N,
        (blockExpA (B j) g + blockExpE (B j) g ((j + 1) * h)) := by
    apply Finset.prod_le_prod₀
    · intro j hj
      exact hSnn j hj
    · intro j hj
      exact hSA_le j hj
  have hprod_Ae : ∏ j ∈ Finset.range N,
      (blockExpA (B j) g + blockExpE (B j) g ((j + 1) * h))
      = (∏ j ∈ Finset.range N, blockExpA (B j) g) *
        (∏ j ∈ Finset.range N,
          (1 + blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) := by
    have : ∀ j ∈ Finset.range N,
        blockExpA (B j) g + blockExpE (B j) g ((j + 1) * h)
          = blockExpA (B j) g *
            (1 + blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) :=
      hAe_eq
    rw [Finset.prod_congr rfl this]
    rw [Finset.prod_mul_distrib]
  have hprod_1R_le : ∏ j ∈ Finset.range N,
      (1 + blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
      ≤ Real.exp (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) := by
    have hle : ∏ j ∈ Finset.range N,
        (1 + blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
        ≤ ∏ j ∈ Finset.range N,
          Real.exp (blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) := by
      apply Finset.prod_le_prod₀
      · intro j hj
        linarith [hRnn j hj]
      · intro j hj
        exact h1R_le j hj
    rw [← Real.exp_sum] at hle
    exact hle
  have hexp_le : Real.exp (∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
      ≤ Real.exp KR :=
    Real.exp_le_exp.mpr hR
  calc (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
      ≤ ∏ j ∈ Finset.range N,
        (blockExpA (B j) g + blockExpE (B j) g ((j + 1) * h)) := hprod_S_le
    _ = (∏ j ∈ Finset.range N, blockExpA (B j) g) *
        (∏ j ∈ Finset.range N,
          (1 + blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)) :=
        hprod_Ae
    _ ≤ (∏ j ∈ Finset.range N, blockExpA (B j) g) * Real.exp KR := by
        apply mul_le_mul_of_nonneg_left _ hAnn
        exact le_trans hprod_1R_le hexp_le
    _ = Real.exp KR * (∏ j ∈ Finset.range N, blockExpA (B j) g) := by
        ring

/-- Correction error `corrExp ≤ K·e^{-h}·∏A` for large even `h`
(via `corr=∏S·R'`, `R'≤R≤KR·e^{-h}`, `∏S-∏A≤K'·e^{-h}·∏A`). -/
theorem exists_corr_error_bound (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ m₀ : ℕ, ∃ Kcorr : ℝ, 0 < Kcorr ∧
      ∀ (h N : ℕ), m₀ ≤ h → Even h →
        ∀ (B : ℕ → Finset ℕ) (g : ℕ → ℝ),
        (∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η) →
        (∀ j ∈ Finset.range N, ∑ p ∈ B j, g p ≤ C) →
        corrExp N B g h
          ≤ Kcorr * Real.exp (-((h : ℕ) : ℝ)) *
            (∏ j ∈ Finset.range N, blockExpA (B j) g) := by
  obtain ⟨m₀R, KR, hKR, hRbound⟩ := exists_R_bound η C hη hC
  obtain ⟨m₀P, K', hK', hPbound⟩ := exists_prod_error_bound η C hη hC
  refine ⟨max m₀R (max m₀P 1), KR * (1 + K'), mul_pos hKR (by linarith), ?_⟩
  intro h N hh0 he B g hgB hsumB
  have hmR : m₀R ≤ h :=
    le_trans (le_max_left m₀R (max m₀P 1)) hh0
  have hmP : m₀P ≤ h :=
    le_trans (le_trans (le_max_left m₀P 1)
      (le_max_right m₀R (max m₀P 1))) hh0
  have hh1 : 1 ≤ h :=
    le_trans (le_trans (le_max_right m₀P 1)
      (le_max_right m₀R (max m₀P 1))) hh0
  have hR := hRbound h N hmR hh1 B g hgB hsumB
  have hP := hPbound h N hmP he B g hgB hsumB
  have hcorr := corr_eq_prod_mul N B g h η C hη hC he hgB hsumB
  have hR' := R'_le_R N B g h η C hη he hgB hsumB
  have hej : ∀ j ∈ Finset.range N, Even ((j + 1) * h) :=
    fun j _ => he.mul_left _
  -- nonneg facts
  have hSnn_prod : (0 : ℝ) ≤ ∏ j ∈ Finset.range N,
      blockExpS (B j) g ((j + 1) * h) := by
    apply Finset.prod_nonneg
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 := fun p hp => by
      have := (hgB j hj p hp).2
      linarith [hη]
    have hej' := hej j hj
    unfold blockExpS
    apply Finset.sum_nonneg
    intro T hT
    have hPp := trialProb_nonneg (B j) g hg0 hg1 T (Finset.mem_powerset.mp hT)
    have hU : (0 : ℝ) ≤ blockUval ((j + 1) * h) T := by
      unfold blockUval
      by_cases h0 : T.card = 0
      · have hz := Prelim.SieveCalculus.blockUpper_zero ((j + 1) * h)
        rw [h0, hz]
        simp
      · have h1 : 1 ≤ T.card := Nat.pos_of_ne_zero h0
        have hle := Prelim.SieveCalculus.blockUpper_nonneg_of_even
          ((j + 1) * h) T.card hej' h1
        exact_mod_cast hle
    exact mul_nonneg hPp hU
  have hAnn : (0 : ℝ) ≤ ∏ j ∈ Finset.range N,
      blockExpA (B j) g := by
    apply Finset.prod_nonneg
    intro j hj
    unfold blockExpA
    apply Finset.prod_nonneg
    intro p hp
    have := (hgB j hj p hp).2
    linarith [hη]
  have hexp_nn : (0 : ℝ) ≤ Real.exp (-((h : ℕ) : ℝ)) :=
    (Real.exp_pos _).le
  have hexp_le_one : Real.exp (-((h : ℕ) : ℝ)) ≤ 1 := by
    have hle : -((h : ℕ) : ℝ) ≤ 0 := by
      have : (0 : ℝ) ≤ ((h : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    calc Real.exp (-((h : ℕ) : ℝ)) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr hle
      _ = 1 := Real.exp_zero
  -- `corr = ∏S·R' ≤ ∏S·R`
  have hcorr_le : corrExp N B g h
      ≤ (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
        (∑ j ∈ Finset.range N,
          blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g) := by
    rw [hcorr]
    apply mul_le_mul_of_nonneg_left _ hSnn_prod
    exact hR'
  -- `(∏S)·R ≤ (∏A + K'e^{-h}∏A)·(KR·e^{-h})`
  have hRnn : (0 : ℝ) ≤ ∑ j ∈ Finset.range N,
      blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g := by
    apply Finset.sum_nonneg
    intro j hj
    have hg0 : ∀ p ∈ B j, 0 ≤ g p := fun p hp => (hgB j hj p hp).1
    have hg1 : ∀ p ∈ B j, g p ≤ 1 - η := fun p hp => (hgB j hj p hp).2
    have hsum : ∑ p ∈ B j, g p ≤ C := hsumB j hj
    have he_nn : (0 : ℝ) ≤ blockExpE (B j) g ((j + 1) * h) := by
      unfold blockExpE
      apply Finset.sum_nonneg
      intro T hT
      have hPp := trialProb_nonneg (B j) g hg0
        (fun p hp => by
          have := hg1 p hp
          linarith [hη]) T (Finset.mem_powerset.mp hT)
      have hE : (0 : ℝ) ≤ blockEval ((j + 1) * h) T := by
        unfold blockEval
        exact Nat.cast_nonneg _
      exact mul_nonneg hPp hE
    have ha_pos : (0 : ℝ) < blockExpA (B j) g := by
      have ha := Prelim.SieveCalculus.block_avoidance_ge (B j) g η C
        hη hg0 hg1 hsum
      have hexp : (0 : ℝ) < Real.exp (-C / η) := Real.exp_pos _
      exact lt_of_lt_of_le hexp ha
    exact div_nonneg he_nn ha_pos.le
  have hK'nn : (0 : ℝ) ≤ K' * Real.exp (-((h : ℕ) : ℝ)) *
      (∏ j ∈ Finset.range N, blockExpA (B j) g) :=
    mul_nonneg (mul_nonneg hK'.le hexp_nn) hAnn
  have hstep : (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h)) *
      (∑ j ∈ Finset.range N,
        blockExpE (B j) g ((j + 1) * h) / blockExpA (B j) g)
      ≤ ((∏ j ∈ Finset.range N, blockExpA (B j) g)
        + K' * Real.exp (-((h : ℕ) : ℝ)) *
          (∏ j ∈ Finset.range N, blockExpA (B j) g))
        * (KR * Real.exp (-((h : ℕ) : ℝ))) := by
    have hS_eq : (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
        = (∏ j ∈ Finset.range N, blockExpA (B j) g)
          + ((∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
            - (∏ j ∈ Finset.range N, blockExpA (B j) g)) := by
      ring
    rw [hS_eq]
    apply mul_le_mul
    · -- `∏A + (∏S-∏A) ≤ ∏A + K'e^{-h}∏A`
      have := hP
      linarith
    · exact hR
    · exact hRnn
    · apply add_nonneg hAnn hK'nn
  have hexp2 : Real.exp (-((h : ℕ) : ℝ)) * Real.exp (-((h : ℕ) : ℝ))
      ≤ Real.exp (-((h : ℕ) : ℝ)) := by
    have hmul : Real.exp (-((h : ℕ) : ℝ)) * Real.exp (-((h : ℕ) : ℝ))
        = (Real.exp (-((h : ℕ) : ℝ))) ^ 2 := by ring
    rw [hmul]
    calc (Real.exp (-((h : ℕ) : ℝ))) ^ 2
        ≤ (Real.exp (-((h : ℕ) : ℝ))) ^ 1 := by
          apply pow_le_pow_of_le_one hexp_nn hexp_le_one (by norm_num)
      _ = Real.exp (-((h : ℕ) : ℝ)) := pow_one _
  calc corrExp N B g h
      ≤ ((∏ j ∈ Finset.range N, blockExpA (B j) g)
        + K' * Real.exp (-((h : ℕ) : ℝ)) *
          (∏ j ∈ Finset.range N, blockExpA (B j) g))
        * (KR * Real.exp (-((h : ℕ) : ℝ))) :=
        le_trans hcorr_le hstep
    _ = KR * Real.exp (-((h : ℕ) : ℝ)) *
          (∏ j ∈ Finset.range N, blockExpA (B j) g)
        + (KR * K') * (Real.exp (-((h : ℕ) : ℝ)) *
          Real.exp (-((h : ℕ) : ℝ))) *
          (∏ j ∈ Finset.range N, blockExpA (B j) g) := by
        ring
    _ ≤ KR * Real.exp (-((h : ℕ) : ℝ)) *
          (∏ j ∈ Finset.range N, blockExpA (B j) g)
        + (KR * K') * Real.exp (-((h : ℕ) : ℝ)) *
          (∏ j ∈ Finset.range N, blockExpA (B j) g) := by
        have hmul_le : (KR * K') * (Real.exp (-((h : ℕ) : ℝ)) *
            Real.exp (-((h : ℕ) : ℝ)))
            ≤ (KR * K') * Real.exp (-((h : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hKR.le hK'.le)
        have := mul_le_mul_of_nonneg_right hmul_le hAnn
        linarith [this]
    _ = KR * (1 + K') * Real.exp (-((h : ℕ) : ℝ)) *
        (∏ j ∈ Finset.range N, blockExpA (B j) g) := by
        ring

end PrelimLemmas
end Erdos821

end
end
