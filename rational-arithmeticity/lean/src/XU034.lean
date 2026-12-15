module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU008
public import XU010
public import XU012
public import XU032
public import XU033
public import XUCommon
public import XUPNT

@[expose] public section

-- Source module Erdos821.Prelim.SieveCountingLower
section
/-!
# Sieve counting, lower part (`lem:sieve`, `V` polynomial)

Correction supports `corr_{j₀}` (one block exact `e+1`, others `≤e`) give
`C_{j₀} = E_{j₀}∏_{k≠j₀}U_k = -∑_{corr_{j₀}}(-1)^{|d|}` (using even `h_j`
so `(-1)^{h_j+1} = -1`), hence
`V = U - ∑ C = ∑_U + ∑_{corr}` with `|coeff| = 1`, level `≤ z^{4h+2}`
(`corr_level_le`), and `sifted ≥ ∑ weight·Vval ≥ X·E[V] - remainderSum`.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821
namespace PrelimLemmas

/-- Correction support for fixed `j₀`: exact `e+1` in `j₀`, `≤e` elsewhere. -/
def CorrSupport (P : Finset ℕ) (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (j₀ : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun d =>
    (d ∩ B j₀).card = e j₀ + 1 ∧ ∀ j ∈ J, j ≠ j₀ → (d ∩ B j).card ≤ e j)

theorem mem_CorrSupport (P : Finset ℕ) (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (j₀ : ℕ) (d : Finset ℕ) :
    d ∈ CorrSupport P J B e j₀ ↔ d ⊆ P ∧ (d ∩ B j₀).card = e j₀ + 1 ∧
      ∀ j ∈ J, j ≠ j₀ → (d ∩ B j).card ≤ e j := by
  simp only [CorrSupport, Finset.mem_filter, Finset.mem_powerset]

/-- `V` support: upper plus all corrections. -/
def SupportV (P : Finset ℕ) (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) : Finset (Finset ℕ) :=
  Prelim.BlockSieve.SieveSupport P J B e ∪ J.biUnion (fun j₀ => CorrSupport P J B e j₀)

/-- Integer correction identity (pointwise `E·∏U = -∑_{corr}(-1)`). -/
theorem corr_integer_eq (P : Finset ℕ) (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (bad : Finset ℕ) (j₀ : ℕ)
    (hbad : bad ⊆ P) (hcov : bad ⊆ J.biUnion B)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
    (hj₀ : j₀ ∈ J) (he₀ : Even (e j₀)) :
    ((bad ∩ B j₀).card.choose (e j₀ + 1) : ℤ)
      * ∏ j ∈ J.erase j₀,
        Prelim.SieveCalculus.blockUpper (e j) ((bad ∩ B j).card)
    = -∑ d ∈ (CorrSupport P J B e j₀).filter (· ⊆ bad),
        (-1 : ℤ) ^ d.card := by
  have hbad'_P : bad \ B j₀ ⊆ P :=
    Finset.Subset.trans Finset.sdiff_subset hbad
  have hcov' : bad \ B j₀ ⊆ (J.erase j₀).biUnion B := by
    intro p hp
    have hpmem : p ∈ bad := (Finset.mem_sdiff.mp hp).1
    have hpnot : p ∉ B j₀ := (Finset.mem_sdiff.mp hp).2
    have hcovp := hcov hpmem
    rw [Finset.mem_biUnion] at hcovp ⊢
    obtain ⟨j, hjJ, hjB⟩ := hcovp
    by_cases heq : j = j₀
    · subst heq
      exact absurd hjB hpnot
    · exact ⟨j, Finset.mem_erase.mpr ⟨heq, hjJ⟩, hjB⟩
  have hdisj' : ∀ j₁ ∈ J.erase j₀, ∀ j₂ ∈ J.erase j₀, j₁ ≠ j₂ →
      Disjoint (B j₁) (B j₂) :=
    fun j₁ h1 j₂ h2 hne => hdisj j₁ (Finset.mem_of_mem_erase h1)
      j₂ (Finset.mem_of_mem_erase h2) hne
  have hinter_eq : ∀ j ∈ J.erase j₀,
      ((bad \ B j₀) ∩ B j) = (bad ∩ B j) := by
    intro j hj
    have hjJ := Finset.mem_of_mem_erase hj
    have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hD : Disjoint (B j₀) (B j) :=
      hdisj j₀ hj₀ j hjJ (fun heq => hjne heq.symm)
    ext p
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hpb, _⟩, hpj⟩
      exact ⟨hpb, hpj⟩
    · rintro ⟨hpb, hpj⟩
      refine ⟨⟨hpb, ?_⟩, hpj⟩
      intro hpa
      exact Prelim.BlockSieve.disjoint_mem_false hD hpa hpj
  have hprod_eq : ∏ j ∈ J.erase j₀,
      Prelim.SieveCalculus.blockUpper (e j) ((bad ∩ B j).card)
      = ∑ v ∈ (Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
        (· ⊆ bad \ B j₀), (-1 : ℤ) ^ v.card := by
    have hsupp := Prelim.BlockSieve.sieveSupport_sum_eq P (J.erase j₀) B e
      (bad \ B j₀) hbad'_P hcov' hdisj'
    have hcong : ∏ j ∈ J.erase j₀,
        Prelim.SieveCalculus.blockUpper (e j) ((bad ∩ B j).card)
        = ∏ j ∈ J.erase j₀,
          Prelim.SieveCalculus.blockUpper (e j) (((bad \ B j₀) ∩ B j).card) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hinter_eq j hj]
    rw [hcong]
    exact hsupp.symm
  have hE_eq : ((bad ∩ B j₀).card.choose (e j₀ + 1) : ℤ)
      = ∑ _u ∈ ((bad ∩ B j₀).powersetCard (e j₀ + 1)), (1 : ℤ) := by
    have hcard : ((bad ∩ B j₀).powersetCard (e j₀ + 1)).card
        = (bad ∩ B j₀).card.choose (e j₀ + 1) :=
      Finset.card_powersetCard _ _
    calc ((bad ∩ B j₀).card.choose (e j₀ + 1) : ℤ)
        = (((((bad ∩ B j₀).powersetCard (e j₀ + 1)).card : ℕ)) : ℤ) := by
          rw [hcard]
      _ = ∑ _u ∈ ((bad ∩ B j₀).powersetCard (e j₀ + 1)), (1 : ℤ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro u _
          simp
  have hdouble : (∑ _u ∈ (bad ∩ B j₀).powersetCard (e j₀ + 1), (1 : ℤ))
      * (∑ v ∈ (Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
        (· ⊆ bad \ B j₀), (-1 : ℤ) ^ v.card)
      = ∑ u ∈ (bad ∩ B j₀).powersetCard (e j₀ + 1),
        ∑ v ∈ (Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
          (· ⊆ bad \ B j₀), (-1 : ℤ) ^ v.card := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hdecomp : ((CorrSupport P J B e j₀).filter (· ⊆ bad))
      = ((((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
        ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
          (· ⊆ bad \ B j₀))).image
        (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)) := by
    ext d
    simp only [Finset.mem_image]
    constructor
    · intro hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hdsupp, hdsub⟩ := hd
      rw [mem_CorrSupport] at hdsupp
      obtain ⟨hdP, hdEq, hdCon⟩ := hdsupp
      have huT : d ∩ B j₀ ∈ (bad ∩ B j₀).powersetCard (e j₀ + 1) := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.inter_subset_inter hdsub (fun p hp => hp), ?_⟩
        rw [hdEq]
      have hvP : d \ B j₀ ∈ Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e := by
        rw [Prelim.BlockSieve.mem_sieveSupport]
        refine ⟨Finset.Subset.trans Finset.sdiff_subset hdP, fun j hj => ?_⟩
        have hjJ := Finset.mem_of_mem_erase hj
        have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hD : Disjoint (B j₀) (B j) :=
          hdisj j₀ hj₀ j hjJ (fun heq => hjne heq.symm)
        have hinter : (d \ B j₀) ∩ B j = d ∩ B j := by
          ext p
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hpd, _⟩, hpj⟩
            exact ⟨hpd, hpj⟩
          · rintro ⟨hpd, hpj⟩
            refine ⟨⟨hpd, ?_⟩, hpj⟩
            intro hpa
            exact Prelim.BlockSieve.disjoint_mem_false hD hpa hpj
        rw [hinter]
        exact hdCon j hjJ hjne
      have hvsub : d \ B j₀ ⊆ bad \ B j₀ := by
        intro p hp
        rw [Finset.mem_sdiff] at hp ⊢
        exact ⟨hdsub hp.1, hp.2⟩
      have hunion : d ∩ B j₀ ∪ d \ B j₀ = d := by
        ext p
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      exact ⟨(d ∩ B j₀, d \ B j₀),
        Finset.mem_product.mpr ⟨huT,
          Finset.mem_filter.mpr ⟨hvP, hvsub⟩⟩,
        hunion⟩
    · intro hd
      obtain ⟨uv, huv, heq⟩ := hd
      rw [Finset.mem_product] at huv
      obtain ⟨huU, huV⟩ := huv
      subst d
      rw [Finset.mem_filter] at huV
      obtain ⟨huVsup, huVsub⟩ := huV
      rw [Prelim.BlockSieve.mem_sieveSupport] at huVsup
      obtain ⟨huVP, huVcon⟩ := huVsup
      have huB : uv.1 ⊆ B j₀ :=
        Finset.Subset.trans (Finset.mem_powersetCard.mp huU).1
          Finset.inter_subset_right
      have hvD : Disjoint uv.2 (B j₀) := by
        rw [Finset.disjoint_left]
        intro p hpv hpa
        have hsub : uv.2 ⊆ bad \ B j₀ := huVsub
        exact (Finset.mem_sdiff.mp (hsub hpv)).2 hpa
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_CorrSupport]
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_union] at hp
          cases hp with
          | inl hpu =>
            have h1 : uv.1 ⊆ bad ∩ B j₀ :=
              Finset.mem_powersetCard.mp huU |>.1
            exact Finset.Subset.trans Finset.inter_subset_left hbad (h1 hpu)
          | inr hpv => exact huVP hpv
        · have hinter_a : (uv.1 ∪ uv.2) ∩ B j₀ = uv.1 := by
            ext p
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hp | hp, hpa⟩
              · exact hp
              · exact False.elim
                  (Prelim.BlockSieve.disjoint_mem_false hvD hp hpa)
            · intro hp
              exact ⟨Or.inl hp, huB hp⟩
          have hcard_u : uv.1.card = e j₀ + 1 :=
            (Finset.mem_powersetCard.mp huU).2
          rw [hinter_a, hcard_u]
        · intro j hj hjne
          have hD' : Disjoint (B j₀) (B j) :=
            hdisj j₀ hj₀ j hj (fun heq => hjne heq.symm)
          have hinter_j : (uv.1 ∪ uv.2) ∩ B j = uv.2 ∩ B j := by
            ext p
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hp | hp, hpj⟩
              · exact False.elim
                  (Prelim.BlockSieve.disjoint_mem_false hD' (huB hp) hpj)
              · exact ⟨hp, hpj⟩
            · rintro ⟨hpv, hpj⟩
              exact ⟨Or.inr hpv, hpj⟩
          rw [hinter_j]
          by_cases heq : j = j₀
          · subst heq
            exact absurd rfl hjne
          · have hj' : j ∈ J.erase j₀ := Finset.mem_erase.mpr ⟨heq, hj⟩
            exact huVcon j hj'
      · intro p hp
        rw [Finset.mem_union] at hp
        cases hp with
        | inl hpu =>
          have h1 : uv.1 ⊆ bad ∩ B j₀ :=
            Finset.mem_powersetCard.mp huU |>.1
          exact Finset.inter_subset_left (h1 hpu)
        | inr hpv =>
          exact Finset.sdiff_subset (huVsub hpv)
  have hinj : Set.InjOn (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)
      ↑(((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
        ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
          (· ⊆ bad \ B j₀))) := by
    intro uv huv uv' huv' heq
    have heq' : uv.1 ∪ uv.2 = uv'.1 ∪ uv'.2 := heq
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv)
    obtain ⟨hu1', hu2'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv')
    have huB : uv.1 ⊆ B j₀ :=
      Finset.Subset.trans (Finset.mem_powersetCard.mp hu1).1
        Finset.inter_subset_right
    have huB' : uv'.1 ⊆ B j₀ :=
      Finset.Subset.trans (Finset.mem_powersetCard.mp hu1').1
        Finset.inter_subset_right
    have hvD : Disjoint uv.2 (B j₀) := by
      have hsub : uv.2 ⊆ bad \ B j₀ :=
        (Finset.mem_filter.mp hu2).2
      exact Finset.disjoint_left.mpr (fun p hp =>
        (Finset.mem_sdiff.mp (hsub hp)).2)
    have hvD' : Disjoint uv'.2 (B j₀) := by
      have hsub : uv'.2 ⊆ bad \ B j₀ :=
        (Finset.mem_filter.mp hu2').2
      exact Finset.disjoint_left.mpr (fun p hp =>
        (Finset.mem_sdiff.mp (hsub hp)).2)
    have rec1 : uv.1 = (uv.1 ∪ uv.2) ∩ B j₀ := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hp
        exact ⟨Or.inl hp, huB hp⟩
      · rintro ⟨hp | hp, hpa⟩
        · exact hp
        · exact False.elim (Prelim.BlockSieve.disjoint_mem_false hvD hp hpa)
    have rec1' : uv'.1 = (uv'.1 ∪ uv'.2) ∩ B j₀ := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hp
        exact ⟨Or.inl hp, huB' hp⟩
      · rintro ⟨hp | hp, hpa⟩
        · exact hp
        · exact False.elim (Prelim.BlockSieve.disjoint_mem_false hvD' hp hpa)
    have rec2 : uv.2 = (uv.1 ∪ uv.2) \ B j₀ := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hp
        exact ⟨Or.inr hp, fun h => Prelim.BlockSieve.disjoint_mem_false hvD hp h⟩
      · rintro ⟨hp | hp, hnb⟩
        · exact absurd (huB hp) hnb
        · exact hp
    have rec2' : uv'.2 = (uv'.1 ∪ uv'.2) \ B j₀ := by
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
  have hodd : Odd (e j₀ + 1) := he₀.add_one
  have hneg1 : (-1 : ℤ) ^ (e j₀ + 1) = -1 := hodd.neg_one_pow
  have hsign : ∀ uv ∈ ((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
      ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
        (· ⊆ bad \ B j₀)),
      (-1 : ℤ) ^ uv.2.card = -(-1 : ℤ) ^ ((uv.1 ∪ uv.2).card) := by
    intro uv huv
    obtain ⟨huU, _⟩ := Finset.mem_product.mp huv
    have huB : uv.1 ⊆ B j₀ :=
      Finset.Subset.trans (Finset.mem_powersetCard.mp huU).1
        Finset.inter_subset_right
    have hvD : Disjoint uv.1 uv.2 := by
      have hsub : uv.2 ⊆ bad \ B j₀ :=
        (Finset.mem_filter.mp (Finset.mem_product.mp huv).2).2
      rw [Finset.disjoint_left]
      intro p hpu hpv
      exact (Finset.mem_sdiff.mp (hsub hpv)).2 (huB hpu)
    have hcardU : uv.1.card = e j₀ + 1 := (Finset.mem_powersetCard.mp huU).2
    have hcard_union : (uv.1 ∪ uv.2).card = uv.1.card + uv.2.card :=
      Finset.card_union_of_disjoint hvD
    have hpow : (-1 : ℤ) ^ ((uv.1 ∪ uv.2).card)
        = (-1 : ℤ) ^ (e j₀ + 1) * (-1 : ℤ) ^ uv.2.card := by
      rw [hcard_union, hcardU, pow_add]
    rw [hpow, hneg1]
    ring
  have himg : ∑ d ∈ ((((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
      ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
        (· ⊆ bad \ B j₀))).image
      (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)),
      (-1 : ℤ) ^ d.card
      = ∑ uv ∈ ((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
        ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
          (· ⊆ bad \ B j₀)),
        (-1 : ℤ) ^ ((uv.1 ∪ uv.2).card) :=
    Finset.sum_image hinj
  have hprod_sum : (∑ _u ∈ (bad ∩ B j₀).powersetCard (e j₀ + 1), (1 : ℤ))
      * (∑ v ∈ (Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
        (· ⊆ bad \ B j₀), (-1 : ℤ) ^ v.card)
      = ∑ uv ∈ ((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
        ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
          (· ⊆ bad \ B j₀)), (-1 : ℤ) ^ uv.2.card := by
    have hmul : (∑ _u ∈ (bad ∩ B j₀).powersetCard (e j₀ + 1), (1 : ℤ))
        * (∑ v ∈ (Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
          (· ⊆ bad \ B j₀), (-1 : ℤ) ^ v.card)
        = ∑ u ∈ (bad ∩ B j₀).powersetCard (e j₀ + 1),
          ∑ v ∈ (Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
            (· ⊆ bad \ B j₀), (1 : ℤ) * (-1 : ℤ) ^ v.card := by
      rw [Finset.sum_mul_sum]
    have hprod : ∑ uv ∈ ((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
        ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
          (· ⊆ bad \ B j₀)), (-1 : ℤ) ^ uv.2.card
        = ∑ u ∈ (bad ∩ B j₀).powersetCard (e j₀ + 1),
          ∑ v ∈ (Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
            (· ⊆ bad \ B j₀), (-1 : ℤ) ^ v.card :=
      Finset.sum_product _ _ _
    rw [hmul]
    rw [hprod]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  calc ((bad ∩ B j₀).card.choose (e j₀ + 1) : ℤ)
        * ∏ j ∈ J.erase j₀,
          Prelim.SieveCalculus.blockUpper (e j) ((bad ∩ B j).card)
      = (∑ _u ∈ (bad ∩ B j₀).powersetCard (e j₀ + 1), (1 : ℤ))
        * (∑ v ∈ (Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
          (· ⊆ bad \ B j₀), (-1 : ℤ) ^ v.card) := by
          rw [hE_eq, hprod_eq]
      _ = ∑ uv ∈ ((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
          ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
            (· ⊆ bad \ B j₀)), (-1 : ℤ) ^ uv.2.card := hprod_sum
      _ = ∑ uv ∈ ((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
          ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
            (· ⊆ bad \ B j₀)), -(-1 : ℤ) ^ ((uv.1 ∪ uv.2).card) := by
          apply Finset.sum_congr rfl
          intro uv huv
          exact hsign uv huv
      _ = -∑ uv ∈ ((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
          ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
            (· ⊆ bad \ B j₀)), (-1 : ℤ) ^ ((uv.1 ∪ uv.2).card) := by
          rw [Finset.sum_neg_distrib]
      _ = -∑ d ∈ ((((bad ∩ B j₀).powersetCard (e j₀ + 1)) ×ˢ
          ((Prelim.BlockSieve.SieveSupport P (J.erase j₀) B e).filter
            (· ⊆ bad \ B j₀))).image
          (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)),
          (-1 : ℤ) ^ d.card := by
          rw [himg]
      _ = -∑ d ∈ (CorrSupport P J B e j₀).filter (· ⊆ bad),
          (-1 : ℤ) ^ d.card := by
          rw [hdecomp]

/-- Real correction identity (cast of `corr_integer_eq`). -/
theorem corr_real_eq (P : Finset ℕ) (J : Finset ℕ)
    (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (bad : Finset ℕ) (j₀ : ℕ)
    (hbad : bad ⊆ P) (hcov : bad ⊆ J.biUnion B)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
    (hj₀ : j₀ ∈ J) (he₀ : Even (e j₀)) :
    Prelim.BlockSieve.blkE J B e bad j₀
      * ∏ k ∈ J.erase j₀, Prelim.BlockSieve.blkU J B e bad k
    = -∑ d ∈ (CorrSupport P J B e j₀).filter (· ⊆ bad),
        (-1 : ℝ) ^ d.card := by
  have hint := corr_integer_eq P J B e bad j₀ hbad hcov hdisj hj₀ he₀
  have hLHS : Prelim.BlockSieve.blkE J B e bad j₀
      * ∏ k ∈ J.erase j₀, Prelim.BlockSieve.blkU J B e bad k
      = ((((bad ∩ B j₀).card.choose (e j₀ + 1) : ℤ)
        * ∏ j ∈ J.erase j₀,
          Prelim.SieveCalculus.blockUpper (e j) ((bad ∩ B j).card) : ℤ) : ℝ) := by
    unfold Prelim.BlockSieve.blkE Prelim.BlockSieve.blkU
    push_cast
    ring
  have hRHS : (-∑ d ∈ (CorrSupport P J B e j₀).filter (· ⊆ bad),
        (-1 : ℝ) ^ d.card)
      = (((-∑ d ∈ (CorrSupport P J B e j₀).filter (· ⊆ bad),
        (-1 : ℤ) ^ d.card : ℤ)) : ℝ) := by
    push_cast
    ring
  rw [hLHS, hRHS, hint]

/-- Upper support disjoint from each correction (card `≤e` vs `=e+1`). -/
theorem disjoint_support_corr (P : Finset ℕ) (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (j₀ : ℕ) (hj₀ : j₀ ∈ J) :
    Disjoint (Prelim.BlockSieve.SieveSupport P J B e)
      (CorrSupport P J B e j₀) := by
  rw [Finset.disjoint_left]
  intro d hdU hdC
  have hU := (Prelim.BlockSieve.mem_sieveSupport P J B e d).mp hdU
  have hC := (mem_CorrSupport P J B e j₀ d).mp hdC
  have hle := hU.2 j₀ hj₀
  have heq := hC.2.1
  omega

/-- Two corrections are disjoint (`=e+1` in different blocks). -/
theorem disjoint_corr_corr (P : Finset ℕ) (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (j₁ j₂ : ℕ) (hj₁ : j₁ ∈ J) (hj₂ : j₂ ∈ J) (hne : j₁ ≠ j₂) :
    Disjoint (CorrSupport P J B e j₁) (CorrSupport P J B e j₂) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  have h1 := (mem_CorrSupport P J B e j₁ d).mp hd1
  have h2 := (mem_CorrSupport P J B e j₂ d).mp hd2
  have heq : (d ∩ B j₁).card = e j₁ + 1 := h1.2.1
  have hle : (d ∩ B j₁).card ≤ e j₁ := h2.2.2 j₁ hj₁ hne
  omega

/-- Every `V`-support set lies in `P`. -/
theorem supportV_subset_P (P : Finset ℕ) (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (s : Finset ℕ)
    (hs : s ∈ SupportV P J B e) : s ⊆ P := by
  unfold SupportV at hs
  rw [Finset.mem_union, Finset.mem_biUnion] at hs
  cases hs with
  | inl hU => exact (Prelim.BlockSieve.mem_sieveSupport P J B e s).mp hU |>.1
  | inr hC =>
    obtain ⟨j₀, _, hsC⟩ := hC
    exact (mem_CorrSupport P J B e j₀ s).mp hsC |>.1

/-- Every `V`-support set consists of primes (via `P ⊆ primes` hypothesis). -/
theorem supportV_subset_primes (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ SupportV
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    s ⊆ S.primes :=
  (supportV_subset_P _ _ _ _ s hs).trans
    (biUnion_subset_primes α S z Jmax)

/-- `V`-support product recovers the set. -/
theorem supportV_prod_primeFactors (α : Type)
    (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ SupportV
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    (∏ q ∈ s, q).primeFactors = s := by
  have hprimes : ∀ p ∈ s, p.Prime := by
    intro p hp
    exact S.prime p (supportV_subset_primes α S z Jmax h s hs hp)
  exact primeFactors_prod_eq s hprimes

/-- `V`-support product map is injective. -/
theorem supportV_prod_injOn (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) :
    Set.InjOn (fun s : Finset ℕ => ∏ q ∈ s, q)
      ↑(SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) := by
  intro s hs t ht heq
  have hs' := supportV_prod_primeFactors α S z Jmax h s (Finset.mem_coe.mp hs)
  have ht' := supportV_prod_primeFactors α S z Jmax h t (Finset.mem_coe.mp ht)
  have heq' : (∏ q ∈ s, q) = (∏ q ∈ t, q) := heq
  calc s = (∏ q ∈ s, q).primeFactors := hs'.symm
    _ = (∏ q ∈ t, q).primeFactors := by rw [heq']
    _ = t := ht'

/-- `V`-support level: every `s ∈ SupportV` has `(∏s:ℝ) ≤ z^{4h+2}`. -/
theorem supportV_level_le (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ SupportV
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    ∏ p ∈ s, (p : ℝ) ≤ z ^ (4 * h + 2 : ℕ) := by
  unfold SupportV at hs
  rw [Finset.mem_union, Finset.mem_biUnion] at hs
  cases hs with
  | inl hU =>
    exact support_level_le α S z hz h Jmax s hU
  | inr hC =>
    obtain ⟨j₀, hj₀, hsC⟩ := hC
    have hmem := (mem_CorrSupport _ _ _ _ _ s).mp hsC
    obtain ⟨hdP, hdEq, hdCon⟩ := hmem
    exact corr_level_le α S z hz h Jmax j₀ hj₀ s hdP
      (fun j hj hjne => hdCon j hj hjne) hdEq

/-- Pointwise `V` equals the `SupportV` signed sum. -/
theorem Vval_eq_supportV_sum (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C)
    (h : ℕ) (he : Even h) (a : α) :
    Prelim.BlockSieve.Vval (Finset.range Jmax)
      (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
    = ∑ s ∈ (SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).filter
        (· ⊆ badFinset α S a), (-1 : ℝ) ^ s.card := by
  have hcov := badFinset_covered α S z hz Jmax hJ η C hdb a
  have hP : (badFinset α S a) ⊆
      (Finset.range Jmax).biUnion (fun j => Block α S z j) := hcov
  have hdisj : ∀ j₁ ∈ Finset.range Jmax, ∀ j₂ ∈ Finset.range Jmax, j₁ ≠ j₂ →
      Disjoint (Block α S z j₁) (Block α S z j₂) := by
    intro j₁ _ j₂ _ hne
    exact Block_disjoint α S z hz hne
  have heJ : ∀ j ∈ Finset.range Jmax, Even ((j + 1) * h) :=
    fun j _ => he.mul_left _
  -- `U` part
  have hU := Uval_eq_support_sum α S z hz Jmax hJ η C hdb h a
  -- corrections
  have hC : ∀ j₀ ∈ Finset.range Jmax,
      Prelim.BlockSieve.blkE (Finset.range Jmax)
        (fun j => Block α S z j) (fun j => (j + 1) * h)
        (badFinset α S a) j₀
      * ∏ k ∈ (Finset.range Jmax).erase j₀,
        Prelim.BlockSieve.blkU (Finset.range Jmax)
          (fun j => Block α S z j) (fun j => (j + 1) * h)
          (badFinset α S a) k
      = -∑ d ∈ (CorrSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j)
          (fun j => (j + 1) * h) j₀).filter (· ⊆ badFinset α S a),
        (-1 : ℝ) ^ d.card := by
    intro j₀ hj₀
    have he0 : Even ((j₀ + 1) * h) := he.mul_left _
    exact corr_real_eq
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) (badFinset α S a) j₀
      hP hcov hdisj hj₀ he0
  -- `V = U - ∑ C`
  have hVdef : Prelim.BlockSieve.Vval (Finset.range Jmax)
      (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
      = Prelim.BlockSieve.Uval (Finset.range Jmax)
        (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
        - ∑ j₀ ∈ Finset.range Jmax,
          (Prelim.BlockSieve.blkE (Finset.range Jmax)
            (fun j => Block α S z j) (fun j => (j + 1) * h)
            (badFinset α S a) j₀
          * ∏ k ∈ (Finset.range Jmax).erase j₀,
            Prelim.BlockSieve.blkU (Finset.range Jmax)
              (fun j => Block α S z j) (fun j => (j + 1) * h)
              (badFinset α S a) k) := rfl
  rw [hVdef, hU]
  -- combine `∑_U + ∑_j ∑_{corr_j}`
  have hsum_corr : ∑ j₀ ∈ Finset.range Jmax,
      (Prelim.BlockSieve.blkE (Finset.range Jmax)
        (fun j => Block α S z j) (fun j => (j + 1) * h)
        (badFinset α S a) j₀
        * ∏ k ∈ (Finset.range Jmax).erase j₀,
          Prelim.BlockSieve.blkU (Finset.range Jmax)
            (fun j => Block α S z j) (fun j => (j + 1) * h)
            (badFinset α S a) k)
      = -∑ j₀ ∈ Finset.range Jmax,
        ∑ d ∈ (CorrSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j)
          (fun j => (j + 1) * h) j₀).filter (· ⊆ badFinset α S a),
        (-1 : ℝ) ^ d.card := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j₀ hj₀
    exact hC j₀ hj₀
  rw [hsum_corr, sub_neg_eq_add]
  -- `∑_U + ∑_j∑_{corr} = ∑_{SupportV.filter}`
  have hfilter_eq : ((SupportV
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h)).filter (· ⊆ badFinset α S a))
      = ((Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j)
        (fun j => (j + 1) * h)).filter (· ⊆ badFinset α S a))
        ∪ (Finset.range Jmax).biUnion (fun j₀ =>
          ((CorrSupport
            ((Finset.range Jmax).biUnion (fun j => Block α S z j))
            (Finset.range Jmax) (fun j => Block α S z j)
            (fun j => (j + 1) * h) j₀).filter (· ⊆ badFinset α S a))) := by
    ext d
    simp only [SupportV, Finset.mem_filter, Finset.mem_union,
      Finset.mem_biUnion]
    tauto
  -- disjointness of filtered parts
  have hdisjUf : Disjoint
      ((Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j)
        (fun j => (j + 1) * h)).filter (· ⊆ badFinset α S a))
      ((Finset.range Jmax).biUnion (fun j₀ =>
        (CorrSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j)
          (fun j => (j + 1) * h) j₀).filter (· ⊆ badFinset α S a))) := by
    rw [Finset.disjoint_left]
    intro d hdU hdBi
    rw [Finset.mem_filter] at hdU
    obtain ⟨hdUsupp, _⟩ := hdU
    rw [Finset.mem_biUnion] at hdBi
    obtain ⟨j₀, hj₀, hdCfilt⟩ := hdBi
    rw [Finset.mem_filter] at hdCfilt
    obtain ⟨hdCsupp, _⟩ := hdCfilt
    have hD := disjoint_support_corr
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) j₀ hj₀
    have hempty : (Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h))
        ∩ (CorrSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j)
          (fun j => (j + 1) * h) j₀) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hD
    have hmem : d ∈ (Prelim.BlockSieve.SieveSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h))
        ∩ (CorrSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j)
          (fun j => (j + 1) * h) j₀) :=
      Finset.mem_inter.mpr ⟨hdUsupp, hdCsupp⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty d hmem
  have hpairwise : Set.PairwiseDisjoint (↑(Finset.range Jmax) : Set ℕ)
      (fun j₀ => (CorrSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j)
        (fun j => (j + 1) * h) j₀).filter (· ⊆ badFinset α S a)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe] at hj₁ hj₂
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_filter] at hd1 hd2
    obtain ⟨hd1supp, _⟩ := hd1
    obtain ⟨hd2supp, _⟩ := hd2
    have hD := disjoint_corr_corr
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) j₁ j₂ hj₁ hj₂ hne
    have hempty : (CorrSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j)
        (fun j => (j + 1) * h) j₁)
        ∩ (CorrSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j)
          (fun j => (j + 1) * h) j₂) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hD
    have hmem : d ∈ (CorrSupport
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j)
        (fun j => (j + 1) * h) j₁)
        ∩ (CorrSupport
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j)
          (fun j => (j + 1) * h) j₂) :=
      Finset.mem_inter.mpr ⟨hd1supp, hd2supp⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty d hmem
  rw [hfilter_eq, Finset.sum_union hdisjUf, Finset.sum_biUnion hpairwise]

/-- Weighted correction factorization (no `bad` filter). -/
theorem weighted_corr_eq (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (g : ℕ → ℝ) (j₀ : ℕ)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
    (hj₀ : j₀ ∈ J) (he₀ : Even (e j₀)) :
    ∑ s ∈ CorrSupport (J.biUnion B) J B e j₀,
      (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p
    = -(blockExpE (B j₀) g (e j₀)
      * ∏ j ∈ J.erase j₀, blockExpS (B j) g (e j)) := by
  have hdisj' : ∀ j₁ ∈ J.erase j₀, ∀ j₂ ∈ J.erase j₀, j₁ ≠ j₂ →
      Disjoint (B j₁) (B j₂) :=
    fun j₁ h1 j₂ h2 hne => hdisj j₁ (Finset.mem_of_mem_erase h1)
      j₂ (Finset.mem_of_mem_erase h2) hne
  -- `e` and `∏S` as symmetric sums
  have hE := blockExpE_eq_symm (B j₀) g (e j₀)
  have hS := support_weighted_sum_eq (J.erase j₀) B e g hdisj'
  -- full image `corr = image (powersetCard × supp')`
  have hdecomp : (CorrSupport (J.biUnion B) J B e j₀)
      = ((((B j₀).powersetCard (e j₀ + 1)) ×ˢ
        (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
          (J.erase j₀) B e)).image
        (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)) := by
    ext d
    simp only [Finset.mem_image]
    constructor
    · intro hd
      rw [mem_CorrSupport] at hd
      obtain ⟨hdP, hdEq, hdCon⟩ := hd
      have hu : d ∩ B j₀ ∈ (B j₀).powersetCard (e j₀ + 1) := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.inter_subset_right, hdEq⟩
      have hv : d \ B j₀ ∈ Prelim.BlockSieve.SieveSupport
          ((J.erase j₀).biUnion B) (J.erase j₀) B e := by
        rw [Prelim.BlockSieve.mem_sieveSupport]
        refine ⟨?_, fun j hj => ?_⟩
        · intro p hp
          have hpm := Finset.mem_sdiff.mp hp
          have hdPp := hdP hpm.1
          rw [Finset.mem_biUnion] at hdPp ⊢
          obtain ⟨j, hjJ, hjB⟩ := hdPp
          by_cases heq : j = j₀
          · subst heq
            exact absurd hjB hpm.2
          · exact ⟨j, Finset.mem_erase.mpr ⟨heq, hjJ⟩, hjB⟩
        · have hjJ := Finset.mem_of_mem_erase hj
          have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hD : Disjoint (B j₀) (B j) :=
            hdisj j₀ hj₀ j hjJ (fun heq => hjne heq.symm)
          have hinter : (d \ B j₀) ∩ B j = d ∩ B j := by
            ext p
            simp only [Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hpd, _⟩, hpj⟩
              exact ⟨hpd, hpj⟩
            · rintro ⟨hpd, hpj⟩
              refine ⟨⟨hpd, ?_⟩, hpj⟩
              intro hpa
              exact Prelim.BlockSieve.disjoint_mem_false hD hpa hpj
          rw [hinter]
          exact hdCon j hjJ hjne
      have hunion : d ∩ B j₀ ∪ d \ B j₀ = d := by
        ext p
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      exact ⟨(d ∩ B j₀, d \ B j₀),
        Finset.mem_product.mpr ⟨hu, hv⟩, hunion⟩
    · intro hd
      obtain ⟨uv, huv, heq⟩ := hd
      rw [Finset.mem_product] at huv
      obtain ⟨huU, huV⟩ := huv
      subst d
      rw [Prelim.BlockSieve.mem_sieveSupport] at huV
      obtain ⟨huVP, huVcon⟩ := huV
      have huB : uv.1 ⊆ B j₀ :=
        (Finset.mem_powersetCard.mp huU).1
      have huP : uv.1 ⊆ J.biUnion B :=
        Finset.Subset.trans huB
          (Finset.subset_biUnion_of_mem B hj₀)
      have hvP : uv.2 ⊆ J.biUnion B := by
        have hsub : (J.erase j₀).biUnion B ⊆ J.biUnion B := by
          rw [Finset.biUnion_subset]
          intro x hx
          exact Finset.subset_biUnion_of_mem B
            (Finset.mem_of_mem_erase hx)
        exact Finset.Subset.trans huVP hsub
      have hvD : Disjoint uv.2 (B j₀) := by
        rw [Finset.disjoint_left]
        intro p hpv hpa
        have hPp : p ∈ (J.erase j₀).biUnion B := huVP hpv
        rw [Finset.mem_biUnion] at hPp
        obtain ⟨j, hjJ, hjB⟩ := hPp
        have hjJ' := Finset.mem_of_mem_erase hjJ
        have hjne : j ≠ j₀ := (Finset.mem_erase.mp hjJ).1
        have hD : Disjoint (B j₀) (B j) :=
          hdisj j₀ hj₀ j hjJ' (fun heq => hjne heq.symm)
        exact Prelim.BlockSieve.disjoint_mem_false hD hpa hjB
      rw [mem_CorrSupport]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_union] at hp
        cases hp with
        | inl hpu => exact huP hpu
        | inr hpv => exact hvP hpv
      · have hinter_a : (uv.1 ∪ uv.2) ∩ B j₀ = uv.1 := by
          ext p
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hp | hp, hpa⟩
            · exact hp
            · exact False.elim
                (Prelim.BlockSieve.disjoint_mem_false hvD hp hpa)
          · intro hp
            exact ⟨Or.inl hp, huB hp⟩
        have hcard_u : uv.1.card = e j₀ + 1 :=
          (Finset.mem_powersetCard.mp huU).2
        rw [hinter_a, hcard_u]
      · intro j hj hjne
        have hD' : Disjoint (B j₀) (B j) :=
          hdisj j₀ hj₀ j hj (fun heq => hjne heq.symm)
        have hinter_j : (uv.1 ∪ uv.2) ∩ B j = uv.2 ∩ B j := by
          ext p
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hp | hp, hpj⟩
            · exact False.elim
                (Prelim.BlockSieve.disjoint_mem_false hD' (huB hp) hpj)
            · exact ⟨hp, hpj⟩
          · rintro ⟨hpv, hpj⟩
            exact ⟨Or.inr hpv, hpj⟩
        rw [hinter_j]
        by_cases heq : j = j₀
        · subst heq
          exact absurd rfl hjne
        · have hj' : j ∈ J.erase j₀ := Finset.mem_erase.mpr ⟨heq, hj⟩
          exact huVcon j hj'
  have hinj : Set.InjOn (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)
      ↑(((B j₀).powersetCard (e j₀ + 1)) ×ˢ
        (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
          (J.erase j₀) B e)) := by
    intro uv huv uv' huv' heq
    have heq' : uv.1 ∪ uv.2 = uv'.1 ∪ uv'.2 := heq
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv)
    obtain ⟨hu1', hu2'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv')
    have huB : uv.1 ⊆ B j₀ :=
      (Finset.mem_powersetCard.mp hu1).1
    have huB' : uv'.1 ⊆ B j₀ :=
      (Finset.mem_powersetCard.mp hu1').1
    have hvP : uv.2 ⊆ (J.erase j₀).biUnion B :=
      (Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp hu2 |>.1
    have hvP' : uv'.2 ⊆ (J.erase j₀).biUnion B :=
      (Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp hu2' |>.1
    have hvD : Disjoint uv.2 (B j₀) := by
      rw [Finset.disjoint_left]
      intro p hpv hpa
      have hPp : p ∈ (J.erase j₀).biUnion B := hvP hpv
      rw [Finset.mem_biUnion] at hPp
      obtain ⟨j, hjJ, hjB⟩ := hPp
      have hjJ' := Finset.mem_of_mem_erase hjJ
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp hjJ).1
      have hD : Disjoint (B j₀) (B j) :=
        hdisj j₀ hj₀ j hjJ' (fun heq => hjne heq.symm)
      exact Prelim.BlockSieve.disjoint_mem_false hD hpa hjB
    have hvD' : Disjoint uv'.2 (B j₀) := by
      rw [Finset.disjoint_left]
      intro p hpv hpa
      have hPp : p ∈ (J.erase j₀).biUnion B := hvP' hpv
      rw [Finset.mem_biUnion] at hPp
      obtain ⟨j, hjJ, hjB⟩ := hPp
      have hjJ' := Finset.mem_of_mem_erase hjJ
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp hjJ).1
      have hD : Disjoint (B j₀) (B j) :=
        hdisj j₀ hj₀ j hjJ' (fun heq => hjne heq.symm)
      exact Prelim.BlockSieve.disjoint_mem_false hD hpa hjB
    have rec1 : uv.1 = (uv.1 ∪ uv.2) ∩ B j₀ := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hp
        exact ⟨Or.inl hp, huB hp⟩
      · rintro ⟨hp | hp, hpa⟩
        · exact hp
        · exact False.elim (Prelim.BlockSieve.disjoint_mem_false hvD hp hpa)
    have rec1' : uv'.1 = (uv'.1 ∪ uv'.2) ∩ B j₀ := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hp
        exact ⟨Or.inl hp, huB' hp⟩
      · rintro ⟨hp | hp, hpa⟩
        · exact hp
        · exact False.elim (Prelim.BlockSieve.disjoint_mem_false hvD' hp hpa)
    have rec2 : uv.2 = (uv.1 ∪ uv.2) \ B j₀ := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hp
        exact ⟨Or.inr hp, fun h => Prelim.BlockSieve.disjoint_mem_false hvD hp h⟩
      · rintro ⟨hp | hp, hnb⟩
        · exact absurd (huB hp) hnb
        · exact hp
    have rec2' : uv'.2 = (uv'.1 ∪ uv'.2) \ B j₀ := by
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
  have hodd : Odd (e j₀ + 1) := he₀.add_one
  have hneg1 : (-1 : ℝ) ^ (e j₀ + 1) = -1 := hodd.neg_one_pow
  -- double sum with weights
  have hE_rw : blockExpE (B j₀) g (e j₀)
      = ∑ u ∈ (B j₀).powersetCard (e j₀ + 1), ∏ p ∈ u, g p := by
    rw [hE]
  have hS_rw : ∏ j ∈ J.erase j₀, blockExpS (B j) g (e j)
      = ∑ v ∈ Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
        (J.erase j₀) B e, (-1 : ℝ) ^ v.card * ∏ p ∈ v, g p := by
    rw [hS]
  have hprod2 : (∑ uv ∈ ((B j₀).powersetCard (e j₀ + 1)) ×ˢ
      (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
        (J.erase j₀) B e),
      (((-1 : ℝ) ^ uv.2.card * (∏ p ∈ uv.1, g p)) * ∏ p ∈ uv.2, g p))
      = ∑ u ∈ (B j₀).powersetCard (e j₀ + 1),
        ∑ v ∈ Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
          (J.erase j₀) B e,
        (((-1 : ℝ) ^ (u, v).2.card * (∏ p ∈ (u, v).1, g p)) * ∏ p ∈ (u, v).2, g p) :=
    Finset.sum_product _ _ _
  have hprod : blockExpE (B j₀) g (e j₀)
      * ∏ j ∈ J.erase j₀, blockExpS (B j) g (e j)
      = ∑ uv ∈ ((B j₀).powersetCard (e j₀ + 1)) ×ˢ
        (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
          (J.erase j₀) B e),
        (((-1 : ℝ) ^ uv.2.card * (∏ p ∈ uv.1, g p)) * ∏ p ∈ uv.2, g p) := by
    rw [hE_rw, hS_rw, Finset.sum_mul_sum, hprod2]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have h1 : ((u, v).1) = u := rfl
    have h2 : ((u, v).2) = v := rfl
    rw [h1, h2]
    ring
  have hsign_w : ∀ uv ∈ ((B j₀).powersetCard (e j₀ + 1)) ×ˢ
      (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
        (J.erase j₀) B e),
      (-1 : ℝ) ^ uv.2.card * ((∏ p ∈ uv.1, g p) * (∏ p ∈ uv.2, g p))
      = -(((-1 : ℝ) ^ ((uv.1 ∪ uv.2).card)) * (∏ p ∈ uv.1 ∪ uv.2, g p)) := by
    intro uv huv
    obtain ⟨huU, huV⟩ := Finset.mem_product.mp huv
    have huB : uv.1 ⊆ B j₀ := (Finset.mem_powersetCard.mp huU).1
    have hvP : uv.2 ⊆ (J.erase j₀).biUnion B :=
      (Prelim.BlockSieve.mem_sieveSupport _ _ _ _ _).mp huV |>.1
    have hdisjUV : Disjoint uv.1 uv.2 := by
      rw [Finset.disjoint_left]
      intro p hpu hpv
      have hpa := huB hpu
      have hPp : p ∈ (J.erase j₀).biUnion B := hvP hpv
      rw [Finset.mem_biUnion] at hPp
      obtain ⟨j, hjJ, hjB⟩ := hPp
      have hjJ' := Finset.mem_of_mem_erase hjJ
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp hjJ).1
      have hD : Disjoint (B j₀) (B j) :=
        hdisj j₀ hj₀ j hjJ' (fun heq => hjne heq.symm)
      exact Prelim.BlockSieve.disjoint_mem_false hD hpa hjB
    have hcardU : uv.1.card = e j₀ + 1 := (Finset.mem_powersetCard.mp huU).2
    have hcardUunion : (uv.1 ∪ uv.2).card = uv.1.card + uv.2.card :=
      Finset.card_union_of_disjoint hdisjUV
    have hprodU : ∏ p ∈ uv.1 ∪ uv.2, g p
        = (∏ p ∈ uv.1, g p) * ∏ p ∈ uv.2, g p :=
      Finset.prod_union hdisjUV
    have hpow : (-1 : ℝ) ^ ((uv.1 ∪ uv.2).card)
        = (-1 : ℝ) ^ (e j₀ + 1) * (-1 : ℝ) ^ uv.2.card := by
      rw [hcardUunion, hcardU, pow_add]
    rw [hpow, hneg1, hprodU]
    ring
  have himg_w : ∑ d ∈ ((((B j₀).powersetCard (e j₀ + 1)) ×ˢ
      (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
        (J.erase j₀) B e)).image
      (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)),
      (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p
      = ∑ uv ∈ ((B j₀).powersetCard (e j₀ + 1)) ×ˢ
        (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
          (J.erase j₀) B e),
        (-1 : ℝ) ^ ((uv.1 ∪ uv.2).card) * ∏ p ∈ uv.1 ∪ uv.2, g p :=
    Finset.sum_image hinj
  calc ∑ s ∈ CorrSupport (J.biUnion B) J B e j₀,
        (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p
      = ∑ d ∈ ((((B j₀).powersetCard (e j₀ + 1)) ×ˢ
        (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
          (J.erase j₀) B e)).image
        (fun uv : Finset ℕ × Finset ℕ => uv.1 ∪ uv.2)),
        (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p := by
        rw [hdecomp]
    _ = ∑ uv ∈ ((B j₀).powersetCard (e j₀ + 1)) ×ˢ
        (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
          (J.erase j₀) B e),
        (-1 : ℝ) ^ ((uv.1 ∪ uv.2).card) * ∏ p ∈ uv.1 ∪ uv.2, g p := himg_w
    _ = ∑ uv ∈ ((B j₀).powersetCard (e j₀ + 1)) ×ˢ
        (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
          (J.erase j₀) B e),
        -((-1 : ℝ) ^ uv.2.card * ((∏ p ∈ uv.1, g p) * (∏ p ∈ uv.2, g p))) := by
        apply Finset.sum_congr rfl
        intro uv huv
        have h := hsign_w uv huv
        linarith
    _ = -(∑ uv ∈ ((B j₀).powersetCard (e j₀ + 1)) ×ˢ
        (Prelim.BlockSieve.SieveSupport ((J.erase j₀).biUnion B)
          (J.erase j₀) B e),
        (-1 : ℝ) ^ uv.2.card * ((∏ p ∈ uv.1, g p) * (∏ p ∈ uv.2, g p))) := by
        rw [Finset.sum_neg_distrib]
    _ = -(blockExpE (B j₀) g (e j₀)
        * ∏ j ∈ J.erase j₀, blockExpS (B j) g (e j)) := by
        rw [hprod]
        congr 1
        apply Finset.sum_congr rfl
        intro uv huv
        ring

/-- Monomial at `∏ s` equals the subset indicator, for `s ∈ SupportV`. -/
theorem monomial_eq_subsetV (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ SupportV
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h))
    (a : α) :
    S.monomial (∏ q ∈ s, q) a
      = (if s ⊆ badFinset α S a then (1 : ℝ) else 0) := by
  have hpf := supportV_prod_primeFactors α S z Jmax h s hs
  unfold Erdos821.Blueprint.SieveData.monomial
  have hequiv : (∀ p ∈ (∏ q ∈ s, q).primeFactors, S.bad p a)
      ↔ s ⊆ badFinset α S a := by
    constructor
    · intro hall p hpmem
      have hmem : p ∈ (∏ q ∈ s, q).primeFactors := hpf.symm ▸ hpmem
      have hbad := hall p hmem
      rw [mem_badFinset]
      exact ⟨supportV_subset_primes α S z Jmax h s hs hpmem, hbad⟩
    · intro hsub p hpmem
      have hmem : p ∈ s := hpf ▸ hpmem
      have hmem2 := hsub hmem
      exact (mem_badFinset α S a p).mp hmem2 |>.2
  simp only [hequiv]

/-- Density at `∏ s` factorizes, for `s ∈ SupportV`. -/
theorem g_prod_eqV (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ SupportV
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    S.g (∏ q ∈ s, q) = ∏ p ∈ s, S.density p := by
  unfold Erdos821.Blueprint.SieveData.g
  rw [supportV_prod_primeFactors α S z Jmax h s hs]

/-- Pointwise lower: `weight·Vval ≤` sifted term. -/
theorem sifted_term_ge_Vval (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C)
    (h : ℕ) (he : Even h) (a : α) (ha : a ∈ S.objects) :
    S.weight a * Prelim.BlockSieve.Vval (Finset.range Jmax)
      (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
      ≤ (if ∀ p ∈ S.primes, ¬ S.bad p a then S.weight a else 0) := by
  rw [sifted_term_eq]
  have hcov := badFinset_covered α S z hz Jmax hJ η C hdb a
  have heJ : ∀ j ∈ Finset.range Jmax, Even ((j + 1) * h) :=
    fun j _ => he.mul_left _
  have hVI := Prelim.BlockSieve.Vval_le_avoid (Finset.range Jmax)
    (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a) hcov heJ
  have hw := S.nonneg a ha
  by_cases hempty : badFinset α S a = ∅
  · have hif : (if badFinset α S a = ∅ then (1 : ℝ) else 0) = 1 :=
      if_pos hempty
    have hgoal : S.weight a * (if badFinset α S a = ∅ then (1 : ℝ) else 0)
        = S.weight a * 1 := by rw [hif]
    rw [hgoal]
    have hVI1 : Prelim.BlockSieve.Vval (Finset.range Jmax)
        (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
        ≤ 1 := by
      have h2 := hVI
      rw [hif] at h2
      exact h2
    exact mul_le_mul_of_nonneg_left hVI1 hw
  · have hif : (if badFinset α S a = ∅ then (1 : ℝ) else 0) = 0 :=
      if_neg hempty
    have hgoal : S.weight a * (if badFinset α S a = ∅ then (1 : ℝ) else 0)
        = 0 := by rw [hif, mul_zero]
    rw [hgoal]
    -- `V ≤ 0` when some bad prime exists: `V ≤ I = 0`
    have hVI0 : Prelim.BlockSieve.Vval (Finset.range Jmax)
        (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
        ≤ 0 := by
      have h2 := hVI
      rw [hif] at h2
      exact h2
    exact mul_nonpos_of_nonneg_of_nonpos hw hVI0

/-- Global lower: `∑ weight·Vval ≤ sifted`. -/
theorem sifted_ge_sum_Vval (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C)
    (h : ℕ) (he : Even h) :
    ∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Vval
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) (badFinset α S a) ≤ S.sifted := by
  unfold Erdos821.Blueprint.SieveData.sifted
  apply Finset.sum_le_sum
  intro a ha
  exact sifted_term_ge_Vval α S z hz Jmax hJ η C hdb h he a ha

/-- Weighted lower sum as a double sum. -/
theorem sum_Vval_eq_double (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C) (h : ℕ) (he : Even h) :
    ∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Vval
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) (badFinset α S a)
    = ∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
      ∑ a ∈ S.objects,
        (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0) := by
  have hVval : ∀ a ∈ S.objects,
      S.weight a * Prelim.BlockSieve.Vval (Finset.range Jmax)
        (fun j => Block α S z j) (fun j => (j + 1) * h) (badFinset α S a)
      = ∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0) := by
    intro a _
    rw [Vval_eq_supportV_sum α S z hz Jmax hJ η C hdb h he a, Finset.mul_sum]
    exact Finset.sum_filter (fun s => s ⊆ badFinset α S a)
      (fun s => S.weight a * (-1 : ℝ) ^ s.card)
  have hstep : ∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Vval
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) (badFinset α S a)
      = ∑ a ∈ S.objects, ∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0) :=
    Finset.sum_congr rfl (fun a ha => hVval a ha)
  rw [hstep]
  exact Finset.sum_comm

/-- Inner sum equals `(-1)^{|s|}·(X·g + r)` for `s ∈ SupportV`. -/
theorem inner_sum_eqV (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (Jmax h : ℕ) (s : Finset ℕ)
    (hs : s ∈ SupportV
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)) :
    ∑ a ∈ S.objects,
      (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0)
    = (-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q) + S.remainder (∏ q ∈ s, q)) := by
  have hmon : ∀ a ∈ S.objects,
      (if s ⊆ badFinset α S a then S.weight a else 0)
      = S.weight a * S.monomial (∏ q ∈ s, q) a := by
    intro a _
    rw [monomial_eq_subsetV α S z Jmax h s hs a]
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

/-- `SupportV` image lies in `products D` (`D = z^{4h+2}`). -/
theorem supportV_image_subset (α : Type) (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax h : ℕ)
    (D : ℝ) (hD : D = z ^ (4 * h + 2 : ℕ)) :
    (SupportV
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).image
      (fun s : Finset ℕ => ∏ q ∈ s, q)
    ⊆ S.products D := by
  intro d hd
  rw [Finset.mem_image] at hd
  obtain ⟨s, hs, rfl⟩ := hd
  have hsq := prod_primes_squarefree s
    (fun p hp => S.prime p (supportV_subset_primes α S z Jmax h s hs hp))
  have hpf := supportV_prod_primeFactors α S z Jmax h s hs
  have hprimes : (∏ q ∈ s, q).primeFactors ⊆ S.primes := by
    rw [hpf]
    exact supportV_subset_P _ _ _ _ s hs |>.trans
      (biUnion_subset_primes α S z Jmax)
  have hz0 : (0 : ℝ) < z := lt_trans one_pos hz
  have hDpos : (0 : ℝ) < D := by rw [hD]; positivity
  have hlevel : ((∏ q ∈ s, q : ℕ) : ℝ) ≤ D := by
    have hle := supportV_level_le α S z hz Jmax h s hs
    have hcast : ((∏ q ∈ s, q : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := Nat.cast_prod _ _
    rw [hcast, hD]
    exact hle
  have hd1 : 1 ≤ ∏ q ∈ s, q := by
    apply Finset.one_le_prod
    intro p hp
    exact (S.prime p (supportV_subset_primes α S z Jmax h s hs hp)).pos
  have hdle : ∏ q ∈ s, q ≤ ⌊D⌋₊ :=
    Nat.le_floor hlevel
  unfold Erdos821.Blueprint.SieveData.products
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hd1, hdle⟩, hsq, hprimes⟩

/-- Lower counting: `X·E[V] - remainderSum ≤ sifted`. -/
theorem sifted_ge_main_sub_remainder (α : Type)
    (S : Erdos821.Blueprint.SieveData α)
    (z : ℝ) (hz : 1 < z) (Jmax : ℕ) (hJ : Zscale z Jmax < 2)
    (η C : ℝ) (hdb : S.densityBounds z η C)
    (h : ℕ) (he : Even h) :
    S.X * (∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (-1 : ℝ) ^ s.card * ∏ p ∈ s, S.density p)
      - S.remainderSum (z ^ (4 * h + 2 : ℕ)) ≤ S.sifted := by
  have hsupp_ge := sifted_ge_sum_Vval α S z hz Jmax hJ η C hdb h he
  have hdouble := sum_Vval_eq_double α S z hz Jmax hJ η C hdb h he
  have hmain : ∑ s ∈ SupportV
      ((Finset.range Jmax).biUnion (fun j => Block α S z j))
      (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
      (-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q))
      = S.X * (∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (-1 : ℝ) ^ s.card * ∏ p ∈ s, S.density p) := by
    have hg : ∀ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        S.g (∏ q ∈ s, q) = ∏ p ∈ s, S.density p := by
      intro s hs
      exact g_prod_eqV α S z Jmax h s hs
    have hsum_eq : ∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q))
        = S.X * ∑ s ∈ SupportV
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
          ((-1 : ℝ) ^ s.card * ∏ p ∈ s, S.density p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [hg s hs]
      ring
    rw [hsum_eq]
  have hcombine : ∑ a ∈ S.objects, S.weight a * Prelim.BlockSieve.Vval
      (Finset.range Jmax) (fun j => Block α S z j)
      (fun j => (j + 1) * h) (badFinset α S a)
      = S.X * (∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (-1 : ℝ) ^ s.card * ∏ p ∈ s, S.density p)
        + ∑ s ∈ SupportV
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
          (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q) := by
    rw [hdouble]
    have hinner : ∀ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        ∑ a ∈ S.objects,
          (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0)
        = (-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q))
          + (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q) := by
      intro s hs
      have h1 := inner_sum_eqV α S z Jmax h s hs
      rw [h1, mul_add]
    have h1 : ∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        ∑ a ∈ S.objects,
          (if s ⊆ badFinset α S a then S.weight a * (-1 : ℝ) ^ s.card else 0)
        = ∑ s ∈ SupportV
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
          ((-1 : ℝ) ^ s.card * (S.X * S.g (∏ q ∈ s, q))
            + (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q)) :=
      Finset.sum_congr rfl (fun s hs => hinner s hs)
    rw [h1, Finset.sum_add_distrib, hmain]
  have hrem_ge : -(S.remainderSum (z ^ (4 * h + 2 : ℕ)))
      ≤ ∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q) := by
    have hterm : ∀ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        -|S.remainder (∏ q ∈ s, q)|
        ≤ (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q) := by
      intro s _
      rcases neg_one_pow_eq_or (R := ℝ) s.card with h1 | h1
      · rw [h1, one_mul]
        linarith [neg_le_abs (S.remainder (∏ q ∈ s, q))]
      · rw [h1, neg_one_mul]
        linarith [le_abs_self (S.remainder (∏ q ∈ s, q))]
    have hsum_neg : ∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        (-1 : ℝ) ^ s.card * S.remainder (∏ q ∈ s, q)
        ≥ ∑ s ∈ SupportV
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
          -|S.remainder (∏ q ∈ s, q)| := by
      apply Finset.sum_le_sum
      intro s hs
      exact hterm s hs
    have himage_eq : ∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        |S.remainder (∏ q ∈ s, q)|
        = ∑ d ∈ (SupportV
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).image
          (fun s : Finset ℕ => ∏ q ∈ s, q),
          |S.remainder d| := by
      rw [Finset.sum_image]
      intro s hs t ht heq
      exact supportV_prod_injOn α S z Jmax h
        (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr ht) heq
    have hsub := supportV_image_subset α S z hz Jmax h
      (z ^ (4 * h + 2 : ℕ)) rfl
    have hle_image : ∑ d ∈ (SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h)).image
        (fun s : Finset ℕ => ∏ q ∈ s, q), |S.remainder d|
        ≤ ∑ d ∈ S.products (z ^ (4 * h + 2 : ℕ)), |S.remainder d| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d _ _
      exact abs_nonneg _
    have hremainder : S.remainderSum (z ^ (4 * h + 2 : ℕ))
        = ∑ d ∈ S.products (z ^ (4 * h + 2 : ℕ)), |S.remainder d| := rfl
    have hneg_sum : ∑ s ∈ SupportV
        ((Finset.range Jmax).biUnion (fun j => Block α S z j))
        (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
        -|S.remainder (∏ q ∈ s, q)|
        = -(∑ s ∈ SupportV
          ((Finset.range Jmax).biUnion (fun j => Block α S z j))
          (Finset.range Jmax) (fun j => Block α S z j) (fun j => (j + 1) * h),
          |S.remainder (∏ q ∈ s, q)|) := by
      rw [Finset.sum_neg_distrib]
    linarith [hsum_neg, himage_eq, hle_image, hremainder, hneg_sum]
  linarith [hsupp_ge, hcombine, hrem_ge]

/-- Weighted `V` expectation: `∑_{SupportV} = ∏S - ∑ corr`. -/
theorem weighted_V_eq (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (g : ℕ → ℝ)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
    (heven : ∀ j₀ ∈ J, Even (e j₀)) :
    ∑ s ∈ SupportV (J.biUnion B) J B e,
      (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p
    = (∏ j ∈ J, blockExpS (B j) g (e j))
      - ∑ j₀ ∈ J, (blockExpE (B j₀) g (e j₀)
        * ∏ j ∈ J.erase j₀, blockExpS (B j) g (e j)) := by
  have hU := support_weighted_sum_eq J B e g hdisj
  have hC : ∀ j₀ ∈ J,
      ∑ s ∈ CorrSupport (J.biUnion B) J B e j₀,
        (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p
      = -(blockExpE (B j₀) g (e j₀)
        * ∏ j ∈ J.erase j₀, blockExpS (B j) g (e j)) := by
    intro j₀ hj₀
    exact weighted_corr_eq J B e g j₀ hdisj hj₀ (heven j₀ hj₀)
  have hdisjU : Disjoint
      (Prelim.BlockSieve.SieveSupport (J.biUnion B) J B e)
      (J.biUnion (fun j₀ => CorrSupport (J.biUnion B) J B e j₀)) := by
    rw [Finset.disjoint_left]
    intro d hdU hdBi
    rw [Finset.mem_biUnion] at hdBi
    obtain ⟨j₀, hj₀, hdC⟩ := hdBi
    exact Finset.disjoint_left.mp
      (disjoint_support_corr (J.biUnion B) J B e j₀ hj₀) hdU hdC
  have hpair : Set.PairwiseDisjoint (↑J : Set ℕ)
      (fun j₀ => CorrSupport (J.biUnion B) J B e j₀) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe] at hj₁ hj₂
    simp only [Function.onFun]
    exact disjoint_corr_corr (J.biUnion B) J B e j₁ j₂ hj₁ hj₂ hne
  have hsum : ∑ s ∈ SupportV (J.biUnion B) J B e,
      (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p
      = (∑ s ∈ Prelim.BlockSieve.SieveSupport (J.biUnion B) J B e,
        (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p)
        + ∑ j₀ ∈ J, ∑ s ∈ CorrSupport (J.biUnion B) J B e j₀,
          (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p := by
    unfold SupportV
    rw [Finset.sum_union hdisjU, Finset.sum_biUnion hpair]
  rw [hsum, hU]
  have hcorr : (∑ j₀ ∈ J, ∑ s ∈ CorrSupport (J.biUnion B) J B e j₀,
      (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p)
      = ∑ j₀ ∈ J, -(blockExpE (B j₀) g (e j₀)
        * ∏ j ∈ J.erase j₀, blockExpS (B j) g (e j)) :=
    Finset.sum_congr rfl (fun j₀ hj₀ => hC j₀ hj₀)
  rw [hcorr, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Weighted `V` expectation as `∏S - corrExp`. -/
theorem weighted_V_eq_corrExp (N h : ℕ) (B : ℕ → Finset ℕ) (g : ℕ → ℝ)
    (hdisj : ∀ j₁ ∈ Finset.range N, ∀ j₂ ∈ Finset.range N, j₁ ≠ j₂ →
      Disjoint (B j₁) (B j₂))
    (he : Even h) :
    ∑ s ∈ SupportV ((Finset.range N).biUnion B) (Finset.range N) B
      (fun j => (j + 1) * h),
      (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p
    = (∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h))
      - corrExp N B g h := by
  have hgen := weighted_V_eq (Finset.range N) B (fun j => (j + 1) * h) g
    hdisj (fun j₀ _ => he.mul_left _)
  rw [hgen]
  rfl

end PrelimLemmas
end Erdos821

end
end

-- Source module Erdos821.Prelim.SieveBounds
section
/-!
# Uniform counting bounds for the block sieve

The block avoidance product is the sieve product. The upper and lower
counting bounds, together with the correction expectation estimate, give
`eq:block-sieve`, uniformly in the number of blocks and in even `h`.
The fixed choice `h = 2` gives the paper's upper bound at level `z^10`.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821.PrelimLemmas

theorem blocks_eq_primes (α : Type) (S : Blueprint.SieveData α)
    (z η C : ℝ) (hdb : S.densityBounds z η C)
    (N : ℕ) (hN : Zscale z N < 2) :
    (Finset.range N).biUnion (Block α S z) = S.primes := by
  apply Finset.Subset.antisymm
  · exact biUnion_subset_primes α S z N
  · intro p hp
    obtain ⟨j, hj, hpj⟩ := Block_cover α S z hdb.1 N hN p hp
      (hdb.2.2.1 p hp).1
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hpj⟩

theorem block_product_eq (α : Type) (S : Blueprint.SieveData α)
    (z η C : ℝ) (hdb : S.densityBounds z η C)
    (N : ℕ) (hN : Zscale z N < 2) :
    (∏ j ∈ Finset.range N, blockExpA (Block α S z j) S.density) =
      S.product := by
  unfold blockExpA Blueprint.SieveData.product
  rw [← Finset.prod_biUnion
    (fun j₁ _ j₂ _ hne => Block_disjoint α S z hdb.1 hne),
    blocks_eq_primes α S z η C hdb N hN]

theorem block_product_le_upper (N h : ℕ) (B : ℕ → Finset ℕ)
    (g : ℕ → ℝ) (he : Even h)
    (hg : ∀ j ∈ Finset.range N, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1) :
    (∏ j ∈ Finset.range N, blockExpA (B j) g) ≤
      ∏ j ∈ Finset.range N, blockExpS (B j) g ((j + 1) * h) := by
  apply Finset.prod_le_prod₀
  · intro j hj
    exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hg j hj p hp).2)
  · intro j hj
    have hb := blockExp_bounds (B j) g ((j + 1) * h) (he.mul_left _)
      (fun p hp => (hg j hj p hp).1) (fun p hp => (hg j hj p hp).2)
    linarith [hb.1]

/-- The two-sided estimate of `eq:block-sieve`, with remainder constant one. -/
theorem exists_sifted_error_bound (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∃ h₀ : ℕ,
      ∀ (α : Type) (S : Blueprint.SieveData α) (z : ℝ),
        S.densityBounds z η C → ∀ h : ℕ, h₀ ≤ h → Even h →
          |S.sifted - S.X * S.product| ≤
            K * Real.exp (-(h : ℝ)) * S.X * S.product +
              S.remainderSum (z ^ (4 * h + 2)) := by
  obtain ⟨h₀, K, hK, hbound⟩ := exists_corr_error_bound η C hη hC
  refine ⟨K, hK, h₀, ?_⟩
  intro α S z hdb h hh he
  obtain ⟨N, hN⟩ := exists_Zscale_lt_two hdb.1
  have hg : ∀ j ∈ Finset.range N, ∀ p ∈ Block α S z j,
      0 ≤ S.density p ∧ S.density p ≤ 1 - η := by
    intro j _ p hp
    exact (hdb.2.2.1 p (Block_subset α S z j hp)).2
  have hg' : ∀ j ∈ Finset.range N, ∀ p ∈ Block α S z j,
      0 ≤ S.density p ∧ S.density p ≤ 1 := by
    intro j hj p hp
    obtain ⟨hp0, hp1⟩ := hg j hj p hp
    exact ⟨hp0, by linarith⟩
  have hmass : ∀ j ∈ Finset.range N,
      ∑ p ∈ Block α S z j, S.density p ≤ C :=
    fun j _ => Block_mass_le α S z η C hdb j
  have hproduct := block_product_eq α S z η C hdb N hN
  have hcorr := hbound h N hh he (Block α S z) S.density hg hmass
  rw [hproduct] at hcorr
  have hprod := block_product_le_upper N h (Block α S z) S.density he hg'
  rw [hproduct] at hprod
  have hsub := prod_sub_le_corr N (Block α S z) S.density h he hg'
  rw [hproduct] at hsub
  have hupper := sifted_le_main_add_remainder α S z hdb.1 N hN η C hdb h he
  have hlower := sifted_ge_main_sub_remainder α S z hdb.1 N hN η C hdb h he
  rw [weighted_V_eq_corrExp N h (Block α S z) S.density
    (fun j₁ _ j₂ _ hne => Block_disjoint α S z hdb.1 hne) he] at hlower
  have hprodX := mul_le_mul_of_nonneg_left hprod S.X_nonneg
  have hsubX := mul_le_mul_of_nonneg_left hsub S.X_nonneg
  have hcorrX := mul_le_mul_of_nonneg_left hcorr S.X_nonneg
  apply abs_le.mpr
  constructor <;> nlinarith only [hupper, hlower, hprodX, hsubX, hcorrX]

/-- The fixed `h = 2` upper bound in `lem:sieve`, at level `z^10`. -/
theorem exists_sifted_upper_fixed (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : Type) (S : Blueprint.SieveData α) (z : ℝ),
      S.densityBounds z η C →
        S.sifted ≤ K * S.X * S.product + S.remainderSum (z ^ (10 : ℕ)) := by
  obtain ⟨K, hK, hbound⟩ := exists_prod_upper_fixed η C hη hC 2
    (by norm_num) (by decide)
  refine ⟨K, hK, ?_⟩
  intro α S z hdb
  obtain ⟨N, hN⟩ := exists_Zscale_lt_two hdb.1
  have hg : ∀ j ∈ Finset.range N, ∀ p ∈ Block α S z j,
      0 ≤ S.density p ∧ S.density p ≤ 1 - η := by
    intro j _ p hp
    exact (hdb.2.2.1 p (Block_subset α S z j hp)).2
  have hmass : ∀ j ∈ Finset.range N,
      ∑ p ∈ Block α S z j, S.density p ≤ C :=
    fun j _ => Block_mass_le α S z η C hdb j
  have hp := hbound N (Block α S z) S.density hg hmass
  rw [block_product_eq α S z η C hdb N hN] at hp
  have hupper := sifted_le_main_add_remainder α S z hdb.1 N hN η C hdb 2
    (by decide)
  norm_num only at hupper
  have hpX := mul_le_mul_of_nonneg_left hp S.X_nonneg
  nlinarith only [hupper, hpX]

end Erdos821.PrelimLemmas

end
end

-- Source module Erdos821.Prelim.SievePolynomials
section
/-!
# Coefficient certificates for the block-sieve polynomials

Index the prime-set supports by their squarefree products. Both polynomials
have the same sign on their common support, so their difference also has
coefficients of absolute value at most one.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821.PrelimLemmas

def sieveCoefficient (T : Finset (Finset ℕ)) (d : ℕ) : ℝ :=
  if d ∈ T.image (fun s => ∏ p ∈ s, p) then (-1 : ℝ) ^ d.primeFactors.card else 0

theorem sieveCoefficient_abs_le (T : Finset (Finset ℕ)) (d : ℕ) :
    |sieveCoefficient T d| ≤ 1 := by
  unfold sieveCoefficient
  split_ifs <;> simp

theorem sieveCoefficient_sub_abs_le (T Q : Finset (Finset ℕ)) (hTQ : T ⊆ Q)
    (d : ℕ) : |sieveCoefficient T d - sieveCoefficient Q d| ≤ 1 := by
  have himage : T.image (fun s => ∏ p ∈ s, p) ⊆
      Q.image (fun s => ∏ p ∈ s, p) := Finset.image_subset_image hTQ
  by_cases hdT : d ∈ T.image (fun s => ∏ p ∈ s, p)
  · simp [sieveCoefficient, hdT, himage hdT]
  · by_cases hdQ : d ∈ Q.image (fun s => ∏ p ∈ s, p) <;>
      simp [sieveCoefficient, hdT, hdQ]

theorem sieveCoefficient_zero (α : Type) (S : Blueprint.SieveData α)
    (T : Finset (Finset ℕ)) (D : ℝ)
    (hlevel : T.image (fun s => ∏ p ∈ s, p) ⊆ S.products D)
    (d : ℕ) (hd : d ∉ S.products D) : sieveCoefficient T d = 0 := by
  have hout : d ∉ T.image (fun s => ∏ p ∈ s, p) := fun hm => hd (hlevel hm)
  simp [sieveCoefficient, hout]

/-- Reindex a supported polynomial through its prime-set support. -/
theorem sieveCoefficient_polynomial_eq (α : Type) (S : Blueprint.SieveData α)
    (T : Finset (Finset ℕ)) (D : ℝ)
    (hT : ∀ s ∈ T, s ⊆ S.primes)
    (hlevel : T.image (fun s => ∏ p ∈ s, p) ⊆ S.products D) (a : α) :
    S.polynomial D (sieveCoefficient T) a =
      ∑ s ∈ T.filter (· ⊆ badFinset α S a), (-1 : ℝ) ^ s.card := by
  have hpf : ∀ s ∈ T, (∏ p ∈ s, p).primeFactors = s :=
    fun s hs => primeFactors_prod_eq s (fun p hp => S.prime p (hT s hs hp))
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ↑T := by
    intro s hs t ht heq
    have h := congrArg Nat.primeFactors heq
    simpa only [hpf s hs, hpf t ht] using h
  have hrestrict : (∑ d ∈ T.image (fun s => ∏ p ∈ s, p),
      sieveCoefficient T d * S.monomial d a) = S.polynomial D (sieveCoefficient T) a := by
    apply Finset.sum_subset hlevel
    intro d _ hd
    simp [sieveCoefficient, hd]
  rw [← hrestrict, Finset.sum_image hinj, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have hmem : (∏ p ∈ s, p) ∈ T.image (fun s => ∏ p ∈ s, p) :=
    Finset.mem_image_of_mem _ hs
  have hiff : (∀ p ∈ s, S.bad p a) ↔ s ⊆ badFinset α S a := by
    constructor
    · intro hb p hp
      exact Finset.mem_filter.mpr ⟨hT s hs hp, hb p hp⟩
    · intro hb p hp
      exact (Finset.mem_filter.mp (hb hp)).2
  simp only [sieveCoefficient, if_pos hmem, hpf s hs, Blueprint.SieveData.monomial,
    hiff]
  split_ifs <;> simp

def upperPrimeSupport (α : Type) (S : Blueprint.SieveData α)
    (z : ℝ) (N h : ℕ) : Finset (Finset ℕ) :=
  Prelim.BlockSieve.SieveSupport ((Finset.range N).biUnion (Block α S z))
    (Finset.range N) (Block α S z) (fun j => (j + 1) * h)

def lowerPrimeSupport (α : Type) (S : Blueprint.SieveData α)
    (z : ℝ) (N h : ℕ) : Finset (Finset ℕ) :=
  SupportV ((Finset.range N).biUnion (Block α S z))
    (Finset.range N) (Block α S z) (fun j => (j + 1) * h)

theorem upper_polynomial_eq (α : Type) (S : Blueprint.SieveData α)
    (z η C : ℝ) (hdb : S.densityBounds z η C) (N : ℕ) (hN : Zscale z N < 2)
    (h : ℕ) (a : α) :
    S.polynomial (z ^ (4 * h + 2)) (sieveCoefficient (upperPrimeSupport α S z N h)) a =
      Prelim.BlockSieve.Uval (Finset.range N) (Block α S z)
        (fun j => (j + 1) * h) (badFinset α S a) := by
  rw [sieveCoefficient_polynomial_eq α S (upperPrimeSupport α S z N h)
    (z ^ (4 * h + 2))
    (fun s hs => support_subset_primes α S z N h s hs)
    (support_image_subset α S z hdb.1 N h _ rfl)]
  exact (Uval_eq_support_sum α S z hdb.1 N hN η C hdb h a).symm

theorem lower_polynomial_eq (α : Type) (S : Blueprint.SieveData α)
    (z η C : ℝ) (hdb : S.densityBounds z η C) (N : ℕ) (hN : Zscale z N < 2)
    (h : ℕ) (he : Even h) (a : α) :
    S.polynomial (z ^ (4 * h + 2)) (sieveCoefficient (lowerPrimeSupport α S z N h)) a =
      Prelim.BlockSieve.Vval (Finset.range N) (Block α S z)
        (fun j => (j + 1) * h) (badFinset α S a) := by
  rw [sieveCoefficient_polynomial_eq α S (lowerPrimeSupport α S z N h)
    (z ^ (4 * h + 2))
    (fun s hs => supportV_subset_primes α S z N h s hs)
    (supportV_image_subset α S z hdb.1 N h _ rfl)]
  exact (Vval_eq_supportV_sum α S z hdb.1 N hN η C hdb h he a).symm

/-- Exact coefficient, support and pointwise certificates of `eq:sieve-polynomials`. -/
theorem exists_sieve_polynomials (α : Type) (S : Blueprint.SieveData α)
    (z η C : ℝ) (hdb : S.densityBounds z η C) (h : ℕ) (he : Even h) :
    ∃ u v : ℕ → ℝ,
      (∀ d, |u d| ≤ 1 ∧ |v d| ≤ 1 ∧ |u d - v d| ≤ 1) ∧
      (∀ d, d ∉ S.products (z ^ (4 * h + 2)) → u d = 0 ∧ v d = 0) ∧
      ∀ a ∈ S.objects,
        let D := z ^ (4 * h + 2)
        let I : ℝ := if ∀ p ∈ S.primes, ¬ S.bad p a then 1 else 0
        S.polynomial D v a ≤ I ∧ I ≤ S.polynomial D u a ∧
          0 ≤ S.polynomial D u a ∧
          S.polynomial D u a - I ≤ S.polynomial D (fun d => u d - v d) a := by
  obtain ⟨N, hN⟩ := exists_Zscale_lt_two hdb.1
  let T := upperPrimeSupport α S z N h
  let Q := lowerPrimeSupport α S z N h
  have hTQ : T ⊆ Q := Finset.subset_union_left
  have hlevelT : T.image (fun s => ∏ p ∈ s, p) ⊆ S.products (z ^ (4 * h + 2)) :=
    support_image_subset α S z hdb.1 N h _ rfl
  have hlevelQ : Q.image (fun s => ∏ p ∈ s, p) ⊆ S.products (z ^ (4 * h + 2)) :=
    supportV_image_subset α S z hdb.1 N h _ rfl
  refine ⟨sieveCoefficient T, sieveCoefficient Q, ?_, ?_, ?_⟩
  · intro d
    exact ⟨sieveCoefficient_abs_le T d, sieveCoefficient_abs_le Q d,
      sieveCoefficient_sub_abs_le T Q hTQ d⟩
  · intro d hd
    exact ⟨sieveCoefficient_zero α S T _ hlevelT d hd,
      sieveCoefficient_zero α S Q _ hlevelQ d hd⟩
  · intro a _
    have hU := upper_polynomial_eq α S z η C hdb N hN h a
    have hV := lower_polynomial_eq α S z η C hdb N hN h he a
    have hdiff : S.polynomial (z ^ (4 * h + 2))
        (fun d => sieveCoefficient T d - sieveCoefficient Q d) a =
        S.polynomial (z ^ (4 * h + 2)) (sieveCoefficient T) a -
          S.polynomial (z ^ (4 * h + 2)) (sieveCoefficient Q) a := by
      simp only [Blueprint.SieveData.polynomial, sub_mul, Finset.sum_sub_distrib]
    have hiff : badFinset α S a = ∅ ↔ ∀ p ∈ S.primes, ¬ S.bad p a := by
      unfold badFinset
      exact Finset.filter_eq_empty_iff
    have hcov := badFinset_covered α S z hdb.1 N hN η C hdb a
    have heJ : ∀ j ∈ Finset.range N, Even ((j + 1) * h) := fun j _ => he.mul_left _
    dsimp only
    rw [hdiff, hU, hV]
    simp only [← hiff]
    exact ⟨Prelim.BlockSieve.Vval_le_avoid _ _ _ _ hcov heJ,
      Prelim.BlockSieve.Uval_ge_avoid _ _ _ _ hcov heJ,
      Prelim.BlockSieve.Uval_nonneg _ _ _ _ heJ,
      Prelim.BlockSieve.overcount_le_sub _ _ _ _ hcov heJ⟩

end Erdos821.PrelimLemmas

end
end

-- Source module Erdos821.Prelim.SieveBlockProof
section
/-! The complete block-sieve field of the P2 interface. -/

noncomputable section
attribute [local instance] Classical.propDecidable
open Finset
namespace Erdos821.PrelimLemmas

theorem sieve_product_nonneg (α : Type) (S : Blueprint.SieveData α)
    (z η C : ℝ) (hdb : S.densityBounds z η C) : 0 ≤ S.product := by
  apply Finset.prod_nonneg
  intro p hp
  have hη := hdb.2.1
  have hden := (hdb.2.2.1 p hp).2.2
  linarith

theorem sieve_remainderSum_nonneg (α : Type) (S : Blueprint.SieveData α)
    (D : ℝ) : 0 ≤ S.remainderSum D :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- `lem:sieve`, including both counting bounds and all polynomial certificates. -/
theorem blockSieve_proof : Blueprint.BlockSieve := by
  intro η C hη hC
  obtain ⟨K₁, hK₁, hupper⟩ := exists_sifted_upper_fixed η C hη hC.le
  obtain ⟨K₂, hK₂, h₀, herror⟩ := exists_sifted_error_bound η C hη hC.le
  let K := K₁ + K₂ + 1
  have hKpos : 0 < K := by dsimp [K]; linarith
  have hK1 : K₁ ≤ K := by dsimp [K]; linarith
  have hK2 : K₂ ≤ K := by dsimp [K]; linarith
  have hKunit : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K, hKpos, h₀, ?_⟩
  intro α S z hdb
  have hP := sieve_product_nonneg α S z η C hdb
  have hmain : 0 ≤ S.X * S.product := mul_nonneg S.X_nonneg hP
  constructor
  · have hu := hupper α S z hdb
    have hm := mul_le_mul_of_nonneg_right hK1 hmain
    have hr := mul_le_mul_of_nonneg_right hKunit
      (sieve_remainderSum_nonneg α S (z ^ (10 : ℕ)))
    nlinarith only [hu, hm, hr]
  · intro h hh he
    refine ⟨?_, exists_sieve_polynomials α S z η C hdb h he⟩
    have he₀ := herror α S z hdb h hh he
    have hm := mul_le_mul_of_nonneg_right hK2
      (mul_nonneg (Real.exp_pos (-(h : ℝ))).le hmain)
    have hr := mul_le_mul_of_nonneg_right hKunit
      (sieve_remainderSum_nonneg α S (z ^ (4 * h + 2)))
    nlinarith only [he₀, hm, hr]

example : Blueprint.BlockSieve := blockSieve_proof

end Erdos821.PrelimLemmas

end
end

-- Source module Erdos821.Prelim.Notation
section
namespace Erdos821
namespace Prelim
namespace Notation

open Finset Nat

/-- Largest prime factor, with `Pplus 1 = 1` (paper §1). For `0` we also
return `1`; the paper only uses positive integers. -/
noncomputable def Pplus (n : ℕ) : ℕ :=
  n.primeFactors.max.unbotD 1

/-- Least prime factor, with `Pminus 1 = ∞` (paper §1), represented as
`⊤ : WithTop ℕ`. For `0` we also return `⊤`. -/
noncomputable def Pminus (n : ℕ) : WithTop ℕ :=
  n.primeFactors.min

theorem Pplus_one : Pplus 1 = 1 := by
  simp [Pplus]

theorem Pminus_one : Pminus 1 = ⊤ := by
  simp [Pminus]

/-- The `max` behind `Pplus` is a genuine prime factor when `1 < n`. -/
theorem Pplus_max_eq {n : ℕ} (h1 : 1 < n) :
    ∃ b : ℕ, b ∈ n.primeFactors ∧ n.primeFactors.max = (↑b : WithBot ℕ) ∧
      Pplus n = b := by
  have h : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr h1
  obtain ⟨b, hb⟩ := Finset.max_of_nonempty h
  have hmem : b ∈ n.primeFactors := Finset.mem_of_max hb
  refine ⟨b, hmem, hb, ?_⟩
  simp [Pplus, hb]

theorem Pplus_mem {n : ℕ} (h1 : 1 < n) : Pplus n ∈ n.primeFactors := by
  obtain ⟨b, hmem, _, rfl⟩ := Pplus_max_eq h1
  exact hmem

theorem Pplus_prime {n : ℕ} (h1 : 1 < n) : Nat.Prime (Pplus n) :=
  Nat.prime_of_mem_primeFactors (Pplus_mem h1)

theorem Pplus_dvd {n : ℕ} (h1 : 1 < n) : Pplus n ∣ n :=
  Nat.dvd_of_mem_primeFactors (Pplus_mem h1)

theorem Pplus_max_coe {n : ℕ} (h1 : 1 < n) :
    (↑(Pplus n) : WithBot ℕ) = n.primeFactors.max := by
  obtain ⟨b, _, hb, hPb⟩ := Pplus_max_eq h1
  rw [hPb]
  exact hb.symm

theorem Pplus_ge_of_mem {n p : ℕ} (h1 : 1 < n) (hp : p ∈ n.primeFactors) :
    p ≤ Pplus n := by
  have hle : (↑p : WithBot ℕ) ≤ n.primeFactors.max := Finset.le_max hp
  rw [← Pplus_max_coe h1] at hle
  exact WithBot.coe_le_coe.mp hle

theorem Pplus_le_self {n : ℕ} (h1 : 1 < n) : Pplus n ≤ n :=
  Nat.le_of_mem_primeFactors (Pplus_mem h1)

theorem Pplus_prime_self {p : ℕ} (hp : p.Prime) : Pplus p = p := by
  have hset : p.primeFactors = {p} := hp.primeFactors
  simp [Pplus, hset]

theorem Pminus_prime_self {p : ℕ} (hp : p.Prime) :
    Pminus p = ((p : ℕ) : WithTop ℕ) := by
  have hset : p.primeFactors = {p} := hp.primeFactors
  simp [Pminus, hset]

theorem Pminus_min_eq {n : ℕ} (h1 : 1 < n) :
    ∃ m : ℕ, m ∈ n.primeFactors ∧ Pminus n = ((m : ℕ) : WithTop ℕ) := by
  have h : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr h1
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty h
  exact ⟨m, Finset.mem_of_min hm, hm⟩

theorem Pminus_le_of_mem {n p : ℕ} (_h1 : 1 < n) (hp : p ∈ n.primeFactors) :
    Pminus n ≤ ((p : ℕ) : WithTop ℕ) := by
  simp only [Pminus]
  exact Finset.min_le hp

theorem Pminus_lt_top {n : ℕ} (h1 : 1 < n) : Pminus n < ⊤ := by
  obtain ⟨m, _, hm⟩ := Pminus_min_eq h1
  rw [hm]
  exact WithTop.coe_lt_top _

/-- `y`-smooth (paper §1): every prime divisor is at most `y`. `1` is
vacuously smooth; this matches `Pplus(n) ≤ y` for `n > 1`. -/
def IsSmooth (y : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y

/-- Rough above `y` (paper §1): every prime divisor exceeds `y`. `1` is
vacuously rough; this matches `Pminus(n) > y` for `n > 1` with
`Pminus(1) = ∞`. -/
def IsRoughAbove (y : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → y < (p : ℝ)

theorem isSmooth_one (y : ℝ) : IsSmooth y 1 := by
  intro p hp hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd one_pos hdvd
  have heq : p = 1 := Nat.le_antisymm hle (Nat.Prime.one_le hp)
  rw [heq] at hp
  exact absurd hp Nat.not_prime_one

theorem isRoughAbove_one (y : ℝ) : IsRoughAbove y 1 := by
  intro p hp hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd one_pos hdvd
  have heq : p = 1 := Nat.le_antisymm hle (Nat.Prime.one_le hp)
  rw [heq] at hp
  exact absurd hp Nat.not_prime_one

theorem isSmooth_iff_forall_mem {y : ℝ} {n : ℕ} (hn : n ≠ 0) :
    IsSmooth y n ↔ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y := by
  constructor
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  · intro h p hp hdvd
    exact h p (hp.mem_primeFactors hdvd hn)

theorem isRoughAbove_iff_forall_mem {y : ℝ} {n : ℕ} (hn : n ≠ 0) :
    IsRoughAbove y n ↔ ∀ p ∈ n.primeFactors, y < (p : ℝ) := by
  constructor
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  · intro h p hp hdvd
    exact h p (hp.mem_primeFactors hdvd hn)

theorem isSmooth_iff_Pplus_le {y : ℝ} {n : ℕ} (h1 : 1 < n) :
    IsSmooth y n ↔ ((Pplus n : ℕ) : ℝ) ≤ y := by
  constructor
  · intro h
    exact h _ (Pplus_prime h1) (Pplus_dvd h1)
  · intro h p hp hdvd
    have hn : n ≠ 0 := by omega
    have hm : p ∈ n.primeFactors := hp.mem_primeFactors hdvd hn
    calc (p : ℝ) ≤ ((Pplus n : ℕ) : ℝ) :=
            by exact_mod_cast Pplus_ge_of_mem h1 hm
      _ ≤ y := h

theorem isRoughAbove_of_forall_mem {y : ℝ} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, y < (p : ℝ)) : IsRoughAbove y n :=
  (isRoughAbove_iff_forall_mem hn).mpr h

theorem forall_mem_of_isRoughAbove {y : ℝ} {n : ℕ} (hn : n ≠ 0)
    (h : IsRoughAbove y n) : ∀ p ∈ n.primeFactors, y < (p : ℝ) :=
  (isRoughAbove_iff_forall_mem hn).mp h

/-- Logarithmic scales (paper (eq:scales)): `L = log x`. -/
noncomputable def L (x : ℝ) : ℝ := Real.log x

/-- `T = log L` (paper (eq:scales)). -/
noncomputable def T (x : ℝ) : ℝ := Real.log (Real.log x)

/-- `W = exp √L` (paper (eq:scales)), the roughness cutoff. -/
noncomputable def W (x : ℝ) : ℝ := Real.exp (Real.sqrt (Real.log x))

theorem L_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < L x :=
  Real.log_pos hx

theorem L_gt_one_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) : 1 < L x := by
  have := Real.log_lt_log (Real.exp_pos 1) hx
  rwa [Real.log_exp] at this

theorem T_pos_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) : 0 < T x := by
  unfold T
  exact Real.log_pos (L_gt_one_of_exp_one_lt hx)

theorem W_pos (x : ℝ) : 0 < W x := Real.exp_pos _

theorem one_le_W_of_nonneg_log {x : ℝ} (hx : 0 ≤ Real.log x) : 1 ≤ W x := by
  unfold W
  have h : (0 : ℝ) ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have := Real.exp_le_exp.mpr h
  rwa [Real.exp_zero] at this

/-- Dyad of naturals `[Y, 2Y)` (paper §1). -/
def dyadNat (Y : ℕ) : Finset ℕ := Finset.Ico Y (2 * Y)

theorem mem_dyadNat {Y n : ℕ} : n ∈ dyadNat Y ↔ Y ≤ n ∧ n < 2 * Y := by
  simp [dyadNat]

/-- Dyad of reals `[Y, 2Y)` (paper §1). -/
def dyadReal (Y : ℝ) : Set ℝ := Set.Ico Y (2 * Y)

theorem mem_dyadReal {Y n : ℝ} : n ∈ dyadReal Y ↔ Y ≤ n ∧ n < 2 * Y := by
  rfl

/-- `n ≍ Y` (paper §1): bounded above and below by fixed positive multiples. -/
def IsAsymp (n Y : ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ c₁ * Y ≤ n ∧ n ≤ c₂ * Y

theorem isAsymp_refl_of_nonneg {n : ℝ} (_hn : 0 ≤ n) : IsAsymp n n :=
  ⟨1, 1, one_pos, one_pos, by rw [one_mul], by rw [one_mul]⟩

theorem isAsymp_symm_of_pos {n Y : ℝ} (hn : 0 < n)
    (h : IsAsymp n Y) : IsAsymp Y n := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hlo, hhi⟩ := h
  refine ⟨1 / c₂, 1 / c₁, by positivity, by positivity, ?_, ?_⟩
  · have h1 : n / c₂ ≤ Y := by
      rw [div_le_iff₀ hc₂]
      calc n ≤ c₂ * Y := hhi
        _ = Y * c₂ := by ring
    calc 1 / c₂ * n = n / c₂ := by ring
      _ ≤ Y := h1
  · have h2 : Y ≤ n / c₁ := by
      rw [le_div_iff₀ hc₁]
      calc Y * c₁ = c₁ * Y := by ring
        _ ≤ n := hlo
    calc Y ≤ n / c₁ := h2
      _ = 1 / c₁ * n := by ring

theorem isAsymp_trans {n Y Z : ℝ}
    (h1 : IsAsymp n Y) (h2 : IsAsymp Y Z) : IsAsymp n Z := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hlo1, hhi1⟩ := h1
  obtain ⟨d₁, d₂, hd₁, hd₂, hlo2, hhi2⟩ := h2
  refine ⟨c₁ * d₁, c₂ * d₂, mul_pos hc₁ hd₁, mul_pos hc₂ hd₂, ?_, ?_⟩
  · calc c₁ * d₁ * Z = c₁ * (d₁ * Z) := by ring
      _ ≤ c₁ * Y := by
          apply mul_le_mul_of_nonneg_left hlo2 hc₁.le
      _ ≤ n := hlo1
  · calc n ≤ c₂ * Y := hhi1
      _ ≤ c₂ * (d₂ * Z) := by
          apply mul_le_mul_of_nonneg_left hhi2 hc₂.le
      _ = c₂ * d₂ * Z := by ring

/-- `e(t) = exp(2π i t)` (paper §1). -/
noncomputable def addChar (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

theorem addChar_zero : addChar 0 = 1 := by
  simp [addChar]

theorem addChar_add (s t : ℝ) : addChar (s + t) = addChar s * addChar t := by
  simp only [addChar, Complex.ofReal_add, mul_add]
  rw [Complex.exp_add]

theorem addChar_ne_zero (t : ℝ) : addChar t ≠ 0 :=
  Complex.exp_ne_zero _

/-- Falling factorial `(z)_j = z(z-1)⋯(z-j+1)` with `(z)_0 = 1` (paper §1). -/
noncomputable def fallingFactorialℂ (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => fallingFactorialℂ z j * (z - (j : ℂ))

theorem fallingFactorialℂ_zero (z : ℂ) : fallingFactorialℂ z 0 = 1 := rfl

theorem fallingFactorialℂ_succ (z : ℂ) (j : ℕ) :
    fallingFactorialℂ z (j + 1) = fallingFactorialℂ z j * (z - (j : ℂ)) := rfl

/-- `ω(n)`: number of distinct prime factors (paper §1; group counts in §2
are built from `Nat.primeFactors`). Multiplicities do not increase it. -/
noncomputable def omega (n : ℕ) : ℕ := n.primeFactors.card

theorem omega_one : omega 1 = 0 := by
  simp [omega]

theorem omega_prime {p : ℕ} (hp : p.Prime) : omega p = 1 := by
  simp [omega, hp.primeFactors]

theorem omega_eq_zero_iff {n : ℕ} : omega n = 0 ↔ n = 0 ∨ n = 1 := by
  simp [omega, Nat.primeFactors_eq_empty]

/-- `τ(n)`: divisor function (paper §1). -/
noncomputable def tau (n : ℕ) : ℕ := n.divisors.card

theorem tau_one : tau 1 = 1 := by
  simp [tau]

theorem tau_zero : tau 0 = 0 := by
  simp [tau, Nat.divisors_zero]

/-- `φ` is Mathlib's `Nat.totient` (paper §1); record the alias. -/
theorem phi_def (n : ℕ) : Nat.totient n = Nat.totient n := rfl

/-- `μ` vanishes on non-squarefree `n` (paper §1); Mathlib's
`ArithmeticFunction.moebius`. -/
theorem mu_eq_zero_of_not_squarefree {n : ℕ} (h : ¬Squarefree n) :
    ArithmeticFunction.moebius n = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree h

end Notation
end Prelim
end Erdos821

end

-- Source module Erdos821.Prelim.Mertens
section
/-!
# Classical prime estimates I: Mertens (paper §1, `eq:mertens`)

The paper uses Mertens' estimates (citing Tao):
`∑_{p ≤ y} 1/p = log log y + O(1)` and
`∏_{p ≤ y} (1 - 1/p) ∼ e^{-γ_E} / log y`.

Both are already formalized in `PrimeNumberTheoremAnd.Erdos970.MertensClassical`
(Apache-2.0; also reused by OAI's `TwoPointCorrelations.primeReciprocalInput`):
* second theorem `Erdos970.Mertens.sum_prime_div_eq_log_log`;
* third theorem `Erdos970.Mertens.E₃.bound''` (with rate `E₃.bound'''`
  and identity `prod_one_minus_div_prime_eq`).

This file restates them in the paper's quantifiers and derives the two
consequences later sections need:
* one-sided reciprocal-sum bounds;
* the crude product bound `∏_{p ≤ y}(1 + 1/p) ≪ log y` used by the
  rough-sieve harmonic estimate (`eq:rough-sieve-harmonic`);
* two-sided product bounds `≍ 1/log` used by the sieve main terms (§6:
  `eq:proxy-denominator`, `eq:presieve-mass`).
-/

namespace Erdos821
namespace Prelim
namespace Mertens

open Finset Filter Asymptotics

/-- Prime reciprocal sum `∑_{p ≤ x} 1/p` (PNT/OAI convention). -/
noncomputable def primeRecipSum (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / (p : ℝ)

/-- Mertens product `∏_{p ≤ x}(1 - 1/p)` (PNT convention). -/
noncomputable def primeProd (x : ℝ) : ℝ :=
  ∏ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / (p : ℝ))

/-- Mertens' second theorem (paper `eq:mertens`, sum part), from PNT. -/
theorem mertens_second :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |primeRecipSum x - Real.log (Real.log x)| ≤ C := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.sum_prime_div_eq_log_log
  refine ⟨C, fun x hx => ?_⟩
  unfold primeRecipSum
  exact hC x hx

/-- Upper half of the reciprocal-sum estimate. -/
theorem mertens_upper :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      primeRecipSum x ≤ Real.log (Real.log x) + C := by
  obtain ⟨C, hC⟩ := mertens_second
  refine ⟨C, fun x hx => ?_⟩
  have h := (abs_le.mp (hC x hx)).2
  linarith

/-- Lower half of the reciprocal-sum estimate. -/
theorem mertens_lower :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.log (Real.log x) - C ≤ primeRecipSum x := by
  obtain ⟨C, hC⟩ := mertens_second
  refine ⟨C, fun x hx => ?_⟩
  have h := (abs_le.mp (hC x hx)).1
  linarith

/-- Mertens' third theorem (paper `eq:mertens`, product part), from PNT:
`∏_{p ≤ x}(1 - 1/p) ∼ e^{-γ} / log x`. -/
theorem mertens_third :
    (fun x : ℝ => primeProd x) ~[atTop]
      (fun x : ℝ => Real.exp (-Real.eulerMascheroniConstant) / Real.log x) :=
  Erdos970.Mertens.E₃.bound''

/-- Two-sided product bounds `≍ e^{-γ}/log` for large `x`, from PNT's
`E₃.abs_le` and `prod_one_minus_div_prime_eq`. Later sections evaluate
sieve main terms `V(W)`, `V(x^{b₁})` from this. -/
theorem mertens_product_bounds :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      Real.exp (-Real.eulerMascheroniConstant) / Real.exp 1 / Real.log x ≤
        primeProd x ∧
      primeProd x ≤
        Real.exp (-Real.eulerMascheroniConstant) * Real.exp 1 / Real.log x := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.E₃.abs_le
  -- Threshold where `C / log x ≤ 1`, so `|E₃ x| ≤ 1`.
  refine ⟨max 2 (Real.exp C), fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hexpC : Real.exp C ≤ x := le_trans (le_max_right _ _) hx
  have hlogx : (0 : ℝ) < Real.log x :=
    Real.log_pos (lt_of_lt_of_le one_lt_two hx2)
  have hE : |Erdos970.Mertens.E₃ x| ≤ 1 := by
    have h1 := hC x hx2
    have h2 : C / Real.log x ≤ 1 := by
      rw [div_le_one hlogx]
      have hll := Real.log_le_log (Real.exp_pos C) hexpC
      rwa [Real.log_exp] at hll
    exact le_trans h1 h2
  have hlo : (-1 : ℝ) ≤ Erdos970.Mertens.E₃ x := (abs_le.mp hE).1
  have hhi : Erdos970.Mertens.E₃ x ≤ 1 := (abs_le.mp hE).2
  have hexp_lo : Real.exp (-1 : ℝ) ≤ Real.exp (Erdos970.Mertens.E₃ x) :=
    Real.exp_le_exp.mpr hlo
  have hexp_hi : Real.exp (Erdos970.Mertens.E₃ x) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hhi
  have hident :=
    Erdos970.Mertens.prod_one_minus_div_prime_eq (show (1 : ℝ) < x by linarith)
  have hprod : primeProd x = Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp (Erdos970.Mertens.E₃ x) / Real.log x := by
    simp only [primeProd]
    exact hident
  rw [hprod]
  have hγ : (0 : ℝ) < Real.exp (-Real.eulerMascheroniConstant) := Real.exp_pos _
  have hexp1 : (0 : ℝ) < Real.exp (1 : ℝ) := Real.exp_pos _
  have hem1 : Real.exp (-1 : ℝ) = 1 / Real.exp 1 := by
    rw [Real.exp_neg, one_div]
  have h1div : (1 : ℝ) / Real.exp 1 ≤ Real.exp (Erdos970.Mertens.E₃ x) := by
    rw [← hem1]
    exact hexp_lo
  have hnum_lo : Real.exp (-Real.eulerMascheroniConstant) / Real.exp 1 ≤
      Real.exp (-Real.eulerMascheroniConstant) *
        Real.exp (Erdos970.Mertens.E₃ x) := by
    have h := mul_le_mul_of_nonneg_left h1div hγ.le
    rwa [mul_one_div] at h
  have hnum_hi : Real.exp (-Real.eulerMascheroniConstant) *
        Real.exp (Erdos970.Mertens.E₃ x) ≤
      Real.exp (-Real.eulerMascheroniConstant) * Real.exp 1 :=
    mul_le_mul_of_nonneg_left hexp_hi hγ.le
  have hLnn : (0 : ℝ) ≤ (Real.log x)⁻¹ := inv_nonneg.mpr hlogx.le
  have e1 : Real.exp (-Real.eulerMascheroniConstant) / Real.exp 1 /
      Real.log x =
      (Real.exp (-Real.eulerMascheroniConstant) / Real.exp 1) *
        (Real.log x)⁻¹ := div_eq_mul_inv _ _
  have e2 : Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp (Erdos970.Mertens.E₃ x) / Real.log x =
      (Real.exp (-Real.eulerMascheroniConstant) *
        Real.exp (Erdos970.Mertens.E₃ x)) * (Real.log x)⁻¹ :=
    div_eq_mul_inv _ _
  have e3 : Real.exp (-Real.eulerMascheroniConstant) * Real.exp 1 /
      Real.log x =
      (Real.exp (-Real.eulerMascheroniConstant) * Real.exp 1) *
        (Real.log x)⁻¹ := div_eq_mul_inv _ _
  constructor
  · rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hnum_lo hLnn
  · rw [e2, e3]
    exact mul_le_mul_of_nonneg_right hnum_hi hLnn

/-- Elementary step: `∏(1 + 1/p) ≤ exp(∑ 1/p)`, from `1 + t ≤ e^t`. -/
theorem one_add_product_le_exp (P : Finset ℕ) :
    ∏ p ∈ P, (1 + 1 / (p : ℝ)) ≤ Real.exp (∑ p ∈ P, 1 / (p : ℝ)) := by
  calc ∏ p ∈ P, (1 + 1 / (p : ℝ))
      ≤ ∏ p ∈ P, Real.exp (1 / (p : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro p _
          have hnn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith
        · intro p _
          have h := Real.add_one_le_exp (1 / (p : ℝ))
          linarith
    _ = Real.exp (∑ p ∈ P, 1 / (p : ℝ)) := (Real.exp_sum _ _).symm

/-- Crude product bound `∏_{p ≤ y}(1 + 1/p) ≤ C' log y`, for the
rough-sieve harmonic estimate (`eq:rough-sieve-harmonic`). -/
theorem mertens_one_add_upper :
    ∃ C' : ℝ, 0 < C' ∧ ∀ y : ℝ, 2 ≤ y →
      ∏ p ∈ Finset.Ioc 0 ⌊y⌋₊ with p.Prime, (1 + 1 / (p : ℝ)) ≤
        C' * Real.log y := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.sum_prime_div_eq_log_log
  refine ⟨Real.exp C, Real.exp_pos _, fun y hy => ?_⟩
  have h1y : (1 : ℝ) < y := by linarith
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos h1y
  have hsum : ∑ p ∈ Finset.Ioc 0 ⌊y⌋₊ with p.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log y) + C := by
    have h := (abs_le.mp (hC y hy)).2
    linarith
  calc ∏ p ∈ Finset.Ioc 0 ⌊y⌋₊ with p.Prime, (1 + 1 / (p : ℝ))
      ≤ Real.exp (∑ p ∈ Finset.Ioc 0 ⌊y⌋₊ with p.Prime, (1 : ℝ) / (p : ℝ)) :=
        one_add_product_le_exp _
    _ ≤ Real.exp (Real.log (Real.log y) + C) := Real.exp_le_exp.mpr hsum
    _ = Real.exp C * Real.log y := by
        rw [Real.exp_add, Real.exp_log hlog, mul_comm]

end Mertens
end Prelim
end Erdos821

end

-- Source module Erdos821.Prelim.PrimeInputs
section
namespace Erdos821
namespace Prelim
namespace PrimeInputs

export OAI.LargePrimeGaps (siegelWalfisz bombieriVinogradov
  multiplicative_large_sieve bilinear_multiplicative_large_sieve)

end PrimeInputs
end Prelim
end Erdos821

end

-- Source module Erdos821.Prelim
section


end
