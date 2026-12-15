module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU014
public import XU019
public import XU021
public import XU022
public import XUCommon

@[expose] public section

-- Source module Erdos821.P6Slot.SlotMultiplicity
section
noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P6Slot
open Erdos821.Blueprint

abbrev PureLists (D : BandData) (x : ℝ) (S : Finset (D.Slot x)) :=
  (s : S) → {p : ℕ // p ∈ D.band x s.val.1.val}

def pureListProduct (D : BandData) (x : ℝ) (S : Finset (D.Slot x))
    (z : PureLists D x S) : ℕ := ∏ s : S, (z s).val

/-- The same prime multiplicity/permutation argument needed for aQ also
bounds every partial pure-prime coefficient after a fixed allocation pattern.
The subset S carries labelled slots and may omit any number from each band.
This is §5, typeii-separated-coefficients, a_e and c_r. -/
def PureSlotMultiplicityTask : Prop :=
  ∀ D : BandData, D.Valid → ∀ᶠ x : ℝ in atTop,
    ∀ (S : Finset (D.Slot x)) (v : ℕ),
      ((Finset.univ.filter (fun z : PureLists D x S => pureListProduct D x S z = v)).card : ℝ) ≤
        (D.r₀.factorial : ℝ) ^ (D.last x + 1)

/-- Transporting a multiset occurrence along multiset equality preserves its value. -/
lemma coe_cast_multiset {α : Type*} [DecidableEq α] (m n : Multiset α) (h : m = n)
    (x : Multiset.ToType m) :
    ((Equiv.cast (congrArg Multiset.ToType h) x : Multiset.ToType n) : α) = (x : α) := by
  cases h
  rfl

/-- Equal finite multisets of tuple values are related by a permutation of positions. -/
lemma exists_perm_of_map_univ_eq {α : Type*} [DecidableEq α] {n : ℕ}
    {f g : Fin n → α}
    (h : (Finset.univ.val.map f) = (Finset.univ.val.map g)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, g i = f (σ i) := by
  classical
  let s : Multiset (Fin n) := Finset.univ.val
  let e₀ : Fin n ≃ s := {
    toFun := fun i => ⟨i, ⟨0, by simp [s]⟩⟩
    invFun := fun i => i.1
    left_inv := by intro i; rfl
    right_inv := by
      intro i
      cases i with
      | mk a ha =>
        dsimp
        have hc : Multiset.count a s = 1 := by simp [s]
        have hha : ha = ⟨0, by simp [hc]⟩ := by
          apply Fin.ext
          have hlt : (ha.val : ℕ) < 1 := by simpa [hc] using ha.isLt
          omega
        rw [hha]
        }
  have h' : s.map f = s.map g := h
  let ef : s ≃ s.map f := Multiset.mapEquiv s f
  let eg : s ≃ s.map g := Multiset.mapEquiv s g
  let castfg : s.map f ≃ s.map g := Equiv.cast (congrArg Multiset.ToType h')
  let e : s ≃ s := ef.trans (castfg.trans eg.symm)
  let ρ : Equiv.Perm (Fin n) := e₀.trans (e.trans e₀.symm)
  have hρ : ∀ i, g (ρ i) = f i := by
    intro i
    have heval : eg (e (e₀ i)) = castfg (ef (e₀ i)) := by
      simp [e, Equiv.trans_apply]
    have hcoe := congrArg (fun x : s.map g => (x : α)) heval
    have hrel : g ((e (e₀ i) : s) : Fin n) = f i := by
      calc
        g ((e (e₀ i) : s) : Fin n) = ((eg (e (e₀ i)) : s.map g) : α) := by
          simp [eg, Multiset.mapEquiv_apply]
        _ = ((castfg (ef (e₀ i)) : s.map g) : α) := hcoe
        _ = ((ef (e₀ i) : s.map f) : α) := coe_cast_multiset _ _ h' _
        _ = f i := by
          rw [Multiset.mapEquiv_apply]
          change f i = f i
          rfl
    change g (e₀.symm (e (e₀ i))) = f i
    change g ((e (e₀ i) : s).1) = f i
    exact hrel
  refine ⟨ρ.symm, ?_⟩
  intro i
  simpa using hρ (ρ.symm i)

/-- Prime tuples with equal products have the same value multiset. -/
lemma map_univ_eq_of_prime_prod_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, Nat.Prime (f i)) (hg : ∀ i, Nat.Prime (g i))
    (hprod : (∏ i, f i) = (∏ i, g i)) :
    Finset.univ.val.map f = Finset.univ.val.map g := by
  classical
  apply Multiset.ext.2
  intro p
  have hfac : (∏ i, f i).factorization p = (∏ i, g i).factorization p :=
    congrArg (fun n : ℕ => n.factorization p) hprod
  have hfprod : (∏ i, f i).factorization = ∑ i, (f i).factorization := by
    simpa using (Nat.factorization_prod (S := Finset.univ) (g := f) (by
      intro i hi
      exact (hf i).ne_zero))
  have hgprod : (∏ i, g i).factorization = ∑ i, (g i).factorization := by
    simpa using (Nat.factorization_prod (S := Finset.univ) (g := g) (by
      intro i hi
      exact (hg i).ne_zero))
  rw [hfprod, hgprod] at hfac
  have hcf : (Finset.univ.val.map f).count p =
      ∑ i : Fin n, if p = f i then 1 else 0 := by
    rw [Multiset.count_map]
    change (Finset.univ.filter (fun i : Fin n => p = f i)).card = _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hcg : (Finset.univ.val.map g).count p =
      ∑ i : Fin n, if p = g i then 1 else 0 := by
    rw [Multiset.count_map]
    change (Finset.univ.filter (fun i : Fin n => p = g i)).card = _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hfac' : ∑ i : Fin n, (f i).factorization p =
      ∑ i : Fin n, (g i).factorization p := by
    simpa only [Finsupp.finsetSum_apply] using hfac
  calc
    (Finset.univ.val.map f).count p = ∑ i : Fin n, if p = f i then 1 else 0 := hcf
    _ = ∑ i : Fin n, (f i).factorization p := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.Prime.factorization (hf i)]
      simp [Finsupp.single_apply, eq_comm]
    _ = ∑ i : Fin n, (g i).factorization p := hfac'
    _ = ∑ i : Fin n, if p = g i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.Prime.factorization (hg i)]
      simp [Finsupp.single_apply, eq_comm]
    _ = (Finset.univ.val.map g).count p := hcg.symm

lemma count_map_univ_eq_card_filter {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → α) (p : α) :
    (Finset.univ.val.map f).count p = (Finset.univ.filter (fun i => f i = p)).card := by
  rw [Multiset.count_map]
  congr 1
  ext i
  simp [eq_comm]

/-- The same count formula when the factors are primes, with some unit factors. -/
lemma factorization_prod_card_filter_one_or_prime {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ)
    (hf : ∀ i ∈ s, f i = 1 ∨ Nat.Prime (f i)) (p : ℕ) (hp : Nat.Prime p) :
    (∏ i ∈ s, f i).factorization p = (s.filter (fun i => f i = p)).card := by
  have hp' : (∏ i ∈ s, f i).factorization = ∑ i ∈ s, (f i).factorization := by
    apply Nat.factorization_prod
    intro i hi
    rcases hf i hi with h | h
    · rw [h]
      exact one_ne_zero
    · exact h.ne_zero
  calc
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, if p = f i then 1 else 0 := by
      rw [hp', Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rcases hf i hi with h1 | hq
      · rw [h1, Nat.factorization_one]
        simp [hp.ne_one]
      · rw [Nat.Prime.factorization hq]
        simp [Finsupp.single_apply, eq_comm]
    _ = (s.filter (fun i => f i = p)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp [eq_comm]

lemma map_univ_eq_of_one_or_prime_prod_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, f i = 1 ∨ Nat.Prime (f i))
    (hg : ∀ i, g i = 1 ∨ Nat.Prime (g i))
    (hprod : (∏ i, f i) = (∏ i, g i))
    (hones : (Finset.univ.filter (fun i : Fin n => f i = 1)).card =
      (Finset.univ.filter (fun i : Fin n => g i = 1)).card) :
    Finset.univ.val.map f = Finset.univ.val.map g := by
  classical
  apply Multiset.ext.2
  intro p
  have hcf := count_map_univ_eq_card_filter f p
  have hcg := count_map_univ_eq_card_filter g p
  by_cases hp : Nat.Prime p
  · have hprodF : (∏ i, f i).factorization p =
        (Finset.univ.filter (fun i : Fin n => f i = p)).card :=
      factorization_prod_card_filter_one_or_prime Finset.univ f
        (by intro i hi; exact hf i) p hp
    have hprodG : (∏ i, g i).factorization p =
        (Finset.univ.filter (fun i : Fin n => g i = p)).card :=
      factorization_prod_card_filter_one_or_prime Finset.univ g
        (by intro i hi; exact hg i) p hp
    calc
      (Finset.univ.val.map f).count p = (Finset.univ.filter (fun i => f i = p)).card := hcf
      _ = (∏ i, f i).factorization p := hprodF.symm
      _ = (∏ i, g i).factorization p := congrArg (fun n : ℕ => n.factorization p) hprod
      _ = (Finset.univ.filter (fun i => g i = p)).card := hprodG
      _ = (Finset.univ.val.map g).count p := hcg.symm
  · by_cases hp1 : p = 1
    · subst p
      calc
        (Finset.univ.val.map f).count 1 =
            (Finset.univ.filter (fun i : Fin n => f i = 1)).card := hcf
        _ = (Finset.univ.filter (fun i : Fin n => g i = 1)).card := hones
        _ = (Finset.univ.val.map g).count 1 := hcg.symm
    · have hzeroF : Finset.univ.filter (fun i : Fin n => f i = p) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
        constructor
        · intro hEq
          rcases hf i with hone | hprime
          · exact hp1 (hEq.symm.trans hone)
          · exact hp (hEq ▸ hprime)
        · intro hfalse
          exact False.elim hfalse
      have hzeroG : Finset.univ.filter (fun i : Fin n => g i = p) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
        constructor
        · intro hEq
          rcases hg i with hone | hprime
          · exact hp1 (hEq.symm.trans hone)
          · exact hp (hEq ▸ hprime)
        · intro hfalse
          exact False.elim hfalse
      rw [hcf, hcg, hzeroF, hzeroG]

/-- In a product of primes, the exponent of `p` is the number of factors equal to `p`. -/
lemma factorization_prod_card_filter {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (hf : ∀ i ∈ s, Nat.Prime (f i)) (p : ℕ) :
    (∏ i ∈ s, f i).factorization p = (s.filter (fun i => f i = p)).card := by
  have hp : (∏ i ∈ s, f i).factorization = ∑ i ∈ s, (f i).factorization := by
    exact Nat.factorization_prod (S := s) (g := f) (fun i hi => (hf i hi).ne_zero)
  calc
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, if p = f i then 1 else 0 := by
      rw [hp, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.Prime.factorization (hf i hi)]
      simp [Finsupp.single_apply, eq_comm]
    _ = (s.filter (fun i => f i = p)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp [eq_comm]

def exceptionSlot (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) : D.Slot x :=
  (⟨jstar, Nat.lt_succ_of_le hj⟩, ⟨0, hr⟩)

lemma slot_eq_exceptionSlot_iff (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (s : D.Slot x) :
    s = exceptionSlot D x jstar hj hr ↔ s.1.val = jstar ∧ s.2.val = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun t : D.Slot x => t.1.val) h,
      congrArg (fun t : D.Slot x => t.2.val) h⟩
  · rintro ⟨h₁, h₂⟩
    apply Prod.ext
    · exact Fin.ext h₁
    · exact Fin.ext h₂

def slotPureValue (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀)
    (z : D.Lists x jstar) (s : D.Slot x) : ℕ :=
  if s = exceptionSlot D x jstar hj hr then 1 else (z s).val

def bandPureValue (D : BandData) (x : ℝ) (jstar : ℕ)
    (z : D.Lists x jstar) (j : Fin (D.last x + 1)) (k : Fin D.r₀) : ℕ :=
  if j.val = jstar ∧ k.val = 0 then 1 else (z (j, k)).val

def bandPureProduct (D : BandData) (x : ℝ) (jstar : ℕ)
    (z : D.Lists x jstar) (j : Fin (D.last x + 1)) : ℕ :=
  ∏ k : Fin D.r₀, bandPureValue D x jstar z j k

lemma slot_value_prime (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (z : D.Lists x jstar) (s : D.Slot x)
    (hs : s ≠ exceptionSlot D x jstar hj hr) :
    (z s).val ∈ D.band x s.1.val ∧ Nat.Prime (z s).val := by
  have hbranch : ¬(s.1.val = jstar ∧ s.2.val = 0) := by
    intro h
    exact hs ((slot_eq_exceptionSlot_iff D x jstar hj hr s).2 h)
  have hv : (z s).val ∈ D.slotValues x jstar s := (z s).property
  simp only [BandData.slotValues, if_neg hbranch] at hv
  refine ⟨hv, ?_⟩
  have hv' : (z s).val ∈
      (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x s.1.val)⌉₊
        ⌊Real.exp (D.c₂ * D.scale x s.1.val)⌋₊).filter Nat.Prime := by
    simpa [BandData.band] using hv
  exact (Finset.mem_filter.mp hv').2

lemma slot_value_pos (D : BandData) (x : ℝ) (jstar : ℕ)
    (z : D.Lists x jstar) (s : D.Slot x) : 0 < (z s).val := by
  have hv : (z s).val ∈ D.slotValues x jstar s := (z s).property
  by_cases he : s.1.val = jstar ∧ s.2.val = 0
  · simp [BandData.slotValues, he] at hv
    have hvalR : (0 : ℝ) < (z s).val :=
      lt_of_lt_of_le (Real.exp_pos _) hv.1.1
    exact_mod_cast hvalR
  · simp [BandData.slotValues, he] at hv
    have hv' : (z s).val ∈
        (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x s.1.val)⌉₊
          ⌊Real.exp (D.c₂ * D.scale x s.1.val)⌋₊).filter Nat.Prime := by
      simpa [BandData.band] using hv
    exact (Finset.mem_filter.mp hv').2.pos

lemma bandPureValue_one_or_prime (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (z : D.Lists x jstar)
    (j : Fin (D.last x + 1)) (k : Fin D.r₀) :
    bandPureValue D x jstar z j k = 1 ∨
      Nat.Prime (bandPureValue D x jstar z j k) ∧
        bandPureValue D x jstar z j k ∈ D.band x j.val := by
  by_cases he : j.val = jstar ∧ k.val = 0
  · left
    simp [bandPureValue, he]
  · right
    have hs : (j, k) ≠ exceptionSlot D x jstar hj hr := by
      intro h
      exact he ((slot_eq_exceptionSlot_iff D x jstar hj hr (j, k)).1 h)
    obtain ⟨hmem, hp⟩ := slot_value_prime D x jstar hj hr z (j, k) hs
    exact ⟨by simpa [bandPureValue, he] using hp,
      by simpa [bandPureValue, he] using hmem⟩

def pureProduct (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (z : D.Lists x jstar) : ℕ :=
  ∏ s : D.Slot x, slotPureValue D x jstar hj hr z s

lemma pureProduct_eq_bandProducts (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (z : D.Lists x jstar) :
    pureProduct D x jstar hj hr z =
      ∏ j : Fin (D.last x + 1), bandPureProduct D x jstar z j := by
  classical
  have huniv : (Finset.univ : Finset (Fin (D.last x + 1) × Fin D.r₀)) =
      (Finset.univ : Finset (Fin (D.last x + 1))) ×ˢ
        (Finset.univ : Finset (Fin D.r₀)) := by
    ext s
    simp
  unfold pureProduct bandPureProduct slotPureValue bandPureValue
  rw [huniv, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro j hj'
  apply Finset.prod_congr rfl
  intro k hk'
  by_cases he : j.val = jstar ∧ k.val = 0
  · simp [slot_eq_exceptionSlot_iff D x jstar hj hr (j, k), he]
  · simp [slot_eq_exceptionSlot_iff D x jstar hj hr (j, k), he]

lemma listProduct_eq_pureProduct_mul (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (z : D.Lists x jstar) :
    D.listProduct z = pureProduct D x jstar hj hr z * (z (exceptionSlot D x jstar hj hr)).val := by
  classical
  let e := exceptionSlot D x jstar hj hr
  have he : e ∈ (Finset.univ : Finset (D.Slot x)) := Finset.mem_univ _
  have hpure : pureProduct D x jstar hj hr z =
      ∏ s ∈ (Finset.univ : Finset (D.Slot x)).erase e, (z s).val := by
    unfold pureProduct slotPureValue
    rw [← Finset.prod_erase (s := Finset.univ) (a := e)
      (f := fun s : D.Slot x => if s = e then 1 else (z s).val) (by simp)]
    apply Finset.prod_congr rfl
    intro s hs
    simp [Finset.mem_erase.mp hs]
  calc
    D.listProduct z =
        (∏ s ∈ (Finset.univ : Finset (D.Slot x)).erase e, (z s).val) * (z e).val := by
      simpa [BandData.listProduct] using
        (Finset.prod_erase_mul (Finset.univ : Finset (D.Slot x))
          (fun s => (z s).val) he).symm
    _ = pureProduct D x jstar hj hr z * (z e).val := by rw [← hpure]

lemma pureProduct_eq_of_listProduct_eq (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (z z' : D.Lists x jstar)
    (hprod : D.listProduct z = D.listProduct z')
    (he : (z (exceptionSlot D x jstar hj hr)).val =
      (z' (exceptionSlot D x jstar hj hr)).val) :
    pureProduct D x jstar hj hr z = pureProduct D x jstar hj hr z' := by
  have hz := listProduct_eq_pureProduct_mul D x jstar hj hr z
  have hz' := listProduct_eq_pureProduct_mul D x jstar hj hr z'
  rw [hz, hz'] at hprod
  rw [he] at hprod
  exact Nat.mul_right_cancel (slot_value_pos D x jstar z' (exceptionSlot D x jstar hj hr)) hprod

lemma bandPureProduct_ne_zero (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (z : D.Lists x jstar)
    (j : Fin (D.last x + 1)) : bandPureProduct D x jstar z j ≠ 0 := by
  unfold bandPureProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  rcases bandPureValue_one_or_prime D x jstar hj hr z j k with he | ⟨hp, _⟩
  · rw [he]
    exact one_ne_zero
  · exact hp.ne_zero

lemma bandPureFactorization_zero_of_not_mem (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (z : D.Lists x jstar)
    (j : Fin (D.last x + 1)) (p : ℕ) (hp : Nat.Prime p)
    (hnot : p ∉ D.band x j.val) :
    (bandPureProduct D x jstar z j).factorization p = 0 := by
  unfold bandPureProduct
  rw [factorization_prod_card_filter_one_or_prime (Finset.univ : Finset (Fin D.r₀))
    (bandPureValue D x jstar z j)
    (by
      intro k hk
      rcases bandPureValue_one_or_prime D x jstar hj hr z j k with hone | ⟨hprime, _⟩
      · exact Or.inl hone
      · exact Or.inr hprime) p hp]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  rcases Finset.mem_filter.mp hk with ⟨_, heq⟩
  rcases bandPureValue_one_or_prime D x jstar hj hr z j k with hone | ⟨_, hmem⟩
  · exact hp.ne_one (heq.symm.trans hone)
  · exact hnot (heq ▸ hmem)

lemma bandPureFactorization_formula (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀) (z : D.Lists x jstar) (p : ℕ) :
    (pureProduct D x jstar hj hr z).factorization p =
      ∑ j : Fin (D.last x + 1), (bandPureProduct D x jstar z j).factorization p := by
  have hfac : (∏ j : Fin (D.last x + 1), bandPureProduct D x jstar z j).factorization =
      ∑ j : Fin (D.last x + 1), (bandPureProduct D x jstar z j).factorization := by
    apply Nat.factorization_prod
    intro j hj'
    exact bandPureProduct_ne_zero D x jstar hj hr z j
  calc
    (pureProduct D x jstar hj hr z).factorization p =
        (∏ j : Fin (D.last x + 1), bandPureProduct D x jstar z j).factorization p := by
      rw [pureProduct_eq_bandProducts D x jstar hj hr z]
    _ = ∑ j : Fin (D.last x + 1), (bandPureProduct D x jstar z j).factorization p := by
      rw [hfac, Finsupp.finsetSum_apply]

lemma bandPureProduct_eq_of_pureProduct_eq (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀)
    (hdisj : ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
      Disjoint (D.band x i) (D.band x j))
    (z z' : D.Lists x jstar) (hprod : pureProduct D x jstar hj hr z =
      pureProduct D x jstar hj hr z') (j : Fin (D.last x + 1)) :
    bandPureProduct D x jstar z j = bandPureProduct D x jstar z' j := by
  apply Nat.factorization_inj (bandPureProduct_ne_zero D x jstar hj hr z j)
    (bandPureProduct_ne_zero D x jstar hj hr z' j)
  ext p
  have hglobal : (pureProduct D x jstar hj hr z).factorization p =
      (pureProduct D x jstar hj hr z').factorization p :=
    congrArg (fun n : ℕ => n.factorization p) hprod
  by_cases hp : Nat.Prime p
  · by_cases hmem : p ∈ D.band x j.val
    · have hsum (w : D.Lists x jstar) :
        (∑ i : Fin (D.last x + 1), (bandPureProduct D x jstar w i).factorization p) =
          (bandPureProduct D x jstar w j).factorization p := by
        exact Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i hi hne => by
          have hne' : i.val ≠ j.val := by
            intro heq
            exact hne (Fin.ext heq)
          have hji : Disjoint (D.band x i.val) (D.band x j.val) :=
            hdisj i.val (Nat.le_of_lt_succ i.isLt) j.val (Nat.le_of_lt_succ j.isLt) hne'
          apply bandPureFactorization_zero_of_not_mem D x jstar hj hr w i p hp
          intro hpi
          exact (Finset.disjoint_left.mp hji) hpi hmem)
      rw [bandPureFactorization_formula D x jstar hj hr z p,
        bandPureFactorization_formula D x jstar hj hr z' p, hsum z, hsum z'] at hglobal
      exact hglobal
    · rw [bandPureFactorization_zero_of_not_mem D x jstar hj hr z j p hp hmem,
        bandPureFactorization_zero_of_not_mem D x jstar hj hr z' j p hp hmem]
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

lemma bandValues_multiset_eq (D : BandData) (x : ℝ) (jstar : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀)
    (hdisj : ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
      Disjoint (D.band x i) (D.band x j))
    (z z' : D.Lists x jstar)
    (hproduct : D.listProduct z = D.listProduct z')
    (he : (z (exceptionSlot D x jstar hj hr)).val =
      (z' (exceptionSlot D x jstar hj hr)).val)
    (j : Fin (D.last x + 1)) :
    Finset.univ.val.map (fun k : Fin D.r₀ => (z (j, k)).val) =
      Finset.univ.val.map (fun k : Fin D.r₀ => (z' (j, k)).val) := by
  classical
  have hpure := pureProduct_eq_of_listProduct_eq D x jstar hj hr z z' hproduct he
  have hbandProduct := bandPureProduct_eq_of_pureProduct_eq D x jstar hj hr hdisj
    z z' hpure j
  have honeSets :
      (Finset.univ : Finset (Fin D.r₀)).filter
        (fun k => bandPureValue D x jstar z j k = 1) =
      (Finset.univ : Finset (Fin D.r₀)).filter
        (fun k => bandPureValue D x jstar z' j k = 1) := by
    ext k
    by_cases hk : j.val = jstar ∧ k.val = 0
    · simp [bandPureValue, hk]
    · have hs : (j, k) ≠ exceptionSlot D x jstar hj hr := by
        intro h
        exact hk ((slot_eq_exceptionSlot_iff D x jstar hj hr (j, k)).1 h)
      obtain ⟨_, hp⟩ := slot_value_prime D x jstar hj hr z (j, k) hs
      obtain ⟨_, hp'⟩ := slot_value_prime D x jstar hj hr z' (j, k) hs
      simp [bandPureValue, hk, hp.ne_one, hp'.ne_one]
  have hones := congrArg Finset.card honeSets
  have hpureMultiset := map_univ_eq_of_one_or_prime_prod_eq
    (f := bandPureValue D x jstar z j) (g := bandPureValue D x jstar z' j)
    (by
      intro k
      rcases bandPureValue_one_or_prime D x jstar hj hr z j k with hone | ⟨hp, _⟩
      · exact Or.inl hone
      · exact Or.inr hp)
    (by
      intro k
      rcases bandPureValue_one_or_prime D x jstar hj hr z' j k with hone | ⟨hp, _⟩
      · exact Or.inl hone
      · exact Or.inr hp)
    hbandProduct hones
  let repair : ℕ → ℕ := fun n => if n = 1 then (z (exceptionSlot D x jstar hj hr)).val else n
  have hrepairZ : ∀ k : Fin D.r₀,
      repair (bandPureValue D x jstar z j k) = (z (j, k)).val := by
    intro k
    by_cases hk : j.val = jstar ∧ k.val = 0
    · have hslot := (slot_eq_exceptionSlot_iff D x jstar hj hr (j, k)).2 hk
      simp [repair, bandPureValue, hk]
      rw [← hslot]
    · have hs : (j, k) ≠ exceptionSlot D x jstar hj hr := by
        intro h
        exact hk ((slot_eq_exceptionSlot_iff D x jstar hj hr (j, k)).1 h)
      obtain ⟨_, hp⟩ := slot_value_prime D x jstar hj hr z (j, k) hs
      simp [repair, bandPureValue, hk, hp.ne_one]
  have hrepairZ' : ∀ k : Fin D.r₀,
      repair (bandPureValue D x jstar z' j k) = (z' (j, k)).val := by
    intro k
    by_cases hk : j.val = jstar ∧ k.val = 0
    · have hslot := (slot_eq_exceptionSlot_iff D x jstar hj hr (j, k)).2 hk
      simp [repair, bandPureValue, hk]
      rw [hslot, he]
    · have hs : (j, k) ≠ exceptionSlot D x jstar hj hr := by
        intro h
        exact hk ((slot_eq_exceptionSlot_iff D x jstar hj hr (j, k)).1 h)
      obtain ⟨_, hp⟩ := slot_value_prime D x jstar hj hr z' (j, k) hs
      simp [repair, bandPureValue, hk, hp.ne_one]
  have hmapRepair (w : D.Lists x jstar) (hrepair : ∀ k,
      repair (bandPureValue D x jstar w j k) = (w (j, k)).val) :
      Finset.univ.val.map (fun k : Fin D.r₀ => (w (j, k)).val) =
        (Finset.univ.val.map (fun k : Fin D.r₀ => bandPureValue D x jstar w j k)).map repair := by
    calc
      Finset.univ.val.map (fun k : Fin D.r₀ => (w (j, k)).val) =
          Finset.univ.val.map (repair ∘ fun k : Fin D.r₀ => bandPureValue D x jstar w j k) := by
        apply Multiset.map_congr rfl
        intro k hk
        exact (hrepair k).symm
      _ = (Finset.univ.val.map (fun k : Fin D.r₀ => bandPureValue D x jstar w j k)).map repair := by
        rw [Multiset.map_map]
  calc
    Finset.univ.val.map (fun k : Fin D.r₀ => (z (j, k)).val) =
        (Finset.univ.val.map (fun k : Fin D.r₀ => bandPureValue D x jstar z j k)).map repair :=
      hmapRepair z hrepairZ
    _ = (Finset.univ.val.map (fun k : Fin D.r₀ => bandPureValue D x jstar z' j k)).map repair :=
      congrArg (Multiset.map repair) hpureMultiset
    _ = Finset.univ.val.map (fun k : Fin D.r₀ => (z' (j, k)).val) :=
      (hmapRepair z' hrepairZ').symm

def bandTuple (D : BandData) (x : ℝ) (jstar : ℕ)
    (z : D.Lists x jstar) (j : Fin (D.last x + 1)) : Fin D.r₀ → ℕ :=
  fun k => (z (j, k)).val

lemma list_fiber_card_le_factorial_pow (D : BandData) (x : ℝ) (jstar v e : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀)
    (hdisj : ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
      Disjoint (D.band x i) (D.band x j)) :
    Fintype.card {z : D.Lists x jstar //
      D.listProduct z = v ∧ (z (exceptionSlot D x jstar hj hr)).val = e} ≤
        (D.r₀.factorial) ^ (D.last x + 1) := by
  classical
  let Fiber := {z : D.Lists x jstar //
    D.listProduct z = v ∧ (z (exceptionSlot D x jstar hj hr)).val = e}
  by_cases hne : Nonempty Fiber
  · let base : Fiber := Classical.choice hne
    let encode : Fiber → (∀ j : Fin (D.last x + 1), Equiv.Perm (Fin D.r₀)) := fun w j =>
      Classical.choose (exists_perm_of_map_univ_eq
        (f := bandTuple D x jstar base.val j) (g := bandTuple D x jstar w.val j)
        (bandValues_multiset_eq D x jstar hj hr hdisj base.val w.val
          (base.property.1.trans w.property.1.symm)
          (base.property.2.trans w.property.2.symm) j))
    have hspec (w : Fiber) (j : Fin (D.last x + 1)) (k : Fin D.r₀) :
        bandTuple D x jstar w.val j k = bandTuple D x jstar base.val j (encode w j k) :=
      Classical.choose_spec (exists_perm_of_map_univ_eq
        (f := bandTuple D x jstar base.val j) (g := bandTuple D x jstar w.val j)
        (bandValues_multiset_eq D x jstar hj hr hdisj base.val w.val
          (base.property.1.trans w.property.1.symm)
          (base.property.2.trans w.property.2.symm) j)) k
    have hencode : Function.Injective encode := by
      intro w w' h
      apply Subtype.ext
      funext s
      rcases s with ⟨j, k⟩
      apply Subtype.ext
      have hperm : encode w j k = encode w' j k := by
        exact congrArg (fun σ : Equiv.Perm (Fin D.r₀) => σ k) (congrFun h j)
      calc
        (w.val (j, k)).val = (base.val (j, encode w j k)).val := hspec w j k
        _ = (base.val (j, encode w' j k)).val := by rw [hperm]
        _ = (w'.val (j, k)).val := (hspec w' j k).symm
    have hcardPi : Fintype.card (∀ j : Fin (D.last x + 1), Equiv.Perm (Fin D.r₀)) =
        (D.r₀.factorial) ^ (D.last x + 1) := by
      simp [Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
    calc
      Fintype.card Fiber ≤
          Fintype.card (∀ j : Fin (D.last x + 1), Equiv.Perm (Fin D.r₀)) :=
        Fintype.card_le_of_injective encode hencode
      _ = (D.r₀.factorial) ^ (D.last x + 1) := hcardPi
  · letI : IsEmpty Fiber := not_nonempty_iff.mp hne
    simp [Fiber]

lemma list_product_pos (D : BandData) (x : ℝ) (jstar : ℕ)
    (z : D.Lists x jstar) : 0 < D.listProduct z := by
  unfold BandData.listProduct
  apply Finset.prod_pos
  intro s hs
  exact slot_value_pos D x jstar z s

lemma list_card_le_divisor_card_mul_factorial (D : BandData) (x : ℝ) (jstar v : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀)
    (hdisj : ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
      Disjoint (D.band x i) (D.band x j)) :
    (Finset.univ.filter (fun z : D.Lists x jstar => D.listProduct z = v)).card ≤
      v.divisors.card * (D.r₀.factorial) ^ (D.last x + 1) := by
  classical
  let S : Finset (D.Lists x jstar) :=
    Finset.univ.filter (fun z => D.listProduct z = v)
  let exceptionalValue : D.Lists x jstar → ℕ :=
    fun z => (z (exceptionSlot D x jstar hj hr)).val
  let F : ℕ := (D.r₀.factorial) ^ (D.last x + 1)
  have hmaps : ∀ z ∈ S, exceptionalValue z ∈ v.divisors := by
    intro z hz
    have hprod : D.listProduct z = v := (Finset.mem_filter.mp hz).2
    have hvpos : 0 < v := by rw [← hprod]; exact list_product_pos D x jstar z
    have hediv : exceptionalValue z ∣ v := by
      refine ⟨pureProduct D x jstar hj hr z, ?_⟩
      calc
        v = D.listProduct z := hprod.symm
        _ = pureProduct D x jstar hj hr z * exceptionalValue z :=
          listProduct_eq_pureProduct_mul D x jstar hj hr z
        _ = exceptionalValue z * pureProduct D x jstar hj hr z := Nat.mul_comm _ _
    exact Nat.mem_divisors.mpr ⟨hediv, hvpos.ne'⟩
  have hfibers : ∀ e ∈ v.divisors,
      (S.filter (fun z => exceptionalValue z = e)).card ≤ F := by
    intro e he
    let Fs : Finset (D.Lists x jstar) := S.filter (fun z => exceptionalValue z = e)
    let Fiber := {z : D.Lists x jstar //
      D.listProduct z = v ∧ exceptionalValue z = e}
    have hcard : Fintype.card Fiber = Fs.card := by
      apply Fintype.card_of_subtype Fs
      intro z
      simp [Fs, S, and_comm]
    calc
      (S.filter (fun z => exceptionalValue z = e)).card = Fs.card := by rfl
      _ = Fintype.card Fiber := hcard.symm
      _ ≤ F := list_fiber_card_le_factorial_pow D x jstar v e hj hr hdisj
  calc
    S.card ≤ F * v.divisors.card :=
      Finset.card_le_mul_card_image_of_maps_to hmaps F hfibers
    _ = v.divisors.card * F := Nat.mul_comm _ _

theorem slotMultiplicityTask_proof : Erdos821.S56Core.SlotMultiplicityTask := by
  intro D hD jstar
  rcases hD with ⟨hr0, hc1, hc12, hs', hratio, hdelta, hroom, hlast,
    cmin, cmax, hcmin, hcmax, hgood⟩
  have hr : 0 < D.r₀ := Nat.succ_le_iff.mp hr0
  have hlastEvent : ∀ᶠ x : ℝ in atTop, jstar ≤ D.last x :=
    (Filter.tendsto_atTop.1 hlast) jstar
  have hdisjEvent : ∀ᶠ x : ℝ in atTop,
      ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
        Disjoint (D.band x i) (D.band x j) := by
    filter_upwards [hgood] with x hx
    rcases hx with ⟨_, _, _, hdisj, _⟩
    exact hdisj
  filter_upwards [hlastEvent, hdisjEvent] with x hxlast hxdisj
  intro v
  have hcount := list_card_le_divisor_card_mul_factorial D x jstar v hxlast hr hxdisj
  let S : Finset (D.Lists x jstar) :=
    Finset.univ.filter (fun z => D.listProduct z = v)
  have hcountR : (S.card : ℝ) ≤
      (v.divisors.card : ℝ) * (D.r₀.factorial : ℝ) ^ (D.last x + 1) := by
    exact_mod_cast hcount
  let d : ℝ := (D.r₀.factorial : ℝ) ^ (D.last x + 1)
  have hd : 0 < d := by positivity
  have hmul : d⁻¹ * (S.card : ℝ) ≤ d⁻¹ * ((v.divisors.card : ℝ) * d) :=
    mul_le_mul_of_nonneg_left hcountR (inv_nonneg.mpr hd.le)
  have hrhs : d⁻¹ * ((v.divisors.card : ℝ) * d) = (v.divisors.card : ℝ) := by
    field_simp [hd.ne']
  calc
    D.aQ x jstar v = d⁻¹ * (S.card : ℝ) := by
      simp [BandData.aQ, S, d]
    _ ≤ d⁻¹ * ((v.divisors.card : ℝ) * d) := hmul
    _ = (v.divisors.card : ℝ) := hrhs

def pureBandValue (D : BandData) (x : ℝ) (S : Finset (D.Slot x))
    (z : PureLists D x S) (j : Fin (D.last x + 1)) (k : Fin D.r₀) : ℕ :=
  if h : (j, k) ∈ S then (z ⟨(j, k), h⟩).val else 1

def pureBandProduct (D : BandData) (x : ℝ) (S : Finset (D.Slot x))
    (z : PureLists D x S) (j : Fin (D.last x + 1)) : ℕ :=
  ∏ k : Fin D.r₀, pureBandValue D x S z j k

lemma pureListProduct_eq_bandProducts (D : BandData) (x : ℝ)
    (S : Finset (D.Slot x)) (z : PureLists D x S) :
    pureListProduct D x S z =
      ∏ j : Fin (D.last x + 1), pureBandProduct D x S z j := by
  classical
  have hslots : pureListProduct D x S z =
      ∏ s : D.Slot x, pureBandValue D x S z s.1 s.2 := by
    simpa [pureListProduct, pureBandValue, Finset.univ_eq_attach] using
      (Finset.prod_attach_eq_prod_dite S (fun s => (z s).val))
  have huniv : (Finset.univ : Finset (D.Slot x)) =
      (Finset.univ : Finset (Fin (D.last x + 1))) ×ˢ
        (Finset.univ : Finset (Fin D.r₀)) := by
    ext s
    simp [BandData.Slot]
  calc
    pureListProduct D x S z =
        ∏ s ∈ (Finset.univ : Finset (D.Slot x)),
          pureBandValue D x S z s.1 s.2 := by simpa using hslots
    _ = ∏ j : Fin (D.last x + 1), ∏ k : Fin D.r₀,
          pureBandValue D x S z j k := by
      rw [huniv, Finset.prod_product]
    _ = ∏ j : Fin (D.last x + 1), pureBandProduct D x S z j := by
      rfl

lemma pureBandValue_one_or_prime (D : BandData) (x : ℝ)
    (S : Finset (D.Slot x)) (z : PureLists D x S)
    (j : Fin (D.last x + 1)) (k : Fin D.r₀) :
    pureBandValue D x S z j k = 1 ∨
      Nat.Prime (pureBandValue D x S z j k) ∧
        pureBandValue D x S z j k ∈ D.band x j.val := by
  classical
  by_cases hs : (j, k) ∈ S
  · right
    have hv : (z ⟨(j, k), hs⟩).val ∈ D.band x j.val := by
      simpa using (z ⟨(j, k), hs⟩).property
    have hv' : (z ⟨(j, k), hs⟩).val ∈
        (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x j.val)⌉₊
          ⌊Real.exp (D.c₂ * D.scale x j.val)⌋₊).filter Nat.Prime := by
      simpa [BandData.band] using hv
    have hp := (Finset.mem_filter.mp hv').2
    exact ⟨by simpa [pureBandValue, hs] using hp,
      by simpa [pureBandValue, hs] using hv⟩
  · left
    simp [pureBandValue, hs]

lemma pureBandProduct_ne_zero (D : BandData) (x : ℝ)
    (S : Finset (D.Slot x)) (z : PureLists D x S)
    (j : Fin (D.last x + 1)) : pureBandProduct D x S z j ≠ 0 := by
  unfold pureBandProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  rcases pureBandValue_one_or_prime D x S z j k with hone | ⟨hp, _⟩
  · rw [hone]
    exact one_ne_zero
  · exact hp.ne_zero

lemma pureBandFactorization_zero_of_not_mem (D : BandData) (x : ℝ)
    (S : Finset (D.Slot x)) (z : PureLists D x S)
    (j : Fin (D.last x + 1)) (p : ℕ) (hp : Nat.Prime p)
    (hnot : p ∉ D.band x j.val) :
    (pureBandProduct D x S z j).factorization p = 0 := by
  unfold pureBandProduct
  rw [factorization_prod_card_filter_one_or_prime (Finset.univ : Finset (Fin D.r₀))
    (pureBandValue D x S z j)
    (by
      intro k hk
      rcases pureBandValue_one_or_prime D x S z j k with hone | ⟨hprime, _⟩
      · exact Or.inl hone
      · exact Or.inr hprime) p hp]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  rcases Finset.mem_filter.mp hk with ⟨_, heq⟩
  rcases pureBandValue_one_or_prime D x S z j k with hone | ⟨_, hmem⟩
  · exact hp.ne_one (heq.symm.trans hone)
  · exact hnot (heq ▸ hmem)

lemma pureBandFactorization_formula (D : BandData) (x : ℝ)
    (S : Finset (D.Slot x)) (z : PureLists D x S) (p : ℕ) :
    (pureListProduct D x S z).factorization p =
      ∑ j : Fin (D.last x + 1), (pureBandProduct D x S z j).factorization p := by
  have hfac : (∏ j : Fin (D.last x + 1), pureBandProduct D x S z j).factorization =
      ∑ j : Fin (D.last x + 1), (pureBandProduct D x S z j).factorization := by
    apply Nat.factorization_prod
    intro j hj
    exact pureBandProduct_ne_zero D x S z j
  calc
    (pureListProduct D x S z).factorization p =
        (∏ j : Fin (D.last x + 1), pureBandProduct D x S z j).factorization p := by
      rw [pureListProduct_eq_bandProducts]
    _ = ∑ j : Fin (D.last x + 1), (pureBandProduct D x S z j).factorization p := by
      rw [hfac, Finsupp.finsetSum_apply]

lemma pureBandProduct_eq_of_pureListProduct_eq (D : BandData) (x : ℝ)
    (S : Finset (D.Slot x))
    (hdisj : ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
      Disjoint (D.band x i) (D.band x j))
    (z z' : PureLists D x S)
    (hprod : pureListProduct D x S z = pureListProduct D x S z')
    (j : Fin (D.last x + 1)) :
    pureBandProduct D x S z j = pureBandProduct D x S z' j := by
  apply Nat.factorization_inj (pureBandProduct_ne_zero D x S z j)
    (pureBandProduct_ne_zero D x S z' j)
  ext p
  have hglobal : (pureListProduct D x S z).factorization p =
      (pureListProduct D x S z').factorization p :=
    congrArg (fun n : ℕ => n.factorization p) hprod
  by_cases hp : Nat.Prime p
  · by_cases hmem : p ∈ D.band x j.val
    · have hsum (w : PureLists D x S) :
        (∑ i : Fin (D.last x + 1), (pureBandProduct D x S w i).factorization p) =
          (pureBandProduct D x S w j).factorization p := by
        exact Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i hi hne => by
          have hne' : i.val ≠ j.val := by
            intro heq
            exact hne (Fin.ext heq)
          have hji : Disjoint (D.band x i.val) (D.band x j.val) :=
            hdisj i.val (Nat.le_of_lt_succ i.isLt) j.val (Nat.le_of_lt_succ j.isLt) hne'
          apply pureBandFactorization_zero_of_not_mem D x S w i p hp
          intro hpi
          exact (Finset.disjoint_left.mp hji) hpi hmem)
      rw [pureBandFactorization_formula D x S z p,
        pureBandFactorization_formula D x S z' p, hsum z, hsum z'] at hglobal
      exact hglobal
    · rw [pureBandFactorization_zero_of_not_mem D x S z j p hp hmem,
        pureBandFactorization_zero_of_not_mem D x S z' j p hp hmem]
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

lemma pureBandValues_multiset_eq (D : BandData) (x : ℝ)
    (S : Finset (D.Slot x))
    (hdisj : ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
      Disjoint (D.band x i) (D.band x j))
    (z z' : PureLists D x S)
    (hproduct : pureListProduct D x S z = pureListProduct D x S z')
    (j : Fin (D.last x + 1)) :
    Finset.univ.val.map (fun k : Fin D.r₀ => pureBandValue D x S z j k) =
      Finset.univ.val.map (fun k : Fin D.r₀ => pureBandValue D x S z' j k) := by
  classical
  have hbandProduct := pureBandProduct_eq_of_pureListProduct_eq D x S hdisj
    z z' hproduct j
  have honeSets :
      (Finset.univ : Finset (Fin D.r₀)).filter
        (fun k => pureBandValue D x S z j k = 1) =
      (Finset.univ : Finset (Fin D.r₀)).filter
        (fun k => pureBandValue D x S z' j k = 1) := by
    ext k
    by_cases hs : (j, k) ∈ S
    · have hp : Nat.Prime (z ⟨(j, k), hs⟩).val := by
        have hv : (z ⟨(j, k), hs⟩).val ∈ D.band x j.val := by
          simpa using (z ⟨(j, k), hs⟩).property
        have hv' : (z ⟨(j, k), hs⟩).val ∈
            (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x j.val)⌉₊
              ⌊Real.exp (D.c₂ * D.scale x j.val)⌋₊).filter Nat.Prime := by
          simpa [BandData.band] using hv
        exact (Finset.mem_filter.mp hv').2
      have hp' : Nat.Prime (z' ⟨(j, k), hs⟩).val := by
        have hv : (z' ⟨(j, k), hs⟩).val ∈ D.band x j.val := by
          simpa using (z' ⟨(j, k), hs⟩).property
        have hv' : (z' ⟨(j, k), hs⟩).val ∈
            (Finset.Icc ⌈Real.exp (D.c₁ * D.scale x j.val)⌉₊
              ⌊Real.exp (D.c₂ * D.scale x j.val)⌋₊).filter Nat.Prime := by
          simpa [BandData.band] using hv
        exact (Finset.mem_filter.mp hv').2
      simp [pureBandValue, hs, hp.ne_one, hp'.ne_one]
    · simp [pureBandValue, hs]
  have hones := congrArg Finset.card honeSets
  exact map_univ_eq_of_one_or_prime_prod_eq
    (f := pureBandValue D x S z j) (g := pureBandValue D x S z' j)
    (by
      intro k
      rcases pureBandValue_one_or_prime D x S z j k with hone | ⟨hp, _⟩
      · exact Or.inl hone
      · exact Or.inr hp)
    (by
      intro k
      rcases pureBandValue_one_or_prime D x S z' j k with hone | ⟨hp, _⟩
      · exact Or.inl hone
      · exact Or.inr hp)
    hbandProduct hones

def pureBandTuple (D : BandData) (x : ℝ) (S : Finset (D.Slot x))
    (z : PureLists D x S) (j : Fin (D.last x + 1)) : Fin D.r₀ → ℕ :=
  fun k => pureBandValue D x S z j k

lemma pure_list_fiber_card_le_factorial_pow (D : BandData) (x : ℝ)
    (S : Finset (D.Slot x)) (v : ℕ)
    (hdisj : ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
      Disjoint (D.band x i) (D.band x j)) :
    Fintype.card {z : PureLists D x S // pureListProduct D x S z = v} ≤
      (D.r₀.factorial) ^ (D.last x + 1) := by
  classical
  let Fiber := {z : PureLists D x S // pureListProduct D x S z = v}
  change Fintype.card Fiber ≤ (D.r₀.factorial) ^ (D.last x + 1)
  by_cases hne : Nonempty Fiber
  · let base : Fiber := Classical.choice hne
    let encode : Fiber → (∀ j : Fin (D.last x + 1), Equiv.Perm (Fin D.r₀)) :=
      fun w j => Classical.choose (exists_perm_of_map_univ_eq
        (f := pureBandTuple D x S base.val j) (g := pureBandTuple D x S w.val j)
        (pureBandValues_multiset_eq D x S hdisj base.val w.val
          (base.property.trans w.property.symm) j))
    have hspec (w : Fiber) (j : Fin (D.last x + 1)) (k : Fin D.r₀) :
        pureBandTuple D x S w.val j k =
          pureBandTuple D x S base.val j (encode w j k) :=
      Classical.choose_spec (exists_perm_of_map_univ_eq
        (f := pureBandTuple D x S base.val j) (g := pureBandTuple D x S w.val j)
        (pureBandValues_multiset_eq D x S hdisj base.val w.val
          (base.property.trans w.property.symm) j)) k
    have hencode : Function.Injective encode := by
      intro w w' h
      apply Subtype.ext
      funext s
      rcases s with ⟨⟨j, k⟩, hs⟩
      apply Subtype.ext
      have hperm : encode w j k = encode w' j k :=
        congrArg (fun σ : Equiv.Perm (Fin D.r₀) => σ k) (congrFun h j)
      calc
        (w.val ⟨(j, k), hs⟩).val = pureBandValue D x S w.val j k := by
          simp [pureBandValue, hs]
        _ = pureBandValue D x S base.val j (encode w j k) := hspec w j k
        _ = pureBandValue D x S base.val j (encode w' j k) := by rw [hperm]
        _ = pureBandValue D x S w'.val j k := (hspec w' j k).symm
        _ = (w'.val ⟨(j, k), hs⟩).val := by simp [pureBandValue, hs]
    have hcardPi : Fintype.card (∀ j : Fin (D.last x + 1), Equiv.Perm (Fin D.r₀)) =
        (D.r₀.factorial) ^ (D.last x + 1) := by
      simp [Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
    calc
      Fintype.card Fiber ≤
          Fintype.card (∀ j : Fin (D.last x + 1), Equiv.Perm (Fin D.r₀)) :=
        Fintype.card_le_of_injective encode hencode
      _ = (D.r₀.factorial) ^ (D.last x + 1) := hcardPi
  · letI : IsEmpty Fiber := not_nonempty_iff.mp hne
    rw [Fintype.card_eq_zero_iff.mpr inferInstance]
    exact Nat.zero_le _

theorem pureSlotMultiplicityTask_proof : PureSlotMultiplicityTask := by
  intro D hD
  rcases hD with ⟨_, _, _, _, _, _, _, hlast, _, _, _, _, hgood⟩
  have hdisjEvent : ∀ᶠ x : ℝ in atTop,
      ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
        Disjoint (D.band x i) (D.band x j) := by
    filter_upwards [hgood] with x hx
    rcases hx with ⟨_, _, _, hdisj, _⟩
    exact hdisj
  filter_upwards [hdisjEvent] with x hxdisj
  intro S v
  let Fiber := {z : PureLists D x S // pureListProduct D x S z = v}
  have hcard : Fintype.card Fiber =
      (Finset.univ.filter (fun z : PureLists D x S => pureListProduct D x S z = v)).card := by
    apply Fintype.card_of_subtype (Finset.univ.filter
      (fun z : PureLists D x S => pureListProduct D x S z = v))
    intro z
    simp
  have hcount :
      (Finset.univ.filter
        (fun z : PureLists D x S => pureListProduct D x S z = v)).card ≤
        (D.r₀.factorial) ^ (D.last x + 1) := by
    calc
      (Finset.univ.filter
        (fun z : PureLists D x S => pureListProduct D x S z = v)).card =
          Fintype.card Fiber := hcard.symm
      _ ≤ (D.r₀.factorial) ^ (D.last x + 1) :=
        pure_list_fiber_card_le_factorial_pow D x S v hxdisj
  exact_mod_cast hcount


abbrev SelectedProcessedIndex (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) (take : Bool) :=
  {i : Erdos821.S56Core.ProcessedIndex D x jstar // delta i = take}

def selectedProcessedSlot (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) (take : Bool)
    (i : SelectedProcessedIndex D x jstar delta take) : D.Slot x :=
  Erdos821.S56Core.processedSlot D x jstar i.val

def selectedProcessedSlots (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) (take : Bool) :
    Finset (D.Slot x) :=
  Finset.univ.image (selectedProcessedSlot D x jstar delta take)

def selectedProcessedSlotEquiv (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) (take : Bool) :
    SelectedProcessedIndex D x jstar delta take ≃
      {s : D.Slot x // s ∈ selectedProcessedSlots D x jstar delta take} := by
  classical
  refine Equiv.ofBijective
    (fun i => ⟨selectedProcessedSlot D x jstar delta take i,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩) ?_
  constructor
  · intro i j hij
    apply Subtype.ext
    exact Erdos821.S56Core.processedSlot_injective D x jstar
      (congrArg Subtype.val hij)
  · intro s
    rcases Finset.mem_image.mp s.property with ⟨i, -, hi⟩
    refine ⟨i, ?_⟩
    exact Subtype.ext hi

theorem selectedProcessedSlotEquiv_val (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) (take : Bool)
    (i : SelectedProcessedIndex D x jstar delta take) :
    (selectedProcessedSlotEquiv D x jstar delta take i).val =
      selectedProcessedSlot D x jstar delta take i := rfl

def selectedProcessedListsEquiv (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) (take : Bool)
    (e : SelectedProcessedIndex D x jstar delta take ≃
      {s : D.Slot x // s ∈ selectedProcessedSlots D x jstar delta take})
    (happly : ∀ i, (e i).val = selectedProcessedSlot D x jstar delta take i) :
    (∀ i : SelectedProcessedIndex D x jstar delta take,
      Erdos821.S56Core.ProcessedValue D x jstar i.val) ≃
      Erdos821.S56Core.PureLists D x
        (selectedProcessedSlots D x jstar delta take) := by
  classical
  refine
    { toFun := fun z s =>
        ⟨(z (e.symm s)).val, ?_⟩
      invFun := fun z i =>
        ⟨(z (e i)).val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hslot : selectedProcessedSlot D x jstar delta take (e.symm s) = s.val := by
      calc
        _ = (e (e.symm s)).val := (happly _).symm
        _ = s.val := congrArg Subtype.val (e.apply_symm_apply s)
    change (z (e.symm s)).val ∈ D.band x (s.val.1.val)
    have hmem := (z (e.symm s)).property
    change (z (e.symm s)).val ∈
      D.band x (selectedProcessedSlot D x jstar delta take (e.symm s)).1.val at hmem
    simpa only [hslot] using hmem
  · have hslot : (e i).val = selectedProcessedSlot D x jstar delta take i := happly i
    change (z (e i)).val ∈ D.band x (selectedProcessedSlot D x jstar delta take i).1.val
    have hmem := (z (e i)).property
    change (z (e i)).val ∈ D.band x ((e i).val.1.val) at hmem
    simpa only [hslot] using hmem
  · intro z
    funext i
    apply Subtype.ext
    exact congrArg (fun j => (z j).val) (e.symm_apply_apply i)
  · intro z
    funext s
    apply Subtype.ext
    exact congrArg (fun s => (z s).val) (e.apply_symm_apply s)

theorem processedCoefficient_eq_pureCoefficient (D : BandData) (x : ℝ) (jstar : ℕ)
    (delta : Erdos821.S56Core.ProcessedIndex D x jstar → Bool) (take : Bool)
    (nu : Erdos821.S56Core.ProcessedIndex D x jstar → ℝ) (v : ℕ) :
    Erdos821.S56Core.processedCoefficient D x jstar delta take nu v =
      Erdos821.S56Core.pureCoefficient D x
        (selectedProcessedSlots D x jstar delta take)
        (fun s => nu ((selectedProcessedSlotEquiv D x jstar delta take).symm s).val) v := by
  classical
  let I := SelectedProcessedIndex D x jstar delta take
  let S := selectedProcessedSlots D x jstar delta take
  let e := selectedProcessedSlotEquiv D x jstar delta take
  let E := selectedProcessedListsEquiv D x jstar delta take e
    (selectedProcessedSlotEquiv_val D x jstar delta take)
  let xi : {s : D.Slot x // s ∈ S} → ℝ := fun s => nu (e.symm s).val
  have hvalue (z : ∀ i : I, Erdos821.S56Core.ProcessedValue D x jstar i.val) :
      (∏ i, (z i).val) = ∏ s ∈ S.attach, (E z s).val := by
    have hpoint (i : I) : (E z (e i)).val = (z i).val := by
      change (z (e.symm (e i))).val = (z i).val
      exact congrArg (fun j => (z j).val) (e.symm_apply_apply i)
    calc
      (∏ i, (z i).val) = ∏ i, (E z (e i)).val := by
        apply Finset.prod_congr rfl
        intro i hi
        exact (hpoint i).symm
      _ = ∏ s : {s : D.Slot x // s ∈ S}, (E z s).val := by
        exact Equiv.prod_comp e (fun s : {s : D.Slot x // s ∈ S} => (E z s).val)
      _ = ∏ s ∈ S.attach, (E z s).val := by
        exact Finset.prod_coe_sort_eq_attach (s := S) (f := fun s => (E z s).val)
  have hweight (z : ∀ i : I, Erdos821.S56Core.ProcessedValue D x jstar i.val) :
      (∏ i, Erdos821.Blueprint.Analytic.mellin (z i).val (nu i.val)) =
        ∏ s ∈ S.attach,
          Erdos821.Blueprint.Analytic.mellin (E z s).val (xi s) := by
    have hpoint (i : I) : (E z (e i)).val = (z i).val := by
      change (z (e.symm (e i))).val = (z i).val
      exact congrArg (fun j => (z j).val) (e.symm_apply_apply i)
    have hxi (i : I) : xi (e i) = nu i.val := by
      change nu (e.symm (e i)).val = nu i.val
      exact congrArg (fun j => nu j.val) (e.symm_apply_apply i)
    calc
      (∏ i, Erdos821.Blueprint.Analytic.mellin (z i).val (nu i.val)) =
          ∏ i, Erdos821.Blueprint.Analytic.mellin (E z (e i)).val (xi (e i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [← hpoint i, ← hxi i]
      _ = ∏ s : {s : D.Slot x // s ∈ S},
          Erdos821.Blueprint.Analytic.mellin (E z s).val (xi s) := by
        exact Equiv.prod_comp e (fun s : {s : D.Slot x // s ∈ S} =>
          Erdos821.Blueprint.Analytic.mellin (E z s).val (xi s))
      _ = ∏ s ∈ S.attach,
          Erdos821.Blueprint.Analytic.mellin (E z s).val (xi s) := by
        exact Finset.prod_coe_sort_eq_attach (s := S)
          (f := fun s => Erdos821.Blueprint.Analytic.mellin (E z s).val (xi s))
  unfold Erdos821.S56Core.processedCoefficient Erdos821.S56Core.pureCoefficient
  unfold Erdos821.S56Core.productCoefficient
  rw [← E.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro z hz
  have hv := hvalue (E.symm z)
  have hw := hweight (E.symm z)
  have hv' :
      (∏ i : I, ((E.symm z) i).val) = ∏ s ∈ S.attach, (z s).val := by
    simpa using hv
  have hw' :
      (∏ i : I, Erdos821.Blueprint.Analytic.mellin ((E.symm z) i).val (nu i.val)) =
        ∏ s ∈ S.attach,
          Erdos821.Blueprint.Analytic.mellin (z s).val (xi s) := by
    simpa using hw
  change
    (if (∏ i : I, ((E.symm z) i).val) = v then
      ∏ i : I, Erdos821.Blueprint.Analytic.mellin ((E.symm z) i).val (nu i.val) else 0) =
    (if (∏ s ∈ S.attach, (z s).val) = v then
      ∏ s ∈ S.attach,
        Erdos821.Blueprint.Analytic.mellin (z s).val (xi s) else 0)
  rw [hv', hw']

theorem processedCoefficientBoundTask_proof :
    Erdos821.S56Core.ProcessedCoefficientBoundTask := by
  intro hCount D hD
  have hSource : Erdos821.S56Core.PureSlotMultiplicityTask := by
    intro D' hD'
    simpa [Erdos821.S56Core.PureLists, Erdos821.S56Core.pureListProduct,
      PureLists, pureListProduct] using hCount D' hD'
  obtain ⟨C, hC, hx⟩ := Erdos821.S56Core.pure_coefficients_polylog hSource D hD
  refine ⟨C, hC, ?_⟩
  filter_upwards [hx] with x hx
  intro jstar delta take nu v
  let S := selectedProcessedSlots D x jstar delta take
  let xi : {s : D.Slot x // s ∈ S} → ℝ := fun s =>
    nu ((selectedProcessedSlotEquiv D x jstar delta take).symm s).val
  rw [processedCoefficient_eq_pureCoefficient]
  exact hx S xi v


end Erdos821.P6Slot

end
end

-- Source module Erdos821.P5Div.Basic
section
set_option autoImplicit false

open scoped BigOperators

namespace Erdos821.P5Div

open Erdos821.Blueprint.Analytic

noncomputable section

attribute [local instance] Classical.propDecidable

/-- §4 pointwise rough-divisor count for the physical endpoint sup bound.
A rough divisor chooses exponents only at prime factors of N exceeding y.
Its count is the product of (e_p+1) over those primes, at most 2^(sum e_p).
Their prime-power product is at most N, while each prime is greater than y,
so sum e_p ≤ log(N)/log(y). All logs and divisions are real.
This is an elementary finite-factorization task and needs no P1 interface. -/
def RoughDivisorCountTask : Prop :=
  ∀ (y : ℝ) (N : ℕ), 1 < y → 0 < N →
    (((N.divisors.filter (rough y)).card : ℕ) : ℝ) ≤
      Real.exp (Real.log 2 * Real.log (N : ℝ) / Real.log y)

/-- Every `e + 1 ≤ 2 ^ e`. -/
lemma succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpos : (0 : ℕ) < 2 ^ e := pow_pos (by norm_num) e
    have h1 : (1 : ℕ) ≤ 2 ^ e := by omega
    calc e + 1 + 1 ≤ 2 ^ e + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ e + 2 ^ e := Nat.add_le_add_left h1 _
      _ = 2 ^ (e + 1) := by ring

theorem RoughDivisorCountTask_proof : RoughDivisorCountTask := by
  intro y N hy1 hNpos
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogy : (0 : ℝ) < Real.log y := Real.log_pos hy1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  -- The large prime factors of N and the total exponent.
  set P : Finset ℕ := N.primeFactors.filter (fun p => y < (p : ℝ)) with hPdef
  set E : ℕ := ∑ p ∈ P, N.factorization p with hEdef
  set s : Finset ℕ := N.divisors.filter (rough y) with hsdef
  -- Divisibility facts for members of s.
  have hmem_dvd : ∀ d ∈ s, d ∣ N := by
    intro d hd
    have hdiv : d ∈ N.divisors := Finset.mem_of_mem_filter d hd
    exact (Nat.mem_divisors.mp hdiv).1
  have hmem_pos : ∀ d ∈ s, 0 < d := by
    intro d hd
    exact Nat.pos_of_dvd_of_pos (hmem_dvd d hd) hNpos
  have hmem_ne : ∀ d ∈ s, d ≠ 0 := by
    intro d hd h
    exact absurd h (ne_of_gt (hmem_pos d hd))
  have hfact_le : ∀ d ∈ s, ∀ p : ℕ, d.factorization p ≤ N.factorization p := by
    intro d hd p
    have hd0 : d ≠ 0 := hmem_ne d hd
    have hle : d.factorization ≤ N.factorization :=
      (Nat.factorization_le_iff_dvd hd0 hNne).mpr (hmem_dvd d hd)
    exact Finsupp.le_def.mp hle p
  -- Members of s are supported on P.
  have hzero_of_not_mem : ∀ d ∈ s, ∀ p : ℕ, p ∉ P → d.factorization p = 0 := by
    intro d hd p hpNot
    by_contra hNe
    have hmemSup : p ∈ d.factorization.support :=
      Finsupp.mem_support_iff.mpr hNe
    rw [Nat.support_factorization] at hmemSup
    obtain ⟨hprime, hdvdD, _⟩ := Nat.mem_primeFactors.mp hmemSup
    obtain ⟨_, hAll⟩ := (Finset.mem_filter.mp hd).2
    have hlt : y < (p : ℝ) := hAll p hprime hdvdD
    have hdvdN : p ∣ N := dvd_trans hdvdD (hmem_dvd d hd)
    have hNmem : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hprime, hdvdN, hNne⟩
    have hPmem : p ∈ P := Finset.mem_filter.mpr ⟨hNmem, hlt⟩
    exact hpNot hPmem
  -- Exponent map into the box; `%` makes it total.
  let phi : ℕ → (∀ _p : ↥P, Fin (N.factorization _p.val + 1)) :=
    fun d p => ⟨d.factorization p.val % (N.factorization p.val + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hphi_eq : ∀ d ∈ s, ∀ p : ↥P,
      ((phi d p).val = d.factorization p.val) := by
    intro d hd p
    show d.factorization p.val % (N.factorization p.val + 1) = _
    apply Nat.mod_eq_of_lt
    exact Nat.lt_succ_of_le (hfact_le d hd p.val)
  have hMaps : Set.MapsTo phi (↑s : Set ℕ)
      (↑(Fintype.piFinset (fun _p : ↥P =>
        (Finset.univ : Finset (Fin (N.factorization _p.val + 1)))))) := by
    intro d hd
    simp only [Finset.mem_coe] at hd ⊢
    rw [Fintype.mem_piFinset]
    intro _
    exact Finset.mem_univ _
  have hInj : Set.InjOn phi (↑s : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_coe] at hd1 hd2
    have hd1ne := hmem_ne d1 hd1
    have hd2ne := hmem_ne d2 hd2
    apply Nat.eq_of_factorization_eq hd1ne hd2ne
    intro p
    by_cases hp : p ∈ P
    · have hcongr := congrArg (fun f => (f (⟨p, hp⟩ : ↥P)).val) heq
      simp only at hcongr
      rw [hphi_eq d1 hd1 ⟨p, hp⟩, hphi_eq d2 hd2 ⟨p, hp⟩] at hcongr
      exact hcongr
    · rw [hzero_of_not_mem d1 hd1 p hp, hzero_of_not_mem d2 hd2 p hp]
  have hCardPi : (Fintype.piFinset (fun _p : ↥P =>
      (Finset.univ : Finset (Fin (N.factorization _p.val + 1))))).card
      = ∏ p ∈ P, (N.factorization p + 1) := by
    rw [Fintype.card_piFinset]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Finset.prod_coe_sort P (fun p => N.factorization p + 1)
  have hCardLePi : s.card ≤ ∏ p ∈ P, (N.factorization p + 1) := by
    calc s.card
        ≤ (Fintype.piFinset (fun _p : ↥P =>
            (Finset.univ : Finset (Fin (N.factorization _p.val + 1))))).card :=
          Finset.card_le_card_of_injOn phi hMaps hInj
      _ = ∏ p ∈ P, (N.factorization p + 1) := hCardPi
  have hProdLe : ∏ p ∈ P, (N.factorization p + 1) ≤ 2 ^ E := by
    have hEach : ∀ p ∈ P, N.factorization p + 1 ≤ 2 ^ N.factorization p :=
      fun p _ => succ_le_two_pow _
    have hStep : ∏ p ∈ P, (N.factorization p + 1)
        ≤ ∏ p ∈ P, 2 ^ N.factorization p :=
      Finset.prod_le_prod (fun p hp => hEach p hp)
    have hPowEq : ∏ p ∈ P, (2 : ℕ) ^ N.factorization p
        = 2 ^ (∑ p ∈ P, N.factorization p) :=
      Finset.prod_pow_eq_pow_sum P (fun p => N.factorization p) 2
    rw [hPowEq] at hStep
    simpa [hEdef] using hStep
  have hCardNat : s.card ≤ 2 ^ E := hCardLePi.trans hProdLe
  -- The subproduct over P divides N.
  have hSub : P ⊆ N.primeFactors := by
    rw [hPdef]
    exact Finset.filter_subset _ _
  have hDvdSub : (∏ p ∈ P, p ^ N.factorization p) ∣ N := by
    calc (∏ p ∈ P, p ^ N.factorization p)
        ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
          Finset.prod_dvd_prod_of_subset P N.primeFactors _ hSub
      _ = N := (Nat.prod_primeFactors_pow_factorization hNne).symm
  have hPowLeNat : ∏ p ∈ P, p ^ N.factorization p ≤ N :=
    Nat.le_of_dvd hNpos hDvdSub
  -- Real version: `y ^ E ≤ N`.
  have hPowLeR : (y : ℝ) ^ E ≤ (N : ℝ) := by
    have hEachR : ∀ p ∈ P,
        y ^ N.factorization p ≤ ((p : ℕ) : ℝ) ^ N.factorization p := by
      intro p hp
      have hp2 : p ∈ N.primeFactors.filter (fun q => y < ((q : ℕ) : ℝ)) := hPdef ▸ hp
      have hlt : y < ((p : ℕ) : ℝ) := (Finset.mem_filter.mp hp2).2
      exact pow_le_pow_left₀ hy0.le (le_of_lt hlt) _
    have hProdR : ∏ p ∈ P, y ^ N.factorization p
        ≤ ∏ p ∈ P, ((p : ℕ) : ℝ) ^ N.factorization p :=
      Finset.prod_le_prod₀
        (fun p _ => pow_nonneg hy0.le _)
        (fun p hp => hEachR p hp)
    have hEqL : ∏ p ∈ P, y ^ N.factorization p = y ^ E := by
      rw [hEdef]
      exact Finset.prod_pow_eq_pow_sum P (fun p => N.factorization p) y
    have hEqR : ((∏ p ∈ P, p ^ N.factorization p : ℕ) : ℝ)
        = ∏ p ∈ P, ((p : ℕ) : ℝ) ^ N.factorization p := by
      push_cast
      rfl
    calc y ^ E = ∏ p ∈ P, y ^ N.factorization p := hEqL.symm
      _ ≤ ∏ p ∈ P, ((p : ℕ) : ℝ) ^ N.factorization p := hProdR
      _ = ((∏ p ∈ P, p ^ N.factorization p : ℕ) : ℝ) := hEqR.symm
      _ ≤ (N : ℝ) := Nat.cast_le.mpr hPowLeNat
  -- Take logs.
  have hPowPos : (0 : ℝ) < y ^ E := pow_pos hy0 E
  have hLogLe : (E : ℝ) * Real.log y ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log hPowPos hPowLeR
    rwa [Real.log_pow] at h
  have hExpLe : (E : ℝ) * Real.log 2
      ≤ Real.log 2 * Real.log (N : ℝ) / Real.log y := by
    rw [le_div_iff₀ hlogy]
    calc ((E : ℝ) * Real.log 2) * Real.log y
        = Real.log 2 * ((E : ℝ) * Real.log y) := by ring
      _ ≤ Real.log 2 * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hLogLe (le_of_lt hlog2)
  -- Cast the counting bound and rewrite the power as `exp`.
  have hCardR : ((s.card : ℕ) : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := by
    exact_mod_cast hCardNat
  have hCast2 : ((2 ^ E : ℕ) : ℝ) = (2 : ℝ) ^ E := by norm_cast
  have hExpEq : (2 : ℝ) ^ E = Real.exp ((E : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hExpMono : Real.exp ((E : ℝ) * Real.log 2)
      ≤ Real.exp (Real.log 2 * Real.log (N : ℝ) / Real.log y) :=
    Real.exp_monotone hExpLe
  calc ((s.card : ℕ) : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := hCardR
    _ = (2 : ℝ) ^ E := hCast2
    _ = Real.exp ((E : ℝ) * Real.log 2) := hExpEq
    _ ≤ Real.exp (Real.log 2 * Real.log (N : ℝ) / Real.log y) := hExpMono

example : RoughDivisorCountTask := RoughDivisorCountTask_proof


end

end Erdos821.P5Div

end

-- Source module Erdos821.S56.RoughDivisorBound
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.S56Core
open Erdos821.Blueprint.Analytic

/-- The rough-divisor factor lost while discarding a large group part has
only exp(O(sqrt L)) growth, below the Rankin exponential saving. -/
theorem rough_divisor_exp_bound (x : ℝ) (hx : 5 ≤ x) (N : ℕ)
    (hN : 0 < N) (hNx : (N : ℝ) ≤ 5 * x) :
    (((N.divisors.filter (rough (W x))).card : ℕ) : ℝ) ≤
      Real.exp (2 * Real.sqrt (L x)) := by
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hL : 0 < L x := Real.log_pos hx1
  have hs : 0 < Real.sqrt (L x) := Real.sqrt_pos.mpr hL
  have hW : 1 < W x := by
    change 1 < Real.exp (Real.sqrt (L x))
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hs
  have hraw := Erdos821.P5Div.RoughDivisorCountTask_proof (W x) N hW hN
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlog5 : Real.log 5 ≤ L x := Real.log_le_log (by norm_num) hx
  have hlogN : Real.log (N : ℝ) ≤ 2 * L x := by
    have h := Real.log_le_log (by exact_mod_cast hN : (0 : ℝ) < N) hNx
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h
    change Real.log (N : ℝ) ≤ Real.log 5 + L x at h
    linarith
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2N : Real.log 2 * Real.log (N : ℝ) ≤ 2 * L x := by
    have h := mul_le_mul_of_nonneg_right hlog2 hlogN0
    linarith
  have hsquare := Real.sq_sqrt hL.le
  have hexp : Real.log 2 * Real.log (N : ℝ) / Real.log (W x) ≤ 2 * Real.sqrt (L x) := by
    rw [W, Real.log_exp]
    apply (div_le_iff₀ hs).mpr
    nlinarith
  exact hraw.trans (Real.exp_le_exp.mpr hexp)


end Erdos821.S56Core

end
end

-- Source module Erdos821.P7.RoughCoefficient
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic
open Erdos821.P6Slot

/-- The designated entry maps into the rough divisors of the product. The
accepted fixed-entry fiber bound retains the original factorial normalization. -/
theorem bandCoefficient_le_roughDivisors (D : BandData) (x : ℝ) (jstar v : ℕ)
    (hj : jstar ≤ D.last x) (hr : 0 < D.r₀)
    (hdisj : ∀ i ≤ D.last x, ∀ j ≤ D.last x, i ≠ j →
      Disjoint (D.band x i) (D.band x j)) :
    D.aQ x jstar v ≤ ((v.divisors.filter (rough (W x))).card : ℝ) := by
  classical
  let S : Finset (D.Lists x jstar) :=
    Finset.univ.filter (fun z => D.listProduct z = v)
  let e : D.Lists x jstar → ℕ := fun z => (z (exceptionSlot D x jstar hj hr)).val
  let R := v.divisors.filter (rough (W x))
  let F : ℕ := D.r₀.factorial ^ (D.last x + 1)
  have hmaps : ∀ z ∈ S, e z ∈ R := by
    intro z hz
    have hprod : D.listProduct z = v := (Finset.mem_filter.mp hz).2
    have hv : 0 < v := hprod ▸ list_product_pos D x jstar z
    have hediv : e z ∣ v := by
      refine ⟨pureProduct D x jstar hj hr z, ?_⟩
      simpa only [e, mul_comm] using
        hprod.symm.trans (listProduct_eq_pureProduct_mul D x jstar hj hr z)
    have hrough : rough (W x) (e z) := by
      have hmem := (z (exceptionSlot D x jstar hj hr)).property
      simp only [BandData.slotValues, exceptionSlot, and_self, ite_true] at hmem
      exact (Finset.mem_filter.mp hmem).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hediv, hv.ne'⟩, hrough⟩
  have hfibers : ∀ a ∈ R, (S.filter (fun z => e z = a)).card ≤ F := by
    intro a _
    have hcard : Fintype.card {z : D.Lists x jstar // D.listProduct z = v ∧ e z = a} =
        (S.filter (fun z => e z = a)).card := by
      apply Fintype.card_of_subtype
      intro z
      simp [S]
    rw [← hcard]
    exact list_fiber_card_le_factorial_pow D x jstar v a hj hr hdisj
  have hcount : S.card ≤ F * R.card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps F hfibers
  have hcountR : (S.card : ℝ) ≤ (D.r₀.factorial : ℝ) ^ (D.last x + 1) * R.card := by
    exact_mod_cast hcount
  have hF : (0 : ℝ) < (D.r₀.factorial : ℝ) ^ (D.last x + 1) := by positivity
  unfold BandData.aQ
  change ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ * (S.card : ℝ) ≤ _
  calc
    _ ≤ ((D.r₀.factorial : ℝ) ^ (D.last x + 1))⁻¹ *
        ((D.r₀.factorial : ℝ) ^ (D.last x + 1) * R.card) :=
      mul_le_mul_of_nonneg_left hcountR (by positivity)
    _ = (R.card : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hF.ne', one_mul]

theorem bandCoefficient_exp_bound (D : BandData) (hD : D.Valid) :
    ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop, ∀ v : ℕ,
      0 < v → (v : ℝ) ≤ 5 * x → D.aQ x jstar v ≤ Real.exp (2 * Real.sqrt (L x)) := by
  intro jstar
  have hdata := hD
  obtain ⟨_, _, _, _, _, _, _, hlast, cmin, cmax, _, _, hevent⟩ := hdata
  filter_upwards [hlast.eventually_ge_atTop jstar, hevent,
    eventually_ge_atTop (5 : ℝ)] with x hj hx hlarge
  intro v hv hvx
  exact (bandCoefficient_le_roughDivisors D x jstar v hj
    (Nat.succ_le_iff.mp hD.1) hx.2.2.2.1).trans
    (Erdos821.S56Core.rough_divisor_exp_bound x hlarge v hv hvx)

end Erdos821.P7Core

end
end

-- Source module Erdos821.Leaves.MarkSup
section
open scoped BigOperators
open Filter Topology

attribute [local instance] Classical.propDecidable

namespace Erdos821.GraphLemmas

theorem tendsto_pow_mul_geometric2 (k : ℕ) (r : ℝ) (hr : ‖r‖ < 1) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) atTop (𝓝 0) := by
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr
  have hco : Tendsto (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) Filter.cofinite (𝓝 0) :=
    hsumm.tendsto_cofinite_zero
  rwa [Nat.cofinite_eq_atTop] at hco

theorem bounded_pow_mul_geometric2 (k : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C, ∀ n : ℕ, ((n : ℝ) ^ k * r ^ n) ≤ C := by
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have htend := tendsto_pow_mul_geometric2 k r hr_norm
  have hbdd : Bornology.IsBounded (Set.range (fun n : ℕ => ((n : ℝ) ^ k * r ^ n))) :=
    Metric.isBounded_range_of_tendsto _ htend
  rw [Metric.isBounded_range_iff] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C + (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ)), ?_⟩
  intro n
  have hdist := hC n 0
  have hle : ((n : ℝ) ^ k * r ^ n) - (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ)) ≤ C := by
    calc ((n : ℝ) ^ k * r ^ n) - (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ))
        ≤ |((n : ℝ) ^ k * r ^ n) - (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ))| := le_abs_self _
      _ = dist (((n : ℝ) ^ k * r ^ n)) (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ)) := by
          rw [Real.dist_eq]
      _ ≤ C := hdist
  linarith

-- Per-group uniform bound
theorem per_group_bound (q vmin : ℝ) (hq : 0 < q) (hq1 : q < 1) (hv : 0 < vmin)
    (tMax : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (t w : ℕ) (mass : ℝ), t ≤ tMax → vmin ≤ mass →
      q ^ (((w : ℕ) : ℤ) - (t : ℤ)) * mass⁻¹ ^ t * ((w : ℕ) : ℝ) ^ t ≤ K := by
  have hq0 : 0 ≤ q := le_of_lt hq
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hr0 : (0:ℝ) ≤ q := le_of_lt hq
  -- C_t for w^t * q^w bounds
  choose C hC using fun k => bounded_pow_mul_geometric2 k q hr0 hq1
  -- B_max for q^{-t} * mass⁻¹^t bounds (uniform in t,mass)
  -- q^{-t} = (1/q)^t ≤ (1/q)^tMax since 1/q ≥ 1 and t ≤ tMax
  have hqinv_ge : (1:ℝ) ≤ 1 / q := by
    rw [le_div_iff₀ hq, one_mul]
    exact hq1.le
  -- B_max uniform bound for (q^t)⁻¹ * mass⁻¹^t
  have hBmax_exists : ∃ Bmax, 0 ≤ Bmax ∧ ∀ (t : ℕ) (mass : ℝ),
      t ≤ tMax → vmin ≤ mass → (q ^ t)⁻¹ * mass⁻¹ ^ t ≤ Bmax := by
    refine ⟨(1 / q) ^ tMax * max 1 ((vmin⁻¹) ^ tMax),
      mul_nonneg (pow_nonneg (by positivity) _) (le_trans zero_le_one (le_max_left _ _)), ?_⟩
    intro t mass ht hmass
    have hmass_pos : 0 < mass := lt_of_lt_of_le hv hmass
    have hq_pow_pos : 0 < q ^ t := pow_pos hq t
    -- (q^t)⁻¹ = (1/q)^t ≤ (1/q)^tMax
    have hqinv_eq : ((q ^ t)⁻¹) = (1 / q) ^ t := by
      rw [one_div, inv_pow]
    have hqinv_le : ((q ^ t)⁻¹) ≤ (1 / q) ^ tMax := by
      rw [hqinv_eq]
      exact pow_le_pow_right₀ hqinv_ge ht
    -- mass⁻¹^t ≤ max 1 (vmin⁻¹)^tMax
    have hmass_inv_le : mass⁻¹ ^ t ≤ max 1 ((vmin⁻¹) ^ tMax) := by
      have hmass_inv_le_vmin : mass⁻¹ ≤ vmin⁻¹ := by
        rw [inv_le_inv₀ hmass_pos hv]
        exact hmass
      by_cases hge : 1 ≤ mass⁻¹
      · have hle1 : mass⁻¹ ^ t ≤ vmin⁻¹ ^ t :=
          pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hmass_pos)) hmass_inv_le_vmin t
        have hle2 : vmin⁻¹ ^ t ≤ vmin⁻¹ ^ tMax := by
          have h1le : 1 ≤ vmin⁻¹ := le_trans hge hmass_inv_le_vmin
          exact pow_le_pow_right₀ h1le ht
        calc mass⁻¹ ^ t ≤ vmin⁻¹ ^ t := hle1
          _ ≤ vmin⁻¹ ^ tMax := hle2
          _ ≤ max 1 (vmin⁻¹ ^ tMax) := le_max_right _ _
      · have hlt : mass⁻¹ < 1 := lt_of_not_ge hge
        have h0le : 0 ≤ mass⁻¹ := le_of_lt (inv_pos.mpr hmass_pos)
        have hle1 : mass⁻¹ ^ t ≤ 1 := pow_le_one₀ h0le (le_of_lt hlt)
        calc mass⁻¹ ^ t ≤ 1 := hle1
          _ ≤ max 1 (vmin⁻¹ ^ tMax) := le_max_left _ _
    have hmass_nonneg : 0 ≤ mass⁻¹ ^ t :=
      pow_nonneg (le_of_lt (inv_pos.mpr hmass_pos)) t
    have hqmax_nonneg : 0 ≤ (1 / q) ^ tMax :=
      pow_nonneg (by positivity) tMax
    calc ((q ^ t)⁻¹) * mass⁻¹ ^ t
        ≤ ((1 / q) ^ tMax) * (max 1 ((vmin⁻¹) ^ tMax)) := by
          exact mul_le_mul hqinv_le hmass_inv_le hmass_nonneg hqmax_nonneg
      _ = (1 / q) ^ tMax * max 1 ((vmin⁻¹) ^ tMax) := rfl
  obtain ⟨Bmax, hBmax_nonneg, hBmax⟩ := hBmax_exists
  -- C_t nonnegativity and sup via sum
  have hC_nonneg : ∀ k, 0 ≤ C k := by
    intro k
    have h0 := hC k 0
    have hterm_nonneg : 0 ≤ (((0 : ℕ) : ℝ) ^ k * q ^ (0 : ℕ)) := by
      positivity
    linarith
  have hBmax_mul_nonneg : ∀ k, 0 ≤ C k * Bmax :=
    fun k => mul_nonneg (hC_nonneg k) hBmax_nonneg
  refine ⟨∑ s ∈ Finset.range (tMax + 1), C s * Bmax,
    Finset.sum_nonneg (fun s _ => hBmax_mul_nonneg s), ?_⟩
  intro t w mass ht hmass
  have hmass_pos : 0 < mass := lt_of_lt_of_le hv hmass
  -- split q^(w-t)
  have hq_zpow : q ^ (((w : ℕ) : ℤ) - (t : ℤ)) = (q ^ w) * ((q ^ t)⁻¹) := by
    rw [zpow_sub₀ hq_ne, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  have hA_le : (((w : ℕ) : ℝ) ^ t * q ^ w) ≤ C t := hC t w
  have hA_nonneg : 0 ≤ (((w : ℕ) : ℝ) ^ t * q ^ w) := by
    positivity
  have hB_le : (q ^ t)⁻¹ * mass⁻¹ ^ t ≤ Bmax := hBmax t mass ht hmass
  have hB_nonneg : 0 ≤ (q ^ t)⁻¹ * mass⁻¹ ^ t := by
    positivity
  have hC_nonneg_t : 0 ≤ C t := hC_nonneg t
  have hF_eq : q ^ (((w : ℕ) : ℤ) - (t : ℤ)) * mass⁻¹ ^ t * ((w : ℕ) : ℝ) ^ t
      = ((((w : ℕ) : ℝ) ^ t * q ^ w)) * (((q ^ t)⁻¹ * mass⁻¹ ^ t)) := by
    rw [hq_zpow]
    ring
  have hF_le : q ^ (((w : ℕ) : ℤ) - (t : ℤ)) * mass⁻¹ ^ t * ((w : ℕ) : ℝ) ^ t
      ≤ C t * Bmax := by
    rw [hF_eq]
    exact mul_le_mul hA_le hB_le hB_nonneg hC_nonneg_t
  have hmem : t ∈ Finset.range (tMax + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
  have hterm_nonneg : ∀ s ∈ Finset.range (tMax + 1), 0 ≤ C s * Bmax :=
    fun s _ => hBmax_mul_nonneg s
  calc q ^ (((w : ℕ) : ℤ) - (t : ℤ)) * mass⁻¹ ^ t * ((w : ℕ) : ℝ) ^ t
      ≤ C t * Bmax := hF_le
    _ ≤ ∑ s ∈ Finset.range (tMax + 1), C s * Bmax :=
        Finset.single_le_sum hterm_nonneg hmem

variable (G : Erdos821.Blueprint.Analytic.PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ)

-- Per-group dividing subtype card
theorem card_div_label2 (g : Fin G.size) :
    Fintype.card {p : Erdos821.Blueprint.Analytic.Label G g // p.val ∣ n}
    = Erdos821.Blueprint.Analytic.omegaGroup G g n := by
  have hequiv : {p : Erdos821.Blueprint.Analytic.Label G g // p.val ∣ n}
      ≃ ↥((G.primes g).filter (fun p => p ∣ n)) := {
    toFun := fun p => ⟨p.val.val, Finset.mem_filter.mpr ⟨p.val.property, p.property⟩⟩
    invFun := fun p => ⟨⟨p.val, (Finset.mem_filter.mp p.property).1⟩,
      (Finset.mem_filter.mp p.property).2⟩
    left_inv := fun p => by
      obtain ⟨⟨pv, hmem⟩, hdvd⟩ := p
      rfl
    right_inv := fun p => by
      obtain ⟨pv, hmem⟩ := p
      rfl
  }
  rw [Fintype.card_congr hequiv, Fintype.card_coe]
  rfl

-- All-dividing Pi type
abbrev AllDiv := ∀ g : Fin G.size, ∀ _ : Fin (t g),
  {p : Erdos821.Blueprint.Analytic.Label G g // p.val ∣ n}

-- Its card is ∏ w^t
theorem card_allDiv :
    Fintype.card (AllDiv G t n) = ∏ g, (Erdos821.Blueprint.Analytic.omegaGroup G g n) ^ (t g) := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro g _
  rw [Fintype.card_pi]
  simp [Finset.prod_const, Finset.card_univ, card_div_label2]

end Erdos821.GraphLemmas

namespace Erdos821.Blueprint.Analytic

theorem mark_sup (P : Geometry) (tmax : ℕ) :
    ∃ C : ℝ, ∀ᶠ x in Filter.atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ (t : Fin G.size → ℕ) (b : Tuple G t → ℂ) (B : ℝ),
      (∀ g, t g ≤ tmax) → 0 ≤ B → (∀ z, ‖b z‖ ≤ B) →
      ∀ n : ℕ, ‖weightedMarks G P.q t b n‖ ≤ B * L x ^ C := by
  -- per-group K
  obtain ⟨K, hK_nonneg, hK⟩ := Erdos821.GraphLemmas.per_group_bound
    P.q P.vmin P.damping.1 P.damping.2 P.positive.2.2.1 tmax
  -- K' = max 1 K, C = 2*C₀*log K'
  set Kp : ℝ := max 1 K with hKp_def
  have hKp_ge1 : 1 ≤ Kp := le_max_left _ _
  have hKp_pos : 0 < Kp := lt_of_lt_of_le one_pos hKp_ge1
  have hC0_pos : 0 < P.C₀ := P.positive.2.1
  set C : ℝ := 2 * P.C₀ * Real.log Kp with hC_def
  refine ⟨C, ?_⟩
  -- eventually 1 < L x
  have hEv : ∀ᶠ x in Filter.atTop, 1 < L x := by
    have htend : Filter.Tendsto L Filter.atTop Filter.atTop := Real.tendsto_log_atTop
    have hev : ∀ᶠ y in Filter.atTop, (1:ℝ) < y :=
      Filter.eventually_gt_atTop 1
    exact htend.eventually hev
  apply hEv.mono
  intro x hx
  intro G hAdm t b B htB hB0 hbB n
  have hLpos : 0 < L x := lt_trans zero_lt_one hx
  have hTpos : 0 < T x := by
    have h1 : Real.log 1 < Real.log (L x) :=
      Real.log_lt_log zero_lt_one hx
    simpa [T, Real.log_one] using h1
  have hmass_lo : ∀ g, P.vmin ≤ mass G g := by
    obtain ⟨_, _, h_mass, _, _⟩ := hAdm
    intro g
    exact (h_mass g).1
  have hcard_small_le : (G.small.card : ℝ) ≤ P.C₀ * T x := by
    obtain ⟨⟨_, h_small_le⟩, _, _, _, _⟩ := hAdm
    exact h_small_le
  have hcard_big_le : (G.big.card : ℝ) ≤ P.C₀ * T x := by
    obtain ⟨_, ⟨_, h_big_le⟩, _, _, _⟩ := hAdm
    exact h_big_le
  have hsize_le : (G.size : ℝ) ≤ 2 * P.C₀ * T x := by
    have hsub : G.small ⊆ Finset.univ := Finset.subset_univ _
    have hbig_eq : G.big = Finset.univ \ G.small := rfl
    have hcard_univ : (Finset.univ : Finset (Fin G.size)).card = G.size := by
      rw [Finset.card_univ, Fintype.card_fin]
    have hcard_add : G.big.card + G.small.card = G.size := by
      have h1 : ((Finset.univ \ G.small).card + G.small.card
          = (Finset.univ : Finset (Fin G.size)).card) :=
        Finset.card_sdiff_add_card_eq_card hsub
      rw [← hbig_eq, hcard_univ] at h1
      omega
    have hsize_eq : G.size = G.small.card + G.big.card := by omega
    have hcast : ((G.size : ℕ) : ℝ) = (G.small.card : ℝ) + (G.big.card : ℝ) := by
      exact_mod_cast congrArg Nat.cast hsize_eq
    rw [hcast]
    calc (G.small.card : ℝ) + (G.big.card : ℝ)
        ≤ P.C₀ * T x + P.C₀ * T x := add_le_add hcard_small_le hcard_big_le
      _ = 2 * P.C₀ * T x := by ring
  have hsum_le : ‖∑ z : Tuple G t, (if admissibleMarks G t n z then b z else 0)‖
      ≤ (∏ g, ((omegaGroup G g n : ℕ) : ℝ) ^ (t g)) * B := by
    -- S = admissible set
    set S : Finset (Tuple G t) := Finset.univ.filter (fun z => admissibleMarks G t n z) with hS_def
    have hsum_eq : (∑ z : Tuple G t, (if admissibleMarks G t n z then b z else 0))
        = ∑ z ∈ S, b z := by
      rw [hS_def, Finset.sum_filter]
    rw [hsum_eq]
    -- norm ≤ card * B
    have hnorm_le : ‖∑ z ∈ S, b z‖ ≤ (S.card : ℝ) * B := by
      calc ‖∑ z ∈ S, b z‖ ≤ ∑ z ∈ S, ‖b z‖ := norm_sum_le S b
        _ ≤ S.card • B := Finset.sum_le_card_nsmul S _ B (fun z _ => hbB z)
        _ = (S.card : ℝ) * B := by rw [nsmul_eq_mul]
    -- card S ≤ ∏ w^t
    have hcard_le : (S.card : ℝ) ≤ (∏ g, ((omegaGroup G g n : ℕ) : ℝ) ^ (t g)) := by
      -- injection from ↥S to AllDiv
      have hinj : Function.Injective
          ((fun (p : ↥S) (g : Fin G.size) (j : Fin (t g)) =>
            ⟨p.val g j, ((((Finset.mem_filter.mp p.property).2) g).2 j)⟩) :
            ↥S → Erdos821.GraphLemmas.AllDiv G t n) := by
        intro a b hab
        -- hab : ∀ g j, ⟨a...⟩ = ⟨b...⟩ as DivSub; hence a.val = b.val as Tuple
        have hval : a.val = b.val := by
          funext g j
          have hji := congrFun (congrFun hab g) j
          exact congrArg Subtype.val hji
        exact Subtype.ext hval
      have hcard_nat : S.card ≤ ∏ g, (omegaGroup G g n) ^ (t g) := by
        have hle : Fintype.card ↥S ≤ Fintype.card (Erdos821.GraphLemmas.AllDiv G t n) :=
          Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_coe, Erdos821.GraphLemmas.card_allDiv] at hle
        exact hle
      exact_mod_cast hcard_nat
    calc ‖∑ z ∈ S, b z‖ ≤ (S.card : ℝ) * B := hnorm_le
      _ ≤ (∏ g, ((omegaGroup G g n : ℕ) : ℝ) ^ (t g)) * B := by
          apply mul_le_mul_of_nonneg_right hcard_le hB0
  -- Kp power bound by L^C
  have hKp_pow_le : (Kp ^ G.size : ℝ) ≤ L x ^ C := by
    have hKp_nonneg : 0 ≤ Kp := le_of_lt hKp_pos
    have hlogKp_nonneg : 0 ≤ Real.log Kp := Real.log_nonneg hKp_ge1
    have hsize_nonneg : 0 ≤ ((G.size : ℕ) : ℝ) := Nat.cast_nonneg _
    -- convert pow to exp, rpow to exp
    have hpow_eq : (Kp ^ G.size : ℝ) = Real.exp (((G.size : ℕ) : ℝ) * Real.log Kp) := by
      rw [← Real.rpow_natCast Kp G.size, Real.rpow_def_of_pos hKp_pos]
      ring
    have hrpow_eq : L x ^ C = Real.exp (Real.log (L x) * C) := by
      rw [Real.rpow_def_of_pos hLpos]
    rw [hpow_eq, hrpow_eq]
    apply Real.exp_le_exp.mpr
    -- need (size)*log Kp ≤ log L * C
    have hlogL_eq : Real.log (L x) = T x := rfl
    rw [hlogL_eq]
    rw [hC_def]
    -- size*logKp ≤ (2*C₀*T)*logKp = T*(2*C₀*logKp)
    have hsize_mul : ((G.size : ℕ) : ℝ) * Real.log Kp ≤ (2 * P.C₀ * T x) * Real.log Kp :=
      mul_le_mul_of_nonneg_right hsize_le hlogKp_nonneg
    calc ((G.size : ℕ) : ℝ) * Real.log Kp
        ≤ (2 * P.C₀ * T x) * Real.log Kp := hsize_mul
      _ = T x * (2 * P.C₀ * Real.log Kp) := by ring
  -- final combination: real factor * sum bound * per-group product * L^C
  have hreal_q_pos : 0 < P.q ^ (((omega G n : ℕ) : ℤ) - ∑ g, ((t g : ℕ) : ℤ)) := by
    exact zpow_pos P.damping.1 _
  -- mass positivity from admissibility lower bound
  have hmass_pos : ∀ g, 0 < mass G g := by
    intro g
    exact lt_of_lt_of_le P.positive.2.2.1 (hmass_lo g)
  -- real factor unfolding + norm + per-group + L^C
  have hreal_factor_pos : 0 < (P.q ^ (((omega G n : ℕ) : ℤ) - ∑ g, ((t g : ℕ) : ℤ)) * ∏ g, (mass G g)⁻¹ ^ (t g) : ℝ) := by
    apply mul_pos hreal_q_pos
    apply Finset.prod_pos
    intro g _
    exact pow_pos (inv_pos.mpr (hmass_pos g)) _
  -- norm unfolding
  have hnorm_eq : ‖weightedMarks G P.q t b n‖
      = (P.q ^ (((omega G n : ℕ) : ℤ) - ∑ g, ((t g : ℕ) : ℤ)) * ∏ g, (mass G g)⁻¹ ^ (t g) : ℝ) *
        ‖∑ z : Tuple G t, (if admissibleMarks G t n z then b z else 0)‖ := by
    unfold weightedMarks
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hreal_factor_pos)]
  -- per-group product bound: B * ∏F ≤ B * Kp^size
  have hprod_le : B * (∏ g, (P.q ^ ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ) * (mass G g)⁻¹ ^ (t g) * (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g) : ℝ))
      ≤ B * (Kp ^ G.size : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hB0
    -- ∏F ≤ Kp^size via per-group F ≤ Kp
    have hF_le_Kp : ∀ g ∈ (Finset.univ : Finset (Fin G.size)),
        (P.q ^ ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ) * (mass G g)⁻¹ ^ (t g) * (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g) : ℝ) ≤ Kp := by
      intro g _
      have ht := htB g
      have hmass_ge := hmass_lo g
      have hFg_le_K := hK (t g) (omegaGroup G g n) (mass G g) ht hmass_ge
      -- hFg_le_K : q^((w:ℤ)-(t:ℤ)) * mass⁻¹^t * (w:ℝ)^t ≤ K
      -- Need F_g (with same form) ≤ K? Actually hK gives exactly F_g ≤ K (same expression? Check: hK's conclusion is q^((w:ℤ)-(t:ℤ))*mass⁻¹^t*(w:ℝ)^t ≤ K with w=omegaGroup, t=t g, mass=mass. Good, matches F_g (up to casts? Need to check casts match exactly: hK's w is ℕ, (w:ℕ):ℤ? Actually hK takes (t w : ℕ) with (w:ℕ):ℤ? Yes, ((w:ℕ):ℤ) - (t:ℤ)? With w=omegaGroup (ℕ), t=t g (ℕ). Good. And ((w:ℕ):ℝ)^t? Good. So hFg_le_K : F_g ≤ K. Good.)
      calc (P.q ^ ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ) * (mass G g)⁻¹ ^ (t g) * (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g) : ℝ)
          ≤ K := hFg_le_K
        _ ≤ Kp := le_max_right _ _
    have hF_nonneg : ∀ g ∈ (Finset.univ : Finset (Fin G.size)),
        0 ≤ (P.q ^ ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ) * (mass G g)⁻¹ ^ (t g) * (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g) : ℝ) := by
      intro g _
      apply mul_nonneg
      · apply mul_nonneg
        · exact le_of_lt (zpow_pos P.damping.1 _)
        · exact pow_nonneg (le_of_lt (inv_pos.mpr (hmass_pos g))) _
      · exact pow_nonneg (Nat.cast_nonneg _) _
    calc (∏ g, (P.q ^ ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ) * (mass G g)⁻¹ ^ (t g) * (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g) : ℝ))
        ≤ ∏ _g ∈ (Finset.univ : Finset (Fin G.size)), Kp := Finset.prod_le_prod₀ hF_nonneg hF_le_Kp
      _ = Kp ^ G.size := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- q splitting: ∏ q^(w-t) = q^(omega-∑t)
  have hq_split : (∏ g : Fin G.size, P.q ^ ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ))
      = P.q ^ (((omega G n : ℕ) : ℤ) - ∑ g, ((t g : ℕ) : ℤ)) := by
    have hq_ne : P.q ≠ 0 := ne_of_gt P.damping.1
    -- ∏ q^e = q^∑e via induction
    have hprod : ∀ s : Finset (Fin G.size), (∏ g ∈ s, P.q ^ ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ))
        = P.q ^ (∑ g ∈ s, ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has, zpow_add₀ hq_ne, ih]
    rw [hprod]
    congr 1
    -- ∑(w-t) = omega-∑t
    rw [Finset.sum_sub_distrib]
    congr 1
    -- ∑w (as ℤ) = (omega:ℤ)
    have homega_eq : omega G n = ∑ g, omegaGroup G g n := rfl
    rw [homega_eq, Nat.cast_sum]
  -- real_factor * ∏w = ∏F
  have hreal_prod_eq :
      (P.q ^ (((omega G n : ℕ) : ℤ) - ∑ g, ((t g : ℕ) : ℤ)) * ∏ g, (mass G g)⁻¹ ^ (t g) : ℝ) *
        (∏ g, (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g))
      = ∏ g, (P.q ^ ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ) * (mass G g)⁻¹ ^ (t g) * (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g) : ℝ) := by
    rw [← hq_split, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  calc ‖weightedMarks G P.q t b n‖
      = (P.q ^ (((omega G n : ℕ) : ℤ) - ∑ g, ((t g : ℕ) : ℤ)) * ∏ g, (mass G g)⁻¹ ^ (t g) : ℝ) *
        ‖∑ z : Tuple G t, (if admissibleMarks G t n z then b z else 0)‖ := hnorm_eq
    _ ≤ (P.q ^ (((omega G n : ℕ) : ℤ) - ∑ g, ((t g : ℕ) : ℤ)) * ∏ g, (mass G g)⁻¹ ^ (t g) : ℝ) *
        ((∏ g, (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g)) * B) :=
        mul_le_mul_of_nonneg_left hsum_le (le_of_lt hreal_factor_pos)
    _ = B * ((P.q ^ (((omega G n : ℕ) : ℤ) - ∑ g, ((t g : ℕ) : ℤ)) * ∏ g, (mass G g)⁻¹ ^ (t g) : ℝ) *
        (∏ g, (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g))) := by ring
    _ = B * (∏ g, (P.q ^ ((((omegaGroup G g n : ℕ)) - (t g : ℤ)) : ℤ) * (mass G g)⁻¹ ^ (t g) * (((omegaGroup G g n : ℕ)) : ℝ) ^ (t g) : ℝ)) := by
        rw [hreal_prod_eq]
    _ ≤ B * (Kp ^ G.size : ℝ) := hprod_le
    _ ≤ B * (L x ^ C) :=
        mul_le_mul_of_nonneg_left hKp_pow_le hB0

example : @Erdos821.Blueprint.Analytic.mark_sup =
    @Erdos821.Blueprint.Analytic.mark_sup := rfl

end Erdos821.Blueprint.Analytic

end

-- Source module Erdos821.P6Sq.EndpointSquareTask
section
noncomputable section
open scoped BigOperators
open Filter

namespace Erdos821.P6Sq
open Erdos821.Blueprint Erdos821.Blueprint.Analytic
open Erdos821.Classical hiding L mellin
attribute [local instance] Classical.propDecidable

/-- Verbatim local copy of the §5 absolute endpoint task. -/
def EndpointSquareTask : Prop :=
  ClassicalInputs → ∀ (P : Geometry) (C : ℝ), 0 < C →
    ∃ C' K : ℝ, 0 < C' ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (G : PrimeGroups) (F : Endpoint) (N : ℕ),
        Admissible P x G → (N : ℝ) ≤ x ^ (2 : ℕ) →
        (∀ n, ‖F.alpha n‖ ≤ L x ^ C ∧ ‖F.residual n‖ ≤ L x ^ C) →
        (∑ n ∈ Finset.Icc 1 N,
          ‖endpoint G x F n * (markWeight G P.q (fun _ => P.ell) n : ℂ)‖ ^ 2) ≤
            K * N * L x ^ C'

abbrev DividingLabel (G : PrimeGroups) (g : Fin G.size) (n : ℕ) :=
  {p : Label G g // p.val ∣ n}

abbrev MarkCoordinate (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ)
    (g : Fin G.size) :=
  {f : Fin (t g) → Label G g // Function.Injective f ∧ ∀ j, (f j).val ∣ n}

abbrev MarkTuple (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ) :=
  {z : Tuple G t // admissibleMarks G t n z}

def dividingLabelEquiv (G : PrimeGroups) (g : Fin G.size) (n : ℕ) :
    DividingLabel G g n ≃ {p : ℕ // p ∈ (G.primes g).filter (fun p => p ∣ n)} where
  toFun p := ⟨p.val.val, by
    exact Finset.mem_filter.mpr ⟨p.val.property, p.property⟩⟩
  invFun p := ⟨⟨p.val, (Finset.mem_filter.mp p.property).1⟩,
    (Finset.mem_filter.mp p.property).2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

theorem dividingLabel_card (G : PrimeGroups) (g : Fin G.size) (n : ℕ) :
    Fintype.card (DividingLabel G g n) = omegaGroup G g n := by
  rw [Fintype.card_congr (dividingLabelEquiv G g n), Fintype.card_coe]
  rfl

def markCoordinateEquiv (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ)
    (g : Fin G.size) :
    MarkCoordinate G t n g ≃ (Fin (t g) ↪ DividingLabel G g n) where
  toFun f := ⟨fun j => ⟨f.val j, f.property.2 j⟩, by
    intro a b h
    apply f.property.1
    exact congrArg Subtype.val h⟩
  invFun f := ⟨fun j => (f j).val, ⟨by
    intro a b h
    apply f.injective
    apply Subtype.ext
    exact h, fun j => (f j).property⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    rfl
  right_inv f := by
    ext j
    rfl

theorem markCoordinate_card (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ)
    (g : Fin G.size) :
    Fintype.card (MarkCoordinate G t n g) =
      (omegaGroup G g n).descFactorial (t g) := by
  rw [Fintype.card_congr (markCoordinateEquiv G t n g), Fintype.card_embedding_eq,
    Fintype.card_fin, dividingLabel_card]

def markTupleEquiv (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ) :
    MarkTuple G t n ≃ ((g : Fin G.size) → MarkCoordinate G t n g) where
  toFun z := fun g => ⟨fun j => z.val g j,
    ⟨(z.property g).1, (z.property g).2⟩⟩
  invFun z := ⟨fun g j => (z g).val j, fun g => ⟨(z g).property.1, (z g).property.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    funext g j
    rfl
  right_inv z := by
    funext g
    apply Subtype.ext
    funext j
    rfl

theorem markTuple_card (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ) :
    Fintype.card (MarkTuple G t n) =
      ∏ g, (omegaGroup G g n).descFactorial (t g) := by
  rw [Fintype.card_congr (markTupleEquiv G t n), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro g hg
  exact markCoordinate_card G t n g

theorem mark_indicator_sum (G : PrimeGroups) (t : Fin G.size → ℕ) (n : ℕ) :
    (∑ z : Tuple G t, if admissibleMarks G t n z then (1 : ℂ) else 0) =
      (Fintype.card (MarkTuple G t n) : ℂ) := by
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun z => admissibleMarks G t n z)
    (f := fun _ => (1 : ℂ))]
  simp [MarkTuple, Fintype.card_subtype]

theorem weightedMarks_const_eq_markWeight (G : PrimeGroups) (q : ℝ)
    (t : Fin G.size → ℕ) (n : ℕ) :
    weightedMarks G q t (fun _ => (1 : ℂ)) n = (markWeight G q t n : ℂ) := by
  have hreal :
      (q ^ ((omega G n : ℤ) - ∑ g, (t g : ℤ)) *
        ∏ g, (mass G g)⁻¹ ^ t g) *
        ∏ g, ((omegaGroup G g n).descFactorial (t g) : ℝ) =
      q ^ ((omega G n : ℤ) - ∑ g, (t g : ℤ)) *
        ∏ g, ((omegaGroup G g n).descFactorial (t g) : ℝ) / (mass G g) ^ t g := by
    calc
      _ = q ^ ((omega G n : ℤ) - ∑ g, (t g : ℤ)) *
          ∏ g, ((mass G g)⁻¹ ^ t g *
            ((omegaGroup G g n).descFactorial (t g) : ℝ)) := by
          rw [Finset.prod_mul_distrib]
          ring
      _ = _ := by
          congr 1
          apply Finset.prod_congr rfl
          intro g hg
          rw [inv_pow]
          ring
  unfold weightedMarks markWeight
  rw [mark_indicator_sum, markTuple_card]
  push_cast
  simpa only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_zpow,
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_div,
    Complex.ofReal_natCast] using
      congrArg Complex.ofReal hreal

theorem markWeight_log_bound (P : Geometry) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ G : PrimeGroups, Admissible P x G → ∀ n : ℕ,
        markWeight G P.q (fun _ => P.ell) n ≤ L x ^ C := by
  obtain ⟨Cm, hCm⟩ := Erdos821.Blueprint.Analytic.mark_sup P P.ell
  let C := max Cm 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := by
    exact Real.tendsto_log_atTop.eventually_ge_atTop 1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCm, hL] with x hxmark hxL
  intro G hG n
  have hraw := hxmark G hG (fun _ => P.ell) (fun _ => (1 : ℂ)) 1
    (by intro g; exact le_rfl) (by norm_num) (by intro z; simp) n
  rw [weightedMarks_const_eq_markWeight] at hraw
  have hmass (g : Fin G.size) : 0 < mass G g :=
    lt_of_lt_of_le P.positive.2.2.1 (hG.2.2.1 g).1
  have hpos : 0 ≤ markWeight G P.q (fun _ => P.ell) n := by
    unfold markWeight
    apply mul_nonneg
    · exact (zpow_pos P.damping.1 _).le
    · apply Finset.prod_nonneg
      intro g hg
      apply div_nonneg
      · exact Nat.cast_nonneg _
      · exact pow_nonneg (le_of_lt (hmass g)) _
  have hCm_le : Cm ≤ max Cm 0 + 1 := by
    have h := le_max_left Cm 0
    linarith
  have hpow : L x ^ Cm ≤ L x ^ C := by
    apply Real.rpow_le_rpow_of_exponent_le hxL hCm_le
  calc
    markWeight G P.q (fun _ => P.ell) n ≤ L x ^ Cm := by
      simpa [Complex.norm_real, abs_of_nonneg hpos] using hraw
    _ ≤ L x ^ C := hpow

set_option backward.isDefEq.respectTransparency false in
theorem triple_factor_sum (M : ℕ) (hM : M ≠ 0)
    (f : ℕ → ℕ → ℕ → ℂ) :
    (∑ mh ∈ M.divisorsAntidiagonal, ∑ pr ∈ mh.2.divisorsAntidiagonal,
      f mh.1 pr.1 pr.2) =
      ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 M,
        if m * p * r = M then f m p r else 0 := by
  let s := M.divisorsAntidiagonal.sigma (fun mh => mh.2.divisorsAntidiagonal)
  let t := (((Finset.Icc 1 M).product (Finset.Icc 1 M)).product
    (Finset.Icc 1 M)).filter (fun mpr => mpr.1.1 * mpr.1.2 * mpr.2 = M)
  calc
    _ = ∑ a ∈ s, f a.1.1 a.2.1 a.2.2 := by rw [Finset.sum_sigma']
    _ = ∑ a ∈ t, f a.1.1 a.1.2 a.2 := by
      apply Finset.sum_bij (fun a _ => ((a.1.1, a.2.1), a.2.2))
      · intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_sigma.mp ha
        obtain ⟨heq1, _⟩ := Nat.mem_divisorsAntidiagonal.mp ha1
        obtain ⟨heq2, hpos⟩ := Nat.mem_divisorsAntidiagonal.mp ha2
        have hm : 0 < a.1.1 := Nat.pos_of_ne_zero
          (Nat.left_ne_zero_of_mem_divisorsAntidiagonal ha1)
        have hp : 0 < a.2.1 := Nat.pos_of_ne_zero
          (Nat.left_ne_zero_of_mem_divisorsAntidiagonal ha2)
        have hr : 0 < a.2.2 := Nat.pos_of_ne_zero
          (Nat.right_ne_zero_of_mem_divisorsAntidiagonal ha2)
        have heq : a.1.1 * a.2.1 * a.2.2 = M := by
          rw [Nat.mul_assoc, heq2, heq1]
        have hmle : a.1.1 ≤ M := by
          rw [← heq, Nat.mul_assoc]
          exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hr)
        have hple : a.2.1 ≤ M := by
          rw [← heq]
          calc
            a.2.1 ≤ a.1.1 * a.2.1 := Nat.le_mul_of_pos_left _ hm
            _ ≤ a.1.1 * a.2.1 * a.2.2 := Nat.le_mul_of_pos_right _ hr
        have hrle : a.2.2 ≤ M := heq ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmle⟩,
            Finset.mem_Icc.mpr ⟨hp, hple⟩⟩, Finset.mem_Icc.mpr ⟨hr, hrle⟩⟩, heq⟩
      · intro a ha b hb hab
        obtain ⟨_, ha2⟩ := Finset.mem_sigma.mp ha
        obtain ⟨_, hb2⟩ := Finset.mem_sigma.mp hb
        have haeq := (Nat.mem_divisorsAntidiagonal.mp ha2).1
        have hbeq := (Nat.mem_divisorsAntidiagonal.mp hb2).1
        have hm : a.1.1 = b.1.1 := congrArg (fun v => v.1.1) hab
        have hp : a.2.1 = b.2.1 := congrArg (fun v => v.1.2) hab
        have hr : a.2.2 = b.2.2 := congrArg (fun v : (ℕ × ℕ) × ℕ => v.2) hab
        have hh : a.1.2 = b.1.2 := by rw [← haeq, ← hbeq, hp, hr]
        have hfirst : a.1 = b.1 := Prod.ext hm hh
        have hsecond : a.2 = b.2 := Prod.ext hp hr
        exact Sigma.ext hfirst (heq_of_eq hsecond)
      · intro b hb
        obtain ⟨hb0, heq⟩ := Finset.mem_filter.mp hb
        obtain ⟨hbmp, hbr⟩ := Finset.mem_product.mp hb0
        obtain ⟨hbm, hbp⟩ := Finset.mem_product.mp hbmp
        have hp : 0 < b.1.2 := (Finset.mem_Icc.mp hbp).1
        have hr : 0 < b.2 := (Finset.mem_Icc.mp hbr).1
        refine ⟨⟨(b.1.1, b.1.2 * b.2), (b.1.2, b.2)⟩, ?_, rfl⟩
        exact Finset.mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
          ⟨by simpa [Nat.mul_assoc] using heq, hM⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hp hr).ne'⟩⟩
      · intro a _
        rfl
    _ = _ := by
      simp only [t, Finset.sum_filter, Finset.product_eq_sprod,
        Finset.sum_product]

theorem groupFreePart_ne_zero (G : PrimeGroups) (n : ℕ) :
    groupFreePart G n ≠ 0 := by
  unfold groupFreePart
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).ne_zero

theorem groupFreePart_dvd (G : PrimeGroups) (n : ℕ) (hn : n ≠ 0) :
    groupFreePart G n ∣ n := by
  calc
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
        Finset.sdiff_subset
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

def endpointFactors (x : ℝ) (F : Endpoint) : List (ℕ → ℂ) :=
  [fun m => F.alpha m * F.chi (m : ZMod F.modulus) * Analytic.mellin m F.sigma₀,
   fun (p : ℕ) => if F.lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ F.hi ∧ rough (W x) p
     then Analytic.mellin p F.sigma₁ else 0,
   F.residual]

theorem endpoint_eq_convList (G : PrimeGroups) (x : ℝ) (F : Endpoint) (n : ℕ) :
    endpoint G x F n = dirichletConvList (endpointFactors x F) (groupFreePart G n) := by
  let M := groupFreePart G n
  let a : ℕ → ℂ := fun m =>
    F.alpha m * F.chi (m : ZMod F.modulus) * Analytic.mellin m F.sigma₀
  let b : ℕ → ℂ := fun p =>
    if F.lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ F.hi ∧ rough (W x) p
      then Analytic.mellin p F.sigma₁ else 0
  let c := F.residual
  have hM : M ≠ 0 := by simpa [M] using groupFreePart_ne_zero G n
  have hsum := triple_factor_sum M hM (fun m p r => a m * b p * c r)
  have hfactor :
      dirichletConvList [a, b, c] M =
        ∑ mh ∈ M.divisorsAntidiagonal,
          ∑ pr ∈ mh.2.divisorsAntidiagonal, a mh.1 * b pr.1 * c pr.2 := by
    change (∑ d ∈ M.divisors, a d *
      ∑ p ∈ (M / d).divisors, b p * c ((M / d) / p)) = _
    calc
      _ = ∑ d ∈ M.divisors, a d *
          ∑ pr ∈ (M / d).divisorsAntidiagonal, b pr.1 * c pr.2 := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [← Nat.sum_divisorsAntidiagonal (fun p r => b p * c r)]
      _ = ∑ mh ∈ M.divisorsAntidiagonal, a mh.1 *
          ∑ pr ∈ mh.2.divisorsAntidiagonal, b pr.1 * c pr.2 := by
            rw [← Nat.sum_divisorsAntidiagonal
              (fun d h => a d * ∑ pr ∈ h.divisorsAntidiagonal, b pr.1 * c pr.2)]
      _ = ∑ mh ∈ M.divisorsAntidiagonal,
          ∑ pr ∈ mh.2.divisorsAntidiagonal, a mh.1 * b pr.1 * c pr.2 := by
            apply Finset.sum_congr rfl
            intro mh hmh
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro pr hpr
            ring
  have hendpoint :
      (∑ m ∈ Finset.Icc 1 M, ∑ p ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 M,
        if m * p * r = M ∧ F.lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ F.hi ∧ rough (W x) p then
          F.alpha m * F.chi (m : ZMod F.modulus) * mellin m F.sigma₀ *
            mellin p F.sigma₁ * F.residual r else 0) =
      ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 M,
        if m * p * r = M then a m * b p * c r else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro r hr
    by_cases heq : m * p * r = M
    · by_cases hc : F.lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ F.hi ∧ rough (W x) p
      · simp [heq, hc, a, b, c]
      · simp [heq, hc, a, b, c]
    · simp [heq, a, b, c]
  change (∑ m ∈ Finset.Icc 1 M, ∑ p ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 M,
      if m * p * r = M ∧ F.lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ F.hi ∧ rough (W x) p then
        F.alpha m * F.chi (m : ZMod F.modulus) * Analytic.mellin m F.sigma₀ *
          Analytic.mellin p F.sigma₁ * F.residual r else 0) =
    dirichletConvList [a, b, c] M
  calc
    _ = ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 M,
        if m * p * r = M then a m * b p * c r else 0 := hendpoint
    _ = ∑ mh ∈ M.divisorsAntidiagonal,
        ∑ pr ∈ mh.2.divisorsAntidiagonal, a mh.1 * b pr.1 * c pr.2 := hsum.symm
    _ = dirichletConvList [a, b, c] M := hfactor.symm

theorem endpointFactors_bound (x : ℝ) (F : Endpoint) (R : ℝ)
    (hR : 0 ≤ R) (hR1 : 1 ≤ R)
    (hcoef : ∀ n, ‖F.alpha n‖ ≤ R ∧ ‖F.residual n‖ ≤ R) :
    ∀ f ∈ endpointFactors x F, ∀ n, 0 < n → ‖f n‖ ≤ R := by
  intro f hf n hn
  simp only [endpointFactors, List.mem_cons, List.mem_singleton, List.not_mem_nil] at hf
  rcases hf with hf | hf | hf
  · subst f
    have hc : ‖F.chi (n : ZMod F.modulus)‖ ≤ 1 :=
      F.chi.norm_le_one _
    have hm : ‖Analytic.mellin n F.sigma₀‖ = 1 := by
      exact Erdos821.P5Core.norm_mellin _ _
    calc
      ‖F.alpha n * F.chi (n : ZMod F.modulus) * Analytic.mellin n F.sigma₀‖ =
          ‖F.alpha n‖ * ‖F.chi (n : ZMod F.modulus)‖ *
            ‖Analytic.mellin n F.sigma₀‖ := by simp [norm_mul]
      _ ≤ ‖F.alpha n‖ * 1 := by
        rw [hm, mul_one]
        exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ ≤ R := by simpa using (hcoef n).1
  · subst f
    by_cases hp : F.lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ F.hi ∧ rough (W x) n
    · simpa [hp] using hR1
    · simp [hp]
      exact hR
  · rcases hf with hf | hf
    · subst f
      exact (hcoef n).2
    · contradiction

theorem endpoint_norm_bound (x R : ℝ) (G : PrimeGroups) (F : Endpoint)
    (n : ℕ) (hn : 0 < n) (hR : 0 ≤ R) (hR1 : 1 ≤ R)
    (hcoef : ∀ n, ‖F.alpha n‖ ≤ R ∧ ‖F.residual n‖ ≤ R) :
    ‖endpoint G x F n‖ ≤ R ^ 3 * (n.divisors.card : ℝ) ^ 3 := by
  let M := groupFreePart G n
  have hM : M ≠ 0 := by simpa [M] using groupFreePart_ne_zero G n
  have hMdiv : M ∣ n := by
    simpa [M] using groupFreePart_dvd G n hn.ne'
  have hsub : M.divisors ⊆ n.divisors :=
    Nat.divisors_subset_of_dvd hn.ne' hMdiv
  have hcard : M.divisors.card ≤ n.divisors.card := Finset.card_le_card hsub
  have hlist : endpointFactors x F ≠ [] := by simp [endpointFactors]
  have hbound := Erdos821.Classical.dirichletConvList_norm_le R hR
    (endpointFactors x F) hlist (endpointFactors_bound x F R hR hR1 hcoef) M
    (Nat.pos_of_ne_zero hM)
  rw [endpoint_eq_convList]
  calc
    ‖dirichletConvList (endpointFactors x F) M‖ ≤ R ^ (endpointFactors x F).length *
        (M.divisors.card : ℝ) ^ (endpointFactors x F).length := hbound
    _ = R ^ 3 * (M.divisors.card : ℝ) ^ 3 := by
      simp [endpointFactors]
    _ ≤ R ^ 3 * (n.divisors.card : ℝ) ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.pow_le_pow_left hcard 3

def momentLogFactor (A : ℝ) : ℝ :=
  max 1 (max ((Real.log 2) ^ A) (3 ^ max A 0))

theorem logMoment_majorant (x Y A : ℝ) (hx : 4 ≤ x) (hL : 3 ≤ L x)
    (hY : 1 ≤ Y) (hYx : Y ≤ x ^ 2) :
    Real.log (2 * Y) ^ A ≤ momentLogFactor A * L x ^ max A 0 := by
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hargpos : 0 < 2 * Y := by positivity
  have hargupper : 2 * Y ≤ 2 * x ^ 2 := by nlinarith
  have hzupper : Real.log (2 * Y) ≤ 3 * L x := by
    change Real.log (2 * Y) ≤ 3 * Real.log x
    have hu := Real.log_le_log hargpos hargupper
    have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero _ hxpos.ne'
    rw [Real.log_mul (by norm_num) hx2ne, Real.log_pow] at hu
    norm_num at hu
    have hLlog : 3 ≤ Real.log x := by simpa [L] using hL
    nlinarith [hlog2le]
  have harglower : 2 ≤ 2 * Y := by nlinarith
  have hzlower : Real.log 2 ≤ Real.log (2 * Y) :=
    Real.log_le_log (by norm_num) harglower
  have hzpos : 0 < Real.log (2 * Y) := hlog2pos.trans_le hzlower
  by_cases hA : 0 ≤ A
  · have hD : max A 0 = A := max_eq_left hA
    have hpow := Real.rpow_le_rpow (x := Real.log (2 * Y))
      (y := 3 * L x) (z := A) (le_of_lt hzpos) hzupper hA
    have hmul : (3 * L x) ^ A = 3 ^ A * L x ^ A :=
      Real.mul_rpow (by norm_num) (le_of_lt hLpos)
    have hK : 3 ^ A ≤ momentLogFactor A := by
      dsimp [momentLogFactor]
      rw [hD]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    calc
      Real.log (2 * Y) ^ A ≤ (3 * L x) ^ A := hpow
      _ = 3 ^ A * L x ^ A := hmul
      _ ≤ momentLogFactor A * L x ^ max A 0 := by
        rw [hD]
        exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (le_of_lt hLpos) A)
  · have hAneg : A < 0 := lt_of_not_ge hA
    have hD : max A 0 = 0 := max_eq_right (le_of_lt hAneg)
    have hinv : (Real.log (2 * Y))⁻¹ ≤ (Real.log 2)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hlog2pos hzlower
    have hpow := Real.rpow_le_rpow (x := (Real.log (2 * Y))⁻¹)
      (y := (Real.log 2)⁻¹) (z := -A) (by positivity) hinv (by linarith)
    have hident (z : ℝ) : z ^ A = z⁻¹ ^ (-A) := by
      calc
        z ^ A = z ^ (-(-A)) := by congr 1 <;> ring
        _ = z⁻¹ ^ (-A) := Real.rpow_neg_eq_inv_rpow z (-A)
    have hK : (Real.log 2) ^ A ≤ momentLogFactor A := by
      dsimp [momentLogFactor]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    calc
      Real.log (2 * Y) ^ A = (Real.log (2 * Y))⁻¹ ^ (-A) := hident _
      _ ≤ (Real.log 2)⁻¹ ^ (-A) := hpow
      _ = (Real.log 2) ^ A := (hident _).symm
      _ ≤ momentLogFactor A := hK
      _ = momentLogFactor A * L x ^ max A 0 := by simp [hD]

theorem markWeight_nonneg (P : Geometry) (G : PrimeGroups) (x : ℝ)
    (hG : Admissible P x G) (n : ℕ) :
    0 ≤ markWeight G P.q (fun _ => P.ell) n := by
  have hmass (g : Fin G.size) : 0 < mass G g :=
    lt_of_lt_of_le P.positive.2.2.1 (hG.2.2.1 g).1
  unfold markWeight
  apply mul_nonneg
  · exact (zpow_pos P.damping.1 _).le
  · apply Finset.prod_nonneg
    intro g hg
    apply div_nonneg
    · exact Nat.cast_nonneg _
    · exact pow_nonneg (le_of_lt (hmass g)) _

theorem endpointSquareTask_proof : EndpointSquareTask := by
  intro inputs P C hC
  obtain ⟨Cm, hCmpos, hmark⟩ := markWeight_log_bound P
  obtain ⟨Cdiv, Kdiv, hKdiv, hdiv⟩ := inputs.divisors 6
  let D := max Cdiv 0
  let Klog := momentLogFactor Cdiv
  let Ctotal := 6 * C + 2 * Cm + D + 1
  let Ktotal := Kdiv * Klog
  have hD : 0 ≤ D := by dsimp [D]; exact le_max_right _ _
  have hKlog : 0 < Klog := by
    dsimp [Klog, momentLogFactor]
    positivity
  have hCtotal : 0 < Ctotal := by
    dsimp [Ctotal, D]
    positivity
  have hKtotal : 0 < Ktotal := by
    dsimp [Ktotal]
    exact mul_pos hKdiv hKlog
  have hLlarge : ∀ᶠ x : ℝ in atTop, 3 ≤ L x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 3
  have hxlarge : ∀ᶠ x : ℝ in atTop, 4 ≤ x := eventually_ge_atTop 4
  refine ⟨Ctotal, Ktotal, hCtotal, hKtotal, ?_⟩
  filter_upwards [hmark, hLlarge, hxlarge] with x hxmark hxL hx
  intro G F N hG hN hcoeff
  by_cases hNzero : N = 0
  · subst N
    simp [Ktotal, Ctotal]
  · have hNpos : 1 ≤ N := by omega
    have hLpos : 0 < L x := by linarith
    have hLreal : 1 ≤ L x := by linarith
    have hY : 1 ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hYx : (N : ℝ) ≤ x ^ 2 := hN
    have hlog := logMoment_majorant x (N : ℝ) Cdiv hx hxL hY hYx
    have hdivN := (hdiv (N : ℝ) hY).2
    have hmoment :
        (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 6) ≤
          Kdiv * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ Cdiv := by
      simpa using hdivN
    have hRpos : 0 < L x ^ C := Real.rpow_pos_of_pos hLpos C
    have hRnonneg : 0 ≤ L x ^ C := hRpos.le
    have hRone : 1 ≤ L x ^ C :=
      Real.one_le_rpow hLreal (le_of_lt hC)
    have hCmnonneg : 0 ≤ Cm := le_of_lt hCmpos
    have hbase : 0 ≤ 6 * C + 2 * Cm := by positivity
    have htotalExp : 6 * C + 2 * Cm + D ≤ Ctotal := by
      dsimp [Ctotal]
      linarith
    have hpowBase : (L x ^ C) ^ 6 = L x ^ (6 * C) := by
      calc
        (L x ^ C) ^ 6 = (L x ^ C) ^ (6 : ℝ) :=
          (Real.rpow_natCast (L x ^ C) 6).symm
        _ = L x ^ (C * 6) := (Real.rpow_mul (le_of_lt hLpos) C 6).symm
        _ = L x ^ (6 * C) := by rw [mul_comm]
    have hpowMark : (L x ^ Cm) ^ 2 = L x ^ (2 * Cm) := by
      calc
        (L x ^ Cm) ^ 2 = (L x ^ Cm) ^ (2 : ℝ) :=
          (Real.rpow_natCast (L x ^ Cm) 2).symm
        _ = L x ^ (Cm * 2) := (Real.rpow_mul (le_of_lt hLpos) Cm 2).symm
        _ = L x ^ (2 * Cm) := by rw [mul_comm]
    have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
        ‖endpoint G x F n *
          (markWeight G P.q (fun _ => P.ell) n : ℂ)‖ ^ 2 ≤
          L x ^ (6 * C + 2 * Cm) * (n.divisors.card : ℝ) ^ 6 := by
      have hnpos : 0 < n := by
        have h := Finset.mem_Icc.mp hn
        omega
      have hE := endpoint_norm_bound x (L x ^ C) G F n hnpos hRnonneg hRone hcoeff
      have hm := hxmark G hG n
      have hmpos := markWeight_nonneg P G x hG n
      have hmabs : ‖(markWeight G P.q (fun _ => P.ell) n : ℂ)‖ ≤ L x ^ Cm := by
        simpa [Complex.norm_real, abs_of_nonneg hmpos] using hm
      have hnorm :
          ‖endpoint G x F n *
            (markWeight G P.q (fun _ => P.ell) n : ℂ)‖ ≤
            ((L x ^ C) ^ 3 * (n.divisors.card : ℝ) ^ 3) * L x ^ Cm := by
        calc
          _ = ‖endpoint G x F n‖ *
              ‖(markWeight G P.q (fun _ => P.ell) n : ℂ)‖ := norm_mul _ _
          _ ≤ _ := mul_le_mul hE hmabs (norm_nonneg _) (by positivity)
      calc
        _ ≤ (((L x ^ C) ^ 3 * (n.divisors.card : ℝ) ^ 3) * L x ^ Cm) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
        _ = L x ^ (6 * C + 2 * Cm) * (n.divisors.card : ℝ) ^ 6 := by
          calc
            _ = L x ^ (6 * C) * (n.divisors.card : ℝ) ^ 6 * L x ^ (2 * Cm) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hpowBase, hpowMark]
            _ = (L x ^ (6 * C) * L x ^ (2 * Cm)) *
                (n.divisors.card : ℝ) ^ 6 := by ring
            _ = L x ^ (6 * C + 2 * Cm) *
                (n.divisors.card : ℝ) ^ 6 := by
              rw [← Real.rpow_add hLpos]
    have hsum :
        (∑ n ∈ Finset.Icc 1 N,
          ‖endpoint G x F n *
            (markWeight G P.q (fun _ => P.ell) n : ℂ)‖ ^ 2) ≤
          L x ^ (6 * C + 2 * Cm) *
            (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 6) := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 N,
            L x ^ (6 * C + 2 * Cm) * (n.divisors.card : ℝ) ^ 6 := by
          apply Finset.sum_le_sum
          intro n hn
          exact hpoint n hn
        _ = _ := by rw [← Finset.mul_sum]
    have hfinal0 :
        L x ^ (6 * C + 2 * Cm) *
            (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 6) ≤
          Ktotal * (N : ℝ) * L x ^ (6 * C + 2 * Cm + D) := by
      calc
        _ ≤ L x ^ (6 * C + 2 * Cm) *
            (Kdiv * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ Cdiv) :=
          mul_le_mul_of_nonneg_left hmoment (Real.rpow_nonneg (le_of_lt hLpos) _)
        _ ≤ Kdiv * Klog * (N : ℝ) *
            L x ^ (6 * C + 2 * Cm + D) := by
          have hmul := mul_le_mul_of_nonneg_left hlog
            (by positivity : 0 ≤ Kdiv * (N : ℝ) * L x ^ (6 * C + 2 * Cm))
          calc
            _ = (Kdiv * (N : ℝ) * L x ^ (6 * C + 2 * Cm)) *
                Real.log (2 * (N : ℝ)) ^ Cdiv := by ring
            _ ≤ (Kdiv * (N : ℝ) * L x ^ (6 * C + 2 * Cm)) *
                (Klog * L x ^ D) := hmul
            _ = Kdiv * Klog * (N : ℝ) *
                L x ^ (6 * C + 2 * Cm + D) := by
                  calc
                    _ = Kdiv * Klog * (N : ℝ) *
                        (L x ^ (6 * C + 2 * Cm) * L x ^ D) := by ring
                    _ = Kdiv * Klog * (N : ℝ) *
                        L x ^ (6 * C + 2 * Cm + D) := by
                          rw [← Real.rpow_add hLpos]
    have hfinal :
        (∑ n ∈ Finset.Icc 1 N,
          ‖endpoint G x F n *
            (markWeight G P.q (fun _ => P.ell) n : ℂ)‖ ^ 2) ≤
          Ktotal * N * L x ^ Ctotal := by
      calc
        _ ≤ Ktotal * (N : ℝ) * L x ^ (6 * C + 2 * Cm + D) :=
          hsum.trans hfinal0
        _ ≤ Ktotal * (N : ℝ) * L x ^ Ctotal := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hLreal htotalExp
    simpa using hfinal

end Erdos821.P6Sq

end
end

-- Source module Erdos821.P7.Pointwise
section
noncomputable section
open Filter
open scoped ContDiff

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

theorem cutoff_bound (psi : ℝ → ℝ) (hc : Continuous psi)
    (hs : Function.support psi ⊆ Set.Icc 1 2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y, psi y ≤ B := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 1, le_max_right _ _, ?_⟩
  intro y
  by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
  · have hb : |psi y| ≤ M := by simpa only [Real.norm_eq_abs] using hM y hy
    exact (le_abs_self (psi y)).trans (hb.trans (le_max_left _ _))
  · have hzero : psi y = 0 := by
      by_contra hne
      exact hy (hs hne)
    rw [hzero]
    exact zero_le_one.trans (le_max_right _ _)

theorem polylog_mul_exp_sqrt_bound (B A x : ℝ) (hB : 1 ≤ B) (hA : 0 ≤ A)
    (hL : 1 ≤ L x) :
    B * L x ^ A * Real.exp (2 * Real.sqrt (L x)) ≤
      Real.exp ((Real.log B + 2 * A + 2) * Real.sqrt (L x)) := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hLp : 0 < L x := zero_lt_one.trans_le hL
  have hs : 1 ≤ Real.sqrt (L x) := by
    simpa using Real.sqrt_le_sqrt hL
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogL : Real.log (L x) ≤ 2 * Real.sqrt (L x) := by
    have h := Real.log_le_rpow_div hLp.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  conv_lhs => rw [← Real.exp_log hBp, Real.rpow_def_of_pos hLp, ← Real.exp_add,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hlogL hA
  nlinarith

/-- Pointwise candidate control, uniform in every fixed rough-slot index.
Only the eventual threshold depends on that index. -/
theorem candidate_pointwise_bound (δ : ℝ) (C : CandidateData) (hC : C.Geometry δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ jstar : ℕ, ∀ᶠ x : ℝ in atTop,
      ∀ u : ℕ, C.weighted x jstar u ≤ Real.exp (K * Real.sqrt (L x)) := by
  have hD : C.bands.Valid := hC.1
  rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hcont, hsupp, hpsi0, _⟩
  obtain ⟨B, hB, hpsi⟩ := cutoff_bound C.psi hcont.continuous hsupp
  obtain ⟨A, hA, hmark⟩ := Erdos821.P6Sq.markWeight_log_bound C.bands.geometry
  let K := Real.log B + 2 * A + 2
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  refine ⟨K, by dsimp [K]; linarith, ?_⟩
  intro jstar
  have hDcopy := hD
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, _, _, hdata⟩ := hDcopy
  filter_upwards [bandCoefficient_exp_bound C.bands hD jstar, hmark, hdata,
    eventually_ge_atTop (5 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hQ hP hg hx hL
  change 1 ≤ L x at hL
  intro u
  by_cases hu : C.weighted x jstar u = 0
  · rw [hu]
    exact (Real.exp_pos _).le
  · have hx0 : 0 < x := by linarith
    obtain ⟨hux, hxu⟩ := weighted_interval_support C hsupp x hx0 jstar u hu
    have hu0 : 0 < u := by exact_mod_cast hx0.trans_le hux
    have hv : 0 < groupFreePart (C.bands.groups x) u :=
      Erdos821.S56Core.groupFreePart_pos _ _
    have hvu : groupFreePart (C.bands.groups x) u ≤ u :=
      Nat.le_of_dvd hu0 (Erdos821.S56Core.groupFreePart_dvd _ _ hu0)
    have hvx : (groupFreePart (C.bands.groups x) u : ℝ) ≤ 5 * x := by
      have hvu' : (groupFreePart (C.bands.groups x) u : ℝ) ≤ u := by exact_mod_cast hvu
      linarith
    have hQ' := hQ _ hv hvx
    have hP' := hP (C.bands.groups x) hg.1 u
    have hmark0 := markWeight_nonneg (C.bands.groups x) C.bands.geometry.q
      C.bands.geometry.damping.1.le (fun _ => C.bands.geometry.ell) u
    have hweight0 : 0 ≤ C.bands.weight x jstar u :=
      mul_nonneg (bandCoefficient_nonneg _ _ _ _) hmark0
    have hweight : C.bands.weight x jstar u ≤
        Real.exp (2 * Real.sqrt (L x)) * L x ^ A :=
      mul_le_mul hQ' hP' hmark0 (Real.exp_pos _).le
    calc
      C.weighted x jstar u ≤ (Real.exp (2 * Real.sqrt (L x)) * L x ^ A) * B :=
        mul_le_mul hweight (hpsi _) (hpsi0 _)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _))
      _ = B * L x ^ A * Real.exp (2 * Real.sqrt (L x)) := by ring
      _ ≤ Real.exp (K * Real.sqrt (L x)) :=
        polylog_mul_exp_sqrt_bound B A x hB hA.le hL

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.FreeWindowTask
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- The ordinary product tested against psi, averaged harmonically over
only the distinguished free slot. The complementary product remains literal. -/
def freeWindowKernel (C : CandidateData) (x : ℝ) (jstar : ℕ) (s : C.bands.Slot x)
    (v r : ℕ) : ℝ :=
  ∑ p : C.bands.SlotValue x jstar s,
    (p.val : ℝ)⁻¹ * ((p.val : ℝ) * v * r) * C.psi (((p.val : ℝ) * v * r) / x)

theorem freeWindowKernel_nonneg (C : CandidateData) (hpsi : ∀ y, 0 ≤ C.psi y)
    (x : ℝ) (jstar : ℕ) (s : C.bands.Slot x) (v r : ℕ) :
    0 ≤ freeWindowKernel C x jstar s v r := by
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    (hpsi _)

/-- Bounded analytic conversion of a multiplicative prime-window estimate
and deterministic product placement into the candidate's free-slot kernel
bounds. This is a proof obligation; no proof is assumed.

Upper outline: take `B ≥ 1` from `P7Core.cutoff_bound`. A supported summand
has U in [x,2x], hence U*psi(U/x) ≤ 2*B*x, and its prime lies in [y,2y],
where y=x/(r*restProduct). If a supported summand exists, its membership
in Q0 gives y ≥ exp(c₁*s'*L)/2; this tends to infinity uniformly and gives
log y ≥ c₁*s'*L/2 eventually. Apply PrimeWindowHarmonicTask at a=1,b=2.
If no supported summand exists, the kernel is zero.

Lower outline: obtain epsilon,sigma from CandidatePlacementTask and a,b,c
from the geometry's positivity interval for psi. By free_slot_harmonic_bounds,
Q0 has a value, so restore any such value to a RestLists choice and transport
its prefix event using prefixMidpointEvent_restoreList. Placement and
outsideSlotProduct_restoreList put [a*y,b*y] inside Q0 when r≤x^sigma.
The lower endpoint gives y→∞ uniformly; the upper gives
log y ≤ c₂*s'*L (b>1). Every window prime contributes U*psi(U/x) ≥ c*x.
Apply PrimeWindowHarmonicTask at a,b and use the literal prime-set inclusion.

All constants and epsilon,sigma precede jstar. This task has no P harmonic
averaging, prefix-probability bound, HQ lower bound or candidate mass identity.
The two pending input tasks are explicit hypotheses of the statement. -/
def FreeWindowBoundsTask : Prop :=
  PrimeWindowHarmonicTask → CandidatePlacementTask → ClassicalInputs →
    ∀ (δ : ℝ) (C : CandidateData), C.Geometry δ →
      ∃ epsilon sigma kmin kmax : ℝ, 0 < epsilon ∧
        epsilon < (C.bands.c₂ - C.bands.c₁) / 4 ∧
        0 < sigma ∧ 0 < kmin ∧ 0 < kmax ∧
        ∀ jstar : ℕ, C.j₀ ≤ jstar → ∀ᶠ x : ℝ in atTop,
          ∀ s : C.bands.Slot x, s.1.val = 0 → s.2.val = 0 →
            ∀ z : RestLists C.bands x jstar s, ∀ r : ℕ, 0 < r →
              freeWindowKernel C x jstar s (restProduct C.bands z) r ≤ kmax * (x / L x) ∧
              (restPrefixEvent C epsilon s z → (r : ℝ) ≤ x ^ sigma →
                kmin * (x / L x) ≤ freeWindowKernel C x jstar s (restProduct C.bands z) r)

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.ConditionedMass
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

/-- Every product tested against the compact cutoff has finite support in
the P-part. The multiplier can be arbitrary. -/
theorem cutoff_product_summable (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2)
    (x : ℝ) (hx : 0 < x) (v : ℕ) (hv : 0 < v) (f : ℕ → ℝ) :
    Summable (fun r : ℕ => f r * ((v : ℝ) * r) *
      C.psi (((v : ℝ) * r) / x)) := by
  apply summable_of_hasFiniteSupport
  apply (Finset.finite_toSet (Finset.range (⌊2 * x⌋₊ + 1))).subset
  intro r hr
  by_contra hnot
  have hlarge : ⌊2 * x⌋₊ < r := by
    simp only [Finset.mem_coe, Finset.mem_range] at hnot
    omega
  have hp := psi_zero_of_product_gt C hpsi x hx v r
    (hlarge.trans_le (Nat.le_mul_of_pos_left r hv))
  simp only [Nat.cast_mul] at hp
  exact hr (by simp only [hp, mul_zero])

theorem freeWindow_weighted_summable (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2)
    (x : ℝ) (hx : 0 < x) (jstar : ℕ) (s : C.bands.Slot x)
    (v : ℕ) (hv : 0 < v) (f : ℕ → ℝ) :
    Summable (fun r : ℕ => f r * freeWindowKernel C x jstar s v r) := by
  apply summable_of_hasFiniteSupport
  apply (Finset.finite_toSet (Finset.range (⌊2 * x⌋₊ + 1))).subset
  intro r hr
  by_contra hnot
  have hlarge : ⌊2 * x⌋₊ < r := by
    simp only [Finset.mem_coe, Finset.mem_range] at hnot
    omega
  have hz : freeWindowKernel C x jstar s v r = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hp := psi_zero_of_product_gt C hpsi x hx (p.val * v) r
      (hlarge.trans_le (Nat.le_mul_of_pos_left r
        (Nat.mul_pos (slotValue_pos C.bands p) hv)))
    simp only [Nat.cast_mul] at hp
    simp only [hp, mul_zero]
  exact hr (by simp only [hz, mul_zero])

/-- Exact conditioning on one Q coordinate. The factorial normalization and
the reciprocal weight of every remaining labelled coordinate are retained. -/
theorem candidate_mass_free_window (C : CandidateData)
    (hpsi : Function.support C.psi ⊆ Set.Icc 1 2)
    (x : ℝ) (hx : 0 < x) (jstar : ℕ) (s : C.bands.Slot x)
    (hfree : ∀ z : C.bands.Lists x jstar,
      Erdos821.S56Core.GroupFree (C.bands.groups x) (C.bands.listProduct z)) :
    C.mass x jstar =
      ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
        ∑ z : RestLists C.bands x jstar s, (restProduct C.bands z : ℝ)⁻¹ *
          ∑' r : ℕ, groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
            freeWindowKernel C x jstar s (restProduct C.bands z) r := by
  rw [candidate_mass_harmonic C hpsi x hx jstar hfree,
    harmonic_test_split C.bands x jstar s]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  simp only [listProduct_restoreList, Nat.cast_mul]
  have hs (p : C.bands.SlotValue x jstar s) : Summable (fun r : ℕ =>
      (p.val : ℝ)⁻¹ * (groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
        ((p.val : ℝ) * restProduct C.bands z * r) *
          C.psi (((p.val : ℝ) * restProduct C.bands z * r) / x))) := by
    simpa only [Nat.cast_mul] using
      (cutoff_product_summable C hpsi x hx (p.val * restProduct C.bands z)
        (Nat.mul_pos (slotValue_pos C.bands p) (restProduct_pos C.bands z))
        (groupHarmonicTerm C.bands.geometry (C.bands.groups x))).mul_left (p.val : ℝ)⁻¹
  calc
    _ = ∑ p : C.bands.SlotValue x jstar s, ∑' r : ℕ,
        (p.val : ℝ)⁻¹ * (groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
          ((p.val : ℝ) * restProduct C.bands z * r) *
            C.psi (((p.val : ℝ) * restProduct C.bands z * r) / x)) := by
      apply Finset.sum_congr rfl
      intro p _
      exact (tsum_mul_left).symm
    _ = ∑' r : ℕ, ∑ p : C.bands.SlotValue x jstar s,
        (p.val : ℝ)⁻¹ * (groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
          ((p.val : ℝ) * restProduct C.bands z * r) *
            C.psi (((p.val : ℝ) * restProduct C.bands z * r) / x)) :=
      (Summable.tsum_finsetSum (fun p _ => hs p)).symm
    _ = _ := by
      apply tsum_congr
      intro r
      rw [freeWindowKernel, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring

theorem eventually_candidate_mass_free_window (C : CandidateData) (δ : ℝ)
    (hC : C.Geometry δ) :
    ∀ᶠ x : ℝ in atTop, ∀ jstar : ℕ, ∀ s : C.bands.Slot x,
      C.mass x jstar =
        ((C.bands.r₀.factorial : ℝ) ^ (C.bands.last x + 1))⁻¹ *
          ∑ z : RestLists C.bands x jstar s, (restProduct C.bands z : ℝ)⁻¹ *
            ∑' r : ℕ, groupHarmonicTerm C.bands.geometry (C.bands.groups x) r *
              freeWindowKernel C x jstar s (restProduct C.bands z) r := by
  rcases hC with ⟨hD, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hpsi, _, _⟩
  filter_upwards [eventually_listProduct_groupFree C.bands hD, eventually_gt_atTop 0]
    with x hx hx0
  exact fun jstar s => candidate_mass_free_window C hpsi x hx0 jstar s (hx jstar)

end Erdos821.P7Core

end
end

-- Source module Erdos821.P7.HarmonicPLower
section
noncomputable section
open Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace Erdos821.P7Core
open Erdos821.Blueprint Erdos821.Blueprint.Analytic

abbrev SingleGroupChoice (G : PrimeGroups) := (g : Fin G.size) → Label G g

def singleGroupProduct {G : PrimeGroups} (z : SingleGroupChoice G) : ℕ :=
  ∏ g, (z g).val

theorem singleGroupProduct_pos {G : PrimeGroups} (z : SingleGroupChoice G) :
    0 < singleGroupProduct z := by
  exact Finset.prod_pos (fun g _ => (G.prime g _ (z g).property).pos)

/-- A prime from a specified group can divide the product only at that
group's own coordinate. -/
theorem singleGroupProduct_dvd_iff {G : PrimeGroups} (z : SingleGroupChoice G)
    (g : Fin G.size) (p : ℕ) (hp : p ∈ G.primes g) :
    p ∣ singleGroupProduct z ↔ p = (z g).val := by
  constructor
  · intro hdvd
    obtain ⟨h, _, hdiv⟩ := ((G.prime g p hp).prime.dvd_finsetProd_iff
      (fun h : Fin G.size => (z h).val)).mp hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq (G.prime g p hp)
      (G.prime h _ (z h).property)).mp hdiv
    have hph : p ∈ G.primes h := heq.symm ▸ (z h).property
    have hh : h = g := by
      by_contra hne
      exact Finset.disjoint_left.mp (G.disjoint g h (Ne.symm hne)) hp hph
    subst h
    exact heq
  · intro heq
    rw [heq]
    exact Finset.dvd_prod_of_mem (fun h : Fin G.size => (z h).val) (Finset.mem_univ g)

theorem singleGroupProduct_injective (G : PrimeGroups) :
    Function.Injective (singleGroupProduct (G := G)) := by
  intro z w heq
  funext g
  apply Subtype.ext
  have hdiv : (z g).val ∣ singleGroupProduct w := by
    rw [← heq]
    exact (singleGroupProduct_dvd_iff z g _ (z g).property).2 rfl
  exact (singleGroupProduct_dvd_iff w g _ (z g).property).1 hdiv

theorem singleGroupProduct_omegaGroup {G : PrimeGroups} (z : SingleGroupChoice G)
    (g : Fin G.size) : omegaGroup G g (singleGroupProduct z) = 1 := by
  have heq : (G.primes g).filter (fun p => p ∣ singleGroupProduct z) = {(z g).val} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdiv⟩
      exact (singleGroupProduct_dvd_iff z g p hp).1 hdiv
    · intro hp
      subst p
      exact ⟨(z g).property, (singleGroupProduct_dvd_iff z g _ (z g).property).2 rfl⟩
  simp only [omegaGroup, heq, Finset.card_singleton]

theorem singleGroupProduct_omega {G : PrimeGroups} (z : SingleGroupChoice G) :
    omega G (singleGroupProduct z) = G.size := by
  simp [omega, singleGroupProduct_omegaGroup]

theorem singleGroupProduct_pure {G : PrimeGroups} (z : SingleGroupChoice G) :
    groupFreePart G (singleGroupProduct z) = 1 := by
  have hsub : (singleGroupProduct z).primeFactors ⊆ Finset.univ.biUnion G.primes := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨g, _, hpg⟩ := (hpprime.prime.dvd_finsetProd_iff
      (fun g : Fin G.size => (z g).val)).mp hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq hpprime (G.prime g _ (z g).property)).mp hpg
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, heq.symm ▸ (z g).property⟩
  simp [groupFreePart, Finset.sdiff_eq_empty_iff_subset.mpr hsub]

theorem singleGroupProduct_markWeight {G : PrimeGroups} (z : SingleGroupChoice G)
    (q : ℝ) :
    markWeight G q (fun _ => 1) (singleGroupProduct z) = ∏ g, (mass G g)⁻¹ := by
  simp [markWeight, singleGroupProduct_omega, singleGroupProduct_omegaGroup]

theorem singleGroupProduct_harmonicTerm {G : PrimeGroups} (z : SingleGroupChoice G)
    (P : Geometry) (hell : P.ell = 1) :
    groupHarmonicTerm P G (singleGroupProduct z) =
      ∏ g, (mass G g)⁻¹ * ((z g).val : ℝ)⁻¹ := by
  simp only [groupHarmonicTerm, singleGroupProduct_pos, singleGroupProduct_pure,
    and_self, ite_true, hell, singleGroupProduct_markWeight]
  simp only [singleGroupProduct, Nat.cast_prod, div_eq_mul_inv, Finset.prod_inv_distrib,
    Finset.prod_mul_distrib]

/-- The squarefree family with one prime from each group has normalized
marked harmonic mass exactly one. -/
theorem singleGroupChoice_harmonic_sum (P : Geometry) (G : PrimeGroups)
    (hell : P.ell = 1) (hmass : ∀ g, 0 < mass G g) :
    (∑ z : SingleGroupChoice G, groupHarmonicTerm P G (singleGroupProduct z)) = 1 := by
  simp_rw [singleGroupProduct_harmonicTerm _ P hell]
  rw [← Fintype.prod_sum (fun g (p : Label G g) => (mass G g)⁻¹ * (p.val : ℝ)⁻¹)]
  have hgroup (g : Fin G.size) :
      (∑ p : Label G g, (mass G g)⁻¹ * (p.val : ℝ)⁻¹) = 1 := by
    rw [← Finset.mul_sum]
    have heq : (∑ p : Label G g, (p.val : ℝ)⁻¹) = mass G g := by
      simpa only [mass, one_div] using
        Finset.sum_coe_sort (G.primes g) (fun p : ℕ => (p : ℝ)⁻¹)
    rw [heq, inv_mul_cancel₀ (hmass g).ne']
  simp only [hgroup, Finset.prod_const_one]

theorem group_harmonic_ge_one (P : Geometry) (G : PrimeGroups) (hell : P.ell = 1)
    (hmass : ∀ g, 0 < mass G g) (hsum : Summable (groupHarmonicTerm P G)) :
    1 ≤ ∑' r, groupHarmonicTerm P G r := by
  let s : Finset ℕ := Finset.univ.image (singleGroupProduct (G := G))
  have hsumone : (∑ r ∈ s, groupHarmonicTerm P G r) = 1 := by
    rw [Finset.sum_image (singleGroupProduct_injective G).injOn]
    exact singleGroupChoice_harmonic_sum P G hell hmass
  rw [← hsumone]
  exact hsum.sum_le_tsum s (fun r _ => groupHarmonicTerm_nonneg P G r)

theorem harmonicP_ge_one (D : BandData) (hD : D.Valid) (hell : D.geometry.ell = 1) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ D.harmonicP x := by
  obtain ⟨C, hs⟩ := harmonicP_summable_polylog D hD
  obtain ⟨_, _, _, _, _, _, _, _, cmin, cmax, _, _, hv⟩ := hD
  filter_upwards [hs, hv] with x hx hvx
  have hmass (g : Fin (D.groups x).size) : 0 < mass (D.groups x) g :=
    D.geometry.positive.2.2.1.trans_le (hvx.1.2.2.1 g).1
  exact group_harmonic_ge_one D.geometry (D.groups x) hell hmass hx.1

theorem geometry_harmonicP_ge_one (C : CandidateData) (δ : ℝ) (hC : C.Geometry δ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ C.bands.harmonicP x := by
  rcases hC with ⟨hD, _, _, _, _, _, _, _, _, _, hell, _⟩
  exact harmonicP_ge_one C.bands hD hell

end Erdos821.P7Core

end
end
