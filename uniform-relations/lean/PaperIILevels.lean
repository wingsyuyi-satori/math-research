module

public import PaperIISecond

@[expose] public section
/-! The dyadic levels of the first family and the mass of one choice. -/
namespace PaperII.Levels
open Finset
noncomputable section

abbrev Choice := ℕ × ℤ

def plus (N : ℕ) : Finset ℤ := (Ico N (N*2)).image fun i : ℕ => (i:ℤ)
def signedBand (N : ℕ) := plus N ∪ (plus N).image (fun i => -i)
def options (m R : ℕ) := (range R).biUnion fun k =>
  (signedBand (m*2^k)).image (fun i => (k,i))
def weight (x : Choice) : ℝ := ((2:ℝ)^(x.1+1))⁻¹

variable {N m R : ℕ} {x y : Choice} {i : ℤ}

theorem plus_info (hN : 0 < N) (h : i ∈ plus N) : 0 < i ∧ N ≤ i.natAbs ∧ i.natAbs < N*2 := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2⟩ := mem_Ico.mp hn
  exact ⟨by exact_mod_cast hN.trans_le h1,by simpa using h1,by simpa using h2⟩

theorem band_info (hN : 0 < N) (h : i ∈ signedBand N) : N ≤ i.natAbs ∧ i.natAbs < N*2 := by
  rcases mem_union.mp h with h|h
  · exact (plus_info hN h).2
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  simpa using (plus_info hN hj).2

theorem band_card (hN : 0 < N) : #(signedBand N) = N*2 := by
  have hd : Disjoint (plus N) ((plus N).image fun i => -i) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    have h1 := (plus_info hN hi).1
    have h2 := (plus_info hN hj').1
    omega
  have hc : #(plus N) = N := by
    have hi : Function.Injective (fun i : ℕ => (i:ℤ)) := fun _ _ h => Int.natCast_inj.mp h
    rw [plus,card_image_iff.mpr hi.injOn,Nat.card_Ico]
    omega
  rw [signedBand,card_union_of_disjoint hd,card_image_iff.mpr neg_injective.injOn,hc]
  omega

theorem option_info (hm : 0 < m) (h : x ∈ options m R) :
    x.1 < R ∧ m*2^x.1 ≤ x.2.natAbs ∧ x.2.natAbs < m*2^(x.1+1) := by
  obtain ⟨k,hk,h⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have he := band_info (by positivity) hj
  exact ⟨mem_range.mp hk,he.1,by simpa [pow_succ,mul_assoc] using he.2⟩

theorem before (hm : 0 < m) (hx : x ∈ options m R) (hy : y ∈ options m R)
    (h : x.1 < y.1) : x.2.natAbs < y.2.natAbs :=
  (option_info hm hx).2.2.trans_le ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)).trans (option_info hm hy).2.1)

theorem unique (hm : 0 < m) (hx : x ∈ options m R) (hy : y ∈ options m R)
    (h : x.2 = y.2) : x = y := by
  apply Prod.ext _ h
  rcases lt_trichotomy x.1 y.1 with hl|hl|hl
  · exact (ne_of_lt (before hm hx hy hl) (congrArg Int.natAbs h)).elim
  · exact hl
  exact (ne_of_lt (before hm hy hx hl) (congrArg Int.natAbs h.symm)).elim

theorem level_sum (hm : 0 < m) (R : ℕ) :
    (∑ x ∈ options m R, weight x) = (R:ℝ)*m := by
  rw [options,sum_biUnion]
  · have he (k : ℕ) (_ : k ∈ range R) :
        ∑ x ∈ (signedBand (m*2^k)).image (fun j => (k,j)), weight x = (m:ℝ) := by
      have hi : Function.Injective (fun j : ℤ => (k,j)) := fun _ _ h => congrArg Prod.snd h
      rw [sum_image hi.injOn]
      simp only [weight,sum_const,band_card (by positivity : 0 < m*2^k),nsmul_eq_mul]
      push_cast
      rw [pow_succ]
      field_simp
    rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul]
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,_,ha⟩ := mem_image.mp hp
  obtain ⟨b,_,hb⟩ := mem_image.mp hq
  exact hij (congrArg Prod.fst (ha.trans hb.symm))

end
end PaperII.Levels
