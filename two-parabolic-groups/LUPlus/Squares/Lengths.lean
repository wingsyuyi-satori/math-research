module

public import LUPlus.Squares.Clear

@[expose] public section

/-!
# Continuant zero lengths

Both parities are admitted. The change of signs below acts on the
lower powers, so the same procedure works at every list length.
-/

namespace LU.Squares

open LU.Arithmetic LU.Continuant

def zeroLengths (q : ℚ) : Set ℕ :=
  {k | ∃ w : List ℤ, Nonzero w ∧ w.length = k ∧ D q w = 0}

def zeroCost (n : ℤ) : ℕ :=
  if n = 2 then 2 else if n = 3 ∨ n = 4 then 3 else
    if n%2 = 0 ∨ n = -3 ∨ n = 5 then 5 else 7

theorem zeroLengths_neg {q : ℚ} (hq : q ≠ 0) : zeroLengths (-q) = zeroLengths q := by
  have sub (r : ℚ) (hr : r ≠ 0) : zeroLengths r ⊆ zeroLengths (-r) := by
    rintro k ⟨w,hw,rfl,hz⟩
    obtain ⟨hm,hl,he⟩ := negateLower_spec r false w hw
    refine ⟨negateLower false w,hm,hl,?_⟩
    by_cases hp : w.length % 2 = 0
    · rw [← ((alt_row (-r) false _).1 (by rw [hl]; exact hp)).1,he,
        ((alt_row r false w).1 hp).1,hz]
    · have hz' := (off_zero_iff hr false w).mpr (by rw [ite_eq_right hp,hz])
      rw [← he] at hz'
      have hx := (off_zero_iff (neg_ne_zero.mpr hr) false _).mp hz'
      rwa [ite_eq_right (by rw [hl]; exact hp)] at hx
  exact Set.Subset.antisymm (by simpa using sub (-q) (neg_ne_zero.mpr hq)) (sub q hq)

theorem upper_bound (n : ℤ) (hn : 1 < |n|) :
    ∃ k ∈ zeroLengths (square n), k ≤ zeroCost n := by
  by_cases h2 : n = 2
  · subst n
    refine ⟨2,⟨[1,-4],by norm_num [Nonzero],rfl,?_⟩,by decide⟩
    norm_num [D,ratRev,square]
  by_cases h3 : n = 3
  · subst n
    refine ⟨3,⟨[-2,1,18],by norm_num [Nonzero],rfl,?_⟩,by decide⟩
    norm_num [D,ratRev,square]
  by_cases h4 : n = 4
  · subst n
    refine ⟨3,⟨[2,-1,16],by norm_num [Nonzero],rfl,?_⟩,by decide⟩
    norm_num [D,ratRev,square]
  by_cases hm : n = -3
  · subst n
    refine ⟨5,⟨[2,1,-1,1,207],by norm_num [Nonzero],rfl,?_⟩,by decide⟩
    norm_num [D,ratRev,square]
  obtain ⟨w,hw,hl,ho,hz,_⟩ := trim_length (squareCost_mem n hn)
  refine ⟨w.length,⟨w,hw,rfl,?_⟩,?_⟩
  · have h := (off_zero_iff (square_ne hn) false w).mp hz
    rwa [ite_eq_right (by omega : w.length % 2 ≠ 0)] at h
  · simpa [squareCost,zeroCost,h2,h3,h4,hm] using hl

end LU.Squares
