module

public import LUPlus.Bridge.Finite
public import LUPlus.Bridge.Cover
public import LUPlus.Bridge.Terminal
public import LUPlus.Bridge.Near

@[expose] public section

/-!
# One prescribed parabolic on the upper half of the interval

The equivalence below concerns two universally quantified assertions.
In the reverse implication the test is applied at several parameters.
No assertion that either side holds is made here.
-/

namespace LU.Bridge

open LU.Parabolic LU.Arithmetic

def interval : Prop :=
  ∀ s t : ℕ, 1 < t → s.Coprime t → 2*t < s → s < 4*t →
    cusp t.minFac ((s:ℚ)/t)

def full : Prop :=
  ∀ (s : ℤ) (t : ℕ), 1 < t → s.natAbs.Coprime t → 0 < s.natAbs → s.natAbs < 4*t →
    upper (1/(t:ℚ)) ∈ group ((s:ℚ)/t)

theorem in_band (h : interval) (s t : ℕ) (ht : 1 < t) (hc : s.Coprime t)
    (hl : 2*t < s) (hu : s < 4*t) :
    upper (1/(t:ℚ)) ∈ group ((s:ℚ)/t) := by
  have hs : 0 < s := by omega
  have hp := Nat.minFac_prime (show t ≠ 1 by omega)
  obtain ⟨J,k,hk,hend⟩ := terminal s t t.minFac hs ht hp hc (Nat.minFac_dvd t)
  apply transport hs (by omega) hc hp
  have hq : (s:ℚ)/t ≠ 0 := by positivity
  refine finite_test (J := J) hp.ne_zero hq hk (h s t ht hc hl hu) ?_ hend
  intro j hj _
  obtain ⟨a,b,hb,hab,hl',hu',hm,he⟩ := near s t j ht hc hl hu hj
  have ha := h a b hb hab hl' hu'
  rw [hm] at ha
  rcases he with he|he
  · left
    rwa [he] at ha
  · right
    rwa [he] at ha

theorem whole_interval (h : interval) (s t : ℕ) (ht : 1 < t) (hc : s.Coprime t)
    (hs : 0 < s) (hu : s < 4*t) :
    upper (1/(t:ℚ)) ∈ group ((s:ℚ)/t) := by
  rcases cover s t hs ht hc hu with ⟨rfl,rfl⟩|⟨k,a,b,_,hb,hab,hl',hu',he⟩
  · simpa using small_input
  have ha := in_band h a b hb hab hl' hu'
  rw [he,mul_comm ((s:ℚ)/t),← Int.cast_natCast k] at ha
  exact (lifting s t hs ht hc).mp
    (fractional_of_reciprocal hb (group_multiple ((s:ℚ)/t) (k:ℤ) ha))

theorem reduction : full ↔ interval := by
  constructor
  · intro h s t ht hc hl hu
    have hh : upper (1/(t:ℚ)) ∈ group ((s:ℚ)/t) := by
      simpa only [Int.cast_natCast] using h (s:ℤ) t ht
        (by simpa only [Int.natAbs_natCast] using hc) (by omega) (by simpa using hu)
    have hu' := divisor_shift (by omega : t ≠ 0) (Nat.minFac_dvd t) hh
    exact (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hu') _).mp
      (by simpa using lower_mem ((s:ℚ)/t) 1)
  · intro h s t ht hc hs hu
    rw [group_natAbs]
    exact whole_interval h _ _ ht hc hs hu

theorem target_iff (x q : ℚ) :
    target x q ∈ group q ↔ ∃ g ∈ group q, g.val = !![1+q*x,-q*x^2;q,1-q*x] := by
  refine ⟨fun h => ⟨_,h,target_value x q⟩,?_⟩
  rintro ⟨g,hg,he⟩
  rw [← target_value] at he
  exact (show g = target x q from Subtype.ext he) ▸ hg

theorem presentation : full ↔
    ∀ s t : ℕ, 1 < t → s.Coprime t → 2*t < s → s < 4*t →
      let q := (s:ℚ)/t
      let x := 1/(t.minFac:ℚ)
      ∃ g ∈ group q, g.val = !![1+q*x,-q*x^2;q,1-q*x] := by
  apply reduction.trans
  unfold interval cusp
  simp only [target_iff]

end LU.Bridge
