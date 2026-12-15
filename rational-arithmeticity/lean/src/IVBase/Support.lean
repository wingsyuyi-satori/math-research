module

public import IVBase.Sections

@[expose] public section

/-!
# Paper IV. Support

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.GreenbergSeed
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg LU.Parabolic Local Propagation

open Certified.Greenberg

variable {q : ℚ} {G : Subgroup (SL ℚ)} {P : SL ℚ}

theorem full_upper (h : Interval) (hq : Interior q) :
    ∀ y ∈ loc q.den, U y ∈ Γ q := by
  have he := elementary_iff (Rat.num_ne_zero.mpr (abs_pos.mp hq.1)) hq.2.2 q.reduced
  rw [Rat.num_div_den] at he
  have hf := (Certified.Greenberg.arithmetic_iff (abs_pos.mp hq.1) hq.2.2).mp
    (h q hq.1 hq.2.1)
  intro y hy
  change upper y ∈ group q
  rw [he.mpr hf]
  exact elem_upper q.num hy

theorem conj_data {g : SL ℚ} {y : ℚ} (hg : g ∈ G) (hy : U y ∈ G) :
    ∃ P ∈ G, tr P = 2 ∧ P.val 1 0 = -g.val 1 0 ^ 2 * y := by
  refine ⟨_,G.mul_mem (G.mul_mem hg hy) (G.inv_mem hg),?_⟩
  constructor
  · change tr (g * upper y * g⁻¹) = 2
    unfold tr
    rw [conjugate_form,Matrix.trace_fin_two]
    simp
    ring
  · change (g * upper y * g⁻¹).val 1 0 = _
    rw [conjugate_form]
    rfl

theorem small_square {c : ℚ} (h0 : 0 < |c|) (hl : |c| < 1) : Interior (c^2) := by
  have h : |c ^ 2| < 1 := by rw [abs_pow]; nlinarith
  have hp : 0 < |c^2| := abs_pos.mpr (pow_ne_zero _ (abs_pos.mp h0))
  exact ⟨hp,by linarith,den_gt hp h⟩

end LU.Arithmetic.Greenberg

namespace Certified.Greenberg

open Claim.IV Claim.Greenberg LU.Arithmetic LU.Arithmetic.Greenberg LU.Arithmetic.Propagation

end Certified.Greenberg
end

-- From Next.GreenbergShrink
section
namespace LU.Arithmetic.Greenberg

open Claim.Greenberg Local

variable {x r : ℚ} {t k : ℕ}

theorem original_den (he : r * (t:ℚ)^k = x) : x.den ∣ r.den := by
  have hd := Rat.mul_den_dvd r (t^k:ℕ)
  rw [Rat.den_natCast,Nat.cast_pow,he,mul_one] at hd
  exact hd

theorem retained (hx : x ≠ 0) (ht : 0 < t) (he : r * (t:ℚ)^k = x)
    (hk : x.num.natAbs < 2^k) : loc t ≤ loc r.den := by
  have hE : (t:ℤ)^k * (r.num*x.den) = x.num * (r.den:ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num,← Rat.mul_den_eq_num,← he]
    ring
  have hd : t^k ∣ x.num.natAbs * r.den := by
    have h : (t:ℤ)^k ∣ x.num * (r.den:ℤ) := ⟨_,hE.symm⟩
    simpa [Int.natAbs_mul] using (Int.natAbs_dvd_natAbs.mpr h)
  intro y hy
  apply (loc_prime_support r.den_pos).mpr
  intro p hp
  obtain ⟨hp,hdp,_⟩ := Nat.mem_primeFactors.mp
    ((loc_prime_support ht).mp hy hp)
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,r.den_ne_zero⟩
  by_contra h
  have hc := (hp.coprime_iff_not_dvd.mpr h).pow_left k
  have he' := hc.dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd hdp k).trans hd)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)) he'
  exact hk.not_ge ((Nat.pow_le_pow_left hp.two_le k).trans hle)

theorem small_retained (hx : x ≠ 0) (ht : 1 < t) :
    ∃ k : ℕ, let r := x * (1/(t:ℚ)^k); Interior r ∧ loc x.den ≤ loc r.den ∧ loc t ≤ loc r.den := by
  have ht' : 1 < (t:ℚ) := by exact_mod_cast ht
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt |x| ht'
  let k := m + x.num.natAbs
  let r := x * (1/(t:ℚ)^k)
  have he : r * (t:ℚ)^k = x := by
    unfold r
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity),mul_one]
  have hl : |r| < 1 := by
    unfold r
    rw [← mul_div_assoc,mul_one,abs_div,abs_of_pos (by positivity : 0 < (t:ℚ)^k),
      div_lt_iff₀ (by positivity),one_mul]
    exact hm.trans_le (pow_le_pow_right₀ ht'.le (by unfold k; omega))
  have hp : 0 < |r| := abs_pos.mpr (fun h => hx (by rw [← he,h,zero_mul]))
  have hsize : x.num.natAbs < 2^k :=
    lt_of_le_of_lt (show x.num.natAbs ≤ k by unfold k; omega) Nat.lt_two_pow_self
  exact ⟨k,⟨hp,by linarith,Certified.Greenberg.den_gt hp hl⟩,loc_of_dvd (original_den he),
    retained hx (by omega : 0 < t) he hsize⟩

end LU.Arithmetic.Greenberg
end

-- From Next.GreenbergLift
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg LU.Parabolic Local Propagation

variable {G : Subgroup (SL ℚ)} {t : ℕ} {g : SL ℚ}

theorem scaled_parabolic (ht : 1 < t) (hu : ∀ y ∈ loc t, U y ∈ G)
    (hg : g ∈ G) (hc : g.val 1 0 ≠ 0) :
    ∃ P ∈ G, tr P = 2 ∧ Interior (P.val 1 0) ∧
      loc (g.val 1 0).den ≤ loc (P.val 1 0).den ∧ loc t ≤ loc (P.val 1 0).den := by
  obtain ⟨k,hi,ha,hb⟩ := small_retained (neg_ne_zero.mpr (pow_ne_zero 2 hc)) ht
  obtain ⟨P,hp,htr,he⟩ := conj_data hg (hu _ (oneOver_mem ht k))
  refine ⟨P,hp,htr,?_⟩
  rw [he]
  rw [show (-g.val 1 0 ^ 2).den = (g.val 1 0 ^ 2).den by rfl,Rat.den_pow] at ha
  exact ⟨hi,(loc_of_dvd (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))).trans ha,hb⟩

theorem first_ring (h : Interval) (hu : U 1 ∈ G) (hs : SmallEntry G) :
    ∃ t : ℕ, 1 < t ∧ ∀ y ∈ loc t, U y ∈ G := by
  obtain ⟨g,hg,hp,hl⟩ := hs
  have hi := small_square hp hl
  exact ⟨_,hi.2.2,fun y hy =>
    shift_from_square hu hg (abs_pos.mp hp) (full_upper h hi y hy)⟩

theorem all_lower (h : Interval) (hu : U 1 ∈ G) (hs : SmallEntry G) :
    ∀ g ∈ G, ∀ y ∈ loc (g.val 1 0).den, U y ∈ G := by
  obtain ⟨t,ht,hu'⟩ := first_ring h hu hs
  intro g hg y hy
  by_cases hc : g.val 1 0 = 0
  · rw [hc,Rat.den_zero] at hy
    obtain ⟨n,rfl⟩ := Width.integer_iff.mp hy
    exact upper_int hu _
  obtain ⟨P,hp,htr,hi,ha,_⟩ := scaled_parabolic ht hu' hg hc
  exact shift_from_parabolic hu hp htr (abs_pos.mp hi.1) (full_upper h hi y (ha hy))

end LU.Arithmetic.Greenberg
end
