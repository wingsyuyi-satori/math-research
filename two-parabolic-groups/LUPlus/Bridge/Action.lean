module

public import LUPlus.Arithmetic.Lifting

@[expose] public section

/-!
# Passing to the next denominator

A shifted conjugate inside the original group allows the next group
to act by conjugation. A reciprocal diagonal entry can then be
transported back. At each step a separate inclusion is proved.
-/

namespace LU.Bridge

open LU.Parabolic LU.Arithmetic Matrix.SpecialLinearGroup

def target (x q : ℚ) : SL2Q := upper x * lower q * (upper x)⁻¹

theorem target_value (x q : ℚ) :
    (target x q).val = !![1+q*x,-q*x^2;q,1-q*x] := by
  unfold target
  rw [lower_conjugate]
  simp

theorem target_sub (x u v : ℚ) :
    target x u * (target x v)⁻¹ = target x (u-v) := by
  unfold target
  rw [mul_inv_rev,mul_inv_rev,inv_inv,sub_eq_add_neg,← add_lower,lower_neg]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem group_multiple (q : ℚ) (n : ℤ) :
    group ((n:ℚ)*q) ≤ group q := by
  apply (Subgroup.closure_le _).mpr
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl
  · exact lower_mem q n
  · simpa using upper_mem q 1

theorem lower_normalizes {q x : ℚ} (hq : q ≠ 0) (hh : target x q ∈ group q) :
    lower (q*x) ∈ Subgroup.normalizer (group q : Set SL2Q) := by
  have hn := shift_normalizes.mpr (show upper x * lower q * (upper x)⁻¹ ∈ group q from hh)
  have hv : exchange q hq (lower (q*x)) = upper x := by
    apply Subtype.ext
    rw [exchange_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq]
  rw [Subgroup.mem_normalizer_iff]
  intro y
  rw [← exchange_mem hq y,← exchange_mem hq (lower _ * _ * _),
    map_mul,map_mul,map_inv,hv]
  exact Subgroup.mem_normalizer_iff.mp hn _

private theorem map_into {q : ℚ} {F : SL2Q →* SL2Q} (H : Subgroup SL2Q)
    (ha : F (lower q) ∈ H) (hb : F (upper 1) ∈ H)
    {g : SL2Q} (hg : g ∈ group q) : F g ∈ H := by
  have le : group q ≤ H.comap F := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ha
    · exact hb
  exact le hg

theorem entry_shift {q : ℚ} (hq : q ≠ 0) {p k : ℕ} (hp : p ≠ 0) (hk : 0 < k)
    {g : SL2Q} (hg : g ∈ Subgroup.normalizer (group q : Set SL2Q))
    (hd : (p:ℚ)^k * g.val 1 1 = 1) :
    upper (1/(p:ℚ)) ∈ group q := by
  have h : g * lower q * g⁻¹ ∈ group q :=
    (Subgroup.mem_normalizer_iff.mp hg _).mp (by simpa using lower_mem q 1)
  have hu := conjugate_reciprocal hq h ((↑((p^k)^2:ℕ)):ℤ)
  rw [Int.cast_natCast] at hu
  apply divisor_shift (t := (p^k)^2) (by positivity)
  · exact dvd_trans (dvd_pow_self p hk.ne') (dvd_pow_self (p^k) (by decide : 2 ≠ 0))
  · apply hu
    rw [Nat.cast_pow,Nat.cast_pow,← mul_pow,hd,one_pow]

def entry (q : ℚ) (p k : ℕ) : Prop :=
  ∃ g ∈ group q, (p:ℚ)^k * g.val 1 1 = 1

/-- The scaled exchange sends the generators at q/p² to U(1/p)
and L(q/p). The inverse before exchange preserves the right entry. -/
theorem pull {q : ℚ} (hq : q ≠ 0) {p k : ℕ} (hp : p ≠ 0) (hk : 0 < k)
    (hh : target (1/(p:ℚ)) q ∈ group q)
    (hr : entry (q/(p:ℚ)^2) p k) : entry q p k := by
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp
  let F := exchange (q/p) (div_ne_zero hq hp')
  have ha : F (lower (q/(p:ℚ)^2)) = upper (1/(p:ℚ)) := by
    apply Subtype.ext
    unfold F
    rw [exchange_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  have hb : F (upper 1) = lower (q*(1/(p:ℚ))) := by
    apply Subtype.ext
    unfold F
    rw [exchange_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv]
  obtain ⟨g,hg,hd⟩ := hr
  have hv : (p:ℚ)^k * (F g⁻¹).val 1 1 = 1 := by
    unfold F
    rw [exchange_val,coe_inv,Matrix.adjugate_fin_two]
    simpa using hd
  have hg' := (group _).inv_mem hg
  have hn : F g⁻¹ ∈ Subgroup.normalizer (group q : Set SL2Q) :=
    map_into (F:=F) _ (by rw [ha]; exact shift_normalizes.mpr hh)
      (by rw [hb]; exact lower_normalizes hq hh) hg'
  have hu := entry_shift hq hp hk hn hv
  exact ⟨F g⁻¹,map_into (F:=F) _ (by rwa [ha])
    (by rw [hb]; exact (exchange_shift hq).mpr hu) hg',hv⟩

end LU.Bridge
