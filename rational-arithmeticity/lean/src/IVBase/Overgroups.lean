module

public import IVBase.Reduction

@[expose] public section

/-!
# Paper IV. Overgroups

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.DyadicFinite
section
namespace LU.Arithmetic.Dyadic

open Matrix.SpecialLinearGroup

noncomputable section

theorem idempotent_power {B : Type*} [Monoid B] [Finite B] (a : B) (d : ℕ) :
    ∃ M : ℕ, d ≤ M ∧ a^M * a^M = a^M := by
  have hrep : ∃ i k : ℕ, 0 < k ∧ a^i * a^k = a^i := by
    obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a^n)
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,j-i,by omega,by rw [← pow_add,Nat.add_sub_of_le h.le]; exact he.symm⟩
    · exact ⟨j,i-j,by omega,by rw [← pow_add,Nat.add_sub_of_le h.le]; exact he⟩
  obtain ⟨i,k,hk,he⟩ := hrep
  have hs : ∀ n : ℕ, a^i * a^(k*n) = a^i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,pow_add,← mul_assoc,ih,he]
  let M := k*(i+d)
  have hm : i+d ≤ M := Nat.le_mul_of_pos_left _ hk
  refine ⟨M,by omega,?_⟩
  have hM : a^M = a^(M-i)*a^i := by rw [← pow_add,Nat.sub_add_cancel (by omega : i ≤ M)]
  calc
    a^M * a^M = a^(M-i)*a^i * a^M := congrArg (fun x => x*a^M) hM
    _ = a^(M-i)*a^i := by rw [mul_assoc,hs (i+d)]
    _ = _ := hM.symm

end

end LU.Arithmetic.Dyadic
end

-- From Next.FiniteReductionTails
section
namespace LU.Arithmetic.FiniteReduction

open NumberField

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def normSize (β : 𝓞 K) := (Algebra.norm ℤ β).natAbs

theorem normSize_pos {β : 𝓞 K} (hb : β ≠ 0) : 0 < normSize β :=
  Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hb)

end

end LU.Arithmetic.FiniteReduction
end

-- From Next.FiniteReductionIdeals
section
namespace LU.Arithmetic.FiniteReduction

open NumberField

noncomputable section

variable {A : Type*} [CommRing A] {K : Type*} [Field K] [NumberField K]

theorem contains_integer (S : Subalgebra (𝓞 K) K) {I : Ideal S} (hi : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ideal S n ≤ I := by
  obtain ⟨x,hx,hne⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hi)
  obtain ⟨b,d,hd,he⟩ := IsFractionRing.div_surjective (𝓞 K) x.val
  have hb : b ≠ 0 := by
    intro h
    rw [h,map_zero,zero_div] at he
    exact hne (show x = 0 from Subtype.ext he.symm)
  have hdn : algebraMap (𝓞 K) K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  let f := algebraMap (𝓞 K) S
  have hm : f b ∈ I := by
    rw [show f b = x*f d from Subtype.ext ((div_eq_iff hdn).mp he)]
    exact I.mul_mem_right _ hx
  let _ : Infinite (𝓞 K) := Infinite.of_injective (fun n : ℕ => (n : 𝓞 K)) Nat.cast_injective
  have hn : (normSize b : 𝓞 K) ∈ Ideal.span ({b} : Set (𝓞 K)) := by
    rw [normSize,← Ideal.absNorm_span_singleton]
    exact Ideal.absNorm_mem _
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hn
  refine ⟨normSize b,normSize_pos hb,Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)⟩
  rw [← map_natCast f,hu,map_mul]
  exact I.mul_mem_right _ hm

theorem finite_ideal (S : Subalgebra (𝓞 K) K) {I : Ideal S} (hi : I ≠ ⊥) :
    Finite (S ⧸ I) := by
  obtain ⟨n,hn,he⟩ := contains_integer S hi
  have : Finite (S ⧸ ideal S n) :=
    (quotient_size S.val.toRingHom (fun _ _ h => Subtype.ext h) hn).1
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective he)

end

end LU.Arithmetic.FiniteReduction
end

-- From Next.UpwardColumn
section
namespace LU.Arithmetic.Upward

open LU.Arithmetic.Spectrum LU.Arithmetic.Coefficient

open Matrix.SpecialLinearGroup

noncomputable section

open NumberField

variable {K : Type*} [Field K] [NumberField K] {z x y : K} {n : ℕ}
  {A R : Subalgebra (𝓞 K) K}

theorem finite_quotient (R : Subalgebra (𝓞 K) K) (d : R) (hd : d ≠ 0) :
    Finite (R ⧸ Ideal.span ({d}:Set R)) := by
  apply FiniteReduction.finite_ideal
  rwa [Ne,Ideal.span_singleton_eq_bot]

theorem reduce_integer (hx : x ∈ R) (hy : y ∈ R) (hn : y ≠ 0) :
    ∃ a : 𝓞 K, ∃ v ∈ R, x-algebraMap (𝓞 K) K a = y*v := by
  let d : R := ⟨y,hy⟩
  let I := Ideal.span ({d}:Set R)
  let : Finite (R ⧸ I) := finite_quotient R d (by intro h; exact hn (congrArg Subtype.val h))
  let f := Ideal.Quotient.mk I
  let w : R := ⟨x,hx⟩
  obtain ⟨a,ha⟩ := FiniteReduction.base_surjective R f Ideal.Quotient.mk_surjective (f w)
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) w (algebraMap (𝓞 K) R a)).mp ha.symm)
  exact ⟨a,v.val,v.property,congrArg Subtype.val hv⟩

theorem small_power (hz : z ∉ A) (hx : x ∈ newPlaces A z) (hn : x ≠ 0) :
    ∃ m : ℕ, ∃ v ∈ newPlaces A z, (z⁻¹)^m = x*v := by
  let S := newPlaces A z
  let d : S := ⟨x,hx⟩
  let p : S := ⟨z⁻¹,inv_mem_new A z⟩
  let I := Ideal.span ({d}:Set S)
  let : Finite (S ⧸ I) := finite_quotient S d (by intro h; exact hn (congrArg Subtype.val h))
  let f := Ideal.Quotient.mk I
  obtain ⟨m,hm,he⟩ := Dyadic.idempotent_power (f p) 1
  have hu : IsUnit (1-p^m) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hv := local_unit hz (S.neg_mem (S.pow_mem (inv_mem_new A z) i))
    rw [mul_neg,← sub_eq_add_neg,← pow_succ'] at hv
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,hv.2⟩,Subtype.ext (mul_inv_cancel₀ hv.1)⟩
  have hzero : f (p^m) = 0 := by
    apply (hu.map f).mul_left_cancel
    rw [map_sub,map_one,map_pow,sub_mul,one_mul,he,sub_self,mul_zero]
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hzero)
  exact ⟨m,v.val,v.property,congrArg Subtype.val hv⟩

theorem column_power (hz : z ∉ A) (m : ℕ) :
    ∃ g ∈ pair z, g.val 1 0 ≠ 0 ∧
      (∃ r ∈ newPlaces A z, g.val 0 0/g.val 1 0 = z⁻¹*r) ∧
      (∃ v ∈ newPlaces A z, (g.val 1 0)⁻¹ = (z⁻¹)^m*v) := by
  let S := newPlaces A z
  have hp := inv_mem_new A z
  have hzn : z ≠ 0 := fun h => hz (h ▸ A.zero_mem)
  induction m with
  | zero =>
    exact ⟨down z,Coefficient.A z,hzn,⟨1,S.one_mem,by simp⟩,⟨z⁻¹,hp,by simp⟩⟩
  | succ m ih =>
    obtain ⟨g,hg,hc,⟨r,hr,hx⟩,⟨v,hv,he⟩⟩ := ih
    let u := 1+z⁻¹*(-(r+1))
    obtain ⟨hun,hu⟩ := local_unit hz (S.neg_mem (S.add_mem hr S.one_mem))
    let f := down z * shift (-1) * g
    have hf : f ∈ pair z := by
      unfold f
      rw [shift_neg]
      exact (pair z).mul_mem ((pair z).mul_mem (Coefficient.A z)
        ((pair z).inv_mem (Coefficient.B z))) hg
    have h₁ : f.val 0 0 = g.val 0 0 - g.val 1 0 := by
      simp [f,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg]
    have h₂ : f.val 1 0 = -(g.val 1 0)*z*u := by
      have ha := (div_eq_iff hc).mp hx
      simp [f,Matrix.mul_apply,Fin.sum_univ_two,u,ha]
      field_simp
      ring
    have hfn : f.val 1 0 ≠ 0 := by rw [h₂]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) hzn) hun
    refine ⟨f,hf,hfn,⟨(1-z⁻¹*r)*u⁻¹,S.mul_mem (S.sub_mem S.one_mem (S.mul_mem hp hr)) hu,?_⟩,
      ⟨-v*u⁻¹,S.mul_mem (S.neg_mem hv) hu,?_⟩⟩
    · rw [div_eq_iff hfn,h₁,h₂,(div_eq_iff hc).mp hx]
      have : u ≠ 0 := hun
      field_simp
      ring
    · rw [h₂,mul_inv,mul_inv,inv_neg,he,pow_succ]
      ring

theorem column (hz : z ∉ A) (hx : x ∈ newPlaces A z) (hn : x ≠ 0) :
    ∃ g ∈ pair z, g.val 1 0 ≠ 0 ∧ g.val 0 0/g.val 1 0 ∈ newPlaces A z ∧
      (∃ v ∈ newPlaces A z, ((g.val 1 0)⁻¹)^2 = x*v) := by
  obtain ⟨m,v,hv,he⟩ := small_power hz hx hn
  obtain ⟨g,hg,hc,⟨r,hr,hx'⟩,⟨w,hw,hw'⟩⟩ := column_power hz m
  let S := newPlaces A z
  refine ⟨g,hg,hc,by rw [hx']; exact S.mul_mem (inv_mem_new A z) hr,
    ⟨x*(v*w)^2,S.mul_mem hx (S.pow_mem (S.mul_mem hv hw) _),?_⟩⟩
  rw [hw',he]
  ring

end

end LU.Arithmetic.Upward
end

-- From Next.UpwardDensity
section
namespace LU.Arithmetic.Upward

open LU.Arithmetic.Spectrum LU.Arithmetic.Coefficient

open Matrix.SpecialLinearGroup

noncomputable section

open NumberField

variable {K : Type*} [Field K] [NumberField K] {z x y : K} {n : ℕ}
  {A R : Subalgebra (𝓞 K) K}

variable {H : Subgroup (SL K)} {d k c : K}

theorem clears (S : Subalgebra (𝓞 K) K) : Clears S.toSubring := by
  intro x
  obtain ⟨m,hm,v,hv⟩ := Radical.integer_multiple x
  exact ⟨m,S.natCast_mem m,Nat.cast_ne_zero.mpr hm.ne',by rw [← hv]; exact S.algebraMap_mem v⟩

def Conjugates (z : K) (n : ℕ) (H : Subgroup (SL K)) : Prop :=
  ∀ g ∈ pair z, ∀ a : 𝓞 K, g * shift ((n:K)*algebraMap (𝓞 K) K a) * g⁻¹ ∈ H

theorem adjusted (n : ℕ) (hd : d*x ∈ R) (hc : c ≠ 0)
    (hv : ∃ v ∈ R, (c⁻¹)^2 = (n:K)*d*v) (hb : d ∈ R)
    (hk : k ∈ R) (hkn : k ≠ 0) :
    ∃ a : 𝓞 K, Near R.toSubring k x (-(c^2)*((n:K)*algebraMap (𝓞 K) K a)) := by
  obtain ⟨v,hv,he⟩ := hv
  have ht := R.mul_mem hk (show (c⁻¹)^2 ∈ R from
    he.symm ▸ R.mul_mem (R.mul_mem (R.natCast_mem n) hb) hv)
  obtain ⟨a,u,hu,ha⟩ := reduce_integer (R.neg_mem (R.mul_mem hd hv)) ht
    (mul_ne_zero hkn (pow_ne_zero _ (inv_ne_zero hc)))
  have h₁ : (c^2)*((n:K)*d*v) = 1 := by
    rw [← he,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hc)]
  have h₂ : (c^2)*((c⁻¹)^2) = 1 := by rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hc)]
  refine ⟨a,-((n:K)*u),R.neg_mem (R.mul_mem (R.natCast_mem _) hu),?_⟩
  linear_combination -(c^2*(n:K)) * ha - x * h₁ - (k*u*(n:K)) * h₂

theorem both_slopes (hz : z ∉ A) (hH : Conjugates z n H) (hn : 0 < n)
    (hd : d ∈ newPlaces A z) (hdn : d ≠ 0) :
    ∃ x ∈ newPlaces A z, ∀ t : K, d*t ∈ newPlaces A z →
      ∀ k ∈ newPlaces A z, k ≠ 0 → ∃ f ∈ H, ∃ g ∈ H,
        Close (newPlaces A z).toSubring k (atSlope x t) f ∧
        Close (newPlaces A z).toSubring k (atSlope (x+1) t) g := by
  let S := newPlaces A z
  obtain ⟨g,hg,hc,hx,hv⟩ := column hz (S.mul_mem (S.natCast_mem n) hd)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hdn)
  let x := g.val 0 0/g.val 1 0
  refine ⟨x,hx,fun t ht k hk hkn => ?_⟩
  obtain ⟨a,ha⟩ := adjusted n ht hc hv hd hk hkn
  have h₁ := hH g hg a
  rw [conjugate hc] at h₁
  have h₂ := hH _ ((pair z).mul_mem (Coefficient.B z) hg) a
  rw [mul_inv_rev,mul_assoc (shift 1) g,← mul_assoc _ _ (shift 1)⁻¹,mul_assoc (shift 1),
    conjugate hc,translate] at h₂
  exact ⟨_,h₁,_,h₂,slope_close hx ha,slope_close (S.add_mem hx S.one_mem) ha⟩

theorem upper (hz : z ∉ A) (hH : Conjugates z n H) (hn : 0 < n) (t : K) :
    Reach (newPlaces A z).toSubring H (shift t) := by
  let S := newPlaces A z
  obtain ⟨d,hd,hdn,ht⟩ := clears S t
  obtain ⟨x,hx,hs⟩ := both_slopes hz hH hn hd hdn
  intro k hk hkn
  have hb := S.mul_mem (S.mul_mem hk hd) hd
  have hbn := mul_ne_zero (mul_ne_zero hkn hdn) hdn
  obtain ⟨g,hg,_,_,cg,_⟩ := hs (-1) (by simpa using S.neg_mem hd) _ hb hbn
  obtain ⟨_,_,f,hf,_,cf⟩ := hs (-t) (by rw [mul_neg]; exact S.neg_mem ht) _ hb hbn
  obtain ⟨h,hh,_,_,ch,_⟩ := hs 1 (by simpa using hd) _ hb hbn
  refine ⟨g*f*h,H.mul_mem (H.mul_mem hg hf) hh,?_⟩
  rw [← two_slopes x t]
  exact triple hk hd (slope_bound hx S.one_mem (by simp))
    (slope_bound (S.add_mem hx S.one_mem) hd (by rw [mul_neg]; exact S.neg_mem ht))
    (slope_bound hx S.one_mem (by simp)) cg cf ch

theorem lower (hz : z ∉ A) (hH : Conjugates z n H) (hn : 0 < n) (t : K) :
    Reach (newPlaces A z).toSubring H (down t) := by
  let S := newPlaces A z
  obtain ⟨d,hd,hdn,ht⟩ := clears S t
  obtain ⟨x,hx,hs⟩ := both_slopes hz hH hn hd hdn
  intro k hk hkn
  have hb := S.mul_mem (S.mul_mem hk hd) hd
  have hbn := mul_ne_zero (mul_ne_zero hkn hdn) hdn
  obtain ⟨g,hg,cg⟩ := upper hz hH hn (-x) _ hb hbn
  obtain ⟨f,hf,_,_,cf,_⟩ := hs t ht _ hb hbn
  obtain ⟨h,hh,ch⟩ := upper hz hH hn x _ hb hbn
  refine ⟨g*f*h,H.mul_mem (H.mul_mem hg hf) hh,?_⟩
  rw [← untranslate x t]
  exact triple hk hd (shift_bound (S.neg_mem hx)) (slope_bound hx hd ht) (shift_bound hx) cg cf ch

theorem density (hz : z ∉ A) (hH : Conjugates z n H) (hn : 0 < n) (g : SL K) :
    Reach (newPlaces A z).toSubring H g :=
  reach_all (clears _) (upper hz hH hn) (lower hz hH hn) g

end

end LU.Arithmetic.Upward
end

-- From Next.UpwardFactor
section
namespace LU.Arithmetic.Upward

open LU.Arithmetic.Spectrum LU.Arithmetic.Coefficient

open Matrix.SpecialLinearGroup

noncomputable section

open LU.Arithmetic.FiniteReduction (overring generator)

abbrev sl {M S : Type*} [CommRing M] [CommRing S] (f : M →+* S) : FiniteReduction.G M →* FiniteReduction.G S :=
  Matrix.SpecialLinearGroup.map f

section Kernel

variable {M K : Type*} [CommRing M] [Field K] {m : ℕ} {g : SL K} {R : Subring K}

theorem sl_entry (φ : M →+* K) (a : FiniteReduction.G M) (i j : Fin 2) :
    (sl φ a).val i j = φ (a.val i j) := rfl

end Kernel

open NumberField

variable {K : Type*} [Field K] [NumberField K] {z x y : K} {n : ℕ}
  {A R : Subalgebra (𝓞 K) K}

variable {H : Subgroup (SL K)} {m : ℕ}

theorem residual (A : Subalgebra (𝓞 K) K) (hH : Conjugates z n H) (hn : 0 < n)
    (hm : 0 < m) (g : SL K) : ∃ h ∈ H, Close (newPlaces A z).toSubring (m:K) 1 (h⁻¹*g) := by
  by_cases hz : z ∈ A
  · refine ⟨1,H.one_mem,fun i j => ?_⟩
    have hmn := Nat.cast_ne_zero (R := K) |>.mpr hm.ne'
    exact ⟨_,fun W hW hw => False.elim (hw (hW hz)),(mul_div_cancel₀ _ hmn).symm⟩
  let S := newPlaces A z
  obtain ⟨d,hd,hdn,hg⟩ := (clears S).matrix g
  have hb := S.natCast_mem m
  obtain ⟨h,hh,he⟩ := density hz hH hn g _ (S.mul_mem hb hd)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hdn)
  have hc := he.inv.mul (Close.refl _ _ g) hb hd hg.inv hg
  rw [inv_mul_cancel] at hc
  exact ⟨h,hh,hc⟩

end

end LU.Arithmetic.Upward
end

-- From Next.UpwardArithmetic
section
namespace LU.Arithmetic.Upward

open LU.Arithmetic.Spectrum LU.Arithmetic.Coefficient

open Matrix.SpecialLinearGroup

noncomputable section

open LU.Arithmetic.FiniteReduction (overring generator)

theorem index_of_factor {X Y : Type*} [Group X] [Group Y] (J : Subgroup Y) (f : X →* Y)
    (hf : ∀ g : Y, ∃ h ∈ J, ∃ a, f a = h⁻¹*g) : (J.comap f).index = J.index := by
  have key : ∀ x y : X, QuotientGroup.leftRel (J.comap f) x y ↔
      QuotientGroup.leftRel J (f x) (f y) := by
    simp only [QuotientGroup.leftRel_apply,Subgroup.mem_comap,map_mul,map_inv,implies_true]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' f fun x y => (key x y).mp) ⟨?_,?_⟩)
  · simp_rw [← Quotient.eq''] at key
    refine Quotient.ind' fun x => ?_
    refine Quotient.ind' fun y => ?_
    exact (key x y).mpr
  · refine Quotient.ind' fun y => ?_
    obtain ⟨h,hh,a,he⟩ := hf y⁻¹
    refine ⟨Quotient.mk'' (a⁻¹),?_⟩
    rw [Quotient.map'_mk'',Quotient.eq'',QuotientGroup.leftRel_apply,map_inv,inv_inv,he,
      inv_mul_cancel_right]
    exact J.inv_mem hh

open NumberField

variable {K : Type*} [Field K] [NumberField K] {z x y : K} {n : ℕ}
  {A R : Subalgebra (𝓞 K) K}

variable {M : Type*} [CommRing M] {m l : ℕ}

end

end LU.Arithmetic.Upward
end
