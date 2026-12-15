module

public import IVBase.Window

@[expose] public section

/-!
# Paper IV. Reduction

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.FiniteReduction
section
namespace LU.Arithmetic.FiniteReduction

open Matrix.SpecialLinearGroup

abbrev G (A : Type*) [CommRing A] := Matrix.SpecialLinearGroup (Fin 2) A

variable {R A : Type*} [CommRing R] [CommRing A]

def up (a : A) : G A := ⟨!![1,a;0,1],by simp [Matrix.det_fin_two]⟩

def low (a : A) : G A := ⟨!![1,0;a,1],by simp [Matrix.det_fin_two]⟩

theorem map_up (φ : R →+* A) (x : R) :
    Matrix.SpecialLinearGroup.map φ (up x) = up (φ x) := by
  ext i j
  change φ ((up x).val i j) = (up (φ x)).val i j
  fin_cases i <;> fin_cases j <;> simp [up]

theorem map_low (φ : R →+* A) (x : R) :
    Matrix.SpecialLinearGroup.map φ (low x) = low (φ x) := by
  ext i j
  change φ ((low x).val i j) = (low (φ x)).val i j
  fin_cases i <;> fin_cases j <;> simp [low]

theorem det_one (g : G A) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  rw [← Matrix.det_fin_two,g.property]

theorem column_one (g : G A) (ha : g.val 0 0 = 1) (hc : g.val 1 0 = 0) :
    g = up (g.val 0 1) := by
  have hd := det_one g
  rw [ha,hc,one_mul,mul_zero,sub_zero] at hd
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up,ha,hc,hd]

theorem unit_add_mul [Finite A] {a b : A} (h : IsCoprime a b) :
    ∃ x : A, IsUnit (a + x*b) := by
  have hrep : ∃ i j : ℕ, a^i = a^i * a^(j+1) := by
    obtain ⟨i,k,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a^n)
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,k-i-1,by rw [← pow_add,show i+(k-i-1+1)=k by omega]; exact he⟩
    · exact ⟨k,i-k-1,by rw [← pow_add,show k+(i-k-1+1)=i by omega]; exact he.symm⟩
  obtain ⟨i,j,he⟩ := hrep
  obtain ⟨s,t,hst⟩ := h
  let x := 1-a^(j+1)
  have hu : IsCoprime (a+x*b) a := by
    refine ⟨t,s-t+t*a^j*b,?_⟩
    dsimp [x]
    rw [pow_succ]
    linear_combination hst
  refine ⟨x,(hu.pow_right (n := i+1)).isUnit_of_dvd ⟨a^i,?_⟩⟩
  rw [pow_succ]
  dsimp [x]
  linear_combination -b * he

theorem elementary (H : Subgroup (G A))
    (hu : ∀ a : A, up a ∈ H) (hl : ∀ a : A, low a ∈ H)
    (g : G A) (hp : IsUnit (g.val 0 0)) : g ∈ H := by
  obtain ⟨v,hv⟩ := hp.exists_left_inv
  let x := (1-g.val 1 0)*v
  let g₁ := low x * g
  have hc : g₁.val 1 0 = 1 := by
    change ((low x).val * g.val) 1 0 = 1
    simp [low,Matrix.mul_apply,Fin.sum_univ_two,x,mul_assoc,hv]
  let y := 1-g₁.val 0 0
  let g₂ := up y * g₁
  have ha : g₂.val 0 0 = 1 := by
    change ((up y).val * g₁.val) 0 0 = 1
    simp [up,Matrix.mul_apply,Fin.sum_univ_two,y,hc]
  let t := -g₂.val 1 0
  let g₃ := low t * g₂
  have ha' : g₃.val 0 0 = 1 := by
    change ((low t).val * g₂.val) 0 0 = 1
    simp [low,Matrix.mul_apply,Fin.sum_univ_two,ha]
  have hc' : g₃.val 1 0 = 0 := by
    change ((low t).val * g₂.val) 1 0 = 0
    simp [low,Matrix.mul_apply,Fin.sum_univ_two,t,ha]
  have hm : g₃ ∈ H := by rw [column_one g₃ ha' hc']; exact hu _
  exact (H.mul_mem_cancel_left (hl x)).mp ((H.mul_mem_cancel_left (hu y)).mp
    ((H.mul_mem_cancel_left (hl t)).mp hm))

variable [Finite A]

theorem eq_top (H : Subgroup (G A))
    (hu : ∀ a : A, up a ∈ H) (hl : ∀ a : A, low a ∈ H) : H = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨x,hx⟩ := unit_add_mul (isCoprime_col g 0)
  apply (H.mul_mem_cancel_left (hu x)).mp
  apply elementary H hu hl
  change IsUnit (((up x).val * g.val) 0 0)
  simpa [up,Matrix.mul_apply,Fin.sum_univ_two] using hx

theorem map_surjective (φ : R →+* A) (hφ : Function.Surjective φ) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) φ) := by
  apply MonoidHom.range_eq_top.mp
  apply eq_top
  · intro a
    obtain ⟨x,rfl⟩ := hφ a
    exact ⟨up x,map_up φ x⟩
  · intro a
    obtain ⟨x,rfl⟩ := hφ a
    exact ⟨low x,map_low φ x⟩

end LU.Arithmetic.FiniteReduction
end

-- From Next.UpwardApproximation
section
namespace LU.Arithmetic.Upward

open LU.Arithmetic.Spectrum LU.Arithmetic.Coefficient

open Matrix.SpecialLinearGroup

noncomputable section

variable {K : Type*} [Field K] {R : Subring K} {k d e x y x' y' z p : K}
  {g g' f f' : SL K} {H : Subgroup (SL K)}

def Near (R : Subring K) (k x y : K) : Prop := ∃ u ∈ R, x-y = k*u

def Close (R : Subring K) (k : K) (g f : SL K) : Prop :=
  ∀ i j, Near R k (g.val i j) (f.val i j)

def Bound (R : Subring K) (d : K) (g : SL K) : Prop := ∀ i j, d*g.val i j ∈ R

def Clears (R : Subring K) : Prop := ∀ x : K, ∃ d ∈ R, d ≠ 0 ∧ d*x ∈ R

theorem Near.refl (R : Subring K) (k x : K) : Near R k x x := ⟨0,R.zero_mem,by simp⟩

theorem Near.symm (h : Near R k x y) : Near R k y x := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨-u,R.neg_mem hu,by rw [mul_neg,← he,neg_sub]⟩

theorem Near.neg (h : Near R k x y) : Near R k (-x) (-y) := by
  unfold Near
  rw [neg_sub_neg]
  exact h.symm

theorem Near.add (h : Near R k x x') (h' : Near R k y y') : Near R k (x+y) (x'+y') := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hv'⟩ := h'
  exact ⟨u+v,R.add_mem hu hv,by rw [mul_add,← he,← hv']; ring⟩

theorem Near.left (h : Near R k x y) (he : e ∈ R) : Near R k (e*x) (e*y) := by
  obtain ⟨u,hu,he'⟩ := h
  exact ⟨e*u,R.mul_mem he hu,by rw [← mul_sub,he',mul_left_comm]⟩

theorem Near.weaken (h : Near R (k*d) x y) (hd : d ∈ R) : Near R k x y := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨d*u,R.mul_mem hd hu,by rw [he,mul_assoc]⟩

theorem Near.mul (h : Near R (k*d) x x') (h' : Near R (k*d) y y')
    (hk : k ∈ R) (hd : d ∈ R) (hx : d*x ∈ R) (hy : d*y ∈ R) :
    Near R k (x*y) (x'*y') := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hv'⟩ := h'
  refine ⟨u*(d*y)+v*(d*x)-k*d*d*u*v,R.sub_mem (R.add_mem (R.mul_mem hu hy) (R.mul_mem hv hx))
    (R.mul_mem (R.mul_mem (R.mul_mem (R.mul_mem hk hd) hd) hu) hv),?_⟩
  rw [show x' = x-k*d*u by linear_combination -he,
    show y' = y-k*d*v by linear_combination -hv']
  ring

theorem Close.refl (R : Subring K) (k : K) (g : SL K) : Close R k g g :=
  fun _ _ => Near.refl _ _ _

theorem Close.weaken (h : Close R (k*d) g f) (hd : d ∈ R) : Close R k g f :=
  fun i j => (h i j).weaken hd

theorem Close.inv (h : Close R k g f) : Close R k g⁻¹ f⁻¹ := by
  intro i j
  rw [coe_inv,coe_inv,Matrix.adjugate_fin_two,Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  · exact h 0 0

theorem Bound.inv (h : Bound R d g) : Bound R d g⁻¹ := by
  intro i j
  rw [coe_inv,Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · change d*(-g.val 0 1) ∈ R
    rw [mul_neg]
    exact R.neg_mem (h 0 1)
  · change d*(-g.val 1 0) ∈ R
    rw [mul_neg]
    exact R.neg_mem (h 1 0)
  · exact h 0 0

theorem Bound.enlarge (h : Bound R d g) (he : e ∈ R) : Bound R (e*d) g := by
  intro i j
  rw [mul_assoc]
  exact R.mul_mem he (h i j)

theorem Bound.mul (hg : Bound R d g) (hf : Bound R e f) : Bound R (d*e) (g*f) := by
  intro i j
  rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two,mul_add,mul_mul_mul_comm,
    mul_mul_mul_comm d e (g.val i 1)]
  exact R.add_mem (R.mul_mem (hg i 0) (hf 0 j)) (R.mul_mem (hg i 1) (hf 1 j))

theorem Close.mul (h : Close R (k*d) g g') (h' : Close R (k*d) f f')
    (hk : k ∈ R) (hd : d ∈ R) (hg : Bound R d g) (hf : Bound R d f) :
    Close R k (g*f) (g'*f') := by
  intro i j
  rw [coe_mul,coe_mul,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  exact ((h i 0).mul (h' 0 j) hk hd (hg i 0) (hf 0 j)).add
    ((h i 1).mul (h' 1 j) hk hd (hg i 1) (hf 1 j))

theorem Clears.matrix (hc : Clears R) (g : SL K) : ∃ d ∈ R, d ≠ 0 ∧ Bound R d g := by
  classical
  let a (i : Fin 2 × Fin 2) := g.val i.1 i.2
  choose d hd hn he using fun i => hc (a i)
  let b (i : Fin 2 × Fin 2) : R := ⟨d i,hd i⟩
  let e := ∏ i, b i
  have he' : e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h => hn i (congrArg Subtype.val h)
  refine ⟨e.val,e.property,fun h => he' (Subtype.ext h),?_⟩
  intro i j
  obtain ⟨q,hq⟩ : b (i,j) ∣ e := Finset.dvd_prod_of_mem b (Finset.mem_univ _)
  rw [hq,Subring.coe_mul,mul_comm _ q.val,mul_assoc]
  exact R.mul_mem q.property (he (i,j))

def Reach (R : Subring K) (H : Subgroup (SL K)) (g : SL K) : Prop :=
  ∀ k ∈ R, k ≠ 0 → ∃ f ∈ H, Close R k g f

theorem reach_of_mem (h : g ∈ H) : Reach R H g := fun k _ _ => ⟨g,h,Close.refl _ k g⟩

theorem Reach.inv (h : Reach R H g) : Reach R H g⁻¹ := by
  intro k hk hn
  obtain ⟨f,hf,he⟩ := h k hk hn
  exact ⟨f⁻¹,H.inv_mem hf,he.inv⟩

theorem Reach.mul (h : Reach R H g) (h' : Reach R H f) (hc : Clears R) : Reach R H (g*f) := by
  intro k hk hn
  obtain ⟨a,ha,hna,hg⟩ := hc.matrix g
  obtain ⟨b,hb,hnb,hf⟩ := hc.matrix f
  have hd := R.mul_mem ha hb
  have hnd := mul_ne_zero hna hnb
  obtain ⟨g',hg',hg''⟩ := h _ (R.mul_mem hk hd) (mul_ne_zero hn hnd)
  obtain ⟨f',hf',hf''⟩ := h' _ (R.mul_mem hk hd) (mul_ne_zero hn hnd)
  refine ⟨g'*f',H.mul_mem hg' hf',hg''.mul hf'' hk hd ?_ (hf.enlarge ha)⟩
  rw [mul_comm]
  exact hg.enlarge hb

def approximable (hc : Clears R) (H : Subgroup (SL K)) : Subgroup (SL K) where
  carrier := {g | Reach R H g}
  one_mem' := reach_of_mem H.one_mem
  inv_mem' := fun h => Reach.inv h
  mul_mem' := fun h h' => Reach.mul h h' hc

theorem reach_all (hc : Clears R) (hu : ∀ x : K, Reach R H (shift x))
    (hl : ∀ x : K, Reach R H (down x)) (g : SL K) : Reach R H g := by
  let J := approximable hc H
  have h (f : SL K) (hf : f.val 0 0 ≠ 0) : f ∈ J :=
    FiniteReduction.elementary J hu hl f (isUnit_iff_ne_zero.mpr hf)
  by_cases hg : g.val 0 0 = 0
  · apply (J.mul_mem_cancel_left (show shift 1 ∈ J from hu 1)).mp
    apply h
    simp [Matrix.mul_apply,Fin.sum_univ_two,hg]
    intro hz
    have he := Coefficient.det g
    simp [hg,hz] at he
  exact h g hg

def atSlope (x t : K) : SL K := shift x * down t * (shift x)⁻¹

theorem atSlope_val (x t : K) :
    (atSlope x t).val = !![1+x*t,-(x^2*t);t,1+ -(x*t)] := by
  unfold atSlope
  rw [← shift_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem conjugate (hc : g.val 1 0 ≠ 0) (t : K) :
    g * shift t * g⁻¹ = atSlope (g.val 0 0/g.val 1 0) (-((g.val 1 0)^2)*t) := by
  apply Subtype.ext
  have h := upper_conj g⁻¹ t
  rw [inv_inv,coe_inv,Matrix.adjugate_fin_two] at h
  rw [h,atSlope_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem translate (x t : K) :
    shift 1 * atSlope x t * (shift 1)⁻¹ = atSlope (x+1) t := by
  rw [add_comm x 1,atSlope,atSlope,shift_add,mul_inv_rev]
  simp only [mul_assoc]

theorem untranslate (x t : K) : shift (-x) * atSlope x t * shift x = down t := by
  rw [shift_neg,atSlope]
  group

theorem two_slopes (x t : K) :
    atSlope x (-1) * atSlope (x+1) (-t) * atSlope x 1 = shift t := by
  apply Subtype.ext
  rw [coe_mul,coe_mul,atSlope_val,atSlope_val,atSlope_val,shift_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem shift_bound (hx : x ∈ R) : Bound R 1 (shift x) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hx]

theorem slope_bound (hx : x ∈ R) (hd : d ∈ R) (hy : d*y ∈ R) : Bound R d (atSlope x y) := by
  have hb : Bound R d (down y) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hd,hy]
  simpa only [atSlope,one_mul,mul_one] using ((shift_bound hx).mul hb).mul (shift_bound hx).inv

theorem slope_close (hx : x ∈ R) (h : Near R k y y') :
    Close R k (atSlope x y) (atSlope x y') := by
  intro i j
  rw [atSlope_val,atSlope_val]
  fin_cases i <;> fin_cases j
  · exact (Near.refl R k 1).add (h.left hx)
  · exact (h.left (R.pow_mem hx 2)).neg
  · exact h
  · exact (Near.refl R k 1).add (h.left hx).neg

theorem triple {h h' : SL K} (hk : k ∈ R) (hd : d ∈ R)
    (bg : Bound R 1 g) (bf : Bound R d f) (bh : Bound R 1 h)
    (cg : Close R (k*d*d) g g') (cf : Close R (k*d*d) f f') (ch : Close R (k*d*d) h h') :
    Close R k (g*f*h) (g'*f'*h') := by
  have h₁ : Bound R d g := by simpa only [mul_one] using bg.enlarge hd
  have h₂ : Bound R d h := by simpa only [mul_one] using bh.enlarge hd
  have h₃ : Bound R d (g*f) := by simpa only [one_mul] using bg.mul bf
  exact (cg.mul cf (R.mul_mem hk hd) hd h₁ bf).mul (ch.weaken hd) hk hd h₃ h₂

end

end LU.Arithmetic.Upward
end

-- From Next.FiniteReductionLevel
section
namespace LU.Arithmetic.FiniteReduction

noncomputable section

variable {R : Type*} [CommRing R] {m n : ℕ} {z : R}

abbrev ideal (R : Type*) [CommRing R] (n : ℕ) := Ideal.span ({(n:R)} : Set R)

abbrev Mod (R : Type*) [CommRing R] (n : ℕ) := R ⧸ ideal R n

abbrev reduce (R : Type*) [CommRing R] (n : ℕ) : R →+* Mod R n :=
  Ideal.Quotient.mk (ideal R n)

theorem reduce_eq (n : ℕ) (x y : R) :
    reduce R n x = reduce R n y ↔ (n:R) ∣ x-y := by
  rw [reduce,Ideal.Quotient.mk_eq_mk_iff_sub_mem,ideal,Ideal.mem_span_singleton]

end

end LU.Arithmetic.FiniteReduction
end

-- From Next.FiniteReductionSize
section
namespace LU.Arithmetic.FiniteReduction

open Module

variable {K A : Type*} [Field K] [NumberField K] [CommRing A] [CharZero A]
  [IsDomain A] {n : ℕ}

theorem span_rank (f : A →+* K) (hf : Function.Injective f)
    (L : Submodule ℤ A) [Module.Finite ℤ L] : finrank ℤ L ≤ finrank ℚ K := by
  let e := f.toAddMonoidHom.toIntLinearMap.comp L.subtype
  have he : Function.Injective e := fun _ _ h => Subtype.ext (hf h)
  have h := (Module.finBasis ℤ L).linearIndependent.map' e (LinearMap.ker_eq_bot.mpr he)
  have hv := (LinearIndependent.iff_fractionRing ℤ ℚ).mp h
  simpa using hv.fintype_card_le_finrank

theorem subset_card_bound (f : A →+* K) (hf : Function.Injective f) (hn : 0 < n)
    (s : Finset (Mod A n)) : s.card ≤ n ^ finrank ℚ K := by
  classical
  choose a ha using fun i : s => Ideal.Quotient.mk_surjective i.val
  let L := Submodule.span ℤ (Set.range a)
  have im : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range a)
  let x : s → L := fun i => ⟨a i,Submodule.subset_span (Set.mem_range_self i)⟩
  let I := (nsmulAddMonoidHom (α := L) n).range
  have hc : Nat.card (L ⧸ I) = n ^ finrank ℤ L := AddSubgroup.index_range_nsmul L n
  have iq : Finite (L ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  let g : s → L ⧸ I := fun i => x i
  have hginj : Function.Injective g := by
    intro i j he
    have hd : -x i + x j ∈ I := QuotientAddGroup.eq.mp he
    obtain ⟨y,hy⟩ := hd
    have hv : n • y.val = -a i + a j := congrArg Subtype.val hy
    apply Subtype.ext
    rw [← ha,← ha]
    apply (reduce_eq _ _ _).mpr
    refine ⟨-y.val,?_⟩
    rw [nsmul_eq_mul] at hv
    rw [mul_neg,hv]
    ring
  have h := Nat.card_le_card_of_injective g hginj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,hc] at h
  exact h.trans (Nat.pow_le_pow_right hn (span_rank f hf L))

theorem quotient_size (f : A →+* K) (hf : Function.Injective f) (hn : 0 < n) :
    Finite (Mod A n) ∧ Nat.card (Mod A n) ≤ n ^ finrank ℚ K := by
  have h : Finite (Mod A n) := by
    by_contra! h
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (Mod A n) (n ^ finrank ℚ K + 1)
    have := subset_card_bound f hf hn s
    omega
  let _ := Fintype.ofFinite (Mod A n)
  exact ⟨h,by simpa using subset_card_bound f hf hn Finset.univ⟩

end LU.Arithmetic.FiniteReduction
end

-- From Next.FiniteReductionDedekind
section
namespace LU.Arithmetic.FiniteReduction

variable {R A K : Type*} [CommRing R] [IsDedekindDomain R] [CommRing A]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem integral_pair (b d : R) (hd : d ≠ 0) :
    ∃ s t u v : R, b*s = d*u ∧ b*t = d*v ∧ s+v = 1 := by
  let D := Ideal.span ({d} : Set R)
  let B := Ideal.span ({b} : Set R)
  let L := D ⊔ B
  have hm : d ∈ L := (show D ≤ L from le_sup_left) (Ideal.mem_span_singleton_self _)
  have hn : b ∈ L := (show B ≤ L from le_sup_right) (Ideal.mem_span_singleton_self _)
  have hL : L ≠ 0 := by
    intro h
    rw [h] at hm
    exact hd hm
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr (show D ≤ L from le_sup_left)
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (show B ≤ L from le_sup_right)
  have he : I ⊔ J = ⊤ := by
    apply mul_left_cancel₀ hL
    rw [Ideal.mul_sup,← hI,← hJ,Ideal.mul_top]
  obtain ⟨s,hs,v,hv,hsv⟩ := Submodule.mem_sup.mp (show (1:R) ∈ I ⊔ J by rw [he]; trivial)
  have hd₁ : b*s ∈ D := by rw [hI]; exact Ideal.mul_mem_mul hn hs
  have hd₂ : d*v ∈ B := by rw [hJ]; exact Ideal.mul_mem_mul hm hv
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hd₁
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hd₂
  exact ⟨s,t,u,v,hu,ht.symm,hsv⟩

theorem denominator_pair (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] (x : K) :
    ∃ s t u v : R, algebraMap R K s*x = algebraMap R K u ∧
      algebraMap R K t*x = algebraMap R K v ∧ s+v = 1 := by
  obtain ⟨b,d,hd,rfl⟩ := IsFractionRing.div_surjective R x
  have hn : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  obtain ⟨s,t,u,v,hs,ht,hsv⟩ := integral_pair b d (nonZeroDivisors.ne_zero hd)
  refine ⟨s,t,u,v,?_,?_,hsv⟩
  · rw [← mul_div_assoc,div_eq_iff hn,mul_comm,← map_mul,hs,map_mul,mul_comm]
  · rw [← mul_div_assoc,div_eq_iff hn,mul_comm,← map_mul,ht,map_mul,mul_comm]

theorem finite_overring_mem [Finite A] (S : Subring A) {s t x : A}
    (ht : t ∈ S) (hu : s*x ∈ S) (hv : t*x ∈ S) (he : s+t*x = 1) : x ∈ S := by
  obtain ⟨i,j,hij,hp⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x^n)
  have haux (a b : ℕ) (hab : a < b) (hpow : x^a = x^b) : x ∈ S := by
    have step (k : ℕ) : (t*x)^k*x ∈ S → x ∈ S := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro h
        apply ih
        rw [show (t*x)^k*x = (t*x)^k*(s*x)+(t*x)^(k+1)*x by
          rw [pow_succ]; linear_combination -((t*x)^k*x) * he]
        exact S.add_mem (S.mul_mem (S.pow_mem hv _) hu) h
    apply step (b-1)
    rw [mul_pow,mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b),← hpow,
      show b-1 = b-1-a+a by omega,pow_add,mul_assoc,← mul_pow]
    exact S.mul_mem (S.pow_mem ht _) (S.pow_mem hv _)
  rcases lt_or_gt_of_ne hij with h|h
  · exact haux i j h hp
  · exact haux j i h hp.symm

theorem base_surjective [Finite A] (S : Subalgebra R K) (φ : S →+* A)
    (hφ : Function.Surjective φ) : Function.Surjective (φ.comp (algebraMap R S)) := by
  intro a
  obtain ⟨x,rfl⟩ := hφ a
  obtain ⟨s,t,u,v,hs,ht,he⟩ := denominator_pair R x.val
  have hu : algebraMap R S s*x = algebraMap R S u := Subtype.ext hs
  have hv : algebraMap R S t*x = algebraMap R S v := Subtype.ext ht
  let f := φ.comp (algebraMap R S)
  change φ x ∈ f.range
  refine finite_overring_mem f.range (s := f s) (t := f t) ⟨t,rfl⟩ ?_ ?_ ?_
  · exact ⟨u,by change φ (algebraMap R S u) = φ (algebraMap R S s)*φ x; rw [← map_mul,hu]⟩
  · exact ⟨v,by change φ (algebraMap R S v) = φ (algebraMap R S t)*φ x; rw [← map_mul,hv]⟩
  · change φ (algebraMap R S s) + φ (algebraMap R S t)*φ x = 1
    rw [← map_mul,hv,← map_add,← map_add,he,map_one,map_one]

end LU.Arithmetic.FiniteReduction
end

-- From Next.FiniteReductionMaps
section
namespace LU.Arithmetic.FiniteReduction

open NumberField

noncomputable section

variable {R A : Type*} [CommRing R] [CommRing A] {m n : ℕ}

variable {K : Type*} [Field K] [NumberField K] {x y : K}

def overring (x : K) := Algebra.adjoin (𝓞 K) ({x} : Set K)

def generator (x : K) : overring x := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩

end

end LU.Arithmetic.FiniteReduction
end

-- From Next.RadicalIntegral
section
namespace LU.Arithmetic.Radical

open LU.Arithmetic.Spectrum LU.Arithmetic.Coefficient

open Matrix.SpecialLinearGroup

noncomputable section

open NumberField

variable {K : Type*} [Field K] [NumberField K] {z x : K} {n : ℕ}

theorem integer_multiple (x : K) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = (d:K)*x := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨a,ha,hi⟩ := hx.exists_integral_multiple
  rw [zsmul_eq_mul] at hi
  refine ⟨a.natAbs,Int.natAbs_pos.mpr ha,?_⟩
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    exact ⟨⟨_,hi⟩,rfl⟩
  · rw [abs_of_nonpos h,Int.cast_neg,neg_mul]
    exact ⟨⟨_,hi.neg⟩,rfl⟩

end

end LU.Arithmetic.Radical
end

-- From Next.UpwardPlaces
section
namespace LU.Arithmetic.Upward

open LU.Arithmetic.Spectrum LU.Arithmetic.Coefficient

open Matrix.SpecialLinearGroup

noncomputable section

open NumberField

variable {K : Type*} [Field K] [NumberField K] {z x y : K} {n : ℕ}
  {A R : Subalgebra (𝓞 K) K}

theorem separate (hx : x ∉ A) :
    ∃ W : ValuationSubring K, A.toSubring ≤ W.toSubring ∧ x ∉ W := by
  obtain ⟨s,t,u,v,hs,ht,he⟩ := FiniteReduction.denominator_pair (𝓞 K) x
  let f := algebraMap (𝓞 K) A
  let I := Ideal.span ({f s, f t} : Set A.toSubring)
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp (show (1:A.toSubring) ∈ I by rw [h]; trivial)
    have h' : a.val*algebraMap (𝓞 K) K s+b.val*algebraMap (𝓞 K) K t = 1 :=
      congrArg Subtype.val hab
    apply hx
    rw [← one_mul x,← h',add_mul,mul_assoc,mul_assoc _ _ x,hs,ht]
    exact A.add_mem (A.mul_mem a.property (A.algebraMap_mem u))
      (A.mul_mem b.property (A.algebraMap_mem v))
  obtain ⟨W,hA,hW⟩ := I.image_subset_nonunits_valuationSubring hI
  refine ⟨W,hA,fun h => ?_⟩
  have h₁ : W.valuation (algebraMap (𝓞 K) K s) < 1 :=
    W.mem_nonunits_iff.mp (hW ⟨f s,Ideal.subset_span (Set.mem_insert _ _),rfl⟩)
  have h₂ : W.valuation (algebraMap (𝓞 K) K t) < 1 :=
    W.mem_nonunits_iff.mp (hW ⟨f t,Ideal.subset_span (Set.mem_insert_of_mem _ rfl),rfl⟩)
  have h₃ : W.valuation (algebraMap (𝓞 K) K t*x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff x).mpr h)) h₂
  have h₄ := W.valuation.map_add_lt h₁ h₃
  rw [ht,← map_add,he,map_one,map_one] at h₄
  exact (lt_irrefl _ h₄)

def newPlaces (A : Subalgebra (𝓞 K) K) (z : K) : Subalgebra (𝓞 K) K where
  carrier := {x | ∀ W : ValuationSubring K, A.toSubring ≤ W.toSubring → z ∉ W → x ∈ W}
  zero_mem' := by intro W _ _; exact W.zero_mem
  one_mem' := by intro W _ _; exact W.one_mem
  add_mem' := by intro x y h k W hW hz; exact W.toSubring.add_mem (h W hW hz) (k W hW hz)
  mul_mem' := by intro x y h k W hW hz; exact W.toSubring.mul_mem (h W hW hz) (k W hW hz)
  algebraMap_mem' := by intro a W hW _; exact hW (A.algebraMap_mem a)

omit [NumberField K] in
theorem valuation_contains {W : ValuationSubring K} (hW : A.toSubring ≤ W.toSubring)
    (hz : z ∈ W) (hx : x ∈ FiniteReduction.overring z) : x ∈ W := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact hz
  | algebraMap a => exact hW (A.algebraMap_mem a)
  | add x y _ _ hx hy => exact W.toSubring.add_mem hx hy
  | mul x y _ _ hx hy => exact W.toSubring.mul_mem hx hy

theorem intersect (hs : x ∈ FiniteReduction.overring z) (hr : x ∈ newPlaces A z) :
    x ∈ A := by
  by_contra hx
  obtain ⟨W,hW,h⟩ := separate hx
  exact h (hr W hW (fun hz => h (valuation_contains hW hz hs)))

omit [NumberField K] in
theorem inv_mem_new (A : Subalgebra (𝓞 K) K) (z : K) : z⁻¹ ∈ newPlaces A z :=
  fun W _ hz => W.nonunits_subset (W.inv_mem_nonunits_iff.mpr (Or.inr hz))

theorem local_unit (hz : z ∉ A) (hx : x ∈ newPlaces A z) :
    1+z⁻¹*x ≠ 0 ∧ (1+z⁻¹*x)⁻¹ ∈ newPlaces A z := by
  have h (W : ValuationSubring K) (hW : A.toSubring ≤ W.toSubring) (hn : z ∉ W) :
      W.valuation (1+z⁻¹*x) = 1 := by
    apply W.valuation.map_one_add_of_lt
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
      ((W.valuation_le_one_iff x).mpr (hx W hW hn)))
      (W.mem_nonunits_iff.mp (W.inv_mem_nonunits_iff.mpr (Or.inr hn)))
  constructor
  · obtain ⟨W,hW,hn⟩ := separate hz
    intro he
    simpa [he] using h W hW hn
  · intro W hW hn
    rw [← W.valuation_le_one_iff,map_inv₀,h W hW hn,inv_one]

end

end LU.Arithmetic.Upward
end
