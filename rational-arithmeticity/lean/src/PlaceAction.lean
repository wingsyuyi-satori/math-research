module

public import SeedBound
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

-- Source module PlaceSphere
section

/-!
# The homogeneous set of global vertices of denominator D

This finite type consists of the tuples actually obtained from
rational matrices. Cartan decomposition gives transitivity of the
integral action, without any appeal to strong approximation.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg
  LU.Arithmetic.Greenberg.Denominator Finset

variable {D : ℕ} {x y : SL ℚ}

@[ext] structure Sphere (D : ℕ) where
  val : D.primeFactors → ℕ
  attained : ∃ x : SL ℚ, ExactDen D x ∧ tuple D.primeFactors x = val

def point (hx : ExactDen D x) : Sphere D := ⟨tuple _ x,x,hx,rfl⟩

theorem point_eq (hx : ExactDen D x) (hy : ExactDen D y) :
    point hx = point hy ↔ x⁻¹*y ∈ integral := by
  rw [Cartan.integral_iff,←tuple_eq hx.1.ne' (Subset.refl D.primeFactors)
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1) (clears_self hx) (clears_self hy)]
  exact ⟨fun h => congrArg Sphere.val h,fun h => Sphere.ext h⟩

namespace Sphere

def rep (u : Sphere D) : SL ℚ := u.attained.choose

theorem exact (u : Sphere D) : ExactDen D u.rep := u.attained.choose_spec.1

theorem tuple_rep (u : Sphere D) : tuple D.primeFactors u.rep = u.val :=
  u.attained.choose_spec.2

@[simp] theorem point_rep (u : Sphere D) : point u.exact = u := Sphere.ext u.tuple_rep

theorem card_le (A : Finset (Sphere D)) :
    A.card ≤ 2^D.primeFactors.card * D^2 := by
  classical
  rcases A.eq_empty_or_nonempty with ha|⟨x,_⟩
  · simp [ha]
  have hd := x.exact.1.ne'
  have ht := tuple_sphere hd (Subset.refl D.primeFactors)
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1) (A.image rep) (by
      intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact z.exact)
  refine le_trans ?_ ht
  apply card_le_card_of_injOn val
  · intro y hy
    exact mem_image.mpr ⟨y.rep,mem_image_of_mem _ hy,y.tuple_rep⟩
  exact fun _ _ _ _ h => Sphere.ext h

instance : Fintype (Sphere D) := fintypeOfFinsetCardLe _ card_le

theorem volume_upper (D : ℕ) : Fintype.card (Sphere D) ≤ 2^D.primeFactors.card * D^2 :=
  (card_univ.symm.le.trans (card_le univ))

theorem exact_smul (g : integral) (hx : ExactDen D x) : ExactDen D (g.val*x) :=
  ((Cartan.Same.refl x).left g.property).exactDen hx

instance : SMul integral (Sphere D) where
  smul g u := point (exact_smul g u.exact)

theorem smul_point (g : integral) (hx : ExactDen D x) :
    g • point hx = point (exact_smul g hx) := by
  change point (exact_smul g (point hx).exact) = _
  rw [point_eq,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact (point_eq (point hx).exact hx).mp (point_rep _)

instance : MulAction integral (Sphere D) where
  one_smul u := by
    change point (exact_smul 1 u.exact) = u
    refine Eq.trans ?_ u.point_rep
    rw [point_eq]
    simp
  mul_smul g h u := by
    change point (exact_smul (g*h) u.exact) = g • point (exact_smul h u.exact)
    rw [smul_point,point_eq]
    simp [mul_assoc]

theorem transitive (u v : Sphere D) : ∃ g : integral, g • u = v := by
  obtain ⟨g,hg,t,ht,he⟩ := cartan v.exact u.exact
  refine ⟨⟨g,hg⟩,?_⟩
  change point (exact_smul ⟨g,hg⟩ u.exact) = v
  refine Eq.trans ?_ v.point_rep
  rw [point_eq]
  change (g*u.rep)⁻¹*v.rep ∈ integral
  rw [he,inv_mul_cancel_left]
  exact ht

instance : MulAction.IsPretransitive integral (Sphere D) := ⟨transitive⟩

end Sphere

end Route.Place
end
end

-- Source module PlaceReduction
section

/-!
# Reduction of the integral subgroup and equal fibers
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg LU.Arithmetic
  Matrix.SpecialLinearGroup Core

abbrev SLMod (N : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod N)

variable {m N : ℕ} {x y : integral}

theorem coordinates_one (x : integral) (i j : Fin 2) :
    (coordinates 1 x.val (i,j) : ℚ) = x.val.val i j := by
  rw [coordinates_eq (Cartan.integral_iff.mp x.property),Nat.cast_one,one_mul]

def integerMatrix (x : integral) : FiniteReduction.G ℤ :=
  ⟨Matrix.of (fun i j => coordinates 1 x.val (i,j)),by
    have hd := x.val.property
    rw [Matrix.det_fin_two] at hd ⊢
    apply Int.cast_injective (α:=ℚ)
    simp only [Matrix.of_apply,Int.cast_sub,Int.cast_mul,Int.cast_one,coordinates_one]
    exact hd⟩

theorem integerMatrix_cast (x : integral) (i j : Fin 2) :
    ((integerMatrix x).val i j : ℚ) = x.val.val i j := coordinates_one x i j

def integerMap : integral →* FiniteReduction.G ℤ where
  toFun := integerMatrix
  map_one' := by
    ext i j
    apply Int.cast_injective (α:=ℚ)
    rw [integerMatrix_cast]
    change (1 : SL ℚ).val i j = ((1 : FiniteReduction.G ℤ).val i j : ℚ)
    simp [Matrix.one_apply,apply_ite]
  map_mul' x y := by
    ext i j
    apply Int.cast_injective (α:=ℚ)
    rw [integerMatrix_cast,coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      Int.cast_add,Int.cast_mul,Int.cast_mul]
    simp only [integerMatrix_cast,Subgroup.coe_mul,coe_mul,Matrix.mul_apply,Fin.sum_univ_two]

theorem integerMap_surjective : Function.Surjective integerMap := by
  intro g
  let y := Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) g
  have hy : y ∈ integral := by
    apply Cartan.integral_iff.mpr
    intro i j
    refine ⟨g.val i j,?_⟩
    rw [Nat.cast_one,one_mul]
    rfl
  refine ⟨⟨y,hy⟩,?_⟩
  ext i j
  apply Int.cast_injective (α:=ℚ)
  exact integerMatrix_cast ⟨y,hy⟩ i j

def reduce (N : ℕ) : integral →* SLMod N :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))).comp integerMap

theorem reduce_apply (N : ℕ) (x : integral) (i j : Fin 2) :
    (reduce N x).val i j = (coordinates 1 x.val (i,j) : ZMod N) := rfl

theorem reduce_eq_iff :
    reduce N x = reduce N y ↔
      ∀ i j, Int.ModEq N (coordinates 1 x.val (i,j)) (coordinates 1 y.val (i,j)) := by
  constructor
  · intro h i j
    rw [←ZMod.intCast_eq_intCast_iff,←reduce_apply,←reduce_apply,h]
  intro h
  ext i j
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i j)

theorem reduce_surjective (N : ℕ) [NeZero N] : Function.Surjective (reduce N) :=
  (FiniteReduction.map_surjective (Int.castRingHom (ZMod N))
    ZMod.intCast_surjective).comp integerMap_surjective

def reduceMod (h : m ∣ N) : SLMod N →* SLMod m :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod m))

theorem reduceMod_surjective [NeZero m] (h : m ∣ N) :
    Function.Surjective (reduceMod h) :=
  FiniteReduction.map_surjective (ZMod.castHom h (ZMod m)) (ZMod.castHom_surjective h)

theorem reduceMod_reduce (h : m ∣ N) (x : integral) :
    reduceMod h (reduce N x) = reduce m x := by
  ext i j
  change ZMod.castHom h (ZMod m) ((reduce N x).val i j) = _
  rw [reduce_apply,reduce_apply,map_intCast]

theorem reduceMod_fiber [NeZero m] (h : m ∣ N) (g : SLMod m) :
    Nat.card {y : SLMod N // reduceMod h y = g} = Nat.card (reduceMod h).ker :=
  Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective (reduceMod_surjective h) g)

end Route.Place
end
end

-- Source module PlaceStabilizer
section

/-!
# The stabilizer of a diagonal base point

The integral stabilizer is exactly the inverse image of the upper
triangular subgroup at level D². A family of lower shears gives a
matching lower bound for the size of the orbit.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg LU.Arithmetic
  LU.Arithmetic.Greenberg.Denominator Core Matrix.SpecialLinearGroup

variable (D : ℕ) [NeZero D]

def diagonal : SL ℚ :=
  ⟨!![(D:ℚ)⁻¹,0;0,(D:ℚ)],by
    rw [Matrix.det_fin_two]
    simp [NeZero.ne D]⟩

theorem diagonal_exact : ExactDen D (diagonal D) := by
  have hd := NeZero.ne D
  have hc : Clears D (diagonal D) := by
    intro i j
    refine ⟨!![(1:ℤ),0;0,(D:ℤ)*D] i j,?_⟩
    fin_cases i <;> fin_cases j <;> simp [diagonal,hd]
  refine ⟨Nat.pos_of_ne_zero hd,fun m => ⟨fun h => ?_,fun h => ((exact_den _).2 _).mpr
    ((((exact_den _).2 _).mp hc).trans h)⟩⟩
  obtain ⟨z,hz⟩ := h 0 0
  change (m:ℚ)*(D:ℚ)⁻¹ = z at hz
  apply Int.natCast_dvd_natCast.mp
  refine ⟨z,?_⟩
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,←hz]
  have hd' : (D:ℚ) ≠ 0 := by positivity
  field_simp

def origin : Sphere D := point (diagonal_exact D)

theorem conjugate (g : integral) :
    ((diagonal D)⁻¹*g.val*diagonal D).val =
      !![g.val.val 0 0,(D:ℚ)^2*g.val.val 0 1;
        g.val.val 1 0/(D:ℚ)^2,g.val.val 1 1] := by
  have hd : (D:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  ext i j
  simp only [coe_mul,coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [diagonal] <;> field_simp

theorem fixed_iff (g : integral) :
    g • origin D = origin D ↔ (reduce (D^2) g).val 1 0 = 0 := by
  rw [origin,eq_comm,Sphere.smul_point,point_eq,←mul_assoc,Cartan.integral_iff,
    reduce_apply,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hd : (D:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h 1 0
    rw [conjugate,Nat.cast_one,one_mul] at hz
    change g.val.val 1 0/(D:ℚ)^2 = z at hz
    refine ⟨z,?_⟩
    apply Int.cast_injective (α:=ℚ)
    rw [coordinates_one,Int.cast_mul,Int.cast_natCast,Nat.cast_pow,←hz]
    field_simp
  rintro ⟨z,hz⟩ i j
  rw [conjugate,Nat.cast_one,one_mul]
  fin_cases i <;> fin_cases j
  · exact ⟨_,(coordinates_one g 0 0).symm⟩
  · refine ⟨(D:ℤ)^2*coordinates 1 g.val (0,1),?_⟩
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,coordinates_one]
    rfl
  · refine ⟨z,?_⟩
    change g.val.val 1 0/(D:ℚ)^2 = z
    rw [←coordinates_one,hz,Int.cast_mul,Int.cast_natCast,Nat.cast_pow]
    field_simp
  · exact ⟨_,(coordinates_one g 1 1).symm⟩

theorem sphere_volume_lower :
    D^2 ≤ Fintype.card (Sphere D) := by
  choose f hf using fun k : ZMod (D^2) =>
    reduce_surjective (D^2) (FiniteReduction.low k)
  have hi : Function.Injective (fun k => f k • origin D) := by
    intro a b h
    change f a • origin D = f b • origin D at h
    have he : ((f a)⁻¹*f b) • origin D = origin D := by
      rw [mul_smul,←h,inv_smul_smul]
    rw [fixed_iff,map_mul,map_inv,hf,hf,coe_mul,coe_inv,Matrix.adjugate_fin_two,
      Matrix.mul_apply,Fin.sum_univ_two] at he
    simpa [FiniteReduction.low,neg_add_eq_zero] using he
  simpa [ZMod.card] using Fintype.card_le_of_injective _ hi

end Route.Place
end
end

-- Source module PlaceAction
section

/-!
# The finite action factors through level D²
-/

noncomputable section

namespace Route.Place

open Claim.Greenberg

variable {D : ℕ} [NeZero D]

theorem smul_of_reduce_eq {g h : integral} (he : reduce (D^2) g = reduce (D^2) h)
    (x : Sphere D) : g • x = h • x := by
  obtain ⟨r,rfl⟩ := Sphere.transitive (origin D) x
  rw [←mul_smul,←mul_smul]
  apply MulAction.injective (g*r)⁻¹
  dsimp only
  rw [inv_smul_smul,←mul_smul,eq_comm,fixed_iff,map_mul,map_inv,map_mul,map_mul,he,
    inv_mul_cancel]
  simp

instance : SMul (SLMod (D^2)) (Sphere D) where
  smul g x := (reduce_surjective (D^2) g).choose • x

theorem reduce_smul (g : integral) (x : Sphere D) : reduce (D^2) g • x = g • x :=
  smul_of_reduce_eq (reduce_surjective _ _).choose_spec x

instance : MulAction (SLMod (D^2)) (Sphere D) where
  one_smul x := by
    rw [←map_one (reduce (D^2)),reduce_smul,one_smul]
  mul_smul g h x := by
    obtain ⟨g,rfl⟩ := reduce_surjective _ g
    obtain ⟨h,rfl⟩ := reduce_surjective _ h
    rw [←map_mul,reduce_smul,reduce_smul,reduce_smul,mul_smul]

theorem mod_transitive (x y : Sphere D) : ∃ g : SLMod (D^2), g • x = y := by
  obtain ⟨g,hg⟩ := Sphere.transitive x y
  exact ⟨reduce _ g,(reduce_smul _ _).trans hg⟩

instance : MulAction.IsPretransitive (SLMod (D^2)) (Sphere D) := ⟨mod_transitive⟩

theorem mod_fixed_iff (g : SLMod (D^2)) :
    g • origin D = origin D ↔ g.val 1 0 = 0 := by
  obtain ⟨g,rfl⟩ := reduce_surjective _ g
  rw [reduce_smul,fixed_iff]

end Route.Place
end
end

-- Source module PlaceLevel
section

/-!
# Size of the finite matrix group and a large prime power
-/

noncomputable section

namespace Route.Place

open Finset LU.Arithmetic Matrix.SpecialLinearGroup

variable {H : ℕ} {S : Finset ℕ}

def firstCol (g : SLMod H) := (g.val 0 0,g.val 1 0)

theorem firstCol_eq {g h : SLMod H} (he : firstCol h = firstCol g) :
    h⁻¹*g = FiniteReduction.up ((h⁻¹*g).val 0 1) := by
  have ha : h.val 0 0 = g.val 0 0 := congrArg Prod.fst he
  have hc : h.val 1 0 = g.val 1 0 := congrArg Prod.snd he
  have hd := FiniteReduction.det_one h
  apply FiniteReduction.column_one
  · rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,←ha,←hc]
    simp
    linear_combination hd
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,←ha,←hc]
  simp [mul_comm]

theorem card_SLMod_le (H : ℕ) [NeZero H] :
    Fintype.card (SLMod H) ≤ H^3 := by
  classical
  let anchor := fun t => if h : ∃ g : SLMod H, firstCol g = t then h.choose else 1
  have he (g : SLMod H) : firstCol (anchor (firstCol g)) = firstCol g := by
    have hx : ∃ h : SLMod H, firstCol h = firstCol g := ⟨g,rfl⟩
    simpa only [anchor,dite_eq_left hx] using hx.choose_spec
  let f := fun g : SLMod H => (firstCol g, ((anchor (firstCol g))⁻¹*g).val 0 1)
  have hi : Function.Injective f := by
    intro g h hgh
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hgh
    have hg := firstCol_eq (he g)
    have hh := firstCol_eq (he h)
    rw [h₁] at hg h₂
    rw [h₂,←hh] at hg
    exact mul_left_cancel hg
  apply (Fintype.card_le_of_injective _ hi).trans
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,pow_succ,pow_two]

theorem large_power (hH : H ≠ 0) (hS : H.primeFactors ⊆ S)
    (hp : ∀ p ∈ S, Nat.Prime p) (hb : (∏ p ∈ S, p)^S.card < H) :
    ∃ p ∈ S, ∃ e : ℕ, p.Prime ∧ 2 ≤ e ∧ p^e ∣ H ∧ H ≤ (p^e)^S.card := by
  have hne : S.Nonempty := by
    by_contra hn
    have he := prod_primes hH hS
    rw [not_nonempty_iff_eq_empty.mp hn] at he hb
    simp at he hb
    omega
  obtain ⟨p,hm,hmax⟩ := exists_max_image S (fun p => p^H.factorization p) hne
  have hh : H ≤ (p^H.factorization p)^S.card := by
    calc
      H = ∏ q ∈ S, q^H.factorization q := (prod_primes hH hS).symm
      _ ≤ ∏ _q ∈ S, p^H.factorization p := prod_le_prod hmax
      _ = _ := prod_const _
  refine ⟨p,hm,H.factorization p,hp p hm,?_,Nat.ordProj_dvd H p,hh⟩
  by_contra! he
  have hle : p^H.factorization p ≤ p := by
    simpa using (Nat.pow_le_pow_right (hp p hm).pos (show H.factorization p ≤ 1 by omega))
  have hsize : p ≤ ∏ q ∈ S, q :=
    Nat.le_of_dvd (prod_pos fun q hq => (hp q hq).pos) (dvd_prod_of_mem id hm)
  exact hb.not_ge (hh.trans (Nat.pow_le_pow_left (hle.trans hsize) _))

end Route.Place
end
end
