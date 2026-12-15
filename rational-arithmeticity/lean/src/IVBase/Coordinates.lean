module

public import IVBase.Width

@[expose] public section

/-!
# Paper IV. Coordinates

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.StatementsPacking
section
namespace Claim.Packing

open Claim.IV Claim.Greenberg

def Rigid (G : Subgroup (SL ℚ)) : Prop :=
  U 1 ∈ G ∧ ∀ g ∈ G, g.val 1 0 = 0 → ∃ z : ℤ, g = U (z:ℚ)

end Claim.Packing
end

-- From Next.GreenbergBound
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Upward FiniteReduction

open scoped QuotientGroup

variable {R : Subring ℚ} {G : Subgroup (SL ℚ)} {m : ℕ}

theorem of_residue {x y : ℚ} (hm : 0 < m)
    (hx : (m:ℚ)*x ∈ R) (hy : (m:ℚ)*y ∈ R)
    (he : reduce R (m^2) ⟨_,hx⟩ = reduce R (m^2) ⟨_,hy⟩) :
    Near R (1*(m:ℚ)) x y := by
  obtain ⟨z,hz⟩ := (reduce_eq _ _ _).mp he
  have hz' := congrArg (fun a : R => (a:ℚ)) hz
  change (m:ℚ)*x - (m:ℚ)*y = (((↑(m^2) : R)) : ℚ) * (z:ℚ) at hz'
  rw [Subring.coe_natCast,Nat.cast_pow] at hz'
  refine ⟨z,z.property,?_⟩
  apply mul_left_cancel₀ (show (m:ℚ) ≠ 0 by positivity)
  linear_combination hz'

theorem integral_of_close {g : SL ℚ} (hc : Close R 1 g 1) : g ∈ SL₂ R := by
  intro i j
  obtain ⟨z,hz,he⟩ := hc i j
  rw [one_mul] at he
  rw [sub_eq_iff_eq_add.mp he]
  exact R.add_mem hz ((SL₂ R).one_mem i j)

theorem finite_of_bound (hm : 0 < m) (hb : ∀ g ∈ G, Upward.Bound R (m:ℚ) g) :
    (SL₂ R).IsFiniteRelIndex G := by
  classical
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex,Subgroup.finiteIndex_iff_finite_quotient]
  let _ := (quotient_size R.subtype Subtype.val_injective (pow_pos hm 2)).1
  let J := (SL₂ R).subgroupOf G
  let code (g : G) (i j : Fin 2) : FiniteReduction.Mod R (m^2) :=
    reduce R (m^2) ⟨_,hb g g.property i j⟩
  have h (x y : G) (he : code x = code y) : (x : G ⧸ J) = (y : G ⧸ J) := by
    apply QuotientGroup.eq.mpr
    change (x.val)⁻¹ * y.val ∈ SL₂ R
    have hc : Close R (1*(m:ℚ)) y.val x.val := fun i j =>
      of_residue hm (hb _ y.property i j) (hb _ x.property i j)
        (congrFun (congrFun he.symm i) j)
    have he' := (Close.refl R (1*(m:ℚ)) x.val⁻¹).mul hc R.one_mem (natCast_mem R m)
      (hb _ x.property).inv (hb _ y.property)
    rw [inv_mul_cancel] at he'
    exact integral_of_close he'
  choose r hr using fun x : G ⧸ J => QuotientGroup.mk_surjective x
  apply Finite.of_injective (fun x : G ⧸ J => code (r x))
  intro x y he
  exact (hr x).symm.trans ((h (r x) (r y) he).trans (hr y))

theorem rel_of_le {A : Type*} [Group A] {J K : Subgroup A} (h : J ≤ K) :
    K.IsFiniteRelIndex J :=
  Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
    ((Subgroup.relIndex_eq_one.mpr h).trans_ne one_ne_zero)

end LU.Arithmetic.Greenberg
end

-- From Next.GreenbergBasis
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg

open Matrix.SpecialLinearGroup

noncomputable section

variable {K : Type*} [Field K] (P : Matrix (Fin 2) (Fin 2) K) (hp : P.det ≠ 0)

def basis (P : Matrix (Fin 2) (Fin 2) K) (hp : P.det ≠ 0) : MulAut (SL K) where
  toFun g := ⟨P⁻¹ * g.val * P,by
    rw [Matrix.det_mul,Matrix.det_mul,g.property,mul_one,
      Matrix.det_nonsing_inv_mul_det P hp.isUnit]⟩
  invFun g := ⟨P * g.val * P⁻¹,by
    rw [Matrix.det_mul,Matrix.det_mul,g.property,mul_one,mul_comm,
      Matrix.det_nonsing_inv_mul_det P hp.isUnit]⟩
  left_inv g := by
    apply Subtype.ext
    change P * (P⁻¹ * g.val * P) * P⁻¹ = g.val
    rw [← mul_assoc,← mul_assoc,Matrix.mul_nonsing_inv P hp.isUnit,one_mul,
      Matrix.mul_nonsing_inv_cancel_right P _ hp.isUnit]
  right_inv g := by
    apply Subtype.ext
    change P⁻¹ * (P * g.val * P⁻¹) * P = g.val
    rw [← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul P hp.isUnit,one_mul,
      Matrix.nonsing_inv_mul_cancel_right P _ hp.isUnit]
  map_mul' g h := by
    apply Subtype.ext
    change P⁻¹ * (g.val * h.val) * P = P⁻¹ * g.val * P * (P⁻¹ * h.val * P)
    simp only [mul_assoc,Matrix.mul_nonsing_inv_cancel_left P _ hp.isUnit]

theorem basis_val (g : SL K) : (basis P hp g).val = P⁻¹ * g.val * P := rfl

theorem basis_symm_val (g : SL K) : ((basis P hp).symm g).val = P * g.val * P⁻¹ := rfl

theorem basis_eq (g h : SL K) : basis P hp g = h ↔ g.val * P = P * h.val := by
  constructor
  · rintro rfl
    rw [basis_val,mul_assoc,Matrix.mul_nonsing_inv_cancel_left P _ hp.isUnit]
  intro he
  apply Subtype.ext
  rw [basis_val,mul_assoc,he,Matrix.nonsing_inv_mul_cancel_left P _ hp.isUnit]

theorem normalize {u : SL K} (hu : u ≠ 1) (ht : u.val.trace = 2) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) K) (hq : Q.det ≠ 0), basis Q hq u = U 1 := by
  have hd := u.property
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  by_cases hc : u.val 1 0 = 0
  · by_cases hb : u.val 0 1 = 0
    · have ha : (u.val 0 0 - 1)^2 = 0 := by
        rw [hc,mul_zero] at hd
        linear_combination u.val 0 0*ht - hd
      have h₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
      have h₁ : u.val 1 1 = 1 := by linear_combination ht - h₀
      apply (hu _).elim
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h₀,h₁,hb,hc]
    refine ⟨!![u.val 0 1,0;u.val 1 1-1,1],by simp [Matrix.det_fin_two,hb],?_⟩
    apply (basis_eq _ _ _ _).mpr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,U]
    all_goals first | linear_combination u.val 0 1*ht |
      linear_combination u.val 1 1*ht - hd
  refine ⟨!![u.val 0 0-1,1;u.val 1 0,0],by simp [Matrix.det_fin_two,hc],?_⟩
  apply (basis_eq _ _ _ _).mpr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,U]
  all_goals first | linear_combination u.val 1 0*ht |
    linear_combination u.val 0 0*ht - hd

end

end LU.Arithmetic.Greenberg
end

-- From Next.GreenbergBasisReal
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg

open Matrix.SpecialLinearGroup

noncomputable section

section Density

variable (P : Matrix (Fin 2) (Fin 2) ℚ) (hp : P.det ≠ 0)

include hp in
theorem cast_det : ((Rat.castHom ℝ).mapMatrix P).det ≠ 0 := by
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff _ (Rat.castHom ℝ).injective).mpr hp

theorem embedding_basis (g : SL ℚ) :
    embedding (basis P hp g) =
      basis ((Rat.castHom ℝ).mapMatrix P) (cast_det P hp) (embedding g) := by
  symm
  apply (basis_eq _ _ _ _).mpr
  have h := (basis_eq P hp g _).mp rfl
  have he := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_mul,map_mul] at he
  exact he

variable (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : Q.det ≠ 0)

theorem continuous_basis : Continuous (basis Q hq) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun g : SL ℝ => Q⁻¹ * g.val * Q)
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

theorem continuous_basis_symm : Continuous (basis Q hq).symm := by
  apply continuous_induced_rng.mpr
  change Continuous (fun g : SL ℝ => Q * g.val * Q⁻¹)
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

theorem dense_image_iff (S : Set (SL ℝ)) :
    Dense (basis Q hq '' S) ↔ Dense S := by
  refine ⟨fun h => ?_,(basis Q hq).surjective.denseRange.dense_image (continuous_basis Q hq)⟩
  have hh := (basis Q hq).symm.surjective.denseRange.dense_image (continuous_basis_symm Q hq) h
  simpa only [Set.image_image,MulEquiv.symm_apply_apply,Set.image_id'] using hh

theorem dense_iff (G : Subgroup (SL ℚ)) :
    DenseReal (G.map (basis P hp).toMonoidHom) ↔ DenseReal G := by
  change Dense (embedding '' (basis P hp '' (G : Set (SL ℚ)))) ↔
    Dense (embedding '' (G : Set (SL ℚ)))
  rw [← dense_image_iff ((Rat.castHom ℝ).mapMatrix P) (cast_det P hp) (embedding '' (G : Set (SL ℚ)))]
  simp only [Set.image_image,embedding_basis]

end Density

section Arithmetic

variable (φ : MulAut (SL ℚ))
  (h : ∀ t : ℕ, 1 < t →
    ((SL₂ (rationalsAt t)).map φ.toMonoidHom).Commensurable (SL₂ (rationalsAt t)))
  (G : Subgroup (SL ℚ))

theorem commensurable_iff (H : Subgroup (SL ℚ)) (hc : (H.map φ.toMonoidHom).Commensurable H) :
    (G.map φ.toMonoidHom).Commensurable H ↔ G.Commensurable H := by
  have he : (G.map φ.toMonoidHom).Commensurable (H.map φ.toMonoidHom) ↔ G.Commensurable H :=
    Subgroup.Commensurable.map_injective_iff φ.injective
  exact ⟨fun hh => he.mp (hh.trans hc.symm),fun hh => (he.mpr hh).trans hc⟩

end Arithmetic

end

end LU.Arithmetic.Greenberg
end

-- From Next.TraceValuesTransfer
section
namespace LU.Arithmetic.TraceValues

open LU.Parabolic Matrix.SpecialLinearGroup

noncomputable section

variable {P : R} {q w : ℚ}

theorem denominators (A : R) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j, ∃ m : ℤ, (d:ℚ) * A i j = m := by
  let D (i j : Fin 2) := (A i j).den
  refine ⟨∏ i, ∏ j, D i j,
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (A i j).den_pos,?_⟩
  intro i j
  have h : D i j ∣ ∏ i, ∏ j, D i j :=
    (Finset.dvd_prod_of_mem (D i) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, D i j) (Finset.mem_univ i))
  obtain ⟨b,hb⟩ := h
  refine ⟨(b:ℤ)*(A i j).num,?_⟩
  rw [hb,Nat.cast_mul,mul_comm (D i j:ℚ),mul_assoc]
  simp [D]

end

end LU.Arithmetic.TraceValues
end

-- From Next.GreenbergCoordinates
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Matrix.SpecialLinearGroup

noncomputable section

abbrev QMat := Matrix (Fin 2) (Fin 2) ℚ

def clears (R : Subring ℚ) (m : ℕ) (P : QMat) : Prop :=
  ∀ i j, (m:ℚ)*P i j ∈ R

theorem clears_mul {R : Subring ℚ} {m n : ℕ} {P Q : QMat}
    (hp : clears R m P) (hq : clears R n Q) : clears R (m*n) (P*Q) := by
  intro i j
  rw [Nat.cast_mul,Matrix.mul_apply,Fin.sum_univ_two,mul_add,mul_mul_mul_comm,
    mul_mul_mul_comm (m:ℚ) n (P i 1)]
  exact R.add_mem (R.mul_mem (hp i 0) (hq 0 j)) (R.mul_mem (hp i 1) (hq 1 j))

theorem clear (R : Subring ℚ) (P : QMat) : ∃ m : ℕ, 0 < m ∧ clears R m P := by
  obtain ⟨d,hd,h⟩ := TraceValues.denominators P
  refine ⟨d,hd,?_⟩
  intro i j
  obtain ⟨z,hz⟩ := h i j
  rw [hz]
  exact intCast_mem R _

theorem finite_coord (R : Subring ℚ) (P Q : QMat) (φ : MulAut (SL ℚ))
    (he : ∀ g, (φ g).val = P * g.val * Q) :
    (SL₂ R).IsFiniteRelIndex ((SL₂ R).map φ.toMonoidHom) := by
  obtain ⟨m,hm,hp⟩ := clear R P
  obtain ⟨n,hn,hq⟩ := clear R Q
  apply finite_of_bound (show 0 < m*1*n by positivity)
  rintro _ ⟨a,ha,rfl⟩
  have h : clears R 1 a.val := fun i j => by rw [Nat.cast_one,one_mul]; exact ha i j
  change clears R _ (φ a).val
  rw [he]
  exact clears_mul (clears_mul hp h) hq

theorem comm_coord (R : Subring ℚ) (P Q : QMat) (φ : MulAut (SL ℚ))
    (he : ∀ g, (φ g).val = P * g.val * Q)
    (he' : ∀ g, (φ.symm g).val = Q * g.val * P) :
    ((SL₂ R).map φ.toMonoidHom).Commensurable (SL₂ R) := by
  refine ⟨?_,finite_coord R P Q φ he⟩
  have h := (finite_coord R Q P φ.symm he').map φ.toMonoidHom
  have hi : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun g => φ.apply_symm_apply g
  rwa [Subgroup.map_map,hi,Subgroup.map_id] at h

theorem comm_basis (R : Subring ℚ) (P : QMat) (hp : P.det ≠ 0) :
    ((SL₂ R).map (basis P hp).toMonoidHom).Commensurable (SL₂ R) :=
  comm_coord R P⁻¹ P (basis P hp) (basis_val P hp) (basis_symm_val P hp)

theorem comm_conj (R : Subring ℚ) (g : SL ℚ) :
    ((SL₂ R).map (MulAut.conj g).toMonoidHom).Commensurable (SL₂ R) := by
  apply comm_coord R g.val (g⁻¹).val
  · intro h
    change (g*h*g⁻¹).val = _
    rw [coe_mul,coe_mul]
  · intro h
    change (g⁻¹*h*g).val = _
    rw [coe_mul,coe_mul]

end

end LU.Arithmetic.Greenberg
end

-- From Next.GreenbergSupportRing
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg

open Matrix.SpecialLinearGroup

noncomputable section

open Local

variable {x : ℚ} {m n k : ℕ}

theorem loc_of_dvd_pow (h : x.den ∣ n^k) : x ∈ loc n := by
  obtain ⟨d,hd⟩ := h
  refine ⟨x.num*d,k,?_⟩
  rw [← Nat.cast_pow,hd,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,
    Int.cast_mul,Int.cast_natCast]

theorem loc_prime_support (hn : 0 < n) :
    x ∈ loc n ↔ x.den.primeFactors ⊆ n.primeFactors := by
  rw [← Nat.exists_dvd_pow_iff x.den_ne_zero hn.ne']
  refine ⟨?_,fun ⟨_,hd⟩ => loc_of_dvd_pow hd⟩
  rintro ⟨a,j,ha⟩
  have he : x = Rat.divInt a (n^j:ℕ) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,Nat.cast_pow]
    exact (eq_div_iff (by positivity)).mpr ha
  refine ⟨j,?_⟩
  rw [he]
  exact_mod_cast Rat.den_dvd a (n^j:ℕ)

theorem loc_of_dvd (h : m ∣ n) : loc m ≤ loc n := by
  obtain ⟨t,rfl⟩ := h
  rintro x ⟨a,j,ha⟩
  refine ⟨a*t^j,j,?_⟩
  rw [Nat.cast_mul,mul_pow,← mul_assoc,ha,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

theorem loc_coprime {A : AddSubgroup ℚ} (hc : m.Coprime n)
    (hm : ∀ x ∈ loc m, x ∈ A) (hn : ∀ x ∈ loc n, x ∈ A) :
    ∀ x ∈ loc (m*n), x ∈ A := by
  rintro x ⟨a,k,ha⟩
  rw [Nat.cast_mul,mul_pow] at ha
  have hx : x*(m:ℚ)^k ∈ loc n := ⟨a,k,by rwa [mul_assoc]⟩
  have hy : x*(n:ℚ)^k ∈ loc m := ⟨a,k,by rw [mul_assoc,mul_comm ((n:ℚ)^k)]; exact ha⟩
  have hi : IsCoprime ((m:ℤ)^k) ((n:ℤ)^k) := hc.cast.pow
  obtain ⟨r,s,he⟩ := hi
  have hq := congrArg (fun z : ℤ => (z:ℚ)) he
  push_cast at hq
  have h := A.add_mem (A.zsmul_mem (hn _ hx) r) (A.zsmul_mem (hm _ hy) s)
  rw [zsmul_eq_mul,zsmul_eq_mul,show (r:ℚ)*(x*m^k)+(s:ℚ)*(x*n^k) = x by
    linear_combination x * hq] at h
  exact h

theorem loc_product {A : AddSubgroup ℚ} (h₀ : ∀ x ∈ loc 1, x ∈ A)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (h : ∀ p ∈ S, ∀ x ∈ loc p, x ∈ A) :
    ∀ x ∈ loc (∏ p ∈ S, p), x ∈ A := by
  induction S using Finset.induction_on with
  | empty => simpa using h₀
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have hpp := hs p (Finset.mem_insert_self p S)
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    refine loc_coprime (hpp.coprime_iff_not_dvd.mpr ?_) (h p (Finset.mem_insert_self p S))
      (ih hs' (fun q hq => h q (Finset.mem_insert_of_mem hq)))
    intro hd
    obtain ⟨q,hq,hpq⟩ := (hpp.prime.dvd_finsetProd_iff (fun q => q)).mp hd
    rw [(Nat.prime_dvd_prime_iff_eq hpp (hs' q hq)).mp hpq] at hp
    exact hp hq

end

end LU.Arithmetic.Greenberg
end

-- From Next.GreenbergSupport
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg

open Matrix.SpecialLinearGroup

noncomputable section

open Local

variable {G : Subgroup (SL ℚ)}

theorem bounded_denominators (hf : Group.FG G) :
    ∃ Q : ℕ, 0 < Q ∧ G ≤ ambient Q := by
  classical
  obtain ⟨S,he,hs⟩ := G.fg_iff.mp ((Group.fg_iff_subgroup_fg G).mp hf)
  let D (g : SL ℚ) := ∏ i, ∏ j, (g.val i j).den
  let Q := ∏ g ∈ hs.toFinset, D g
  have hp : 0 < Q := Finset.prod_pos fun g _ => Finset.prod_pos fun i _ =>
    Finset.prod_pos fun j _ => (g.val i j).den_pos
  refine ⟨Q,hp,?_⟩
  rw [← he]
  apply (Subgroup.closure_le _).mpr
  intro g hg i j
  apply loc_of_dvd_pow (k := 1)
  rw [pow_one]
  exact (Finset.dvd_prod_of_mem (fun j => (g.val i j).den) (Finset.mem_univ j)).trans
    ((Finset.dvd_prod_of_mem (fun i => ∏ j, (g.val i j).den) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem D (hs.mem_toFinset.mpr hg)))

end

end LU.Arithmetic.Greenberg
end

-- From Next.GreenbergSupportExact
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg

open Matrix.SpecialLinearGroup

noncomputable section

open Local

variable {G : Subgroup (SL ℚ)} {T m p k : ℕ} {x : ℚ}

theorem denominator_loss (hm : 0 < m) (hp : Nat.Prime p)
    (hd : p^(m.factorization p+k) ∣ x.den) :
    p^k ∣ ((m:ℚ)*x).den := by
  have h := Rat.mul_den_dvd (m:ℚ)⁻¹ ((m:ℚ)*x)
  rw [inv_mul_cancel_left₀ (show (m:ℚ) ≠ 0 by positivity),Rat.inv_natCast_den_of_pos hm] at h
  have h' := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hm.ne' ((m:ℚ)*x).den_ne_zero)).mp
    (hd.trans h)
  rw [Nat.factorization_mul hm.ne' ((m:ℚ)*x).den_ne_zero,Finsupp.add_apply] at h'
  exact (hp.pow_dvd_iff_le_factorization ((m:ℚ)*x).den_ne_zero).mpr (Nat.le_of_add_le_add_left h')

end

end LU.Arithmetic.Greenberg
end

-- From Next.GreenbergPlaces
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg Local

variable {G : Subgroup (SL ℚ)} {Q T p : ℕ}

theorem bounded_exponent (G : Subgroup (SL ℚ)) (p : ℕ) :
    ∃ k : ℕ, Nat.Prime p → ¬UnboundedAt G p → ∀ g ∈ G, ∀ i j, ¬p^k ∣ (g.val i j).den := by
  by_cases h : Nat.Prime p ∧ ¬UnboundedAt G p
  · have hb := h.2
    rw [Denominator.entry_unbounded h.1] at hb
    push Not at hb
    obtain ⟨k,hk⟩ := hb
    exact ⟨k,fun _ _ => hk⟩
  exact ⟨0,fun hp hn => (h ⟨hp,hn⟩).elim⟩

theorem bounded_of_places (hq : 0 < Q) (hb : G ≤ ambient Q) (ht : 0 < T)
    (hs : ∀ p : ℕ, Nat.Prime p → UnboundedAt G p → p ∣ T) :
    BoundedOutside G T := by
  choose f hf using bounded_exponent G
  let m := ∏ p ∈ Q.primeFactors, p^(f p)
  have hm : 0 < m := Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  refine ⟨m,hm,fun g hg i j => ?_⟩
  let x := g.val i j
  have hd : x.den ∣ m*T^x.den := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    by_cases hz : k = 0
    · rw [hz,pow_zero]
      exact one_dvd _
    by_cases hu : UnboundedAt G p
    · have hle := ((hp.pow_dvd_iff_le_factorization x.den_ne_zero).mp hk).trans
        (Nat.factorization_lt p x.den_ne_zero).le
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd_of_le (hs p hp hu) hle) _
    have hq' := (loc_prime_support hq).mp (hb hg i j)
      (Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p hz).trans hk,x.den_ne_zero⟩)
    have hle : k ≤ f p := (lt_of_not_ge (fun h => hf p hp hu g hg i j
      ((pow_dvd_pow _ h).trans hk))).le
    have hdiv : p^(f p) ∣ m := Finset.dvd_prod_of_mem (fun r => r^(f r)) hq'
    exact dvd_mul_of_dvd_left ((pow_dvd_pow p hle).trans hdiv) _
  obtain ⟨a,ha⟩ := (Denominator.clear_rat _ _).mpr hd
  rw [Nat.cast_mul,Nat.cast_pow,mul_right_comm] at ha
  rw [Certified.IV.rat_ring ht]
  exact ⟨a,x.den,ha⟩

theorem places_of_bound (hq : 0 < Q) (hb : G ≤ ambient Q) :
    ∃ T : ℕ, 0 < T ∧ BoundedOutside G T ∧
      ∀ p : ℕ, Nat.Prime p → (p ∣ T ↔ UnboundedAt G p) := by
  classical
  let S := Q.primeFactors.filter (UnboundedAt G)
  let T := ∏ p ∈ S, p
  have hs : ∀ p ∈ S, Nat.Prime p := fun _ hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  have ht : 0 < T := Finset.prod_pos fun p hp => (hs p hp).pos
  have he (p : ℕ) (hp : Nat.Prime p) : p ∣ T ↔ UnboundedAt G p := by
    constructor
    · intro hd
      obtain ⟨q,hq',hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun p => p)).mp hd
      rw [(Nat.prime_dvd_prime_iff_eq hp (hs q hq')).mp hpq]
      exact (Finset.mem_filter.mp hq').2
    intro hu
    obtain ⟨g,hg,i,j,hd⟩ := (Denominator.entry_unbounded hp).mp hu 1
    rw [pow_one] at hd
    have hq' := (loc_prime_support hq).mp (hb hg i j)
      (Nat.mem_primeFactors.mpr ⟨hp,hd,Rat.den_ne_zero _⟩)
    exact Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.mpr ⟨hq',hu⟩)
  exact ⟨T,ht,bounded_of_places hq hb ht (fun p hp => (he p hp).mpr),he⟩

theorem places (hf : Group.FG G) :
    ∃ T : ℕ, 0 < T ∧ BoundedOutside G T ∧
      ∀ p : ℕ, Nat.Prime p → (p ∣ T ↔ UnboundedAt G p) := by
  obtain ⟨Q,hq,hb⟩ := bounded_denominators hf
  exact places_of_bound hq hb

end LU.Arithmetic.Greenberg
end
