module

public import DenseLevel
public import Mathlib.GroupTheory.Schreier

@[expose] public section

-- Source module DenseFiniteIndex
section

/-!
# Congruence and commensurability for arbitrary rational subrings

Reduction of four entries modulo m has finite image. Two matrices
with equal images differ by an element of the principal level. Neither
the argument nor the change of coordinates requires finite support.
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg
open LU.Arithmetic.Upward LU.Arithmetic.FiniteReduction
open scoped QuotientGroup

variable {G : Subgroup (SL ℚ)} {S : Set ℕ} {R : Subring ℚ} {m : ℕ}

theorem residue_near {x y : ℚ} (hx : x ∈ R) (hy : y ∈ R)
    (he : reduce R m ⟨x,hx⟩ = reduce R m ⟨y,hy⟩) : Near R ((m:ℚ)*1) x y := by
  obtain ⟨z,hz⟩ := (reduce_eq m _ _).mp he
  refine ⟨z,z.property,?_⟩
  have hz' := congrArg (fun a : R => (a:ℚ)) hz
  change x - y = ((m:R):ℚ)*(z:ℚ) at hz'
  rw [Subring.coe_natCast] at hz'
  rwa [mul_one]

theorem principal_of_close {x : SL ℚ} (hx : Close R (m:ℚ) x 1) : Principal R m x := by
  intro i j
  obtain ⟨z,hz,he⟩ := hx i j
  exact ⟨z,hz,(sub_eq_iff_eq_add.mp he).trans (add_comm _ _)⟩

theorem contains_relative (hc : Contains G R) : G.IsFiniteRelIndex (SL₂ R) := by
  classical
  obtain ⟨m,hm,h⟩ := hc
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex,Subgroup.finiteIndex_iff_finite_quotient]
  let _ := (quotient_size R.subtype Subtype.val_injective hm).1
  let J := G.subgroupOf (SL₂ R)
  let code (g : SL₂ R) (i j : Fin 2) : LU.Arithmetic.FiniteReduction.Mod R m :=
    reduce R m ⟨_,g.property i j⟩
  have hb (x : SL₂ R) : Bound R 1 x.val := by
    intro i j
    rw [one_mul];exact x.property i j
  have ht (x y : SL₂ R) (he : code x = code y) :
      (x : (SL₂ R) ⧸ J) = (y : (SL₂ R) ⧸ J) := by
    apply QuotientGroup.eq.mpr
    change (x.val)⁻¹*y.val ∈ G
    have hh : Close R ((m:ℚ)*1) y.val x.val := fun i j =>
      residue_near (y.property i j) (x.property i j) (congrFun (congrFun he.symm i) j)
    have hh' := (Close.refl R ((m:ℚ)*1) x.val⁻¹).mul hh (natCast_mem R m) R.one_mem
      (hb x).inv (hb y)
    rw [inv_mul_cancel] at hh'
    exact h _ (principal_of_close hh')
  choose r hr using fun x : (SL₂ R) ⧸ J => QuotientGroup.mk_surjective x
  apply Finite.of_injective (fun x : (SL₂ R) ⧸ J => code (r x))
  intro x y he
  exact (hr x).symm.trans ((ht (r x) (r y) he).trans (hr y))

theorem congruence_comm (h : Congruence G R) : G.Commensurable (SL₂ R) :=
  ⟨contains_relative h.2,rel_of_le h.1⟩

theorem form_comm_ring (h : Form G S) : G.Commensurable (SL₂ (ringOf S)) := by
  obtain ⟨P,hp,hc⟩ := h
  exact (commensurable_iff (basis P hp) G _ (comm_basis _ P hp)).mp (congruence_comm hc)

theorem form_integral (h : Form G S) : G.IsFiniteRelIndex integral := by
  have hi : rationalsAt 1 ≤ ringOf S := by
    apply Subring.closure_le.mpr
    simp
  have hs : integral ≤ SL₂ (ringOf S) := fun _ hx i j => hi (hx i j)
  have := (form_comm_ring h).1
  exact Subgroup.isFiniteRelIndex_of_le_right G hs

theorem finite_places (hf : Group.FG G) : (placesOf G).Finite := by
  obtain ⟨t,ht,_,he⟩ := places hf
  apply (Finset.finite_toSet t.primeFactors).subset
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨hp.1,(he p hp.1).mpr hp.2,ht.ne'⟩

end Route.DenseIV
end
end

-- Source module DenseFinite
section

/-!
# The finite-place case

The integral coset decomposition expresses the entire localized
matrix group as a product of the integral group and one marked
pair group. Finite generation now follows from Schreier's lemma
and the isomorphism induced by a rational change of coordinates.
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg
open LU.Arithmetic

variable {G : Subgroup (SL ℚ)} {S : Set ℕ} {R : Subring ℚ} {t : ℕ}

theorem form_comm (hs : Primes S) (_hne : S.Nonempty) (h : Form G S) (hf : S.Finite) :
    G.Commensurable (SL₂ (rationalsAt (∏ p ∈ hf.toFinset, p))) := by
  rw [←finite_ring hs hf]
  exact form_comm_ring h

theorem integral_join_pair (ht : 1 < t) :
    Local.ambient t = Local.ambient 1 ⊔ group (((1:ℤ):ℚ)/t) := by
  refine le_antisymm ?_ (sup_le (Width.integral_le t) (Local.group_le_ambient 1 ht))
  intro g hg
  have hc : (1:ℤ).natAbs.Coprime t := by simp
  obtain ⟨h,hh,f,hf,rfl⟩ := (Width.product_iff ht hc g).1.mp hg
  let J := Local.ambient 1 ⊔ group (((1:ℤ):ℚ)/t)
  have hh' : Local.ambient 1 ≤ J := le_sup_left
  have hf' : group (((1:ℤ):ℚ)/t) ≤ J := le_sup_right
  exact J.mul_mem (hh' hh) (hf' hf)

theorem ambient_fg (ht : 0 < t) : Group.FG (SL₂ (rationalsAt t)) := by
  rw [Certified.IV.rat_ring ht]
  change Group.FG (Local.ambient t)
  rcases eq_or_lt_of_le (show 1 ≤ t from ht) with h | h
  · rw [←h]
    exact Width.integral_fg
  rw [integral_join_pair h]
  apply (Group.fg_iff_subgroup_fg _).mpr
  refine ((Group.fg_iff_subgroup_fg _).mp Width.integral_fg).sup ?_
  exact (group _).fg_iff.mpr ⟨_,rfl,(Set.finite_singleton _).insert _⟩

theorem congruence_fg (hR : Group.FG (SL₂ R)) (h : Congruence G R) : Group.FG G := by
  have := contains_relative h.2
  let e := Subgroup.subgroupOfEquivOfLe h.1
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

theorem form_fg_finite (hs : Primes S) (h : Form G S) (hf : S.Finite) : Group.FG G := by
  have ht : 0 < ∏ p ∈ hf.toFinset, p :=
    Finset.prod_pos fun p hp => (hs p (hf.mem_toFinset.mp hp)).pos
  obtain ⟨P,hp,hc⟩ := h
  rw [finite_ring hs hf] at hc
  have := congruence_fg (ambient_fg ht) hc
  let e := G.equivMapOfInjective (basis P hp).toMonoidHom (basis P hp).injective
  exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

theorem form_fg (hs : Primes S) (_hne : S.Nonempty) (h : Form G S) (hf : S.Finite) :
    Group.FG G := form_fg_finite hs h hf

end Route.DenseIV
end
end
