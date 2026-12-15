module

public import DenseStatement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp

@[expose] public section

-- Source module DenseLattice
section

/-!
# A triangular integral basis from lower-left entries

Take the additive span of the first columns. Its second coordinates
form a subgroup B of the rationals. Determinants of any two vectors
in the span also belong to B. If r generates the integers in B, every
element of B divided by r belongs to the original subring. A lift
(b,r) and (1,0) now give the two columns of a stable basis.
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV LU.Arithmetic.Greenberg
open Matrix.SpecialLinearGroup

variable {G : Subgroup (SL ℚ)} {R : Subring ℚ} {x y u v b r : ℚ}

/-- Integer combinations of first columns, in coordinates. -/
inductive ColumnSpan (G : Subgroup (SL ℚ)) : ℚ → ℚ → Prop where
  | first (g : SL ℚ) (hg : g ∈ G) : ColumnSpan G (g.val 0 0) (g.val 1 0)
  | add {x y u v : ℚ} : ColumnSpan G x y → ColumnSpan G u v → ColumnSpan G (x+u) (y+v)
  | neg {x y : ℚ} : ColumnSpan G x y → ColumnSpan G (-x) (-y)

theorem first_column (G : Subgroup (SL ℚ)) : ColumnSpan G 1 0 := by
  simpa using ColumnSpan.first 1 G.one_mem

def ordinates (G : Subgroup (SL ℚ)) : AddSubgroup ℚ where
  carrier := {y | ∃ x, ColumnSpan G x y}
  zero_mem' := ⟨1,first_column G⟩
  add_mem' := by
    rintro _ _ ⟨x,hx⟩ ⟨u,hu⟩
    exact ⟨_,hx.add hu⟩
  neg_mem' := by
    rintro _ ⟨x,hx⟩
    exact ⟨_,hx.neg⟩

theorem ColumnSpan.ordinate (h : ColumnSpan G x y) : y ∈ ordinates G := ⟨x,h⟩

theorem ordinates_le (hf : ∀ g ∈ G, g.val 1 0 ∈ R) : ordinates G ≤ R.toAddSubgroup := by
  rintro y ⟨x,h⟩
  change y ∈ R
  induction h with
  | first g hg => exact hf _ hg
  | add _ _ h₁ h₂ => exact R.add_mem h₁ h₂
  | neg _ h₁ => exact R.neg_mem h₁

theorem ColumnSpan.act (h : ColumnSpan G x y) {g : SL ℚ} (hg : g ∈ G) :
    ColumnSpan G (g.val 0 0*x + g.val 0 1*y) (g.val 1 0*x + g.val 1 1*y) := by
  induction h with
  | first a ha =>
    simpa only [coe_mul,Matrix.mul_apply,Fin.sum_univ_two] using
      ColumnSpan.first (g*a) (G.mul_mem hg ha)
  | add _ _ h₁ h₂ =>
    simp only [mul_add]
    convert h₁.add h₂ using 1 <;> ring
  | neg _ h₁ =>
    simp only [mul_neg]
    convert h₁.neg using 1 <;> ring

theorem ColumnSpan.area (h : ColumnSpan G x y) (k : ColumnSpan G u v) :
    x*v-y*u ∈ ordinates G := by
  induction h with
  | first g hg =>
    have h₁ := (k.act (G.inv_mem hg)).ordinate
    rw [coe_inv,Matrix.adjugate_fin_two] at h₁
    change -g.val 1 0*u + g.val 0 0*v ∈ ordinates G at h₁
    rwa [neg_mul,add_comm,← sub_eq_add_neg] at h₁
  | add _ _ h₁ h₂ =>
    convert (ordinates G).add_mem h₁ h₂ using 1
    ring
  | neg _ h₁ =>
    convert (ordinates G).neg_mem h₁ using 1
    ring

theorem inverse_denominator (hy : y ∈ R) : (y.den:ℚ)⁻¹ ∈ R := by
  have hc : IsCoprime y.num (y.den:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using y.reduced)
  obtain ⟨a,b,hab⟩ := hc
  have hq := congrArg (fun z : ℤ => (z:ℚ)) hab
  push_cast at hq
  have hd : (y.den:ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have he : (y.den:ℚ)⁻¹ = (a:ℚ)*y + b := by
    apply mul_right_cancel₀ hd
    rw [inv_mul_cancel₀ hd,add_mul,mul_assoc,Rat.mul_den_eq_num]
    exact hq.symm
  rw [he]
  exact R.add_mem (R.mul_mem (intCast_mem R a) hy) (intCast_mem R b)

/-- B need only be an additive subgroup, with no module assumption. -/
theorem integer_generator {B : AddSubgroup ℚ} (hB : B ≤ R.toAddSubgroup)
    (hne : ∃ y ∈ B, y ≠ 0) :
    ∃ r : ℤ, (r:ℚ) ≠ 0 ∧ (r:ℚ) ∈ B ∧ ∀ y ∈ B, y/(r:ℚ) ∈ R := by
  let I := B.comap (Int.castAddHom ℚ)
  obtain ⟨r,hr⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one I
  simp only [zsmul_eq_mul,Int.cast_id,mul_one] at hr
  have hm : (r:ℚ) ∈ B := by
    change r ∈ I
    rw [← hr,Int.mem_zmultiples_iff]
  have hd (y : ℚ) (hy : y ∈ B) : r ∣ y.num := by
    rw [← Int.mem_zmultiples_iff,hr]
    change (y.num:ℚ) ∈ B
    have hn := B.zsmul_mem hy (y.den:ℤ)
    rwa [zsmul_eq_mul,Int.cast_natCast,mul_comm,Rat.mul_den_eq_num] at hn
  have hp : r ≠ 0 := by
    intro he
    obtain ⟨z,hz,hz'⟩ := hne
    have hu := hd _ hz
    rw [he,zero_dvd_iff] at hu
    exact (Rat.num_ne_zero.mpr hz') hu
  have hq : (r:ℚ) ≠ 0 := by exact_mod_cast hp
  refine ⟨r,hq,hm,?_⟩
  intro y hy
  obtain ⟨k,hk⟩ := hd y hy
  have he : y/(r:ℚ) = (k:ℚ)*(y.den:ℚ)⁻¹ := by
    apply (div_eq_iff hq).mpr
    calc
      y = (y.num:ℚ) / y.den := (Rat.num_div_den y).symm
      _ = _ := by rw [hk,Int.cast_mul,div_eq_mul_inv]; ring
  rw [he]
  exact R.mul_mem (intCast_mem R k) (inverse_denominator (hB hy))

/-- The two coordinates in the basis (1,0), (b,r) belong to R. -/
theorem coordinates (hb : ColumnSpan G b r) (hr : r ≠ 0)
    (hd : ∀ y ∈ ordinates G, y/r ∈ R)
    (h : ColumnSpan G (x+b*y) (r*y)) : x ∈ R ∧ y ∈ R := by
  have hx := hd _ (h.area hb)
  have hy := hd _ h.ordinate
  rw [show ((x+b*y)*r-r*y*b)/r = x by
    apply (div_eq_iff hr).mpr
    ring] at hx
  rw [mul_div_cancel_left₀ _ hr] at hy
  exact ⟨hx,hy⟩

def triangular (b r : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1,b;0,r]

theorem triangular_det (b r : ℚ) : (triangular b r).det = r := by
  simp [triangular,Matrix.det_fin_two]

theorem integral_triangular (hb : ColumnSpan G b r) (hr : r ≠ 0)
    (hd : ∀ y ∈ ordinates G, y/r ∈ R)
    (hp : (triangular b r).det ≠ 0) :
    G.map (basis (triangular b r) hp).toMonoidHom ≤ SL₂ R := by
  rintro _ ⟨g,hg,rfl⟩
  let A := basis (triangular b r) hp g
  have he : g.val * triangular b r = triangular b r * A.val :=
    (basis_eq _ hp g A).mp rfl
  change ∀ i j, A.val i j ∈ R
  intro i j
  have hj : ColumnSpan G (triangular b r 0 j) (triangular b r 1 j) := by
    fin_cases j
    · exact first_column G
    exact hb
  have hh : ColumnSpan G ((triangular b r * A.val) 0 j) ((triangular b r * A.val) 1 j) := by
    rw [← he]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact hj.act hg
  have hk : ColumnSpan G (A.val 0 j + b*A.val 1 j) (r*A.val 1 j) := by
    simpa [triangular,Matrix.mul_apply,Fin.sum_univ_two] using hh
  obtain ⟨hu,hv⟩ := coordinates hb hr hd hk
  fin_cases i
  · exact hu
  exact hv

theorem integral_basis {G : Subgroup (SL ℚ)} {R : Subring ℚ}
    (hf : ∀ g ∈ G, g.val 1 0 ∈ R) (hne : ∃ g ∈ G, g.val 1 0 ≠ 0) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℚ) (hp : P.det ≠ 0),
      G.map (basis P hp).toMonoidHom ≤ SL₂ R := by
  obtain ⟨g,hg,hn⟩ := hne
  have hy : ∃ y ∈ ordinates G, y ≠ 0 :=
    ⟨_,(ColumnSpan.first g hg).ordinate,hn⟩
  obtain ⟨r,hr,⟨b,hb⟩,hd⟩ := integer_generator (ordinates_le hf) hy
  have hp : (triangular b r).det ≠ 0 := by rw [triangular_det]; exact hr
  exact ⟨_,hp,integral_triangular hb hr hd hp⟩

end Route.DenseIV
end
end

-- Source module DenseChange
section

/-!
# Transport of congruence subgroups under a rational change of basis

Clearing the two matrices P and P⁻¹ separately gives the level m·u·v.
No finite-generation assumption on the group or the subring is needed.
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV LU.Arithmetic.Greenberg

variable {G : Subgroup (SL ℚ)} {R : Subring ℚ} {S : Set ℕ}

theorem principal_basis_symm {P : QMat} (hp : P.det ≠ 0)
    {m u v : ℕ} (hu : clears R u P) (hv : clears R v P⁻¹)
    {g : SL ℚ} (h : Principal R (m*(u*v)) g) :
    Principal R m ((basis P hp).symm g) := by
  choose x hx he using h
  let X : QMat := Matrix.of x
  have hX : clears R 1 X := by
    intro i j
    rw [Nat.cast_one,one_mul]
    exact hx i j
  have hg : g.val = 1 + ((m*(u*v):ℕ):ℚ) • X := by
    ext i j
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact he i j
  have hc : clears R (u*v) (P*X*P⁻¹) := by
    simpa only [mul_one] using clears_mul (clears_mul hu hX) hv
  intro i j
  refine ⟨_,hc i j,?_⟩
  rw [basis_symm_val,hg,mul_add,mul_one,mul_smul_comm,add_mul,
    Matrix.mul_nonsing_inv P hp.isUnit,smul_mul_assoc,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Nat.cast_mul m (u*v),mul_assoc]

theorem contains_map (h : Contains G R) (P : QMat) (hp : P.det ≠ 0) :
    Contains (G.map (basis P hp).toMonoidHom) R := by
  obtain ⟨m,hm,hG⟩ := h
  obtain ⟨u,hu,h₁⟩ := clear R P
  obtain ⟨v,hv,h₂⟩ := clear R P⁻¹
  refine ⟨m*(u*v),by positivity,?_⟩
  intro g hg
  exact ⟨_,hG _ (principal_basis_symm hp h₁ h₂ hg),(basis P hp).apply_symm_apply g⟩

theorem form_of_contains (h : Contains G (ringOf S))
    (hf : ∀ g ∈ G, g.val 1 0 ∈ ringOf S) (hne : ∃ g ∈ G, g.val 1 0 ≠ 0) :
    Form G S := by
  obtain ⟨P,hp,hG⟩ := integral_basis hf hne
  exact ⟨P,hp,hG,contains_map h P hp⟩

theorem basis_comp (P Q : QMat) (hp : P.det ≠ 0) (hq : Q.det ≠ 0)
    (hr : (P*Q).det ≠ 0) :
    (basis Q hq).toMonoidHom.comp (basis P hp).toMonoidHom =
      (basis (P*Q) hr).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  change basis Q hq (basis P hp g) = basis (P*Q) hr g
  symm
  apply (basis_eq _ _ _ _).mpr
  have h₁ := (basis_eq P hp g _).mp rfl
  have h₂ := (basis_eq Q hq (basis P hp g) _).mp rfl
  rw [← mul_assoc,h₁,mul_assoc,h₂,← mul_assoc]

theorem form_of_map (P : QMat) (hp : P.det ≠ 0)
    (h : Form (G.map (basis P hp).toMonoidHom) S) : Form G S := by
  obtain ⟨Q,hq,hG⟩ := h
  have hr : (P*Q).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hp hq
  rw [Subgroup.map_map,basis_comp P Q hp hq hr] at hG
  exact ⟨P*Q,hr,hG⟩

end Route.DenseIV
end
end
