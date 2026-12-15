module

public import IVSection
public import IVStandard

@[expose] public section

/-!
# Equality with a stabilizer and containment of a literal reduction kernel

IVStatement defines reduction and the rational change of basis used in IVStandard.
These proofs relate the entrywise tests to the actual quotient-ring groups.
-/

noncomputable section
namespace PaperIV.Statement

open Claim.IV hiding SL
open Route.DenseIV LU.Arithmetic.Greenberg

theorem range_include (R : Subring ℚ) : (includeSL R).range = SL₂ R := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩ i j
    exact (x.val i j).property
  intro h
  let a : Matrix (Fin 2) (Fin 2) R := fun i j => ⟨g.val i j, h i j⟩
  have ha : a.det = 1 := by
    apply Subtype.ext
    rw [Matrix.det_fin_two]
    exact (Matrix.det_fin_two g.val).symm.trans g.property
  exact ⟨⟨a,ha⟩,rfl⟩

theorem entry_iff (R : Subring ℚ) (s : ℤ) (x : GroupOver R) (i j : Fin 2) :
    (reduction R s x).val i j = (1 : GroupOver (R ⧸ residue R s)).val i j ↔
    ∃ z ∈ R, (includeSL R x).val i j - (1 : M) i j = (s : ℚ) * z := by
  let φ := Ideal.Quotient.mk (residue R s)
  have hid : (1 : GroupOver (R ⧸ residue R s)).val i j =
      φ ((1 : GroupOver R).val i j) := by
    change (1 : Matrix (Fin 2) (Fin 2) _) i j = φ ((1 : Matrix (Fin 2) (Fin 2) R) i j)
    simp only [Matrix.one_apply]
    split <;> simp
  have hid' : (1 : M) i j = (((1 : GroupOver R).val i j : R) : ℚ) := by
    change (1 : M) i j = (((1 : Matrix (Fin 2) (Fin 2) R) i j : R) : ℚ)
    simp only [Matrix.one_apply]
    split <;> simp
  rw [hid, hid']
  change φ (x.val i j) = φ ((1 : GroupOver R).val i j) ↔
    ∃ z ∈ R, (x.val i j : ℚ) - _ = (s : ℚ) * z
  rw [show φ = Ideal.Quotient.mk (residue R s) from rfl,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem, residue, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,z.property,by simpa using congrArg R.subtype hz⟩
  rintro ⟨z,hz,h⟩
  refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
  simpa using h

theorem stabilizer_iff (q : ℚ) (g : SL) :
    let R := Subring.closure {(q.den : ℚ)⁻¹}
    g ∈ (gammaOne R q.num).map (includeSL R) ↔ fixesColumn q g := by
  let R := Subring.closure {(q.den : ℚ)⁻¹}
  have he (x : GroupOver R) : x ∈ gammaOne R q.num ↔
      ∀ i : Fin 2, ∃ z ∈ R, (includeSL R x).val i 0 - (1 : M) i 0 = (q.num : ℚ) * z := by
    simp only [← entry_iff]
    rw [gammaOne, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    change (reduction R q.num x).val.mulVec (Pi.single 0 1) = Pi.single 0 1 ↔ _
    rw [Matrix.mulVec_single_one, funext_iff]
    apply forall_congr'
    intro i
    change (reduction R q.num x).val i 0 = (Pi.single (0 : Fin 2) 1 : Fin 2 → R ⧸ residue R q.num) i ↔
      _ = (1 : Matrix (Fin 2) (Fin 2) (R ⧸ residue R q.num)) i 0
    rw [Pi.single_apply, Matrix.one_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,(he x).mp hx⟩
  rintro ⟨⟨x,rfl⟩,hx⟩
  exact ⟨x,(he x).mpr hx,rfl⟩

theorem stabilizer_theorem : StabilizerTheorem := by
  intro q h0 h4
  obtain ⟨h,hidx⟩ := theoremA q h0 h4
  refine ⟨?_,hidx⟩
  ext g
  exact (h g).trans (stabilizer_iff q g).symm

theorem kernel_iff (R : Subring ℚ) (m : ℕ) (x : GroupOver R) :
    x ∈ (reduction R m).ker ↔ Principal R m (includeSL R x) := by
  rw [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.ext_iff]
  simp only [entry_iff, Int.cast_natCast, sub_eq_iff_eq_add', Principal]

theorem principal_lift (R : Subring ℚ) (m : ℕ) (x : SL) (h : Principal R m x) :
    ∃ y ∈ (reduction R m).ker, includeSL R y = x := by
  have hi : x ∈ (includeSL R).range := by
    rw [range_include]
    intro i j
    obtain ⟨z,hz,he⟩ := h i j
    rw [he]
    refine R.add_mem ?_ (R.mul_mem (natCast_mem _ _) hz)
    rw [Matrix.one_apply]
    split
    · exact R.one_mem
    · exact R.zero_mem
  obtain ⟨y,rfl⟩ := hi
  exact ⟨y,(kernel_iff R m y).mpr h,rfl⟩

theorem congruent_iff (G : Subgroup SL) (S : Set ℕ) :
    congruentOver G (integersAt S) ↔ Form G S := by
  let R := integersAt S
  constructor
  · rintro ⟨P,H,⟨m,hm,hker⟩,he⟩
    have hp : P.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero P
    refine ⟨P.val,hp,?_,m,hm,?_⟩
    · rintro _ ⟨g,hg,rfl⟩
      rw [show ringOf S = R from rfl, ← range_include]
      obtain ⟨x,_,hx⟩ := (he g).mp hg
      exact ⟨x,Subtype.ext (hx.trans (basis_val P.val hp g).symm)⟩
    intro x hx
    obtain ⟨y,hy,hey⟩ := principal_lift R m x hx
    let g := (basis P.val hp).symm x
    have hg : basis P.val hp g = x := (basis P.val hp).apply_symm_apply x
    refine ⟨g,(he g).mpr ⟨y,hker hy,?_⟩,hg⟩
    rw [←basis_val P.val hp, hg, hey]
  rintro ⟨P,hp,hint,m,hm,hker⟩
  let f := basis P hp
  let H := (G.map f.toMonoidHom).comap (includeSL R)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero P hp, H, ⟨m,hm,?_⟩,?_⟩
  · intro x hx
    exact hker _ ((kernel_iff R m x).mp hx)
  intro g
  change g ∈ G ↔ ∃ x ∈ H, (includeSL R x).val = P⁻¹ * g.val * P
  rw [←basis_val P hp]
  constructor
  · intro hg
    have hg' : f g ∈ G.map f.toMonoidHom := ⟨g,hg,rfl⟩
    have hi : f g ∈ (includeSL R).range := by
      rw [range_include]
      exact hint hg'
    obtain ⟨x,hx⟩ := hi
    refine ⟨x,?_,congrArg Subtype.val hx⟩
    exact Subgroup.mem_comap.mpr (hx.symm ▸ hg')
  rintro ⟨x,hx,he⟩
  obtain ⟨g',hg',he'⟩ := Subgroup.mem_comap.mp hx
  have hfg : f g' = f g := he'.trans (Subtype.ext he)
  exact f.injective hfg ▸ hg'

theorem congruence_theorem : CongruenceTheorem := by
  intro G
  constructor
  · rw [real_iff]
    refine (PaperIV.dense_classification G).trans ?_
    exact exists_congr fun S => and_congr_right fun _ =>
      and_congr_right fun _ => (congruent_iff G S).symm
  intro S hne hs h
  have hf := (congruent_iff G S).mp h
  obtain ⟨he,hfg,hc⟩ := (theoremB G).2 S ((arithmetic_iff G S).mpr ⟨hne,hs,hf⟩)
  refine ⟨he,hfg,?_,hc⟩
  rw [range_include]
  exact form_comm_ring hf

#print axioms stabilizer_theorem
#print axioms congruence_theorem

end PaperIV.Statement
