import SignedNL.Frame
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

/-! The integral ring used below exists. This is where class number one
for the fifth cyclotomic field is used. -/
open NumberField IsCyclotomicExtension Polynomial
open scoped NumberField
namespace SignedNL

private lemma basisBlock {O : Type} [CommRing O] (pb : PowerBasis ℤ O)
    (hd : pb.dim = 4) :
    (∀ v : O, ∃ a b c d : ℤ, v = block pb.gen a b c d) ∧
    (∀ {a b c d : ℤ}, block pb.gen a b c d = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  let B := pb.basis.reindex (finCongr hd)
  have hb (i : Fin 4) : B i = pb.gen ^ (i : ℕ) := by
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  have h0 : B 0 = 1 := by simp [hb]
  have h1 : B 1 = pb.gen := by rw [hb]; simp
  have h2 : B 2 = pb.gen ^ 2 := by rw [hb]; rfl
  have h3 : B 3 = pb.gen ^ 3 := by rw [hb]; rfl
  have eq (a b c d : ℤ) : a • B 0 + b • B 1 + c • B 2 + d • B 3 = block pb.gen a b c d := by
    simp [h0, h1, h2, h3, block, zsmul_eq_mul]
  constructor
  · intro v
    refine ⟨B.repr v 0, B.repr v 1, B.repr v 2, B.repr v 3, ?_⟩
    rw [← eq, ← Fin.sum_univ_four (fun i => B.repr v i • B i), B.sum_repr]
  · intro a b c d h
    rw [← eq] at h
    have hh := congrArg (fun v => B.repr v) h
    simp only [map_add, map_smul, Module.Basis.repr_self, map_zero] at hh
    have coord (i : Fin 4) := congrArg (fun f : Fin 4 →₀ ℤ => f i) hh
    refine ⟨?_,?_,?_,?_⟩
    · simpa [Finsupp.single_apply] using coord 0
    · simpa [Finsupp.single_apply] using coord 1
    · simpa [Finsupp.single_apply] using coord 2
    · simpa [Finsupp.single_apply] using coord 3

private theorem realization (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K] : Nonempty (Frame (𝓞 K)) := by
  have hz := zeta_spec 5 ℚ K
  let pb := hz.integralPowerBasis
  have hd : pb.dim = 4 := by
    rw [show pb.dim = Nat.totient 5 from hz.integralPowerBasis_dim,
        Nat.totient_prime Nat.prime_five]
  have hp : minpoly ℤ pb.gen = cyclotomic 5 ℤ := by
    rw [cyclotomic_eq_minpoly hz (by decide)]
    have inj : Function.Injective (algebraMap (𝓞 K) K) := fun _ _ e => Subtype.ext e
    rw [← minpoly.algebraMap_eq inj pb.gen, show pb.gen = hz.toInteger from hz.integralPowerBasis_gen]
    rfl
  have hef {R : Type} [CommRing R] (r : R) : aeval r (minpoly ℤ pb.gen) = F r := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [hp, cyclotomic_prime]
    simp [Finset.sum_range_succ, F]
    ring
  obtain ⟨span,indep⟩ := basisBlock pb hd
  refine ⟨⟨pb.gen, ?_, span, indep, ?_⟩⟩
  · rw [← hef, minpoly.aeval]
  · intro R _ r hr
    have hy := (hef r).trans hr
    exact ⟨(pb.lift r hy).toRingHom, pb.lift_gen r hy⟩

theorem withFrame {p : Prop}
    (proof : ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O]
      [IsPrincipalIdealRing O], Frame O → p) : p := by
  have cycl : ∀ A : Algebra ℚ (CyclotomicField 5 ℚ),
      @IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) _ _ A := by
    intro A
    rw [Subsingleton.elim A (CyclotomicField.algebra 5 ℚ)]
    exact CyclotomicField.isCyclotomicExtension 5 ℚ
  have : IsPrincipalIdealRing (𝓞 (CyclotomicField 5 ℚ)) :=
    @IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ) _ _ (cycl _)
  obtain ⟨P⟩ := @realization (CyclotomicField 5 ℚ) _ _ (cycl _)
  exact proof _ P

#print axioms withFrame
end SignedNL
