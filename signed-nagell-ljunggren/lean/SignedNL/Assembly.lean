import SignedNL.Global
import SignedNL.Realize
import SignedNL.Comparison

/-! From the constant-mark input to the signed equation. It suffices
to compare opposite pairs: the same proof applies to each of the three
pairs in the full six-root fibre. -/
namespace SignedNL
noncomputable section
open Real

theorem off_support {x : ℤ} {n p : ℕ} (hx : 10000 ≤ x.natAbs)
    (hp : Nat.Prime p) (hs : p ∉ support x n) :
    3 < p ∧ x.natAbs.factorization p = 0 := by
  have h2 : p ≠ 2 := by intro e; apply hs; simp [support,e]
  have h3 : p ≠ 3 := by intro e; apply hs; simp [support,e]
  have ht := hp.two_le
  refine ⟨by omega,Nat.factorization_eq_zero_of_not_dvd ?_⟩
  intro h
  have hf := Nat.mem_primeFactors.mpr ⟨hp,h,by omega⟩
  exact hs (by simp [support,hf])

theorem offer_zero {E : Type} [Field E] {p : ℕ} {v : Place E p}
    {J : Jets v} {P : Point E} {f : Basis2} (a : Profile)
    (h : Chart J P f 0 0 0) : Offer J P a 0 := by
  have hz := Offer.layer a f 0 0 0 0 h le_rfl le_rfl le_rfl
  cases a <;> simpa [Profile.isolated_eq,Profile.test,K,kernel] using hz

theorem valid_twist {x : ℤ} {n : ℕ}
    (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) {U w : Omega} (hw : Eisen w)
    (hu : U^6=(x:Omega)^n) : ValidMark (support x n) (mark w U) (archCost x n) := by
  constructor
  · intro σ
    obtain ⟨h1,h2⟩ := mark_bounds hx hn hw hu σ
    exact ⟨h1,h2.le⟩
  intro p hp u
  obtain ⟨hg,he⟩ := off_support hx u.v.prime hp
  have ht : U^6=((x^n:ℤ):Omega) := by simpa using hu
  have h0 : u.v.Exact U 0 := by simpa [he,fiberOrder] using (u.v.sixth_orders hx hn hu).1
  have h3 : p ≠ 3 := by omega
  have h2 : p ≠ 2 := by omega
  have du : u.J.D U 0 := by simpa [h2,h3] using u.J.sixth_unit h0 ht
  obtain ⟨f,hf⟩ := u.J.any_chart hw h3 h0.atLeast du le_rfl
  exact ⟨f,hf⟩

theorem bound_for_pair (spec : ConstantMarkInput) (a : Profile) {x : ℤ} {n : ℕ}
    (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) {U w : Omega} (hw : Eisen w)
    (hu : U^6=(x:Omega)^n) (score : ℕ → ℝ)
    (test : ∀ p ∈ support x n, Test a n p (x.natAbs.factorization p)
      ((B x n).factorization p) (score p)) :
    (∑ p ∈ support x n, score p * log p) ≤ archCost x n + a.cost gammaTerm := by
  have hn' : (-U)^6=(x:Omega)^n := by simpa using hu
  apply paired_bound spec (S:=support x n) (fun _ hp => support_prime hp)
    (by simp [support]) (by simp [support])
    (valid_twist hx hn hw hu) (valid_twist hx hn hw hn') score
  intro p hp u
  obtain ⟨h1,h2⟩ := u.v.sixth_orders hx hn hu
  have ht : U^6=((x^n:ℤ):Omega) := by simpa using hu
  exact u.J.realize hw h1 ht h2 hn (test p hp)

theorem has_zeta : ∃ w : Omega, Eisen w := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3:Omega) (n:=2) (by decide)
  refine ⟨(r-1)/2,?_⟩
  unfold Eisen
  linear_combination hr/4

theorem comparison_of_input (spec : ConstantMarkInput) : SixRootComparison := by
  intro a x n hx hn _ score ht
  obtain ⟨w,hw⟩ := has_zeta
  obtain ⟨U,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((x:Omega)^n) (n:=6) (by decide)
  exact bound_for_pair spec a hx hn hw hu score ht

theorem height_of_input (spec : ConstantMarkInput) : HeightBounds :=
  height_of_comparison (comparison_of_input spec)

theorem classification_of_input (bl : BennettLevin) (spec : ConstantMarkInput) : Classification :=
  classification_of_comparison bl (comparison_of_input spec)

#print axioms comparison_of_input
#print axioms height_of_input
#print axioms classification_of_input
end
end SignedNL
