import SignedNL.Chart
import SignedNL.FirstOrder
import SignedNL.Fees
import Mathlib.Tactic.Choose
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! A constant-mark interface to the cited spectral and local input.
The repeated application here is to two independent marks over a common
field of definition. The weights in the measure are the normalized local
degrees. The two bounds on the weighted sums are separate. -/
namespace SignedNL
open Real
noncomputable section

abbrev Omega := AlgebraicClosure ℚ

structure Sample (p : ℕ) where
  v : Place Omega p
  F : Type
  fieldF : Field F
  coeff : @FirstOrder Omega _ p v F fieldF
  weight : ℝ
  nonneg : 0 ≤ weight

def Sample.J {p : ℕ} (u : Sample p) : Jets u.v :=
  letI := u.fieldF
  u.coeff.jets

abbrev Places := (p : ℕ) → Finset (Sample p)
abbrev Scores := (p : ℕ) → Sample p → ℝ

def volumeSum (S : Finset ℕ) (q : Places) (g : Scores) :=
  ∑ p ∈ S, (∑ u ∈ q p, u.weight * g p u) * log p

def Normalized (S : Finset ℕ) (q : Places) : Prop :=
  ∀ p ∈ S, (∑ u ∈ q p, u.weight) = 1

def gammaTerm : ℝ := eulerMascheroniConstant + log (2*π)

/-- Each contribution is before division by the mass. The +1 reflection
bound is used, and the scalar contact allowance is on the right. -/
def spectralBound (a : Profile) (A : ℝ) :=
  a.mass*A + (a.same gammaTerm + a.reflect + a.contacts)/2

def ValidMark (S : Finset ℕ) (P : Point Omega) (A : ℝ) : Prop :=
  (∀ σ : Omega →+* ℂ, OffReal (σ P.a) (σ P.b) ∧ archHeight (σ P.a) (σ P.b) ≤ A) ∧
  (∀ p : ℕ, p ∉ S → ∀ (u : Sample p), ∃ f : Basis2, Chart u.J P f 0 0 0)

/-- A single application with finitely supported choices of one flag
and one nonnegative weight per place. -/
def ConstantMark (a : Profile) (S : Finset ℕ) (q : Places) (A : ℝ) (P : Point Omega) : Prop :=
  ∀ g : Scores, (∀ p ∈ S, ∀ u ∈ q p, Offer u.J P a (g p u)) →
    volumeSum S q g ≤ spectralBound a A

/-- The part of Hypothesis 2.1 needed after the local rules are expressed
as Offers. The two probability spaces can be taken identical by working
in one finite Galois field containing the coordinates of both points. -/
def ConstantMarkInput : Prop :=
  ∀ (a : Profile) (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → 2 ∈ S → 3 ∈ S →
    ∀ (P Q : Point Omega) (A : ℝ), ValidMark S P A → ValidMark S Q A →
      ∃ q : Places, Normalized S q ∧ ConstantMark a S q A P ∧ ConstantMark a S q A Q

theorem spectral_identity (a : Profile) (A : ℝ) :
    spectralBound a A = a.mass * (A+a.cost gammaTerm) := by
  have h := a.mass_pos.ne'
  unfold spectralBound Profile.cost
  field_simp

theorem volume_domination {S : Finset ℕ} {q : Places} (hq : Normalized S q)
    (hs : ∀ p ∈ S, Nat.Prime p) (c : ℝ) (score : ℕ → ℝ) (g f : Scores)
    (h : ∀ p ∈ S, ∀ u ∈ q p, c * score p ≤ g p u + f p u) :
    c * (∑ p ∈ S, score p * log p) ≤ volumeSum S q g + volumeSum S q f := by
  rw [Finset.mul_sum,volumeSum,volumeSum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hlog : 0 ≤ log p :=
    Real.log_nonneg (by exact_mod_cast (hs p hp).one_le)
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ hlog
  calc
    _ = (∑ u ∈ q p, u.weight) * (c * score p) := by rw [hq p hp,one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro u hu
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h p hp u hu) u.nonneg

theorem paired_bound (spec : ConstantMarkInput) {a : Profile} {S : Finset ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S) {P Q : Point Omega} {A : ℝ}
    (hP : ValidMark S P A) (hQ : ValidMark S Q A)
    (score : ℕ → ℝ)
    (loc : ∀ p ∈ S, ∀ u : Sample p, ∃ x y : ℝ,
      Rated u.J P a x ∧ Rated u.J Q a y ∧ score p ≤ (x+y)/2) :
    (∑ p ∈ S, score p * log p) ≤ A + a.cost gammaTerm := by
  classical
  obtain ⟨q,hq,ce,cf⟩ := spec a S hs h2 h3 P Q A hP hQ
  have choices : ∀ p, ∀ u : Sample p, ∃ g f : ℝ, p ∈ S →
      Offer u.J P a g ∧ Offer u.J Q a f ∧ 2*a.mass*score p ≤ g+f := by
    intro p u
    by_cases hp : p ∈ S
    · obtain ⟨x,y,⟨g,hg,bg⟩,⟨f,hf,bf⟩,h⟩ := loc p hp u
      refine ⟨g,f,fun _ => ⟨hg,hf,?_⟩⟩
      linarith only [bg,bf,mul_le_mul_of_nonneg_left h a.mass_pos.le]
    exact ⟨0,0,fun e => False.elim (hp e)⟩
  choose g f hf using choices
  have hg' := ce g (fun p hp u _ => (hf p u hp).1)
  have hf' := cf f (fun p hp u _ => (hf p u hp).2.1)
  have h := volume_domination hq hs (2*a.mass) score g f
    (fun p hp u _ => (hf p u hp).2.2)
  rw [spectral_identity] at hg' hf'
  apply le_of_mul_le_mul_left _ (show 0 < 2*a.mass from mul_pos (by norm_num) a.mass_pos)
  linarith only [h,hg',hf']

end
end SignedNL
