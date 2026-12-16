import SignedNL.Scalar
import SignedNL.Separation

/-! The spectral assumption is stated only for constant nonrational
marks in the two profiles used here. The field of definition and the
normalization of local degrees may be chosen simultaneously for a
finite set. The inequality itself has one mark at a time.

References: unrestricted weights, isolated layers and separation in
[H], and the first-order and zero-weight rules in [B]. See the proof
map for the precise specialization. -/
namespace SignedNL
open Real
open scoped ComplexConjugate
noncomputable section

def Nonrational (P : Point Omega) : Prop :=
  ∀ σ : Omega →+* ℂ, ∀ r s : ℤ, r*σ P.a + s*σ P.b = 0 → r=0 ∧ s=0

theorem OffReal.independent {a b : ℂ} (h : OffReal a b) (r s : ℤ)
    (e : r*a + s*b = 0) : r = 0 ∧ s = 0 := by
  have e' := congrArg (starRingEnd ℂ) e
  simp only [map_add,map_mul,map_intCast,map_zero] at e'
  have hne := sub_ne_zero.mpr h
  have er : (r:ℂ) * (a*conj b - conj a*b) = 0 := by
    linear_combination conj b * e - b * e'
  have es : (s:ℂ) * (a*conj b - conj a*b) = 0 := by
    linear_combination a * e' - conj a * e
  exact ⟨Int.cast_eq_zero.mp ((mul_eq_zero.mp er).resolve_right hne),
    Int.cast_eq_zero.mp ((mul_eq_zero.mp es).resolve_right hne)⟩

def Scale {p : ℕ} (v : Place Omega p) (P : Point Omega) (δ : ℝ) : Prop :=
  v.At P.a δ ∧ v.At P.b δ ∧ ∀ t : ℝ, v.At P.a t → v.At P.b t → t ≤ δ

theorem Chart.scale {p : ℕ} {v : Place Omega p} {J : Jets v} {P : Point Omega}
    {f : Basis2} {δ c d : ℝ} (h : Chart J P f δ c d) (hc : 0 ≤ c) : Scale v P δ := by
  obtain ⟨h1,h2⟩ := h.integral_row hc
  refine ⟨h1,h2,?_⟩
  intro t ha hb
  have h3 := ((v.ints f.d).mul ha).sub ((v.ints f.c).mul hb)
  rw [zero_add] at h3
  exact h.lead.ge h3

def Admissible {p : ℕ} (P : Point Omega) (u : Sample p) (r : Reading) : Prop :=
  Scale u.v P r.δ ∧ u.v.Exact (r.flag.lead P) r.δ ∧ u.v.At (r.flag.chart P) r.c ∧
    u.J.D (r.flag.chart P) r.d ∧ 0 ≤ r.c ∧ r.d ≤ r.c ∧ 0 ≤ r.w

theorem Reading.admissible {p : ℕ} {P : Point Omega} {u : Sample p} {r : Reading}
    (h : r.legal P u) : Admissible P u r :=
  ⟨h.1.scale h.2.1,h.1.lead,h.1.value,h.1.diff,h.2⟩

abbrev Readings := (p : ℕ) → Sample p → Reading

def Unrestricted (a : Profile) (S : Finset ℕ) (q : Places) (P : Point Omega) : Prop :=
  ∀ A : ℝ, Nonrational P → (∀ σ : Omega →+* ℂ, archHeight (σ P.a) (σ P.b) ≤ A) →
    (∀ p : ℕ, p ∉ S → ∀ u : Sample p, ∃ f : Basis2, Admissible P u ⟨f,0,0,0,0⟩) →
    ∀ r : Readings, (∀ p ∈ S, ∀ u ∈ q p, Admissible P u (r p u)) →
      ∃ D : Scores, (∀ p ∈ S, ∀ u ∈ q p, PivotLaw a p (r p u) (D p u)) ∧
        volumeSum S q (fun p u => D p u - a.scalarAt p/2 - (r p u).charge a) ≤
          a.bandMass * (A - volumeSum S q (fun p u => (r p u).δ)) +
            (a.sameForm gammaTerm + a.reflectionForm)/2

/-- Restricted-use form of the external input in Hypothesis 2.1.
The local coefficient rules are in Sample.coeff. The readings and
their lower bounds are independent of the signed equation. -/
def Hypothesis21 : Prop :=
  ∀ (a : Profile) (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → 2 ∈ S → 3 ∈ S →
    ∀ M : Finset (Point Omega), ∃ q : Places, Normalized S q ∧
      ∀ P ∈ M, Unrestricted a S q P

theorem aggregate {S : Finset ℕ} {q : Places}
    (hs : ∀ p ∈ S, Nat.Prime p) {a : Profile}
    (g D : Scores) (r : Readings)
    (h : ∀ p ∈ S, ∀ u ∈ q p,
        g p u ≤ D p u - (r p u).charge a + a.mass*(r p u).δ) :
    volumeSum S q g ≤
      volumeSum S q (fun p u => D p u - a.scalarAt p/2 - (r p u).charge a) +
      volumeSum S q (fun p _ => a.scalarAt p) / 2 +
      a.mass * volumeSum S q (fun p u => (r p u).δ) := by
  unfold volumeSum
  rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  simp only [Finset.sum_mul,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast (hs p hp).one_le)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h p hp u hu) u.nonneg) hl
  linarith only [hh]

theorem Unrestricted.constant {a : Profile} {S : Finset ℕ} {q : Places}
    {P : Point Omega} {A : ℝ} (h : Unrestricted a S q P)
    (hs : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S)
    (hq : Normalized S q) (hP : ValidMark S P A) :
    ConstantMark a S q A P := by
  classical
  intro g hg
  have choice : ∀ p, ∀ u : Sample p, ∃ r : Reading, p ∈ S → u ∈ q p →
      r.legal P u ∧ ∀ D : ℝ, PivotLaw a p r D →
        g p u ≤ D - r.charge a + a.mass*r.δ := by
    intro p u
    by_cases he : p ∈ S ∧ u ∈ q p
    · obtain ⟨r,hr⟩ := Offer.reading (u:=u) (hg p he.1 u he.2)
      exact ⟨r,fun _ _ => hr⟩
    exact ⟨⟨.std,0,0,0,0⟩,fun hp hu => False.elim (he ⟨hp,hu⟩)⟩
  choose r hr using choice
  have hn : Nonrational P := fun σ => (hP.1 σ).1.independent
  have hout : ∀ p : ℕ, p ∉ S → ∀ u : Sample p, ∃ f : Basis2,
      Admissible P u ⟨f,0,0,0,0⟩ := by
    intro p hp u
    obtain ⟨f,hf⟩ := hP.2 p hp u
    exact ⟨f,Reading.admissible ⟨hf,le_rfl,le_rfl,le_rfl⟩⟩
  obtain ⟨D,hD,ineq⟩ := h A hn (fun σ => (hP.1 σ).2) hout r
    (fun p hp u hu => Reading.admissible (hr p u hp hu).1)
  have ha := aggregate (a:=a) hs g D r
    (fun p hp u hu => (hr p u hp hu).2 _ (hD p hp u hu))
  rw [Profile.bandMass,a.mass_cells.1,a.same_eq,a.reflection_eq] at ineq
  rw [a.scalar_total hs h2 h3 hq] at ha
  unfold spectralBound
  linarith only [ha,ineq]

theorem constant_of_hypothesis (h : Hypothesis21) : ConstantMarkInput := by
  classical
  intro a S hs h2 h3 P Q A hp hq
  obtain ⟨q,hn,all⟩ := h a S hs h2 h3 {P,Q}
  exact ⟨q,hn,(all P (by simp)).constant hs h2 h3 hn hp,
    (all Q (by simp)).constant hs h2 h3 hn hq⟩

end
end SignedNL
