import SignedNL.Jets
import SignedNL.Flags

/-! What the local tests can use. Coordinates are those of an integral
unimodular basis. All three displayed precision parameters are real. -/
namespace SignedNL
noncomputable section
variable {E : Type} [Field E] {p : ℕ} {v : Place E p}

structure Chart (J : Jets v) (P : Point E) (f : Basis2) (δ c d : ℝ) : Prop where
  lead : v.Exact (f.lead P) δ
  tail : v.At (f.tail P) (δ+c)
  diff : J.D (f.chart P) d

namespace Chart
variable {J : Jets v} {P : Point E} {f : Basis2} {δ c d c' d' : ℝ}

theorem weaken (h : Chart J P f δ c d) (hc : c' ≤ c) (hd : d' ≤ d) :
    Chart J P f δ c' d' :=
  ⟨h.lead,h.tail.lower (by linarith),J.down h.diff hd⟩

theorem value (h : Chart J P f δ c d) : v.At (f.chart P) c := by
  by_cases hz : f.tail P = 0
  · exact .inl (by simp [Basis2.chart,hz])
  have ht : v.Exact (f.tail P) (v.ord (f.tail P)) := ⟨hz,rfl⟩
  exact (ht.div h.lead).lower (by linarith [ht.ge h.tail])

theorem integral_row [CharZero E] (h : Chart J P f δ c d) (hc : 0 ≤ c) :
    v.At P.a δ ∧ v.At P.b δ := by
  have term (k : ℤ) (x : E) (hx : v.At x δ) : v.At (k*x) δ := by
    simpa only [zero_add] using (v.ints k).mul hx
  have ht := h.tail.lower (b:=δ) (by linarith)
  obtain ⟨h1,h2⟩ := f.recover P
  constructor
  · rw [← h1]
    exact (term f.a _ h.lead.atLeast).add (term f.c _ ht)
  rw [← h2]
  exact (term f.b _ h.lead.atLeast).add (term f.d _ ht)
end Chart

namespace Profile
open MeasureTheory

/-- Integral of the two available isolated-layer lower bounds. -/
def isolated (a : Profile) (c d w : ℝ) : ℝ :=
  match a with
  | .X => ∫ z in (1:ℝ)..4, kernel c d w z
  | .P => (∫ z in (1:ℝ)..9/5, firstLayer c w z) +
    (∫ z in (9/5:ℝ)..21/5, kernel c d w z) +
    (∫ z in (21/5:ℝ)..22/5, firstLayer c w z)

theorem isolated_eq (a : Profile) (c d w : ℝ) : a.isolated c d w = a.test c d w := by
  cases a <;> simp only [isolated,test,first_layer_integral,K]
end Profile

/-- Raw, undivided contributions. The flag charge is capped at zero,
a conservative choice for the unrestricted-weight theorem. The last
two constructors are precisely the improved zero-weight inputs on X. -/
inductive Offer (J : Jets v) (P : Point E) : Profile → ℝ → Prop where
  | layer (a : Profile) (f : Basis2) (δ c d w : ℝ)
      (h : Chart J P f δ c d) (hc : 0 ≤ c) (hd : d ≤ c) (hw : 0 ≤ w) :
      Offer J P a (a.isolated c d w - max f.height 0 * w + a.mass * δ)
  | atTwo (f : Basis2) (δ l : ℝ) (hp : p=2) (h : Chart J P f δ 0 (-l)) (hl : 0 ≤ l) :
      Offer J P .X (Profile.X.mass * (min 0 (1/3-l/2)+δ))
  | atThree (f : Basis2) (δ l : ℝ) (hp : p=3) (h : Chart J P f δ 0 (-l)) (hl : 0 ≤ l) :
      Offer J P .X (Profile.X.mass * (-5*l/18+min 0 ((1-2*l)/9)+δ))

def Rated (J : Jets v) (P : Point E) (a : Profile) (y : ℝ) :=
  ∃ z, Offer J P a z ∧ a.mass*y ≤ z

namespace Rated
variable {J : Jets v} {P : Point E} {a : Profile} {x y : ℝ}
variable {f : Basis2} {δ c d l : ℝ}

theorem lower (h : Rated J P a x) (he : y ≤ x) : Rated J P a y := by
  obtain ⟨z,hz,h⟩ := h
  exact ⟨z,hz,(mul_le_mul_of_nonneg_left he a.mass_pos.le).trans h⟩

theorem active {i : Ray} {j : Bool} (h : Chart J P (i.flag j) δ c d)
    (hc : 0 ≤ c) (hd : d ≤ c) (w : ℝ) (hw : 0 ≤ w) :
    Rated J P a (a.gain j c d w + δ) := by
  refine ⟨_,.layer a _ _ _ _ w h hc hd hw,?_⟩
  rw [Ray.charge,max_eq_left (Ray.charges_pos j).le,Profile.isolated_eq,
    Profile.gain,mul_add,mul_div_cancel₀ _ a.mass_pos.ne']

theorem basic (a : Profile) (h : Chart J P f δ 0 (-l)) (hl : 0 ≤ l) :
    Rated J P a (-a.W*l+δ) := by
  refine ⟨_,.layer a _ _ _ _ 0 h le_rfl (by linarith) le_rfl,?_⟩
  rw [← gain_off a false hl,Profile.gain,Profile.isolated_eq,mul_add,
    mul_div_cancel₀ _ a.mass_pos.ne',mul_zero,mul_zero]

theorem off (a : Profile) (h : Chart J P f δ 0 (-l)) (hl : 0 ≤ l) :
    Rated J P a (a.off p l + δ) := by
  cases a with
  | P => exact basic .P h hl
  | X =>
    unfold Profile.off
    by_cases h2 : p=2
    · simp only [ite_eq_left h2]
      exact ⟨_,.atTwo _ _ _ h2 h hl,le_rfl⟩
    simp only [ite_eq_right h2]
    by_cases h3 : p=3
    · simp only [ite_eq_left h3]
      exact ⟨_,.atThree _ _ _ h3 h hl,le_rfl⟩
    simp only [ite_eq_right h3]
    exact basic .X h hl

theorem zero (a : Profile) (h : Chart J P f δ 0 0) : Rated J P a δ := by
  have e := basic (l:=0) a (by simpa using h : Chart J P f δ 0 (-0)) le_rfl
  simpa using e
end Rated
end
end SignedNL
