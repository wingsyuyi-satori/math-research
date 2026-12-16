import SignedNL.Global

/-! Isolated-layer inequalities, separation of slots, and the improved
zero-weight alternatives for X. Pivot values are in units of log p. -/
namespace SignedNL
open Real MeasureTheory Set intervalIntegral
noncomputable section

structure Reading where
  flag : Basis2
  δ : ℝ
  c : ℝ
  d : ℝ
  w : ℝ

def Reading.legal {p : ℕ} (r : Reading) (P : Point Omega) (u : Sample p) : Prop :=
  Chart u.J P r.flag r.δ r.c r.d ∧ 0 ≤ r.c ∧ r.d ≤ r.c ∧ 0 ≤ r.w

structure Band where
  l : ℝ
  h : ℝ
  second : Bool

def Profile.bands : Profile → List Band
  | .X => [⟨1,4,true⟩]
  | .P => [⟨1,9/5,false⟩,⟨9/5,21/5,true⟩,⟨21/5,22/5,false⟩]

namespace Band

def pivotBound (b : Band) (r : Reading) (z : ℝ) :=
  if b.second then min (r.w*z) (min r.d (2*r.c-r.w*z))
  else min (r.w*z/2) (r.c-r.w*z/2)

def isolatedValue (b : Band) (r : Reading) : ℝ :=
  ∫ z in b.l..b.h, b.pivotBound r z / z^2

/-- Lower bounds can be assigned at both endpoints, which do not affect
any of the integrals. -/
def Isolated (b : Band) (r : Reading) (y : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, IntervalIntegrable (fun z => m z / z^2) volume b.l b.h ∧
    (∀ z ∈ Icc b.l b.h, b.pivotBound r z ≤ m z) ∧
      y = ∫ z in b.l..b.h, m z / z^2

theorem lower {b : Band} {r : Reading} {y : ℝ} (hl : 0 < b.l) (hh : b.l ≤ b.h)
    (h : b.Isolated r y) : b.isolatedValue r ≤ y := by
  obtain ⟨m,hm,he,rfl⟩ := h
  refine intervalIntegral.integral_mono_on hh ?_ hm fun z hz =>
    div_le_div_of_nonneg_right (he z hz) (sq_nonneg _)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hh]
  have hc : Continuous (b.pivotBound r) := by
    change Continuous (fun z => b.pivotBound r z)
    by_cases h2 : b.second = true
    · simp only [pivotBound,ite_eq_left h2]; fun_prop
    simp only [pivotBound,ite_eq_right h2]; fun_prop
  exact hc.continuousOn.div (by fun_prop : ContinuousOn (fun z : ℝ => z^2) (Icc b.l b.h))
    (fun z hz => pow_ne_zero 2 (hl.trans_le hz.1).ne')
end Band

def Separated (a : Profile) (r : Reading) (D : ℝ) : Prop :=
  ∃ slots : Band → ℝ, (∀ b ∈ a.bands, b.Isolated r (slots b)) ∧
    (a.bands.map slots).sum ≤ D

theorem Separated.bound {a : Profile} {r : Reading} {D : ℝ} (h : Separated a r D) :
    a.isolated r.c r.d r.w ≤ D := by
  obtain ⟨slots,hs,le⟩ := h
  have hh (b : Band) (hb : b ∈ a.bands) : b.isolatedValue r ≤ slots b := by
    have hl : ∀ i ∈ a.bands, 0 < i.l ∧ i.l ≤ i.h := by
      cases a <;> norm_num [Profile.bands]
    exact Band.lower (hl b hb).1 (hl b hb).2 (hs b hb)
  apply le_trans _ le
  cases a with
  | X =>
    have h1 := hh ⟨1,4,true⟩ (by simp [Profile.bands])
    simpa [Profile.isolated,Profile.bands,Band.isolatedValue,Band.pivotBound,kernel] using h1
  | P =>
    have h1 := hh ⟨1,9/5,false⟩ (by simp [Profile.bands])
    have h2 := hh ⟨9/5,21/5,true⟩ (by simp [Profile.bands])
    have h3 := hh ⟨21/5,22/5,false⟩ (by simp [Profile.bands])
    simpa [Profile.isolated,Profile.bands,Band.isolatedValue,Band.pivotBound,firstLayer,
      kernel,add_assoc] using add_le_add h1 (add_le_add h2 h3)

/-- The last two inequalities are the zero-weight bounds in the
hypothesis, before dividing pivot sums by R. -/
structure PivotLaw (a : Profile) (p : ℕ) (r : Reading) (D : ℝ) : Prop where
  separated : Separated a r D
  two : a = .X → p = 2 → r.w = 0 → r.c = 0 → ∀ l : ℝ, 0 ≤ l → r.d = -l →
    a.mass * min 0 (1/3-l/2) ≤ D
  three : a = .X → p = 3 → r.w = 0 → r.c = 0 → ∀ l : ℝ, 0 ≤ l → r.d = -l →
    a.mass * (-5*l/18+min 0 ((1-2*l)/9)) ≤ D

def Profile.bandMass (a : Profile) :=
  (a.cells.map (fun i => i.b*(i.h-i.l))).sum

def Profile.logMass (a : Profile) :=
  (a.cells.map (fun i => i.b*log (i.h/i.l))).sum

theorem Profile.logMass_nonneg (a : Profile) : 0 ≤ a.logMass := by
  have h (x : ℝ) (hx : 1 ≤ x) := log_nonneg hx
  apply List.sum_nonneg
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  have hw : 0 < i.l ∧ i.l < i.h ∧ 0 ≤ i.b := by
    have hh : ∀ j ∈ a.cells, 0 < j.l ∧ j.l < j.h ∧ 0 ≤ j.b := by
      cases a <;> norm_num [cells]
    exact hh i hi
  exact mul_nonneg hw.2.2 (h _ ((one_le_div hw.1).mpr hw.2.1.le))

def Reading.charge (r : Reading) (a : Profile) :=
  max r.flag.height (-a.logMass/2) * r.w

theorem Offer.reading {p : ℕ} {u : Sample p} {P : Point Omega} {a : Profile} {y : ℝ}
    (h : Offer u.J P a y) :
    ∃ r : Reading, r.legal P u ∧ ∀ D : ℝ, PivotLaw a p r D →
      y ≤ D - r.charge a + a.mass*r.δ := by
  cases h with
  | layer a f δ c d w hc hn hd hw =>
    refine ⟨⟨f,δ,c,d,w⟩,⟨hc,hn,hd,hw⟩,?_⟩
    intro D hD
    have h' := hD.separated.bound
    have hm : max f.height (-a.logMass/2) ≤ max f.height 0 :=
      max_le_max le_rfl (by linarith [a.logMass_nonneg])
    exact add_le_add (sub_le_sub h' (mul_le_mul_of_nonneg_right hm hw)) le_rfl
  | atTwo f δ l hp h hl =>
    refine ⟨⟨f,δ,0,-l,0⟩,⟨h,le_rfl,by linarith,le_rfl⟩,?_⟩
    intro D hD
    have g := hD.two rfl hp rfl rfl l hl rfl
    simp only [Reading.charge,mul_zero,sub_zero,mul_add]
    exact add_le_add g le_rfl
  | atThree f δ l hp h hl =>
    refine ⟨⟨f,δ,0,-l,0⟩,⟨h,le_rfl,by linarith,le_rfl⟩,?_⟩
    intro D hD
    have g := hD.three rfl hp rfl rfl l hl rfl
    simp only [Reading.charge,mul_zero,sub_zero]
    rw [mul_add]
    exact add_le_add g le_rfl

end
end SignedNL
