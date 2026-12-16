module

public import PaperIIFinite
public import PaperIISeeds
public import PaperIIRadius

@[expose] public section

/-!
# Paper II, finite search theorem

The inputs are s, t, M, y alone. The letter and syllable bounds refer to
the same reduced relation. The parameters include denominator one.
-/
namespace PaperII.Quota
open LU Runs Columns
noncomputable section

def setup (s t M : ℕ) (y : ℝ) : Data :=
  let u := bits (t+1)
  let v := bits s
  let b := seed s t M
  let R₀ := level s t v b
  let z := window b u y
  let g := gain u v (tau₀ t)
  let p : Data := ⟨s,t,M,u,height s t,g,R₀,z,radius R₀ z y,0,0⟩
  { p with I := rounds p.factor p.target, J := rounds p.α p.τ }

structure Inputs (s t M : ℕ) (y : ℝ) : Prop where
  numerator : 0 < s
  denominator : 0 < t
  coprime : s.Coprime t
  range : s < 4*t
  order : 2 ≤ M
  lower : 1/2 ≤ y
  upper : y < 1

variable {s t M : ℕ} {y : ℝ}

theorem tune (h : Inputs s t M y) : (setup s t M y).Tuned := by
  let p := setup s t M y
  let b := seed s t M
  have hs := h.numerator
  have ht := h.denominator
  have hM := h.order
  have hb : ScaleOK s t M b := (seed_least s ht hM).1
  have hlow : s ≤ b^2*tau₀ t^2 := by exact_mod_cast b_lower ht hM hb.2
  have hu : 1 ≤ p.u ∧ t ≤ 2^p.u ∧ 2^p.u ≤ 2*t := bits_bounds ht
  have hg : p.u ≤ 2*p.g ∧ p.g ≤ p.u := gain_bounds hu.1
  have hh := height_bounds ht h.range hu.2.1
  have h₀ : 4 ≤ p.R₀ ∧ 256*s^2 ≤ p.R₀^4*t ∧ 4*b ≤ p.R₀*(1+bits s) :=
    level_bounds hs ht _ b
  have hz : 4 ≤ p.z ∧ (b:ℝ)+4*p.u+6 ≤ p.z*y := window_bounds h.lower h.upper _ _
  have hr : p.R₀ ≤ p.R ∧ p.z ≤ 2*p.R ∧ 1 ≤ (4:ℝ)^p.R*(1-y)^p.z :=
    radius_bounds h.lower h.upper _ _
  have hv : p.V = M*(2*p.R+2)+p.u := rfl
  have hv₁ : p.u ≤ p.V := by omega
  have hv₂ : p.z ≤ p.V := by nlinarith [hr.2.1]
  obtain ⟨m,hm,hm',hm₁,hm₂⟩ := multiplier hs ht
  have he : 2^(2+p.g) ≤ m*p.R₀^2 :=
    tuned_gain hs hu.2.2 hm₂ (tau_pos ht) hlow h₀.2.1 h₀.2.2
  have hp : 0 < p.z := by have := hz.1; omega
  change p.Tuned
  refine ⟨⟨ht,hs,h.range,by change 0 < M; omega,h₀.1,hr.1,⟨m,hm,hm',hm₁,he⟩,hu.1,
      hg.2,hv₁,rfl⟩,?_,hu.2.1,hh.1,hh.2,hg.1,hz.1,hv₂,rfl,rfl⟩
  exact ⟨ht,hs,h.range,h.coprime.symm,hM,hp,p.u,b,y,hu.2.1,h.upper,hz.2,hr.2.2,
    by positivity,hb.2⟩

theorem finite (s t M : ℕ) (y : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hst : s < 4*t) (hM : 2 ≤ M) (hy : 1/2 ≤ y) (hy' : y < 1) :
    let p := setup s t M y
    ∃ x : Word, x ≠ [] ∧ Reduced x ∧ eval (s/(t:ℝ)) x = 1 ∧
      x.length ≤ 2*p.d p.N ∧ σ x ≤ 2*p.f p.N :=
  (tune ⟨hs,ht,hc,hst,hM,hy,hy'⟩).certificate

end
end PaperII.Quota
