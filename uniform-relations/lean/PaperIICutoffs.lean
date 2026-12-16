module

public import PaperIIIntegralBranch
public import PaperIIStart

@[expose] public section

namespace PaperII.Quota
open LU Budgets

/-- Data for the explicit bounds. Admissibility is checked separately,
so upper bounds for the rounded parameters can also be used. -/
structure Data where
  s : ℕ
  t : ℕ
  M : ℕ
  u : ℕ
  h : ℕ
  g : ℕ
  R₀ : ℕ
  z : ℕ
  R : ℕ
  I : ℕ
  J : ℕ

namespace Data
noncomputable section

variable (p : Data)
def E := 8*(2*p.R₀+p.u)
def C := p.M*(2*p.R+2)
def V := p.C+p.u
def B := (p.t+1)*2^p.R
def r := 2^23*p.V^2
def n₀ := 4*p.h*p.r
def η := p.M+1
def N := p.I+p.J
def χ (i : ℕ) := 3^(min i p.I)*2^(i-p.I)
def budget (i : ℕ) := p.χ i * (p.n₀+2*p.η)
def d (i : ℕ) := p.χ i * (p.n₀+4*i*p.u*(p.n₀+2*p.η)*p.B)
def f (i : ℕ) := p.χ i * (p.n₀+8*i*p.u*(p.n₀+2*p.η))
def β := 2/(p.z:ℝ)
def α := (1-p.β)⁻¹
def factor := 1+p.g*(1/(p.E:ℝ))
def τ := (2*p.u+1)/(p.g:ℝ)+1/(p.u:ℝ)
def q := p.s/(p.t:ℝ)
def state (i : ℕ) := State p.s p.t p.M (p.d i) (p.f i) (p.budget i)
def found (i : ℕ) := Cert p.q (p.d i) (p.f i)
def loss (i : ℕ) : ℝ := 4*p.V+50+5*L (p.d i)

structure Basic : Prop where
  first : FirstInput p.s p.t p.M p.R₀ p.R p.g p.u p.V p.E
  second : Suffix.Parameters p.s p.t p.M p.R p.z
  bits : p.t ≤ 2^p.u
  weight : p.β ≤ 1/2
  angle : 80 ≤ p.h*Real.sqrt (4-p.q)
  gain : p.u ≤ 2*p.g
  early : 128*(p.u:ℝ)^2*(p.h+1) ≤ p.factor^p.I
  late : p.τ ≤ p.α^p.J

@[simp] theorem zero : p.χ 0 = 1 ∧ p.d 0 = p.n₀ ∧ p.f 0 = p.n₀ ∧
    p.budget 0 = p.n₀+2*p.η := by simp [d,f,budget,χ]

theorem chi_pos (i : ℕ) : 0 < p.χ i := by unfold χ; positivity

theorem chi_first {i : ℕ} (hi : i < p.I) : p.χ (i+1) = 3*p.χ i := by
  rw [χ,χ,min_eq_left hi,min_eq_left hi.le,Nat.sub_eq_zero_of_le hi,
    Nat.sub_eq_zero_of_le hi.le,pow_succ',mul_assoc]

theorem chi_second {i : ℕ} (hi : p.I ≤ i) : p.χ (i+1) = 2*p.χ i := by
  rw [χ,χ,min_eq_right (show p.I ≤ i+1 by omega),min_eq_right hi,
    show i+1-p.I = (i-p.I)+1 by omega,pow_succ]
  ring

theorem chi_step (i : ℕ) : 2*p.χ i ≤ p.χ (i+1) := by
  rcases lt_or_ge i p.I with h|h
  · rw [p.chi_first h]; omega
  rw [p.chi_second h]

theorem room (hn : 0 < p.n₀) (i : ℕ) :
    Room (p.d i) (p.f i) (p.d (i+1)) (p.f (i+1)) p.u (p.budget i) p.B := by
  have h := p.chi_step i
  have hp := p.chi_pos i
  constructor
  · unfold d; positivity
  · unfold d budget
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    exact le_of_eq (by ring)
  unfold f budget
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  exact le_of_eq (by ring)

theorem Found.mono {i j : ℕ} (hn : 0 < p.n₀) (h : p.found i) (hij : i ≤ j) :
    p.found j := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    obtain ⟨x,hx,hs,he⟩ := ih
    have hr := (p.room hn j).mono
    exact ⟨_,hx,hs.mono (Nat.mul_le_mul_left _ hr.1) (Nat.mul_le_mul_left _ hr.2),he⟩

variable {p}

theorem Basic.pos (h : p.Basic) :
    1 ≤ p.u ∧ 0 < p.g ∧ 0 < p.h ∧ 9 ≤ p.V ∧ 4 ≤ p.r ∧ 0 < p.n₀ := by
  have hu := h.first.bits
  have hg := h.gain
  have hh : 0 < p.h := by
    by_contra! h'
    have := h.angle
    norm_num [Nat.eq_zero_of_le_zero h'] at this
  have hm := h.second.2.2.2.2.1
  have hR := h.first.level
  have hR' := h.first.scale
  have hv : 9 ≤ p.V := by unfold V C; nlinarith
  have hr : 4 ≤ p.r := by unfold r; nlinarith
  exact ⟨hu,by omega,hh,hv,hr,by unfold n₀; positivity⟩

theorem Basic.no (h : p.Basic) (hn : ¬ p.found p.N) {i : ℕ} (hi : i ≤ p.N) :
    ¬ p.found i := fun c => hn (Found.mono p h.pos.2.2.2.2.2 c hi)

theorem Basic.init (h : p.Basic) :
    ∃ y, 7*(p.r:ℝ)/16 ≤ y ∧ p.state 0 (4*p.h*(p.r:ℝ)) y := by
  have hv : 1 ≤ p.V := by have := h.pos.2.2.2.1;omega
  obtain ⟨A,hA,hm⟩ := Start.starting h.first.spos h.first.tpos h.first.mpos h.bits
    ((div_lt_iff₀ (by have := h.first.tpos; positivity : (0:ℝ) < p.t)).mpr
      (by exact_mod_cast h.first.range)) h.angle hv h.first.limit (show p.r = _ from rfl)
  unfold state
  rw [p.zero.2.1,p.zero.2.2.1,p.zero.2.2.2]
  have he : 0 < L A.card := lt_of_lt_of_le (by have := h.pos.2.2.2.2.1; positivity) hA
  have hp : A.Nonempty := by
    by_contra hne
    simp [Finset.not_nonempty_iff_eq_empty.mp hne,L] at he
  refine ⟨_,hA,p.n₀,le_rfl,A,⟨hp,?_⟩,by simp [n₀],rfl⟩
  intro x hx
  obtain ⟨hr,hb,hl,hf,hc⟩ := hm x hx
  exact ⟨⟨hr,hl,hf⟩,hc,hb⟩

end
end Data
end PaperII.Quota
