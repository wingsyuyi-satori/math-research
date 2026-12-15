module

public import FlatGate

@[expose] public section

-- Source module FlatMinimum
section

/-!
# A shortest suffix meeting a mass requirement
-/

noncomputable section
namespace Route.Flat

open Finset

variable {W : Walk} {T : ℕ} {M Q r : ℝ}

theorem minimum_suffix (W : Walk) (hd : W.d ≤ W.A.card^T)
    (hm : 1 ≤ M) (ht : M ≤ (W.A.card:ℝ)^(2*W.length)) :
    ∃ j ≤ W.length, M ≤ (W.A.card:ℝ)^(2*j) ∧
      (W.d:ℝ)^(8*j) ≤ (W.d:ℝ)^8*M^(4*T) := by
  have h : ∃ j : ℕ, M ≤ (W.A.card:ℝ)^(2*j) := ⟨_,ht⟩
  refine ⟨Nat.find h,Nat.find_min' h ht,Nat.find_spec h,?_⟩
  have hd' : (W.d:ℝ) ≤ (W.A.card:ℝ)^T := by exact_mod_cast hd
  cases hj : Nat.find h with
  | zero =>
    rw [mul_zero,pow_zero]
    have hd1 : 1 ≤ (W.d:ℝ) := by exact_mod_cast W.denom
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ hm)
  | succ j =>
    have hp : (W.A.card:ℝ)^(2*j) ≤ M :=
      (lt_of_not_ge (Nat.find_min h (show j < Nat.find h by omega))).le
    rw [Nat.mul_succ,pow_add,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (pow_le_pow_left₀ (by positivity) hd' _).trans ?_
    rw [←pow_mul,show T*(8*j) = (2*j)*(4*T) by ring,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hp _

theorem enough_of_budget (W : Walk) (hd : W.d ≤ W.A.card^T)
    (hQ : 0 < Q) (hq : W.q = Q⁻¹) (hr : 0 ≤ r) (hm : 1 ≤ M*Q)
    (ht : M*Q ≤ (W.A.card:ℝ)^(2*W.length))
    (hb : (W.d:ℝ)^8*(M*Q)^(4*T)*(2*(2*W.V)^(2*W.length+1))*r ≤ 1) :
    W.Enough r M := by
  obtain ⟨j,hj,hm',hd'⟩ := minimum_suffix W hd hm ht
  refine ⟨j,hj,?_,?_⟩
  · have hv : 0 ≤ W.V := le_trans zero_le_one W.vpos
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd' (by positivity)) hr).trans hb
  rw [hq,←div_eq_mul_inv]
  exact (le_div_iff₀ hQ).mpr hm'

theorem frame_index (W : Walk) (hd : W.d ≤ W.A.card^T)
    (hQ : 1 ≤ Q) (hq : W.q = Q⁻¹)
    (ht : 2*Q ≤ (W.A.card:ℝ)^(2*W.length)) :
    ∃ i ≤ W.length, 1 < (W.A.card:ℝ)^(2*i)*W.q ∧
      (W.d:ℝ)^(16*i) ≤ ((W.d:ℝ)^8*(2*Q)^(4*T))^2 := by
  obtain ⟨i,hi,hm,hd'⟩ := minimum_suffix W hd (by linarith : 1 ≤ 2*Q) ht
  refine ⟨i,hi,?_,?_⟩
  · rw [hq,←div_eq_mul_inv,lt_div_iff₀ (by linarith : 0 < Q)]
    linarith
  rw [show 16*i = (8*i)*2 by ring,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hd' _

variable {m : ℕ} {a e : ℝ}

/-- The scalar parameter is a fixed integer chosen before the sequence. -/
structure Precision (T m : ℕ) (a : ℝ) : Prop where
  tpos : 1 ≤ T
  pos : 0 < a
  small : a < 1/100
  large : 100*T ≤ m
  fine : 1 ≤ a*m

theorem precision (hT : 1 ≤ T) (ha : 0 < a) (hs : a < 1/100) :
    ∃ m : ℕ, Precision T m a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (a⁻¹)
  refine ⟨n+100*T,hT,ha,hs,Nat.le_add_left _ _,?_⟩
  have hh : a⁻¹ ≤ ((n+100*T:ℕ):ℝ) :=
    hn.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  rw [mul_comm a]
  exact (inv_le_iff_one_le_mul₀ ha).mp hh

def beta (m : ℕ) (a e : ℝ) := ((1/3-5*a)*e) / ((supply m:ℝ)*(levels m:ℝ))

theorem Precision.index (P : Precision T m a) : 2 ≤ m := by
  have h := P.large
  have g := P.tpos
  omega

theorem Precision.supp (P : Precision T m a) : 0 < (supply m:ℝ) := by
  have hm : 0 < m := by have := P.index; omega
  unfold supply levels stride
  positivity

theorem Precision.levels (P : Precision T m a) : 0 < (Route.Flat.levels m:ℝ) := by
  have hm : 0 < m := by have := P.index; omega
  unfold Route.Flat.levels stride
  positivity

theorem Precision.stride (P : Precision T m a) : 0 < (Route.Flat.stride m:ℝ) := by
  have hm : 0 < m := by have := P.index; omega
  unfold Route.Flat.stride
  positivity

theorem Precision.beta_pos (P : Precision T m a) (he : 0 < e) :
    0 < beta m a e := by
  have ha : 0 < 1/3-5*a := by linarith [P.small]
  exact div_pos (mul_pos ha he) (mul_pos P.supp P.levels)

theorem Precision.beta_id (P : Precision T m a) (e : ℝ) :
    beta m a e * supply m * Route.Flat.levels m = (1/3-5*a)*e := by
  have hs := P.supp
  have ht := P.levels
  unfold beta
  field_simp

theorem Precision.step (P : Precision T m a) :
    a*(Route.Flat.levels m:ℝ) ≥ Route.Flat.stride m := by
  have hh := mul_le_mul_of_nonneg_right P.fine P.stride.le
  rw [Route.Flat.levels,Nat.cast_mul]
  linarith

theorem Precision.growth (P : Precision T m a) (he : 0 < e) :
    (1-16*a)*e ≤ beta m a e * supply m * (Route.Flat.levels m-Route.Flat.stride m:ℕ) * 3 := by
  have hm : Route.Flat.stride m ≤ Route.Flat.levels m :=
    Nat.le_mul_of_pos_left _ (by have := P.index; omega)
  rw [Nat.cast_sub hm]
  have ht := P.beta_id e
  have hh := mul_le_mul_of_nonneg_left P.step
    (mul_pos (P.beta_pos he) P.supp).le
  have hp : beta m a e*supply m*(Route.Flat.stride m:ℝ) ≤ a*((1/3-5*a)*e) := by
    rw [←ht]
    linarith
  nlinarith [mul_nonneg (sq_nonneg a) he.le]

theorem Precision.grid (P : Precision T m a) (he : 0 < e) (he' : e ≤ 6)
    {l : ℕ} (hl : 0 < l) (hl' : l ≤ supply m) :
    beta m a e * l * Route.Flat.stride m * 9 < 4 ∧
      beta m a e * l * Route.Flat.stride m * 9 * (4*T:ℝ) <
        beta m a e * l * Route.Flat.levels m / 2 := by
  have hc : 100*(T:ℝ) ≤ m := by exact_mod_cast P.large
  have hT : 1 ≤ (T:ℝ) := by exact_mod_cast P.tpos
  have h₁ : 72*(T:ℝ)*(Route.Flat.stride m:ℝ) < Route.Flat.levels m := by
    rw [Route.Flat.levels,Nat.cast_mul]
    exact mul_lt_mul_of_pos_right (by linarith) P.stride
  have h₂ := mul_lt_mul_of_pos_left h₁ (mul_pos (P.beta_pos he) (Nat.cast_pos.mpr hl))
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hl') (P.beta_pos he).le) P.levels.le
  have h₄ := h₃.trans_eq (P.beta_id e)
  have hp := mul_pos (mul_pos (P.beta_pos he) (Nat.cast_pos.mpr hl)) P.stride
  constructor
  · linarith [mul_le_mul_of_nonneg_left hT hp.le,mul_pos P.pos he]
  linarith

theorem Precision.coarse (P : Precision T m a) (he : 0 < e) (he' : e ≤ 6) :
    ∃ δ : ℝ, 0 < δ ∧ δ*4 < 4 ∧ δ*4*(4*T:ℝ) < a*e/2 := by
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast P.tpos
  have ht' : 0 < (T:ℝ) := by linarith
  have ha := P.pos
  refine ⟨a*e/(1000*T),by positivity,?_,?_⟩
  · field_simp
    nlinarith [P.small]
  field_simp
  norm_num

end Route.Flat
end
end

-- Source module FlatRegular
section

/-!
# Subexponential constants used by extraction and the layer mechanism
-/

noncomputable section
namespace Route.Flat

open Finset

open Filter

section

variable {S : Scale} {f g : ℕ → ℝ} {W : ℕ → Walk} {a : ℝ}

theorem Upper.cell (hf : Upper S f a) (ha : 0 ≤ a) :
    Upper S (fun i => (cellBound (f i):ℝ)) (a*4) := by
  have h₁ := (S.tiny (by norm_num : (0:ℝ) ≤ 1)).weaken ha
  have h₂ := S.tiny (by norm_num : (0:ℝ) ≤ 2)
  have hc : Upper S (fun i => (⌈f i⌉₊:ℝ)) a := by
    apply (hf.add h₁).mono
    filter_upwards [hf.nn] with i hi
    exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hi).le⟩
  have hp := ((h₂.weight hc).add h₁).pow 4
  simpa only [cellBound,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one] using hp

theorem Upper.cell0 (hf : Tiny S f) : Tiny S (fun i => (cellBound (f i):ℝ)) := by
  simpa only [zero_mul] using hf.cell le_rfl

theorem Upper.scale (hf : Upper S f a) {c : ℝ} (hc : 0 ≤ c) :
    Upper S (fun i => c*f i) a :=
  (S.tiny hc).weight hf

theorem Upper.scale' (hf : Upper S f a) {c : ℝ} (hc : 0 ≤ c) :
    Upper S (fun i => f i*c) a :=
  hf.weight' (S.tiny hc)

theorem Upper.rep (hf : Tiny S f) : Tiny S (fun i => repRadius (f i)) :=
  ((hf.fixed_pow 2).scale (by norm_num)).add (hf.scale (by norm_num))

theorem Upper.repLoss (hf : Tiny S f) : Tiny S (fun i => (Route.Flat.repLoss (f i):ℝ)) :=
  ((hf.scale (by norm_num : (0:ℝ) ≤ 4)).weight hf.rep).cell0

theorem Upper.walkLoss (hf : Tiny S f) : Tiny S (fun i => (Route.Flat.walkLoss (f i):ℝ)) := by
  simp only [Route.Flat.walkLoss,Nat.cast_add]
  exact (hf.scale (by norm_num)).cell0.add
    ((((hf.fixed_pow 2).scale (by norm_num)).fixed_pow 3).scale (by norm_num)).cell0

theorem Upper.charge (hf : Tiny S f) (hg : Tiny S g) :
    Tiny S (fun i => Route.Flat.charge (f i) (g i)) := by
  unfold Route.Flat.charge
  exact (((((S.tiny (by norm_num)).add hg).add (hf.scale (by norm_num)).cell0).add
    (hf.scale (by norm_num)).cell0).add hf.walkLoss).add hf.repLoss

theorem Upper.spread (hf : Tiny S f) (hg : Tiny S g) :
    Tiny S (fun i => Route.Flat.spread (f i) (g i)) := by
  unfold Route.Flat.spread
  exact (((hf.scale (by norm_num)).weight hg).weight hg.rep).add
    ((((hf.scale (by norm_num)).weight hg).add ((hg.fixed_pow 2).scale (by norm_num))).scale
      (by norm_num))

theorem Upper.stepLoss (hf : Tiny S f) (hg : Tiny S g) :
    Tiny S (fun i => (Route.Flat.stepLoss (f i) (g i):ℝ)) := by
  simp only [Route.Flat.stepLoss,Nat.cast_add]
  exact (((hf.spread hg).cell0).add (hf.scale (by norm_num)).cell0).add hg.repLoss

theorem Upper.overhead (hf : Tiny S f) (hg : Tiny S g) (n : ℕ) :
    Tiny S (fun i => Route.Flat.overhead (f i) (g i) n) := by
  induction n with
  | zero => exact hg.fixed_pow 10
  | succ n ih =>
    simp only [Route.Flat.overhead]
    exact (ih.weight (hg.fixed_pow 1500)).weight
      (((((hf.fixed_pow 2).scale (by norm_num)).fixed_pow n).stepLoss hf).fixed_pow 3)

theorem Upper.loss (hf : Tiny S f) (hg : Tiny S g) (n : ℕ) :
    Tiny S (fun i => Route.Flat.loss (f i) (g i) n) :=
  (hf.overhead hg n).weight (hf.scale (by norm_num)).cell0

theorem Upper.errorCost (hf : Tiny S f) (n : ℕ) :
    Tiny S (fun i => Route.Flat.errorCost (f i) n) := by
  induction n with
  | zero => exact S.tiny (show (0:ℝ) ≤ 1 from zero_le_one)
  | succ n ih =>
    simp only [Route.Flat.errorCost]
    exact ((ih.scale (by norm_num)).add ((ih.fixed_pow 2).scale (by norm_num))).add
      (((hf.fixed_pow 2).scale (by norm_num)).weight ih)

theorem Upper.factor (hf : Tiny S f) (n : ℕ) :
    Tiny S (fun i => Route.Flat.factor (f i) n) := by
  unfold Route.Flat.factor signalCost
  exact ((hf.fixed_pow 3).scale (by norm_num)).weight
    (((hf.fixed_pow 3).scale (by norm_num)).weight (hf.fixed_pow _))

theorem Upper.lieCost (hf : Tiny S f) : Tiny S (fun i => Route.Flat.lieCost (f i)) := by
  unfold Route.Flat.lieCost
  exact (((hf.fixed_pow 3).scale (by norm_num)).weight
    ((hf.fixed_pow 3).scale (by norm_num))).scale' (by norm_num)

theorem Upper.distortion (hf : Tiny S f) (hg : Tiny S g) :
    Tiny S (fun i => Route.Flat.distortion (f i) (g i)) := by
  unfold Route.Flat.distortion
  have h := (hf.fixed_pow 2).scale (by norm_num : (0:ℝ) ≤ 4)
  exact (((hf.scale (by norm_num)).weight (h.add (S.tiny (by norm_num)))).weight h).weight
    ((hg.fixed_pow 6).scale (by norm_num))

theorem Upper.radius {d : ℕ → ℕ} (hf : Tiny S f)
    (hd : Tiny S (fun i => (d i:ℝ))) :
    Tiny S (fun i => Route.Flat.radius (d i) (f i)) := by
  unfold Route.Flat.radius
  exact ((hf.fixed_pow 8).scale (by norm_num)).add (hd.fixed_pow 80)

end

variable {S : Scale} {T : ℕ} {W : ℕ → Walk} {Q : ℕ → ℝ}

/-- No regularity assertion on the sets B is needed. -/
structure Regular (S : Scale) (T : ℕ) (W : ℕ → Walk) (Q : ℕ → ℝ) : Prop where
  d : Tiny S (fun i => ((W i).d:ℝ))
  q : Tiny S Q
  h : Tiny S (fun i => (W i).H)
  offset : Tiny S (fun i => 2*(2*(W i).V)^(2*(W i).length+1))
  ok : ∀ᶠ i in atTop, 1 ≤ Q i ∧ (W i).q = (Q i)⁻¹ ∧
    (W i).d ≤ (W i).A.card^T ∧
    S.E 4 i ≤ ((W i).A.card:ℝ)^(2*(W i).length)

theorem eventually_select {α : Type*} {P : ℕ → α → Prop}
    (h : ∀ᶠ i in atTop, ∃ x : α, P i x) : ∃ f : ℕ → α, ∀ᶠ i in atTop, P i (f i) := by
  classical
  obtain ⟨_,x,_⟩ := h.exists
  let _ : Nonempty α := ⟨x⟩
  choose! f hf using fun i (hi : ∃ x, P i x) => hi
  exact ⟨f,h.mono hf⟩

theorem Regular.enough (H : Regular S T W Q) {M : ℕ → ℝ} {b a : ℝ}
    (hm : Upper S M b) (h₁ : ∀ᶠ i in atTop, 1 ≤ M i)
    (hb : b < 4) (ha : b*(4*T:ℝ) < a) :
    ∀ᶠ i in atTop, (W i).Enough (S.E (-a) i) (M i) := by
  have ht := hm.weight' H.q
  have hd := (H.d.fixed_pow 8).weight (ht.pow (4*T))
  have he := (hd.weight' H.offset).exp (S.upper (-a)) (by
    push_cast
    linarith)
  filter_upwards [H.ok,h₁,ht.bound _ hb,he] with i hi h₁ h₂ h₃
  obtain ⟨hQ,hq,hD,hA⟩ := hi
  exact enough_of_budget _ hD (by linarith) hq (S.e_pos _ _).le
    (one_le_mul_of_one_le_of_one_le h₁ hQ) (h₂.trans hA) h₃.le

theorem Regular.L (H : Regular S T W Q) : Tiny S (fun i => (W i).L) :=
  (H.h.scale (by norm_num : (0:ℝ) ≤ 2)).fixed_pow 80

theorem Regular.M (H : Regular S T W Q) (j : ℕ) : Tiny S (fun i => (W i).M j) :=
  (H.h.scale (by norm_num : (0:ℝ) ≤ 2)).fixed_pow (2*width j)

theorem Regular.frame (H : Regular S T W Q) :
    ∃ j : ℕ → ℕ, Tiny S (fun i => (W i).R (j i)) ∧
      ∀ᶠ i in atTop, j i ≤ (W i).length ∧
        1 < ((W i).A.card:ℝ)^(2*j i)*(W i).q := by
  have hq := H.q.scale (by norm_num : (0:ℝ) ≤ 2)
  have he : ∀ᶠ i in atTop, ∃ j ≤ (W i).length,
      1 < ((W i).A.card:ℝ)^(2*j)*(W i).q ∧
        ((W i).d:ℝ)^(16*j) ≤ (((W i).d:ℝ)^8*(2*Q i)^(4*T))^2 := by
    filter_upwards [H.ok,hq.bound 4 (by norm_num)] with i hi hd
    exact frame_index _ hi.2.2.1 hi.1 hi.2.1 (hd.trans hi.2.2.2)
  obtain ⟨j,hj⟩ := eventually_select he
  have hu := ((H.d.fixed_pow 8).weight (hq.fixed_pow (4*T))).fixed_pow 2
  have hv : Tiny S (fun i => ((W i).d:ℝ)^(16*j i)) :=
    hu.mono (hj.mono (fun _ hi => ⟨by positivity,hi.2.2⟩))
  refine ⟨j,?_,hj.mono (fun _ hi => ⟨hi.1,hi.2.1⟩)⟩
  apply H.L.radius (d:=fun i => (W i).d^(16*j i))
  simp only [Nat.cast_pow]
  exact hv

end Route.Flat
end
end

-- Source module FlatForbidden
section

/-!
# Extracting an inadmissible sequence of walks from large energies
-/

noncomputable section
namespace Route.Flat

open Finset

open Filter
open Route.Place (symmetric)

variable {ε : ℝ} {K : ℚ} {T : ℕ} {C : ∀ i, Failure ε K T i}

def amplitude (C : ∀ i, Failure ε K T i) (i : ℕ) :=
  (2*symHeight K)^(C i).length

def taxes (C : ∀ i, Failure ε K T i) (i : ℕ) :=
  charge (amplitude C i) ((sequence C).tax i)

def depthMass (C : ∀ i, Failure ε K T i) (i : ℕ) := (taxes C i)^2020

structure Defect (C : ∀ i, Failure ε K T i) (i : ℕ) (W : Walk) : Prop where
  letters : W.A = (C i).A
  denominator : W.d = (C i).D
  lo : (C i).base ≤ W.length
  hi : W.length ≤ (C i).length
  symbols : W.V = symHeight K
  height : W.H = 2*(amplitude C i)^2
  mass : W.q = (depthMass C i)⁻¹
  cap : ∀ (k : ℕ) (v L : ℝ), Layers W k ((sequence C).E (-6) i) v L →
    0 ≤ loss (amplitude C i) (taxes C i) k →
      L ≤ (sequence C).E (18-ε/2) i * loss (amplitude C i) (taxes C i) k

theorem defective (C : ∀ i, Failure ε K T i) (he : 0 < ε) (hK : 1 ≤ K)
    (i : ℕ) (h : ∀ m ≤ 2^(i+1)*(C i).base, (sequence C).E (-18+ε/2) i <
      fraction (symmetric (C i).A) m ((sequence C).E (-6) i)) :
    ∃ W : Walk, Defect C i W := by
  let S := sequence C
  let F := C i
  obtain ⟨p,n,a⟩ := F.alphabet
  have hn := sym_pos a F.card
  have hX : 0 < (S.tax i)⁻¹ := inv_pos.mpr (S.tax_pos _)
  have he' : ∀ j ≤ i+1, ((S.tax i)⁻¹)^(i+1) <
      fraction (symmetric F.A) (2^j*F.base) (S.E (-6) i) := by
    intro j hj
    rw [S.tax_pow]
    exact (S.e_le (by linarith : (-20:ℝ) ≤ -18+ε/2) i).trans_lt
      (h _ (Nat.mul_le_mul_right F.base (Nat.pow_le_pow_right (by decide) hj)))
  obtain ⟨j,hj,hp⟩ := find_step hn hX (S.E (-6) i) F.base (i+1) he'
  let m := 2^j*F.base
  have hl : F.base ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  have hm : m ≤ 2^(i+1)*F.base := Nat.mul_le_mul_right F.base
    (Nat.pow_le_pow_right (by decide) hj.le)
  have hu : m ≤ F.length := hm.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 32))
  have hv := symHeight_one hK
  have hM : (2*symHeight K)^m ≤ amplitude C i := pow_le_pow_right₀ (by linarith) hu
  obtain ⟨W,hA,hd,hw,hv',hH,hq,hb⟩ := gate a F.card F.code.pos F.code.clears
    hv (F.sym_mag hK) hM (S.e_pos (-6) i) (S.tax_pos i) hp
  refine ⟨W,hA,hd,hw.symm ▸ hl,hw.symm ▸ hu,hv',hH,hq,?_⟩
  intro k v L hL hpos
  have h₁ := inv_anti₀ (S.e_pos _ i) (h _ hm).le
  rw [S.e_inv,show -(-18+ε/2) = 18-ε/2 by ring] at h₁
  exact (hb k v L hL).trans (mul_le_mul_of_nonneg_right h₁ hpos)

theorem depthMass_one (C : ∀ i, Failure ε K T i) (i : ℕ) : 1 ≤ depthMass C i :=
  one_le_pow₀ ((show (1:ℝ) ≤ 262144 by norm_num).trans
    (charge_ge _ ((sequence C).tax_pos i).le))

theorem amplitude_tiny (C : ∀ i, Failure ε K T i) (hK : 1 ≤ K) :
    Tiny (sequence C) (amplitude C) := by
  have hv := symHeight_one hK
  exact short_power (m:=fun i => (C i).length) (fun i => (C i).short)
    (show 0 ≤ 2*symHeight K by linarith)

theorem regular_of_defect {W : ℕ → Walk} (hK : 1 ≤ K)
    (h : ∀ᶠ i in atTop, Defect C i (W i)) :
    Regular (sequence C) T W (depthMass C) := by
  have hM := amplitude_tiny C hK
  have hx : Tiny (sequence C) (taxes C) := hM.charge (sequence C).tax_tiny
  have hv := symHeight_one hK
  refine ⟨(denominator_tiny C).eq ?_,hx.fixed_pow 2020,?_,?_,?_⟩
  · filter_upwards [h] with i hi
    rw [hi.denominator]
  · exact ((hM.fixed_pow 2).scale (by norm_num : (0:ℝ) ≤ 2)).eq
      (h.mono (fun _ hi => hi.height.symm))
  · apply ((hM.fixed_pow 2).scale (show 0 ≤ 4*symHeight K by linarith)).mono
    filter_upwards [h] with i hi
    rw [hi.symbols,amplitude,pow_succ,mul_comm 2 (W i).length,pow_mul]
    have h₁ : (2*symHeight K)^(W i).length ≤ (2*symHeight K)^(C i).length :=
      pow_le_pow_right₀ (by linarith) hi.hi
    have hp : 0 ≤ 2*symHeight K := by linarith
    refine ⟨by positivity,?_⟩
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (pow_nonneg hp _) h₁ 2) hp]
  filter_upwards [h] with i hi
  refine ⟨depthMass_one _ _,hi.mass,?_,?_⟩
  · rw [hi.letters,hi.denominator]
    exact (C i).denpow
  · rw [hi.letters,show (4:ℝ) = ↑(4:ℕ) by norm_num,Scale.e_nat]
    exact (C i).den_length hi.lo

theorem obstruction_sequence (C : ∀ i, Failure ε K T i) (he : 0 < ε) (hK : 1 ≤ K)
    (h : ∀ᶠ i in atTop, ∀ m ≤ 2^(i+1)*(C i).base, (sequence C).E (-18+ε/2) i <
      fraction (symmetric (C i).A) m ((sequence C).E (-6) i)) :
    ∃ W : ℕ → Walk, Regular (sequence C) T W (depthMass C) ∧
      ∀ k : ℕ, ∀ᶠ i in atTop, ∀ v L, Layers (W i) k ((sequence C).E (-6) i) v L →
        L < (sequence C).E (18-ε/4) i := by
  obtain ⟨W,hW⟩ := eventually_select (h.mono (fun i hi => defective C he hK i hi))
  refine ⟨W,regular_of_defect hK hW,?_⟩
  intro k
  have hM := amplitude_tiny C hK
  have hx : Tiny (sequence C) (taxes C) := hM.charge (sequence C).tax_tiny
  have hl := hM.loss hx k
  have hb := (((sequence C).upper (18-ε/2)).weight' hl).lt
    (show 18-ε/2 < 18-ε/4 by linarith)
  filter_upwards [hW,hl.nn,hb] with i hi hn hu
  exact fun v L hL => (hi.cap k v L hL hn).trans_lt hu

end Route.Flat
end
end

-- Source module FlatSegment
section

/-!
# One layer for a chosen asymptotic target
-/

noncomputable section
namespace Route.Flat

open Finset

open Filter

variable {S : Scale} {T m : ℕ} {W : ℕ → Walk} {Q : ℕ → ℝ} {a e : ℝ}

theorem finite_all {P : ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ j : ℕ, 0 < j → j ≤ n → ∀ᶠ i in atTop, P i j) :
    ∀ᶠ i in atTop, ∀ j : ℕ, 0 < j → j ≤ n → P i j := by
  induction n with
  | zero => exact Eventually.of_forall (fun _ _ _ _ => by omega)
  | succ n ih =>
    filter_upwards [ih (fun j hj h' => h j hj (by omega)),h (n+1) (by omega) le_rfl]
      with i hi hs
    intro j hj h'
    rcases Nat.eq_or_lt_of_le h' with h₁|h₁
    · rwa [h₁]
    exact hi _ hj (by omega)

theorem Regular.grids (H : Regular S T W Q) (P : Precision T m a)
    (he : 0 < e) (he' : e ≤ 6)
    {R M : ℕ → ℝ} (hR : Tiny S R) (hM : Tiny S M) :
    ∀ᶠ i in atTop, ∀ l : ℕ, 0 < l → l ≤ supply m → ∃ s : ℝ,
      2*(distortion (M i) (R i)*(2*((S.E (beta m a e) i^l)⁻¹)^(levels m))) < s ∧
      (W i).Enough s (2*((S.E (beta m a e) i^l)^(stride m))^9) := by
  apply finite_all
  intro l hl hu
  let z := beta m a e
  have hz : 0 < z := P.beta_pos he
  obtain ⟨hb,hc⟩ := P.grid he he' hl hu
  have hm := ((((S.upper z).pow l).pow (stride m)).pow 9).scale
    (by norm_num : (0:ℝ) ≤ 2)
  have h₁ : ∀ᶠ i in atTop, 1 ≤ 2*((S.E z i^l)^(stride m))^9 := by
    filter_upwards [S.e_lt hz] with i hi
    rw [Scale.e_zero] at hi
    linarith [one_le_pow₀ (one_le_pow₀ (one_le_pow₀ hi.le (n:=l))
      (n:=stride m)) (n:=9)]
  have hh := H.enough hm h₁ (by norm_num; exact hb) (a:=z*l*levels m/2) (by
    norm_num
    exact hc)
  have hv := ((S.upper (-(z*l))).pow (levels m)).scale (by norm_num : (0:ℝ) ≤ 2)
  have ht := ((hM.distortion hR).weight hv).scale (by norm_num : (0:ℝ) ≤ 2)
  have hp : -(z*l)*(levels m:ℝ) < -(z*l*(levels m:ℝ)/2) := by
    linarith [mul_pos (mul_pos hz (Nat.cast_pos.mpr hl)) P.levels]
  filter_upwards [hh,ht.lt hp] with i hi he₁
  refine ⟨_,?_,hi⟩
  rw [S.e_pow,S.e_inv]
  exact he₁

theorem Regular.coarse (H : Regular S T W Q) (P : Precision T m a)
    (he : 0 < e) (he' : e ≤ 6) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
      (W i).Enough (S.E (-(a*e/2)) i) ((cellBound ((W i).H*S.E δ i):ℝ)+1) := by
  obtain ⟨δ,hd,hb,hc⟩ := P.coarse he he'
  have hh := (H.h.weight (S.upper δ)).cell hd.le
  have hM := hh.add ((S.tiny (by norm_num : (0:ℝ) ≤ 1)).weaken
    (by positivity : 0 ≤ δ*4))
  exact ⟨δ,hd,H.enough hM (Eventually.of_forall (fun i => le_add_of_nonneg_left
    (Nat.cast_nonneg _))) hb hc⟩

set_option maxHeartbeats 900000 in
theorem Regular.segment (H : Regular S T W Q) (P : Precision T m a)
    (he : 0 < e) (he' : e ≤ 6) :
    ∃ k : ℕ, ∀ᶠ i in atTop, Layers (W i) k
      (S.E (-((1-a)*e)) i) (S.E (-((2/3+a)*e)) i) (S.E ((1-16*a)*e) i) := by
  obtain ⟨f,hR,hf⟩ := H.frame
  obtain ⟨δ,hd,hc⟩ := H.coarse P he he'
  let b := (2/3+2*a)*e
  have ha := P.pos
  have hε := P.small
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (b/δ)
  have hjs := (div_lt_iff₀ hd).mp hj
  let z := beta m a e
  have hz : 0 < z := P.beta_pos he
  have hM := H.M j
  have hG := H.grids P he he' hR hM
  have hI := (H.h.scale (by norm_num : (0:ℝ) ≤ 2)).weight (S.upper (-δ))
  have h₁ := (hI.scale (by norm_num : (0:ℝ) ≤ 2)).one (by linarith)
  have hD := ((H.L.fixed_pow 2).scale (by norm_num : (0:ℝ) ≤ 256)).weight hI
  have h₂ := hD.one (by linarith)
  have h₃ := ((S.upper (-b)).scale (by norm_num : (0:ℝ) ≤ 2)).one (by linarith)
  have h₄ := ((hD.pow j).mul hI).lt (show -δ*j + -δ < -b by linarith)
  have hct := (hR.lieCost.scale (by norm_num : (0:ℝ) ≤ 64)).weight
    (S.upper (-((2/3+3*a)*e)))
  have h₅ := ((H.h.scale (by norm_num : (0:ℝ) ≤ 2)).weight hct).lt
    (show -((2/3+3*a)*e) < -b + -(a*e/2) by unfold b; linarith [mul_pos ha he])
  have hbox := (((hR.fixed_pow 2).scale (by norm_num : (0:ℝ) ≤ 48)).weight
    (hM.fixed_pow 2)).fixed_pow (2^(depth m))
  have h₆ := hbox.bound _ hz
  have hu := hM.errorCost (branch (depth m))
  have h₇ := (hu.weight (S.upper (-b))).bound (-((2/3+a)*e))
    (by unfold b; linarith [mul_pos ha he])
  have hq := (hu.scale (by norm_num : (0:ℝ) ≤ 2)).weight ((S.upper (-b)).pow 2)
  have hr : -b*(↑(2:ℕ):ℝ) ≤ -((1-a)*e) := by
    push_cast
    unfold b
    linarith [mul_pos ha he]
  have hleft := (hR.factor (depth m)).weight ((S.upper (-((1-a)*e))).add
    (hq.weaken hr))
  have h₈ := (hleft.scale (by norm_num : (0:ℝ) ≤ 2)).lt
    (show -((1-a)*e) < -(z*supply m)*(levels m:ℝ) + -((2/3+3*a)*e) by
      have hh : z*supply m*(levels m:ℝ) = _ := P.beta_id e
      linarith [mul_pos ha he])
  have h₉ := (S.e_grows hz).eventually (eventually_ge_atTop 16)
  refine ⟨2*blockLength m j,?_⟩
  filter_upwards [hf,hc,hG,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉] with i hi hc hg
    h1 h2 h3 h4 h5 h6 h7 h8 h9
  let L : Scales (W i) := {
    i := f i
    j := j
    m := m
    z := S.E z i
    r := S.E (-δ) i
    k := (W i).H*S.E δ i
    s := S.E (-(a*e/2)) i
    q := S.E (-b) i
    t := S.E (-((2/3+3*a)*e)) i
    u := S.E (-((1-a)*e) ) i
    v := S.E (-((2/3+a)*e)) i
    index := hi.1
    escape := hi.2
    cells := by rw [mul_assoc,S.e_mul,add_neg_cancel,S.e_zero,mul_one]
    small := hc
    rpos := S.e_pos _ _
    seed := h1.le
    decrease := h2.le
    stop := h3.le
    qpos := (S.e_pos _ _).le
    budget := h4.le
    retain := by rw [S.e_mul]; exact h5.le
    exponent := P.index
    base := h9
    box := h6
    grids := hg
    upos := S.e_pos _ _
    margin := by
      rw [scalarScale,S.e_pow z (supply m),S.e_inv,S.e_pow (-(z*supply m)),
        ←mul_div_assoc,S.e_mul]
      exact (lt_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr h8
    bound := h7
  }
  refine (Layers.single L).weaken le_rfl le_rfl le_rfl ?_
  change S.E ((1-16*a)*e) i ≤ blockSize m (S.E z i)
  rw [blockSize,S.e_pow,S.e_pow,S.e_pow,Nat.cast_ofNat]
  exact S.e_le (P.growth he) _

end Route.Flat
end
end

-- Source module PlaceLayers
section

/-!
# Geometric concatenation of the packing layers

At scale e, prepend the recursively constructed family at scale 2e/3.
The strict gaps between exponents absorb the fixed constants in the
product estimate. All lengths are fixed before taking the limit along
the sequence of shell indices.
-/

noncomputable section
namespace Route.Flat

open Filter

variable {S : Scale} {W : ℕ → Walk} {a e v x : ℝ} {k l : ℕ}

theorem join_rates (ha : 0 < a) (hs : a < 1/100) (he : 0 < e) (hv : 0 < v)
    (hl : ∀ᶠ i in atTop, Layers (W i) k (S.E (-(2/3*e)) i) (S.E (-v) i) (S.E x i))
    (hr : ∀ᶠ i in atTop, Layers (W i) l (S.E (-((1-a)*e)) i)
      (S.E (-((2/3+a)*e)) i) (S.E ((1-16*a)*e) i)) :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ i in atTop, Layers (W i) (k+l)
      (S.E (-e) i) (S.E (-z) i) (S.E (x+(1-16*a)*e) i) := by
  let b := (2/3+a)*e
  let t := min v b
  have hb : 2/3*e < b := by unfold b; nlinarith
  have hb' : b < e := by unfold b; nlinarith
  have ht : 0 < t := lt_min hv (by linarith)
  have h₁ := (S.upper (-v)).weaken (neg_le_neg (min_le_left v b))
  have h₂ := (S.upper (-b)).weaken (neg_le_neg (min_le_right v b))
  have h₃ := (((S.tiny (by norm_num : (0:ℝ) ≤ 2)).weight h₁).mul h₂).weaken
    (show -t + -t ≤ -t by linarith)
  have h₄ := ((h₁.add h₂).add h₃).bound (-(t/2)) (by change -t < _; linarith)
  have h₅ := (((S.upper (-e)).weaken (neg_le_neg hb'.le)).add
    ((S.tiny (by norm_num : (0:ℝ) ≤ 8)).weight (S.upper (-b)))).bound (-(2/3*e))
    (neg_lt_neg hb)
  have h₆ := ((S.tiny (by norm_num : (0:ℝ) ≤ 4)).weight (S.upper (-e))).bound
    (-((1-a)*e)) (by nlinarith)
  refine ⟨t/2,by positivity,?_⟩
  filter_upwards [hl,hr,(S.upper (-v)).one (by linarith),h₄,h₅,h₆] with i hi hj hv' hw hu hl'
  rw [←S.e_mul]
  exact hi.join hj hv'.le hu hl' (S.e_pos _ _) hw (S.e_pos _ _).le

theorem assemble_steps (ha : 0 < a) (hs : a < 1/100)
    (h : ∀ e : ℝ, 0 < e → e ≤ 6 → ∃ k : ℕ, ∀ᶠ i in atTop, Layers (W i) k
      (S.E (-((1-a)*e)) i) (S.E (-((2/3+a)*e)) i) (S.E ((1-16*a)*e) i))
    (j : ℕ) (e : ℝ) (he : 0 < e) (he' : e ≤ 6) :
    ∃ k : ℕ, ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop, Layers (W i) k
      (S.E (-e) i) (S.E (-v) i) (S.E (3*(1-16*a)*e*(1-(2/3)^(j+1))) i) := by
  induction j generalizing e with
  | zero =>
    obtain ⟨k,hk⟩ := h e he he'
    refine ⟨k,(2/3+a)*e,by positivity,?_⟩
    filter_upwards [hk] with i hi
    rw [show (3:ℝ)*(1-16*a)*e*(1-(2/3)^(0+1)) = (1-16*a)*e by ring]
    exact hi.weaken le_rfl (S.e_le (by nlinarith) i) le_rfl le_rfl
  | succ j ih =>
    obtain ⟨k,v,hv,hk⟩ := ih (2/3*e) (by positivity) (by linarith)
    obtain ⟨l,hl⟩ := h e he he'
    obtain ⟨z,hz,hj⟩ := join_rates ha hs he hv hk hl
    refine ⟨k+l,z,hz,?_⟩
    rw [show (3:ℝ)*(1-16*a)*e*(1-(2/3)^(j.succ+1)) =
      3*(1-16*a)*(2/3*e)*(1-(2/3)^(j+1))+(1-16*a)*e by
        rw [Nat.succ_eq_add_one,pow_succ (2/3:ℝ) (j+1)]; ring]
    exact hj

theorem assemble (ha : 0 < a) (hs : a < 1/100)
    (h : ∀ e : ℝ, 0 < e → e ≤ 6 → ∃ k : ℕ, ∀ᶠ i in atTop, Layers (W i) k
      (S.E (-((1-a)*e)) i) (S.E (-((2/3+a)*e)) i) (S.E ((1-16*a)*e) i))
    (x : ℝ) (hx : x < 18*(1-16*a)) :
    ∃ k : ℕ, ∃ v : ℝ, ∀ᶠ i in atTop, Layers (W i) k
      (S.E (-6) i) (S.E (-v) i) (S.E x i) := by
  have hc : 0 < 18*(1-16*a) := by linarith
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr hx) hc) (by norm_num : (2/3:ℝ) < 1)
  rw [lt_div_iff₀ hc] at hj
  have hle : x ≤ 3*(1-16*a)*6*(1-(2/3)^(j+1)) := by
    rw [pow_succ]
    linarith only [hj,hx]
  obtain ⟨k,v,_,hk⟩ := assemble_steps ha hs h j 6 (by norm_num) le_rfl
  refine ⟨k,v,?_⟩
  filter_upwards [hk] with i hi
  exact hi.weaken le_rfl le_rfl le_rfl (S.e_le hle i)

end Route.Flat
end
end
