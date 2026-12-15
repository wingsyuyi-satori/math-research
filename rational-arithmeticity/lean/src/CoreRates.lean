module

public import IVBridge
public import SpecMoves
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

-- Source module CoreRates
section

/-!
# Volume factors for the two concrete distributions
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg Arch Return Finset Scale Collision

variable {G : Subgroup Mat} {p n t K : ℕ}

abbrev finiteRate (G : Subgroup Mat) (p : ℕ) := Bridge.rate p (layer G p)

abbrev realRate (G : Subgroup Mat) := Arch.density (band G)

def threshold : ℕ := (compact 32).card+38

theorem threshold_large (hk : threshold ≤ K) : 38 ≤ K :=
  le_trans (Nat.le_add_left _ _) hk

theorem cost_le (hk : threshold ≤ K) : (compact 32).card * 2^20 ≤ 2^K := by
  refine (Nat.mul_le_mul_right (2^20) Nat.lt_two_pow_self.le).trans ?_
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold threshold at hk
  omega

theorem cost_real (hk : threshold ≤ K) : ((compact 32).card:ℝ) ≤ 2^K := by
  have : (compact 32).card ≤ 2^K :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^20)).trans (cost_le hk)
  exact_mod_cast this

theorem constant_le (hk : threshold ≤ K) {j : ℕ} (hj : j ≤ 38) :
    (2:ℝ)^j ≤ 2^K := pow_le_pow_right₀ (by norm_num) (hj.trans (threshold_large hk))

theorem two_le (hk : threshold ≤ K) : (2:ℝ) ≤ 2^K := by
  simpa only [pow_one] using constant_le hk (by decide : 1 ≤ 38)

theorem rate_eq (G : Subgroup Mat) (p n : ℕ) :
    finiteRate G p n = ((layer G p n).card:ℝ) / (p:ℝ)^(2*n) := by
  rw [finiteRate,Bridge.rate,mul_comm 2 n,pow_mul]

theorem bound_finite (G : Subgroup Mat) (hp : p.Prime) (hk : threshold ≤ K) :
    Bounded (finiteRate G p) K := by
  intro n
  rw [rate_eq]
  have hp₀ := hp.pos
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have h : (layer G p n).card ≤ 2^K * p^(2*n) := by
    refine (card_layer G hp n).trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (by decide : 2 ≤ 2^20)).trans
      (cost_le hk))
  exact_mod_cast h

theorem bound_real (G : Subgroup Mat) (hk : threshold ≤ K) : Bounded (realRate G) K := by
  intro n
  rw [realRate,Arch.density]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have h : (band G n).card ≤ 2^K * 2^(2*n) := by
    refine (card_band G n).trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (cost_le hk)
  exact_mod_cast h

theorem measure_mix {A B : Finset Mat} {u v : ℝ}
    (hk : threshold ≤ K) (hu : 0 < u) (hv : 0 < v)
    (h : A.card * B.card ≤ (compact 32).card * (mix A B).card) :
    u*v*(A.card/u)*(B.card/v) ≤ 2^K*(mix A B).card := by
  calc
    _ = (A.card:ℝ)*B.card := by
      rw [mul_right_comm u v, mul_div_cancel₀ _ hu.ne',mul_assoc,mul_div_cancel₀ _ hv.ne']
    _ ≤ ((compact 32).card:ℝ)*(mix A B).card := by exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_right (cost_real hk) (Nat.cast_nonneg _)

theorem left_measure (G : Subgroup Mat) (hp : p.Prime) (hk : threshold ≤ K) (n t : ℕ) :
    (p:ℝ)^(2*n)*2^(2*t)*finiteRate G p n*realRate G t ≤
      2^K*(mix (layer G p n) (band G t)).card := by
  have hp₀ := hp.pos
  rw [rate_eq,realRate,Arch.density]
  exact measure_mix hk (by positivity) (by positivity) (card_left
    (fun _ ha => (mem_layer.mp ha).2.2) (fun _ hb => (mem_band.mp hb).2.1))

theorem right_measure (G : Subgroup Mat) (hp : p.Prime) (hk : threshold ≤ K) (n t : ℕ) :
    (2:ℝ)^(2*n)*p^(2*t)*realRate G n*finiteRate G p t ≤
      2^K*(mix (band G n) (layer G p t)).card := by
  have hp₀ := hp.pos
  rw [rate_eq,realRate,Arch.density]
  exact measure_mix hk (by positivity) (by positivity) (card_right
    (fun _ hb => (mem_band.mp hb).2.1) (fun _ ha => (mem_layer.mp ha).2.2))

end Route.Core
end
end

-- Source module RealBlocks
section

/-!
# Uniform real block lower bounds from sparse good shells
-/

namespace Route.Core

open Claim.IV Claim.Greenberg Arch Finset Scale

variable {G : Subgroup Mat} {q : ℚ} {n m a d : ℕ}

theorem ball_cover (G : Subgroup Mat) (n : ℕ) :
    (ball G n).card ≤ ∑ i ∈ range (n+1), (band G i).card := by
  refine (card_le_card (t := (range (n+1)).biUnion (band G)) ?_).trans card_biUnion_le
  intro x hx
  obtain ⟨hg,hc,ht⟩ := mem_ball.mp hx
  obtain ⟨j,hj,he⟩ := band_of_height hg hc ht
  exact mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),he⟩

theorem ball_mass (G : Subgroup Mat) (n : ℕ) :
    ((ball G n).card:ℝ) ≤ 2^n * mass (realRate G) n := by
  have h : ((ball G n).card:ℝ) ≤ ∑ i ∈ range (n+1), ((band G i).card:ℝ) := by
    exact_mod_cast ball_cover G n
  refine h.trans ?_
  rw [mass,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [realRate,Arch.density,←mul_assoc,←pow_add,←mul_div_assoc,le_div_iff₀ (by positivity),
    mul_comm ((band G i).card:ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (Nat.cast_nonneg _)

theorem RealProduct.iterate (h : RealProduct G a) (n j : ℕ) :
    (band G n).card^j ≤ 2^(a*j)*(ball G (j*(n+a))).card := by
  induction j with
  | zero => simpa using ball_pos G 0
  | succ j ih =>
    calc
      _ = (band G n).card^j * (band G n).card := pow_succ _ _
      _ ≤ 2^(a*j)*(ball G (j*(n+a))).card*(band G n).card := Nat.mul_le_mul_right _ ih
      _ = 2^(a*j)*((band G n).card*(ball G (j*(n+a))).card) := by ring
      _ ≤ 2^(a*j)*(2^a*(ball G (n+a+j*(n+a))).card) := Nat.mul_le_mul_left _ (h _ _)
      _ = _ := by rw [←mul_assoc,←pow_add,Nat.mul_succ,Nat.succ_mul,add_comm (n+a)]

theorem RealProduct.block (h : RealProduct G a) (hd : loss (realRate G) n d) (j : ℕ) :
    (2:ℝ)^(2*(j*(n+a))) ≤ 2^(j*(d+3*a))*(ball G (j*(n+a))).card := by
  have he : (2:ℝ)^(2*n) ≤ 2^d * (band G n).card := by
    rwa [loss,realRate,Arch.density,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at hd
  have hc : ((band G n).card:ℝ)^j ≤ (2:ℝ)^(a*j)*(ball G (j*(n+a))).card := by
    exact_mod_cast h.iterate n j
  calc
    _ = ((2:ℝ)^(2*n))^j * 2^(2*a*j) := by rw [←pow_mul,←pow_add];congr 1;ring
    _ ≤ (2^d * ((band G n).card:ℝ))^j * 2^(2*a*j) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)
    _ = 2^(d*j+2*a*j) * ((band G n).card:ℝ)^j := by rw [mul_pow,←pow_mul,pow_add];ring
    _ ≤ 2^(d*j+2*a*j) * (2^(a*j)*(ball G (j*(n+a))).card) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [←mul_assoc,←pow_add,show d*j+2*a*j+a*j=j*(d+3*a) by ring]

theorem real_blocks (hq : q ≠ 0) (hs : Seeds (loss (realRate (Γ q)))) :
    Blocks (realRate (Γ q)) := by
  obtain ⟨a,ha,h⟩ := real_product hq
  intro R
  obtain ⟨n,d,hd,hle,hn⟩ := hs (R*4) (a+1)
  have hr : R*(d+3*a) ≤ n+a := by
    have := Nat.mul_le_mul_left R (show d+3*a ≤ 4*d by omega)
    rw [mul_assoc] at hn
    omega
  refine ⟨n+a,d+3*a,by omega,by omega,hr,?_⟩
  intro j _
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(j*(n+a)))
  rw [←pow_add,←two_mul]
  refine (h.block hd j).trans ?_
  exact (mul_le_mul_of_nonneg_left (ball_mass (Γ q) _) (by positivity)).trans_eq (by ring)

end Route.Core
end

-- Source module PlaceHyperbola
section

/-!
# The dyadic hyperbola inside the integral section

For every j from zero to m, use a disjoint interval of 2^j upper
parameters and 2^(m-j) lower parameters. The resulting matrices all
lie in a ball at scale m plus a fixed shift, and their off-diagonal
entries recover both parameters.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic Arch Finset Matrix.SpecialLinearGroup

variable {q : ℚ} {m j k c : ℕ} {v : ℕ × ℕ}

def strip (m j : ℕ) := Ico (2^j) (2^(j+1)) ×ˢ range (2^(m-j))

theorem strip_disjoint (m : ℕ) (h : j < k) : Disjoint (strip m j) (strip m k) := by
  rw [disjoint_left]
  intro x hx hy
  have hl := (mem_Ico.mp (mem_product.mp hx).1).2
  have hu := (mem_Ico.mp (mem_product.mp hy).1).1
  exact hl.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hu)

theorem strip_card (hj : j ≤ m) : (strip m j).card = 2^m := by
  rw [strip,card_product,Nat.card_Ico,card_range,
    show 2^(j+1)-2^j=2^j by rw [pow_succ];omega,←pow_add,Nat.add_sub_of_le hj]

def hyperbola (m : ℕ) := (range (m+1)).biUnion (strip m)

theorem hyperbola_card (m : ℕ) : (hyperbola m).card = (m+1)*2^m := by
  unfold hyperbola
  rw [card_biUnion]
  · refine (sum_congr rfl fun j hj => strip_card (Nat.le_of_lt_succ (mem_range.mp hj))).trans ?_
    rw [sum_const,card_range,smul_eq_mul]
  intro j _ k _ hj
  rcases lt_or_gt_of_ne hj with h|h
  · exact strip_disjoint m h
  exact (strip_disjoint m h).symm

def latticeWord (q : ℚ) (v : ℕ × ℕ) : Mat := U (v.1:ℚ) * L ((v.2:ℚ)*q.num)

theorem latticeWord_injective (hq : q ≠ 0) : Function.Injective (latticeWord q) := by
  intro v w he
  have h₁ := congrArg (fun x : Mat => x.val 0 1) he
  have h₂ := congrArg (fun x : Mat => x.val 1 0) he
  dsimp only [latticeWord] at h₁ h₂
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul] at h₁ h₂
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
  simp [U,L] at h₁ h₂
  exact Prod.ext h₁ (h₂.resolve_right hq)

theorem latticeWord_integral (q : ℚ) (v : ℕ × ℕ) :
    latticeWord q v ∈ Γ q ∧ Clears 1 (latticeWord q v) := by
  have hu : U (v.1:ℚ) ∈ Γ q := by
    have hh := upper_mem q (v.1:ℤ)
    rw [Int.cast_natCast] at hh
    exact hh
  have hl : L ((v.2:ℚ)*q.num) ∈ Γ q := by
    have hh := lower_mem q ((v.2:ℤ)*q.den)
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_assoc,
      mul_comm (q.den:ℚ) q,Rat.mul_den_eq_num] at hh
    exact hh
  exact ⟨(Γ q).mul_mem hu hl,integral_mul (by simpa using U_clears (v.1:ℤ))
    (by simpa using L_clears ((v.2:ℤ)*q.num))⟩

theorem latticeWord_height (hv : v ∈ strip m j) (hj : j ≤ m)
    (hc : 4*(1+|(q.num:ℚ)|) ≤ 2^c) : height (latticeWord q v) ≤ 2^(m+c) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hv
  have ha : (v.1:ℚ) ≤ 2^(j+1) := by exact_mod_cast (mem_Ico.mp h₁).2.le
  have hb : (v.2:ℚ) ≤ 2^(m-j) := by exact_mod_cast (mem_range.mp h₂).le
  have hu : height (U (v.1:ℚ)) ≤ 2^(j+1) := by
    have h : (1:ℚ) ≤ 2^(j+1) := one_le_pow₀ (by norm_num)
    simp [height,U,ha,h]
  have hl : height (L ((v.2:ℚ)*q.num)) ≤ 2^(m-j)*(1+|(q.num:ℚ)|) := by
    have h : (1:ℚ) ≤ 2^(m-j)*(1+|(q.num:ℚ)|) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by simp)
    have ht := mul_le_mul hb (show |(q.num:ℚ)| ≤ 1+|(q.num:ℚ)| by linarith)
      (abs_nonneg _) (by positivity)
    simp [height,L,abs_mul,h,ht]
  calc
    _ ≤ 2*2^(j+1)*(2^(m-j)*(1+|(q.num:ℚ)|)) :=
      (height_mul _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
        hl (height_nonneg _) (by positivity))
    _ = 2^m*(4*(1+|(q.num:ℚ)|)) := by
      rw [pow_succ,←Nat.add_sub_of_le hj,add_tsub_cancel_left,pow_add]
      ring
    _ ≤ 2^m*2^c := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := (pow_add _ _ _).symm

theorem hyperbola_bound (hq : q ≠ 0) :
    ∃ c : ℕ, ∀ m : ℕ, (m+1)*2^m ≤ (ball (Γ q) (m+c)).card := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (4*(1+|(q.num:ℚ)|)) (by norm_num : (1:ℚ) < 2)
  refine ⟨c,fun m => ?_⟩
  rw [←hyperbola_card]
  refine card_le_card_of_injOn (latticeWord q) ?_ (latticeWord_injective hq).injOn
  intro v hv
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hv
  have hi := latticeWord_integral q v
  exact mem_ball.mpr ⟨hi.1,hi.2,latticeWord_height he (Nat.le_of_lt_succ (mem_range.mp hj)) hc.le⟩

end Route.Core
end
end

-- Source module PlaceSuperlinear
section

/-!
# An integral ball with exponent strictly larger than one

A hypothetical uniform multiple of 2^n on all shells would contradict
the dyadic hyperbola. One shell beating the multiplication overhead can
therefore be repeated to obtain a strictly larger exponential base.
-/

namespace Route.Core

open Claim.IV Claim.Greenberg Arch Finset

variable {G : Subgroup Mat} {q : ℚ} {a n : ℕ}

theorem band_linear_bound (h : ∀ n : ℕ, (band G n).card ≤ 2^(n+a)) (n : ℕ) :
    (ball G n).card ≤ 2^(n+a+1) := by
  refine (ball_cover G n).trans ?_
  induction n with
  | zero => simpa using (h 0).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  | succ n ih =>
    rw [sum_range_succ]
    refine (Nat.add_le_add ih (h (n+1))).trans ?_
    rw [show n+1+a = n+a+1 by omega,pow_succ 2 (n+a+1)]
    omega

theorem band_superlinear (hq : q ≠ 0) (a : ℕ) :
    ∃ n : ℕ, 2^(n+a) < (band (Γ q) n).card := by
  by_contra! h
  obtain ⟨c,hc⟩ := hyperbola_bound hq
  let m := 2^(c+a+1)
  have hm := (hc m).trans (band_linear_bound h (m+c))
  rw [show m+c+a+1 = (c+a+1)+m by omega,pow_add] at hm
  exact (Nat.not_succ_le_self m) (Nat.le_of_mul_le_mul_right hm (by positivity))

theorem repeated_band (hr : RealProduct G a) (hn : 2^(n+2*a+1) ≤ (band G n).card)
    (j : ℕ) : 2^((n+a+1)*j) ≤ (ball G (j*(n+a))).card := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(a*j))
  rw [←pow_add,show a*j+(n+a+1)*j = (n+2*a+1)*j by ring,pow_mul]
  exact (Nat.pow_le_pow_left hn j).trans (hr.iterate n j)

theorem superlinear (hq : q ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ j : ℕ, 2^((m+1)*j) ≤ (ball (Γ q) (j*m)).card := by
  obtain ⟨a,ha,hr⟩ := real_product hq
  obtain ⟨n,hn⟩ := band_superlinear hq (2*a+1)
  rw [←Nat.add_assoc] at hn
  exact ⟨n+a,by omega,repeated_band hr hn.le⟩

end Route.Core
end

-- Source module PlacePrimeSeed
section

/-!
# A strict growth gap from failure of the initial-scale condition

The density need not be positive. The bound holds on every scale,
including the initial scales for which no loss estimate was required.
-/

noncomputable section
namespace Route.Place

open Arch Scale Core

theorem loss_decay {f : ℕ → ℝ} {K : ℕ} (hb : Bounded f K) (hn : ¬ Seeds (loss f)) :
    ∃ A : ℕ, 0 < A ∧ ∃ B : ℕ, ∀ n : ℕ, (2:ℝ)^(n/A) * f n ≤ 2^B := by
  unfold Seeds at hn
  obtain ⟨b,hb'⟩ := not_forall.mp hn
  obtain ⟨l,hl⟩ := not_forall.mp hb'
  refine ⟨b+1,by omega,l+K,fun n => ?_⟩
  rcases le_total (n/(b+1)) l with h|h
  · rw [pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) h) (hb n).2 (hb n).1 (by positivity)
  have hnot : ¬ loss f n (n/(b+1)) := by
    intro hy
    exact hl ⟨n,n/(b+1),hy,h,(Nat.mul_le_mul_right _ (Nat.le_succ b)).trans
      (Nat.mul_div_le n (b+1))⟩
  exact (lt_of_not_ge hnot).le.trans (one_le_pow₀ (by norm_num))

theorem scale_loss {p A R : ℕ} (ha : 0 < A) (hr : 2*p*A ≤ R) (n : ℕ) :
    ((p:ℝ)^n)^2 ≤ 2^(2*p*A) * ((2:ℝ)^(n/A))^R := by
  have h₀ : n ≤ A+A*(n/A) := by
    have := Nat.mod_add_div n A
    have := Nat.mod_lt n ha
    omega
  have h₁ : p*n*2 ≤ 2*p*A + n/A*R := by
    calc
      _ = 2*p*n := by ring
      _ ≤ 2*p*(A+A*(n/A)) := Nat.mul_le_mul_left _ h₀
      _ = 2*p*A + n/A*(2*p*A) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
  have hp : (p:ℝ) ≤ 2^p := by exact_mod_cast (Nat.lt_two_pow_self (n:=p)).le
  calc
    _ ≤ (((2:ℝ)^p)^n)^2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hp _) _
    _ = 2^(p*n*2) := by rw [←pow_mul,←pow_mul,Nat.mul_assoc]
    _ ≤ (2:ℝ)^(2*p*A+n/A*R) := pow_le_pow_right₀ (by norm_num) h₁
    _ = _ := by rw [pow_add,pow_mul (2:ℝ) (n/A)]

theorem remove_volume {m w a C D : ℝ} {R : ℕ}
    (hm : 0 < m) (hw : 0 < w) (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hr : 1 ≤ R) (hh : w*(a/m^2) ≤ C) (hv : m^2 ≤ D*w^R) :
    a^R ≤ C^R*D*m^(2*R-2) := by
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  have h := pow_le_pow_left₀ (mul_nonneg hw.le ha) hh R
  rw [mul_pow,mul_pow,←pow_mul,show 2*R = (2*R-2)+2 by omega,pow_add] at h
  apply le_of_mul_le_mul_left _ (pow_pos hw R)
  calc
    _ ≤ _ := h
    _ ≤ C^R*(m^(2*R-2)*(D*w^R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)
    _ = _ := by ring

theorem no_seed_growth {p : ℕ} (hp : p.Prime) {G : Subgroup Mat}
    (hn : ¬ Seeds (loss (finiteRate G p))) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((layer G p n).card:ℝ)^R ≤ C*((p:ℝ)^n)^(2*R-2) := by
  obtain ⟨A,hA,B,hB⟩ := loss_decay (bound_finite G hp le_rfl) hn
  refine ⟨2*p*A+1,fun R hR => ⟨((2:ℝ)^B)^R*2^(2*p*A),by positivity,fun n => ?_⟩⟩
  have := hp.pos
  exact remove_volume (by positivity) (by positivity) (by positivity) (by positivity)
    (by omega) (hB n) (scale_loss hA (by omega) n)

end Route.Place
end
end

-- Source module PlaceRate
section

/-!
# Upper exponents for balls and shells
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg Arch Finset Scale

variable {G : Subgroup Mat} {r s C : ℝ} {A B : ℕ}

def UpperRate (G : Subgroup Mat) (r : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ((ball G n).card:ℝ) ≤ C*(2:ℝ)^(r*(n:ℝ))

theorem UpperRate.mono (h : UpperRate G r) (hle : r ≤ s) : UpperRate G s := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun n => (h n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))) (zero_le_one.trans hC))⟩

theorem dyadic_geometric (hr : 1 ≤ r) (n : ℕ) :
    ∑ i ∈ range (n+1), (2:ℝ)^(r*(i:ℝ)) ≤ 2*(2:ℝ)^(r*(n:ℝ)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (2:ℝ) ≤ (2:ℝ)^r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) hr
    rw [sum_range_succ,Nat.cast_succ,mul_add,mul_one,Real.rpow_add (by norm_num)]
    linarith only [ih,mul_le_mul_of_nonneg_left h
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (r*(n:ℝ)))]

theorem upper_of_bands (hr : 1 ≤ r) (hc : 1 ≤ C)
    (h : ∀ n : ℕ, ((band G n).card:ℝ) ≤ C*(2:ℝ)^(r*(n:ℝ))) : UpperRate G r := by
  refine ⟨C*2,by linarith,fun n => ?_⟩
  have hb : ((ball G n).card:ℝ) ≤ ∑ i ∈ range (n+1), ((band G i).card:ℝ) := by
    exact_mod_cast ball_cover G n
  refine hb.trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dyadic_geometric hr n) (zero_le_one.trans hc)

theorem upper_of_tail (hr : 1 ≤ r) {N : ℕ}
    (h : ∀ n ≥ N, ((band G n).card:ℝ) ≤ (2:ℝ)^(r*(n:ℝ))) : UpperRate G r := by
  have hc : (1:ℝ) ≤ (ball G N).card := by exact_mod_cast ball_pos G N
  refine upper_of_bands hr hc (fun n => ?_)
  rcases lt_or_ge n N with hn|hn
  · have ht : band G n ⊆ ball G N := by
      intro x hx
      obtain ⟨h₁,h₂,h₃⟩ := mem_band.mp hx
      exact mem_ball.mpr ⟨h₁,h₂,h₃.2.le.trans (pow_le_pow_right₀ (by norm_num) hn)⟩
    exact (Nat.cast_le.mpr (card_le_card ht)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
        (by norm_num) (mul_nonneg (zero_le_one.trans hr) (Nat.cast_nonneg _))))
  exact (h n hn).trans (le_mul_of_one_le_left (by positivity) hc)

theorem rate_gap (ha : 0 < A) (n : ℕ) :
    (2:ℝ)^(2*n) ≤ 2^(n/A) * (2 * (2:ℝ)^((2-1/(A:ℝ))*(n:ℝ))) := by
  have h₀ : n ≤ n/A*A+A := by
    have := Nat.mod_add_div n A
    have := Nat.mod_lt n ha
    rw [Nat.mul_comm (n/A)]
    omega
  have h₁ : (n:ℝ)/(A:ℝ) ≤ ((n/A:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by positivity),add_mul,one_mul]
    exact_mod_cast h₀
  rw [←Real.rpow_natCast,←Real.rpow_natCast (2:ℝ) (n/A),
    mul_comm 2 ((2:ℝ)^((2-1/(A:ℝ))*(n:ℝ))),←Real.rpow_add_one (by norm_num),
    ←Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [sub_mul,one_div,inv_mul_eq_div]
  linarith only [h₁]

theorem subquadratic (hf : ¬ Seeds (loss (realRate G))) :
    ∃ r : ℝ, UpperRate G r ∧ r < 2 := by
  obtain ⟨A,hA,B,hB⟩ := Place.loss_decay (bound_real G le_rfl) hf
  have ha : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hr : 1 ≤ 2-1/(A:ℝ) := by linarith [(div_le_one (by positivity : (0:ℝ)<A)).mpr ha]
  refine ⟨2-1/(A:ℝ),upper_of_bands hr
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=B+1)) ?_,
    sub_lt_self _ (by positivity)⟩
  intro n
  have hn := hB n
  rw [realRate,Arch.density,←mul_div_assoc,div_le_iff₀ (by positivity)] at hn
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(n/A))
  refine hn.trans ((mul_le_mul_of_nonneg_left (rate_gap hA n) (by positivity)).trans ?_)
  rw [pow_succ]
  exact le_of_eq (by ring)

end Route.Core
end
end

-- Source module PlaceExponent
section

/-!
# The growth exponent in the absence of real seeds

Take the infimum of uniform exponential bounds on balls. Hyperbola
counting and the integral product bound put it strictly above one.
The failure of the initial-scale condition puts it strictly below two.
An eventual smaller shell bound would lower the same infimum.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg Arch Scale

variable {G : Subgroup Mat} {q : ℚ} {m : ℕ} {r : ℝ}

theorem compare_all_powers {x y C : ℝ} (hy : 0 < y) (h : ∀ j : ℕ, x^j ≤ C*y^j) :
    x ≤ y := by
  by_contra! hxy
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt C ((one_lt_div hy).mpr hxy)
  rw [div_pow,lt_div_iff₀ (pow_pos hy j)] at hj
  exact hj.not_ge (h j)

theorem lower_rate (hm : 0 < m)
    (hb : ∀ j : ℕ, 2^((m+1)*j) ≤ (ball G (j*m)).card) (hr : UpperRate G r) :
    ((m:ℝ)+1)/m ≤ r := by
  obtain ⟨C,_,hc⟩ := hr
  have hp : ((2:ℝ)^(m+1)) ≤ (2:ℝ)^(r*(m:ℝ)) := by
    refine compare_all_powers (C:=C) (by positivity) fun j => ?_
    have hj := hc (j*m)
    rw [Nat.cast_mul,mul_comm (j:ℝ),←mul_assoc,
      Real.rpow_mul_natCast (by norm_num)] at hj
    refine le_trans ?_ hj
    rw [←pow_mul]
    exact_mod_cast hb j
  rw [div_le_iff₀ (by positivity)]
  by_contra! h
  have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) h
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Real.rpow_natCast] at hh
  exact hh.not_ge hp

theorem exponent (hq : q ≠ 0) (hf : ¬ Seeds (loss (realRate (Γ q)))) :
    ∃ a : ℝ, 1 < a ∧ a < 2 ∧ ∀ ε : ℝ, 0 < ε →
      (∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
        ((ball (Γ q) n).card:ℝ) ≤ C*(2:ℝ)^((a+ε)*(n:ℝ))) ∧
      (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (2:ℝ)^((a-ε)*(n:ℝ)) ≤ ((band (Γ q) n).card:ℝ)) := by
  let S : Set ℝ := {r | UpperRate (Γ q) r}
  obtain ⟨r,hr,hr'⟩ := subquadratic hf
  have hS : S.Nonempty := ⟨r,hr⟩
  obtain ⟨m,hm,hb⟩ := superlinear hq
  have hl : ∀ s ∈ S, ((m:ℝ)+1)/m ≤ s := fun _ hs => lower_rate hm hb hs
  have hs : BddBelow S := ⟨_,hl⟩
  have ha : 1 < sInf S := lt_of_lt_of_le
    ((one_lt_div (by positivity : (0:ℝ)<m)).mpr (lt_add_one (m:ℝ))) (le_csInf hS hl)
  refine ⟨sInf S,ha,(csInf_le hs (show r ∈ S from hr)).trans_lt hr',fun ε he => ⟨?_,?_⟩⟩
  · obtain ⟨s,h,h'⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right _ he)
    exact UpperRate.mono h h'.le
  intro N
  by_contra! h
  let b := max 1 (sInf S-ε)
  have hb : b < sInf S := max_lt ha (sub_lt_self _ he)
  apply hb.not_ge
  apply csInf_le hs
  refine upper_of_tail (le_max_left _ _) (N:=N) (fun n hn => ?_)
  exact (h n hn).le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))

end Route.Core
end
end
