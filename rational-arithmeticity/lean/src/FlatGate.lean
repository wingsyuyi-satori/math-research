module

public import FlatCompress
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

-- Source module FlatMass
section

/-!
# A positive mass of actual products with many representations

The finite set is built from the full set of samples. It includes the
identity and is symmetric, with no quotient by cell representatives.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise Classical

variable {α β κ : Type*} {F : Finset α} {f : α → RatGroup} {A : Finset RatGroup}
  {r M w a h γ N Z : ℝ}

theorem incidence_lower {G : Finset α} {P : Finset κ} {g : α → β} {k : κ → β}
    (hi : Set.InjOn k P) (hw : ∀ p ∈ P, w ≤ weightAt G g (k p)) :
    size P*w ≤ size G := by
  let T := P.image k ∪ G.image g
  have hT := fiber_size G g T (fun _ hx => mem_union_right _ (mem_image_of_mem _ hx))
  calc
    _ = ∑ _p ∈ P, w := by rw [sum_const,nsmul_eq_mul,size]
    _ ≤ ∑ p ∈ P, weightAt G g (k p) := sum_le_sum hw
    _ = ∑ i ∈ P.image k, weightAt G g i := (sum_image hi).symm
    _ ≤ ∑ i ∈ T, weightAt G g i := sum_le_sum_of_subset_of_nonneg
      subset_union_left (fun _ _ _ => size_nonneg _)
    _ = _ := hT

def rawDifference (f : α → RatGroup) (p : α × α) := (f p.1)⁻¹*f p.2

def favored (F : Finset α) (f : α → RatGroup) (A : Finset RatGroup) (M r w : ℝ) :=
  (insert 1 ((F ×ˢ F).image (rawDifference f))).filter
    (fun g => w ≤ size (reps A M r g))

theorem favored_alphabet (F : Finset α) (f : α → RatGroup) (hM : 0 ≤ M) (hr : 0 < r)
    (hw : w ≤ size A) : Alphabet (favored F f A M r w) := by
  refine ⟨mem_filter.mpr ⟨mem_insert_self _ _,hw.trans (reps_one _ hM hr)⟩,?_⟩
  intro g hg
  obtain ⟨hg,hw'⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨?_,hw'.trans (reps_inverse _ _ _ _)⟩
  rcases mem_insert.mp hg with he | he
  · rw [he,inv_one]
    exact mem_insert_self _ _
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact mem_insert_of_mem (mem_image.mpr ⟨(p.2,p.1),mem_product.mpr ⟨hy,hx⟩,
    by simp only [rawDifference,mul_inv_rev,inv_inv]⟩)

theorem favored_bound (hM : 1 ≤ M) (hm : ∀ x ∈ F, mag (mat (f x)) ≤ M) :
    ∀ g ∈ favored F f A M r w, mag (mat g) ≤ 2*M^2 := by
  intro g hg
  rcases mem_insert.mp (mem_filter.mp hg).1 with he | he
  · rw [he,mat_one,mag_one]
    nlinarith
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact (mag_product (show mag (mat (f p.1)⁻¹) ≤ M by rw [mag_inv]; exact hm _ hx)
    (hm _ hy)).trans (by ring_nf; exact le_rfl)

def accepted (F : Finset α) (f : α → RatGroup) (B : Finset RatGroup) :=
  (F ×ˢ F).filter (fun p => rawDifference f p ∈ B)

def pairCode (f : α → β) (p : α × α) := (f p.1,f p.2)

theorem Selected.inject (S : Selected F f r M a h γ N Z A) :
    Set.InjOn (pairCode (label r)) ↑(popular A (quotientLabel r) w) := by
  intro p hp q hq he
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp (mem_filter.mp hq).1
  exact Prod.ext (S.inj hp₁ hq₁ (congrArg Prod.fst he)) (S.inj hp₂ hq₂ (congrArg Prod.snd he))

theorem Selected.mass_lower (S : Selected F f r M a h γ N Z A)
    (hm : ∀ x ∈ F, mag (mat (f x)) ≤ M) (hr : 0 < r) (ha : 0 ≤ a)
    (w : ℝ) :
    size (popular A (quotientLabel r) w)*a^2 ≤ size (accepted F f (favored F f A M r w)) := by
  let B := favored F f A M r w
  let code := address r f
  refine incidence_lower (g:=pairCode code) S.inject ?_
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hc,hd⟩ := mem_product.mp hp
  have hsub : fiber F code (label r p.1) ×ˢ fiber F code (label r p.2) ⊆
      fiber (accepted F f B) (pairCode code) (pairCode (label r) p) := by
    intro u hu
    obtain ⟨hx,hy⟩ := mem_product.mp hu
    obtain ⟨hx,hx'⟩ := fiber_def.mp hx
    obtain ⟨hy,hy'⟩ := fiber_def.mp hy
    have he : rawDifference f u ∈ B := by
      refine mem_filter.mpr ⟨mem_insert_of_mem
        (mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩)),hp'.trans (size_mono ?_)⟩
      exact matched_bound hr S.height hc (hm _ hy) hx' hy'
    exact fiber_def.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,he⟩,Prod.ext hx' hy'⟩
  apply le_trans _ (size_mono hsub)
  rw [size_prod,pow_two]
  exact mul_le_mul (S.samples _ hc).1 (S.samples _ hd).1 ha (size_nonneg _)

end Route.Flat
end
end

-- Source module FlatExtract
section

/-!
# Finite energy extraction with explicit numerical thresholds

The conclusion gives one symmetric set carrying many actual
differences and controlling all fixed product sets simultaneously.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise Classical

variable {α : Type*} {F : Finset α} {f : α → RatGroup} {r M : ℝ}

structure Thresholds (F : Finset α) (f : α → RatGroup) (r M : ℝ) where
  t : ℝ
  a : ℝ
  h : ℝ
  γ : ℝ
  N : ℝ
  Z : ℝ
  w : ℝ
  P : ℝ
  select : Selection F f r M t a h γ N Z
  zpos : 0 < Z
  wpos : 0 < w
  ppos : 0 < P
  count : w ≤ γ*N/4
  popularity : Z*((size F/a)^2*w + P*(size F/a*(repLoss M:ℝ))) ≤ (γ*N/4)^4

theorem Thresholds.popular_count (T : Thresholds F f r M) (hr : 0 < r)
    {A : Finset RatGroup} (S : Selected F f r M T.a T.h T.γ T.N T.Z A) :
    T.P ≤ size (popular A (quotientLabel r) T.w) := by
  have ha := T.wpos.trans_le (T.count.trans S.lower)
  have hl : 0 < (repLoss M:ℝ) := by unfold repLoss cellBound; positivity
  have hQ : size (@Finset.image _ _ (fun _ _ => Classical.propDecidable _) (quotientLabel r) (A ×ˢ A)) ≤ T.Z := by
    refine le_trans (le_of_eq ?_) S.quotient
    unfold quotLabels quotientLabel
    congr
    exact Subsingleton.elim _ _
  have hbound : ∀ p ∈ A ×ˢ A, size (matching A (quotientLabel r) p) ≤
      size A*(repLoss M:ℝ) := match_bound hr S.inj S.height
  refine popular_lower A (quotientLabel r) hQ T.zpos (mul_pos ha hl) T.wpos.le hbound ?_
  calc
    _ ≤ T.Z*((size F/T.a)^2*T.w + T.P*(size F/T.a*(repLoss M:ℝ))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le S.upper _) T.wpos.le)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right S.upper hl.le) T.ppos.le))
        T.zpos.le
    _ ≤ _ := T.popularity.trans (pow_le_pow_left₀ (T.wpos.le.trans T.count) S.lower _)

def Thresholds.bound (T : Thresholds F f r M) (n : ℕ) :=
  powerSize M T.w T.Z (size F/T.a) n

theorem extract (hr : 0 < r) (hM : 1 ≤ M) (hm : ∀ x ∈ F, mag (mat (f x)) ≤ M)
    (T : Thresholds F f r M) :
    ∃ B : Finset RatGroup, Alphabet B ∧ (∀ b ∈ B, mag (mat b) ≤ 2*M^2) ∧
      T.P*T.a^2 ≤ size (accepted F f B) ∧
      ∀ n : ℕ, size ((B^n).image (label r)) ≤ T.bound n := by
  obtain ⟨A,S⟩ := select hr hm T.select
  let B := favored F f A M r T.w
  have hw := T.count.trans S.lower
  have ha : 0 < size A := T.wpos.trans_le hw
  have hn : A.Nonempty := card_pos.mp (Nat.cast_pos.mp ha)
  have hB : ∀ b ∈ B, mag (mat b) ≤ 2*M^2 := favored_bound hM hm
  refine ⟨B,favored_alphabet F f (by linarith) hr hw,hB,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (T.popular_count hr S)
      (sq_nonneg T.a)).trans (S.mass_lower hm hr T.select.ha.le T.w)
  · exact power_bound hr hM S.inj S.height hn S.upper hB
      (fun _ hb => (mem_filter.mp hb).2) T.wpos S.quotient

end Route.Flat
end
end

-- Source module FlatObstruction
section

/-!
# A finite obstruction to large product energy

The set B in the conclusion is obtained internally from the word
distribution. The numerical parts of the layer construction see only
the listed parameters of the walk.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise Classical
open Claim.Greenberg
open Route.Place (words symmetric)

def sample (A : Finset RatGroup) (m : ℕ) := words (symmetric A) m

def product (w : List RatGroup) := w.prod

theorem accepted_pairs (A : Finset RatGroup) (m : ℕ) (B : Finset RatGroup) :
    size (accepted (words A m) product B) = pairs A m (B : Set RatGroup) := by
  let f := fun p : List RatGroup × List RatGroup =>
    if p.1.prod⁻¹*p.2.prod ∈ (B : Set RatGroup) then (1:ℝ) else 0
  calc
    _ = ∑ p ∈ words A m ×ˢ words A m, f p := by
      unfold f
      rw [sum_boole]
      unfold accepted size rawDifference product
      congr
    _ = pairs A m (B : Set RatGroup) := by
      rw [sum_product,pairs]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      unfold f
      split_ifs <;> rfl

theorem obstruction {A : Finset RatGroup} {p n d m : ℕ} {V M r q : ℝ}
    (a : Place.Alphabet p n A) (hA : 9 ≤ A.card)
    (hd : 1 ≤ d) (hc : ∀ x ∈ A, Clears d x)
    (hV : 1 ≤ V) (hv : ∀ x ∈ symmetric A, mag (mat x) ≤ V)
    (hM : (2*V)^m ≤ M) (hr : 0 < r)
    (T : Thresholds (sample A m) product r M)
    (hq : q*((symmetric A).card:ℝ)^(2*m) ≤ T.P*T.a^2) :
    ∃ W : Walk, W.A = A ∧ W.d = d ∧ W.length = m ∧ W.V = V ∧
      W.H = 2*M^2 ∧ W.q = q ∧
      ∀ (k : ℕ) (v L : ℝ), Layers W k r v L → L ≤ T.bound k := by
  have hm := (one_le_pow₀ (show 1 ≤ 2*V by linarith) (n:=m)).trans hM
  have hh : ∀ x ∈ sample A m, mag (mat (product x)) ≤ M :=
    fun _ hx => (word_mag hV hv hx).trans hM
  obtain ⟨B,H,hb,hw,hcount⟩ := extract hr hm hh T
  have hmass := hw.trans_eq (accepted_pairs (symmetric A) m B)
  let W : Walk := ⟨p,n,A,a,hA,d,hd,hc,m,V,hV,hv,B,B.finite_toSet,H,
    2*M^2,by nlinarith,hb,q,hq.trans hmass⟩
  refine ⟨W,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k v L h
  have hi : W.B^k ⊆ ((B^k : Finset RatGroup) : Set RatGroup) := by
    rw [Finset.coe_pow]
  exact (h.count hr hi).trans (hcount k)

end Route.Flat
end
end

-- Source module FlatParameters
section

/-!
# Explicit parameters for the cell selection
-/

noncomputable section
namespace Route.Flat

open Finset

variable {U E N L K P : ℝ}

theorem retained_sum (hU : 262144 ≤ U) (hN : 0 < N) (hE : 0 < E)
    (hL : 0 < L) (hl : L ≤ U) (hp : U⁻¹*E*N^2 ≤ P) :
    N^2/U^5 ≤ (P-E/U^2*N^2)/(2*L*E) -
      2*N*(E/(E*U^10/N)+L*N^2*(E/(N*U^10))/(E/U^2)) := by
  have hu : 0 < U := by linarith
  have he : N^2/(4*U^2) ≤ (P-E/U^2*N^2)/(2*L*E) := by
    apply le_trans _ (div_le_div_of_nonneg_right (sub_le_sub_right hp _)
      (by positivity))
    field_simp
    linarith
  have hs : E/(E*U^10/N)+L*N^2*(E/(N*U^10))/(E/U^2) ≤ 2*N/U^7 := by
    field_simp
    linarith [one_le_pow₀ (by linarith : 1 ≤ U) (n:=3),
      mul_le_mul_of_nonneg_right hl (sq_nonneg U)]
  rw [le_sub_iff_add_le]
  apply le_trans _ he
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))
  field_simp
  have hh : 20*U^2 ≤ U^5 := by
    have ha : 20 ≤ U^3 := (show 20 ≤ U by linarith).trans
      (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ U) (show 1 ≤ 3 by decide))
    linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg U)]
  linarith [one_le_pow₀ (by linarith : 1 ≤ U) (n:=2)]

theorem retained_many (hU : 262144 ≤ U) (hN : 0 < N) (hE : 0 < E) :
    (N^2/E/U^20)^2*(E*U^10/N)^2 ≤ N^2/U^5 := by
  have hu : 0 < U := by linarith
  field_simp
  exact one_le_pow₀ (by linarith) 

theorem retained_dense (hU : 262144 ≤ U) (hN : 0 < N) (hE : 0 < E) :
    (U^50)⁻¹*(N/(E/(N*U^10)))^2*(E*U^10/N)^2 ≤ N^2/U^5 := by
  have hu : 0 < U := by linarith
  field_simp
  exact one_le_pow₀ (by linarith)

theorem large_power (hU : 262144 ≤ U) {a : ℝ} (ha : a ≤ 262144)
    {n : ℕ} (hn : 1 ≤ n) : a ≤ U^n :=
  ha.trans (hU.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ U) hn))

theorem retained_compress (hU : 262144 ≤ U) (hN : 0 < N) (hE : 0 < E)
    (hL : 0 ≤ L) (hl : L ≤ U) (hK : 0 ≤ K) (hk : K ≤ U) :
    ((N^2/(E/U^2))*L)^4*K^4 ≤
      (N^2/E*U^500)*(((U^50)⁻¹)^5*(N^2/E/U^20)^3/262144) := by
  have hu : 0 < U := by linarith
  have hb : 0 ≤ N^2/(E/U^2) := by positivity
  apply le_trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hl hb) 4)
    (pow_le_pow_left₀ hK hk 4) (by positivity) (by positivity))
  field_simp
  exact large_power hU le_rfl (by decide)

theorem retained_cut (hU : 262144 ≤ U) (hN : 0 < N) (hE : 0 < E) :
    N^2/E/U^1000 ≤ (U^50)⁻¹*(N^2/E/U^20)/4 := by
  have hu : 0 < U := by linarith
  field_simp
  exact large_power hU (by norm_num) (by decide)

theorem retained_popular (hU : 262144 ≤ U) (hN : 0 < N) (hE : 0 < E)
    (hl : L ≤ U) :
    (N^2/E*U^500)*((N/(E/(N*U^10)))^2*(N^2/E/U^1000) +
      ((N^2/E)^2/U^2000)*(N/(E/(N*U^10))*L)) ≤ ((U^50)⁻¹*(N^2/E/U^20)/4)^4 := by
  have hu : 0 < U := by linarith
  rw [mul_add]
  have hh (x y z : ℝ) (h₁ : 2*x ≤ z) (h₂ : 2*y ≤ z) : x+y ≤ z := by linarith
  apply hh
  · field_simp
    exact large_power hU (by norm_num) (by decide)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity))
      (by positivity)) (by positivity)) (by positivity))
  field_simp
  exact large_power hU (by norm_num) (by decide)

end Route.Flat
end
end

-- Source module FlatGate
section

/-!
# Quantitative obstruction at a slow step of the energy sequence
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise Classical
open Claim.Greenberg
open Route.Place (words symmetric)

def charge (M X : ℝ) :=
  262144 + X + (cellBound (2*M):ℝ) + (cellBound (4*M):ℝ) +
    (walkLoss M:ℝ) + (repLoss M:ℝ)

theorem charge_ge (M : ℝ) {X : ℝ} (hx : 0 ≤ X) : 262144 ≤ charge M X := by
  unfold charge
  linarith [Nat.cast_nonneg (α:=ℝ) (cellBound (2*M)),
    Nat.cast_nonneg (α:=ℝ) (cellBound (4*M)),Nat.cast_nonneg (α:=ℝ) (walkLoss M),
    Nat.cast_nonneg (α:=ℝ) (repLoss M)]

theorem charge_X (M X : ℝ) : X ≤ charge M X := by
  unfold charge
  linarith [Nat.cast_nonneg (α:=ℝ) (cellBound (2*M)),
    Nat.cast_nonneg (α:=ℝ) (cellBound (4*M)),Nat.cast_nonneg (α:=ℝ) (walkLoss M),
    Nat.cast_nonneg (α:=ℝ) (repLoss M)]

def overhead (M U : ℝ) : ℕ → ℝ
  | 0 => U^10
  | n+1 => overhead M U n * U^1500 * (stepLoss ((4*M^2)^n) M:ℝ)^3

def loss (M U : ℝ) (n : ℕ) := overhead M U n * (cellBound (2*M):ℝ)

theorem stage_scaling {t U : ℝ} (ht : 0 < t) (hu : 0 < U) (M : ℝ) (n : ℕ) :
    stageSize M (t/U^1000) (t*U^500) (t*U^10) n = t * overhead M U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stageSize,ih,overhead]
    field_simp

variable {α : Type*} {F : Finset α} {f : α → RatGroup} {r M X : ℝ}

theorem loss_bound {N E U : ℝ} (hN : 0 < N) (hE : 0 < E) (hu : 0 < U) (n : ℕ) :
    powerSize M (N^2/E/U^1000) (N^2/E*U^500) (N/(E/(N*U^10))) n =
      N^2/E * loss M U n := by
  rw [powerSize,show N/(E/(N*U^10)) = N^2/E*U^10 by field_simp,
    stage_scaling (by positivity) hu,loss,mul_assoc]

theorem parameters (hN : 0 < size F) (hE : 0 < energy F (address r f)) (hx : 0 < X)
    (hp : X⁻¹*energy F (address r f)*size F^2 ≤ energy (F ×ˢ F) (paired r f)) :
    ∃ T : Thresholds F f r M, (charge M X^2020)⁻¹ * size F^2 ≤ T.P*T.a^2 ∧
      ∀ n, T.bound n = size F^2 / energy F (address r f) * loss M (charge M X) n := by
  let N := size F
  let E := energy F (address r f)
  let U := charge M X
  have hg : 262144 ≤ U := charge_ge _ hx.le
  have hu : 0 < U := by linarith
  have hL : 0 < (cellBound (2*M):ℝ) := by unfold cellBound; positivity
  have hK := Nat.cast_nonneg (α:=ℝ) (cellBound (4*M))
  have hW := Nat.cast_nonneg (α:=ℝ) (walkLoss M)
  have hR := Nat.cast_nonneg (α:=ℝ) (repLoss M)
  have hh : (cellBound (2*M):ℝ) ≤ U := by unfold U charge; linarith
  have hl : (cellBound (4*M):ℝ) ≤ U := by unfold U charge; linarith
  have hw : (walkLoss M:ℝ) ≤ U := by unfold U charge; linarith
  have hr : (repLoss M:ℝ) ≤ U := by unfold U charge; linarith
  have hq := inv_anti₀ hx (charge_X M X)
  have hs := retained_sum hg hN hE hL hh
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hE.le)
      (sq_nonneg (size F))).trans hp)
  have hn : 0 < N := hN
  have he : 0 < E := hE
  let T : Thresholds F f r M :=
    ⟨E/U^2,E/(N*U^10),E*U^10/N,(U^50)⁻¹,N^2/E/U^20,N^2/E*U^500,N^2/E/U^1000,
      (N^2/E)^2/U^2000,
      ⟨by positivity,by positivity,by positivity,by positivity,by positivity,
        (retained_many hg hN hE).trans hs,(retained_dense hg hN hE).trans hs,
        retained_compress hg hN hE hK hl hW hw⟩,
      by positivity,by positivity,by positivity,retained_cut hg hN hE,
      retained_popular hg hN hE hr⟩
  refine ⟨T,?_,loss_bound hN hE hu⟩
  change (U^2020)⁻¹*N^2 ≤ ((N^2/E)^2/U^2000)*(E/(N*U^10))^2
  field_simp
  exact le_rfl

theorem gate {A : Finset RatGroup} {p n d m : ℕ} {V : ℝ}
    (a : Place.Alphabet p n A) (hA : 9 ≤ A.card)
    (hd : 1 ≤ d) (hc : ∀ x ∈ A, Clears d x)
    (hV : 1 ≤ V) (hv : ∀ x ∈ symmetric A, mag (mat x) ≤ V)
    (hM : (2*V)^m ≤ M) (hr : 0 < r) (hx : 0 < X)
    (hp : X⁻¹*wordEnergy (symmetric A) m r * size (sample A m)^2 ≤
      energy (sample A m ×ˢ sample A m) (paired r List.prod)) :
    ∃ W : Walk, W.A = A ∧ W.d = d ∧ W.length = m ∧ W.V = V ∧
      W.H = 2*M^2 ∧ W.q = (charge M X^2020)⁻¹ ∧
      ∀ (k : ℕ) (v L : ℝ), Layers W k r v L →
        L ≤ (fraction (symmetric A) m r)⁻¹ * loss M (charge M X) k := by
  have hn := sym_pos a hA
  have hS : 0 < size (sample A m) := by rw [sample,size_words]; positivity
  obtain ⟨T,ht,hb⟩ := parameters (M:=M) (f:=product) hS (wordEnergy_pos hn m r) hx hp
  have he : size (sample A m)^2 = ((symmetric A).card:ℝ)^(2*m) := by
    rw [sample,size_words,←pow_mul,mul_comm m 2]
  rw [he] at ht
  obtain ⟨W,ha,hd,hw,hv,hm,hq,hu⟩ := obstruction a hA hd hc hV hv hM hr T ht
  refine ⟨W,ha,hd,hw,hv,hm,hq,?_⟩
  intro k v L h
  refine (hu _ _ _ h).trans_eq ?_
  rw [hb,he,fraction,inv_div]
  rfl

end Route.Flat
end
end
