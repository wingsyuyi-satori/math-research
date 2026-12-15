module

public import SpecMoves
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

-- Source module GrowthWindow
section

/-!
# The hypotheses for one finite comparison of quotient counts

Both counts will use the same alphabet, word length, and integral shell.
All estimates in this structure concern one sample space.
-/

noncomputable section
namespace Route.Growth

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Core Finset

structure Window (G : Subgroup Mat) (A : Finset Mat)
    (D n m j u : ℕ) (a ε : ℝ) : Prop where
  lo : 1 ≤ a
  hi : a ≤ 2
  digits : 10 ≤ u
  small : 100*u ≤ n
  terms : 3*n+1 ≤ 2^u
  disk : (2:ℕ)^40 * (compact 4).card ≤ 2^u
  error : ε*(n:ℝ) ≤ u
  proper : 1 < D
  code : Place.Code D A
  group : ∀ x ∈ A, x ∈ G
  words : ∀ i ≤ m, ∀ w ∈ Place.words A i, height w.prod ≤ 2^u
  half : 2*j ≤ m
  separated : 2^(32*u) ≤ A.card^j
  lower : E (a*n-u) ≤ (band G n).card
  upper : ∀ r : ℕ, ((ball G r).card:ℝ) ≤ (2:ℝ)^u*E (a*(r:ℝ))
  slab : Slab A ε n m

variable {G : Subgroup Mat} {A : Finset Mat} {n m j D u : ℕ} {a ε : ℝ}
  {q : ℚ} {T k R : ℕ}

theorem word_height {H : ℕ} (ha : ∀ g ∈ A, height g ≤ 2^H)
    (w : List Mat) (hw : Place.Letters A w) :
    height w.prod ≤ 2^((H+1)*w.length) := by
  induction w with
  | nil => simp [height]
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := Place.letters_cons.mp hw
    rw [List.prod_cons,List.length_cons]
    refine (height_mul _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha _ hx) (by norm_num))
      (ih hw) (height_nonneg _) (by positivity)).trans_eq ?_
    rw [Nat.mul_succ,pow_add,←pow_succ',mul_comm]

theorem Base.words (b : Base q T k D R A) (h : (heightCost q+1)*m ≤ u) :
    ∀ i ≤ m, ∀ w ∈ Place.words A i, height w.prod ≤ 2^u := by
  intro i hi w hw
  obtain ⟨hl,ha⟩ := Place.mem_words_letters.mp hw
  refine (word_height (fun _ hx => (b.member _ hx).2) w ha).trans
    (pow_le_pow_right₀ (by norm_num) ?_)
  rw [hl]
  exact (Nat.mul_le_mul_left _ hi).trans h

theorem Base.split_size (b : Base q T k D R A) (h : 32*u ≤ k*j) :
    2^(32*u) ≤ A.card^j := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left b.size _

theorem Base.quotient_upper (b : Base q T k D R A) (hR : R ≠ 0) (hm : 0 < m)
    (h : 2*k*(2*m) ≤ u*R) :
    count q (2*m*k) ≤ (A.card^m)^2 * 2^u := by
  by_contra! hgt
  refine (Nat.pow_lt_pow_left hgt hR).not_ge ((b.bound _ (by positivity)).trans ?_)
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
  exact Nat.mul_le_mul (by rw [show R*(2*m)=m*(2*R) by ring]) (Nat.pow_le_pow_right (by decide) h)

theorem Base.values (b : Base q T k D R A) (hR : R ≠ 0) (hm : 0 < m)
    (h : 2*k*(2*m) ≤ u*R) :
    (((retained (samples (Γ q) A n m) j).image value).card:ℝ) ≤
      ((A.card:ℝ)^m)^2 * E u := by
  have hsub : (retained (samples (Γ q) A n m) j).image value ⊆
      clearedLayer (Γ q) (common q (2*m*k)) := by
    intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    obtain ⟨hg,hc,hb⟩ := retained_value b.code (fun _ hx => (b.member _ hx).1) hr
    refine (mem_cleared (common_ne _ _)).mpr ⟨hg,?_,hb⟩
    rw [common_mul]
    exact ((exact_den _).2 _).mpr ((((exact_den _).2 _).mp hc).trans
      (pow_dvd_pow_of_dvd b.divides _))
  rw [←Enat]
  exact_mod_cast (card_le_card hsub).trans (b.quotient_upper hR hm h)

theorem Window.shell_upper (w : Window G A D n m j u a ε) :
    ((band G n).card:ℝ) ≤ E (a*n+3*u) := by
  have hsub : band G n ⊆ ball G (n+1) := by
    intro x hx
    obtain ⟨hx,hc,_,ht⟩ := mem_band.mp hx
    exact mem_ball.mpr ⟨hx,hc,ht.le⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((w.upper _).trans ?_)
  rw [Enat,Eprod]
  apply Emono
  push_cast
  have hu : (10:ℝ) ≤ u := by exact_mod_cast w.digits
  linarith [w.hi]

theorem Window.cells (w : Window G A D n m j u a ε) :
    (((samples G A n m).image cell).card:ℝ) ≤ E (2*n+6*u) := by
  have hc := cell_count (G:=G) (n:=n) w.digits (w.words m le_rfl)
  have hn : (2:ℝ)^(2*n+6*u) = E (2*n+6*u) := by rw [Enat,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  rw [←hn]
  exact_mod_cast hc

theorem Window.point_moves (w : Window G A D n m j u a ε)
    (z : Mat) (hz : stage z ≤ 2*n+4*u) :
    ((moves G A n m z).card:ℝ) ≤ (A.card:ℝ)^m *
      E ((a-2)*(stage z:ℝ)+50*u + min (a*n) (2*n-(stage z:ℝ))) :=
  move_bound w.lo w.hi w.digits w.small w.error w.upper w.disk (w.words m le_rfl) w.slab z hz

end Route.Growth
end
end

-- Source module SpecPrefix
section

/-!
# Occupancy with a prescribed initial word

Factor the shared prefix out of both samples. The suffix of the
fixed sample has bounded height, so the inverse of its product with
the fixed integral element has height at least 2^(n-u-1).
-/

noncomputable section
namespace Route.Growth

open Arch Core Finset
open scoped Classical

variable {G : Subgroup Mat} {A : Finset Mat} {n m u j : ℕ} {ε a : ℝ}

theorem drop_word {w : List Mat} (hw : w ∈ Place.words A m) (j : ℕ) :
    w.drop j ∈ Place.words A (m-j) := by
  obtain ⟨hl,hm⟩ := Place.mem_words.mp hw
  exact Place.mem_words.mpr ⟨by rw [List.length_drop,hl],fun _ h => hm _ (List.mem_of_mem_drop h)⟩

def restPoint (x : List Mat × Mat) (j : ℕ) := (x.1.drop j).prod*x.2

theorem prefix_factor (x : List Mat × Mat) (j : ℕ) :
    point x = (x.1.take j).prod * restPoint x j := by
  rw [point,restPoint,←mul_assoc,←List.prod_append,List.take_append_drop]

theorem prefix_height (hu : 10 ≤ u) (hn : 100*u ≤ n)
    {v k h : Mat} (hv : height v ≤ 2^u) (hk : Shell n k) (hh : Shell n h) :
    (2:ℚ)^n*2^n ≤ height (v*k)⁻¹ * height h * 2^(u+1) ∧
      height (v*k)⁻¹ * height h ≤ 4*2^(6*n) := by
  rw [height_inv]
  constructor
  · have he := height_mul v⁻¹ (v*k)
    rw [inv_mul_cancel_left,height_inv] at he
    have hl := hk.1.trans (he.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num))
        (height_nonneg _)))
    exact (mul_le_mul hl hh.1 (by positivity)
      (by have := height_nonneg (v*k); positivity)).trans_eq (by rw [pow_succ];ring)
  · have he := (height_mul v k).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hv (by norm_num)) hk.2.le (height_nonneg _) (by positivity))
    refine (mul_le_mul he hh.2.le (height_nonneg _) (by positivity)).trans ?_
    calc
      (2:ℚ)*2^u*2^(n+1)*2^(n+1) = 2^(1+u+(n+1)+(n+1)) := by simp only [pow_add,pow_one]
      _ ≤ 2^(6*n) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 4*2^(6*n) := le_mul_of_one_le_left (by positivity) (by norm_num)

def suffixes (A : Finset Mat) (l : ℕ) (U h : Mat) :=
  (Place.words A l).filter fun w => height (U*w.prod*h) ≤ 4

theorem prefix_slab (hu : 10 ≤ u) (hn : 100*u ≤ n) (he : ε*(n:ℝ) ≤ u)
    (hs : Slab A ε n m) {v k h : Mat} (hv : height v ≤ 2^u)
    (hk : Shell n k) (hh : Shell n h) (hj : 2*j ≤ m) :
    ((suffixes A (m-j) (v*k)⁻¹ h).card:ℝ) * ((2:ℝ)^n*2^n) ≤
      (A.card:ℝ)^(m-j) * (2:ℝ)^(4*u) := by
  obtain ⟨hl,hr⟩ := prefix_height hu hn hv hk hh
  have h₁ : (2:ℝ)^n * 2^n ≤ (height (v*k)⁻¹:ℝ) * (height h:ℝ) * 2^(u+1) := by
    exact_mod_cast hl
  have h₂ : ((suffixes A (m-j) (v*k)⁻¹ h).card:ℝ) * (height (v*k)⁻¹:ℝ) * (height h:ℝ) ≤
      (A.card:ℝ)^(m-j) * 4 * (2:ℝ)^u := by
    refine (hs (m-j) (by omega) (by omega) (v*k)⁻¹ h 4 (by norm_num) hr).trans ?_
    rw [Rat.cast_ofNat,←Real.rpow_natCast (2:ℝ) u]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
      (by positivity)
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
  calc
    _ = (A.card:ℝ)^(m-j) * 2^(2+u+(u+1)) := by simp only [pow_add,pow_one];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem prefix_cover (G : Subgroup Mat) (A : Finset Mat) (n m j : ℕ) (x : List Mat × Mat) :
    ((samples G A n m).filter fun y =>
        zone (point y) = zone (point x) ∧ y.1.take j = x.1.take j) ⊆
      (band G n).biUnion fun h =>
        (suffixes A (m-j) (restPoint x j)⁻¹ h).image (fun w => (x.1.take j ++ w,h)) := by
  intro y hy
  obtain ⟨hy,hz,he⟩ := mem_filter.mp hy
  obtain ⟨hw,hh⟩ := mem_product.mp hy
  refine mem_biUnion.mpr ⟨y.2,hh,mem_image.mpr ⟨y.1.drop j,mem_filter.mpr
    ⟨drop_word hw j,?_⟩,?_⟩⟩
  · have hb := box_iff.mp (zone_box hz)
    rw [prefix_factor x j,prefix_factor y j,he,mul_inv_rev,mul_assoc,inv_mul_cancel_left] at hb
    rw [mul_assoc]
    exact hb
  · rw [←he,List.take_append_drop]

theorem prefix_bound (hu : 10 ≤ u) (hn : 100*u ≤ n) (he : ε*(n:ℝ) ≤ u)
    (hb : ((band G n).card:ℝ) ≤ (2:ℝ)^(a*(n:ℝ)+3*(u:ℝ)))
    (hw : ∀ i ≤ m, ∀ w ∈ Place.words A i, height w.prod ≤ 2^u)
    (hs : Slab A ε n m) (x : List Mat × Mat) (hx : x ∈ samples G A n m)
    {j : ℕ} (hj : 2*j ≤ m) :
    (((samples G A n m).filter fun y =>
      zone (point y) = zone (point x) ∧ y.1.take j = x.1.take j).card:ℝ) ≤
        (A.card:ℝ)^(m-j) * (2:ℝ)^((a-2)*(n:ℝ)+7*(u:ℝ)) := by
  let S := (samples G A n m).filter fun y =>
    zone (point y) = zone (point x) ∧ y.1.take j = x.1.take j
  let F := suffixes A (m-j) (restPoint x j)⁻¹
  have hs₁ : (S.card:ℝ) ≤ ∑ h ∈ band G n, ((F h).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card (prefix_cover G A n m j x)).trans
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)))
  obtain ⟨hv,hk⟩ := mem_product.mp hx
  have hw' := hw (m-j) (by omega) _ (drop_word hv j)
  have hs₂ : (S.card:ℝ) * ((2:ℝ)^n*2^n) ≤
      ((band G n).card:ℝ) * ((A.card:ℝ)^(m-j) * (2:ℝ)^(4*u)) := by
    refine (mul_le_mul_of_nonneg_right hs₁ (by positivity)).trans ?_
    rw [sum_mul,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun _ hh => prefix_slab hu hn he hs hw'
      (mem_band.mp hk).2.2 (mem_band.mp hh).2.2 hj
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^n*2^n)
  refine hs₂.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_)
  rw [mul_left_comm, mul_assoc,←Real.rpow_natCast (2:ℝ) (4*u),←Real.rpow_natCast (2:ℝ) n]
  push_cast
  simp only [←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2
  ring

end Route.Growth
end
end

-- Source module GrowthLower
section

/-!
# Many pairs survive deletion of a shared prefix

A finite Cauchy inequality gives all equal-zone pairs. The slab
bound controls the number removed, with an explicit exponent gap.
-/

noncomputable section
namespace Route.Growth

open Arch Core Finset

variable {G : Subgroup Mat} {A : Finset Mat} {n m j D u : ℕ} {a ε : ℝ}

theorem samples_size (G : Subgroup Mat) (A : Finset Mat) (n m : ℕ) :
    ((samples G A n m).card:ℝ) = (A.card:ℝ)^m * (band G n).card := by
  rw [samples,card_product,Place.card_words,Nat.cast_mul,Nat.cast_pow]

theorem Window.full (w : Window G A D n m j u a ε) :
    ((A.card:ℝ)^m)^2 * E ((2*a-2)*n-8*u) ≤
      ((equalPairs (samples G A n m) cell).card:ℝ) := by
  apply le_of_mul_le_mul_left _ (Epos (2*n+6*u))
  calc
    _ = ((A.card:ℝ)^m * E (a*n-u))^2 := by
      rw [mul_left_comm,Eprod,mul_pow,Epow]
      push_cast
      rw [show 2*(n:ℝ)+6*u+((2*a-2)*n-8*u) = (a*n-u)*2 by ring]
    _ ≤ ((samples G A n m).card:ℝ)^2 := by
      rw [samples_size]
      exact pow_le_pow_left₀ (mul_nonneg (by positivity) (Epos _).le)
        (mul_le_mul_of_nonneg_left w.lower (by positivity)) _
    _ ≤ _ := (equal_lower _ _).trans (mul_le_mul_of_nonneg_right w.cells (by positivity))

theorem Window.occupancy (w : Window G A D n m j u a ε)
    (x : Sample) (hx : x ∈ samples G A n m) :
    (((samples G A n m).filter fun y => zone (point y) = zone (point x)).card:ℝ) ≤
      (A.card:ℝ)^m * E ((a-2)*n+7*u) := by
  have h := prefix_bound w.digits w.small w.error w.shell_upper w.words w.slab x hx
    (j:=0) (by omega)
  simpa only [List.take_zero,eq_self,and_true,tsub_zero,E] using h

theorem Window.prefix_loss (w : Window G A D n m j u a ε) :
    ((deleted (samples G A n m) j).card:ℝ) ≤
      ((A.card:ℝ)^m)^2 * E ((2*a-2)*n-9*u) := by
  have h := deleted_upper (samples G A n m) j (fun x hx =>
    prefix_bound w.digits w.small w.error w.shell_upper w.words w.slab x hx w.half)
  rw [samples_size] at h
  have hh : E (32*u) ≤ (A.card:ℝ)^j := by
    have h₁ : (2:ℝ)^(32*u) ≤ (A.card:ℝ)^j := by exact_mod_cast w.separated
    rw [Enat] at h₁
    push_cast at h₁
    exact h₁
  have hu : 0 ≤ (u:ℝ) := by positivity
  have hj : j ≤ m := by have := w.half;omega
  apply le_of_mul_le_mul_left _ (Epos (32*u))
  calc
    _ ≤ (A.card:ℝ)^j * ((A.card:ℝ)^m * E (a*n+3*u) *
        ((A.card:ℝ)^(m-j)*E ((a-2)*n+7*u))) := by
      refine mul_le_mul hh (h.trans ?_) (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w.shell_upper (by positivity))
        (mul_nonneg (by positivity) (Epos _).le)
    _ = ((A.card:ℝ)^m)^2 * (E (a*n+3*u)*E ((a-2)*n+7*u)) := by
      rw [show ((A.card:ℝ)^m)^2 = (A.card:ℝ)^m * ((A.card:ℝ)^j * (A.card:ℝ)^(m-j)) by
        rw [←pow_add,Nat.add_sub_of_le hj,sq]]
      ring
    _ ≤ _ := by
      rw [Eprod,mul_left_comm (E (32*u)),Eprod]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Emono
      linarith

theorem Window.retained_lower (w : Window G A D n m j u a ε) :
    ((A.card:ℝ)^m)^2 * E ((2*a-2)*n-9*u) ≤
      ((retained (samples G A n m) j).card:ℝ) := by
  let S := samples G A n m
  suffices h : ((A.card:ℝ)^m)^2 * E ((2*a-2)*n-9*u) + ((deleted S j).card:ℝ) ≤
      ((retained S j).card:ℝ) + ((deleted S j).card:ℝ) from le_of_add_le_add_right h
  rw [←split_pairs]
  refine le_trans (add_le_add (le_refl _) w.prefix_loss) ?_
  rw [←mul_add,Etwice]
  refine le_trans ?_ w.full
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Emono
  have hu : (10:ℝ) ≤ u := by exact_mod_cast w.digits
  linarith

end Route.Growth
end
end

-- Source module PlaceProfile
section

/-!
# The uniform deficit at the two endpoints of the multiplier profile

The first corner is at l = (2-a)n. Between that point and 2n the
slope is 2a-3. Beyond 2n it costs at most one per unit of excess.
-/

namespace Route.Growth

theorem profile {a n l d : ℝ} (ha : 1 ≤ a) (hb : a ≤ 2) (hn : 0 ≤ n)
    (hd : 0 ≤ d) (hl : l ≤ 2*n+d) :
    (a-2)*n + (2*a-2)*l + min (a*n) (2*n-l) ≤
      (4*a-4-min (2*(a-1)^2) (2-a))*n + d := by
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (2*(a-1)^2) (2-a)) hn
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (2*(a-1)^2) (2-a)) hn
  rcases le_total l ((2-a)*n) with h|h
  · have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*a-2 by linarith)
    linarith only [hs,h₁,hd,min_le_left (a*n) (2*n-l)]
  rcases le_total (2*a) 3 with hs|hs
  · have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 3-2*a by linarith)
    linarith only [ht,h₁,hd,min_le_right (a*n) (2*n-l)]
  have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*a-3 by linarith)
  have hu := mul_le_mul_of_nonneg_right (show 2*a-3 ≤ 1 by linarith) hd
  linarith only [ht,hu,h₂,min_le_right (a*n) (2*n-l)]

end Route.Growth
end

-- Source module PlaceMultiplierCount
section

/-!
# Uniform counts for the common left multiplier

All divisors of D and the size of the fixed set of primes are
charged once, outside the integral ball estimate.
-/

noncomputable section
namespace Route.Growth

open Claim.Greenberg Arch Core

variable {G : Subgroup Mat} {S : Finset ℕ} {s : ℤ}

theorem multiplier_count (hs : Place.Steps S s G) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (a : ℝ) (u d D l : ℕ), 1 ≤ a → a ≤ 2 → 10 ≤ u →
      (4:ℕ)^S.card ≤ 2^u → D ≠ 0 → D.primeFactors ⊆ S → D ≤ 2^d →
      (∀ r : ℕ, ((ball G r).card:ℝ) ≤ (2:ℝ)^u*(2:ℝ)^(a*(r:ℝ))) →
      ∀ A : Finset Mat, (∀ x ∈ A, x ∈ G ∧ Clears D x ∧ stage x = l) →
        (A.card:ℝ) ≤ (2:ℝ)^(a*(l:ℝ) + (C:ℝ)*d + 5*(u:ℝ)) := by
  obtain ⟨k,hk⟩ := Place.clears_card hs
  refine ⟨2+2*k,by omega,fun a u d D l _ ha hu hS hd hsub hD hb A hA => ?_⟩
  let r := 1+d*k+l
  have hm : A.card ≤ 4^S.card * D^2 * (ball G r).card := by
    apply hk D hd hsub (2^l)
    · intro x hx
      obtain ⟨hg,hc,he⟩ := hA x hx
      exact ⟨hg,hc,he ▸ stage_height x⟩
    intro x hx hc hh
    refine mem_ball.mpr ⟨hx,hc,hh.trans ?_⟩
    have ht : (D:ℚ) ≤ 2^d := by exact_mod_cast hD
    rw [show (2:ℚ)^r=2*(2^d)^k*2^l by unfold r;rw [pow_add,pow_add,pow_one,pow_mul]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ht _) (by norm_num)) (by positivity)
  have hf : (A.card:ℝ) ≤ 2^u*((2:ℝ)^d)^2*((ball G r).card:ℝ) := by
    exact_mod_cast hm.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul hS (Nat.pow_le_pow_left hD _)))
  refine hf.trans ((mul_le_mul_of_nonneg_left (hb r) (by positivity)).trans ?_)
  rw [←pow_mul,←pow_add,←Real.rpow_natCast,←Real.rpow_natCast (2:ℝ) u,
    ←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold r
  push_cast
  have ht : (10:ℝ) ≤ u := by exact_mod_cast hu
  linarith only [ht,mul_le_mul_of_nonneg_right ha
    (by positivity : (0:ℝ) ≤ 1+(d:ℝ)*k)]

end Route.Growth
end
end

-- Source module GrowthUpper
section

/-!
# The second moment of the retained quotient map

First fix a multiplier, then sum over multipliers with the same
dyadic height, then sum over the shells. The piecewise linear
profile gives a strictly positive deficit in the interior.
-/

noncomputable section
namespace Route.Growth

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Core Finset

variable {G : Subgroup Mat} {A : Finset Mat} {n m j D u C d : ℕ} {a ε : ℝ}

def fee (a : ℝ) (n u l : ℕ) :=
  (a-2)*n + (a-2)*l + min (a*n) (2*n-(l:ℝ)) + 57*u

def Allowance (G : Subgroup Mat) (D j u C d : ℕ) (a : ℝ) : Prop :=
  ∀ (l : ℕ) (V : Finset Mat),
    (∀ z ∈ V, z ∈ G ∧ Clears (D^(2*j)) z ∧ stage z = l) →
      (V.card:ℝ) ≤ E (a*l+(C:ℝ)*d+5*u)

theorem Window.one_multiplier (w : Window G A D n m j u a ε)
    (z : Mat) (hz : stage z ≤ 2*n+4*u) :
    ((copies (samples G A n m) j z).card:ℝ) ≤
      ((A.card:ℝ)^m)^2 * E (fee a n u (stage z)) := by
  refine (copies_upper w.code w.proper z w.occupancy).trans ?_
  refine (mul_le_mul_of_nonneg_right (w.point_moves z hz)
    (mul_nonneg (by positivity) (Epos _).le)).trans_eq ?_
  rw [mul_mul_mul_comm,←sq,Eprod]
  unfold fee
  congr 2
  ring

theorem fee_bound (ha : 1 ≤ a) (ha' : a ≤ 2) {l : ℕ} (hl : l ≤ 2*n+4*u) (C d : ℕ) :
    a*l+(C:ℝ)*d+5*u + fee a n u l ≤ (4*a-4-margin a)*n+(C:ℝ)*d+66*u := by
  have h : (l:ℝ) ≤ 2*n+4*u := by exact_mod_cast hl
  have hf := profile ha ha' (Nat.cast_nonneg n) (by positivity) h
  unfold fee margin
  linarith

theorem Window.one_stage (w : Window G A D n m j u a ε)
    (hcost : Allowance G D j u C d a) (l : ℕ) (hl : l ≤ 2*n+4*u)
    (V : Finset Mat) (hv : ∀ z ∈ V, z ∈ G ∧ Clears (D^(2*j)) z ∧ stage z = l) :
    (∑ z ∈ V, ((copies (samples G A n m) j z).card:ℝ)) ≤
      ((A.card:ℝ)^m)^2 * E ((4*a-4-margin a)*n+(C:ℝ)*d+66*u) := by
  calc
    _ ≤ ∑ _z ∈ V, ((A.card:ℝ)^m)^2 * E (fee a n u l) := by
      refine sum_le_sum fun z hz => ?_
      have he := (hv z hz).2.2
      rw [←he]
      exact w.one_multiplier z (he.le.trans hl)
    _ = (V.card:ℝ)*(((A.card:ℝ)^m)^2 * E (fee a n u l)) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ E (a*l+(C:ℝ)*d+5*u) * (((A.card:ℝ)^m)^2 * E (fee a n u l)) :=
      mul_le_mul_of_nonneg_right (hcost l V hv) (mul_nonneg (sq_nonneg _) (Epos _).le)
    _ ≤ _ := by
      rw [mul_left_comm,Eprod]
      exact mul_le_mul_of_nonneg_left (Emono (fee_bound w.lo w.hi hl C d)) (sq_nonneg _)

theorem Window.repeated (w : Window G A D n m j u a ε)
    (hcost : Allowance G D j u C d a) :
    ((repeats (samples G A n m) j).card:ℝ) ≤
      ((A.card:ℝ)^m)^2 * E ((4*a-4-margin a)*n+(C:ℝ)*d+67*u) := by
  let S := samples G A n m
  let P := repeats S j
  let U := P.image multiplier
  let L := range (2*n+4*u+1)
  have hstage (z) (hz : z ∈ U) : stage z ∈ L := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le
      (multiplier_stage w.digits (w.words m le_rfl) hr))
  have hL : (L.card:ℝ) ≤ E u := by
    have h : L.card ≤ 2^u := by
      unfold L
      rw [card_range]
      have := w.small
      exact le_trans (by omega) w.terms
    rw [←Enat]
    exact_mod_cast h
  have hm : j ≤ m := by have := w.half;omega
  rw [fibers_real P multiplier U (fun _ hr => mem_image_of_mem _ hr)]
  change (∑ z ∈ U, ((copies S j z).card:ℝ)) ≤ _
  rw [←sum_fiberwise_of_maps_to hstage]
  calc
    _ ≤ ∑ _l ∈ L, ((A.card:ℝ)^m)^2 * E ((4*a-4-margin a)*n+(C:ℝ)*d+66*u) := by
      refine sum_le_sum fun l hl => w.one_stage hcost l (Nat.le_of_lt_succ (mem_range.mp hl)) _ ?_
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_equalPairs.mp hr
      refine ⟨G.mul_mem (point_mem w.group (kept h₂).1.1)
        (G.inv_mem (point_mem w.group (kept h₁).1.1)),multiplier_clears w.code hm hr,he⟩
    _ = (L.card:ℝ)*(((A.card:ℝ)^m)^2 * E ((4*a-4-margin a)*n+(C:ℝ)*d+66*u)) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ E u * (((A.card:ℝ)^m)^2 * E ((4*a-4-margin a)*n+(C:ℝ)*d+66*u)) :=
      mul_le_mul_of_nonneg_right hL (mul_nonneg (sq_nonneg _) (Epos _).le)
    _ = _ := by
      rw [mul_left_comm,Eprod]
      congr 2
      ring

end Route.Growth
end
end

-- Source module GrowthCompare
section

/-!
# Comparing the two counts of quotient representations
-/

noncomputable section
namespace Route.Growth

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Core Finset

variable {G : Subgroup Mat} {A : Finset Mat} {n m j D u C d : ℕ} {a ε : ℝ}
  {q : ℚ} {T k R : ℕ}

theorem compare_exponents {M a n u c : ℝ} (hm : 0 < M)
    (h : (M^2 * E ((2*a-2)*n-9*u))^2 ≤
      (M^2 * E u) * (M^2 * E ((4*a-4-margin a)*n+c+67*u))) :
    margin a*n ≤ c + 86*u := by
  rw [mul_pow,mul_mul_mul_comm (M^2) (E u),←sq (M^2),Epow,Eprod] at h
  have he := Ele.mp (le_of_mul_le_mul_left h (by positivity))
  push_cast at he
  linarith

theorem Window.compare (w : Window G A D n m j u a ε)
    (hcost : Allowance G D j u C d a) (hA : 0 < A.card)
    (hv : (((retained (samples G A n m) j).image value).card:ℝ) ≤
      ((A.card:ℝ)^m)^2 * E u) :
    margin a*n ≤ (C:ℝ)*d + 86*u := by
  apply compare_exponents (M:=(A.card:ℝ)^m) (by positivity)
  calc
    _ ≤ ((retained (samples G A n m) j).card:ℝ)^2 :=
      pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (Epos _).le) w.retained_lower _
    _ ≤ _ := (equal_lower _ value).trans
      (mul_le_mul hv (w.repeated hcost) (Nat.cast_nonneg _)
        (mul_nonneg (sq_nonneg _) (Epos _).le))

def Counting (q : ℚ) (C : ℕ) : Prop :=
  ∀ (a : ℝ) (u d D l : ℕ), 1 ≤ a → a ≤ 2 → 10 ≤ u →
    (4:ℕ)^q.den.primeFactors.card ≤ 2^u → D ≠ 0 → D.primeFactors ⊆ q.den.primeFactors →
    D ≤ 2^d → (∀ r : ℕ, ((ball (Γ q) r).card:ℝ) ≤ (2:ℝ)^u*E (a*r)) →
    ∀ V : Finset Mat, (∀ z ∈ V, z ∈ Γ q ∧ Clears D z ∧ stage z = l) →
      (V.card:ℝ) ≤ E (a*l+(C:ℝ)*d+5*u)

theorem counting (q : ℚ) : ∃ C : ℕ, 1 ≤ C ∧ Counting q C :=
  multiplier_count (steps q)

theorem Counting.cost (hc : Counting q C) (b : Base q T k D R A)
    (w : Window (Γ q) A D n m j u a ε)
    (hS : 4^q.den.primeFactors.card ≤ 2^u) :
    Allowance (Γ q) D j u C (T*k*(2*j)) a := by
  have hd : (D^(2*j)).primeFactors ⊆ q.den.primeFactors := by
    by_cases he : 2*j = 0
    · simp [he]
    rw [Nat.primeFactors_pow _ he]
    exact b.prime_factors
  have hden : D^(2*j) ≤ 2^(T*k*(2*j)) := by
    rw [pow_mul (2:ℕ) (T*k)]
    exact Nat.pow_le_pow_left b.ceiling _
  intro l
  exact hc a u _ _ l w.lo w.hi w.digits hS (pow_ne_zero _ b.code.pos.ne') hd hden w.upper

theorem finite_contradiction (hc : Counting q C) (b : Base q T k D R A)
    (w : Window (Γ q) A D n m (cut k u) u a ε)
    (hS : 4^q.den.primeFactors.card ≤ 2^u)
    (hR : R ≠ 0) (hm : 0 < m) (hpow : 2*k*(2*m) ≤ u*R)
    {J : ℕ} (hp : Padding J n u) (hJ : 0 < J)
    (hj : k*cut k u ≤ 33*u)
    (hmarg : 4*(66*(C:ℝ)*T+100) < margin a*J) : False := by
  have hpos : 0 < A.card := (show 0 < 2^k by positivity).trans_le b.size
  have hn : 0 < n := by have := w.digits;have := w.small;omega
  have h := w.compare (hc.cost b w hS) hpos (b.values hR hm hpow)
  exact (no_room hp hn hJ hmarg (den_room hj)).not_ge h

end Route.Growth
end
end
