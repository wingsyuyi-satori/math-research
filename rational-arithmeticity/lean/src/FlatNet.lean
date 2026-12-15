module

public import FlatSample
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Choose

@[expose] public section

-- Source module FlatSuffix
section

/-!
# Conditioning on a suffix of an actual word

The numerator of the difference probability counts words, with all
multiplicities. The resulting set contains translated products.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise Classical
open Claim.Greenberg
open Route.Place (words symmetric mem_words_letters card_words sum_words_add)

variable {p n d j m : ℕ} {A : Finset RatGroup} {K : Set RatGroup}
  {r M q : ℝ} {w : List RatGroup}

def pairs (A : Finset RatGroup) (m : ℕ) (K : Set RatGroup) : ℝ :=
  ∑ u ∈ words A m, ∑ v ∈ words A m, if u.prod⁻¹*v.prod ∈ K then 1 else 0

def suffix (A : Finset RatGroup) (j : ℕ) (K : Set RatGroup) (g : RatGroup) :=
  (words A j).filter (fun w => g*w.prod ∈ K)

theorem pairs_eq (A : Finset RatGroup) (K : Set RatGroup) (hj : j ≤ m) :
    pairs A m K = ∑ u ∈ words A m, ∑ v ∈ words A (m-j),
      ((suffix A j K (u.prod⁻¹*v.prod)).card:ℝ) := by
  unfold pairs
  apply sum_congr rfl
  intro u _
  have he := sum_words_add A (m-j) j (fun v =>
    if u.prod⁻¹*v.prod ∈ K then (1:ℝ) else 0)
  rw [Nat.sub_add_cancel hj] at he
  rw [he]
  simp only [List.prod_append,←mul_assoc,sum_boole,suffix]

theorem sample_suffix (hA : 0 < A.card) (hj : j ≤ m)
    (hm : q*(A.card:ℝ)^(2*m) ≤ pairs A m K) :
    ∃ u ∈ words A m, ∃ v ∈ words A (m-j),
      q*(A.card:ℝ)^j ≤ (suffix A j K (u.prod⁻¹*v.prod)).card := by
  by_contra! hh
  have hn (k : ℕ) : (words A k).Nonempty :=
    card_pos.mp (by rw [card_words]; exact pow_pos hA _)
  have he := sum_lt_sum_of_nonempty (hn m) (fun u hu =>
    sum_lt_sum_of_nonempty (hn (m-j)) (hh u hu))
  rw [pairs_eq A K hj] at hm
  apply (hm.trans_lt he).not_ge
  simp only [sum_const,nsmul_eq_mul,card_words,Nat.cast_pow]
  rw [show 2*m = m+(m-j+j) by omega,pow_add,pow_add]
  ring_nf
  exact le_rfl

theorem word_mag (hM : 1 ≤ M) (hb : ∀ x ∈ A, mag (mat x) ≤ M)
    (hw : w ∈ words A n) : mag (mat w.prod) ≤ (2*M)^n := by
  obtain ⟨he,hl⟩ := mem_words_letters.mp hw
  have hh : w.prod ∈ (A : Set RatGroup)^n := by
    rw [←Finset.coe_pow,←he]
    exact hl.prod_mem
  exact mag_mat_pow hM hb hh

theorem offset_mag (hM : 1 ≤ M) (hb : ∀ x ∈ A, mag (mat x) ≤ M)
    {u v : List RatGroup} (hu : u ∈ words A m) (hv : v ∈ words A (m-j)) :
    mag (mat (u.prod⁻¹*v.prod)) ≤ (2*M)^(2*m+1) := by
  rw [mat_mul]
  apply le_trans (mag_mul _ _)
  rw [mag_inv]
  have h₁ := word_mag hM hb hu
  have h₂ := (word_mag hM hb hv).trans
    (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
  have h₃ := mul_le_mul h₁ h₂ (mag_nonneg _) ((mag_nonneg _).trans h₁)
  rw [show 2*m+1=m+m+1 by omega,pow_succ,pow_add]
  have hp := mul_nonneg ((mag_nonneg _).trans h₁) ((mag_nonneg _).trans h₁)
  linarith [mul_le_mul_of_nonneg_left hM hp]

theorem sym_pos (a : Place.Alphabet p n A) (hA : 9 ≤ A.card) :
    0 < (symmetric A).card := by
  rw [a.sym_card]
  have hp : 0 < A.card := by omega
  positivity

theorem suffix_orbit (a : Place.Alphabet p n A) (hA : 9 ≤ A.card)
    (hD : ∀ b ∈ A, Clears d b) (hj : j ≤ m)
    (hm : q*((symmetric A).card:ℝ)^(2*m) ≤ pairs (symmetric A) m K)
    (hq : 1 < (A.card:ℝ)^(2*j)*q) :
    ∃ D ⊆ K⁻¹*K, Alphabet D ∧ Moves D ∧
      ∀ g ∈ D, OnGrid (d^(16*j)) 1 (mat g) := by
  obtain ⟨u,_,v,_,hW⟩ := sample_suffix (sym_pos a hA) hj hm
  let g := u.prod⁻¹*v.prod
  let W := suffix (symmetric A) j K g
  have hs : W ⊆ words (symmetric A) j := filter_subset _ _
  have ha : 0 < ((symmetric A).card:ℝ) := by exact_mod_cast sym_pos a hA
  have he : ((symmetric A).card:ℝ)^j < ((A.card:ℝ)^2)^j*(W.card:ℝ) := by
    calc
      _ < (A.card:ℝ)^(2*j)*q*((symmetric A).card:ℝ)^j :=
        lt_mul_of_one_lt_left (pow_pos ha _) hq
      _ ≤ _ := by
        rw [mul_assoc,pow_mul]
        exact mul_le_mul_of_nonneg_left hW (by positivity)
  have hn : (symmetric A).card^j < (A.card^2)^j*W.card := by exact_mod_cast he
  have hw : W.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.mul_zero] at hn
    omega
  refine ⟨differenceSet W,?_,difference_alphabet hw,sample_moves a hA hs hn,
    difference_grid hD hs⟩
  rintro _ ⟨w,hw',w',hw'',rfl⟩
  have hu : g*w.prod ∈ K := (mem_filter.mp hw').2
  have hv : g*w'.prod ∈ K := (mem_filter.mp hw'').2
  exact Set.mem_mul.mpr ⟨(g*w.prod)⁻¹,by simpa using hu,_,hv,by
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]⟩

theorem suffix_packing (a : Place.Alphabet p n A) (hA : 9 ≤ A.card)
    (hD : ∀ b ∈ A, Clears d b) (hd : 1 ≤ d) (hj : j ≤ m)
    (hm : q*((symmetric A).card:ℝ)^(2*m) ≤ pairs (symmetric A) m K)
    (hM : 1 ≤ M) (hb : ∀ x ∈ symmetric A, mag (mat x) ≤ M)
    (hr : (d:ℝ)^(8*j)*(2*(2*M)^(2*m+1))*r ≤ 1) :
    ∃ B : Finset RatGroup, ↑B ⊆ K ∧ GroupSep B r ∧ (A.card:ℝ)^(2*j)*q ≤ (B.card:ℝ) := by
  obtain ⟨u,hu,v,hv,hW⟩ := sample_suffix (sym_pos a hA) hj hm
  let g := u.prod⁻¹*v.prod
  let W := suffix (symmetric A) j K g
  have hs : W ⊆ words (symmetric A) j := filter_subset _ _
  have ha : 0 < ((symmetric A).card:ℝ) := by exact_mod_cast sym_pos a hA
  have hp : 0 < M := by linarith
  refine ⟨translated g W,?_,sample_separated hD hd hs
    (offset_mag hM hb hu hv) (by positivity) hr,?_⟩
  · intro b hb'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb'
    exact (mem_filter.mp hz).2
  · have hc : ((A.card:ℝ)^2)^j*(W.card:ℝ) ≤
        ((symmetric A).card:ℝ)^j*((translated g W).card:ℝ) := by
      exact_mod_cast sample_count a hA hs g
    apply le_of_mul_le_mul_left _ (pow_pos ha j)
    apply le_trans _ hc
    rw [pow_mul]
    linarith [mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ ((A.card:ℝ)^2)^j)]

end Route.Flat
end
end

-- Source module FlatIncidence
section

/-!
# Averaging a finite family of scalar projections

If two distinct inputs collide for at most one index, one projection
retains at least half the inputs with all the prescribed separations.
-/

noncomputable section
namespace Route.Flat

open Finset

variable {α β : Type*}

theorem sparse_index {E : Finset α} {J : Finset β}
    (hE : 0 < E.card) (hJ : J.card = 2 * E.card)
    (bad : β → α × α → Prop) [∀ j, DecidablePred (bad j)]
    (h : ∀ p ∈ E ×ˢ E, ∀ j ∈ J, ∀ k ∈ J, bad j p → bad k p → j = k) :
    ∃ j ∈ J, 2 * ((E ×ˢ E).filter (bad j)).card ≤ E.card := by
  classical
  have hub : ∑ j ∈ J, ((E ×ˢ E).filter (bad j)).card ≤ E.card * E.card := by
    calc
      _ = ∑ j ∈ J, ∑ p ∈ E ×ˢ E, if bad j p then (1:ℕ) else 0 := by
        simp only [sum_boole, Nat.cast_id]
      _ = ∑ p ∈ E ×ˢ E, ∑ j ∈ J, if bad j p then (1:ℕ) else 0 := sum_comm
      _ ≤ ∑ _p ∈ E ×ˢ E, (1:ℕ) := by
        apply sum_le_sum
        intro p hp
        rw [sum_boole,Nat.cast_id]
        apply card_le_one.mpr
        intro j hj k hk
        exact h p hp j (mem_filter.mp hj).1 k (mem_filter.mp hk).1
          (mem_filter.mp hj).2 (mem_filter.mp hk).2
      _ = _ := by simp
  by_contra! he
  have hne : J.Nonempty := card_pos.mp (by omega)
  have hs := sum_lt_sum_of_nonempty hne he
  rw [sum_const,smul_eq_mul,hJ,←mul_sum,mul_assoc] at hs
  exact hs.not_ge (Nat.mul_le_mul_left _ hub)

theorem projection_pack [DecidableEq α] {E : Finset α} {J : Finset β}
    {A : Finset ℝ} {r M : ℝ} (hr : 0 < r)
    (hE : 0 < E.card) (hJ : J.card = 2 * E.card) (hM : 2*M ≤ (E.card : ℝ))
    (f : β → α → ℝ) (hc : ∀ j ∈ J, ∀ x ∈ E, f j x ∈ A)
    (hu : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ j ∈ J, ∀ k ∈ J,
      |f j x - f j y| < r → |f k x - f k y| < r → j = k) :
    Pack A r M := by
  classical
  let bad := fun (j : β) (p : α × α) => p.1 ≠ p.2 ∧ |f j p.1 - f j p.2| < r
  obtain ⟨j,hj,hs⟩ := sparse_index hE hJ bad (by
    intro p hp j hj k hk h₁ h₂
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact hu _ hx _ hy h₁.1 _ hj _ hk h₁.2 h₂.2)
  let B := (E ×ˢ E).filter (bad j)
  let W := E \ B.image Prod.fst
  have hw : W ⊆ E := sdiff_subset
  refine sep_image_pack (F:=W) (f j) (fun x hx => hc j hj x (hw hx)) hr ?_ ?_
  · intro x hx y hy hne
    by_contra! hlt
    have hb : (x,y) ∈ B :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hw hx,hw hy⟩,hne,hlt⟩
    exact (mem_sdiff.mp hx).2 (mem_image_of_mem Prod.fst hb)
  · have hb : B.image Prod.fst ⊆ E := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (mem_filter.mp hp).1).1
    have h₁ : (B.image Prod.fst).card ≤ B.card := card_image_le
    have h₂ : W.card = E.card - (B.image Prod.fst).card := card_sdiff_of_subset hb
    change 2*B.card ≤ E.card at hs
    have h₃ : (E.card : ℝ) ≤ 2*(W.card : ℝ) := by
      exact_mod_cast (show E.card ≤ 2*W.card by omega)
    linarith

end Route.Flat
end
end

-- Source module FlatNet
section

/-!
# Scalar projection when the quotient directions form a net

Only a finite evenly spaced list of directions is tested. Separated
second coordinates ensure that any given pair collides at most once.
-/

noncomputable section
namespace Route.Flat

open Finset

variable {P : Budget} {A : Finset ℝ}

theorem Budget.net_error (P : Budget) :
    P.r^(P.T-P.a) + 2*P.x*P.r^(P.T-5*P.a) ≤ P.r^(P.T-6*P.a)/4 := by
  have ht := P.st
  have ha := P.sa
  have h₁ := P.drop (show P.T-6*P.a < P.T-P.a by omega)
  have h₂ := P.drop (show P.T-6*P.a < P.T-5*P.a-1 by omega)
  have h₃ : P.x*P.r^(P.T-5*P.a) = P.r^(P.T-5*P.a-1) := by
    have h := P.shift (P.T-5*P.a-1)
    rw [show P.T-5*P.a-1+1 = P.T-5*P.a by omega] at h
    exact h
  linarith [congrArg (2*·) h₃, P.pos (P.T-6*P.a)]

theorem scalar_collision {t n d x y z w : ℝ}
    (hden : P.r^P.a ≤ |d|) (hdir : |t-n/d| < P.r^(P.T-5*P.a))
    (hy : |y| ≤ P.x) (hw : |w| ≤ P.x)
    (h : |(d*x+n*y) - (d*z+n*w)| < P.r^P.T) :
    |(x-z)+t*(y-w)| ≤ P.r^(P.T-6*P.a)/4 := by
  have hd : d ≠ 0 := abs_pos.mp ((P.pos _).trans_le hden)
  have h₁ : |(x-z)+n/d*(y-w)| ≤ P.r^(P.T-P.a) := by
    apply le_of_mul_le_mul_left _ (P.pos P.a)
    calc
      _ ≤ |d| * |(x-z)+n/d*(y-w)| := mul_le_mul_of_nonneg_right hden (abs_nonneg _)
      _ = |(d*x+n*y) - (d*z+n*w)| := by
        rw [←abs_mul,mul_add,←mul_assoc d (n/d),mul_div_cancel₀ n hd]
        congr 1
        ring
      _ ≤ _ := by
        rw [←pow_add,Nat.add_sub_of_le (show P.a ≤ P.T by have := P.st; omega)]
        exact h.le
  have h₂ := mul_le_mul hdir.le ((abs_sub y w).trans
    (show |y|+|w| ≤ 2*P.x by linarith)) (abs_nonneg _) (P.pos _).le
  rw [←abs_mul] at h₂
  calc
    _ = |((x-z)+n/d*(y-w)) + ((t-n/d)*(y-w))| := by ring_nf
    _ ≤ _ := by
      apply le_trans (abs_add_le _ _)
      apply le_trans (add_le_add h₁ h₂)
      rw [mul_comm _ (2*P.x)]
      exact P.net_error

theorem different_directions {x y z w t u : ℝ}
    (hp : x ≠ z ∨ y ≠ w)
    (hx : x ≠ z → P.r^(P.T-6*P.a) ≤ |x-z|)
    (hy : y ≠ w → P.r^P.b ≤ |y-w|)
    (ht : |(x-z)+t*(y-w)| ≤ P.r^(P.T-6*P.a)/4)
    (hu : |(x-z)+u*(y-w)| ≤ P.r^(P.T-6*P.a)/4) :
    |t-u| < P.r^(P.T-6*P.a-P.b) := by
  have hpos := P.pos (P.T-6*P.a)
  have hn : y ≠ w := by
    intro he
    rw [he,sub_self,mul_zero,add_zero] at ht
    linarith [hx (hp.resolve_right (not_not.mpr he))]
  by_contra! htu
  have hl := mul_le_mul htu (hy hn) (P.pos _).le (abs_nonneg _)
  rw [←abs_mul,←pow_add,Nat.sub_add_cancel (show P.b ≤ P.T-6*P.a by
    have := P.st; omega)] at hl
  have hub : |(t-u)*(y-w)| ≤ P.r^(P.T-6*P.a)/4 + P.r^(P.T-6*P.a)/4 := by
    rw [show (t-u)*(y-w) = ((x-z)+t*(y-w)) - ((x-z)+u*(y-w)) by ring]
    exact (abs_sub _ _).trans (add_le_add ht hu)
  linarith

theorem grid_strict {j k : ℕ} {r : ℝ} (hr : 0 < r)
    (h : |(j:ℝ)*r - (k:ℝ)*r| < r) : j = k := by
  have he := abs_lt.mp h
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have ht : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j + 1 ≤ k from hlt)
    linarith [mul_le_mul_of_nonneg_right ht hr.le]
  · exact heq
  · have ht : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k + 1 ≤ j from hgt)
    linarith [mul_le_mul_of_nonneg_right ht hr.le]

theorem Budget.net_sample_size (P : Budget) :
    ∃ M : ℕ, 0 < M ∧ 2*(P.x*P.y^P.T) ≤ (M:ℝ) ∧
      (M:ℝ) ≤ 3*P.x*P.y^P.T := by
  have h₁ : 1 ≤ P.x*P.y^P.T :=
    one_le_mul_of_one_le_of_one_le (by linarith [P.hx]) (one_le_pow₀ P.hy)
  let M := ⌈2*(P.x*P.y^P.T)⌉₊
  have h₂ : 2*(P.x*P.y^P.T) ≤ (M:ℝ) := Nat.le_ceil _
  refine ⟨M,?_,h₂,?_⟩
  · exact_mod_cast (show (0:ℝ) < M by linarith)
  · have h₃ : (M:ℝ) < 2*(P.x*P.y^P.T)+1 := Nat.ceil_lt_add_one (by linarith)
    linarith

theorem net_grid {M : ℕ} (hm : (M:ℝ) ≤ 3*P.x*P.y^P.T)
    (h : Net P A) (j : ℕ) (hj : j ∈ range (2*M)) :
    ∃ n d : ℝ, n ∈ diffs A ∧ d ∈ diffs A ∧ P.r^P.a ≤ |d| ∧
      |(j:ℝ)*P.r^(P.T-6*P.a-P.b)-n/d| < P.r^(P.T-5*P.a) := by
  have hj₁ : (j:ℝ) < 2*M := by exact_mod_cast mem_range.mp hj
  have hj₂ : (j:ℝ)*P.r^(P.T-6*P.a-P.b) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ) ≤ 6*P.x*P.y^P.T)
      (P.pos _).le) P.mesh
  obtain ⟨q,hq,hdir⟩ := h _ (mul_nonneg (Nat.cast_nonneg _) (P.pos _).le) hj₂
  obtain ⟨n,hn,d,hd,hden,rfl⟩ := slope_rep hq
  exact ⟨n,d,hn,hd,hden,hdir⟩

theorem net_pack (S : Seed P A) (h : Net P A) :
    Pack (expr A 3) (P.r^P.T) (P.x*P.y^P.T) := by
  obtain ⟨M,hM,hm₁,hm₂⟩ := P.net_sample_size
  obtain ⟨X,hX,sX,nX⟩ := S.sep (P.T-6*P.a) (Nat.sub_le _ _)
  obtain ⟨Y,hY,sY,nY⟩ := S.sep P.b (by have := P.st; omega)
  have hcard : M ≤ (X ×ˢ Y).card := by
    rw [card_product]
    have h₁ : (M:ℝ) ≤ X.card * (Y.card:ℝ) :=
      (hm₂.trans P.pair).trans (mul_le_mul nX nY (pow_pos P.ypos _).le
        (Nat.cast_nonneg _))
    exact_mod_cast h₁
  obtain ⟨E,hE,hc⟩ := exists_subset_card_eq hcard
  let J := range (2*M)
  choose! n d hgrid using net_grid hm₂ h
  let f := fun (j : ℕ) (w : ℝ × ℝ) => d j*w.1 + n j*w.2
  refine projection_pack (J:=J) (E:=E) (P.pos _) (by rwa [hc]) (by rw [hc, card_range])
    (by rwa [hc]) f ?_ ?_
  · intro j hj w hw
    obtain ⟨hn,hd,_,_⟩ := hgrid j hj
    obtain ⟨hw₁,hw₂⟩ := mem_product.mp (hE hw)
    exact add_expr (mul_expr (difference hd) (from_base (hX hw₁) 1))
      (mul_expr (difference hn) (from_base (hY hw₂) 1))
  · rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw hp j hj k hk hj₁ hk₁
    obtain ⟨hx,hy⟩ := mem_product.mp (hE hxy)
    obtain ⟨hz,hw⟩ := mem_product.mp (hE hzw)
    obtain ⟨_,_,hdj,hnj⟩ := hgrid j hj
    obtain ⟨_,_,hdk,hnk⟩ := hgrid k hk
    have hj₂ := scalar_collision (x:=x) (z:=z) hdj hnj (S.box y (hY hy))
      (S.box w (hY hw)) hj₁
    have hk₂ := scalar_collision (x:=x) (z:=z) hdk hnk (S.box y (hY hy))
      (S.box w (hY hw)) hk₁
    have hor : x ≠ z ∨ y ≠ w := by
      by_contra! hboth
      exact hp (Prod.ext hboth.1 hboth.2)
    exact grid_strict (P.pos _) (different_directions hor (sX x hx z hz)
      (sY y hy w hw) hj₂ hk₂)

end Route.Flat
end
end

-- Source module FlatOffset
section

/-!
# A realizable offset into a gap of quotient directions

A scalar difference on the a-th grid gives all the needed offsets via
an initial segment of its powers.
-/

noncomputable section
namespace Route.Flat

open Finset

variable {P : Budget} {A : Finset ℝ}

theorem Budget.cells (P : Budget) :
    (⌊2*P.x^2⌋₊ : ℝ)+1 < P.y^P.a := by
  have h₁ : (⌊2*P.x^2⌋₊ : ℝ) ≤ 2*P.x^2 := Nat.floor_le (by positivity)
  have h₂ := pow_le_pow_right₀ (show 1 ≤ P.x by linarith [P.hx])
    (show 3 ≤ (4:ℕ) by decide)
  have h₃ : 2*P.x^2+1 < P.x^3 := by
    nlinarith [P.hx, mul_le_mul_of_nonneg_right P.hx (sq_nonneg P.x)]
  exact (lt_of_le_of_lt (add_le_add_left h₁ 1) h₃).trans_le
    ((h₂.trans P.grow).trans (pow_le_pow_right₀ P.hy (Nat.sub_le _ _)))

theorem small_difference (S : Seed P A) :
    ∃ h ∈ diffs A, P.r^P.a ≤ h ∧ h ≤ P.r := by
  obtain ⟨X,hX,sX,nX⟩ := S.sep P.a (by have := P.st; omega)
  let f := fun x : ℝ => P.x*(x+P.x)
  let F := fun x : ℝ => ⌊f x⌋₊
  have hf : ∀ x ∈ X, 0 ≤ f x ∧ f x ≤ 2*P.x^2 := by
    intro x hx
    obtain ⟨hl,hu⟩ := abs_le.mp (S.box x (hX hx))
    exact ⟨mul_nonneg P.xpos.le (by linarith),by
      dsimp [f]
      nlinarith [mul_le_mul_of_nonneg_left hu P.xpos.le]⟩
  have hm : Set.MapsTo F ↑X ↑(range (⌊2*P.x^2⌋₊+1)) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hf x hx).2))
  have hc : (range (⌊2*P.x^2⌋₊+1)).card < X.card := by
    rw [card_range]
    exact_mod_cast P.cells.trans_le nX
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  have hbound : |f x - f y| < 1 := by
    have hx₁ : (F x:ℝ) ≤ f x := Nat.floor_le (hf x hx).1
    have hx₂ : f x < (F x:ℝ) + 1 := Nat.lt_floor_add_one _
    have hy₁ : (F y:ℝ) ≤ f y := Nat.floor_le (hf y hy).1
    have hy₂ : f y < (F y:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [he] at hx₁ hx₂
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨|x-y|,?_,sX x hx y hy hne,?_⟩
  · rcases le_total 0 (x-y) with h | h
    · rw [abs_of_nonneg h]
      exact mem_image₂.mpr ⟨x,hX hx,y,hX hy,rfl⟩
    · rw [abs_of_nonpos h,neg_sub]
      exact mem_image₂.mpr ⟨y,hX hy,x,hX hx,rfl⟩
  · apply le_of_mul_le_mul_left _ P.xpos
    rw [mul_comm _ P.r,P.inv,←abs_of_pos P.xpos,←abs_mul]
    exact le_trans (le_of_eq (congrArg abs (show P.x*(x-y) = f x-f y by dsimp [f]; ring)))
      hbound.le

theorem small_offset (S : Seed P A) :
    ∃ s ∈ expr A (P.T+1), P.r^(P.T-3*P.a) ≤ s ∧ 2*s ≤ P.r^(P.T-5*P.a) := by
  obtain ⟨h,hh,h₁,h₂⟩ := small_difference S
  have hpos : 0 < h := (P.pos _).trans_le h₁
  have hmax : h^P.T ≤ P.r^(P.T-4*P.a) :=
    (pow_le_pow_left₀ hpos.le h₂ _).trans (P.desc (Nat.sub_le _ _))
  have H : ∃ j : ℕ, h^j ≤ P.r^(P.T-4*P.a) := ⟨_,hmax⟩
  have hsmall := Nat.find_spec H
  have hbudget := Nat.find_min' H hmax
  have ht := P.st
  have ha := P.sa
  have hp : 0 < Nat.find H := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero,pow_zero] at hsmall
    have hb := P.drop (show 0 < P.T-4*P.a by omega)
    rw [pow_zero] at hb
    linarith
  refine ⟨h^(Nat.find H),expr_mono (by omega : 1 + Nat.find H ≤ P.T+1)
    (pow_expr S.one (difference hh) _),?_,?_⟩
  · have hprev : P.r^(P.T-4*P.a) < h^(Nat.find H - 1) :=
      lt_of_not_ge (Nat.find_min H (by omega))
    have hm := mul_le_mul hprev.le h₁ (P.pos _).le (pow_pos hpos _).le
    rw [←pow_add,show P.T-4*P.a+P.a = P.T-3*P.a by omega,←pow_succ,
        Nat.sub_add_cancel hp] at hm
    exact hm
  · linarith [P.drop (show P.T-5*P.a < P.T-4*P.a by omega), P.pos (P.T-4*P.a)]

theorem gap_direction (S : Seed P A) (h : ¬ Net P A) :
    ∃ n ∈ diffs A, ∃ d ∈ diffs A, P.r^P.a ≤ |d| ∧
      ∃ s ∈ expr A (P.T+1), 0 ≤ n/d+s ∧ n/d+s ≤ 1 ∧
        ∀ q ∈ slopes P A, P.r^(P.T-3*P.a) ≤ |n/d+s-q| := by
  unfold Net at h
  push Not at h
  obtain ⟨t,ht₀,ht₁,hfar⟩ := h
  let D := (slopes P A).filter (· ≤ t)
  have h₀ : 0 ∈ D := mem_filter.mpr ⟨slope_zero S,ht₀⟩
  have hD : D.Nonempty := ⟨0,h₀⟩
  obtain ⟨hq,hqt⟩ := mem_filter.mp (show D.max' hD ∈ D from max'_mem D hD)
  have hq₀ := le_max' D 0 h₀
  obtain ⟨n,hn,d,hd,hden,heq⟩ := slope_rep hq
  obtain ⟨s,hs,hs₁,hs₂⟩ := small_offset S
  have hs₃ := hfar _ hq
  rw [abs_of_nonneg (sub_nonneg.mpr hqt)] at hs₃
  have hs₄ := (P.pos _).trans_le hs₁
  refine ⟨n,hn,d,hd,hden,s,hs,?_,?_,?_⟩
  · rw [heq]
    linarith
  · rw [heq]
    linarith
  · intro q hq'
    rw [heq]
    rcases le_total q t with h' | h'
    · exact le_trans (by linarith [le_max' D q (mem_filter.mpr ⟨hq',h'⟩)] :
        P.r^(P.T-3*P.a) ≤ D.max' hD + s - q) (le_abs_self _)
    · exact le_trans (by linarith : P.r^(P.T-3*P.a) ≤ -(D.max' hD + s - q))
        (neg_le_abs _)

end Route.Flat
end
end

-- Source module FlatGap
section

/-!
# Separation and counting in a gap of directions

For a denominator d of size r^i we work at resolution r^(T-i) in the
first coordinate. A third coordinate at resolution r^(i-6) restores the
loss in the resulting count.
-/

noncomputable section
namespace Route.Flat

open Finset

variable {P : Budget} {A X Y Z : Finset ℝ} {d t x y z w : ℝ} {i : ℕ}

theorem denominator_size (S : Seed P A) (hd : d ∈ diffs A)
    (hden : P.r^P.a ≤ |d|) :
    ∃ i ≤ P.a, P.r^i ≤ |d| ∧ |d| * P.r^2 ≤ P.r^i := by
  have H : ∃ i : ℕ, P.r^i ≤ |d| := ⟨P.a,hden⟩
  refine ⟨Nat.find H,Nat.find_min' H hden,Nat.find_spec H,?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find H) with he | hp
  · rw [he,pow_zero]
    calc
      _ ≤ (2*P.x)*P.r^2 := mul_le_mul_of_nonneg_right (seed_delta S hd) (sq_nonneg _)
      _ = 2*(P.r*P.x)*P.r := by ring
      _ ≤ _ := by rw [P.inv]; linarith [P.thin,P.hr]
  · have hprev : |d| < P.r^(Nat.find H - 1) :=
      lt_of_not_ge (Nat.find_min H (by omega))
    calc
      _ ≤ P.r^(Nat.find H - 1)*P.r^2 :=
        mul_le_mul_of_nonneg_right hprev.le (sq_nonneg _)
      _ ≤ _ := by rw [←pow_add]; exact P.desc (by omega)

def gapValue (d t x y : ℝ) := d*(x+t*y)

theorem gap_small (hsize : |d| * P.r^2 ≤ P.r^i) (hi : 6 ≤ i)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hx : |x| ≤ P.x) (hy : |y| ≤ P.x) :
    4*|gapValue d t x y| ≤ P.r^(i-6) := by
  have ht' : |t*y| ≤ P.x := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hy
  have hv : |gapValue d t x y| * P.r^3 ≤ 2*P.r^i := by
    rw [gapValue,abs_mul]
    calc
      _ ≤ |d| * (2*P.x)*P.r^3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((abs_add_le x _).trans (by linarith))
          (abs_nonneg _)) (P.pos _).le
      _ = 2*(|d| * P.r^2)*(P.r*P.x) := by ring
      _ ≤ _ := by rw [P.inv,mul_one]; linarith
  apply le_of_mul_le_mul_right _ (P.pos 3)
  rw [←pow_add]
  linarith [P.drop (show i-6+3 < i by omega),P.pos i]

theorem gap_sep (hi : i ≤ P.a) (hd : P.r^i ≤ |d|)
    (hfar : ∀ q ∈ slopes P A, P.r^(P.T-3*P.a) ≤ |t-q|)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (hu : x ≠ z → P.r^(P.T-i) ≤ |x-z|)
    (hv : y ≠ w → P.r^P.a ≤ |y-w|)
    (hne : x ≠ z ∨ y ≠ w) :
    P.r^P.T ≤ |gapValue d t x y - gapValue d t z w| := by
  have ht := P.st
  by_cases he : y = w
  · have hx' := hu (hne.resolve_right (not_not.mpr he))
    rw [he,gapValue,gapValue,←mul_sub,add_sub_add_right_eq_sub,abs_mul]
    have hm := mul_le_mul hd hx' (P.pos _).le (abs_nonneg _)
    rw [←pow_add,Nat.add_sub_of_le (by omega : i ≤ P.T)] at hm
    exact hm
  · have hden := hv he
    have hne' : y-w ≠ 0 := abs_pos.mp ((P.pos _).trans_le hden)
    have hq : (z-x)/(y-w) ∈ slopes P A :=
      mem_image₂.mpr ⟨_,mem_image₂.mpr ⟨z,hz,x,hx,rfl⟩,_,
        mem_filter.mpr ⟨mem_image₂.mpr ⟨y,hy,w,hw,rfl⟩,hden⟩,rfl⟩
    have hq' := hfar _ hq
    have heq : gapValue d t x y - gapValue d t z w = d*((t-(z-x)/(y-w))*(y-w)) := by
      rw [gapValue,gapValue,sub_mul,div_mul_cancel₀ _ hne']
      ring
    rw [heq,abs_mul,abs_mul]
    calc
      _ ≤ P.r^P.a*(P.r^(P.T-3*P.a)*P.r^P.a) := by
        rw [←pow_add,←pow_add]
        exact P.desc (by omega)
      _ ≤ _ := mul_le_mul ((P.desc hi).trans hd)
        (mul_le_mul hq' hden (P.pos _).le (abs_nonneg _))
        (mul_nonneg (P.pos _).le (P.pos _).le) (abs_nonneg _)

theorem translated_gap_sep {a b u v : ℝ} (hi : i ≤ P.a)
    (ha : 4*|a| ≤ P.r^(i-6)) (hb : 4*|b| ≤ P.r^(i-6))
    (h : P.r^(i-6) ≤ |u-v|) :
    P.r^P.T ≤ |a+u - (b+v)| := by
  have hd : |u-v| ≤ |a+u-(b+v)| + (|a|+|b|) := by
    calc
      _ = |(a+u-(b+v)) - (a-b)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
  have ht := P.st
  have hpos := P.pos P.T
  linarith [P.drop (show i-6 < P.T by omega)]

theorem gap_count (P : Budget) (hi : i ≤ P.a) :
    P.x*P.y^P.T ≤ P.y^(P.T-i) * P.y^P.a * P.y^(i-6) := by
  have ht := P.st
  have ha := P.sa
  have hl : P.x ≤ P.x^4 := by
    simpa only [pow_one] using (pow_le_pow_right₀
      (show 1 ≤ P.x by linarith [P.hx]) (show 1 ≤ (4:ℕ) by decide))
  calc
    _ ≤ P.y^(P.a-6)*P.y^P.T :=
      mul_le_mul_of_nonneg_right (hl.trans P.grow) (pow_pos P.ypos _).le
    _ ≤ _ := by rw [←pow_add,←pow_add,←pow_add]; exact pow_le_pow_right₀ P.hy (by omega)

end Route.Flat
end
end
