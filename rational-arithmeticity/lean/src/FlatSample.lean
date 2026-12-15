module

public import PlaceWords
public import FlatCells
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer

@[expose] public section

-- Source module PlaceBatch
section

/-!
# Polynomial losses vanish on repeated blocks

All estimates use natural numbers. A single Bernoulli inequality
suffices for the extraction of the exponential base.
-/

noncomputable section

namespace Route.Place

open Claim.IV Finset

theorem bernoulli_nat {a b : ℕ} (hb : 0 < b) (ha : b < a) (k : ℕ) :
    (k+1)*b^k ≤ b*a^k := by
  induction k with
  | zero => simpa using (show 1 ≤ b from hb)
  | succ k ih =>
    calc
      _ = (k+1)*b^k*b + b*b^k := by ring
      _ ≤ b*a^k*b + b*a^k := Nat.add_le_add (Nat.mul_le_mul_right _ ih)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha.le _))
      _ = b*a^k*(b+1) := by ring
      _ ≤ b*a^k*a := Nat.mul_le_mul_left _ ha
      _ = _ := by ring

theorem remove_polynomial {a b d : ℕ} (h : ∀ k : ℕ, a^k ≤ (k+1)^d*b^k) : a ≤ b := by
  by_contra! ha
  by_cases hb : b = 0
  · have hh := h 1
    simp [hb] at hh
    omega
  have hb' := Nat.pos_of_ne_zero hb
  let k := b^(d+1)*(d+1)^d
  have he : (k+1)^(d+1) * b^(k*(d+1)) ≤ k * (k+1)^d * b^(k*(d+1)) := by
    calc
      _ = ((k+1)*b^k)^(d+1) := by rw [mul_pow,←pow_mul]
      _ ≤ (b*a^k)^(d+1) := Nat.pow_le_pow_left (bernoulli_nat hb' ha k) _
      _ = b^(d+1)*a^(k*(d+1)) := by rw [mul_pow,←pow_mul]
      _ ≤ b^(d+1) * ((k*(d+1)+1)^d * b^(k*(d+1))) :=
        Nat.mul_le_mul_left _ (h _)
      _ ≤ b^(d+1) * (((k+1)*(d+1))^d * b^(k*(d+1))) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_left
        rw [Nat.add_mul,one_mul]
        omega
      _ = _ := by rw [mul_pow]; unfold k; ring
  have he' := Nat.le_of_mul_le_mul_right he (pow_pos hb' _)
  rw [pow_succ'] at he'
  have hbad := Nat.le_of_mul_le_mul_right he' (pow_pos (Nat.succ_pos k) _)
  omega

section

variable {α : Type*} [DecidableEq α] {A : Finset α}
  {S : Finset (List α)} {j k : ℕ}

theorem flatten_mem (hs : S ⊆ words A j) {w : List (List α)} (hw : w ∈ words S k) :
    w.flatten ∈ words A (k*j) := by
  induction k generalizing w with
  | zero =>
    have he := (mem_words.mp hw).1
    rw [List.length_eq_zero_iff.mp he]
    simp
  | succ k ih =>
    cases w with
    | nil => simp at hw
    | cons u w =>
      obtain ⟨hl,hm⟩ := mem_words.mp hw
      have hu := hs (hm u List.mem_cons_self)
      have hv := ih (mem_words.mpr ⟨Nat.succ.inj hl,fun x hx => hm x (List.mem_cons_of_mem _ hx)⟩)
      rw [Nat.succ_mul,add_comm,words_add]
      exact mem_image.mpr ⟨(u,w.flatten),mem_product.mpr ⟨hu,hv⟩,rfl⟩

theorem flatten_inj (hs : S ⊆ words A j) :
    Set.InjOn List.flatten (↑(words S k) : Set (List (List α))) := by
  induction k with
  | zero =>
    intro u hu v hv _
    exact (List.length_eq_zero_iff.mp (mem_words.mp hu).1).trans
      (List.length_eq_zero_iff.mp (mem_words.mp hv).1).symm
  | succ k ih =>
    intro u hu v hv he
    obtain ⟨hu,hu'⟩ := mem_words.mp hu
    obtain ⟨hv,hv'⟩ := mem_words.mp hv
    cases u with
    | nil => simp at hu
    | cons u us =>
      cases v with
      | nil => simp at hv
      | cons v vs =>
        have hl := (mem_words.mp (hs (hu' u List.mem_cons_self))).1
        have hr := (mem_words.mp (hs (hv' v List.mem_cons_self))).1
        have h' := List.append_inj he (hl.trans hr.symm)
        have hus : us ∈ words S k :=
          mem_words.mpr ⟨Nat.succ.inj hu, fun x hx => hu' x (List.mem_cons_of_mem _ hx)⟩
        have hvs : vs ∈ words S k :=
          mem_words.mpr ⟨Nat.succ.inj hv, fun x hx => hv' x (List.mem_cons_of_mem _ hx)⟩
        exact congrArg₂ List.cons h'.1 (ih hus hvs h'.2)

def histogram (A : Finset α) (w : List α) : A → ℕ := fun a => w.count a.val

theorem histogram_card (A : Finset α) (k : ℕ) :
    ((words A k).image (histogram A)).card ≤ (k+1)^A.card := by
  let F := Fintype.piFinset fun _ : A => range (k+1)
  have hsub : (words A k).image (histogram A) ⊆ F := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    apply Fintype.mem_piFinset.mpr
    intro a
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((List.count_le_length).trans_eq (mem_words.mp hw).1)
  apply (card_le_card hsub).trans
  simp [F,Fintype.card_piFinset]

theorem perm_of_histogram {u v : List α} (hu : u ∈ words A k) (hv : v ∈ words A k)
    (he : histogram A u = histogram A v) : u.Perm v := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases h : a ∈ A
  · exact congrFun he ⟨a,h⟩
  have hu' : a ∉ u := fun hm => h ((mem_words.mp hu).2 a hm)
  have hv' : a ∉ v := fun hm => h ((mem_words.mp hv).2 a hm)
  rw [List.count_eq_zero_of_not_mem hu',List.count_eq_zero_of_not_mem hv']

end

end Route.Place
end
end

-- Source module PlaceSchur
section

/-!
# A Schur weight for the symmetric eighth power

The weight uses integer parts of the distance in units of one letter.
Rounding the two complementary lengths costs at most one letter.
-/

noncomputable section

namespace Route.Place

open Claim.IV Finset
open scoped Pointwise

variable {p n j : ℕ} {A : Finset (SL ℚ)} {x g : SL ℚ} {N : ℝ}

def depth (p n : ℕ) (g x : SL ℚ) := overlap p g x / (2*n)

def schurWeight (p n : ℕ) (N : ℝ) (x : SL ℚ) : ℝ :=
  1 / N^(e p x / (2*n))

theorem depth_le (hn : 0 < n) (hg : e p g = 8*n) (x : SL ℚ) :
    depth p n g x ≤ 8 := by
  have hm := meet_le p g⁻¹ x⁻¹
  rw [e_inv,hg] at hm
  change overlap p g x ≤ _ at hm
  unfold depth
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

theorem depth_lower (hn : 0 < n) (hg : e p g = 8*n) (x : SL ℚ) :
    e p x / (2*n) + 3 ≤ e p (g⁻¹*x) / (2*n) + depth p n g x := by
  let d := 2*n
  have hd : 0 < d := by unfold d;omega
  have h₁ := Nat.div_mul_le_self (e p x) d
  have h₂ := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (e p (g⁻¹*x) / d))
  have h₃ := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (overlap p g x / d))
  have h₄ := overlap_add p g x
  have h₅ : 8*n = 4*d := by unfold d;omega
  rw [Nat.succ_mul] at h₂ h₃
  change e p x / d + 3 ≤ e p (g⁻¹*x) / d + overlap p g x / d
  apply Nat.le_of_lt_succ
  rw [←Nat.mul_lt_mul_right hd,Nat.succ_mul (_ + overlap p g x / d),Nat.add_mul,Nat.add_mul]
  omega

theorem weight_bound (hn : 0 < n) (hN : 1 ≤ N) (hg : e p g = 8*n)
    (hj : depth p n g x = j) :
    N^2 * schurWeight p n N (g⁻¹*x) ≤ N^7 * schurWeight p n N x / N^(8-j) := by
  have h₁ := depth_lower hn hg x
  have h₂ := depth_le hn hg x
  rw [hj] at h₁ h₂
  have hn' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  unfold schurWeight
  rw [mul_one_div,mul_one_div,div_div,div_le_div_iff₀ (by positivity)
    (by positivity),←pow_add,←pow_add,←pow_add]
  exact pow_le_pow_right₀ hN (by omega)

theorem Alphabet.depth_count (a : Alphabet p n A) (x : SL ℚ) (hj : j ≤ 8) :
    ((A^8).filter fun g => depth p n g x = j).card ≤ A.card^(8-j) := by
  apply le_trans _ (a.overlap_count x hj)
  apply card_le_card
  intro g hg
  obtain ⟨hg,he⟩ := mem_filter.mp hg
  have hh := (Nat.le_div_iff_mul_le (show 0 < 2*n by have := a.pos;omega)).mp he.ge
  rw [show j*(2*n)=2*(j*n) by ring] at hh
  exact mem_filter.mpr ⟨hg,hh⟩

theorem Alphabet.depth_sum (a : Alphabet p n A) (hN : 1 ≤ N) (he : N = A.card)
    (x : SL ℚ) (hj : j ≤ 8) :
    ∑ g ∈ (A^8).filter (fun g => depth p n g x = j),
      N^2 * schurWeight p n N (g⁻¹*x) ≤ N^7 * schurWeight p n N x := by
  let F := (A^8).filter (fun g => depth p n g x = j)
  have hpos := lt_of_lt_of_le zero_lt_one hN
  have hcount : (F.card:ℝ) ≤ N^(8-j) := by
    rw [he]
    exact_mod_cast a.depth_count x hj
  have hbound : 0 ≤ N^7 * schurWeight p n N x / N^(8-j) := by
    unfold schurWeight
    positivity
  calc
    _ ≤ ∑ _g ∈ F, N^7 * schurWeight p n N x / N^(8-j) := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨hg,hi⟩ := mem_filter.mp hg
      exact weight_bound a.pos hN (a.pow_height hg) hi
    _ = (F.card:ℝ) * (N^7 * schurWeight p n N x / N^(8-j)) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ N^(8-j) * (N^7 * schurWeight p n N x / N^(8-j)) :=
      mul_le_mul_of_nonneg_right hcount hbound
    _ = _ := mul_div_cancel₀ _ (by positivity)

theorem Alphabet.half_schur (a : Alphabet p n A) (hN : 9 ≤ N) (he : N = A.card)
    (x : SL ℚ) :
    N^2 * ∑ g ∈ A^8, schurWeight p n N (g⁻¹*x) ≤ N^8 * schurWeight p n N x := by
  have h : ∀ g ∈ A^8, depth p n g x ∈ range 9 := fun g hg =>
    mem_range.mpr (Nat.lt_succ_of_le (depth_le a.pos (a.pow_height hg) x))
  rw [mul_sum,←sum_fiberwise_of_maps_to (g:=fun g => depth p n g x) h]
  have h₁ : 1 ≤ N := le_trans (by norm_num) hN
  calc
    _ ≤ ∑ _j ∈ range 9, N^7 * schurWeight p n N x := by
      exact sum_le_sum fun j hj => a.depth_sum h₁ he x (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = 9 * (N^7 * schurWeight p n N x) := by simp [nsmul_eq_mul]
    _ ≤ N * (N^7 * schurWeight p n N x) :=
      mul_le_mul_of_nonneg_right hN (by
        have := lt_of_lt_of_le zero_lt_one h₁
        unfold schurWeight
        positivity)
    _ = _ := by ring

theorem Alphabet.schur (a : Alphabet p n A) (hA : 9 ≤ A.card) :
    ∃ W : SL ℚ → ℝ, W 1 = 1 ∧ (∀ x, 0 ≤ W x) ∧ ∀ x,
      (A.card:ℝ)^2 * ∑ g ∈ symmetric A, W (g⁻¹*x) ≤ ((symmetric A).card:ℝ)*W x := by
  have hN : (9:ℝ) ≤ A.card := by exact_mod_cast hA
  refine ⟨schurWeight p n A.card,by simp [schurWeight],fun x => ?_,fun x => ?_⟩
  · unfold schurWeight
    positivity
  have he : (A.card:ℝ) = (reverseLetters A).card := by
    change (A.card:ℝ) = (A⁻¹).card
    rw [card_inv]
  rw [a.sym_card,symmetric,sum_union (a.pow_disjoint (by decide)),reverse_pow,mul_add]
  apply (add_le_add (a.half_schur hN rfl x) (a.reverse.half_schur hN he x)).trans
  push_cast
  exact le_of_eq (by ring)

end Route.Place
end
end

-- Source module PlaceReturn
section

/-!
# Exact finite return and coset estimates

No operator on an infinite space is needed. We iterate the pointwise
Schur inequality and pair any two words in one coset.
-/

noncomputable section

namespace Route.Place

open Claim.IV Finset

variable {p n j m : ℕ} {A : Finset (SL ℚ)} {L : Subgroup (SL ℚ)}

def Inside (A : Finset (SL ℚ)) (m : ℕ) (L : Subgroup (SL ℚ)) : Prop :=
  ∀ (j : ℕ) (S : Finset (List (SL ℚ))), S ⊆ words A j → (∀ w ∈ S, w.prod ∈ L) →
    m^j*S.card ≤ A.card^j

def Escape (A : Finset (SL ℚ)) (m : ℕ) (L : Subgroup (SL ℚ)) : Prop :=
  ∀ (j : ℕ) (x : SL ℚ) (S : Finset (List (SL ℚ))), S ⊆ words A j →
    (∀ w ∈ S, x⁻¹*w.prod ∈ L) → m^j*S.card ≤ A.card^j

theorem iterate_schur (W : SL ℚ → ℝ)
    (h : ∀ x, (m:ℝ) * ∑ g ∈ A, W (g⁻¹*x) ≤ (A.card:ℝ)*W x) (j : ℕ) (x : SL ℚ) :
    (m:ℝ)^j * ∑ w ∈ words A j, W (w.prod⁻¹*x) ≤ (A.card:ℝ)^j*W x := by
  induction j generalizing x with
  | zero => simp [words]
  | succ j ih =>
    rw [sum_words_succ,pow_succ',mul_assoc,mul_sum]
    calc
      _ ≤ (m:ℝ) * ∑ g ∈ A, (A.card:ℝ)^j * W (g⁻¹*x) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => ?_) (by positivity)
        simpa only [List.prod_cons,mul_inv_rev,mul_assoc] using ih (g⁻¹*x)
      _ = (A.card:ℝ)^j * ((m:ℝ) * ∑ g ∈ A, W (g⁻¹*x)) := by
        rw [←mul_sum,mul_left_comm]
      _ ≤ (A.card:ℝ)^j * ((A.card:ℝ)*W x) :=
        mul_le_mul_of_nonneg_left (h x) (by positivity)
      _ = _ := by rw [pow_succ,mul_assoc]

theorem return_estimate (W : SL ℚ → ℝ) (h₁ : W 1 = 1) (h₀ : ∀ x, 0 ≤ W x)
    (h : ∀ x, (m:ℝ) * ∑ g ∈ A, W (g⁻¹*x) ≤ (A.card:ℝ)*W x) : Inside A m ⊥ := by
  intro j S hs hh
  have hsum : (S.card:ℝ) ≤ ∑ w ∈ words A j, W (w.prod⁻¹*1) := by
    have he : (∑ w ∈ S, W (w.prod⁻¹*1)) = (S.card:ℝ) := by
      calc
        _ = ∑ _w ∈ S, (1:ℝ) := by
          apply sum_congr rfl
          intro w hw
          rw [Subgroup.mem_bot.mp (hh w hw),inv_one,one_mul,h₁]
        _ = _ := by simp
    rw [←he]
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => h₀ _
  have hb := (mul_le_mul_of_nonneg_left hsum (show 0 ≤ (m:ℝ)^j by positivity)).trans
    (iterate_schur W h j 1)
  rw [h₁,mul_one] at hb
  exact_mod_cast hb

def undo (u : List (SL ℚ)) : List (SL ℚ) := u.reverse.map Inv.inv

@[simp] theorem undo_prod (u : List (SL ℚ)) : (undo u).prod = u.prod⁻¹ := by
  induction u with
  | nil => simp [undo]
  | cons x u ih =>
    rw [show undo (x::u) = undo u ++ [x⁻¹] by simp [undo],
      List.prod_append,ih,List.prod_singleton,List.prod_cons,mul_inv_rev]

@[simp] theorem undo_length (u : List (SL ℚ)) : (undo u).length = u.length := by simp [undo]

@[simp] theorem undo_undo (u : List (SL ℚ)) : undo (undo u) = u := by
  simp [undo,List.map_reverse]

theorem undo_mem (ha : ∀ g ∈ A, g⁻¹ ∈ A) {w : List (SL ℚ)} (hw : w ∈ words A j) :
    undo w ∈ words A j := by
  obtain ⟨hl,hh⟩ := mem_words.mp hw
  refine mem_words.mpr ⟨(undo_length w).trans hl,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ha y (hh y (List.mem_reverse.mp hy))

theorem Inside.escape (hi : Inside A m L) (ha : ∀ g ∈ A, g⁻¹ ∈ A) : Escape A m L := by
  intro j x S hS hx
  let f := fun t : List (SL ℚ) × List (SL ℚ) => undo t.1 ++ t.2
  have hh : Set.InjOn f (↑(S ×ˢ S) : Set (List (SL ℚ) × List (SL ℚ))) := by
    rintro ⟨u,v⟩ huv ⟨w,z⟩ hwz he
    have hu := (mem_words.mp (hS (mem_product.mp huv).1)).1
    have hw := (mem_words.mp (hS (mem_product.mp hwz).1)).1
    have hl : (undo u).length = (undo w).length := by rw [undo_length,undo_length,hu,hw]
    have h' := List.append_inj he hl
    exact Prod.ext (by simpa using congrArg undo h'.1) h'.2
  have hsub : (S ×ˢ S).image f ⊆ words A (j+j) := by
    rw [words_add]
    intro w hw
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    exact mem_image.mpr ⟨(undo u,v),mem_product.mpr ⟨undo_mem ha (hS hu),hS hv⟩,rfl⟩
  have hin : ∀ w ∈ (S ×ˢ S).image f, w.prod ∈ L := by
    intro w hw
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    change (undo u ++ v).prod ∈ L
    rw [List.prod_append,undo_prod]
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      L.mul_mem (L.inv_mem (hx u hu)) (hx v hv)
  have h := hi (j+j) _ hsub hin
  rw [card_image_of_injOn hh,card_product,pow_add,pow_add,mul_mul_mul_comm] at h
  by_contra! hn
  exact (Nat.mul_self_lt_mul_self hn).not_ge h

theorem Alphabet.escape_one (a : Alphabet p n A) (hA : 9 ≤ A.card) :
    Escape (symmetric A) (A.card^2) ⊥ := by
  obtain ⟨W,h₁,h₀,h⟩ := a.schur hA
  refine (return_estimate W h₁ h₀ ?_).escape a.sym_inv
  simpa only [Nat.cast_pow] using h

end Route.Place
end
end

-- Source module PlaceEscape
section

/-!
# Escape from left cosets of metabelian subgroups

A block is a word whose product belongs to a subgroup H. Every
permutation of a fixed batch gives the same product in H/[H,H].
The number of multiplicity vectors is polynomial in the batch size.
This gives the same escape estimate for H as for its derived group.
-/

noncomputable section

namespace Route.Place

open Claim.IV Finset
open scoped commutatorElement

variable {p n j k m : ℕ} {A : Finset (SL ℚ)} {L : Subgroup (SL ℚ)}
  {S : Finset (List (SL ℚ))}

def inGroup (L : Subgroup (SL ℚ)) (w : List (SL ℚ)) : L := by
  classical
  exact if h : w.prod ∈ L then ⟨w.prod,h⟩ else 1

theorem inGroup_prod {u : List (List (SL ℚ))} (hu : ∀ w ∈ u, w.prod ∈ L) :
    ((u.map (inGroup L)).prod : L).val = u.flatten.prod := by
  induction u with
  | nil => simp
  | cons w u ih =>
    have hw := hu w List.mem_cons_self
    have hh := ih (fun z hz => hu z (List.mem_cons_of_mem _ hz))
    rw [List.map_cons,List.prod_cons,Subgroup.coe_mul,hh,List.flatten_cons,List.prod_append]
    simp only [inGroup,dite_eq_left hw]

theorem perm_derived {u v : List (List (SL ℚ))} (hu : ∀ w ∈ u, w.prod ∈ L)
    (hv : ∀ w ∈ v, w.prod ∈ L) (hp : u.Perm v) :
    u.flatten.prod⁻¹*v.flatten.prod ∈ ⁅L,L⁆ := by
  rw [←L.map_subtype_commutator,←inGroup_prod hu,←inGroup_prod hv]
  refine ⟨(u.map (inGroup L)).prod⁻¹*(v.map (inGroup L)).prod,?_,rfl⟩
  rw [SetLike.mem_coe,←Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,map_list_prod,
    map_list_prod,List.map_map,List.map_map,(hp.map (Abelianization.of ∘ inGroup L)).prod_eq,
    inv_mul_cancel]

theorem Escape.batch (h : Escape A m ⁅L,L⁆) (hs : S ⊆ words A j)
    (hl : ∀ w ∈ S, w.prod ∈ L) (k : ℕ) :
    (m^j*S.card)^k ≤ (k+1)^S.card * (A.card^j)^k := by
  classical
  let F := words S k
  let I := F.image (histogram S)
  let T := fun i => F.filter fun u => histogram S u = i
  have hbound (i) (hi : i ∈ I) : (T i).card * m^(k*j) ≤ A.card^(k*j) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    have hs' : (T (histogram S v)).image List.flatten ⊆ words A (k*j) := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      exact flatten_mem hs (mem_filter.mp hu).1
    have hin : ∀ w ∈ (T (histogram S v)).image List.flatten,
        v.flatten.prod⁻¹*w.prod ∈ ⁅L,L⁆ := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      exact perm_derived (fun z hz => hl z ((mem_words.mp hv).2 z hz))
        (fun z hz => hl z ((mem_words.mp hu).2 z hz)) (perm_of_histogram hv hu he.symm)
    have ht := h _ v.flatten.prod _ hs' hin
    rw [card_image_of_injOn ((flatten_inj hs).mono (filter_subset _ _)),mul_comm] at ht
    exact ht
  have hsum : (∑ i ∈ I, (T i).card * m^(k*j)) = F.card*m^(k*j) := by
    have h' : (∑ i ∈ I, ∑ _u ∈ T i, m^(k*j)) = ∑ _u ∈ F, m^(k*j) :=
      sum_fiberwise_of_maps_to (g:=histogram S) (fun _ hu => mem_image_of_mem _ hu) _
    simpa only [sum_const,smul_eq_mul] using h'
  calc
    _ = F.card*m^(k*j) := by
      unfold F
      rw [card_words,mul_pow,←pow_mul,Nat.mul_comm j k,mul_comm]
    _ ≤ ∑ _i ∈ I, A.card^(k*j) := hsum.symm.le.trans (sum_le_sum hbound)
    _ = I.card*A.card^(k*j) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := by
      rw [←pow_mul,Nat.mul_comm j k]
      exact Nat.mul_le_mul_right _ (histogram_card S k)

theorem Escape.derived (h : Escape A m ⁅L,L⁆) (ha : ∀ g ∈ A, g⁻¹ ∈ A) : Escape A m L :=
  Inside.escape (fun _ _ hs hl => remove_polynomial (h.batch hs hl)) ha

theorem derived_trivial (hm : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
    Commute ⁅a,b⁆ ⁅c,d⁆) : ⁅⁅L,L⁆,⁅L,L⁆⁆ = ⊥ := by
  rw [Subgroup.commutator_self_eq_bot_iff,Subgroup.commutator_def]
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨a,ha,b,hb,rfl⟩ _ ⟨c,hc,d,hd,rfl⟩ _
  exact hm a ha b hb c hc d hd

theorem Alphabet.escape_metabelian (a : Alphabet p n A) (hA : 9 ≤ A.card)
    (L : Subgroup (SL ℚ)) (hm : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
      Commute ⁅a,b⁆ ⁅c,d⁆) : Escape (symmetric A) (A.card^2) L := by
  apply Escape.derived _ a.sym_inv
  apply Escape.derived _ a.sym_inv
  rw [derived_trivial hm]
  exact a.escape_one hA

open scoped Classical in
theorem Alphabet.abelian_escape (a : Alphabet p n A) (hA : 9 ≤ A.card)
    (j : ℕ) (L : Subgroup (SL ℚ)) (hm : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
      Commute ⁅a,b⁆ ⁅c,d⁆) (x : SL ℚ) :
    A.card^(2*j) * ((words (symmetric A) j).filter (fun w => x⁻¹*w.prod ∈ L)).card ≤
      (symmetric A).card^j := by
  rw [pow_mul]
  exact a.escape_metabelian hA L hm j x _ (filter_subset _ _) fun _ hw => (mem_filter.mp hw).2

end Route.Place
end
end

-- Source module FlatSample
section

/-!
# Exact sampling from a decoded alphabet

A sufficiently massive family of words gives a finite set of short
rational differences moving every traceless line. A second consequence
is a packing bound for arbitrary translates of its products.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise commutatorElement
open Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Route.Place (words symmetric mem_words_letters)

variable {p n d j m : ℕ} {A : Finset RatGroup} {W : Finset (List RatGroup)}
  {x y g : RatGroup} {w : List RatGroup} {M r : ℝ}

def differenceSet (W : Finset (List RatGroup)) : Set RatGroup :=
  {g | ∃ u ∈ W, ∃ v ∈ W, u.prod⁻¹ * v.prod = g}

theorem difference_alphabet (hw : W.Nonempty) : Alphabet (differenceSet W) := by
  obtain ⟨u,hu⟩ := hw
  refine ⟨⟨u,hu,u,hu,inv_mul_cancel _⟩,?_⟩
  rintro g ⟨a,ha,b,hb,rfl⟩
  exact ⟨b,hb,a,ha,by rw [mul_inv_rev,inv_inv]⟩

theorem sample_moves (a : Place.Alphabet p n A) (hA : 9 ≤ A.card)
    (hs : W ⊆ words (symmetric A) j)
    (hm : (symmetric A).card^j < (A.card^2)^j * W.card) :
    Moves (differenceSet W) := by
  have hn : W.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.mul_zero] at hm
    omega
  obtain ⟨u,hu⟩ := hn
  intro X ht hne
  by_contra! h
  apply hm.not_ge
  apply a.escape_metabelian hA (line X) (line_metabelian ht hne) j u.prod W hs
  intro v hv
  exact mem_line ht hne (h _ ⟨u,hu,v,hv,rfl⟩)

theorem clears_grid (hx : Clears d x) : OnGrid d 1 (mat x) := by
  intro i k
  obtain ⟨z,hz⟩ := hx i k
  refine ⟨z,?_⟩
  rw [pow_one,mat_entry]
  exact_mod_cast hz

theorem clears_letters (hD : ∀ b ∈ A, Clears d b) (hx : x ∈ A^m) :
    Clears (d^m) x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero] at hx
    have he : x = 1 := mem_singleton.mp hx
    rw [he,pow_zero]
    exact clears_self exact_one
  | succ m ih =>
    rw [pow_succ] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hx
    rw [pow_succ]
    exact clears_mul (ih ha) (hD _ hb)

theorem clears_word (hD : ∀ b ∈ A, Clears d b) (hw : w ∈ words (symmetric A) j) :
    Clears (d^(8*j)) w.prod := by
  have hsym (x) (hx : x ∈ symmetric A) : Clears (d^8) x := by
    rcases mem_union.mp hx with h | h
    · exact clears_letters hD h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact clears_inv (clears_letters hD hy)
  obtain ⟨hl,hq⟩ := mem_words_letters.mp hw
  rw [pow_mul,←hl]
  exact clears_letters hsym hq.prod_mem

theorem difference_grid (hD : ∀ b ∈ A, Clears d b)
    (hs : W ⊆ words (symmetric A) j) :
    ∀ g ∈ differenceSet W, OnGrid (d^(16*j)) 1 (mat g) := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  apply clears_grid
  rw [show 16*j = 8*j+8*j by omega,pow_add]
  exact clears_mul (clears_inv (clears_word hD (hs hu))) (clears_word hD (hs hv))

theorem rational_distance (hd : 1 ≤ d) (hx : Clears d x) (hy : Clears d y)
    (hne : x ≠ y) : 1 ≤ (d:ℝ)*mag (mat x-mat y) := by
  have he : ∃ i k, (mat x-mat y) i k ≠ 0 := by
    by_contra! hh
    apply hne
    apply mat_injective
    apply sub_eq_zero.mp
    ext i k
    exact hh i k
  obtain ⟨i,k,hik⟩ := he
  have h := ((OnGrid.sub (clears_grid hx) (clears_grid hy)) i k).lower hd hik
  rw [pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (entry_mag _ _ _) (Nat.cast_nonneg _))

theorem translate_distance (hg : mag (mat g) ≤ M) (x y : RatGroup) :
    mag (mat x-mat y) ≤ 2*M*mag (mat (g*x)-mat (g*y)) := by
  rw [show mat x-mat y = mat g⁻¹*(mat (g*x)-mat (g*y)) by
    rw [mul_sub,←mat_mul,←mat_mul,inv_mul_cancel_left,inv_mul_cancel_left]]
  apply le_trans (mag_mul _ _)
  rw [mag_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num))
    (mag_nonneg _)

def translated (g : RatGroup) (W : Finset (List RatGroup)) : Finset RatGroup :=
  W.image (fun w => g*w.prod)

theorem sample_count (a : Place.Alphabet p n A) (hA : 9 ≤ A.card)
    (hs : W ⊆ words (symmetric A) j) (g : RatGroup) :
    (A.card^2)^j * W.card ≤ (symmetric A).card^j * (translated g W).card := by
  let f := fun w : List RatGroup => g*w.prod
  have hh (x : RatGroup) : (A.card^2)^j * (W.filter (fun w => f w = x)).card ≤
      (symmetric A).card^j := by
    apply a.escape_one hA j (g⁻¹*x) _ (Subset.trans (filter_subset _ _) hs)
    intro w hw
    have he : g*w.prod = x := (mem_filter.mp hw).2
    rw [←he,inv_mul_cancel_left,inv_mul_cancel]
    exact (⊥ : Subgroup RatGroup).one_mem
  calc
    _ = ∑ x ∈ translated g W, (A.card^2)^j * (W.filter (fun w => f w = x)).card := by
      have h' : (∑ x ∈ translated g W, ∑ _w ∈ W.filter (fun w => f w = x), (A.card^2)^j) =
          ∑ _w ∈ W, (A.card^2)^j :=
        sum_fiberwise_of_maps_to (g:=f) (fun _ hw => mem_image_of_mem _ hw) _
      simp only [sum_const,smul_eq_mul] at h'
      simp only [mul_comm ((A.card^2)^j)]
      exact h'.symm
    _ ≤ ∑ _x ∈ translated g W, (symmetric A).card^j := sum_le_sum fun x _ => hh x
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem sample_separated (hD : ∀ b ∈ A, Clears d b) (hd : 1 ≤ d)
    (hs : W ⊆ words (symmetric A) j) (hg : mag (mat g) ≤ M) (hM : 0 < M)
    (hr : (d:ℝ)^(8*j)*(2*M)*r ≤ 1) : GroupSep (translated g W) r := by
  intro x hx y hy hne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have hn : u.prod ≠ v.prod := fun h => hne (by rw [h])
  have hl := rational_distance (one_le_pow₀ hd)
    (clears_word hD (hs hu)) (clears_word hD (hs hv)) hn
  rw [Nat.cast_pow] at hl
  have ht := translate_distance hg u.prod v.prod
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^(8*j)*(2*M) by positivity)
  exact (hr.trans hl).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (by positivity))

end Route.Flat
end
end
