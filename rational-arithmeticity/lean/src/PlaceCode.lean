module

public import CoreMinimal
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Fintype.Pi

@[expose] public section

-- Source module PlaceMove
section

/-!
# A bounded simultaneous change of direction

For each prime one of the identity, an upper shear and a lower shear
prevents the product of a matrix with itself from losing denominator.
Two bounded exponents allow these choices to be made simultaneously.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Matrix.SpecialLinearGroup Finset

variable {p D k l : ℕ} {x y g : SL ℚ} {a s : ℤ}

theorem e_sharp (_hp : p.Prime) (hd : Clears D g) (hd0 : D ≠ 0)
    {i j : Fin 2} (ha : (D:ℚ)*g.val i j = a) (hne : ¬(p:ℤ) ∣ a) :
    e p g = D.factorization p := by
  obtain ⟨d,he⟩ := ((exact_den g).2 D).mp hd
  have h₀ : d ≠ 0 := by intro h; rw [h,mul_zero] at he; exact hd0 he
  have hz : a = d * row g i j := by
    apply Int.cast_injective (α:=ℚ)
    rw [←ha,Int.cast_mul,Int.cast_natCast,row_eq,he,Nat.cast_mul]
    ring
  have hd' : ¬ p ∣ d := by
    intro h
    apply hne
    rw [hz]
    exact dvd_mul_of_dvd_left (by exact_mod_cast h) _
  rw [e,he,Nat.factorization_mul (exact_den g).1.ne' h₀,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hd',add_zero]

def turn (s : ℤ) (k l : ℕ) : SL ℚ := U (k:ℚ) * L ((s:ℚ)*l)

theorem turn_clear (s : ℤ) (k l : ℕ) : Clears 1 (turn s k l) := by
  have h₁ : Clears 1 (U (k:ℚ)) := by
    intro i j
    refine ⟨!![(1:ℤ),k;0,1] i j,?_⟩
    fin_cases i <;> fin_cases j <;> simp [U]
  have h₂ : Clears 1 (L ((s:ℚ)*l)) := by
    intro i j
    refine ⟨!![(1:ℤ),0;s*l,1] i j,?_⟩
    fin_cases i <;> fin_cases j <;> simp [L]
  exact clears_mul h₁ h₂

theorem turn_mem {G : Subgroup (SL ℚ)} (hu : U 1 ∈ G) (hl : L (s:ℚ) ∈ G)
    (k l : ℕ) : turn s k l ∈ G := by
  have h₁ : U (k:ℚ) ∈ G := by
    induction k with
    | zero =>
      rw [show U ((0:ℕ):ℚ) = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U]]
      exact G.one_mem
    | succ k ih =>
      rw [show U ((k+1:ℕ):ℚ) = U (k:ℚ)*U 1 by
        ext i j
        rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [U,add_comm]]
      exact G.mul_mem ih hu
  have h₂ : L ((s:ℚ)*l) ∈ G := by
    induction l with
    | zero =>
      rw [show L ((s:ℚ)*((0:ℕ):ℚ)) = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [L]]
      exact G.one_mem
    | succ l ih =>
      rw [show L ((s:ℚ)*((l+1:ℕ):ℚ)) = L ((s:ℚ)*l)*L (s:ℚ) by
        ext i j
        rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [L,mul_add]]
      exact G.mul_mem ih hl
  exact G.mul_mem h₁ h₂

def test {R : Type*} [CommRing R] (a b c d s k l : R) :=
  a*c + b*d + k*a*d + s*l*b*c + s*l*k*a*c

theorem test_exists {R : Type*} [Field R] {a b c d s : R} (hs : s ≠ 0)
    (hr : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0 ∨ d ≠ 0) :
    ∃ k l : ℕ, test a b c d s (k:R) l ≠ 0 := by
  by_contra! h
  have h₀ := h 0 0
  have h₁ := h 1 0
  have h₂ := h 0 1
  simp only [test,Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,one_mul,mul_one,add_zero] at h₀ h₁ h₂
  rw [h₀,zero_add] at h₁ h₂
  rcases hr with ha | hb
  · have hd := (mul_eq_zero.mp h₁).resolve_left ha
    have hc' := hc.resolve_right (not_not.mpr hd)
    rw [hd,mul_zero,add_zero] at h₀
    exact mul_ne_zero ha hc' h₀
  · have he := (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero hs hb)
    have hd := hc.resolve_left (not_not.mpr he)
    rw [he,mul_zero,zero_add] at h₀
    exact mul_ne_zero hb hd h₀

def Fits (p : ℕ) (s : ℤ) (k l : ℕ) (x y : SL ℚ) : Prop :=
  ∃ i j, test (row x i 0 : ZMod p) (row x i 1) (row y 0 j) (row y 1 j)
    s k l ≠ 0

theorem fits_exists (hp : p.Prime) (hs : ¬(p:ℤ) ∣ s) (x : SL ℚ) :
    ∃ k l : ℕ, Fits p s k l x x := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,j,hij⟩ := primitive hp x
  have he : (row x i j:ZMod p) ≠ 0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hs' : (s:ZMod p) ≠ 0 := by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hr : (row x i 0:ZMod p) ≠ 0 ∨ (row x i 1:ZMod p) ≠ 0 := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact Or.inl he
    · exact Or.inr he
  have hc : (row x 0 j:ZMod p) ≠ 0 ∨ (row x 1 j:ZMod p) ≠ 0 := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inl he
    · exact Or.inr he
  obtain ⟨k,l,ht⟩ := test_exists hs' hr hc
  exact ⟨k,l,i,j,ht⟩

theorem Fits.full (hf : Fits p s k l x y) (hp : p.Prime) :
    e p (x*turn s k l*y) = e p x + e p y := by
  obtain ⟨i,j,ht⟩ := hf
  let b : ℤ := test (row x i 0) (row x i 1) (row y 0 j) (row y 1 j) s k l
  have hne : ¬ (p:ℤ) ∣ b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [b,test,Int.cast_add,Int.cast_mul,Int.cast_natCast] using ht
  have he : ((denominator x * denominator y:ℕ):ℚ) * (x*turn s k l*y).val i j = b := by
    simp only [b,test,Int.cast_add,Int.cast_mul,Int.cast_natCast,row_eq,Nat.cast_mul,
      turn,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp [U,L]
    ring
  have h₁ := clears_mul (clears_self (exact_den x)) (turn_clear s k l)
  rw [mul_one] at h₁
  have h₂ := e_sharp hp (clears_mul h₁ (clears_self (exact_den y)))
    (mul_ne_zero (exact_den x).1.ne' (exact_den y).1.ne') he hne
  rwa [Nat.factorization_mul (exact_den x).1.ne' (exact_den y).1.ne',Finsupp.add_apply] at h₂

def base (S : Finset ℕ) := ∏ p ∈ S, p

theorem turn_exists (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ ¬(p:ℤ) ∣ s)
    (x : SL ℚ) : ∃ k < base S, ∃ l < base S, ∀ p ∈ S, Fits p s k l x x := by
  have ht (p : ℕ) : ∃ k l, p ∈ S → Fits p s k l x x := by
    by_cases h : p ∈ S
    · obtain ⟨k,l,he⟩ := fits_exists (hs p h).1 (hs p h).2 x
      exact ⟨k,l,fun _ => he⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  choose a b hab using ht
  have hp : ∀ p ∈ S, id p ≠ 0 := fun p h => (hs p h).1.ne_zero
  have hc : Set.Pairwise (↑S : Set ℕ) (fun p q : ℕ => Nat.Coprime (id p) (id q)) :=
    fun p h q h' he => (Nat.coprime_primes (hs p h).1 (hs q h').1).mpr he
  let f := fun t : ℕ → ℕ => Nat.chineseRemainderOfFinset t id S hp hc
  refine ⟨f a,Nat.chineseRemainderOfFinset_lt_prod a id hp hc,
    f b,Nat.chineseRemainderOfFinset_lt_prod b id hp hc,?_⟩
  intro p h
  unfold Fits
  rw [(ZMod.natCast_eq_natCast_iff _ _ p).mpr ((f a).property p h),
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((f b).property p h)]
  exact hab p h

end Route.Place
end
end

-- Source module PlaceSelect
section

/-!
# Simultaneous selection at the primes of a common denominator

A maximal separated subset loses only the maximum sum of the local
fiber sizes. Fixing the reduced integral entries then costs at most
the fourth power of the product of the distinct primes.
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Finset

variable {p M D N : ℕ} {S : Finset ℕ} {x y : SL ℚ}
  {A B : Finset (SL ℚ)} {s : ℤ}

def Distinct (S : Finset ℕ) (A : Finset (SL ℚ)) : Prop :=
  ∀ p ∈ S, Set.InjOn (vertex p) A ∧ Set.InjOn (location p) A

def Multiplicity (S : Finset ℕ) (M : ℕ) (A : Finset (SL ℚ)) : Prop :=
  ∀ p ∈ S, ∀ x ∈ A,
    (A.filter fun y => vertex p y = vertex p x).card ≤ M ∧
    (A.filter fun y => location p y = location p x).card ≤ M

def closeTo (S : Finset ℕ) (A : Finset (SL ℚ)) (x : SL ℚ) :=
  insert x (S.biUnion fun p =>
    (A.filter fun y => vertex p y = vertex p x) ∪
    (A.filter fun y => location p y = location p x))

theorem closeTo_card (h : Multiplicity S M A) (hx : x ∈ A) :
    (closeTo S A x).card ≤ S.card*(M+M)+1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  apply card_biUnion_le_card_mul
  intro p hp
  exact (card_union_le _ _).trans (Nat.add_le_add (h p hp x hx).1 (h p hp x hx).2)

theorem Distinct.insert_one (h : Distinct S B) (hx : x ∈ A)
    (he : x ∉ B.biUnion (closeTo S A)) : Distinct S (insert x B) := by
  intro p hp
  have hs : ∀ y ∈ B, vertex p x ≠ vertex p y ∧ location p x ≠ location p y := by
    intro y hy
    have hnot : x ∉ closeTo S A y := fun hz => he (mem_biUnion.mpr ⟨y,hy,hz⟩)
    constructor
    · intro hv
      exact hnot (mem_insert.mpr (.inr (mem_biUnion.mpr
        ⟨p,hp,mem_union.mpr (.inl (mem_filter.mpr ⟨hx,hv⟩))⟩)))
    · intro hl
      exact hnot (mem_insert.mpr (.inr (mem_biUnion.mpr
        ⟨p,hp,mem_union.mpr (.inr (mem_filter.mpr ⟨hx,hl⟩))⟩)))
  have haux (f : SL ℚ → ℕ) (hi : Set.InjOn f B) (hh : ∀ y ∈ B, f x ≠ f y) :
      Set.InjOn f (↑(insert x B) : Set (SL ℚ)) := by
    intro y hy z hz heq
    rcases mem_insert.mp hy with rfl|hyp
    · rcases mem_insert.mp hz with rfl|hz
      · rfl
      · exact (hh z hz heq).elim
    · rcases mem_insert.mp hz with rfl|hz
      · exact (hh y hyp heq.symm).elim
      · exact hi hyp hz heq
  exact ⟨haux _ (h p hp).1 (fun y hy => (hs y hy).1),
    haux _ (h p hp).2 (fun y hy => (hs y hy).2)⟩

theorem separated (h : Multiplicity S M A) :
    ∃ B ⊆ A, Distinct S B ∧ A.card ≤ B.card*(S.card*(M+M)+1) := by
  classical
  let T := A.powerset.filter (Distinct S)
  have hn : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [Distinct,Set.InjOn]⟩⟩
  obtain ⟨B,hb,hmax⟩ := exists_max_image T card hn
  obtain ⟨hb,hgood⟩ := mem_filter.mp hb
  have hsub := mem_powerset.mp hb
  refine ⟨B,hsub,hgood,?_⟩
  have hc : A ⊆ B.biUnion (closeTo S A) := by
    intro x hx
    by_contra he
    have hxb : x ∉ B := fun hy =>
      he (mem_biUnion.mpr ⟨x,hy,mem_insert_self _ _⟩)
    have hbig := hmax (insert x B) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hx hsub),hgood.insert_one hx he⟩)
    rw [card_insert_of_notMem hxb] at hbig
    omega
  exact (card_le_card hc).trans (card_biUnion_le_card_mul _ _ _ fun x hx =>
    closeTo_card h (hsub hx))

def color (N : ℕ) (x : SL ℚ) : Fin 2 → Fin 2 → ZMod N :=
  fun i j => (row x i j : ZMod N)

theorem color_mod (hp : p ∣ N) (h : color N x = color N y) (i j : Fin 2) :
    (row x i j : ZMod p) = (row y i j : ZMod p) := by
  have ht := congrFun (congrFun h i) j
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact (show (p:ℤ) ∣ (N:ℤ) by exact_mod_cast hp).trans
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp ht)

theorem monochromatic (hN : N ≠ 0) (ha : A.Nonempty) :
    ∃ x ∈ A, ∃ B ⊆ A, A.card ≤ N^4 * B.card ∧ ∀ y ∈ B, color N y = color N x := by
  let : NeZero N := ⟨hN⟩
  let f := fun c => A.filter fun y => color N y = c
  obtain ⟨c,hc,hmax⟩ := exists_max_image (A.image (color N)) (fun c => (f c).card)
    (ha.image _)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  refine ⟨x,hx,f (color N x),filter_subset _ _,?_,fun y hy => (mem_filter.mp hy).2⟩
  have hsub : A ⊆ (A.image (color N)).biUnion f := by
    intro y hy
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hy,mem_filter.mpr ⟨hy,rfl⟩⟩
  have hsize : (A.image (color N)).card ≤ N^4 := by
    refine (card_le_univ _).trans ?_
    simp [ZMod.card,←pow_mul]
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hmax).trans
    (Nat.mul_le_mul_right _ hsize))

theorem move_all (hS : ∀ p ∈ S, p.Prime ∧ ¬ (p:ℤ) ∣ s) (ha : A.Nonempty) :
    ∃ k < base S, ∃ l < base S, ∃ B ⊆ A, A.card ≤ (base S)^4 * B.card ∧
      ∀ p ∈ S, ∀ y ∈ B, ∀ z ∈ B, e p (y*turn s k l*z) = e p y + e p z := by
  have hN : base S ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hS p h).1.ne_zero
  obtain ⟨x,_,B,hb,hsize,hcol⟩ := monochromatic hN ha
  obtain ⟨k,hk,l,hl,ht⟩ := turn_exists S hS x
  refine ⟨k,hk,l,hl,B,hb,hsize,?_⟩
  intro p hp y hy z hz
  apply Fits.full (s:=s) _ (hS p hp).1
  obtain ⟨i,j,hij⟩ := ht p hp
  have hd : p ∣ base S := dvd_prod_of_mem id hp
  exact ⟨i,j,by rwa [color_mod hd (hcol y hy) i 0,color_mod hd (hcol y hy) i 1,
    color_mod hd (hcol z hz) 0 j,color_mod hd (hcol z hz) 1 j]⟩

end Route.Place
end
end

-- Source module PlaceCode
section

/-!
# A decodable alphabet from a common denominator layer
-/

noncomputable section

namespace Route.Place

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Finset

variable {p M D k l : ℕ} {x : SL ℚ} {A B : Finset (SL ℚ)} {s : ℤ}

def turned (s : ℤ) (k l : ℕ) (B : Finset (SL ℚ)) :=
  B.image (fun x => turn s k l*x)

theorem turned_card : (turned s k l B).card = B.card :=
  card_image_of_injective _ (fun _ _ h => mul_left_cancel h)

theorem turned_mem {G : Subgroup (SL ℚ)} (hu : U 1 ∈ G) (hl : L (s:ℚ) ∈ G)
    (hb : ∀ y ∈ B, y ∈ G) (hx : x ∈ turned s k l B) : x ∈ G := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact G.mul_mem (turn_mem hu hl k l) (hb y hy)

theorem code_of_move (hD : 0 < D) (hb : ∀ x ∈ B, ExactDen D x)
    (hd : Distinct D.primeFactors B)
    (hfit : ∀ p ∈ D.primeFactors, ∀ y ∈ B, ∀ z ∈ B,
      e p (y*turn s k l*z) = e p y + e p z) : Code D (turned s k l B) := by
  refine ⟨hD,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa only [one_mul] using clears_mul (turn_clear s k l) (clears_self (hb y hy))
  intro p hp hpd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hpd,hD.ne'⟩
  have hz := e_integral hp (turn_clear s k l)
  have he (x : SL ℚ) (hx : x ∈ B) : e p x = D.factorization p := by
    rw [e,den_eq (hb x hx)]
  refine ⟨hp,hp.factorization_pos_of_dvd hD.ne' hpd,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [zero_mul_e hz,he y hy]
  · intro x hx y hy
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [mul_assoc,zero_mul_e hz,←mul_assoc,hfit p hm z hz' w hw,he z hz',he w hw]
  · intro x hx y hy h
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [(hd p hm).1 hz' hw ((vertex_left hp z w _).mp h)]
  · intro x hx y hy h
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [location_mul hp hz,location_mul hp hz] at h
    rw [(hd p hm).2 hz' hw h]

/-- The dependence on the local multiplicity is linear. All remaining
losses are uniform as the prime exponents increase. -/
theorem choose_code (ha : A.Nonempty) (he : ∀ x ∈ A, ExactDen D x)
    (hs : ∀ p ∈ D.primeFactors, ¬ (p:ℤ) ∣ s)
    (hm : Multiplicity D.primeFactors M A) :
    ∃ k < base D.primeFactors, ∃ l < base D.primeFactors, ∃ B ⊆ A,
      A.card ≤ (base D.primeFactors)^4 * (turned s k l B).card *
        (D.primeFactors.card * (M+M)+1) ∧ Code D (turned s k l B) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨T,ht,hgood,hsize⟩ := separated hm
  have hT : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,zero_mul] at hsize
    exact (card_pos.mpr ⟨x,hx⟩).not_ge hsize
  have hs' : ∀ p ∈ D.primeFactors, p.Prime ∧ ¬ (p:ℤ) ∣ s :=
    fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,hs p hp⟩
  obtain ⟨k,hk,l,hl,B,hb,hsize',hfit⟩ := move_all hs' hT
  refine ⟨k,hk,l,hl,B,hb.trans ht,?_,?_⟩
  · rw [turned_card]
    exact hsize.trans (Nat.mul_le_mul_right _ hsize')
  apply code_of_move (he x hx).1 (fun y hy => he y (ht (hb hy))) _ hfit
  exact fun p hp => ⟨(hgood p hp).1.mono hb,(hgood p hp).2.mono hb⟩

end Route.Place
end
end

-- Source module CoreFibers
section

/-!
# One-place multiplicity for a minimal obstruction

Use the same rational slope and translation labels as the final
short column argument. A single uniform constant works for every
denominator prime, in both orientations, and for arbitrary layers.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator
open Arch Return Finset

variable {q : ℚ} {x y : Mat} {p D : ℕ} {A : Finset Mat}

theorem gen_clears (q : ℚ) : Clears q.den (L q) ∧ Clears q.den (U (1:ℚ)) := by
  constructor <;> rw [clear_iff] <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> simp [L,U]

theorem member_clears (hx : x ∈ Γ q) : ∃ n : ℕ, Clears (q.den^n) x := by
  unfold Γ at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨1,?_⟩
    rw [pow_one]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact (gen_clears q).1
    · exact (gen_clears q).2
  | one => exact ⟨0,by rw [pow_zero];exact clears_self exact_one⟩
  | mul x y _ _ ih hj =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := hj
    exact ⟨i+j,by rw [pow_add];exact clears_mul hi hj⟩
  | inv x _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,clears_inv hi⟩

theorem support_mono (hx : x ∈ Γ q) (hd : ExactDen D x) :
    D.primeFactors ⊆ q.den.primeFactors := by
  obtain ⟨i,hi⟩ := member_clears hx
  have h := Nat.primeFactors_mono ((hd.2 _).mp hi) (pow_ne_zero _ q.den_ne_zero)
  cases i with
  | zero =>
    simp only [pow_zero] at hi
    rw [Nat.eq_one_of_dvd_one ((hd.2 _).mp hi)]
    simp
  | succ i => rwa [Nat.primeFactors_pow_succ] at h

def fiberCost : ℕ := (Return.labels 1024).card

theorem Least.separated (h : Least q) (hp : p ∈ q.den.primeFactors)
    (hx : x ∈ Γ q) (hy : y ∈ Γ q) (bx : Box x) (by' : Box y)
    (he : Place.vertex p x = Place.vertex p y) (hl : label 1024 x = label 1024 y) : x = y := by
  have hz := (Place.vertex_eq (Nat.mem_primeFactors.mp hp).1).mp he
  have hm := (Γ q).mul_mem ((Γ q).inv_mem hx) hy
  have hh := label_small bx by' hl
  norm_num only [Nat.cast_ofNat] at hh
  have hc := h.small_zero hm (clears_self (exact_den _)) (exact_den _).1.ne'
    (support_mono hm (exact_den _)) hp hz (by linarith)
  by_contra hne
  exact label_nonzero h.rigid hx hy bx hne hl hc

theorem size_of_labels (m : ℕ) (A : Finset Mat) (f : Mat → Mat)
    (hb : ∀ y ∈ A, Box (f y))
    (hi : Set.InjOn (fun y => label m (f y)) (A : Set Mat)) :
    A.card ≤ (Return.labels m).card := by
  refine card_le_card_of_injOn _ ?_ hi
  intro y hy
  exact label_mem m (hb y hy)

theorem Least.fibers (h : Least q) (ha : ∀ x ∈ A, x ∈ Γ q ∧ Box x) :
    Place.Multiplicity q.den.primeFactors fiberCost A := by
  intro p hp x _
  unfold fiberCost
  constructor
  · refine size_of_labels 1024 _ (fun y => y)
      (fun y hy => (ha y (mem_filter.mp hy).1).2) ?_
    intro y hy z hz he
    obtain ⟨hy,hv⟩ := mem_filter.mp hy
    obtain ⟨hz,hw⟩ := mem_filter.mp hz
    exact h.separated hp (ha y hy).1 (ha z hz).1 (ha y hy).2 (ha z hz).2 (hv.trans hw.symm) he
  · refine size_of_labels 1024 _ (fun y => y⁻¹)
      (fun y hy => inv_box (ha y (mem_filter.mp hy).1).2) ?_
    intro y hy z hz he
    obtain ⟨hy,hv⟩ := mem_filter.mp hy
    obtain ⟨hz,hw⟩ := mem_filter.mp hz
    apply inv_injective
    refine h.separated hp ((Γ q).inv_mem (ha y hy).1) ((Γ q).inv_mem (ha z hz).1)
      (inv_box (ha y hy).2) (inv_box (ha z hz).2) ?_ he
    rw [Place.vertex,Place.vertex,inv_inv,inv_inv]
    exact hv.trans hw.symm

theorem Least.layer_le (h : Least q) (hp : p ∈ q.den.primeFactors) (D : ℕ) :
    (exactLayer (Γ q) D).card ≤ fiberCost * (2*p^(2*D.factorization p)) := by
  let A := exactLayer (Γ q) D
  have ha : ∀ x ∈ A, x ∈ Γ q ∧ Box x := fun _ hx =>
    ⟨(mem_exact.mp hx).1,(mem_exact.mp hx).2.2⟩
  have he : ∀ x ∈ A, Place.e p x = D.factorization p := by
    intro x hx
    rw [Place.e,Place.den_eq (mem_exact.mp hx).2.1]
  refine le_trans ?_ (Nat.mul_le_mul_left _
    (Place.vertex_bound (Nat.mem_primeFactors.mp hp).1 _ he))
  refine card_le_mul_card_image _ _ ?_
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact (h.fibers ha p hp x hx).1

end Route.Core
end
end
