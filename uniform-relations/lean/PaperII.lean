module

public import Palomar.Laws.Solution
public import LUPlus.Uniform.DegreeLaw

@[expose] public section

/-!
# Paper II. The same criterion at every multiplicity

The word on the left is fixed before the ambient ring or either element.
The witness on the right may depend on the root. Syllables count runs of
one generator, independently of the signs of the letters.
-/
namespace PaperII
open Polynomial Statement LU.Uniform

def RootTest (p : ℤ[X]) : Prop :=
  ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 →
    ∃ w : Letters, w ≠ [] ∧ FreeGroup.IsReduced w ∧
      product !![0,0;z,0] (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℂ) w = 1

def runs : Letters → ℕ
  | [] => 0
  | [_] => 1
  | x :: y :: w =>
    if x.1 = y.1 then runs (y :: w) else runs (y :: w) + 1

theorem powerTest (p : ℤ[X]) (hp : p ≠ 0) (m : ℕ) (hm : 0 < m) :
    (∃ w, isLaw p m w) ↔ RootTest p := by
  have htest := Audit.polynomialLaw (p^m) (pow_ne_zero _ hp)
  constructor
  · rintro ⟨w,hn,hr,hw⟩ z hz
    have hh : ∀ {R : Type} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        atZ (x*y+y*x) (p^m) = 0 → product x y w = 1 := by
      intro R inst x y hx hy he
      rw [map_pow] at he
      exact hw x y hx hy he
    apply htest.mp ⟨w,hn,hr,hh⟩ z
    change atZ z (p^m) = 0
    change atZ z p = 0 at hz
    rw [map_pow,hz,zero_pow hm.ne']
  · intro h
    have hroots : RootTest (p^m) := by
      intro z hz
      change atZ z (p^m) = 0 at hz
      rw [map_pow] at hz
      exact h z (by
        change atZ z p = 0
        by_contra hne
        exact (pow_ne_zero _ hne) hz)
    obtain ⟨w,hn,hr,hw⟩ := htest.mpr hroots
    refine ⟨w,hn,hr,?_⟩
    intro R inst x y hx hy he
    apply hw x y hx hy
    change atZ (x*y+y*x) (p^m) = 0
    rw [map_pow]; exact he

theorem linearGrowth (p : ℤ[X]) (hp : p ≠ 0) (h₁ : p ≠ 1) (h₂ : p ≠ -1)
    (h : RootTest p) :
    ∃ C₀ : ℕ, ∀ m : ℕ, 0 < m →
      (∀ w, isLaw p m w → m < 2*w.length) ∧
      (∃ w, isLaw p m w ∧ w.length ≤ C₀*m) := by
  exact Audit.lengthWindow p hp h₁ h₂ ((powerTest p hp 1 (by decide)).mpr h)

private def code : Bool × Bool → LU.Letter
  | (false,true) => .a
  | (false,false) => .ai
  | (true,true) => .b
  | (true,false) => .bi

private theorem reduced {w : Letters} (h : FreeGroup.IsReduced w) :
    LU.Reduced (w.map code) := by
  rw [LU.Reduced, List.isChain_map]
  apply List.IsChain.imp _ h
  rintro ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

private theorem evalWord {R : Type} [Ring R] (x y : R) (w : Letters) :
    value x y (w.map code) = product x y w := by
  simp only [value, product, List.map_map]
  congr 2
  funext s
  rcases s with ⟨i,j⟩
  cases i <;> cases j <;> rfl

private theorem countRuns (w : Letters) :
    LU.Continuant.syllableCount (w.map code) = runs w := by
  have hc (x : Bool × Bool) : LU.Continuant.upper (code x) = x.1 := by
    rcases x with ⟨i,j⟩
    cases i <;> cases j <;> rfl
  unfold LU.Continuant.syllableCount
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,LU.Continuant.powers,hc,runs] at ih ⊢
      split
      · rw [List.length_modifyHead]; exact ih
      · rw [List.length_cons,ih]

/-- The four-dimensional test works for any word, without assuming it is reduced. -/
theorem singleTest (p : ℤ[X]) (hp : p ≠ 0) (m : ℕ) (w : Letters) :
    product (testX (TestRing (p^m))) (testY (project (p^m) X)) w = 1 ↔
      ∀ {R : Type} [Ring R] (x y : R), x*x = 0 → y*y = 0 →
        (p.eval₂ (Int.castRingHom R) (x*y+y*x))^m = 0 → product x y w = 1 := by
  rw [← evalWord]
  change pairLaw (p^m) (w.map code) ↔ _
  rw [pair_iff_universal (p^m) (pow_ne_zero _ hp)]
  constructor
  · intro h R inst x y hx hy he
    rw [← evalWord]
    apply h x y hx hy
    rw [map_pow]; exact he
  · intro h R inst x y hx hy he
    rw [map_pow] at he
    rw [evalWord]
    exact h x y hx hy he

theorem degreeBound (p : ℤ[X]) (hd : 0 < p.natDegree)
    (m : ℕ) (hm : 0 < m) (w : Letters) (h : isLaw p m w) :
    4 * (m * p.natDegree) + 2 ≤ runs w := by
  obtain ⟨hn,hr,hw⟩ := h
  rw [← countRuns]
  apply polynomial_lower hd hm (reduced hr) (by simpa using hn)
  intro R inst x y hx hy he
  rw [evalWord]
  exact hw x y hx hy he

theorem endpointBound (p : ℤ[X]) (hp : p ≠ 0) (m : ℕ)
    (w : Letters) (h : isLaw p m w) (t : ℤ) (ht : |t| = 4) :
    2 * |p.eval₂ (Int.castRingHom ℤ) t|^m + 1 ≤ (3:ℤ)^w.length := by
  obtain ⟨hn,hr,hw⟩ := h
  have hc : DividesCoeffs (p^m) (w.map code) := by
    apply (universal_iff_coeffs _ (pow_ne_zero m hp) _).mp
    intro R inst x y hx hy he
    rw [map_pow] at he
    rw [evalWord]
    exact hw x y hx hy he
  have hl := endpoint_lower ht (reduced hr) (by simpa using hn) hc
  rw [map_pow,abs_pow,List.length_map] at hl
  exact hl

/-- The minimum exists at every positive order, with the same upper
constant for all orders. The length here counts individual letters. -/
theorem shortestLength (p : ℤ[X]) (hp : p ≠ 0) (h₁ : p ≠ 1) (h₂ : p ≠ -1)
    (h : RootTest p) :
    ∃ K : ℕ, ∀ m : ℕ, 0 < m → ∃ l : ℕ,
      IsLeast (List.length '' {w : Letters | isLaw p m w}) l ∧ m < 2*l ∧ l ≤ K*m := by
  obtain ⟨K,hK⟩ := linearGrowth p hp h₁ h₂ h
  refine ⟨K, fun m hm => ?_⟩
  obtain ⟨low,w,hw,hw'⟩ := hK m hm
  let A := List.length '' {w : Letters | isLaw p m w}
  have ha : w.length ∈ A := ⟨w,hw,rfl⟩
  have hn : A.Nonempty := ⟨_,ha⟩
  have hs : IsLeast A (sInf A) := ⟨Nat.sInf_mem hn, fun _ hu => Nat.sInf_le hu⟩
  refine ⟨_,hs,?_,(hs.2 ha).trans hw'⟩
  obtain ⟨v,hv,he⟩ := hs.1
  rw [← he]
  exact low v hv

private theorem runs_pos {w : Letters} (hn : w ≠ []) : 0 < runs w := by
  induction w with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact Nat.zero_lt_one
    | cons y ys =>
      rw [runs]
      split
      · exact ih (by simp)
      · exact Nat.succ_pos _

private theorem singleRun (n : ℕ) :
    FreeGroup.IsReduced (List.replicate (n+1) (false,true)) ∧
      runs (List.replicate (n+1) (false,true)) = 1 := by
  induction n with
  | zero => exact ⟨by simp [FreeGroup.IsReduced],rfl⟩
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    rw [List.replicate_succ] at ih
    refine ⟨?_,?_⟩
    · rw [FreeGroup.IsReduced, List.isChain_cons_cons]
      exact ⟨by decide,ih.1⟩
    · rw [runs, ite_eq_left rfl]
      exact ih.2

/-- One syllable suffices for every nonzero constant constraint,
including negative constants. The word has |a|^m letters. -/
theorem constantMinimum (a : ℤ) (ha : a ≠ 0) (m : ℕ) :
    IsLeast (runs '' {w : Letters | isLaw (C a) m w}) 1 ∧
    ∃ w, isLaw (C a) m w ∧ runs w = 1 ∧ w.length = a.natAbs^m := by
  let n := (a^m).natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr (pow_ne_zero _ ha)
  let w : Letters := List.replicate n (false,true)
  have hs : FreeGroup.IsReduced w ∧ runs w = 1 := by
    unfold w
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hk]
    exact singleRun k
  have hw : isLaw (C a) m w := by
    refine ⟨by simp [w,hn],hs.1,?_⟩
    intro R inst x y hx _ h
    have hh : ((a^m : ℤ) : R) = 0 := by
      rw [Int.cast_pow]
      simpa only [Polynomial.eval₂_C,Int.coe_castRingHom] using h
    have hc : (n : R) = 0 := by
      unfold n
      rw [← Int.cast_natCast,Int.natCast_natAbs]
      rcases le_total 0 (a^m) with hpos|hneg
      · rw [abs_of_nonneg hpos,hh]
      · rw [abs_of_nonpos hneg,Int.cast_neg,hh,neg_zero]
    rw [← evalWord]
    unfold w
    rw [List.map_replicate]
    change value x y (List.replicate n .a) = 1
    rw [value_replicate y hx,hc,mul_zero,add_zero]
  refine ⟨⟨⟨w,hw,hs.2⟩,?_⟩,w,hw,hs.2,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact runs_pos hv.1
  · simp [w,n,Int.natAbs_pow]

end PaperII
