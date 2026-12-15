module

public import ReturnCount
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

-- Source module DirectTranslation
section

/-!
# A word criterion for an upper translation outside the integers
-/

namespace Route.Direct

open Claim.IV

def Word (q : ℚ) (a i b j c : ℤ) : SL ℚ :=
  L (a*q) * U (-(i:ℚ)) * L (b*q) * U (-(j:ℚ)) * L (c*q)

def shift (q : ℚ) (i b j : ℤ) : ℚ := i*j*b*q - i - j

variable {q r : ℚ} {a i b j c d : ℤ}

theorem word_mem (q : ℚ) (a i b j c : ℤ) : Word q a i b j c ∈ Γ q := by
  unfold Word
  rw [← Int.cast_neg,← Int.cast_neg]
  exact (Γ q).mul_mem ((Γ q).mul_mem ((Γ q).mul_mem
    ((Γ q).mul_mem (LU.Arithmetic.lower_mem q a) (LU.Arithmetic.upper_mem q (-i)))
    (LU.Arithmetic.lower_mem q b)) (LU.Arithmetic.upper_mem q (-j)))
    (LU.Arithmetic.lower_mem q c)

theorem entries (q : ℚ) (a i b j c : ℤ) :
    let g := Word q a i b j c
    let x := shift q i b j
    g.val 0 1 = x ∧ g.val 0 0 = 1+q*(c*x-(i:ℚ)*b) ∧
      g.val 1 1 = 1+q*(a*x-(j:ℚ)*b) := by
  dsimp only [Word,shift]
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  refine ⟨?_,?_,?_⟩ <;> simp [L,U,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem as_upper {g : SL ℚ} (hr : r ≠ 0)
    (hB : g.val 0 1 = r) (hA : g.val 0 0 = 1) (hD : g.val 1 1 = 1) : g = U r := by
  have h := g.property
  rw [Matrix.det_fin_two,hB,hA,hD] at h
  have hc : g.val 1 0 = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination -h
  apply Matrix.SpecialLinearGroup.ext
  intro k l
  fin_cases k <;> fin_cases l
  · exact hA
  · exact hB
  · exact hc
  · exact hD

theorem coordinate_test (hq : q ≠ 0) (hr : r ≠ 0) :
    Word q a i b j c = U r ↔
    shift q i b j = r ∧ (c:ℚ)*r = (i:ℚ)*b ∧ (a:ℚ)*r = (j:ℚ)*b := by
  obtain ⟨hB,hA,hD⟩ := entries q a i b j c
  constructor
  · intro he
    rw [he] at hB hA hD
    change r = shift q i b j at hB
    refine ⟨hB.symm,?_,?_⟩
    · rw [← hB] at hA
      have h : (1:ℚ) = 1+q*(c*r-(i:ℚ)*b) := hA
      apply mul_left_cancel₀ hq
      linear_combination -h
    · rw [← hB] at hD
      have h : (1:ℚ) = 1+q*(a*r-(j:ℚ)*b) := hD
      apply mul_left_cancel₀ hq
      linear_combination -h
  · rintro ⟨hb,hc,ha⟩
    apply as_upper hr (hB.trans hb)
    · rw [hA,hb,hc,sub_self,mul_zero,add_zero]
    · rw [hD,hb,ha,sub_self,mul_zero,add_zero]

/-- Complete classification of the displayed five factors. -/
theorem direct_iff (hq : q ≠ 0) (hr : r ≠ 0) (ha : a ≠ 0)
    (hc : c ≠ 0) (hj : j ≠ 0) :
    Word q a i b j c = U r ↔
      a*i = c*j ∧ (b:ℚ)*(q*((a:ℚ)*i)-1) = a+c ∧ (c:ℚ)*r = (i:ℚ)*b := by
  rw [coordinate_test hq hr]
  constructor
  · rintro ⟨h,hc',ha'⟩
    unfold shift at h
    have hb : (b:ℚ) ≠ 0 := by
      intro he
      apply (mul_ne_zero (by exact_mod_cast ha : (a:ℚ) ≠ 0) hr)
      rw [ha',he,mul_zero]
    have hd : (a:ℚ)*i = (c:ℚ)*j := by
      apply mul_right_cancel₀ hb
      linear_combination -(a:ℚ)*hc' + (c:ℚ)*ha'
    refine ⟨by exact_mod_cast hd,?_,hc'⟩
    apply mul_left_cancel₀ (by exact_mod_cast hj : (j:ℚ) ≠ 0)
    linear_combination (a:ℚ)*h + ha' + hd
  · rintro ⟨hd,he,hc'⟩
    have hd' : (a:ℚ)*i = (c:ℚ)*j := by exact_mod_cast hd
    have ha' : (a:ℚ)*r = (j:ℚ)*b := by
      apply mul_left_cancel₀ (by exact_mod_cast hc : (c:ℚ) ≠ 0)
      linear_combination (a:ℚ)*hc' + (b:ℚ)*hd'
    refine ⟨?_,hc',ha'⟩
    unfold shift
    apply mul_left_cancel₀ (by exact_mod_cast ha : (a:ℚ) ≠ 0)
    linear_combination (j:ℚ)*he - ha' - hd'

end Route.Direct
end

-- Source module SmoothTransfer
section

/-!
# From multiplicative congruences to an upper translation

This is the algebraic end of Section 8. All variables are unrestricted
integers or rationals. The two divisibility conditions on R are the
output required of the character argument. No relation between the
second column of g and the chosen denominator D is assumed.
-/

namespace Route.Smooth

open Claim.IV Matrix.SpecialLinearGroup LU.Arithmetic
open Route.Direct

variable {G : Subgroup (SL ℚ)} {g : SL ℚ}
variable {A u D s k v P F R b p : ℤ} {n j E : ℕ}

/-- The progression used in the proof is a progression of actual entries. -/
theorem progression (hU : U 1 ∈ G) (hL : L (s:ℚ) ∈ G)
    (hg : g ∈ G) (ha : g.val 0 0 = (A:ℚ) / D)
    (hu : g.val 1 0 = (u:ℚ) / D) (k : ℤ) :
    ∃ x ∈ G, x.val 1 0 = ((A*s-u-k*s*u:ℤ) : ℚ) / D := by
  have h : Γ (s:ℚ) ≤ G := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hL
    · exact hU
  refine ⟨g⁻¹ * (U (k:ℚ) * L (s:ℚ)),
    G.mul_mem (G.inv_mem hg) (G.mul_mem (h (upper_mem _ k)) hL),?_⟩
  rw [coe_mul,coe_inv,Matrix.adjugate_fin_two,coe_mul]
  simp [Matrix.mul_apply,Fin.sum_univ_two,U,L,ha,hu]
  ring

/-- The explicit five-shear identity in the auxiliary two-generator group. -/
theorem smooth_word {q : ℚ} (hP : P ≠ 0) (hF : F ≠ 0)
    (hb : ¬ P ∣ b) (hR : R*b = F-1)
    (hq : q * ((P:ℚ)*F) = 1-(P:ℚ)*R) :
    Word q P F b (-1) (-P*F) = U (-(b:ℚ)/P) ∧
      (∀ z : ℤ, -(b:ℚ)/P ≠ (z:ℚ)) := by
  have hP' : (P:ℚ) ≠ 0 := by exact_mod_cast hP
  have hni : ∀ z : ℤ, -(b:ℚ)/P ≠ (z:ℚ) := by
    intro z hz
    have he : -b=z*P := by exact_mod_cast (div_eq_iff hP').mp hz
    exact hb ⟨-z,by linear_combination -he⟩
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hq
    have he : (0:ℤ) = 1-P*R := by exact_mod_cast hq
    apply hb
    exact ⟨R*b, by linear_combination -b*he⟩
  have hRq : (R:ℚ)*b=(F:ℚ)-1 := by exact_mod_cast hR
  refine ⟨?_,hni⟩
  apply (direct_iff hq0 (by simpa using hni 0) hP
    (mul_ne_zero (neg_ne_zero.mpr hP) hF) (by decide)).mpr
  refine ⟨by ring,?_,?_⟩
  · push_cast
    linear_combination (b:ℚ)*hq - (P:ℚ)*hRq
  · push_cast
    field_simp

/-- Any common multiple suffices. In particular D need not be exactly pⁿ. -/
theorem transfer (hU : U 1 ∈ G) (hx : g ∈ G)
    (hc : g.val 1 0 = (v:ℚ)/D) (hD : D ≠ 0) (hv : v ≠ 0)
    (hP : P ≠ 0) (hF : F ≠ 0) (hb : ¬ P ∣ b)
    (hR : R*b = F-1) (hmod : v^2 ∣ 1-P*R) (hdiv : P*F ∣ D^2) :
    U (-(b:ℚ)/P) ∈ G ∧ (∀ z : ℤ, -(b:ℚ)/P ≠ (z:ℚ)) := by
  obtain ⟨w,hw⟩ := hmod
  obtain ⟨M,hM⟩ := hdiv
  have hd : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have hv' : (v:ℚ) ≠ 0 := by exact_mod_cast hv
  have hw' : 1-(P:ℚ)*R = (v:ℚ)^2*w := by exact_mod_cast hw
  have hM' : (D:ℚ)^2 = (P:ℚ)*F*M := by exact_mod_cast hM
  let q := ((w*M:ℤ):ℚ)*g.val 1 0^2
  have hq : q * ((P:ℚ)*F) = 1-(P:ℚ)*R := by
    dsimp only [q]
    rw [hc,hw']
    push_cast
    field_simp
    linear_combination -(w:ℚ)*hM'
  obtain ⟨he,hi⟩ := smooth_word hP hF hb hR hq
  refine ⟨Propagation.shift_from_square hU hx (by rw [hc]; exact div_ne_zero hv' hd) ?_,hi⟩
  have hle : Γ q ≤ Γ (g.val 1 0 ^ 2) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx'
    rcases hx' with rfl | rfl
    · exact lower_mem _ (w*M)
    · exact Propagation.upper_one _
  apply hle
  change U (-(b:ℚ)/P) ∈ Γ q
  rw [←he]
  exact word_mem _ _ _ _ _ _

/-- R can be any divisor, and the base p need only exceed one.
In the application p is prime and R is a squarefree subset product. -/
theorem prime_powers (hU : U 1 ∈ G) (hL : L (s:ℚ) ∈ G)
    (hg : g ∈ G) (ha : g.val 0 0 = (A:ℚ) / D)
    (hu : g.val 1 0 = (u:ℚ) / D)
    (hD : D ≠ 0) (hp : 1 < p) (hd : p^n ∣ D)
    (hj : 0 < j) (hE : 0 < E) (hfit : j+E ≤ 2*n)
    (he : v = A*s-u-k*s*u) (hv : v ≠ 0)
    (hmod : v^2 ∣ 1-p^j*R) (hR : R ∣ p^E-1) :
    ∃ b : ℤ, R*b = p^E-1 ∧ ¬p ∣ b ∧
      U (-(b:ℚ)/((p:ℚ)^j)) ∈ G ∧
        (∀ z : ℤ, -(b:ℚ)/((p:ℚ)^j) ≠ (z:ℚ)) := by
  obtain ⟨x,hx,hc⟩ := progression hU hL hg ha hu k
  rw [←he] at hc
  obtain ⟨b,hb⟩ := hR
  have hnd : ¬p ∣ b := by
    intro h
    have h1 : p ∣ 1 := by
      have h' : p ∣ p^E := dvd_pow_self _ hE.ne'
      have h'' : p ∣ p^E-1 := by rw [hb]; exact dvd_mul_of_dvd_right h _
      simpa using dvd_sub h' h''
    exact (not_le.mpr hp) (Int.le_of_dvd one_pos h1)
  have hdiv : p^j*p^E ∣ D^2 := by
    rw [←pow_add]
    refine (pow_dvd_pow p hfit).trans ?_
    rw [Nat.mul_comm,pow_mul]
    exact pow_dvd_pow_of_dvd hd 2
  have hp0 : p ≠ 0 := by omega
  have hw := transfer hU hx hc hD hv (pow_ne_zero j hp0) (pow_ne_zero E hp0)
    (fun h => hnd ((dvd_pow_self p hj.ne').trans h)) hb.symm hmod hdiv
  refine ⟨b,hb.symm,hnd,?_⟩
  push_cast at hw
  exact hw

end Route.Smooth
end

-- Source module ArithmeticTransfer
section

/-!
# The small determinant congruences

The specific cap is supplied in AnalyticSupply and the proof in XuSupply.
-/

namespace Route.Transfer

open Claim.IV Claim.Greenberg LU.Arithmetic
open Route.Return
def Congruences (cap : ℕ → ℕ) : Prop :=
  ∀ (s : ℤ) (p : ℕ), s ≠ 0 → p.Prime → s.natAbs.Coprime p →
    ∃ N : ℕ, ∀ n ≥ N, ∀ A u : ℤ, IsCoprime A u → u ≠ 0 → u.natAbs ≤ cap n →
      ∃ (k v R : ℤ) (j E : ℕ), 0 < j ∧ 0 < E ∧ j+E ≤ 2*n ∧
        v = A*s-u-k*s*u ∧ v ≠ 0 ∧
        v^2 ∣ 1-(p:ℤ)^j*R ∧ R ∣ (p:ℤ)^E-1

end Route.Transfer
end
