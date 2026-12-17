import Shuffle.Large
import Shuffle.Finite

namespace Shuffle

/-- Exactly the high-exponent cases removed by the spectral step. -/
def HighExclusion : Prop :=
  ∀ S L W m n e : ℕ, Case S L W m n e →
    (11 ≤ n ∨ (16384 ≤ L ∧ 7 ≤ n ∧ 9 ≤ m)) → False

theorem Case.exclude {S L W m n e : ℕ}
    (t : Case S L W m n e) (h : HighExclusion) : False := by
  have a := t.mn
  by_cases big : 16384 ≤ L
  · have low : ¬ (7 ≤ n ∧ 9 ≤ m) := fun hh => h _ _ _ _ _ _ t (.inr ⟨big,hh⟩)
    exact t.large big (by omega) (by omega)
  · have low : ¬11 ≤ n := fun hh => h _ _ _ _ _ _ t (.inl hh)
    exact t.small (by omega) (by omega)

variable {a b c x y z : ℕ}

private theorem z_two (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (t : a^2+b^2=c^2) (co : b.Coprime c)
    (yp : 1 ≤ y) (h : c+b^y=a^2) : y = 1 ∧ c = b+1 := by
  have hbc : b < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have hy : y=1 := by
    by_contra! hn
    have hd : b^2 ∣ c*(c-1) := by
      have hh : c*(c-1) = b^2+b^y := by
        have hh' : c*(c-1) + c = c^2 := by
          rw [Nat.mul_sub, mul_one, sq]
          have := Nat.le_mul_of_pos_left c cp
          omega
        omega
      rw [hh]
      exact dvd_add (dvd_refl _) (Nat.pow_dvd_pow _ (by omega))
    have hs := (co.pow_left 2).dvd_of_dvd_mul_left hd
    have hb := Nat.le_of_dvd (by omega : 0 < c-1) hs
    have ha : a < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
    have hh := Nat.mul_le_mul_right c (show a+1 ≤ c from ha)
    have hh' := Nat.mul_le_mul_left a (show a+1 ≤ c from ha)
    have : b^2 < c := by omega
    nlinarith
  rw [hy,pow_one] at h
  have fac : (c+b)*c = (c+b)*(b+1) := by nlinarith
  exact ⟨hy, Nat.eq_of_mul_eq_mul_left (by omega) fac⟩

private theorem low_left (ha : 1 < a) (hb : 1 < b) (hc : 4 ≤ c)
    (t : a^2+b^2=c^2) (co : a.Coprime b) (ac : a.Coprime c)
    (ex : x=1 ∨ x=2) (ey : y=1 ∨ y=2) (hz : 3 ≤ z)
    (eq : c^x+b^y=a^z) : False := by
  have hbc : b < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have hca : c < a^2 := by
    have hh := Nat.mul_le_mul_right c (show b+1 ≤ c from hbc)
    have hh' := Nat.mul_le_mul_left b (show b+1 ≤ c from hbc)
    nlinarith
  have hba : b+1 < a^2 := by omega
  have ht : a^2 ∣ c^x + b^y := by rw [eq]; exact Nat.pow_dvd_pow _ (by omega)
  rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> try simp only [pow_one] at ht eq
  · have hl := Nat.pow_le_pow_right (by omega : 0<a) hz
    nlinarith [Nat.mul_le_mul_left (a^2) (show 2 ≤ a from ha)]
  · have h1 : a^2 ∣ c*(c+1) := by
      rw [show c*(c+1)=a^2+(c+b^2) by nlinarith]
      exact dvd_add (dvd_refl _) ht
    have h2 := Nat.le_of_dvd (by omega : 0 < c+1) ((ac.pow_left 2).dvd_of_dvd_mul_left h1)
    have hh := Nat.mul_le_mul_right c (show b+1 ≤ c from hbc)
    have hh' := Nat.mul_le_mul_left b (show b+1 ≤ c from hbc)
    nlinarith
  · have h1 : a^2 ∣ b*(b+1) := by
      apply (Nat.dvd_add_iff_right (dvd_refl (a^2))).mpr
      rwa [show a^2+b*(b+1)=c^2+b by nlinarith]
    have h2 := Nat.le_of_dvd (by omega : 0 < b+1) ((co.pow_left 2).dvd_of_dvd_mul_left h1)
    omega
  · have h1 : a^2 ∣ b^2*2 := by
      apply (Nat.dvd_add_iff_right (dvd_refl (a^2))).mpr
      rwa [show a^2+b^2*2=c^2+b^2 by nlinarith]
    have h2 := Nat.le_of_dvd (by decide : 0 < 2) (((co.pow_left 2).pow_right 2).dvd_of_dvd_mul_left h1)
    omega

theorem classification_of_exclusion (beal : BealInput) (exc : HighExclusion)
    (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    c^x + b^y = a^z ↔ c = b+1 ∧ x=1 ∧ y=1 ∧ z=2 := by
  have hca : a < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have hcb : b < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have a2 : 1 < a := by
    have := Nat.pow_le_pow_left (show b+1 ≤ c from hcb) 2
    nlinarith
  have b2 : 1 < b := by
    have := Nat.pow_le_pow_left (show a+1 ≤ c from hca) 2
    nlinarith
  have c4 : 4 ≤ c := by
    by_contra! h
    have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    have hc2 : c = 3 := by omega
    subst a; subst b; subst c; norm_num at ht
  have ac := thirdCop (show b^2+a^2=c^2 by omega) co.symm
  have bc := thirdCop ht co
  constructor
  · intro eq
    have eqx : 1 ≤ x := hx
    have hc1 := Nat.pow_le_pow_right (show 0<c by omega) eqx
    rw [pow_one] at hc1
    have hz1 : 2 ≤ z := by
      by_contra! h
      rw [show z=1 by omega,pow_one] at eq
      omega
    by_cases hz2 : z=2
    · subst z
      have hx1 : x=1 := by
        by_contra! h
        have hc2 := Nat.pow_le_pow_right (show 0<c by omega) (show 2 ≤ x by omega)
        have : a^2 < c^2 := Nat.pow_lt_pow_left hca (by decide)
        omega
      rw [hx1,pow_one] at eq
      obtain ⟨hy1,hc⟩ := z_two ha hb (by omega) ht bc hy eq
      exact ⟨hc,hx1,hy1,rfl⟩
    exfalso
    have hz3 : 3 ≤ z := by omega
    by_cases hx3 : 3 ≤ x
    · by_cases hy3 : 3 ≤ y
      · exact beal c b a x y z (by omega) hb ha bc.symm hx3 hy3 hz3 eq
      have f : Frame a c b := ⟨a2,c4,b2,hca,ac,co,bc.symm,Or.inl ht⟩
      exact (f.order hz3 hx3 (show y=1 ∨ y=2 by omega) (Or.inl eq.symm)).exclude exc
    by_cases hy3 : 3 ≤ y
    · have h4 : 4 ≤ max a b := by
        by_contra! h
        have hl : a ≤ 3 := by omega
        have hl' : b ≤ 3 := by omega
        have hc5 : c ≤ 4 := by nlinarith
        have cc : c=4 := by omega
        subst c
        interval_cases a <;> interval_cases b <;> norm_num at ht
      have neq : a ≠ b := by
        rintro rfl
        have hh := Nat.coprime_iff_gcd_eq_one.mp co
        rw [Nat.gcd_self] at hh
        omega
      have ex : x=1 ∨ x=2 := by omega
      have eq' : a^z=b^y+c^x := by omega
      rcases lt_or_gt_of_ne neq with hab|hab
      · have f : Frame a b c := ⟨a2,by omega,by omega,hab,co,ac,bc,Or.inr ht⟩
        exact (f.order hz3 hy3 ex (Or.inl eq')).exclude exc
      · have f : Frame b a c := ⟨b2,by omega,by omega,hab,co.symm,bc,ac,Or.inr (by omega)⟩
        exact (f.order hy3 hz3 ex (Or.inr eq')).exclude exc
    exact low_left a2 b2 c4 ht co ac (by omega) (by omega) hz3 eq
  · rintro ⟨h,rfl,rfl,rfl⟩
    simp only [pow_one]
    nlinarith

end Shuffle
