import Shuffle.Bridge

namespace Shuffle

variable {a b c x y z S L W m n e : ℕ}

/-- An infinite family with no spectral or Beal hypothesis. -/
theorem Frame.gap_low (f : Frame S L W) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (he : e=1 ∨ e=2) (low : n ≤ 6 ∨ (n=7 ∧ m ≤ 8)) : ¬ Near S L W m n e := by
  intro eq
  have t := f.order hm hn he eq
  have lt := t.mn
  by_cases big : 16384 ≤ L
  · exact t.large big (by omega) (by omega)
  · exact t.small (by omega) (by omega)

/-- Both signs of the difference are treated at once. -/
theorem Frame.gap (spec : DihedralInput) (f : Frame S L W) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (he : e=1 ∨ e=2) : ¬ Near S L W m n e :=
  fun eq => (f.order hm hn he eq).exclude (high_exclusion spec)

private theorem leg_one (ha : 1 < a) (_hb : 1 < b) (ht : a^2+b^2=c^2)
    (co : a.Coprime b) (hy : 0 < y) (eq : a+b^y=c^2) : False := by
  have h1 : 2 ≤ y := by
    by_contra! h
    rw [show y=1 by omega,pow_one] at eq
    nlinarith
  have h2 : b^2 ∣ a*(a-1) := by
    have h3 : a*(a-1)+a = a^2 := by
      rw [Nat.mul_sub, mul_one, sq]
      have := Nat.le_mul_of_pos_left a (by omega : 0<a)
      omega
    have : a*(a-1)+b^2 = b^y := by omega
    apply (Nat.dvd_add_iff_left (dvd_refl (b^2))).mpr
    rw [this]
    exact Nat.pow_dvd_pow _ h1
  have h3 := Nat.le_of_dvd (by omega : 0 < a-1) ((co.symm.pow_left 2).dvd_of_dvd_mul_left h2)
  have ac : a < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have h4 := Nat.pow_le_pow_left (show a+1 ≤ c from ac) 2
  have h5 : b^2 < a := by omega
  nlinarith

/-- The ordinary equation on primitive triples follows from the same gap theorem. -/
theorem primitive_standard (beal : BealInput) (spec : DihedralInput)
    (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    a^x+b^y=c^z ↔ x=2 ∧ y=2 ∧ z=2 := by
  have ca : a < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have cb : b < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have a2 : 1 < a := by
    have := Nat.pow_le_pow_left (show b+1 ≤ c from cb) 2
    nlinarith
  have b2 : 1 < b := by
    have := Nat.pow_le_pow_left (show a+1 ≤ c from ca) 2
    nlinarith
  have c4 : 4 ≤ c := by
    by_contra! h
    have aa : a=2 := by omega
    have bb : b=2 := by omega
    have cc : c=3 := by omega
    subst a; subst b; subst c; norm_num at ht
  have ac := thirdCop (show b^2+a^2=c^2 by omega) co.symm
  have bc := thirdCop ht co
  constructor
  · intro eq
    by_cases z1 : z=1
    · rw [z1,pow_one] at eq
      have h1 := Nat.pow_le_pow_right ha (show 1 ≤ x from hx)
      have h2 := Nat.pow_le_pow_right hb (show 1 ≤ y from hy)
      rw [pow_one] at h1 h2
      have h3 := Nat.pow_le_pow_left (show a+b ≤ c by omega) 2
      nlinarith
    by_cases z2 : z=2
    · subst z
      have xx : 2 ≤ x := by
        by_contra! hh
        rw [show x=1 by omega,pow_one] at eq
        exact leg_one a2 b2 ht co hy eq
      have yy : 2 ≤ y := by
        by_contra! hh
        rw [show y=1 by omega,pow_one] at eq
        exact leg_one b2 a2 (show b^2+a^2=c^2 by omega) co.symm hx (by omega)
      have hl := Nat.pow_le_pow_right ha xx
      have hr := Nat.pow_le_pow_right hb yy
      have := (Nat.pow_le_pow_iff_right a2).mp (show a^x ≤ a^2 by omega)
      have := (Nat.pow_le_pow_iff_right b2).mp (show b^y ≤ b^2 by omega)
      omega
    have hz' : 3 ≤ z := by omega
    exfalso
    by_cases x3 : 3 ≤ x
    · by_cases y3 : 3 ≤ y
      · exact beal a b c x y z ha hb (by omega) co x3 y3 hz' eq
      have f : Frame a c b := ⟨a2,c4,b2,ca,ac,co,bc.symm,Or.inl ht⟩
      exact f.gap spec x3 hz' (show y=1 ∨ y=2 by omega) (Or.inr eq.symm)
    by_cases y3 : 3 ≤ y
    · have f : Frame b c a := ⟨b2,c4,a2,cb,bc,co.symm,ac.symm,Or.inl (by omega)⟩
      exact f.gap spec y3 hz' (show x=1 ∨ x=2 by omega) (Or.inr (by omega))
    have hl := Nat.pow_le_pow_right ha (show x ≤ 2 by omega)
    have hr := Nat.pow_le_pow_right hb (show y ≤ 2 by omega)
    have hh := Nat.pow_lt_pow_right (by omega : 1 < c) (show 2 < z by omega)
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    exact ht

theorem all_positions (beal : BealInput) (spec : DihedralInput)
    (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (a^x + b^y = c^z ↔ x=2 ∧ y=2 ∧ z=2) ∧
    (c^x + b^y = a^z ↔ c=b+1 ∧ x=1 ∧ y=1 ∧ z=2) ∧
    (c^x + a^y = b^z ↔ c=a+1 ∧ x=1 ∧ y=1 ∧ z=2) :=
  ⟨primitive_standard beal spec ha hb ht co hx hy hz,
    shuffled_classification beal spec ha hb ht co hx hy hz,
    shuffled_classification beal spec hb ha (by omega) co.symm hx hy hz⟩

end Shuffle
