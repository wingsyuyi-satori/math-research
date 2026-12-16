module

public import PaperIIDigitBounds

@[expose] public section

namespace PaperII.Digits
open LU.Continuant
open scoped Classical
noncomputable section

variable {s t x y : ℤ} {m r : ℕ} {l : List ℤ}

def err (s t : ℤ) (r : ℕ) (l : List ℤ) :=
  cleared s t anyDigit l - cleared s t (small r) l

theorem error_step (s t : ℤ) (r : ℕ) (x y : ℤ) (l : List ℤ) :
    err s t r (x::y::l) = x*s^jump l.length*err s t r (y::l) +
      t*(if small r x ∧ small r y then err s t r l else cleared s t anyDigit l) := by
  rw [err,cleared,cleared,ite_eq_left (by constructor <;> trivial)]
  split <;> unfold err <;> ring

theorem remainder (hs : s.natAbs ≤ m) (ht : t.natAbs ≤ m) (hn : Nonzero l) (r : ℕ) :
    (err s t r l).natAbs*r ≤ H m l.length * mass l := by
  induction l using consecutive with
  | h₀ => simp [err,cleared]
  | h₁ x => simp [err,cleared]
  | h₂ x y l ih ih' =>
    obtain ⟨hx,hh⟩ := (nonzero_cons _ _).mp hn
    obtain ⟨hy,hz⟩ := (nonzero_cons _ _).mp hh
    let b := if small r x ∧ small r y then err s t r l else cleared s t anyDigit l
    have hb : b.natAbs*r ≤ x.natAbs*y.natAbs*(H m l.length*mass l) := by
      unfold b
      split
      · exact (ih' hz).trans (Nat.le_mul_of_pos_left _ (digit_pos hx hy))
      next h =>
        rw [mul_comm]
        exact Nat.mul_le_mul (missing hx hy h) (total hs ht hz)
    rw [error_step]
    apply (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)).trans
    rw [add_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul,
      mul_assoc _ (err s t r (y::l)).natAbs,mul_assoc t.natAbs]
    exact scale (ih hh) hb hs ht rfl rfl

def large (r : ℕ) : List ℤ → ℤ
  | [] => 1
  | x::l => (if small r x then 1 else x) * large r l

theorem large_dvd (s t : ℤ) (r : ℕ) (l : List ℤ) :
    large r l ∣ cleared s t (small r) l := by
  induction l using consecutive with
  | h₀ => simp [large]
  | h₁ x => simp [large,cleared]; split <;> simp
  | h₂ x y l ih ih' =>
    rw [cleared,large]
    apply dvd_add
    · refine mul_dvd_mul ?_ ih
      split
      · exact one_dvd _
      exact dvd_mul_right _ _
    by_cases h : small r x ∧ small r y
    · rw [ite_eq_left h,large,ite_eq_left h.1,ite_eq_left h.2,one_mul,one_mul]
      exact dvd_mul_of_dvd_right ih' _
    rw [ite_eq_right h]
    exact dvd_zero _

def prior (r : ℕ) (u : List ℕ) := (u.filter (· < r)).prod

theorem mass_factor (r : ℕ) (l : List ℤ) :
    mass l = (large r l).natAbs * prior r (l.map Int.natAbs) := by
  induction l with
  | nil => simp [mass,large,prior]
  | cons x l ih =>
    rw [mass_cons,ih,large,Int.natAbs_mul,List.map_cons]
    by_cases hx : small r x
    · rw [ite_eq_left hx]
      unfold small at hx
      simp [prior,hx]
      ring
    rw [ite_eq_right hx]
    unfold small at hx
    simp [prior,hx]
    ring

theorem large_pos (r : ℕ) (h : Nonzero l) : 0 < (large r l).natAbs := by
  apply Int.natAbs_pos.mpr
  induction l with
  | nil => simp [large]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := (nonzero_cons _ _).mp h
    rw [large]
    exact mul_ne_zero (by split; exact one_ne_zero; exact hx) (ih hl)

end
end PaperII.Digits
