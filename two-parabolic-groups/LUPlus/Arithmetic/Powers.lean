module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An elementary choice of exponents for changing a denominator prime

We start with a power that is one modulo r squared. The same argument
therefore treats odd primes and the prime two.
-/
namespace LU.Arithmetic

private theorem expand_power (r z n : ℕ) :
    ∃ w : ℕ, (1+r^2*z)^n = 1 + r^2*z*(n + r^2*w) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨w+z*(n+r^2*w),by rw [pow_succ,hw]; ring⟩

private theorem raise_exact {p r : ℕ} (hr : r.Prime) {k a x : ℕ}
    (h : p^k = 1+r^(a+2)*x) (hx : ¬ r ∣ x) (i : ℕ) :
    ∃ k' X : ℕ, p^k' = 1 + r^(a+2+i)*X ∧ ¬r ∣ X := by
  induction i with
  | zero => exact ⟨k,x,h,hx⟩
  | succ i ih =>
    obtain ⟨u,y,hu,hy⟩ := ih
    have he : p^u = 1+r^2*(r^(a+i)*y) := by
      rw [hu,show a+2+i = a+i+2 by omega,pow_add]
      ring
    obtain ⟨w,hw⟩ := expand_power r (r^(a+i)*y) r
    refine ⟨u*r,y*(1+r*w),?_,?_⟩
    · rw [pow_mul,he,hw,show a+2+i.succ = a+i+3 by omega,pow_add]
      ring
    · rw [hr.dvd_mul]
      exact not_or_intro hy (fun hd => hr.not_dvd_one
        ((Nat.dvd_add_left (Nat.dvd_mul_right r w)).mp (by simpa [add_comm] using hd)))

/-- A power of p whose difference from one has exact r-valuation b,
chosen so that the next power of r is one modulo the numerator s. -/
theorem choose_powers {p r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hs : 0 < s) (hcs : r.Coprime s) :
    ∃ k b X C : ℕ, p^k = 1+r^b*X ∧ r^(b+1) = 1+s*C ∧ r.Coprime X := by
  let u := (r^2).totient
  have hu : 0 < u := Nat.totient_pos.mpr (Nat.pow_pos hr.pos)
  have ha : 1 < p^u := Nat.one_lt_pow hu.ne' hp.one_lt
  have hd : r^2 ∣ p^u-1 := (Nat.modEq_iff_dvd' ha.le).mp
    (Nat.ModEq.pow_totient (((Nat.coprime_primes hp hr).mpr hne).pow_right 2)).symm
  obtain ⟨z,hz⟩ := hd
  have hn : z ≠ 0 := by
    intro he
    rw [he,mul_zero] at hz
    omega
  obtain ⟨a,x,hx,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn r hr.ne_one
  have h : p^u = 1 + r^(a+2)*x := by
    rw [he] at hz
    calc
      p^u = 1 + r^2*(r^a*x) := by omega
      _ = _ := by rw [pow_add]; ring
  let i := s.totient*(a+3) - (a+3)
  have hi : a+2+i+1 = s.totient*(a+3) := by
    have hle := Nat.le_mul_of_pos_left (a+3) (Nat.totient_pos.mpr hs)
    unfold i
    omega
  obtain ⟨k,X,hk,hX⟩ := raise_exact hr h hx i
  have hd' : s ∣ r^(a+2+i+1)-1 := by
    apply (Nat.modEq_iff_dvd' (Nat.pow_pos hr.pos)).mp
    rw [hi,pow_mul]
    simpa using ((Nat.ModEq.pow_totient hcs).pow (a+3)).symm
  obtain ⟨C,hC⟩ := hd'
  refine ⟨k,a+2+i,X,C,hk,?_,hr.coprime_iff_not_dvd.mpr hX⟩
  have hp' : 0 < r^(a+2+i+1) := Nat.pow_pos hr.pos
  omega

end LU.Arithmetic
