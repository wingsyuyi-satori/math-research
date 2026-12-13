module

public import LUPlus.Arithmetic.Entry
public import LUPlus.Arithmetic.Powers
public import Mathlib.Data.Int.GCD

@[expose] public section

/-!
# Transport of translation denominators

The modular calculation in Powers and a four-factor identity supply
a reciprocal translation for every prime dividing the denominator.
There is no restriction on the size of the rational parameter.
-/
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup

theorem bezout_shift {q : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (hc : a.natAbs.Coprime b) (h : upper ((a:ℚ)/b) ∈ group q) :
    upper (1/(b:ℚ)) ∈ group q := by
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  let u := a.gcdA b
  let v := a.gcdB b
  have eg := Int.gcd_eq_gcd_ab a b
  rw [Int.gcd_def,Int.natAbs_natCast,hc.gcd_eq_one] at eg
  have he : (1:ℚ) = a*(u:ℚ) + b*(v:ℚ) := by exact_mod_cast eg
  have hu := (group q).mul_mem ((group q).zpow_mem h u) (upper_mem q v)
  rw [upper_zpow,add_upper,show (u:ℚ) * (a / (b:ℚ)) + v = 1 / b by
    field_simp
    linear_combination -he] at hu
  exact hu

theorem divisor_shift {q : ℚ} {t m : ℕ} (ht : t ≠ 0) (hd : m ∣ t)
    (h : upper (1/(t:ℚ)) ∈ group q) :
    upper (1/(m:ℚ)) ∈ group q := by
  obtain ⟨v,rfl⟩ := hd
  have hn : (v:ℚ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul ht
  have hu := (group q).pow_mem h v
  rw [upper_pow, Nat.cast_mul, show (v:ℚ) * (1/((m:ℚ)*v)) = 1/m by
    rw [← div_div]; field_simp] at hu
  exact hu

private theorem solve_upper {q x y P : ℚ} (hp : P ≠ 0)
    (he : P = 1+x*(1+y))
    (ha : lower y ∈ group q)
    (hb : lower (-x*y/P) ∈ group q)
    (hc : lower (y/P) ∈ group q)
    (hd : upper P ∈ group q) : upper x ∈ group q := by
  have hi : upper 1 ∈ group q := by simpa using upper_mem q 1
  have hw : upper x * lower y * upper 1 * lower (-x*y/P) ∈ group q := by
    rw [change_prime_identity x y P hp he]
    exact (group q).mul_mem hc hd
  have cancel {g h : SL2Q} (hw : g*h ∈ group q) (hh : h ∈ group q) :
      g ∈ group q := by
    simpa using (group q).mul_mem hw ((group q).inv_mem hh)
  exact cancel (cancel (cancel hw hb) hi) ha

theorem change_prime {s t p r : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hp : p.Prime) (hr : r.Prime) (hd : r ∣ t)
    (h : upper (1/(p:ℚ)) ∈ group (s/t)) :
    upper (1/(r:ℚ)) ∈ group (s/t) := by
  by_cases hpr : p = r
  · exact hpr ▸ h
  obtain ⟨k,b,X,C,hk,hC,hX⟩ := choose_powers hp hr hpr hs (hc.of_dvd_right hd).symm
  obtain ⟨v,hv⟩ := hd
  have ht' : (t:ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hr' : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hq : (s:ℚ)/t ≠ 0 := div_ne_zero (by exact_mod_cast hs.ne') ht'
  have hpk : (p:ℚ)^k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  have h1 : (p:ℚ)^k = 1+(r:ℚ)^b*X := by exact_mod_cast hk
  have h2 : (r:ℚ)^(b+1) = 1+(s:ℚ)*C := by exact_mod_cast hC
  have h3 : (t:ℚ) = (r:ℚ)*v := by exact_mod_cast hv
  have ha := lower_mem ((s:ℚ)/t) ((C:ℤ)*t)
  have hb := (exchange_shift hq).mpr (powered_shift hq hp.ne_zero h (-((X:ℤ)*C*v)) k)
  have hd' := (exchange_shift hq).mpr (powered_shift hq hp.ne_zero h ((C:ℤ)*t) k)
  have hg := upper_mem ((s:ℚ)/t) ((p:ℤ)^k)
  push_cast at ha hb hd' hg
  apply bezout_shift (a:=X) hr.ne_zero (by simpa using hX.symm)
  rw [Int.cast_natCast]
  apply solve_upper (y := (s:ℚ)*C) hpk _ _ _ _ hg
  · rw [h1,← h2,pow_succ]
    field_simp
  · convert ha using 2
    field_simp
  · convert hb using 2
    field_simp
    rw [h3]
    ring
  · convert hd' using 2
    field_simp

theorem transport {s t p : ℕ} (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hp : p.Prime) (h : upper (1/(p:ℚ)) ∈ group (s/t)) :
    upper (1/(t:ℚ)) ∈ group (s/t) := by
  have hq : (s:ℚ)/t ≠ 0 := div_ne_zero (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne')
  refine Nat.recOnMul (motive := fun m => m ∣ t → upper (1/(m:ℚ)) ∈ group (s/t))
    ?_ ?_ ?_ ?_ t (dvd_refl t)
  · intro h0
    exact (ht.ne' (Nat.eq_zero_of_zero_dvd h0)).elim
  · intro _
    simpa using upper_mem ((s:ℚ)/t) 1
  · intro r hr hd
    exact change_prime hs ht hc hp hr hd h
  · intro a b ha hb hd
    have hda := dvd_trans (Nat.dvd_mul_right a b) hd
    have hdb := dvd_trans (Nat.dvd_mul_left b a) hd
    have hn := ne_zero_of_dvd_ne_zero ht.ne' hdb
    rw [Nat.cast_mul,← div_div]
    exact divide_shift hq hn (hb hdb) (ha hda)

/-- A concrete integral target always exists for a reduced input.
The displayed solution only uses the extended Euclidean algorithm. -/
theorem solve_target (s t : ℤ) (hc : s.gcd t = 1) :
    ∃ c d a : ℤ, 1+s*c=t*d ∧ c-1-d=t*a := by
  let r := s.gcdA t
  let w := s.gcdB t
  let v := (w+r)*t
  let c := -(t+1)*r*(1+v)
  let a := -(t+1)*(w+r)^2
  have he : 1 = s*r+t*w := by simpa [hc,r,w] using Int.gcd_eq_gcd_ab s t
  refine ⟨c,c-1-t*a,a,?_,by ring⟩
  unfold c a v
  linear_combination (t+1)*(1+(w+r)*t)*he

end LU.Arithmetic
