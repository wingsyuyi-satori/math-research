module

public import IVBase.Integral

@[expose] public section

/-!
# Paper IV. Generation

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.DirichletPrime
section
namespace LU.Arithmetic.Dirichlet

def PrimesInAP : Prop :=
  ∀ (n : ℕ) (a q : ℤ), q ≠ 0 → IsCoprime a q →
    ∃ p > n, p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]

theorem coprime_of_congr {u v d : ℤ} (hu : IsCoprime u d)
    (h : u ≡ v [ZMOD d]) : IsCoprime v d := by
  obtain ⟨k, hk⟩ := h.dvd
  rw [show v = u+d*k by omega]
  exact hu.add_mul_left_left k

theorem crt_prime (ap : PrimesInAP) (n : ℕ) (u v d f : ℤ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hc : IsCoprime d f)
    (hu : IsCoprime u d) (hv : IsCoprime v f) :
    ∃ R > n, R.Prime ∧ (R : ℤ) ≡ u [ZMOD d] ∧ (R : ℤ) ≡ v [ZMOD f] := by
  obtain ⟨i,j,hij⟩ := hc
  let z := u+d*((v-u)*i)
  have h₁ : u ≡ z [ZMOD d] := by simp [z]
  have h₂ : v ≡ z [ZMOD f] := by
    refine Int.modEq_iff_dvd.mpr ⟨(u-v)*j, ?_⟩
    unfold z
    linear_combination (v-u)*hij
  obtain ⟨R,hR,hr,hz⟩ := ap n z (d*f) (mul_ne_zero hd hf)
    ((coprime_of_congr hu h₁).mul_right (coprime_of_congr hv h₂))
  exact ⟨R,hR,hr,(hz.of_dvd (dvd_mul_right _ _)).trans h₁.symm,
    (hz.of_dvd (dvd_mul_left _ _)).trans h₂.symm⟩

theorem first_prime (ap : PrimesInAP) (s a b : ℤ) (hs : s ≠ 0)
    (hb : ¬ 2 ∣ b) (ha : a ≡ 1 [ZMOD s]) (hc : IsCoprime a (s*b)) :
    ∃ A k : ℕ, A.Prime ∧ 0 < k ∧ A = 4*k+3 ∧
      a ≡ -(A : ℤ) [ZMOD s*b] ∧ IsCoprime b (A : ℤ) := by
  obtain ⟨x,hx⟩ := ha.symm.dvd
  obtain ⟨l,hl⟩ : ∃ l : ℤ, b = 2*l+1 := ⟨b/2, by omega⟩
  let d := a+s*b*(-b*x)
  have hd : a ≡ d [ZMOD s*b] := by simp [d]
  have hd₄ : d ≡ 1 [ZMOD 4] := by
    refine Int.modEq_iff_dvd.mpr ⟨s*x*(l^2+l), ?_⟩
    unfold d
    rw [hl]
    linear_combination -hx
  have hc₄ : IsCoprime d 4 := coprime_of_congr isCoprime_one_left hd₄.symm
  have hb₀ : b ≠ 0 := by omega
  obtain ⟨A,hA,hp,h⟩ := ap 3 (-d) (s*b*4) (by positivity)
    ((coprime_of_congr hc hd).mul_right hc₄).neg_left
  have h₁ := (h.of_dvd (dvd_mul_right (s*b) 4)).neg
  rw [neg_neg] at h₁
  have h₂ := (h.of_dvd (dvd_mul_left 4 (s*b))).trans hd₄.neg
  have h₃ : a ≡ -(A : ℤ) [ZMOD s*b] := hd.trans h₁.symm
  have h₄ := (coprime_of_congr hc h₃).of_mul_right_right.neg_left
  rw [neg_neg] at h₄
  unfold Int.ModEq at h₂
  exact ⟨A,(A-3)/4,hp,by omega,by omega,h₃,h₄.symm⟩

theorem choose_sign {A k : ℕ} (hA : A.Prime) (hAk : A = 4*k+3) {b : ℤ}
    (hb : IsCoprime b (A : ℤ)) :
    ∃ z : ℤ, (z = b ∨ z = -b) ∧ IsCoprime z (A : ℤ) ∧
      z^(2*k+1) ≡ 1 [ZMOD A] := by
  have h := Int.ModEq.pow_card_sub_one_eq_one hA hb
  have hdiv : (A : ℤ) ∣ (b^(2*k+1)-1)*(b^(2*k+1)+1) := by
    rw [show (b^(2*k+1)-1)*(b^(2*k+1)+1) = b^(A-1)-1 by
      rw [show A-1 = (2*k+1)*2 by omega, pow_mul]
      ring]
    exact h.symm.dvd
  rcases (Nat.prime_iff_prime_int.mp hA).dvd_or_dvd hdiv with h₁|h₂
  · exact ⟨b, Or.inl rfl, hb, (Int.modEq_iff_dvd.mpr h₁).symm⟩
  · refine ⟨-b, Or.inr rfl, hb.neg_left, ?_⟩
    rw [(show Odd (2*k+1) from ⟨k, rfl⟩).neg_pow]
    apply Int.modEq_iff_dvd.mpr
    rwa [sub_neg_eq_add, add_comm]

theorem second_prime (ap : PrimesInAP) (n : ℕ) {A k : ℕ}
    (hA : A.Prime) (hAk : A = 4*k+3) {b : ℤ} (hb : IsCoprime b (A : ℤ)) :
    ∃ p > n, p.Prime ∧ ((p : ℤ) ≡ b [ZMOD A] ∨ (p : ℤ) ≡ -b [ZMOD A]) ∧
      p^(2*k+1) ≡ 1 [MOD A] := by
  obtain ⟨z,hz,hc,he⟩ := choose_sign hA hAk hb
  obtain ⟨p,hp,hpr,h⟩ := ap n z A (by exact_mod_cast hA.ne_zero) hc
  refine ⟨p,hp,hpr,?_,?_⟩
  · rcases hz with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
  · apply Int.natCast_modEq_iff.mp
    push_cast
    exact (h.pow _).trans he

end LU.Arithmetic.Dirichlet
end

-- From Next.DirichletLift
section
namespace LU.Arithmetic.Dirichlet

private theorem combine {x y d n : ℕ} (h : x ≡ y [MOD d])
    (hq : x / d ≡ y / d [MOD n]) : x ≡ y [MOD d * n] := by
  have hr : x % d = y % d := h
  have ht := (hq.mul_left' d).add_left (x % d)
  rw [Nat.mod_add_div, hr, Nat.mod_add_div] at ht
  exact ht

theorem lift_power {p u A R : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : 1 < u) (hd : p ∣ u - 1) (hpu : p.Coprime u) (hpA : p.Coprime A)
    (hR : R ≡ A [MOD p ^ padicValNat p (u-1)]) (m : ℕ) :
    ∃ j : ℕ, j < p^m ∧ A*u^j ≡ R [MOD p^m] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p (u-1)
  have hu₁ : 1 ≡ u [MOD p^e] := (Nat.modEq_iff_dvd' hu.le).mpr pow_padicValNat_dvd
  have hA (i : ℕ) : A ≡ A*u^i [MOD p^e] := by
    simpa only [one_pow, mul_one] using (hu₁.pow i).mul_left A
  have hp0 : 0 < p^m := pow_pos hp.pos _
  let f : Fin (p^m) → Fin (p^m) :=
    fun i => ⟨A*u^i.val / p^e % p^m, Nat.mod_lt _ hp0⟩
  have hsep {i j : Fin (p^m)} (hlt : i.val < j.val) (heq : f i = f j) : False := by
    have hq : A*u^i.val / p^e ≡ A*u^j.val / p^e [MOD p^m] := congrArg Fin.val heq
    have h := combine ((hA i.val).symm.trans (hA j.val)) hq
    let k := j.val - i.val
    have hk : k ≠ 0 := by unfold k; omega
    have hmul : A*u^i.val * 1 ≡ A*u^i.val * u^k [MOD p^(e+m)] := by
      rw [mul_one, mul_assoc, ← pow_add, show i.val + k = j.val by unfold k; omega, pow_add p]
      exact h
    have hcop : (p^(e+m)).Coprime (A*u^i.val) :=
      (hpA.mul_right (hpu.pow_right _)).pow_left _
    have hdiv := (Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hmul).dvd'
    have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hk hu))).mp hdiv
    have hlte := padicValNat.pow_sub_pow ho hu hd (hp.coprime_iff_not_dvd.mp hpu) hk
    rw [one_pow] at hlte
    rw [hlte] at hv
    have hdk : p^m ∣ k := (padicValNat_dvd_iff_le hk).mpr (Nat.le_of_add_le_add_left hv)
    have hk' := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdk
    unfold k at hk'
    omega
  have hi : Function.Injective f := by
    intro i j heq
    rcases lt_trichotomy i.val j.val with hl|he|hg
    · exact (hsep hl heq).elim
    · exact Fin.ext he
    · exact (hsep hg heq.symm).elim
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hi ⟨R / p^e % p^m, Nat.mod_lt _ hp0⟩
  have hq : A*u^j.val / p^e ≡ R / p^e [MOD p^m] := congrArg Fin.val hj
  exact ⟨j.val, j.isLt, (combine ((hA j.val).symm.trans hR.symm) hq).of_mul_left _⟩

end LU.Arithmetic.Dirichlet
end

-- From Next.DirichletBridge
section
namespace LU.Arithmetic.Dirichlet

private theorem coprime_lt {n p : ℕ} (hp : p.Prime) (hn : 0 < n) (hlt : n < p) :
    p.Coprime n :=
  hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr hlt) (Nat.le_of_dvd hn h))

private theorem exponent {A p k R : ℕ} (hk : 0 < k)
    (hord : p^(2*k+1) ≡ 1 [MOD A]) (hp : 0 < p) (hR : R.Prime) (hr : p < R)
    (hd : 2*k+1 ∣ R+1) :
    p^((R-1)*k) ≡ p [MOD A] ∧ p^((R-1)*k) ≡ 1 [MOD R] := by
  have h₀ : 0 < R-1 := by have := hR.one_lt; omega
  have h₁ : 0 < (R-1)*k := Nat.mul_pos h₀ hk
  have h₂ : 2*k+1 ∣ (R-1)*k-1 := by
    rw [Nat.dvd_add_iff_left (dvd_refl (2*k+1)),
      show (R-1)*k-1+(2*k+1) = (R-1)*k+2*k by omega, ← Nat.add_mul,
      show R-1+2 = R+1 by omega]
    exact dvd_mul_of_dvd_left hd k
  obtain ⟨l,hl⟩ := h₂
  constructor
  · rw [show (R-1)*k = (2*k+1)*l+1 by omega, pow_succ, pow_mul]
    simpa only [one_pow, one_mul] using (hord.pow l).mul_right p
  · rw [pow_mul]
    simpa only [one_pow] using
      (Nat.ModEq.pow_card_sub_one_eq_one hR (coprime_lt hR hp hr).symm).pow k

theorem bridge (ap : PrimesInAP) {s t A k p : ℕ} (hs : 0 < s) (ht : 1 < t)
    (hst : s.Coprime t) (hk : 0 < k) (hA : A = 4*k+3)
    (hp : p.Prime) (hbig : A+s+t < p) (hord : p^(2*k+1) ≡ 1 [MOD A]) :
    ∃ R m i : ℕ, p^m ≡ p [MOD A] ∧ s ∣ t^i-1 ∧
      A*t^i ≡ R [MOD p^m] ∧ (R : ℤ) ≡ -1 [ZMOD s] ∧
      p^m ≡ 1 [MOD R] ∧ s.Coprime (p^m) := by
  have hps := coprime_lt hp hs (by omega)
  have hpt := coprime_lt hp (n := t) (by omega) (by omega)
  have hpA := coprime_lt hp (n := A) (by omega) (by omega)
  have hpk := coprime_lt hp (n := 2*k+1) (by omega) (by omega)
  let K := (p-1)*s.totient
  let u := t^K
  have hK : 0 < K := Nat.mul_pos (by omega) (Nat.totient_pos.mpr hs)
  have hu : 1 < u := Nat.one_lt_pow hK.ne' ht
  have hu₁ : u ≡ 1 [MOD p] := by
    unfold u K
    rw [pow_mul]
    simpa only [one_pow] using
      (Nat.ModEq.pow_card_sub_one_eq_one hp hpt.symm).pow s.totient
  have hu₂ : u ≡ 1 [MOD s] := by
    unfold u K
    rw [Nat.mul_comm (p-1), pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hst.symm).pow (p-1)
  let e := padicValNat p (u-1)
  have hdf : (s*(2*k+1)).Coprime (p^e) := ((hps.mul_right hpk).symm).pow_right _
  have haf : A.Coprime (p^e) := hpA.symm.pow_right _
  have hp₀ := hp.pos
  obtain ⟨R,hr,hR,h₁,h₂⟩ := crt_prime ap p (-1) A (↑(s*(2*k+1) : ℕ)) (↑(p^e : ℕ))
    (by positivity) (by positivity) hdf.isCoprime isCoprime_one_left.neg_left haf.isCoprime
  rw [Nat.cast_mul] at h₁
  have hRs := h₁.of_dvd (dvd_mul_right (s : ℤ) _)
  have hRk := h₁.of_dvd (dvd_mul_left (↑(2*k+1 : ℕ) : ℤ) _)
  have hd : 2*k+1 ∣ R+1 := by
    have h : ((↑(2*k+1 : ℕ) : ℤ)) ∣ (R : ℤ)+1 := by
      simpa only [sub_neg_eq_add] using hRk.symm.dvd
    exact_mod_cast h
  obtain ⟨h₃,h₄⟩ := exponent hk hord hp₀ hR hr hd
  obtain ⟨j,_,hj⟩ := lift_power hp (hp.odd_of_ne_two (by omega)) hu hu₁.symm.dvd'
    (hpt.pow_right K) hpA (Int.natCast_modEq_iff.mp h₂) ((R-1)*k)
  refine ⟨R,(R-1)*k,K*j,h₃,?_,?_,hRs,h₄,hps.symm.pow_right _⟩
  · rw [pow_mul]
    exact (show 1 ≡ u^j [MOD s] by simpa only [one_pow] using hu₂.symm.pow j).dvd'
  · rw [pow_mul t K j]
    exact hj

end LU.Arithmetic.Dirichlet
end

-- From Next.DirichletReduction
section
namespace LU.Arithmetic.Dirichlet

theorem reduce_of_progressions (ap : PrimesInAP) (s t : ℕ) (hs : 0 < s) (ht : 1 < t)
    (hst : s.Coprime t) (P : ℤ → ℤ → Prop) (base : P 1 0)
    (up : ∀ a b x : ℤ, P (a+(s : ℤ)*b*x) b → P a b)
    (down : ∀ a b y : ℤ, P a (b+a*y) → P a b)
    (sign : ∀ a b : ℤ, P a (-b) → P a b)
    (unit : ∀ (a b : ℤ) (k : ℕ), s ∣ t^k-1 → P ((t : ℤ)^k*a) b → P a b)
    (a b : ℤ) (ha : ∃ x : ℤ, a = 1+(s : ℤ)*x)
    (hc : a.natAbs.Coprime (s*b.natAbs)) : P a b := by
  have hup {r r' z : ℤ} (h : r ≡ r' [ZMOD (s : ℤ)*z]) (hp : P r' z) : P r z := by
    obtain ⟨x,hx⟩ := h.dvd
    apply up r z x
    rwa [show r+(s : ℤ)*z*x = r' by omega]
  have hdown {r z z' : ℤ} (h : z ≡ z' [ZMOD r]) (hp : P r z') : P r z := by
    obtain ⟨x,hx⟩ := h.dvd
    apply down r z x
    rwa [show z+r*x = z' by omega]
  have ha₁ : a ≡ 1 [ZMOD s] := by
    obtain ⟨x,hx⟩ := ha
    rw [hx]
    simp
  have hc' : IsCoprime a ((s : ℤ)*b) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]
    exact hc.gcd_eq_one
  have hodd (B : ℤ) (hb : ¬ 2 ∣ B) (hcop : IsCoprime a ((s : ℤ)*B)) : P a B := by
    obtain ⟨A,k,hpr,hk,hA,h₁,hBA⟩ := first_prime ap s a B
      (by exact_mod_cast hs.ne') hb ha₁ hcop
    obtain ⟨p,hbig,hp,h₂,hord⟩ := second_prime ap (A+s+t) hpr hA hBA
    obtain ⟨R,m,i,h₃,hi,h₄,hR,h₅,hsp⟩ := bridge ap hs ht hst hk hA hp hbig hord
    have hAs := (h₁.of_dvd (dvd_mul_right (s : ℤ) B)).symm.trans ha₁
    have hRs : -(R : ℤ) ≡ 1 [ZMOD s] := by simpa only [neg_neg] using hR.neg
    have hts : (t : ℤ)^i ≡ 1 [ZMOD s] := by
      have h : 1 ≡ t^i [MOD s] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ht.le)).mpr hi
      simpa only [Nat.cast_pow, Nat.cast_one] using Int.natCast_modEq_iff.mpr h.symm
    have hs₁ : (t : ℤ)^i * (-(A : ℤ)) ≡ -(R : ℤ) [ZMOD s] := by
      have h := hts.mul hAs
      rw [one_mul] at h
      exact h.trans hRs.symm
    have hp₁ : (t : ℤ)^i * (-(A : ℤ)) ≡ -(R : ℤ) [ZMOD (↑(p^m : ℕ))] := by
      rw [mul_neg, mul_comm, Int.neg_modEq_neg, ← Nat.cast_pow, ← Nat.cast_mul]
      exact Int.natCast_modEq_iff.mpr h₄
    have hAR : (t : ℤ)^i * (-(A : ℤ)) ≡ -(R : ℤ) [ZMOD (s : ℤ)*↑(p^m : ℕ)] :=
      (Int.modEq_and_modEq_iff_modEq_mul (by simpa only [Int.natAbs_natCast] using hsp)).mp
        ⟨hs₁,hp₁⟩
    have hfinish : P (-(R : ℤ)) (↑(p^m : ℕ)) := by
      apply hdown (z' := 1)
      · rw [Int.modEq_neg]
        simpa only [Nat.cast_one] using Int.natCast_modEq_iff.mpr h₅
      · apply hup (r' := 1)
        · simpa only [mul_one] using hRs
        · apply down 1 1 (-1)
          simpa using base
    have hnext : P (-(A : ℤ)) (p : ℤ) := by
      apply hdown (z' := ↑(p^m : ℕ))
      · rw [Int.modEq_neg]
        exact Int.natCast_modEq_iff.mpr h₃.symm
      · exact unit _ _ i hi (hup hAR hfinish)
    apply hup h₁
    rcases h₂ with h|h
    · exact hdown (Int.modEq_neg.mpr h.symm) hnext
    · exact sign _ _ (hdown (Int.modEq_neg.mpr h.symm) hnext)
  by_cases hb : 2 ∣ b
  · have ha₂ : ¬ 2 ∣ a := by
      intro h
      obtain ⟨u,v,he⟩ := hc'
      have hh : (2 : ℤ) ∣ u*a+v*((s : ℤ)*b) :=
        dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hb _) _)
      rw [he] at hh
      norm_num at hh
    apply down _ _ 1
    exact hodd _ (by rw [mul_one]; omega)
      (hc'.of_mul_right_left.mul_right (hc'.of_mul_right_right.add_mul_left_right 1))
  · exact hodd b hb hc'

end LU.Arithmetic.Dirichlet
end

-- From Next.Dirichlet
section
namespace LU.Arithmetic.Dirichlet

theorem progressions : PrimesInAP := by
  intro n a q hq hc
  have h₀ : q.natAbs ≠ 0 := Int.natAbs_eq_zero.not.mpr hq
  have ha : IsCoprime a (q.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total q 0 with h|h
    · rw [abs_of_nonpos h]
      exact hc.neg_right
    · rwa [abs_of_nonneg h]
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq n h₀ ha
  refine ⟨p,hp,hpr,?_⟩
  rw [Int.natCast_natAbs] at he
  rcases le_total q 0 with h|h
  · rwa [abs_of_nonpos h, Int.modEq_neg] at he
  · rwa [abs_of_nonneg h] at he

theorem reduce (s t : ℕ) (hs : 0 < s) (ht : 1 < t)
    (hst : s.Coprime t) (P : ℤ → ℤ → Prop) (base : P 1 0)
    (up : ∀ a b x : ℤ, P (a+(s : ℤ)*b*x) b → P a b)
    (down : ∀ a b y : ℤ, P a (b+a*y) → P a b)
    (sign : ∀ a b : ℤ, P a (-b) → P a b)
    (unit : ∀ (a b : ℤ) (k : ℕ), s ∣ t^k-1 → P ((t : ℤ)^k*a) b → P a b)
    (a b : ℤ) (ha : ∃ x : ℤ, a = 1+(s : ℤ)*x)
    (hc : a.natAbs.Coprime (s*b.natAbs)) : P a b :=
  reduce_of_progressions progressions s t hs ht hst P base up down sign unit a b ha hc

end LU.Arithmetic.Dirichlet
end

-- From Next.RelativeGeneration
section
namespace LU.Arithmetic.Local

open LU.Parabolic

theorem integer_reduction (s t : ℕ) (hs : 0 < s) (ht : 1 < t)
    (hc : s.Coprime t) : IntegralReduction s t := by
  intro a b ha hb
  refine Dirichlet.reduce s t hs ht hc (fun x y => Column s t x y) ?_ ?_ ?_ ?_ ?_ a b ha hb
  · simpa using (Column.base : Column s t 1 0)
  · intro x y c h
    simp only [Int.cast_add,Int.cast_mul] at h
    exact (Column.up_iff (int_mem t c)).mp h
  · intro x y c h
    simp only [Int.cast_add,Int.cast_mul] at h
    exact (Column.down_iff (int_mem t c)).mp h
  · intro x y h
    have hn : (-1:ℚ) ∈ loc t := (loc t).neg_mem (loc t).one_mem
    simpa using h.scale_b hn hn (by norm_num)
  · intro x y k hd h
    obtain ⟨hu,hv,he⟩ := pow_unit ht k
    obtain ⟨r,_,hr⟩ := pow_quotient ht hd
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h
    exact (Column.scale_a_iff hu hv he (nat_mem t r) (by simpa using hr)).mp h

theorem elementary_nat (s t : ℕ) (hs : 0 < s) (ht : 1 < t)
    (hc : s.Coprime t) : elementary s t = level s t :=
  le_antisymm (elementary_le_level _ _) (level_le_elementary_of_integral s t hs ht hc
    (integer_reduction s t hs ht hc))

theorem level_neg (s : ℤ) (t : ℕ) : level (-s) t = level s t := by
  have h (z : ℤ) : level (-z) t ≤ level z t := by
    rintro g ⟨a,b,c,d,ha,hb,hc,hd,he⟩
    exact ⟨-a,b,-c,-d,(loc t).neg_mem ha,hb,(loc t).neg_mem hc,(loc t).neg_mem hd,
      by simpa using he⟩
  exact le_antisymm (h s) (by simpa using h (-s))

theorem elementary_neg (s : ℤ) (t : ℕ) : elementary (-s) t = elementary s t := by
  have h (z : ℤ) : elementary (-z) t ≤ elementary z t := by
    apply (Subgroup.closure_le _).mpr
    rintro g ⟨x,hx,rfl | rfl⟩
    · exact elem_upper z hx
    · simpa using elem_lower z ((loc t).neg_mem hx)
  exact le_antisymm (h s) (by simpa using h (-s))

theorem level_natAbs (s : ℤ) (t : ℕ) : level s.natAbs t = level s t := by
  rw [Int.natCast_natAbs]
  rcases le_total s 0 with h|h
  · rw [abs_of_nonpos h,level_neg]
  · rw [abs_of_nonneg h]

theorem elementary_natAbs (s : ℤ) (t : ℕ) : elementary s.natAbs t = elementary s t := by
  rw [Int.natCast_natAbs]
  rcases le_total s 0 with h|h
  · rw [abs_of_nonpos h,elementary_neg]
  · rw [abs_of_nonneg h]

theorem relative_generation (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 1 < t)
    (hc : s.natAbs.Coprime t) : elementary s t = level s t := by
  rw [← elementary_natAbs,← level_natAbs]
  exact elementary_nat _ _ (Int.natAbs_pos.mpr hs) ht hc

theorem congruence_iff {s : ℤ} {t : ℕ} (hs : s ≠ 0) (ht : 1 < t)
    (hc : s.natAbs.Coprime t) :
    group (s/t) = level s t ↔ upper (1/(t:ℚ)) ∈ group (s/t) := by
  rw [← relative_generation s t hs ht hc, elementary_iff hs ht hc, signed_lifting s t hs ht hc]

end LU.Arithmetic.Local
end

-- From Next.MembershipTests
section
namespace LU.Arithmetic.Local

open LU.Parabolic Matrix.SpecialLinearGroup

open LU.Continuant

variable {s : ℤ} {t : ℕ}

theorem fractional_of_minus_one (hs : s ≠ 0) (ht : 1 < t) (hc : s.natAbs.Coprime t)
    {g : SL2Q} (hg : g ∈ group (s/t)) (hm : g.val 1 1 = -1) :
    fractional (s/t) := by
  obtain ⟨a,b,c,d,_,_,_,hd,he⟩ := group_le_level s ht hg
  have hz : 1+(s:ℚ)*d = -1 := by rw [he] at hm; exact hm
  have hs₂ : s ∣ (2:ℤ) := by
    apply cancel_level hc ((loc t).neg_mem hd)
    push_cast
    linear_combination hz
  have ht₂ : (2:ℤ) ∣ (t:ℤ)*(t-1) := even_iff_two_dvd.mp (Int.even_mul_pred_self _)
  have hst : s ∣ (t:ℤ)-1 := Int.dvd_of_dvd_mul_right_of_gcd_one (dvd_trans hs₂ ht₂) (by
    rw [Int.gcd_def,Int.natAbs_natCast]; exact hc.gcd_eq_one)
  obtain ⟨m,hc'⟩ := hst
  have he' : (t:ℚ)-1 = s*m := by exact_mod_cast hc'
  have hq : (s:ℚ)/t ≠ 0 := div_ne_zero (by exact_mod_cast hs) (by positivity)
  have hlow : lower (s/t) ∈ group (s/t) := by simpa using lower_mem ((s:ℚ)/t) 1
  have hprod := (group _).mul_mem hlow (upper_mem _ (-m))
  have he'' : (lower (s/t)*upper (-m:ℤ)).val 1 1 = 1/(t:ℚ) := by
    simp [coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    field_simp
    linear_combination he'
  apply fractional_of_reciprocal (Nat.one_lt_pow (by decide : 2 ≠ 0) ht)
  have hr := reciprocal_shift hq hprod (↑(t^2 : ℕ) : ℤ)
  rw [Int.cast_natCast] at hr
  apply hr
  rw [he'']
  push_cast
  field_simp

end LU.Arithmetic.Local
end
