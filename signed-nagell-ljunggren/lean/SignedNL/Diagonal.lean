import SignedNL.Residue

/-! A necessary condition on reductions at roots of the fifth cyclotomic
polynomial. The signed residue a is fixed across all moduli. -/
namespace SignedNL

def FifthCondition (x a : ℤ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (r : ℕ), (m:ℤ) ∣ phi5 r →
  ∃ z : ℤ, x ≡ (r:ℤ) + (a-r) * z^5 [ZMOD (m:ℤ)]

namespace Diagonal
open Check

abbrev Tests := List (ℕ × ℕ)
abbrev Rows := List (ℕ × Tests)

def line (a : ℤ) (r : ℕ) (t : ℤ) : ℤ := r + (a-r)*t^5

theorem line_congr {a : ℤ} {r m : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (m:ℤ)]) :
    line a r x ≡ line a r y [ZMOD (m:ℤ)] :=
  (h.pow 5 |>.mul_left (a-r)).add_left _

def goodTest (m : ℕ) (a : ℤ) (k : ℕ × ℕ) : Bool :=
  (res m (phi5 k.1) == 0) && covers m k.2 (line a k.1)

def allowed (ts : Tests) (i : ℕ) : Bool := ts.all (fun k => bit k.2 i)

def goodRow (a : ℤ) (p : ℕ × Tests) : Bool :=
  decide (0 < p.1) && p.2.all (goodTest p.1 a) &&
    allLT p.1 (fun i => !allowed p.2 i || (i == res p.1 a))

theorem row_ok {x a : ℤ} {p : ℕ × Tests} (hp : goodRow a p = true)
    (cond : FifthCondition x a) : p.1 ∣ (x-a).natAbs := by
  simp only [goodRow,Bool.and_eq_true,decide_eq_true_eq] at hp
  rcases hp with ⟨⟨pos,ok⟩,all⟩
  have pass : allowed p.2 (res p.1 x) = true := by
    apply List.all_eq_true.mpr
    intro k h
    have w := List.all_eq_true.mp ok k h
    simp only [goodTest,Bool.and_eq_true,beq_iff_eq] at w
    have dv : (p.1:ℤ) ∣ phi5 k.1 := by
      rw [← Int.modEq_zero_iff_dvd, ← res_iff pos]
      simpa [res] using w.1
    obtain ⟨z,hz⟩ := cond p.1 pos k.1 dv
    rw [res_eq hz]
    exact cover_ok pos w.2 (fun {_ _} e => line_congr e) z
  have chk := all_ok (f:=fun i => !allowed p.2 i || (i == res p.1 a)) all (res_lt pos x)
  change ((!allowed p.2 (res p.1 x)) || (res p.1 x == res p.1 a)) = true at chk
  simp [pass] at chk
  have div := Int.modEq_iff_dvd.mp ((res_iff pos x a).mp chk).symm
  simpa using Int.natAbs_dvd_natAbs.mpr div

def modulus : Rows → ℕ
  | [] => 1
  | p::ps => p.1 * modulus ps

def cert (a : ℤ) : Rows → Bool
  | [] => true
  | p::ps => goodRow a p && (Nat.gcd p.1 (modulus ps) == 1) && cert a ps

theorem cert_ok {x a : ℤ} {ps : Rows} (h : cert a ps = true)
    (c : FifthCondition x a) : modulus ps ∣ (x-a).natAbs := by
  induction ps with
  | nil => exact one_dvd _
  | cons p ps ih =>
    simp only [cert,Bool.and_eq_true,beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1.2 (row_ok h.1.1 c) (ih h.2)

theorem impossible {x a : ℤ} {rows : Rows} (c : FifthCondition x a)
    (s : (x-a).natAbs < 2^141) (d : 0 < (x-a).natAbs)
    (certified : cert a rows = true) (large : 2^141 < modulus rows) : False :=
  (not_le.mpr (lt_trans s large)) (Nat.le_of_dvd d (cert_ok certified c))

end Diagonal
end SignedNL
