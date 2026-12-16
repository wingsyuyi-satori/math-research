import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic

/-! Kernel-checked certificates for residue images. The bit masks are
untrusted data. Each use proves the entire image lies in the indicated set. -/
namespace SignedNL

def phi5 (x : ℤ) : ℤ := x^4 + x^3 + x^2 + x + 1

theorem phi5_congr {x y : ℤ} {m : ℕ} (h : x ≡ y [ZMOD (m : ℤ)]) :
    phi5 x ≡ phi5 y [ZMOD (m : ℤ)] :=
  ((((h.pow 4).add (h.pow 3)).add (h.pow 2)).add h).add (Int.ModEq.refl _)

namespace Check

def allLT : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allLT n f

theorem all_ok {n i : ℕ} {f : ℕ → Bool} (h : allLT n f = true) (lt : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLT, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

def res (m : ℕ) (x : ℤ) : ℕ := (x % (m:ℤ)).toNat

theorem res_lt {m : ℕ} (h : 0 < m) (x : ℤ) : res m x < m := by
  have k := Int.emod_lt_of_pos x (show (0:ℤ) < m by omega)
  unfold res
  omega

theorem res_congr {m : ℕ} (h : 0 < m) (x : ℤ) :
    x ≡ (res m x : ℤ) [ZMOD (m:ℤ)] := by
  unfold res Int.ModEq
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]

theorem res_eq {m : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (m:ℤ)]) : res m x = res m y :=
  congrArg Int.toNat h

theorem res_iff {m : ℕ} (h : 0 < m) (x y : ℤ) :
    res m x = res m y ↔ x ≡ y [ZMOD (m:ℤ)] := by
  refine ⟨fun e => ?_,res_eq⟩
  have hx := res_congr h x
  rw [e] at hx
  exact hx.trans (res_congr h y).symm

theorem res_nat (m x : ℕ) : res m (x : ℤ) = x % m := by
  unfold res
  rw [← Int.natCast_emod, Int.toNat_natCast]

def bit (s j : ℕ) : Bool := (s / 2^j) % 2 == 1

def covers (m s : ℕ) (f : ℤ → ℤ) : Bool :=
  allLT m fun i => bit s (res m (f (i:ℤ)))

theorem cover_ok {m s : ℕ} {f : ℤ → ℤ} (pos : 0 < m)
    (cov : covers m s f = true)
    (ext : ∀ {a b : ℤ}, a ≡ b [ZMOD (m:ℤ)] → f a ≡ f b [ZMOD (m:ℤ)])
    (x : ℤ) : bit s (res m (f x)) = true := by
  rw [res_eq (ext (res_congr pos x))]
  exact all_ok (f := fun i => bit s (res m (f (i:ℤ)))) cov (res_lt pos x)

end Check
end SignedNL
