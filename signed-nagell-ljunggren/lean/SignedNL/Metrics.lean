import SignedNL.Statement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The exact discrete and archimedean quantities for the two profiles. -/
namespace SignedNL
open Real
noncomputable section

def B (x : ℤ) (n : ℕ) := (x^n - 1).natAbs
def D (x : ℤ) := (x-1).natAbs
def L (x : ℤ) := Real.log x.natAbs
def deficit (n : ℕ) : ℝ := max 0 (1 - (n:ℝ)/6)

def archCost (x : ℤ) (n : ℕ) : ℝ :=
  (n:ℝ)/6*L x + log (1 + exp (-((n:ℝ)/3)*L x))/2 + log 3/4

inductive Profile where
  | X | P
  deriving DecidableEq

def Profile.mass : Profile → ℝ
  | .X => 3/2
  | .P => 1511/1386

def Profile.W : Profile → ℝ
  | .X => 1/2
  | .P => 440/1511

def Profile.r : Profile → ℝ
  | .X => 0
  | .P => 0.0528

def Profile.e2 (a : Profile) : ℝ :=
  match a with
  | .X => 1/6
  | .P => a.W+a.r

def Profile.e3 (a : Profile) : ℝ :=
  match a with
  | .X => 5/36
  | .P => a.W/2

def Profile.ceiling : Profile → ℝ
  | .X => -0.31891
  | .P => -0.25551

inductive Mode where
  | three | five | seven
  deriving DecidableEq

namespace Mode

def a : Mode → Profile
  | .three => .X
  | .five | .seven => .P

def k : Mode → ℕ
  | .three => 3
  | .five => 5
  | .seven => 7

def g : Mode → ℝ
  | .three => 0.20018
  | .five => 0.2084
  | .seven => 0.2148

def length (s : Mode) (n : ℕ) : Prop :=
  match s with
  | .three => 7 ≤ n ∧ Nat.Coprime n 6
  | .five | .seven => n = 5

theorem admissible {s : Mode} {n : ℕ} (h : s.length n) : 5 ≤ n ∧ Nat.Coprime n 6 := by
  cases s <;> simp only [length] at h
  · exact ⟨by omega,h.2⟩
  · subst n; decide
  · subst n; decide

def slope (s : Mode) (n : ℕ) : ℝ :=
  ((n:ℝ)-1)*s.g + s.a.r - (n:ℝ)/6 - s.a.W * deficit n

def price (s : Mode) : ℝ :=
  log 3/4 + s.a.ceiling + s.a.e2*log 2 + s.a.e3*log 3 + 0.0001

end Mode

theorem B_factor (x : ℤ) (n : ℕ) : B x n = N x n * D x := by
  rw [B,← repunit_mul,Int.natAbs_mul]
  rfl

theorem D_pos {x : ℤ} (hx : 10000 ≤ x.natAbs) : 0 < D x := by unfold D; omega

theorem B_lower {x : ℤ} {n : ℕ} (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) :
    100000000 ≤ B x n ∧ x.natAbs ^ n ≤ B x n + 1 := by
  have hpow : 10001*10000 ≤ x.natAbs ^ n := by
    have ht := (Nat.pow_le_pow_left hx 3).trans
      (Nat.pow_le_pow_right (by omega : 0 < x.natAbs) (show 3 ≤ n by omega))
    omega
  rw [← Int.natAbs_pow] at hpow ⊢
  unfold B
  omega

theorem N_pos {x : ℤ} {n : ℕ} (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) :
    0 < N x n := by
  have h := (B_lower hx hn).1
  rw [B_factor] at h
  exact Nat.pos_of_ne_zero (by intro he; simp [he] at h)

theorem L_lower {x : ℤ} (hx : 10000 ≤ x.natAbs) : 9.21 < L x := by
  have z : (10000:ℝ) ≤ x.natAbs := by exact_mod_cast hx
  have b : log (10000:ℝ) = 4 * (log 2+log 5) := by
    rw [show (10000:ℝ) = (2*5)^4 by norm_num, log_pow,log_mul (by norm_num) (by norm_num)]
    norm_num
  have h : 9.21 < log (10000:ℝ) := by
    linarith only [b,log_two_gt_d9,log_five_gt_d9]
  exact lt_of_lt_of_le h (log_le_log (by norm_num) z)

theorem log_inc {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ (1+t)*b) :
    log a ≤ log b + t := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  linarith only [h,(div_le_iff₀ hb).mpr hle]

theorem log_B {x : ℤ} {n : ℕ} (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) :
    (n:ℝ)*L x - 0.00000001 ≤ log (B x n : ℝ) := by
  obtain ⟨h,h'⟩ := B_lower hx hn
  have hb : (100000000:ℝ) ≤ B x n := by exact_mod_cast h
  have hbr : (x.natAbs:ℝ)^n ≤ (B x n:ℝ)+1 := by exact_mod_cast h'
  have h0 : 0 < x.natAbs := by omega
  have ht := log_inc (a:=(x.natAbs:ℝ)^n) (b:=(B x n:ℝ)) (t:=0.00000001)
    (by positivity) (by linarith) (by linarith)
  rw [log_pow] at ht
  unfold L
  linarith

theorem log_D {x : ℤ} (hx : 10000 ≤ x.natAbs) :
    log (D x : ℝ) ≤ L x + 0.0001 := by
  have h : (D x:ℝ) ≤ (x.natAbs:ℝ)+1 := by
    exact_mod_cast (show D x ≤ x.natAbs+1 by unfold D; omega)
  have h' : (10000:ℝ) ≤ x.natAbs := by exact_mod_cast hx
  exact log_inc (by exact_mod_cast D_pos hx) (by linarith) (by linarith)

theorem arch_upper {x : ℤ} {n : ℕ} (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) :
    archCost x n ≤ (n:ℝ)/6*L x + 0.00005 + log 3/4 := by
  have h : (10000:ℝ) ≤ x.natAbs := by exact_mod_cast hx
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < L x := by linarith [L_lower hx]
  have eh : exp (-((n:ℝ)/3)*L x) ≤ 0.0001 := by
    calc
      _ ≤ exp (-L x) := exp_le_exp.mpr (by nlinarith)
      _ = 1/(x.natAbs:ℝ) := by
        rw [exp_neg,L,exp_log (by linarith : 0 < (x.natAbs:ℝ)),one_div]
      _ ≤ _ := (div_le_iff₀ (by linarith : (0:ℝ)<x.natAbs)).mpr (by linarith)
  have he := log_le_sub_one_of_pos
    (show 0 < 1 + exp (-((n:ℝ)/3)*L x) by positivity)
  unfold archCost
  linarith

end
end SignedNL
