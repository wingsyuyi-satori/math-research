import Shuffle.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic

/-!
The interface below is a finite menu of tests for a *general* primitive
difference D = |X-Y|. It is an explicit hypothesis, not an axiom.
See the accompanying note for its derivation from Tian–Hu–Lian,
Proposition 4.3 and Lemmas 5.2–5.3.
-/
noncomputable section
namespace Shuffle
open Real
variable {W : ℕ}

/-- Closed form of the short-flag test (5,4,2.61) in equation (5.1). -/
def J10 : ℝ :=
  let w : ℝ := 2.61
  let T : ℝ := 3 * (24 / w^2)^4 / (4*((11/4)*(19/5))^2)
  (2*w - 5*(4/11 + 5/19) + w/4 * log T) / (287/209)

theorem J10_gt : (1.5455 : ℝ) < J10 := by
  let T : ℝ := 3 * (24 / (2.61:ℝ)^2)^4 / (4*((11/4)*(19/5))^2)
  have hb : (1.0142:ℝ)^4 < T := by unfold T; norm_num
  have hh := log_lt_log (by norm_num : (0:ℝ)<1.0142^4) hb
  rw [log_pow] at hh
  have h1 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<1.0142)
  change (1.5455:ℝ) < (2*2.61 - 5*(4/11 + 5/19) + 2.61/4 * log T) / (287/209)
  norm_num at hh h1
  linarith

/-- A mixture of U6, U9 and the test U10. -/
def Short (l d c g : ℝ) : Prop :=
  ∃ a b t : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ t ∧
    3*a + 4.5*b + 5*t ≤ l ∧ 2*a + 3.5*b + 4*t ≤ d ∧
    g ≤ c + 0.84090*a + 1.3743*b + J10*t

/-- A mixture of V6 and V7. -/
def Long (l d g : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    3*a + 3.5*b ≤ l ∧ 2*a + 2.5*b ≤ d ∧
    g ≤ 0.34854*a + 0.4235*b

def AllowedX (p : ℕ) (v g : ℝ) : Prop :=
  if p = 2 then Short (1+v/2) (v/2-1) 0 g
  else if p = 3 then 3 ≤ v ∧ Short ((v-3)/2) ((v-5)/2) (1/2) g
  else Short (v/2) (v/2-1) 0 g

def AllowedY (p : ℕ) (v g : ℝ) : Prop :=
  if p = 2 then Long (1+v/2) (v/2-1) g
  else if p = 3 then 3 ≤ v ∧ Long ((v-1)/2) ((v-3)/2) g
  else Long (v/2) (v/2-1) g

def AllowedD (p : ℕ) (v g : ℝ) : Prop :=
  if p = 2 then 2 ≤ v ∧ g ≤ 1/41
  else g ≤ -(19/41)*(max 0 (1-v/3) + (if p=3 then 1/2 else 0))

def Relevant (X Y D : ℕ) : Finset ℕ :=
  X.primeFactors ∪ Y.primeFactors ∪ D.primeFactors

def arch (M D : ℕ) : ℝ := if 131072*D ≤ M then 0.2331 else 0.2405

/-- Spectral input for primitive sums. The roles of X (short flags)
and Y (long flags) are fixed independently of their magnitudes. -/
def DihedralInput : Prop :=
  ∀ X Y D : ℕ, 0 < X → 0 < Y → 0 < D →
  X.Coprime Y → X.Coprime D → Y.Coprime D →
  (X=Y+D ∨ Y=X+D) → 125*D ≤ max X Y →
  2 ∈ Relevant X Y D → 3 ∈ Relevant X Y D →
  ∀ g : ℕ → ℝ,
  (∀ p ∈ X.primeFactors, AllowedX p (X.factorization p) (g p)) →
  (∀ p ∈ Y.primeFactors, AllowedY p (Y.factorization p) (g p)) →
  (∀ p ∈ D.primeFactors, AllowedD p (D.factorization p) (g p)) →
  (∑ p ∈ Relevant X Y D, g p * log p) <
    log (max X Y : ℕ) / 6 + arch (max X Y) D +
    0.1527*(log (min X Y : ℕ) - log (max X Y : ℕ)) + log 3 / 4 - 0.371

def bonus (W : ℕ) : ℝ := if 3 ∣ W then 0.3424 else 0.121
def loss (W : ℕ) : ℝ := if 3 ∣ W then 19/82 else 0.075

theorem short_two {v : ℝ} (hv : 18 ≤ v) :
    AllowedX 2 v (0.1527*v + bonus W) := by
  simp only [AllowedX, ite_true]
  refine ⟨0,0,(v+2)/10,le_rfl,le_rfl,by linarith,by linarith,by linarith,?_⟩
  have hh := mul_le_mul_of_nonneg_right J10_gt.le (show 0 ≤ (v+2)/10 by linarith)
  unfold bonus
  split <;> linarith

theorem short_three {v : ℝ} (hv : 9 ≤ v) (h : ¬3 ∣ W) :
    AllowedX 3 v (0.1527*v - loss W) := by
  norm_num [AllowedX,loss,h]
  refine ⟨by linarith,1,(v-9)/9,0,by norm_num,by linarith,le_rfl,?_⟩
  constructor
  · linarith
  constructor <;> linarith

theorem short_other {v : ℝ} {p : ℕ} (hv : 9 ≤ v) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    AllowedX p v (0.1527*v) := by
  rw [AllowedX,ite_eq_right h2,ite_eq_right h3]
  exact ⟨0,v/9,0,le_rfl,by linarith,le_rfl,by linarith,by linarith,by linarith⟩

theorem long_two {v : ℝ} (hv : 14 ≤ v) (h : ¬3 ∣ W) :
    AllowedY 2 v (0.0605*v + bonus W) := by
  simp only [AllowedY,bonus,ite_eq_right h,ite_true]
  exact ⟨0,(v+2)/7,le_rfl,by linarith,by linarith,by linarith,by linarith⟩

theorem long_three {v : ℝ} (hv : 7 ≤ v) (h : ¬3 ∣ W) :
    AllowedY 3 v (0.0605*v - loss W) := by
  norm_num [AllowedY,loss,h]
  exact ⟨by linarith,1,(v-7)/7,by norm_num,by linarith,by linarith,by linarith,by linarith⟩

theorem long_other {v : ℝ} {p : ℕ} (hv : 7 ≤ v) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    AllowedY p v (0.0605*v) := by
  rw [AllowedY,ite_eq_right h2,ite_eq_right h3]
  exact ⟨0,v/7,le_rfl,by linarith,by linarith,by linarith,by linarith⟩

theorem gap_allowed {p : ℕ} {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v)
    (h2 : p=2 → 2 ≤ u) (h3 : p=3 → 3 ∣ W) :
    AllowedD p v (-0.309*u + (if p=2 then bonus W else 0) - (if p=3 then loss W else 0)) := by
  unfold AllowedD
  by_cases hp : p=2
  · subst p
    have hh := h2 rfl
    norm_num [bonus]
    split <;> constructor <;> linarith
  rw [ite_eq_right hp,ite_eq_right hp]
  by_cases hq : p=3
  · rw [ite_eq_left hq, ite_eq_left hq,loss,ite_eq_left (h3 hq)]
    rcases le_total 0 (1-v/3) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · rw [ite_eq_right hq,ite_eq_right hq]
    rcases le_total 0 (1-v/3) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

end Shuffle
