module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Paper II, Section 4. Two phases with two independent budgets

A state records the denominator cost n and the logarithmic mass k.
The midpoint construction retains repetitions. In particular identifying
states with equal budgets and summing them just once is never needed.
All losses can be replaced by the same upper bound.
-/
namespace PaperII.Budgets

abbrev States := ℝ → ℝ → Prop

inductive Mix (P : States) : States where
  | atom {x y} (h : P x y) : Mix P x y
  | pair {x y s t} (a : Mix P x y) (b : Mix P s t) : Mix P ((x+s)/2) ((y+t)/2)

def Branch (P Q : States) (A B η L : ℝ) : Prop :=
  ∀ x y, P x y → ∃ a b c d, Q a b ∧ Q c d ∧
    (a+c)/2 ≤ x+η+B*y ∧ A*y-L ≤ (b+d)/2

theorem combine {P Q : States} {A B η L x y : ℝ} (h : Branch P Q A B η L)
    (hm : Mix P x y) : ∃ a b, Mix Q a b ∧ a ≤ x+η+B*y ∧ A*y-L ≤ b := by
  induction hm with
  | atom ha =>
    obtain ⟨a,b,c,d,f,g,h₁,h₂⟩ := h _ _ ha
    exact ⟨_,_,.pair (.atom f) (.atom g),h₁,h₂⟩
  | pair _ _ i j =>
    obtain ⟨a,b,f,h₁,h₂⟩ := i
    obtain ⟨c,d,g,h₃,h₄⟩ := j
    exact ⟨_,_,.pair f g,by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩

theorem affine {P : States} {C D x y : ℝ} (h : ∀ x y, P x y → y ≤ C*x+D)
    (hm : Mix P x y) : y ≤ C*x+D := by
  induction hm with
  | atom ha => exact h _ _ ha
  | pair _ _ i j => linarith only [i,j]

theorem amplify {A y z L y₀ : ℝ} {i : ℕ} (hA : 1 ≤ A) (hL : 0 ≤ L)
    (h : A^i*(y₀-i*L) ≤ y) (hz : A*y-L ≤ z) :
    A^(i+1)*(y₀-(↑(i+1) : ℝ)*L) ≤ z := by
  have h1 := mul_le_mul_of_nonneg_left h (zero_le_one.trans hA)
  have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ hA (n := i+1)) hL
  rw [pow_succ] at h2
  rw [pow_succ,Nat.cast_succ]
  linarith only [h1,h2,hz]

theorem first {P : ℕ → States} {I : ℕ} {β g η L x₀ y₀ : ℝ}
    (hg : 0 ≤ g) (hb : 0 ≤ β) (hL : 0 ≤ L) (h₀ : Mix (P 0) x₀ y₀)
    (br : ∀ i < I, Branch (P i) (P (i+1)) (1+g*β) β η L) :
    ∃ x y, Mix (P I) x y ∧ (1+g*β)^I*(y₀-I*L) ≤ y ∧
      g*x ≤ g*(x₀+I*η)+y-y₀+I*L := by
  induction I with
  | zero => exact ⟨x₀,y₀,h₀,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨x,y,hm,h,h'⟩ := ih (fun j hj => br j (by omega))
    obtain ⟨a,b,hq,ha,hb'⟩ := combine (br i (by omega)) hm
    refine ⟨a,b,hq,amplify (by exact le_add_of_nonneg_right (mul_nonneg hg hb)) hL h hb',?_⟩
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left ha hg,h',hb']

theorem second {P : ℕ → States} {J : ℕ} {A η L x₀ y₀ : ℝ}
    (hA : 1 ≤ A) (hL : 0 ≤ L) (h₀ : Mix (P 0) x₀ y₀)
    (br : ∀ j < J, Branch (P j) (P (j+1)) A 0 η L) :
    ∃ x y, Mix (P J) x y ∧ A^J*(y₀-J*L) ≤ y ∧ x ≤ x₀+J*η := by
  induction J with
  | zero => exact ⟨x₀,y₀,h₀,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨x,y,hm,h,h'⟩ := ih (fun i hi => br i (by omega))
    obtain ⟨a,b,hq,ha,hb⟩ := combine (br j (by omega)) hm
    refine ⟨a,b,hq,amplify hA hL h hb,?_⟩
    rw [Nat.cast_succ]
    linarith only [ha,h']

theorem transfer {P : ℕ → States} {I J : ℕ} {β g A η L x₀ y₀ : ℝ}
    (hg : 0 ≤ g) (hb : 0 ≤ β) (hA : 1 ≤ A) (hL : 0 ≤ L) (h₀ : P 0 x₀ y₀)
    (br₁ : ∀ i < I, Branch (P i) (P (i+1)) (1+g*β) β η L)
    (br₂ : ∀ j < J, Branch (P (I+j)) (P (I+(j+1))) A 0 η L) :
    ∃ y x' y', Mix (P (I+J)) x' y' ∧ (1+g*β)^I*(y₀-I*L) ≤ y ∧
      g*x' ≤ g*(x₀+(↑(I+J) : ℝ)*η)+y-y₀+I*L ∧ A^J*(y-J*L) ≤ y' := by
  obtain ⟨x,y,hm,h₁,h₂⟩ := first hg hb hL (.atom h₀) br₁
  obtain ⟨s,t,hn,h₃,h₄⟩ := second (P := fun j => P (I+j)) hA hL hm br₂
  refine ⟨y,s,t,hn,h₁,?_,h₃⟩
  rw [Nat.cast_add]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄ hg]

private theorem lower_final {u h r y : ℝ} (hu : 1 ≤ u) (hh : 0 ≤ h) (hr : 4 ≤ r)
    (hy : 32*u^2*(h+1)*r ≤ y) :
    0 < y-r/8 ∧ 16*u*(h+1)*r + 7*(r/8) < y/u := by
  have hu' : 0 < u := by linarith
  have hr' : 0 < r := by linarith
  have a : 1 ≤ u*(h+1) := one_le_mul_of_one_le_of_one_le hu (by linarith)
  have b : 1 ≤ u^2*(h+1) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (by linarith)
  constructor
  · linarith only [mul_le_mul_of_nonneg_right b hr'.le,hy,hr']
  rw [lt_div_iff₀ hu']
  have e := mul_le_mul_of_nonneg_right a (show 0 ≤ r*u by positivity)
  linarith only [e,hy,show 0 < r*u by positivity]

private theorem upper_final {u h r : ℝ} (hu : 1 ≤ u) (hh : 0 ≤ h) (hr : 4 ≤ r) :
    (2*u+1)*(4*h*r+r)+(11+u) ≤ 16*u*(h+1)*r := by
  have hu' : 0 < u := by linarith
  have hr' : 0 < r := by linarith
  have e := mul_le_mul_of_nonneg_right hu (show 0 ≤ h*r by positivity)
  have a := mul_le_mul_of_nonneg_right hu hr'.le
  have b := mul_le_mul_of_nonneg_left hr hu'.le
  linarith only [e,a,b,hu,hr,show 0 ≤ u*h*r by positivity]

theorem impossible {P : ℕ → States} {I J : ℕ} {u g h r β A η L y₀ : ℝ}
    (hu : 1 ≤ u) (hg : 0 < g) (hh : 0 ≤ h) (hr : 4 ≤ r)
    (hb : 0 ≤ β) (hA : 1 ≤ A) (hL : 0 ≤ L)
    (hs : 7*r/16 ≤ y₀) (h₀ : P 0 (4*h*r) y₀)
    (hI : 128*u^2*(h+1) ≤ (1+g*β)^I)
    (hJ : (2*u+1)/g+1/u ≤ A^J) (ht : (2*u+1)/g+1/u ≤ 7)
    (loss : (↑(I+J) : ℝ)*L ≤ r/8) (cost : (↑(I+J) : ℝ)*η ≤ r)
    (br₁ : ∀ i < I, Branch (P i) (P (i+1)) (1+g*β) β η L)
    (br₂ : ∀ j < J, Branch (P (I+j)) (P (I+(j+1))) A 0 η L)
    (grid : ∀ x y, P (I+J) x y → y ≤ (2*u+1)*x+(11+u)) : False := by
  obtain ⟨y,x',y',hm,h₁,h₂,h₃⟩ := transfer hg.le hb hA hL h₀ br₁ br₂
  have hu' : 0 < u := by linarith
  have hr' : 0 < r := by linarith
  have ha : 0 < A := by linarith
  have l₁ : 0 ≤ (I:ℝ)*L := by positivity
  have l₂ : 0 ≤ (J:ℝ)*L := by positivity
  rw [Nat.cast_add] at loss
  have hy : 32*u^2*(h+1)*r ≤ y := by
    have e := mul_le_mul hI (show r/4 ≤ y₀-I*L by linarith) (by positivity) (by positivity)
    linarith only [e,h₁]
  have hx : x' ≤ y/g + (4*h*r+r) := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hg]
    linarith only [h₂,mul_le_mul_of_nonneg_left cost hg.le,loss,l₂,hs,hr']
  have up : y' ≤ (2*u+1)/g*y+16*u*(h+1)*r := by
    have e := (affine grid hm).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*u+1)) (11+u))
    rw [mul_add,← mul_div_assoc,mul_div_right_comm] at e
    linarith only [e,upper_final hu hh hr]
  obtain ⟨hpos,hstrict⟩ := lower_final hu hh hr hy
  have low := (mul_le_mul hJ (show y-r/8 ≤ y-J*L by linarith) hpos.le
    (by positivity)).trans h₃
  have cut := mul_le_mul_of_nonneg_right ht (show 0 ≤ r/8 by positivity)
  rw [div_eq_mul_inv y] at hstrict
  rw [one_div] at cut low
  linarith only [up,hstrict,low,cut]

end PaperII.Budgets
