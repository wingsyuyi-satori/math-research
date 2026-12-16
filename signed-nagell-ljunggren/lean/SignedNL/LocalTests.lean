import SignedNL.Table

/-! The elementary local calculations will use only these tests.
An entry records a lower bound on the mean over the six roots. The
availability of a test is distinct from its numerical evaluation. -/
namespace SignedNL
open Real
noncomputable section

def Profile.off (a : Profile) (p : ℕ) (ell : ℝ) : ℝ :=
  match a with
  | .X => if p=2 then min 0 (1/3-ell/2)
      else if p=3 then -5*ell/18+min 0 ((1-2*ell)/9)
      else -a.W*ell
  | .P => -a.W*ell

def fiberOrder (n t : ℕ) := (n:ℝ)*t/6

def loss (n p t : ℕ) : ℝ :=
  if p=2 then max 0 (2-fiberOrder n t)
  else if p=3 then max (1/2) (3/2-fiberOrder n t)
  else max 0 (1-fiberOrder n t)

theorem Row.weight_nonneg (r : Row) (j : Bool) : 0 ≤ Row.w j r := by
  cases r <;> cases j <;> norm_num [Row.w]

/-- x-order t, order m of x^n-1. A line test is allowed to give up
some gain. The two weights in a row act on different marks. -/
inductive Test (a : Profile) (n p t m : ℕ) (v : ℝ) : Prop where
  | atBase (ht : 0 < t) (h : v ≤ a.off p (loss n p t))
  | tameZero (hp : 3 < p) (ht : t=0) (h : v ≤ 0)
  | tameActive (hp : 3 < p) (ht : t=0) (hm : 0 < m)
      (r : Row) (ha : r.a = a) (h : v ≤ r.pair m ((m:ℝ)-1))
  | twoUnit (hp : p=2) (ht : t=0) (h : v ≤ a.off 2 1)
  | twoUnramified (hp : p=2) (ht : t=0) (hm : 2 ≤ m) (h : v ≤ 0)
  | twoActive (hp : p=2) (ht : t=0) (hm : 3 ≤ m)
      (r : Row) (ha : r.a = a) (h : v ≤ r.pair ((m:ℝ)-1) ((m:ℝ)-2))
  | threeZero (hp : p=3) (ht : t=0) (hm : m=0) (h : v ≤ a.off 3 (1/2))
  | threeOne (hp : p=3) (ht : t=0) (hm : m=1)
      (h : v ≤ (a.off 3 (7/6)+1/3+a.off 3 (1/2))/2)
  | threeUnweighted (hp : p=3) (ht : t=0) (hm : 2 ≤ m)
      (h : v ≤ (1/2 - a.W * max 0 (5/2-(m:ℝ)))/2)
  | threeActive (hp : p=3) (ht : t=0) (hm : 4 ≤ m)
      (r : Row) (ha : r.a = a) (h : v ≤ r.pair ((m:ℝ)/2) ((m:ℝ)/4)+1/4)

def Mode.bid (s : Mode) (n p t e f : ℕ) : ℝ :=
  s.g*e+s.a.r*f-s.a.W*deficit n*t-
    ((if p=2 then s.a.e2 else 0)+(if p=3 then s.a.e3 else 0))

theorem low_deficit {n t : ℕ} (ht : 0 < t) :
    max 0 (1-fiberOrder n t) ≤ deficit n*t := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₀ : (0:ℝ) ≤ deficit n := le_max_left _ _
  have h₁ : 1-(n:ℝ)/6 ≤ deficit n := le_max_right _ _
  refine max_le (mul_nonneg h₀ (by positivity)) ?_
  unfold fiberOrder
  linarith only [ht',mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ t by positivity)]

theorem base_bid (s : Mode) {n p t : ℕ} (hn : s.length n) (ht : 0 < t) :
    s.bid n p t 0 0 ≤ s.a.off p (loss n p t) := by
  have lo := low_deficit (n:=n) ht
  have hdis : 0 ≤ deficit n * (t:ℝ) := (le_max_left _ _).trans lo
  have hlow : 1-fiberOrder n t ≤ deficit n*t := (le_max_right _ _).trans lo
  by_cases h2 : p=2
  · subst p
    cases s with
    | three =>
      have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
      have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn.1
      have b : 7/6 ≤ fiberOrder n t := by
        unfold fiberOrder
        nlinarith
      have small : max 0 (2-fiberOrder n t) ≤ 5/6 := max_le (by norm_num) (by linarith)
      norm_num [Mode.bid,Mode.a,Profile.off,Profile.W,Profile.r,Profile.e2,loss]
      constructor <;> linarith
    | five | seven =>
      have small : max 0 (2-fiberOrder n t) ≤ 1+deficit n*t := max_le (by linarith) (by linarith)
      norm_num [Mode.bid,Mode.a,Profile.off,Profile.W,Profile.r,Profile.e2,loss]
      linarith
  by_cases h3 : p=3
  · subst p
    cases s with
    | three =>
      have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
      have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn.1
      have b : 7/6 ≤ fiberOrder n t := by unfold fiberOrder; nlinarith
      have small : max (1/2) (3/2-fiberOrder n t) = 1/2 := max_eq_left (by linarith)
      norm_num [Mode.bid,Mode.a,Profile.off,Profile.W,Profile.r,Profile.e3,loss,small]
      linarith
    | five | seven =>
      have small : max (1/2) (3/2-fiberOrder n t) ≤ 1/2+deficit n*t :=
        max_le (by linarith) (by linarith)
      norm_num [Mode.bid,Mode.a,Profile.off,Profile.W,Profile.r,Profile.e3,loss]
      linarith
  cases s <;> simp only [Mode.bid,Mode.a,Profile.off,Profile.W,loss,
    ite_eq_right h2,ite_eq_right h3,Nat.cast_zero,mul_zero,add_zero,zero_sub,sub_zero] <;> linarith

end
end SignedNL
