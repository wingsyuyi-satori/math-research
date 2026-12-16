import SignedNL.Arch
import SignedNL.Gains

/-! Integral flags and complements for the hexagonal metric. -/
namespace SignedNL
noncomputable section
open Real

structure Basis2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det : a*d-b*c = 1

namespace Basis2
variable {E : Type} [Field E]

def lead (f : Basis2) (P : Point E) : E := f.d*P.a - f.c*P.b
def tail (f : Basis2) (P : Point E) : E := f.a*P.b - f.b*P.a
def chart (f : Basis2) (P : Point E) : E := f.tail P / f.lead P
def height (f : Basis2) : ℝ := log (2/√3 * ((f.a:ℝ)^2 + (f.b:ℝ)^2 + (f.a:ℝ)*(f.b:ℝ)))/2

theorem recover (f : Basis2) (P : Point E) :
    f.a*f.lead P + f.c*f.tail P = P.a ∧ f.b*f.lead P + f.d*f.tail P = P.b := by
  have h : (f.a:E)*f.d-f.b*f.c=1 := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_one] using congrArg (Int.cast : ℤ → E) f.det
  unfold lead tail
  constructor
  · linear_combination P.a*h
  · linear_combination P.b*h

def std : Basis2 := ⟨1,0,0,1,by decide⟩
def rot : Basis2 := ⟨0,1,-1,0,by decide⟩

end Basis2

inductive Ray where
  | r0 | r1 | r2
  deriving DecidableEq

namespace Ray
variable {E : Type} [Field E]
def root (w : E) : Ray → E
  | .r0 => 1
  | .r1 => w
  | .r2 => w^2

def flag (j : Bool) (i : Ray) : Basis2 :=
  match j,i with
  | false,.r0 => .rot
  | false,.r1 => ⟨1,-1,0,1,by decide⟩
  | false,.r2 => .std
  | true,.r0 => ⟨2,-1,1,0,by decide⟩
  | true,.r1 => ⟨1,1,0,1,by decide⟩
  | true,.r2 => ⟨1,-2,0,1,by decide⟩

theorem charge (i : Ray) (j : Bool) : (i.flag j).height = feeFlag j := by
  have h := Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by positivity : √3 ≠ 0)
  rw [Real.log_sqrt (by norm_num)] at h
  cases j <;> cases i <;>
    norm_num [flag,Basis2.rot,Basis2.std,Basis2.height,feeFlag] <;>
    try rw [Real.log_mul (by positivity) (by positivity)]
  all_goals linarith

theorem root_cube {w : E} (hw : Eisen w) (i : Ray) : (i.root w)^3=1 := by
  cases i with
  | r0 => simp [root]
  | r1 => exact hw.cube
  | r2 => rw [root,← pow_mul, Nat.mul_comm,pow_mul,hw.cube,one_pow]

theorem charges_pos (j : Bool) : 0 < feeFlag j := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have h : log 3 < (2:ℝ)*log 2 := by
    have t := Real.log_lt_log (by norm_num : (0:ℝ) < 3)
      (by norm_num : (3:ℝ) < 2^2)
    simpa only [Real.log_pow,Nat.cast_ofNat] using t
  cases j <;> norm_num [feeFlag] <;> linarith
end Ray

def signed {E : Type} [Field E] (j : Bool) (U : E) := if j then -U else U

theorem twist_tail {E : Type} [Field E] {w : E} (hw : Eisen w) (U : E) (i : Ray) (j : Bool) :
    (i.flag j).tail (mark w U) = (((i.flag j).b:E) - (i.flag j).a*w^2) *
      (U-signed j (i.root w)) := by
  have he := hw.cube
  have he4 : w^4=w := by rw [show 4=3+1 by decide,pow_succ,he,one_mul]
  unfold Eisen at hw
  cases i <;> cases j <;>
    norm_num [Ray.flag,Ray.root,Basis2.rot,Basis2.std,Basis2.tail,mark,signed] <;>
    ring_nf
  all_goals try simp only [he,he4]
  all_goals try ring1
  all_goals first | linear_combination hw | linear_combination -hw |
    linear_combination 2*hw
end
end SignedNL
