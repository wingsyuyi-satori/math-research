import SignedNL.Integral

/-! The two frequency profiles. The first layer uses half of K with d=c.
The gain includes the flag charge once per mark. -/
namespace SignedNL
open Real MeasureTheory Set intervalIntegral
noncomputable section

def feeFlag (j : Bool) : ℝ :=
  if j then log 2/2+log 3/4 else log 2/2-log 3/4

def Profile.test (a : Profile) (c d w : ℝ) : ℝ :=
  match a with
  | .X => K c d w 1 4
  | .P => K c c w 1 (9/5)/2 + K c d w (9/5) (21/5) + K c c w (21/5) (22/5)/2

def Profile.gain (a : Profile) (j : Bool) (c d w : ℝ) : ℝ :=
  (a.test c d w - feeFlag j*w) / a.mass

theorem Profile.mass_pos (a : Profile) : 0 < a.mass := by cases a <;> norm_num [Profile.mass]

theorem gain_mono (a : Profile) (j : Bool) {d d' : ℝ} (c w : ℝ) (h : d ≤ d') :
    a.gain j c d w ≤ a.gain j c d' w := by
  apply div_le_div_of_nonneg_right _ a.mass_pos.le
  refine sub_le_sub ?_ le_rfl
  cases a with
  | X => exact K_mono (by norm_num) (by norm_num) h
  | P =>
    simp only [Profile.test]
    exact add_le_add (add_le_add le_rfl (K_mono (by norm_num) (by norm_num) h)) le_rfl

theorem gain_scale (a : Profile) (j : Bool) {c : ℝ} (h : 0 ≤ c) (d w : ℝ) :
    a.gain j c (c*d) (c*w) = c*a.gain j 1 d w := by
  have k (l r : ℝ) : K c c (c*w) l r = c * K 1 1 w l r := by
    simpa only [mul_one] using K_scale h 1 w l r
  cases a <;> simp only [Profile.gain,Profile.test,K_scale h,k] <;> ring

private theorem K_off {l r t : ℝ} (hl : 0 < l) (hr : l ≤ r) (ht : 0 ≤ t) :
    K 0 (-t) 0 l r = -t*(1/l-1/r) := by
  have h : K 0 (-t) 0 l r = t*r⁻¹ - t*l⁻¹ := by
    refine integral_eq_sub_of_hasDerivAt (f:=fun z => t*z⁻¹) ?_
      (ker_int _ _ _ hl hr)
    rw [uIcc_of_le hr]
    intro z hz
    have hp := hl.trans_le hz.1
    unfold kernel
    rw [zero_mul,mul_zero,sub_zero,min_eq_left (by linarith : -t ≤ 0),
      min_eq_right (by linarith : -t ≤ 0)]
    convert ((hasDerivAt_id' z).inv hp.ne').const_mul t using 1
    ring
  rw [h]
  ring

theorem gain_off (a : Profile) (j : Bool) {t : ℝ} (ht : 0 ≤ t) :
    a.gain j 0 (-t) 0 = -a.W*t := by
  have hz (l r : ℝ) : K 0 0 0 l r = 0 := by simp [K,kernel]
  cases a with
  | X =>
    simp only [Profile.gain, Profile.mass,Profile.test,Profile.W,
      K_off (l:=1) (r:=4) (by norm_num) (by norm_num) ht]
    ring
  | P =>
    simp only [Profile.gain, Profile.mass,Profile.test,Profile.W,hz,
      K_off (l:=9/5) (r:=21/5) (by norm_num) (by norm_num) ht]
    ring

inductive Row where
  | X3 | P1 | P2 | P5 | P7
  deriving DecidableEq

namespace Row
def a : Row → Profile
  | .X3 => .X
  | _ => .P

def k : Row → ℝ
  | .X3 => 3
  | .P1 => 1
  | .P2 => 2
  | .P5 => 5
  | .P7 => 7

def w (j : Bool) : Row → ℝ
  | .X3 => if j then 104/300 else 136/300
  | .P1 => if j then 0 else 0.570
  | _ => if j then 0.300 else 0.395

def rate : Row → ℝ
  | .X3 => 0.20018
  | .P1 => 0.0528
  | .P2 => 0.1420
  | .P5 => 0.2084
  | .P7 => 0.2148

def value (r : Row) (j : Bool) : ℝ := r.a.gain j 1 (1-1/r.k) (w j r)

def pair (r : Row) (c d : ℝ) : ℝ :=
  (r.a.gain false c d (c*w false r) + r.a.gain true c d (c*w true r))/2

theorem threshold (r : Row) (table : r.rate ≤ (r.value false + r.value true)/2)
    {c d : ℝ} (hc : 0 ≤ c) (hd : c*(1-1/r.k) ≤ d) : r.rate*c ≤ r.pair c d := by
  calc
    _ ≤ (r.value false + r.value true)/2*c := mul_le_mul_of_nonneg_right table hc
    _ = r.pair c (c*(1-1/r.k)) := by
      simp only [pair,value,gain_scale _ _ hc]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add (gain_mono _ _ _ _ hd)
      (gain_mono _ _ _ _ hd)) (by norm_num)
end Row
end
end SignedNL
