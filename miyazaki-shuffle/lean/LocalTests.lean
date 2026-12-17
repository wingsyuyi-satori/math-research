import Shuffle
noncomputable section
namespace Shuffle.THL
open Real

-- The three pieces on [1,h] and one piece on [h,H] in (5.1).
def fourth : ℝ :=
  let w : ℝ := 2.61
  let h : ℝ := 11/4
  let H : ℝ := 19/5
  (w * log (4/w) + 4*(w/4-w/6) +
    10*(w/6-1/h) - w * log (h/(6/w)) +
    5*(1/h-1/H) - w/2 * log (H/h) -
    w*(log 2/2-log 3/4))/(287/209)

theorem exact_fourth : fourth = J10 := by
  unfold fourth J10
  dsimp only
  rw [log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (2.61:ℝ) ≠ 0)]
  repeat' first
    | rw [log_div (by positivity) (by positivity)]
    | rw [log_mul (by positivity) (by positivity)]
    | rw [log_pow]
  rw [show log (24:ℝ) = log 4 + log 6 by
        rw [← log_mul (by norm_num) (by norm_num)]; norm_num]
  rw [show log (4:ℝ) = 2 * log 2 by
        convert log_pow (2:ℝ) 2 using 1 <;> norm_num]
  ring

-- J j l d w denotes the normalized gain, without the additive correction.
abbrev Credit := ℝ → ℝ → ℝ → ℝ
structure Tests (J : Credit) : Prop where
  mono : ∀ {l d l' d' w : ℝ}, l ≤ l' → d ≤ d' → J l d w ≤ J l' d' w
  scale : ∀ {a : ℝ}, 0 ≤ a → ∀ l d w, a * J l d w ≤ J (a*l) (a*d) (a*w)
  add : ∀ l d w l' d' w', J l d w + J l' d' w' ≤ J (l+l') (d+d') (w+w')

def Fits (J : Credit) (l d c g : ℝ) := ∃ w : ℝ, 0 ≤ w ∧ g ≤ c + J l d w

theorem short {J : Credit} (t : Tests J)
    (u : 0.84091 ≤ J 3 2 1.52) (v : 1.37456 ≤ J 4.5 3.5 2.35)
    (z : fourth ≤ J 5 4 2.61) {l d c g : ℝ} (h : Short l d c g) :
    Fits J l d c g := by
  obtain ⟨a,b,k,ha,hb,hk,hl,hd,hg⟩ := h
  rw [exact_fourth] at z
  refine ⟨a*1.52+b*2.35+k*2.61, by positivity, ?_⟩
  have q := (t.add (a*3+b*4.5) (a*2+b*3.5) (a*1.52+b*2.35)
      (k*5) (k*4) (k*2.61)).trans
      (t.mono (by linarith only [hl] : a*3+b*4.5+k*5 ≤ l)
              (by linarith only [hd] : a*2+b*3.5+k*4 ≤ d))
  linarith only [hg,q,t.add (a*3) (a*2) (a*1.52) (b*4.5) (b*3.5) (b*2.35),
    (mul_le_mul_of_nonneg_left (show 0.84090 ≤ J 3 2 1.52 by linarith only [u]) ha).trans
      (t.scale ha 3 2 1.52),
    (mul_le_mul_of_nonneg_left (show 1.3743 ≤ J 4.5 3.5 2.35 by linarith only [v]) hb).trans
      (t.scale hb 4.5 3.5 2.35),
    (mul_le_mul_of_nonneg_left z hk).trans (t.scale hk 5 4 2.61)]

theorem long {J : Credit} (t : Tests J)
    (u : 0.27352 ≤ J 2.5 1.5 0.79) (v : 0.42363 ≤ J 3.5 2.5 1.21)
    {l d g : ℝ} (h : Long l d g) : Fits J l d 0 g := by
  obtain ⟨a,b,ha,hb,hl,hd,hg⟩ := h
  have six : 0.34854 ≤ J 3 2 1 := by
    have q := t.scale (by norm_num : (0:ℝ) ≤ 0.5) (2.5+3.5) (1.5+2.5) (0.79+1.21)
    have r := t.add 2.5 1.5 0.79 3.5 2.5 1.21
    norm_num at q r u v ⊢
    linarith only [q,r,u,v]
  refine ⟨a*1+b*1.21, by positivity, ?_⟩
  have q := (t.add (a*3) (a*2) (a*1) (b*3.5) (b*2.5) (b*1.21)).trans
    (t.mono (by linarith only [hl] : a*3+b*3.5 ≤ l)
            (by linarith only [hd] : a*2+b*2.5 ≤ d))
  linarith only [hg,q,(mul_le_mul_of_nonneg_left six ha).trans (t.scale ha 3 2 1),
    (mul_le_mul_of_nonneg_left (show 0.4235 ≤ J 3.5 2.5 1.21 by linarith only [v]) hb).trans
      (t.scale hb 3.5 2.5 1.21)]
end Shuffle.THL
