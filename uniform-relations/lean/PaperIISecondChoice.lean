module

public import PaperIIProfit

@[expose] public section

namespace PaperII.Quota
open LU Runs Finset Suffix
noncomputable section

variable {s t M R W C w z b : ℕ} {o : Bool} {D : Finset Word} {K β x : ℝ}

def choice (K β : ℝ) (C : ℕ) := (K-L (K+1)-2*C-25)/(1-β)

theorem second_choice (h : Second s t M R z W o D)
    (hc : C = M*(2*R+2)) (hw : w = W+C+4)
    (hb : β = 2/(z:ℝ)) (hb' : β ≤ 1/2)
    (hk : 0 ≤ K) (h₀ : w = ⌊choice K β C⌋₊) :
    Tails s t M (⌊K⌋₊*((t+1)*2^R)) (2*⌊K⌋₊) w 0 o D ∧
      (L (Z w) + 15 ≤ K + L (#D)) ∧ (1+β)*W ≤ L (#D) ∧
      L w ≤ 1+L (K+1) ∧ (∀ v ∈ D, Den t 0 (eval (s/(t:ℝ)) v)) := by
  have hp : 0 < w := by omega
  have hx : 0 < choice K β C := Nat.pos_of_floor_pos (h₀ ▸ hp)
  have hx' : (w:ℝ) ≤ choice K β C := by rw [h₀]; exact Nat.floor_le hx.le
  have he : (w:ℝ)*(1-β) ≤ K-L (K+1)-2*C-25 :=
    (le_div_iff₀ (show 0 < 1-β by linarith)).mp hx'
  have hl : 0 ≤ L (K+1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hβ : 0 ≤ β := by rw [hb]; positivity
  have hmax : (w:ℝ) ≤ 2*K := by
    linarith [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℝ) w),
      Nat.cast_nonneg (α:=ℝ) C]
  have hlog : L w ≤ 1 + L (K+1) := by
    have hl' := log_le (by positivity : (0:ℝ) < w) (show (w:ℝ) ≤ 2*(K+1) by linarith)
    rw [L,Real.logb_mul (by norm_num) (by linarith),Real.logb_self_eq_one (by norm_num)] at hl'
    exact hl'
  have hn := h.cardinal
  have hd : 0 < #D := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero] at hn
    exact (not_le_of_gt (by positivity)) hn
  have hcount : (1+β)*W ≤ L (#D) := by
    have h' := log_le (by positivity) hn
    rw [L,Real.logb_rpow_eq_mul_logb_of_pos (by positivity),Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),mul_one,← hb] at h'
    exact h'
  refine ⟨⟨card_pos.mp hd,h.decode,?_⟩,?_,hcount,hlog,fun v hv => (h.good _ hv).2.2.2.1⟩
  · intro v hv
    obtain ⟨⟨hr,hs,_⟩,⟨P,hP,hP',hlen⟩,hpay,_,hn⟩ := h.good _ hv
    have hP1 : 2*P ≤ w := by
      have hh : 2*M ≤ C := by rw [hc]; nlinarith
      omega
    have hP2 : P ≤ ⌊K⌋₊ := Nat.le_floor (by
      have h' : 2*(P:ℝ) ≤ w := by exact_mod_cast hP1
      linarith)
    refine ⟨⟨hr,hlen.trans (Nat.mul_le_mul_right _ hP2),by omega⟩,hs,hpay.le,hn.mono ?_⟩
    rw [hw,hc,pow_add _ _ 4]
    linarith
  rw [log_Z hp]
  have h1 : (w:ℝ) = W+C+4 := by exact_mod_cast hw
  have h2 := congrArg (fun r : ℝ => β*r) h1
  linarith only [hlog,h1,h2,hcount,he,hb',mul_le_mul_of_nonneg_right hb'
    (Nat.cast_nonneg (α:=ℝ) C),Nat.cast_nonneg (α:=ℝ) C]

end
end PaperII.Quota
