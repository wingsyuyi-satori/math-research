module

public import PaperIIBranch

@[expose] public section

namespace PaperII.Quota
open LU Runs Finset Suffix
noncomputable section

variable {s t M d f n d' f' R u N N' V z C : ℕ} {A : Finset Word} {K β : ℝ}

theorem choice_small (hb : 0 ≤ β) (hb' : β ≤ 1/2)
    (hw : ⌊choice K β C⌋₊ ≤ C+4) :
    K ≤ L (K+1)+3*C+30 := by
  have hh := Nat.lt_floor_add_one (choice K β C)
  have hx : choice K β C < C+5 := by
    have := (show (↑⌊choice K β C⌋₊:ℝ) ≤ C+4 by exact_mod_cast hw)
    linarith
  have hp : 0 < 1-β := by linarith
  have h1 := (div_lt_iff₀ hp).mp hx
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) hb]

theorem second_step (hp : Parameters s t M R z) (hb : β = 2/(z:ℝ)) (hb' : β ≤ 1/2)
    (hC : C = M*(2*R+2)) (hV : C ≤ V) (hu : 1 ≤ u)
    (ha : Pool s t M d f n A) (htu : t ≤ 2^u) (hn : n+2*(M+1) ≤ N)
    (hn' : 2*N ≤ N') (room : Room d f d' f' u N ((t+1)*2^R))
    (hc : ¬ Cert (s/(t:ℝ)) d f) (hc' : ¬ Cert (s/(t:ℝ)) d' f') :
    Step s t M d' f' N' n 0
      ((1-β)⁻¹*L (#A)-(4*V+50+5*L d)) := by
  have ht := hp.1
  have hM : 0 < M := lt_of_lt_of_le (by decide : 0 < 2) hp.2.2.2.2.1
  have hd := log_nonneg room.pos
  have hβ : 0 ≤ β := by rw [hb]; positivity
  have hv : (C:ℝ) ≤ V := by exact_mod_cast hV
  have hv' := Nat.cast_nonneg (α:=ℝ) V
  by_cases hh : 2 ≤ #A
  case neg =>
    apply same_step ha (by omega) room.mono.1 room.mono.2 le_rfl
    rw [small_size ha hh]
    linarith
  obtain ⟨U,l,o,h,hU,hl,hk,hk',_,hK⟩ := class_bound ha hM ht hu htu hn hc hh
  have h0 := log_nonneg (card_pos.mpr hU.ne)
  have hL := hU.log hl
  let w := ⌊choice (L (#U)) β C⌋₊
  by_cases hw : C+4 < w
  case neg =>
    apply same_step ha (by omega) room.mono.1 room.mono.2 le_rfl
    have h1 := choice_small (K:=L (#U)) hβ hb' (not_lt.mp hw)
    have h2 : (1-β)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-β)]
      linarith
    linarith only [h1,h2,hL,hk,hd,hv,hv',
      mul_le_mul_of_nonneg_right h2 (log_nonneg (card_pos.mpr ha.ne))]
  let W := w-C-4
  have hw' : w = W+C+4 := by dsimp [W]; omega
  have hW : 0 < W := by omega
  have hwp : 0 < w := by omega
  obtain ⟨hD,hZ,hcount,hlog,hint⟩ := second_choice (second hp hW o) hC hw' hb hb' h0 rfl
  obtain ⟨h1,h2⟩ := room.fit hK (Nat.floor_le h0)
  have hh := trade hM h hU hD h1 h2 hwp (Or.inr ⟨hZ,hint,ht,hc'⟩)
  apply hh.step (by omega) (by simp)
  have h3 := second_profit hβ hb' hk hd (Nat.cast_nonneg (α:=ℝ) C)
    (show choice (L (#U)) β C = _ from rfl) hL h0
  have h4 : choice (L (#U)) β C < w+1 := Nat.lt_floor_add_one _
  have h5 : (w:ℝ) = W+C+4 := by exact_mod_cast hw'
  have h6 := congrArg (fun x : ℝ => β*x) h5
  have h7 := mul_le_mul_of_nonneg_left h4.le hβ
  have h8 := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) C)
  linarith only [h3,h5,h6,h7,h8,hcount,hlog,hL,hd,hv,hv',hb']

end
end PaperII.Quota
