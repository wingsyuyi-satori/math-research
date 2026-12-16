module

public import PaperIIFirstChoice
public import PaperIISecondChoice

@[expose] public section

namespace PaperII.Quota
open LU Runs Finset Suffix
noncomputable section

structure Room (d f d' f' u N B : ℕ) : Prop where
  pos : 0 < d
  len : 2*(d+4*u*N*B) ≤ d'
  syl : 2*(f+2*(4*u*N)) ≤ f'

variable {s t M d f n d' f' R₀ R u E N N' V g j z C B : ℕ} {A U : Finset Word}
  {o : Bool} {l : ℕ} {K β : ℝ}

theorem Room.fit (h : Room d f d' f' u N B) (hk : K ≤ 4*u*(N:ℝ)) (hj : (j:ℝ) ≤ K) :
    2*(d+j*B) ≤ d' ∧ 2*(f+2*j) ≤ f' := by
  have he : j ≤ 4*u*N := by exact_mod_cast hj.trans hk
  exact ⟨(Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)).trans h.len,
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _)).trans h.syl⟩

theorem Room.mono (h : Room d f d' f' u N B) : d ≤ d' ∧ f ≤ f' := by
  have := h.len
  have := h.syl
  omega

theorem class_bound (h : Pool s t M d f n A) (hM : 0 < M)
    (ht : 0 < t) (hu : 1 ≤ u) (htu : t ≤ 2^u)
    (hn : n+2*(M+1) ≤ N) (hc : ¬ Cert (s/(t:ℝ)) d f) (ha : 2 ≤ #A) :
    ∃ U : Finset Word, ∃ l o, Pool s t M d f n U ∧ Fixed U l o ∧ l ≤ d ∧
      L (#A) ≤ L (#U)+2+L d ∧ L (#U) ≤ L (#A) ∧
      L (#U) ≤ 4*u*((n:ℝ)+2*(M+1)) ∧ L (#U) ≤ 4*u*(N:ℝ) := by
  obtain ⟨U,l,o,hU,hl,hw,h1,h2⟩ := large_class ha (fun x hx => (h.mem _ hx).len)
  have hb := (h.bounds ht hu htu hM hc).2.1
  have h3 : L (#U) ≤ 4*u*((n:ℝ)+2*(M+1)) := by
    apply (h2.trans hb).trans
    gcongr
    have : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  refine ⟨U,l,o,⟨hU.ne,fun x hx => h.mem x (hw hx)⟩,hU,hl,h1,h2,h3,h3.trans ?_⟩
  gcongr
  exact_mod_cast hn

theorem small_size (h : Pool s t M d f n A) (ha : ¬ 2 ≤ #A) : L (#A) = 0 := by
  have hp := card_pos.mpr h.ne
  rw [show #A = 1 by omega,Nat.cast_one,L,Real.logb_one]

theorem first_step (h : FirstInput s t M R₀ R g u V E)
    (ha : Pool s t M d f n A) (htu : t ≤ 2^u) (hn : n+2*(M+1) ≤ N)
    (hn' : 3*N ≤ N') (room : Room d f d' f' u N ((t+1)*2^R))
    (hc : ¬ Cert (s/(t:ℝ)) d f) :
    Step s t M d' f' N' n (1/(E:ℝ)*L (#A))
      ((1+g*(1/(E:ℝ)))*L (#A)-(4*V+50+5*L d)) := by
  have hb := h.bits
  have hv := h.limit
  have hG := h.gain
  have hs := h.size
  have he : 8*u ≤ E := by omega
  have he' : 8*(u:ℝ) ≤ E := by exact_mod_cast he
  have hE : (1:ℝ) ≤ E := by exact_mod_cast (show 1 ≤ E by omega)
  have hE' : (0:ℝ) < E := by linarith
  have h₀ := log_nonneg (card_pos.mpr ha.ne)
  have hpos : 0 ≤ 1/(E:ℝ)*L (#A) := by positivity
  have hd := log_nonneg room.pos
  by_cases hh : 2 ≤ #A
  case neg =>
    apply same_step ha (by omega) room.mono.1 room.mono.2 hpos
    rw [small_size ha hh]
    linarith [Nat.cast_nonneg (α:=ℝ) V]
  obtain ⟨U,l,o,hu,hU,hl,hk,hk',hu',hK⟩ := class_bound ha h.mpos h.tpos hb htu hn hc hh
  let j := ⌊L (#U)/E⌋₊
  have hneg := log_nonneg (card_pos.mpr hU.ne)
  by_cases hj : 0 < j
  case neg =>
    apply same_step ha (by omega) room.mono.1 room.mono.2 hpos
    have hg : (g:ℝ) ≤ E := by exact_mod_cast (show g ≤ E by omega)
    have hp := first_profit (by positivity) hE' hg hk hd (show j = _ from rfl)
    rw [Nat.eq_zero_of_le_zero (by omega : j ≤ 0),Nat.cast_zero] at hp
    have hh : (g:ℝ) ≤ V := by exact_mod_cast hG.trans hv
    linarith [Nat.cast_nonneg (α:=ℝ) V]
  have h1 : (j:ℝ) ≤ L (#U)/E := Nat.floor_le (by positivity)
  obtain ⟨h2,h3⟩ := room.fit hK (h1.trans (div_le_self hneg hE))
  apply first_trade h hu hU hl hk hk' rfl hj h2 h3
  have h4 : 2*j ≤ n+2*(M+1) := by
    have h5 := (le_div_iff₀ hE').mp h1
    have h6 : 4*(u:ℝ)*(2*j) ≤ 4*u*((n:ℝ)+2*(M+1)) := by
      linarith only [hu',h5,mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℝ) j)]
    exact_mod_cast le_of_mul_le_mul_left h6 (by positivity)
  omega

end
end PaperII.Quota
