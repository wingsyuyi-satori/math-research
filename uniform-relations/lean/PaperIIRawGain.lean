module

public import PaperIILost

@[expose] public section

namespace PaperII.Quota
open LU Runs Finset Cost
noncomputable section

theorem log_Z {w : ℕ} (hw : 0 < w) :
    L (Z w) = L w + 2*w + 3 := by
  rw [Z,log_mul hw (by positivity),log_pow']
  push_cast
  ring

theorem gain_count {p q w d a b : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hw : 0 < w) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (h : (p*q)^2 ≤ 2*Z w * (d*(b*(2^13*a)))) :
    2*L p + 2*L q - 2*w - 17 - L w - L d ≤ L a + L b := by
  have hz : 0 < Z w := by unfold Z; positivity
  have hh := log_nat (by positivity) h
  rw [sq,log_mul (by positivity) (by positivity),log_mul hp hq,
    log_mul (by positivity) (by positivity),log_mul (by decide) hz,log_Z hw,
    log_mul hd (by positivity),log_mul hb (by positivity),
    log_mul (by positivity) ha,log_pow'] at hh
  rw [Nat.cast_ofNat,log_two,Nat.cast_ofNat] at hh
  linarith only [hh]

variable {s t M a c w b d f n z r l d' f' : ℕ} {U D : Finset Word}
  {lab : Ext → Fin z} {o : Bool}

theorem prefix_range (hM : 0 < M) (hu : Pool s t M d f n U) (hU : Fixed U l o)
    {p : Pair} (hp : p ∈ off U D lab) :
    cost s t M (pre p) < d ∧ cost s t M (pre p) ≤ n+(M+1) := by
  obtain ⟨⟨⟨⟨h₁,_⟩,h₂,_⟩,_⟩,hne⟩ := off_mem.mp hp
  have h := hu.mem p.1.1 h₁
  have hlt : common p < p.1.1.length :=
    common_lt hne ((hU.len _ h₁).trans (hU.len _ h₂).symm)
  constructor
  · apply lt_of_le_of_lt (length_bound s t hM _)
    rw [pre,List.length_take]
    exact (min_le_left _ _).trans_lt (hlt.trans_le h.len)
  have he : Member s t M d f n (pre p ++ left p) := by rwa [decomp₁]
  exact (cut_estimate hM rfl he).1

/-- A single partition by the cost of the lost prefix suffices. -/
theorem raw_gain (hM : 0 < M) (hu : Pool s t M d f n U) (hU : Fixed U l o)
    (ht : Tails s t M a c w b o D) (hd : 2*(d+a) ≤ d') (hf : 2*(f+c) ≤ f')
    (hw : 0 < w) {F : Ext → Fin (Z w)} (hb : Labelled U D (s/(t:ℝ)) F)
    (hc : (#U * #D)^2 ≤ 2*Z w * #(off U D F)) :
    ∃ r ≤ n+(M+1), ∃ A B : Finset Word, Pool s t M d' f' (2*r) A ∧
      Pool s t M d' f' (2*(n+(M+1)-r)+2*b) B ∧
      2*L (#U)+2*L (#D)-2*w-17-L w-L d ≤ L (#A)+L (#B) := by
  have hp := card_pos.mpr hU.ne
  have hq := card_pos.mpr ht.ne
  have hh := card_pos.mp (Nat.pos_of_mul_pos_left ((by positivity : 0 < (#U * #D)^2).trans_le hc))
  obtain ⟨r,hr,S,hs,h,he⟩ := largest (f:=fun p => cost s t M (pre p)) (V:=range d) hh
    (fun _ hx => mem_range.mpr (prefix_range hM hu hU hx).1)
  rw [card_range] at he
  have hm : S ⊆ off U D F := fun p hp => (h p hp).1
  have ht' : ∀ p ∈ S, cost s t M (pre p) = r := fun p hp => (h p hp).2
  have he' : r ≤ n+(M+1) := by
    obtain ⟨p,hp⟩ := hs
    rw [← ht' p hp]
    exact (prefix_range hM hu hU (hm hp)).2
  obtain ⟨A,hA,hc'⟩ := recovered hM hu hU ht (d':=d') (f':=f') (by omega) (by omega)
    hs hm ht'
  have hB := output hM hu hU ht hd hf hb hs hm ht'
  refine ⟨r,he',A,_,hA,hB,gain_count hp hq hw (by have := mem_range.mp hr; omega)
    (card_pos.mpr hA.ne) (card_pos.mpr hB.ne) ?_⟩
  exact hc.trans (Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left _ hc')))

end
end PaperII.Quota
