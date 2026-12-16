module

public import PaperIIRawGain
public import PaperIIBudgets

@[expose] public section

namespace PaperII.Quota
open LU Runs Finset Cost Suffix
noncomputable section

/-- Abstract logarithmic output of the collision and prefix argument. -/
def Trade (s t M d f n b : ℕ) (profit : ℝ) : Prop :=
  ∃ r ≤ n+(M+1), ∃ A B : Finset Word, Pool s t M d f (2*r) A ∧
    Pool s t M d f (2*(n+(M+1)-r)+2*b) B ∧ profit ≤ L (#A)+L (#B)

variable {s t M a c w b d f n r l d' f' : ℕ} {U D : Finset Word} {o : Bool}

theorem trade (hM : 0 < M) (hu : Pool s t M d f n U) (hU : Fixed U l o)
    (ht : Tails s t M a c w b o D) (hd : 2*(d+a) ≤ d') (hf : 2*(f+c) ≤ f')
    (hw : 0 < w) (h : L (Z w) + 1 ≤ L (#U) ∨
      (L (Z w) + 15 ≤ L (#U) + L (#D) ∧
        (∀ v ∈ D, Den t 0 (eval (s/(t:ℝ)) v)) ∧ 0 < t ∧ ¬ Cert (s/(t:ℝ)) d' f')) :
    Trade s t M d' f' n b (2*L (#U)+2*L (#D)-2*w-17-L w-L d) := by
  obtain ⟨F,hF⟩ := labels hu ht hw
  have hp := card_pos.mpr hu.ne
  have hq := card_pos.mpr ht.ne
  have hz : 0 < Z w := by unfold Z; positivity
  apply raw_gain hM hu hU ht hd hf hw hF
  rcases h with h | ⟨h,he,ht',hc⟩
  · apply off_count _ _ _ (b:=#D) (fun _ _ _ _ => card_filter_le _ _)
    apply Nat.mul_le_mul_right
    suffices L (↑(2*Z w:ℕ)) ≤ L (#U) from by
      exact_mod_cast (Real.logb_le_logb (by norm_num : (1:ℝ)<2)
        (by positivity) (by positivity)).mp this
    rw [log_mul (by decide) hz,Nat.cast_ofNat,log_two,add_comm]
    exact h
  have hi : Set.InjOn (eval (s/(t:ℝ))) ↑D := fun x hx y hy =>
    Short.unique hc ((ht.mem _ hx).1.mono (by omega) (by omega))
      ((ht.mem _ hy).1.mono (by omega) (by omega))
  apply off_count _ _ _ (integral_choices ht' he hi hF)
  suffices L (↑(2*Z w*2^14:ℕ)) ≤ L (↑(#U * #D:ℕ)) from by
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1:ℝ)<2)
      (by positivity) (by positivity)).mp this
  rw [log_mul (by positivity) (by positivity),log_mul (by decide) hz,log_pow',
    Nat.cast_ofNat,log_two,Nat.cast_ofNat,log_mul hp hq]
  linarith

/-- A state is represented by any nonempty collection satisfying its cutoffs.
This avoids assuming a maximizer for the number of admissible words. -/
def State (s t M d f N : ℕ) : Budgets.States :=
  fun x y => ∃ n : ℕ, n+2*(M+1) ≤ N ∧ ∃ A, Pool s t M d f n A ∧ x = n ∧ y = L (#A)

def Step (s t M d f N n : ℕ) (c k : ℝ) : Prop :=
  ∃ x y x' y', State s t M d f N x y ∧ State s t M d f N x' y' ∧
    (x+x')/2 ≤ (n:ℝ)+(↑(M+1):ℝ)+c ∧ k ≤ (y+y')/2

variable {N N' : ℕ} {i j k : ℝ} {A : Finset Word}

theorem Trade.step (h : Trade s t M d f n b i) (hn : 2*(n+2*(M+1))+2*b ≤ N)
    (hc : (b:ℝ) ≤ j) (hk : 2*k ≤ i) : Step s t M d f N n j k := by
  obtain ⟨r,hr,A,B,hA,hB,he⟩ := h
  refine ⟨_,_,_,_,⟨_,by omega,A,hA,rfl,rfl⟩,⟨_,by omega,B,hB,rfl,rfl⟩,?_,by linarith⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr]
  push_cast
  linarith

theorem same_step (h : Pool s t M d f n A) (hn : n+2*(M+1) ≤ N')
    (hd : d ≤ d') (hf : f ≤ f') (hj : 0 ≤ j) (hk : k ≤ L (#A)) :
    Step s t M d' f' N' n j k := by
  have hh : Pool s t M d' f' n A :=
    ⟨h.ne,fun x hx => ⟨(h.mem _ hx).toShort.mono hd hf,(h.mem _ hx).paid,(h.mem _ hx).height⟩⟩
  have hp : State s t M d' f' N' n (L (#A)) := ⟨n,hn,A,hh,rfl,rfl⟩
  exact ⟨_,_,_,_,hp,hp,by linarith [Nat.cast_nonneg (α:=ℝ) (M+1)],by linarith⟩

end
end PaperII.Quota
