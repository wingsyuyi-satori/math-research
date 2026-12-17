import Seven.Obstruction
import Mathlib.Data.Fintype.Prod

/-! Keep both coordinates modulo r and the numerator coordinate modulo m.
The denominator coordinate remains one modulo m. Both descendants are
certified with exactly the same energy inequality. -/

namespace Seven.Lift.Scale

abbrev State (m r : ℕ) := ZMod m × ZMod r × ZMod r

def code (m r : ℕ) (b a : ℤ) : State m r := (a,b,a)

variable {m r : ℕ} {p q b a s : ℤ}

def Reached (p q : ℤ) (z : State m r) : Prop :=
  ∃ b a : ℤ, (b:ZMod m)=1 ∧ code m r b a = z ∧ Safe 4 3 q b (b*p-a*q)

noncomputable def states (m r : ℕ) [NeZero m] [NeZero r] (p q : ℤ) :
    Finset (State m r) := by
  classical
  exact Finset.univ.filter (Reached p q)

theorem mem_states [NeZero m] [NeZero r] {z : State m r} :
    z ∈ states m r p q ↔ Reached p q z := by
  classical
  simp [states]

theorem advance (h : Safe 4 3 q b (b*p-a*q)) (hq : 4 ≤ q)
    (hs : s=1 ∨ s = -1) :
    Safe 4 3 (q^2) b (b*(p*q+s)-a*q^2) := by
  rw [show b*(p*q+s)-a*q^2=q*(b*p-a*q)+s*b by ring]
  apply h.advance hq rfl
  have hs' : |s| = 1 := by rcases hs with rfl|rfl <;> simp
  have hq' : 0 < q := by omega
  have hh := abs_add_le (q*(b*p-a*q)) (s*b)
  rwa [abs_mul q,abs_of_pos hq',abs_mul s,hs',one_mul] at hh

theorem mirror (h : Safe 4 3 q b (b*p-a*q)) (hq : 4 ≤ q)
    (hs : s=1 ∨ s = -1) :
    let e := b*p-a*q
    Safe 4 3 (q^2) (b-s*q*e) ((b-s*q*e)*(p*q+s)-(a-s*p*e)*q^2) := by
  dsimp only
  let e := b*p-a*q
  have hs' : |s| = 1 := by rcases hs with rfl|rfl <;> simp
  have hq' : 0 < q := by omega
  rw [show (b-s*q*e)*(p*q+s)-(a-s*p*e)*q^2 = s*b by
        rcases hs with rfl | rfl <;> unfold e <;> ring]
  apply Safe.swap
  apply h.advance hq (by rw [abs_mul,hs',one_mul])
  have hh := abs_sub b (s*q*e)
  rw [abs_mul (s*q),abs_mul s,abs_of_pos hq',hs',one_mul,add_comm] at hh
  exact hh

theorem Reached.reflChild (h : Reached p q (code m r b a))
    (h0 : Base m p q) (hs : s=1 ∨ s = -1) (hb : (b:ZMod m)=1) :
    let e := b*p-a*q
    Reached (p*q+s) (q^2) (code m r (b-s*q*e) (a-s*p*e)) := by
  obtain ⟨c,d,hc,hcd,hv⟩ := h
  dsimp only
  refine ⟨c-s*q*(c*p-d*q),d-s*p*(c*p-d*q),by simp [h0.den,hc],?_,mirror hv h0.large hs⟩
  simp only [code,Prod.mk.injEq] at hcd ⊢
  push_cast
  rw [hcd.1,hcd.2.1,hcd.2.2,hc,hb]
  exact ⟨rfl,rfl,rfl⟩

variable {P Q : ℕ → ℤ}

theorem mono [NeZero m] [NeZero r] (path : Path m P Q) (i : ℕ) :
    states m r (P i) (Q i) ⊆ states m r (P (i+1)) (Q (i+1)) := by
  intro z hz
  obtain ⟨b,a,hb,he,hv⟩ := mem_states.mp hz
  obtain ⟨s,hs,hp⟩ := path.sign i
  rw [hp,path.square]
  exact mem_states.mpr ⟨b,a,hb,he,advance hv (path.base i).large hs⟩

theorem keep (path : Path m P Q) (h : Safe 4 3 (Q 0) b (b*P 0-a*Q 0)) (i : ℕ) :
    Safe 4 3 (Q i) b (b*P i-a*Q i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨s,hs,hp⟩ := path.sign i
    rw [hp,path.square]
    exact advance ih (path.base i).large hs

theorem first [Fact (1 < m)] [NeZero m] [NeZero r] (path : Path m P Q)
    (h : Safe 4 3 (Q 0) 1 (1*P 0-a*Q 0)) :
    2 ≤ (states m r (P 1) (Q 1)).card := by
  obtain ⟨s,hs,hp⟩ := path.sign 0
  let e := 1*P 0-a*Q 0
  have h0 := path.base 0
  have he : (e:ZMod m) = P 0 := by simp [e,h0.den]
  let z := code m r 1 a
  let w := code m r (1-s*Q 0*e) (a-s*P 0*e)
  have hne : z ≠ w := by
    intro hw
    have eq := congrArg Prod.fst hw
    simp only [z,w,code,Int.cast_sub,Int.cast_mul] at eq
    have he0 : (s:ZMod m)*(P 0:ZMod m)*(e:ZMod m) = 0 := by
      exact (sub_eq_self.mp eq.symm)
    rw [he] at he0
    exact ((unit_cast m hs).mul h0.num |>.mul h0.num).ne_zero he0
  have hz : z ∈ states m r (P 1) (Q 1) := mono path 0 (mem_states.mpr ⟨1,a,by simp,rfl,h⟩)
  have hw : w ∈ states m r (P 1) (Q 1) := by
    rw [hp,path.square]
    exact mem_states.mpr ⟨_,_,by simp [h0.den],rfl,mirror h h0.large hs⟩
  have hsub : ({z,w} : Finset (State m r)) ⊆ states m r (P 1) (Q 1) := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  simpa [hne] using Finset.card_le_card hsub

theorem plateau [Fact (1 < m)] [NeZero m] [NeZero r] (path : Path m P Q)
    (h : Safe 4 3 (Q 0) 1 (1*P 0-a*Q 0)) :
    ∃ i : ℕ, 1 ≤ i ∧ i < m*r^2 ∧
      states m r (P i) (Q i) = states m r (P (i+1)) (Q (i+1)) := by
  by_contra! hn
  let N := m*r^2
  have hp : 1 ≤ N := by
    have h1 := NeZero.pos m
    have h2 := NeZero.pos r
    unfold N
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have growth (i : ℕ) (hi : 1 ≤ i) (hx : i ≤ N) :
      i+1 ≤ (states m r (P i) (Q i)).card := by
    induction i, hi using Nat.le_induction with
    | base => exact first path h
    | succ i hi ih =>
      have h0 := ih (by omega)
      have ne := hn i hi (by exact hx)
      have ht := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨mono path i,ne⟩)
      omega
  have h1 := growth N hp le_rfl
  have h2 := Finset.card_le_univ (states m r (P N) (Q N))
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card,←sq] at h2
  exact (Nat.not_succ_le_self N) (le_trans h1 h2)

theorem onward [NeZero m] [NeZero r] (path : Path m P Q)
    {i j : ℕ} (hij : i ≤ j) :
    states m r (P i) (Q i) ⊆ states m r (P j) (Q j) := by
  induction j, hij using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ j _ ih => exact Finset.Subset.trans ih (mono path j)

end Seven.Lift.Scale
