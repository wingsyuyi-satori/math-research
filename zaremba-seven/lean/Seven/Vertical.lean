import Seven.Saturation

/-! Two consecutive stationary steps give a second independent direction.
The change of coordinates is integral even for composite moduli. -/

namespace Seven.Lift.Scale

variable {m r : ℕ} {p q b a s f : ℤ} {P Q : ℕ → ℤ}

theorem twice [Fact (1 < m)] [NeZero m] [NeZero r] (path : Path m P Q)
    (h : Safe 4 3 (Q 0) 1 (1*P 0-a*Q 0)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2*(m*r^2)-3 ∧
      states m r (P i) (Q i) = states m r (P (i+1)) (Q (i+1)) ∧
      states m r (P (i+1)) (Q (i+1)) = states m r (P (i+2)) (Q (i+2)) := by
  let N := m*r^2
  have hm := NeZero.pos m
  have hr := NeZero.pos r
  have hp : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by unfold N; positivity)
  by_contra hn
  have growth (k : ℕ) (hx : k < N) :
      k+2 ≤ (states m r (P (2*k+1)) (Q (2*k+1))).card := by
    induction k with
    | zero => exact first path h
    | succ k ih =>
      let i := 2*k+1
      rw [show 2*(k+1)+1=i+2 by unfold i; omega]
      have h1 := mono (r:=r) path i
      have h2 := mono (r:=r) path (i+1)
      have h3 := Finset.Subset.trans h1 h2
      have hne : states m r (P i) (Q i) ≠ states m r (P (i+2)) (Q (i+2)) := by
        intro he
        have hi : 1 ≤ i := by unfold i; omega
        have hn' : i ≤ 2*(m*r^2)-3 := by change i ≤ 2*N-3; unfold i; omega
        refine hn ⟨i,hi,hn',Finset.Subset.antisymm h1 ?_,Finset.Subset.antisymm h2 ?_⟩
        · rwa [he]
        · rwa [← he]
      have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h3,hne⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) ht)
  have h1 := growth (N-1) (by omega)
  have h2 := Finset.card_le_univ (states m r (P (2*(N-1)+1)) (Q (2*(N-1)+1)))
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card,←sq] at h2
  have : N-1+2 ≤ N := le_trans h1 h2
  omega

theorem unreflect [NeZero m] [NeZero r] (co : m.Coprime r) (h0 : Base m p q)
    (hs : s=1 ∨ s = -1) (flat : states m r p q = states m r (p*q+s) (q^2))
    (hb : (b:ZMod m)=1)
    (hz : Reached p q (code m r (b-s*q*(b*p-a*q)) (a-s*p*(b*p-a*q)))) :
    Reached p q (code m r b a) := by
  obtain ⟨n,hn,hn'⟩ := simultaneous co (-1) (-1)
  let e := b*p-a*q
  have hb' : ((b-s*q*e:ℤ):ZMod m)=1 := by simp [h0.den,hb]
  have hh := shear h0 hs flat hz hb' n
  dsimp only at hh
  rw [show (b-s*q*(b*p-a*q))*p-(a-s*p*(b*p-a*q))*q=b*p-a*q by ring] at hh
  suffices eq : code m r (b-s*q*e-n*s*q*e) (a-s*p*e-n*s*p*e) = code m r b a by
    rw [← eq]
    exact hh
  simp only [code,Prod.mk.injEq]
  push_cast
  rw [hn,hn']
  exact ⟨by ring,by ring,by ring⟩

/-- Conjugate the second shear by the first to send (b,a) to (b,a-n*f*b).
Here f is the second sign and n can be chosen freely. -/
theorem vertical [NeZero m] [NeZero r] (co : m.Coprime r) (h0 : Base m p q)
    (hs : s=1 ∨ s = -1) (hf : f=1 ∨ f = -1)
    (flat : states m r p q = states m r (p*q+s) (q^2))
    (flat' : states m r (p*q+s) (q^2) = states m r ((p*q+s)*q^2+f) ((q^2)^2))
    (hb : (b:ZMod m)=1) (hz : Reached p q (code m r b a)) (n : ℕ) :
    Reached p q (code m r b (a-n*f*b)) := by
  let e := b*p-a*q
  have hb' : ((b-s*q*e:ℤ):ZMod m)=1 := by simp [h0.den,hb]
  have hh := shear (h0.next hs) hf flat' (hz.reflChild h0 hs hb) hb' n
  dsimp only at hh
  apply unreflect co h0 hs flat hb
  rw [← mem_states,flat,mem_states]
  rw [show (b-s*q*(b*p-a*q))*(p*q+s)-(a-s*p*(b*p-a*q))*q^2=s*b by
    rcases hs with rfl|rfl <;> ring] at hh
  rw [show b-s*q*(b*p-(a-n*f*b)*q)=b-s*q*e-n*f*q^2*(s*b) by unfold e; ring,
      show a-n*f*b-s*p*(b*p-(a-n*f*b)*q)=a-s*p*e-n*f*(p*q+s)*(s*b) by
        unfold e; rcases hs with rfl|rfl <;> ring]
  exact hh

end Seven.Lift.Scale
