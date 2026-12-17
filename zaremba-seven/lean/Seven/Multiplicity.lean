import Seven.Branches

namespace Seven

variable {K J q p n N : ℕ} {P Q : ℕ → Prop}

theorem Family.two {x y : ℕ} (hx : P x) (hy : P y) (hne : x ≠ y) :
    Family P 2 := by
  refine ⟨fun i => if i = 0 then x else y,?_,?_⟩
  · intro i _
    dsimp only
    split <;> assumption
  · intro i j hi hj e
    dsimp only at e
    split at e <;> split at e <;> omega

theorem Family.fork (h : Family P N) (g : ℕ → ℕ → ℕ)
    (ok : ∀ x i, P x → i < 2 → Q (g x i))
    (sep : ∀ x y i j, P x → P y → i < 2 → j < 2 → g x i = g y j → x=y ∧ i=j) :
    Family Q (N*2) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun i => g (f (i/2)) (i%2),?_,?_⟩
  · intro i hi
    exact ok _ _ (hf _ (by omega)) (by omega)
  · intro i j hi hj e
    obtain ⟨hxy,hij⟩ := sep _ _ (i%2) (j%2)
      (hf (i/2) (by omega)) (hf (j/2) (by omega)) (by omega) (by omega) e
    have := he _ _ (by omega) (by omega) hxy
    omega

theorem Family.square (h : Family (Ready K q) N) (hq : 3 ≤ q) :
    Family (Ready K (q^2)) (N*2) := by
  apply h.fork (fun p i => if i=0 then p*q-1 else p*q+1)
  · intro x i hx _
    split
    · exact hx.children.1
    · exact hx.children.2
  · intro x y i j _ _ hi hj e
    have hxy : x = y := by
      rcases lt_trichotomy x y with hlt|he|hgt
      · have hl := Nat.mul_le_mul_right q (show x+1 ≤ y from hlt)
        rw [Nat.add_mul,one_mul] at hl
        split at e <;> split at e <;> omega
      · exact he
      · have hl := Nat.mul_le_mul_right q (show y+1 ≤ x from hgt)
        rw [Nat.add_mul,one_mul] at hl
        split at e <;> split at e <;> omega
    subst y
    split at e <;> split at e <;> omega

theorem Family.reflect (h : Family (Ready K q) N) : Many K q (N*2) := by
  apply h.fork (fun p i => if i=0 then p else q-p)
  · intro x i hx _
    split
    · exact hx.complement.2.1
    · exact hx.complement.2.2
  · intro x y i j hx hy hi hj e
    have hx' := hx.complement.1
    have hy' := hy.complement.1
    split at e <;> split at e <;> omega

/-- For any base q, each initial numerator produces 2^j independent sign choices. -/
theorem Family.iterate (h : Family (Ready K q) N) (hq : 3 ≤ q) (j : ℕ) :
    Family (Ready K (q^(2^j))) (N*2^j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ, pow_mul,← mul_assoc]
    have hp : 0 < 2^j := Nat.pow_pos (by decide)
    exact ih.square (hq.trans (Nat.le_self_pow (by omega) _))

theorem Many.raise (h : Many K q N) (hle : K ≤ J) : Many J q N := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,?_,he⟩
  intro i hi
  obtain ⟨hp,hq,hc,hs⟩ := hf i hi
  refine ⟨hp,hq,hc,?_⟩
  clear hf hp hq hc
  generalize f i = a at hs ⊢
  induction hs with
  | stop n => exact Steps.stop _
  | step hp h1 h2 _ ih => exact Steps.step hp h1 (h2.trans hle) ih

def Rich (K c : ℕ) : Prop := ∀ j, Many K (7^(c*2^j)) (2^(j+2))

theorem Rich.raise {c : ℕ} (h : Rich K c) (hle : K ≤ J) : Rich J c :=
  fun j => (h j).raise hle

theorem rich_of_cert {a d : ℕ} {w : List ℕ} (h : cert K n p a d w = true)
    (hne : (mat ((a::w)++[d])).b ≠ p) (hn : 0 < n) : Rich K n := by
  have hv := ready_of_cert h
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hak⟩,hd⟩,hdk⟩,hw⟩,hq⟩,_⟩ := h
  have hs := Family.two (ready_rev ha hak hd hdk hw hq) hv hne
  intro j
  have hq' : 3 ≤ 7^n := (show 3 ≤ 7 by decide).trans (Nat.le_self_pow (by omega) _)
  rw [pow_mul,show 2^(j+2) = 2*2^j*2 by rw [pow_add]; ring]
  exact (hs.iterate hq' j).reflect

end Seven
