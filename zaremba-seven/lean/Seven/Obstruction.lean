import Seven.Approximation

namespace Seven.Lift

/-- An arbitrary sequence of signed folds, in integer coordinates. -/
structure Path (m : ℕ) (p q : ℕ → ℤ) : Prop where
  origin : Base m (p 0) (q 0)
  square : ∀ j, q (j+1) = (q j)^2
  sign : ∀ j, ∃ s : ℤ, (s=1 ∨ s = -1) ∧ p (j+1) = p j*q j+s

variable {m A B : ℕ} {p q : ℕ → ℤ}

theorem Path.base (h : Path m p q) (j : ℕ) : Base m (p j) (q j) := by
  induction j with
  | zero => exact h.origin
  | succ j ih =>
    obtain ⟨s,hs,hp⟩ := h.sign j
    rw [h.square j,hp]
    exact ih.next hs

theorem Path.grow [NeZero m] (h : Path m p q) (seed : Seed A B m (p 0) (q 0))
    (i : ℕ) (hi : i < m) :
    ∃ S : Finset (ZMod m), S.card = i+1 ∧ ∀ k ∈ S, Block A B (p i) (q i) k := by
  induction i with
  | zero =>
    obtain ⟨k,hk⟩ := seed.first
    exact ⟨{k},Finset.card_singleton _,by simpa⟩
  | succ i ih =>
    obtain ⟨S,hc,hS⟩ := ih (by omega)
    obtain ⟨s,hs,hp⟩ := h.sign i
    have hb := h.base i
    let d := (s:ZMod m)*(p i:ZMod m)^2
    have hz : IsUnit d := (unit_cast m hs).mul (hb.num.pow 2)
    obtain ⟨k,hk,hout⟩ := escape S (Finset.card_pos.mp (by omega)) (by omega) d hz
    refine ⟨insert (k+d) S,by rw [Finset.card_insert_of_notMem hout,hc],?_⟩
    intro y hy
    rw [hp,h.square i]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ((hS k hk).children hb hs).2
    · exact ((hS y hy).children hb hs).1

theorem Path.all_residues [NeZero m] (h : Path m p q)
    (seed : Seed A B m (p 0) (q 0)) {j : ℕ}
    (hj : m-1 ≤ j) (k : ZMod m) : Block A B (p j) (q j) k := by
  have hm := NeZero.pos m
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨S,hc,hS⟩ := h.grow seed (m-1) (by omega)
    have full := Finset.eq_univ_of_card S (by rw [ZMod.card]; omega)
    rw [full] at hS
    exact hS k (Finset.mem_univ k)
  | succ j _ ih =>
    obtain ⟨s,hs,hp⟩ := h.sign j
    rw [hp,h.square]
    exact (ih.children (h.base j) hs).1

theorem exclude_from_seed (h : Path m p q) (hm : 3 ≤ m)
    (seed : Seed A B m (p 0) (q 0)) {j K : ℕ} (hj : m-1 ≤ j) (hK : (K+2)*B ≤ A*m)
    (t : ℤ) {Q P : ℕ} (hQ : (Q:ℤ) = m*q j) (hP : (P:ℤ) = p j + t*q j) :
    ¬ Steps K Q P := by
  let _ : Fact (1 < m) := ⟨by omega⟩
  let _ : NeZero m := ⟨by omega⟩
  exact (h.all_residues seed hj t).contradiction (h.base j) hQ hP rfl hK

/-- The general lower bound on the largest partial quotient is floor(4m/3)-1. -/
theorem no_lift (h : Path m p q) (hm : 3 ≤ m) {j K : ℕ} (hj : m-1 ≤ j)
    (hK : (K+2)*3 ≤ 4*m) (t : ℤ) {Q P : ℕ}
    (hQ : (Q:ℤ) = m*q j) (hP : (P:ℤ) = p j + t*q j) : ¬ Steps K Q P :=
  exclude_from_seed h hm (h.origin.start hm) hj hK t hQ hP

/-- Stronger bound floor(15m/7)-1 if the four small denominators are units. -/
theorem no_lift_strong (h : Path m p q) (hm : 3 ≤ m)
    (hc : Nat.Coprime 30 m) (hq : q 0=7 ∨ q 0=49 ∨ 56 ≤ q 0)
    {j K : ℕ} (hj : m-1 ≤ j) (hK : (K+2)*7 ≤ 15*m) (t : ℤ) {Q P : ℕ}
    (hQ : (Q:ℤ) = m*q j) (hP : (P:ℤ) = p j + t*q j) : ¬ Steps K Q P :=
  exclude_from_seed h hm (h.origin.sharp hc hq) hj hK t hQ hP

theorem no_lift_after_six (h : Path 7 p q) {j : ℕ} (hj : 6 ≤ j)
    (t : ℤ) {Q P : ℕ} (hQ : (Q:ℤ) = 7*q j) (hP : (P:ℤ) = p j + t*q j) :
    ¬ Steps 5 Q P :=
  no_lift h (by decide) hj (by decide) t hQ hP

theorem Path.denominator (h : Path m p q) (j : ℕ) :
    q j = q 0 ^ (2^j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [h.square,ih,pow_succ 2 j,pow_mul]

/-- Any lift of a signed-fold numerator to this odd exponent has
a quotient at least 14. Other numerator constructions remain possible. -/
theorem odd_exponent {c : ℕ} (h : Path 7 p q) (h0 : q 0 = 7^c)
    {j K : ℕ} (hj : 6 ≤ j) (hK : K ≤ 13) (t : ℤ)
    {P : ℕ} (hP : (P:ℤ) = p j + t*q j) :
    ¬ Steps K (7^(c*2^j+1)) P := by
  have range : q 0 = 7 ∨ q 0 = 49 ∨ 56 ≤ q 0 := by
    by_cases h3 : 3 ≤ c
    · right; right
      rw [h0]
      exact (show (56:ℤ) ≤ 7^3 by decide).trans (pow_le_pow_right₀ (by decide) h3)
    · have ht := h.origin.large
      interval_cases c <;> norm_num at h0 <;> omega
  refine no_lift_strong h (by decide) (by decide) range hj (by omega) t ?_ hP
  rw [h.denominator,h0]
  push_cast
  rw [pow_succ 7 (c*2^j),pow_mul,mul_comm]

end Seven.Lift
