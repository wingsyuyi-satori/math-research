import Shuffle.Basic

namespace Shuffle
variable {S L W m n e H : ℕ}

theorem Case.powerBounds (t : Case S L W m n e) (big : 16384 ≤ L) :
    10*S^m ≤ 11*L^n ∧ L^n ≤ 2*S^m := by
  have he := t.we t.ee
  have hh : 20*L^2 ≤ L^n := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < L) t.lo)
    rw [show L^3 = L*L^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  rcases t.near with h | h <;> omega

theorem Case.skinny (t : Case S L W m n e) (big : 16384 ≤ L) (hn : n ≤ 7) :
    3*S < L ∧ 9*L < 10*W ∧ 9*W < 10*L := by
  have hs := t.s
  have h1 := (t.powerBounds big).1
  have h2 : S^(n+1) ≤ S^m := Nat.pow_le_pow_right (by omega : 0 < S) t.mn
  have h3 : 3*S < L := by
    apply (Nat.pow_lt_pow_iff_left (n := n+1) (by omega)).mp
    rw [mul_pow, pow_succ L]
    calc
      _ ≤ 6561 * (2*L^n) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : n+1 ≤ 8)) (by omega)
      _ = L^n * 13122 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have h4 := Nat.pow_lt_pow_left h3 (by decide : 2 ≠ 0)
  refine ⟨h3, (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp ?_,
      (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp ?_⟩
  all_goals rcases t.tri with h | h <;> nlinarith

/-- H is the positive distance between the base of the small term and the larger base. -/
theorem Case.distance (t : Case S L W m n e) (big : 16384 ≤ L) (hm : m ≤ 11) :
    ∃ H : ℕ, 1 < H ∧ S^2 = H*(L+W) ∧
       ((L = W+H ∧ S^2+W^2=L^2) ∨ (W = L+H ∧ S^2+L^2=W^2)) := by
  have hs := t.s
  have ht : ∃ H : ℕ, 0 < H ∧ S^2 = H*(L+W) ∧
       ((L = W+H ∧ S^2+W^2=L^2) ∨ (W = L+H ∧ S^2+L^2=W^2)) := by
    rcases t.tri with h|h
    · have hh : W < L := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
      obtain ⟨H,hH⟩ := Nat.exists_eq_add_of_le hh.le
      exact ⟨H, by omega, by nlinarith, Or.inl ⟨hH,h⟩⟩
    · have hh : L < W := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
      obtain ⟨H,hH⟩ := Nat.exists_eq_add_of_le hh.le
      exact ⟨H, by omega, by nlinarith, Or.inr ⟨hH,h⟩⟩
  obtain ⟨u,hu,hp,hq⟩ := ht
  refine ⟨u,?_,hp,hq⟩
  by_contra! hc
  have hu1 : u = 1 := by omega
  subst u
  have hw : W ≤ L+1 := by rcases hq with h|h <;> omega
  have low := (t.powerBounds big).2
  have hh : 10*S^2 ≤ 21*L := by omega
  have nn := t.hi
  have hsmall : 4*21^m < 10^m * L := by
    have hl := Nat.mul_le_mul_left (10^m) big
    have hg : 4*21^m < 10^m * 16384 := by interval_cases m <;> decide
    exact lt_of_lt_of_le hg hl
  have ha : 10^m * (L^n)^2 ≤ 4*(10*S^2)^m := by
    have he : 4*(10*S^2)^m = 10^m * (2*S^m)^2 := by
      rw [mul_pow, ← pow_mul, mul_comm 2 m, pow_mul]
      ring
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)
  have hb := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hh m)
  rw [mul_pow 21, ← mul_assoc] at hb
  have hc' := Nat.mul_lt_mul_of_pos_right hsmall (show 0 < L^m by positivity)
  have hd : 10^m * L * L^m ≤ 10^m * (L^n)^2 := by
    rw [mul_assoc, ← pow_succ', ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  exact (not_lt_of_ge hd) (lt_of_le_of_lt (le_trans ha hb) hc')

theorem Case.monomial_lt (t : Case S L W m n e) (big : 16384 ≤ L)
    (hm : m ≤ 11) (h : S^2 = H*(L+W)) (i r : ℕ)
    (hk : i+2*r ≤ 9) (degree : n*(i+2*r) < m*(r+1)) :
    2*(S^i * H^r) < L := by
  let k := i+2*r
  have h1 := (t.powerBounds big).1
  have hl : H*L ≤ S^2 := by rw [h]; exact Nat.mul_le_mul_left H (Nat.le_add_right L W)
  have h2 : (S^i * H^r) * L^r ≤ S^k := by
    dsimp [k]
    rw [mul_assoc, ← mul_pow, pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
  have h3 : 2^m * 11^k < 10^k * L := by
    have h4 : 2^m ≤ 2048 := Nat.pow_le_pow_right (by decide) hm
    have h5 : 11^k ≤ 4*10^k := by
      have : k ≤ 9 := hk
      interval_cases k <;> decide
    calc
      _ ≤ 2048 * (4*10^k) := Nat.mul_le_mul h4 h5
      _ = 10^k * 8192 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have h6 : (2*(S^i * H^r))^m * (10^k * L^(m*r)) < L^m * (10^k * L^(m*r)) := by
    calc
      _ = 2^m * 10^k * ((S^i * H^r)*L^r)^m := by
        rw [mul_pow 2, mul_pow (S^i * H^r), ← pow_mul, mul_comm r m]
        ring
      _ ≤ 2^m * 10^k * (S^k)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ = 2^m * (10*S^m)^k := by
        rw [← pow_mul, mul_comm k m, pow_mul, mul_pow 10]
        ring
      _ ≤ 2^m * (11*L^n)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = (2^m * 11^k) * L^(n*k) := by rw [mul_pow 11, ← pow_mul]; ring
      _ < (10^k * L) * L^(n*k) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
      _ = 10^k * L^(n*k+1) := by rw [mul_assoc, pow_succ']
      _ ≤ 10^k * L^(m*(r+1)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) degree)
      _ = _ := by rw [Nat.mul_add, mul_one, pow_add]; ring
  exact (Nat.pow_lt_pow_iff_left (by have := t.mn; omega : m ≠ 0)).mp
     (Nat.lt_of_mul_lt_mul_right h6)

end Shuffle
