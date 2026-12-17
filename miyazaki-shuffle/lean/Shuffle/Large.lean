import Shuffle.Special

namespace Shuffle

variable {S L W m n e : ℕ}

private theorem gap_sq {x y w : ℕ} (h : x^2=y^2+w ∨ y^2=x^2+w)
    (hw : 0 < w) : y ≤ w := by
  rcases h with h|h
  · have hxy : y < x := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    have := Nat.pow_le_pow_left hxy 2
    change (y+1)^2 ≤ x^2 at this
    nlinarith
  · have hxy : x < y := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    have hh := Nat.mul_le_mul_left x (show x+1 ≤ y from hxy)
    have hh' := Nat.mul_le_mul_right y (show x+1 ≤ y from hxy)
    nlinarith

private theorem gap_cube {x y w : ℕ} (h : x^3=y^3+w ∨ y^3=x^3+w)
    (hw : 0 < w) : y^2 ≤ w := by
  have ht : ∀ i j : ℕ, i^3 + w = j^3 → j^2 ≤ w := by
    intro i j e
    have hij : i < j := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by omega)
    have h2 := Nat.mul_le_mul_left (j^2) (show i+1 ≤ j from hij)
    have h3 := Nat.mul_le_mul_right i (Nat.pow_le_pow_left hij.le 2)
    nlinarith
  rcases h with h|h
  · have hxy : y < x := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by omega)
    exact le_trans (Nat.pow_le_pow_left hxy.le 2) (ht y x h.symm)
  · exact ht x y h.symm

theorem Case.six (t : Case S L W m 6 e) (h : m=8 ∨ m=9) : False := by
  have lw := t.we t.ee
  have lp := t.l
  have wp : 0 < W^e := by have := t.w; positivity
  rcases h with he|he <;> subst m
  · have h' : (S^4)^2 = (L^3)^2+W^e ∨ (L^3)^2 = (S^4)^2+W^e := by
      simpa only [Near, ←pow_mul, show 4*2=8 by decide, show 3*2=6 by decide] using t.near
    have hh := gap_sq h' wp
    have := Nat.mul_le_mul_right (L^2) lp
    nlinarith
  · have h' : (S^3)^3 = (L^2)^3+W^e ∨ (L^2)^3 = (S^3)^3+W^e := by
      simpa only [Near, ←pow_mul, show 3*3=9 by decide, show 2*3=6 by decide] using t.near
    have hh := gap_cube h' wp
    have hL := Nat.pow_le_pow_left lp 2
    nlinarith

private theorem degree_check (h1 : 3 ≤ n) (h2 : n ≤ 7) (h3 : n < m)
    (h4 : m < 2*n) (h5 : n = 7 → m = 8)
    (h6 : ¬ (m = 7 ∧ n = 5)) (h7 : n = 6 → m ≠ 8 ∧ m ≠ 9) :
    m % 2 + 2*(2*(m/2)-n) ≤ 9 ∧ n*(m%2 + 2*(2*(m/2)-n)) < m*(2*(m/2)-n+1) := by
  have hb : m ≤ 11 := by omega
  interval_cases n <;> interval_cases m <;> first | decide | omega

theorem Case.large (t : Case S L W m n e) (big : 16384 ≤ L)
    (hn : n ≤ 7) (h7 : n = 7 → m = 8) : False := by
  have tn := t.lo
  have tm := t.mn
  have th := t.hi
  have lim : m ≤ 11 := by omega
  have h5 : ¬ (m = 7 ∧ n = 5) := by
    rintro ⟨rfl,rfl⟩
    exact t.seven_five big
  have h6 : n = 6 → m ≠ 8 ∧ m ≠ 9 := by
    rintro rfl
    exact ⟨fun h => t.six (.inl h), fun h => t.six (.inr h)⟩
  obtain ⟨hk,hw⟩ := degree_check tn hn tm th h7 h5 h6
  obtain ⟨H,hH,hd,hh⟩ := t.distance big lim
  have hl := t.monomial_lt big lim hd (m%2) (2*(m/2)-n) hk hw
  have hS := t.s
  have hW := (t.skinny big hn).2.1
  have low : 1 < S^(m%2) * H^(2*(m/2)-n) := by
    by_cases he : m%2=0
    · rw [he,pow_zero,one_mul]
      exact Nat.one_lt_pow (by omega) hH
    · exact lt_of_lt_of_le (Nat.one_lt_pow he hS)
        (Nat.le_mul_of_pos_right _ (by positivity))
  apply notpm (V := W) low (by omega)
  exact t.reduce (k := m/2) (by rcases hh with h|h <;> omega) (by omega) (by omega)

end Shuffle
