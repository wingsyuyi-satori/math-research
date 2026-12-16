import SignedNL.LocalTests
import SignedNL.Sum

/-! Pricing the local choices at every rational prime. -/
namespace SignedNL
noncomputable section

def Mode.row : Mode → Row
  | .three => .X3
  | .five => .P5
  | .seven => .P7

theorem Mode.row_a (s : Mode) : s.row.a = s.a := by cases s <;> rfl
theorem Mode.row_r (s : Mode) : s.row.rate = s.g := by cases s <;> rfl

theorem tame_bid (s : Mode) {n p e f : ℕ} (hp : 3 < p)
    (hf : e = 0 ∨ s.k ≤ e) :
    Test s.a n p 0 (e+f) (s.bid n p 0 e f) := by
  have h2 : p ≠ 2 := by omega
  have h3 : p ≠ 3 := by omega
  rcases hf with rfl|hf
  · by_cases h : f=0
    · subst f
      exact .tameZero hp rfl (by simp [Mode.bid,h2,h3])
    cases s with
    | three => exact .tameZero hp rfl (by simp [Mode.bid,Mode.a,Profile.r,h2,h3])
    | five | seven =>
      refine .tameActive hp rfl (by omega) .P1 rfl ?_
      apply le_trans _ (Row.lower .P1 (by positivity) ?_)
      · simp [Mode.bid,h2,h3,Mode.a,Profile.r,Row.rate]
      · have ht : (1:ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
        norm_num [Row.k]
        omega
  · have hk : 1 ≤ s.k := by cases s <;> decide
    refine .tameActive hp rfl (by omega) s.row s.row_a ?_
    apply le_trans _ (s.row.lower (by positivity) ?_)
    · rw [Mode.row_r]
      have hr : s.a.r ≤ s.g := by cases s <;> norm_num [Mode.a,Mode.g,Profile.r]
      simp only [Mode.bid,ite_eq_right h2,ite_eq_right h3,Nat.cast_zero,mul_zero,add_zero,
        sub_zero,Nat.cast_add]
      rw [mul_add]
      gcongr
    · have ht : (s.k:ℝ) ≤ (e:ℝ)+f := by exact_mod_cast (by omega : s.k ≤ e+f)
      cases s <;> norm_num [Mode.k, Mode.row, Row.k] at ht ⊢ <;> linarith

theorem two_bid (s : Mode) (n m : ℕ) :
    Test s.a n 2 0 m (s.bid n 2 0 0 m) := by
  rcases lt_or_ge m 2 with h|h
  · refine .twoUnit rfl rfl ?_
    have hm : (m:ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    cases s <;> norm_num [Mode.bid,Mode.a,Profile.e2,Profile.r,Profile.W,Profile.off,min_def] <;>
      linarith
  rcases h.eq_or_lt with h|h
  · subst m
    refine .twoUnramified rfl rfl le_rfl ?_
    cases s <;> norm_num [Mode.bid,Mode.a,Profile.e2,Profile.r,Profile.W]
  cases s with
  | three =>
    exact .twoUnramified rfl rfl (by omega)
      (by norm_num [Mode.bid,Mode.a,Profile.e2,Profile.r])
  | five | seven =>
    have hm : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    refine .twoActive rfl rfl h .P2 rfl ?_
    apply le_trans _ (Row.lower .P2 (by linarith) ?_)
    · norm_num [Mode.bid,Mode.a,Profile.r,Profile.e2,Profile.W,Row.rate]
      linarith
    · norm_num [Row.k]
      linarith

theorem three_bid (s : Mode) (n m : ℕ) :
    Test s.a n 3 0 m (s.bid n 3 0 0 m) := by
  rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ 4 ≤ m by omega) with rfl|rfl|rfl|rfl|h
  · refine .threeZero rfl rfl rfl ?_
    cases s <;> norm_num [Mode.bid,Mode.a,Profile.off,Profile.r,Profile.W,Profile.e3,min_def]
  · refine .threeOne rfl rfl rfl ?_
    cases s <;> norm_num [Mode.bid,Mode.a,Profile.off,Profile.r,Profile.W,Profile.e3,min_def]
  · refine .threeUnweighted rfl rfl (by decide) ?_
    cases s <;> norm_num [Mode.bid,Mode.a,Profile.r,Profile.W,Profile.e3,max_def]
  · refine .threeUnweighted rfl rfl (by decide) ?_
    cases s <;> norm_num [Mode.bid,Mode.a,Profile.r,Profile.W,Profile.e3,max_def]
  have hm : (4:ℝ) ≤ m := by exact_mod_cast h
  cases s with
  | three =>
    refine .threeUnweighted rfl rfl (by omega) ?_
    rw [max_eq_left (show 5/2-(m:ℝ) ≤ 0 by linarith)]
    norm_num [Mode.bid,Mode.a,Profile.r,Profile.e3]
  | five | seven =>
    refine .threeActive rfl rfl h .P2 rfl ?_
    have h' := Row.lower .P2 (c:=(m:ℝ)/2) (d:=(m:ℝ)/4) (by positivity)
      (by norm_num [Row.k]; linarith)
    norm_num [Mode.bid,Mode.a,Profile.r,Profile.e3,Profile.W,Row.rate] at h' ⊢
    linarith

theorem local_estimate (s : Mode) {x : ℤ} {n p : ℕ}
    (hx : 10000 ≤ x.natAbs) (hn : s.length n) (hf : Full s.k (N x n)) (hp : p.Prime) :
    Test s.a n p (x.natAbs.factorization p) ((B x n).factorization p)
      (s.demand x n p - s.charge p) := by
  obtain ⟨hn',hc⟩ := Mode.admissible hn
  change Test s.a n p _ _ (s.bid n p (x.natAbs.factorization p) ((N x n).factorization p) ((D x).factorization p))
  rw [ord_B hx hn']
  by_cases t : x.natAbs.factorization p = 0
  · rw [t]
    have h2 := hp.two_le
    rcases (show p=2 ∨ p=3 ∨ 3<p by omega) with rfl|rfl|h
    · rw [ord_small hc (.inl rfl) hn',zero_add]
      exact two_bid s n _
    · rw [ord_small hc (.inr rfl) hn',zero_add]
      exact three_bid s n _
    · exact tame_bid s h (or_iff_not_imp_left.mpr (hf p))
  · have h := disjoint_orders hp hn' t
    rw [ord_B hx hn'] at h
    have he := Nat.eq_zero_of_add_eq_zero_right h
    have hd := Nat.eq_zero_of_add_eq_zero_left h
    rw [he,hd]
    exact .atBase (Nat.pos_of_ne_zero t) (base_bid s hn (Nat.pos_of_ne_zero t))
end
end SignedNL
