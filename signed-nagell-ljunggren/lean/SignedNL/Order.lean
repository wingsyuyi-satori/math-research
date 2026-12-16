import SignedNL.Metrics

/-! A real-valued additive order, normalized on nonzero integers.
The value stored at zero is never used. "Exact" includes nonvanishing
and "At" allows zero, which has infinite valuation. -/
namespace SignedNL
noncomputable section

structure Place (E : Type) [Field E] (p : ℕ) where
  ord : E → ℝ
  prime : p.Prime
  integer : ∀ k : ℤ, k ≠ 0 → ord k = k.natAbs.factorization p
  times : ∀ {x y}, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  triangle : ∀ {x y}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ord x) (ord y) ≤ ord (x+y)

namespace Place
variable {E : Type} [Field E] {p : ℕ} (v : Place E p)
def Exact (x : E) (a : ℝ) : Prop := x ≠ 0 ∧ v.ord x = a
def At (x : E) (a : ℝ) : Prop := x = 0 ∨ a ≤ v.ord x

variable {v} {x y : E} {a b c : ℝ}

theorem Exact.atLeast (hx : v.Exact x a) : v.At x a := .inr hx.2.ge
theorem Exact.lower (hx : v.Exact x a) (h : b ≤ a) : v.At x b := .inr (h.trans hx.2.ge)
theorem Exact.eq (hx : v.Exact x a) (hy : v.Exact x b) : a = b := hx.2.symm.trans hy.2
theorem Exact.ge (hx : v.Exact x a) (hy : v.At x b) : b ≤ a :=
  (hy.resolve_left hx.1).trans hx.2.le
theorem At.lower (hx : v.At x a) (h : b ≤ a) : v.At x b :=
  hx.imp id (h.trans ·)

theorem Exact.mul (hx : v.Exact x a) (hy : v.Exact y b) : v.Exact (x*y) (a+b) :=
  ⟨mul_ne_zero hx.1 hy.1,by rw [v.times hx.1 hy.1,hx.2,hy.2]⟩

theorem Exact.div (hx : v.Exact x a) (hy : v.Exact y b) : v.Exact (x/y) (a-b) := by
  have nz := div_ne_zero hx.1 hy.1
  refine ⟨nz,eq_sub_iff_add_eq.mpr ?_⟩
  rw [← hy.2,← v.times nz hy.1,div_mul_cancel₀ x hy.1,hx.2]

theorem one (v : Place E p) : v.Exact 1 0 := by
  have h := v.times (x:=1) (y:=1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact ⟨one_ne_zero,by linarith⟩

theorem Exact.pow (hx : v.Exact x a) (n : ℕ) : v.Exact (x^n) (n*a) := by
  induction n with
  | zero => simpa using v.one
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hx

theorem of_pow {n : ℕ} (hn : n ≠ 0) (h : v.Exact (x^n) a)
    (eq : (n:ℝ)*b = a) : v.Exact x b := by
  have hnz : x ≠ 0 := by intro e; exact h.1 (by rw [e,zero_pow hn])
  have hv : v.Exact x (v.ord x) := ⟨hnz,rfl⟩
  exact ⟨hnz,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:ℝ) ≠ 0) (((hv.pow n).eq h).trans eq.symm)⟩

theorem Exact.neg (hx : v.Exact x a) : v.Exact (-x) a := by
  apply of_pow (n:=2) (a:=2*a) (by decide) _ (by norm_num)
  simpa using hx.pow 2

theorem At.neg (hx : v.At x a) : v.At (-x) a := by
  by_cases he : x = 0
  · exact .inl (by simp [he])
  exact (Exact.neg (show v.Exact x (v.ord x) from ⟨he,rfl⟩)).lower (hx.resolve_left he)

theorem At.mul (hx : v.At x a) (hy : v.At y b) : v.At (x*y) (a+b) := by
  by_cases e : x = 0
  · exact .inl (by simp [e])
  by_cases f : y = 0
  · exact .inl (by simp [f])
  right
  rw [v.times e f]
  exact add_le_add (hx.resolve_left e) (hy.resolve_left f)

theorem At.add (hx : v.At x a) (hy : v.At y a) : v.At (x+y) a := by
  by_cases e : x = 0
  · simpa [e] using hy
  by_cases f : y = 0
  · simpa [f] using hx
  by_cases g : x+y = 0
  · exact .inl g
  exact .inr ((le_min (hx.resolve_left e) (hy.resolve_left f)).trans (v.triangle e f g))

theorem At.sub (hx : v.At x a) (hy : v.At y a) : v.At (x-y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem At.pow (hx : v.At x a) (n : ℕ) : v.At (x^n) (n*a) := by
  induction n with
  | zero => simpa using v.one.atLeast
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hx

theorem Exact.add_high (hx : v.Exact x a) (hy : v.At y b) (lt : a < b) :
    v.Exact (x+y) a := by
  have he : x+y ≠ 0 := by
    intro h
    have h' : v.At x b := by rw [eq_neg_of_add_eq_zero_left h]; exact hy.neg
    exact (not_le.mpr lt) (hx.ge h')
  have low := (hx.atLeast.add (hy.lower lt.le)).resolve_left he
  refine ⟨he,le_antisymm ?_ low⟩
  by_contra! high
  have h : v.At (x+y) (min b (v.ord (x+y))) := .inr (min_le_right _ _)
  have g := h.sub (hy.lower (min_le_left _ _))
  rw [add_sub_cancel_right] at g
  exact (not_le.mpr (lt_min lt high)) (hx.ge g)

theorem Exact.sub_high (hx : v.Exact x a) (hy : v.At y b) (lt : a < b) :
    v.Exact (x-y) a := by rw [sub_eq_add_neg]; exact hx.add_high hy.neg lt

theorem Exact.rev_sub (hx : v.Exact x a) (hy : v.At y b) (lt : a < b) :
    v.Exact (y-x) a := by simpa only [neg_sub] using (hx.sub_high hy lt).neg

theorem Exact.split (h : v.Exact (x*y) a) :
    v.Exact x (v.ord x) ∧ v.Exact y (v.ord y) ∧ v.ord x + v.ord y = a := by
  obtain ⟨e,f⟩ := mul_ne_zero_iff.mp h.1
  exact ⟨⟨e,rfl⟩,⟨f,rfl⟩,(v.times e f).symm.trans h.2⟩

theorem Exact.peel (h : v.Exact (x*y) a) (hy : v.Exact y b) (he : c + b = a) :
    v.Exact x c := by
  obtain ⟨hx,h',eq⟩ := h.split
  exact ⟨hx.1,by rw [hy.2] at eq; linarith⟩

theorem Exact.unit_of_product (h : v.Exact (x*y) 0) (hx : v.At x 0) (hy : v.At y 0) :
    v.Exact x 0 := by
  obtain ⟨h1,h2,eq⟩ := h.split
  exact ⟨h1.1,by linarith only [h1.ge hx,h2.ge hy,eq]⟩

variable [CharZero E]

theorem int (v : Place E p) {k : ℤ} (hk : k ≠ 0) : v.Exact k (k.natAbs.factorization p) :=
  ⟨Int.cast_ne_zero.mpr hk,v.integer k hk⟩

theorem ints (v : Place E p) (k : ℤ) : v.At k 0 := by
  by_cases h : k = 0
  · exact .inl (by simp [h])
  exact (v.int h).lower (by positivity)

theorem prime_order (v : Place E p) : v.Exact (p:E) 1 := by
  have h := v.int (k:=(p:ℤ)) (by exact_mod_cast v.prime.ne_zero)
  simpa only [Int.natAbs_natCast,Int.cast_natCast,v.prime.factorization_self,Nat.cast_one] using h

theorem other (v : Place E p) {q : ℕ} (hq : q.Prime) (hne : p ≠ q) :
    v.Exact (q:E) 0 := by
  have hd : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq v.prime hq).mp h)
  have h := v.int (k:=(q:ℤ)) (by exact_mod_cast hq.ne_zero)
  simpa only [Int.natAbs_natCast, Int.cast_natCast,
    Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero] using h

theorem two (v : Place E p) : v.Exact 2 (if p=2 then 1 else 0) := by
  by_cases h : p=2
  · subst p; simpa using v.prime_order
  simpa [h] using v.other (q:=2) (by decide) h

theorem three (v : Place E p) : v.Exact 3 (if p=3 then 1 else 0) := by
  by_cases h : p=3
  · subst p; simpa using v.prime_order
  simpa [h] using v.other (q:=3) (by decide) h

end Place
end
end SignedNL
