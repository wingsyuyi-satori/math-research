import SignedNL.Jets

/-! The first-order input in terms of a valued coefficient field.
For the product, changing a compatible system of roots changes the
logarithmic coefficient by an integral element. For differences of
integral arguments we use the polynomial rule modulo the valuation ring.
Neither product precision nor precision for extracting powers is an
additional hypothesis below. -/
namespace SignedNL
noncomputable section
variable {E F : Type} [Field E] [Field F] {p : ℕ} {v : Place E p}

theorem Place.At.div {x y : E} {a b : ℝ} (hx : v.At x a) (hy : v.Exact y b) :
    v.At (x/y) (a-b) := by
  by_cases h : x=0
  · exact .inl (by rw [h,zero_div])
  have hh : v.Exact x (v.ord x) := ⟨h,rfl⟩
  exact (hh.div hy).lower (by linarith [hh.ge hx])

theorem Place.At.cancel {x y : E} {a b c : ℝ} (h : v.At (x*y) c)
    (hx : v.Exact x a) (hc : a+b ≤ c) : v.At y b := by
  have hh := h.div hx
  rw [mul_div_cancel_left₀ _ hx.1] at hh
  exact hh.lower (by linarith)

structure FirstOrder (v : Place E p) (F : Type) [Field F] where
  w : Place F p
  map : E →+* F
  preserves : ∀ x : E, x ≠ 0 → w.ord (map x) = v.ord x
  coeff : E → F
  subtract : ∀ {x y : E}, v.At x 0 → v.At y 0 →
    w.At (coeff (x-y) - (coeff x - coeff y)) 0
  times : ∀ x y : E, ∃ i : F, w.At i 0 ∧
    coeff (x*y) = map x * coeff y + map y * coeff x + map (x*y) * i

namespace FirstOrder
variable (C : FirstOrder v F)
variable {x y : E} {a b r : ℝ}

def D (x : E) (r : ℝ) := C.w.At (C.coeff x) r

theorem exact_map (h : v.Exact x a) : C.w.Exact (C.map x) a :=
  ⟨(map_ne_zero C.map).mpr h.1,(C.preserves x h.1).trans h.2⟩

theorem at_map (h : v.At x a) : C.w.At (C.map x) a := by
  by_cases e : x=0
  · left; rw [e,map_zero]
  exact (C.exact_map (show v.Exact x (v.ord x) from ⟨e,rfl⟩)).lower (h.resolve_left e)

theorem sub (hx : v.At x 0) (hy : v.At y 0)
    (dx : C.D x r) (dy : C.D y r) (hr : r ≤ 0) : C.D (x-y) r := by
  have hh := ((C.subtract hx hy).lower hr).add (Place.At.sub dx dy)
  rwa [sub_add_cancel] at hh

theorem mul (hx : v.At x a) (hy : v.At y b)
    (dx : C.D x (r-b)) (dy : C.D y (r-a)) (hr : r ≤ a+b) : C.D (x*y) r := by
  obtain ⟨i,hi,e⟩ := C.times x y
  unfold D at *
  rw [e]
  exact ((((C.at_map hx).mul dy).lower (by linarith : r ≤ a+(r-a))).add
    (((C.at_map hy).mul dx).lower (by linarith))).add
    (((C.at_map (hx.mul hy)).mul hi).lower (by linarith))

theorem div (hx : v.At x a) (hy : v.Exact y b)
    (dx : C.D x (r+b)) (dy : C.D y (r+2*b-a)) (hr : r ≤ a-b) : C.D (x/y) r := by
  have hz := hx.div hy
  obtain ⟨i,hi,e⟩ := C.times y (x/y)
  rw [mul_div_cancel₀ _ hy.1] at e
  have e' : C.map y * C.coeff (x/y) =
      C.coeff x - (C.map (x/y)*C.coeff y+C.map x*i) := by linear_combination -e
  apply Place.At.cancel (c:=r+b) _ (C.exact_map hy) (by linarith)
  rw [e']
  unfold D at *
  exact dx.sub ((((C.at_map hz).mul dy).lower (by linarith : r+b ≤ a-b+(r+2*b-a))).add
    (((C.at_map hx).mul hi).lower (by linarith)))

theorem zero : C.D 0 0 := by
  obtain ⟨i,_,e⟩ := C.times 0 0
  left
  simpa using e

theorem one : C.D 1 0 := by
  obtain ⟨i,hi,e⟩ := C.times 1 1
  simp only [one_mul,map_one] at e
  have he : C.coeff 1 = -i := by linear_combination -e
  unfold D
  rw [he]
  exact hi.neg

theorem power (x : E) {k : ℕ} (hk : 1 ≤ k) :
    ∃ i : F, C.w.At i 0 ∧
      C.coeff (x^k) = (k:F)*(C.map x)^(k-1)*C.coeff x + C.map (x^k)*i := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨0,.inl rfl,by simp⟩
  | succ k hk ih =>
    obtain ⟨i,hi,ei⟩ := ih
    obtain ⟨j,hj,ej⟩ := C.times (x^k) x
    refine ⟨i+j,hi.add hj,?_⟩
    rw [pow_succ,ej,ei,map_mul,map_pow,Nat.cast_succ,Nat.add_sub_cancel]
    have he : C.map x ^ (k-1) * C.map x = C.map x ^ k := by
      rw [← pow_succ,Nat.sub_add_cancel hk]
    linear_combination (k:F)*C.coeff x*he

theorem raise (hx : v.At x a) {k : ℕ} {t : ℝ} (ht : v.Exact (k:E) t) (hk : 1 ≤ k)
    (dx : C.D x (r-((k:ℝ)-1)*a-t)) (hr : r ≤ k*a) : C.D (x^k) r := by
  obtain ⟨i,hi,ei⟩ := C.power x hk
  have h' : C.w.Exact (k:F) t := by simpa using C.exact_map ht
  have h := h'.atLeast.mul ((C.at_map hx).pow (k-1))
  rw [Nat.cast_sub hk,Nat.cast_one] at h
  unfold D at *
  rw [ei]
  exact ((h.mul dx).lower (by linarith : r ≤ _)).add
    (((C.at_map (hx.pow k)).mul hi).lower (by linarith))

theorem extract (hx : v.Exact x a) {k : ℕ} {t : ℝ} (ht : v.Exact (k:E) t) (hk : 1 ≤ k)
    (dx : C.D (x^k) (r+((k:ℝ)-1)*a+t)) (hr : r ≤ a-t) : C.D x r := by
  obtain ⟨i,hi,ei⟩ := C.power x hk
  have h' : C.w.Exact (k:F) t := by simpa using C.exact_map ht
  have h := h'.mul ((C.exact_map hx).pow (k-1))
  rw [Nat.cast_sub hk,Nat.cast_one] at h
  have g := (C.at_map (hx.pow k).atLeast).mul hi
  have e : (k:F)*C.map x^(k-1)*C.coeff x = C.coeff (x^k)-C.map (x^k)*i := by
    rw [ei,add_sub_cancel_right]
  apply Place.At.cancel (c:=r+((k:ℝ)-1)*a+t) _ h (by linarith)
  rw [e]
  exact Place.At.sub dx (g.lower (by linarith))

variable [CharZero E]
theorem int (k : ℤ) : C.D k 0 := by
  have hi : v.At (0:E) 0 := .inl rfl
  have hn : C.D (-1) 0 := by
    simpa using C.sub hi v.one.atLeast C.zero C.one le_rfl
  induction k using Int.induction_on with
  | zero => simpa using C.zero
  | succ i ih =>
    simpa using C.sub (v.ints (i:ℤ)) v.one.neg.atLeast ih hn le_rfl
  | pred i ih =>
    simpa using C.sub (v.ints (-(i:ℤ))) v.one.atLeast ih C.one le_rfl

theorem prime_pow (m : ℕ) : C.D ((p:E)^m) ((m:ℝ)-1) := by
  have dp : C.D (p:E) 0 := by simpa using C.int (p:ℤ)
  induction m with
  | zero =>
    rw [pow_zero]
    exact Place.At.lower C.one (by norm_num)
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    apply C.mul (v.prime_order.pow m).atLeast v.prime_order.atLeast
    · exact Place.At.lower ih (by linarith)
    · exact Place.At.lower dp (by linarith)
    linarith

theorem rational {k : ℤ} {t : ℝ} (h : v.Exact k t) : C.D k (t-1) := by
  have hn : k ≠ 0 := fun e => h.1 (by simp [e])
  have ht := h.eq (v.int hn)
  let m := k.natAbs.factorization p
  have hm : (p:ℤ)^m ∣ k := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]
    exact (v.prime.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hn)).mpr le_rfl
  obtain ⟨b,hb⟩ := hm
  have he : (k:E) = (p:E)^m * (b:E) := by simpa using congrArg (Int.cast : ℤ → E) hb
  change t=(m:ℝ) at ht
  rw [he,ht]
  refine C.mul (v.prime_order.pow m).atLeast (v.ints b) ?_ ?_ ?_
  · exact Place.At.lower (C.prime_pow m) (by linarith)
  · exact Place.At.lower (C.int b) (by linarith)
  linarith

def jets : Jets v where
  D := C.D
  down := fun h t => Place.At.lower h t
  int := C.int
  rational := C.rational
  sub := C.sub
  mul := C.mul
  div := C.div
  raise := fun hx ht hk dx hr => C.raise hx ht hk dx hr
  extract := fun hx ht hk dx hr => C.extract hx ht hk dx hr

end FirstOrder
end
end SignedNL
