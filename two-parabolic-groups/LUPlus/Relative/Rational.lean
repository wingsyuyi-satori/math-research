module

public import LUPlus.Relative.Growth
public import LyndonUllman.Grid
public import LyndonUllman.Rational

@[expose] public section

/-!
Arithmetic specialization. This file does not import LyndonUllman.Theorem.
The free group estimate is used before any integrality hypothesis enters.
-/

namespace LU.Relative

theorem coe_inv (g : SL2R) : ((g⁻¹ : SL2R) : Mat) = adj (g : Mat) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rfl

theorem paid_den (s t : ℕ) (ht : 0 < t) {n : ℕ} {x : F} (h : Paid t n x) :
    Den t n (representation ((s:ℝ)/t) x : Mat) := by
  induction h with
  | one =>
    rw [map_one, Matrix.SpecialLinearGroup.coe_one]
    exact den_one t
  | idle =>
    rw [map_one, Matrix.SpecialLinearGroup.coe_one]
    intro i j
    refine ⟨if i = j then (t:ℤ) else 0, ?_⟩
    simp [Matrix.one_apply]
  | letter x =>
    rw [representation_eval, eval_cons, eval_nil, mul_one]
    exact den_letter s t ht x
  | block =>
    change Den t 0 (representation _ ((freeWord [.a])^t) : Mat)
    rw [← fw_pow, representation_eval, eval_pad s t ht]
    exact den_A s t
  | upper i =>
    change Den t 0 (representation _ ((freeWord [.b])^i) : Mat)
    rw [← fw_pow, representation_eval]
    exact den_Bpow _ i t
  | mul _ _ ix iy =>
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact ix.mul iy
  | inv _ ih =>
    rw [map_inv, coe_inv]
    exact ih.adj

private theorem no_collision {q : ℝ}
    (hno : ¬ ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval q w = 1)
    {u v : Word} (hu : Reduced u) (hv : Reduced v) (he : eval q u = eval q v) : u = v := by
  by_contra hne
  obtain ⟨hred, hne'⟩ := common_cut hu hv hne
  refine hno ⟨_, hred, hne', ?_⟩
  rw [eval_append, eval_invWord, ← cut_common q (common_take u v),
    he, adj_times (det_eval _ _)]

theorem positive (s t : ℕ) (hs : 0 < s) (ht : 0 < t) (hb : (s:ℝ)/t < 4) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval ((s:ℝ)/t) w = 1 := by
  by_contra hno
  let q := (s:ℝ)/t
  obtain ⟨D,h⟩ := superexponential_words q t (by unfold q; positivity) hb ht
  let W := 4*(D+t+2)
  obtain ⟨n,hn,U,hnum,hU⟩ := h (8*(W+1))
  obtain ⟨f,hf⟩ := grid_cap t n (2^D) ht (by positivity)
  have hval (w : Word) (hw : w ∈ U) : Den t n (eval q w) ∧ Bound (2^D) (eval q w) := by
    obtain ⟨_,hx,hy⟩ := hU w hw
    refine ⟨?_,hy.mono Nat.lt_two_pow_self.le⟩
    rw [← representation_eval]
    exact paid_den s t ht hx
  have hi : Set.InjOn (fun w => f (eval q w)) (↑U : Set Word) := by
    intro u hu v hv he
    apply no_collision hno (hU u hu).1 (hU v hv).1
    exact hf _ _ (hval u hu).1 (hval v hv).1 (hval u hu).2 (hval v hv).2 he
  have hc : U.card ≤ (2*2^D*t^n+1)^4 := by
    have hfun := Finset.card_le_card_of_injOn _ (s := U) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) hi
    simpa only [Finset.card_univ, Fintype.card_fin] using hfun
  have hcap : (W+1)*n ≤ W*n := by
    apply cap_numeric 0 D _ t n hn
    rw [Nat.mul_one, ← Nat.mul_assoc]
    exact hnum.le.trans hc
  rw [Nat.add_mul, Nat.one_mul] at hcap
  omega

/-- All rational signs, now deduced from the relative growth theorem. -/
theorem rational_relation (q : ℚ) (hq : q ≠ 0) (hb : |q| < 4) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ eval (q:ℝ) w = 1 :=
  rational_transfer positive q hq hb

theorem rational_kernel (q : ℚ) (hq : q ≠ 0) (hb : |q| < 4) :
    ∃ g : FreeGroup Bool, g ≠ 1 ∧ representationQ q g = 1 :=
  kernelQ_of_relation (rational_relation q hq hb)

end LU.Relative
