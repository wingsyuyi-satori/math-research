module

public import LUPlus.Relative.Cover

@[expose] public section

/-!
Upgrade arbitrarily large exponential rates along a sequence of costs to
all sufficiently large costs, with the same absolute real box in every case.
-/

namespace LU.Relative

private theorem big_fiber {α β : Type} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (M : ℕ)
    (hf : ∀ x ∈ S, f x ∈ T) (hbig : T.card * M < S.card) :
    ∃ a ∈ S, M < (S.filter (fun x => f x = f a)).card := by
  by_contra hex
  refine hbig.not_ge (fiber_upper S T f M hf ?_)
  intro y _
  by_contra! hlt
  obtain ⟨a,ha⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hlt)
  obtain ⟨ha,e⟩ := Finset.mem_filter.mp ha
  exact hex ⟨a,ha,by rwa [e]⟩


private theorem paid_mono {x : F} {t n N : ℕ} (h : Paid t n x) (hn : n ≤ N) : Paid t N x := by
  induction N, hn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => simpa only [mul_one] using ih.mul Paid.idle

private theorem tail_budget (A D R N m n : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hhi : N ≤ 4*(m*n)) :
    A^(m*n)*((D*m+2)*2^(2*(D*m)+6))*2^(R*N) ≤
      2^(((A+3*D+8+4*R)*n)*m) := by
  have hA : A^(m*n) ≤ 2^(A*(m*n)) := by
    rw [pow_mul 2 A (m*n)]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hB : D*m+2 ≤ 2^(D*m+2) := Nat.lt_two_pow_self.le
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA (Nat.mul_le_mul_right _ hB))).trans
  rw [← pow_add, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hv := Nat.mul_le_mul_left R hhi
  have hd := Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right m hn)
  have hp : 1 ≤ m*n := Nat.mul_pos hm hn
  linarith only [hv, hd, hp]

/-- For every prescribed rate, every sufficiently large cost has a family
of distinct elements in H growing faster than that exponential rate. -/
theorem eventual_growth (q : ℝ) (t : ℕ) (H : Subgroup F)
    (hq : 0 < q) (hb : q < 4) (ht : 0 < t)
    (ha : (FreeGroup.of false)^t ∈ H) (hB : FreeGroup.of true ∈ H)
    (hc : Commensurated H) (R : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ V : Finset F, 2^(R*N) < V.card ∧
      ∀ x ∈ V, x ∈ H ∧ Paid t N x ∧ Bound 32 (representation q x : Mat) := by
  classical
  obtain ⟨U,h1,hU⟩ := hc
  obtain ⟨D,hD⟩ := superexponential_tables q t hq hb ht
  obtain ⟨n,hn,d,C,hC,hnum,hCp⟩ := hD (U.card+3*D+8+4*R)
  refine ⟨2*n, fun N hN => ?_⟩
  let m := N/(2*n)
  have hm : 0 < m := Nat.div_pos hN (by omega)
  have hm₁ : m*(2*n) ≤ N := Nat.div_mul_le_self _ _
  have hm₂ : N < (m+1)*(2*n) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*n)).mp (Nat.lt_succ_self m)
  have hlo : m*n + m*n ≤ N := by linarith only [hm₁]
  have hhi : N ≤ 4*(m*n) := by linarith only [hm₂, Nat.le_mul_of_pos_left n hm]
  let S := (seqs C m).image freeWord
  have hsize : 2^(((U.card+3*D+8+4*R)*n)*m) < S.card := by
    have hi : Set.InjOn freeWord (↑(seqs C m) : Set Word) := by
      intro u hu v hv he
      exact fw_inj (seqs_good hC hm u hu).2.1 (seqs_good hC hm v hv).2.1 he
    unfold S
    rw [Finset.card_image_of_injOn hi, seqs_card hC, pow_mul]
    exact Nat.pow_lt_pow_left hnum hm.ne'
  have hS (x : F) (hx : x ∈ S) : Paid t (m*n) x ∧ Bound (2^(D*m)) (representation q x : Mat) := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    rw [representation_eval, pow_mul]
    exact ⟨paid_seqs (fun z hz => (hCp z hz).1) hw,
      seqs_bound (fun z hz => (hCp z hz).2.mono Nat.lt_two_pow_self.le) hm hw⟩
  obtain ⟨box,hbox⟩ := boxes (D*m)
  let L := (D*m+2)*2^(2*(D*m)+6)
  have hrep (x : F) (hx : x ∈ S) : ∃ u ∈ levels U (m*n), ∃ k ∈ H, x = u*k :=
    levels_cover ha hB h1 hU (hS x hx).1
  let rep (x : F) := if h : x ∈ S then (hrep x h).choose else 1
  have prep (x : F) (hx : x ∈ S) : rep x ∈ levels U (m*n) ∧ ∃ k ∈ H, x = rep x * k := by
    unfold rep
    rw [dite_eq_left hx]
    exact (hrep x hx).choose_spec
  let T := levels U (m*n) ×ˢ (Finset.univ : Finset (Fin L))
  let tag (x : F) : F × Fin L := (rep x, box (representation q x : Mat))
  have htgt (x : F) (hx : x ∈ S) : tag x ∈ T :=
    Finset.mem_product.mpr ⟨(prep x hx).1, Finset.mem_univ _⟩
  have hbig : T.card * 2^(R*N) < S.card := by
    unfold T
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right L (size_levels U (m*n)))).trans (tail_budget U.card D R N m n hn hm hhi)) hsize
  obtain ⟨v,hv,hvbig⟩ := big_fiber S T tag _ htgt hbig
  let V := S.filter (fun x => tag x = tag v)
  refine ⟨V.image (fun x => v⁻¹*x), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]
    exact hvbig
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
    refine ⟨?_, paid_mono ((hS v hv).1.inv.mul (hS y hy).1) hlo,?_⟩
    · obtain ⟨k,hk,hke⟩ := (prep v hv).2
      obtain ⟨l,hl,hle⟩ := (prep y hy).2
      have erep : rep y = rep v := congrArg Prod.fst he
      rw [erep] at hle
      rw [hke, hle, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact H.mul_mem (H.inv_mem hk) hl
    · rw [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      exact hbox _ _ (representation q y).property (representation q v).property
        (hS y hy).2
        (hS v hv).2 (congrArg Prod.snd he)


/-- Uniform box 32, independent of the parameter, power and subgroup. -/
theorem commensurated_growth (q : ℝ) (t : ℕ) (H : Subgroup F)
    (hq : 0 < q) (hb : q < 4) (ht : 0 < t)
    (ha : (FreeGroup.of false)^t ∈ H) (hB : FreeGroup.of true ∈ H)
    (hc : Commensurated H) (R : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ V : Finset F, 2^(R*n) < V.card ∧
      ∀ x ∈ V, x ∈ H ∧ Paid t n x ∧ Bound 32 (representation q x : Mat) := by
  obtain ⟨M,hM⟩ := eventual_growth q t H hq hb ht ha hB hc R
  exact ⟨M+1,by omega,hM _ (by omega : M ≤ M+1)⟩

/-- No such subgroup can have only finitely many elements in the box. -/
theorem infinite_slice (q : ℝ) (t : ℕ) (H : Subgroup F)
    (hq : 0 < q) (hb : q < 4) (ht : 0 < t)
    (ha : (FreeGroup.of false)^t ∈ H) (hB : FreeGroup.of true ∈ H)
    (hc : Commensurated H) :
    {x : F | x ∈ H ∧ Bound 32 (representation q x : Mat)}.Infinite := by
  intro hf
  obtain ⟨n,hn,V,hV,hx⟩ := commensurated_growth q t H hq hb ht ha hB hc hf.toFinset.card
  have hsub : V ⊆ hf.toFinset := by
    intro x h
    exact hf.mem_toFinset.mpr ⟨(hx x h).1, (hx x h).2.2⟩
  have hlt := hV.trans_le (Finset.card_le_card hsub)
  exact hlt.not_ge ((Nat.le_mul_of_pos_right _ hn).trans Nat.lt_two_pow_self.le)

end LU.Relative
