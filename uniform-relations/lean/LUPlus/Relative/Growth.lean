module

public import LUPlus.Relative.Tables

@[expose] public section

/-!
Superexponential relative growth inside a fixed real box.
The amplification is adapted from LyndonUllman.Step. No arithmeticity,
discreteness, or even algebraicity assumption on q is made here.
-/

namespace LU.Relative

/-- A table of distinct reduced words of a common positive length. No
    injectivity assumption is made on their matrix values. -/
def Table (q : ℝ) (t g c k n : ℕ) : Prop :=
  ∃ (d : ℕ) (C : Finset Word), 0 < d ∧ Good C d ∧ C.card = 2^(8*(c+1)*k) ∧
    ∀ w ∈ C, Paid t n (freeWord w) ∧ Bound (2^g) (eval q w)

/-- One amplification step. The numerator gains the positive extra term M,
    while the cost is multiplied by just twice the number
    of surviving blocks on one side. -/
theorem table_step {q : ℝ} {s t g c e k n : ℕ} {D : Finset Word}
    (hpq : Bound (2*(s+1)) (eval q (List.replicate t .a)))
    (ht : 0 < t) (hg : 2*(s+1)*32 ≤ 2^g) (hc : 0 < c)
    (hD : Good D e) (hB : D.card = 2^(c+1))
    (hDp : ∀ z ∈ D, Paid t 0 (freeWord z) ∧ Bound (2^c) (eval q z))
    (hk : 8*(g+1) ≤ k) (htab : Table q t g c k n) :
    ∃ M j, 0 < M ∧ j < 8*(c+1)*M ∧
      Table q t g c ((2*(8*(c+1)*M-j)+M)*k) (2*(8*(c+1)*M-j)*n) := by
  obtain ⟨d, C, hd, hC, hN, hCp⟩ := htab
  obtain ⟨M, hM, hineq⟩ := numeric_growth g c k d hk hc hd
  let m := 8*(c+1)*M
  let l := k*m
  let w := m*g + l*c
  let R := (w+2)*2^(2*w+6)
  have hm : 0 < m := by unfold m; positivity
  have hk' : 0 < k := by omega
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨box, hbox⟩ := boxes w
  let f : Word × Word → Fin R := fun z => box (eval q (z.1 ++ z.2))
  have hlt : R*(C.card^m*D.card^(2*l)+m*d*C.card^(2*m+M+1)) < (C.card^m*D.card^l)^2 := by
    rw [hN, hB]
    exact hineq
  obtain ⟨p, hp, hcard⟩ := select_many (M:=M) (m:=m) (l:=l) f hC hD hd hN hB hlt
  have hj : p/d < m := (Nat.div_lt_iff_lt_mul hd).mpr hp
  obtain ⟨U, hU, hsize⟩ := Finset.exists_subset_card_eq hcard
  let pad : Word → Word := fun y => List.replicate t Letter.a ++ y
  have hpad : Function.Injective pad := by
    intro y z hyz
    exact List.append_cancel_left hyz
  have hfull : ∀ u ∈ seqs C m, ∀ h ∈ seqs D l, Bound (2^w) (eval q (u ++ h)) := by
    intro u hu h hh
    rw [eval_append, show w = g*m + c*l by unfold w; ring, pow_add, pow_mul 2 g m, pow_mul 2 c l]
    exact (seqs_bound (fun z hz => (hCp z hz).2) hm hu).mul
      (seqs_bound (fun z hz => (hDp z hz).2) hl hh)
  let d' := t + (l*e+(m*d-p)+(m*d-p)+l*e)
  have hinfo : ∀ y ∈ U.image pad, y.length = d' ∧ Shaped y ∧
      Paid t (2*(m-p/d)*n) (freeWord y) ∧ Bound (2^g) (eval q y) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨⟨u,h⟩,v,z⟩, hmem, rfl⟩ := Finset.mem_image.mp (hU hx)
    simp only [Finset.mem_filter, Finset.mem_product] at hmem
    obtain ⟨⟨⟨hu,hh⟩,hv,hz⟩, hsame, hne, hcom⟩ := hmem
    obtain ⟨huL, huS⟩ := seqs_good hC hm u hu
    obtain ⟨hvL, hvS⟩ := seqs_good hC hm v hv
    obtain ⟨hhL, hhS⟩ := seqs_good hD hl h hh
    obtain ⟨hzL, hzS⟩ := seqs_good hD hl z hz
    change (List.replicate t Letter.a ++ quotWord p u h v z).length = d' ∧ _
    refine ⟨?_, quot_shaped huS hhS hvS hzS hne (huL.trans hvL.symm) ht hcom, ?_⟩
    · rw [List.length_append, List.length_replicate, quot_length, huL, hvL, hhL, hzL]
    · have hden := quot_paid hC (fun x hx => (hCp x hx).1) (fun x hx => (hDp x hx).1)
          hu hv hh hz hcom hj
      have hb := hbox _ _ (det_eval q (u ++ h)) (det_eval q (v ++ z))
        (hfull u hu h hh) (hfull v hv z hz) hsame
      change Paid t _ (freeWord (List.replicate t Letter.a ++ quotWord p u h v z)) ∧
        Bound _ (eval q (List.replicate t Letter.a ++ quotWord p u h v z))
      rw [fw_mul, eval_append]
      refine ⟨by simpa only [Nat.zero_add] using (paid_pad t).mul hden, ?_⟩
      rw [quot_eval q h z hcom]
      exact (hpq.mul hb).mono hg
  refine ⟨M, p/d, hM, hj, d', U.image pad, Nat.add_pos_left ht _, ?_, ?_, ?_⟩
  · exact fun y hy => ⟨(hinfo y hy).1, (hinfo y hy).2.1⟩
  · rw [Finset.card_image_of_injective _ hpad]
    exact hsize
  · exact fun y hy => (hinfo y hy).2.2


/-- The size of a bounded real slice of the free group cannot be controlled by
an exponential in the number of letters outside the zero-cost subgroup. -/
theorem superexponential_tables (q : ℝ) (t : ℕ) (hq : 0 < q) (hb : q < 4) (ht : 0 < t) :
    ∃ D : ℕ, ∀ R : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ (d : ℕ) (S : Finset Word), Good S d ∧
      2^(R*n) < S.card ∧ ∀ w ∈ S, Paid t n (freeWord w) ∧ Bound D (eval q w) := by
  let s := 4*t
  have hs : |(t:ℝ)*q| ≤ (s:ℝ) := by
    rw [abs_of_pos (by positivity : 0 < (t:ℝ)*q)]
    unfold s
    push_cast
    rw [mul_comm (t:ℝ) q]
    exact mul_le_mul_of_nonneg_right hb.le (by positivity)
  have hpq : Bound (2*(s+1)) (eval q (List.replicate t .a)) := by
    rw [eval_replicate_a]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
    all_goals simp only [abs_mul, Nat.abs_cast] at hs
    all_goals linarith [Nat.cast_nonneg (α:=ℝ) s]
  obtain ⟨c, e, Z, hc, _, hZ, hB, hZp⟩ := zero_table q s t ht hpq
  let g := 2*(s+1)*32
  have hg : 2*(s+1)*32 ≤ 2^g := (Nat.lt_two_pow_self (n := g)).le
  refine ⟨2^g, fun R => ?_⟩
  by_contra hno
  let k₀ := 8*(g+1)
  obtain ⟨n₀, d, C, hn₀, hd, hC, hN, hCp⟩ :=
    seed_table q t (8*(c+1)*k₀) hq hb
  have hp₀ : Table q t g c k₀ n₀ := by
    refine ⟨d, C, hd, hC, hN, fun w hw => ⟨(hCp w hw).1, (hCp w hw).2.mono ?_⟩⟩
    omega
  refine numeric_impossible g c R k₀ n₀ (Table q t g c) le_rfl hn₀ hp₀ ?_
    (fun _ _ hk _ h => table_step hpq ht hg hc hZ hB hZp hk h)
  intro k n _ hn h
  obtain ⟨a,U,_,hU,hcard,hval⟩ := h
  by_contra! hlt
  refine hno ⟨n,hn,a,U,hU,?_,hval⟩
  rw [hcard]
  exact Nat.pow_lt_pow_right (by decide) (hlt.trans_le (Nat.le_mul_of_pos_left _ (by omega)))

theorem superexponential_words (q : ℝ) (t : ℕ) (hq : 0 < q) (hb : q < 4) (ht : 0 < t) :
    ∃ D : ℕ, ∀ R : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ S : Finset Word, 2^(R*n) < S.card ∧
      ∀ w ∈ S, Reduced w ∧ Paid t n (freeWord w) ∧ Bound D (eval q w) := by
  obtain ⟨D,h⟩ := superexponential_tables q t hq hb ht
  refine ⟨D, fun R => ?_⟩
  obtain ⟨n,hn,_,S,hS,hcard,hx⟩ := h R
  exact ⟨n,hn,S,hcard, fun w hw => ⟨(hS w hw).2.1,hx w hw⟩⟩

/-- The free group formulation. This counts distinct elements, even in the
presence of relations in the real image. -/
theorem superexponential (q : ℝ) (t : ℕ) (hq : 0 < q) (hb : q < 4) (ht : 0 < t) :
    ∃ D : ℕ, ∀ R : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ S : Finset F, 2^(R*n) < S.card ∧
      ∀ x ∈ S, Paid t n x ∧ Bound D (representation q x : Mat) := by
  obtain ⟨D,h⟩ := superexponential_words q t hq hb ht
  refine ⟨D, fun R => ?_⟩
  obtain ⟨n,hn,U,hcard,hval⟩ := h R
  have hinj : Set.InjOn freeWord (↑U : Set Word) := by
    intro u hu v hv he
    exact fw_inj (hval u hu).1 (hval v hv).1 he
  refine ⟨n,hn,U.image freeWord,?_,?_⟩
  · rwa [Finset.card_image_of_injOn hinj]
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    rw [representation_eval]
    exact (hval w hw).2

end LU.Relative
