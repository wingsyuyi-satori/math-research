module

public import LyndonUllman.Integral
public import LyndonUllman.Boxes
public import LyndonUllman.Select
public import LyndonUllman.Numeric

@[expose] public section

namespace LU

/-- Cancel any common prefix before evaluating a quotient. -/
theorem cut_common (q : ℝ) {p : ℕ} {u v : Word} (h : u.take p = v.take p) :
    adj (eval q v) * eval q u =
    adj (eval q (v.drop p)) * eval q (u.drop p) := by
  have hu : eval q u = eval q (v.take p) * eval q (u.drop p) := by
    rw [← h, ← eval_append, List.take_append_drop]
  have hv : eval q v = eval q (v.take p) * eval q (v.drop p) := by
    rw [← eval_append, List.take_append_drop]
  rw [hu, hv, adj_mul, mul_assoc, ← mul_assoc (adj (eval q (v.take p))),
    adj_times (det_eval _ _), one_mul]

theorem quot_eval (q : ℝ) {p : ℕ} {u v : Word} (h k : Word)
    (hp : commonLen u v = p) :
    eval q (quotWord p u h v k) = adj (eval q (v ++ k)) * eval q (u ++ h) := by
  have ht : u.take p = v.take p := by rw [← hp]; exact common_take u v
  simp only [quotWord, eval_append, eval_invWord, adj_mul]
  rw [mul_assoc (adj (eval q k)) (adj (eval q (v.drop p))),
      ← cut_common q ht]
  simp only [mul_assoc]

/-- The word is reduced using the exact prefix. Only the common *whole* blocks
    are removed in the estimate on its denominator. -/
theorem quot_den {t n d m l p : ℕ} {C D : Finset Word} {u v h k : Word} {q : ℝ}
    (hC : Good C d) (hcost : ∀ z ∈ C, Den t n (eval q z))
    (hint : ∀ z ∈ D, Den t 0 (eval q z))
    (hu : u ∈ seqs C m) (hv : v ∈ seqs C m) (hh : h ∈ seqs D l) (hk : k ∈ seqs D l)
    (hp : commonLen u v = p) (hj : p/d < m) :
    Den t (2*(m-p/d)*n) (eval q (quotWord p u h v k)) := by
  have ht : u.take p = v.take p := by rw [← hp]; exact common_take u v
  have hw : u.take (p/d*d) = v.take (p/d*d) := by
    have h' := congrArg (List.take (p/d*d)) ht
    simpa only [List.take_take, min_eq_left (Nat.div_mul_le_self p d)] using h'
  have hu' := seqs_den hcost (seqs_drop hC hu hj.le)
  have hv' := seqs_den hcost (seqs_drop hC hv hj.le)
  have hh' := seqs_den hint hh
  have hk' := seqs_den hint hk
  rw [quot_eval q h k hp, eval_append, eval_append, adj_mul, mul_assoc (adj (eval q k)),
    ← mul_assoc (adj (eval q v)), cut_common q hw]
  simpa only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, two_mul, Nat.add_mul] using
    hk'.adj.mul ((hv'.adj.mul hu').mul hh')

/-- A table of distinct reduced words of a common positive length. No
    injectivity assumption is made on their matrix values. -/
def Table (s t g c k n : ℕ) : Prop :=
  ∃ (d : ℕ) (C : Finset Word), 0 < d ∧ Good C d ∧ C.card = 2^(8*(c+1)*k) ∧
    ∀ w ∈ C, Den t n (eval ((s:ℝ)/t) w) ∧ Bound (2^g) (eval ((s:ℝ)/t) w)

/-- One amplification step. The numerator gains the positive extra term M,
    while the denominator exponent is multiplied by just twice the number
    of surviving blocks on one side. -/
theorem table_step {s t g c e k n : ℕ} {D : Finset Word}
    (ht : 0 < t) (hg : 2*(s+1)*32 ≤ 2^g) (hc : 0 < c)
    (hD : Good D e) (hB : D.card = 2^(c+1))
    (hDp : ∀ z ∈ D, Den t 0 (eval ((s:ℝ)/t) z) ∧ Bound (2^c) (eval ((s:ℝ)/t) z))
    (hk : 8*(g+1) ≤ k) (htab : Table s t g c k n) :
    ∃ M j, 0 < M ∧ j < 8*(c+1)*M ∧
      Table s t g c ((2*(8*(c+1)*M-j)+M)*k) (2*(8*(c+1)*M-j)*n) := by
  obtain ⟨d, C, hd, hC, hN, hCp⟩ := htab
  obtain ⟨M, hM, hineq⟩ := numeric_growth g c k d hk hc hd
  let q := (s:ℝ)/t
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
      Den t (2*(m-p/d)*n) (eval q y) ∧ Bound (2^g) (eval q y) := by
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
    · have hden := quot_den hC (fun x hx => (hCp x hx).1) (fun x hx => (hDp x hx).1)
          hu hv hh hz hcom hj
      have hb := hbox _ _ (det_eval q (u ++ h)) (det_eval q (v ++ z))
        (hfull u hu h hh) (hfull v hv z hz) hsame
      change Den t _ (eval q (List.replicate t Letter.a ++ quotWord p u h v z)) ∧
        Bound _ (eval q (List.replicate t Letter.a ++ quotWord p u h v z))
      rw [eval_append, show eval q (List.replicate t Letter.a) = A s from eval_pad s t ht]
      refine ⟨by simpa only [Nat.zero_add] using (den_A s t).mul hden, ?_⟩
      rw [quot_eval q h z hcom]
      exact ((bound_A s).mul hb).mono hg
  refine ⟨M, p/d, hM, hj, d', U.image pad, Nat.add_pos_left ht _, ?_, ?_, ?_⟩
  · exact fun y hy => ⟨(hinfo y hy).1, (hinfo y hy).2.1⟩
  · rw [Finset.card_image_of_injective _ hpad]
    exact hsize
  · exact fun y hy => (hinfo y hy).2.2

end LU
