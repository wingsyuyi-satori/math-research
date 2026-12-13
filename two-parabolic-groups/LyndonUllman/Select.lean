module

public import LyndonUllman.Count
public import LyndonUllman.Decode

@[expose] public section

namespace LU

/-- Distinct quotient words supplied by pairs of equal box label with
    a prescribed exact length of the common ordinary prefix. -/
def matched (C D : Finset Word) (m l p : ℕ) {R : ℕ} (f : Word × Word → Fin R) :=
  (((seqs C m ×ˢ seqs D l) ×ˢ (seqs C m ×ˢ seqs D l)).filter
    (fun z => f z.1 = f z.2 ∧ z.1.1 ≠ z.2.1 ∧ commonLen z.1.1 z.2.1 = p)).image
      fun z => quotWord p z.1.1 z.1.2 z.2.1 z.2.2

/-- One ordinary prefix length supplies the required number of distinct words.
    Diagonal pairs are charged separately before counting the fibres. -/
theorem select_many {C D : Finset Word} {d e T k c m M l R : ℕ}
    (f : Word × Word → Fin R) (hC : Good C d) (hD : Good D e) (hd : 0<d)
    (hN : C.card=2^(T*k)) (hB : D.card=2^(c+1))
    (hlt : R*(C.card^m*D.card^(2*l)+m*d*C.card^(2*m+M+1)) < (C.card^m*D.card^l)^2) :
    ∃ p : ℕ, p<m*d ∧ 2^(T*((2*(m-p/d)+M)*k)) ≤ (matched C D m l p f).card := by
  let S := seqs C m ×ˢ seqs D l
  let P := (S ×ˢ S).filter (fun z => f z.1 = f z.2)
  let diag := (S ×ˢ S).filter (fun z => z.1.1 = z.2.1)
  let off := (S ×ˢ S).filter (fun z => f z.1 = f z.2 ∧ z.1.1 ≠ z.2.1)
  let pref := fun z : (Word × Word) × (Word × Word) => commonLen z.1.1 z.2.1
  have hS : S.card = C.card^m * D.card^l := by
    simp only [S, Finset.card_product, seqs_card hC, seqs_card hD]
  have hbox : (C.card^m * D.card^l)^2 ≤ R * P.card := by
    rw [← hS]
    exact box_lower S f
  have hp : P.card ≤ diag.card + off.card := by
    apply le_trans (b := (diag ∪ off).card) _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hz, hf⟩ := Finset.mem_filter.mp hz
    by_cases h : z.1.1 = z.2.1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hz,h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hz,hf,h⟩))
  have hdg : diag.card ≤ C.card^m * D.card^(2*l) := by
    have hi := diag_bound (seqs C m) (seqs D l)
    rw [seqs_card hC, seqs_card hD, ← Nat.pow_mul, Nat.mul_comm l 2] at hi
    exact hi
  have hmap : ∀ z ∈ off, pref z ∈ Finset.range (m*d) := by
    intro z hz
    simp only [off, S, Finset.mem_filter, Finset.mem_product] at hz
    have hu := seqs_length hC hz.1.1.1
    have hv := seqs_length hC hz.1.2.1
    exact Finset.mem_range.mpr ((common_lt hz.2.2 (hu.trans hv.symm)).trans_eq hu)
  by_contra hnone
  have hoff : off.card ≤ m*d*C.card^(2*m+M+1) := by
    rw [← Finset.card_range (m*d)]
    apply fiber_upper off (Finset.range (m*d)) pref _ hmap
    intro p hp'
    have hp0 := Finset.mem_range.mp hp'
    have hj : p/d < m := (Nat.div_lt_iff_lt_mul hd).mpr hp0
    have hsmall : (matched C D m l p f).card < 2^(T*((2*(m-p/d)+M)*k)) :=
      Nat.lt_of_not_ge (fun hh => hnone ⟨p,hp0,hh⟩)
    let G := off.filter fun z => pref z = p
    let qword := fun z : (Word × Word) × (Word × Word) =>
      quotWord p z.1.1 z.1.2 z.2.1 z.2.2
    have himg : ∀ z ∈ G, qword z ∈ matched C D m l p f := by
      intro z hz
      obtain ⟨hz,hzp⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz,hf,huv⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hf,huv,hzp⟩,rfl⟩
    have hmult : ∀ y ∈ matched C D m l p f,
        (G.filter fun z => qword z = y).card ≤ C.card^(p/d+1) := by
      intro y _
      apply quot_fiber_card (p:=p) (w:=y) (m:=m) (l:=l) hC hD hd
      intro z hz
      obtain ⟨hz,hzy⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz,hzp⟩ := Finset.mem_filter.mp hz
      simp only [off, S, Finset.mem_filter, Finset.mem_product] at hz
      exact ⟨hz.1.1.1,hz.1.1.2,hz.1.2.1,hz.1.2.2,hz.2.2,hzp,hzy⟩
    calc
      _ ≤ (matched C D m l p f).card * C.card^(p/d+1) :=
        fiber_upper G _ qword _ himg hmult
      _ ≤ 2^(T*((2*(m-p/d)+M)*k)) * C.card^(p/d+1) :=
        Nat.mul_le_mul_right _ hsmall.le
      _ ≤ C.card^(2*m+M+1) := by
        rw [Nat.mul_comm, hN]
        exact product_numeric T k m M (p/d) hj
  have hu := hbox.trans (Nat.mul_le_mul_left R (hp.trans (Nat.add_le_add hdg hoff)))
  rw [hB] at hu hlt
  exact (Nat.not_lt_of_ge hu) hlt

end LU
