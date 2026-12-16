module

public import PaperIITrace

@[expose] public section

namespace PaperII.Trace
noncomputable section
open LU LU.Continuant LU.Simultaneous LU.Trace Polynomial

theorem rational (q : ℚ) :
    (∃ w : Word, Reduced w ∧ w ≠ [] ∧ LU.eval (q : ℝ) w = 1) ↔ |q| < 4 := by
  constructor
  · rintro ⟨w,hw,hn,h⟩
    by_cases hz : q = 0
    · simp [hz]
    have hgap := LU.Continuant.syllable_gap hz hw hn h
    by_contra! hle
    have hnp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
      (sq_nonneg (LU.Continuant.syllableCount w : ℚ))
    linarith
  intro hb
  by_cases hz : q = 0
  · subst q
    exact ⟨[.a],by simp [Reduced],by simp,by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mat,A]⟩
  exact LU.Relative.rational_relation q hz hb

/-- Combine equal generator types across the ends of a cyclic word,
discarding both end runs when their signed exponents cancel.
A terminal list records both generator types, so it has positive even length. -/
inductive Combined : List ℤ → List ℤ → Prop where
  | stop {s : List ℤ} {k : ℕ} (hk : 0 < k) (hl : s.length = 2*k)
      (h : Nonzero s) : Combined s s
  | join {s : List ℤ} {n z : ℤ} (ho : s.length % 2 = 1)
      (hz : z+n ≠ 0) (hs : Nonzero s) : Combined (n::(s++[z])) ((z+n)::s)
  | drop {s u : List ℤ} {n z : ℤ} (ho : s.length % 2 = 1)
      (hz : z+n = 0) (h : Combined s u) : Combined (n::(s++[z])) u

theorem shift (b : Bool) (n z : ℤ) (ts : List ℤ) (ho : ts.length % 2 = 1) :
    gap (altP b (n :: (ts ++ [z]))) = gap (altP b ((z+n) :: ts)) := by
  have he : altP b (n :: (ts ++ [z])) = (shear b n * altP (!b) ts) * shear b z := by
    rw [altP, altP_snoc, ite_eq_right (by omega : ts.length % 2 ≠ 0), Bool.not_not,
      mul_assoc]
  rw [he,gap,gap,Matrix.trace_mul_comm,altP,shear_add,mul_assoc]

variable {ns cs : List ℤ} {w : Word}

theorem combine (b : Bool) (hz : Nonzero ns) (he : gap (altP b ns) ≠ 0) :
    ∃ cs, Combined ns cs := by
  induction hlen : ns.length using Nat.strong_induction_on generalizing ns b with | _ N ih
  have hp : 0 < ns.length := by
    by_contra! h
    have h' : ns = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h',gap,altP] at he
  by_cases h : ns.length % 2 = 0
  · exact ⟨ns,.stop (k:=ns.length/2) (by omega) (by omega) hz⟩
  cases ns with
  | nil => simp at hp
  | cons n t =>
    cases t using List.reverseRecOn with
    | nil =>
      cases b <;> simp [gap,altP,shear,Matrix.trace_fin_two] at he <;> norm_num at he
    | append_singleton s z =>
      simp only [List.length_cons,List.length_append,List.length_nil] at h hlen
      have ho : s.length % 2 = 1 := by omega
      have hs := ((nonzero_snoc _ _).mp ((nonzero_cons _ _).mp hz).2).1
      by_cases h0 : z+n = 0
      · rw [shift b n z s ho,h0,altP,shear_zero,one_mul] at he
        obtain ⟨cs,hcs⟩ := ih s.length (by omega) (!b) hs he rfl
        exact ⟨cs,.drop ho h0 hcs⟩
      exact ⟨_,.join ho h0 hs⟩

theorem Combined.bound (h : Combined ns cs) (b : Bool) :
    Nonzero cs ∧ 2 ≤ cs.length ∧ cs.length ≤ ns.length ∧
    (gap (altP b ns)).leadingCoeff = (cs.prod:ℚ) := by
  induction h generalizing b with
  | stop hk hl hs => exact ⟨hs,by omega,le_rfl,(gap_even b hk hl hs).2.2⟩
  | @join s n z ho hz hs =>
    have hx := (nonzero_cons _ _).mpr ⟨hz,hs⟩
    refine ⟨hx,by simp; omega,by simp,?_⟩
    rw [shift b n z s ho]
    exact (gap_even (h:=(s.length+1)/2) b (by omega) (by rw [List.length_cons]; omega) hx).2.2
  | @drop s u n z ho hz _ ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih (!b)
    refine ⟨ha,hb,by simp; omega,?_⟩
    rw [shift b n z s ho,hz,altP,shear_zero,one_mul,hd]

theorem full_degree {P : ℚ[X]} (hr : Reduced w) (hn : w ≠ [])
    (hc : Combined (powers w) cs) (hp : P.eval 0 ≠ 0)
    (hm : Multiple P (symbolic w - 1)) : 4*P.natDegree+2 ≤ syllableCount w := by
  by_cases h : 0 < P.natDegree
  · exact degree_bound hr hn hp h hm
  have hx := hc.bound true
  unfold syllableCount
  omega

theorem combined_product {q : ℚ} (hr : Reduced w) (hn : w ≠ [])
    (hv : LU.eval (q:ℝ) w = 1) (hc : Combined (powers w) cs) :
    (q.den:ℤ)^2 ∣ cs.prod := by
  obtain ⟨b,_,_,heq⟩ := compressed_form hr hn
  have he := (hc.bound b).2.2.2
  rw [← heq] at he
  obtain ⟨f,hf⟩ := trace_lift w
  have hl : f.leadingCoeff = cs.prod := by
    rw [← hf,leadingCoeff_map_of_injective (f := Int.castRingHom ℚ)
      (by exact Int.cast_injective)] at he
    exact Int.cast_injective (α := ℚ) he
  rw [← hl]
  apply denominator
  rw [hf]
  exact gap_square (symbolic_initial hv)

theorem rational_product {q : ℚ} (hq : q ≠ 0) (hr : Reduced w) (hn : w ≠ [])
    (hv : LU.eval (q:ℝ) w = 1) :
    ∃ cs, Combined (powers w) cs ∧ (q.den:ℤ)^2 ∣ cs.prod := by
  obtain ⟨b,hz,he,hm⟩ := compressed_form hr hn
  have ha := symbolic_initial hv
  rw [hm] at ha
  have h := gap_of_congruence b hz he (by simp [hq]) (by simp) ha
  obtain ⟨cs,hc⟩ := combine b hz h.1
  exact ⟨cs,hc,combined_product hr hn hv hc⟩

end
end PaperII.Trace
