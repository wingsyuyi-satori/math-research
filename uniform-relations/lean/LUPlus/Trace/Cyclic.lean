module

public import LUPlus.Trace.Degree
public import LUPlus.Continuant.Interval

@[expose] public section

/-!
# Removing cyclic end syllables without losing a polynomial congruence

This step works with nonempty reduced words with arbitrary endpoint letters.
Any cancellation at the cyclic junction only decreases the syllable count.
A single nontrivial shear cannot be congruent to the identity modulo a
nonconstant polynomial with nonzero value at zero.
-/
namespace LU.Trace
open LU.Continuant LU.Simultaneous Polynomial
noncomputable section

variable {ns : List ℤ} {w : Word} {P : ℚ[X]}

/-- A zero at the origin contributes an extra degree to a divisible
polynomial if the divisor has no root at zero. -/
theorem extra_degree {Q : ℚ[X]} (hp : P.eval 0 ≠ 0)
    (hq : Q.eval 0 = 0) (hn : Q ≠ 0) (hd : P ∣ Q) : P.natDegree + 1 ≤ Q.natDegree := by
  obtain ⟨r,rfl⟩ := hd
  rw [eval_mul] at hq
  have hr : r.eval 0 = 0 := (mul_eq_zero.mp hq).resolve_left hp
  have hrn : r ≠ 0 := right_ne_zero_of_mul hn
  have hxr : (X : ℚ[X]) ∣ r := by
    simpa using (dvd_iff_isRoot.mpr (show r.IsRoot 0 from hr))
  rw [natDegree_mul (left_ne_zero_of_mul hn) hrn]
  have hdeg := natDegree_le_of_dvd hxr hrn
  rw [natDegree_X] at hdeg
  exact Nat.add_le_add_left hdeg _

private theorem shear_excluded (b : Bool) {n : ℤ} (hn : n ≠ 0)
    (hp : P.eval 0 ≠ 0) (hd : 0 < P.natDegree) :
    ¬ Multiple P (shear b n - 1) := by
  intro hm
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hc : (C (n : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr hq
  cases b with
  | true =>
    have h : P ∣ C (n : ℚ) := by simpa [shear] using hm 0 1
    have hl := natDegree_le_of_dvd h hc
    rw [natDegree_C] at hl
    omega
  | false =>
    have h : P ∣ C (n : ℚ) * X := by simpa [shear] using hm 1 0
    have hl := extra_degree hp (by simp) (mul_ne_zero hc X_ne_zero) h
    rw [natDegree_C_mul hq, natDegree_X] at hl
    omega

private theorem rotate_end {F : QPMat → Prop}
    (hc : ∀ (b : Bool) (z : ℤ) (M : QPMat), F M → F (shear b z * M * shear b (-z)))
    (b : Bool) (n z : ℤ) (ts : List ℤ)
    (ho : ts.length % 2 = 1) (hm : F (altP b (n :: (ts ++ [z])))) :
    gap (altP b (n :: (ts ++ [z]))) = gap (altP b ((z+n) :: ts)) ∧
    F (altP b ((z+n) :: ts)) := by
  have he : altP b (n :: (ts ++ [z])) = (shear b n * altP (!b) ts) * shear b z := by
    rw [altP, altP_snoc, ite_eq_right (by omega : ts.length % 2 ≠ 0), Bool.not_not,
      mul_assoc]
  rw [he] at hm ⊢
  have hl : shear b z * (shear b n * altP (!b) ts) = altP b ((z+n) :: ts) := by
    rw [altP, shear_add, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [gap, gap, Matrix.trace_mul_comm, hl]
  · have h := hc b z _ hm
    rw [← mul_assoc (shear b z) (shear b n * altP (!b) ts), hl, mul_assoc,
      ← shear_add, add_neg_cancel, shear_zero, mul_one] at h
    exact h

private theorem end_split {ts : List ℤ} (ht : ts ≠ []) :
    ∃ us z, ts = us ++ [z] := by
  induction ts using List.reverseRecOn with
  | nil => contradiction
  | append_singleton us z _ => exact ⟨us,z,rfl⟩

/-- Cyclic reduction under any conjugation invariant excluding pure shears. -/
theorem gap_by_invariant {F : QPMat → Prop}
    (hc : ∀ (b : Bool) (z : ℤ) (M : QPMat), F M → F (shear b z * M * shear b (-z)))
    (hshear : ∀ (b : Bool) (n : ℤ), n ≠ 0 → ¬ F (shear b n))
    (b : Bool) (hz : Nonzero ns) (hne : ns ≠ []) (hm : F (altP b ns)) :
    gap (altP b ns) ≠ 0 ∧ 2 * (gap (altP b ns)).natDegree ≤ ns.length := by
  induction hlen : ns.length using Nat.strong_induction_on generalizing ns b with | _ N ih
  by_cases he : ns.length % 2 = 0
  · have hl := List.length_pos_iff.mpr hne
    obtain ⟨h₁,h₂,_⟩ := gap_even (h:=ns.length / 2) b (by omega) (by omega) hz
    exact ⟨h₁, by omega⟩
  cases ns with
  | nil => contradiction
  | cons n ts =>
    obtain ⟨hn,ht⟩ := (nonzero_cons _ _).mp hz
    by_cases hts : ts = []
    · subst ts
      rw [altP, altP, mul_one] at hm
      exact (hshear b n hn hm).elim
    obtain ⟨ts,z,rfl⟩ := end_split hts
    simp only [List.length_cons, List.length_append, List.length_nil] at he hlen
    have ho : ts.length % 2 = 1 := by omega
    obtain ⟨ht,_⟩ := (nonzero_snoc _ _).mp ht
    obtain ⟨heq,hm'⟩ := rotate_end hc b n z ts ho hm
    rw [heq]
    by_cases hs : z+n = 0
    · rw [hs, altP, shear_zero, one_mul] at hm' ⊢
      obtain ⟨hr,hg⟩ := ih ts.length (by omega) (!b) ht
        (by intro h; simp [h] at ho) hm' rfl
      exact ⟨hr, by omega⟩
    · have hnt := (nonzero_cons (z+n) ts).mpr ⟨hs,ht⟩
      obtain ⟨hr,hg,_⟩ := gap_even (h:=(ts.length+1)/2) b
        (by omega) (by rw [List.length_cons]; omega) hnt
      exact ⟨hr,by omega⟩

theorem multiple_conjugate (b : Bool) (z : ℤ) (M : QPMat) (hm : Multiple P (M - 1)) :
    Multiple P (shear b z * M * shear b (-z) - 1) := by
  have h := (hm.left (shear b z)).right (shear b (-z))
  rw [mul_sub, mul_one, sub_mul, ← shear_add, add_neg_cancel, shear_zero] at h
  exact h

theorem gap_of_congruence (b : Bool) (hz : Nonzero ns) (hne : ns ≠ [])
    (hp : P.eval 0 ≠ 0) (hd : 0 < P.natDegree)
    (hm : Multiple P (altP b ns - 1)) :
    gap (altP b ns) ≠ 0 ∧ 2 * (gap (altP b ns)).natDegree ≤ ns.length :=
  gap_by_invariant (F := fun M => Multiple P (M-1)) multiple_conjugate
    (fun c _ hn => shear_excluded c hn hp hd) b hz hne hm

theorem compressed_form (hw : Reduced w) (hne : w ≠ []) :
    ∃ b : Bool, Nonzero (powers w) ∧ powers w ≠ [] ∧ symbolic w = altP b (powers w) := by
  cases w with
  | nil => contradiction
  | cons z t =>
    obtain ⟨n,ns,hp,_,hz,_⟩ := compress_exact 0 z t hw
    exact ⟨upper z, by rwa [hp], by simp [hp], compress_symbolic hw⟩

/-- Exact degree and leading coefficient for any even syllable count. -/
theorem gap_even_word {h : ℕ} (hw : Reduced w) (hne : w ≠ [])
    (he : syllableCount w = 2*h) :
    let p := gap (symbolic w)
    p ≠ 0 ∧ p.natDegree = h ∧ p.leadingCoeff = ((powers w).prod : ℚ) := by
  obtain ⟨b,hz,hpn,hM⟩ := compressed_form hw hne
  have hl := List.length_pos_iff.mpr hpn
  unfold syllableCount at he
  rw [hM]
  exact gap_even b (by omega) he hz

end
end LU.Trace
