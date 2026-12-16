module

public import PaperIIBlockBounds
public import PaperIIRuns

@[expose] public section
/-! A recoverable block has exactly twice as many syllables as pairs. -/
namespace PaperII.Blocks
open LU Columns Residues Runs Finset

def exps : Pairs → List ℤ
  | [] => []
  | (j,i)::l => j::i::exps l

def labels (o : Bool) (ps : Pairs) := if o then exps ps else (exps ps).reverse

def Nonzero (ps : Pairs) := ∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0

variable {s t M R : ℕ} {ps qs : Pairs} {i : ℤ} {o : Bool}

theorem codeA (hi : i ≠ 0) : Code false false (wordA i) [i] := by
  have hn : 0 < i.natAbs := by omega
  by_cases h : 0 ≤ i
  · have he : (i.natAbs:ℤ) = i := by omega
    simpa [wordA,h,LU.Continuant.upper,LU.Continuant.sign,he] using single .a i.natAbs hn
  have he := abs_of_neg (not_le.mp h)
  simpa [wordA,h,LU.Continuant.upper,LU.Continuant.sign,he] using single .ai i.natAbs hn

theorem codeB (hi : i ≠ 0) : Code true true (wordB i) [i] := by
  have hn : 0 < i.natAbs := by omega
  by_cases h : 0 ≤ i
  · have he : (i.natAbs:ℤ) = i := by omega
    simpa [wordB,h,LU.Continuant.upper,LU.Continuant.sign,he] using single .b i.natAbs hn
  have he := abs_of_neg (not_le.mp h)
  simpa [wordB,h,LU.Continuant.upper,LU.Continuant.sign,he] using single .bi i.natAbs hn

theorem exps_injective : Function.Injective exps := by
  intro ps
  induction ps with
  | nil =>
    rintro (_|⟨⟨j,i⟩,ps⟩) h
    · rfl
    simp [exps] at h
  | cons p ps ih =>
    rcases p with ⟨j,i⟩
    rintro (_|⟨⟨l,k⟩,qs⟩) h
    · simp [exps] at h
    simp only [exps,List.cons.injEq] at h
    exact congrArg₂ List.cons (Prod.ext h.1 h.2.1) (ih h.2.2)

theorem labels_injective (o : Bool) : Function.Injective (labels o) := by
  cases o
  · exact fun _ _ h => exps_injective (List.reverse_injective h)
  exact exps_injective

theorem labels_length (o : Bool) (ps : Pairs) : (labels o ps).length = 2*ps.length := by
  suffices h : (exps ps).length = 2*ps.length by
    unfold labels
    split <;> simpa using h
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨j,i⟩
    simp [exps,ih,Nat.mul_succ]

theorem forward_code (hn : Nonzero ps) (hp : ps ≠ []) :
    Code true false (word ps) (exps ps) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨j,i⟩ := p
    obtain ⟨⟨hj,hi⟩,h⟩ := List.forall_mem_cons.mp hn
    have head := (codeB hj).append (codeA hi) (by decide)
    by_cases he : ps = []
    · simpa [he,word,exps] using head
    exact head.append (ih h he) (by decide)

theorem ordered_code (hn : Nonzero ps) (hp : ps ≠ []) (o : Bool) :
    Code o (!o) (ordered o ps) (labels o ps) := by
  cases o
  · exact (forward_code hn hp).rev
  exact forward_code hn hp

theorem Valid.nonzero (ht : 0 < t) (hs : 0 < s) (hv : Valid (s/(t:ℝ)) R ps) :
    Nonzero ps := fun _ h => ⟨(hv.bounds ht hs h).1,(hv.bounds ht hs h).2.1⟩

theorem family_code (ht : 0 < t) (hs : 0 < s) (hM : 0 < M)
    (hp : ps ∈ family s t M R o) :
    Code o (!o) (ordered o ps) (labels o ps) ∧ (labels o ps).length = 2*M := by
  obtain ⟨⟨hl,hv⟩,_⟩ := family_iff.mp hp
  exact ⟨ordered_code (hv.nonzero ht hs) (by rintro rfl; simp at hl; omega) o,
    by rw [labels_length,hl]⟩

end PaperII.Blocks
