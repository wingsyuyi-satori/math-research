module

public import PaperIIExplicit

@[expose] public section

namespace PaperII.Quota
open LU Runs Cost Finset
noncomputable section

def signedLetters : Finset Letter := {.a,.b,.ai,.bi}
def shortWords : ℕ → Finset Word
  | 0 => {[]}
  | d+1 => insert ([] : Word) (Finset.image (fun z : Letter × Word => z.1::z.2)
      (Finset.product signedLetters (shortWords d)))

theorem shortWords_mem (d : ℕ) (w : Word) : w ∈ shortWords d ↔ w.length ≤ d := by
  induction d generalizing w with
  | zero => simp [shortWords]
  | succ d ih =>
    cases w with
    | nil => simp [shortWords]
    | cons x u =>
      have hx : x ∈ signedLetters := by cases x <;> simp [signedLetters]
      simp [shortWords,ih,hx]

namespace Data
open scoped Classical

variable (p : Data)

def family (i n : ℕ) : Finset Word :=
  (shortWords (p.d i)).filter fun x => Member p.s p.t p.M (p.d i) (p.f i) n x
def k (i n : ℕ) := L (#(p.family i n))

theorem family_iff (i n : ℕ) (w : Word) :
    w ∈ p.family i n ↔ Member p.s p.t p.M (p.d i) (p.f i) n w := by
  rw [family,mem_filter,shortWords_mem]
  exact ⟨And.right,fun h => ⟨h.len,h⟩⟩

variable {p : Data} {i n : ℕ}

theorem Basic.pool (_h : p.Basic) (i n : ℕ) :
    Pool p.s p.t p.M (p.d i) (p.f i) n (p.family i n) := by
  refine ⟨⟨[],(p.family_iff i n _).mpr ?_⟩,fun w => (p.family_iff i n w).mp⟩
  have hh := (Raw.nil p.s p.t p.M).paid.bound
  refine ⟨⟨by simp [Reduced],by simp,by simp [σ,LU.Continuant.powers]⟩,hh.trans (by omega),?_⟩
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [eval,Matrix.one_apply]

theorem full_grid (h : p.Basic) (hf : ¬ p.found p.N) (hi : i ≤ p.N) (n : ℕ) :
    p.k i n ≤ 4*p.u*((n:ℝ)+4) ∧
      p.k i n ≤ (2*p.u+1)*(n:ℝ)+11+L (1+p.u) := by
  have ht := h.first.tpos
  have hu := h.first.bits
  have hM := h.first.mpos
  have hn := h.no hf hi
  have hA := h.pool i n
  have hp := card_pos.mpr hA.ne
  refine ⟨(hA.bounds ht hu h.bits hM hn).2.1,?_⟩
  have he := (Grid.grid (s:=p.s) (n:=n) (A:=p.family i n) ht hu h.bits hM
    (fun w hw => (hA.mem w hw).height) (fun w hw => (hA.mem w hw).paid)
    (fun _ hx _ hy => Short.unique hn (hA.mem _ hx).toShort (hA.mem _ hy).toShort)).2
  have hs := log_le (by positivity) he
  rw [L,Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
    Real.logb_self_eq_one (by norm_num),mul_one] at hs
  push_cast at hs
  exact hs

theorem enlarge {x y : ℝ} (h : p.state i x y) :
    ∃ n : ℕ, n+2*p.η ≤ p.budget i ∧ x = n ∧ y ≤ p.k i n := by
  obtain ⟨n,hb,A,ha,rfl,rfl⟩ := h
  refine ⟨n,hb,rfl,log_nat (card_pos.mpr ha.ne) (card_le_card ?_)⟩
  exact fun w hw => (p.family_iff i n _).mpr (ha.mem w hw)

theorem full_branch (h : p.Basic) (hf : ¬ p.found p.N) (hi : i < p.N)
    (hn : n+2*p.η ≤ p.budget i) :
    ∃ n₁ n₂ : ℕ, n₁+2*p.η ≤ p.budget (i+1) ∧ n₂+2*p.η ≤ p.budget (i+1) ∧
      let n' := ((n₁:ℝ)+n₂)/2
      let k' := (p.k (i+1) n₁ + p.k (i+1) n₂)/2
      (i < p.I → p.factor*p.k i n-p.loss i ≤ k' ∧ n' ≤ n+p.η+p.k i n/p.E) ∧
      (p.I ≤ i → p.α*p.k i n-p.loss i ≤ k' ∧ n' ≤ n+(p.η:ℝ)) := by
  have hs : p.state i n (p.k i n) := ⟨n,hn,_,h.pool _ _,rfl,rfl⟩
  rcases lt_or_ge i p.I with he|he
  · obtain ⟨x,y,z,u,hx,hz,ha,hb⟩ := h.branch₁ hf i he _ _ hs
    obtain ⟨n₁,hn₁,rfl,h₁⟩ := enlarge hx
    obtain ⟨n₂,hn₂,rfl,h₂⟩ := enlarge hz
    refine ⟨n₁,n₂,hn₁,hn₂,fun _ => ⟨?_,?_⟩,fun h => (he.not_ge h).elim⟩
    · linarith only [hb,h₁,h₂]
    simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using ha
  obtain ⟨x,y,z,u,hx,hz,ha,hb⟩ := h.branch₂ hf i he hi _ _ hs
  obtain ⟨n₁,hn₁,rfl,h₁⟩ := enlarge hx
  obtain ⟨n₂,hn₂,rfl,h₂⟩ := enlarge hz
  refine ⟨n₁,n₂,hn₁,hn₂,fun h => (he.not_gt h).elim,fun _ => ⟨?_,?_⟩⟩
  · linarith only [hb,h₁,h₂]
  simpa using ha

end Data
end
end PaperII.Quota
