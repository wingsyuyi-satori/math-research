module

public import PaperIINorm
public import PaperIILeafBounds

@[expose] public section

/-! Uniform bounds on exponent tuples in either order. -/
namespace PaperII.Blocks
open LU Columns Residues Finset
open scoped Classical
noncomputable section

variable {q : ℝ} {s t M R : ℕ} {ps : Pairs} {o : Bool}

def Valid (q : ℝ) (R : ℕ) (ps : Pairs) : Prop :=
  ∀ p ∈ ps, p.1 ∈ choices 1 R ∧ p.2 ∈ choices q R

theorem family_iff : ps ∈ family s t M R o ↔
    (ps.length = M ∧ Valid (s/(t:ℝ)) R ps) ∧
      Den t 0 (eval (s/(t:ℝ)) (ordered o ps)) := by
  rw [family,integral,mem_filter,tuples_iff]
  rfl

theorem Valid.size_bounds (hq : 0 < q) (hq' : q ≤ 4) (hv : Valid q R ps) :
    (2:ℝ)^(2*ps.length) ≤ size q ps ∧ size q ps ≤ 2^(ps.length*(2*R+2)) := by
  induction ps with
  | nil => simp [size]
  | cons p ps ih =>
    obtain ⟨j,i⟩ := p
    obtain ⟨⟨hj,hi⟩,ht⟩ := List.forall_mem_cons.mp hv
    obtain ⟨hlo,hhi⟩ := ih ht
    have hj' := factor_lower one_pos hj
    have hi' := factor_lower hq hi
    rw [size,List.length_cons,Nat.mul_succ 2 ps.length,Nat.succ_mul ps.length (2*R+2),
      pow_add _ (2*ps.length) 2,pow_add _ (ps.length*(2*R+2)) (2*R+2),
      mul_comm (factor 1 j * factor q i)]
    constructor
    · have h : (2:ℝ)^2 ≤ factor 1 j * factor q i := by nlinarith
      exact mul_le_mul hlo h (by positivity) (size_pos hq _).le
    have h : factor 1 j * factor q i ≤ (2:ℝ)^(2*R+2) := by
      apply (mul_le_mul (factor_upper_one hj) (factor_upper hq hq' hi)
        (factor_pos hq i).le (by positivity)).trans
      rw [pow_add,mul_comm 2 R,pow_mul]
      exact le_of_eq (by ring)
    exact mul_le_mul hhi h (mul_pos (factor_pos one_pos _) (factor_pos hq _)).le (by positivity)

theorem cutoff_den (ht : 0 < t) (hs : 0 < s) : cutoff (s/(t:ℝ)) ≤ t := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  rw [cutoff,Nat.ceil_le,div_le_iff₀ (by positivity),mul_div_cancel₀ _ ht'.ne']
  exact hs'

theorem Valid.bounds (ht : 0 < t) (hs : 0 < s) (hv : Valid (s/(t:ℝ)) R ps)
    {p : Pair} (hp : p ∈ ps) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1.natAbs + p.2.natAbs ≤ (t+1)*2^R := by
  obtain ⟨hj,hi⟩ := hv p hp
  obtain ⟨h1,h2⟩ := choice_range hj
  obtain ⟨h3,h4⟩ := choice_range hi
  have he := h4.trans_le (Nat.mul_le_mul_right _ (cutoff_den ht hs))
  have hi' := (cutoff_pos (by positivity : 0 < s/(t:ℝ))).trans_le h3
  norm_num [cutoff] at h1 h2
  rw [Nat.succ_mul]
  omega

theorem Valid.length_le (ht : 0 < t) (hs : 0 < s) (hv : Valid (s/(t:ℝ)) R ps) (o : Bool) :
    (ordered o ps).length ≤ ps.length*((t+1)*2^R) := by
  suffices he : (word ps).length ≤ ps.length*((t+1)*2^R) by
    unfold ordered
    split <;> simpa only [List.length_reverse] using he
  induction ps with
  | nil => simp [word]
  | cons p ps ih =>
    obtain ⟨j,i⟩ := p
    have h := (hv.bounds ht hs (List.mem_cons_self)).2.2
    have h' := ih (List.forall_mem_cons.mp hv).2
    rw [word,List.length_append,List.length_append,wordB,wordA,
      List.length_replicate,List.length_replicate,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add h h').trans_eq (Nat.add_comm _ _)

theorem family_size (hs : 0 < s) (ht : 0 < t) (hst : s < 4*t)
    (h : ps ∈ family s t M R o) :
    (2:ℝ)^(2*M) ≤ size (s/(t:ℝ)) ps ∧ size (s/(t:ℝ)) ps ≤ 2^(M*(2*R+2)) := by
  obtain ⟨⟨rfl,hv⟩,_⟩ := family_iff.mp h
  have hq : (s:ℝ)/t ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hst.le)
  exact hv.size_bounds (by positivity) hq

end
end PaperII.Blocks
