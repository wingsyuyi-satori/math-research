module

public import PaperIIEncode

@[expose] public section
/-! Right-to-left recording of a suffix built out of whole blocks. -/
namespace PaperII.Blocks
open LU Columns Residues Runs Finset
noncomputable section

abbrev Chain := List Pairs

def encode (o : Bool) : Chain → Word
  | [] => []
  | p::l => encode o l ++ ordered o p

def record (o : Bool) : Chain → List ℤ
  | [] => []
  | p::l => (labels o p).reverse ++ record o l

variable {s t M R : ℕ} {p : Pairs} {o : Bool} {l k : Chain} {u v : Word}

theorem chain_code (ht : 0 < t) (hs : 0 < s) (hM : 0 < M)
    (ha : ∀ p ∈ l, p ∈ family s t M R o) (hl : l ≠ []) :
    Code o (!o) (encode o l) (record o l).reverse := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    obtain ⟨hp,ha⟩ := List.forall_mem_cons.mp ha
    have hc := (family_code ht hs hM hp).1
    rw [encode,record,List.reverse_append,List.reverse_reverse]
    by_cases hn : l = []
    · simpa only [hn,encode,record,List.reverse_nil,List.nil_append] using hc
    exact (ih ha hn).append hc (by simp)

theorem chain_length (ht : 0 < t) (hs : 0 < s) (hM : 0 < M)
    (ha : ∀ p ∈ l, p ∈ family s t M R o) :
    (record o l).length = 2*M*l.length ∧
    (encode o l).length ≤ M*l.length*((t+1)*2^R) := by
  induction l with
  | nil => simp [record,encode]
  | cons p l ih =>
    obtain ⟨hp,ha⟩ := List.forall_mem_cons.mp ha
    obtain ⟨h1,h2⟩ := ih ha
    obtain ⟨⟨hl,hv⟩,_⟩ := family_iff.mp hp
    have h3 := hv.length_le ht hs o
    rw [hl] at h3
    rw [record,encode,List.length_append,List.length_append,List.length_reverse,
      (family_code ht hs hM hp).2,List.length_cons,Nat.mul_succ (2*M),Nat.mul_succ M,Nat.add_mul]
    exact ⟨by omega,Nat.add_le_add h2 h3⟩

theorem chain_integral (ha : ∀ p ∈ l, p ∈ family s t M R o) :
    Den t 0 (eval (s/(t:ℝ)) (encode o l)) := by
  induction l with
  | nil => simpa [encode] using den_one t
  | cons p l ih =>
    obtain ⟨hp,ha⟩ := List.forall_mem_cons.mp ha
    rw [encode,eval_append]
    exact (ih ha).mul (family_iff.mp hp).2

theorem chain_norm (hs : 0 < s) (ht : 0 < t) (ha : ∀ p ∈ l, p ∈ family s t M R o) :
    Small (Stop.value (size (s/(t:ℝ))) l) (eval (s/(t:ℝ)) (encode o l)) := by
  induction l with
  | nil => simpa [encode] using Small.one
  | cons p l ih =>
    rw [encode,eval_append,Stop.cons_value,mul_comm]
    exact (ih (List.forall_mem_cons.mp ha).2).mul (ordered_small (by positivity) o p)

theorem read_suffix (ht : 0 < t) (hs : 0 < s) (hM : 0 < M)
    (ha : ∀ p ∈ l, p ∈ family s t M R o)
    (hu : Separate u (encode o l)) :
    (LU.Continuant.powers (u++encode o l)).reverse =
      record o l ++ (LU.Continuant.powers u).reverse := by
  by_cases hn : l = []
  · simp [hn,record,encode]
  rw [hu.powers_append,(chain_code ht hs hM ha hn).content,
    List.reverse_append,List.reverse_reverse]

theorem left_injective {p q : Pairs} {u v : List ℤ} (o : Bool)
    (h : (labels o p).reverse ++ u = (labels o q).reverse ++ v) (hl : p.length = q.length) :
    p = q ∧ u = v := by
  obtain ⟨he,hu⟩ := List.append_inj h (by simp [labels_length,hl])
  exact ⟨labels_injective o (List.reverse_injective he),hu⟩

theorem recover {c : Pairs → ℝ} {n : ℕ} {x : ℝ} {b d : List ℤ}
    (hl : l ∈ Stop.leaves (family s t M R o) c n x)
    (hk : k ∈ Stop.leaves (family s t M R o) c n x)
    (he : record o l ++ b = record o k ++ d) : l = k := by
  induction n generalizing x l k with
  | zero =>
    simp [Stop.leaves] at hl hk
    rw [hl,hk]
  | succ n ih =>
    by_cases hx : x ≤ 1
    · simp [Stop.leaves,hx] at hl hk
      rw [hl,hk]
    cases l with
    | nil => exact (hx (Stop.leaves_nil.mp hl)).elim
    | cons p l =>
      cases k with
      | nil => exact (hx (Stop.leaves_nil.mp hk)).elim
      | cons q k =>
        obtain ⟨_,hp,hl⟩ := Stop.leaves_cons.mp hl
        obtain ⟨_,hq,hk⟩ := Stop.leaves_cons.mp hk
        rw [record,record,List.append_assoc,List.append_assoc] at he
        obtain ⟨rfl,h'⟩ := left_injective o he
          ((family_iff.mp hp).1.1.trans (family_iff.mp hq).1.1.symm)
        exact congrArg _ (ih hl hk h')

theorem suffix_injective (ht : 0 < t) (hs : 0 < s) (hM : 0 < M)
    {c : Pairs → ℝ} {n : ℕ} {x : ℝ}
    (hl : l ∈ Stop.leaves (family s t M R o) c n x)
    (hk : k ∈ Stop.leaves (family s t M R o) c n x)
    (hu : Separate u (encode o l)) (hv : Separate v (encode o k))
    (he : u++encode o l = v++encode o k) : l = k ∧ u = v := by
  have h := congrArg (fun w => (LU.Continuant.powers w).reverse) he
  rw [read_suffix ht hs hM (Stop.letters hl) hu,read_suffix ht hs hM (Stop.letters hk) hv] at h
  have eq := recover hl hk h
  rw [eq] at he
  exact ⟨eq,List.append_cancel_right he⟩

end
end PaperII.Blocks
