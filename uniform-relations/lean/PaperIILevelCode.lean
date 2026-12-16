module

public import PaperIILevelSum

@[expose] public section
/-! Removing the level labels preserves all choices. -/
namespace PaperII.Levels
open LU Blocks Residues Finset
noncomputable section

def pair (p : Pick) : Pair := (p.1.2,p.2.2)
def strip (v : Picking) : Pairs := v.map pair

variable {m R L k t : ℕ} {x : Choice} {p p' : Pick} {v w : Picking} {q : ℝ}

theorem one_level (hm : 0 < m) (hx : x ∈ options m R) (hR : R ≤ L) :
    x.2 ≠ 0 ∧ x.2.natAbs+1 ≤ m*2^(x.1+1) ∧ x.2.natAbs ≤ m*2^L := by
  obtain ⟨hk,h1,h2⟩ := option_info hm hx
  have h : 0 < x.2.natAbs := lt_of_lt_of_le (by positivity) h1
  refine ⟨by omega,h2,?_⟩
  exact h2.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem pair_bounds (hm : 0 < m) (ht : m ≤ t) (hR : R ≤ L) (h : p ∈ menu m R) :
    (pair p).1 ≠ 0 ∧ (pair p).2 ≠ 0 ∧
    (pair p).1.natAbs+(pair p).2.natAbs ≤ (t+1)*2^L := by
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨ha,_,hl⟩ := one_level Nat.one_pos hx hR
  obtain ⟨hb,_,hk⟩ := one_level hm hy hR
  have := hk.trans (Nat.mul_le_mul_right _ ht)
  rw [one_mul] at hl
  rw [pair,Nat.succ_mul]
  exact ⟨ha,hb,by dsimp; omega⟩

theorem pair_inj (hm : 0 < m) (h : p ∈ menu m R) (h' : p' ∈ menu m R)
    (he : pair p = pair p') : p = p' := by
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨hx',hy'⟩ := mem_product.mp h'
  exact Prod.ext (unique Nat.one_pos hx hx' (congrArg (fun z : Pair => z.1) he))
    (unique hm hy hy' (congrArg (fun z : Pair => z.2) he))

theorem strip_inj (hm : 0 < m) (hv : ∀ p ∈ v, p ∈ menu m R)
    (hw : ∀ p ∈ w, p ∈ menu m R) (he : strip v = strip w) : v = w := by
  induction v generalizing w with
  | nil => simpa [strip] using he
  | cons p v ih =>
    cases w with
    | nil => simp [strip] at he
    | cons q w =>
      obtain ⟨hp,hv⟩ := List.forall_mem_cons.mp hv
      obtain ⟨hq,hw⟩ := List.forall_mem_cons.mp hw
      obtain ⟨h1,h2⟩ := List.cons.inj he
      exact congrArg₂ List.cons (pair_inj hm hp hq h1) (ih hv hw h2)

theorem upper_level (hx : x ∈ options 1 R) : factor 1 x.2 ≤ 2^(x.1+1) := by
  have hh := (one_level Nat.one_pos hx le_rfl).2.1
  rw [one_mul] at hh
  rw [factor,one_mul,add_comm]
  exact_mod_cast hh

theorem lower_level (hm : 0 < m) (hx : x ∈ options m R) (hq : 0 < q) (hq' : q ≤ 4)
    (hc : m = 1 ∨ q*m ≤ 1) : factor q x.2 ≤ 4*2^(x.1+1) := by
  have hh := (one_level hm hx le_rfl).2.1
  have h : (x.2.natAbs:ℝ)+1 ≤ (m:ℝ)*2^(x.1+1) := by exact_mod_cast hh
  have h2 : (1:ℝ) ≤ 2^(x.1+1) := one_le_pow₀ (by norm_num)
  rw [factor]
  rcases hc with rfl|hc
  · rw [Nat.cast_one,one_mul] at h
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hq.le,
    mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ 2^(x.1+1) by positivity)]

theorem pair_size (hm : 0 < m) (hp : p ∈ menu m R)
    (hq : 0 < q) (hq' : q ≤ 4) (hc : m = 1 ∨ q*m ≤ 1) :
    factor 1 (pair p).1 * factor q (pair p).2 ≤ 2^(level p+2) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  apply (mul_le_mul (upper_level hx) (lower_level hm hy hq hq' hc)
    (factor_pos hq _).le (by positivity)).trans
  rw [level,pow_add _ _ 2,pow_add _ (p.1.1+1) (p.2.1+1)]
  exact le_of_eq (by ring)

theorem size_bound (hm : 0 < m) (hv : ∀ p ∈ v, p ∈ menu m R)
    (hq : 0 < q) (hq' : q ≤ 4) (hc : m = 1 ∨ q*m ≤ 1) :
    size q (strip v) ≤ 2^(total v+2*v.length) := by
  induction v with
  | nil => simp [strip,size,total]
  | cons p v ih =>
    obtain ⟨hp,hv⟩ := List.forall_mem_cons.mp hv
    apply (mul_le_mul (pair_size hm hp hq hq' hc) (ih hv) (size_pos hq _).le
      (by positivity)).trans
    rw [← pow_add,total_cons,List.length_cons]
    exact le_of_eq (congrArg ((2:ℝ)^·) (by omega))

theorem strip_bounds (hm : 0 < m) (ht : m ≤ t) (hR : R ≤ L)
    (hv : ∀ p ∈ v, p ∈ menu m R) :
    Blocks.Nonzero (strip v) ∧ (word (strip v)).length ≤ v.length*((t+1)*2^L) := by
  induction v with
  | nil => simp [strip,Blocks.Nonzero,word]
  | cons p v ih =>
    obtain ⟨hp,hv⟩ := List.forall_mem_cons.mp hv
    obtain ⟨h1,h2,h3⟩ := pair_bounds hm ht hR hp
    obtain ⟨hn,hl⟩ := ih hv
    constructor
    · exact List.forall_mem_cons.mpr ⟨⟨h1,h2⟩,hn⟩
    change (word (((pair p).1,(pair p).2) :: strip v)).length ≤ _
    rw [word,List.length_append,List.length_append,wordB,wordA,
      List.length_replicate,List.length_replicate,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add h3 hl).trans_eq (Nat.add_comm _ _)

end
end PaperII.Levels
