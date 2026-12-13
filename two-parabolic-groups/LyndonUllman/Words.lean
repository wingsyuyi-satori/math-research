module

public import LyndonUllman.Base
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Elementary, purely formal word identities for the collision argument. -/
namespace LU

@[simp] theorem Letter.inv_inv (x : Letter) : x.inv.inv = x := by cases x <;> rfl

theorem Letter.inv_ne_self (x : Letter) : x.inv ≠ x := by cases x <;> decide

@[simp] theorem invWord_length (u : Word) : (invWord u).length = u.length := by
  simp [invWord]

theorem invWord_append (u v : Word) : invWord (u ++ v) = invWord v ++ invWord u := by
  simp [invWord, List.reverse_append]

@[simp] theorem invWord_invWord (u : Word) : invWord (invWord u) = u := by
  simp [invWord, List.map_reverse, List.map_map, Function.comp_def]

theorem invWord_injective : Function.Injective invWord := by
  intro x y h
  simpa only [invWord_invWord] using congrArg invWord h

variable {u v w : Word}

theorem Reduced.invWord (h : Reduced w) : Reduced (LU.invWord w) := by
  unfold Reduced LU.invWord
  rw [List.isChain_map, List.isChain_reverse]
  apply List.IsChain.imp _ h
  intro x y hab
  rw [Letter.inv_inv]
  exact Ne.symm hab

theorem Reduced.drop (h : Reduced w) (n : ℕ) : Reduced (w.drop n) :=
  List.IsChain.drop h n

theorem Reduced.take (h : Reduced w) (n : ℕ) : Reduced (w.take n) :=
  List.IsChain.take h n

theorem reduced_of_letters (P : Letter → Prop)
    (h : ∀ x ∈ w, P x)
    (hsep : ∀ x y : Letter, P x → P y → y ≠ x.inv) : Reduced w := by
  induction w with
  | nil => simp [Reduced]
  | cons x xs ih =>
    cases xs with
    | nil => simp [Reduced]
    | cons y ys =>
      rw [Reduced, List.isChain_cons_cons]
      exact ⟨hsep x y (h x (by simp)) (h y (by simp)),
        ih (fun z hz => h z (List.mem_cons_of_mem x hz))⟩

theorem reduced_a_bi (h : ∀ x ∈ w, x = .a ∨ x = .bi) : Reduced w := by
  apply reduced_of_letters _ h
  intro x y hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

theorem reduced_a_b (h : ∀ x ∈ w, x = .a ∨ x = .b) : Reduced w := by
  apply reduced_of_letters _ h
  intro x y hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

theorem reduced_replicate (n : ℕ) (z : Letter) : Reduced (List.replicate n z) := by
  apply reduced_of_letters (· = z)
  · intro x hx
    simpa using (List.mem_replicate.mp hx).2
  · intro x y hx hy
    subst x
    subst y
    exact Ne.symm (Letter.inv_ne_self _)

def BStart (x : Word) : Prop := x.head? = some .b ∨ x.head? = some .bi
def AEnd (x : Word) : Prop := x.getLast? = some .a ∨ x.getLast? = some .ai

theorem AStart.append (hu : AStart u) (v : Word) : AStart (u ++ v) := by
  rcases hu with h|h <;> simp [AStart, List.head?_append, h]

theorem BStart.append (hu : BStart u) (v : Word) : BStart (u ++ v) := by
  rcases hu with h|h <;> simp [BStart, List.head?_append, h]

theorem BEnd.append (hv : BEnd v) (u : Word) : BEnd (u ++ v) := by
  rcases hv with h|h <;> simp [BEnd, List.getLast?_append, h]

theorem AEnd.append (hv : AEnd v) (u : Word) : AEnd (u ++ v) := by
  rcases hv with h|h <;> simp [AEnd, List.getLast?_append, h]

theorem BEnd.drop {n : ℕ} (hu : BEnd u) (hn : n < u.length) : BEnd (u.drop n) := by
  simpa only [BEnd, List.getLast?_drop, ite_eq_right (not_le.mpr hn)] using hu

theorem BEnd.inv_start (hu : BEnd u) : BStart (invWord u) := by
  rcases hu with h|h <;>
    simp [BStart, invWord, List.head?_reverse, h, Letter.inv]

theorem AStart.inv_end (hu : AStart u) : AEnd (invWord u) := by
  rcases hu with h|h <;>
    simp [AEnd, invWord, List.getLast?_reverse, h, Letter.inv]

theorem Reduced.append_BA (hu : Reduced u) (hv : Reduced v)
    (he : BEnd u) (hs : AStart v) : Reduced (u ++ v) := by
  apply List.IsChain.append hu hv
  rcases he with h|h <;> rcases hs with k|k <;> simp [h, k, Letter.inv]

theorem Reduced.append_AB (hu : Reduced u) (hv : Reduced v)
    (he : AEnd u) (hs : BStart v) : Reduced (u ++ v) := by
  apply List.IsChain.append hu hv
  rcases he with h|h <;> rcases hs with k|k <;> simp [h, k, Letter.inv]

theorem Shaped.append (hu : Shaped u) (hv : Shaped v) : Shaped (u ++ v) :=
  ⟨hu.1.append_BA hv.1 hu.2.2 hv.2.1, hu.2.1.append _, hv.2.2.append _⟩

theorem shaped_replicates (i j : ℕ) :
    Shaped (List.replicate (i+1) .a ++ List.replicate (j+1) .b) := by
  refine ⟨?_, ?_, ?_⟩
  · apply reduced_a_b
    intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    exact hx.imp And.right And.right
  · apply AStart.append
    rw [List.replicate_succ]
    exact Or.inl rfl
  · apply BEnd.append
    rw [List.replicate_succ']
    exact BEnd.append (v := [.b]) (Or.inl rfl) _

variable {S C : Finset Word} {d m j : ℕ}

theorem mem_seqs_succ {w : Word} : w ∈ seqs S (m+1) ↔
    ∃ x ∈ S, ∃ y ∈ seqs S m, x ++ y = w := by
  constructor
  · intro h
    rw [seqs] at h
    obtain ⟨⟨x,y⟩,hp,he⟩ := Finset.mem_image.mp h
    exact ⟨x,(Finset.mem_product.mp hp).1,y,(Finset.mem_product.mp hp).2,he⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    rw [seqs]
    exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem seqs_card (hS : Good S d) (m : ℕ) : (seqs S m).card = S.card ^ m := by
  induction m with
  | zero => simp [seqs]
  | succ m ih =>
    rw [seqs]
    refine (Finset.card_image_iff.mpr ?_).trans ?_
    · intro a ha b hb he
      have hp := (Finset.mem_product.mp ha).1
      have hq := (Finset.mem_product.mp hb).1
      have hx := List.append_inj he ((hS a.1 hp).1.trans (hS b.1 hq).1.symm)
      exact Prod.ext hx.1 hx.2
    · rw [Finset.card_product, ih, pow_succ']

theorem seqs_length (hS : Good S d) (hw : w ∈ seqs S m) : w.length = m*d := by
  induction m generalizing w with
  | zero =>
    simp [seqs] at hw
    simp [hw]
  | succ m ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_seqs_succ.mp hw
    rw [List.length_append, (hS x hx).1, ih hy, Nat.succ_mul, Nat.add_comm]

theorem seqs_good (hS : Good S d) (hm : 0 < m) : Good (seqs S m) (m*d) := by
  intro w hw
  refine ⟨seqs_length hS hw, ?_⟩
  induction m generalizing w with
  | zero => omega
  | succ m ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_seqs_succ.mp hw
    by_cases h : m = 0
    · subst m
      simp [seqs] at hy
      simpa [hy] using (hS x hx).2
    · exact (hS x hx).2.append (ih (by omega) y hy)

theorem seqs_split (hu : u ∈ seqs S m) (hj : j ≤ m) :
    ∃ x ∈ seqs S j, ∃ y ∈ seqs S (m-j), x ++ y = u := by
  induction j generalizing m u with
  | zero =>
    exact ⟨[],by simp [seqs],u,by simpa using hu,rfl⟩
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨x,hx,z,hz,rfl⟩ := mem_seqs_succ.mp hu
      obtain ⟨t,ht,y,hy,rfl⟩ := ih hz (Nat.le_of_succ_le_succ hj)
      exact ⟨x ++ t, mem_seqs_succ.mpr ⟨x,hx,t,ht,rfl⟩,y, by simpa using hy, by simp⟩

theorem seqs_take (hS : Good S d) (hu : u ∈ seqs S m) (hj : j ≤ m) :
    u.take (j*d) ∈ seqs S j := by
  obtain ⟨x,hx,y,_,rfl⟩ := seqs_split hu hj
  rw [← seqs_length hS hx,List.take_left]
  exact hx

theorem seqs_drop (hS : Good S d) (hu : u ∈ seqs S m) (hj : j ≤ m) :
    u.drop (j*d) ∈ seqs S (m-j) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := seqs_split hu hj
  rw [← seqs_length hS hx,List.drop_left]
  exact hy

/-- Number of letters shared at the start of the two written words. -/
def commonLen : Word → Word → ℕ
  | [], _ => 0
  | _::_, [] => 0
  | x::xs, y::ys => if x = y then commonLen xs ys + 1 else 0

theorem common_take (u v : Word) :
    u.take (commonLen u v) = v.take (commonLen u v) := by
  induction u generalizing v with
  | nil => simp [commonLen]
  | cons x xs ih =>
    cases v with
    | nil => simp [commonLen]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simp [commonLen, ih ys]
      · simp [commonLen, h]

theorem common_lt (hne : u ≠ v) (hlen : u.length = v.length) :
    commonLen u v < u.length := by
  by_contra! h
  have h' := common_take u v
  rw [List.take_of_length_le h, List.take_of_length_le (hlen.symm.le.trans h)] at h'
  exact hne h'


theorem common_head_diff (u v : Word) :
    ∀ i, i ∈ (v.drop (commonLen u v)).head? → i ∈ (u.drop (commonLen u v)).head? → False := by
  induction u generalizing v with
  | nil => simp
  | cons x xs ih =>
    cases v with
    | nil => simp
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simpa [commonLen] using ih ys
      · simp [commonLen, h]

theorem common_cut (hu : Reduced u) (hv : Reduced v) (hne : u ≠ v) :
    Reduced (invWord (v.drop (commonLen u v)) ++ u.drop (commonLen u v)) ∧
    invWord (v.drop (commonLen u v)) ++ u.drop (commonLen u v) ≠ [] := by
  set p := commonLen u v
  refine ⟨?_, ?_⟩
  · apply List.IsChain.append (hv.drop p).invWord (hu.drop p)
    have hh := common_head_diff u v
    change ∀ i, i ∈ (v.drop p).head? → i ∈ (u.drop p).head? → False at hh
    simp [invWord, List.getLast?_reverse]
    simp [Option.mem_def] at hh
    grind [Letter.inv_inv]
  · intro he
    have h1 := congrArg List.length he
    simp only [List.length_append, invWord_length, List.length_drop, List.length_nil] at h1
    have h2 := common_take u v
    change u.take p = v.take p at h2
    rw [List.take_of_length_le (by omega : u.length ≤ p),
        List.take_of_length_le (by omega : v.length ≤ p)] at h2
    exact hne h2

end LU
