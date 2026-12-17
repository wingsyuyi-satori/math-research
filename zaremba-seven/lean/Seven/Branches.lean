import Seven.Certificate

/-!
Both central orders give admissible folds.  They implement the maps p ↦ pq ± 1.
We keep the numerator in the invariant, separate siblings and different parents,
and double once more by taking complements.
-/

namespace Seven

def Good (K q p : ℕ) : Prop := 0 < p ∧ p < q ∧ p.Coprime q ∧ Steps K q p

/-- At least N distinct indices give acceptable numerators. -/
def Family (P : ℕ → Prop) (N : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, i < N → P (f i)) ∧
    ∀ i j, i < N → j < N → f i = f j → i = j

def Many (K q N : ℕ) : Prop := Family (Good K q) N

def Ready (K q p : ℕ) : Prop :=
  ∃ (a d : ℕ) (w : List ℕ), 2 ≤ a ∧ a < K ∧ 2 ≤ d ∧ d < K ∧
    Valid K w ∧ (mat ((a::w)++[d])).a = q ∧ (mat ((a::w)++[d])).c = p

variable {K q p n N : ℕ}

theorem ready_of_cert {a d : ℕ} {w : List ℕ} (h : cert K n p a d w = true) :
    Ready K (7^n) p := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hak⟩,hd⟩,hdk⟩,hw⟩,hq⟩,hp⟩ := h
  exact ⟨a,d,w,ha,hak,hd,hdk,hw,hq,hp⟩

theorem ready_rev {a d : ℕ} {w : List ℕ}
    (ha : 2 ≤ a) (hak : a < K) (hd : 2 ≤ d) (hdk : d < K)
    (hw : Valid K w) (hq : (mat ((a::w)++[d])).a = q) :
    Ready K q (mat ((a::w)++[d])).b := by
  refine ⟨d,a,w.reverse,hd,hdk,ha,hak,fun z hz => hw z (by simpa using hz),?_⟩
  have hr : mat ((d::w.reverse)++[a]) = tr (mat ((a::w)++[d])) := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.append_assoc] using mat_rev ((a::w)++[d])
  rw [hr]
  exact ⟨hq,rfl⟩

private theorem det_unit (w : List ℕ) :
    (mat w).a*(mat w).d = (mat w).b*(mat w).c+1 ∨
    (mat w).b*(mat w).c = (mat w).a*(mat w).d+1 := by
  induction w with
  | nil => decide
  | cons x w ih =>
    simp only [mat,mul,digit,one_mul,zero_mul,add_zero]
    rcases ih with h|h
    · right
      rw [add_mul,add_mul,show x*(mat w).b*(mat w).a=x*(mat w).a*(mat w).b by ring,
        Nat.mul_comm (mat w).c (mat w).b, Nat.mul_comm (mat w).d (mat w).a]
      omega
    · left
      rw [add_mul,add_mul,show x*(mat w).b*(mat w).a=x*(mat w).a*(mat w).b by ring,
        Nat.mul_comm (mat w).c (mat w).b, Nat.mul_comm (mat w).d (mat w).a]
      omega

/-- The two off-diagonal entries in the folded matrix are pq-1 and pq+1. -/
theorem folded_pair (u : List ℕ) (d : ℕ) (hd : 1 ≤ d) :
    let M := mat (u++[d])
    let F := mat (u++[d+1,d-1]++u.reverse)
    (F.c = M.c*M.a-1 ∧ F.b = M.c*M.a+1) ∨
    (F.b = M.c*M.a-1 ∧ F.c = M.c*M.a+1) := by
  let M := mat (u++[d])
  let F := mat (u++[d+1,d-1]++u.reverse)
  have hc : F.c + (mat u).a*(mat u).d = M.c*M.a + (mat u).b*(mat u).c := by
    unfold F M
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [mat_append,mat_append,mat_rev,mat_append]
    simp only [mat,mul,tr,digit,Nat.add_sub_cancel_left]
    ring
  have hb : F.b + (mat u).b*(mat u).c = M.c*M.a + (mat u).a*(mat u).d := by
    unfold F M
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [mat_append,mat_append,mat_rev,mat_append]
    simp only [mat,mul,tr,digit,Nat.add_sub_cancel_left]
    ring
  change (F.c = M.c*M.a-1 ∧ F.b = M.c*M.a+1) ∨
    (F.b = M.c*M.a-1 ∧ F.c = M.c*M.a+1)
  rcases det_unit u with h|h <;> omega

theorem Ready.children (h : Ready K q p) :
    Ready K (q^2) (p*q-1) ∧ Ready K (q^2) (p*q+1) := by
  obtain ⟨a,d,w,ha,hak,hd,hdk,hw,rfl,rfl⟩ := h
  let x := w++[d+1,d-1]++w.reverse
  have hv : Valid K x := by
    intro i hi
    simp only [x,List.mem_append,List.mem_reverse,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (hi | hi | hi) | hi
    · exact hw _ hi
    · omega
    · omega
    · exact hw _ hi
  have hq : (mat ((a::x)++[a])).a = (mat ((a::w)++[d])).a^2 := by
    simpa only [x,List.reverse_cons,List.cons_append,List.append_assoc] using
      folded_den (a::w) d (by omega)
  have h1 : Ready K ((mat ((a::w)++[d])).a^2) (mat ((a::x)++[a])).c :=
    ⟨a,a,x,ha,hak,ha,hak,hv,hq,rfl⟩
  have h2 := ready_rev ha hak ha hak hv hq
  have hij := folded_pair (a::w) d (by omega)
  dsimp only at hij
  have eq : (a::w)++[d+1,d-1]++(a::w).reverse = (a::x)++[a] := by
    simp [x,List.append_assoc]
  rw [eq] at hij
  rcases hij with ⟨h3,h4⟩|⟨h3,h4⟩
  · rw [h3] at h1
    rw [h4] at h2
    exact ⟨h1,h2⟩
  · rw [h4] at h1
    rw [h3] at h2
    exact ⟨h2,h1⟩

theorem Ready.complement (h : Ready K q p) :
    2*p < q ∧ Good K q p ∧ Good K q (q-p) := by
  obtain ⟨a,d,w,ha,hak,hd,hdk,hw,rfl,rfl⟩ := h
  have he := euclid hw hd hdk.le
  dsimp only at he
  let M := mat (w++[d])
  have hl : 2*M.a < a*M.a+M.c :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ha) (Nat.lt_add_of_pos_right he.1)
  have h1 := euclid (w := a::w) (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    · exact hw _ hz) hd hdk.le
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  have h2 := euclid (K:=K) (w := 1::(1+i)::w) (by
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|rfl|hz
    · omega
    · omega
    · exact hw _ hz) hd hdk.le
  simp only [List.cons_append,mat,mul,digit,one_mul,zero_mul,add_zero,Good] at h1 h2 ⊢
  let A := (mat (w++[d])).a
  let C := (mat (w++[d])).c
  have eq : (1+i)*A+C+A = (2+i)*A+C := by ring
  have eq' : (2+i)*A+C-A = (1+i)*A+C := by omega
  rw [eq] at h2
  rw [eq']
  exact ⟨hl,h1,h2⟩

end Seven
