module

public import LUPlus.Relative.Growth

@[expose] public section

/-!
A commensurated subgroup H is tested on the four signed generators.
For common cost n we cover Hx by words of length n in a finite set of
representatives, followed by H. The cost-zero subgroup lies in H.
-/

namespace LU.Relative

/-- A finite cover of the left cosets in a double coset. -/
def Covers (H : Subgroup F) (U : Finset F) (x : F) : Prop :=
  ∀ h ∈ H, ∃ y ∈ U, ∃ k ∈ H, h*x = y*k

/-- Finite coset covers on generators and their inverses. -/
def Commensurated (H : Subgroup F) : Prop :=
  ∃ U : Finset F, 1 ∈ U ∧ ∀ z : Letter, Covers H U (freeWord [z])

def levels (U : Finset F) : ℕ → Finset F
  | 0 => {1}
  | n+1 => (U ×ˢ levels U n).image (fun p => p.1 * p.2)

variable {U : Finset F} {H : Subgroup F} {m n t : ℕ} {x y : F}

theorem size_levels (U : Finset F) (n : ℕ) : (levels U n).card ≤ U.card^n := by
  induction n with
  | zero => simp [levels]
  | succ n ih =>
    rw [levels, pow_succ']
    apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ ih

theorem mul_levels (hx : x ∈ levels U m) (hy : y ∈ levels U n) :
    x*y ∈ levels U (m+n) := by
  induction m generalizing x with
  | zero =>
    simp [levels] at hx
    simpa [hx]
  | succ m ih =>
    rw [Nat.succ_add, levels]
    rw [levels] at hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    refine Finset.mem_image.mpr ⟨(a,b*y),Finset.mem_product.mpr ⟨ha,ih hb⟩,?_⟩
    exact (mul_assoc a b y).symm

theorem covers_zero (hx : x ∈ H) : Covers H (levels U 0) x := by
  intro h hh
  exact ⟨1, by simp [levels], h*x, H.mul_mem hh hx, (one_mul _).symm⟩

theorem covers_mul (hx : Covers H (levels U m) x) (hy : Covers H (levels U n) y) :
    Covers H (levels U (m+n)) (x*y) := by
  intro h hh
  obtain ⟨u,hu,k,hk,e⟩ := hx h hh
  obtain ⟨v,hv,l,hl,f⟩ := hy k hk
  refine ⟨u*v,mul_levels hu hv,l,hl,?_⟩
  rw [← mul_assoc, e, mul_assoc, f, mul_assoc]

theorem covers_paid
    (ha : (FreeGroup.of false)^t ∈ H) (hb : FreeGroup.of true ∈ H)
    (h1 : 1 ∈ U) (hu : ∀ z : Letter, Covers H U (freeWord [z]))
    (hx : Paid t n x) :
    Covers H (levels U n) x ∧ Covers H (levels U n) x⁻¹ := by
  have hbase (g : F) (hg : g ∈ H) : Covers H (levels U 0) g ∧ Covers H (levels U 0) g⁻¹ :=
    ⟨covers_zero hg, covers_zero (H.inv_mem hg)⟩
  have hstep : levels U 1 = U := by
    ext z
    simp [levels]
  induction hx with
  | one => exact hbase _ H.one_mem
  | idle =>
    rw [hstep, inv_one]
    have hi : Covers H U 1 := fun h hh => ⟨1,h1,h,hh,by simp⟩
    exact ⟨hi,hi⟩
  | letter z =>
    rw [hstep, ← fw_inv]
    exact ⟨hu z, hu z.inv⟩
  | block => exact hbase _ ha
  | upper i => exact hbase _ (H.pow_mem hb i)
  | mul _ _ ix iy =>
    refine ⟨covers_mul ix.1 iy.1,?_⟩
    rw [mul_inv_rev, Nat.add_comm]
    exact covers_mul iy.2 ix.2
  | inv _ ih =>
    rw [inv_inv]
    exact ih.symm

/-- A quantitative form of the finite coset condition. -/
theorem levels_cover
    (ha : (FreeGroup.of false)^t ∈ H) (hb : FreeGroup.of true ∈ H)
    (h1 : 1 ∈ U) (hu : ∀ z : Letter, Covers H U (freeWord [z]))
    (hx : Paid t n x) : ∃ u ∈ levels U n, ∃ k ∈ H, x = u*k := by
  simpa only [one_mul] using (covers_paid ha hb h1 hu hx).1 1 H.one_mem

end LU.Relative
