module

public import PaperIIPool
public import PaperIIClass
public import PaperIICollisions
public import PaperIISecond

@[expose] public section

/-! Uniform interfaces for both extension families. A shared label
costs at most the number of possible tails, or 11^4 for integral tails. -/
namespace PaperII.Quota
open LU Runs Cost Finset RealBoxes Suffix

structure Tails (s t M a c w b : ℕ) (o : Bool) (D : Finset Word) : Prop where
  ne : D.Nonempty
  decode : Decode D
  mem : ∀ x ∈ D, Short a c x ∧ starts o x ∧ cost s t M x ≤ b ∧
    Blocks.Small ((2:ℝ)^w/16) (eval (s/(t:ℝ)) x)

variable {s t M d f n l a c w b z : ℕ} {o : Bool} {U D : Finset Word} {q : ℝ}

def Z (w : ℕ) := w*2^(2*w+3)
abbrev Ext := Word × Word
abbrev Pair := Ext × Ext
def write (p : Ext) : Word := p.1 ++ p.2

def Labelled (U D : Finset Word) (q : ℝ) (lab : Ext → Fin z) : Prop :=
  ∀ x ∈ U ×ˢ D, ∀ y ∈ U ×ˢ D, lab x = lab y →
    Bound 10 (adj (eval q (write y))*eval q (write x))

theorem labels (hu : Pool s t M d f n U) (hd : Tails s t M a c w b o D)
    (hw : 0 < w) :
    ∃ lab : Ext → Fin (Z w), Labelled U D (s/(t:ℝ)) lab := by
  obtain ⟨F,hF⟩ := boxes w hw
  have hb (x : Ext) (hx : x ∈ U ×ˢ D) : Bound (2^w) (eval (s/(t:ℝ)) (write x)) := by
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    have ht := (hu.mem _ h1).height
    rw [write,eval_append]
    intro i j
    have he := (hd.mem _ h2).2.2.2.height (by positivity : 0 ≤ (↑(10:ℕ):ℝ)) ht i j
    norm_num at he ⊢
    linarith [show 0 < (2:ℝ)^w by positivity]
  exact ⟨fun x => F (eval (s/(t:ℝ)) (write x)),fun x hx y hy =>
    hF _ _ (det_eval _ _) (det_eval _ _) (hb x hx) (hb y hy)⟩

theorem integral_choices (ht : 0 < t) (hd : ∀ v ∈ D, Den t 0 (eval q v))
    (hi : Set.InjOn (eval q) ↑D) {lab : Ext → Fin z} (h : Labelled U D q lab)
    (x : Word) (hx : x ∈ U) (v : Word) (hv : v ∈ D) :
    #{y ∈ D | lab (x,y) = lab (x,v)} ≤ 2^14 := by
  let T := D.filter (fun y => lab (x,y) = lab (x,v))
  let F := fun y : Word => adj (eval q v) * eval q y
  have hb (y : Word) (hy : y ∈ T) : Bound 10 (F y) := by
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hh := h (x,y) (mem_product.mpr ⟨hx,hy⟩) (x,v) (mem_product.mpr ⟨hx,hv⟩) he
    simp only [write,eval_append,adj_mul] at hh
    rw [mul_assoc,← mul_assoc (adj (eval q x)),adj_times (det_eval q x),one_mul] at hh
    exact hh
  have hg (y : Word) (hy : y ∈ T) : Den t 0 (F y) :=
    (hd v hv).adj.mul (hd y (mem_filter.mp hy).1)
  have hdet (y : Word) : (F y).det = 1 := by
    have h1 (A : Mat) : (adj A).det = A.det := by simp [adj,Matrix.det_fin_two,mul_comm]
    unfold F
    rw [Matrix.det_mul,h1,det_eval,det_eval,mul_one]
  have hinj : Set.InjOn (fun y => Grid.scaled (t^0) (F y)) ↑T := by
    intro y hy y' hy' he
    have hc := Grid.scaled_inj ht (hg y hy) (hg y' hy') he
    have hh := congrArg (fun X => eval q v * X) hc
    apply hi (mem_filter.mp hy).1 (mem_filter.mp hy').1
    simpa only [F,← mul_assoc,times_adj (det_eval q v),one_mul] using hh
  have hraw := Grid.raw_grid (fun y hy => Grid.scaled_regular (hg y hy) (hb y hy) (hdet y)) hinj
  exact hraw.trans (by norm_num)

end PaperII.Quota
