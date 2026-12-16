module

public import PaperIIHit
public import PaperIIWeights
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite layers and their exact weights
-/
namespace PaperII.Columns
open Finset Paths
open scoped Classical
noncomputable section

variable {h e N P : ℕ} {g : Block}

def hits (P N : ℕ) (g : Block) (r : ℕ) :=
  {x ∈ range (P^N) | Hit P r g (x:ℕ)}

def layer (P N : ℕ) (g : Block) (r : ℕ) :=
  hits P N g r \ hits P N g (r+1)

theorem nested (P N : ℕ) (g : Block) (r : ℕ) :
    hits P N g (r+1) ⊆ hits P N g r := by
  intro x hx
  obtain ⟨hb,hx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hb,hx.mono (Nat.le_succ _)⟩

theorem mem_layer {x r : ℕ} (hx : x ∈ layer P N g r) :
    Hit P r g x ∧ ¬Hit P (r+1) g x := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  obtain ⟨hb,hh⟩ := mem_filter.mp h1
  exact ⟨hh, fun ht => h2 (mem_filter.mpr ⟨hb,ht⟩)⟩

theorem sum_by_layers (P N : ℕ) (g : Block) (F : ℕ → ℝ) (k : ℕ) :
    ∑ x ∈ range (P^N), F x =
      (∑ r ∈ range k, ∑ x ∈ layer P N g r, F x) +
        ∑ x ∈ hits P N g k, F x := by
  induction k with
  | zero => simp [hits,Hit]
  | succ k ih =>
    rw [ih,sum_range_succ,add_assoc,layer,Finset.sum_sdiff (nested P N g k)]

theorem decompose (P N : ℕ) (g : Block) (F : ℕ → ℝ) (e : ℕ) :
    ∑ x ∈ range (P^N), F x =
      (∑ i : Fin (e+1), ∑ x ∈ layer P N g i.val, F x) +
        ∑ x ∈ hits P N g (e+1), F x := by
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ x ∈ layer P N g r, F x) (e+1)]
  exact sum_by_layers P N g F _

theorem hits_weight (hp : P.Prime) (hg : Good P h g) {r : ℕ} (hr : r ≤ N) :
    (#(hits P N g r) : ℝ)*(P:ℝ)^r = if r ≤ h then (P:ℝ)^N else 0 := by
  rw [hits,card_hit hp hg hr]
  split_ifs
  · rw [Nat.cast_pow,← pow_add,Nat.sub_add_cancel hr]
  simp

theorem tail_weight (hp : P.Prime) (hg : Good P h g) (hN : e < N) :
    (#(hits P N g (e+1)) : ℝ)*(P:ℝ)^e =
      if e < h then (P:ℝ)^N*(P:ℝ)⁻¹ else 0 := by
  have hP : (P:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he := hits_weight hp hg hN
  rw [pow_succ,← mul_assoc] at he
  rw [← mul_inv_cancel_right₀ hP ((#(hits P N g (e+1)) : ℝ)*(P:ℝ)^e),he]
  split_ifs <;> first | rfl | omega | ring

theorem layer_weight (hp : P.Prime) (hg : Good P h g) (hN : e < N)
    (i : Fin (e+1)) :
    (#(layer P N g i.val) : ℝ)*(P:ℝ)^i.val =
      (P:ℝ)^N * step (1-(P:ℝ)⁻¹) h i := by
  have hr : i.val < N := by omega
  rw [layer,card_sdiff_of_subset (nested _ _ _ _),
    Nat.cast_sub (card_le_card (nested _ _ _ _)),sub_mul,hits_weight hp hg hr.le,
    tail_weight hp hg hr,step]
  split_ifs <;> first | omega | ring

end
end PaperII.Columns
