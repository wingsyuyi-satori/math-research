import Arch
noncomputable section
namespace Shuffle.THL
open Real

-- One selected weight per rational prime. A uses weight zero.
def cellB (p : ℕ) (v w : ℝ) : ℝ :=
  if p = 2 then gain s₀ (1+v/2) (v/2-1) w
  else if p = 3 then 1/2 + gain s₀ ((v-3)/2) (max (-1/2) ((v-5)/2)) w
  else gain s₀ (v/2) (v/2-1) w

def cellC (p : ℕ) (v w : ℝ) : ℝ :=
  if p = 2 then gain s₁ (1+v/2) (v/2-1) w
  else if p = 3 then gain s₁ ((v-1)/2) ((v-3)/2) w
  else gain s₁ (v/2) (v/2-1) w

def cellA (p : ℕ) (v : ℝ) : ℝ :=
  if p = 2 then 1/3 - (19/41)*(if v=3 ∨ v=4 then 2/3 else 0)
  else if p = 3 then -(19/41)*(1/2 + max 0 (1-v/3))
  else -(19/41)*max 0 (1-v/3)

def cell (X Y D p : ℕ) (w : ℝ) :=
  if p ∈ X.primeFactors then cellB p (X.factorization p) w
  else if p ∈ Y.primeFactors then cellC p (Y.factorization p) w
  else cellA p (D.factorization p)

-- This is the external corollary of THL 4.3, 5.2 and 5.3.
-- The condition at 3 omits two rows that we never need.
def SingleSlot : Prop :=
  ∀ X Y D : ℕ, 0 < X → 0 < Y → 0 < D →
  X.Coprime Y → X.Coprime D → Y.Coprime D →
  (X=Y+D ∨ Y=X+D) → D ≤ min X Y →
  2 ∈ Relevant X Y D → 3 ∈ Relevant X Y D →
  (2 ∈ D.primeFactors → 2 ≤ (D.factorization 2 : ℝ)) →
  (3 ∈ X.primeFactors → 3 ≤ (X.factorization 3 : ℝ)) →
  (3 ∈ Y.primeFactors → 3 ≤ (Y.factorization 3 : ℝ)) →
  ∀ w : ℕ → ℝ, (∀ p, 0 ≤ w p) → (∀ p ∉ Relevant X Y D, w p = 0) →
  (∀ p ∈ D.primeFactors, w p = 0) →
  let a := (D : ℝ) / (max X Y : ℕ)
  ∃ t z : ℝ, t^3 = a^2 ∧ 0 < z ∧ z^3 = 4-2*a+3*t*z ∧
    (∑ p ∈ Relevant X Y D, cell X Y D p (w p) * log p) <
    log (max X Y : ℕ) / 6 + log z/2 + log 3 / 4 - 0.371

lemma disjoint {X D p : ℕ} (co : X.Coprime D)
    (hp : p ∈ X.primeFactors) (hq : p ∈ D.primeFactors) : False := by
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact prime.ne_one (Nat.eq_one_of_dvd_coprimes co dv (Nat.mem_primeFactors.mp hq).2.1)

theorem specialize_slot (h : SingleSlot) : CubicComparison := by
  intro X Y D hx hy hd hxy hxd hyd e mn two three g bx cy ad
  have chooseW : ∀ p, ∃ w : ℝ, 0 ≤ w ∧
      (p ∉ Relevant X Y D → w = 0) ∧ (p ∈ D.primeFactors → w = 0) ∧
      (p ∈ Relevant X Y D → g p ≤ cell X Y D p w) := by
    intro p
    by_cases hp : p ∈ X.primeFactors
    · have t := bx p hp
      have u : ∃ w, 0 ≤ w ∧ g p ≤ cellB p (X.factorization p) w := by
        unfold AtB Fits at t
        unfold cellB
        split_ifs at t ⊢ <;> (try simp only [zero_add] at t) <;> first | exact t | exact t.2
      obtain ⟨w,hw,k⟩ := u
      refine ⟨w,hw,fun n => False.elim (n ?_),fun d => False.elim (disjoint hxd hp d),?_⟩
      · simp [Relevant,hp]
      · simp [cell,hp,k]
    by_cases hq : p ∈ Y.primeFactors
    · have t := cy p hq
      have u : ∃ w, 0 ≤ w ∧ g p ≤ cellC p (Y.factorization p) w := by
        unfold AtC Fits at t
        unfold cellC
        split_ifs at t ⊢ <;> (try simp only [zero_add] at t) <;> first | exact t | exact t.2
      obtain ⟨w,hw,k⟩ := u
      refine ⟨w,hw,fun n => False.elim (n ?_),fun d => False.elim (disjoint hyd hq d),?_⟩
      · simp [Relevant,hq]
      · simp [cell,hp,hq,k]
    refine ⟨0,le_rfl,fun _ => rfl,fun _ => rfl,?_⟩
    intro hmem
    simp only [Relevant,Finset.mem_union,hp,hq,false_or] at hmem
    have t := ad p hmem
    simp only [cell,hp,hq,ite_false]
    unfold AtA at t
    unfold cellA
    split_ifs at t ⊢ <;> first | exact t | exact t.2
  choose w hw ho hd0 hg using chooseW
  have a2 : 2 ∈ D.primeFactors → 2 ≤ (D.factorization 2 : ℝ) := by
    intro hh
    have t := ad 2 hh
    simp only [AtA,ite_true] at t
    exact t.1
  have x3 : 3 ∈ X.primeFactors → 3 ≤ (X.factorization 3 : ℝ) := by
    intro hh
    have t := bx 3 hh
    norm_num [AtB] at t
    exact_mod_cast t.1
  have y3 : 3 ∈ Y.primeFactors → 3 ≤ (Y.factorization 3 : ℝ) := by
    intro hh
    have t := cy 3 hh
    norm_num [AtC] at t
    exact_mod_cast t.1
  obtain ⟨t,z,ht,hz,eq,f⟩ := h X Y D hx hy hd hxy hxd hyd e mn two three a2 x3 y3 w hw ho hd0
  refine ⟨t,z,ht,hz,eq,lt_of_le_of_lt (Finset.sum_le_sum ?_) f⟩
  intro p hp
  have pr : p.Prime := by
    simp only [Relevant,Finset.mem_union,Nat.mem_primeFactors] at hp
    tauto
  exact mul_le_mul_of_nonneg_right (hg p hp) (log_nonneg (by exact_mod_cast pr.one_le))

theorem from_slots (h : SingleSlot) : DihedralInput := from_cubic (specialize_slot h)
#print axioms Shuffle.THL.from_slots
end Shuffle.THL
