import LocalTests
noncomputable section
namespace Shuffle.THL
open Real

def AtB (J : Credit) (p : ℕ) (v g : ℝ) :=
  if p = 2 then Fits J (1+v/2) (v/2-1) 0 g
  else if p = 3 then 3 ≤ v ∧ Fits J ((v-3)/2) (max (-1/2) ((v-5)/2)) (1/2) g
  else Fits J (v/2) (v/2-1) 0 g

def AtC (J : Credit) (p : ℕ) (v g : ℝ) :=
  if p = 2 then Fits J (1+v/2) (v/2-1) 0 g
  else if p = 3 then 3 ≤ v ∧ Fits J ((v-1)/2) ((v-3)/2) 0 g
  else Fits J (v/2) (v/2-1) 0 g

def AtA (p : ℕ) (v g : ℝ) :=
  if p = 2 then 2 ≤ v ∧ g ≤ 1/3 - (19/41)*(if v=3 ∨ v=4 then 2/3 else 0)
  else if p = 3 then g ≤ -(19/41)*(1/2 + max 0 (1-v/3))
  else g ≤ -(19/41)*max 0 (1-v/3)

-- External paper statement. The two flags can carry arbitrary real weights.
-- The global comparison includes the archimedean corollary (4.6) at b=.1527.
def Comparison (J K : Credit) : Prop :=
  ∀ X Y D : ℕ, 0 < X → 0 < Y → 0 < D →
  X.Coprime Y → X.Coprime D → Y.Coprime D →
  (X=Y+D ∨ Y=X+D) → D ≤ min X Y → 125*D ≤ max X Y →
  2 ∈ Relevant X Y D → 3 ∈ Relevant X Y D →
  ∀ g : ℕ → ℝ,
  (∀ p ∈ X.primeFactors, AtB J p (X.factorization p) (g p)) →
  (∀ p ∈ Y.primeFactors, AtC K p (Y.factorization p) (g p)) →
  (∀ p ∈ D.primeFactors, AtA p (D.factorization p) (g p)) →
  ∃ r : ℝ, (∑ p ∈ Relevant X Y D, g p * log p) <
    log (max X Y : ℕ) / 6 + r + log 3 / 4 - 0.371 ∧
    r - 0.1527 * log ((min X Y : ℕ) / (max X Y : ℕ) : ℝ) < arch (max X Y) D

structure Paper (J K : Credit) : Prop where
  global_bound : Comparison J K
  short_laws : Tests J
  long_laws : Tests K
  u6 : 0.84091 ≤ J 3 2 1.52
  u9 : 1.37456 ≤ J 4.5 3.5 2.35
  v5 : 0.27352 ≤ K 2.5 1.5 0.79
  v7 : 0.42363 ≤ K 3.5 2.5 1.21
  integrated : fourth = J 5 4 2.61

theorem derive {J K : Credit} (h : Paper J K) : DihedralInput := by
  intro X Y D hx hy hd hxy hxd hyd e size two three g bx cy ad
  have s := @short J h.short_laws h.u6 h.u9 h.integrated.le
  have t := @long K h.long_laws h.v5 h.v7
  have hb : ∀ p ∈ X.primeFactors, AtB J p (X.factorization p) (g p) := by
    intro p hp
    specialize bx p hp
    unfold AllowedX at bx
    unfold AtB
    split_ifs at bx ⊢ with h2 h3
    · exact s bx
    · obtain ⟨v,w,hw,q⟩ := And.intro bx.1 (s bx.2)
      exact ⟨v,w,hw,q.trans (add_le_add_right (h.short_laws.mono le_rfl (le_max_right _ _)) _)⟩
    · exact s bx
  have hc : ∀ p ∈ Y.primeFactors, AtC K p (Y.factorization p) (g p) := by
    intro p hp
    specialize cy p hp
    unfold AllowedY at cy
    unfold AtC
    split_ifs at cy ⊢ <;> first | exact t cy | exact ⟨cy.1,t cy.2⟩
  have ha : ∀ p ∈ D.primeFactors, AtA p (D.factorization p) (g p) := by
    intro p hp
    specialize ad p hp
    unfold AllowedD at ad
    unfold AtA
    by_cases h2 : p = 2
    · rw [if_pos h2] at ad ⊢
      exact ⟨ad.1,ad.2.trans (by split <;> norm_num)⟩
    · rw [if_neg h2] at ad ⊢
      split_ifs at ad ⊢ <;> linarith
  obtain ⟨r,f,k⟩ := h.global_bound X Y D hx hy hd hxy hxd hyd e (by omega)
    size two three g hb hc ha
  have lo : 0 < min X Y := by omega
  have hi : 0 < max X Y := by omega
  rw [Real.log_div (by positivity) (by positivity)] at k
  linarith only [f,k]

theorem classification (beal : BealInput) {J K : Credit} (h : Paper J K)
    {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : a^2+b^2=c^2) (co : a.Coprime b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    c^x + b^y = a^z ↔ c = b+1 ∧ x=1 ∧ y=1 ∧ z=2 :=
  shuffled_classification beal (derive h) ha hb ht co hx hy hz

#print axioms Shuffle.THL.classification
end Shuffle.THL
