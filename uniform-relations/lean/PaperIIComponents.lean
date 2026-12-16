module

public import LUPlus.Continuant.Interval

@[expose] public section

/-! A path matching with specified mandatory vertices. Removing a mandatory
vertex splits the normalized recurrence into two independent components. -/
namespace PaperII.Digits
open LU.Continuant
open scoped Classical
noncomputable section

theorem consecutive {P : List ℤ → Prop} (h₀ : P []) (h₁ : ∀ x, P [x])
    (h₂ : ∀ x y l, P (y::l) → P l → P (x::y::l)) (l : List ℤ) : P l := by
  suffices P l ∧ ∀ x, P (x::l) from this.1
  induction l with
  | nil => exact ⟨h₀,h₁⟩
  | cons x l ih => exact ⟨ih.2 x,fun y => h₂ y x l (ih.2 x) ih.1⟩

def recur (q : ℚ) (P : ℤ → Prop) : List ℤ → ℚ
  | [] => 1
  | [x] => x
  | x::y::l => x*recur q P (y::l) + if P x ∧ P y then q⁻¹*recur q P l else 0

def anyDigit (_ : ℤ) := True

theorem recurrence (q : ℚ) (x y : ℤ) (l : List ℤ) :
    recur q anyDigit (x::y::l) = x*recur q anyDigit (y::l) + q⁻¹*recur q anyDigit l := by
  rw [recur,ite_eq_left (by constructor <;> trivial)]

def Zero (ξ : ℂ) (l : List ℤ) : Prop := (K l).eval₂ (Int.castRingHom ℂ) ξ = 0
def Minimal (ξ : ℂ) (l : List ℤ) : Prop :=
  Nonzero l ∧ Zero ξ l ∧ ∀ a : List ℤ, Nonzero a → a.length < l.length → ¬ Zero ξ a

variable {q : ℚ} {ξ : ℂ} {l : List ℤ} {P : ℤ → Prop}

theorem normalized (hq : q ≠ 0) (hξ : ξ^2 = -(q:ℂ)) (l : List ℤ) :
    (K l.reverse).eval₂ (Int.castRingHom ℂ) ξ = ξ^l.length*(recur q anyDigit l:ℂ) := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  induction l using consecutive with
  | h₀ => simp [recur]
  | h₁ x =>
    rw [List.reverse_singleton,
      show [x] = [] ++ [x] from rfl,K_snoc]
    rw [K_nil,prevK_nil,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C]
    simp [recur,mul_comm]
  | h₂ x y l ih ih' =>
    rw [List.reverse_cons,K_snoc]
    have hp : prevK (y::l).reverse = K l.reverse := by rw [List.reverse_cons,prevK_snoc]
    rw [hp]
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,
      Int.coe_castRingHom,ih,ih',List.length_cons,recurrence q x y l,Rat.cast_add,Rat.cast_intCast,Rat.cast_mul,Rat.cast_inv]
    rw [pow_succ ξ (l.length+1),pow_succ ξ l.length]
    field_simp
    linear_combination -ξ^l.length*(recur q anyDigit l:ℂ)*hξ

theorem split {a : ℤ} (ha : ¬ P a) (q : ℚ) (r : List ℤ)
    (hl : ∀ x ∈ l, P x) :
    recur q P (l++a::r) = recur q anyDigit l * a * recur q P r := by
  induction l using consecutive with
  | h₀ => cases r <;> simp [recur,ha]
  | h₁ x => cases r <;> simp [recur,ha,mul_assoc]
  | h₂ x y l ih ih' =>
    obtain ⟨hx,hy,h⟩ := show P x ∧ P y ∧ ∀ z ∈ l, P z by simpa using hl
    have ht := ih (by simpa only [List.forall_mem_cons] using And.intro hy h)
    rw [List.cons_append] at ht
    rw [List.cons_append,List.cons_append,recur,ite_eq_left ⟨hx,hy⟩,ht,ih' h,
      recurrence q x y l]
    ring

theorem all (q : ℚ) (hl : ∀ x ∈ l, P x) : recur q P l = recur q anyDigit l := by
  induction l using consecutive with
  | h₀ => rfl
  | h₁ x => rfl
  | h₂ x y l ih ih' =>
    obtain ⟨hx,hy,h⟩ := show P x ∧ P y ∧ ∀ z ∈ l, P z by simpa using hl
    rw [recur,ite_eq_left ⟨hx,hy⟩,ih (by simpa only [List.forall_mem_cons] using And.intro hy h),ih' h,recurrence q x y l]

theorem cut_list (hl : ¬ ∀ x ∈ l, P x) :
    ∃ r a s, l = r ++ a::s ∧ (∀ x ∈ r, P x) ∧ ¬ P a := by
  induction l with
  | nil => simp at hl
  | cons x l ih =>
    by_cases hx : P x
    · obtain ⟨r,a,s,he,hr,ha⟩ := ih (by simpa [hx] using hl)
      exact ⟨x::r,a,s,by simp [he],by simpa only [List.forall_mem_cons] using And.intro hx hr,ha⟩
    exact ⟨[],x,l,rfl,by simp,hx⟩

end
end PaperII.Digits
