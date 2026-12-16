module

public import PaperIIComponents

@[expose] public section

namespace PaperII.Digits
open LU.Continuant
open scoped Classical
noncomputable section

def Gap (q : ℚ) (n : ℕ) :=
  ∀ l : List ℤ, Nonzero l → l.length < n → recur q anyDigit l ≠ 0

variable {q : ℚ} {ξ : ℂ} {l : List ℤ} {P : ℤ → Prop} {n : ℕ}

theorem Minimal.gap (h : Minimal ξ l) (hq : q ≠ 0) (hξ : ξ^2 = -(q:ℂ)) :
    Gap q l.length := by
  intro a ha hl he
  have hn : Nonzero a.reverse := by simpa [Nonzero] using ha
  apply h.2.2 _ hn (by simpa using hl)
  rw [Zero,normalized hq hξ,he,Rat.cast_zero,mul_zero]

theorem Minimal.vanishes (h : Minimal ξ l) (hq : q ≠ 0) (hξ : ξ^2 = -(q:ℂ)) :
    recur q anyDigit l.reverse = 0 := by
  have h₀ : ξ ≠ 0 := by
    intro hz
    rw [hz] at hξ
    simp [hq] at hξ
  have he := normalized hq hξ l.reverse
  rw [List.reverse_reverse,show (K l).eval₂ (Int.castRingHom ℂ) ξ = 0 from h.2.1] at he
  exact_mod_cast (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ h₀)

theorem uncut (q : ℚ) (P : ℤ → Prop) (hl : Nonzero l)
    (h : ∀ a : List ℤ, Nonzero a → a.length ≤ l.length → recur q anyDigit a ≠ 0) :
    recur q P l ≠ 0 := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    by_cases hp : ∀ x ∈ l, P x
    · rw [all q hp]
      exact h l hl le_rfl
    obtain ⟨r,x,s,rfl,hr,hx⟩ := cut_list hp
    have h₁ : Nonzero r := fun z hz => hl z (List.mem_append_left _ hz)
    have h₂ : Nonzero s := fun z hz => hl z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have h₃ : x ≠ 0 := hl x (by simp)
    rw [split hx q s hr]
    refine mul_ne_zero (mul_ne_zero (h _ h₁ (by simp)) (by exact_mod_cast h₃)) ?_
    simp only [List.length_append,List.length_cons] at hlen
    apply ih s.length (by omega) h₂ _ rfl
    intro a ha he
    exact h a ha (by simp; omega)

theorem mandatory_ne (h : Gap q n) (hz : Nonzero l) (he : l.length ≤ n)
    (hp : ¬ ∀ x ∈ l, P x) : recur q P l ≠ 0 := by
  obtain ⟨r,x,s,rfl,hr,hx⟩ := cut_list hp
  have h₁ : Nonzero r := fun z hn => hz z (List.mem_append_left _ hn)
  have h₂ : Nonzero s := fun z hn => hz z (List.mem_append_right _ (List.mem_cons_of_mem _ hn))
  have h₃ : x ≠ 0 := hz x (by simp)
  simp only [List.length_append,List.length_cons] at he
  rw [split hx q s hr]
  exact mul_ne_zero (mul_ne_zero (h _ h₁ (by omega)) (by exact_mod_cast h₃))
    (uncut q P h₂ (fun _ ha hl => h _ ha (by omega)))

/-- Signed numerator s, positive denominator t. The factor s appears
only when the next digit increases the integer part of half the length. -/
def jump (n : ℕ) := (n+2)/2 - (n+1)/2

def cleared (s t : ℤ) (P : ℤ → Prop) : List ℤ → ℤ
  | [] => 1
  | [x] => x
  | x::y::l => x*s^jump l.length*cleared s t P (y::l) +
      if P x ∧ P y then t*cleared s t P l else 0

theorem formula (s t : ℤ) (hs : s ≠ 0) (_ht : t ≠ 0) (P : ℤ → Prop) (l : List ℤ) :
    (cleared s t P l:ℚ) = (s:ℚ)^(l.length/2)*recur ((s:ℚ)/t) P l := by
  induction l using consecutive with
  | h₀ => simp [cleared,recur]
  | h₁ x => simp [cleared,recur]
  | h₂ x y l ih ih' =>
    have h1 : (s:ℚ)^jump l.length * (s:ℚ)^((l.length+1)/2) = (s:ℚ)^((l.length+2)/2) := by
      rw [← pow_add,show jump l.length+(l.length+1)/2=(l.length+2)/2 by unfold jump;omega]
    have h2 : (s:ℚ)^((l.length+2)/2) = (s:ℚ)^(l.length/2)*(s:ℚ) := by
      rw [show (l.length+2)/2=l.length/2+1 by omega,pow_succ]
    rw [cleared,recur]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,ih,List.length_cons]
    have h3 : (s:ℚ) ≠ 0 := by exact_mod_cast hs
    split
    · rw [Int.cast_mul,ih',inv_div]
      rw [← mul_assoc, mul_assoc (x:ℚ) _ ((s:ℚ)^((l.length+1)/2)),h1,h2]
      field_simp
    rw [Int.cast_zero,add_zero,add_zero,← mul_assoc,
      mul_assoc (x:ℚ) _ ((s:ℚ)^((l.length+1)/2)),h1]
    ring

end
end PaperII.Digits
