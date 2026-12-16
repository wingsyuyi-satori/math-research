module

public import PaperIISort
public import PaperIIExtract

@[expose] public section

namespace PaperII.Digits
open LU.Continuant Quota
noncomputable section

variable {q : ℚ} {ξ : ℂ} {l : List ℤ} {s t M : ℕ} {y : ℝ}

theorem coefficient_aux {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q = (a:ℚ)/b) (hξ : ξ^2 = -(q:ℂ)) (h : Minimal ξ l) :
    ∀ x ∈ l, x.natAbs ≤ (H (max a.natAbs b.natAbs) l.length)^(2^(l.length-1)) := by
  have hq' : q ≠ 0 := by rw [hq]; exact div_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hz : Nonzero l.reverse := by simpa [Nonzero] using h.1
  have hev (P : ℤ → Prop) : (cleared a b P l.reverse:ℚ) =
      (a:ℚ)^(l.reverse.length/2)*recur q P l.reverse := by
    rw [formula a b ha hb,← hq]
  have hclear : cleared a b anyDigit l.reverse = 0 := by
    have he := hev anyDigit
    rw [h.vanishes hq' hξ,mul_zero] at he
    exact_mod_cast he
  have hh : ∀ r ∈ l.reverse.map Int.natAbs, cleared a b (small r) l.reverse ≠ 0 := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have hgap := h.gap hq' hξ
    have hn : ¬ ∀ y ∈ l.reverse, small x.natAbs y := fun hall => (lt_irrefl _) (hall x hx)
    have hne := mandatory_ne hgap hz (by simp) hn
    have hn' : (a:ℚ) ≠ 0 := by exact_mod_cast ha
    have hn'' : (cleared a b (small x.natAbs) l.reverse:ℚ) ≠ 0 := by
      rw [hev]
      exact mul_ne_zero (pow_ne_zero _ hn') hne
    exact_mod_cast hn''
  have hr := ranked_of_clear (le_max_left _ _) (le_max_right _ _) hz hclear hh
  have hpos : ∀ n ∈ l.reverse.map Int.natAbs, 0 < n := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact Int.natAbs_pos.mpr (hz _ hx)
  intro x hx
  have hh' := (ranked_bound hpos hr).2 x.natAbs
    (List.mem_map_of_mem (List.mem_reverse.mpr hx))
  simpa using hh'

theorem coefficient (hs : 0 < s) (ht : 0 < t) (hq : |q| = (s:ℚ)/t)
    (hξ : ξ^2 = -(q:ℂ)) (h : Minimal ξ l) :
    ∀ x ∈ l, x.natAbs ≤ (2^(l.length-1)*(max s t)^(l.length/2))^(2^(l.length-1)) := by
  have hs' : (s:ℤ) ≠ 0 := by positivity
  have ht' : (t:ℤ) ≠ 0 := by positivity
  rcases le_or_gt 0 q with hp|hp
  · rw [abs_of_nonneg hp] at hq
    simpa [H] using coefficient_aux hs' ht' (by simpa using hq) hξ h
  rw [abs_of_neg hp] at hq
  have he : q = (↑(-(s:ℤ)):ℚ)/(t:ℤ) := by
    rw [Int.cast_neg,Int.cast_natCast,Int.cast_natCast,neg_div,← hq,neg_neg]
  simpa [H] using coefficient_aux (neg_ne_zero.mpr hs') ht' he hξ h

def degrees (ξ : ℂ) : Set ℕ :=
  {k | ∃ l : List ℤ, Nonzero l ∧ Zero ξ l ∧ l.length = k}

theorem least (h : Inputs s t M y) (hq : |q| = (s:ℚ)/t) (hξ : ξ^2 = -(q:ℂ)) :
    let p := setup s t M y
    ∃ k, IsLeast (degrees ξ) k ∧ k ≤ 2*p.f p.N-1 ∧
      ∀ l : List ℤ, Nonzero l → Zero ξ l → l.length = k →
        ∀ x ∈ l, x.natAbs ≤ (2^(k-1)*(max s t)^(k/2))^(2^(k-1)) := by
  obtain ⟨a,ha,_,_,hl,_,he⟩ := odd_list h q hq
  have hm : a.length ∈ degrees ξ := ⟨a,ha,he ξ hξ,rfl⟩
  have hh : IsLeast (degrees ξ) (sInf (degrees ξ)) :=
    ⟨Nat.sInf_mem ⟨_,hm⟩,fun _ ht => Nat.sInf_le ht⟩
  refine ⟨_,hh,(hh.2 hm).trans hl,?_⟩
  intro l hn hz hk
  rw [← hk]
  exact coefficient h.numerator h.denominator hq hξ
    ⟨hn,hz,fun r hr hlt hrz =>
      (not_lt.mpr (hh.2 ⟨r,hr,hrz,rfl⟩)) (hlt.trans_eq hk)⟩

end
end PaperII.Digits
