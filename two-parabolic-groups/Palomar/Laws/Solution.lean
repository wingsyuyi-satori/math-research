module

public import Statement
public import LUPlus.Uniform.Law
public import LUPlus.Uniform.AllPolynomials
public import LUPlus.Uniform.Length

public section

namespace Audit
open LU LU.Uniform

private def decode : Bool × Bool → Letter
  | (false,true) => .a
  | (false,false) => .ai
  | (true,true) => .b
  | (true,false) => .bi

private theorem encode_decode (w : Statement.Letters) : (w.map decode).map signed = w := by
  have h : signed ∘ decode = id := by
    funext s
    obtain ⟨i,j⟩ := s
    cases i <;> cases j <;> rfl
  rw [List.map_map, h, List.map_id]

private theorem reduced_decode {w : Statement.Letters} (hw : FreeGroup.IsReduced w) :
    Reduced (w.map decode) := by
  rw [Reduced, List.isChain_map]
  apply List.IsChain.imp _ hw
  rintro ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

private theorem encode_value {R : Type} [Ring R] (x y : R) (w : Word) :
    Statement.product x y (w.map signed) = value x y w := by
  rw [Statement.product, List.map_map, value]
  congr 2
  funext s
  cases s <;> rfl

private theorem decode_value {R : Type} [Ring R] (x y : R) (w : Statement.Letters) :
    value x y (w.map decode) = Statement.product x y w := by
  rw [← encode_value, encode_decode]

theorem splitLaw : Statement.splitLaw := by
  intro S
  rw [← square_zero_iff S]
  constructor
  · rintro ⟨w,hn,hw,h⟩
    refine ⟨w.map decode,reduced_decode hw,by simpa using hn,?_⟩
    intro R inst x y hx hy he
    rw [decode_value]
    exact h x y hx hy he
  · rintro ⟨w,hw,hn,h⟩
    refine ⟨w.map signed,by simpa using hn,hw.signed,?_⟩
    intro R inst x y hx hy he
    rw [encode_value]
    exact h x y hx hy he

theorem polynomialLaw : Statement.polynomialLaw := by
  intro p hp
  constructor
  · rintro ⟨w,hn,hw,h⟩ z hz
    have hc : atZ (parameter (cLow z) cHigh) p = 0 := by
      have hv : atZ z p = 0 := hz
      rw [scalar_atZ,hv,map_zero]
    exact ⟨w,hn,hw,h (cLow z) cHigh (cLow_sq z) cHigh_sq hc⟩
  · intro h
    have hh : ∀ z : ℂ, atZ z p = 0 → Related z := by
      intro z hz
      obtain ⟨w,hn,hw,he⟩ := h z hz
      exact ⟨w.map decode,reduced_decode hw,by simpa using hn,(decode_value _ _ _).trans he⟩
    obtain ⟨w,hw,hn,hf⟩ := polynomial_law.{0} p hp hh
    refine ⟨w.map signed,by simpa using hn,hw.signed,?_⟩
    intro R inst x y hx hy he
    rw [encode_value]
    exact hf x y hx hy he

theorem lengthWindow : Statement.lengthWindow := by
  rintro p hp h₁ h₂ ⟨v,hvn,hvr,hv⟩
  have hd : DividesCoeffs p (v.map decode) := by
    apply (universal_iff_coeffs p hp _).mp
    intro R inst x y hx hy he
    rw [decode_value]
    exact hv x y hx hy (by rw [pow_one]; exact he)
  refine ⟨8*((v.map decode).length+5),?_⟩
  intro m hm
  constructor
  · rintro w ⟨hne,hr,hw⟩
    have h : DividesCoeffs (p^m) (w.map decode) := by
      apply (universal_iff_coeffs _ (pow_ne_zero m hp) _).mp
      intro R inst x y hx hy he
      rw [decode_value]
      rw [map_pow] at he
      exact hw x y hx hy he
    simpa using length_lower hp h₁ h₂ hm (reduced_decode hr) (by simpa using hne) h
  · obtain ⟨w,hf,hl,hw⟩ :=
      lift_linear hp (reduced_decode hvr) (by simpa using hvn) hd m hm
    refine ⟨w.map signed,⟨by simpa using hf.ne_nil,hf.reduced.signed,?_⟩,by simpa using hl⟩
    intro R inst x y hx hy he
    rw [encode_value]
    exact hw.law x y hx hy (by rw [map_pow]; exact he)

end Audit
