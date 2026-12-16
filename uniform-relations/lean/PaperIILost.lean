module

public import PaperIIQuotient

@[expose] public section

namespace PaperII.Quota
open LU Runs Finset RealBoxes Cost
open scoped Classical
noncomputable section

variable {s t M a c w b d f n z r l d' f' : ℕ} {U D : Finset Word} {lab : Ext → Fin z}
  {p p' p₀ : Pair} {o : Bool} {S : Finset Pair}

/-- Recover the first budget from the ambiguity left by a fixed output Y.
The first letter length does not need a separate partition. -/
theorem recovered (hM : 0 < M) (hu : Pool s t M d f n U) (hU : Fixed U l o)
    (ht : Tails s t M a c w b o D) (hd : 2*d ≤ d') (hf : 2*f ≤ f')
    (hs : S.Nonempty) (hm : S ⊆ off U D lab)
    (hr : ∀ p ∈ S, cost s t M (pre p) = r) :
    ∃ A : Finset Word, Pool s t M d' f' (2*r) A ∧
      #S ≤ #(S.image Y) * (2^13 * #A) := by
  obtain ⟨y,_,T,htn,hy,hc⟩ := largest (f:=Y) (V:=S.image Y) hs
    (fun p hp => mem_image_of_mem _ hp)
  obtain ⟨F,hF⟩ := boxes_right 4 (by decide)
  obtain ⟨p₀,h₀,V,hV,hc'⟩ := pigeon (fun p : Pair => F (eval (s/(t:ℝ)) p.1.1)) htn
  have hpos := Nat.pos_of_mul_pos_left ((card_pos.mpr htn).trans_le hc')
  have h1 (p : Pair) (hp : p ∈ T) : Member s t M d f n p.1.1 :=
    hu.mem _ (off_mem.mp (hm (hy p hp).1)).1.1.1.1
  have h2 (p : Pair) (hp : p ∈ T) : Cut o D p := cut_of hU (hm (hy p hp).1)
  have hb (p : Pair) (hp : p ∈ T) : Bound (2^4) (eval (s/(t:ℝ)) p.1.1) :=
    (h1 p hp).height.mono (by decide)
  have hi : Set.InjOn (X p₀) ↑V := by
    intro p hp p' hp' he
    have hp := (hV p hp).1
    have hp' := (hV p' hp').1
    exact X_inj (h1 p hp).red (h1 p' hp').red (h2 p hp) (h2 p' hp') ht
      ((hy p hp).2.trans (hy p' hp').2.symm) he
  refine ⟨V.image (X p₀),⟨(card_pos.mp hpos).image _,?_⟩,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hp',he⟩ := hV p hp
    have hl := ((h2 p hp').decode (h2 p₀ h₀) ht ((hy p hp').2.trans (hy p₀ h₀).2.symm)).1
    exact X_good hM (h1 p hp').toShort (h1 p₀ h₀).toShort
      (hr _ (hy p hp').1) (hr _ (hy p₀ h₀).1) hl
      (hF _ _ (det_eval _ _) (det_eval _ _) (hb p₀ h₀) (hb p hp') he.symm) hd hf
  rw [card_image_iff.mpr hi]
  exact hc.trans (Nat.mul_le_mul_left _ hc')

theorem output (hM : 0 < M) (hu : Pool s t M d f n U) (hU : Fixed U l o)
    (ht : Tails s t M a c w b o D) (hd : 2*(d+a) ≤ d') (hf : 2*(f+c) ≤ f')
    (hb : Labelled U D (s/(t:ℝ)) lab) (hs : S.Nonempty) (hm : S ⊆ off U D lab)
    (hr : ∀ p ∈ S, cost s t M (pre p) = r) :
    Pool s t M d' f' (2*(n+(M+1)-r)+2*b) (S.image Y) := by
  refine ⟨hs.image _,?_⟩
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨⟨⟨hu₁,hv₁⟩,hu₂,hv₂⟩,he⟩,_⟩ := off_mem.mp (hm hp)
  exact Y_good hM (cut_of hU (hm hp)) ht (hu.mem _ hu₁) (hu.mem _ hu₂)
    (hr _ hp) (hb _ (mem_product.mpr ⟨hu₁,hv₁⟩) _ (mem_product.mpr ⟨hu₂,hv₂⟩) he) hd hf

end
end PaperII.Quota
