module

public import PaperIILocal

@[expose] public section

/-! Separation of the integral return count into coprime moduli. -/

namespace PaperII.Columns
open Finset
open scoped Classical
noncomputable section

variable {D E N a b : ℕ} {G H : Block} {x y t : ℤ}

def Same (D : ℕ) (G H : Block) :=
  G.a ≡ H.a [ZMOD D] ∧ G.b ≡ H.b [ZMOD D] ∧
  G.c ≡ H.c [ZMOD D] ∧ G.d ≡ H.d [ZMOD D]

theorem Same.refl (D : ℕ) (G : Block) : Same D G G := ⟨.refl _,.refl _,.refl _,.refl _⟩

theorem Same.push (hg : Same D G H) (hx : x ≡ y [ZMOD D]) (t : ℤ) :
    Same D (G.push t x) (H.push t y) :=
  ⟨(hg.1.mul hx).add hg.2.1,hg.1.mul (.refl _),
    (hg.2.2.1.mul hx).add hg.2.2.2,hg.2.2.1.mul (.refl _)⟩

theorem Same.test (hg : Same D G H) : Divides D G ↔ Divides D H := by
  rw [Divides,Divides,hg.1.dvd_iff,hg.2.1.dvd_iff,hg.2.2.1.dvd_iff,hg.2.2.2.dvd_iff]

theorem Same.prob (hg : Same D G H) (N : ℕ) (t : ℤ) (n : ℕ) :
    prob N D t n G = prob N D t n H := by
  induction n generalizing G H with
  | zero => simp only [Columns.prob,hg.test]
  | succ n ih =>
    rw [Columns.prob,Columns.prob]
    exact congrArg _ (sum_congr rfl fun _ _ => ih (hg.push (.refl _) _))

theorem prob_mod (D N : ℕ) (t : ℤ) (n : ℕ) (G : Block) (x : ℕ) :
    prob N D t n (G.push t (x%D:ℕ)) = prob N D t n (G.push t x) :=
  ((Same.refl D G).push (Int.natCast_modEq_iff.mpr (Nat.mod_modEq x D)) t).prob N t n

theorem crt_sum (hd : 0 < D) (he : 0 < E) (hc : D.Coprime E) (f g : ℕ → ℝ) :
    (∑ x ∈ range (D*E), f (x%D)*g (x%E)) =
       (∑ x ∈ range D, f x) * (∑ y ∈ range E, g y) := by
  let u : ℕ → ℕ × ℕ := fun x => (x%D,x%E)
  have hi : Set.InjOn u ↑(range (D*E)) := by
    intro x hx y hy h
    have h1 : x ≡ y [MOD D] := congrArg Prod.fst h
    have h2 : x ≡ y [MOD E] := congrArg Prod.snd h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hu : (range (D*E)).image u = range D ×ˢ range E := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),mem_range.mpr (Nat.mod_lt _ he)⟩
    rw [card_image_iff.mpr hi,card_product,card_range,card_range,card_range]
  have hs := sum_image (f := fun z : ℕ × ℕ => f z.1*g z.2) hi
  rw [hu,sum_product,← sum_mul_sum] at hs
  exact hs.symm

theorem divides_crt (hc : D.Coprime E) (G : Block) :
    Divides ↑(D*E:ℕ) G ↔ Divides D G ∧ Divides E G := by
  have h : IsCoprime (D:ℤ) E := by simpa [Int.isCoprime_iff_nat_coprime] using hc
  have hs (z : ℤ) : (D:ℤ)*E ∣ z ↔ (D:ℤ) ∣ z ∧ (E:ℤ) ∣ z :=
    ⟨fun hz => ⟨(dvd_mul_right _ _).trans hz,(dvd_mul_left _ _).trans hz⟩,fun hz => h.mul_dvd hz.1 hz.2⟩
  simp only [Divides,Nat.cast_mul,hs]
  tauto

theorem prob_crt (hd : 0 < D) (he : 0 < E) (hc : D.Coprime E)
    (t : ℤ) (n : ℕ) (G : Block) :
    prob (D*E) (D*E) t n G = prob D D t n G * prob E E t n G := by
  induction n generalizing G with
  | zero =>
    by_cases h : Divides D G <;> simp only [prob,divides_crt hc,h] <;> simp
  | succ n ih =>
    let f (d x : ℕ) := prob d d t n (G.push t x)
    have hs := crt_sum hd he hc (f D) (f E)
    simp only [f,prob_mod] at hs
    simp only [prob,ih,Nat.cast_mul,mul_inv_rev]
    rw [hs]
    ring

end
end PaperII.Columns
