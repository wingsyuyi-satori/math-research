import Shuffle.Basic

namespace Shuffle
variable {a b c : ℕ}

theorem triangleZ (h : a^2+b^2=c^2) : PythagoreanTriple (a : ℤ) b c := by
  change (a : ℤ)*(a : ℤ) + (b : ℤ)*(b : ℤ) = (c : ℤ)*(c : ℤ)
  simp only [← sq]
  exact_mod_cast h

theorem thirdCop (h : a^2+b^2=c^2) (hp : a.Coprime b) : b.Coprime c := by
  have hz := (triangleZ h).coprime_of_coprime (by rw [Int.gcd_natCast_natCast]; exact hp)
  rwa [Int.gcd_natCast_natCast] at hz

private theorem positive_form {i j : ℤ} (ha : 0 < a) (hb : 0 < b)
    (he : (a:ℤ) = i^2-j^2) (hf : (b:ℤ) = 2*i*j) :
    0 < j.natAbs ∧ j.natAbs < i.natAbs ∧
    a = i.natAbs*i.natAbs - j.natAbs*j.natAbs ∧ b = 2*i.natAbs*j.natAbs := by
  have hes : a + j.natAbs^2 = i.natAbs^2 := by
    have he' : (a:ℤ) + (j.natAbs:ℤ)^2 = (i.natAbs:ℤ)^2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]
      omega
    exact_mod_cast he'
  have hfs : b = 2*i.natAbs*j.natAbs := by
    have hu := congrArg Int.natAbs hf
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul] at hu
    exact hu
  have hj : 0 < j.natAbs := by
    by_contra! h
    rw [show j.natAbs = 0 by omega,mul_zero] at hfs
    omega
  have hji := (Nat.pow_lt_pow_iff_left (a := j.natAbs) (b := i.natAbs)
      (by decide : 2 ≠ 0)).mp (by omega)
  rw [sq,sq] at hes
  exact ⟨hj,hji,by omega,hfs⟩

theorem parameters (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : a^2+b^2=c^2) (hp : a.Coprime b) :
    ∃ f g : ℕ, 0 < g ∧ g < f ∧ c = f*f + g*g ∧
      ((a = f*f - g*g ∧ b = 2*f*g) ∨ (b = f*f - g*g ∧ a = 2*f*g)) := by
  obtain ⟨i,j,legs,hc',-⟩ :=
    PythagoreanTriple.coprime_classification.mp
      ⟨triangleZ ht, by rw [Int.gcd_natCast_natCast]; exact hp⟩
  have hc1 : (c:ℤ) = (i.natAbs:ℤ)^2 + (j.natAbs:ℤ)^2 := by
    rw [Int.natAbs_sq, Int.natAbs_sq]
    rcases hc' with h|h
    · exact h
    · have : (0:ℤ) < c := by exact_mod_cast hc
      nlinarith [sq_nonneg i, sq_nonneg j]
  have hc2 : c = i.natAbs^2+j.natAbs^2 := by exact_mod_cast hc1
  rw [sq,sq] at hc2
  refine ⟨i.natAbs,j.natAbs,?_⟩
  rcases legs with ⟨h1,h2⟩|⟨h1,h2⟩
  · obtain ⟨jpos,hlt,p⟩ := positive_form ha hb h1 h2
    exact ⟨jpos,hlt,hc2,.inl p⟩
  · obtain ⟨jpos,hlt,p⟩ := positive_form hb ha h2 h1
    exact ⟨jpos,hlt,hc2,.inr p⟩

end Shuffle
