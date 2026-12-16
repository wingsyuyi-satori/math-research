module

public import PaperIIMandatory

@[expose] public section

namespace PaperII.Digits
open LU.Continuant
open scoped Classical
noncomputable section

def H (m k : ℕ) := 2^(k-1)*m^(k/2)
def mass (l : List ℤ) := (l.map Int.natAbs).prod
def small (r : ℕ) (x : ℤ) := x.natAbs < r

variable {s t x y : ℤ} {m r : ℕ} {l : List ℤ}

@[simp] theorem mass_cons (x : ℤ) (l : List ℤ) :
    mass (x::l) = x.natAbs*mass l := by simp [mass]

theorem step (hs : s.natAbs ≤ m) (ht : t.natAbs ≤ m) (n : ℕ) :
    s.natAbs^jump n * H m (n+1) + t.natAbs*H m n ≤ H m (n+2) := by
  have h1 : s.natAbs^jump n * H m (n+1) ≤ 2^n*m^((n+2)/2) := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs (jump n))).trans
    rw [H,Nat.add_sub_cancel,← mul_assoc,mul_comm _ (2^n),mul_assoc,← pow_add,
      show jump n + (n+1)/2 = (n+2)/2 by unfold jump;omega]
  have h2 : t.natAbs*H m n ≤ 2^n*m^((n+2)/2) := by
    apply (Nat.mul_le_mul_right _ ht).trans
    rw [H,← mul_assoc,mul_comm m,mul_assoc,← pow_succ',show (n+2)/2=n/2+1 by omega]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  apply (Nat.add_le_add h1 h2).trans
  rw [H,show n+2-1=n+1 by omega,pow_succ' 2 n,mul_assoc,two_mul]

theorem scale {a b X Y : ℕ} (h : a ≤ X * mass (y::l)) (h' : b ≤ x.natAbs*y.natAbs*(Y*mass l))
    (hs : s.natAbs ≤ m) (ht : t.natAbs ≤ m) (hX : X = H m (l.length+1))
    (hY : Y = H m l.length) :
    x.natAbs*s.natAbs^jump l.length*a+t.natAbs*b ≤
      H m (l.length+2)*mass (x::y::l) := by
  subst X Y
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ h')).trans
  apply le_trans _ (Nat.mul_le_mul_right (mass (x::y::l)) (step hs ht l.length))
  simp only [mass_cons]
  exact le_of_eq (by ring)

theorem digit_pos (h : x ≠ 0) (h' : y ≠ 0) : 1 ≤ x.natAbs*y.natAbs :=
  Nat.mul_pos (Int.natAbs_pos.mpr h) (Int.natAbs_pos.mpr h')

theorem total (hs : s.natAbs ≤ m) (ht : t.natAbs ≤ m) (hn : Nonzero l) :
    (cleared s t anyDigit l).natAbs ≤ H m l.length * mass l := by
  induction l using consecutive with
  | h₀ => simp [H,mass,cleared]
  | h₁ x => simp [H,mass,cleared]
  | h₂ x y l ih ih' =>
    obtain ⟨hx,hh⟩ := (nonzero_cons _ _).mp hn
    obtain ⟨hy,hz⟩ := (nonzero_cons _ _).mp hh
    rw [cleared,ite_eq_left (by constructor <;> trivial)]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul]
    have h1 := (ih' hz).trans (Nat.le_mul_of_pos_left _ (digit_pos hx hy))
    exact scale (ih hh) h1 hs ht rfl rfl

theorem missing (hn : x ≠ 0) (hn' : y ≠ 0) (h : ¬ (small r x ∧ small r y)) :
    r ≤ x.natAbs*y.natAbs := by
  unfold small at h
  have h1 := Int.natAbs_pos.mpr hn
  have h2 := Int.natAbs_pos.mpr hn'
  have := Nat.le_mul_of_pos_right x.natAbs h2
  have := Nat.le_mul_of_pos_left y.natAbs h1
  omega

end
end PaperII.Digits
