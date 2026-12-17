import Seven.Counts
import Seven.Obstruction

namespace Seven.Lift

/-- The sign input can be completely arbitrary. True represents +1. -/
def signed (a c : ℕ) (sign : ℕ → Bool) : ℕ → ℤ
  | 0 => a
  | j+1 => signed a c sign j * (7:ℤ)^(c*2^j) + if sign j then 1 else -1

variable {a c j K P : ℕ}

theorem path_seven (sign : ℕ → Bool) (hc : 0 < c) (ha : 0 < a)
    (hlt : a < 7^c) (hu : a.Coprime 7) :
    Path 7 (signed a c sign) (fun i => (7:ℤ)^(c*2^i)) := by
  constructor
  · simp only [signed,pow_zero,mul_one]
    constructor
    · exact (show (4:ℤ) ≤ 7^1 by decide).trans (pow_le_pow_right₀ (by decide) hc)
    · exact_mod_cast ha
    · exact_mod_cast hlt
    · rw [Int.cast_pow,Int.cast_ofNat,show (7:ZMod 7)=0 by decide,zero_pow (by omega)]
    · rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime a 7).mpr hu
  · intro i
    rw [pow_succ 2 i,←mul_assoc,pow_mul 7 _ 2]
  · intro i
    refine ⟨if sign i then 1 else -1,by split <;> simp,?_⟩
    rw [signed]

/-- Direct form for 7^(c*2^j+1), requiring no abstract path input. -/
theorem seven_lift (sign : ℕ → Bool) (hc : 0 < c) (ha : 0 < a)
    (hlt : a < 7^c) (hu : a.Coprime 7) (hj : 6 ≤ j) (hK : K ≤ 13)
    (t : ℤ) (hP : (P:ℤ) = signed a c sign j + t*(7:ℤ)^(c*2^j)) :
    ¬ Steps K (7^(c*2^j+1)) P :=
  odd_exponent (path_seven sign hc ha hlt hu) (c:=c) (by simp) hj hK t hP

/-- A denominator with a certified small-quotient numerator, even though
every lift via this particular signed construction has a quotient ≥ 14. -/
theorem contrast_65 :
    Many 5 (7^65) 4 ∧
    ∀ (a : ℕ) (sign : ℕ → Bool) (t : ℤ) (P : ℕ),
      0 < a → a < 7 → (P:ℤ) = signed a 1 sign 6 + t*(7:ℤ)^64 →
      ¬ Steps 13 (7^65) P := by
  constructor
  · exact many_5 65 0 (by decide) (by decide)
  · intro a sign t P ha hlt hP
    have hu : a.Coprime 7 := by interval_cases a <;> decide
    exact seven_lift sign (c:=1) (j:=6) (by decide) ha hlt hu (by decide) (by decide) t hP

end Seven.Lift
