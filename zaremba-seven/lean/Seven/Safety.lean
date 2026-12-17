import Seven.Area

namespace Seven.Lift

/- A scaled integral bound on the normalized area and squared coordinates.
   It is symmetric in b and e. The same estimate covers both children. -/
def energy (q b e : ℤ) : ℤ := q^2*|b| * |e| + (q+2)*(|b|^2+|e|^2)

def Safe (A B : ℕ) (q b e : ℤ) : Prop := A * energy q b e < B*q^3

variable {q b e u v : ℤ} {A B : ℕ}

theorem Safe.swap (h : Safe A B q b e) : Safe A B q e b := by
  unfold Safe energy at h ⊢
  rwa [mul_right_comm (q^2),add_comm (|e|^2)]

theorem Safe.area (h : Safe A B q b e) (hq : 4 ≤ q) : (A:ℤ)*|b| * |e| < B*q := by
  have hq' : 0 < q := by omega
  have sp : 0 ≤ (A:ℤ)*((q+2)*(|b|^2+|e|^2)) := by positivity
  unfold Safe energy at h
  by_contra! hb
  have := mul_le_mul_of_nonneg_left hb (sq_nonneg q)
  linarith

theorem Safe.start (hq : 4 ≤ q) (he : 2*|e| < q) : Safe 4 3 q 1 e := by
  have hq' : 0 < q := by omega
  have h1 := mul_le_mul_of_nonneg_left (show 2*|e| ≤ q-1 by omega) (sq_nonneg q)
  have h2 := mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self (by positivity : 0 ≤ 2*|e|) (show 2*|e| ≤ q-1 by omega))
    (show 0 ≤ q+2 by omega)
  have h3 : 0 < 2*q^2-q-10 := by nlinarith [sq_nonneg (q-4)]
  unfold Safe energy
  norm_num only [abs_one,Nat.cast_ofNat]
  linarith only [h1,h2,h3]

private theorem majorant (hq : 4 ≤ q) (B E : ℤ) :
    (q^2)^2*B*(q*E+B) + (q^2+2)*(B^2+(q*E+B)^2) ≤
    q^3*(q^2*B*E + (q+2)*(B^2+E^2)) := by
  have hq' : 0 < q := by omega
  have h0 : 0 ≤ q^3-2*q^2-2*q-4 := by
    have hi := mul_nonneg (show 0 ≤ q-4 by omega) (sq_nonneg q)
    nlinarith [sq_nonneg (q-4)]
  have h1 := mul_nonneg h0 (add_nonneg (sq_nonneg B) (sq_nonneg E))
  have h2 : 0 ≤ (q^3+2*q)*(B-E)^2 := by positivity
  linarith only [h1,h2,sq_nonneg E]

theorem Safe.advance (h : Safe A B q b e) (hq : 4 ≤ q)
    (hu : |u| = |b|) (hv : |v| ≤ q*|e| + |b|) : Safe A B (q^2) u v := by
  have hq' : 0 < q := by omega
  have hi : energy (q^2) u v ≤ q^3 * energy q b e := by
    unfold energy
    rw [hu]
    apply le_trans _ (majorant hq |b| |e|)
    gcongr
  unfold Safe at h ⊢
  have he := mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg A)
  have hx := mul_lt_mul_of_pos_left h (show 0 < q^3 by positivity)
  linarith

end Seven.Lift
