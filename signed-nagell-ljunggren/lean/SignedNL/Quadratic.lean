import SignedNL.Frame

/-! Explicit coordinates for the real subring and for conjugate products. -/
namespace SignedNL.Frame
variable {O : Type} [CommRing O] (P : Frame O)

def φ : O := -P.z^2 - P.z^3

theorem gold : P.φ^2 = P.φ + 1 := by
  unfold φ
  linear_combination (P.z^2+P.z-1)*P.eq_zero

@[simp] theorem sigma_phi : P.σ P.φ = 1-P.φ := by
  simp only [φ, map_sub, map_neg, map_pow, sigma_z]
  linear_combination (-P.z^2+P.z-1)*P.eq_zero

@[simp] theorem bar_phi : P.bar P.φ = P.φ := by
  rw [← sigma_square, sigma_phi, map_sub, map_one, sigma_phi]
  ring

theorem zphi : P.z^3 * P.φ = -1-P.z := by
  unfold φ
  linear_combination (1-P.z^2)*P.eq_zero

theorem bar_block (a b c d : ℤ) :
    P.bar (block P.z a b c d) = block P.z (a-b) (-b) (d-b) (c-b) := by
  simp only [block, map_add, map_intCast, map_mul, map_pow, bar_z]
  push_cast
  linear_combination ((b:O)+c*P.z^4+d*P.z^8-d*P.z^7-d*P.z^2+P.z^3*(-(c:O)+d))*P.eq_zero

theorem real_form {v : O} (hv : P.bar v = v) :
    ∃ a b : ℤ, v = (a:O) + b*P.φ := by
  obtain ⟨a,b,c,d,rfl⟩ := P.span v
  rw [bar_block] at hv
  obtain ⟨_,h₂,h₃,_⟩ := P.coord_eq hv
  have hb : b = 0 := by omega
  have hd : d = c := by omega
  refine ⟨a,-c,?_⟩
  rw [hd, hb]
  simp only [block, φ, Int.cast_zero, Int.cast_neg]
  ring

theorem rel_norm (a b c d : ℤ) :
    block P.z a b c d * P.bar (block P.z a b c d) =
    ((a^2+b^2+c^2+d^2-(a*b+b*c+c*d) : ℤ) : O) +
      ((a*b+b*c+c*d-(a*c+a*d+b*d) : ℤ) : O)*P.φ := by
  rw [bar_block]
  unfold block φ
  push_cast
  linear_combination (-(b:O)^2+b*c-(c:O)^2+c*d-(d:O)^2+
    P.z^2*(-(b:O)*d+c*d)+P.z*(-(b:O)*c+(c:O)^2-c*d+(d:O)^2))*P.eq_zero

def quad (a b : ℤ) : ℤ := a^2+a*b-b^2

theorem quad_eq (a b : ℤ) :
    ((a:O)+b*P.φ) * P.σ ((a:O)+b*P.φ) = (quad a b:O) := by
  simp only [map_add, map_intCast, map_mul, sigma_phi, quad]
  push_cast
  linear_combination -(b:O)^2*P.gold

noncomputable def norm (v : O) : O := (v*P.bar v)*P.σ (v*P.bar v)

theorem norm_integer (v : O) : ∃ k : ℤ, P.norm v = (k:O) := by
  obtain ⟨a,b,h⟩ := P.real_form (v:=v*P.bar v) (by rw [map_mul, bar_bar, mul_comm])
  exact ⟨quad a b, by rw [norm,h,quad_eq]⟩

theorem norm_mul (v w : O) : P.norm (v*w) = P.norm v * P.norm w := by
  simp only [norm, map_mul]
  ring

theorem norm_pow (v : O) (n : ℕ) : P.norm (v^n) = P.norm v ^ n := by
  simp only [norm, map_mul, map_pow, mul_pow]

theorem norm_one : P.norm 1 = 1 := by simp [norm]

theorem norm_unit [CharZero O] {v : O} (hv : IsUnit v) :
    P.norm v = 1 ∨ P.norm v = -1 := by
  obtain ⟨i,hi⟩ := hv.exists_right_inv
  obtain ⟨r,hr⟩ := P.norm_integer v
  obtain ⟨s,hs⟩ := P.norm_integer i
  have h : (r:O) * s = 1 := by rw [← hr, ← hs, ← norm_mul,hi,norm_one]
  have hrs : r * s = 1 := by exact_mod_cast h
  have hd : r ∣ 1 := ⟨s, hrs.symm⟩
  rw [hr]
  have le := Int.le_of_dvd (by decide : (0:ℤ) < 1) hd
  have le' := Int.le_of_dvd (by decide : (0:ℤ) < 1) (neg_dvd.mpr hd)
  have hn : r ≠ 0 := by intro h'; simp [h'] at hrs
  rcases (show r = 1 ∨ r = -1 by omega) with hr'|hr' <;> simp [hr']

end SignedNL.Frame
