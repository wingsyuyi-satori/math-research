import SignedNL.Quadratic

/-! Removing the phase of a unit. An integral trace calculation replaces
the use of Kronecker's theorem. -/
namespace SignedNL.Frame
variable {O : Type} [CommRing O] (P : Frame O)

private def energy (a b c d : ℤ) :=
  a^2+b^2+c^2+d^2+(a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2

private def mono (a b c d : ℤ) : Prop :=
  (a=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=0 ∧ b=1 ∧ c=0 ∧ d=0) ∨
  (a=0 ∧ b=0 ∧ c=1 ∧ d=0) ∨ (a=0 ∧ b=0 ∧ c=0 ∧ d=1) ∨
  (a= -1 ∧ b= -1 ∧ c= -1 ∧ d= -1)

private instance decMono (a b c d : ℤ) : Decidable (mono a b c d) := by
  unfold mono
  infer_instance

private def idx (i : Fin 5) : ℤ := (i.val : ℤ)-2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem cases_energy : ∀ i j k l : Fin 5,
    energy (idx i) (idx j) (idx k) (idx l) = 4 →
    mono (idx i) (idx j) (idx k) (idx l) ∨
    mono (-(idx i)) (-(idx j)) (-(idx k)) (-(idx l)) := by
  decide +kernel

private theorem energy_four {a b c d : ℤ} (he : energy a b c d = 4) :
    mono a b c d ∨ mono (-a) (-b) (-c) (-d) := by
  have small (t : ℤ) (h : t^2 ≤ 4) : ∃ i : Fin 5, t = idx i := by
    have l : -2 ≤ t := by nlinarith
    have r : t ≤ 2 := by nlinarith
    refine ⟨⟨(t+2).toNat, by omega⟩,?_⟩
    unfold idx
    simp only
    omega
  have h : a^2+b^2+c^2+d^2 ≤ 4 := by
    unfold energy at he
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  obtain ⟨i,rfl⟩ := small a (by nlinarith)
  obtain ⟨j,rfl⟩ := small b (by nlinarith)
  obtain ⟨k,rfl⟩ := small c (by nlinarith)
  obtain ⟨l,rfl⟩ := small d (by nlinarith)
  exact cases_energy i j k l he

private theorem is_power {a b c d : ℤ} (h : mono a b c d) :
    ∃ i : ℕ, block P.z a b c d = P.z^i := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨0,by simp [block]⟩
  · exact ⟨1,by simp [block]⟩
  · exact ⟨2,by simp [block]⟩
  · exact ⟨3,by simp [block]⟩
  · refine ⟨4,?_⟩
    simp only [block, Int.cast_neg, Int.cast_one]
    linear_combination -P.eq_zero

theorem norm_rel_one [CharZero O] {w : O} (h : w * P.bar w = 1) :
    ∃ i : ℕ, w = P.z^i ∨ w = -P.z^i := by
  obtain ⟨a,b,c,d,rfl⟩ := P.span w
  rw [rel_norm] at h
  have hs := congrArg P.σ h
  simp only [map_add, map_mul, map_intCast, sigma_phi, map_one] at hs
  have he : (energy a b c d : O) = 4 := by
    unfold energy
    push_cast at *
    linear_combination 2*h + 2*hs
  have hei : energy a b c d = 4 := by exact_mod_cast he
  rcases energy_four hei with hp|hn
  · obtain ⟨i,hi⟩ := P.is_power hp
    exact ⟨i,.inl hi⟩
  · obtain ⟨i,hi⟩ := P.is_power hn
    refine ⟨i,.inr ?_⟩
    rw [← hi]
    simp only [block,Int.cast_neg]
    ring

theorem phase [CharZero O] {v : O} (hv : IsUnit v) :
    ∃ i : ℕ, v = P.z^i * P.bar v := by
  obtain ⟨u,hu⟩ := hv.exists_right_inv
  have hb : P.bar v * P.bar u = 1 := by rw [← map_mul,hu,map_one]
  let w := v * P.bar u
  have hw : w * P.bar w = 1 := by
    dsimp only [w]
    rw [map_mul,bar_bar]
    calc
      _ = (v*u)*(P.bar v * P.bar u) := by ring
      _ = 1 := by rw [hu,hb,one_mul]
  have he : v = w * P.bar v := by
    dsimp only [w]
    rw [mul_assoc,mul_comm (P.bar u),hb,mul_one]
  obtain ⟨i,hi|hi⟩ := P.norm_rel_one hw
  · exact ⟨i, by rw [hi] at he; exact he⟩
  · obtain ⟨f,hf,inv⟩ := P.real_mod_five
    have hw1 : f w = 1 := by
      dsimp only [w]
      rw [map_mul,inv,← map_mul,hu,map_one]
    rw [hi,map_neg,map_pow,hf,one_pow] at hw1
    exact False.elim ((by decide : (-1:ZMod 5) ≠ 1) hw1)

theorem pow_mod (n : ℕ) : P.z^(n%5) = P.z^n := by
  calc
    _ = P.z^(n%5+5*(n/5)) := by rw [pow_add,pow_mul,P.fifth,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem unit_real [CharZero O] {v : O} (hv : IsUnit v) :
    ∃ (j : ℕ) (u : O), j < 5 ∧ IsUnit u ∧ P.bar u = u ∧ v = P.z^j * u := by
  obtain ⟨i,hi⟩ := P.phase hv
  let j := 3*i%5
  have hsq : P.z^j * P.z^j = P.z^i := by
    dsimp only [j]
    rw [P.pow_mod,← pow_add,show 3*i+3*i=5*i+i by omega,pow_add,pow_mul,
        P.fifth,one_pow,one_mul]
  have hb : P.bar (P.z^j) * P.z^j = 1 := by
    rw [map_pow,bar_z,← mul_pow,← pow_succ,P.fifth,one_pow]
  refine ⟨j,P.z^j*P.bar v,Nat.mod_lt _ (by decide),
    (P.zUnit.pow j).mul (hv.map P.bar),?_,?_⟩
  · rw [map_mul,bar_bar]
    calc
      _ = P.bar (P.z^j) * (P.z^i * P.bar v) := congrArg _ hi
      _ = _ := by rw [← hsq, mul_assoc, ← mul_assoc, hb, one_mul]
  · rw [← mul_assoc,hsq]
    exact hi
end SignedNL.Frame
