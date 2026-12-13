module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
Finite counting inequalities for the amplification step, followed by
the incompatibility of indefinite amplification with a linear bound.
-/

namespace LU

private theorem power_sum_bound (u v A B C D F E : ℕ)
    (hu : u ≤ 2 ^ A) (hv : v ≤ 2 ^ B)
    (h₁ : A + C + D + 1 < E) (h₂ : A + C + (B + F) + 1 < E) :
    (u * 2 ^ C) * (2 ^ D + v * 2 ^ F) < 2 ^ E := by
  have hlt₁ : (2 : ℕ) ^ (A + C + D) < 2 ^ (E - 1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hlt₂ : (2 : ℕ) ^ (A + C + (B + F)) < 2 ^ (E - 1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  calc
    _ ≤ (2 ^ A * 2 ^ C) * (2 ^ D + 2 ^ B * 2 ^ F) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hu)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _)
    _ = 2 ^ (A + C + D) + 2 ^ (A + C + (B + F)) := by
      rw [Nat.mul_add]
      simp only [Nat.pow_add]
    _ < (2 : ℕ) ^ (E - 1) + 2 ^ (E - 1) := Nat.add_lt_add hlt₁ hlt₂
    _ = 2 ^ E := by rw [← Nat.mul_two, ← Nat.pow_succ, show (E - 1).succ = E by omega]

private theorem exp_linear (a : ℕ) : a ≤ 2 ^ a :=
  Nat.le_of_lt Nat.lt_two_pow_self

private theorem growth_slack (g c k d T M m l w : ℕ)
    (hk : 8 * (g + 1) ≤ k) (ht : T = 8 * (c + 1))
    (hm : m = T * M) (hl : l = k * m) (hw : w = m * g + l * c)
    (hlarge : T * k + g + k * c + d + 20 ≤ m) :
    (m + (g + k*c + 2)) + (2*w + 6) + (T*k*m + (c+1)*(2*l)) + 1
        < (T*k*m + (c+1)*l)*2 ∧
    (m + (g + k*c + 2)) + (2*w + 6) + (m+d + T*k*(2*m+M+1)) + 1
        < (T*k*m + (c+1)*l)*2 := by
  have hkm := Nat.mul_le_mul_right m hk
  have hTkm : T*k*m = 8*(c+1)*k*m := by rw [ht]
  have hTkM : T*k*M = k*m := by rw [hm]; ring
  rw [hw, hl]
  constructor
  · linarith only [hlarge, hkm, hTkm, Nat.zero_le (c*k*m), Nat.zero_le (g*m),
      Nat.zero_le m, Nat.zero_le (T*k), Nat.zero_le d]
  · linarith only [hlarge, hkm, hTkM, Nat.zero_le (g*m), Nat.zero_le m]

/-- A finite choice of the repetition count for the collision estimates. -/
theorem numeric_growth (g c k d : ℕ) (hk : 8 * (g + 1) ≤ k)
    (hc : 0 < c) (hd : 0 < d) :
    let T := 8 * (c + 1)
    let N := 2 ^ (T * k)
    let B := 2 ^ (c + 1)
    ∃ M : ℕ, 0 < M ∧
      (let m := T * M
       let l := k * m
       let w := m * g + l * c
       let boxes := (w + 2) * 2 ^ (2*w + 6)
       boxes * (N ^ m * B ^ (2*l) + m*d*N ^ (2*m+M+1)) < (N ^ m * B ^ l) ^ 2) := by
  let T := 8 * (c + 1)
  let M := T * k + g + k * c + d + 20
  let m := T * M
  let l := k * m
  let w := m * g + l * c
  have ht : 0 < T := by dsimp [T]; omega
  have hM : 0 < M := by dsimp [M]; omega
  have hm : 0 < m := Nat.mul_pos ht hM
  have hlarge : T*k + g + k*c + d + 20 ≤ m := Nat.le_mul_of_pos_left M ht
  have hu : w + 2 ≤ 2 ^ (m + (g + k*c + 2)) := by
    calc
      _ ≤ m * (g + k*c + 2) := by dsimp [w, l]; nlinarith
      _ ≤ 2 ^ m * 2 ^ (g + k*c + 2) :=
        Nat.mul_le_mul (exp_linear m) (exp_linear _)
      _ = _ := (Nat.pow_add _ _ _).symm
  have hv : m*d ≤ 2 ^ (m+d) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (exp_linear _) (exp_linear _)
  obtain ⟨h₁, h₂⟩ := growth_slack g c k d T M m l w hk rfl rfl rfl rfl hlarge
  refine ⟨M, hM, ?_⟩
  change (w + 2) * 2 ^ (2*w + 6) *
      (((2 : ℕ) ^ (T*k)) ^ m * (2 ^ (c+1)) ^ (2*l) +
        m*d*((2 ^ (T*k)) ^ (2*m+M+1))) <
      (((2 ^ (T*k)) ^ m) * (2 ^ (c+1)) ^ l) ^ 2
  simp only [← Nat.pow_mul, ← Nat.pow_add]
  exact power_sum_bound _ _ _ _ _ _ _ _ hu hv h₁ h₂

/-- A uniform linear cap cannot survive the catalogue amplification step. -/
theorem numeric_impossible (g c W k₀ n₀ : ℕ) (P : ℕ → ℕ → Prop)
    (hk₀ : 8 * (g + 1) ≤ k₀) (hn₀ : 0 < n₀) (hp₀ : P k₀ n₀)
    (hcap : ∀ k n, 8*(g+1) ≤ k → 0 < n → P k n → k ≤ W*n)
    (hstep : ∀ k n, 8*(g+1) ≤ k → 0 < n → P k n →
      ∃ M j, 0 < M ∧ j < 8*(c+1)*M ∧
        P ((2*(8*(c+1)*M-j)+M)*k) (2*(8*(c+1)*M-j)*n)) : False := by
  let T := 8 * (c+1)
  let L := 2*T*n₀
  have hrun (i : ℕ) :
      ∃ k n, 8*(g+1) ≤ k ∧ 0 < n ∧ P k n ∧ (2*T+i)*n ≤ L*k := by
    induction i with
    | zero =>
      refine ⟨k₀, n₀, hk₀, hn₀, hp₀, ?_⟩
      rw [Nat.add_zero]
      exact Nat.le_mul_of_pos_right L (by omega)
    | succ i ih =>
      obtain ⟨k, n, hk, hn, hp, hb⟩ := ih
      obtain ⟨M, j, hM, hj, hp'⟩ := hstep k n hk hn hp
      let x := 2*(T*M - j)
      have hx : 0 < x := by dsimp [x, T]; omega
      have hsmall : x ≤ (2*T+i)*M := by
        calc
          _ ≤ 2*(T*M) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = 2*T*M := (Nat.mul_assoc _ _ _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have hcross : (2*T+i.succ)*x ≤ (x+M)*(2*T+i) := by
        linarith only [hsmall]
      refine ⟨(x+M)*k, x*n, hk.trans (Nat.le_mul_of_pos_left _ (by omega)),
        Nat.mul_pos hx hn, hp', ?_⟩
      calc
        _ = ((2*T+i.succ)*x)*n := (Nat.mul_assoc _ _ _).symm
        _ ≤ ((x+M)*(2*T+i))*n := Nat.mul_le_mul_right _ hcross
        _ = (x+M)*((2*T+i)*n) := Nat.mul_assoc _ _ _
        _ ≤ (x+M)*(L*k) := Nat.mul_le_mul_left _ hb
        _ = L*((x+M)*k) := by ring
  obtain ⟨k, n, hk, hn, hp, hb⟩ := hrun (L*W+1)
  have hu : (2*T+(L*W+1))*n ≤ (L*W)*n := by
    calc
      _ ≤ L*k := hb
      _ ≤ L*(W*n) := Nat.mul_le_mul_left _ (hcap k n hk hn hp)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  have hfalse := Nat.le_of_mul_le_mul_right hu hn
  omega

end LU
