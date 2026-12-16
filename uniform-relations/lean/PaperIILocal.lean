module

public import PaperIIScore

@[expose] public section

/-!
# The local identity for the integral return probability in Paper II

The determinant budget h+en=2m is maintained at every primitive prefix.
A second letter consumed in a two-letter transition is averaged freely.
-/

namespace PaperII.Columns
open Finset Paths
open scoped Classical
noncomputable section

variable {P N m n e h : ℕ} {g : Block} {t : ℤ}

def corresponding (P N e : ℕ) (t : ℤ) (n : ℕ) : Prop :=
  ∀ h g m, Good P h g → h+e*n = 2*m →
    gain P N t m n g = W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ n h

theorem ordinary_sum (hp : P.Prime) (hN : e < N) (hg : Good P h g)
    (ht : Exact P e t) (hm : h+e*(n+1) = 2*m)
    (ih : corresponding P N e t n) (i : Fin (e+1)) :
    ∑ x ∈ layer P N g i.val, gain P N t m n (g.push t x) =
    (P:ℝ)^N * (step (1-(P:ℝ)⁻¹) h i *
      W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ n (h+e-2*i.val)) := by
  rw [← mul_assoc,← layer_weight hp hg hN i,mul_assoc]
  apply sum_gain_constant
  intro x hx
  obtain ⟨hx,hn⟩ := mem_layer hx
  have hr := hx.height hg
  obtain ⟨w,hw,hh⟩ := ordinary (Nat.prime_iff_prime_int.mp hp) ht hg (by omega) hx hn
  rw [Nat.mul_succ] at hm
  rw [hw,gain_scale hp (by omega),ih _ _ _ hh (by omega)]

theorem free_next (hp : P.Prime) (hg : Good P h g) (ht : Exact P e t)
    (hm : h+e*(n+1+1) = 2*m) (ih : corresponding P N e t n)
    {x : ℤ} (hx : Hit P (e+1) g x) :
    gain P N t m (n+1) (g.push t x) =
      (P:ℝ)^e * W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ n h := by
  have hn : (P:ℝ)^N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  apply mul_left_cancel₀ hn
  rw [gain_next hp]
  conv_rhs => rw [← Nat.cast_pow,← card_range (P^N)]
  rw [Nat.mul_succ,Nat.mul_succ] at hm
  apply sum_gain_constant
  intro y _
  obtain ⟨w,hw,hh⟩ := exceptional (Nat.prime_iff_prime_int.mp hp) ht hg hx y
  rw [hw,gain_scale hp (by omega),ih _ _ _ hh (by omega)]

theorem exceptional_sum (hp : P.Prime) (hN : e < N) (hg : Good P h g)
    (ht : Exact P e t) (hm : h+e*(n+1) = 2*m)
    (ih : ∀ k < n+1, corresponding P N e t k) :
    ∑ x ∈ hits P N g (e+1), gain P N t m n (g.push t x) =
      (P:ℝ)^N * (if n = 0 then 0 else if e < h then
        (P:ℝ)⁻¹ * W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ (n-1) h else 0) := by
  cases n with
  | zero =>
    rw [ite_eq_left rfl,mul_zero]
    rw [Nat.mul_one] at hm
    exact sum_eq_zero fun _ hx => gain_base hp hg ht hm (mem_filter.mp hx).2
  | succ n =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    rw [← show (if e < h then (P:ℝ)^N*(P:ℝ)⁻¹ else 0) *
        W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ n h =
        (P:ℝ)^N * (if e < h then (P:ℝ)⁻¹ * W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ n h else 0)
        by split <;> ring,← tail_weight hp hg hN,mul_assoc]
    exact sum_gain_constant _ _ _ fun x hx =>
      free_next hp hg ht hm (ih n (by omega)) (mem_filter.mp hx).2

theorem corresponds (hp : P.Prime) (hN : e < N) (ht : Exact P e t) (n : ℕ) :
    corresponding P N e t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h g m hg hm
    cases n with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at hm
      exact gain_zero hg hm
    | succ n =>
      have hn : (P:ℝ)^N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      apply mul_left_cancel₀ hn
      rw [gain_next hp,recurrence,decompose P N g _ e,mul_add,Finset.mul_sum]
      exact congrArg₂ (· + ·)
        (sum_congr rfl fun i _ => ordinary_sum hp hN hg ht hm (ih n (by omega)) i)
        (exceptional_sum hp hN hg ht hm ih)

theorem local_identity (hp : P.Prime) (he : 0 < e) (ht : Exact P e t)
    {M : ℕ} (hM : 2 ≤ M) :
    (P:ℝ)^(e*M) * prob (P^(e*M)) (P^(e*M)) t (2*M) idBlock =
    W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ (2*M) 0 := by
  have hN : e < e*M := by nlinarith
  exact corresponds hp hN ht _ _ _ _ (initial (Nat.prime_iff_prime_int.mp hp)) (by ring)

end
end PaperII.Columns
