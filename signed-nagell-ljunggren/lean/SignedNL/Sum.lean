import SignedNL.Height
import SignedNL.Orders

/-! Passage from finitely many normalized local scores to the height
estimate. No factorization coprimality between N and D is assumed. -/
namespace SignedNL
open Real
noncomputable section

def Mode.charge (s : Mode) (p : ℕ) : ℝ :=
  (if p=2 then s.a.e2 else 0) + (if p=3 then s.a.e3 else 0)

def Mode.demand (s : Mode) (x : ℤ) (n p : ℕ) : ℝ :=
  s.g * (N x n).factorization p + s.a.r * (D x).factorization p -
  s.a.W * deficit n * x.natAbs.factorization p

def PricedComparison : Prop :=
  ∀ (s : Mode) (x : ℤ) (n : ℕ), 10000 ≤ x.natAbs → s.length n → Full s.k (N x n) →
    ∃ gain : ℕ → ℝ,
      (∑ p ∈ support x n, gain p * log p) ≤ archCost x n + s.a.ceiling ∧
      ∀ p ∈ support x n, s.demand x n p - s.charge p ≤ gain p

theorem charge_sum (s : Mode) (x : ℤ) (n : ℕ) :
    ∑ p ∈ support x n, s.charge p * log p = s.a.e2*log 2 + s.a.e3*log 3 := by
  have ht : 2 ∈ support x n := by simp [support]
  have hr : 3 ∈ support x n := by simp [support]
  simp only [Mode.charge,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
  simp [ht,hr]

theorem demand_sum (s : Mode) {x : ℤ} {n : ℕ} (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) :
    ∑ p ∈ support x n, s.demand x n p * log p =
    s.g*log (B x n : ℝ) - (s.g-s.a.r)*log (D x : ℝ) - s.a.W*deficit n*L x := by
  have ht := N_pos hx hn
  have hd := D_pos hx
  have hu : 0 < x.natAbs := by omega
  have h1 := order_log (x:=x) (n:=n) ht (by intro p hp; simp [support,hp])
  have h2 := order_log (x:=x) (n:=n) hd (by intro p hp; simp [support,hp])
  have h3 := order_log (x:=x) (n:=n) hu (by intro p hp; simp [support,hp])
  simp only [Mode.demand,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,h1,h2,h3]
  rw [B_factor,Nat.cast_mul,log_mul (by positivity) (by positivity),L]
  ring

theorem summed_of_priced (h : PricedComparison) : SummedBound := by
  intro s x n hx hn hf
  obtain ⟨gain,globalBound,localBound⟩ := h s x n hx hn hf
  have hs : ∑ p ∈ support x n, (s.demand x n p-s.charge p)*log p ≤
      ∑ p ∈ support x n, gain p*log p := by
    refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right
      (localBound p hp) (log_nonneg ?_))
    exact_mod_cast (support_prime hp).one_lt.le
  simp only [sub_mul,Finset.sum_sub_distrib,charge_sum,
    demand_sum s hx (Mode.admissible hn).1] at hs
  linarith only [hs,globalBound]
end
end SignedNL
