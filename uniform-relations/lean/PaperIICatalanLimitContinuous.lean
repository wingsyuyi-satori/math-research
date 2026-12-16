module

public import PaperIICatalanLimitBallot
public import PaperIILogSlow

@[expose] public section

namespace PaperII.CatalanLimit
noncomputable section


open Paths Columns Filter Topology

theorem walk_continuous {e : ℕ} (h : ℕ) (w : Walk e) :
    Continuous (fun x : ℝ => actual (1-x) x h w) := by
  induction w generalizing h with
  | nil =>
    simp only [actual]
    exact continuous_const
  | cons x w ih =>
    cases x with
    | none =>
      simp only [actual]
      by_cases he : e < h
      · simp only [ite_eq_left he]
        exact continuous_id.mul (ih h)
      simp only [ite_eq_right he]
      exact continuous_const
    | some i =>
      simp only [actual]
      apply Continuous.mul _ (ih _)
      unfold Paths.step
      split_ifs <;> fun_prop

theorem continuous (e n h : ℕ) :
    Continuous (fun x : ℝ => Paths.W e (1-x) x n h) :=
  continuous_finsetSum _ (fun w _ => walk_continuous h w)

theorem sequence (m : ℕ) :
    Tendsto (fun p : ℕ => localW p 1 m) atTop (𝓝 (walks (2*m) 0)) := by
  have hh := ((continuous 1 (2*m) 0).tendsto 0).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  simpa only [Function.comp_def,Pi.inv_apply,sub_zero,walks,localW] using hh

theorem at_primes {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun p : ℕ => Dval p m) (atTop ⊓ 𝓟 {p | Nat.Prime p}) (𝓝 (walks (2*m) 0)) := by
  refine ((sequence m).mono_left inf_le_left).congr' ?_
  filter_upwards [show ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p | Nat.Prime p}, Nat.Prime p from
    (show ∀ᶠ p : ℕ in 𝓟 {p | Nat.Prime p}, Nat.Prime p from
      Filter.eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right] with p hp
  rw [product_formula hp.pos hm,hp.primeFactors,Finset.prod_singleton,hp.factorization_self]

end
end PaperII.CatalanLimit
