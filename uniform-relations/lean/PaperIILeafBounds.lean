module

public import PaperIIStops

@[expose] public section
/-! First crossing, overshoot, number of pairs and number of leaves. -/
namespace PaperII.Stop
open Finset
noncomputable section

variable {α : Type} [DecidableEq α] {S : Finset α} {c : α → ℝ}
  {n W C M : ℕ} {x β : ℝ} {l u v : List α} {a : α}

theorem reach (hc : ∀ a ∈ S, 2 ≤ c a) (hl : l ∈ leaves S c n x) (hx : x ≤ 2^n) :
    x ≤ value c l := by
  induction n generalizing x l with
  | zero =>
    simp [leaves] at hl
    simpa [hl] using hx
  | succ n ih =>
    cases l with
    | nil => rw [nil_value]; exact leaves_nil.mp hl
    | cons a l =>
      obtain ⟨_,ha,hl⟩ := leaves_cons.mp hl
      have hpos : 0 < c a := lt_of_lt_of_le (by norm_num) (hc a ha)
      rw [cons_value,mul_comm,← div_le_iff₀ hpos]
      apply ih hl
      rw [div_le_iff₀ hpos]
      rw [pow_succ] at hx
      exact hx.trans (mul_le_mul_of_nonneg_left (hc a ha) (by positivity))

theorem before_last (hc : ∀ a ∈ S, 0 < c a) (hl : l ∈ leaves S c n x)
    (hne : l ≠ []) : ∃ u a, l = u++[a] ∧ value c u < x := by
  induction n generalizing x l with
  | zero => simp [leaves,hne] at hl
  | succ n ih =>
    cases l with
    | nil => contradiction
    | cons a l =>
      obtain ⟨hx,ha,hl⟩ := leaves_cons.mp hl
      by_cases he : l = []
      · exact ⟨[],a,by simp [he],by simpa using hx⟩
      obtain ⟨u,b,hu,hb⟩ := ih hl he
      refine ⟨a::u,b,by simp [hu],?_⟩
      rw [cons_value,mul_comm]
      exact (lt_div_iff₀ (hc a ha)).mp hb

omit [DecidableEq α] in
theorem min_value (hc : ∀ a ∈ S, (2:ℝ)^(2*M) ≤ c a) (hl : ∀ a ∈ l, a ∈ S) :
    (2:ℝ)^(2*M*l.length) ≤ value c l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp hl
    rw [cons_value,List.length_cons,Nat.mul_succ,pow_add,mul_comm]
    exact mul_le_mul (hc a ha) (ih hl) (by positivity)
      (le_trans (by positivity) (hc a ha))

theorem leaf_cost (hW : 0 < W) (hM : 0 < M)
    (hlo : ∀ a ∈ S, (2:ℝ)^(2*M) ≤ c a) (hhi : ∀ a ∈ S, c a ≤ (2:ℝ)^C)
    (hl : l ∈ leaves S c W (2^W)) :
    (2:ℝ)^W ≤ value c l ∧ value c l < 2^(W+C) ∧ 2*M*l.length < W+2*M := by
  have hc (a) (ha : a ∈ S) : 2 ≤ c a :=
    le_trans (le_self_pow₀ (by norm_num) (by omega : 2*M ≠ 0)) (hlo a ha)
  have he := reach hc hl le_rfl
  refine ⟨he,?_⟩
  have hn : l ≠ [] := by
    intro h
    rw [h,nil_value] at he
    exact (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hW.ne').not_ge he
  obtain ⟨u,a,rfl,hu⟩ := before_last (fun i hi => lt_of_lt_of_le (by norm_num) (hc i hi)) hl hn
  have ha := letters hl a (by simp)
  have ht := min_value hlo (l := u) (fun i hi => letters hl i (List.mem_append_left _ hi))
  have hl' : 2*M*u.length < W :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (ht.trans_lt hu)
  constructor
  · rw [append_value,cons_value,nil_value,mul_one,pow_add]
    have hp : 0 < c a := lt_of_lt_of_le (by norm_num) (hc a ha)
    exact (mul_lt_mul_of_pos_right hu hp).trans_le
      (mul_le_mul_of_nonneg_left (hhi a ha) (by positivity))
  rw [List.length_append,List.length_singleton,Nat.mul_succ]
  omega

theorem leaf_number (hβ : 0 ≤ β) (hc : ∀ a ∈ S, 2 ≤ c a)
    (hs : 1 ≤ ∑ a ∈ S, (c a)^(-1-β)) (W : ℕ) :
    ((2:ℝ)^W)^(1+β) ≤ (#(leaves S c W (2^W)):ℝ) := by
  have h := mass (fun a ha => lt_of_lt_of_le (by norm_num) (hc a ha)) hs W (2^W)
  apply le_trans (le_mul_of_one_le_right (by positivity) h)
  rw [Finset.mul_sum]
  conv_rhs => rw [← mul_one (#(leaves S c W (2^W)):ℝ),← nsmul_eq_mul,← Finset.sum_const]
  apply sum_le_sum
  intro l hl
  have hr := reach hc hl le_rfl
  have hp : 0 < value c l := lt_of_lt_of_le (by positivity) hr
  rw [show -1-β = -(1+β) by ring,Real.rpow_neg hp.le,← div_eq_mul_inv]
  exact div_le_one_of_le₀ (Real.rpow_le_rpow (by positivity) hr (by linarith)) (by positivity)

end
end PaperII.Stop
