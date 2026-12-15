module

public import SpecLattice
public import PlaceMoment
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

-- Source module SpecWords
section

/-! An exact word-count recurrence, with no freeness assumption. -/

noncomputable section
namespace Route.Spec

open Finset Arch Core Claim.Greenberg

variable {S : Finset integral} {n j k : ℕ} {z : integral}

abbrev Words (S : Finset integral) (k : ℕ) := Fin k → S

def endpoint (S : Finset integral) : (k : ℕ) → Words S k → integral
  | 0, _ => 1
  | k+1, w => endpoint S k (fun i => w i.succ) * (w 0).val

theorem endpoint_cons (x : S) (w : Words S k) :
    endpoint S (k+1) (Fin.cons x w) = endpoint S k w * x.val := by
  simp only [endpoint,Fin.cons_zero,Fin.cons_succ]

theorem endpoint_height (hs : ∀ x ∈ S, Shell n x.val)
    (k : ℕ) (w : Words S k) :
    height (endpoint S k w).val ≤ (2:ℚ)^(k*(n+2)) := by
  induction k with
  | zero =>
    simp [endpoint,height]
  | succ k ih =>
    rw [endpoint,Subgroup.coe_mul]
    refine (height_mul _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (ih _) (by norm_num))
      (hs (w 0).val (w 0).property).2.le (height_nonneg _) (by positivity)).trans_eq ?_
    rw [Nat.succ_mul,pow_add (2:ℚ) (k*(n+2)) (n+2),pow_succ (2:ℚ) (n+1)]
    ring

def wordMass (S : Finset integral) (k : ℕ) (z : integral) : ℝ := by
  classical
  exact ∑ w : Words S k, if endpoint S k w = z then 1 else 0

theorem wordMass_nonneg (S : Finset integral) (k : ℕ) (z : integral) :
    0 ≤ wordMass S k z := by
  unfold wordMass
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem wordMass_succ (S : Finset integral) (k : ℕ) (z : integral) :
    wordMass S (k+1) z = ∑ x ∈ S, wordMass S k (z*x⁻¹) := by
  classical
  let e := Fin.consEquiv (n:=k) (fun _ => ↥S)
  unfold wordMass
  rw [←Equiv.sum_comp e,Fintype.sum_prod_type,←sum_attach S]
  change (∑ a : S, ∑ w : Words S k,
    if endpoint S (k+1) (Fin.cons a w) = z then (1:ℝ) else 0) = _
  simp only [endpoint_cons,eq_mul_inv_iff_mul_eq]
  rfl

theorem wordMass_height (hs : ∀ x ∈ S, Shell n x.val)
    (k : ℕ) (z : integral) (hj : Shell j z.val) :
    wordMass S k z * 2^j ≤ (shellLoss n)^k * 2^(n*k) := by
  induction k generalizing j z with
  | zero =>
    classical
    by_cases he : (1:integral) = z
    · subst z
      have h : height (1:integral).val = 1 := by simp [height]
      have ht : (2:ℚ)^j ≤ 2^0 := by simpa only [h,pow_zero] using hj.1
      have hj0 := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp ht
      have h0 : j = 0 := by omega
      simp [wordMass,endpoint,h0,Words]
    · simp [wordMass,endpoint,he]
  | succ k ih =>
    rw [wordMass_succ]
    have hu := shellLoss_nonneg n
    refine (shell_step hs hj (by positivity : 0 ≤ shellLoss n ^ k * 2^(n*k))
      (wordMass S k) (wordMass_nonneg S k) (fun _ x hx => ih x hx)).trans_eq ?_
    rw [Nat.mul_succ,pow_add,pow_succ]
    ring

end Route.Spec
end
end

-- Source module SpecLevelSum
section

/-! Geometric summation for a single congruence class. -/

noncomputable section
namespace Route.Spec

open Finset Arch Core Claim.Greenberg LU.Arithmetic.Greenberg

variable {T : Finset integral} {H j m : ℕ} {B : ℝ}

theorem geom_uniform (I : Finset ℕ) {L : ℝ} (hl : 0 ≤ L)
    (hi : ∀ j ∈ I, (2:ℝ)^j ≤ L) : ∑ j ∈ I, (2:ℝ)^j ≤ 2*L := by
  rcases I.eq_empty_or_nonempty with he | hn
  · rw [he,sum_empty]
    positivity
  let t := I.max' hn
  have ht : I ⊆ range (t+1) := fun i h =>
    mem_range.mpr (Nat.lt_succ_of_le (I.le_max' _ h))
  have hg (n : ℕ) : ∑ j ∈ range (n+1), (2:ℝ)^j ≤ 2*2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith only [ih]
  exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)).trans
    ((hg t).trans (mul_le_mul_of_nonneg_left (hi t (I.max'_mem hn)) (by norm_num)))

theorem level_sum {P : integral → ℝ} (hp : ∀ x ∈ T, P x * 2^j ≤ B)
    (hs : ∀ x ∈ T, Shell j x.val) (hb : 0 ≤ B)
    (hm : ∀ x ∈ T, ∀ y ∈ T, Place.reduce H x = Place.reduce H y)
    (hH : H ≠ 0) (hr : H^15 ≤ 2^(j+1)) :
    (∑ x ∈ T, P x) * (H:ℝ)^3 ≤ (4*latticeConstant*B)*2^j := by
  have hf : ∀ x ∈ T, x.val ∈ compact (2^(j+1)) := by
    intro x hx
    apply mem_compact.mpr
    exact ⟨Cartan.integral_iff.mp x.property,by push_cast;exact (hs x hx).2.le⟩
  have hc := lattice_reduction T hH hr hf hm
  push_cast at hc
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^j)
  calc
    _ = (∑ x ∈ T, P x * 2^j) * (H:ℝ)^3 := by rw [←sum_mul];ring
    _ ≤ (∑ _ ∈ T, B) * (H:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (sum_le_sum hp) (by positivity)
    _ = (T.card:ℝ) * (H:ℝ)^3 * B := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hb
    _ = _ := by rw [pow_succ];ring

theorem level_sum_all {P : integral → ℝ} (hp : ∀ x ∈ T, P x * 2^j ≤ B)
    (hs : ∀ x ∈ T, Shell j x.val) (hb : 0 ≤ B)
    (hm : ∀ x ∈ T, ∀ y ∈ T, Place.reduce H x = Place.reduce H y)
    (hH : H ≠ 0) :
    (∑ x ∈ T, P x) * (H:ℝ)^3 ≤
      (4*latticeConstant*B) * (2^j + (if 2^(j+1) < H^15 then (2:ℝ)^j else 0)*H^3) := by
  have hc := latticeConstant_nonneg
  split
  · have ht : ∀ x ∈ T, ∀ y ∈ T, Place.reduce 1 x = Place.reduce 1 y := by
      intro x _ y _
      exact Place.reduce_eq_iff.mpr (fun _ _ => Int.modEq_one)
    have he := level_sum hp hs hb ht Nat.one_ne_zero (by rw [one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [Nat.cast_one,one_pow,mul_one] at he
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (H:ℝ)^3)).trans ?_
    rw [mul_add,←mul_assoc]
    exact le_add_of_nonneg_left (by positivity)
  · rename_i h
    rw [zero_mul,add_zero]
    exact level_sum hp hs hb hm hH (le_of_not_gt h)

theorem level_ball {P : integral → ℝ} (hp : ∀ j, ∀ x ∈ T, Shell j x.val → P x * 2^j ≤ B)
    (hn : ∀ x, 0 ≤ P x) (hs : ∀ x ∈ T, height x.val ≤ 2^m) (hb : 0 ≤ B)
    (hm : ∀ x ∈ T, ∀ y ∈ T, Place.reduce H x = Place.reduce H y)
    (hH : H ≠ 0) (hbig : H^18 ≤ 2^m) :
    (∑ x ∈ T, P x) * (H:ℝ)^3 ≤ 16*latticeConstant*B*2^m := by
  classical
  let J := range (m+1)
  let F := fun j => T.filter fun x => Shell j x.val
  have ht : ∑ x ∈ T, P x ≤ ∑ j ∈ J, ∑ x ∈ F j, P x := by
    simp only [F,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    obtain ⟨j,hj⟩ := integral_shell x
    have hh := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp (hj.1.trans (hs x hx))
    have hu : j ∈ J := mem_range.mpr (Nat.lt_succ_of_le hh)
    refine le_trans ?_ (single_le_sum (f:=fun j =>
      if Shell j x.val then P x else 0) ?_ hu)
    · rw [ite_eq_left hj]
    · intro i _
      split
      · exact hn _
      · exact le_rfl
  have hlarge : ∑ j ∈ J, (2:ℝ)^j ≤ 2*2^m :=
    geom_uniform _ (by positivity) (fun _ hj => pow_le_pow_right₀ (by norm_num)
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  have hsmall : (∑ j ∈ J, if 2^(j+1) < H^15 then (2:ℝ)^j else 0) * (H:ℝ)^3 ≤ 2*2^m := by
    rw [←sum_filter]
    have he : ∑ j ∈ J.filter (fun j => 2^(j+1) < H^15), (2:ℝ)^j ≤ 2*(H:ℝ)^15 := by
      apply geom_uniform _ (by positivity)
      intro j hj
      have h : 2^j ≤ H^15 := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_succ j)).trans (mem_filter.mp hj).2.le
      exact_mod_cast h
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (H:ℝ)^3)).trans ?_
    rw [mul_assoc,←pow_add]
    exact_mod_cast Nat.mul_le_mul_left 2 hbig
  have hc := latticeConstant_nonneg
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (H:ℝ)^3)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ J, (4*latticeConstant*B) *
        (2^j + (if 2^(j+1) < H^15 then (2:ℝ)^j else 0)*H^3) := by
      apply sum_le_sum
      intro j _
      exact level_sum_all (j:=j)
        (fun x hx => hp j x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
        (fun _ hx => (mem_filter.mp hx).2) hb
        (fun x hx y hy => hm x (mem_filter.mp hx).1 y (mem_filter.mp hy).1) hH
    _ = (4*latticeConstant*B) * ((∑ j ∈ J, (2:ℝ)^j) +
        (∑ j ∈ J, if 2^(j+1) < H^15 then (2:ℝ)^j else 0) * (H:ℝ)^3) := by
      rw [←mul_sum,sum_add_distrib,←sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hlarge hsmall)
      (by positivity : 0 ≤ 4*latticeConstant*B)
    _ = _ := by ring

end Route.Spec
end
end

-- Source module SpecWordResidue
section

/-! A single long convolution satisfies a uniform bound at every residue.
The radius of the final product, rather than a trace formula, controls
the conductor that can be handled by the small-modulus estimate. -/

noncomputable section
namespace Route.Spec

open Finset Arch Core Claim.Greenberg Place

variable {S : Finset integral} {H n k : ℕ}

def massMod (H : ℕ) (S : Finset integral) (k : ℕ) (g : SLMod H) : ℝ := by
  classical
  exact ∑ w : Words S k, if reduce H (endpoint S k w) = g then 1 else 0

theorem massMod_nonneg (H : ℕ) (S : Finset integral) (k : ℕ) (g : SLMod H) :
    0 ≤ massMod H S k g := by
  unfold massMod
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem massMod_formula (H : ℕ) (S : Finset integral) (k : ℕ) (g : SLMod H) :
    ∃ T : Finset integral,
      (∀ z ∈ T, ∃ w, endpoint S k w = z) ∧
      (∀ z ∈ T, reduce H z = g) ∧
      massMod H S k g = ∑ z ∈ T, wordMass S k z := by
  classical
  let T := (univ.image (endpoint S k)).filter (fun z => reduce H z = g)
  refine ⟨T,?_,fun _ hz => (mem_filter.mp hz).2,?_⟩
  · intro z hz
    obtain ⟨w,_,he⟩ := mem_image.mp (mem_filter.mp hz).1
    exact ⟨w,he⟩
  · simp only [wordMass,massMod,sum_boole,←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    congr 2
    ext w
    simp [T]

theorem massMod_bound (hs : ∀ x ∈ S, Shell n x.val) (hH : H ≠ 0)
    (hbig : H^18 ≤ 2^(n*k)) (g : SLMod H) :
    massMod H S k g * (H:ℝ)^3 ≤
      16*latticeConstant * (4*shellLoss n)^k * ((2:ℝ)^(2*n))^k := by
  obtain ⟨T,hsup,hg,he⟩ := massMod_formula H S k g
  have hh : H^18 ≤ 2^(k*(n+2)) := hbig.trans (Nat.pow_le_pow_right (by decide)
    (by rw [Nat.mul_comm n k];exact Nat.mul_le_mul_left k (by omega)))
  have hu : ∀ z ∈ T, height z.val ≤ (2:ℚ)^(k*(n+2)) := by
    intro z hz
    obtain ⟨w,rfl⟩ := hsup z hz
    exact endpoint_height hs k w
  rw [he]
  have hp := shellLoss_nonneg n
  refine (level_ball (P:=wordMass S k) (fun _ x _ hx => wordMass_height hs k x hx)
    (wordMass_nonneg S k) hu (by positivity)
    (fun x hx y hy => (hg x hx).trans (hg y hy).symm) hH hh).trans_eq ?_
  rw [Nat.mul_add, Nat.mul_comm k n,pow_add (2:ℝ) (n*k),Nat.mul_comm k 2,
    pow_mul (2:ℝ) 2 k,pow_mul (2:ℝ) n k,pow_mul (2:ℝ) 2 n,mul_pow]
  rw [show (2:ℝ)^2 = 4 by norm_num,show (4:ℝ)^n = 2^n*2^n by rw [←mul_pow]; norm_num, mul_pow]
  ring

theorem shell_card (hs : ∀ x ∈ S, Shell n x.val) :
    (S.card:ℝ) ≤ 4*latticeConstant * (2:ℝ)^(2*n) := by
  have ht : ∀ x ∈ S, x.val ∈ compact (2^(n+1)) := by
    intro x hx
    apply mem_compact.mpr
    exact ⟨LU.Arithmetic.Greenberg.Cartan.integral_iff.mp x.property,
      by push_cast;exact (hs x hx).2.le⟩
  have hm : ∀ x ∈ S, ∀ y ∈ S, reduce 1 x = reduce 1 y :=
    fun _ _ _ _ => reduce_eq_iff.mpr (fun _ _ => Int.modEq_one)
  have hc := lattice_reduction S Nat.one_ne_zero (by rw [one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity)) ht hm
  push_cast at hc
  rw [one_pow,mul_one] at hc
  refine hc.trans_eq ?_
  rw [pow_succ,two_mul,pow_add]
  ring

theorem massMod_total [Fintype (SLMod H)] (S : Finset integral) (k : ℕ) :
    ∑ g : SLMod H, massMod H S k g = (S.card:ℝ)^k := by
  classical
  unfold massMod
  rw [sum_comm]
  simp [Words]

theorem massMod_square [Fintype (SLMod H)] (hs : ∀ x ∈ S, Shell n x.val) (hH : H ≠ 0)
    (hbig : H^18 ≤ 2^(n*k)) :
    (∑ g : SLMod H, massMod H S k g ^ 2) * (H:ℝ)^3 ≤
      16*latticeConstant * (16*latticeConstant*shellLoss n)^k * ((2:ℝ)^(2*n))^(2*k) := by
  have hp := shellLoss_nonneg n
  have hC := latticeConstant_nonneg
  let B := 16*latticeConstant * (4*shellLoss n)^k * ((2:ℝ)^(2*n))^k
  calc
    _ ≤ ∑ g : SLMod H, massMod H S k g * B := by
      rw [sum_mul]
      apply sum_le_sum
      intro g _
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (massMod_bound hs hH hbig g)
        (massMod_nonneg _ _ _ _)
    _ = (S.card:ℝ)^k * B := by rw [←sum_mul,massMod_total]
    _ ≤ (4*latticeConstant * (2:ℝ)^(2*n))^k * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (shell_card hs) _)
        (by unfold B;positivity)
    _ = _ := by
      unfold B
      rw [mul_pow,show (16:ℝ)*latticeConstant*shellLoss n =
        4*latticeConstant*(4*shellLoss n) by ring,mul_pow (4*latticeConstant)]
      rw [two_mul k,pow_add]
      ring

end Route.Spec
end
end

-- Source module SpecTrace
section

/-! Recovering a restricted norm bound from a localized even trace.
The self-adjoint operator may act on an infinite-dimensional real space. -/

noncomputable section
namespace Route.Spec

open Finset
open scoped RealInnerProductSpace

theorem convex_ratio (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n)
    (hc : ∀ n, x (n+1)^2 ≤ x (n+2) * x n) (k : ℕ) :
    x k * x 1 ≤ x (k+1) * x 0 := by
  induction k with
  | zero => exact le_of_eq (mul_comm _ _)
  | succ k ih =>
    rcases (hx (k+1)).eq_or_lt with hz | hp
    · rw [←hz,zero_mul]
      exact mul_nonneg (hx _) (hx _)
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = x (k+1)^2 * x 1 := by ring
      _ ≤ x (k+2) * x k * x 1 := mul_le_mul_of_nonneg_right (hc k) (hx _)
      _ = x (k+2) * (x k * x 1) := by ring
      _ ≤ x (k+2) * (x (k+1)*x 0) := mul_le_mul_of_nonneg_left ih (hx _)
      _ = _ := by ring

theorem convex_moment (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n)
    (hc : ∀ n, x (n+1)^2 ≤ x (n+2) * x n) (k : ℕ) :
    x 0 * x 1 ^ k ≤ x k * x 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (x 0 * x 1^k) * x 1 := by ring
      _ ≤ (x k * x 0^k) * x 1 := mul_le_mul_of_nonneg_right ih (hx _)
      _ = (x k * x 1) * x 0^k := by ring
      _ ≤ (x (k+1)*x 0) * x 0^k :=
        mul_le_mul_of_nonneg_right (convex_ratio x hx hc k) (pow_nonneg (hx _) _)
      _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Module.End ℝ E}

theorem moment_grows (hA : A.IsSymmetric) (v : E) (k : ℕ) :
    ‖v‖ * ‖A v‖^k ≤ ‖(A^k) v‖ * ‖v‖^k := by
  let x := fun n : ℕ => ‖(A ^ n) v‖
  have hc (n : ℕ) : x (n+1)^2 ≤ x (n+2) * x n := by
    have h := real_inner_le_norm ((A^(n+2)) v) ((A^n) v)
    rw [pow_succ' A (n+1),Module.End.mul_apply,hA] at h
    rw [pow_succ' A n,Module.End.mul_apply] at h
    rw [real_inner_self_eq_norm_sq] at h
    simpa only [x,pow_succ',Module.End.mul_apply] using h
  have hh := convex_moment x (fun _ => norm_nonneg _) hc k
  simpa only [x,pow_zero,pow_one,Module.End.one_apply] using hh

theorem trace_entry (hA : A.IsSymmetric) (v : E) (k : ℕ) :
    ⟪(A^(2*k)) v,v⟫ = ‖(A^k) v‖^2 := by
  rw [two_mul,pow_add,Module.End.mul_apply,hA.pow k,real_inner_self_eq_norm_sq]

theorem linear_sum_sq {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ (∑ i ∈ s,c i^2) * ∑ i ∈ s, ‖v i‖^2 := by
  have ht := norm_sum_le s (fun i => c i • v i)
  simp only [norm_smul,Real.norm_eq_abs] at ht
  refine (pow_le_pow_left₀ (by positivity) ht 2).trans ?_
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq s (fun i => |c i|) (fun i => ‖v i‖)

theorem even_trace {ι : Type*} (hA : A.IsSymmetric) (k : ℕ) (s : Finset ι)
    (v : E) (c : ι → ℝ) (b : ι → E) (hv : v = ∑ i ∈ s, c i • b i)
    (hc : ∑ i ∈ s, c i ^ 2 = ‖v‖^2) (hne : v ≠ 0) :
    ‖A v‖^(2*k) ≤ (∑ i ∈ s, ⟪(A^(2*k)) (b i), b i⟫) * ‖v‖^(2*k) := by
  have h : ‖(A^k) v‖ ^ 2 ≤ ‖v‖^2 * ∑ i ∈ s, ‖(A^k) (b i)‖^2 := by
    rw [←hc]
    conv_lhs => rw [hv,map_sum]
    simp only [map_smul]
    exact linear_sum_sq s c (fun i => (A^k) (b i))
  simp only [trace_entry hA]
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hne) 2)
  calc
    _ = (‖v‖ * ‖A v‖ ^ k)^2 := by rw [mul_pow,←pow_mul,mul_comm k]
    _ ≤ (‖(A^k) v‖ * ‖v‖ ^ k)^2 :=
      pow_le_pow_left₀ (by positivity) (moment_grows hA v k) _
    _ = ‖(A^k) v‖^2 * ‖v‖^(2*k) := by rw [mul_pow,←pow_mul,mul_comm k]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖v‖^(2*k))
    _ = _ := by ring

end Route.Spec
end
end

-- Source module SpecLow
section

/-! Direct L¹-to-L∞ control of a shell at low conductor. -/

noncomputable section
namespace Route.Spec

open Finset Place Claim.Greenberg Arch Core LU.Arithmetic.Greenberg

theorem quotient_count (H : ℕ) [NeZero H] : Nat.card (SLMod H) ≤ H^3 := by
  rw [Nat.card_eq_fintype_card]
  exact card_SLMod_le H

variable {H n : ℕ} {S : Finset integral} [Fintype (SLMod H)]

theorem quotient_volume (hH : H ≠ 0) :
    (Fintype.card (SLMod H):ℝ) ≤ (H:ℝ)^3 := by
  let : NeZero H := ⟨hH⟩
  have hc : Fintype.card (SLMod H) ≤ H^3 := by
    rw [←Nat.card_eq_fintype_card]
    exact quotient_count H
  exact_mod_cast hc

theorem low_count (hs : ∀ x ∈ S, Shell n x.val) (hH : H ≠ 0)
    (hsmall : H^15 ≤ 2^n)
    (hm : ∀ x ∈ S, ∀ y ∈ S, reduce H x = reduce H y) :
    (Fintype.card (SLMod H):ℝ) * S.card ≤ 4*latticeConstant * (2:ℝ)^(2*n) := by
  have hu : H^15 ≤ 2^(n+1) := hsmall.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  have ht : ∀ x ∈ S, x.val ∈ compact (2^(n+1)) := by
    intro x hx
    exact mem_compact.mpr ⟨Cartan.integral_iff.mp x.property,
      by push_cast;exact (hs x hx).2.le⟩
  have hc := lattice_reduction S hH hu ht hm
  push_cast at hc
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (quotient_volume hH)
    (Nat.cast_nonneg (α:=ℝ) S.card)).trans (hc.trans_eq ?_)
  rw [pow_succ,two_mul,pow_add]
  ring

theorem low_point (hs : ∀ x ∈ S, Shell n x.val) (hH : H ≠ 0)
    (hsmall : H^15 ≤ 2^n) (f : SLMod H → ℂ) (x : SLMod H) :
    (Fintype.card (SLMod H):ℝ) * ‖evolution S f x‖ ≤
      4*latticeConstant * (2:ℝ)^(2*n) * mass1 f := by
  classical
  let u := fun a : integral => (reduce H a)⁻¹*x
  have hmap : (S : Set integral).MapsTo u (univ : Finset (SLMod H)) := fun _ _ => mem_univ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le S (fun a => f (u a)))
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (SLMod H)))).trans ?_
  rw [←sum_fiberwise_of_maps_to hmap,mul_sum,mass1,mul_sum]
  apply sum_le_sum
  intro y _
  let T := S.filter fun a => u a = y
  have he : ∑ a ∈ T, ‖f (u a)‖ = (T.card:ℝ)*‖f y‖ := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])
  have hm : ∀ a ∈ T, ∀ b ∈ T, reduce H a = reduce H b := by
    intro a ha b hb
    have ht : (reduce H a)⁻¹*x = (reduce H b)⁻¹*x :=
      (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact inv_injective (mul_right_cancel ht)
  change (Fintype.card (SLMod H):ℝ) * (∑ a ∈ T, ‖f (u a)‖) ≤ _
  rw [he,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (low_count (fun a ha => hs a (mem_filter.mp ha).1)
    hH hsmall hm) (norm_nonneg _)

theorem low_energy (hs : ∀ x ∈ S, Shell n x.val) (hH : H ≠ 0)
    (hsmall : H^15 ≤ 2^n) (f : SLMod H → ℂ) :
    (Fintype.card (SLMod H):ℝ) * mass2 (evolution S f) ≤
      (4*latticeConstant)^2 * ((2:ℝ)^(2*n))^2 * (mass1 f)^2 := by
  have hp : 0 < (Fintype.card (SLMod H):ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  unfold mass2
  rw [mul_sum,mul_sum]
  calc
    _ ≤ ∑ _ : SLMod H, (4*latticeConstant * (2:ℝ)^(2*n) * mass1 f)^2 := by
      refine sum_le_sum fun x _ => ?_
      rw [←mul_assoc,←sq,←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (low_point hs hH hsmall f x) _
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_pow,mul_pow]

end Route.Spec
end
end
