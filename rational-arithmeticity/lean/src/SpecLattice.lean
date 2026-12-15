module

public import SpecMobBudget
public import PlaceAction
public import Mathlib.Tactic.FinCases

@[expose] public section

-- Source module SpecLatticePivot
section

/-! Pivot coordinates for the integral lattice inside SL₂(ℚ). -/

noncomputable section
namespace Route.Spec

open Claim.Greenberg Core Arch Finset

variable {x y : Mat} {R H : ℕ} {i j : Idx} {c : ℤ}

def entryZ (x : Mat) (i j : Idx) : ℤ := coordinates 1 x (i,j)
def pivotZ (x : Mat) : ℤ := entryZ x (row x) (col x)
def parity (i j : Idx) : ℤ := if i = j then -1 else 1
def sideA (i j : Idx) (x : Mat) : ℤ := entryZ x (1-i) j
def sideB (i j : Idx) (x : Mat) : ℤ := parity i j * entryZ x (1-i) (1-j)
def sideD (i j : Idx) (x : Mat) : ℤ := parity i j * entryZ x i (1-j)

theorem entryZ_eq (hx : x ∈ compact R) (i j : Idx) : (entryZ x i j:ℚ) = x.val i j := by
  simpa only [entryZ,Nat.cast_one,one_mul] using coordinates_eq (mem_compact.mp hx).1 i j

theorem pivotZ_height (hx : x ∈ compact R) : (|pivotZ x|:ℤ) = (height x:ℚ) := by
  rw [Int.cast_abs,pivotZ,entryZ_eq hx,pivot]

theorem pivotZ_nonzero (hx : x ∈ compact R) : pivotZ x ≠ 0 := by
  intro hz
  have hp := pivotZ_height hx
  rw [hz,abs_zero,Int.cast_zero] at hp
  exact (height_pos x).ne hp

theorem pivotZ_bound (hx : x ∈ compact R) : |pivotZ x| ≤ R := by
  have h := (pivotZ_height hx).trans_le (mem_compact.mp hx).2
  exact_mod_cast h

theorem entryZ_bound (hx : x ∈ compact R) (i j : Idx) : |entryZ x i j| ≤ |pivotZ x| := by
  have h : ((|entryZ x i j|:ℤ):ℚ) ≤ ((|pivotZ x|:ℤ):ℚ) := by
    rw [Int.cast_abs,entryZ_eq hx,pivotZ_height hx]
    exact entry_le x _ _
  exact_mod_cast h

theorem detZ (hx : x ∈ compact R) :
    entryZ x 0 0 * entryZ x 1 1 - entryZ x 0 1 * entryZ x 1 0 = 1 := by
  have he := x.property
  rw [Matrix.det_fin_two] at he
  have h : (entryZ x 0 0:ℚ) * entryZ x 1 1 - (entryZ x 0 1:ℚ) * entryZ x 1 0 = 1 := by
    rw [entryZ_eq hx,entryZ_eq hx,entryZ_eq hx,entryZ_eq hx]
    exact he
  exact_mod_cast h

theorem det_side (hx : x ∈ compact R) (i j : Idx) :
    sideA i j x * sideD i j x - sideB i j x * entryZ x i j = 1 := by
  have he := detZ hx
  fin_cases i <;> fin_cases j <;>
    norm_num [sideA,sideB,sideD,parity] <;> linear_combination he

theorem side_inj (hx : x ∈ compact R) (hy : y ∈ compact R)
    (hcx : entryZ x i j = c) (hcy : entryZ y i j = c) (hc : c ≠ 0)
    (ha : sideA i j x = sideA i j y) (hd : sideD i j x = sideD i j y) : x = y := by
  have hb : sideB i j x = sideB i j y := by
    have hdx := det_side hx i j
    have hdy := det_side hy i j
    rw [ha,hd,hcx] at hdx
    rw [hcy] at hdy
    exact mul_right_cancel₀ hc (sub_right_inj.mp (hdx.trans hdy.symm))
  have he := hcx.trans hcy.symm
  apply coordinates_inj Nat.one_pos (mem_compact.mp hx).1 (mem_compact.mp hy).1
  funext t
  obtain ⟨u,v⟩ := t
  have hs : parity i j ≠ 0 := by unfold parity;split <;> norm_num
  have hb' : entryZ x (1-i) (1-j) = entryZ y (1-i) (1-j) := mul_left_cancel₀ hs hb
  have hd' : entryZ x i (1-j) = entryZ y i (1-j) := mul_left_cancel₀ hs hd
  change entryZ x u v = entryZ y u v
  have hidx (a b : Idx) : b = a ∨ b = 1-a := by fin_cases a <;> fin_cases b <;> decide
  rcases hidx i u with rfl | rfl <;> rcases hidx j v with rfl | rfl
  · exact he
  · exact hd'
  · exact ha
  · exact hb'

theorem lattice_slice (S : Finset Mat) (hH : H ≠ 0) (hr : H^15 ≤ R)
    (hs : ∀ x ∈ S, x ∈ compact R)
    (hp : ∀ x ∈ S, row x = i ∧ col x = j ∧ pivotZ x = c)
    (hm : ∀ x ∈ S, ∀ y ∈ S, ∀ ij, coordinates 1 x ij ≡ coordinates 1 y ij [ZMOD H]) :
    (S.card:ℝ) * (H:ℝ)^2 ≤ sliceConstant * R := by
  rcases S.eq_empty_or_nonempty with hS | ⟨v,hv⟩
  · rw [hS,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg sliceConstant_nonneg (Nat.cast_nonneg R)
  have hvp := (hp v hv).2.2
  have hc : c ≠ 0 := hvp ▸ pivotZ_nonzero (hs v hv)
  have hq : c.natAbs ≤ R := by
    have h := pivotZ_bound (hs v hv)
    rw [hvp,←Int.natCast_natAbs] at h
    exact_mod_cast h
  have hfix (x : Mat) (hx : x ∈ S) : entryZ x i j = c := by
    obtain ⟨hi,hj,he⟩ := hp x hx
    rw [←hi,←hj]
    exact he
  refine mob_slice S (sideA i j) (sideB i j) (sideD i j) hc hH hq hr ?_ ?_ ?_ ?_
  · intro x hx
    have hu : |parity i j| = 1 := by unfold parity;split <;> norm_num
    rw [sideA,sideD,abs_mul,hu,one_mul,Int.natCast_natAbs,←(hp x hx).2.2]
    exact ⟨entryZ_bound (hs x hx) _ _,entryZ_bound (hs x hx) _ _⟩
  · intro x hx
    rw [←hfix x hx]
    exact det_side (hs x hx) i j
  · intro x hx y hy
    exact ⟨hm x hx y hy (1-i,j),(hm x hx y hy (1-i,1-j)).mul_left (parity i j),
      (hm x hx y hy (i,1-j)).mul_left (parity i j)⟩
  · intro x hx y hy
    exact side_inj (hs x hx) (hs y hy) (hfix x hx) (hfix y hy) hc

end Route.Spec
end
end

-- Source module SpecLattice
section

/-! The low conductor estimate on the integral matrix ball.
No support or square-freeness restriction on the congruence level is needed. -/

noncomputable section
namespace Route.Spec

open Claim.Greenberg Core Arch Finset

variable {R H : ℕ}

def latticeConstant : ℝ := 12 * sliceConstant

theorem latticeConstant_nonneg : 0 ≤ latticeConstant :=
  mul_nonneg (by norm_num) sliceConstant_nonneg

theorem lattice_bound (S : Finset Mat) (hH : H ≠ 0) (hr : H^15 ≤ R)
    (hs : ∀ x ∈ S, x ∈ compact R)
    (hm : ∀ x ∈ S, ∀ y ∈ S, ∀ ij, coordinates 1 x ij ≡ coordinates 1 y ij [ZMOD H]) :
    (S.card:ℝ) * (H:ℝ)^3 ≤ latticeConstant * (R:ℝ)^2 := by
  let T := (univ : Finset Idx) ×ˢ (univ : Finset Idx) ×ˢ Icc 1 (spanLength R H)
  let f : Mat → Idx × Idx × ℕ := fun x => (row x,col x,splitCode R H (pivotZ x))
  have hmap : (S : Set Mat).MapsTo f T := by
    intro x hx
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_univ _,splitCode_mem (pivotZ_bound (hs x hx)) H⟩⟩
  have hf (t : Idx × Idx × ℕ) :
      ((S.filter fun x => f x = t).card:ℝ) * (H:ℝ)^2 ≤ sliceConstant * R := by
    rcases (S.filter fun x => f x = t).eq_empty_or_nonempty with he | ⟨v,hv⟩
    · rw [he,card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg sliceConstant_nonneg (Nat.cast_nonneg R)
    obtain ⟨hv',rfl⟩ := mem_filter.mp hv
    refine lattice_slice (i:=row v) (j:=col v) (c:=pivotZ v) _ hH hr
      (fun x hx => hs x (mem_filter.mp hx).1) ?_ (fun x hx y hy =>
        hm x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    simp only [f,Prod.mk.injEq] at he
    refine ⟨he.1,he.2.1,splitCode_inj (pivotZ_bound (hs x hx'))
      (pivotZ_bound (hs v hv')) ?_ he.2.2⟩
    rw [pivotZ,he.1,he.2.1]
    exact hm x hx' v hv' (row v,col v)
  have hsize : (T.card:ℝ) * H ≤ 12 * (R:ℝ) := by
    have hu : H ≤ R := (Nat.le_self_pow (by decide : 15 ≠ 0) H).trans hr
    have he : T.card = 2*(2*spanLength R H) := by
      simp only [T,card_product,card_univ,Idx,Fintype.card_fin,Nat.card_Icc,Nat.add_sub_cancel]
    have hh : T.card * H ≤ 12 * R := by
      rw [he]
      nlinarith only [span_mul R H,hu]
    exact_mod_cast hh
  calc
    _ = (∑ t ∈ T, ((S.filter fun x => f x = t).card:ℝ) * (H:ℝ)^2) * H := by
      rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum,←sum_mul]
      ring
    _ ≤ (∑ _ ∈ T, sliceConstant * R) * H :=
      mul_le_mul_of_nonneg_right (sum_le_sum (fun t _ => hf t)) (Nat.cast_nonneg _)
    _ = (T.card:ℝ) * H * (sliceConstant * R) := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ (12*(R:ℝ)) * (sliceConstant * R) :=
      mul_le_mul_of_nonneg_right hsize (mul_nonneg sliceConstant_nonneg (Nat.cast_nonneg _))
    _ = _ := by unfold latticeConstant;ring

theorem compact_bound (R : ℕ) :
    ((compact R).card:ℝ) ≤ latticeConstant * (R:ℝ)^2 := by
  rcases R.eq_zero_or_pos with rfl | hp
  · have he : compact 0 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro x hx
      have hh := (mem_compact.mp hx).2
      rw [Nat.cast_zero] at hh
      exact (height_pos x).not_ge hh
    simp [he]
  simpa only [Nat.cast_one,one_pow,mul_one] using
    lattice_bound (compact R) Nat.one_ne_zero (by rw [one_pow]; exact hp) (fun _ h => h)
      (fun _ _ _ _ _ => Int.modEq_one)

theorem lattice_reduction (S : Finset integral) (hH : H ≠ 0) (hr : H^15 ≤ R)
    (hs : ∀ x ∈ S, x.val ∈ compact R)
    (hm : ∀ x ∈ S, ∀ y ∈ S, Place.reduce H x = Place.reduce H y) :
    (S.card:ℝ) * (H:ℝ)^3 ≤ latticeConstant * (R:ℝ)^2 := by
  classical
  rw [←card_image_of_injective S (Subtype.val_injective (p:=fun x => x ∈ integral))]
  apply lattice_bound _ hH hr
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hs a ha
  · intro x hx y hy ij
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact Place.reduce_eq_iff.mp (hm a ha b hb) ij.1 ij.2

end Route.Spec
end
end

-- Source module SpecCross
section

/-! Intersecting two unequal dyadic shells in the integral lattice.
Each occupied angular bin has bounded multiplicity. -/

noncomputable section
namespace Route.Spec

open Finset Arch Core Claim.Greenberg LU.Arithmetic.Greenberg

variable {x y z : Mat} {n k m : ℕ}

theorem shell_wide (hx : Shell n x) : Wide n x := by
  rw [Shell,pow_succ] at hx
  exact ⟨by linarith only [hx.1,height_pos x],by linarith only [hx.2,height_pos x]⟩

theorem shell_mul (hx : Shell n x) (hy : Shell k y) (hz : Shell m (x*y)) :
    m ≤ n+k+3 := by
  have hp : (2:ℚ)^m ≤ 2^(n+k+3) := by
    refine hz.1.trans ((height_mul _ _).trans ?_)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hx.2.le (by norm_num)) hy.2.le
      (height_nonneg y) (by positivity)).trans_eq ?_
    rw [pow_add,pow_add,pow_add,pow_add]
    ring
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp hp

theorem shell_triangle (hx : Shell n x) (hzx : Shell k (z*x)) (hz : Shell m z) :
    m ≤ n+k+3 ∧ k ≤ m+n+3 := by
  constructor
  · rw [add_comm n]
    exact shell_mul hzx hx.inv (by rw [mul_inv_cancel_right];exact hz)
  · exact shell_mul hz hx hzx

theorem shell_linear (hx : Shell n x) (hzx : Shell k (z*x)) (i : Idx) :
    (2:ℚ)^n * |z.val i (row x) + z.val i (1-row x)*slope x| ≤ 2*2^k := by
  refine (mul_le_mul_of_nonneg_right hx.1 (abs_nonneg _)).trans ?_
  rw [mul_comm,←pivot x,←abs_mul,row_linear]
  exact ((entry_le _ _ _).trans hzx.2.le).trans_eq (pow_succ' _ _)

theorem shell_row_weight (hx : Shell n x) (hzx : Shell k (z*x)) :
    (2:ℚ)^n * height z ≤ 2*2^k + 2^n * |z.val (row z) (1-row x)| := by
  have hl := shell_linear hx hzx (row z)
  have h₁ : |z.val (row z) (1-row x)*slope x| ≤ |z.val (row z) (1-row x)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (slope_le _)
  have hi : col z = row x ∨ col z = 1-row x := by
    generalize col z = i
    generalize row x = j
    fin_cases i <;> fin_cases j <;> decide
  rw [←pivot z]
  rcases hi with he | he
  · rw [he]
    have h := abs_sub (z.val (row z) (row x) + z.val (row z) (1-row x)*slope x)
      (z.val (row z) (1-row x)*slope x)
    rw [add_sub_cancel_right] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ 2^n)).trans ?_
    rw [mul_add]
    exact add_le_add hl (mul_le_mul_of_nonneg_left h₁ (by positivity))
  · rw [he]
    exact le_add_of_nonneg_left (by positivity)

theorem shell_slope (hx : Shell n x) (hy : Shell n y)
    (hzx : Shell k (z*x)) (hzy : Shell k (z*y)) (hr : row x = row y) :
    (2:ℚ)^n * height z * |slope x-slope y| ≤ 8*2^k := by
  have hl := shell_linear hx hzx (row z)
  have hl' := shell_linear hy hzy (row z)
  rw [←hr] at hl'
  have h₁ : (2:ℚ)^n * |z.val (row z) (1-row x)| * |slope x-slope y| ≤ 4*2^k := by
    have hh := mul_le_mul_of_nonneg_left
      (abs_sub (z.val (row z) (row x) + z.val (row z) (1-row x)*slope x)
        (z.val (row z) (row x) + z.val (row z) (1-row x)*slope y))
      (by positivity : (0:ℚ) ≤ 2^n)
    rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,←mul_assoc,mul_add] at hh
    linarith only [hh,hl,hl']
  have h₂ := (abs_sub _ _).trans (add_le_add (slope_le x) (slope_le y))
  refine (mul_le_mul_of_nonneg_right (shell_row_weight hx hzx) (abs_nonneg _)).trans ?_
  rw [add_mul]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℚ) ≤ 2^k)]

theorem shell_angle (hx : Shell n x) (hy : Shell n y)
    (hzx : Shell k (z*x)) (hzy : Shell k (z*y)) (hr : row x = row y) (hz : Shell m z) :
    angle n x - angle n y ≤ ((2:ℤ)^(n+k+11-m)+1) := by
  have hs : (2:ℚ)^n * 2^m * |slope x-slope y| ≤ 8*2^k :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz.1 (by positivity))
      (abs_nonneg _)).trans (shell_slope hx hy hzx hzy hr)
  have ht : (side n:ℚ)*slope x - (side n:ℚ)*slope y ≤ (2:ℚ)^(n+k+11-m) := by
    rw [←mul_sub]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : (0:ℚ) ≤ side n)).trans ?_
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2^m by positivity)
    calc
      _ = (256*(2:ℚ)^n) * (2^n*2^m*|slope x-slope y|) := by
        unfold side
        push_cast
        rw [two_mul,pow_add]
        ring
      _ ≤ (256*(2:ℚ)^n)*(8*2^k) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (2:ℚ)^(n+k+11) := by rw [pow_add,pow_add];ring
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold angle
  have h : (⌊(side n:ℚ)*slope x⌋:ℚ) - ⌊(side n:ℚ)*slope y⌋ ≤ 2^(n+k+11-m)+1 := by
    linarith only [ht,Int.floor_le ((side n:ℚ)*slope x),
      Int.lt_floor_add_one ((side n:ℚ)*slope y)]
  exact_mod_cast h

end Route.Spec
end
end

-- Source module SpecCrossCount
section

/-! Counting the admissible alphabet letters for each final height shell. -/

noncomputable section
namespace Route.Spec

open Finset Arch Core Claim.Greenberg LU.Arithmetic.Greenberg

variable {n k m : ℕ}

theorem shell_buckets (S : Finset Mat) (z : Mat)
    (hs : ∀ x ∈ S, Shell n x ∧ Shell k (z*x)) (hz : Shell m z) :
    (S.image (bucket n)).card * 2^m ≤ 2^23 * 2^n * 2^k := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨v,hv⟩
  · simp [hS]
  have h₀ := (shell_triangle (hs v hv).1 (hs v hv).2 hz).1
  have centers (i : Idx) : ∃ a : ℤ, ∀ x ∈ S, row x = i →
      |angle n x-a| ≤ (2:ℤ)^(n+k+11-m)+1 := by
    by_cases hi : ∃ y ∈ S, row y = i
    · obtain ⟨y,hy,rfl⟩ := hi
      refine ⟨angle n y,fun x hx he => ?_⟩
      obtain ⟨hx',h₁⟩ := hs x hx
      obtain ⟨hy',h₂⟩ := hs y hy
      exact abs_le.mpr ⟨by linarith only [shell_angle hy' hx' h₂ h₁ he.symm hz],
        shell_angle hx' hy' h₁ h₂ he hz⟩
    exact ⟨0,fun x hx he => (hi ⟨x,hx,he⟩).elim⟩
  choose center hc using centers
  let K := 2^(n+k+11-m)+1
  let f : Tag → ℕ := fun t => code (t.1,t.2.1,t.2.2+center t.1)
  have h : (S.image (bucket n)).card ≤ (labels K).card := by
    refine image_bound S (bucket n) K f 256 ?_
    intro x hx
    let r := row x
    refine ⟨r,radial n x,radial_mem (shell_wide (hs x hx).1),angle n x-center r,?_,?_⟩
    · apply mem_Icc.mpr
      apply abs_le.mp
      simpa only [K,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
        using hc r x hx rfl
    · simp only [f,sub_add_cancel,bucket,bin,r]
  have hk : K ≤ 2 * 2^(n+k+11-m) := by
    have h₂ : 0 < 2^(n+k+11-m) := by positivity
    unfold K
    omega
  have hb := h.trans ((labels_size (by unfold K;positivity)).trans (Nat.mul_le_mul_left _ hk))
  calc
    _ ≤ 1542*(2*2^(n+k+11-m))*2^m := Nat.mul_le_mul_right _ hb
    _ = (1542*2)*2^(n+k+11) := by
      rw [←mul_assoc 1542,mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
    _ ≤ (2^12)*2^(n+k+11) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [pow_add,pow_add];ring

theorem shell_bucket_fiber (S : Finset Mat)
    (hs : ∀ x ∈ S, x ∈ integral ∧ Shell n x) (b : ℕ)
    (hb : b ∈ S.image (bucket n)) :
    (S.filter fun x => bucket n x = b).card ≤ (compact 4).card := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply card_le_card_of_injOn (fun x : Mat => y⁻¹*x)
  · intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    have hq := quotient_box (shell_wide (hs x hx').2) (shell_wide (hs y hy).2)
      (code_inj he)
    exact mem_compact.mpr ⟨Cartan.integral_iff.mp
      (integral.mul_mem (integral.inv_mem (hs y hy).1) (hs x hx').1),
      by simpa only [Nat.cast_ofNat] using box_iff.mp hq⟩
  · intro x _ w _ he
    exact mul_left_cancel he

def shellConstant : ℝ := ((compact 4).card:ℝ) * 2^23

theorem shellConstant_nonneg : 0 ≤ shellConstant := by
  unfold shellConstant
  positivity

theorem shell_count (S : Finset Mat) (z : Mat)
    (hs : ∀ x ∈ S, x ∈ integral ∧ Shell n x ∧ Shell k (z*x)) (hz : Shell m z) :
    (S.card:ℝ) * 2^m ≤ shellConstant * 2^n * 2^k := by
  have hc := card_le_mul_card_image (f:=bucket n) S (compact 4).card
    (shell_bucket_fiber S (fun x hx => ⟨(hs x hx).1,(hs x hx).2.1⟩))
  have hi := shell_buckets S z (fun x hx => (hs x hx).2) hz
  unfold shellConstant
  have ht : S.card * 2^m ≤ (compact 4).card * 2^23 * 2^n * 2^k := by
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [mul_assoc (compact 4).card]
    exact (Nat.mul_le_mul_left _ hi).trans_eq (by ring)
  exact_mod_cast ht

end Route.Spec
end
end

-- Source module SpecShellStep
section

/-! The reciprocal-height weight is almost preserved by a full real shell. -/

noncomputable section
namespace Route.Spec

open Finset Arch Core Claim.Greenberg LU.Arithmetic.Greenberg

variable {S : Finset integral} {n j m : ℕ} {z : integral} {B : ℝ}

theorem integral_shell (x : integral) : ∃ j, Shell j x.val := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (height x.val) (by norm_num : (1:ℚ) < 2)
  obtain ⟨j,_,hj⟩ := band_of_height x.property (Cartan.integral_iff.mp x.property) hN.le
  exact ⟨j,(mem_band.mp hj).2.2⟩

theorem shell_count_inv (hs : ∀ x ∈ S, Shell n x.val ∧ Shell j (z*x⁻¹).val)
    (hz : Shell m z.val) :
    (S.card:ℝ) * 2^m ≤ shellConstant * 2^n * 2^j := by
  classical
  let f := fun x : integral => x.val⁻¹
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (inv_injective he)
  rw [←card_image_of_injective S hi]
  apply shell_count _ _ _ hz
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact ⟨integral.inv_mem x.property,(hs x hx).1.inv,(hs x hx).2⟩

theorem shell_sum (hs : ∀ x ∈ S, Shell n x.val ∧ Shell j (z*x⁻¹).val)
    (hz : Shell m z.val) (hB : 0 ≤ B) (P : integral → ℝ)
    (hp : ∀ x : integral, Shell j x.val → P x * 2^j ≤ B) :
    (∑ x ∈ S, P (z*x⁻¹)) * 2^m ≤ shellConstant * 2^n * B := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^j)
  calc
    _ = (∑ x ∈ S, P (z*x⁻¹) * 2^j) * 2^m := by rw [←sum_mul];ring
    _ ≤ (∑ _ ∈ S, B) * 2^m :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun x hx => hp _ (hs x hx).2) (by positivity)
    _ = (S.card:ℝ) * 2^m * B := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (shell_count_inv hs hz) hB
    _ = _ := by ring

def shellLoss (n : ℕ) : ℝ := (2*(n:ℝ)+7)*shellConstant

theorem shellLoss_nonneg (n : ℕ) : 0 ≤ shellLoss n :=
  mul_nonneg (by positivity) shellConstant_nonneg

theorem shell_step (hs : ∀ x ∈ S, Shell n x.val) (hz : Shell m z.val)
    (hB : 0 ≤ B) (P : integral → ℝ) (hn : ∀ x, 0 ≤ P x)
    (hp : ∀ j (x : integral), Shell j x.val → P x * 2^j ≤ B) :
    (∑ x ∈ S, P (z*x⁻¹)) * 2^m ≤ shellLoss n * 2^n * B := by
  classical
  let J := Icc (m-(n+3)) (m+n+3)
  let F := fun j => S.filter fun x => Shell j (z*x⁻¹).val
  have ht : ∑ x ∈ S, P (z*x⁻¹) ≤ ∑ j ∈ J, ∑ x ∈ F j, P (z*x⁻¹) := by
    simp only [F,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    obtain ⟨j,hj⟩ := integral_shell (z*x⁻¹)
    have hh := shell_triangle (z:=z.val) (hs x hx).inv hj hz
    have hm : j ∈ J := mem_Icc.mpr ⟨by omega,hh.2⟩
    refine le_trans ?_ (single_le_sum (f:=fun j =>
      if Shell j (z*x⁻¹).val then P (z*x⁻¹) else 0) ?_ hm)
    · rw [ite_eq_left hj]
    · intro i _
      split
      · exact hn _
      · exact le_rfl
  have hJ : (J.card:ℝ) ≤ 2*(n:ℝ)+7 := by
    have h : J.card ≤ 2*n+7 := by unfold J;rw [Nat.card_Icc];omega
    exact_mod_cast h
  have hC := shellConstant_nonneg
  refine (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^m)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _ ∈ J, shellConstant * 2^n * B := by
      apply sum_le_sum
      intro j _
      exact shell_sum (j:=j) (fun x hx => ⟨hs x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
        hz hB P (hp j)
    _ = (J.card:ℝ) * (shellConstant * 2^n * B) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ shellConstant * 2^n * B)
    _ = _ := by unfold shellLoss;ring

end Route.Spec
end
end
