module

public import CoreLayers
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Basic.Countable.Basic

@[expose] public section

-- Source module RealBin
section

/-!
# Equal real bins force a bounded matrix quotient

There is a fixed number of radial pieces on a wide dyadic shell.
Within each such piece, a row and a slope mesh of order 4^n suffice.
This keeps the full bin bound constant times 4^n.
-/

noncomputable section
namespace Route.Arch

open Claim.IV Return Matrix.SpecialLinearGroup

variable {x y : Mat} {n : ℕ}

def side (n : ℕ) : ℕ := 256*2^(2*n)

def radial (n : ℕ) (x : Mat) : ℤ := ⌊16*height x/2^n⌋

def angle (n : ℕ) (x : Mat) : ℤ := ⌊(side n:ℚ)*slope x⌋

def bin (n : ℕ) (x : Mat) : Idx × ℤ × ℤ := (row x,radial n x,angle n x)

theorem floor_close {a b : ℚ} (he : ⌊a⌋ = ⌊b⌋) : a ≤ b + 1 := by
  have h := Int.lt_floor_add_one a
  rw [he] at h
  exact h.le.trans (add_le_add_left (Int.floor_le b) _)

theorem radial_compare (hx : Wide n x) (he : radial n x = radial n y) :
    height y ≤ 3/2*height x := by
  have h : 16*height y/2^n ≤ 16*height x/2^n+1 := floor_close he.symm
  have h₁ := (div_le_iff₀ (by positivity : (0:ℚ) < 2^n)).mp h
  rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at h₁
  linarith only [hx.1,h₁]

theorem angle_close (he : angle n x = angle n y) :
    (side n:ℚ)*|slope x-slope y| ≤ 1 := by
  have h₁ : (side n:ℚ)*slope x ≤ (side n:ℚ)*slope y + 1 := floor_close he
  have h₂ : (side n:ℚ)*slope y ≤ (side n:ℚ)*slope x + 1 := floor_close he.symm
  rw [←abs_of_nonneg (Nat.cast_nonneg (side n) : (0:ℚ) ≤ _),←abs_mul,abs_le,
    mul_sub]
  constructor <;> linarith only [h₁,h₂]

theorem minor (x : Mat) (i j k : Idx) :
    |x.val i j*x.val (1-i) k - x.val (1-i) j*x.val i k| ≤ 1 := by
  have hd := x.property
  rw [Matrix.det_fin_two] at hd
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [abs_le] <;> constructor <;> nlinarith only [hd]

theorem residual (x : Mat) (k : Idx) :
    height x * |x.val (1-row x) k-slope x*x.val (row x) k| ≤ 1 := by
  have he := slope_mul x
  rw [←pivot x,←abs_mul,mul_sub,
    show x.val (row x) (col x) * (slope x * x.val (row x) k) =
      x.val (1-row x) (col x)*x.val (row x) k by rw [←he];ring]
  exact minor _ _ _ _

theorem cross (hx : Wide n x) (hy : Wide n y) (hr : row x = row y)
    (hd : radial n x = radial n y) (he : angle n x = angle n y) (s t : Idx) :
    |y.val (row x) s*x.val (1-row x) t - y.val (1-row x) s*x.val (row x) t| ≤ 4 := by
  have f {a b : Mat} (ha : Wide n a) (hd' : radial n a = radial n b)
      (i j k : Idx) : |b.val i j*(a.val (1-row a) k-slope a*a.val (row a) k)| ≤ 3/2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right
      ((entry_le b i j).trans (radial_compare ha hd')) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by norm_num) (residual a k)
  have h₁ := f hx hd (row x) s t
  have h₂ := f hy hd.symm (row x) t s
  rw [←hr] at h₂
  have h₃ : |y.val (row x) s*x.val (row x) t*(slope x-slope y)| ≤ 1 := by
    rw [abs_mul,abs_mul]
    have h : |y.val (row x) s| * |x.val (row x) t| ≤ (side n:ℚ) := by
      refine (mul_le_mul ((entry_le y _ _).trans hy.2) ((entry_le x _ _).trans hx.2)
        (abs_nonneg _) (by positivity)).trans ?_
      unfold side
      push_cast
      rw [pow_mul']
      ring_nf
      exact le_rfl
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (angle_close he)
  calc
    _ = |(y.val (row x) s*(x.val (1-row x) t-slope x*x.val (row x) t) -
          x.val (row x) t*(y.val (1-row x) s-slope y*y.val (row x) s)) +
          y.val (row x) s*x.val (row x) t*(slope x-slope y)| := by congr 1;ring
    _ ≤ _ := (abs_add_le _ _).trans
      ((add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃).trans (by norm_num))

theorem quotient_box (hx : Wide n x) (hy : Wide n y) (he : bin n x = bin n y) :
    Box (y⁻¹*x) := by
  obtain ⟨hr,hd,ha⟩ : row x = row y ∧ radial n x = radial n y ∧ angle n x = angle n y := by
    simpa only [bin,Prod.mk.injEq] using he
  intro i t
  have h₀ := abs_le.mp (cross hx hy hr hd ha 0 t)
  have h₁ := abs_le.mp (cross hx hy hr hd ha 1 t)
  rw [abs_le,coe_mul,coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  generalize row x = j at h₀ h₁
  fin_cases j <;> fin_cases i <;> norm_num at h₀ h₁ ⊢ <;> constructor <;> linarith

end Route.Arch
end
end

-- Source module RealMid
section

/-!
# Counting real midpoints in a row chart

For X and X Y⁻¹ in the same wide shell, the expanding directions of
the inverse matrices are confined by a row of Y. It suffices to use
the direction of a column containing the entry of largest modulus.
-/

noncomputable section
namespace Route.Arch

open Claim.IV Matrix.SpecialLinearGroup Finset

variable {x y z : Mat} {n m : ℕ}

theorem row_linear (z x : Mat) (i : Idx) :
    (z.val i (row x) + z.val i (1-row x)*slope x) * x.val (row x) (col x)
      = (z*x).val i (col x) := by
  rw [add_mul,mul_assoc (z.val i _),slope_mul,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  generalize row x = j
  fin_cases j <;> norm_num
  ring

theorem linear_small (hx : Wide n x) (hzx : Wide n (z*x)) (i : Idx) :
    |z.val i (row x) + z.val i (1-row x)*slope x| ≤ 128 := by
  apply le_of_mul_le_mul_right _ (height_pos x)
  rw [←pivot x,←abs_mul,row_linear,pivot]
  exact ((entry_le _ _ _).trans hzx.2).trans (by linarith only [hx.1])

theorem row_weight (hx : Wide n x) (hzx : Wide n (z*x)) :
    height z ≤ 128 + |z.val (row z) (1-row x)| := by
  have h := linear_small hx hzx (row z)
  have h₁ : |z.val (row z) (1-row x)*slope x| ≤ |z.val (row z) (1-row x)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (slope_le _)
  have h₂ : |z.val (row z) (row x)| ≤ 128 + |z.val (row z) (1-row x)| := by
    have hh := (abs_sub (z.val (row z) (row x) + z.val (row z) (1-row x)*slope x)
      (z.val (row z) (1-row x)*slope x)).trans (add_le_add h h₁)
    rwa [add_sub_cancel_right] at hh
  have cases : col z = row x ∨ col z = 1-row x := by
    generalize col z = i
    generalize row x = j
    fin_cases i <;> fin_cases j <;> decide
  rw [←pivot z]
  rcases cases with he|he
  · rwa [he]
  rw [he]
  exact le_add_of_nonneg_left (by norm_num)

theorem slope_range (hx : Wide n x) (hy : Wide n y)
    (hzx : Wide n (z*x)) (hzy : Wide n (z*y)) (hr : row x = row y) :
    height z * |slope x-slope y| ≤ 512 := by
  have h := linear_small hx hzx (row z)
  have h' := linear_small hy hzy (row z)
  rw [←hr] at h'
  have h₁ : |z.val (row z) (1-row x)| * |slope x-slope y| ≤ 128+128 := by
    have hh := (abs_sub _ _).trans (add_le_add h h')
    rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul] at hh
    exact hh
  have h₂ := (abs_sub _ _).trans (add_le_add (slope_le x) (slope_le y))
  refine (mul_le_mul_of_nonneg_right (row_weight hx hzx) (abs_nonneg _)).trans ?_
  rw [add_mul]
  linarith only [h₁,h₂]

theorem angle_diff (hx : Wide n x) (hy : Wide n y)
    (hzx : Wide n (z*x)) (hzy : Wide n (z*y)) (hr : row x = row y)
    (hm : (2:ℚ)^m ≤ height z) :
    angle n x - angle n y ≤ ((2:ℤ)^(2*n+17-m)+1) := by
  have hs : (2:ℚ)^m * |slope x-slope y| ≤ 512 :=
    (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans (slope_range hx hy hzx hzy hr)
  have ht : (side n:ℚ)*slope x - (side n:ℚ)*slope y ≤ (2:ℚ)^(2*n+17-m) := by
    rw [←mul_sub]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : (0:ℚ) ≤ side n)).trans ?_
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2^m by positivity)
    rw [mul_left_comm,←pow_add]
    calc
      _ ≤ (side n:ℚ)*512 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (2:ℚ)^(2*n+17) := by unfold side;push_cast;rw [pow_add];ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold angle
  have h : (⌊(side n:ℚ)*slope x⌋:ℚ) - ⌊(side n:ℚ)*slope y⌋ ≤ 2^(2*n+17-m)+1 := by
    linarith only [ht,Int.floor_le ((side n:ℚ)*slope x),
      Int.lt_floor_add_one ((side n:ℚ)*slope y)]
  exact_mod_cast h

abbrev Tag := Idx × ℤ × ℤ
def labels (K : ℕ) (M : ℤ := 256) : Finset Tag :=
  univ ×ˢ (Icc (0:ℤ) M ×ˢ Icc (-(K:ℤ)) K)

theorem labels_size {K : ℕ} (hK : 0 < K) : (labels K).card ≤ 1542*K := by
  rw [labels,card_product,card_product,card_univ,Fintype.card_fin,Int.card_Icc,Int.card_Icc]
  norm_num
  omega

theorem radial_mem (hx : Wide n x) : radial n x ∈ Icc (0:ℤ) 256 := by
  have hp := height_pos x
  apply mem_Icc.mpr
  refine ⟨Int.floor_nonneg.mpr (by positivity),?_⟩
  have hu : 16*height x/2^n ≤ (256:ℚ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hx.2]
  apply (Int.cast_le (R := ℚ)).mp
  rw [Int.cast_ofNat,radial]
  exact (Int.floor_le _).trans hu

def code : Tag → ℕ := (Countable.exists_injective_nat Tag).choose

theorem code_inj : Function.Injective code := (Countable.exists_injective_nat Tag).choose_spec

def bucket (n : ℕ) (x : Mat) : ℕ := code (bin n x)

def location (n : ℕ) (x : Mat) : ℕ := bucket n x⁻¹

theorem image_bound (S : Finset Mat) (u : Mat → ℕ)
    (K : ℕ) (f : Tag → ℕ) (M : ℤ)
    (h : ∀ x ∈ S, ∃ i : Idx, ∃ a ∈ Icc (0:ℤ) M,
      ∃ b ∈ Icc (-(K:ℤ)) K, f (i,a,b) = u x) :
    (S.image u).card ≤ (labels K M).card := by
  have he (T : Finset Tag) (hh : ∀ x ∈ S, ∃ y ∈ T, f y = u x) :
      (S.image u).card ≤ T.card := by
    have hsub : S.image u ⊆ T.image f :=
      image_subset_iff.mpr fun x hx => mem_image.mpr (hh x hx)
    exact (card_le_card hsub).trans card_image_le
  refine he (labels K M) ?_
  intro x hx
  obtain ⟨i,a,ha,b,hb,h₀⟩ := h x hx
  have hf (A B : Finset ℤ) (h₁ : a ∈ A) (h₂ : b ∈ B) :
      (i,a,b) ∈ (univ : Finset Idx) ×ˢ (A ×ˢ B) :=
    mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨h₁,h₂⟩⟩
  refine ⟨(i,a,b),?_,h₀⟩
  unfold labels
  exact hf (Icc (0:ℤ) M) (Icc (-(K:ℤ)) K) ha hb

theorem bucket_size (S : Finset Mat) (hs : ∀ x ∈ S, Wide n x) :
    (S.image (bucket n)).card ≤ 2^20*2^(2*n) := by
  refine (image_bound S (bucket n) (side n) code 256 ?_).trans
    ((labels_size (by unfold side;positivity)).trans ?_)
  · intro x hx
    refine ⟨row x,radial n x,radial_mem (hs _ hx),angle n x,?_,rfl⟩
    apply Return.floor_mem
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (side n))]
    exact mul_le_of_le_one_right (by positivity) (slope_le _)
  unfold side
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem midpoint (S : Finset Mat) (z : Mat)
    (hs : ∀ x ∈ S, Wide n x ∧ Wide n (x*z⁻¹)) (hm : (2:ℚ)^m ≤ height z) :
    (S.image (location n)).card ≤ 2^29*2^(2*n-m) := by
  classical
  have hh (x : Mat) (hx : x ∈ S) : Wide n x⁻¹ ∧ Wide n (z*x⁻¹) :=
    ⟨(hs x hx).1.inv,by simpa only [mul_inv_rev,inv_inv] using (hs x hx).2.inv⟩
  have centers (i : Idx) : ∃ a : ℤ, ∀ x ∈ S, row x⁻¹ = i →
      |angle n x⁻¹-a| ≤ (2:ℤ)^(2*n+17-m)+1 := by
    by_cases hi : ∃ y ∈ S, row y⁻¹ = i
    · obtain ⟨y,hy,rfl⟩ := hi
      refine ⟨angle n y⁻¹,fun x hx he => ?_⟩
      obtain ⟨hx',h₁⟩ := hh x hx
      obtain ⟨hy',h₂⟩ := hh y hy
      exact abs_le.mpr ⟨by linarith only [angle_diff hy' hx' h₂ h₁ he.symm hm],
        angle_diff hx' hy' h₁ h₂ he hm⟩
    exact ⟨0,fun x hx he => (hi ⟨x,hx,he⟩).elim⟩
  choose center hc using centers
  let K := 2^(2*n+17-m)+1
  let f : Tag → ℕ := fun t => code (t.1,t.2.1,t.2.2+center t.1)
  have h : (S.image (location n)).card ≤ (labels K).card := by
    refine image_bound S (location n) K f 256 ?_
    intro x hx
    let r := row x⁻¹
    refine ⟨r,radial n x⁻¹,radial_mem (hh x hx).1,angle n x⁻¹-center r,?_,?_⟩
    · apply mem_Icc.mpr
      apply abs_le.mp
      simpa only [K,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
        using hc r x hx rfl
    · simp only [f,sub_add_cancel,location,bucket,bin,r]
  have hk : K ≤ 2^18 * 2^(2*n-m) := by
    have h₁ : 2^(2*n+17-m) ≤ 2^17*2^(2*n-m) := by
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : 0 < 2^(2*n-m) := by positivity
    unfold K
    omega
  refine h.trans ((labels_size (by unfold K;positivity)).trans ?_)
  refine (Nat.mul_le_mul_left _ hk).trans ?_
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

end Route.Arch
end
end

-- Source module CoreGeometry
section

/-!
# Real shells and exact prime-power layers in the same group
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Arch Return Finset

variable {x y : Mat} {p n t D : ℕ} {G : Subgroup Mat}

theorem den_integral (hx : Clears 1 x) : ExactDen 1 x := by
  have eq := Nat.eq_one_of_dvd_one (((exact_den x).2 1).mp hx)
  rw [←eq]
  exact exact_den _

theorem exact_left (hx : ExactDen D x) (hy : Clears 1 y) : ExactDen D (x*y) := by
  simpa only [mul_one] using exact_mul hx (den_integral hy) (Nat.coprime_one_right _)

theorem exact_right (hx : Clears 1 x) (hy : ExactDen D y) : ExactDen D (x*y) := by
  simpa only [one_mul] using exact_mul (den_integral hx) hy (Nat.coprime_one_left _)

theorem exact_quot (hp : p.Prime) (hx : ExactDen (p^n) x) (hy : ExactDen (p^n) y) :
    ExactDen (p^Place.e p (y⁻¹*x)) (y⁻¹*x) := by
  have hd := clears_mul (clears_inv (clears_self hy)) (clears_self hx)
  rw [←pow_add] at hd
  obtain ⟨m,_,he⟩ := (Nat.dvd_prime_pow hp).mp (((exact_den _).2 _).mp hd)
  have h := exact_den (y⁻¹*x)
  rw [he] at h
  rwa [Place.e_shell hp h]

theorem integral_quot (hp : p.Prime) (hx : ExactDen (p^n) x) (hy : ExactDen (p^n) y)
    (he : Place.vertex p x = Place.vertex p y) : Clears 1 (y⁻¹*x) := by
  have h := clears_self (exact_quot hp hx hy)
  rwa [(Place.vertex_eq hp).mp he.symm,pow_zero] at h

theorem wide_shell (hx : Shell n x) : Wide n x := by
  constructor
  · linarith [hx.1,height_pos x]
  · have h := hx.2
    rw [pow_succ] at h
    linarith [height_pos x]

theorem left_data (hx : x ∈ mix (layer G p n) (band G t)) :
    x ∈ G ∧ ExactDen (p^n) x ∧ Wide t x := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mix.mp hx
  obtain ⟨h₁,h₂,h₃⟩ := mem_layer.mp ha
  obtain ⟨h₄,h₅,h₆⟩ := mem_band.mp hb
  exact ⟨G.mul_mem h₁ h₄,exact_left h₂ h₅,box_shell h₃ h₆⟩

theorem right_data (hx : x ∈ mix (band G t) (layer G p n)) :
    x ∈ G ∧ ExactDen (p^n) x ∧ Wide t x := by
  obtain ⟨b,hb,a,ha,rfl⟩ := mem_mix.mp hx
  obtain ⟨h₁,h₂,h₃⟩ := mem_layer.mp ha
  obtain ⟨h₄,h₅,h₆⟩ := mem_band.mp hb
  exact ⟨G.mul_mem h₄ h₁,exact_right h₅ h₂,shell_box h₃ h₆⟩

theorem left_quot (hp : p.Prime)
    (hx : x ∈ mix (layer G p n) (band G t)) (hy : y ∈ mix (layer G p n) (band G t))
    (he : bucket t x = bucket t y) : y⁻¹*x ∈ layer G p (Place.e p (y⁻¹*x)) := by
  obtain ⟨h₁,h₂,h₃⟩ := left_data hx
  obtain ⟨h₄,h₅,h₆⟩ := left_data hy
  exact mem_layer.mpr ⟨G.mul_mem (G.inv_mem h₄) h₁,exact_quot hp h₂ h₅,
    quotient_box h₃ h₆ (code_inj he)⟩

theorem right_quot (hp : p.Prime)
    (hx : x ∈ mix (band G n) (layer G p t)) (hy : y ∈ mix (band G n) (layer G p t))
    (he : Place.vertex p x = Place.vertex p y) : ∃ j ≤ 2*n+9, y⁻¹*x ∈ band G j := by
  obtain ⟨h₁,h₂,h₃⟩ := right_data hx
  obtain ⟨h₄,h₅,h₆⟩ := right_data hy
  exact band_of_height (G.mul_mem (G.inv_mem h₄) h₁) (integral_quot hp h₂ h₅ he)
    (wide_quot h₃ h₆)

theorem card_layer (G : Subgroup Mat) (hp : p.Prime) (n : ℕ) :
    (layer G p n).card ≤ (compact 32).card * (2*p^(2*n)) := by
  have h : ∀ x ∈ layer G p n, Place.e p x = n := fun _ hx =>
    Place.e_shell hp (mem_layer.mp hx).2.1
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Place.vertex_bound hp _ h))
  refine fiber_bound _ (Place.vertex p) _ (fun x y => x⁻¹*y) ?_ (fun _ _ _ _ => mul_left_cancel)
  intro x hx y hy he
  obtain ⟨_,h₁,h₂⟩ := mem_layer.mp hx
  obtain ⟨_,h₃,h₄⟩ := mem_layer.mp hy
  exact mem_compact.mpr ⟨integral_quot hp h₃ h₁ he.symm,low_mul (inv_box h₂) h₄⟩

theorem card_band (G : Subgroup Mat) (n : ℕ) :
    (band G n).card ≤ (compact 32).card * (2^20*2^(2*n)) := by
  have h : ∀ x ∈ band G n, Wide n x := fun _ hx => wide_shell (mem_band.mp hx).2.2
  refine le_trans ?_ (Nat.mul_le_mul_left _ (bucket_size _ h))
  refine fiber_bound _ (bucket n) _ (fun x y => x⁻¹*y) ?_ (fun _ _ _ _ => mul_left_cancel)
  intro x hx y hy he
  have hb := quotient_box (h y hy) (h x hx) (code_inj he.symm)
  exact mem_compact.mpr ⟨integral_mul (clears_inv (mem_band.mp hx).2.1) (mem_band.mp hy).2.1,
    (box_iff.mp hb).trans (by norm_num)⟩

end Route.Core
end
end

-- Source module PlaceDisks
section

/-!
# Two translated integral shells

The second shell forces the translating matrix into a bounded integral
shell. The real midpoint estimate bounds the number of occupied boxes,
and each box injects into a fixed finite set by taking quotients.
-/

noncomputable section
namespace Route.Core

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.Denominator Arch Finset
open scoped Classical

variable {G : Subgroup Mat} {g h : Mat} {n j : ℕ}

theorem two_shells (hh : h ∈ band G n) (hg : g*h ∈ band G n) :
    ∃ j ≤ 2*n+9, Shell j g := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_band.mp hh
  obtain ⟨h₄,h₅,h₆⟩ := mem_band.mp hg
  have hG : g ∈ G := by simpa using G.mul_mem h₄ (G.inv_mem h₁)
  have hc : Clears 1 g := by simpa using integral_mul h₅ (clears_inv h₂)
  have hb : height g ≤ 2^(2*n+9) := by
    simpa using wide_quot (wide_shell h₃).inv (wide_shell h₆).inv
  obtain ⟨j,hj,hm⟩ := band_of_height hG hc hb
  exact ⟨j,hj,(mem_band.mp hm).2.2⟩

theorem disk_midpoint (S : Finset Mat) (hs : ∀ h ∈ S, h ∈ band G n ∧ g*h ∈ band G n)
    (hj : (2:ℚ)^j ≤ height g) :
    S.card ≤ (compact 4).card * (2^29*2^(2*n-j)) := by
  have hw : ∀ h ∈ S, Wide n h := fun h hh => wide_shell (mem_band.mp (hs h hh).1).2.2
  have hc : ∀ h ∈ S, Clears 1 h := fun h hh => (mem_band.mp (hs h hh).1).2.1
  refine (fiber_bound S (bucket n) (compact 4) (fun x y => x⁻¹*y) ?_ ?_).trans ?_
  · intro x hx y hy he
    exact mem_compact.mpr ⟨integral_mul (clears_inv (hc x hx)) (hc y hy),
      box_iff.mp (quotient_box (hw y hy) (hw x hx) (code_inj he.symm))⟩
  · exact fun _ _ _ _ he => mul_left_cancel he
  apply Nat.mul_le_mul_left
  let T := S.image (fun h => h⁻¹)
  have ht : ∀ x ∈ T, Wide n x ∧ Wide n (x*g⁻¹) := by
    intro x hx
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hx
    exact ⟨(hw h hh).inv,by simpa only [mul_inv_rev] using
      (wide_shell (mem_band.mp (hs h hh).2).2.2).inv⟩
  refine (card_le_card ?_).trans (midpoint T g ht hj)
  intro i hi
  obtain ⟨h,hh,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨h⁻¹,mem_image_of_mem _ hh,by rw [location,inv_inv]⟩

theorem two_disks (G : Subgroup Mat) (n : ℕ) (g : Mat) :
    (((band G n).filter fun h => g*h ∈ band G n).card:ℝ) * (height g:ℝ) ≤
      (2:ℝ)^40 * (compact 4).card * 2^(2*n) := by
  let S := (band G n).filter fun h => g*h ∈ band G n
  have hs : ∀ h ∈ S, h ∈ band G n ∧ g*h ∈ band G n := fun _ h => mem_filter.mp h
  rcases S.eq_empty_or_nonempty with he|⟨h,hh⟩
  · change (S.card:ℝ) * _ ≤ _
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨j,hj,hj'⟩ := two_shells (hs h hh).1 (hs h hh).2
  have hu : (height g:ℝ) ≤ 2^(j+1) := by exact_mod_cast hj'.2.le
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
  suffices S.card*2^(j+1) ≤ 2^40 * (compact 4).card * 2^(2*n) by exact_mod_cast this
  refine (Nat.mul_le_mul_right _ (disk_midpoint S hs hj'.1)).trans ?_
  rw [mul_assoc,←pow_add,←pow_add,show (2:ℕ)^40*(compact 4).card =
    (compact 4).card*2^40 from mul_comm _ _,mul_assoc,←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

end Route.Core
end
end

-- Source module SpecSamples
section

/-! Samples, represented matrices and admissible left multipliers. -/

noncomputable section
namespace Route.Growth

open Arch Core Finset
open scoped Classical

def samples (G : Subgroup Mat) (A : Finset Mat) (n m : ℕ) :=
  Place.words A m ×ˢ band G n

def point (x : List Mat × Mat) : Mat := x.1.prod * x.2

def moves (G : Subgroup Mat) (A : Finset Mat) (n m : ℕ) (z : Mat) :=
  (samples G A n m).filter fun x => z * point x ∈ (samples G A n m).image point

end Route.Growth
end
end
