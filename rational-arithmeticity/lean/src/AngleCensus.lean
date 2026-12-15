module

public import CoreRates

@[expose] public section

-- Source module AngleForm
section

/-!
# Angular fibers in rational coordinates

For an inverse product u x use the larger entry in the pivot row of u
as the modulus c. Holding c fixed, a small bin for d and a common
output slope force a small interval for a. All four matrix coordinates
remain rational until the final counting step.
-/

noncomputable section
namespace Route.Angular

open Claim.IV Claim.Greenberg Arch Return Matrix.SpecialLinearGroup

variable {x y z : Mat} {i k j : Idx} {n : ℕ}

def sign (i k : Idx) : ℤ := if i = k then -1 else 1

theorem sign_abs (i k : Idx) : |(sign i k:ℚ)| = 1 := by
  unfold sign
  split <;> norm_num

def a (i k : Idx) (u : Mat) := u.val (1-i) k
def b (i k : Idx) (u : Mat) := u.val (1-i) (1-k)
def c (i k : Idx) (u : Mat) := u.val i k
def d (i k : Idx) (u : Mat) := u.val i (1-k)

theorem determinant (i k : Idx) (u : Mat) :
    a i k u * d i k u - b i k u * c i k u = (sign i k:ℚ) := by
  have hd := u.property
  rw [Matrix.det_fin_two] at hd
  fin_cases i <;> fin_cases k <;> norm_num [sign,a,b,c,d] <;> linarith only [hd]

def pick (i : Idx) (u : Mat) : Idx :=
  if |u.val i 0| ≤ |u.val i 1| then 1 else 0

theorem pick_max (i : Idx) (u : Mat) : |d i (pick i u) u| ≤ |c i (pick i u) u| := by
  unfold c d pick
  split <;> norm_num <;> linarith

theorem modulus (i : Idx) {u : Mat} (h : Box u) :
    1 ≤ 8 * |c i (pick i u) u| := by
  let k := pick i u
  have hd := congrArg abs (determinant i k u)
  rw [sign_abs] at hd
  have h₁ := abs_sub (a i k u * d i k u) (b i k u * c i k u)
  rw [hd,abs_mul,abs_mul] at h₁
  have h₂ := mul_le_mul (h (1-i) k) (pick_max i u) (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right (h (1-i) (1-k)) (abs_nonneg (c i k u))
  change |a i k u| * |d i k u| ≤ 4 * |c i k u| at h₂
  change |b i k u| * |c i k u| ≤ 4 * |c i k u| at h₃
  change 1 ≤ 8 * |c i k u|
  linarith only [h₁,h₂,h₃]

theorem split_column (u x : Mat) (i k j : Idx) :
    (u*x).val i j = c i k u*x.val k j + d i k u*x.val (1-k) j ∧
    (u*x).val (1-i) j = a i k u*x.val k j + b i k u*x.val (1-k) j := by
  rw [coe_mul,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  fin_cases k <;> norm_num [a,b,c,d,add_comm]

def main (i j : Idx) (u x : Mat) := (u*x).val i j

def residual (i k : Idx) (u x : Mat) := a i k u-c i k u*slope (u*x)

theorem residual_main (u x : Mat) (k : Idx)
    (hi : row (u*x) = i) (hj : col (u*x) = j) :
    residual i k u x * main i j u x = (sign i k:ℚ)*x.val (1-k) j := by
  have hs := slope_mul (u*x)
  rw [hi,hj] at hs
  rw [residual,main,sub_mul,mul_assoc (c i k u),hs,←determinant i k u,
    (split_column u x i k j).1,(split_column u x i k j).2]
  ring

theorem main_large {u : Mat} (hx : Shell n x) (hu : Box u) (k : Idx)
    (hi : row (u*x) = i) (hj : col (u*x) = j) :
    |x.val (1-k) j| ≤ 16*|main i j u x| := by
  have h := pivot (u*x)
  rw [hi,hj] at h
  rw [main,h]
  have h₁ := hx.2
  rw [pow_succ] at h₁
  exact (entry_le _ _ _).trans (by linarith only [h₁,(box_shell hu hx).1])

theorem main_ne {u : Mat} (hi : row (u*x) = i) (hj : col (u*x) = j) :
    main i j u x ≠ 0 := by
  unfold main
  rw [←hi,←hj]
  exact pivot_ne _

theorem residual_diff {u v : Mat}
    (hx : Shell n x) (hu : Box u) (hv : Box v)
    (hi : row (u*x) = i) (hj : col (u*x) = j)
    (hi' : row (v*x) = i) (hj' : col (v*x) = j)
    (hc : c i k u = c i k v) :
    |residual i k u x - residual i k v x| ≤ 256 * |d i k u - d i k v| := by
  have hm : main i j v x-main i j u x = (d i k v-d i k u)*x.val (1-k) j := by
    rw [main,main,(split_column v x i k j).1,(split_column u x i k j).1,hc]
    ring
  have he : (residual i k u x - residual i k v x)*(main i j u x*main i j v x) =
      (sign i k:ℚ)*x.val (1-k) j*((d i k v-d i k u)*x.val (1-k) j) := by
    rw [←hm,sub_mul,←mul_assoc,residual_main _ _ _ hi hj,
      mul_left_comm (residual i k v x),residual_main _ _ _ hi' hj']
    ring
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (mul_ne_zero (main_ne hi hj) (main_ne hi' hj')))
  rw [←abs_mul,he,abs_mul,abs_mul,abs_mul,abs_mul,sign_abs,one_mul,
    abs_sub_comm (d i k v)]
  calc
    _ = |d i k u-d i k v| * (|x.val (1-k) j| * |x.val (1-k) j|) := by ring
    _ ≤ |d i k u-d i k v| * (16*|main i j u x| * (16*|main i j v x|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (main_large hx hu k hi hj)
        (main_large hx hv k hi' hj') (abs_nonneg _) (by positivity)) (abs_nonneg _)
    _ = _ := by ring

end Route.Angular
end
end

-- Source module AngleGrid
section

/-!
# A finite angular partition and the widths of the two coordinate ranges
-/

noncomputable section
namespace Route.Angular

open Claim.IV Claim.Greenberg Arch Return Finset

variable {x u v : Mat} {i k j : Idx} {n : ℕ} {z : ℤ}

abbrev Mark := Idx × Idx × Idx × ℤ

def grid (n : ℕ) (i k : Idx) (u : Mat) := ⌊(2:ℚ)^(2*n)*d i k u⌋

def mark (n : ℕ) (x u : Mat) : Mark :=
  let i := row (u*x)
  let k := pick i u
  (i,col (u*x),k,grid n i k u)

def marks (n : ℕ) : Finset Mark :=
  univ ×ˢ (univ ×ˢ (univ ×ˢ Icc (-(4*2^(2*n):ℤ)) (4*2^(2*n))))

theorem marks_card (n : ℕ) : (marks n).card ≤ 72*2^(2*n) := by
  rw [marks,card_product,card_product,card_product,Int.card_Icc]
  simp only [card_univ,Idx,Fintype.card_fin]
  have h : (2:ℤ)^(2*n) = ((2^(2*n):ℕ):ℤ) := by simp
  rw [h]
  have hp : 0 < (2:ℕ)^(2*n) := by positivity
  omega

theorem mark_mem (n : ℕ) (x : Mat) (hu : Box u) : mark n x u ∈ marks n := by
  let i := row (u*x)
  let k := pick i u
  have he : |(2:ℚ)^(2*n)*d i k u| ≤ ((4*2^(2*n):ℕ):ℚ) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℚ) < 2^(2*n))]
    push_cast
    exact (mul_le_mul_of_nonneg_left (hu i (1-k)) (by positivity)).trans_eq (mul_comm _ _)
  have hm := floor_mem he
  push_cast at hm
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
    mem_product.mpr ⟨mem_univ _,hm⟩⟩⟩

theorem mark_data (hm : mark n x u = (i,j,k,z)) :
    row (u*x) = i ∧ col (u*x) = j ∧ pick i u = k ∧ grid n i k u = z := by
  simp only [mark,Prod.mk.injEq] at hm
  obtain ⟨rfl,rfl,rfl,he⟩ := hm
  exact ⟨rfl,rfl,rfl,he⟩

theorem d_width (he : grid n i k u = grid n i k v) :
    (2:ℚ)^(2*n)*|d i k u-d i k v| ≤ 1 := by
  unfold grid at he
  have h := floor_close he
  have h' := floor_close he.symm
  rw [←abs_of_pos (by positivity : (0:ℚ) < 2^(2*n)),←abs_mul,mul_sub,abs_le]
  constructor <;> linarith only [h,h']

theorem slope_width (he : bucket n u = bucket n v) :
    (2:ℚ)^(2*n)*|slope u-slope v| ≤ 1 := by
  have h : angle n u = angle n v := (Prod.mk.inj (Prod.mk.inj (code_inj he)).2).2
  have hc := angle_close h
  unfold side at hc
  push_cast at hc
  linarith only [hc]

theorem a_width (hx : Shell n x) (hu : Box u) (hv : Box v)
    (hm : mark n x u = (i,j,k,z)) (hm' : mark n x v = (i,j,k,z))
    (he : bucket n (u*x) = bucket n (v*x)) (hc : c i k u = c i k v) :
    (2:ℚ)^(2*n)*|a i k u-a i k v| ≤ 260 := by
  obtain ⟨hi,hj,_,hd⟩ := mark_data hm
  obtain ⟨hi',hj',_,hd'⟩ := mark_data hm'
  have h₁ := mul_le_mul_of_nonneg_left (residual_diff hx hu hv hi hj hi' hj' hc)
    (by positivity : (0:ℚ) ≤ 2^(2*n))
  have h₂ : (2:ℚ)^(2*n)*|c i k v*(slope (u*x)-slope (v*x))| ≤ 4 := by
    rw [abs_mul,mul_left_comm]
    exact (mul_le_mul (hv i k) (slope_width he) (by positivity) (by norm_num)).trans_eq (mul_one _)
  have h₃ : a i k u-a i k v = (residual i k u x-residual i k v x) +
      c i k v*(slope (u*x)-slope (v*x)) := by
    rw [residual,residual,hc]
    ring
  rw [h₃]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : (0:ℚ) ≤ 2^(2*n))).trans ?_
  rw [mul_add]
  linarith only [h₁,h₂,d_width (hd.trans hd'.symm)]

end Route.Angular
end
end

-- Source module AngleIntegral
section

/-!
# Integer coordinates of angular fibers
-/

noncomputable section
namespace Route.Angular

open Claim.IV Claim.Greenberg Arch Return Core

variable {x u v : Mat} {i k j : Idx} {n D L : ℕ} {z : ℤ}

structure Cell (D n : ℕ) (x : Mat) (i j k : Idx) (z : ℤ) (u : Mat) : Prop where
  clear : Clears D u
  box : Box u
  tag : mark n x u = (i,j,k,z)

def A (D : ℕ) (i k : Idx) (u : Mat) : ℤ := coordinates D u (1-i,k)
theorem A_eq (hu : Clears D u) (i k : Idx) : (A D i k u:ℚ) = D*a i k u :=
  coordinates_eq hu _ _

def B (D : ℕ) (i k : Idx) (u : Mat) : ℤ := coordinates D u (1-i,1-k)
theorem B_eq (hu : Clears D u) (i k : Idx) : (B D i k u:ℚ) = D*b i k u :=
  coordinates_eq hu _ _

def C (D : ℕ) (i k : Idx) (u : Mat) : ℤ := coordinates D u (i,k)
theorem C_eq (hu : Clears D u) (i k : Idx) : (C D i k u:ℚ) = D*c i k u :=
  coordinates_eq hu _ _

def E (D : ℕ) (i k : Idx) (u : Mat) : ℤ := coordinates D u (i,1-k)
theorem E_eq (hu : Clears D u) (i k : Idx) : (E D i k u:ℚ) = D*d i k u :=
  coordinates_eq hu _ _

theorem sign_scaled (D : ℕ) (i k : Idx) : |sign i k*(D:ℤ)^2| = (D:ℤ)^2 := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg (D:ℤ))]
  unfold sign
  split <;> norm_num

theorem int_det (hu : Clears D u) (i k : Idx) :
    A D i k u * E D i k u - B D i k u * C D i k u = sign i k*(D:ℤ)^2 := by
  have h : (A D i k u:ℚ) * E D i k u - B D i k u * (C D i k u:ℚ) =
      (sign i k:ℚ)*(D:ℚ)^2 := by
    rw [A_eq hu,B_eq hu,C_eq hu,E_eq hu,←determinant i k u]
    ring
  exact_mod_cast h

theorem Cell.modulus_int (hu : Cell D n x i j k z u) :
    (D:ℤ) ≤ 8*|C D i k u| ∧ |C D i k u| ≤ 4*(D:ℤ) := by
  have hb : 1 ≤ 8 * |c i k u| := by
    rw [←(mark_data hu.tag).2.2.1]
    exact modulus i hu.box
  have h : (D:ℚ) ≤ 8*|(C D i k u:ℚ)| ∧ |(C D i k u:ℚ)| ≤ 4*D := by
    rw [C_eq hu.clear,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg D)]
    · exact (mul_le_mul_of_nonneg_left (hu.box i k) (Nat.cast_nonneg D)).trans_eq (mul_comm _ _)
  exact_mod_cast h

theorem width_int {r s : ℚ} {v w : ℤ} (hv : (v:ℚ) = D*r) (hw : (w:ℚ) = D*s)
    (h : (2:ℚ)^(2*n)*|r-s| ≤ 260) (hl : 260*D ≤ 2^(2*n)*L) : |v-w| ≤ (L:ℤ) := by
  have hh : |(v:ℚ)-w| ≤ (L:ℚ) := by
    rw [hv,hw,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^(2*n))
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)).trans ?_
    rw [mul_comm]
    exact_mod_cast hl
  exact_mod_cast hh

theorem Cell.a_range (hu : Cell D n x i j k z u) (hv : Cell D n x i j k z v)
    (hx : Shell n x) (hd : 0 < D) (hl : 260*D ≤ 2^(2*n)*L)
    (he : bucket n (u*x) = bucket n (v*x)) (hc : C D i k u = C D i k v) :
    |A D i k u-A D i k v| ≤ (L:ℤ) := by
  have hm : c i k u = c i k v := by
    apply mul_left_cancel₀ (by positivity : (D:ℚ) ≠ 0)
    rw [←C_eq hu.clear,←C_eq hv.clear,hc]
  exact width_int (A_eq hu.clear i k) (A_eq hv.clear i k)
    (a_width hx hu.box hv.box hu.tag hv.tag he hm) hl

theorem Cell.d_range (hu : Cell D n x i j k z u) (hv : Cell D n x i j k z v)
    (hl : 260*D ≤ 2^(2*n)*L) : |E D i k u-E D i k v| ≤ (L:ℤ) := by
  have h := d_width ((mark_data hu.tag).2.2.2.trans (mark_data hv.tag).2.2.2.symm)
  exact width_int (E_eq hu.clear i k) (E_eq hv.clear i k) (h.trans (by norm_num)) hl

theorem Cell.inject (hu : Cell D n x i j k z u) (hv : Cell D n x i j k z v)
    (hd : 0 < D) (ha : A D i k u = A D i k v) (hc : C D i k u = C D i k v)
    (he : E D i k u = E D i k v) : u = v := by
  have hne : C D i k v ≠ 0 := by
    intro h
    have hh := hv.modulus_int.1
    rw [h,abs_zero,mul_zero] at hh
    omega
  have hb : B D i k u = B D i k v := by
    have h := (int_det hu.clear i k).trans (int_det hv.clear i k).symm
    rw [ha,he,hc] at h
    apply mul_right_cancel₀ hne
    linarith only [h]
  apply coordinates_inj hd hu.clear hv.clear
  funext ij
  obtain ⟨r,s⟩ := ij
  have split (p q : Idx) : p = q ∨ p = 1-q := by fin_cases p <;> fin_cases q <;> decide
  rcases split r i with hr|hr <;> rcases split s k with hs|hs <;> rw [hr,hs]
  · exact hc
  · exact he
  · exact ha
  · exact hb

end Route.Angular
end
end

-- Source module AngleCensus
section

/-!
# Summing over angular bins

The input is an elementary count of determinant ±D² integer matrices
in long coordinate intervals. Its interval for a may vary with c.
-/

noncomputable section
namespace Route.Angular

open Claim.IV Claim.Greenberg Arch Return Core Finset

variable {x u v : Mat} {i k j : Idx} {n D L p t : ℕ} {z : ℤ} {W : ℝ}

def BoxCount (W : ℝ) : Prop :=
  ∀ (S : Finset Mat) (a b c d : Mat → ℤ) {p t L : ℕ} {δ : ℤ},
    p.Prime → 4 ≤ p^t → (p^t)^9 ≤ L^10 → |δ| = (p^t:ℤ)^2 →
    (∀ x ∈ S, a x*d x-b x*c x = δ) →
    (∀ x ∈ S, (p^t:ℤ) ≤ 8*|c x| ∧ |c x| ≤ 4*(p^t:ℤ)) →
    (∀ x ∈ S, ∀ y ∈ S, c x = c y → |a x-a y| ≤ (L:ℤ)) →
    (∀ x ∈ S, ∀ y ∈ S, |d x-d y| ≤ (L:ℤ)) →
    (∀ x ∈ S, ∀ y ∈ S, a x = a y → c x = c y → d x = d y → x = y) →
      (S.card:ℝ) ≤ W * (L:ℝ)^2

def mesh (D n : ℕ) : ℕ := 260*(D/2^(2*n)+1)

theorem mesh_bounds (hn : (2^(2*n))^10 ≤ D) :
    260*D ≤ 2^(2*n)*mesh D n ∧ 2^(2*n)*mesh D n ≤ 520*D ∧ D^9 ≤ (mesh D n)^10 := by
  let J := 2^(2*n)
  have hj : 0 < J := by unfold J;positivity
  have hjd : J ≤ D := (Nat.le_self_pow (by decide : 10 ≠ 0) J).trans hn
  have hb : 260*D ≤ J*mesh D n ∧ J*mesh D n ≤ 520*D := by
    change 260*D ≤ J*(260*(D/J+1)) ∧ J*(260*(D/J+1)) ≤ 520*D
    rw [mul_left_comm J, mul_add J,mul_one]
    have := Nat.mod_add_div D J
    have := Nat.mod_lt D hj
    omega
  refine ⟨hb.1,hb.2,?_⟩
  have h : D ≤ J*mesh D n := by omega
  apply le_of_mul_le_mul_left _ (hj.trans_le hjd)
  rw [←pow_succ']
  exact (Nat.pow_le_pow_left h 10).trans
    ((mul_pow _ _ _).le.trans (Nat.mul_le_mul_right _ hn))

theorem mesh_power (hp : p.Prime) (ht : 20*n ≤ t) : (2^(2*n))^10 ≤ p^t := by
  rw [←pow_mul,show 2*n*10=20*n by ring]
  exact (Nat.pow_le_pow_right (by decide) ht).trans (Nat.pow_le_pow_left hp.two_le _)

theorem cell_bound (hW : BoxCount W) (hp : p.Prime) (ht : 20*n ≤ t) (hD : 4 ≤ p^t)
    (hx : Shell n x) (S : Finset Mat)
    (hs : ∀ u ∈ S, Cell (p^t) n x i j k z u)
    (he : ∀ u ∈ S, ∀ v ∈ S, bucket n (u*x) = bucket n (v*x)) :
    (S.card:ℝ) ≤ W * (mesh (p^t) n:ℝ)^2 := by
  obtain ⟨hl,_,hh⟩ := mesh_bounds (mesh_power hp ht)
  have hd : 0 < p^t := by omega
  refine hW S (A (p^t) i k) (B (p^t) i k) (C (p^t) i k) (E (p^t) i k)
    (δ := sign i k*((p^t:ℕ):ℤ)^2) hp hD hh ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [Nat.cast_pow] using sign_scaled (p^t) i k
  · exact fun _ h => int_det (hs _ h).clear i k
  · intro u hu
    simpa only [Nat.cast_pow] using (hs u hu).modulus_int
  · exact fun u hu v hv => (hs u hu).a_range (hs v hv) hx hd hl (he u hu v hv)
  · exact fun u hu v hv => (hs u hu).d_range (hs v hv) hl
  · exact fun u hu v hv => (hs u hu).inject (hs v hv) hd

def factor (W : ℝ) := 72*W*520^2

theorem factor_nonneg (hw : 0 ≤ W) : 0 ≤ factor W := by unfold factor;positivity

theorem angular_bound (hW : BoxCount W) (hw : 0 ≤ W)
    (hp : p.Prime) (ht : 20*n ≤ t) (hD : 4 ≤ p^t)
    (hx : Shell n x) (S : Finset Mat)
    (hs : ∀ u ∈ S, Clears (p^t) u ∧ Box u)
    (he : ∀ u ∈ S, ∀ v ∈ S, bucket n (u*x) = bucket n (v*x)) :
    (2:ℝ)^(2*n)*S.card ≤ factor W * ((p:ℝ)^t)^2 := by
  let F := fun r => S.filter fun u => mark n x u = r
  have hm : ∀ u ∈ S, mark n x u ∈ marks n := fun u hu => mark_mem n x (hs u hu).2
  have hc : (S.card:ℝ) ≤ ∑ r ∈ marks n, W*(mesh (p^t) n:ℝ)^2 := by
    have eq : S.card = ∑ r ∈ marks n, (F r).card := card_eq_sum_card_fiberwise hm
    rw [eq,Nat.cast_sum]
    refine sum_le_sum ?_
    rintro ⟨i,j,k,z⟩ _
    have hsub : F (i,j,k,z) ⊆ S := filter_subset _ _
    refine cell_bound hW hp ht hD hx _ (i:=i) (j:=j) (k:=k) (z:=z) ?_
      (fun _ hu _ hv => he _ (hsub hu) _ (hsub hv))
    intro u hu
    exact ⟨(hs _ (hsub hu)).1,(hs _ (hsub hu)).2,(mem_filter.mp hu).2⟩
  rw [sum_const,nsmul_eq_mul] at hc
  have hsize : ((marks n).card:ℝ) ≤ 72*2^(2*n) := by exact_mod_cast marks_card n
  have hu : (2:ℝ)^(2*n)*mesh (p^t) n ≤ 520*(p:ℝ)^t := by
    exact_mod_cast (mesh_bounds (mesh_power hp ht)).2.1
  calc
    _ ≤ (2:ℝ)^(2*n)*(72*2^(2*n)*(W*(mesh (p^t) n:ℝ)^2)) := mul_le_mul_of_nonneg_left
      (hc.trans (mul_le_mul_of_nonneg_right hsize (by positivity))) (by positivity)
    _ = 72*W*((2:ℝ)^(2*n)*mesh (p^t) n)^2 := by ring
    _ ≤ 72*W*(520*(p:ℝ)^t)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
    _ = _ := by unfold factor;ring

end Route.Angular
end
end

-- Source module Incidence
section

/-!
# Incidence amplification and enlargement of the constant
-/

noncomputable section
namespace Route.Incidence

open Finset Scale Collision

/-- A is the density being amplified, D the auxiliary density.
U and V are the corresponding ambient volumes. -/
def Configuration (G : Type*) [Group G] [DecidableEq G] (A D e W C : ℝ) : Prop :=
  ∃ (S : Finset G) (loc bin : G → ℕ) (U V : ℝ),
    0 < U ∧ 0 < V ∧
    U*V*A*D ≤ C*S.card ∧
    ((S.image bin).card:ℝ) ≤ C*V ∧
    energy S loc ≤ C*U*V^2*A*(A+e) ∧
    support S loc bin ≤ C*U^2*W

variable {G : Type*} [Group G] [DecidableEq G]
variable {A D e W C : ℝ}

theorem amplify (h : Configuration G A D e W C)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (he : 0 ≤ e) (hw : 0 ≤ W) (hc : 0 ≤ C) :
    D^3*A^2 ≤ C^6*(A+e)*W := by
  obtain ⟨S,f,b,U,V,hu,hv,hs,hb,hf,hq⟩ := h
  rcases ha.eq_or_lt with h₀ | ha'
  · rw [←h₀,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    positivity
  have hn : 0 ≤ energy S f := sum_nonneg fun _ _ => sq_nonneg _
  have hm : (S.card:ℝ)^3 ≤ C*U^2*W*(C*U*V^2*A*(A+e))*(C*V) := by
    refine (Collision.bound S f b).trans ?_
    exact mul_le_mul (mul_le_mul hq hf hn (by positivity)) hb (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < U^3*V^3*A by positivity)
  calc
    _ = (U*V*A*D)^3 := by ring
    _ ≤ (C*(S.card:ℝ))^3 := pow_le_pow_left₀ (by positivity) hs _
    _ = C^3*(S.card:ℝ)^3 := mul_pow _ _ _
    _ ≤ C^3*(C*U^2*W*(C*U*V^2*A*(A+e))*(C*V)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

variable {f g : ℕ → ℝ} {K : ℕ}

theorem enlarge (h : Bounded f K) : Bounded f (6*K) :=
  fun n => ⟨(h n).1,(h n).2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

end Route.Incidence
end
end
