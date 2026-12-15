module

public import FlatNet

@[expose] public section

-- Source module FlatGrowth
section

/-!
# One step of finite scalar growth

The scale hypotheses concern a single finite progression of grids. No
measure, regularity hypothesis or asymptotic convention is used here.
-/

noncomputable section
namespace Route.Flat

open Finset

variable {P : Budget} {A : Finset ℝ} {i : ℕ}

theorem offset_expr {n d x y z s : ℝ} (hn : n ∈ diffs A) (hd : d ∈ diffs A)
    (hs : s ∈ expr A (P.T+1)) (hne : d ≠ 0) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    gapValue d (n/d+s) x y + z ∈ expr A (P.T+6) := by
  have hd' := expr_mono (by omega : 1 ≤ P.T+1) (difference hd)
  have hn' := expr_mono (by omega : 1 ≤ P.T+2) (difference hn)
  have ht : n+d*s ∈ expr A (P.T+3) := add_expr hn' (mul_expr hd' hs)
  have hx' := mul_expr (expr_mono (by omega : 1 ≤ P.T+3) (difference hd))
    (from_base hx (P.T+3))
  rw [show gapValue d (n/d+s) x y = d*x+(n+d*s)*y by
    rw [gapValue,mul_add,←mul_assoc,mul_add,mul_div_cancel₀ n hne]]
  exact add_expr (add_expr hx' (mul_expr ht (from_base hy _))) (from_base hz _)

theorem third_set (S : Seed P A) (hi : i ≤ P.a) :
    ∃ Z ⊆ A, Sep Z (P.r^(i-6)) ∧ P.y^(i-6) ≤ (Z.card:ℝ) ∧
      (∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → 6 ≤ i) := by
  by_cases h : 6 ≤ i
  · obtain ⟨Z,hZ,sZ,nZ⟩ := S.sep (i-6) (by have := P.st; omega)
    exact ⟨Z,hZ,sZ,nZ,fun _ _ _ _ _ => h⟩
  · refine ⟨{0},singleton_subset_iff.mpr S.zero,?_,?_,?_⟩
    · intro u hu v hv hne
      exact (hne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
    · rw [show i-6=0 by omega,pow_zero,card_singleton,Nat.cast_one]
    · intro u hu v hv hne
      exact (hne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim

theorem gap_pack (S : Seed P A) (h : ¬ Net P A) :
    Pack (expr A (P.T+6)) (P.r^P.T) (P.x*P.y^P.T) := by
  obtain ⟨n,hn,d,hd,hden,s,hs,ht,hu,hfar⟩ := gap_direction S h
  obtain ⟨i,hi,hlo,hsize⟩ := denominator_size S hd hden
  have hne : d ≠ 0 := abs_pos.mp ((P.pos _).trans_le hlo)
  obtain ⟨X,hX,sX,nX⟩ := S.sep (P.T-i) (Nat.sub_le _ _)
  obtain ⟨Y,hY,sY,nY⟩ := S.sep P.a (by have := P.st; omega)
  obtain ⟨Z,hZ,sZ,nZ,hi'⟩ := third_set S hi
  let f := fun p : (ℝ × ℝ) × ℝ => gapValue d (n/d+s) p.1.1 p.1.2 + p.2
  refine sep_image_pack (F:= (X ×ˢ Y) ×ˢ Z) f ?_ (P.pos _) ?_ ?_
  · rintro ⟨⟨x,y⟩,z⟩ hp
    obtain ⟨hxy,hz⟩ := mem_product.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact offset_expr (P:=P) hn hd hs hne (hX hx) (hY hy) (hZ hz)
  · rintro ⟨⟨x,y⟩,u⟩ hp ⟨⟨z,w⟩,v⟩ hq hpq
    obtain ⟨hxy,hu'⟩ := mem_product.mp hp
    obtain ⟨hzw,hv'⟩ := mem_product.mp hq
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hz,hw⟩ := mem_product.mp hzw
    dsimp only [f]
    by_cases he : u = v
    · rw [he,add_sub_add_right_eq_sub]
      have hor : x ≠ z ∨ y ≠ w := by
        by_contra! h'
        exact hpq (Prod.ext (Prod.ext h'.1 h'.2) he)
      exact gap_sep hi hlo hfar (hX hx) (hY hy) (hX hz) (hY hw)
        (sX x hx z hz) (sY y hy w hw) hor
    · have hi₆ := hi' u hu' v hv' he
      exact translated_gap_sep hi
        (gap_small hsize hi₆ ht hu (S.box _ (hX hx)) (S.box _ (hY hy)))
        (gap_small hsize hi₆ ht hu (S.box _ (hX hz)) (S.box _ (hY hw)))
        (sZ u hu' v hv' he)
  · rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    exact (gap_count P hi).trans (mul_le_mul
      (mul_le_mul nX nY (pow_pos P.ypos _).le (Nat.cast_nonneg _)) nZ
      (pow_pos P.ypos _).le (by positivity))

theorem scalar_step (S : Seed P A) :
    Pack (expr A (P.T+6)) (P.r^P.T) (P.x*P.y^P.T) := by
  by_cases h : Net P A
  · exact pack_mono (net_pack S h) (expr_mono (by omega))
  · exact gap_pack S h

end Route.Flat
end
end

-- Source module FlatScales
section

/-!
# Explicit parameters for the finite scalar growth step
-/

noncomputable section
namespace Route.Flat

open Finset

/-- Grid length for increasing the entropy exponent in increments of 1/T. -/
def stride (m : ℕ) := 80000*m

def levels (m : ℕ) := m*stride m

variable {m k : ℕ} {x y : ℝ} {A : Finset ℝ}

theorem stride_ge (hm : 2 ≤ m) : 2600*m + 2 ≤ stride m := by
  unfold stride
  omega

theorem levels_ge (hm : 2 ≤ m) : stride m ≤ levels m :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem upper_mesh (hm : 2 ≤ m) (hx : 16 ≤ x) (hy : 1 ≤ y)
    (hu : y^m ≤ x^(m-1)) :
    6*x*y^(levels m) * (x⁻¹)^(levels m-6*(100*m)-2000*m) ≤ 1 := by
  have hp : 0 < x := by linarith
  have h₁ : y^(levels m) ≤ x^((m-1)*stride m) := by
    rw [levels,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (pow_pos (by linarith : 0 < y) _).le hu _
  have h₂ : 6*x ≤ x^2 := by nlinarith
  have h₃ : 2+(m-1)*stride m ≤ levels m-6*(100*m)-2000*m := by
    rw [Nat.sub_mul,one_mul,levels]
    have hu' := levels_ge hm
    unfold levels at hu'
    have hs := stride_ge hm
    omega
  rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos hp _),one_mul]
  calc
    _ ≤ x^2*x^((m-1)*stride m) :=
      mul_le_mul h₂ h₁ (pow_pos (by linarith : 0 < y) _).le (sq_nonneg _)
    _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ (by linarith) h₃

theorem scalar_growth (hm : 2 ≤ m) (hx : 16 ≤ x) (hy : 1 ≤ y)
    (hl : x ≤ y^m) (hu : y^m ≤ x^(m-1))
    (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hb : ∀ z ∈ A, |z| ≤ x)
    (hs : ∀ i : ℕ, i ≤ levels m → Pack A (x⁻¹^i) (y^i)) :
    Pack (expr A (levels m+6)) (x⁻¹^(levels m)) (x*y^(levels m)) := by
  have hp : 0 < x := by linarith
  have hg : x^4 ≤ y^(100*m-6) := by
    have h := pow_le_pow_left₀ hp.le hl 4
    rw [←pow_mul] at h
    exact h.trans (pow_le_pow_right₀ hy (by omega))
  have ht : 6*(100*m)+2000*m+2 ≤ levels m := by
    have := (stride_ge hm).trans (levels_ge hm)
    omega
  let P : Budget := ⟨x⁻¹,x,y,100*m,2000*m,levels m,inv_pos.mpr hp,hx,hy,
    inv_mul_cancel₀ hp.ne',by omega,by omega,ht,hg,upper_mesh hm hx hy hu⟩
  exact scalar_step (P:=P) ⟨h₀,h₁,hb,hs⟩

theorem scalar_grid {z : ℝ} (hz : 16 ≤ z) (hm : 2 ≤ m) (hl : stride m ≤ k)
    (hu : k + stride m ≤ levels m) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A)
    (hb : ∀ w ∈ A, |w| ≤ z^(levels m))
    (hs : ∀ i : ℕ, i ≤ levels m →
      Pack A ((z⁻¹)^(levels m*i)) (z^(k*i))) :
    Pack (expr A (levels m+6)) ((z⁻¹)^(levels m*levels m)) (z^((k+1)*levels m)) := by
  have hz₁ : 1 ≤ z := by linarith
  have ht : 1 ≤ levels m := by have := (stride_ge hm).trans (levels_ge hm); omega
  have hx : 16 ≤ z^(levels m) := by
    exact hz.trans (by simpa only [pow_one] using pow_le_pow_right₀ hz₁ ht)
  have hk : k ≤ (m-1)*stride m := by
    rw [Nat.sub_mul,one_mul,←levels]
    omega
  have hy : z^(levels m) ≤ (z^k)^m := by
    rw [←pow_mul,Nat.mul_comm k,levels]
    exact pow_le_pow_right₀ hz₁ (Nat.mul_le_mul_left _ hl)
  have hupper : (z^k)^m ≤ (z^(levels m))^(m-1) := by
    rw [←pow_mul,Nat.mul_comm k,←pow_mul,levels,Nat.mul_assoc,Nat.mul_comm (stride m)]
    exact pow_le_pow_right₀ hz₁ (Nat.mul_le_mul_left _ hk)
  rw [Nat.add_mul,one_mul,pow_add,mul_comm (z^(_*_)),pow_mul z k,pow_mul z⁻¹,inv_pow]
  apply scalar_growth hm hx (one_le_pow₀ hz₁) hy hupper h₀ h₁ hb
  intro i hi
  rw [←inv_pow,←pow_mul,←pow_mul]
  exact hs i hi

end Route.Flat
end
end

-- Source module FlatIteration
section

/-!
# Iteration on a finite set of integer scales

The statement uses ordinary powers only. It exhibits every required
input scale, avoiding a simultaneous asymptotic hypothesis.
-/

noncomputable section
namespace Route.Flat

open Finset

variable {A : Finset ℝ} {B z : ℝ} {m h k : ℕ}

theorem expr_bound (hB : 2 ≤ B) (ha : ∀ w ∈ A, |w| ≤ B)
    (i : ℕ) : ∀ w ∈ expr A i, |w| ≤ B^(2^i : ℕ) := by
  induction i with
  | zero => simpa only [expr,pow_zero,pow_one] using ha
  | succ i ih =>
    let M := B^(2^i : ℕ)
    have hm : 2 ≤ M := hB.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ B)
        (show 1 ≤ (2^i : ℕ) by exact Nat.succ_le_of_lt (by positivity)))
    intro w hw
    rw [expr] at hw
    rw [pow_succ,pow_mul]
    change |w| ≤ M^2
    rcases mem_union.mp hw with hw | hw
    · rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · exact le_trans (ih w hw) (by change M ≤ M^2; nlinarith)
        · obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hw
          exact le_trans ((abs_add_le x y).trans (add_le_add (ih x hx) (ih y hy)))
            (by change M+M ≤ M^2; nlinarith)
      · obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hw
        exact le_trans ((abs_sub x y).trans (add_le_add (ih x hx) (ih y hy)))
          (by change M+M ≤ M^2; nlinarith)
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hw
      rw [abs_mul,pow_two]
      exact mul_le_mul (ih x hx) (ih y hy) (abs_nonneg _)
        (show 0 ≤ M by linarith)

def GridPack (A : Finset ℝ) (m : ℕ) (z : ℝ) (k : ℕ) : Prop :=
  Pack A ((z⁻¹)^(levels m)) (z^k)

theorem grid_step (hz : 16 ≤ z) (hm : 2 ≤ m) (hl : stride m ≤ k)
    (hu : k + stride m ≤ levels m) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A)
    (hb : ∀ w ∈ A, |w| ≤ z)
    (hs : ∀ i : ℕ, 0 < i → i ≤ levels m → GridPack A m (z^i) k) :
    GridPack (expr A (levels m+6)) m (z^(levels m)) (k+1) := by
  have hx : z ≤ z^(levels m) := by
    have hT : 1 ≤ levels m := by have := (stride_ge hm).trans (levels_ge hm); omega
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ z) hT
  unfold GridPack
  rw [←inv_pow,←pow_mul,←pow_mul,Nat.mul_comm _ (k+1)]
  apply scalar_grid hz hm hl hu h₀ h₁ (fun w hw => (hb w hw).trans hx)
  intro i hi
  rcases Nat.eq_zero_or_pos i with he | hp
  · simp only [he,Nat.mul_zero,pow_zero]
    exact pack_single h₀ _
  · have hn := hs i hp hi
    unfold GridPack at hn
    rw [←inv_pow,←pow_mul,←pow_mul,Nat.mul_comm i,Nat.mul_comm i] at hn
    exact hn

theorem grid_iteration (hm : 2 ≤ m) (hz : 16 ≤ z) (hh : stride m + h + stride m ≤ levels m)
    (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hB : 2 ≤ B) (hb : ∀ w ∈ A, |w| ≤ B)
    (hr : B^(2^((levels m+6)*h) : ℕ) ≤ z)
    (hs : ∀ i : ℕ, 0 < i → i ≤ levels m ^ h → GridPack A m (z^i) (stride m)) :
    GridPack (expr A ((levels m+6)*h)) m (z^(levels m ^ h)) (stride m + h) := by
  induction h generalizing z with
  | zero =>
    have hn := hs 1 Nat.one_pos (by simp)
    simpa only [Nat.mul_zero,expr,pow_zero,pow_one,Nat.add_zero] using hn
  | succ h ih =>
    let T := levels m
    have hT : 1 ≤ T := by
      change 1 ≤ levels m
      have := (stride_ge hm).trans (levels_ge hm)
      omega
    have hz₁ : 1 ≤ z := by linarith
    have hp : z ≤ z^(T^h) := by
      simpa only [pow_one] using pow_le_pow_right₀ hz₁ (one_le_pow₀ hT (n:=h))
    have hr' : B^(2^((levels m+6)*h) : ℕ) ≤ z := by
      exact le_trans (pow_le_pow_right₀ (by linarith : 1 ≤ B)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ (Nat.le_succ h)))) hr
    rw [Nat.mul_succ,←expr_comp,pow_succ,pow_mul,←Nat.add_assoc]
    apply grid_step (hz.trans hp) hm (Nat.le_add_right _ _) (by omega)
      (from_base h₀ _) (from_base h₁ _)
    · exact fun w hw => ((expr_bound hB hb _ w hw).trans hr').trans hp
    intro i hi hiT
    have hzi : z ≤ z^i := by
      simpa only [pow_one] using pow_le_pow_right₀ hz₁ hi
    rw [←pow_mul,Nat.mul_comm (levels m^h) i,pow_mul]
    refine ih (hz.trans hzi) (by omega) (hr'.trans hzi) ?_
    intro j hj hjT
    rw [←pow_mul]
    apply hs _ (Nat.mul_pos hi hj)
    rw [pow_succ']
    exact Nat.mul_le_mul hiT hjT

/-- A set with the stated packing exponent 1/m on the finite list of
input grids attains exponent 1-1/m after a bounded number of operations. -/
theorem scalar_iteration (hm : 2 ≤ m) (hz : 16 ≤ z) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A)
    (hB : 2 ≤ B) (hb : ∀ w ∈ A, |w| ≤ B)
    (hr : B^(2^((levels m+6)*(levels m-2*stride m)) : ℕ) ≤ z)
    (hs : ∀ i : ℕ, 0 < i → i ≤ levels m ^ (levels m-2*stride m) →
      GridPack A m (z^i) (stride m)) :
    GridPack (expr A ((levels m+6)*(levels m-2*stride m))) m
      (z^(levels m ^ (levels m-2*stride m))) (levels m-stride m) := by
  have h : 2*stride m ≤ levels m := Nat.mul_le_mul_right _ hm
  have hc : stride m + (levels m-2*stride m) + stride m ≤ levels m := by omega
  rw [show levels m-stride m = stride m + (levels m-2*stride m) by omega]
  exact grid_iteration hm hz hc h₀ h₁ hB hb hr hs

end Route.Flat
end
end

-- Source module FlatScalarImage
section

/-!
# From group packing on finitely many grids to a scalar supply

The input sets at the various scales may differ. Only their translated
copies must lie in one common set C.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

variable {D : Set RatGroup} {B C : Finset RatGroup} {R M s r z y : ℝ} {m : ℕ}

theorem Pulse.size_coeff (P : Pulse D R) {b : RatGroup} (hb : mag (mat b) ≤ M) :
    |coeff P.g P.h P.s b| ≤ 48*R^2*M^2 := by
  have hr := (mag_nonneg _).trans P.row.ctrl.left
  have h₁ := mag_act b (axis P.g P.h P.s)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (mag_nonneg _) hb 2) P.col.ctrl.left
    (mag_nonneg _) (sq_nonneg _)
  have h₃ : mag (act b (axis P.g P.h P.s)) ≤ 4*M^2*R := by linarith
  apply le_trans (mag_cov _ _)
  linarith [mul_le_mul P.row.ctrl.left h₃ (mag_nonneg _) hr]

theorem Pulse.scalar_box (P : Pulse D R) (hm : 1 ≤ M)
    (hC : ∀ b ∈ C, mag (mat b) ≤ M) :
    ∀ a ∈ scalarSet P.g P.h P.s C, |a| ≤ 48*R^2*M^2 := by
  have hr := P.row.ctrl.pos
  have hl : 1 ≤ 48*R^2*M^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hr)) (one_le_pow₀ hm)
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · rw [abs_zero]
    linarith
  rcases mem_insert.mp ha with rfl | ha
  · rwa [abs_one]
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact P.size_coeff (hC b hb)

theorem Pulse.small_pack (P : Pulse D R) (H : Alphabet D) (hr : 0 < r)
    (hs : GroupSep B s) (hb : ∀ b ∈ B, mag (mat b) ≤ M)
    (hC : ∀ b ∈ B, ∀ u ∈ D^2, ∀ v ∈ D^2, u*b*v ∈ C)
    (hgap : 2*(distortion M R*(2*r)) < s)
    (hy : 2*y^9 ≤ (B.card:ℝ)) : Pack (scalarSet P.g P.h P.s C) r y := by
  obtain ⟨S,hS,hsep,hn⟩ := P.encode H hr hs hb hC hgap
  refine ⟨S,hS,hsep,?_⟩
  have hc : (B.card:ℝ) ≤ 2*(S.card:ℝ)^9 := by exact_mod_cast hn
  by_contra! hlt
  have hing := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide : (9:ℕ) ≠ 0)
  linarith

def supply (m : ℕ) := levels m ^ (levels m-2*stride m)

def depth (m : ℕ) := (levels m+6)*(levels m-2*stride m)

theorem Pulse.scalar_supply (P : Pulse D R) (H : Alphabet D)
    (hm : 2 ≤ m) (hz : 16 ≤ z) (hM : 1 ≤ M)
    (hC : ∀ b ∈ C, mag (mat b) ≤ M)
    (hbox : (48*R^2*M^2)^(2^(depth m) : ℕ) ≤ z)
    (hsource : ∀ i : ℕ, 0 < i → i ≤ supply m → ∃ B : Finset RatGroup, ∃ s : ℝ,
      GroupSep B s ∧ (∀ b ∈ B, mag (mat b) ≤ M) ∧
      (∀ b ∈ B, ∀ u ∈ D^2, ∀ v ∈ D^2, u*b*v ∈ C) ∧
      2*(distortion M R*(2*((z^i)⁻¹)^(levels m))) < s ∧
      2*((z^i)^(stride m))^9 ≤ (B.card:ℝ)) :
    GridPack (expr (scalarSet P.g P.h P.s C) (depth m)) m
      (z^(supply m)) (levels m-stride m) := by
  have hr := P.row.ctrl.pos
  have hv : 2 ≤ 48*R^2*M^2 := by
    have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr (n:=2)) (one_le_pow₀ hM (n:=2))
    linarith
  refine scalar_iteration hm hz (by simp [scalarSet]) (by simp [scalarSet]) hv
    (P.scalar_box hM hC) hbox ?_
  intro i hi hi'
  obtain ⟨B,s,hs,hb,hb',hgap,hn⟩ := hsource i hi hi'
  have hp : 0 < z := by linarith
  exact P.small_pack H (by positivity) hs hb hb' hgap hn

end Route.Flat
end
end

-- Source module FlatExpansion
section

/-!
# Feeding the scalar iteration into adjoint words

Every iterated scalar acts on one fixed power of the same rank one
operator. This realizes multiplication by composition, while old
values, sums and differences are padded by the constant scalar one.
-/

noncomputable section
namespace Route.Flat

open Finset

variable {B : Set RatGroup} {X : View} {g h s : RatGroup} {C : Finset RatGroup}
  {a b : ℝ} {n : ℕ}

def growOp (g h s : RatGroup) : ℕ → View → View
  | 0 => project g h s
  | n+1 => fun X => growOp g h s n (growOp g h s n X)

theorem growOp_smul (g h s : RatGroup) (n : ℕ) (a : ℝ) (X : View) :
    growOp g h s n (a • X) = a • growOp g h s n X := by
  induction n generalizing X with
  | zero => exact project_smul g h s a X
  | succ n ih => simp only [growOp,ih]

def weight (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (weight c n)^2*c

theorem weight_ne {c : ℝ} (hc : c ≠ 0) (n : ℕ) : weight c n ≠ 0 := by
  induction n with
  | zero => rw [weight]; exact one_ne_zero
  | succ n ih => rw [weight]; exact mul_ne_zero (pow_ne_zero _ ih) hc

theorem growOp_formula (g h s : RatGroup) (n : ℕ) (X : View) :
    growOp g h s n X = weight (cov (square g) (axis g h s)) n • project g h s X := by
  induction n generalizing X with
  | zero => rw [growOp,weight,one_smul]
  | succ n ih =>
    simp only [growOp,ih,project_smul,weight]
    unfold project
    rw [cov_smul]
    simp only [smul_smul]
    congr 1
    ring

def cost : ℕ → ℕ
  | 0 => 17
  | n+1 => cost n + cost n + 1

def Implements (B : Set RatGroup) (g h s : RatGroup) (n : ℕ) (a : ℝ) : Prop :=
  ∀ X : View, Built B X (cost n) (a • growOp g h s n X)

theorem Implements.mul (ha : Implements B g h s n a) (hb : Implements B g h s n b) :
    Built B X (cost n + cost n) ((a*b) • growOp g h s (n+1) X) := by
  have hu := (hb X).compose (ha _)
  rw [growOp_smul,smul_smul] at hu
  rw [growOp]
  exact hu

theorem Implements.pad (ha : Implements B g h s n a) (h₁ : Implements B g h s n 1)
    (X : View) : Built B X (cost n + cost n) (a • growOp g h s (n+1) X) := by
  simpa only [mul_one] using (ha.mul (X:=X) h₁)

theorem implement_expr (F : Frame B g h s) (hc : ↑C ⊆ B)
    (ha : a ∈ expr (scalarSet g h s C) n) : Implements B g h s n a := by
  induction n generalizing a with
  | zero =>
    exact Built.start F hc ha
  | succ n ih =>
    have h₁ : Implements B g h s n 1 := ih (from_base
      (mem_insert_of_mem (mem_insert_self 1 (C.image (coeff g h s)))) _)
    intro X
    rw [cost]
    rw [expr] at ha
    rcases mem_union.mp ha with ha | ha
    · rcases mem_union.mp ha with ha | ha
      · rcases mem_union.mp ha with ha | ha
        · exact ((ih ha).pad h₁ X).keep
        · obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp ha
          rw [add_smul]
          exact ((ih hx).pad h₁ X).plus ((ih hy).pad h₁ X)
      · obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp ha
        rw [sub_smul]
        exact ((ih hx).pad h₁ X).minus ((ih hy).pad h₁ X)
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp ha
      exact ((ih hx).mul (ih hy)).keep

end Route.Flat
end
end
