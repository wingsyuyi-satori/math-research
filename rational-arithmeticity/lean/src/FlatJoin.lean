module

public import FlatIteration

@[expose] public section

-- Source module FlatSignal
section

/-!
# A cube of realizable linear signals

Each triple of scalar expressions in the chosen orbit tests determines
a vector obtained by boundedly many additions, subtractions and adjoint
actions. Uniform lower separation is inherited from scalar separation.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

variable {D K : Set RatGroup} {C : Finset RatGroup} {X : View}
  {a b c r R : ℝ} {n : ℕ}

def costExp : ℕ → ℕ
  | 0 => 0
  | n+1 => costExp n+costExp n+1

theorem weight_lower (h : 1 ≤ R * |c|) (n : ℕ) :
    1 ≤ R^(costExp n) * |weight c n| := by
  induction n with
  | zero => simp [costExp,weight]
  | succ n ih =>
    have h' := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ih ih) h
    rw [costExp,weight,pow_succ,pow_add,abs_mul,abs_pow]
    convert h' using 1
    ring

def Pulse.gain (P : Pulse D R) (i : Fin 3) (n : ℕ) (X : View) :=
  weight (cov (square P.g) (axis P.g P.h P.s)) n *
    cov (square P.g) (act (P.row.atIndex i)⁻¹ X)

def signalCost (R : ℝ) (n : ℕ) := 12*R^3 * R^(costExp n)

theorem Pulse.gain_lower (P : Pulse D R) (n : ℕ) (hx : X.trace = 0) :
    ∃ i : Fin 3, mag X ≤ signalCost R n * |P.gain i n X| := by
  obtain ⟨i,hi⟩ := P.row.extract hx
  refine ⟨i,?_⟩
  apply le_trans hi
  rw [gain,abs_mul,cov_inv,signalCost]
  have hlo := weight_lower P.low n
  have hm := mul_le_mul_of_nonneg_left hlo ((mag_nonneg X).trans hi)
  linarith

def Pulse.wave (P : Pulse D R) (i : Fin 3) (n : ℕ) (X : View)
    (a b c : ℝ) : View :=
  P.gain i n X • mix (axis P.g P.h P.s) (act P.col.u (axis P.g P.h P.s))
    (act P.col.v (axis P.g P.h P.s)) a b c

theorem Frame.include (h : D ⊆ K) {g t s : RatGroup} (F : Frame D g t s) :
    Frame K g t s := ⟨h F.gmem,h F.gimem,h F.hmem,h F.himem,h F.smem⟩

theorem Pulse.built_one (P : Pulse D R) (H : Alphabet D) (hk : D^4 ⊆ K)
    (hc : ↑C ⊆ K) (i : Fin 3)
    (ha : a ∈ expr (scalarSet P.g P.h P.s C) n) (X : View) :
    Built K X (1+cost n) ((P.gain i n X * a) • axis P.g P.h P.s) := by
  have hmem := hk (Set.pow_subset_pow_right H.one (by decide : 2 ≤ 4)
    ((H.power 2).inv (P.row.member H i)))
  have h₀ : Built K X 1 (act (P.row.atIndex i)⁻¹ X) := Built.move hmem .base
  have h₁ := h₀.compose (implement_expr (P.frm.include hk) hc ha _)
  rw [mul_comm (P.gain i n X)]
  simpa only [gain,growOp_formula,project,smul_smul] using h₁

theorem Pulse.built_wave (P : Pulse D R) (H : Alphabet D) (hk : D^4 ⊆ K)
    (hc : ↑C ⊆ K) (i : Fin 3)
    (ha : a ∈ expr (scalarSet P.g P.h P.s C) n)
    (hb : b ∈ expr (scalarSet P.g P.h P.s C) n)
    (he : c ∈ expr (scalarSet P.g P.h P.s C) n) (X : View) :
    Built K X (1+cost n+3) (P.wave i n X a b c) := by
  have hm : D^2 ⊆ K := Set.Subset.trans
    (Set.pow_subset_pow_right H.one (by decide : 2 ≤ 4)) hk
  have h₁ := (P.built_one H hk hc i ha X).keep
  have h₂ := (P.built_one H hk hc i hb X).move (hm P.col.umem)
  have h₃ := (P.built_one H hk hc i he X).move (hm P.col.vmem)
  simpa only [wave,mix,smul_add,smul_smul,act_smul] using (h₁.plus h₂).plus h₃.keep

theorem mix_sub (U V W : View) (a b c a' b' c' : ℝ) :
    mix U V W a b c - mix U V W a' b' c' = mix U V W (a-a') (b-b') (c-c') := by
  simp only [mix,sub_smul]
  abel

theorem Pulse.wave_sep (P : Pulse D R) {i : Fin 3}
    (hg : mag X ≤ signalCost R n * |P.gain i n X|)
    {a' b' c' : ℝ} (hs : r ≤ max (max |a-a'| |b-b'|) |c-c'|) :
    r*mag X ≤ (48*R^3*signalCost R n) *
      mag (P.wave i n X a b c - P.wave i n X a' b' c') := by
  rw [wave,wave,←smul_sub,mix_sub,mag_smul]
  have h := hs.trans (P.col.ctrl.all_entries _ _ _)
  have hr : 0 ≤ R := by linarith [P.row.ctrl.pos]
  have hm := mul_le_mul h hg (mag_nonneg _) (mul_nonneg (by positivity) (mag_nonneg _))
  exact hm.trans (by ring_nf; exact le_rfl)

end Route.Flat
end
end

-- Source module FlatRealize
section

/-!
# Realizing a bounded expression by an actual bounded word
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

def wordCost : ℕ → ℕ
  | 0 => 1
  | n+1 => 2*wordCost n+2

def errorCost (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 =>
    let C := errorCost M n
    2*C+2*C^2+4*M^2*C

variable {K : Set RatGroup} {X Y Z : View} {x y g : RatGroup} {n : ℕ} {M : ℝ}

theorem error_one (M : ℝ) (n : ℕ) : 1 ≤ errorCost M n := by
  induction n with
  | zero => rw [errorCost]
  | succ n ih =>
    simp only [errorCost]
    have hp : 0 ≤ errorCost M n := by linarith
    linarith [sq_nonneg (errorCost M n),mul_nonneg (sq_nonneg M) hp]

theorem error_keep (M : ℝ) (n : ℕ) : errorCost M n ≤ errorCost M (n+1) := by
  simp only [errorCost]
  have hp : 0 ≤ errorCost M n := by linarith [error_one M n]
  linarith [sq_nonneg (errorCost M n),mul_nonneg (sq_nonneg M) hp]

theorem error_move (M : ℝ) (n : ℕ) : 4*M^2*errorCost M n ≤ errorCost M (n+1) := by
  simp only [errorCost]
  linarith [error_one M n,sq_nonneg (errorCost M n)]

theorem error_plus (M : ℝ) (n : ℕ) : 2*errorCost M n+2*(errorCost M n)^2 ≤
    errorCost M (n+1) := by
  simp only [errorCost]
  have hp : 0 ≤ errorCost M n := by linarith [error_one M n]
  linarith [mul_nonneg (sq_nonneg M) hp]

theorem Built.tr (h : Built K X n Y) (ht : X.trace = 0) : Y.trace = 0 := by
  induction h with
  | base => exact ht
  | zero => exact Matrix.trace_zero _ _
  | keep _ ih => exact ih
  | move _ _ ih => rw [act_trace,ih]
  | plus _ _ ih ik => rw [Matrix.trace_add,ih,ik,add_zero]
  | minus _ _ ih ik => rw [Matrix.trace_sub,ih,ik,sub_zero]

theorem Built.realize (h : Built K (signal x) n Y) (H : Alphabet K)
    (hx : x ∈ K) (ht : distOne x ≤ 1) (hm : ∀ g ∈ K, mag (mat g) ≤ M) :
    ∃ y ∈ K^(wordCost n), Approx (distOne x) (errorCost M n) y Y := by
  have hp := dist_nonneg x
  induction h with
  | base => exact ⟨x,by rwa [wordCost,pow_one],Approx.base x⟩
  | zero => exact ⟨1,Set.one_mem_pow H.one,Approx.zero hp⟩
  | @keep n Y _ ih =>
    obtain ⟨y,hy,ha⟩ := ih
    have hh : wordCost n ≤ wordCost (n+1) := by rw [wordCost]; omega
    exact ⟨y,Set.pow_subset_pow_right H.one hh hy,ha.weaken hp (error_keep M n)⟩
  | @move n Y g hg _ ih =>
    obtain ⟨y,hy,ha⟩ := ih
    have hh : 1+wordCost n+1 ≤ wordCost (n+1) := by rw [wordCost]; omega
    have hv := in_length (in_length (H.pad hg (le_refl 1)) hy)
      (H.pad (H.inv hg) (le_refl 1))
    exact ⟨_,Set.pow_subset_pow_right H.one hh hv,
      (ha.conjugate (hm _ hg)).weaken hp (error_move M n)⟩
  | @plus n Y Z _ _ ih ik =>
    obtain ⟨y,hy,ha⟩ := ih
    obtain ⟨z,hz,hb⟩ := ik
    have hh : wordCost n + wordCost n ≤ wordCost (n+1) := by rw [wordCost]; omega
    exact ⟨_,Set.pow_subset_pow_right H.one hh (in_length hy hz),
      (ha.product hb hp ht).weaken hp (error_plus M n)⟩
  | @minus n Y Z _ hZ ih ik =>
    obtain ⟨y,hy,ha⟩ := ih
    obtain ⟨z,hz,hb⟩ := ik
    have hh : wordCost n + wordCost n ≤ wordCost (n+1) := by rw [wordCost]; omega
    have hi := hb.inv (hZ.tr (core_trace _))
    rw [sub_eq_add_neg]
    exact ⟨_,Set.pow_subset_pow_right H.one hh (in_length hy ((H.power _).inv hz)),
      (ha.product hi hp ht).weaken hp (error_plus M n)⟩

theorem Approx.difference {t C : ℝ} (hx : Approx t C x X) (hy : Approx t C y Y) :
    mag (X-Y) ≤ mag (mat x-mat y)+2*C*t^2 := by
  have he : X-Y = (mat x-mat y)-((mat x-1-X)-(mat y-1-Y)) := by abel
  rw [he]
  exact (mag_sub _ _).trans (add_le_add le_rfl
    ((mag_sub _ _).trans (by linarith [hx.error,hy.error])))

end Route.Flat
end
end

-- Source module FlatBlock
section

/-!
# A full cube of separated actual group words near the identity
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

def cube (S : Finset ℝ) := S ×ˢ (S ×ˢ S)

theorem cube_card (S : Finset ℝ) : (cube S).card = S.card^3 := by
  rw [cube,card_product,card_product]
  ring

variable {S : Finset ℝ} {r R M u : ℝ} {K D : Set RatGroup} {x : RatGroup}
  {C : Finset RatGroup} {n : ℕ}

theorem cube_sep (h : Sep S r) {a b : ℝ × ℝ × ℝ}
    (ha : a ∈ cube S) (hb : b ∈ cube S) (hne : a ≠ b) :
    r ≤ max (max |a.1-b.1| |a.2.1-b.2.1|) |a.2.2-b.2.2| := by
  obtain ⟨ha₁,ha'⟩ := mem_product.mp ha
  obtain ⟨ha₂,ha₃⟩ := mem_product.mp ha'
  obtain ⟨hb₁,hb'⟩ := mem_product.mp hb
  obtain ⟨hb₂,hb₃⟩ := mem_product.mp hb'
  by_cases he : a.1 = b.1
  · by_cases he' : a.2.1 = b.2.1
    · exact le_max_of_le_right (h _ ha₃ _ hb₃ (fun he'' => hne
        (Prod.ext he (Prod.ext he' he''))))
    · exact le_max_of_le_left (le_max_of_le_right (h _ ha₂ _ hb₂ he'))
  · exact le_max_of_le_left (le_max_of_le_left (h _ ha₁ _ hb₁ he))

def branch (n : ℕ) := 1+cost n+3

def factor (R : ℝ) (n : ℕ) := 48*R^3*signalCost R n

def Tolerance (M R : ℝ) (n : ℕ) (r t u : ℝ) : Prop :=
  factor R n * (u+2*errorCost M (branch n)*t^2) < r*(t/2)

theorem Pulse.block (P : Pulse D R) (H : Alphabet D) (HK : Alphabet K)
    (hk : D^4 ⊆ K) (hc : ↑C ⊆ K) (hm : ∀ g ∈ K, mag (mat g) ≤ M)
    (hS : S ⊆ expr (scalarSet P.g P.h P.s C) n) (hs : Sep S r) (hr : 0 ≤ r)
    (hx : x ∈ K) (ht : 2*distOne x ≤ 1) (hu : 0 < u)
    (htol : Tolerance M R n r (distOne x) u) :
    ∃ E : Finset RatGroup, ↑E ⊆ K^(wordCost (branch n)) ∧ GroupSep E u ∧
      E.card = S.card^3 ∧ ∀ e ∈ E, distOne e ≤ errorCost M (branch n)*distOne x := by
  classical
  obtain ⟨i,hi⟩ := P.gain_lower n (show (signal x).trace = 0 from core_trace _)
  let V := fun a : ℝ × ℝ × ℝ => P.wave i n (signal x) a.1 a.2.1 a.2.2
  have hb (a : ℝ × ℝ × ℝ) (ha : a ∈ cube S) :
      ∃ y ∈ K^(wordCost (branch n)), Approx (distOne x) (errorCost M (branch n)) y (V a) := by
    obtain ⟨ha₁,ha'⟩ := mem_product.mp ha
    obtain ⟨ha₂,ha₃⟩ := mem_product.mp ha'
    exact (P.built_wave H hk hc i (hS ha₁) (hS ha₂) (hS ha₃) (signal x)).realize
      HK hx (by linarith) hm
  choose! f hf happrox using hb
  have hsep (a : ℝ × ℝ × ℝ) (ha : a ∈ cube S) (b : ℝ × ℝ × ℝ) (hb : b ∈ cube S)
      (hne : a ≠ b) : u ≤ mag (mat (f a)-mat (f b)) := by
    by_contra! hlt
    have hr' : 0 ≤ R := by linarith [P.row.ctrl.pos]
    have hf' : 0 ≤ factor R n := by unfold factor signalCost; positivity
    have h₁ : mag (V a - V b) ≤ u + 2*errorCost M (branch n)*distOne x^2 :=
      ((happrox a ha).difference (happrox b hb)).trans (add_le_add hlt.le le_rfl)
    have h₂ : distOne x / 2 ≤ mag (signal x) := by linarith [signal_lower ht]
    apply not_le.mpr htol
    exact (mul_le_mul_of_nonneg_left h₂ hr).trans
      ((P.wave_sep hi (cube_sep hs ha hb hne)).trans (mul_le_mul_of_nonneg_left h₁ hf'))
  have hinj : Set.InjOn f ↑(cube S) := by
    intro a ha b hb he
    by_contra hn
    have h := hsep _ ha _ hb hn
    rw [he,sub_self,mag_zero] at h
    exact hu.not_ge h
  refine ⟨(cube S).image f,?_,?_,by rw [card_image_iff.mpr hinj,cube_card],?_⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact hf a ha
  · intro y hy z hz hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact hsep a ha b hb (fun he => hne (congrArg f he))
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact (happrox a ha).near

end Route.Flat
end
end

-- Source module FlatJoin
section

/-!
# Combining short words at successive resolutions

Only the first differing scale must survive later perturbations.
The separation loss for a common left factor is the fixed constant four.
-/

noncomputable section
namespace Route.Flat

open Finset

open scoped Pointwise

def Cluster (K : Set RatGroup) (n : ℕ) (r t L : ℝ) : Prop :=
  ∃ B : Finset RatGroup, ↑B ⊆ K^n ∧ GroupSep B r ∧
    (∀ b ∈ B, distOne b ≤ t) ∧ L ≤ (B.card : ℝ)

variable {K : Set RatGroup} {A B : Finset RatGroup} {m n : ℕ}
  {a b c d : RatGroup} {r s u t v w L M : ℝ}

theorem mag_near (ha : distOne a ≤ 1) : mag (mat a) ≤ 2 := by
  have hh := mag_add (mat a-1) 1
  rw [sub_add_cancel,mag_one] at hh
  change mag (mat a-1) ≤ 1 at ha
  linarith

theorem perturb (ha : distOne a ≤ 1) (hb : distOne b ≤ v) :
    mag (mat (a*b)-mat a) ≤ 4*v := by
  rw [mat_mul,show mat a*mat b-mat a = mat a*(mat b-1) by rw [mul_sub,mul_one]]
  apply le_trans (mag_mul _ _)
  rw [distOne] at hb
  linarith [mul_le_mul (mag_near ha) hb (mag_nonneg _) (by norm_num)]

theorem move_lower (ha : distOne a ≤ 1) (b d : RatGroup) :
    mag (mat b-mat d) ≤ 4*mag (mat (a*b)-mat (a*d)) := by
  rw [show mat b-mat d = mat a⁻¹*(mat (a*b)-mat (a*d)) by
    rw [mul_sub,←mat_mul,←mat_mul,inv_mul_cancel_left,inv_mul_cancel_left]]
  apply le_trans (mag_mul _ _)
  rw [mag_inv]
  linarith [mul_le_mul_of_nonneg_right (mag_near ha)
    (mag_nonneg (mat (a*b)-mat (a*d)))]

theorem perturb_lower (ha : distOne a ≤ 1) (hc : distOne c ≤ 1)
    (hb : distOne b ≤ v) (hd : distOne d ≤ v) :
    mag (mat a-mat c) ≤ mag (mat (a*b)-mat (c*d))+8*v := by
  have he : mat a-mat c = (mat (a*b)-mat (c*d)) -
      ((mat (a*b)-mat a)-(mat (c*d)-mat c)) := by abel
  rw [he]
  exact (mag_sub _ _).trans (add_le_add le_rfl
    ((mag_sub _ _).trans (by linarith [perturb ha hb,perturb hc hd])))

theorem product_separation (hA : GroupSep A r) (hB : GroupSep B s)
    (ha : ∀ a ∈ A, distOne a ≤ 1) (hb : ∀ b ∈ B, distOne b ≤ v)
    (hu : u+8*v ≤ r) (hs : 4*u ≤ s) {x y : RatGroup × RatGroup}
    (hx : x ∈ A ×ˢ B) (hy : y ∈ A ×ˢ B) (hne : x ≠ y) :
    u ≤ mag (mat (x.1*x.2)-mat (y.1*y.2)) := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  by_cases he : x.1 = y.1
  · have he' : x.2 ≠ y.2 := fun h => hne (Prod.ext he h)
    rw [he]
    linarith [move_lower (ha _ hy₁) x.2 y.2,hB _ hx₂ _ hy₂ he']
  · linarith [hA _ hx₁ _ hy₁ he,perturb_lower
      (ha _ hx₁) (ha _ hy₁) (hb _ hx₂) (hb _ hy₂)]

theorem Cluster.join (hA : Cluster K m r t L) (hB : Cluster K n s v M)
    (ht : t ≤ 1) (hu : u+8*v ≤ r) (hs : 4*u ≤ s) (hu₀ : 0 < u)
    (hw : t+v+2*t*v ≤ w) (hM : 0 ≤ M) :
    Cluster K (m+n) u w (L*M) := by
  obtain ⟨A,ha,h₁,ha',hna⟩ := hA
  obtain ⟨B,hb,h₂,hb',hnb⟩ := hB
  let f := fun a : RatGroup × RatGroup => a.1*a.2
  have hsep := fun {a b} (ha₁ : a ∈ A ×ˢ B) (hb₁ : b ∈ A ×ˢ B) (hne : a ≠ b) =>
    product_separation h₁ h₂ (fun x hx => (ha' x hx).trans ht) hb' hu hs ha₁ hb₁ hne
  have hi : Set.InjOn f ↑(A ×ˢ B) := by
    intro x hx y hy he
    by_contra hn
    have h : u ≤ mag (mat (f x)-mat (f y)) := hsep hx hy hn
    rw [he,sub_self,mag_zero] at h
    exact hu₀.not_ge h
  refine ⟨(A ×ˢ B).image f,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    exact in_length (ha hp₁) (hb hp₂)
  · intro x hx y hy hne
    obtain ⟨a,hax,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hby,rfl⟩ := mem_image.mp hy
    exact hsep hax hby (fun he => hne (congrArg f he))
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    have ht₁ := ha' _ hp₁
    have hv₁ := hb' _ hp₂
    have hmul := mul_le_mul ht₁ hv₁ (dist_nonneg _) ((dist_nonneg _).trans ht₁)
    exact (dist_mul _ _).trans (by linarith)
  · rw [card_image_iff.mpr hi,card_product,Nat.cast_mul]
    exact mul_le_mul hna hnb hM (Nat.cast_nonneg _)

theorem Cluster.weaken (hA : Cluster K m r t L) (H : Alphabet K)
    (hm : m ≤ n) (hs : s ≤ r) (ht : t ≤ v) (hM : M ≤ L) :
    Cluster K n s v M := by
  obtain ⟨B,hB,hS,hb,hc⟩ := hA
  exact ⟨B,Set.Subset.trans hB (Set.pow_subset_pow_right H.one hm),
    fun a ha b hb' hne => hs.trans (hS a ha b hb' hne),fun b h => (hb b h).trans ht,hM.trans hc⟩

end Route.Flat
end
end
