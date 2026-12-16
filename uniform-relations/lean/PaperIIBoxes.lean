module

public import LyndonUllman.Base

@[expose] public section

/-! Paper II. Sharp form of the real boxes from LyndonUllman.Boxes.
The label consists of a
dyadic bound for the largest entry, its position, and a slope interval.
No spectral or measure-theoretic input is used. -/

namespace PaperII.RealBoxes
open LU
namespace BoxProof

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem cases₂ (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private noncomputable def slope (X : Mat) (i j : Fin 2) : ℝ :=
  X (other i) j / X i j

private theorem bracket (N : ℕ) (x : ℝ) (h0 : 0 ≤ x) (hN : x < (N : ℝ)) :
    ∃ k : Fin N, (k.val : ℝ) ≤ x ∧ x < (k.val : ℝ) + 1 := by
  induction N with
  | zero => simp at hN; linarith
  | succ N ih =>
    by_cases h : x < (N : ℝ)
    · obtain ⟨k, hk⟩ := ih h
      exact ⟨k.castSucc, hk⟩
    · refine ⟨Fin.last N, le_of_not_gt h, ?_⟩
      change x < (N : ℝ) + 1
      simpa using hN

private theorem dyadic (w : ℕ) (x : ℝ) (h0 : 1 ≤ 2 * x) (h : x ≤ (2 : ℝ)^w) :
    ∃ k : ℕ, k ≤ w ∧ x ≤ (2 : ℝ)^k ∧ (2 : ℝ)^k ≤ 2 * x := by
  induction w with
  | zero => exact ⟨0, le_rfl, h, by simpa using h0⟩
  | succ w ih =>
    by_cases h' : x ≤ (2 : ℝ)^w
    · obtain ⟨k, hk, lo, hi⟩ := ih h'
      exact ⟨k, hk.trans (Nat.le_succ _), lo, hi⟩
    · exact ⟨w+1, le_rfl, h, by rw [pow_succ]; linarith⟩

private theorem pivot (X : Mat) :
    ∃ i j : Fin 2, ∀ r s : Fin 2, |X r s| ≤ |X i j| := by
  obtain ⟨⟨i,j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin 2 × Fin 2 => |X p.1 p.2|) Finset.univ_nonempty
  exact ⟨i, j, fun r s => hm (r,s) (Finset.mem_univ _)⟩

private theorem pivot_lower (X : Mat) (hd : X.det = 1) (i j : Fin 2)
    (hm : ∀ r s, |X r s| ≤ |X i j|) : 1 ≤ 2 * |X i j| := by
  have h₀ := abs_sub (X 0 0 * X 1 1) (X 0 1 * X 1 0)
  rw [← Matrix.det_fin_two, hd, abs_one, abs_mul, abs_mul] at h₀
  have h₁ := mul_le_mul (hm 0 0) (hm 1 1) (abs_nonneg _) (abs_nonneg _)
  have h₂ := mul_le_mul (hm 0 1) (hm 1 0) (abs_nonneg _) (abs_nonneg _)
  by_contra! hn
  have h₃ := mul_le_mul_of_nonneg_left hn.le (abs_nonneg (X i j))
  linarith

private theorem minor (X : Mat) (hd : X.det = 1) (i j t : Fin 2) :
    |X i j * X (other i) t - X (other i) j * X i t| ≤ 1 := by
  rw [Matrix.det_fin_two] at hd
  rw [abs_le]
  rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl <;>
    rcases cases₂ t with rfl|rfl <;> simp only [other, ite_true, one_ne_zero, ite_false] <;>
    constructor <;> linarith

private theorem row_error (X : Mat) (hd : X.det = 1) (i j t : Fin 2)
    (hp : 0 < |X i j|) (D : ℝ) (hD : D ≤ 2 * |X i j|) :
    D * |X (other i) t - slope X i j * X i t| ≤ 2 := by
  have hs : slope X i j * X i j = X (other i) j :=
    div_mul_cancel₀ _ (abs_pos.mp hp)
  have he : X i j * (X (other i) t - slope X i j * X i t) =
      X i j * X (other i) t - X (other i) j * X i t := by
    rw [mul_sub, ← mul_assoc, mul_comm (X i j) (slope X i j), hs]
  calc
    _ ≤ 2 * |X i j| * |X (other i) t - slope X i j * X i t| :=
      mul_le_mul_of_nonneg_right hD (abs_nonneg _)
    _ = 2 * |X i j * X (other i) t - X (other i) j * X i t| := by
      rw [mul_assoc, ← abs_mul, he]
    _ ≤ 2 := by linarith [minor X hd i j t]

private theorem bin (w : ℕ) (u : ℝ) (hu : |u| ≤ 1) :
    ∃ l : Fin (2^(2*w+1)),
      (l.val : ℝ) ≤ (2 : ℝ)^(2*w) * (u+1) ∧
      (2 : ℝ)^(2*w) * (u+1) ≤ (l.val : ℝ) + 1 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  let N : ℕ := 2^(2*w+1)
  let x := (2:ℝ)^(2*w)*(u+1)
  have hx : 0 ≤ x := mul_nonneg (by positivity) (by linarith)
  have hn : x ≤ (N:ℝ) := by
    unfold x N
    push_cast
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  by_cases h : x < (N:ℝ)
  · obtain ⟨i,hl,hr⟩ := bracket N x hx h
    exact ⟨i,hl,hr.le⟩
  have hN : 0 < N := by unfold N; positivity
  have he : ((N-1:ℕ):ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
  refine ⟨⟨N-1,by change N-1 < N; omega⟩,?_⟩
  change ((N-1:ℕ):ℝ) ≤ x ∧ x ≤ ((N-1:ℕ):ℝ)+1
  constructor <;> linarith

private abbrev Label (w : ℕ) :=
  Fin w × Fin 2 × Fin 2 × Fin (2^(2*w+1))

private def Cert (w : ℕ) (X : Mat) (P : Label w) : Prop :=
  let i := P.2.1
  let j := P.2.2.1
  let u := slope X i j
  let l := P.2.2.2
  let D := (2 : ℝ)^P.1.val
  (∀ r s, |X r s| ≤ D) ∧
  (∀ t, D * |X (other i) t - u * X i t| ≤ 2) ∧
  (l.val : ℝ) ≤ (2 : ℝ)^(2*w) * (u+1) ∧
  (2 : ℝ)^(2*w) * (u+1) ≤ (l.val : ℝ)+1

private theorem weak_bound (w : ℕ) (X : Mat) (hb : Bound (2^w) X) (i j : Fin 2) :
    |X i j| ≤ (2 : ℝ)^w := by
  have h := hb i j
  push_cast at h
  linarith [abs_nonneg (X i j)]

private theorem assign (w : ℕ) (hw : 0 < w) (X : Mat) :
    ∃ P : Label w, X.det = 1 → Bound (2^w) X → Cert w X P := by
  by_cases h : X.det = 1 ∧ Bound (2^w) X
  · obtain ⟨i,j,hm⟩ := pivot X
    have h₀ := pivot_lower X h.1 i j hm
    have hp : 0 < |X i j| := by linarith
    have hw' : |X i j| ≤ (2:ℝ)^(w-1) := by
      have he := h.2 i j
      push_cast at he
      have hf : (2:ℝ)^w = (2:ℝ)^(w-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hw]
      linarith
    obtain ⟨k,hk,hlo,hhi⟩ := dyadic (w-1) _ h₀ hw'
    have hu : |slope X i j| ≤ 1 := by
      unfold slope
      rw [abs_div,div_le_iff₀ hp,one_mul]
      exact hm _ _
    obtain ⟨l,hl⟩ := bin w _ hu
    refine ⟨(⟨k,by omega⟩,i,j,l),fun _ _ => ?_⟩
    exact ⟨fun r s => (hm r s).trans hlo, fun t => row_error X h.1 i j t hp _ hhi, hl⟩
  · exact ⟨(⟨0,hw⟩,0,0,⟨0,by positivity⟩),fun hd hb => (h ⟨hd,hb⟩).elim⟩

private theorem slope_gap (w : ℕ) (x y z : ℝ)
    (hx₁ : z ≤ (2 : ℝ)^(2*w)*(x+1)) (hx₂ : (2 : ℝ)^(2*w)*(x+1) ≤ z+1)
    (hy₁ : z ≤ (2 : ℝ)^(2*w)*(y+1)) (hy₂ : (2 : ℝ)^(2*w)*(y+1) ≤ z+1) :
    (2 : ℝ)^(2*w) * |x-y| ≤ 1 := by
  have hp : 0 ≤ (2 : ℝ)^(2*w) := by positivity
  rw [← abs_of_nonneg hp, ← abs_mul, abs_le]
  constructor <;> linarith

private theorem cross (w : ℕ) (X Y : Mat) (P : Label w)
    (bx : Bound (2^w) X) (by' : Bound (2^w) Y)
    (cx : Cert w X P) (cy : Cert w Y P) (s t : Fin 2) :
    |Y P.2.1 s * X (other P.2.1) t - Y (other P.2.1) s * X P.2.1 t| ≤ 5 := by
  rcases P with ⟨k,i,j,l⟩
  obtain ⟨x₁,x₂,x₃,x₄⟩ := cx
  obtain ⟨y₁,y₂,y₃,y₄⟩ := cy
  let u := slope X i j
  let v := slope Y i j
  have h₁ : |Y i s * (X (other i) t - u * X i t)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (y₁ i s) (abs_nonneg _)).trans (x₂ t)
  have h₂ : |X i t * (Y (other i) s - v * Y i s)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (x₁ i t) (abs_nonneg _)).trans (y₂ s)
  have hp : |Y i s| * |X i t| ≤ (2 : ℝ)^(2*w) := by
    rw [two_mul,pow_add]
    exact mul_le_mul (weak_bound w Y by' i s) (weak_bound w X bx i t)
      (abs_nonneg _) (by positivity)
  have h₃ : |Y i s * X i t * (u-v)| ≤ 1 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans
      (slope_gap w u v (l.val : ℝ) x₃ x₄ y₃ y₄)
  change |Y i s * X (other i) t - Y (other i) s * X i t| ≤ 5
  calc
    _ = |(Y i s * (X (other i) t - u * X i t) -
           X i t * (Y (other i) s - v * Y i s)) + Y i s * X i t * (u-v)| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      have hh := (abs_sub _ _).trans (add_le_add h₁ h₂)
      exact (add_le_add hh h₃).trans (by norm_num))

private theorem adj_bound (X Y : Mat) (i : Fin 2)
    (H : ∀ s t, |Y i s * X (other i) t - Y (other i) s * X i t| ≤ 5) :
    Bound 10 (adj Y * X) := by
  intro r t
  refine (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)).trans
    (show (2 : ℝ)*5 ≤ (↑(10 : ℕ) : ℝ) by norm_num)
  have h₀ := abs_le.mp (H 0 t)
  have h₁ := abs_le.mp (H 1 t)
  rw [abs_le]
  rcases cases₂ i with rfl|rfl <;> rcases cases₂ r with rfl|rfl <;>
    simp [adj,Matrix.mul_apply,Fin.sum_univ_two,other] at h₀ h₁ ⊢ <;>
    constructor <;> linarith

end BoxProof

open BoxProof

theorem boxes (w : ℕ) (hw : 0 < w) :
    ∃ f : Mat → Fin (w*2^(2*w+3)), ∀ X Y : Mat,
      X.det = 1 → Y.det = 1 → Bound (2^w) X → Bound (2^w) Y →
      f X = f Y → Bound 10 (adj Y * X) := by
  classical
  have hc : Fintype.card (Label w) = w*2^(2*w+3) := by
    simp only [Label,Fintype.card_prod,Fintype.card_fin]
    rw [show 2*w+3=2*w+1+2 by omega,pow_add (2 : ℕ) (2*w+1) 2]
    ring
  let e := Fintype.equivFinOfCardEq hc
  let f := fun X : Mat => (assign w hw X).choose
  refine ⟨fun X => e (f X), fun X Y hx hy bx by' eq => ?_⟩
  have h : f X = f Y := e.injective eq
  have cx : Cert w X (f X) := (assign w hw X).choose_spec hx bx
  have cy : Cert w Y (f Y) := (assign w hw Y).choose_spec hy by'
  rw [← h] at cy
  exact adj_bound X Y (f X).2.1 (cross w X Y (f X) bx by' cx cy)

theorem adj_bound_iff (X : Mat) (k : ℕ) : Bound k (adj X) ↔ Bound k X := by
  constructor
  · intro h i j
    have h1 := h 0 0
    have h2 := h 0 1
    have h3 := h 1 0
    have h4 := h 1 1
    simp [adj] at h1 h2 h3 h4
    fin_cases i <;> fin_cases j <;> simp <;> assumption
  intro h i j
  fin_cases i <;> fin_cases j <;> simp [adj] <;> exact h _ _

theorem boxes_right (w : ℕ) (hw : 0 < w) :
    ∃ f : Mat → Fin (w*2^(2*w+3)), ∀ X Y : Mat,
      X.det = 1 → Y.det = 1 → Bound (2^w) X → Bound (2^w) Y →
      f X = f Y → Bound 10 (X * adj Y) := by
  obtain ⟨f,h⟩ := boxes w hw
  have hdet (X : Mat) : (adj X).det = X.det := by simp [adj,Matrix.det_fin_two,mul_comm]
  have hid (X : Mat) : adj (adj X) = X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj]
  refine ⟨fun X => f (adj X),fun X Y hx hy bx by' he => ?_⟩
  have hh := h (adj Y) (adj X) ((hdet Y).trans hy) ((hdet X).trans hx)
    ((adj_bound_iff _ _).mpr by') ((adj_bound_iff _ _).mpr bx) he.symm
  rwa [hid] at hh

end PaperII.RealBoxes
