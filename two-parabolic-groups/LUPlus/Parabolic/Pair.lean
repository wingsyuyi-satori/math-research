module

public import LUPlus.Relative.Matrices
public import LUPlus.Continuant.Gap
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Changing the two generators

Marked freeness means injectivity of the specified map out of F₂.
All basis changes below are made before taking the matrix image.
-/
namespace LU.Parabolic

abbrev F := FreeGroup Bool
abbrev R := Matrix (Fin 2) (Fin 2) ℚ
abbrev a : F := FreeGroup.of false
abbrev b : F := FreeGroup.of true

section
variable {G : Type*} [Group G]

def pair (X Y : G) : F →* G := FreeGroup.lift (fun i => if i then Y else X)

def Marked (X Y : G) : Prop := Function.Injective (pair X Y)

@[simp] theorem pair_a (X Y : G) : pair X Y a = X := by simp [pair, a]
@[simp] theorem pair_b (X Y : G) : pair X Y b = Y := by simp [pair, b]

theorem pair_comp (X Y : G) (u v : F) :
    (pair X Y).comp (pair u v) = pair (pair X Y u) (pair X Y v) := by
  apply FreeGroup.ext_hom
  intro i
  cases i <;> simp [pair]

theorem marked_substitution {X Y : G} (h : Marked X Y) {u v : F}
    (A B : G) (ht : Marked (pair A B u) (pair A B v)) :
    Marked (pair X Y u) (pair X Y v) := by
  unfold Marked at ht ⊢
  rw [← pair_comp] at ht ⊢
  exact h.comp (fun x y he => ht (congrArg (pair A B) he))

theorem marked_identity : Marked a b := by
  have he : pair a b = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [pair, a, b]
  rw [Marked,he]
  exact fun _ _ h => h

theorem marked_shift {X Y : G} (n : ℤ) :
    Marked (X*Y^n) Y ↔ Marked X Y := by
  have step (A B : G) (k : ℤ) (h : Marked A B) : Marked (A*B^k) B := by
    have hf : Marked (a*b^k) b := by
      have h₀ : (pair (a*b^(-k)) b).comp (pair (a*b^k) b) = pair a b := by
        rw [pair_comp]
        simp [zpow_neg, mul_assoc]
      exact fun _ _ he => marked_identity (by rw [← h₀]; exact congrArg (pair (a*b^(-k)) b) he)
    have hh : Marked (pair A B (a*b^k)) (pair A B b) := by
      rw [Marked, ← pair_comp]
      exact h.comp hf
    simpa using hh
  refine ⟨fun h => ?_,step X Y n⟩
  simpa [zpow_neg, mul_assoc] using step (X*Y^n) Y (-n) h

theorem marked_flip {X Y : G} : Marked X Y⁻¹ ↔ Marked X Y := by
  have step (A B : G) (h : Marked A B) : Marked A B⁻¹ := by
    have hf : Marked a b⁻¹ := by
      have h₀ : (pair a b⁻¹).comp (pair a b⁻¹) = pair a b := by rw [pair_comp]; simp
      exact fun _ _ he => marked_identity (by rw [← h₀]; exact congrArg (pair a b⁻¹) he)
    have hh : Marked (pair A B a) (pair A B b⁻¹) := by
      rw [Marked, ← pair_comp]
      exact h.comp hf
    simpa using hh
  exact ⟨fun h => by simpa using step X Y⁻¹ h, step X Y⟩

theorem not_marked_of_commute {X Y : G} (h : X*Y = Y*X) : ¬ Marked X Y := by
  intro hf
  have hh : a*b = b*a := hf (by simp [h])
  have hn : freeWord [.a,.b,.ai,.bi] ≠ 1 :=
    freeWord_ne_one (by unfold Reduced; decide) (by decide)
  have e : freeWord [.a,.b,.ai,.bi] = a*b*a⁻¹*b⁻¹ := by
    simp [freeWord, a, b, FreeGroup.mul_mk, FreeGroup.of, FreeGroup.inv_mk,
      FreeGroup.invRev, signed]
  apply hn
  rw [e,hh,mul_assoc b a, mul_inv_cancel, mul_one, mul_inv_cancel]

theorem marked_of_kernel {X Y : G}
    (h : ∀ g : F, pair X Y g = 1 → g = 1) : Marked X Y := by
  intro u v he
  exact div_eq_one.mp (h (u/v) (by rw [map_div]; exact div_eq_one.mpr he))

end

def decode : Bool × Bool → Letter
  | (false,true) => .a
  | (false,false) => .ai
  | (true,true) => .b
  | (true,false) => .bi

theorem encode_decode (w : List (Bool × Bool)) : (w.map decode).map signed = w := by
  have h : signed ∘ decode = id := by
    funext s
    obtain ⟨i,j⟩ := s
    cases i <;> cases j <;> rfl
  rw [List.map_map,h,List.map_id]

theorem reduced_decode {w : List (Bool × Bool)} (hw : FreeGroup.IsReduced w) :
    Reduced (w.map decode) := by
  rw [Reduced,List.isChain_map]
  apply List.IsChain.imp _ hw
  rintro ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem reduced_representative {g : F} (hg : g ≠ 1) :
    ∃ w : Word, Reduced w ∧ w ≠ [] ∧ freeWord w = g := by
  refine ⟨g.toWord.map decode, reduced_decode FreeGroup.isReduced_toWord, ?_,?_⟩
  · simpa [FreeGroup.toWord_eq_nil_iff] using hg
  · rw [freeWord,encode_decode,FreeGroup.mk_toWord]

def upper (d : ℚ) : SL2Q := ⟨!![1,d;0,1],by simp [Matrix.det_fin_two]⟩
def lower (d : ℚ) : SL2Q := ⟨!![1,0;d,1],by simp [Matrix.det_fin_two]⟩
def standard (t : ℚ) : SL2Q := ⟨!![t,-1;1,0],by simp [Matrix.det_fin_two]⟩

@[simp] theorem upper_val (d : ℚ) : (upper d).val = !![1,d;0,1] := rfl
@[simp] theorem lower_val (d : ℚ) : (lower d).val = !![1,0;d,1] := rfl
@[simp] theorem standard_val (t : ℚ) : (standard t).val = !![t,-1;1,0] := rfl

theorem two_shears (q : ℚ) : Marked (lower q) (upper 1) ↔ 4 ≤ |q| := by
  have he : pair (lower q) (upper 1) = representationQ q := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [pair,representationQ] <;> rfl
  constructor
  · intro h
    by_contra! hl
    by_cases hz : q = 0
    · subst q
      have ho : lower 0 = 1 := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp
      exact not_marked_of_commute (by rw [ho,one_mul,mul_one]) h
    rw [Marked,he] at h
    exact not_injectiveQ_of_relation (LU.Relative.rational_relation q hz hl) h
  · intro hl
    apply marked_of_kernel
    intro g hg
    by_contra hn
    obtain ⟨w,hw,hw',rfl⟩ := reduced_representative hn
    rw [he] at hg
    have hr : representation (q:ℝ) (freeWord w) = 1 := by
      rw [← realEmbedding_representationQ, MonoidHom.comp_apply, hg, map_one]
    have hv : eval (q:ℝ) w = 1 := by rw [← representation_eval,hr]; rfl
    have hq : q ≠ 0 := fun h => by norm_num [h] at hl
    have hh := LU.Continuant.syllable_gap hq hw hw' hv
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl)
      (sq_nonneg (LU.Continuant.syllableCount w : ℚ))
    linarith

end LU.Parabolic
