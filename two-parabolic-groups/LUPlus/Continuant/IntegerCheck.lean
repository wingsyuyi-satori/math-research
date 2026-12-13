module

public import LUPlus.Continuant.Table13

@[expose] public section
/-!
# Integer certificates for continuants and matrix identities

Clearing one factor of the denominator per step permits reduction by
the kernel on lists of large signed exponents. The checker is separate
from the search and the correctness statements concern rational matrices.
-/

namespace LU.Continuant

def integerRev (s t : ℕ) : List ℤ → ℤ × ℤ
  | [] => (1,0)
  | n :: ns =>
    let p := integerRev s t ns
    (n * (if ns.length % 2 = 0 then (t:ℤ) else s) * p.1 + (t:ℤ) * p.2,
      (t:ℤ) * p.1)

def integralPair (s t : ℕ) (ns : List ℤ) := integerRev s t ns.reverse

theorem integralPair_eq (s t : ℕ) (ht : t ≠ 0) (ns : List ℤ) :
    (((integralPair s t ns).1:ℚ) = (t:ℚ)^ns.length * D (s/t) ns) ∧
    (((integralPair s t ns).2:ℚ) = (t:ℚ)^ns.length * prevD (s/t) ns) := by
  have hp : (t:ℚ) ≠ 0 := by exact_mod_cast ht
  induction ns using List.reverseRecOn with
  | nil => simp [integralPair,integerRev]
  | append_singleton ns n ih =>
    have h : integralPair s t (ns ++ [n]) =
        (n * (if ns.length % 2 = 0 then (t:ℤ) else s) * (integralPair s t ns).1 +
          (t:ℤ) * (integralPair s t ns).2,(t:ℤ) * (integralPair s t ns).1) := by
      simp [integralPair,integerRev]
    rw [h,List.length_append,List.length_singleton,pow_succ,D_snoc,prevD_snoc]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ih.1,ih.2]
    split <;> push_cast <;> constructor <;> field_simp

def zeroCheck (s t : ℕ) (ns : List ℤ) : Bool :=
  ns.length % 2 == 1 && ns.all (fun n => n != 0) && (integralPair s t ns).1 == 0

theorem zeroCheck_spec {s t : ℕ} (ht : t ≠ 0) {ns : List ℤ}
    (h : zeroCheck s t ns = true) :
    ns.length % 2 = 1 ∧ Nonzero ns ∧ D (s/t) ns = 0 := by
  simp only [zeroCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne] at h
  obtain ⟨⟨hl,hn⟩,hd⟩ := h
  refine ⟨hl,hn,?_⟩
  have hx := (integralPair_eq s t ht ns).1
  rw [hd, Int.cast_zero] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left
    (pow_ne_zero _ (by exact_mod_cast ht : (t:ℚ) ≠ 0))

open Polynomial in
theorem zeroCheck_root {s t : ℕ} (ht : t ≠ 0) {ns : List ℤ}
    (h : zeroCheck s t ns = true) (u : ℂ) (hu : u^2 = -((s:ℂ)/t)) :
    Nonzero ns ∧ (K ns).natDegree = ns.length ∧
    (K ns).eval₂ (Int.castRingHom ℂ) u = 0 := by
  obtain ⟨hl,hn,hd⟩ := zeroCheck_spec ht h
  exact ⟨hn,K_degree hn,K_root_of_D (m:=ns.length/2) (by omega) hd u (by simpa using hu)⟩

def matrixCheck (s t : ℕ) (ns : List ℤ) : Bool :=
  ns.length != 0 && ns.length % 2 == 0 && ns.all (fun n => n != 0) &&
  integralPair s t ns == ((t:ℤ)^ns.length,0) &&
  integralPair s t ns.tail == (0,(t:ℤ)^ns.tail.length)

theorem matrixCheck_spec {s t : ℕ} (ht : t ≠ 0) {ns : List ℤ}
    (h : matrixCheck s t ns = true) :
    ns ≠ [] ∧ Nonzero ns ∧ ns.length % 2 = 0 ∧ alt (s/t) true ns = 1 := by
  simp only [matrixCheck, Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hne,hl⟩,hn⟩,hf⟩,hb⟩ := h
  refine ⟨by simpa using hne,hn,hl,?_⟩
  have hi (l : List ℤ) : (t:ℚ)^l.length ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast ht : (t:ℚ) ≠ 0)
  have hf' := integralPair_eq s t ht ns
  have hb' := integralPair_eq s t ht ns.tail
  rw [hf] at hf'
  rw [hb] at hb'
  simp only [Int.cast_zero, Int.cast_pow, Int.cast_natCast] at hf' hb'
  have h₀ : D (s/t) ns = 1 :=
    mul_left_cancel₀ (hi ns) (hf'.1.symm.trans (mul_one _).symm)
  have h₁ : prevD (s/t) ns = 0 := (mul_eq_zero.mp hf'.2.symm).resolve_left (hi ns)
  have h₂ : D (s/t) ns.tail = 0 := (mul_eq_zero.mp hb'.1.symm).resolve_left (hi ns.tail)
  have h₃ : prevD (s/t) ns.tail = 1 :=
    mul_left_cancel₀ (hi ns.tail) (hb'.2.symm.trans (mul_one _).symm)
  have hu := (alt_row (s/t) true ns).1 hl
  have hv := (alt_row (s/t) false ns.tail).2 (by rw [List.length_tail]; omega)
  rw [h₀,h₁,mul_zero] at hu
  rw [h₂,h₃,mul_zero] at hv
  cases ns with
  | nil => contradiction
  | cons n ns =>
    have he := alt_tail_row (s/t) true n ns
    simp only [List.tail_cons,Bool.not_true,Bool.not_false,row,↓reduceIte,Bool.false_eq_true] at hu hv he
    ext i j
    fin_cases i <;> fin_cases j <;> simp [he,hu.1,hu.2,hv.1,hv.2]

/-- The triangular return does more than give a relation if its diagonal
is not a sign, or is one and the inner continuant is nonintegral. -/
def useful (s t : ℕ) (ns : List ℤ) : Bool :=
  let l := ns.tail.dropLast
  let u := (integralPair s t ns).2
  (u*u != ((t:ℤ)^ns.length)^2) ||
    (u == (t:ℤ)^ns.length && (integralPair s t l).1 % ((t:ℤ)^l.length) != 0)

theorem useful_strong {s t : ℕ} (ht : t ≠ 0) {ns : List ℤ} (h : useful s t ns = true) :
    (prevD (s/t) ns)^2 ≠ 1 ∨ prevD (s/t) ns = 1 ∧ ∀ z : ℤ, D (s/t) ns.tail.dropLast ≠ (z:ℚ) := by
  simp only [useful, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with hu|⟨hu,he⟩
  · left
    intro hq
    apply hu
    have eq : ((integralPair s t ns).2:ℚ)*((integralPair s t ns).2:ℚ) =
        ((t:ℚ)^ns.length)^2 := by
      rw [← sq, (integralPair_eq s t ht ns).2,mul_pow,hq,mul_one]
    exact_mod_cast eq
  · right
    refine ⟨?_,?_⟩
    · have heq := (integralPair_eq s t ht ns).2
      rw [hu,Int.cast_pow,Int.cast_natCast] at heq
      exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast ht : (t:ℚ) ≠ 0))
        (heq.symm.trans (mul_one _).symm)
    intro z hq
    apply he
    apply Int.emod_eq_zero_of_dvd
    refine ⟨z,?_⟩
    have hh := (integralPair_eq s t ht ns.tail.dropLast).1
    rw [hq] at hh
    exact_mod_cast hh

theorem useful_spec {s t : ℕ} (ht : t ≠ 0) {ns : List ℤ} (h : useful s t ns = true) :
    (prevD (s/t) ns)^2 ≠ 1 ∨ ∀ z : ℤ, D (s/t) ns.tail.dropLast ≠ (z:ℚ) :=
  (useful_strong ht h).imp_right And.right

end LU.Continuant
