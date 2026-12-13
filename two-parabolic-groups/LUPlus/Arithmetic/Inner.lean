module

public import LUPlus.Arithmetic.NormalForm
public import LUPlus.Continuant.Interval

@[expose] public section

/-!
# Prescribing the value of the inner continuant

The whole set of admissible values is the upper translation group
inside the open rational interval. Outside it there are no lists.
We use a nonempty normalized identity to restore the integral powers
removed at the ends of a word.
-/
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup
open LU.Continuant hiding upper

theorem alt_append (q : ℚ) (b : Bool) (u v : List ℤ) :
    alt q b (u ++ v) =
      alt q b u * alt q (if u.length % 2 = 0 then b else !b) v := by
  induction u generalizing b with
  | nil => simp [alt]
  | cons n u ih =>
    rw [List.cons_append,alt,ih,alt,List.length_cons,mul_assoc]
    by_cases h : u.length % 2 = 0
    · rw [ite_eq_left h,ite_eq_right (by omega : (u.length+1)%2 ≠ 0)]
    · rw [ite_eq_right h,ite_eq_left (by omega : (u.length+1)%2 = 0), Bool.not_not]

theorem join_shift {q x y : ℚ} {u v : List ℤ} (hu : u.length % 2 = 1)
    (he : alt q false u = (upper x).val) (hf : alt q false v = (upper y).val)
    (m : ℤ) :
    alt q false (u ++ m :: v) = (upper (x+m+y)).val := by
  rw [alt_append,ite_eq_right (by omega : u.length % 2 ≠ 0),he,alt]
  change (upper x).val * ((upper m).val * alt q false v) = _
  rw [hf,← mul_assoc,← coe_mul,← coe_mul,add_upper,add_upper]

theorem represented.join {q x y : ℚ} (hx : represented q x)
    (hy : represented q y) {m : ℤ} (hm : m ≠ 0) : represented q (x+m+y) := by
  obtain ⟨u,hn,ho,he⟩ := hx
  obtain ⟨v,hn',ho',he'⟩ := hy
  refine ⟨u ++ m :: v,?_,?_,join_shift ho he he' m⟩
  · simp only [Nonzero,List.mem_append,List.mem_cons] at *
    rintro n (h|rfl|h)
    · exact hn _ h
    · exact hm
    · exact hn' _ h
  · rw [List.length_append,List.length_cons]; omega

theorem represented.mem {q x : ℚ} (h : represented q x) : upper x ∈ group q := by
  obtain ⟨ns,_,_,he⟩ := h
  obtain ⟨g,hg,hv⟩ := alt_mem q false ns
  have heq : g = upper x := Subtype.ext (hv.trans he)
  rwa [← heq]

private theorem represented_some_int {q y : ℚ} (hy : represented q y) :
    ∃ a : ℤ, represented q (a:ℚ) := by
  have rep (i : ℕ) : represented q (((i:ℚ)+1)*y+i) := by
    induction i with
    | zero => simpa using hy
    | succ i ih =>
      convert ih.join hy (m:=1) one_ne_zero using 1
      push_cast
      ring
  have hi := rep (y.den-1)
  have h1 : ((y.den-1:ℕ):ℚ) + 1 = (y.den:ℚ) := by
    exact_mod_cast Nat.sub_add_cancel y.den_pos
  rw [h1,Rat.den_mul_eq_num] at hi
  exact ⟨y.num+((y.den-1:ℕ):ℤ),by simpa only [Int.cast_add,Int.cast_natCast]⟩

theorem represented.integers {q y : ℚ} (hy : represented q y) (n : ℤ) :
    represented q (n:ℚ) := by
  obtain ⟨a,ha⟩ := represented_some_int hy
  obtain ⟨b,c,hb,hc,h⟩ :
      ∃ b c : ℤ, b ≠ 0 ∧ c ≠ 0 ∧ a+b+a+c+a = n := by
    by_cases he : n = 3*a+1
    · exact ⟨2,-1,by decide,by decide,by omega⟩
    · exact ⟨1,n-3*a-1,one_ne_zero,by omega,by omega⟩
  have h' : (a:ℚ)+b+a+c+a = n := by exact_mod_cast h
  rw [← h']
  exact (ha.join ha hb).join ha hc

theorem represented.of_mem {q y : ℚ} (hy : represented q y) {x : ℚ}
    (h : upper x ∈ group q) : represented q x := by
  by_cases hx : ∃ a : ℤ, x = (a:ℚ)
  · obtain ⟨a,rfl⟩ := hx
    exact hy.integers a
  push Not at hx
  obtain ⟨a,ha⟩ := normalized_shift hx h
  by_cases h0 : a = 0
  · simpa [h0] using ha
  have hr := ha.join (hy.integers 0) h0
  simpa using hr

theorem inner_entry (q : ℚ) (ns : List ℤ) (h : 5 ≤ ns.length) (ho : ns.length % 2 = 1) :
    alt q false ns 0 1 = D q ns.tail.dropLast := by
  have hne : ns.tail ≠ [] := by
    intro hnil
    have hl : ns.tail.length = 0 := by simp [hnil]
    rw [List.length_tail] at hl
    omega
  have ht := (alt_row q true ns.tail).1 (by rw [List.length_tail]; omega)
  rw [prev_drop q hne] at ht
  cases ns with
  | nil => contradiction
  | cons m ns =>
    have hm := alt_tail_row q false m ns 1
    simp only [List.tail_cons,row,scale,Bool.not_false,Bool.not_true,↓reduceIte,
      Bool.false_eq_true,one_mul] at ht hm
    exact hm.trans ht.2

theorem normalized_data {q x : ℚ} {ns : List ℤ} (hq : q ≠ 0)
    (hn : Nonzero ns) (ho : ns.length % 2 = 1) (he : alt q false ns = (upper x).val) :
    5 ≤ ns.length ∧ D q ns = 0 ∧ prevD q ns = 1 ∧ D q ns.tail.dropLast = x := by
  have hr := (alt_row q false ns).2 ho
  change alt q false ns 1 1 = prevD q ns ∧ alt q false ns 1 0 = q * D q ns at hr
  rw [he] at hr
  have hp : prevD q ns = 1 := hr.1.symm
  have hd : D q ns = 0 := (mul_eq_zero.mp hr.2.symm).resolve_left hq
  have hl := length_lower hq hn ho hd hp
  refine ⟨hl,hd,hp,?_⟩
  rw [← inner_entry q ns hl ho,he]
  rfl

theorem normalized_values {q x : ℚ} (hq : q ≠ 0) :
    represented q x ↔ ∃ ns, Nonzero ns ∧ ns.length % 2 = 1 ∧ 5 ≤ ns.length ∧
      D q ns = 0 ∧ prevD q ns = 1 ∧ D q ns.tail.dropLast = x := by
  constructor
  · rintro ⟨ns,hn,ho,he⟩
    exact ⟨ns,hn,ho,normalized_data hq hn ho he⟩
  · rintro ⟨ns,hn,ho,hl,hd,hp,he⟩
    obtain ⟨g,_,hg⟩ := alt_mem q false ns
    have hr := (alt_row q false ns).2 ho
    change alt q false ns 1 1 = prevD q ns ∧ alt q false ns 1 0 = q * D q ns at hr
    rw [← hg,hd,hp,mul_zero] at hr
    have hb := (inner_entry q ns hl ho).trans he
    rw [← hg] at hb
    have ha := det_eq g
    rw [hr.1,hr.2,mul_one,mul_zero,sub_zero] at ha
    refine ⟨ns,hn,ho,?_⟩
    rw [← hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb,hr.1,hr.2]

end LU.Arithmetic
