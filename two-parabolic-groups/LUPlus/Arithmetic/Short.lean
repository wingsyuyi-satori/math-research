module

public import LUPlus.Arithmetic.LargeFraction
public import LUPlus.Arithmetic.SmallFraction
public import LUPlus.Arithmetic.UnitFraction

@[expose] public section

/-!
# Lengths of fractional translations

A syllable is a nonzero integer power of one generator. Both initial
generators are allowed. A fractional translation cannot have an
empty list. Stripping powers of the upper generator from the two
ends preserves the fractional part.
-/
namespace LU.Arithmetic

open LU.Parabolic Matrix.SpecialLinearGroup
open LU.Continuant hiding upper

def shiftLengths (q : ℚ) : Set ℕ :=
  {k | ∃ b w x, Nonzero w ∧ w.length = k ∧ (∀ a : ℤ, x ≠ (a:ℚ)) ∧
    alt q b w = (upper x).val}

/-- Switch the sign of all lower exponents. -/
def negateLower : Bool → List ℤ → List ℤ
  | _, [] => []
  | b, n :: w => (if b then n else -n) :: negateLower (!b) w

theorem negateLower_spec (q : ℚ) (b : Bool) (w : List ℤ) (hw : Nonzero w) :
    Nonzero (negateLower b w) ∧ (negateLower b w).length = w.length ∧
    alt (-q) b (negateLower b w) = alt q b w := by
  induction w generalizing b with
  | nil => exact ⟨hw,rfl,rfl⟩
  | cons n w ih =>
    obtain ⟨hn,hs⟩ := (nonzero_cons _ _).mp hw
    obtain ⟨hm,hl,he⟩ := ih (!b) hs
    rw [negateLower,nonzero_cons,List.length_cons,List.length_cons,hl,alt,he,alt]
    refine ⟨⟨?_,hm⟩,rfl,?_⟩ <;> cases b <;> simp [block,hn]

theorem shiftLengths_neg (q : ℚ) : shiftLengths (-q) = shiftLengths q := by
  have sub (r : ℚ) : shiftLengths r ⊆ shiftLengths (-r) := by
    rintro k ⟨b,w,x,hw,rfl,hx,he⟩
    obtain ⟨hm,hl,hv⟩ := negateLower_spec r b w hw
    exact ⟨b,negateLower b w,x,hm,hl,hx,hv.trans he⟩
  exact Set.Subset.antisymm (by simpa using sub (-q)) (sub q)

private theorem one_div_int {n : ℤ} (hn : 1 < |n|) :
    ∀ k : ℤ, 1 / (n:ℚ) ≠ (k:ℚ) := by
  rw [Int.abs_eq_natAbs] at hn
  intro k he
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h : (n:ℚ) * k = 1 := (mul_comm _ _).trans ((div_eq_iff hn').mp he).symm
  have hs : n*k = 1 := by exact_mod_cast h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hs with h|h <;> omega

/-- The exact target length for the square family. -/
def squareCost (n : ℤ) : ℕ := if n % 2 = 0 ∨ n = 3 ∨ n = 5 then 5 else 7

private theorem even_word (n k : ℤ) (hn : 1 < |n|) (he : n = 2*k) :
    5 ∈ shiftLengths (square n) := by
  have h := hn
  rw [Int.abs_eq_natAbs] at h
  have hn0 : n ≠ 0 := by omega
  have hx : (n:ℚ) ≠ 0 := by exact_mod_cast hn0
  have hk : (n:ℚ)/2 = (k:ℚ) := by rw [he]; push_cast; ring
  refine ⟨false,[-(n^2),1,-1,-k,2*n],1/(2*(n:ℚ)),?_,rfl,?_,?_⟩
  · have hk0 : k ≠ 0 := by omega
    simp [Nonzero,hn0,hk0]
  · have hn2 : 1 < |2*n| := by rw [abs_mul]; norm_num; omega
    simpa using one_div_int hn2
  · have v := congrArg Subtype.val (even_identity hx)
    simp only [coe_mul,mul_assoc,hk,upper_val,lower_val] at v
    simpa [alt,block,mul_assoc] using v

private theorem odd_word (n j : ℤ) (hn : 1 < |n|) (he : n+1 = 2*j) :
    7 ∈ shiftLengths (square n) := by
  have h := hn
  rw [Int.abs_eq_natAbs] at h
  have hn0 : n ≠ 0 := by omega
  have hx : (n:ℚ) ≠ 0 := by exact_mod_cast hn0
  have hj : ((n:ℚ)+1)/2 = (j:ℚ) := by
    have hs : (n:ℚ)+1=2*j := by exact_mod_cast he
    rw [hs]; ring
  refine ⟨false,[-n,n,j,1,-1,-(n^2),j],1/(n:ℚ),?_,rfl,one_div_int hn,?_⟩
  · have hj0 : j ≠ 0 := by omega
    simp [Nonzero,hn0,hj0]
  · have v := congrArg Subtype.val (odd_identity hx)
    simp only [coe_mul,mul_assoc,hj,upper_val,lower_val] at v
    simpa [alt,block,mul_assoc] using v

theorem squareCost_mem (n : ℤ) (hn : 1 < |n|) :
    squareCost n ∈ shiftLengths (square n) := by
  unfold squareCost
  split
  · rename_i hs
    rcases hs with he|rfl|rfl
    · exact even_word n (n/2) hn (by omega)
    · refine ⟨false,[18,1,-1,-2,-9],-1/9,by simp [Nonzero],rfl,?_,?_⟩
      · intro k he
        have h : (-1:ℚ) = k*9 := (div_eq_iff (by norm_num : (9:ℚ) ≠ 0)).mp he
        have h' : (-1:ℤ)=k*9 := by exact_mod_cast h
        omega
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [alt,block,square,Matrix.mul_apply,Fin.sum_univ_two]
    · refine ⟨false,[25,-1,2,-5,5],2/5,by simp [Nonzero],rfl,?_,?_⟩
      · intro k he
        have h : (2:ℚ) = k*5 := (div_eq_iff (by norm_num : (5:ℚ) ≠ 0)).mp he
        have h' : (2:ℤ)=k*5 := by exact_mod_cast h
        omega
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [alt,block,square,Matrix.mul_apply,Fin.sum_univ_two]
  · exact odd_word n ((n+1)/2) hn (by omega)

theorem trim_length {q : ℚ} {k : ℕ} (hk : k ∈ shiftLengths q) :
    ∃ ns : List ℤ, Nonzero ns ∧ ns.length ≤ k ∧ ns.length % 2 = 1 ∧
      alt q false ns 1 0 = 0 ∧ alt q false ns 1 1 = 1 := by
  obtain ⟨b,w,x,hw,rfl,hx,he⟩ := hk
  have left : ∃ (ns : List ℤ) (y : ℚ), Nonzero ns ∧ ns.length ≤ w.length ∧
      (∀ r : ℤ, y ≠ (r:ℚ)) ∧ alt q false ns = (upper y).val := by
    cases b with
    | false => exact ⟨w,x,hw,le_rfl,hx,he⟩
    | true =>
      cases w with
      | nil => exact ⟨[],x,hw,le_rfl,hx,he⟩
      | cons m w =>
        refine ⟨w,x-m,((nonzero_cons _ _).mp hw).2,by simp,?_,?_⟩
        · intro r h
          apply hx (r+m)
          rw [Int.cast_add,sub_eq_iff_eq_add.mp h]
        · change (upper m).val * alt q false w = (upper x).val at he
          rw [show x - m = -(m:ℚ)+x by ring,← add_upper,coe_mul,← he,← mul_assoc,
            ← coe_mul,upper_neg,inv_mul_cancel,coe_one,one_mul]
  obtain ⟨ns,y,hs,hl,hy,hv⟩ := left
  by_cases ho : ns.length % 2 = 1
  · exact ⟨ns,hs,hl,ho,by rw [hv]; rfl,by rw [hv]; rfl⟩
  induction ns using List.reverseRecOn with
  | nil =>
    exfalso
    apply hy 0
    simpa [alt] using (congrArg (fun M : QMat => M 0 1) hv).symm
  | append_singleton ns m _ =>
    simp only [List.length_append,List.length_singleton] at ho hl
    have hn : ns.length % 2 = 1 := by omega
    refine ⟨ns,fun k h => hs k (List.mem_append_left _ h),by omega,hn,?_⟩
    rw [alt_snoc,ite_eq_right (by omega : ns.length % 2 ≠ 0)] at hv
    change alt q false ns * (upper m).val = (upper y).val at hv
    have hu : alt q false ns = (upper (y-m)).val := by
      rw [sub_eq_add_neg,← add_upper,coe_mul,← hv,mul_assoc,← coe_mul,upper_neg,
        mul_inv_cancel,coe_one,mul_one]
    rw [hu]
    exact ⟨rfl,rfl⟩

theorem five_fraction {q : ℚ} (hq : q ≠ 0)
    (a b c d e : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hl : alt q false [a,b,c,d,e] 1 0 = 0)
    (hr : alt q false [a,b,c,d,e] 1 1 = 1) :
    d ∣ a*b ∧ q = -1/((a:ℚ)*b) - 1/((b:ℚ)*c) - 1/((c:ℚ)*d) := by
  simp [alt,block,Matrix.mul_apply,Fin.sum_univ_two] at hl hr
  have h1 : (a:ℚ)*b + c*d + a*d + q*a*b*c*d = 0 := by
    apply (mul_eq_zero.mp (show q * ((a:ℚ)*b + c*d + a*d + q*a*b*c*d) = 0 by
      linear_combination hr)).resolve_left hq
  have h0 : (a:ℚ) + c + q*a*b*c + e = 0 := by
    apply (mul_eq_zero.mp (show q * ((a:ℚ) + c + q*a*b*c + e) = 0 by
      linear_combination hl - q*e*hr)).resolve_left hq
  constructor
  · have h : (a:ℚ)*b = d*e := by linear_combination h1 - d*h0
    exact ⟨e,by exact_mod_cast h⟩
  · have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
    have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
    have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
    field_simp
    linear_combination h1

theorem shiftLength_lower {q : ℚ} (hq : q ≠ 0) {k : ℕ} (hk : k ∈ shiftLengths q) :
    5 ≤ k ∧ (k < 7 → ∃ a b c d : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      d ∣ a*b ∧ q = -1/((a:ℚ)*b) - 1/((b:ℚ)*c) - 1/((c:ℚ)*d)) := by
  by_cases hb : 7 ≤ k
  · exact ⟨by omega,fun h => by omega⟩
  obtain ⟨w,hw,hl,ho,h0,h1⟩ := trim_length hk
  have hk' : w.length = 1 ∨ w.length = 3 ∨ w.length = 5 := by omega
  rcases hk' with h|h|h
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    have ha : a ≠ 0 := hw _ (by simp)
    simp [alt,block,hq,ha] at h0
  · obtain ⟨a,u,rfl,hu⟩ := List.length_eq_succ_iff.mp h
    obtain ⟨b,v,rfl,hv⟩ := List.length_eq_succ_iff.mp hu
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hv
    have ha : a ≠ 0 := hw _ (by simp)
    have hb' : b ≠ 0 := hw _ (by simp)
    simp [alt,block,Matrix.mul_apply,Fin.sum_univ_two,hq,ha,hb'] at h1
  · have hk5 : 5 ≤ k := by omega
    obtain ⟨a,u,rfl,hu⟩ := List.length_eq_succ_iff.mp h
    obtain ⟨b,v,rfl,hv⟩ := List.length_eq_succ_iff.mp hu
    obtain ⟨c,s,rfl,hs⟩ := List.length_eq_succ_iff.mp hv
    obtain ⟨d,t,rfl,ht⟩ := List.length_eq_succ_iff.mp hs
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp ht
    obtain ⟨ha,hb',hc,hd,_⟩ := (by simpa only [nonzero_cons] using hw :
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ Nonzero [])
    exact ⟨hk5,fun _ => ⟨a,b,c,d,ha,hb',hc,hd,
      five_fraction hq a b c d e ha hb' hc hd h0 h1⟩⟩

/-- A length-five list with diagonal one is impossible in the long case.
There is no restriction on the upper-right entry. -/
theorem five_excluded (n : ℤ) (hn : 1 < |n|) (ho : n % 2 = 1)
    (h3 : n ≠ 3) (h5 : n ≠ 5) (a b c d : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hdv : d ∣ a*b)
    (hs : square n = -1/((a:ℚ)*b) - 1/((b:ℚ)*c) - 1/((c:ℚ)*d)) :
    False := by
  by_cases hu : |a*b| = 1 ∨ |b*c| = 1 ∨ |c*d| = 1
  · exact no_unit_fraction n a b c d hn ho h3 h5 ha hb hc hd hdv hs hu
  have hp : 0 < |a*b| := abs_pos.mpr (mul_ne_zero ha hb)
  have hq : 0 < |b*c| := abs_pos.mpr (mul_ne_zero hb hc)
  have hr : 0 < |c*d| := abs_pos.mpr (mul_ne_zero hc hd)
  have hf : ((n:ℚ)-1)^2 / (n:ℚ)^2 =
      -1/((a*b:ℤ):ℚ) - 1/((b*c:ℤ):ℚ) - 1/((c*d:ℤ):ℚ) := by
    simpa only [square,Int.cast_mul] using hs
  by_cases hm : 13 ≤ |n|
  · exact no_large_fraction n (a*b) (b*c) (c*d) hm ho (by omega) (by omega) (by omega) hf
  · exact no_small_fraction n (a*b) (b*c) (c*d) hn (by omega) ho h3 h5
      (by omega) (by omega) (by omega) hf

/-- Exact minimum over both possible starts and all nonzero exponents. -/
theorem square_minimum (n : ℤ) (hn : 1 < |n|) (q : ℚ)
    (hq : q = square n ∨ q = -(square n)) :
    IsLeast (shiftLengths q) (squareCost n) := by
  have hs : shiftLengths q = shiftLengths (square n) := by
    rcases hq with rfl|rfl
    · rfl
    · exact shiftLengths_neg _
  rw [hs]
  refine ⟨squareCost_mem n hn,?_⟩
  intro k hk
  have hh := hn
  rw [Int.abs_eq_natAbs] at hh
  have h0 : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : (n:ℚ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
  have hnz : square n ≠ 0 := div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h1))
    (pow_ne_zero _ h0)
  obtain ⟨hl,hd⟩ := shiftLength_lower hnz hk
  unfold squareCost
  split
  · exact hl
  · rename_i h
    by_contra! hlt
    obtain ⟨a,b,c,d,ha,hb,hc,hd',hv,hf⟩ := hd hlt
    exact five_excluded n hn (by omega) (by omega) (by omega) a b c d
      ha hb hc hd' hv hf

end LU.Arithmetic
