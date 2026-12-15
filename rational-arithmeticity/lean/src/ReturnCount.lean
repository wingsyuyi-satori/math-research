module

public import IVBase.Support
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith

@[expose] public section

-- Source module PrimitiveColumn
section

/-!
# Clearing the first column only

A determinant k of two columns at denominator p^n is the lower-left
entry of the quotient after multiplying by p^(2n). If 0 < |k| < p^n,
removing every common factor from the resulting first column still
leaves at least p^n in its denominator.
-/

namespace Route.Return

open Claim.IV Claim.Greenberg Matrix.SpecialLinearGroup
open LU.Arithmetic.Greenberg.Denominator

variable {g h : SL ℚ} {p n D : ℕ} {A k : ℤ}

/-- A column at level n. The top entry is unrestricted. -/
def Primitive (g : SL ℚ) (p n B : ℕ) : Prop :=
  ∃ a u d : ℤ, 0 < d ∧ (p:ℤ)^n ∣ d ∧ IsCoprime a u ∧
    u ≠ 0 ∧ u.natAbs ≤ B ∧
    g.val 0 0 = (a:ℚ)/d ∧ g.val 1 0 = (u:ℚ)/d

theorem first_gcd (hc : Clears D g) (ha : (D:ℚ)*g.val 0 0 = A)
    (hk : (D:ℚ)*g.val 1 0 = k) : A.gcd k ∣ D^2 := by
  obtain ⟨b,hb⟩ := hc 0 1
  obtain ⟨d,hd⟩ := hc 1 1
  have he : (D:ℚ)^2 = A*(d:ℚ)-b*(k:ℚ) := by
    rw [←ha,←hb,←hk,←hd]
    have hdet := g.property
    rw [Matrix.det_fin_two] at hdet
    linear_combination -(D:ℚ)^2*hdet
  have hz : ((D:ℤ)^2) = A*d-b*k := by exact_mod_cast he
  have hh : (A.gcd k:ℤ) ∣ (D:ℤ)^2 := by
    rw [hz]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  exact_mod_cast hh

theorem primitive_column (hp : Nat.Prime p) (hc : Clears ((p^n)^2) g)
    (hk : (((p^n)^2:ℕ):ℚ)*g.val 1 0 = k) (hne : k ≠ 0) (hlt : k.natAbs < p^n) :
    Primitive g p n k.natAbs := by
  obtain ⟨A,ha⟩ := hc 0 0
  have hdiv := first_gcd hc ha hk
  let d := A.gcd k
  have hkd : d ∣ k.natAbs := by
    rw [← Int.natAbs_natCast d,Int.natAbs_dvd_natAbs]
    exact Int.gcd_dvd_right _ _
  have hk0 : 0 < k.natAbs := Int.natAbs_pos.mpr hne
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hkd hk0
  have hd1 : d < p^n := (Nat.le_of_dvd hk0 hkd).trans_lt hlt
  have hd2 : d ∣ p^n := by
    rw [←pow_mul,←pow_mul] at hdiv
    obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp).mp hdiv
    change d = p^r at hr
    rw [hr] at hd1 ⊢
    apply pow_dvd_pow
    exact le_of_not_ge (fun hn => (not_le.mpr hd1) (pow_le_pow_right₀ hp.one_le hn))
  obtain ⟨e,he⟩ := hd2
  have he0 : 0 < e := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at he
    exact (pow_ne_zero _ hp.ne_zero) he)
  obtain ⟨a,ha'⟩ := Int.gcd_dvd_left A k
  obtain ⟨u,hu'⟩ := Int.gcd_dvd_right A k
  change A = (d:ℤ)*a at ha'
  change k = (d:ℤ)*u at hu'
  have hu0 : u ≠ 0 := by intro hh; rw [hh,mul_zero] at hu'; exact hne hu'
  have hcop : IsCoprime a u := by
    refine ⟨A.gcdA k,A.gcdB k,?_⟩
    apply mul_left_cancel₀ (show (d:ℤ) ≠ 0 by positivity)
    rw [mul_one]
    calc
      _ = (d:ℤ)*a*A.gcdA k+(d:ℤ)*u*A.gcdB k := by ring
      _ = d := by rw [←ha',←hu']; exact (Int.gcd_eq_gcd_ab A k).symm
  have hfac : (((p^n)^2:ℕ):ℚ) = (d:ℚ)*((p:ℚ)^n*e) := by
    have h : (p^n)^2=d*(p^n*e) := by rw [sq,←mul_assoc,mul_comm d, mul_assoc,←he]
    exact_mod_cast h
  have hpc : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have hec : (p:ℚ)^n*e ≠ 0 := by positivity
  refine ⟨a,u,(p:ℤ)^n*e,by have := hp.pos; positivity,dvd_mul_right _ _,hcop,hu0,?_,?_,?_⟩
  · apply Nat.le_of_dvd hk0
    rw [hu',Int.natAbs_mul]
    exact dvd_mul_left _ _
  · rw [hfac,ha',Int.cast_mul,Int.cast_natCast] at ha
    push_cast
    apply (eq_div_iff hec).mpr
    apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by positivity)
    linear_combination ha
  · rw [hfac,hu',Int.cast_mul,Int.cast_natCast] at hk
    push_cast
    apply (eq_div_iff hec).mpr
    apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by positivity)
    linear_combination hk

theorem of_pair {G : Subgroup (SL ℚ)} (hp : Nat.Prime p)
    (hg : g ∈ G) (hh : h ∈ G) (hgc : Clears (p^n) g) (hhc : Clears (p^n) h)
    (hk : (((p^n)^2:ℕ):ℚ)*(g⁻¹*h).val 1 0 = k)
    (hne : k ≠ 0) (hlt : k.natAbs < p^n) :
    ∃ x ∈ G, Primitive x p n k.natAbs := by
  refine ⟨_,G.mul_mem (G.inv_mem hg) hh,primitive_column hp ?_ hk hne hlt⟩
  rw [sq]
  exact clears_mul (clears_inv hgc) hhc

end Route.Return
end

-- Source module ReturnCount
section

/-!
# A return from a count of distinct bounded matrices

Use two projective charts. One more integer label separates matrices
having exactly the same first direction in a rigid subgroup. This
avoids any trigonometric or word-counting assumption in the last
step of Section 7 of the paper.
-/

namespace Route.Return

open Claim.IV Claim.Greenberg Claim.Packing Matrix.SpecialLinearGroup
open LU.Arithmetic.Greenberg.Denominator

variable {G : Subgroup (SL ℚ)} {g h : SL ℚ}
variable {K D B p n : ℕ}

def Box (g : SL ℚ) : Prop := ∀ i j, |g.val i j| ≤ 4

def chart (g : SL ℚ) : Fin 2 :=
  if |g.val 1 0| ≤ |g.val 0 0| then 0 else 1

def slope (i : Fin 2) (g : SL ℚ) : ℚ := g.val (1-i) 0 / g.val i 0

def offset (i : Fin 2) (g : SL ℚ) : ℚ := g.val i 1 / g.val i 0

def label (K : ℕ) (g : SL ℚ) : Fin 2 × ℤ × ℤ :=
  (chart g,⌊(K:ℚ)*slope (chart g) g⌋,⌊offset (chart g) g⌋)

def labels (K : ℕ) : Finset (Fin 2 × ℤ × ℤ) :=
  Finset.univ ×ˢ (Finset.Icc (-(K:ℤ)) K ×ˢ Finset.Icc (-32:ℤ) 32)

theorem labels_card (K : ℕ) : (labels K).card = 130*(2*K+1) := by
  rw [labels,Finset.card_product,Finset.card_product,Int.card_Icc,Int.card_Icc,
    Finset.card_univ,Fintype.card_fin,show (32+1- -32:ℤ).toNat = 65 by decide]
  omega

theorem chart_max (g : SL ℚ) (i : Fin 2) : |g.val i 0| ≤ |g.val (chart g) 0| := by
  unfold chart
  split_ifs with h
  · fin_cases i
    · exact le_rfl
    · exact h
  · fin_cases i
    · exact le_of_not_ge h
    · exact le_rfl

theorem chart_bound (hg : Box g) :
    1 ≤ 8*|g.val (chart g) 0| := by
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  have he := abs_sub_le (g.val 0 0*g.val 1 1) 0 (g.val 0 1*g.val 1 0)
  rw [hd,abs_one,sub_zero,zero_sub,abs_neg,abs_mul,abs_mul] at he
  have hu := mul_le_mul (chart_max g 0) (hg 1 1) (abs_nonneg _) (abs_nonneg _)
  have hv := mul_le_mul (hg 0 1) (chart_max g 1) (abs_nonneg _) (by norm_num)
  linarith only [he,hu,hv]

theorem chart_ne (hg : Box g) : g.val (chart g) 0 ≠ 0 := by
  have h : 0 < |g.val (chart g) 0| := by linarith only [chart_bound hg]
  exact abs_pos.mp h

theorem floor_mem {x : ℚ} {T : ℕ} (hx : |x| ≤ T) :
    ⌊x⌋ ∈ Finset.Icc (-(T:ℤ)) T := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  apply Finset.mem_Icc.mpr
  refine ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg,Int.cast_natCast] using h₁),?_⟩
  have he := le_trans (Int.floor_le x) h₂
  exact_mod_cast he

theorem label_mem (K : ℕ) (hg : Box g) : label K g ∈ labels K := by
  have hp := abs_pos.mpr (chart_ne hg)
  have hs : |slope (chart g) g| ≤ 1 := by
    rw [slope,abs_div,div_le_iff₀ hp,one_mul]
    exact chart_max _ _
  have ht : |offset (chart g) g| ≤ (32:ℕ) := by
    rw [offset,abs_div,div_le_iff₀ hp]
    norm_num
    linarith only [hg (chart g) 1,chart_bound hg]
  have hx : |(K:ℚ)*slope (chart g) g| ≤ K := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg K)]
    exact mul_le_of_le_one_right (by positivity) hs
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
    ⟨floor_mem hx,by simpa only [label,Nat.cast_ofNat] using floor_mem ht⟩⟩

theorem offset_add {i : Fin 2} (ha : g.val i 0 ≠ 0) (z : ℤ) :
    offset i (g*U (z:ℚ)) = offset i g + (z:ℚ) := by
  rw [offset,offset,coe_mul]
  simp [Matrix.mul_apply,Fin.sum_univ_two,U]
  field_simp
  ring

theorem label_nonzero (hr : Rigid G) (hg : g ∈ G) (hh : h ∈ G)
    (hb : Box g) (hne : g ≠ h) (he : label K g = label K h) :
    (g⁻¹*h).val 1 0 ≠ 0 := by
  intro hz
  obtain ⟨z,heq⟩ := hr.2 _ (G.mul_mem (G.inv_mem hg) hh) hz
  have hrel := inv_mul_eq_iff_eq_mul.mp heq
  have hi : chart g = chart h := congrArg Prod.fst he
  have hx : ⌊offset (chart g) g⌋ = ⌊offset (chart h) h⌋ :=
    congrArg (fun t => t.2.2) he
  rw [←hi,hrel,offset_add (chart_ne hb),Int.floor_add_intCast] at hx
  have hz' : z=0 := by omega
  apply hne
  rw [hrel,hz',Int.cast_zero,show U (0:ℚ) = 1 by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [U],mul_one]

theorem det_chart (i : Fin 2) (hg : g.val i 0 ≠ 0) (hh : h.val i 0 ≠ 0) :
    |(g⁻¹*h).val 1 0| =
      |g.val i 0| * |h.val i 0| * |slope i h-slope i g| := by
  rw [slope,slope,coe_mul,coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two]
  fin_cases i
  · change g.val 0 0 ≠ 0 at hg
    change h.val 0 0 ≠ 0 at hh
    norm_num
    rw [←abs_mul,←abs_mul]
    congr 1
    field_simp
    ring
  · change g.val 1 0 ≠ 0 at hg
    change h.val 1 0 ≠ 0 at hh
    norm_num
    rw [←abs_mul,←abs_mul,←abs_neg (_ * (_ - _))]
    congr 1
    field_simp
    ring

theorem label_small (hg : Box g) (hh : Box h)
    (he : label K g = label K h) : (K:ℚ)*|(g⁻¹*h).val 1 0| ≤ 16 := by
  have hi : chart g = chart h := congrArg Prod.fst he
  have hx : ⌊(K:ℚ)*slope (chart g) g⌋ = ⌊(K:ℚ)*slope (chart h) h⌋ :=
    congrArg (fun t => t.2.1) he
  rw [←hi] at hx
  have ht : (K:ℚ)*|slope (chart g) h-slope (chart g) g| ≤ 1 := by
    rw [←abs_of_nonneg (show (0:ℚ) ≤ K by positivity),←abs_mul,mul_sub]
    have h₀ := Int.floor_le ((K:ℚ)*slope (chart g) g)
    have h₁ := Int.lt_floor_add_one ((K:ℚ)*slope (chart g) g)
    rw [hx] at h₀ h₁
    apply abs_le.mpr
    constructor <;> linarith only [h₀,h₁,Int.floor_le ((K:ℚ)*slope (chart g) h),
      Int.lt_floor_add_one ((K:ℚ)*slope (chart g) h)]
  rw [det_chart (chart g) (chart_ne hg) (hi.symm ▸ chart_ne hh),mul_left_comm]
  have hu := mul_le_mul (hg (chart g) 0) (hh (chart g) 0) (abs_nonneg _) (by norm_num)
  exact (mul_le_mul hu ht (by positivity) (by norm_num)).trans (by norm_num)

/-- The second label prevents a collision with equal direction. -/
theorem collision {S : Finset (SL ℚ)}
    (hr : Rigid G) (hS : ∀ g ∈ S, g ∈ G ∧ Box g ∧ Clears D g)
    (hcard : 130*(2*K+1) < S.card) (hD : 0 < D) :
    ∃ y ∈ G, Clears (D^2) y ∧ ∃ k : ℤ, ((D^2:ℕ):ℚ)*y.val 1 0 = k ∧
      k ≠ 0 ∧ K*k.natAbs ≤ 16*D^2 := by
  have hmap : ∀ g ∈ S, label K g ∈ labels K :=
    fun g hg => label_mem K (hS g hg).2.1
  rw [←labels_card] at hcard
  obtain ⟨g,hg,h,hh,hne,he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  obtain ⟨hgm,hgb,hgc⟩ := hS g hg
  obtain ⟨hhm,hhb,hhc⟩ := hS h hh
  have hc : Clears (D^2) (g⁻¹*h) := by
    rw [sq]
    exact clears_mul (clears_inv hgc) hhc
  have hz := label_nonzero hr hgm hhm hgb hne he
  obtain ⟨k,hk⟩ := hc 1 0
  refine ⟨_,G.mul_mem (G.inv_mem hgm) hhm,hc,k,hk,?_,?_⟩
  · intro he0
    apply mul_ne_zero (show (((D^2:ℕ):ℚ)) ≠ 0 by positivity) hz
    rw [hk,he0,Int.cast_zero]
  · have hu : (K:ℚ)*k.natAbs ≤ 16*(D:ℚ)^2 := by
      have ha : (k.natAbs:ℚ) = |(k:ℚ)| := by
        rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
      rw [ha,←hk,Nat.cast_pow,
        abs_mul,abs_of_nonneg (sq_nonneg (D:ℚ))]
      rw [mul_left_comm, mul_comm 16]
      exact mul_le_mul_of_nonneg_left (label_small hgb hhb he) (sq_nonneg _)
    exact_mod_cast hu

/-- A sufficient count with absolute constants and no distinctness hypothesis
on first columns. The matrices are a finset, so word multiplicities do not enter. -/
theorem count_to_column {S : Finset (SL ℚ)}
    (hp : Nat.Prime p) (hB : 0 < B) (hBp : B < p^n)
    (hr : Rigid G) (hS : ∀ g ∈ S, g ∈ G ∧ Box g ∧ Clears (p^n) g)
    (hcard : 5000*(p^n)^2 < S.card*B) :
    ∃ y ∈ G, Primitive y p n B := by
  let D := p^n
  let K := 16*D^2/B+1
  have hD : 0 < D := pow_pos hp.pos _
  have hBD : B ≤ D^2 := hBp.le.trans (le_self_pow₀ hD (by decide))
  have hlow : 16*D^2 ≤ K*B := by
    unfold K
    rw [add_mul,one_mul,mul_comm (_/B)]
    have hd := Nat.mod_add_div (16*D^2) B
    have := Nat.mod_lt (16*D^2) hB
    omega
  have hhigh : K*B ≤ 17*D^2 := by
    unfold K
    rw [add_mul,one_mul,mul_comm (_/B)]
    have hd := Nat.mod_add_div (16*D^2) B
    omega
  have hcnt : 130*(2*K+1) < S.card := by
    apply lt_of_mul_lt_mul_right _ hB.le
    calc
      _ = 260*(K*B)+130*B := by ring
      _ ≤ 5000*D^2 := by omega
      _ < _ := hcard
  obtain ⟨y,hy,hc,k,hk,hne,hb⟩ := collision hr hS hcnt hD
  have hu : k.natAbs ≤ B := le_of_mul_le_mul_left (hb.trans hlow)
    (Nat.succ_pos _)
  obtain ⟨a,u,d,hd,hdiv,hcop,hu0,huk,ha,hc'⟩ :=
    primitive_column hp hc hk hne (hu.trans_lt hBp)
  exact ⟨y,hy,a,u,d,hd,hdiv,hcop,hu0,huk.trans hu,ha,hc'⟩

end Route.Return
end
