module

public import IVBase.Translation

@[expose] public section

/-!
# Paper IV. Integral

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.Localization
section
namespace LU.Arithmetic.Local

open LU.Parabolic Matrix.SpecialLinearGroup

def loc (t : ℕ) : Subring ℚ where
  carrier := {x | ∃ (a : ℤ) (k : ℕ), x * (t : ℚ)^k = a}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,k,hx⟩ ⟨b,l,hy⟩
    refine ⟨a*t^l+b*t^k,k+l,?_⟩
    push_cast
    rw [pow_add,← hx,← hy]
    ring
  neg_mem' := by
    rintro x ⟨a,k,hx⟩
    exact ⟨-a,k,by rw [neg_mul, hx, Int.cast_neg]⟩
  mul_mem' := by
    rintro x y ⟨a,k,hx⟩ ⟨b,l,hy⟩
    refine ⟨a*b,k+l,?_⟩
    rw [pow_add, Int.cast_mul, ← hx, ← hy]
    ring

theorem mem_loc {t : ℕ} (ht : 1 < t) {x : ℚ} :
    x ∈ loc t ↔ ∃ (a : ℤ) (k : ℕ), x = (a : ℚ)/(t : ℚ)^k := by
  have ht0 : (t : ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨a,k,h⟩
    exact ⟨a,k,(eq_div_iff (pow_ne_zero k ht0)).mpr h⟩
  · rintro ⟨a,k,h⟩
    exact ⟨a,k,(eq_div_iff (pow_ne_zero k ht0)).mp h⟩

theorem oneOver_mem {t : ℕ} (ht : 1 < t) (k : ℕ) :
    (1 : ℚ)/(t : ℚ)^k ∈ loc t :=
  (mem_loc ht).mpr ⟨1,k,by simp⟩

theorem cancel_level {s : ℤ} {t : ℕ} (hc : s.natAbs.Coprime t)
    {z : ℤ} {x : ℚ} (hx : x ∈ loc t) (hz : (z : ℚ) = s*x) :
    s ∣ z := by
  obtain ⟨a,k,ha⟩ := hx
  have eq : (z : ℚ) * (t : ℚ)^k = s*a := by rw [hz,mul_assoc,ha]
  have he : z * (t : ℤ)^k = s*a := by exact_mod_cast eq
  exact Int.dvd_of_dvd_mul_left_of_gcd_one ⟨a,he⟩ (by
    rw [Int.gcd_def,Int.natAbs_pow,Int.natAbs_natCast]
    exact (hc.pow_right k).gcd_eq_one)

def ambient (t : ℕ) : Subgroup SL2Q where
  carrier := {g | ∀ i j, g.val i j ∈ loc t}
  one_mem' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  mul_mem' := by
    intro g h hg hh i j
    rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    exact (loc t).add_mem ((loc t).mul_mem (hg _ _) (hh _ _))
      ((loc t).mul_mem (hg _ _) (hh _ _))
  inv_mem' := by
    intro g hg i j
    rw [coe_inv,Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> first | exact hg _ _ | exact (loc t).neg_mem (hg _ _)

def level (s : ℤ) (t : ℕ) : Subgroup SL2Q where
  carrier := {g | ∃ a b c d : ℚ, a ∈ loc t ∧ b ∈ loc t ∧ c ∈ loc t ∧ d ∈ loc t ∧
    g.val = !![1+s*a,b;(s:ℚ)*c,1+s*d]}
  one_mem' := by
    refine ⟨0,0,0,0,by simp,by simp,by simp,by simp,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_mem' := by
    rintro g ⟨a,b,c,d,ha,hb,hc,hd,he⟩
    refine ⟨d,-b,-c,a,hd,(loc t).neg_mem hb,(loc t).neg_mem hc,ha,?_⟩
    rw [coe_inv,Matrix.adjugate_fin_two,he]
    simp
  mul_mem' := by
    rintro g h ⟨a,b,c,d,ha,hb,hc,hd,hg⟩ ⟨x,y,z,w,hx,hy,hz,hw,hh⟩
    have hs : (s : ℚ) ∈ loc t := ⟨s,0,by simp⟩
    have hsa := (loc t).add_mem (loc t).one_mem ((loc t).mul_mem hs ha)
    have hsd := (loc t).add_mem (loc t).one_mem ((loc t).mul_mem hs hd)
    have hsx := (loc t).add_mem (loc t).one_mem ((loc t).mul_mem hs hx)
    have hsw := (loc t).add_mem (loc t).one_mem ((loc t).mul_mem hs hw)
    refine ⟨a+(1+s*a)*x+b*z,(1+s*a)*y+b*(1+s*w),
      c*(1+s*x)+(1+s*d)*z,d+(1+s*d)*w+c*y,?_,?_,?_,?_,?_⟩
    · exact (loc t).add_mem ((loc t).add_mem ha ((loc t).mul_mem hsa hx)) ((loc t).mul_mem hb hz)
    · exact (loc t).add_mem ((loc t).mul_mem hsa hy) ((loc t).mul_mem hb hsw)
    · exact (loc t).add_mem ((loc t).mul_mem hc hsx) ((loc t).mul_mem hsd hz)
    · exact (loc t).add_mem ((loc t).add_mem hd ((loc t).mul_mem hsd hw)) ((loc t).mul_mem hc hy)
    · rw [coe_mul,hg,hh]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem level_le_ambient (s : ℤ) (t : ℕ) : level s t ≤ ambient t := by
  rintro g ⟨a,b,c,d,ha,hb,hc,hd,he⟩ i j
  rw [he]
  have hs : (s : ℚ) ∈ loc t := ⟨s,0,by simp⟩
  fin_cases i <;> fin_cases j
  · exact (loc t).add_mem (loc t).one_mem ((loc t).mul_mem hs ha)
  · exact hb
  · exact (loc t).mul_mem hs hc
  · exact (loc t).add_mem (loc t).one_mem ((loc t).mul_mem hs hd)

def elementary (s : ℤ) (t : ℕ) : Subgroup SL2Q :=
  Subgroup.closure {g | ∃ x ∈ loc t, g = upper x ∨ g = lower (s*x)}

theorem elem_upper (s : ℤ) {t : ℕ} {x : ℚ} (hx : x ∈ loc t) :
    upper x ∈ elementary s t :=
  Subgroup.subset_closure ⟨x,hx,Or.inl rfl⟩

theorem elem_lower (s : ℤ) {t : ℕ} {x : ℚ} (hx : x ∈ loc t) :
    lower (s*x) ∈ elementary s t :=
  Subgroup.subset_closure ⟨x,hx,Or.inr rfl⟩

theorem elementary_le_level (s : ℤ) (t : ℕ) : elementary s t ≤ level s t := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨x,hx,rfl | rfl⟩
  · exact ⟨0,x,0,0,by simp,hx,by simp,by simp,by simp⟩
  · exact ⟨0,0,x,0,by simp,by simp,hx,by simp,by simp⟩

theorem group_le_elementary (s : ℤ) {t : ℕ} (ht : 1 < t) :
    group (s/t) ≤ elementary s t := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · simpa [div_eq_mul_inv] using elem_lower s (oneOver_mem ht 1)
  · exact elem_upper s (loc t).one_mem

theorem group_le_level (s : ℤ) {t : ℕ} (ht : 1 < t) :
    group (s/t) ≤ level s t :=
  (group_le_elementary s ht).trans (elementary_le_level s t)

theorem group_le_ambient (s : ℤ) {t : ℕ} (ht : 1 < t) :
    group (s/t) ≤ ambient t :=
  (group_le_level s ht).trans (level_le_ambient s t)

theorem elementary_iff {s : ℤ} {t : ℕ} (hs : s ≠ 0) (ht : 1 < t)
    (hc : s.natAbs.Coprime t) :
    group (s/t) = elementary s t ↔ fractional (s/t) := by
  constructor
  · intro h
    apply fractional_of_reciprocal ht
    rw [h]
    simpa using elem_upper s (oneOver_mem ht 1)
  · intro h
    refine le_antisymm (group_le_elementary s ht) ((Subgroup.closure_le _).mpr ?_)
    rintro g ⟨x,hx,hg⟩
    obtain ⟨a,k,rfl⟩ := (mem_loc ht).mp hx
    have hu := local_shifts s t hs ht hc h a k
    rcases hg with rfl | rfl
    · exact hu.1
    · rw [← mul_div_assoc]
      exact hu.2

theorem fractional_of_finite {q : ℚ} {t : ℕ} {H : Subgroup SL2Q} (ht : 1 < t)
    (hp : ∀ k : ℕ, upper (1/(t:ℚ)^k) ∈ H) (hf : (group q).IsFiniteRelIndex H) :
    fractional q := by
  let n := (group q).relIndex H
  have hn : (group q).relIndex H ≠ 0 := hf.relIndex_ne_zero
  obtain ⟨m,hm,hb,hg⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hn (hp n)
  have bound (r : ℕ) : r < t^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (t^r) ht
      omega
  have hlt : m < t^n := hb.trans_lt (bound n)
  have hpos : (0:ℚ) < m/(t:ℚ)^n := by positivity
  have hsmall : (m:ℚ)/(t:ℚ)^n < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)
  refine ⟨(m:ℚ)/(t:ℚ)^n,?_,?_⟩
  · intro a ha
    rw [ha] at hpos hsmall
    have : 0 < a := by exact_mod_cast hpos
    have : a < 1 := by exact_mod_cast hsmall
    omega
  · have hm' := hg.1
    rw [upper_pow] at hm'
    simpa [div_eq_mul_inv] using hm'

theorem finite_ambient_implies_fractional (s : ℤ) {t : ℕ} (ht : 1 < t)
    (hf : (group (s/t)).IsFiniteRelIndex (ambient t)) : fractional (s/t) :=
  fractional_of_finite ht (fun k =>
    level_le_ambient s t (elementary_le_level s t (elem_upper s (oneOver_mem ht k)))) hf

end LU.Arithmetic.Local
end

-- From Next.Columns
section
namespace LU.Arithmetic.Local

open LU.Parabolic Matrix.SpecialLinearGroup

variable {s : ℤ} {t : ℕ} {a b x u v : ℚ}

inductive Column (s : ℤ) (t : ℕ) : ℚ → ℚ → Prop
  | base : Column s t 1 0
  | up {a b x : ℚ} : Column s t a b → x ∈ loc t → Column s t (a + s*b*x) b
  | down {a b y : ℚ} : Column s t a b → y ∈ loc t → Column s t a (b + a*y)

theorem Column.up_iff (hx : x ∈ loc t) :
    Column s t (a + s*b*x) b ↔ Column s t a b := by
  refine ⟨fun h => ?_,fun h => h.up hx⟩
  simpa only [mul_neg,add_neg_cancel_right] using h.up ((loc t).neg_mem hx)

theorem Column.down_iff (hx : x ∈ loc t) :
    Column s t a (b + a*x) ↔ Column s t a b := by
  refine ⟨fun h => ?_,fun h => h.down hx⟩
  simpa only [mul_neg,add_neg_cancel_right] using h.down ((loc t).neg_mem hx)

theorem Column.scale_b (h : Column s t a b) (hu : u ∈ loc t) (hv : v ∈ loc t)
    (he : u*v = 1) : Column s t a (u*b) := by
  induction h with
  | base => simpa using (Column.base : Column s t 1 0)
  | @up a b x _ hx ih =>
    convert ih.up ((loc t).mul_mem hv hx) using 1
    linear_combination -(s:ℚ)*b*x*he
  | @down a b x _ hx ih =>
    convert ih.down ((loc t).mul_mem hu hx) using 1
    ring

theorem Column.scale_a (h : Column s t a b) (hu : u ∈ loc t) (hv : v ∈ loc t)
    (he : u*v = 1) (hx : x ∈ loc t) (he' : u = 1+s*x) : Column s t (u*a) b := by
  have h₁ : Column s t (u*a+s*b) (b+a*x) := by
    convert (h.down hx).up (loc t).one_mem using 1
    rw [he']
    ring
  have h₂ : Column s t (u*a+s*b) (v*b) := by
    convert h₁.down ((loc t).neg_mem ((loc t).mul_mem hx hv)) using 1
    rw [he'] at he ⊢
    linear_combination (a*x+b) * he
  have h₃ : Column s t (u*a) (v*b) := by
    convert h₂.up ((loc t).neg_mem hu) using 1
    linear_combination (s:ℚ)*b*he
  simpa only [← mul_assoc,he,one_mul] using h₃.scale_b hu hv he

theorem Column.scale_a_iff (hu : u ∈ loc t) (hv : v ∈ loc t)
    (he : u*v = 1) (hx : x ∈ loc t) (he' : u = 1+s*x) :
    Column s t (u*a) b ↔ Column s t a b := by
  refine ⟨fun h => ?_,fun h => h.scale_a hu hv he hx he'⟩
  have he'' : v = 1+s*(-(v*x)) := by
    rw [he'] at he
    linear_combination he
  have h' := h.scale_a hv hu (mul_comm v u |>.trans he)
    ((loc t).neg_mem ((loc t).mul_mem hv hx)) he''
  simpa only [← mul_assoc,mul_comm v u,he,one_mul] using h'

theorem Column.realize (h : Column s t a b) :
    ∃ g ∈ elementary s t, g.val 0 0 = a ∧ g.val 1 0 = s*b := by
  induction h with
  | base => exact ⟨1,(elementary s t).one_mem,by simp,by simp⟩
  | @up a b x _ hx ih =>
    obtain ⟨g,hg,ha,hb⟩ := ih
    refine ⟨upper x * g,(elementary s t).mul_mem (elem_upper s hx) hg,?_,?_⟩
    all_goals simp [coe_mul,Matrix.mul_apply,Fin.sum_univ_two,ha,hb]
    ring
  | @down a b x _ hx ih =>
    obtain ⟨g,hg,ha,hb⟩ := ih
    refine ⟨lower (s*x) * g,(elementary s t).mul_mem (elem_lower s hx) hg,?_,?_⟩
    all_goals simp [coe_mul,Matrix.mul_apply,Fin.sum_univ_two,ha,hb]
    ring

theorem same_column {g h : SL2Q} (h₀ : g.val 0 0 = h.val 0 0)
    (h₁ : g.val 1 0 = h.val 1 0) :
    h⁻¹ * g = upper ((h⁻¹ * g).val 0 1) := by
  have he : (h⁻¹ * g).val 0 0 = 1 := by
    rw [coe_mul,coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,h₀,h₁]
    simp
    linear_combination det_eq h
  have hz : (h⁻¹ * g).val 1 0 = 0 := by
    rw [coe_mul,coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,h₀,h₁]
    simp
    ring
  have hd := det_eq (h⁻¹ * g)
  rw [he,hz,one_mul,mul_zero,sub_zero] at hd
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact he
  · rfl
  · exact hz
  · exact hd

theorem elementary_of_column {g : SL2Q} (hg : g ∈ ambient t)
    (ha : g.val 0 0 = a) (hb : g.val 1 0 = s*b)
    (h : Column s t a b) : g ∈ elementary s t := by
  obtain ⟨m,hm,h₀,h₁⟩ := h.realize
  have hh := same_column (ha.trans h₀.symm) (hb.trans h₁.symm)
  have hi := (ambient t).mul_mem ((ambient t).inv_mem
    (level_le_ambient s t (elementary_le_level s t hm))) hg
  have hmem : m⁻¹*g ∈ elementary s t := by
    rw [hh]
    exact elem_upper s (hi 0 1)
  simpa using (elementary s t).mul_mem hm hmem

end LU.Arithmetic.Local
end

-- From Next.Reduction
section
namespace LU.Arithmetic.Local

open LU.Parabolic Matrix.SpecialLinearGroup

variable {s t : ℕ} {x b : ℚ}

theorem int_mem (t : ℕ) (n : ℤ) : (n:ℚ) ∈ loc t := ⟨n,0,by simp⟩

theorem nat_mem (t n : ℕ) : (n:ℚ) ∈ loc t := ⟨n,0,by simp⟩

theorem pow_unit (ht : 1 < t) (n : ℕ) :
    (t:ℚ)^n ∈ loc t ∧ 1/(t:ℚ)^n ∈ loc t ∧ (t:ℚ)^n * (1/(t:ℚ)^n) = 1 :=
  ⟨(loc t).pow_mem (nat_mem t t) n,oneOver_mem ht n,by field_simp⟩

theorem pow_congr (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t) (n : ℕ) :
    ∃ k : ℕ, n ≤ k ∧ s ∣ t^k-1 := by
  refine ⟨s.totient*n, Nat.le_mul_of_pos_left n (Nat.totient_pos.mpr hs), ?_⟩
  apply (Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0 < t))).mp
  rw [pow_mul]
  simpa using ((Nat.ModEq.pow_totient hc.symm).pow n).symm

theorem pow_quotient (ht : 1 < t) {k : ℕ} (hd : s ∣ t^k-1) :
    ∃ r : ℕ, t^k = 1+s*r ∧ (t:ℚ)^k = 1+s*(r:ℚ) := by
  obtain ⟨r,hr⟩ := hd
  have ht' := Nat.pow_pos (by omega : 0 < t) (n := k)
  have h : t^k = 1+s*r := by omega
  exact ⟨r,h,by exact_mod_cast h⟩

theorem clear_top (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t) (hx : x ∈ loc t) :
    ∃ (a z : ℤ) (u v : ℚ), u ∈ loc t ∧ v ∈ loc t ∧ u*v = 1 ∧
      a = 1+(s:ℤ)*z ∧ (a:ℚ) = u*(1+s*x) ∧
      (∀ b : ℚ, Column s t a b → Column s t (1+s*x) b) := by
  obtain ⟨r,n,hr⟩ := hx
  obtain ⟨k,hk,hd⟩ := pow_congr hs ht hc n
  obtain ⟨c,_,hu⟩ := pow_quotient ht hd
  obtain ⟨h₁,h₂,h₃⟩ := pow_unit ht k
  let z : ℤ := c + r*(t:ℤ)^(k-n)
  have he : ((1+(s:ℤ)*z:ℤ):ℚ) = (t:ℚ)^k*(1+s*x) := by
    have hmul : (r:ℚ)*(t:ℚ)^(k-n) = x*(t:ℚ)^k := by
      rw [← hr,mul_assoc,← pow_add,Nat.add_sub_of_le hk]
    dsimp [z]
    push_cast
    rw [hmul]
    linear_combination -hu
  refine ⟨1+(s:ℤ)*z,z,(t:ℚ)^k,1/(t:ℚ)^k,h₁,h₂,h₃,rfl,he,?_⟩
  intro b h
  rw [he] at h
  exact (Column.scale_a_iff h₁ h₂ h₃ (nat_mem t c) (by simpa using hu)).mp h

def Representative (t : ℕ) (b : ℚ) (B : ℕ) : Prop :=
  0 < B ∧ ∃ u v : ℚ, u ∈ loc t ∧ v ∈ loc t ∧ u*v = 1 ∧ (B : ℚ) = u*b

theorem exists_representative (ht : 1 < t) (hb : b ∈ loc t) (hb0 : b ≠ 0) :
    ∃ B, Representative t b B := by
  obtain ⟨r,k,hr⟩ := hb
  obtain ⟨h₁,h₂,h₃⟩ := pow_unit ht k
  have hr0 : r ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hr
    exact mul_ne_zero hb0 (by positivity) hr
  refine ⟨r.natAbs,Int.natAbs_pos.mpr hr0,?_⟩
  rcases lt_or_gt_of_ne hr0 with hneg|hpos
  · refine ⟨-((t:ℚ)^k),-(1/(t:ℚ)^k),(loc t).neg_mem h₁,(loc t).neg_mem h₂,
      by rw [neg_mul_neg,h₃],?_⟩
    have h : (r.natAbs : ℤ) = -r := by omega
    rw [neg_mul,mul_comm,hr]
    rw [← Int.cast_natCast,h,Int.cast_neg]
  · refine ⟨(t:ℚ)^k,1/(t:ℚ)^k,h₁,h₂,h₃,?_⟩
    have h : (r.natAbs : ℤ) = r := by omega
    rw [mul_comm,hr]
    rw [← Int.cast_natCast,h]

theorem minimal_coprime {B : ℕ} {a : ℤ} {r f : ℚ}
    (hB : Representative t b B) (hmin : ∀ C, Representative t b C → B ≤ C)
    (hr : r ∈ loc t) (hf : f ∈ loc t) (he : (a:ℚ)*r+B*f = 1) :
    a.natAbs.Coprime B := by
  obtain ⟨hb,u,v,hu,hv,huv,hb'⟩ := hB
  apply Nat.coprime_of_dvd
  intro p hp ha hd
  obtain ⟨c,hc⟩ := Int.ofNat_dvd_left.mpr ha
  obtain ⟨m,hm⟩ := hd
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm; omega
  have hlt : m < B := by
    rw [hm]
    exact (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hm0)
  let w : ℚ := c*r+m*f
  have hw : w ∈ loc t := (loc t).add_mem ((loc t).mul_mem (int_mem t c) hr)
    ((loc t).mul_mem (nat_mem t m) hf)
  have hw' : (p : ℚ)*w = 1 := by
    rw [hc,hm] at he
    push_cast at he
    unfold w
    linear_combination he
  apply Nat.not_le.mpr hlt
  refine hmin m ⟨hm0,w*u,(p:ℚ)*v,(loc t).mul_mem hw hu,
    (loc t).mul_mem (nat_mem t p) hv,?_,?_⟩
  · calc
      (w*u)*(p*v) = (p:ℚ)*w*(u*v) := by ring
      _ = 1 := by rw [hw',huv,one_mul]
  · rw [mul_assoc,← hb',hm,Nat.cast_mul,mul_left_comm]
    linear_combination -(m:ℚ)*hw'

theorem coprime_of_top {a z : ℤ} (ha : a = 1+(s:ℤ)*z) :
    a.natAbs.Coprime s := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hps
  have h₁ := Int.ofNat_dvd_left.mpr hpa
  have h₂ : (p:ℤ) ∣ s := by exact_mod_cast hps
  have h₃ : (p:ℤ) ∣ 1 := by
    convert dvd_sub h₁ (dvd_mul_of_dvd_left h₂ z) using 1
    omega
  have h₄ : p ∣ 1 := by exact_mod_cast h₃
  exact hp.ne_one (Nat.eq_one_of_dvd_one h₄)

def IntegralReduction (s t : ℕ) : Prop :=
  ∀ a b : ℤ, (∃ z : ℤ, a = 1+(s:ℤ)*z) →
    a.natAbs.Coprime (s*b.natAbs) → Column s t a b

theorem column_unimodular (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t)
    (hi : IntegralReduction s t) (hx : x ∈ loc t) (hb : b ∈ loc t)
    {d f : ℚ} (hd : d ∈ loc t) (hf : f ∈ loc t)
    (he : (1+s*x)*d+b*f = 1) : Column s t (1+s*x) b := by
  classical
  by_cases h0 : b = 0
  · rw [h0,zero_mul,add_zero] at he
    rw [h0]
    have hu := (loc t).add_mem (loc t).one_mem ((loc t).mul_mem (nat_mem t s) hx)
    simpa using (Column.base : Column s t 1 0).scale_a hu hd he hx (by simp)
  obtain ⟨a,z,u,v,hu,hv,huv,ha,ha',hr⟩ := clear_top hs ht hc hx
  let hrep := exists_representative ht hb h0
  let B := Nat.find hrep
  have hB : Representative t b B := Nat.find_spec hrep
  obtain ⟨w,y,hw,hy,hwy,hB'⟩ := hB.2
  have h₁ : (a:ℚ)*(v*d)+(B:ℚ)*(y*f) = 1 := by
    rw [ha',hB']
    linear_combination (1+(s:ℚ)*x)*d*huv + b*f*hwy + he
  have hcop := minimal_coprime hB (fun _ h => Nat.find_min' hrep h)
    ((loc t).mul_mem hv hd) ((loc t).mul_mem hy hf) h₁
  have hcol : Column s t a (B:ℤ) :=
    hi a B ⟨z,ha⟩ (by rw [Int.natAbs_natCast]; exact (coprime_of_top ha).mul_right hcop)
  rw [Int.cast_natCast,hB'] at hcol
  apply hr
  simpa only [← mul_assoc,mul_comm y w,hwy,one_mul] using
    hcol.scale_b hy hw ((mul_comm _ _).trans hwy)

theorem level_le_elementary_of_integral (s t : ℕ)
    (hs : 0 < s) (ht : 1 < t) (hc : s.Coprime t) (hi : IntegralReduction s t) :
    level s t ≤ elementary s t := by
  intro g hg
  have hm := level_le_ambient s t hg
  obtain ⟨x,y,b,z,hx,hy,hb,hz,he⟩ := hg
  have ha : g.val 0 0 = 1+s*x := by rw [he]; simp
  have hc' : g.val 1 0 = ((s:ℤ):ℚ)*b := by rw [he]; rfl
  apply elementary_of_column hm ha hc'
  have hd : g.val 1 1 ∈ loc t := hm 1 1
  have hf : (-(s:ℚ)*g.val 0 1) ∈ loc t :=
    (loc t).mul_mem ((loc t).neg_mem (nat_mem t s)) (hm 0 1)
  apply column_unimodular hs ht hc hi hx hb hd hf
  have h := det_eq g
  rw [ha,hc',Int.cast_natCast] at h
  linear_combination h

end LU.Arithmetic.Local
end

-- From Next.SmallIntegral
section
namespace LU.Arithmetic.Local

open LU.Parabolic

theorem mem_loc_one {x : ℚ} : x ∈ loc 1 ↔ ∃ z : ℤ, x = (z : ℚ) := by
  constructor
  · rintro ⟨z,k,h⟩
    exact ⟨z,by simpa using h⟩
  · rintro ⟨z,rfl⟩
    exact int_mem 1 z

private theorem balanced (n d : ℤ) (hd : d ≠ 0) :
    ∃ y : ℤ, 2*(n+d*y).natAbs ≤ d.natAbs := by
  obtain ⟨hl,hu,hv⟩ := (Int.bmod_eq_iff (a := n) (c := n.bmod d.natAbs)
    (Int.natAbs_pos.mpr hd)).mp rfl
  rw [Int.natCast_natAbs, abs_dvd] at hv
  obtain ⟨k,hk⟩ := hv
  exact ⟨k, by omega⟩

private theorem smaller_top {s a A B x : ℤ} (hs : |s| ≤ 4)
    (ha : a = 1+s*x) (ha₀ : a ≠ 0) (hB : 2*B.natAbs ≤ a.natAbs)
    (hA : 2*A.natAbs ≤ (s*B).natAbs) : A.natAbs < a.natAbs := by
  rw [Int.natAbs_mul] at hA
  rw [← Int.natCast_natAbs] at hs
  by_cases h : s.natAbs = 4
  · rw [h] at hA
    rcases (show s = 4 ∨ s = -4 by omega) with hp|hn
    · rw [hp] at ha
      omega
    · rw [hn] at ha
      omega
  · have := Nat.mul_le_mul_right B.natAbs (show s.natAbs ≤ 3 by omega)
    omega

theorem integral_column (s : ℤ) (hs : s ≠ 0) (hb : |s| ≤ 4)
    (a b x d f : ℤ) (ha : a = 1+s*x) (he : a*d+s*b*f = 1) :
    Column s 1 a b := by
  by_cases ha₀ : a = 0
  · have h : (a : ℚ)+s*b*f = 1 := by
      exact_mod_cast (show a+s*b*f = 1 by simpa [ha₀] using he)
    apply (Column.up_iff (int_mem 1 f)).mp
    rw [h]
    simpa using (Column.base : Column s 1 1 0).down (int_mem 1 b)
  obtain ⟨y,hy⟩ := balanced b a ha₀
  let B := b+a*y
  let D := d-s*y*f
  have he₁ : a*D+s*B*f = 1 := by
    unfold B D
    linear_combination he
  apply (Column.down_iff (int_mem 1 y)).mp
  rw [← Int.cast_mul, ← Int.cast_add]
  change Column s 1 a B
  by_cases hB : B = 0
  · rw [hB, Int.cast_zero]
    rw [hB, mul_zero, zero_mul, add_zero] at he₁
    simpa only [mul_one] using (Column.base : Column s 1 1 0).scale_a
      (int_mem 1 a) (int_mem 1 D) (by exact_mod_cast he₁)
      (int_mem 1 x) (by exact_mod_cast ha)
  obtain ⟨z,hz⟩ := balanced a (s*B) (mul_ne_zero hs hB)
  let A := a+s*B*z
  have hlt : A.natAbs < a.natAbs := smaller_top hb ha ha₀ hy hz
  have ha' : A = 1+s*(x+B*z) := by unfold A; linear_combination ha
  have he' : A*D+s*B*(f-z*D) = 1 := by unfold A; linear_combination he₁
  apply (Column.up_iff (int_mem 1 z)).mp
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add]
  exact integral_column s hs hb A B (x+B*z) D (f-z*D) ha' he'
termination_by a.natAbs
decreasing_by exact hlt

theorem integral_elementary (s : ℤ) : group (s : ℚ) = elementary s 1 := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl
    · simpa using elem_lower s (loc 1).one_mem
    · exact elem_upper s (loc 1).one_mem
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨x,hx,hg⟩
    obtain ⟨n,rfl⟩ := mem_loc_one.mp hx
    rcases hg with rfl|rfl
    · exact upper_mem _ n
    · rw [mul_comm]
      exact lower_mem _ n

theorem integral_group_le (s : ℤ) (hs : s ≠ 0) (hb : |s| ≤ 4) :
    group (s : ℚ) = level s 1 := by
  rw [integral_elementary]
  apply le_antisymm (elementary_le_level s 1)
  intro g hg
  have hm := level_le_ambient s 1 hg
  obtain ⟨x,y,b,z,hx,hy,hb',hz,he⟩ := hg
  obtain ⟨X,rfl⟩ := mem_loc_one.mp hx
  obtain ⟨Y,rfl⟩ := mem_loc_one.mp hy
  obtain ⟨B,rfl⟩ := mem_loc_one.mp hb'
  obtain ⟨Z,rfl⟩ := mem_loc_one.mp hz
  have ha : g.val 0 0 = ((1+s*X : ℤ) : ℚ) := by rw [he]; simp
  have hc : g.val 1 0 = (s : ℚ)*B := by rw [he]; rfl
  apply elementary_of_column hm ha hc
  apply integral_column s hs hb _ B X (1+s*Z) (-Y) rfl
  have hd := det_eq g
  rw [he] at hd
  simp at hd
  have hu : (1+(s : ℚ)*X)*(1+(s : ℚ)*Z)+(s : ℚ)*B*(-(Y : ℚ)) = 1 := by
    linear_combination hd
  exact_mod_cast hu

end LU.Arithmetic.Local
end

-- From Next.SmallIntegralOutside
section
namespace LU.Arithmetic.Local

open LU.Parabolic Matrix.SpecialLinearGroup

open LU.Continuant

private theorem dominates {x y r : ℚ} (hx : r ≤ |x|) (hy : 2*|y| ≤ r) :
    r ≤ 2*|x+y| := by
  have ht := abs_add_le (x+y) (-y)
  rw [add_neg_cancel_right, abs_neg] at ht
  linarith

private theorem sectors {q : ℚ} (hq : 4 ≤ |q|) {ns : List ℤ} (hn : Nonzero ns) :
    |alt q true ns 1 0| ≤ 2*|alt q true ns 0 0| ∧
    (alt q false ns 1 0 = 0 ∨
      |q| * |alt q false ns 0 0| ≤ 2*|alt q false ns 1 0|) := by
  induction ns with
  | nil => simp [alt]
  | cons n ns ih =>
    obtain ⟨hne,hns⟩ := (nonzero_cons _ _).mp hn
    obtain ⟨hu,hl⟩ := ih hns
    have h₁ : 1 ≤ |(n : ℚ)| := by exact_mod_cast Int.one_le_abs hne
    constructor
    · let M := alt q false ns
      change |(block q true n * M) 1 0| ≤ 2*|(block q true n * M) 0 0|
      simp [block, Matrix.mul_apply, Fin.sum_univ_two]
      change M 1 0 = 0 ∨ |q| * |M 0 0| ≤ 2*|M 1 0| at hl
      rcases hl with h|h
      · rw [h, abs_zero]
        positivity
      · rw [add_comm]
        apply dominates
        · rw [abs_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (abs_nonneg (M 1 0))
        · linarith [mul_le_mul_of_nonneg_right hq (abs_nonneg (M 0 0))]
    · right
      let M := alt q true ns
      change |q| * |(block q false n * M) 0 0| ≤ 2*|(block q false n * M) 1 0|
      simp [block, Matrix.mul_apply, Fin.sum_univ_two]
      change |M 1 0| ≤ 2*|M 0 0| at hu
      apply dominates
      · rw [abs_mul, abs_mul, mul_assoc]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right h₁ (mul_nonneg (abs_nonneg q) (abs_nonneg (M 0 0)))
      · linarith [mul_le_mul_of_nonneg_right hq (abs_nonneg (M 0 0))]

theorem column_sectors {q : ℚ} (hq : 4 ≤ |q|) {g : SL2Q} (hg : g ∈ group q) :
    |g.val 1 0| ≤ 2*|g.val 0 0| ∨ |q| * |g.val 0 0| ≤ 2*|g.val 1 0| := by
  obtain ⟨b,ns,hn,he⟩ := as_alt hg
  rw [he]
  obtain ⟨hu,hl⟩ := sectors hq hn
  cases b with
  | true => exact Or.inl hu
  | false =>
    rcases hl with h|h
    · left
      rw [h, abs_zero]
      positivity
    · exact Or.inr h

def outsideMatrix (n : ℚ) : SL2Q :=
  ⟨!![1-2*n,n-1; 4*n,1-2*n], by simp [Matrix.det_fin_two]; ring⟩

theorem outside_mem (s : ℤ) (t : ℕ) : outsideMatrix s.natAbs ∈ level s t := by
  obtain ⟨u,hu⟩ : ∃ u : ℤ, (s.natAbs : ℤ) = s*u := by
    rw [Int.natCast_natAbs]
    rcases le_total s 0 with h|h
    · exact ⟨-1, by rw [abs_of_nonpos h]; ring⟩
    · exact ⟨1, by rw [abs_of_nonneg h]; ring⟩
  have hn : (s.natAbs : ℚ) = (s : ℚ)*u := by
    rw [← Int.cast_natCast s.natAbs,hu,Int.cast_mul]
  refine ⟨↑(-2*u : ℤ),↑((s.natAbs : ℤ)-1),↑(4*u : ℤ),↑(-2*u : ℤ),
    int_mem _ _,int_mem _ _,int_mem _ _,int_mem _ _,?_⟩
  have hnu : |(s : ℚ)| = (s : ℚ)*u := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outsideMatrix, hn, hnu] <;> ring

private theorem outside_orbit {n r : ℚ} (hn : 1 < n) (hr : 0 < r) (hgap : r ≤ n*(r-4))
    (k : ℕ) :
    ∃ e A C : ℚ, |e| = 1 ∧ 0 < A ∧ 0 ≤ C ∧
      (outsideMatrix n ^ k).val 0 0 = e*A ∧ (outsideMatrix n ^ k).val 1 0 = -e*C ∧
      (0 < k → 2*A < C ∧ 2*C < r*A) := by
  induction k with
  | zero => exact ⟨1,1,0,by simp,by simp,by simp,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨e,A,C,he,hA,hC,h₁,h₂,_⟩ := ih
    let B := (2*n-1)*A+(n-1)*C
    let D := 4*n*A+(2*n-1)*C
    have hB : 0 < B := by
      have h : 0 < 2*n-1 := by linarith
      have h' : 0 < n-1 := by linarith
      unfold B
      positivity
    have hD : 2*B < D := by
      unfold B D
      linarith
    refine ⟨-e,B,D,by rwa [abs_neg],hB,by linarith,?_,?_,?_⟩
    · rw [pow_succ', coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]
      simp [outsideMatrix, B]
      ring
    · rw [pow_succ', coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]
      simp [outsideMatrix, D]
      ring
    · intro _
      refine ⟨hD,?_⟩
      unfold B D
      linarith [mul_le_mul_of_nonneg_right hgap hA.le,
        mul_le_mul_of_nonneg_right hgap hC, mul_pos hr hA]

theorem outside_not_mem (s : ℤ) (t : ℕ) (ht : 0 < t) (hs : 4*t < s.natAbs)
    (k : ℕ) (hk : 0 < k) : outsideMatrix s.natAbs ^ k ∉ group (s/t) := by
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have h : 4*(t : ℚ)+1 ≤ s.natAbs := by
    exact_mod_cast (show 4*t+1 ≤ s.natAbs by omega)
  have hn : (1 : ℚ) < s.natAbs := by linarith
  have he : |(s : ℚ)/t| = (s.natAbs : ℚ)/t := by
    rw [abs_div, abs_of_pos ht', ← Int.cast_natCast s.natAbs, Int.natCast_natAbs, Int.cast_abs]
  have hr : 4 < |(s : ℚ)/t| := by
    rw [he, lt_div_iff₀ ht']
    linarith
  have hgap : |(s : ℚ)/t| ≤ (s.natAbs : ℚ)*(|(s : ℚ)/t|-4) := by
    rw [he]
    field_simp
    linarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℚ) ≤ s.natAbs)]
  obtain ⟨e,A,C,he',hA,hC,h₁,h₂,h₃⟩ := outside_orbit hn (by linarith) hgap k
  obtain ⟨hla,hlc⟩ := h₃ hk
  intro hg
  have hsec := column_sectors hr.le hg
  rw [h₁,h₂,abs_mul,abs_mul,abs_neg,he',one_mul,one_mul,abs_of_nonneg hC,abs_of_pos hA] at hsec
  exact hsec.elim (not_le.mpr hla) (not_le.mpr hlc)

theorem outside_infinite (s : ℤ) (t : ℕ) (ht : 0 < t) (hs : 4*t < s.natAbs)
    {H : Subgroup SL2Q} (hH : outsideMatrix s.natAbs ∈ H) :
    ¬ (group (s/t)).IsFiniteRelIndex H := by
  intro hf
  obtain ⟨k,hk,_,h⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hf.relIndex_ne_zero hH
  exact outside_not_mem s t ht hs k hk h.1

theorem outside_level (s : ℤ) (t : ℕ) (ht : 0 < t) (hs : 4*t < s.natAbs) :
    ¬ (group (s/t)).IsFiniteRelIndex (level s t) :=
  outside_infinite s t ht hs (outside_mem s t)

theorem outside_ambient (s : ℤ) (t : ℕ) (ht : 0 < t) (hs : 4*t < s.natAbs) :
    ¬ (group (s/t)).IsFiniteRelIndex (ambient t) :=
  outside_infinite s t ht hs (level_le_ambient s t (outside_mem s t))

theorem integral_group_iff (s : ℤ) (hs : s ≠ 0) :
    group (s : ℚ) = level s 1 ↔ |s| ≤ 4 := by
  refine ⟨fun he => ?_,integral_group_le s hs⟩
  by_contra h
  rw [← Int.natCast_natAbs] at h
  apply outside_level s 1 one_pos (by omega)
  rw [Nat.cast_one, div_one, he]
  infer_instance

end LU.Arithmetic.Local
end
