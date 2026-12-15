module

public import IVBase.Generation

@[expose] public section

/-!
# Paper IV. Index

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.LevelIndexReduction
section
namespace LU.Arithmetic.Local.Modulo

variable {s t : ℕ}

private theorem int_mem (t : ℕ) (a : ℤ) : (a : ℚ) ∈ loc t :=
  ⟨a,0,by simp⟩

theorem representative (hc : s.Coprime t) (x : loc t) :
    ∃ a : ℤ, ∃ w ∈ loc t, (x : ℚ) = (a:ℚ) + s*w := by
  obtain ⟨b,k,hb⟩ := x.property
  let u := (s : ℤ).gcdA ((t:ℤ)^k)
  let v := (s : ℤ).gcdB ((t:ℤ)^k)
  have h := Int.gcd_eq_gcd_ab s ((t:ℤ)^k)
  rw [Int.gcd_def,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_natCast,
    (hc.pow_right k).gcd_eq_one] at h
  have he : (1:ℚ) = s*(u:ℚ) + (t:ℚ)^k*v := by
    change ((1:ℕ):ℤ) = (s:ℤ)*u + (t:ℤ)^k*v at h
    exact_mod_cast h
  refine ⟨b*v,(x:ℚ)*u,(loc t).mul_mem x.property (int_mem _ _),?_⟩
  rw [Int.cast_mul,← hb]
  calc
    (x:ℚ) = (x:ℚ) * ((s:ℚ)*u + (t:ℚ)^k*v) := by rw [← he,mul_one]
    _ = _ := by ring

noncomputable def residue (hc : s.Coprime t) (x : loc t) : ZMod s :=
  ((representative hc x).choose : ZMod s)

theorem residue_iff (hc : s.Coprime t) (x : loc t) (z : ℤ) :
    residue hc x = (z : ZMod s) ↔ ∃ w ∈ loc t, (x : ℚ) = (z:ℚ) + s*w := by
  let a := (representative hc x).choose
  obtain ⟨w,hw,hx⟩ := (representative hc x).choose_spec
  change (x : ℚ) = (a:ℚ) + s*w at hx
  change (a : ZMod s) = (z : ZMod s) ↔ _
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨k,hk⟩
    have he : (z:ℚ) - a = s*(k:ℚ) := by exact_mod_cast hk
    refine ⟨w-k,(loc t).sub_mem hw (int_mem _ _),?_⟩
    rw [hx]
    linear_combination -he
  · rintro ⟨v,hv,hy⟩
    apply cancel_level (s := (s:ℤ)) (t := t) (by simpa using hc) ((loc t).sub_mem hw hv)
    rw [Int.cast_sub,Int.cast_natCast]
    linear_combination hx - hy

noncomputable def reduce (hc : s.Coprime t) : loc t →+* ZMod s where
  toFun := residue hc
  map_zero' := by
    simpa using (residue_iff hc 0 0).mpr ⟨0,by simp,by simp⟩
  map_one' := by
    simpa using (residue_iff hc 1 1).mpr ⟨0,by simp,by simp⟩
  map_add' x y := by
    obtain ⟨a,u,hu,hx⟩ := representative hc x
    obtain ⟨b,v,hv,hy⟩ := representative hc y
    rw [(residue_iff hc x a).mpr ⟨_,hu,hx⟩,(residue_iff hc y b).mpr ⟨_,hv,hy⟩,
      ← Int.cast_add]
    apply (residue_iff hc _ _).mpr
    refine ⟨u+v,(loc t).add_mem hu hv,?_⟩
    change (x:ℚ) + (y:ℚ) = _
    rw [hx,hy,Int.cast_add]
    ring
  map_mul' x y := by
    obtain ⟨a,u,hu,hx⟩ := representative hc x
    obtain ⟨b,v,hv,hy⟩ := representative hc y
    rw [(residue_iff hc x a).mpr ⟨_,hu,hx⟩,(residue_iff hc y b).mpr ⟨_,hv,hy⟩,
      ← Int.cast_mul]
    apply (residue_iff hc _ _).mpr
    refine ⟨u*(y:ℚ)+a*v,(loc t).add_mem ((loc t).mul_mem hu y.property)
      ((loc t).mul_mem (int_mem _ _) hv),?_⟩
    change (x:ℚ) * (y:ℚ) = _
    rw [hx,hy,Int.cast_mul]
    ring

theorem reduce_zero (hc : s.Coprime t) (x : loc t) :
    reduce hc x = 0 ↔ ∃ w ∈ loc t, (x : ℚ) = s*w := by
  change residue hc x = 0 ↔ _
  simpa using residue_iff hc x 0

theorem reduce_one (hc : s.Coprime t) (x : loc t) :
    reduce hc x = 1 ↔ ∃ w ∈ loc t, (x : ℚ) = 1 + s*w := by
  change residue hc x = 1 ↔ _
  simpa using residue_iff hc x 1

end LU.Arithmetic.Local.Modulo
end

-- From Next.Jordan
section
namespace LU.Arithmetic.Jordan

abbrev Primitive (R : Type*) [CommRing R] :=
  {p : R × R // IsCoprime p.1 p.2}

section Product

variable {R S : Type*} [CommRing R] [CommRing S]

def transport (e : R ≃+* S) : Primitive R ≃ Primitive S :=
  Equiv.subtypeEquiv (Equiv.prodCongr e.toEquiv e.toEquiv) (by
    rintro ⟨x,y⟩
    change IsCoprime x y ↔ IsCoprime (e x) (e y)
    exact ⟨fun h => h.map e.toRingHom,fun h => by
      simpa using h.map e.symm.toRingHom⟩)

theorem coprime_prod (x y : R × S) :
    IsCoprime x y ↔ IsCoprime x.1 y.1 ∧ IsCoprime x.2 y.2 := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨⟨a.1,b.1,congrArg Prod.fst h⟩, ⟨a.2,b.2,congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨a,b,h⟩,⟨c,d,k⟩⟩
    exact ⟨(a,c),(b,d),Prod.ext h k⟩

def split : Primitive (R × S) ≃ Primitive R × Primitive S :=
  (Equiv.subtypeEquiv (Equiv.prodProdProdComm R S R S)
    (p := fun c => IsCoprime c.1 c.2)
    (q := fun z => IsCoprime z.1.1 z.1.2 ∧ IsCoprime z.2.1 z.2.2)
    (fun c => coprime_prod c.1 c.2)).trans
      (Equiv.subtypeProdEquivProd (p := fun x : R × R => IsCoprime x.1 x.2)
        (q := fun y : S × S => IsCoprime y.1 y.2))

theorem count_mul {a b : ℕ} (h : a.Coprime b) :
    Nat.card (Primitive (ZMod (a*b))) =
      Nat.card (Primitive (ZMod a)) * Nat.card (Primitive (ZMod b)) := by
  rw [Nat.card_congr ((transport (ZMod.chineseRemainder h)).trans split),Nat.card_prod]

end Product

section Local

variable {R : Type*} [CommRing R]

theorem unit_or_unit [IsLocalRing R] (x y : R) :
    IsCoprime x y ↔ IsUnit x ∨ IsUnit y := by
  constructor
  · rintro ⟨a,b,h⟩
    exact (IsLocalRing.isUnit_or_isUnit_of_add_one h).imp
      isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right
  · rintro (h|h)
    · obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp h
      exact ⟨a,0,by rw [zero_mul,add_zero,ha]⟩
    · obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp h
      exact ⟨0,b,by rw [zero_mul,zero_add,hb]⟩

theorem count_add_bad (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] :
    Nat.card (Primitive R) + Nat.card {x : R // ¬ IsUnit x} ^ 2 = Nat.card R ^ 2 := by
  classical
  let e : {c : R × R // ¬ IsCoprime c.1 c.2} ≃
      {x : R // ¬ IsUnit x} × {x : R // ¬ IsUnit x} :=
    (Equiv.subtypeEquivRight (q := fun c : R × R => ¬ IsUnit c.1 ∧ ¬ IsUnit c.2)
      fun c => (not_congr (unit_or_unit c.1 c.2)).trans not_or).trans
      (Equiv.subtypeProdEquivProd (p := fun x : R => ¬ IsUnit x) (q := fun y : R => ¬ IsUnit y))
  have h := Nat.card_congr (Equiv.sumCompl (fun c : R × R => IsCoprime c.1 c.2))
  rw [Nat.card_sum,Nat.card_congr e,Nat.card_prod,Nat.card_prod] at h
  simpa only [sq] using h

theorem count_nonunits_succ (p k : ℕ) (hp : p.Prime) :
    Nat.card {x : ZMod (p^(k+1)) // ¬ IsUnit x} = p^k := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let R := ZMod (p^(k+1))
  let e : {x : R // IsUnit x} ≃ Rˣ :=
    { toFun := fun x => x.2.unit
      invFun := fun u => ⟨u.val,u.isUnit⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun u => Units.ext rfl }
  have h := Nat.card_congr (Equiv.sumCompl (fun x : R => IsUnit x))
  rw [Nat.card_sum,Nat.card_congr e] at h
  dsimp [R] at h
  rw [Nat.card_eq_fintype_card (α := (ZMod (p^(k+1)))ˣ),ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ hp,Nat.card_eq_fintype_card (α := ZMod (p^(k+1))),
    ZMod.card] at h
  refine Nat.add_left_cancel (h.trans ?_)
  rw [pow_succ,← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]

theorem count_prime_pow_succ (p k : ℕ) (hp : p.Prime) :
    (Nat.card (Primitive (ZMod (p^(k+1)))) : ℚ) =
      ((p^(k+1) : ℕ) : ℚ)^2 * (1 - 1/(p : ℚ)^2) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := count_add_bad (ZMod (p^(k+1)))
  rw [count_nonunits_succ p k hp,Nat.card_eq_fintype_card (α := ZMod (p^(k+1))),
    ZMod.card] at h
  have hc := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at hc ⊢
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [eq_sub_of_add_eq hc, pow_succ (p : ℚ)]
  field_simp

end Local

private theorem aux (n : ℕ) (hn : n ≠ 0) :
    (Nat.card (Primitive (ZMod n)) : ℚ) =
      (n : ℚ)^2 * ∏ p ∈ n.primeFactors, (1 - 1/(p : ℚ)^2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one =>
    have h1 : Nat.card (Primitive (ZMod 1)) = 1 :=
      Nat.card_of_subsingleton ⟨(1,0),isCoprime_one_left⟩
    rw [h1,Nat.primeFactors_one,Finset.prod_empty]
    simp
  | prime_pow p k hp hk =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,Finset.prod_singleton]
    exact count_prime_pow_succ p k hp
  | coprime a b ha hb hab h₁ h₂ =>
    have ha' : a ≠ 0 := (lt_trans zero_lt_one ha).ne'
    have hb' : b ≠ 0 := (lt_trans zero_lt_one hb).ne'
    rw [count_mul hab,Nat.cast_mul,h₁ ha',h₂ hb',Nat.primeFactors_mul ha' hb',
      Finset.prod_union hab.disjoint_primeFactors,Nat.cast_mul]
    ring

theorem count (n : ℕ) [NeZero n] :
    (Nat.card {p : ZMod n × ZMod n // IsCoprime p.1 p.2} : ℚ) =
      (n : ℚ)^2 * ∏ p ∈ n.primeFactors, (1 - 1/(p : ℚ)^2) :=
  aux n (NeZero.ne n)

theorem unit_add_mul {n : ℕ} [NeZero n] {x y : ZMod n} (h : IsCoprime x y) :
    ∃ u : ZMod n, IsUnit (x+u*y) := by
  suffices ∀ k : ℕ, k ≠ 0 → ∀ a b : ZMod k,
      IsCoprime a b → ∃ u : ZMod k, IsUnit (a+u*b) from this n (NeZero.ne n) x y h
  intro k
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => exact fun hk => (hk rfl).elim
  | one =>
    intro _ a b _
    exact ⟨0,by rw [Subsingleton.elim (a + 0 * b) 1]; exact isUnit_one⟩
  | prime_pow p k hp hk =>
    intro _ a b hab
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero k := ⟨hk.ne'⟩
    rcases (unit_or_unit a b).mp hab with ha|hb
    · exact ⟨0,by simpa using ha⟩
    · obtain ⟨v,hv⟩ := isUnit_iff_exists_inv'.mp hb
      exact ⟨(1-a)*v,by rw [mul_assoc,hv,mul_one,add_comm,sub_add_cancel]; exact isUnit_one⟩
  | coprime l m hl hm hlm h₁ h₂ =>
    intro _ a b hab
    let e := ZMod.chineseRemainder hlm
    have hpair : IsCoprime (e a) (e b) := hab.map e.toRingHom
    obtain ⟨ha,hb⟩ := (coprime_prod (e a) (e b)).mp hpair
    obtain ⟨u,hu⟩ := h₁ (lt_trans zero_lt_one hl).ne' _ _ ha
    obtain ⟨v,hv⟩ := h₂ (lt_trans zero_lt_one hm).ne' _ _ hb
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp hv
    refine ⟨e.symm (u,v),isUnit_iff_exists_inv.mpr ⟨e.symm (r,s),e.injective ?_⟩⟩
    rw [map_mul,map_add,map_mul,e.apply_symm_apply,e.apply_symm_apply,map_one]
    exact Prod.ext hr hs

end LU.Arithmetic.Jordan
end

-- From Next.LevelIndex
section
namespace LU.Arithmetic.Local

namespace Modulo

open LU.Parabolic Matrix.SpecialLinearGroup

variable {s t : ℕ}

def coord (g : ambient t) (i j : Fin 2) : loc t :=
  ⟨g.val.val i j,g.property i j⟩

noncomputable def entry (hc : s.Coprime t) (g : ambient t) (i j : Fin 2) : ZMod s :=
  reduce hc (coord g i j)

theorem entry_mul (hc : s.Coprime t) (g h : ambient t) (i j : Fin 2) :
    entry hc (g*h) i j = entry hc g i 0 * entry hc h 0 j +
      entry hc g i 1 * entry hc h 1 j := by
  have e : coord (g*h) i j = coord g i 0 * coord h 0 j + coord g i 1 * coord h 1 j := by
    apply Subtype.ext
    change (g.val*h.val).val i j = _
    rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    rfl
  unfold entry
  rw [e,map_add,map_mul,map_mul]

theorem entry_det (hc : s.Coprime t) (g : ambient t) :
    entry hc g 0 0 * entry hc g 1 1 - entry hc g 0 1 * entry hc g 1 0 = 1 := by
  have e : coord g 0 0 * coord g 1 1 - coord g 0 1 * coord g 1 0 = 1 := by
    apply Subtype.ext
    exact det_eq g.val
  simpa only [entry,map_mul,map_sub,map_one] using congrArg (reduce hc) e

theorem level_iff (hc : s.Coprime t) (g : ambient t) :
    g.val ∈ level s t ↔ entry hc g 0 0 = 1 ∧ entry hc g 1 0 = 0 := by
  constructor
  · rintro ⟨a,b,c,d,ha,_,hc',_,he⟩
    refine ⟨(reduce_one hc _).mpr ⟨a,ha,?_⟩,(reduce_zero hc _).mpr ⟨c,hc',?_⟩⟩
    · change g.val.val 0 0 = _
      rw [he]
      simp
    · change g.val.val 1 0 = _
      rw [he]
      simp
  · rintro ⟨h₀,h₁⟩
    have h₂ := entry_det hc g
    rw [h₀,h₁,one_mul,mul_zero,sub_zero] at h₂
    obtain ⟨a,ha,ea⟩ := (reduce_one hc _).mp h₀
    obtain ⟨c,hc',ec⟩ := (reduce_zero hc _).mp h₁
    obtain ⟨d,hd,ed⟩ := (reduce_one hc _).mp h₂
    refine ⟨a,g.val.val 0 1,c,d,ha,g.property 0 1,hc',hd,?_⟩
    rw [Int.cast_natCast]
    ext i j
    fin_cases i <;> fin_cases j
    · exact ea
    · rfl
    · exact ec
    · exact ed

noncomputable def column (hc : s.Coprime t) (g : ambient t) : Jordan.Primitive (ZMod s) :=
  ⟨(entry hc g 0 0,entry hc g 1 0),entry hc g 1 1,-entry hc g 0 1,by
    change entry hc g 1 1 * entry hc g 0 0 + -entry hc g 0 1 * entry hc g 1 0 = 1
    rw [mul_comm (entry hc g 1 1),neg_mul,← sub_eq_add_neg]
    exact entry_det hc g⟩

theorem column_eq (hc : s.Coprime t) (g h : ambient t) :
    column hc g = column hc h ↔
      entry hc g 0 0 = entry hc h 0 0 ∧ entry hc g 1 0 = entry hc h 1 0 :=
  ⟨fun e => ⟨congrArg (fun p => p.val.1) e,congrArg (fun p => p.val.2) e⟩,
    fun h => Subtype.ext (Prod.ext h.1 h.2)⟩

theorem column_mul {hc : s.Coprime t} {g h : ambient t} (r : ambient t)
    (he : column hc g = column hc h) : column hc (r*g) = column hc (r*h) := by
  obtain ⟨h₀,h₁⟩ := (column_eq hc _ _).mp he
  apply (column_eq hc _ _).mpr
  simp only [entry_mul,h₀,h₁,and_self]

theorem column_base (hc : s.Coprime t) :
    entry hc 1 0 0 = 1 ∧ entry hc 1 1 0 = 0 :=
  (level_iff hc 1).mp (level s t).one_mem

theorem coset_iff (hc : s.Coprime t) (g h : ambient t) :
    g⁻¹*h ∈ (level s t).subgroupOf (ambient t) ↔ column hc g = column hc h := by
  have hh : g⁻¹*h ∈ (level s t).subgroupOf (ambient t) ↔
      column hc (g⁻¹*h) = column hc 1 := by
    rw [column_eq,(column_base hc).1,(column_base hc).2]
    rw [Subgroup.mem_subgroupOf]
    exact level_iff hc (g⁻¹*h)
  rw [hh]
  exact ⟨fun e => by simpa using (column_mul g e).symm,
    fun e => by simpa using (column_mul g⁻¹ e).symm⟩

def Hit (hc : s.Coprime t) (x y : ZMod s) : Prop :=
  ∃ g : ambient t, entry hc g 0 0 = x ∧ entry hc g 1 0 = y

theorem Hit.base (hc : s.Coprime t) : Hit hc 1 0 :=
  ⟨1,column_base hc⟩

theorem Hit.up [NeZero s] {hc : s.Coprime t} {x y : ZMod s}
    (h : Hit hc x y) (u : ZMod s) : Hit hc (x+u*y) y := by
  obtain ⟨g,hx,hy⟩ := h
  have hu : (u.val : ℚ) ∈ loc t := ⟨u.val,0,by simp⟩
  let U : ambient t := ⟨upper u.val,by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact hu | exact (loc t).one_mem | exact (loc t).zero_mem⟩
  have h₀ : coord U 0 0 = 1 := Subtype.ext rfl
  have h₁ : coord U 0 1 = u.val := Subtype.ext rfl
  have h₂ : coord U 1 0 = 0 := Subtype.ext rfl
  have h₃ : coord U 1 1 = 1 := Subtype.ext rfl
  refine ⟨U*g,?_⟩
  rw [entry_mul,entry_mul,hx,hy]
  simp [entry,h₀,h₁,h₂,h₃]

theorem Hit.down [NeZero s] {hc : s.Coprime t} {x y : ZMod s}
    (h : Hit hc x y) (v : ZMod s) : Hit hc x (v*x+y) := by
  obtain ⟨g,hx,hy⟩ := h
  have hv : (v.val : ℚ) ∈ loc t := ⟨v.val,0,by simp⟩
  let L : ambient t := ⟨lower v.val,by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact hv | exact (loc t).one_mem | exact (loc t).zero_mem⟩
  have h₀ : coord L 0 0 = 1 := Subtype.ext rfl
  have h₁ : coord L 0 1 = 0 := Subtype.ext rfl
  have h₂ : coord L 1 0 = v.val := Subtype.ext rfl
  have h₃ : coord L 1 1 = 1 := Subtype.ext rfl
  refine ⟨L*g,?_⟩
  rw [entry_mul,entry_mul,hx,hy]
  simp [entry,h₀,h₁,h₂,h₃]

theorem column_surjective [NeZero s] (hc : s.Coprime t) : Function.Surjective (column hc) := by
  rintro ⟨⟨x,y⟩,h⟩
  change IsCoprime x y at h
  obtain ⟨u,hu⟩ := Jordan.unit_add_mul h
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp hu
  have h₁ : Hit hc 1 1 := by simpa using (Hit.base hc).down 1
  have h₂ : Hit hc (x+u*y) 1 := by
    simpa [add_comm] using h₁.up (x+u*y-1)
  have h₃ : Hit hc (x+u*y) y := by
    simpa [mul_assoc,hz] using h₂.down ((y-1)*z)
  have h₄ : Hit hc x y := by
    simpa [neg_mul] using h₃.up (-u)
  obtain ⟨g,hx,hy⟩ := h₄
  exact ⟨g,Subtype.ext (Prod.ext hx hy)⟩

noncomputable def columnsEquiv [NeZero s] (hc : s.Coprime t) :
    (ambient t ⧸ (level s t).subgroupOf (ambient t)) ≃ Jordan.Primitive (ZMod s) := by
  let H := (level s t).subgroupOf (ambient t)
  let f : (ambient t ⧸ H) → Jordan.Primitive (ZMod s) :=
    Quotient.lift (column hc) (fun g h e =>
      (coset_iff hc g h).mp (QuotientGroup.leftRel_apply.mp e))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective b
    exact fun e => QuotientGroup.eq.mpr ((coset_iff hc g h).mpr e)
  · intro c
    obtain ⟨g,hg⟩ := column_surjective hc c
    exact ⟨QuotientGroup.mk g,hg⟩

theorem index_eq [NeZero s] (hc : s.Coprime t) :
    (level s t).relIndex (ambient t) = Nat.card (Jordan.Primitive (ZMod s)) :=
  Nat.card_congr (columnsEquiv hc)

end Modulo

theorem level_index (s t : ℕ) (hs : 0 < s) (_ht : 1 < t) (hc : s.Coprime t) :
    ((level s t).relIndex (ambient t) : ℚ) =
      (s : ℚ)^2 * ∏ p ∈ s.primeFactors, (1-1/(p:ℚ)^2) := by
  have : NeZero s := ⟨hs.ne'⟩
  rw [Modulo.index_eq hc]
  exact Jordan.count s

theorem level_finite (s t : ℕ) (hs : 0 < s) (_ht : 1 < t) (hc : s.Coprime t) :
    (level s t).IsFiniteRelIndex (ambient t) := by
  have : NeZero s := ⟨hs.ne'⟩
  have : Nonempty (Jordan.Primitive (ZMod s)) := ⟨⟨(1,0),isCoprime_one_left⟩⟩
  constructor
  rw [Modulo.index_eq hc]
  exact Nat.card_pos.ne'

end LU.Arithmetic.Local
end

-- From Next.Lifting
section
namespace LU.Arithmetic.Local

open LU.Parabolic Matrix.SpecialLinearGroup

open LU.Continuant

variable {s : ℤ} {t : ℕ}

theorem level_iff_fractional (hs : s ≠ 0) (ht : 1 < t) (hc : s.natAbs.Coprime t) :
    group (s/t) = level s t ↔ fractional (s/t) :=
  (congruence_iff hs ht hc).trans (signed_lifting s t hs ht hc).symm

theorem finite_iff_level (hs : s ≠ 0) (ht : 1 < t) (hc : s.natAbs.Coprime t) :
    (group (s/t)).IsFiniteRelIndex (ambient t) ↔ group (s/t) = level s t := by
  refine ⟨fun h => (level_iff_fractional hs ht hc).mpr
    (finite_ambient_implies_fractional s ht h),?_⟩
  intro h
  rw [h,← level_natAbs]
  exact level_finite _ _ (Int.natAbs_pos.mpr hs) ht hc

theorem finite_iff_fractional (hs : s ≠ 0) (ht : 1 < t) (hc : s.natAbs.Coprime t) :
    (group (s/t)).IsFiniteRelIndex (ambient t) ↔ fractional (s/t) :=
  (finite_iff_level hs ht hc).trans (level_iff_fractional hs ht hc)

theorem group_index (hs : s ≠ 0) (ht : 1 < t) (hc : s.natAbs.Coprime t)
    (h : fractional (s/t)) :
    ((group (s/t)).relIndex (ambient t) : ℚ) =
      (s:ℚ)^2 * ∏ p ∈ s.natAbs.primeFactors, (1-1/(p:ℚ)^2) := by
  rw [(level_iff_fractional hs ht hc).mpr h,← level_natAbs,
    level_index _ _ (Int.natAbs_pos.mpr hs) ht hc]
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]

end LU.Arithmetic.Local
end

-- From Next.SmallIntegralClassification
section
namespace LU.Arithmetic.Local

open LU.Parabolic

theorem signed_level_finite (s : ℤ) (t : ℕ) (hs : s ≠ 0) (hc : s.natAbs.Coprime t) :
    (level s t).IsFiniteRelIndex (ambient t) := by
  have : NeZero s.natAbs := ⟨Int.natAbs_ne_zero.mpr hs⟩
  have : Nonempty (Jordan.Primitive (ZMod s.natAbs)) := ⟨⟨(1,0),isCoprime_one_left⟩⟩
  rw [← level_natAbs]
  constructor
  rw [Modulo.index_eq hc]
  exact Nat.card_pos.ne'

theorem global_finite_iff_level (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 0 < t)
    (hc : s.natAbs.Coprime t) :
    (group (s/t)).IsFiniteRelIndex (ambient t) ↔ group (s/t) = level s t := by
  refine ⟨fun hf => ?_, fun he => by rw [he]; exact signed_level_finite s t hs hc⟩
  by_cases h : t = 1
  · subst t
    rw [Nat.cast_one, div_one, integral_group_iff s hs, ← Int.natCast_natAbs]
    by_contra h'
    exact outside_ambient s 1 ht (by omega) hf
  · exact (finite_iff_level hs (by omega) hc).mp hf

theorem global_level_iff (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 0 < t)
    (hc : s.natAbs.Coprime t) :
    group (s/t) = level s t ↔ |(s : ℚ)/t| ≤ 4 ∧ upper (1/(t : ℚ)) ∈ group (s/t) := by
  constructor
  · intro he
    have hf := (global_finite_iff_level s t hs ht hc).mpr he
    have hn : s.natAbs ≤ 4*t := le_of_not_gt fun h => outside_ambient s t ht h hf
    have ht' : (0 : ℚ) < t := by exact_mod_cast ht
    constructor
    · rw [abs_div, abs_of_pos ht', div_le_iff₀ ht', ← Int.cast_abs,
        ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hn
    · rw [he]
      refine elementary_le_level s t (elem_upper s ?_)
      exact ⟨1,1,by simp [ht.ne']⟩
  · rintro ⟨hb,hu⟩
    by_cases h : t = 1
    · subst t
      rw [Nat.cast_one, div_one] at hb ⊢
      exact integral_group_le s hs (by exact_mod_cast hb)
    · exact (congruence_iff hs (by omega) hc).mpr hu

theorem global_index (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 0 < t)
    (hc : s.natAbs.Coprime t) (h : group (s/t) = level s t) :
    ((group (s/t)).relIndex (ambient t) : ℚ) =
      (s : ℚ)^2 * ∏ p ∈ s.natAbs.primeFactors, (1-1/(p : ℚ)^2) := by
  by_cases h₁ : t = 1
  · have : NeZero s.natAbs := ⟨Int.natAbs_ne_zero.mpr hs⟩
    rw [h, ← level_natAbs, Modulo.index_eq hc, Jordan.count,
      ← Int.cast_natCast s.natAbs, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  · have ht' : 1 < t := by omega
    exact group_index hs ht' hc ((level_iff_fractional hs ht' hc).mp h)

theorem global_classification (s : ℤ) (t : ℕ) (hs : s ≠ 0) (ht : 0 < t)
    (hc : s.natAbs.Coprime t) :
    let q := (s : ℚ)/t
    ((group q).IsFiniteRelIndex (ambient t) ↔ group q = level s t) ∧
    (group q = level s t ↔ |q| ≤ 4 ∧ upper (1/(t : ℚ)) ∈ group q) ∧
    (group q = level s t →
      ((group q).relIndex (ambient t) : ℚ) =
        (s : ℚ)^2 * ∏ p ∈ s.natAbs.primeFactors, (1-1/(p : ℚ)^2)) :=
  ⟨global_finite_iff_level s t hs ht hc, global_level_iff s t hs ht hc,
    global_index s t hs ht hc⟩

end LU.Arithmetic.Local
end
