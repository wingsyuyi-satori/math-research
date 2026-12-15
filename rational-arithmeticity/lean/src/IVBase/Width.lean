module

public import IVBase.Overgroups

@[expose] public section

/-!
# Paper IV. Width

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.WidthIntegral
section
namespace LU.Arithmetic.Width

open LU.Parabolic LU.Arithmetic.Local

open Matrix.SpecialLinearGroup

open LU.Arithmetic.Upward hiding upper lower

noncomputable section

variable {g h f P Q : SL2Q} {q z x y : ℚ} {k M m n r t w : ℕ} {s : ℤ}

def Scaled (M : ℕ) (g : SL2Q) : Prop := Upward.Bound (loc 1) (M:ℚ) g

def H (q : ℚ) : Subgroup SL2Q := group q ⊓ ambient 1

theorem integer_iff : x ∈ loc 1 ↔ ∃ a : ℤ, x = a := by
  constructor
  · rintro ⟨a,j,h⟩
    exact ⟨a,by simpa using h⟩
  rintro ⟨a,rfl⟩
  exact int_mem 1 a

theorem integral_iff : g ∈ ambient 1 ↔ ∀ i j, ∃ a : ℤ, g.val i j = a :=
  ⟨fun h i j => integer_iff.mp (h i j),fun h i j => integer_iff.mpr (h i j)⟩

theorem scaled_iff : Scaled M g ↔ ∀ i j, ∃ a : ℤ, M * g.val i j = a :=
  ⟨fun h i j => integer_iff.mp (h i j),fun h i j => integer_iff.mpr (h i j)⟩

end

end LU.Arithmetic.Width
end

-- From Next.WidthCosets
section
namespace LU.Arithmetic.Width

open LU.Parabolic LU.Arithmetic.Local

open Matrix.SpecialLinearGroup

open LU.Arithmetic.Upward hiding upper lower

noncomputable section

variable {g h f P Q : SL2Q} {q z x y : ℚ} {k M m n r t w : ℕ} {s : ℤ}

open NumberField

open LU.Arithmetic.FiniteReduction (overring)

theorem pair_eq_group (q : ℚ) : Spectrum.pair q = group q := by
  rw [Coefficient.pair_eq]
  rfl

theorem rational_integer (a : 𝓞 ℚ) : algebraMap (𝓞 ℚ) ℚ a ∈ loc 1 := by
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp a.property
  rw [algebraMap_int_eq] at hb
  exact integer_iff.mpr ⟨b,hb.symm⟩

theorem integer_conjugates (q : ℚ) : Conjugates q 1 (group q) := by
  intro g hg a
  rw [pair_eq_group] at hg
  obtain ⟨b,hb⟩ := integer_iff.mp (rational_integer a)
  rw [Nat.cast_one,one_mul,hb]
  exact (group q).mul_mem ((group q).mul_mem hg (upper_mem q b)) ((group q).inv_mem hg)

theorem loc_overring (ht : 1 < t) (hc : s.natAbs.Coprime t) :
    loc t ≤ (overring ((s:ℚ)/t)).toSubring := by
  let S := overring ((s:ℚ)/t)
  have hq : (s:ℚ)/t ∈ S := (FiniteReduction.generator ((s:ℚ)/t)).property
  have hb := Int.gcd_eq_gcd_ab s t
  rw [Int.gcd_def,Int.natAbs_natCast,hc.gcd_eq_one] at hb
  have hv : (t:ℚ)⁻¹ ∈ S := by
    have he : (t:ℚ)⁻¹ = ((s:ℚ)/t)*(s.gcdA t:ℚ)+(s.gcdB t:ℚ) := by
      have h₀ : (t:ℚ) ≠ 0 := by positivity
      have h₁ : (1:ℚ) = s*(s.gcdA t:ℚ)+t*(s.gcdB t:ℚ) := by exact_mod_cast hb
      field_simp
      linear_combination h₁
    rw [he]
    exact S.add_mem (S.mul_mem hq (S.intCast_mem _)) (S.intCast_mem _)
  intro x hx
  obtain ⟨a,k,rfl⟩ := (mem_loc ht).mp hx
  rw [div_eq_mul_inv (a:ℚ),← inv_pow]
  exact S.mul_mem (S.intCast_mem _) (S.pow_mem hv _)

theorem integral_le (t : ℕ) : ambient 1 ≤ ambient t := by
  intro g hg i j
  obtain ⟨a,ha⟩ := integral_iff.mp hg i j
  rw [ha]
  exact int_mem t a

theorem integral_residual (ht : 1 < t) (hc : s.natAbs.Coprime t)
    (hg : g ∈ ambient t) : ∃ h ∈ group ((s:ℚ)/t), h⁻¹*g ∈ ambient 1 := by
  let A : Subalgebra (𝓞 ℚ) ℚ := ⊥
  let q := (s:ℚ)/t
  obtain ⟨h,hh,he⟩ := residual A (integer_conjugates q) Nat.one_pos Nat.one_pos g
  have hi := (ambient t).mul_mem ((ambient t).inv_mem (group_le_ambient s ht hh)) hg
  refine ⟨h,hh,fun i j => ?_⟩
  have hv : (h⁻¹*g).val i j ∈ newPlaces A q := by
    obtain ⟨a,ha,ha'⟩ := he i j
    rw [Nat.cast_one,one_mul] at ha'
    have hone : (1:SL2Q).val i j ∈ newPlaces A q := by
      fin_cases i <;> fin_cases j <;> simp
    rw [← sub_sub_cancel ((1:SL2Q).val i j) ((h⁻¹*g).val i j),ha']
    exact (newPlaces A q).sub_mem hone ha
  have hbot := intersect (loc_overring ht hc (hi i j)) hv
  obtain ⟨a,ha⟩ := Algebra.mem_bot.mp hbot
  rw [← ha]
  exact rational_integer a

theorem representative (ht : 1 < t) (hc : s.natAbs.Coprime t)
    (hg : g ∈ ambient t) : ∃ f ∈ group ((s:ℚ)/t), f*g⁻¹ ∈ ambient 1 := by
  obtain ⟨h,hh,he⟩ := integral_residual ht hc ((ambient t).inv_mem hg)
  exact ⟨h⁻¹,(group _).inv_mem hh,he⟩

theorem product_iff (ht : 1 < t) (hc : s.natAbs.Coprime t) (g : SL2Q) :
    (g ∈ ambient t ↔ ∃ h ∈ ambient 1, ∃ f ∈ group ((s:ℚ)/t), g = h*f) ∧
    (g ∈ ambient t ↔ ∃ f ∈ group ((s:ℚ)/t), ∃ h ∈ ambient 1, g = f*h) := by
  refine ⟨⟨fun hg => ?_,?_⟩,⟨fun hg => ?_,?_⟩⟩
  · obtain ⟨f,hf,he⟩ := representative ht hc hg
    exact ⟨_,(ambient 1).inv_mem he,f,hf,by rw [mul_inv_rev,inv_inv,inv_mul_cancel_right]⟩
  · rintro ⟨h,hh,f,hf,rfl⟩
    exact (ambient t).mul_mem (integral_le t hh) (group_le_ambient s ht hf)
  · obtain ⟨f,hf,he⟩ := integral_residual ht hc hg
    exact ⟨f,hf,_,he,by rw [mul_inv_cancel_left]⟩
  rintro ⟨f,hf,h,hh,rfl⟩
  exact (ambient t).mul_mem (group_le_ambient s ht hf) (integral_le t hh)

theorem index_integral (ht : 1 < t) (hc : s.natAbs.Coprime t) :
    (H ((s:ℚ)/t)).relIndex (ambient 1) = (group ((s:ℚ)/t)).relIndex (ambient t) := by
  rw [H,Subgroup.inf_relIndex_right]
  apply index_of_factor ((group ((s:ℚ)/t)).subgroupOf (ambient t))
    (Subgroup.inclusion (integral_le t))
  intro g
  obtain ⟨h,hh,he⟩ := integral_residual ht hc g.property
  exact ⟨⟨h,group_le_ambient s ht hh⟩,hh,⟨h⁻¹*g.val,he⟩,rfl⟩

end

end LU.Arithmetic.Width

namespace LU.Arithmetic.Width

open LU.Parabolic LU.Arithmetic.Local

open Matrix.SpecialLinearGroup

open LU.Arithmetic.Upward hiding upper lower

noncomputable section

variable {g h f P Q : SL2Q} {q z x y : ℚ} {k M m n r t w : ℕ} {s : ℤ}

theorem upper_integral : upper x ∈ ambient 1 ↔ x ∈ loc 1 := by
  refine ⟨fun h => h 0 1,fun hx i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [hx]

end

end LU.Arithmetic.Width

namespace LU.Arithmetic.Width

open LU.Parabolic LU.Arithmetic.Local

open Matrix.SpecialLinearGroup

open LU.Arithmetic.Upward hiding upper lower

noncomputable section

variable {g h f P Q : SL2Q} {q z x y : ℚ} {k M m n r t w : ℕ} {s : ℤ}

variable {hr : 0 < r}

end

end LU.Arithmetic.Width
end

-- From Next.WidthSign
section
namespace LU.Arithmetic.Width

open LU.Parabolic LU.Arithmetic.Local

open Matrix.SpecialLinearGroup

open LU.Arithmetic.Upward hiding upper lower

noncomputable section

variable {g h f P Q : SL2Q} {q z x y : ℚ} {k M m n r t w : ℕ} {s : ℤ}

open scoped MatrixGroups

def turn : SL2Q := ⟨!![0,-1;1,0],by simp [Matrix.det_fin_two]⟩

theorem turn_val : turn.val = !![0,-1;1,0] := rfl

theorem upper_one_integral : upper 1 ∈ ambient 1 := upper_integral.mpr (loc 1).one_mem

theorem turn_integral : turn ∈ ambient 1 := by
  intro i j
  rw [turn_val]
  fin_cases i <;> fin_cases j <;> simp

theorem ambient_generated : Subgroup.closure {turn,upper 1} = ambient 1 := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ (rfl|h)
    · exact turn_integral
    obtain rfl := Set.mem_singleton_iff.mp h
    exact upper_one_integral
  intro g hg
  let φ := sl (Int.castRingHom ℚ)
  choose a b using integral_iff.mp hg
  let A : SL(2,ℤ) := ⟨Matrix.of a,by
    rw [Matrix.det_fin_two]
    change a 0 0*a 1 1-a 0 1*a 1 0 = 1
    have he := LU.Parabolic.det_eq g
    rw [b,b,b,b] at he
    exact_mod_cast he⟩
  have hA : φ A = g := by
    apply Subtype.ext
    ext i j
    exact (b i j).symm
  rw [← hA]
  have h : A ∈ Subgroup.closure {ModularGroup.S,ModularGroup.T} := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top _
  apply (Subgroup.closure_le ((Subgroup.closure {turn,upper 1}).comap φ)).mpr _ h
  rintro _ (rfl|h)
  · change φ ModularGroup.S ∈ Subgroup.closure {turn,upper 1}
    have hs : φ ModularGroup.S = turn := by
      apply Subtype.ext
      ext i j
      unfold φ
      rw [sl_entry]
      fin_cases i <;> fin_cases j <;> norm_num [ModularGroup.S,turn]
    rw [hs]
    exact Subgroup.subset_closure (Set.mem_insert _ _)
  obtain rfl := Set.mem_singleton_iff.mp h
  change φ ModularGroup.T ∈ Subgroup.closure {turn,upper 1}
  have ht : φ ModularGroup.T = upper 1 := by
    apply Subtype.ext
    ext i j
    unfold φ
    rw [sl_entry]
    fin_cases i <;> fin_cases j <;> norm_num [ModularGroup.T]
  rw [ht]
  exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem integral_fg : Group.FG (ambient 1) :=
  (Group.fg_iff_subgroup_fg _).mpr ((ambient 1).fg_iff.mpr
    ⟨_,ambient_generated,(Set.finite_singleton _).insert _⟩)

end

end LU.Arithmetic.Width

namespace LU.Arithmetic.Width

open LU.Parabolic LU.Arithmetic.Local

open Matrix.SpecialLinearGroup

open LU.Arithmetic.Upward hiding upper lower

noncomputable section

variable {g h f P Q : SL2Q} {q z x y : ℚ} {k M m n r t w : ℕ} {s : ℤ}

variable {a b : SL2Q}

end

end LU.Arithmetic.Width
end

-- From Next.GreenbergCuts
section
namespace Certified.Greenberg

open Claim.Greenberg Claim.IV LU.Arithmetic LU.Arithmetic.Propagation LU.Parabolic

variable {q : ℚ}

theorem integral_eq : integral = Local.ambient 1 := by
  rw [integral,Certified.IV.rat_ring Nat.one_pos]
  rfl

theorem cut_eq (q : ℚ) : cut q = Width.H q := by
  rw [cut,integral_eq]
  rfl

theorem index_cut (ht : 1 < q.den) :
    (cut q).relIndex integral = (Γ q).relIndex (SL₂ (rationalsAt q.den)) := by
  rw [cut_eq,integral_eq,Certified.IV.rat_ring q.den_pos]
  have h := Width.index_integral ht q.reduced
  rw [Rat.num_div_den] at h
  exact h

theorem cut_iff (ht : 1 < q.den) :
    (cut q).IsFiniteRelIndex integral ↔ (Γ q).IsFiniteRelIndex (SL₂ (rationalsAt q.den)) := by
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
      Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,index_cut ht]

theorem arithmetic_iff (hq : q ≠ 0) (ht : 1 < q.den) :
    (Γ q).IsFiniteRelIndex (SL₂ (rationalsAt q.den)) ↔ fractional q := by
  rw [Certified.IV.rat_ring q.den_pos]
  have h := Local.finite_iff_fractional (Rat.num_ne_zero.mpr hq) ht q.reduced
  rw [Rat.num_div_den] at h
  exact h

theorem interval_cuts : Interval ↔ ArithmeticCuts := by
  refine ⟨fun h q hq => (cut_iff hq.2.2).mpr (h q hq.1 hq.2.1),?_⟩
  intro h
  apply (Certified.IV.interval_iff.trans arithmetic_iff_shifts).mpr
  intro q hq hu ht
  exact (arithmetic_iff (abs_pos.mp hq) ht).mp ((cut_iff ht).mp (h q ⟨hq,hu,ht⟩))

theorem den_gt {x : ℚ} (h : 0 < |x|) (hl : |x| < 1) : 1 < x.den := by
  by_contra! he
  have hz := (Rat.den_eq_one_iff x).mp (by have := x.den_pos; omega)
  rw [← hz] at h hl
  have hp : 0 < |x.num| := by exact_mod_cast h
  have hn : |x.num| < 1 := by exact_mod_cast hl
  omega

theorem small_entry (hq : Interior q) : SmallEntry (Γ q) := by
  obtain ⟨h0,hu,ht⟩ := hq
  have hden : 1 < |q|.den := by
    rcases le_total 0 q with hp | hn
    · rwa [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn]
      exact ht
  obtain ⟨n,hn,h⟩ := turn_small h0 hu (by decide : (0:ℚ) < 1)
  refine ⟨turn |q| ^ n,?_,abs_pos.mpr (turn_nonzero hden hn),h⟩
  have hmem := (group |q|).pow_mem (turn_mem _) n
  have he : group |q| = group q := by
    rcases le_total 0 q with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,group_neg]
  rw [he] at hmem
  exact hmem

end Certified.Greenberg
end

-- From Next.GreenbergDenominator
section
namespace LU.Arithmetic.Greenberg.Denominator

open Claim.Greenberg Claim.IV Local

variable {g h : SL ℚ} {D E m p k : ℕ}

theorem clear_rat (m : ℕ) (x : ℚ) :
    (∃ z : ℤ, (m:ℚ)*x = z) ↔ x.den ∣ m := by
  constructor
  · rintro ⟨z,hz⟩
    by_cases hm : m = 0
    · rw [hm]; exact dvd_zero _
    have he : x = Rat.divInt z (m:ℤ) := by
      rw [Rat.divInt_eq_div,Int.cast_natCast]
      exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hz)
    rw [he]
    exact_mod_cast Rat.den_dvd z (m:ℤ)
  · rintro ⟨d,rfl⟩
    exact ⟨d*x.num,by rw [Nat.cast_mul,mul_comm (x.den:ℚ),mul_assoc,
      Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]⟩

theorem clear_iff : Clears m g ↔ ∀ i j, (g.val i j).den ∣ m := by
  simp only [Clears,clear_rat]

noncomputable def denominator (g : SL ℚ) : ℕ :=
  Finset.univ.lcm (fun ij : Fin 2 × Fin 2 => (g.val ij.1 ij.2).den)

theorem exact_den (g : SL ℚ) : ExactDen (denominator g) g := by
  constructor
  · apply Nat.pos_of_ne_zero
    exact Finset.lcm_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _
  · intro m
    rw [clear_iff,denominator,Finset.lcm_dvd_iff]
    exact ⟨fun h ij _ => h _ _,fun h i j => h (i,j) (Finset.mem_univ _)⟩

theorem bound_iff : Clears m g ↔ Upward.Bound (loc 1) (m:ℚ) g := Width.scaled_iff.symm

theorem clears_mul (hg : Clears D g) (hh : Clears E h) : Clears (D*E) (g*h) := by
  rw [bound_iff,Nat.cast_mul]
  exact (bound_iff.mp hg).mul (bound_iff.mp hh)

theorem clears_inv (hg : Clears D g) : Clears D g⁻¹ :=
  bound_iff.mpr (bound_iff.mp hg).inv

theorem clears_self (hg : ExactDen D g) : Clears D g := (hg.2 D).mpr (dvd_refl _)

theorem exact_one : ExactDen 1 1 := by
  refine ⟨Nat.one_pos,fun m => ⟨fun _ => one_dvd _,fun _ => ?_⟩⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨m,by simp⟩
  · exact ⟨0,by simp⟩
  · exact ⟨0,by simp⟩
  · exact ⟨m,by simp⟩

theorem exact_mul (hg : ExactDen D g) (hh : ExactDen E h) (hc : D.Coprime E) :
    ExactDen (D*E) (g*h) := by
  refine ⟨Nat.mul_pos hg.1 hh.1,?_⟩
  intro m
  constructor
  · intro hm
    have hd := clears_mul hm (clears_inv (clears_self hh))
    have he := clears_mul (clears_inv (clears_self hg)) hm
    rw [mul_inv_cancel_right] at hd
    rw [inv_mul_cancel_left] at he
    exact hc.mul_dvd_of_dvd_of_dvd
      (hc.dvd_of_dvd_mul_right ((hg.2 _).mp hd))
      (hc.symm.dvd_of_dvd_mul_left ((hh.2 _).mp he))
  · intro hm
    exact clear_iff.mpr fun i j =>
      (clear_iff.mp (clears_mul (clears_self hg) (clears_self hh)) i j).trans hm

theorem prime_entry (hp : Nat.Prime p) (hd : p^k ∣ denominator g) :
    ∃ i j, p^k ∣ (g.val i j).den := by
  have h := (hp.pow_dvd_iff_le_factorization (exact_den g).1.ne').mp hd
  unfold denominator at h
  rw [Finset.factorization_lcm (fun _ _ => Rat.den_ne_zero _)] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun ij : Fin 2 × Fin 2 => (g.val ij.1 ij.2).den.factorization p)
  rw [hi] at h
  exact ⟨i.1,i.2,(hp.pow_dvd_iff_le_factorization (Rat.den_ne_zero _)).mpr h⟩

theorem entry_unbounded {G : Subgroup (SL ℚ)} (hp : Nat.Prime p) :
    UnboundedAt G p ↔ ∀ k : ℕ, ∃ g ∈ G, ∃ i j, p^k ∣ (g.val i j).den := by
  constructor
  · intro h k
    obtain ⟨g,hg,h'⟩ := h k
    exact ⟨g,hg,prime_entry hp (h' _ (clears_self (exact_den g)))⟩
  rintro h k
  obtain ⟨g,hg,i,j,hd⟩ := h k
  exact ⟨g,hg,fun _ he => hd.trans (clear_iff.mp he i j)⟩

end LU.Arithmetic.Greenberg.Denominator
end
