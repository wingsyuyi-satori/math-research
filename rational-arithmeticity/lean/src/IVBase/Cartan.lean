module

public import IVBase.Coordinates

@[expose] public section

/-!
# Paper IV. Cartan

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.GreenbergCartanPivot
section
namespace LU.Arithmetic.Greenberg.Cartan

open Claim.IV Claim.Greenberg Matrix.SpecialLinearGroup

noncomputable section

variable {D E : ℕ} {g h x y : SL ℚ}

theorem integral_iff : g ∈ integral ↔ Clears 1 g := by
  have he : rationalsAt 1 ≤ (Int.castRingHom ℚ).range := by
    apply Subring.closure_le.mpr
    rw [Set.singleton_subset_iff]
    simp
  constructor
  · intro hg i j
    obtain ⟨a,ha⟩ := he (hg i j)
    exact ⟨a,by rw [Nat.cast_one,one_mul]; exact ha.symm⟩
  · intro hg i j
    obtain ⟨a,ha⟩ := hg i j
    rw [Nat.cast_one,one_mul] at ha
    rw [ha]
    exact intCast_mem _ a

theorem clears_mul (hg : Clears D g) (hh : Clears E h) : Clears (D*E) (g*h) := by
  intro i j
  obtain ⟨a,ha⟩ := hg i 0
  obtain ⟨b,hb⟩ := hg i 1
  obtain ⟨c,hc⟩ := hh 0 j
  obtain ⟨d,hd⟩ := hh 1 j
  refine ⟨a*c + b*d,?_⟩
  rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two,Nat.cast_mul,mul_add,
    mul_mul_mul_comm,mul_mul_mul_comm (D:ℚ) E (g.val i 1),ha,hb,hc,hd,
    Int.cast_add,Int.cast_mul,Int.cast_mul]

def Same (g x : SL ℚ) : Prop := ∃ u ∈ integral, ∃ v ∈ integral, x = u*g*v

theorem Same.refl (g : SL ℚ) : Same g g :=
  ⟨1,integral.one_mem,1,integral.one_mem,by simp⟩

theorem Same.symm (h : Same g x) : Same x g := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  exact ⟨u⁻¹,integral.inv_mem hu,v⁻¹,integral.inv_mem hv,by group⟩

theorem Same.trans (h : Same g x) (h' : Same x y) : Same g y := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  obtain ⟨u',hu',v',hv',rfl⟩ := h'
  exact ⟨u'*u,integral.mul_mem hu' hu,v*v',integral.mul_mem hv hv',by group⟩

theorem Same.left (h : Same g x) {u : SL ℚ} (hu : u ∈ integral) : Same g (u*x) :=
  h.trans ⟨u,hu,1,integral.one_mem,by rw [mul_one]⟩

theorem Same.right (h : Same g x) {v : SL ℚ} (hv : v ∈ integral) : Same g (x*v) :=
  h.trans ⟨1,integral.one_mem,v,hv,by rw [one_mul]⟩

theorem Same.clears (h : Same g x) (hg : Clears D g) : Clears D x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  simpa only [one_mul,mul_one] using
    clears_mul (clears_mul (integral_iff.mp hu) hg) (integral_iff.mp hv)

theorem Same.exactDen (h : Same g x) (hg : ExactDen D g) : ExactDen D x :=
  ⟨hg.1,fun m => ⟨fun hm => (hg.2 m).mp (h.symm.clears hm),
    fun hd => h.clears ((hg.2 m).mpr hd)⟩⟩

def turn (n : ℤ) : SL ℚ := ⟨!![-(n:ℚ),1;-1,0],by simp [Matrix.det_fin_two]⟩

def twist (n : ℤ) : SL ℚ := ⟨!![-(n:ℚ),-1;1,0],by simp [Matrix.det_fin_two]⟩

def sign : SL ℚ := ⟨!![-1,0;0,-1],by simp [Matrix.det_fin_two]⟩

theorem turn_mem (n : ℤ) : turn n ∈ integral := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [turn]

theorem twist_mem (n : ℤ) : twist n ∈ integral := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [twist]

theorem sign_mem : sign ∈ integral := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sign]

theorem upper_mem (n : ℤ) : U (n:ℚ) ∈ integral := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U]

theorem lower_mem (n : ℤ) : L (n:ℚ) ∈ integral := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [L]

theorem positive (g : SL ℚ) : ∃ x : SL ℚ, Same g x ∧ 0 < x.val 0 0 := by
  have h : ∃ y : SL ℚ, Same g y ∧ y.val 0 0 ≠ 0 := by
    by_cases hg : g.val 0 0 = 0
    · have hn : g.val 1 0 ≠ 0 := by
        intro he
        have hd := g.property
        rw [Matrix.det_fin_two,hg,he] at hd
        simp at hd
      refine ⟨_,(Same.refl g).left (turn_mem 0),?_⟩
      rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
      simpa [turn] using hn
    · exact ⟨_,Same.refl g,hg⟩
  obtain ⟨y,hy,hn⟩ := h
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · refine ⟨_,hy.left sign_mem,?_⟩
    rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simpa [sign] using hneg
  exact ⟨_,hy,hpos⟩

def Pivot (D : ℕ) (g : SL ℚ) (a : ℕ) : Prop :=
  0 < a ∧ ∃ x : SL ℚ, Same g x ∧ (D:ℚ)*x.val 0 0 = a

theorem exists_pivot (hg : ExactDen D g) : ∃ a : ℕ, Pivot D g a := by
  obtain ⟨x,hx,hp⟩ := positive g
  obtain ⟨a,ha⟩ := hx.clears ((hg.2 D).mpr dvd_rfl) 0 0
  have ha' : 0 < a := by
    have h : 0 < (a:ℚ) := ha ▸ mul_pos (Nat.cast_pos.mpr hg.1) hp
    exact_mod_cast h
  refine ⟨a.toNat,by omega,x,hx,?_⟩
  rw [ha]
  exact_mod_cast (Int.toNat_of_nonneg ha'.le).symm

def Least (D : ℕ) (g : SL ℚ) (a : ℕ) : Prop :=
  Pivot D g a ∧ ∀ b : ℕ, Pivot D g b → a ≤ b

theorem least (hg : ExactDen D g) : ∃ a : ℕ, Least D g a := by
  classical
  have h := exists_pivot hg
  exact ⟨Nat.find h,Nat.find_spec h,fun _ => Nat.find_min' h⟩

variable {a : ℕ} {b : ℤ}

theorem Least.dvd (ha : Least D g a)
    (h : ∀ n : ℤ, ∃ y : SL ℚ, Same g y ∧ (D:ℚ)*y.val 0 0 = (b:ℚ) - a*n) :
    (a:ℤ) ∣ b := by
  have hp : 0 < (a:ℤ) := Nat.cast_pos.mpr ha.1.1
  have hl := Int.emod_lt_of_pos b hp
  have hn := Int.emod_nonneg b hp.ne'
  rw [Int.dvd_iff_emod_eq_zero]
  by_contra hne
  obtain ⟨y,hy,he⟩ := h (b/a)
  have hpiv : Pivot D g (b%a).toNat := by
    refine ⟨by omega,y,hy,?_⟩
    rw [he,← Int.cast_natCast (R := ℚ) (b%a).toNat,Int.toNat_of_nonneg hn,
      Int.emod_def,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  have := ha.2 _ hpiv
  omega

theorem Least.column (ha : Least D g a) (hx : Same g x)
    (hx₀ : (D:ℚ)*x.val 0 0 = a) (hx₁ : (D:ℚ)*x.val 1 0 = b) :
    (a:ℤ) ∣ b := by
  apply ha.dvd
  intro n
  refine ⟨_,hx.left (turn_mem n),?_⟩
  rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two,← hx₀,← hx₁]
  simp [turn]
  ring

theorem Least.row (ha : Least D g a) (hx : Same g x)
    (hx₀ : (D:ℚ)*x.val 0 0 = a) (hx₁ : (D:ℚ)*x.val 0 1 = b) :
    (a:ℤ) ∣ b := by
  apply ha.dvd
  intro n
  refine ⟨_,hx.right (twist_mem n),?_⟩
  rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two,← hx₀,← hx₁]
  simp [twist]
  ring

end

end LU.Arithmetic.Greenberg.Cartan
end

-- From Next.GreenbergCartan
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg Matrix.SpecialLinearGroup

noncomputable section

variable {D a : ℕ} {g h x : SL ℚ}

namespace Cartan

theorem Least.diagonal (ha : Least D g a) (hg : ExactDen D g) :
    ∃ x : SL ℚ, Same g x ∧ (D:ℚ)*x.val 0 0 = a ∧ x.val 0 1 = 0 ∧ x.val 1 0 = 0 := by
  obtain ⟨x,hx,hx₀⟩ := ha.1.2
  have h := hx.clears ((hg.2 D).mpr dvd_rfl)
  obtain ⟨b,hb⟩ := h 0 1
  obtain ⟨c,hc⟩ := h 1 0
  obtain ⟨m,rfl⟩ := ha.row hx hx₀ hb
  obtain ⟨n,rfl⟩ := ha.column hx hx₀ hc
  have hd : (D:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.1.ne'
  have h₁ : x.val 0 1 = x.val 0 0*m := by
    apply mul_left_cancel₀ hd
    rw [hb,← mul_assoc,hx₀,Int.cast_mul,Int.cast_natCast]
  have h₂ : x.val 1 0 = x.val 0 0*n := by
    apply mul_left_cancel₀ hd
    rw [hc,← mul_assoc,hx₀,Int.cast_mul,Int.cast_natCast]
  refine ⟨_,(hx.left (lower_mem (-n))).right (upper_mem (-m)),?_,?_,?_⟩
  all_goals
    rw [coe_mul,coe_mul]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
  · simpa [L,U] using hx₀
  · simp [L,U,h₁]
  · simp [L,U,h₂]
    ring

theorem Least.other (ha : Least D g a) (hg : ExactDen D g) (hx : Same g x)
    (hx₀ : (D:ℚ)*x.val 0 0 = a) (hx₁ : x.val 0 1 = 0) (hx₂ : x.val 1 0 = 0) :
    ∃ q : ℤ, (D:ℚ)*x.val 1 1 = a*q := by
  obtain ⟨b,hb⟩ := hx.clears ((hg.2 D).mpr dvd_rfl) 1 1
  have hu : U (1:ℚ) ∈ integral := by simpa using upper_mem 1
  have hd : (a:ℤ) ∣ b := ha.row (hx.left hu)
    (by rw [coe_mul]; simpa [U,Matrix.mul_apply,Fin.sum_univ_two,hx₂] using hx₀)
    (by rw [coe_mul]; simpa [U,Matrix.mul_apply,Fin.sum_univ_two,hx₁] using hb)
  obtain ⟨q,rfl⟩ := hd
  exact ⟨q,by rw [hb,Int.cast_mul,Int.cast_natCast]⟩

theorem det_diagonal (h₁ : x.val 0 1 = 0) : x.val 0 0*x.val 1 1 = 1 := by
  have h := x.property
  rwa [Matrix.det_fin_two,h₁,zero_mul,sub_zero] at h

theorem pivot_dvd {q : ℤ} (h₀ : (D:ℚ)*x.val 0 0 = a)
    (h₁ : x.val 0 1 = 0) (h₃ : (D:ℚ)*x.val 1 1 = a*q) : a ∣ D := by
  have he : (D:ℚ)^2 = (a:ℚ)^2*q := by
    calc
      _ = ((D:ℚ)*x.val 0 0)*((D:ℚ)*x.val 1 1) := by
        rw [mul_mul_mul_comm,det_diagonal h₁,mul_one,pow_two]
      _ = _ := by rw [h₀,h₃,pow_two,mul_assoc]
  have hd : (a:ℤ)^2 ∣ (D:ℤ)^2 := ⟨q,by exact_mod_cast he⟩
  exact_mod_cast (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp hd

theorem pivot_one {q : ℤ} (ha : 0 < a) (hx : ExactDen D x)
    (h₀ : (D:ℚ)*x.val 0 0 = a) (h₁ : x.val 0 1 = 0)
    (h₂ : x.val 1 0 = 0) (h₃ : (D:ℚ)*x.val 1 1 = a*q) : a = 1 := by
  obtain ⟨m,hm⟩ := pivot_dvd h₀ h₁ h₃
  have hn : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hx.1 : 0 < a*m)
  have hne : (a:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have h : Clears m x := by
    rw [hm,Nat.cast_mul,mul_assoc] at h₀ h₃
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨1,?_⟩
      apply mul_left_cancel₀ hne
      simpa using h₀
    · exact ⟨0,by simp [h₁]⟩
    · exact ⟨0,by simp [h₂]⟩
    · exact ⟨q,mul_left_cancel₀ hne h₃⟩
  have he := Nat.dvd_antisymm ((hx.2 m).mp h) (show m ∣ D from ⟨a,hm.trans (mul_comm _ _)⟩)
  exact Nat.eq_of_mul_eq_mul_right hn (hm.symm.trans (he.trans (one_mul _).symm))

theorem normal_form (hg : ExactDen D g) :
    ∃ x : SL ℚ, Same g x ∧ x.val = !![(D:ℚ)⁻¹,0;0,(D:ℚ)] := by
  obtain ⟨a,ha⟩ := least hg
  obtain ⟨x,hx,h₀,h₁,h₂⟩ := ha.diagonal hg
  obtain ⟨q,h₃⟩ := ha.other hg hx h₀ h₁ h₂
  have hone := pivot_one ha.1.1 (hx.exactDen hg) h₀ h₁ h₂ h₃
  rw [hone,Nat.cast_one] at h₀
  have hd : (D:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.1.ne'
  have h₄ : x.val 0 0 = (D:ℚ)⁻¹ := by
    apply mul_left_cancel₀ hd
    rw [h₀,mul_inv_cancel₀ hd]
  have h₅ : x.val 1 1 = D := by
    apply mul_left_cancel₀ (show x.val 0 0 ≠ 0 by rw [h₄]; exact inv_ne_zero hd)
    rw [det_diagonal h₁,mul_comm,h₀]
  refine ⟨x,hx,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₄,h₅]

end Cartan

theorem cartan (hg : ExactDen D g) (hh : ExactDen D h) :
    ∃ u ∈ integral, ∃ v ∈ integral, g = u*h*v := by
  obtain ⟨x,hx,hx'⟩ := Cartan.normal_form hg
  obtain ⟨y,hy,hy'⟩ := Cartan.normal_form hh
  have he : x = y := Subtype.ext (hx'.trans hy'.symm)
  subst y
  exact hy.trans hx.symm

end

end LU.Arithmetic.Greenberg
end
