module

public import IVBase.Cartan

@[expose] public section

/-!
# Paper IV. Sections

The declaration selection and original modules are recorded in provenance/.
-/

-- From Next.GreenbergGenerators
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Matrix.SpecialLinearGroup

noncomputable section

variable {F : Type*} [Field F] {H : Subgroup (SL F)}

def transvection (x : F × F) (t : F) : SL F :=
  ⟨!![1-t*x.1*x.2,t*x.1^2;-t*x.2^2,1+t*x.1*x.2], by simp [Matrix.det_fin_two]; ring⟩

theorem conjugate (g : SL F) (t : F) :
    g * U t * g⁻¹ = transvection (g.val 0 0, g.val 1 0) t := by
  apply Subtype.ext
  rw [coe_mul,coe_mul,coe_inv,Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,U,transvection]
  · linear_combination Coefficient.det g
  · ring
  · ring
  · linear_combination Coefficient.det g

theorem upper_int (hu : U 1 ∈ H) (n : ℤ) : U (n:F) ∈ H := by
  have h := (Coefficient.shifts H).zsmul_mem (show (1:F) ∈ Coefficient.shifts H from hu) n
  rw [zsmul_eq_mul,mul_one] at h
  exact h

theorem three (hu : ∀ x, U x ∈ H) (hl : ∀ x, L x ∈ H)
    (g : SL F) (hc : g.val 1 0 ≠ 0) : g ∈ H := by
  have h : U ((g.val 0 0 - 1) / g.val 1 0) * L (g.val 1 0) *
      U ((g.val 1 1 - 1) / g.val 1 0) = g := by
    apply Subtype.ext
    rw [coe_mul,coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,L,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp
    all_goals first | ring1 | linear_combination Coefficient.det g
  rw [← h]
  exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)

theorem generated (hu : ∀ x, U x ∈ H) (hl : ∀ x, L x ∈ H) (g : SL F) : g ∈ H := by
  by_cases hc : g.val 1 0 = 0
  · have hd := Coefficient.det g
    have h0 : g.val 0 0 ≠ 0 := by intro he; simp [he,hc] at hd
    have hh : (L 1*g).val 1 0 ≠ 0 := by
      rw [coe_mul]
      simpa [L,Matrix.mul_apply,Fin.sum_univ_two,hc] using h0
    simpa only [inv_mul_cancel_left] using
      H.mul_mem (H.inv_mem (hl 1)) (three hu hl _ hh)
  exact three hu hl g hc

theorem generated_of_upper (hu : ∀ x, U x ∈ H)
    {g : SL F} (hg : g ∈ H) (hc : g.val 1 0 ≠ 0) (h : SL F) : h ∈ H := by
  apply generated hu _ h
  intro y
  let k := U (-g.val 0 0/g.val 1 0) * g
  have hk : k ∈ H := H.mul_mem (hu _) hg
  have ha : k.val 0 0 = 0 := by
    unfold k; rw [coe_mul]; simp [U,Matrix.mul_apply,Fin.sum_univ_two,hc]
  have hb : k.val 1 0 = g.val 1 0 := by unfold k; rw [coe_mul]; simp [U,Matrix.mul_apply,Fin.sum_univ_two]
  have hr := H.mul_mem (H.mul_mem hk (hu (-y/g.val 1 0^2))) (H.inv_mem hk)
  rw [conjugate,ha,hb] at hr
  have he : transvection (0,g.val 1 0) (-y/g.val 1 0^2) = L y := by
    apply Subtype.ext
    simp [transvection,L,hc]
  rwa [he] at hr

end

end LU.Arithmetic.Greenberg
end

-- From Next.GreenbergReal
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg Matrix.SpecialLinearGroup

noncomputable section

variable {H : Subgroup (SL ℝ)} {g : SL ℝ}

theorem arbitrarily_small (hu : U 1 ∈ H)
    (hg : g ∈ H) (h0 : 0 < |g.val 1 0|) (h1 : |g.val 1 0| < 1)
    {ε : ℝ} (he : 0 < ε) : ∃ h ∈ H, 0 < |h.val 1 0| ∧ |h.val 1 0| < ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he h1
  have h : ∃ h ∈ H, |h.val 1 0| = |g.val 1 0|^(2^n) := by
    clear hn
    induction n with
    | zero => exact ⟨g,hg,by simp⟩
    | succ n ih =>
      obtain ⟨k,hk,heq⟩ := ih
      refine ⟨_,H.mul_mem (H.mul_mem hk hu) (H.inv_mem hk),?_⟩
      rw [conjugate]
      change |-1 * k.val 1 0 ^ 2| = _
      rw [abs_mul,abs_neg,abs_one,one_mul,abs_pow,heq,← pow_mul,pow_succ]
  obtain ⟨h,hh,heq⟩ := h
  refine ⟨h,hh,?_⟩
  rw [heq]
  exact ⟨by positivity,(pow_le_pow_of_le_one h0.le h1.le Nat.lt_two_pow_self.le).trans_lt hn⟩

def first (g : SL ℝ) : ℝ × ℝ := (g.val 0 0,g.val 1 0)

theorem close_column (hu : U 1 ∈ H) (hg : g ∈ H)
    (h0 : 0 < |g.val 1 0|) (h1 : |g.val 1 0| < 1) (x : ℝ) :
    (x, (0:ℝ)) ∈ closure (first '' (H : Set (SL ℝ))) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨k,hk,hp,hl⟩ := arbitrarily_small hu hg h0 h1 he
  let a := k.val 0 0
  let c := k.val 1 0
  let y := (x-a)/c
  let m : ℤ := ⌊y⌋
  have hc : c ≠ 0 := abs_pos.mp hp
  have hm : |y - (m:ℝ)| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
    exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
  have hnear : |x - (a + m * c)| < ε := by
    have heq : x - (a+m*c) = (y-m)*c := by
      unfold y
      field_simp
      ring
    rw [heq,abs_mul]
    exact (mul_lt_of_lt_one_left hp hm).trans hl
  refine ⟨_,⟨_,H.mul_mem (upper_int hu m) hk,rfl⟩,?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  unfold first
  rw [coe_mul]
  simpa [Real.dist_eq,U,Matrix.mul_apply,Fin.sum_univ_two,a,c] using And.intro hnear hl

theorem continuous_transvection : Continuous (fun p : ℝ × ℝ => transvection p 1) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [transvection] <;> fun_prop

theorem dense_of_entry (hu : U 1 ∈ H) (hg : g ∈ H)
    (h0 : 0 < |g.val 1 0|) (h1 : |g.val 1 0| < 1) : Dense (H : Set (SL ℝ)) := by
  have hm : Set.MapsTo (fun p : ℝ × ℝ => transvection p 1)
      (first '' (H : Set (SL ℝ))) (H : Set (SL ℝ)) := by
    rintro _ ⟨k,hk,rfl⟩
    change transvection (k.val 0 0,k.val 1 0) 1 ∈ H
    rw [← conjugate]
    exact H.mul_mem (H.mul_mem hk hu) (H.inv_mem hk)
  have hpos (x : ℝ) (hx : 0 ≤ x) : U x ∈ H.topologicalClosure := by
    have heq : transvection (Real.sqrt x,0) 1 = U x := by
      apply Subtype.ext
      simp [transvection,U,Real.sq_sqrt hx]
    rw [← heq]
    exact hm.closure continuous_transvection (close_column hu hg h0 h1 _)
  have hall (x : ℝ) : U x ∈ H.topologicalClosure := by
    rcases le_total 0 x with h | h
    · exact hpos x h
    have hv : U (-x) = (U x)⁻¹ := Coefficient.shift_neg _
    have hh := hpos (-x) (neg_nonneg.mpr h)
    rwa [hv,Subgroup.inv_mem_iff] at hh
  intro w
  exact generated_of_upper hall (subset_closure (s := (H : Set (SL ℝ))) hg)
    (abs_pos.mp h0) w

end

end LU.Arithmetic.Greenberg
end

-- From Next.GreenbergDensity
section
namespace Certified.Greenberg

open Claim.Greenberg Claim.IV LU.Arithmetic.Greenberg Matrix.SpecialLinearGroup

variable {G : Subgroup (SL ℚ)}

theorem entry_real (g : SL ℚ) (i j : Fin 2) :
    (embedding g).val i j = ((g.val i j : ℚ) : ℝ) := rfl

theorem upper_real (x : ℚ) : embedding (U x) = U (x:ℝ) := by
  apply Subtype.ext
  ext i j
  rw [entry_real]
  fin_cases i <;> fin_cases j <;> simp [U]

theorem lower_real (x : ℚ) : embedding (L x) = L (x:ℝ) := by
  apply Subtype.ext
  ext i j
  rw [entry_real]
  fin_cases i <;> fin_cases j <;> simp [L]

theorem dense_small (h : DenseReal G) : SmallEntry G := by
  let O := {g : SL ℝ | g.val 1 0 ∈ Set.Ioo (0:ℝ) 1}
  have hc : Continuous (fun g : SL ℝ => g.val 1 0) := by
    exact (_root_.continuous_apply (0 : Fin 2)).comp
      (Matrix.SpecialLinearGroup.continuous_apply id continuous_id 1)
  have ho : IsOpen O := isOpen_Ioo.preimage hc
  have hn : O.Nonempty := by
    refine ⟨L ((1:ℝ)/2),?_⟩
    change (1:ℝ)/2 ∈ Set.Ioo 0 1
    norm_num
  obtain ⟨_,hg,⟨g,hh,rfl⟩⟩ := Dense.inter_open_nonempty h O ho hn
  change (embedding g).val 1 0 ∈ Set.Ioo (0:ℝ) 1 at hg
  rw [entry_real,Set.mem_Ioo] at hg
  have hp : 0 < g.val 1 0 := by exact_mod_cast hg.1
  refine ⟨g,hh,?_⟩
  rw [abs_of_pos hp]
  exact ⟨hp,by exact_mod_cast hg.2⟩

theorem dense_iff_entry (hu : U 1 ∈ G) : DenseReal G ↔ SmallEntry G := by
  refine ⟨dense_small,?_⟩
  rintro ⟨g,hg,hp,hl⟩
  have hu' : U (1:ℝ) ∈ realGroup G := by
    exact ⟨U 1,hu,by rw [upper_real,Rat.cast_one]⟩
  have hg' : embedding g ∈ realGroup G := ⟨g,hg,rfl⟩
  apply dense_of_entry hu' hg' <;> rw [entry_real]
  · exact_mod_cast hp
  · exact_mod_cast hl

theorem dense_pair {q : ℚ} (hq : Interior q) : DenseReal (Γ q) :=
  (dense_iff_entry (G := Γ q) (LU.Arithmetic.Propagation.upper_one q)).mpr (small_entry hq)

end Certified.Greenberg
end

-- From Next.GreenbergPackingRigid
section
namespace LU.Arithmetic.Greenberg.Packing

open Claim.IV Claim.Greenberg Claim.Packing Matrix.SpecialLinearGroup

open LU.Parabolic

variable {G : Subgroup (SL ℚ)} {q : ℚ} {g h x y : SL ℚ}

theorem rigid (ht : 1 < q.den)
    (hn : ¬ (Γ q).IsFiniteRelIndex (SL₂ (rationalsAt q.den))) : Rigid (Γ q) := by
  have hq : q ≠ 0 := by rintro rfl; simp at ht
  have hf := mt (Certified.Greenberg.arithmetic_iff hq ht).mpr hn
  refine ⟨Subgroup.subset_closure (by simp),?_⟩
  intro g hg hc
  have hd : g.val 1 1 = 1 := by
    have hu : (g.val 1 1)^2 = 1 := by
      by_contra he
      exact hf (fractional_of_triangular hg hc (Or.inl he))
    rcases sq_eq_one_iff.mp hu with he|he
    · exact he
    have h := Local.fractional_of_minus_one (Rat.num_ne_zero.mpr hq) ht q.reduced (g := g)
    rw [Rat.num_div_den] at h
    exact False.elim (hf (h hg he))
  have hb : ∃ z : ℤ, g.val 0 1 = z := by
    by_contra! he
    exact hf (fractional_of_triangular hg hc (Or.inr ⟨hd,he⟩))
  obtain ⟨z,hz⟩ := hb
  have ha := Coefficient.det g
  rw [hc,hd,mul_one,mul_zero,sub_zero] at ha
  refine ⟨z,Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U,ha,hz,hc,hd]

end LU.Arithmetic.Greenberg.Packing
end

-- From Next.GreenbergCommensurator
section
namespace LU.Arithmetic.Greenberg

open Claim.IV Claim.Greenberg Subgroup.Commensurable

open scoped Pointwise

section Groups

variable {A B : Type*} [Group A] [Group B] {G K : Subgroup A}

theorem intersect_comm {u : A} (hu : u ∈ G) (hk : u ∈ commensurator K) :
    u ∈ commensurator (G ⊓ K) := by
  have h : MulAut.conj u • G = G := by
    change G.map (MulAut.conj u).toMonoidHom = G
    apply le_antisymm
    · rintro _ ⟨g,hg,rfl⟩
      exact G.mul_mem (G.mul_mem hu hg) (G.inv_mem hu)
    · intro g hg
      refine ⟨u⁻¹*g*u,G.mul_mem (G.mul_mem (G.inv_mem hu) hg) hu,?_⟩
      change u * (u⁻¹*g*u) * u⁻¹ = g
      group
  rw [commensurator_mem_iff,Subgroup.smul_inf,h]
  have hc := (((commensurator_mem_iff K u).mp hk).comap G.subtype).map G.subtype
  rwa [Subgroup.map_comap_eq,Subgroup.map_comap_eq,Subgroup.range_subtype] at hc

theorem map_comm (f : A →* B) {u : A} (hu : u ∈ commensurator G) :
    f u ∈ commensurator (G.map f) := by
  have h : (MulAut.conj (f u)).toMonoidHom.comp f = f.comp (MulAut.conj u).toMonoidHom := by
    ext g
    change f u * f g * (f u)⁻¹ = f (u*g*u⁻¹)
    rw [map_mul,map_mul,map_inv]
  change ((G.map f).map (MulAut.conj (f u)).toMonoidHom).Commensurable (G.map f)
  rw [Subgroup.map_map,h,← Subgroup.map_map]
  exact Subgroup.Commensurable.map f ((commensurator_mem_iff G u).mp hu)

end Groups

theorem commensurates (G : Subgroup (SL ℚ)) (R : Subring ℚ) :
    realGroup G ≤ commensurator (realGroup (G ⊓ SL₂ R)) := by
  rintro _ ⟨u,hu,rfl⟩
  exact map_comm embedding (intersect_comm hu (comm_conj R u))

end LU.Arithmetic.Greenberg

namespace Certified.Greenberg

open Claim.IV Claim.Greenberg Subgroup.Commensurable LU.Arithmetic.Greenberg

theorem comm_cut (q : ℚ) :
    realGroup (Γ q) ≤ commensurator (realGroup (cut q)) :=
  commensurates (Γ q) (rationalsAt 1)

theorem dense_comm {q : ℚ} (hq : Interior q) :
    Dense (commensurator (realGroup (cut q)) : Set (SL ℝ)) :=
  Dense.mono (comm_cut q) (dense_pair hq)

end Certified.Greenberg
end

-- From Next.GreenbergZariski
section
namespace LU.Arithmetic.Greenberg.PolynomialDensity

open Claim.IV Matrix.SpecialLinearGroup Polynomial

noncomputable section

variable {F : Type*} [Field F] {H : Subgroup (SL F)}

abbrev Equation (F : Type*) [Field F] := MvPolynomial (Fin 2 × Fin 2) F

def value (p : Equation F) (g : SL F) : F :=
  MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p

def entry (g h : SL F) (ij : Fin 2 × Fin 2) : F[X] :=
  Polynomial.C ((g*h).val ij.1 ij.2) + X*Polynomial.C (g.val ij.1 0*h.val 1 ij.2)

theorem eval_entry (g h : SL F) (t : F) (ij : Fin 2 × Fin 2) :
    Polynomial.eval t (entry g h ij) = (g*U t*h).val ij.1 ij.2 := by
  unfold entry
  rw [coe_mul,coe_mul,coe_mul]
  simp [U,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem eval_line (p : Equation F) (g h : SL F) (t : F) :
    Polynomial.eval t (MvPolynomial.eval₂ Polynomial.C (entry g h) p) = value p (g*U t*h) := by
  have he : (evalRingHom t).comp Polynomial.C = RingHom.id F := by ext; simp
  change evalRingHom t (MvPolynomial.eval₂ Polynomial.C (entry g h) p) = _
  rw [MvPolynomial.hom_eval₂,he]
  simp only [coe_evalRingHom,eval_entry]
  rfl

def vanishes (H : Subgroup (SL F)) (p : Equation F) (g : SL F) : Prop :=
  ∀ h ∈ H, value p (g*h) = 0

def stabilizer (H : Subgroup (SL F)) (p : Equation F) : Subgroup (SL F) where
  carrier := {u | ∀ g, vanishes H p g ↔ vanishes H p (g*u)}
  one_mem' := by intro g; rw [mul_one]
  mul_mem' := by
    intro u v hu hv g
    rw [← mul_assoc]
    exact (hu g).trans (hv (g*u))
  inv_mem' := by
    intro u hu g
    simpa only [inv_mul_cancel_right] using (hu (g*u⁻¹)).symm

theorem acts (H : Subgroup (SL F)) (p : Equation F) : H ≤ stabilizer H p := by
  intro u hu g
  constructor
  · intro h v hv
    rw [mul_assoc]
    exact h _ (H.mul_mem hu hv)
  intro h v hv
  simpa only [mul_assoc,mul_inv_cancel_left] using h _ (H.mul_mem (H.inv_mem hu) hv)

variable [CharZero F]

theorem interpolate (hu : U 1 ∈ H) {p : Equation F} {g : SL F}
    (hg : vanishes H p g) (t : F) : vanishes H p (g*U t) := by
  intro h hh
  let q := MvPolynomial.eval₂ Polynomial.C (entry g h) p
  have hz : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Int.cast_injective (α := F))).mono
    rintro _ ⟨n,rfl⟩
    change Polynomial.eval (n:F) (MvPolynomial.eval₂ Polynomial.C (entry g h) p) = 0
    rw [eval_line,mul_assoc]
    exact hg _ (H.mul_mem (upper_int hu n) hh)
  rw [← eval_line]
  change Polynomial.eval t q = 0
  rw [hz,Polynomial.eval_zero]

theorem stabilizes (hu : U 1 ∈ H) (p : Equation F) (t : F) :
    U t ∈ stabilizer H p := by
  intro g
  refine ⟨fun h => interpolate hu h t,?_⟩
  intro h
  have he : U (-t) = (U t)⁻¹ := Coefficient.shift_neg _
  simpa only [he,mul_inv_cancel_right] using interpolate hu h (-t)

theorem of_entry (hu : U 1 ∈ H) {u : SL F} (hu' : u ∈ H) (hc : u.val 1 0 ≠ 0)
    (p : Equation F) (hp : ∀ h ∈ H, value p h = 0) (g : SL F) : value p g = 0 := by
  have hg := generated_of_upper (stabilizes hu p) (acts H p hu') hc g
  have h : vanishes H p 1 := fun h hh => by rw [one_mul]; exact hp h hh
  have h' := (hg 1).mp h
  simpa only [one_mul,mul_one] using h' 1 H.one_mem

end

end LU.Arithmetic.Greenberg.PolynomialDensity

namespace Certified.Greenberg

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg.PolynomialDensity

theorem zariski_of_entry {H : Subgroup (SL ℝ)} (hu : U 1 ∈ H)
    {u : SL ℝ} (hu' : u ∈ H) (hc : u.val 1 0 ≠ 0) : Zariski H :=
  fun p hp g => of_entry hu hu' hc p hp g

theorem zariski {H : Subgroup (SL ℝ)} (hu : U 1 ∈ H) {x : ℝ} (hx : x ≠ 0)
    (hl : L x ∈ H) : Zariski H := zariski_of_entry hu hl hx

end Certified.Greenberg
end

-- From Next.GreenbergDiscrete
section
namespace Certified.Greenberg

open Claim.IV Claim.Greenberg LU.Arithmetic LU.Parabolic

variable {q : ℚ}

theorem embedding_injective : Function.Injective embedding := by
  intro g h he
  apply Subtype.ext
  ext i j
  exact Rat.cast_injective (α := ℝ) (show (g.val i j : ℝ) = (h.val i j : ℝ) from
    congrArg (fun k : SL ℝ => k.val i j) he)

theorem discrete_cut (q : ℚ) : DiscreteTopology (realGroup (cut q)) := by
  let f := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)
  have h : realGroup (cut q) ≤ f.range := by
    rintro _ ⟨g,hg,rfl⟩
    have hi : g ∈ integral := hg.2
    rw [integral_eq] at hi
    choose a ha using Width.integral_iff.mp hi
    have hd := Coefficient.det g
    rw [ha,ha,ha,ha] at hd
    have hd' : (Matrix.of a).det = 1 := by
      rw [Matrix.det_fin_two]
      change a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1
      exact_mod_cast hd
    refine ⟨⟨Matrix.of a,hd'⟩,?_⟩
    apply Subtype.ext
    ext i j
    change (a i j : ℝ) = (g.val i j : ℝ)
    rw [ha,Rat.cast_intCast]
  have d : IsDiscrete (f.range : Set (SL ℝ)) := isDiscrete_iff_discreteTopology.mpr
    (inferInstanceAs (DiscreteTopology f.range))
  exact isDiscrete_iff_discreteTopology.mp (d.mono h)

theorem generators_cut (q : ℚ) : U 1 ∈ cut q ∧ L (q.num : ℚ) ∈ cut q := by
  rw [cut,integral_eq]
  refine ⟨⟨Propagation.upper_one q,Width.upper_one_integral⟩,⟨?_,?_⟩⟩
  · have h := lower_mem q (q.den:ℤ)
    rw [Int.cast_natCast,mul_comm,Rat.mul_den_eq_num] at h
    exact h
  · apply Width.integral_iff.mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1,by simp [L]⟩
    · exact ⟨0,by simp [L]⟩
    · exact ⟨q.num,rfl⟩
    · exact ⟨1,by simp [L]⟩

theorem zariski_cut (hq : q ≠ 0) : Zariski (realGroup (cut q)) := by
  obtain ⟨hu,hl⟩ := generators_cut q
  apply zariski (x := (q.num : ℝ))
  · exact ⟨U 1,hu,by rw [upper_real,Rat.cast_one]⟩
  · exact_mod_cast Rat.num_ne_zero.mpr hq
  · exact ⟨_,hl,by rw [lower_real,Rat.cast_intCast]⟩

end Certified.Greenberg
end

-- From Next.GreenbergSection
section
namespace Certified.Greenberg

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg

variable {q : ℚ}

theorem hypotheses (hq : Interior q) : SectionHypotheses q :=
  ⟨discrete_cut q,zariski_cut (abs_pos.mp hq.1),dense_comm hq⟩

theorem section_iff (q : ℚ) :
    (realGroup (cut q)).Commensurable (realGroup integral) ↔
      (cut q).IsFiniteRelIndex integral := by
  rw [realGroup,realGroup,Subgroup.Commensurable.map_injective_iff embedding_injective]
  exact ⟨And.left,fun h => ⟨h,rel_of_le (show cut q ≤ integral from inf_le_right)⟩⟩

theorem interval_sections : Interval ↔ SectionCase := by
  rw [interval_cuts]
  exact ⟨fun h q hq _ => (section_iff q).mpr (h q hq),
    fun h q hq => (section_iff q).mp (h q hq (hypotheses hq))⟩

end Certified.Greenberg
end
