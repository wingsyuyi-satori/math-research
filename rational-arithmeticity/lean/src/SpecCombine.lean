module

public import SpecTrace
public import SpecDifference
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.ZMod.UnitsCyclic

@[expose] public section

-- Source module SpecEvolution
section

/-! The self-adjoint word operator and its exact matrix entries
over a congruence quotient. -/

noncomputable section
namespace Route.Spec

open Finset Arch Core Claim.Greenberg Place
open scoped ComplexConjugate

variable {H n k : ℕ} {S : Finset integral}

def iterateWord (S : Finset integral) (k : ℕ) (f : SLMod H → ℂ) (x : SLMod H) : ℂ :=
  ∑ w : Words S k, f ((reduce H (endpoint S k w))⁻¹*x)

theorem iterateWord_zero (S : Finset integral) (f : SLMod H → ℂ) :
    iterateWord S 0 f = f := by
  funext x
  simp [iterateWord,endpoint,Words]

theorem iterateWord_step (S : Finset integral) (k : ℕ) (f : SLMod H → ℂ) :
    iterateWord S (k+1) f = iterateWord S k (evolution S f) := by
  funext x
  let e := Fin.consEquiv (n:=k) (fun _ => ↥S)
  unfold iterateWord evolution
  rw [←Equiv.sum_comp e,Fintype.sum_prod_type,sum_comm]
  change (∑ w : Words S k, ∑ a : S,
    f ((reduce H (endpoint S (k+1) (Fin.cons a w)))⁻¹*x)) = _
  apply sum_congr rfl
  intro w _
  rw [←sum_attach S]
  simp only [endpoint_cons,map_mul,mul_inv_rev,mul_assoc]
  rfl

theorem iterateWord_succ (S : Finset integral) (k : ℕ) (f : SLMod H → ℂ) :
    iterateWord S (k+1) f = evolution S (iterateWord S k f) := by
  induction k generalizing f with
  | zero => rw [iterateWord_step,iterateWord_zero,iterateWord_zero]
  | succ k ih => rw [iterateWord_step,ih,iterateWord_step]

def wordKernel (H : ℕ) (S : Finset integral) (k : ℕ) (x y : SLMod H) : ℂ :=
  massMod H S k (x*y⁻¹)

theorem wordKernel_right (H : ℕ) (S : Finset integral) (k : ℕ) :
    RightKernel (wordKernel H S k) := by
  intro x y g
  simp only [wordKernel,mul_inv_rev,←mul_assoc,mul_inv_cancel_right]

variable [Fintype (SLMod H)]

theorem wordKernel_action (S : Finset integral) (k : ℕ) (f : SLMod H → ℂ) :
    iterateWord S k f = action (wordKernel H S k) f := by
  classical
  funext x
  unfold action wordKernel massMod iterateWord
  simp only [Complex.ofReal_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  let g := reduce H (endpoint S k w)
  have he (y : SLMod H) : (g = x*y⁻¹) ↔ y = g⁻¹*x := by
    rw [eq_mul_inv_iff_mul_eq,eq_inv_mul_iff_mul_eq]
  simp only [←show g = reduce H (endpoint S k w) from rfl,he,apply_ite,Complex.ofReal_one,
    Complex.ofReal_zero,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem wordKernel_mass (S : Finset integral) (k : ℕ) :
    matrixMass (wordKernel H S k) =
    (Fintype.card (SLMod H):ℝ) * ∑ g : SLMod H, massMod H S k g ^ 2 := by
  unfold matrixMass mass2
  rw [←nsmul_eq_mul,←card_univ,←sum_const]
  apply sum_congr rfl
  intro x _
  refine Fintype.sum_equiv ((Equiv.inv (SLMod H)).trans (Equiv.mulLeft x)) _ _ ?_
  intro y
  change ‖(massMod H S k (x*y⁻¹):ℂ)‖^2 = massMod H S k (x*y⁻¹)^2
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem wordKernel_bound (hs : ∀ x ∈ S, Shell n x.val) (hH : H ≠ 0)
    (hbig : H^18 ≤ 2^(n*k)) :
    matrixMass (wordKernel H S k) ≤
      16*latticeConstant * (16*latticeConstant*shellLoss n)^k * ((2:ℝ)^(2*n))^(2*k) := by
  rw [wordKernel_mass,mul_comm]
  refine le_trans ?_ (massMod_square hs hH hbig)
  exact mul_le_mul_of_nonneg_left (quotient_volume hH) (sum_nonneg fun _ _ => sq_nonneg _)

theorem evolution_dot (hi : ∀ x ∈ S, x⁻¹ ∈ S) (f g : SLMod H → ℂ) :
    (∑ x, conj (evolution S f x) * g x) = ∑ x, conj (f x) * evolution S g x := by
  simp only [evolution,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_bij' (fun a _ => a⁻¹) (fun a _ => a⁻¹) hi hi
    (fun a _ => inv_inv a) (fun a _ => inv_inv a) ?_
  intro a _
  refine Fintype.sum_equiv (Equiv.mulLeft ((reduce H a)⁻¹)) _ _ ?_
  intro x
  simp only [map_inv,inv_inv]
  change conj (f ((reduce H a)⁻¹ * x)) * g x = conj (f ((reduce H a)⁻¹ * x)) *
    g (reduce H a * ((reduce H a)⁻¹ * x))
  rw [mul_inv_cancel_left]

theorem evolution_convex (hi : ∀ x ∈ S, x⁻¹ ∈ S) (f : SLMod H → ℂ) :
    mass2 (evolution S f)^2 ≤ mass2 (evolution S (evolution S f)) * mass2 f := by
  have he : (mass2 (evolution S f):ℂ) =
      ∑ x, conj (f x) * evolution S (evolution S f) x := by
    rw [←evolution_dot hi,mass2,Complex.ofReal_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_comm,Complex.mul_conj',Complex.ofReal_pow]
  have hn := sum_norm_sq (fun x => conj (f x)) (evolution S (evolution S f))
  rw [←he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hn
  rw [mul_comm]
  simpa only [mass2,RCLike.norm_conj] using hn

theorem evolution_moment (hi : ∀ x ∈ S, x⁻¹ ∈ S) (k : ℕ) (f : SLMod H → ℂ) :
    mass2 f * mass2 (evolution S f)^k ≤ mass2 (iterateWord S k f) * mass2 f^k := by
  let u := fun i => mass2 (iterateWord S i f)
  have hc (i : ℕ) : u (i+1)^2 ≤ u (i+2)*u i := by
    unfold u
    rw [iterateWord_succ S (i+1),iterateWord_succ S i]
    exact evolution_convex hi _
  have hu := convex_moment u (fun _ => mass2_nonneg _) hc k
  have hh : iterateWord S 1 f = evolution S f := by
    rw [show (1:ℕ)=0+1 from rfl,iterateWord_succ,iterateWord_zero]
  simpa only [u,hh,iterateWord_zero] using hu

end Route.Spec
end
end

-- Source module SpecRate
section

/-! Integer choice of convolution length and extraction of a power saving.
The loss per step is linear in the dyadic shell exponent, and can
be absorbed by 2^(n/100) for all sufficiently large n. -/

noncomputable section
namespace Route.Spec

variable {n H k : ℕ}

theorem choose_length (hn : 0 < n) (hh : 2^n < H^15) :
    ∃ k : ℕ, 0 < k ∧ H^18 ≤ 2^(n*k) ∧ 2^(n*k) ≤ H^33 := by
  have he : ∃ k : ℕ, H^18 ≤ 2^(n*k) := by
    refine ⟨H^18,Nat.lt_two_pow_self.le.trans ?_⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hn)
  let k := Nat.find he
  have hk : H^18 ≤ 2^(n*k) := Nat.find_spec he
  have hu : 1 < H := by
    by_contra! h
    have hh' : H^15 ≤ 1 := le_trans (Nat.pow_le_pow_left h 15) (by simp)
    exact (Nat.one_le_iff_ne_zero.mpr (by positivity : (2:ℕ)^n ≠ 0)).not_gt (hh.trans_le hh')
  have hk₀ : 0 < k := by
    by_contra! h
    have ht : 1 < H^18 := one_lt_pow₀ hu (by decide)
    rw [Nat.eq_zero_of_le_zero h,mul_zero,pow_zero] at hk
    exact ht.not_ge hk
  refine ⟨k,hk₀,hk,?_⟩
  have hl : 2^(n*(k-1)) < H^18 := lt_of_not_ge (Nat.find_min he (show k-1 < k by omega))
  calc
    _ = 2^(n*(k-1)) * 2^n := by
      rw [←pow_add,←Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk₀]
    _ ≤ H^18*H^15 := Nat.mul_le_mul hl.le hh.le
    _ = H^33 := (pow_add H 18 15).symm

theorem square_growth {m : ℕ} (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2:ℕ) m]
    nlinarith only [ih,hm,mul_le_mul_of_nonneg_right hm (Nat.zero_le m)]

theorem linear_growth (C : ℝ) (hc : 0 ≤ C) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, C*(n+1:ℝ) ≤ 2^(n/100) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (200*C)
  refine ⟨(A+4)*100,by omega,?_⟩
  intro n hn
  let m := n/100
  have hm : A+4 ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr hn
  have hu : 4 ≤ m := by omega
  have hv : (n:ℝ)+1 ≤ 200*(m:ℝ) := by
    have h : n+1 ≤ 200*m := by unfold m at *;omega
    exact_mod_cast h
  have ht : 200*C ≤ (m:ℝ) :=
    hA.le.trans (Nat.cast_le.mpr (by omega : A ≤ m))
  calc
    _ ≤ C*(200*m) := mul_le_mul_of_nonneg_left hv hc
    _ = 200*C*m := by ring
    _ ≤ (m:ℝ)*(m:ℝ) := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)
    _ = (m:ℝ)^2 := (sq _).symm
    _ ≤ (2:ℝ)^m := by exact_mod_cast square_growth hu

def RateCondition (n : ℕ) : Prop :=
  320*(16*latticeConstant) ≤ (2:ℝ)^(n/100) ∧
  16*latticeConstant*shellLoss n ≤ (2:ℝ)^(n/100)

theorem eventual_rate : ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, RateCondition n := by
  have hl := latticeConstant_nonneg
  have hs := shellConstant_nonneg
  let C := 320*(16*latticeConstant)+16*latticeConstant*7*shellConstant
  obtain ⟨N,hN,h⟩ := linear_growth C (by unfold C;positivity)
  refine ⟨N,hN,?_⟩
  intro n hn
  refine ⟨le_trans ?_ (h n hn),le_trans ?_ (h n hn)⟩
  · exact (le_add_of_nonneg_right (by positivity) : 320*(16*latticeConstant) ≤ C).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  · unfold C shellLoss
    have ht : 0 ≤ latticeConstant*shellConstant*n := by positivity
    have ht' : 0 ≤ latticeConstant*n := by positivity
    linarith only [ht,ht',hl]

theorem rate_power (hk : 0 < k) (hh : 2^(n*k) ≤ H^33) (hn : RateCondition n) :
    320*(16*latticeConstant)*(16*latticeConstant*shellLoss n)^k *
      ((2:ℝ)^(n/100))^k ≤ H := by
  have hl := latticeConstant_nonneg
  have hs := shellLoss_nonneg n
  have hu : (n/100+(n/100)*k+(n/100)*k)*33 ≤ n*k := by
    have ht : n/100 ≤ (n/100)*k := Nat.le_mul_of_pos_right _ hk
    have hv := Nat.mul_le_mul_right k (Nat.div_mul_le_self n 100)
    rw [mul_right_comm] at hv
    omega
  have ht : (2:ℕ)^(n/100+(n/100)*k+(n/100)*k) ≤ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : 33 ≠ 0)).mp
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hu).trans hh
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hn.1
    (pow_le_pow_left₀ (by positivity) hn.2 k) (by positivity) (by positivity))
    (by positivity : 0 ≤ ((2:ℝ)^(n/100))^k)).trans ?_
  rw [←pow_mul,←pow_add,←pow_add]
  exact_mod_cast ht

theorem extract_power {A E : ℝ} (he : 0 < E)
    (hk : 0 < k) (hh : 2^(n*k) ≤ H^33) (hn : RateCondition n)
    (ht : (H:ℝ) * A^k ≤
      320*(16*latticeConstant*(16*latticeConstant*shellLoss n)^k*((2:ℝ)^(2*n))^(2*k))*E^k) :
    A ≤ ((2:ℝ)^(2*n))^2 * E / 2^(n/100) := by
  have hu : (0:ℝ) < H := by
    have h : 0 < H := by
      by_contra! h
      have hz := Nat.eq_zero_of_le_zero h
      rw [hz,zero_pow (by decide : (33:ℕ) ≠ 0)] at hh
      exact (show 0 < (2:ℕ)^(n*k) by positivity).not_ge hh
    exact_mod_cast h
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (n:=k) hk.ne' (by positivity)
  apply le_of_mul_le_mul_left _ hu
  calc
    _ = (H:ℝ)*A^k*((2:ℝ)^(n/100))^k := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ((2:ℝ)^(n/100))^k)
    _ = (320*(16*latticeConstant)*(16*latticeConstant*shellLoss n)^k *
          ((2:ℝ)^(n/100))^k) * (((2:ℝ)^(2*n))^2 * E)^k := by
      rw [pow_mul ((2:ℝ)^(2*n)) 2 k,mul_pow (((2:ℝ)^(2*n))^2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rate_power hk hh hn) (by positivity)

end Route.Spec
end
end

-- Source module PlaceKernel
section

/-!
# The final congruence step as three conjugated upper shears
-/

noncomputable section

namespace Route.Place

open LU.Arithmetic Matrix.SpecialLinearGroup

variable {H p : ℕ}

def Umod (H : ℕ) (t : ZMod H) : SLMod H := FiniteReduction.up t

theorem Umod_zero (H : ℕ) : Umod H 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Umod,FiniteReduction.up]

theorem Umod_add (H : ℕ) (s t : ZMod H) : Umod H (s+t) = Umod H s * Umod H t := by
  ext i j
  rw [coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Umod,FiniteReduction.up,add_comm]

def swap (H : ℕ) : SLMod H :=
  ⟨!![(0:ZMod H),-1;1,0],by simp [Matrix.det_fin_two]⟩

theorem residue_lift {m : ℕ} {x y : ZMod H} (hd : m ∣ H)
    (he : ZMod.castHom hd (ZMod m) x = ZMod.castHom hd (ZMod m) y) :
    ∃ a : ZMod H, x = y + m*a := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective y
  rw [eq_comm,map_intCast,map_intCast,ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  obtain ⟨a,ha⟩ := he
  refine ⟨a,?_⟩
  rw [←Int.cast_natCast,←Int.cast_mul,←Int.cast_add]
  exact congrArg (fun t : ℤ => (t:ZMod H)) (by omega)

theorem square_zero (_hp : p.Prime) (h2 : p^2 ∣ H) :
    ((H/p:ℕ) : ZMod H)^2 = 0 := by
  have hd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h2
  have hh : p ∣ H/p := (Nat.dvd_div_iff_mul_dvd hd).mpr (by rwa [←pow_two])
  rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
  calc
    H = H/p*p := (Nat.div_mul_cancel hd).symm
    _ ∣ H/p*(H/p) := Nat.mul_dvd_mul_left _ hh

theorem kernel_shape {m : ℕ} (hd : m ∣ H) (hz : (m:ZMod H)^2 = 0)
    (g : SLMod H) (hg : reduceMod hd g = 1) :
    ∃ a b c : ZMod H, g.val = !![1+(m:ZMod H)*a,(m:ZMod H)*b;
      (m:ZMod H)*c,1-(m:ZMod H)*a] := by
  have he (i j : Fin 2) : ∃ x : ZMod H, g.val i j = (1 : SLMod H).val i j + m*x := by
    apply residue_lift hd
    have hi : (reduceMod hd g).val i j = (reduceMod hd 1).val i j := by rw [hg,map_one]
    exact hi
  obtain ⟨a,ha⟩ := he 0 0
  obtain ⟨b,hb⟩ := he 0 1
  obtain ⟨c,hc⟩ := he 1 0
  obtain ⟨d,hd'⟩ := he 1 1
  simp at ha hb hc hd'
  have hh := FiniteReduction.det_one g
  rw [ha,hb,hc,hd'] at hh
  have hl : g.val 1 1 = 1 - (m:ZMod H)*a := by
    rw [hd']
    linear_combination hh - (a*d-b*c)*hz
  refine ⟨a,b,c,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hl]

theorem kernel_upper (_hH : H ≠ 0) (hp : p.Prime) (h2 : p^2 ∣ H)
    (g : SLMod H) (hg : reduceMod (Nat.div_dvd_of_dvd ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h2)) g = 1) :
    ∃ (a b c : ZMod H) (x y z : SLMod H),
      g = (x * Umod H (↑(H/p)*a) * x⁻¹) * (y * Umod H (↑(H/p)*b) * y⁻¹) *
        (z * Umod H (↑(H/p)*c) * z⁻¹) := by
  have hz := square_zero hp h2
  obtain ⟨a,b,c,he⟩ := kernel_shape _ hz g hg
  refine ⟨b+a,a-c,-a,1,swap H,FiniteReduction.low 1,?_⟩
  have hz' : ((H/p:ℕ):ZMod H)^3 = 0 := by rw [pow_succ,hz,zero_mul]
  rw [inv_one,one_mul,mul_one]
  ext i j
  simp only [he,coe_mul,coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [swap,Umod,FiniteReduction.up,FiniteReduction.low] <;> ring_nf <;>
    simp [hz,hz']

end Route.Place
end
end

-- Source module PlaceOrbit
section

/-!
# A large orbit under conjugation by diagonal elements

For an odd prime take a primitive root modulo p^e. At the prime 2,
the unit 5 has order 2^(e-2) when e is at least two. Distinct even
powers below this order remain distinct after multiplication by a
character parameter which is nonzero modulo p.
-/

noncomputable section

namespace Route.Place

open Matrix.SpecialLinearGroup Finset

variable {H p e : ℕ}

def unitDiagonal (u : (ZMod H)ˣ) : SLMod H :=
  ⟨!![(u:ZMod H),0;0,(↑(u⁻¹):ZMod H)],by simp [Matrix.det_fin_two]⟩

theorem diagonal_upper (u : (ZMod H)ˣ) (t : ZMod H) :
    unitDiagonal u * Umod H t * (unitDiagonal u)⁻¹ = Umod H ((u:ZMod H)^2*t) := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [unitDiagonal,Umod,LU.Arithmetic.FiniteReduction.up]
  ring

theorem unit_order (hp : p.Prime) (e : ℕ) :
    ∃ v : (ZMod (p^e))ˣ, p^e ≤ 4*orderOf v := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_cases h : p = 2
  · subst p
    cases e with
    | zero => exact ⟨1,by simp⟩
    | succ e =>
      cases e with
      | zero => exact ⟨1,by simp⟩
      | succ k =>
        have hc : Nat.Coprime 5 (2^(k+2)) := (show Nat.Coprime 5 2 by decide).pow_right _
        refine ⟨ZMod.unitOfCoprime 5 hc,?_⟩
        rw [←orderOf_injective _ Units.coeHom_injective (ZMod.unitOfCoprime 5 hc),
          Units.coeHom_apply,ZMod.coe_unitOfCoprime,Nat.cast_ofNat,ZMod.orderOf_five]
        change 2^(k+2) ≤ 4*2^k
        rw [pow_add 2 k 2,mul_comm]
        exact Nat.le_refl _
  obtain ⟨v,hv⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (ZMod.isCyclic_units_of_prime_pow p hp h e)
  refine ⟨v,?_⟩
  rw [hv,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  cases e with
  | zero => simp
  | succ e =>
    rw [Nat.totient_prime_pow_succ hp,pow_succ,mul_left_comm 4]
    exact Nat.mul_le_mul_left _ (by have := hp.two_le;omega)

theorem unit_parameter (hH : H ≠ 0) (hp : p.Prime) (hd : p ∣ H) (he : p^e ∣ H)
    {a : ZMod H} (ha : a * ((H/p:ℕ):ZMod H) ≠ 0) :
    IsUnit (ZMod.castHom he (ZMod (p^e)) a) := by
  let : NeZero H := ⟨hH⟩
  have hn : ¬ p ∣ a.val := by
    intro h
    apply ha
    rw [←ZMod.natCast_zmod_val a,←Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    calc
      H = p*(H/p) := (Nat.mul_div_cancel' hd).symm
      _ ∣ a.val*(H/p) := mul_dvd_mul h (dvd_refl _)
  rw [←ZMod.natCast_zmod_val a,map_natCast,ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr hn).symm.pow_right _

theorem orbit_upper (hH : H ≠ 0) (hp : p.Prime) (h2 : p^2 ∣ H) (he : p^e ∣ H)
    (a : ZMod H) (ha : a * ((H/p:ℕ):ZMod H) ≠ 0) :
    ∃ S : Finset (ZMod H), p^e ≤ 8*S.card ∧
      ∀ b ∈ S, ∃ (u : (ZMod H)ˣ) (g : SLMod H),
        b = a*u.val ∧ ∀ t : ZMod H, g*Umod H t*g⁻¹ = Umod H (u.val*t) := by
  let : NeZero H := ⟨hH⟩
  have hs := unit_parameter hH hp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h2) he ha
  obtain ⟨v,hv⟩ := unit_order hp e
  obtain ⟨w,hw⟩ := ZMod.unitsMap_surjective he v
  let T := range ((orderOf v + 1)/2)
  let f := fun i : ℕ => a * ((w : ZMod H)^(2*i))
  have hi : Set.InjOn f T := by
    intro i hi j hj hh
    have hᵢ : 2*i < orderOf v := by have := mem_range.mp hi;omega
    have hⱼ : 2*j < orderOf v := by have := mem_range.mp hj;omega
    have he' := congrArg (ZMod.castHom he (ZMod (p^e))) hh
    unfold f at he'
    rw [map_mul,map_mul,map_pow,map_pow] at he'
    have hpow := hs.mul_left_cancel he'
    have hw' : ZMod.castHom he (ZMod (p^e)) (w:ZMod H) = v.val := congrArg Units.val hw
    rw [hw'] at hpow
    have hv' : v^(2*i) = v^(2*j) := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val] using hpow
    have hh' : 2*i = 2*j := pow_injOn_Iio_orderOf (x:=v) hᵢ hⱼ hv'
    omega
  refine ⟨T.image f,?_,?_⟩
  · rw [card_image_of_injOn hi]
    unfold T
    rw [card_range]
    omega
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  refine ⟨(w^i)^2,unitDiagonal (w^i),?_,?_⟩
  · simp only [f,Units.val_pow_eq_pow_val,←pow_mul,Nat.mul_comm i 2]
  intro t
  simp only [diagonal_upper,Units.val_pow_eq_pow_val]

end Route.Place
end
end

-- Source module SpecHigh
section

/-! Arbitrary prime-power conductor. The last congruence kernel
is a product of three conjugate unipotent subgroups. -/

noncomputable section
namespace Route.Spec

open Finset Arch Core Claim.Greenberg Place

variable {H p e r n : ℕ} {S : Finset integral} [Fintype (SLMod H)]

theorem high_iterate (hs : ∀ x ∈ S, Shell n x.val) (hH : H ≠ 0) (hp : p.Prime)
    (h2 : p^2 ∣ H) (he : p^e = H) (hr : H/p = r) (hd : r ∣ H)
    [Fintype (reduceMod hd).ker] {f : SLMod H → ℂ}
    (hf : Balanced (reduceMod hd) f) (k : ℕ) (hbig : H^18 ≤ 2^(n*k)) :
    (H:ℝ) * mass2 (iterateWord S k f) ≤
      320*(16*latticeConstant*(16*latticeConstant*shellLoss n)^k*((2:ℝ)^(2*n))^(2*k))*mass2 f := by
  let : NeZero H := ⟨hH⟩
  subst r
  have ho : HasOrbit (Umod H) ((H/p:ℕ):ZMod H) H := by
    intro a ha
    obtain ⟨T,hT,hg⟩ := orbit_upper hH hp h2 (dvd_of_eq he) a ha
    exact ⟨T,he.symm.trans_le hT,hg⟩
  rw [wordKernel_action]
  refine (new_layer (Umod_add H) ho (wordKernel_right H S k)
    (kernel_upper hH hp h2) hf).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (wordKernel_bound hs hH hbig) (by norm_num)) (mass2_nonneg _)

theorem high_energy (hs : ∀ x ∈ S, Shell n x.val) (hi : ∀ x ∈ S, x⁻¹ ∈ S)
    (hH : H ≠ 0) (hp : p.Prime) (h2 : p^2 ∣ H) (he : p^e = H)
    (hr : H/p = r) (hd : r ∣ H) [Fintype (reduceMod hd).ker]
    {f : SLMod H → ℂ} (hf : Balanced (reduceMod hd) f) (hn : 0 < n)
    (hc : RateCondition n) (hlarge : 2^n < H^15) :
    mass2 (evolution S f) ≤ ((2:ℝ)^(2*n))^2 * mass2 f / 2^(n/100) := by
  obtain ⟨k,hk,hbig,hh⟩ := choose_length hn hlarge
  rcases (mass2_nonneg f).eq_or_lt with hz | hpos
  · have ha := evolution_convex hi f
    rw [←hz,mul_zero] at ha
    rw [←hz,mul_zero,zero_div]
    nlinarith only [ha]
  apply extract_power hpos hk hh hc
  have he' := high_iterate hs hH hp h2 he hr hd hf k hbig
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = (H:ℝ)*(mass2 f * mass2 (evolution S f)^k) := by ring
    _ ≤ (H:ℝ)*(mass2 (iterateWord S k f) * mass2 f^k) :=
      mul_le_mul_of_nonneg_left (evolution_moment hi k f) (Nat.cast_nonneg _)
    _ = (H:ℝ)*mass2 (iterateWord S k f) * mass2 f^k := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right he' (pow_nonneg hpos.le k)
    _ = _ := by ring

end Route.Spec
end
end

-- Source module SpecCombine
section

/-! Exact summation over all new layers on a prime tower. The error
coefficient stays unchanged whenever a layer is added. -/

noncomputable section
namespace Route.Spec

open Finset Arch Core Claim.Greenberg Place

variable {H p r n : ℕ} {S : Finset integral} {C E : ℝ}

def Mixed (S : Finset integral) (C E : ℝ) (H : ℕ) [Fintype (SLMod H)] : Prop :=
  ∀ f : SLMod H → ℂ, (Fintype.card (SLMod H):ℝ) * mass2 (evolution S f) ≤
    C*(mass1 f)^2 + E * Fintype.card (SLMod H) * mass2 f

theorem evolution_split (hd : r ∣ H) (u : SLMod H → ℂ) (g : SLMod r → ℂ) :
    evolution S (fun x => u x + g (reduceMod hd x)) =
      fun x => evolution S u x + evolution S g (reduceMod hd x) := by
  funext x
  simp only [evolution,map_mul,map_inv,reduceMod_reduce,sum_add_distrib]

theorem evolution_balanced [Fintype (SLMod H)] (hd : r ∣ H) [Fintype (reduceMod hd).ker]
    {u : SLMod H → ℂ} (hu : Balanced (reduceMod hd) u) :
    Balanced (reduceMod hd) (evolution S u) := by
  have he : evolution S u = action (wordKernel H S 1) u := by
    rw [←wordKernel_action,show (1:ℕ)=0+1 from rfl,iterateWord_succ,iterateWord_zero]
  rw [he]
  exact balanced_action (wordKernel_right _ _ _) hu

theorem mixed_lift [Fintype (SLMod H)] [Fintype (SLMod r)]
    (hd : r ∣ H) [Fintype (reduceMod hd).ker]
    (hπ : Function.Surjective (reduceMod hd)) (hC : 0 ≤ C) (hm : Mixed S C E r)
    (hb : ∀ u : SLMod H → ℂ, Balanced (reduceMod hd) u →
      mass2 (evolution S u) ≤ E * mass2 u) : Mixed S C E H := by
  intro f
  let π := reduceMod hd
  obtain ⟨u,g,hf,hu,hg⟩ := split_function π hπ f
  let K := (Fintype.card π.ker:ℝ)
  let G := (Fintype.card (SLMod H):ℝ)
  let L := (Fintype.card (SLMod r):ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have hGL : G = K*L := by
    unfold G K L
    exact_mod_cast coset_card π hπ
  have h₂ : mass2 f = mass2 u + K * mass2 g := by
    rw [hf]
    exact mass2_split π hπ _ _ hu
  have h₃ : mass2 (evolution S f) =
      mass2 (evolution S u) + K * mass2 (evolution S g) := by
    rw [hf,evolution_split]
    exact mass2_split π hπ _ _ (evolution_balanced hd hu)
  calc
    _ = G * mass2 (evolution S u) + K^2 * (L * mass2 (evolution S g)) := by
      change G * _ = _
      rw [h₃,hGL]
      ring
    _ ≤ G * (E * mass2 u) + K^2 * (C * (mass1 g)^2 + E * L * mass2 g) :=
      add_le_add (mul_le_mul_of_nonneg_left (hb u hu) hG)
        (mul_le_mul_of_nonneg_left (hm g) (sq_nonneg _))
    _ = C*(K*mass1 g)^2 + E * G * mass2 f := by rw [h₂,hGL];ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hK (mass1_nonneg g)) hg 2) hC) _

def lowBudget (n : ℕ) := (4*latticeConstant)^2 * ((2:ℝ)^(2*n))^2
def highBudget (n : ℕ) := ((2:ℝ)^(2*n))^2 / 2^(n/100)

theorem mixed_small [Fintype (SLMod H)] (hs : ∀ x ∈ S, Shell n x.val)
    (hH : H ≠ 0) (hsmall : H^15 ≤ 2^n) :
    Mixed S (lowBudget n) (highBudget n) H := by
  intro f
  exact (low_energy hs hH hsmall f).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by unfold highBudget;positivity)
      (Nat.cast_nonneg _)) (mass2_nonneg _)))

theorem mixed_prime (hp : p.Prime) (hs : ∀ x ∈ S, Shell n x.val)
    (hi : ∀ x ∈ S, x⁻¹ ∈ S) (hn : 0 < n) (hc : RateCondition n)
    (hth : p^15 ≤ 2^n) (e : ℕ) :
    ∀ [_inst : Fintype (SLMod (p^e))], Mixed S (lowBudget n) (highBudget n) (p^e) := by
  induction e with
  | zero =>
    intro inst
    exact mixed_small hs (pow_ne_zero _ hp.ne_zero)
      (by rw [pow_zero,one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  | succ e ih =>
    intro inst
    by_cases hsmall : (p^(e+1))^15 ≤ 2^n
    · exact mixed_small hs (pow_ne_zero _ hp.ne_zero) hsmall
    have h2 : p^2 ∣ p^(e+1) := by
      apply pow_dvd_pow
      by_contra! hh
      have h0 : e = 0 := by omega
      rw [h0,zero_add,pow_one] at hsmall
      exact hsmall hth
    have hd : p^e ∣ p^(e+1) := pow_dvd_pow p (Nat.le_succ e)
    have hr : p^(e+1)/p = p^e := by rw [pow_succ,Nat.mul_div_cancel _ hp.pos]
    let : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    classical
    refine mixed_lift hd (reduceMod_surjective hd) (by unfold lowBudget;positivity) ih ?_
    intro u hu
    rw [highBudget,div_mul_eq_mul_div]
    exact high_energy hs hi (pow_ne_zero _ hp.ne_zero) hp h2 rfl hr hd hu hn hc
      (lt_of_not_ge hsmall)

theorem regular_eventually (hp : p.Prime) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, Regular p K 100 := by
  obtain ⟨N,hN,hc⟩ := eventual_rate
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt ((4*latticeConstant)^2) (by norm_num : (1:ℝ) < 2)
  refine ⟨max N (max M (p^15)),?_⟩
  intro K hK n hn S hs hi e inst f
  have ht : p^15 ≤ 2^n := (by omega : p^15 ≤ n).trans Nat.lt_two_pow_self.le
  have he := mixed_prime hp hs hi (hN.trans_le (by omega)) (hc n (by omega)) ht e f
  have ha : (4*latticeConstant)^2 ≤ (2:ℝ)^K := hM.le.trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hb : (1:ℝ) ≤ 2^K := one_le_pow₀ (by norm_num)
  have hf := mass2_nonneg f
  refine he.trans ?_
  unfold lowBudget highBudget
  rw [mul_add ((2:ℝ)^K * _)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
      (sq_nonneg _)
  · exact (le_mul_of_one_le_left (by positivity) hb).trans_eq (by ring)

end Route.Spec
end
end
