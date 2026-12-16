import SignedNL.Factor
import SignedNL.Phase
import Mathlib.Algebra.Order.Ring.Abs

/-! Algebraic identities used by the two archimedean estimates. -/
namespace SignedNL.Frame
variable {O : Type} [CommRing O] (P : Frame O)

theorem prod_norm (a b c d : ℤ) :
    P.norm (block P.z a b c d) =
    (quad (a^2+b^2+c^2+d^2-(a*b+b*c+c*d)) (a*b+b*c+c*d-(a*c+a*d+b*d)):O) := by
  rw [norm, rel_norm, quad_eq]

theorem norm_x (x : ℤ) : P.norm ((x:O)-P.z) = (phi5 x:O) := by
  have h : (x:O)-P.z = block P.z x (-1) 0 0 := by simp [block,sub_eq_add_neg]
  rw [h,prod_norm]
  unfold quad phi5
  push_cast
  ring

theorem norm_z : P.norm (P.z - P.bar P.z) = 5 := by
  have h : P.z - P.bar P.z = block P.z 1 2 1 1 := by
    rw [bar_z]
    unfold block
    push_cast
    linear_combination -P.eq_zero
  rw [h,prod_norm]
  norm_num [quad]

theorem cube_split [CharZero O] [IsDomain O] [IsPrincipalIdealRing O]
    {x : ℤ} {y : ℕ} (e : phi5 x = (y:ℤ)^3) :
    ∃ (u a : O), IsUnit u ∧ P.bar u = u ∧ (x:O) - P.z = u*a^3 := by
  obtain ⟨η,α,hη,h⟩ := P.split (by decide : 2 ≤ 3) e
  obtain ⟨j,u,_,hu,hr,hh⟩ := P.unit_real hη
  refine ⟨u,P.z^(2*j)*α,hu,hr,?_⟩
  rw [h,hh,mul_pow,← pow_mul,show 2*j*3 = 5*j+j by omega,pow_add,pow_mul,
      P.fifth,one_pow,one_mul]
  ring

theorem sub_cube {x : ℤ} {u a : O}
    (hr : P.bar u = u) (h : (x:O) - P.z = u*a^3) :
    P.z-P.bar P.z = (a-P.bar a)*(-u*((a-P.bar a)^2+3*(a*P.bar a))) := by
  have he := congrArg P.bar h
  simp only [map_sub,map_intCast,map_mul,hr,map_pow] at he
  linear_combination he - h

theorem cube_identity {x : ℤ} {u a : O}
    (hr : P.bar u = u) (h : (x:O) - P.z = u*a^3) :
    (a-P.bar a)*((a-P.bar a)^2+3*(a*P.bar a))*((x:O)-P.z) =
      -(P.z-P.bar P.z)*a^3 := by
  rw [P.sub_cube hr h,h]
  ring

theorem delta_dvd [CharZero O] {x : ℤ} {u a : O}
    (hr : P.bar u = u) (h : (x:O) - P.z = u*a^3) :
    ∃ k : ℤ, P.norm (a-P.bar a) = (k:O) ∧ k ∣ 5 := by
  obtain ⟨k,hk⟩ := P.norm_integer (a-P.bar a)
  obtain ⟨r,rh⟩ : (a-P.bar a) ∣ (P.z-P.bar P.z) := ⟨_,P.sub_cube hr h⟩
  obtain ⟨m,hm⟩ := P.norm_integer r
  refine ⟨k,hk,m,?_⟩
  have ht := P.norm_z
  rw [rh,norm_mul,hk,hm] at ht
  exact_mod_cast ht.symm

theorem norm_real_unit [CharZero O] {u : O} (hu : IsUnit u) (hr : P.bar u = u) :
    P.norm u = 1 := by
  rcases P.norm_unit hu with h|h
  · exact h
  obtain ⟨a,b,he⟩ := P.real_form hr
  have bad : ((quad a b:O))^2 = -1 := by
    rw [← h,norm,hr,map_mul,he,← quad_eq]
    ring
  have abs : (quad a b)^2 = -1 := by exact_mod_cast bad
  exfalso
  nlinarith

theorem cube_norm [CharZero O] {x : ℤ} {y : ℕ} {u a : O}
    (e : phi5 x = (y:ℤ)^3) (hu : IsUnit u) (hr : P.bar u = u)
    (h : (x:O) - P.z = u*a^3) : P.norm a = (y:O) := by
  obtain ⟨m,hm⟩ := P.norm_integer a
  have eq := P.norm_x x
  rw [h,norm_mul,P.norm_real_unit hu hr,one_mul,norm_pow,hm,e] at eq
  have e' : m^3 = (y:ℤ)^3 := by exact_mod_cast eq
  have he : m = (y:ℤ) := (show Odd (3:ℕ) from ⟨1,rfl⟩).strictMono_pow.injective e'
  rw [hm,he,Int.cast_natCast]
end SignedNL.Frame
