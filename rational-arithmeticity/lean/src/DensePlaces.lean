module

public import DenseLevel

@[expose] public section

-- Source module DensePlacesReal
section

/-!
# Real density from one inverted prime at a principal level

Normalize the upper translation by the level m to U(1). The same
change of coordinates sends L(m/p^j) to L(m²/p^j). A single large
enough j gives a nonzero lower entry smaller than one, so the real
density criterion applies.
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg

namespace Places

variable {G : Subgroup (SL ℚ)} {R : Subring ℚ} {S : Set ℕ} {p : ℕ} {x : ℚ}

theorem upper (m : ℕ) (hx : x ∈ R) : Principal R m (U ((m:ℚ)*x)) := by
  intro i j
  refine ⟨!![(0:ℚ),x;0,0] i j,?_,?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [U,hx]

theorem lower (m : ℕ) (hx : x ∈ R) : Principal R m (L ((m:ℚ)*x)) := by
  intro i j
  refine ⟨!![(0:ℚ),0;x,0] i j,?_,?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [L,hx]

theorem upper_level (m : ℕ) : Principal R m (U (m:ℚ)) := by
  simpa only [mul_one] using upper m R.one_mem

theorem inverse_power (hp : p ∈ S) (j : ℕ) : ((p:ℚ)⁻¹)^j ∈ ringOf S :=
  (ringOf S).pow_mem (Subring.subset_closure ⟨p,hp,rfl⟩) _

def dilation (u : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![u,0;0,1]

theorem dilation_det {u : ℚ} (hu : u ≠ 0) : (dilation u).det ≠ 0 := by
  simp [dilation,Matrix.det_fin_two,hu]

theorem dilation_upper {u : ℚ} (hu : u ≠ 0) :
    basis (dilation u) (dilation_det hu) (U u) = U 1 := by
  apply (basis_eq _ _ _ _).mpr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilation,U,Matrix.mul_apply,Fin.sum_univ_two]

theorem dilation_lower {u : ℚ} (hu : u ≠ 0) (z : ℚ) :
    basis (dilation u) (dilation_det hu) (L z) = L (u*z) := by
  apply (basis_eq _ _ _ _).mpr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilation,L,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem dense_scaled {u z : ℚ} (hu : u ≠ 0) (h₁ : U u ∈ G) (h₂ : L z ∈ G)
    (hs : 0 < |u*z| ∧ |u*z| < 1) : DenseReal G := by
  let H := G.map (basis (dilation u) (dilation_det hu)).toMonoidHom
  have hU : U 1 ∈ H := ⟨U u,h₁,dilation_upper hu⟩
  have hL : L (u*z) ∈ H := ⟨L z,h₂,dilation_lower hu z⟩
  exact (dense_iff (dilation u) (dilation_det hu) G).mp
    ((Certified.Greenberg.dense_iff_entry hU).mpr ⟨_,hL,hs⟩)

theorem dense (hp : p.Prime) (hS : p ∈ S) (h : Contains G (ringOf S)) :
    DenseReal G := by
  obtain ⟨m,hm,h⟩ := h
  have hm' : (m:ℚ) ≠ 0 := by positivity
  have hp' : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((m:ℚ)^2) hp'
  refine dense_scaled hm' (h _ (upper_level _)) (h _ (lower m (inverse_power hS j))) ?_
  have hp₀ := hp.pos
  rw [←mul_assoc,←sq,abs_of_pos (by positivity),inv_pow,←div_eq_mul_inv]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr hj⟩

theorem trace_basis (P : Matrix (Fin 2) (Fin 2) ℚ) (hp : P.det ≠ 0) (g : SL ℚ) :
    (basis P hp g).val.trace = g.val.trace := by
  rw [basis_val,Matrix.trace_mul_comm,←mul_assoc,Matrix.mul_nonsing_inv P hp.isUnit,one_mul]

theorem unipotent (P : Matrix (Fin 2) (Fin 2) ℚ) (hp : P.det ≠ 0)
    (h : Contains (G.map (basis P hp).toMonoidHom) R) : UnipotentIn G := by
  obtain ⟨m,hm,h⟩ := h
  obtain ⟨g,hg,he⟩ := h _ (upper_level m)
  change basis P hp g = U (m:ℚ) at he
  refine ⟨g,hg,?_,?_⟩
  · intro h₁
    rw [h₁,map_one] at he
    have ht := congrArg (fun x : SL ℚ => x.val 0 1) he
    have hm' : (m:ℚ) ≠ 0 := by positivity
    exact hm' (by simpa [U] using ht.symm)
  rw [←trace_basis P hp g,he,Matrix.trace_fin_two]
  norm_num [U]

end Places

theorem of_form {G : Subgroup (SL ℚ)} {S : Set ℕ}
    (hs : Primes S) (hne : S.Nonempty) (h : Form G S) : DenseReal G ∧ UnipotentIn G := by
  obtain ⟨P,hp,_,hc⟩ := h
  obtain ⟨p,hS⟩ := hne
  exact ⟨(dense_iff P hp G).mp (Places.dense (hs p hS) hS hc),Places.unipotent P hp hc⟩

end Route.DenseIV
end
end

-- Source module DensePlacesCoord
section

/-!
# Unbounded primes survive arbitrary rational changes of coordinates

Two fixed rational matrices cost a fixed integer denominator. Its
p-adic exponent is paid once, independently of the matrix of the group.
No finiteness hypothesis on the support or generators is needed.
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg

namespace Places

variable {p d k m : ℕ} {G : Subgroup (SL ℚ)}

theorem integer_clears {g : SL ℚ} :
    Clears m g ↔ clears (Int.castRingHom ℚ).range m g.val := by
  constructor
  · intro h i j
    obtain ⟨z,hz⟩ := h i j
    exact ⟨z,hz.symm⟩
  intro h i j
  obtain ⟨z,hz⟩ := h i j
  exact ⟨z,hz.symm⟩

theorem remove_fixed (hd : 0 < d) (hp : p.Prime)
    (h : p^(d.factorization p+k) ∣ d*m) : p^k ∣ m := by
  by_cases hm : m = 0
  · rw [hm]; exact dvd_zero _
  have ht := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hd.ne' hm)).mp h
  rw [Nat.factorization_mul hd.ne' hm,Finsupp.add_apply] at ht
  exact (hp.pow_dvd_iff_le_factorization hm).mpr (Nat.le_of_add_le_add_left ht)

theorem unbounded_transfer (P Q : QMat) (φ : MulAut (SL ℚ))
    (he : ∀ g, (φ g).val = P * g.val * Q) (hp : p.Prime)
    (h : UnboundedAt (G.map φ.toMonoidHom) p) : UnboundedAt G p := by
  obtain ⟨a,ha,hP⟩ := clear (Int.castRingHom ℚ).range P
  obtain ⟨b,hb,hQ⟩ := clear (Int.castRingHom ℚ).range Q
  intro k
  obtain ⟨y,hy,hk⟩ := h ((a*b).factorization p+k)
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨x,hx,fun m hm => remove_fixed (mul_pos ha hb) hp ?_⟩
  rw [Nat.mul_right_comm a b m]
  apply hk
  apply integer_clears.mpr
  change clears _ _ (φ x).val
  rw [he]
  exact clears_mul (clears_mul hP (integer_clears.mp hm)) hQ

theorem unbounded_basis (P : QMat) (hP : P.det ≠ 0) (hp : p.Prime) :
    UnboundedAt (G.map (basis P hP).toMonoidHom) p ↔ UnboundedAt G p := by
  refine ⟨unbounded_transfer P⁻¹ P (basis P hP) (basis_val P hP) hp,fun h => ?_⟩
  apply unbounded_transfer P P⁻¹ (basis P hP).symm (basis_symm_val P hP) hp
  have hid : (basis P hP).symm.toMonoidHom.comp (basis P hP).toMonoidHom =
      MonoidHom.id _ := MonoidHom.ext fun g => (basis P hP).symm_apply_apply g
  rwa [Subgroup.map_map,hid,Subgroup.map_id]

end Places

theorem places_basis (G : Subgroup (SL ℚ)) (P : QMat) (hP : P.det ≠ 0) :
    placesOf (G.map (basis P hP).toMonoidHom) = placesOf G := by
  ext p
  exact and_congr_right fun hp => Places.unbounded_basis P hP hp

end Route.DenseIV
end
end

-- Source module DensePlaces
section

/-!
# Uniqueness of the prime set in the congruence description

On the integral side every entry has its denominator supported on S.
Conversely, a single principal level supplies arbitrarily deep upper
translations at each prime in S. The level can remove only a fixed
number of powers of that prime.
-/

namespace Route.DenseIV

open Claim.IV Claim.Greenberg LU.Arithmetic.Greenberg

variable {G : Subgroup (SL ℚ)} {S : Set ℕ} {p : ℕ}

theorem Places.level_unbounded (hp : p.Prime) (hpS : p ∈ S)
    (h : Contains G (ringOf S)) : UnboundedAt G p := by
  obtain ⟨m,hm,h⟩ := h
  apply (Denominator.entry_unbounded hp).mpr
  intro k
  let j := m.factorization p+k
  let x := ((p^j:ℕ):ℚ)⁻¹
  have hx : x ∈ ringOf S := by
    simpa only [x,Nat.cast_pow,inv_pow] using inverse_power hpS j
  have hd : x.den = p^j := Rat.inv_natCast_den_of_pos (pow_pos hp.pos _)
  refine ⟨U ((m:ℚ)*x),h _ (upper m hx),0,1,?_⟩
  exact denominator_loss (x:=x) hm hp (dvd_of_eq hd.symm)

theorem congruence_places (hs : Primes S) (h : Congruence G (ringOf S)) :
    S = placesOf G := by
  ext p
  constructor
  · intro hpS
    exact ⟨hs p hpS,Places.level_unbounded (hs p hpS) hpS h.2⟩
  rintro ⟨hp,hg⟩
  obtain ⟨g,hm,i,j,hd⟩ := (Denominator.entry_unbounded hp).mp hg 1
  rw [pow_one] at hd
  exact (mem_ring hs).mp (h.1 hm i j) p hp hd

theorem form_places (hs : Primes S) (h : Form G S) : S = placesOf G := by
  obtain ⟨P,hP,hc⟩ := h
  exact (congruence_places hs hc).trans (places_basis G P hP)

end Route.DenseIV
end
