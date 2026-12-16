module

public import LUPlus.Trace.Obstruction
public import LUPlus.Simultaneous.Certificate

@[expose] public section

/-!
# Simultaneous congruences over the rational numbers

A single bounded-length witness supplies the two polynomial congruences.
The initial word is arbitrary and the upper inequality is strict.
-/
namespace PaperII.Joint
noncomputable section
open LU LU.Continuant LU.Simultaneous Polynomial

def substitute (f : ℚ[X]) : ℚ[X] := f.comp (-X^2)

def admissibleWord (S : Finset ℚ) (m : ℕ) (w : Word) : Prop :=
  Reduced w ∧ w ≠ [] ∧ Multiple (parameterPolynomial S ^ m) (symbolic w - 1)

def lengths (S : Finset ℚ) (m : ℕ) : Set ℕ :=
  List.length '' {w : Word | admissibleWord S m w}

def certificates (S : Finset ℚ) (m : ℕ) (w : Word) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ (extract w).length = 2*k+1 ∧ Nonzero (extract w) ∧
    (substitute (parameterPolynomial S))^m ∣ (K (extract w)).map (Int.castRingHom ℚ) ∧
    (substitute (parameterPolynomial S))^m ∣
      (prevK (extract w)).map (Int.castRingHom ℚ) - C ((-1 : ℚ)^k) ∧
    ∀ q ∈ S, ∀ z : ℂ, z^2 = -(q : ℂ) →
      m ≤ rootMultiplicity z (overC (K (extract w))) ∧
      m ≤ rootMultiplicity z (overC (prevK (extract w)) - C ((-1 : ℂ)^k))

theorem subst_map (f : ℚ[X]) :
    (substitute f).map (Rat.castHom ℂ) = pull f := by
  simp [substitute,pull,map_comp]

theorem fromZ (f : ℤ[X]) :
    (f.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) = overC f := by
  rw [Polynomial.map_map]
  have h : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
    ext x
    simp
  rw [h,overC]

theorem descend {P : ℚ[X]} {m k : ℕ} {w : Word}
    (h1 : pull P ^ m ∣ overC (K (extract w)))
    (h2 : pull P ^ m ∣ overC (prevK (extract w)) - C ((-1 : ℂ)^k)) :
    (substitute P)^m ∣ (K (extract w)).map (Int.castRingHom ℚ) ∧
    (substitute P)^m ∣ (prevK (extract w)).map (Int.castRingHom ℚ) - C ((-1 : ℚ)^k) := by
  constructor
  · apply (Polynomial.map_dvd_map' (Rat.castHom ℂ)).mp
    rwa [Polynomial.map_pow,subst_map,fromZ]
  apply (Polynomial.map_dvd_map' (Rat.castHom ℂ)).mp
  rw [Polynomial.map_pow,subst_map,Polynomial.map_sub,fromZ,map_C]
  simpa only [map_pow,map_neg,map_one] using h2

theorem same_word (S : Finset ℚ) (hS : Admissible S) (m : ℕ) :
    ∃ w : Word, admissibleWord S m w ∧ certificates S m w := by
  obtain ⟨w,k,hw,hne,hz,hk,hl,_,_,hp,h1,h2,ha⟩ := joint_certificate S hS m
  have hd := descend h1 h2
  refine ⟨w,⟨hw,hne,hp⟩,k,hk,hl,hz,hd.1,hd.2,?_⟩
  intro q hq z he
  exact ((ha q hq).2.2.2 z he).2.2

theorem specialization {q : ℚ} {w : Word}
    (h : Multiple (X - C q) (symbolic w - 1)) :
    LU.eval (q : ℝ) w = 1 := by
  rw [← symbolic_real,← map_one (eval₂RingHom (Rat.castHom ℝ) (q : ℝ)).mapMatrix,
    ← sub_eq_zero,← map_sub]
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.zero_apply,coe_eval₂RingHom]
  have he := dvd_iff_isRoot.mp (h i j)
  change ((symbolic w - 1) i j).eval₂ (Rat.castHom ℝ) ((Rat.castHom ℝ) q) = 0
  rw [eval₂_at_apply,show Polynomial.eval q ((symbolic w - 1) i j) = 0 from he,map_zero]

theorem each_dvd {S : Finset ℚ} {q : ℚ} (hq : q ∈ S) :
    X - C q ∣ parameterPolynomial S :=
  Finset.dvd_prod_of_mem (fun r : ℚ => X - C r) hq

theorem framed {S : Finset ℚ} (hs : ∀ q ∈ S, q ≠ 0) (hS : S.Nonempty)
    {m : ℕ} (hm : 0 < m) {w : Word} (hw : Framed .a .bi w)
    (hc : Multiple (parameterPolynomial S ^ m) (symbolic w - 1)) :
    certificates S m w := by
  obtain ⟨q,hq⟩ := hS
  have he := specialization (hc.weaken ((each_dvd hq).trans (dvd_pow_self _ hm.ne')))
  obtain ⟨hn,ho,hl,_,_,_,_⟩ := extract_valid (hs q hq) hw.reduced hw.ne_nil he
  let k := (extract w).length / 2
  have hk : 2 ≤ k := by unfold k; omega
  have hlen : (extract w).length = 2*k+1 := by unfold k; omega
  have hp := certificate_multiple hw hlen hc
  rw [map_pow] at hp
  have hd := descend hp.1 hp.2
  refine ⟨k,hk,hlen,hn,hd.1,hd.2,?_⟩
  intro r hr z hz
  exact certificate_orders hw hn hk hlen (hc.weaken (pow_dvd_pow_of_dvd (each_dvd hr) m)) hz

theorem sharp_window {S : Finset ℚ} (hs : ∀ q ∈ S, q ≠ 0) (hS : S.Nonempty)
    {u : Word} (hu : Reduced u) (hne : u ≠ [])
    (hc : Multiple (parameterPolynomial S) (symbolic u - 1)) (m : ℕ) (hm : 0 < m) :
    (∃ l, IsLeast (lengths S m) l ∧ 4*m*S.card+2 ≤ l ∧ l < 8*m*(u.length+5)) ∧
      ∃ w, admissibleWord S m w ∧ w.length < 8*m*(u.length+5) ∧ certificates S m w := by
  obtain ⟨n,hn,hlt⟩ := dyadic m hm
  obtain ⟨w,hw,hl,hp⟩ := double_order _ hu hne hc n
  have hm' := hp.weaken (pow_dvd_pow _ hn)
  have hw' : admissibleWord S m w := ⟨hw.reduced,hw.ne_nil,hm'⟩
  have hb : w.length < 8*m*(u.length+5) := by
    rw [hl]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  refine ⟨?_,w,hw',hb,framed hs hS hm hw hm'⟩
  have h : w.length ∈ lengths S m := ⟨w,hw',rfl⟩
  have hx : IsLeast (lengths S m) (sInf (lengths S m)) :=
    ⟨Nat.sInf_mem ⟨_,h⟩,fun _ ht => Nat.sInf_le ht⟩
  refine ⟨_,hx,?_,(hx.2 h).trans_lt hb⟩
  obtain ⟨v,⟨hv,hv',hmv⟩,he⟩ := hx.1
  rw [← he,mul_assoc 4 m]
  exact (LU.Trace.simultaneous_lower hs hS hm hv hv' hmv).trans (syllableCount_le hv)

end
end PaperII.Joint
