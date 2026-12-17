import Seven.Safety
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination

/- A small approximation vector in residue k excludes the lift (p+kq)/(mq).
   Under either signed fold each vector makes two vectors, and the new
   residues are the old residue and its translate by a unit modulo m. -/

namespace Seven.Lift

variable {m : ℕ}

def Seed (A B m : ℕ) (p q : ℤ) : Prop :=
  ∃ b a : ℤ, IsUnit (b:ZMod m) ∧ Safe A B q b (b*p-a*q)

def Block (A B : ℕ) (p q : ℤ) (k : ZMod m) : Prop :=
  ∃ b a : ℤ, IsUnit (b:ZMod m) ∧ (a:ZMod m)+k*b=0 ∧ Safe A B q b (b*p-a*q)

structure Base (m : ℕ) (p q : ℤ) : Prop where
  large : 4 ≤ q
  pos : 0 < p
  lt : p < q
  den : (q:ZMod m) = 0
  num : IsUnit (p:ZMod m)

variable {A B : ℕ} {p q s : ℤ} {k : ZMod m}

theorem unit_cast (m : ℕ) (hs : s=1 ∨ s = -1) : IsUnit (s:ZMod m) := by
  rcases hs with rfl|rfl <;> simp

theorem Base.next (h : Base m p q) (hs : s=1 ∨ s = -1) : Base m (p*q+s) (q^2) := by
  have h1 := h.large
  have h2 := h.pos
  have h3 := h.lt
  refine ⟨by nlinarith,?_,?_,?_,?_⟩
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) (show 0 ≤ q by omega)
    rcases hs with rfl|rfl <;> linarith
  · have := mul_le_mul_of_nonneg_right (show p+1 ≤ q by omega) (show 0 ≤ q by omega)
    rcases hs with rfl|rfl <;> nlinarith
  · simp [h.den]
  · simpa [h.den] using unit_cast m hs

theorem Base.nearest (h : Base m p q) (hm : 3 ≤ m) : ∃ a : ℤ, Safe 4 3 q 1 (1*p-a*q) := by
  have hp := h.pos
  have hl := h.lt
  by_cases ha : 2*p < q
  · refine ⟨0,Safe.start h.large ?_⟩
    simp only [one_mul,zero_mul,sub_zero,abs_of_pos hp]
    exact ha
  · have hne : 2*p ≠ q := by
      intro he
      have hz : ((2*p:ℤ):ZMod m) = 0 := he ▸ h.den
      rw [Int.cast_mul] at hz
      have hc : ((2:ℤ):ZMod m) = 0 := h.num.mul_right_cancel (by rw [zero_mul,hz])
      have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 m).mp hc
      have := Int.le_of_dvd (by decide : (0:ℤ) < 2) ht
      omega
    refine ⟨1,Safe.start h.large ?_⟩
    simp only [one_mul,abs_of_neg (sub_neg.mpr hl)]
    omega

theorem Base.start (h : Base m p q) (hm : 3 ≤ m) : Seed 4 3 m p q := by
  obtain ⟨a,ha⟩ := h.nearest hm
  exact ⟨1,a,by simp,ha⟩

theorem Seed.first (h : Seed A B m p q) : ∃ k : ZMod m, Block A B p q k := by
  obtain ⟨b,a,hb,hv⟩ := h
  have hi : (↑hb.unit⁻¹:ZMod m) * b = 1 := by
    simpa only [IsUnit.unit_spec] using Units.inv_mul hb.unit
  refine ⟨-(a:ZMod m)*(↑hb.unit⁻¹:ZMod m),b,a,hb,?_,hv⟩
  rw [mul_assoc,hi,mul_one,add_neg_cancel]

theorem Block.children (h : Block A B p q k) (h0 : Base m p q) (hs : s=1 ∨ s = -1) :
    Block A B (p*q+s) (q^2) k ∧
    Block A B (p*q+s) (q^2) (k+(s:ZMod m)*(p:ZMod m)^2) := by
  obtain ⟨b,a,hb,ha,hv⟩ := h
  let e := b*p-a*q
  have he : (e:ZMod m) = (b:ZMod m)*(p:ZMod m) := by simp [e,h0.den]
  have hs' : |s| = 1 := by rcases hs with rfl|rfl <;> simp
  have hq : 0 < q := lt_of_lt_of_le (by decide) h0.large
  constructor
  · refine ⟨b,a,hb,ha,?_⟩
    rw [show b*(p*q+s)-a*q^2=q*e+s*b by unfold e; ring]
    apply hv.advance h0.large rfl
    have hh := abs_add_le (q*e) (s*b)
    rwa [abs_mul q,abs_of_pos hq,abs_mul s,hs',one_mul] at hh
  · refine ⟨b-s*q*e,a-s*p*e,by simpa [h0.den] using hb,?_,?_⟩
    · push_cast
      rw [he,h0.den]
      linear_combination ha
    · rw [show (b-s*q*e)*(p*q+s)-(a-s*p*e)*q^2 = s*b by
            rcases hs with rfl | rfl <;> unfold e <;> ring]
      apply Safe.swap
      apply hv.advance h0.large (by rw [abs_mul,hs',one_mul])
      have hh := abs_sub b (s*q*e)
      rw [abs_mul (s*q),abs_mul s,abs_of_pos hq,hs',one_mul,add_comm] at hh
      exact hh

theorem escape [NeZero m] (S : Finset (ZMod m)) (hz : S.Nonempty) (hc : S.card < m)
    (d : ZMod m) (hd : IsUnit d) : ∃ x ∈ S, x+d ∉ S := by
  by_contra! h
  obtain ⟨x,hx⟩ := hz
  have shift (j : ℕ) : x+(j:ZMod m)*d ∈ S := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact h _ ih
  have full : S = Finset.univ := by
    ext y
    simp only [Finset.mem_univ,iff_true]
    have hi : (↑hd.unit⁻¹:ZMod m) * d = 1 := by
      simpa only [IsUnit.unit_spec] using Units.inv_mul hd.unit
    have hy := shift ((y-x)*(↑hd.unit⁻¹:ZMod m)).val
    rwa [ZMod.natCast_zmod_val,mul_assoc,hi,mul_one,add_comm,sub_add_cancel] at hy
  rw [full,Finset.card_univ,ZMod.card] at hc
  omega

theorem Block.contradiction [Fact (1 < m)] (h : Block A B p q k) (h0 : Base m p q)
    {Q P K : ℕ} {t : ℤ} (hQ : (Q:ℤ)=m*q) (hP : (P:ℤ)=p+t*q)
    (ht : (t:ZMod m) = k) (hK : (K+2)*B ≤ A*m) : ¬ Steps K Q P := by
  intro st
  obtain ⟨b,a,hb,ha,hv⟩ := h
  have hb' : b ≠ 0 := by
    intro he
    exact hb.ne_zero (by simp [he])
  have he : b*p-a*q ≠ 0 := by
    intro he
    have hx : ((b*p-a*q:ℤ):ZMod m) = 0 := by rw [he]; simp
    exact (hb.mul h0.num).ne_zero (by simpa only [Int.cast_sub,Int.cast_mul,h0.den,
      mul_zero,sub_zero] using hx)
  have hc : ((a+t*b:ℤ):ZMod m) = 0 := by simp [ht,ha]
  obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+t*b) m).mp hc
  have herr : b*(P:ℤ)-r*Q = b*p-a*q := by
    rw [hP,hQ]
    linear_combination q * hr
  have lo := st.area (t:=r) hb' (by rw [herr]; exact he)
  rw [herr,hQ] at lo
  have hi := hv.area h0.large
  have hk : ((K:ℤ)+2)*B ≤ (A:ℤ)*m := by exact_mod_cast hK
  have h1 := mul_le_mul_of_nonneg_right hk (le_trans (by decide) h0.large : 0 ≤ q)
  have h2 := mul_lt_mul_of_pos_left hi (show 0 < (K:ℤ)+2 by omega)
  have h3 := mul_le_mul_of_nonneg_left lo.le (Int.natCast_nonneg A)
  linarith only [h1,h2,h3]

end Seven.Lift
