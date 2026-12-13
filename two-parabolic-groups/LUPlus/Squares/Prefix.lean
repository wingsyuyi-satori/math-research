module

public import LUPlus.Squares.PrefixCheck
public import LUPlus.Squares.PrefixBound
public import LUPlus.Squares.SieveSign
public import LUPlus.Squares.SieveBatches

@[expose] public section

namespace LU.Squares.Prefix

private theorem signed_spec {f : ℤ → Bool} {k : ℕ} (h : signed f k = true)
    {x : ℤ} (hx : x ≠ 0) (hk : x.natAbs ≤ k) : f x = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [signed,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases (show x = (k:ℤ)+1 ∨ x = -((k:ℤ)+1) ∨ x.natAbs ≤ k by omega) with he|he|he
    · rw [he]; exact h.1.1
    · rw [he]; exact h.1.2
    · exact ih h.2 he

private theorem signedBC {n b c : ℤ} (hk : check n = true)
    (hb : b ≠ 0) (hc : c ≠ 0) (hl : |b*c| ≤ 12) :
    let T := n^2
    let S := (n-1)^2
    let L := -T-2*n-3
    let J := T+S*b*c
    J ≠ 0 ∧ |T*L+(4*n-3)*b*c| ≤ 4*T^2 ∧
      signed (possibleA T J L b c) ((2*T+T*|c|)/|J|).natAbs = true := by
  have hbc := mul_ne_zero hb hc
  rw [Int.abs_eq_natAbs] at hl
  have hb' := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right b c) hbc
  have hc' := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_left c b) hbc
  have hv := signed_spec (signed_spec hk hb (by omega)) hc (by omega)
  simp only [checkBC,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hv
  have h' := hv.resolve_left (by rw [Int.abs_eq_natAbs]; omega)
  exact ⟨h'.1.1,h'.1.2,h'.2⟩

private theorem small_side {n a b c d : ℤ} (hk : check n = true)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hl : |b*c| ≤ 12)
    (hz : n^2 * (a*b+c*d) + (n^2+(n-1)^2*b*c)*a*d = -n^2-2*n-3) :
    2*n^2 < |(n^2+(n-1)^2*b*c)*a+n^2*c| := by
  let T := n^2
  let J := T+(n-1)^2*b*c
  have ht : 0 ≤ T := sq_nonneg _
  obtain ⟨hj,_,hc'⟩ := signedBC hk hb hc hl
  by_contra! he
  have hJ : 0 < |J| := abs_pos.mpr hj
  have hl' : |a| ≤ (2*T+T*|c|)/|J| := by
    apply Int.le_ediv_of_mul_le hJ
    calc
      _ = |J*a| := by rw [abs_mul,mul_comm]
      _ = |(J*a+T*c) - T*c| := by rw [add_sub_cancel_right]
      _ ≤ |J*a+T*c| + |T*c| := by
        rw [sub_eq_add_neg]
        simpa only [abs_neg] using abs_add_le (J*a+T*c) (-(T*c))
      _ ≤ _ := by rw [abs_mul T c,abs_of_nonneg ht]; exact add_le_add he le_rfl
  have hle : a.natAbs ≤ ((2*T+T*|c|)/|J|).natAbs := by
    rw [Int.abs_eq_natAbs] at hl'
    omega
  have ht' := signed_spec hc' ha hle
  simp only [possibleA,decide_eq_true_eq] at ht'
  apply ht'
  apply Int.emod_eq_zero_of_dvd
  exact ⟨d,by linear_combination -hz⟩

theorem no_prefix (n a b c d : ℤ) (hs : n = 21 ∨ n = 183 ∨ n = 1641)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hh : (n^2+(n-1)^2*(a*b))*(n^2+(n-1)^2*(c*d))+
      (n-1)^2*n^2*(a*d) = 4*n-3) : False := by
  have hk : check n = true := by
    rcases hs with rfl|rfl|rfl
    · exact first_check
    · exact second_check
    · exact third_check
  have hn : 21 ≤ n := by omega
  have hz : n^2 * (a*b+c*d) + (n^2+(n-1)^2*b*c)*a*d = -n^2-2*n-3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show n-1 ≠ 0 by omega))
    linear_combination hh
  have hl := centralBound n a b c d hn ha hb hc hd hz
  have hl1 := small_side hk ha hb hc hl hz
  have hl2 := small_side (a:=d) (b:=c) (c:=b) (d:=a) hk hd hc hb
    (by rw [mul_comm c b]; exact hl) (by linear_combination hz)
  rw [show (n^2+(n-1)^2*c*b) = (n^2+(n-1)^2*b*c) by ring] at hl2
  let J := n^2+(n-1)^2*b*c
  have hp : (J*a+n^2*c)*(J*d+n^2*b) = n^2*(-n^2-2*n-3)+(4*n-3)*b*c := by
    unfold J
    linear_combination (n^2+(n-1)^2*b*c)*hz
  have hu := (signedBC hk hb hc hl).2.1
  change |n^2*(-n^2-2*n-3)+(4*n-3)*b*c| ≤ 4*(n^2)^2 at hu
  rw [← hp,abs_mul] at hu
  have hp' : 2*n^2*(2*n^2) < |J*a+n^2*c| * |J*d+n^2*b| :=
    calc
      _ < |J*a+n^2*c| * (2*n^2) := mul_lt_mul_of_pos_right hl1 (by positivity)
      _ < _ := mul_lt_mul_of_pos_left hl2 (lt_trans (by positivity : 0 < 2*n^2) hl1)
  linarith only [hu,hp']

end LU.Squares.Prefix
