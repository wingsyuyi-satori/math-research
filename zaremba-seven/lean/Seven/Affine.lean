import Seven.RationalTarget
import Seven.Example

namespace Seven.Lift.Scale

variable {m r u : ℕ} {p q b a t : ℤ} {P Q : ℕ → ℤ}

theorem impossible [Fact (1 < m)] (h0 : Base m p q) (co : m.Coprime (r*u))
    (hb : (b:ZMod m) = 1) (hv : Safe 4 3 q b (b*p-a*q))
    (hzr : (b:ZMod (r*u))=(r:ZMod (r*u)))
    (hzm : (r:ZMod m)*(a:ZMod m)+(t:ZMod m)=0) (hzu : (a:ZMod u)+(t:ZMod u)=0)
    {U V K : ℕ} (hV : (V:ℤ) = m*q) (hU : (u:ℤ)*U = r*p+t*q)
    (hK : (K+2)*3 ≤ 4*m*(r*u)) : ¬ Steps K V U := by
  intro st
  have hr : ((b-r:ℤ):ZMod (r*u)) = 0 := by rw [Int.cast_sub,Int.cast_natCast,hzr,sub_self]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (b-r) (r*u)).mp hr
  let d := 1+(u:ℤ)*k
  have hd : b=r*d := by
    rw [Int.natCast_mul] at hk
    unfold d
    linear_combination hk
  have hd' : (r:ZMod m)*(d:ZMod m)=1 := by
    simpa only [hd,Int.cast_mul,Int.cast_natCast] using hb
  have hd0 : d ≠ 0 := by
    intro he
    simp [he] at hd'
  have he : b*p-a*q ≠ 0 := by
    intro he
    have hx : ((b*p-a*q:ℤ):ZMod m) = 0 := by rw [he]; simp
    exact h0.num.ne_zero (by simpa [hb,h0.den] using hx)
  have cmr := co.coprime_dvd_right (dvd_mul_right r u)
  have cmu := co.coprime_dvd_right (dvd_mul_left u r)
  have hc : ((a+t*d:ℤ):ZMod m) = 0 := by
    apply ((ZMod.isUnit_iff_coprime r m).mpr cmr.symm).mul_left_cancel
    push_cast
    linear_combination hzm + (t:ZMod m) * hd'
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+t*d) m).mp hc
  have hw' : (w:ZMod u) = 0 := by
    apply ((ZMod.isUnit_iff_coprime m u).mpr cmu).mul_left_cancel
    rw [mul_zero,← Int.cast_natCast,← Int.cast_mul,← hw]
    simpa [d] using hzu
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w u).mp hw'
  rw [hl] at hw
  have herr : (u:ℤ)*(d*(U:ℤ)-l*V) = b*p-a*q := by
    rw [hV,hd]
    linear_combination d * hU + q * hw
  have lo := st.area (t:=l) hd0 (by intro h; rw [h,mul_zero] at herr; exact he herr.symm)
  rw [hV] at lo
  have hi := hv.area h0.large
  rw [← herr,hd,abs_mul,abs_of_nonneg (Int.natCast_nonneg r),
    abs_mul,abs_of_nonneg (Int.natCast_nonneg u)] at hi
  rw [hV] at hi
  norm_num only [Nat.cast_ofNat] at hi
  have hk' : ((K:ℤ)+2)*3 ≤ 4*(m:ℤ)*(r*u) := by exact_mod_cast hK
  have h1 := mul_le_mul_of_nonneg_right hk' (le_trans (by decide) h0.large : 0 ≤ q)
  have h2 := mul_lt_mul_of_pos_left hi (show 0 < (K:ℤ)+2 by omega)
  have h3 := mul_le_mul_of_nonneg_left lo.le (show 0 ≤ 4*(r:ℤ)*u by positivity)
  linarith only [h1,h2,h3]

/-- A uniform obstruction for any fixed numerator multiplier r coprime to
the initial denominator. The shift t may change with the path and level. -/
theorem scaled_lift (path : Path m P Q) (hm : 3 ≤ m) (hr : 0 < r)
    (co : m.Coprime r) (hu : IsUnit ((Q 0:ℤ):ZMod r))
    {j K : ℕ} (hj : m*r^2-1 ≤ j) (hK : (K+2)*3 ≤ 4*m*r)
    (t : ℤ) {U V : ℕ} (hV : (V:ℤ) = m*Q j) (hU : (U:ℤ) = r*P j+t*Q j) :
    ¬ Steps K V U := by
  let _ : Fact (1 < m) := ⟨by omega⟩
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨a,hseed⟩ := path.origin.nearest hm
  obtain ⟨i,hi,hN,hf⟩ := plateau (r:=r) path hseed
  obtain ⟨s,hs,hp⟩ := path.sign i
  rw [hp,path.square] at hf
  obtain ⟨v,w,hv,hw,he⟩ := unit_error path hseed hi
  have hui : IsUnit ((Q i:ℤ):ZMod r) := by
    rw [path.denominator,Int.cast_pow]
    exact hu.pow _
  obtain ⟨v',w',hz,hzr,hzm⟩ := target (path.base i) hs hf hv hw he co hui t
  have hreach : Reached (P j) (Q j) (code m r v' w') :=
    mem_states.mp (onward path (by omega : i ≤ j) (mem_states.mpr hz))
  obtain ⟨b,a',hb,hcode,hv'⟩ := hreach
  simp only [code,Prod.mk.injEq] at hcode
  refine impossible (r:=r) (u:=1) (t:=t) (path.base j) (by simpa using co) hb hv'
    ?_ (by rw [hcode.1]; exact hzm) (Subsingleton.elim _ _) hV
    (by simpa using hU) (by simpa using hK)
  have hh (D : ℕ) (hx : D = r) : (b:ZMod D)=(r:ZMod D) := by
    subst D
    rw [ZMod.natCast_self]
    exact hcode.2.1.trans hzr
  exact hh (r*1) (Nat.mul_one r)

theorem scaled_seven {a c j K U : ℕ} (sign : ℕ → Bool)
    (hc : 0 < c) (ha : 0 < a) (hlt : a < 7^c) (hu : a.Coprime 7)
    (hr : 0 < r) (co : Nat.Coprime 7 r)
    (hj : 7*r^2-1 ≤ j) (hK : (K+2)*3 ≤ 28*r) (t : ℤ)
    (hU : (U:ℤ) = r*signed a c sign j + t*(7:ℤ)^(c*2^j)) :
    ¬ Steps K (7^(c*2^j+1)) U := by
  refine scaled_lift (path_seven sign hc ha hlt hu) (by decide) hr co ?_ hj hK t ?_ hU
  · simp only [pow_zero,mul_one,Int.cast_pow,Int.cast_ofNat]
    exact ((ZMod.isUnit_iff_coprime 7 r).mpr co).pow _
  · push_cast
    rw [pow_succ,mul_comm]

/-- Allow a fixed rational multiplier r/u as well as an arbitrary shift.
The product r*u controls both the guaranteed quotient and the onset. -/
theorem rational_lift (path : Path m P Q) (hm : 3 ≤ m) (hr : 0 < r) (hu : 0 < u)
    (co : m.Coprime (r*u)) (cr : r.Coprime u) (hunit : IsUnit ((Q 0:ℤ):ZMod (r*u)))
    {j K : ℕ} (hj : 2*(m*(r*u)^2)-3 ≤ j) (hK : (K+2)*3 ≤ 4*m*(r*u))
    (t : ℤ) {U V : ℕ} (hV : (V:ℤ) = m*Q j) (hU : (u:ℤ)*U = r*P j+t*Q j) :
    ¬ Steps K V U := by
  let _ : Fact (1 < m) := ⟨by omega⟩
  obtain ⟨B,A,hB,hv,hzr,hzm,hzu⟩ := obtain_pair path hm hr hu co cr hunit hj t
  exact impossible (path.base j) co hB hv hzr hzm hzu hV hU hK

theorem rational_seven {a c j K U : ℕ} (sign : ℕ → Bool)
    (hc : 0 < c) (ha : 0 < a) (hlt : a < 7^c) (h7 : a.Coprime 7)
    (hr : 0 < r) (hu : 0 < u) (co : Nat.Coprime 7 (r*u)) (cr : r.Coprime u)
    (hj : 14*(r*u)^2-3 ≤ j) (hK : (K+2)*3 ≤ 28*(r*u)) (t : ℤ)
    (hU : (u:ℤ)*U = r*signed a c sign j + t*(7:ℤ)^(c*2^j)) :
    ¬ Steps K (7^(c*2^j+1)) U := by
  refine rational_lift (path_seven sign hc ha hlt h7) (by decide) hr hu co cr ?_
    (by rwa [← mul_assoc]) hK t ?_ hU
  · simp only [pow_zero,mul_one,Int.cast_pow,Int.cast_ofNat]
    exact ((ZMod.isUnit_iff_coprime 7 (r*u)).mpr co).pow _
  · push_cast
    rw [pow_succ,mul_comm]

end Seven.Lift.Scale
