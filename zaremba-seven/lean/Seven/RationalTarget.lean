import Seven.Vertical

namespace Seven.Lift.Scale

variable {m r u : ℕ} {p q b a s f : ℤ} {P Q : ℕ → ℤ}

theorem reduce {d D : ℕ} {x y : ℤ} (h : d ∣ D)
    (he : (x:ZMod D)=(y:ZMod D)) : (x:ZMod d)=(y:ZMod d) := by
  have hD : (D:ℤ) ∣ x-y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    exact he
  have hd : (d:ℤ) ∣ x-y := dvd_trans (by exact_mod_cast h : (d:ℤ) ∣ (D:ℤ)) hD
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero] at hd
  exact hd

/-- Arrange B = r mod ru. Then B/r = 1 mod u. The second direction
preserves B and permits separate translations modulo m and modulo u. -/
theorem rational_target [NeZero m] [NeZero r] [NeZero u] (h0 : Base m p q)
    (hs : s=1 ∨ s = -1) (hf : f=1 ∨ f = -1)
    (flat : states m (r*u) p q = states m (r*u) (p*q+s) (q^2))
    (flat' : states m (r*u) (p*q+s) (q^2) = states m (r*u) ((p*q+s)*q^2+f) ((q^2)^2))
    (hb : (b:ZMod m)=1) (hv : Safe 4 3 q b (b*p-a*q))
    (he : b*p-a*q=1 ∨ b*p-a*q = -1)
    (co : m.Coprime (r*u)) (cr : r.Coprime u) (hu : IsUnit (q:ZMod (r*u))) (t : ℤ) :
    ∃ B A : ℤ, Reached p q (code m (r*u) B A) ∧
      (B:ZMod (r*u))=(r:ZMod (r*u)) ∧
      (r:ZMod m)*(A:ZMod m)+(t:ZMod m)=0 ∧ (A:ZMod u)+(t:ZMod u)=0 := by
  let e := b*p-a*q
  obtain ⟨y,hy⟩ := solve ((b:ZMod (r*u))-(r:ZMod (r*u)))
    ((s:ZMod (r*u))*(q:ZMod (r*u))*(e:ZMod (r*u)))
    (((unit_cast (r*u) hs).mul hu).mul (unit_cast (r*u) he))
  let B := b-y.val*s*q*e
  let A := a-y.val*s*p*e
  have hz : Reached p q (code m (r*u) b a) := ⟨b,a,hb,rfl,hv⟩
  have hp : Reached p q (code m (r*u) B A) := shear h0 hs flat hz hb y.val
  have hBm : (B:ZMod m) = 1 := by simp [B,h0.den,hb]
  have hBr : (B:ZMod (r*u))=(r:ZMod (r*u)) := by
    unfold B
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination -hy
  have hBu : (B:ZMod u)=(r:ZMod u) := by
    have hw := reduce (x:=B) (y:=(r:ℤ)) (dvd_mul_left u r)
      (by rw [Int.cast_natCast]; exact hBr)
    rwa [Int.cast_natCast] at hw
  have cmr := co.coprime_dvd_right (dvd_mul_right r u)
  have cmu := co.coprime_dvd_right (dvd_mul_left u r)
  obtain ⟨w,hw⟩ := solve ((r:ZMod m)*(A:ZMod m)+(t:ZMod m))
    ((r:ZMod m)*(f:ZMod m))
    (((ZMod.isUnit_iff_coprime r m).mpr cmr.symm).mul (unit_cast m hf))
  obtain ⟨z,hz'⟩ := solve ((A:ZMod u)+(t:ZMod u))
    ((r:ZMod u)*(f:ZMod u))
    (((ZMod.isUnit_iff_coprime r u).mpr cr).mul (unit_cast u hf))
  obtain ⟨n,hn,hn'⟩ := simultaneous cmu w z
  refine ⟨B,A-n*f*B,vertical co h0 hs hf flat flat' hBm hp n,hBr,?_,?_⟩
  · push_cast
    rw [hBm,hn]
    linear_combination -hw
  · push_cast
    rw [hBu,hn']
    linear_combination -hz'

theorem obtain_pair (path : Path m P Q) (hm : 3 ≤ m)
    (hr : 0 < r) (hu : 0 < u) (co : m.Coprime (r*u)) (cr : r.Coprime u)
    (hunit : IsUnit ((Q 0:ℤ):ZMod (r*u))) {j : ℕ} (hj : 2*(m*(r*u)^2)-3 ≤ j) (t : ℤ) :
    ∃ B A : ℤ, (B:ZMod m)=1 ∧ Safe 4 3 (Q j) B (B*P j-A*Q j) ∧
      (B:ZMod (r*u))=(r:ZMod (r*u)) ∧
      (r:ZMod m)*(A:ZMod m)+(t:ZMod m)=0 ∧ (A:ZMod u)+(t:ZMod u)=0 := by
  let _ : Fact (1 < m) := ⟨by omega⟩
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero r := ⟨by omega⟩
  let _ : NeZero u := ⟨by omega⟩
  obtain ⟨a,hseed⟩ := path.origin.nearest hm
  obtain ⟨i,hi,hN,h1,h2⟩ := twice (r:=r*u) path hseed
  obtain ⟨s,hs,hp⟩ := path.sign i
  obtain ⟨f,hf,hp'⟩ := path.sign (i+1)
  rw [hp,path.square] at h1
  rw [hp',path.square (i+1),hp,path.square] at h2
  obtain ⟨v,w,hv,hw,he⟩ := unit_error path hseed hi
  have hui : IsUnit ((Q i:ℤ):ZMod (r*u)) := by
    rw [path.denominator,Int.cast_pow]
    exact hunit.pow _
  obtain ⟨v',w',hz,hzr,hzm,hzu⟩ := rational_target
    (path.base i) hs hf h1 h2 hv hw he co cr hui t
  have hreach : Reached (P j) (Q j) (code m (r*u) v' w') :=
    mem_states.mp (onward path (le_trans hN hj) (mem_states.mpr hz))
  obtain ⟨B,A,hB,hcode,hsafe⟩ := hreach
  simp only [code,Prod.mk.injEq] at hcode
  exact ⟨B,A,hB,hsafe,hcode.2.1.trans hzr,by rw [hcode.1]; exact hzm,
    by rw [reduce (dvd_mul_left u r) hcode.2.2]; exact hzu⟩

end Seven.Lift.Scale
