import Seven.States

namespace Seven.Lift.Scale

variable {m r : ℕ} {p q b a s : ℤ} {P Q : ℕ → ℤ}

theorem simultaneous [NeZero m] [NeZero r] (co : m.Coprime r)
    (x : ZMod m) (y : ZMod r) :
    ∃ n : ℕ, (n:ZMod m) = x ∧ (n:ZMod r) = y := by
  let z := (ZMod.chineseRemainder co).symm (x,y)
  have he : ZMod.chineseRemainder co z = (x,y) :=
    (ZMod.chineseRemainder co).apply_symm_apply _
  rw [← ZMod.natCast_zmod_val z, map_natCast] at he
  exact ⟨z.val,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- At a plateau every reflected residue can be used at the old level.
Iterating the shear adds the same multiple each time, since e is unchanged. -/
theorem shear [NeZero m] [NeZero r] (h0 : Base m p q) (hs : s=1 ∨ s = -1)
    (flat : states m r p q = states m r (p*q+s) (q^2))
    (hz : Reached p q (code m r b a)) (hb : (b:ZMod m)=1) (n : ℕ) :
    let e := b*p-a*q
    Reached p q (code m r (b-n*s*q*e) (a-n*s*p*e)) := by
  let e := b*p-a*q
  dsimp only
  induction n with
  | zero => simpa
  | succ n ih =>
    have hb' : ((b-n*s*q*e:ℤ):ZMod m)=1 := by simp [h0.den,hb]
    have ht := ih.reflChild h0 hs hb'
    dsimp only at ht
    change Reached (p*q+s) (q^2) (code m r
      (b-n*s*q*e-s*q*((b-n*s*q*e)*p-(a-n*s*p*e)*q))
      (a-n*s*p*e-s*p*((b-n*s*q*e)*p-(a-n*s*p*e)*q))) at ht
    rw [show (b-n*s*q*e)*p-(a-n*s*p*e)*q=e by unfold e; ring] at ht
    rw [← mem_states,flat,mem_states]
    push_cast
    rw [show b-(n+1:ℤ)*s*q*(b*p-a*q)=b-n*s*q*e-s*q*e by unfold e; ring,
        show a-(n+1:ℤ)*s*p*(b*p-a*q)=a-n*s*p*e-s*p*e by unfold e; ring]
    exact ht

theorem unit_error (path : Path m P Q)
    (h : Safe 4 3 (Q 0) 1 (1*P 0-a*Q 0)) {i : ℕ} (hi : 1 ≤ i) :
    ∃ v w : ℤ, (v:ZMod m)=1 ∧ Safe 4 3 (Q i) v (v*P i-w*Q i) ∧
      (v*P i-w*Q i=1 ∨ v*P i-w*Q i = -1) := by
  cases i with
  | zero => omega
  | succ j =>
    obtain ⟨s,hs,hp⟩ := path.sign j
    have h0 := path.base j
    let e := 1*P j-a*Q j
    refine ⟨1-s*Q j*e,a-s*P j*e,by simp [h0.den],?_,?_⟩
    · rw [hp,path.square]
      exact mirror (keep path h j) h0.large hs
    · rw [hp,path.square]
      rcases hs with rfl | rfl
      · left; unfold e; ring
      · right; unfold e; ring

theorem solve {n : ℕ} (x u : ZMod n) (hu : IsUnit u) :
    ∃ y : ZMod n, y*u = x := by
  have hi : (↑hu.unit⁻¹:ZMod n)*u = 1 := by
    simpa only [IsUnit.unit_spec] using Units.inv_mul hu.unit
  exact ⟨x*(↑hu.unit⁻¹:ZMod n),by rw [mul_assoc,hi,mul_one]⟩

/-- The residue step chooses b' divisible by r, and r*a'+t*b' divisible by m. -/
theorem target [NeZero m] [NeZero r] (h0 : Base m p q) (hs : s=1 ∨ s = -1)
    (flat : states m r p q = states m r (p*q+s) (q^2))
    (hb : (b:ZMod m)=1) (hv : Safe 4 3 q b (b*p-a*q))
    (he : b*p-a*q=1 ∨ b*p-a*q = -1)
    (co : m.Coprime r) (hu : IsUnit (q:ZMod r)) (t : ℤ) :
    ∃ v w : ℤ, Reached p q (code m r v w) ∧
      (v:ZMod r) = 0 ∧ (r:ZMod m)*(w:ZMod m)+(t:ZMod m)=0 := by
  let e := b*p-a*q
  have hvr := (ZMod.isUnit_iff_coprime r m).mpr co.symm
  obtain ⟨x,hx⟩ := solve ((r:ZMod m)*(a:ZMod m)+(t:ZMod m))
    ((r:ZMod m)*(s:ZMod m)*(p:ZMod m)*(e:ZMod m))
    (((hvr.mul (unit_cast m hs)).mul h0.num).mul (unit_cast m he))
  obtain ⟨y,hy⟩ := solve (b:ZMod r) ((s:ZMod r)*(q:ZMod r)*(e:ZMod r))
    (((unit_cast r hs).mul hu).mul (unit_cast r he))
  obtain ⟨n,hn,hn'⟩ := simultaneous co x y
  have hz : Reached p q (code m r b a) := ⟨b,a,hb,rfl,hv⟩
  refine ⟨b-n*s*q*e,a-n*s*p*e,shear h0 hs flat hz hb n,?_,?_⟩
  · push_cast
    rw [hn']
    linear_combination -hy
  · push_cast
    rw [hn]
    linear_combination -hx

end Seven.Lift.Scale
