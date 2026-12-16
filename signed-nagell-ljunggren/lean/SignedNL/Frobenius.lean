import SignedNL.Quadratic

/-! The fifth-power congruence is checked in the full rank-four
integral ring, including its nonreduced quotient at five. -/
namespace SignedNL.Frame
variable {O : Type} [CommRing O] (P : Frame O)

private def scalar (v : O) : Prop := ∃ (r : ℤ) (t : O), v^5 = (r:O) + 5*t

private theorem scalar_add {v w : O} (hv : scalar v) (hw : scalar w) :
    scalar (v+w) := by
  obtain ⟨r,t,ht⟩ := hv
  obtain ⟨s,u,hu⟩ := hw
  refine ⟨r+s,t+u+v^4*w+2*v^3*w^2+2*v^2*w^3+v*w^4,?_⟩
  push_cast
  linear_combination ht + hu

include P in
theorem frobenius (v : O) : ∃ (r : ℤ) (t : O), v^5 = (r:O)+5*t := by
  have elm (a : ℤ) (i : ℕ) : scalar ((a:O)*P.z^i) := by
    refine ⟨a^5,0,?_⟩
    rw [mul_pow,← pow_mul,mul_comm i,pow_mul,fifth]
    simp
  obtain ⟨a,b,c,d,rfl⟩ := P.span v
  have h : scalar (a:O) := by simpa using elm a 0
  have h' : scalar ((b:O)*P.z) := by simpa using elm b 1
  exact scalar_add (scalar_add (scalar_add h h') (elm c 2)) (elm d 3)

private structure Vec where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def val (z : O) (v : Vec) := block z v.a v.b v.c v.d

private def rotate (v : Vec) : Vec := ⟨-v.d,v.a-v.d,v.b-v.d,v.c-v.d⟩
private def step (v : Vec) : Vec :=
  let s := rotate (rotate v)
  let t := rotate s
  ⟨-s.a-t.a,-s.b-t.b,-s.c-t.c,-s.d-t.d⟩

private def golden : ℕ → Vec
  | 0 => ⟨1,0,0,0⟩
  | j+1 => step (golden j)

private def rep : ℕ → ℕ → Vec
  | 0,j => golden j
  | i+1,j => rotate (rep i j)

private theorem rotate_val (v : Vec) :
    val P.z (rotate v) = P.z * val P.z v := by
  simp only [val,block,rotate]
  push_cast
  linear_combination -(v.d:O)*P.eq_zero

private theorem step_val (v : Vec) : val P.z (step v) = P.φ * val P.z v := by
  have eq (s t : Vec) :
      val P.z ⟨-s.a-t.a,-s.b-t.b,-s.c-t.c,-s.d-t.d⟩ =
        -val P.z s - val P.z t := by
    simp only [val, block]
    push_cast
    ring
  unfold step
  simp only [eq,rotate_val,φ]
  ring

private theorem golden_val (j : ℕ) : val P.z (golden j) = P.φ^j := by
  induction j with
  | zero => simp [golden,val,block]
  | succ j ih => rw [golden,step_val,ih,pow_succ']

private theorem rep_val (i j : ℕ) : val P.z (rep i j) = P.z^i * P.φ^j := by
  induction i with
  | zero => rw [rep,golden_val,pow_zero,one_mul]
  | succ i ih => rw [rep,rotate_val,ih,pow_succ',mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem enum : ∀ i j r : Fin 5,
    (-1:ℤ) ≡ (r.val:ℤ)*(rep i.val j.val).b [ZMOD 5] →
    (0:ℤ) ≡ (r.val:ℤ)*(rep i.val j.val).c [ZMOD 5] →
    (0:ℤ) ≡ (r.val:ℤ)*(rep i.val j.val).d [ZMOD 5] →
    (i.val=1 ∧ j.val=0) ∨ (i.val=3 ∧ j.val=1) := by
  decide +kernel

theorem classify {x : ℤ} {i j : ℕ} {v : O} (hi : i < 5) (hj : j < 5)
    (h : (x:O)-P.z = P.z^i*P.φ^j*v^5) :
    (i=1 ∧ j=0) ∨ (i=3 ∧ j=1) := by
  obtain ⟨r,t,ht⟩ := P.frobenius v
  obtain ⟨a,b,c,d,he⟩ := P.span (P.z^i*P.φ^j*t)
  let u := rep i j
  have hv : val P.z u = P.z^i * P.φ^j := P.rep_val i j
  have eq : block P.z x (-1) 0 0 =
      block P.z (r*u.a+5*a) (r*u.b+5*b) (r*u.c+5*c) (r*u.d+5*d) := by
    rw [ht, mul_add, mul_left_comm _ (5:O) t, he, ← hv] at h
    simp only [val,block] at h ⊢
    push_cast
    linear_combination h
  obtain ⟨_,hb,hc,hd⟩ := P.coord_eq eq
  let k : Fin 5 := ⟨Check.res 5 r,Check.res_lt (by decide) _⟩
  have hk : r ≡ (k.val:ℤ) [ZMOD 5] := Check.res_congr (m:=5) (by decide) r
  have conv {A B C : ℤ} (hc' : A = r*B+5*C) : A ≡ (k.val:ℤ)*B [ZMOD 5] := by
    apply Int.ModEq.trans _ (hk.mul_right B)
    unfold Int.ModEq
    omega
  exact enum ⟨i,hi⟩ ⟨j,hj⟩ k (conv hb) (conv hc) (conv hd)

end SignedNL.Frame
