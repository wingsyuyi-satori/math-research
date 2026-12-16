module

public import Mathlib.Data.Int.NatPrime
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The primitive first column process

Right multiplication by [[x,t],[1,0]] sends (c,d) to (x c + d,t c).
The two-step alternative is forced exactly when the first new column
is divisible by p^(e+1).
-/
namespace PaperII.Columns

structure Block where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def idBlock : Block := ⟨1,0,0,1⟩

def Block.push (g : Block) (t x : ℤ) : Block :=
  ⟨g.a*x+g.b,g.a*t,g.c*x+g.d,g.c*t⟩

def Block.scale (g : Block) (q : ℤ) : Block :=
  ⟨q*g.a,q*g.b,q*g.c,q*g.d⟩

def Block.det (g : Block) := g.a*g.d-g.b*g.c

def Divides (q : ℤ) (g : Block) := q ∣ g.a ∧ q ∣ g.b ∧ q ∣ g.c ∧ q ∣ g.d

def Exact (p : ℤ) (r : ℕ) (x : ℤ) : Prop := p^r ∣ x ∧ ¬p^(r+1) ∣ x

structure Good (p : ℤ) (h : ℕ) (g : Block) : Prop where
  first : ¬ (p ∣ g.a ∧ p ∣ g.c)
  height : Exact p h g.det

def Hit (p : ℤ) (r : ℕ) (g : Block) (x : ℤ) : Prop :=
  p^r ∣ g.a*x+g.b ∧ p^r ∣ g.c*x+g.d

variable {p t x : ℤ} {e h m r : ℕ} {g : Block}

theorem initial (hp : Prime p) : Good p 0 idBlock := by
  have h : ¬ p ∣ (1:ℤ) := fun h => hp.not_isUnit (isUnit_of_dvd_one h)
  exact ⟨fun h' => h h'.1,by simp [Exact,idBlock,Block.det,h]⟩

theorem det_push (g : Block) (t x : ℤ) : (g.push t x).det = -(g.det*t) := by
  simp only [Block.push,Block.det]
  ring

theorem det_scale (g : Block) (q : ℤ) : (g.scale q).det = q^2*g.det := by
  simp only [Block.scale,Block.det]
  ring

theorem push_scale (g : Block) (q t x : ℤ) : (g.scale q).push t x = (g.push t x).scale q := by
  simp only [Block.scale,Block.push,Block.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem divided {x y : ℤ} (hp : p ≠ 0) (r h : ℕ) (he : x = p^r*y) :
    p^(r+h) ∣ x ↔ p^h ∣ y := by
  rw [he,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ hp)]

theorem Exact.mul {a c : ℤ} (hp : Prime p) (ha : Exact p h a) (hc : Exact p e c) :
    Exact p (h+e) (a*c) := by
  obtain ⟨x,hx⟩ := ha.1
  obtain ⟨y,hy⟩ := hc.1
  have hl : ¬ p ∣ x := by simpa only [pow_one] using mt (divided hp.ne_zero h 1 hx).mpr ha.2
  have hr : ¬ p ∣ y := by simpa only [pow_one] using mt (divided hp.ne_zero e 1 hy).mpr hc.2
  have he : a*c = p^(h+e)*(x*y) := by rw [hx,hy,pow_add]; ring
  refine ⟨⟨_,he⟩,?_⟩
  rw [divided hp.ne_zero (h+e) 1 he,pow_one]
  exact fun h => (hp.dvd_or_dvd h).elim hl hr

theorem Exact.neg {a : ℤ} (ha : Exact p h a) : Exact p h (-a) := by
  simpa only [Exact,dvd_neg] using ha

theorem push_exact (hp : Prime p) (ht : Exact p e t) (he : Exact p h g.det) (x : ℤ) :
    Exact p (h+e) (g.push t x).det := by
  rw [det_push]
  exact (Exact.mul hp he ht).neg

theorem extract (hp : Prime p) (hd : Divides (p^r) g)
    (hc : ¬(p^(r+1) ∣ g.a ∧ p^(r+1) ∣ g.c))
    (he : Exact p (2*r+h) g.det) :
    ∃ w, g = w.scale (p^r) ∧ Good p h w := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc'⟩,⟨d,hd'⟩⟩ := hd
  let w : Block := ⟨a,b,c,d⟩
  have hw : g = w.scale (p^r) := by
    cases g
    simp only [Block.scale,w,Block.mk.injEq]
    exact ⟨ha,hb,hc',hd'⟩
  have hdet : g.det = p^(2*r)*w.det := by
    rw [hw,det_scale,mul_comm 2 r,pow_mul]
  refine ⟨w,hw,?_,(divided hp.ne_zero _ _ hdet).mp he.1,?_⟩
  · rw [divided hp.ne_zero r 1 ha,divided hp.ne_zero r 1 hc',pow_one] at hc
    exact hc
  exact mt (divided hp.ne_zero (2*r) (h+1) hdet).mpr
    (by rw [← Nat.add_assoc]; exact he.2)

theorem Hit.mono (hx : Hit p m g x) (hr : r ≤ m) : Hit p r g x :=
  ⟨(pow_dvd_pow _ hr).trans hx.1,(pow_dvd_pow _ hr).trans hx.2⟩

theorem Hit.height (hx : Hit p r g x) (hg : Good p h g) : r ≤ h := by
  have hd : p^r ∣ g.det := by
    have he : g.det = g.a*(g.c*x+g.d)-g.c*(g.a*x+g.b) := by unfold Block.det; ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hx.2 _) (dvd_mul_of_dvd_right hx.1 _)
  exact le_of_not_gt fun ht => hg.height.2 ((pow_dvd_pow _ ht).trans hd)

theorem ordinary (hp : Prime p) (ht : Exact p e t) (hg : Good p h g)
    (hr : r ≤ e) (hx : Hit p r g x) (hn : ¬Hit p (r+1) g x) :
    ∃ w, g.push t x = w.scale (p^r) ∧ Good p (h+e-2*r) w := by
  have hd := (pow_dvd_pow _ hr).trans ht.1
  have hh := hx.height hg
  have hdet := push_exact hp ht hg.height x
  refine extract (g := g.push t x) (r := r) hp ?_ hn ?_
  · exact ⟨hx.1,dvd_mul_of_dvd_right hd _,hx.2,dvd_mul_of_dvd_right hd _⟩
  · rw [show 2*r+(h+e-2*r) = h+e by omega]
    exact hdet

theorem unit_factor (hp : Prime p) (ht : Exact p e t) {z : ℤ}
    (hz : p^(e+1) ∣ z*t) : p ∣ z := by
  obtain ⟨u,hu⟩ := ht.1
  have hn : ¬p ∣ u := by
    simpa only [pow_one] using mt (divided hp.ne_zero e 1 hu).mpr ht.2
  have h : z*t = p^e*(z*u) := by rw [hu]; ring
  rw [divided hp.ne_zero _ _ h,pow_one] at hz
  exact (hp.dvd_or_dvd hz).resolve_right hn

theorem exceptional (hp : Prime p) (ht : Exact p e t) (hg : Good p h g)
    (hx : Hit p (e+1) g x) (y : ℤ) :
    ∃ w, (g.push t x).push t y = w.scale (p^e) ∧ Good p h w := by
  have h' := hx.mono (Nat.le_succ _)
  have hd : Divides (p^e) ((g.push t x).push t y) :=
    ⟨dvd_add (dvd_mul_of_dvd_left h'.1 _) (dvd_mul_of_dvd_right ht.1 _),
     dvd_mul_of_dvd_right ht.1 _,
     dvd_add (dvd_mul_of_dvd_left h'.2 _) (dvd_mul_of_dvd_right ht.1 _),
     dvd_mul_of_dvd_right ht.1 _⟩
  refine extract hp hd ?_ ?_
  · rintro ⟨ha,hc⟩
    exact hg.first ⟨unit_factor hp ht ((dvd_add_right (dvd_mul_of_dvd_left hx.1 y)).mp ha),
      unit_factor hp ht ((dvd_add_right (dvd_mul_of_dvd_left hx.2 y)).mp hc)⟩
  rw [show 2*e+h = h+e+e by omega]
  exact push_exact hp ht (push_exact hp ht hg.height x) y

theorem unfinished (hp : Prime p) (ht : Exact p e t) (hg : Good p h g)
    (hx : Hit p (e+1) g x) (he : h+e = 2*m) : ¬Divides (p^m) (g.push t x) := by
  have h' := hx.height hg
  have hd : p^(e+1) ∣ p^m := pow_dvd_pow _ (by omega)
  intro hD
  exact hg.first ⟨unit_factor hp ht (hd.trans hD.2.1),unit_factor hp ht (hd.trans hD.2.2.2)⟩

end PaperII.Columns
