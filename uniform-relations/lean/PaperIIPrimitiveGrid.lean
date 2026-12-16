module

public import PaperIIHit
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-! A primitive direction, a positive content and one quotient label. -/
namespace PaperII.Grid
open Columns Finset
noncomputable section

abbrev V := ℤ × ℤ

def width (v : V) := max v.1.natAbs v.2.natAbs
def content (X : Block) := Int.gcd X.a X.c
def direction (X : Block) : V := (X.a / content X, X.c / content X)
def level (X : Block) := width (direction X)

structure Regular (L : ℕ) (D : ℤ) (X : Block) : Prop where
  det : X.det = D
  a : X.a.natAbs ≤ L
  b : X.b.natAbs ≤ L
  c : X.c.natAbs ≤ L
  d : X.d.natAbs ≤ L

structure Data (L : ℕ) (X : Block) : Prop where
  nonzero : 0 < content X
  x : X.a = (content X:ℤ)*(direction X).1
  y : X.c = (content X:ℤ)*(direction X).2
  prim : IsCoprime (direction X).1 (direction X).2
  pos : 0 < level X
  le : content X*level X ≤ L

variable {L l : ℕ} {D : ℤ} {X Y : Block} {v : V}

theorem regular_data (hd : D ≠ 0) (h : Regular L D X) : Data L X := by
  have hn : X.a ≠ 0 ∨ X.c ≠ 0 := by
    by_contra! hn
    exact hd (by rw [← h.det,Block.det,hn.1,hn.2]; ring)
  have hc : 0 < content X := hn.elim (fun ha => Int.gcd_pos_of_ne_zero_left X.c ha)
    (Int.gcd_pos_of_ne_zero_right X.a)
  have hx : X.a = (content X:ℤ)*(direction X).1 :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
  have hy : X.c = (content X:ℤ)*(direction X).2 :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have he : IsCoprime (direction X).1 (direction X).2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left hc
    rw [mul_one]
    calc
      _ = ((content X:ℤ)*(direction X).1).gcd ((content X:ℤ)*(direction X).2) := by
        rw [Int.gcd_mul_left,Int.natAbs_natCast]
      _ = content X := by rw [← hx,← hy]; rfl
  have ha : X.a.natAbs = content X*(direction X).1.natAbs := by
    exact (congrArg Int.natAbs hx).trans (by rw [Int.natAbs_mul,Int.natAbs_natCast])
  have hb : X.c.natAbs = content X*(direction X).2.natAbs := by
    exact (congrArg Int.natAbs hy).trans (by rw [Int.natAbs_mul,Int.natAbs_natCast])
  refine ⟨hc,hx,hy,he,?_,?_⟩
  · by_contra! hn'
    unfold level width at hn'
    have h1 : (direction X).1.natAbs = 0 := by omega
    have h2 : (direction X).2.natAbs = 0 := by omega
    rw [h1,mul_zero] at ha
    rw [h2,mul_zero] at hb
    omega
  unfold level width
  rcases le_total (direction X).2.natAbs (direction X).1.natAbs with h1|h1
  · rw [max_eq_left h1,← ha]; exact h.a
  rw [max_eq_right h1,← hb]; exact h.c

theorem Data.range (h : Data L X) : 1 ≤ level X ∧ level X ≤ L := by
  exact ⟨h.pos,(Nat.le_mul_of_pos_left _ h.nonzero).trans h.le⟩

theorem parallel {x y u v : ℤ} (hc : IsCoprime x y) (h : x*v = y*u) :
    ∃ k, u = k*x ∧ v = k*y := by
  obtain ⟨a,b,he⟩ := hc
  refine ⟨a*u+b*v,?_,?_⟩
  · nlinarith [congrArg (· * u) he,congrArg (b * ·) h]
  nlinarith [congrArg (· * v) he,congrArg (a * ·) h]

theorem gap {a b : ℤ} (hl : 0 < l) (h : a/l = b/l) : (a-b).natAbs < l := by
  have hl' : (0:ℤ) < l := by exact_mod_cast hl
  have h1 := Int.emod_nonneg a hl'.ne'
  have h2 := Int.emod_nonneg b hl'.ne'
  have h3 := Int.emod_lt_of_pos a hl'
  have h4 := Int.emod_lt_of_pos b hl'
  have ha := Int.emod_add_mul_ediv a (l:ℤ)
  have hb := Int.emod_add_mul_ediv b (l:ℤ)
  rw [h] at ha
  omega

def coord (v : V) (X : Block) := if v.2.natAbs ≤ v.1.natAbs then X.b else X.d
def bucket (L : ℕ) (v : V) (X : Block) : ℕ := ((coord v X+L)/width v : ℤ).toNat

theorem coordinates (h : Regular L D X) (v : V) : (coord v X).natAbs ≤ L := by
  unfold coord
  split
  · exact h.b
  exact h.d

theorem value_bucket (h : Regular L D X) (hv : 0 < width v) :
    (bucket L v X:ℤ) = (coord v X+L)/width v := by
  have he := coordinates h v
  unfold bucket
  exact Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))

theorem upper_bucket (h : Regular L D X) (hv : 0 < width v) :
    bucket L v X ≤ 2*L / width v := by
  have he := coordinates h v
  have hl : (0:ℤ) < width v := by omega
  have hc : (bucket L v X:ℤ) ≤ (↑(2*L:ℕ):ℤ)/width v := by
    rw [value_bucket h hv]
    rw [Int.le_ediv_iff_mul_le hl]
    exact (Int.ediv_mul_le _ hl.ne').trans (by omega)
  exact_mod_cast hc

end
end PaperII.Grid
