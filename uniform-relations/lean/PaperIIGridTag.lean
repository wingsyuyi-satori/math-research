module

public import PaperIIPrimitiveGrid
public import Mathlib.Tactic.GCongr

@[expose] public section
/-! A sharp elementary grid count at fixed primitive height. -/
namespace PaperII.Grid
open Columns Finset
noncomputable section
variable {X Y : Block} {D : ℤ} {L l : ℕ} {v : V}

theorem tag_unique (hd : D ≠ 0) (hX : Regular L D X) (hY : Regular L D Y)
    (hx : direction X = v) (hy : direction Y = v)
    (hc : content X = content Y) (hh : bucket L v X = bucket L v Y) : X = Y := by
  have px := regular_data hd hX
  have py := regular_data hd hY
  have hl : 0 < width v := hx ▸ px.pos
  have h1 : X.a = Y.a := by rw [px.x,py.x,hc,hx,hy]
  have h2 : X.c = Y.c := by rw [px.y,py.y,hc,hx,hy]
  have hde : v.1*(X.d-Y.d) = v.2*(X.b-Y.b) := by
    apply mul_left_cancel₀ (show (content X:ℤ) ≠ 0 by exact_mod_cast px.nonzero.ne')
    rw [← mul_assoc,← mul_assoc,← hx,← px.x,← px.y]
    have hx' := hX.det
    have hy' := hY.det
    rw [Block.det] at hx' hy'
    rw [← h1,← h2] at hy'
    linarith
  have hab := px.prim
  rw [hx] at hab
  obtain ⟨k,hb,hd'⟩ := parallel hab hde
  have hgap : (coord v X-coord v Y).natAbs < width v := by
    have h : (coord v X+L)/(width v:ℤ) = (coord v Y+L)/(width v:ℤ) := by
      rw [← value_bucket hX hl,← value_bucket hY hl,hh]
    simpa using gap hl h
  have he : (coord v X-coord v Y).natAbs = k.natAbs*width v := by
    unfold coord width
    split_ifs with h
    · rw [hb,Int.natAbs_mul,max_eq_left h]
    rw [hd',Int.natAbs_mul,max_eq_right (le_of_not_ge h)]
  rw [he] at hgap
  have hz : k = 0 := by
    by_contra h
    exact hgap.not_ge (Nat.le_mul_of_pos_left _ (by omega))
  rw [hz,zero_mul,sub_eq_zero] at hb hd'
  cases X
  cases Y
  exact Block.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨h1,hb,h2,hd'⟩

def shell (l : ℕ) : Finset V :=
  ({-(l:ℤ),(l:ℤ)} ×ˢ Icc (-(l:ℤ)) l) ∪ (Ioo (-(l:ℤ)) l ×ˢ {-(l:ℤ),(l:ℤ)})

theorem mem_shell (hv : width v = l) : v ∈ shell l := by
  rw [shell,mem_union,mem_product,mem_product,mem_Icc,mem_Ioo]
  simp only [mem_insert,mem_singleton]
  unfold width at hv
  omega

theorem card_shell (hl : 0 < l) : #(shell l) ≤ 8*l := by
  rw [shell]
  apply (card_union_le _ _).trans
  rw [card_product,card_product,Int.card_Icc,Int.card_Ioo,card_insert_of_notMem,card_singleton]
  · omega
  simp
  omega

def tag (L : ℕ) (X : Block) := (direction X,content X,bucket L (direction X) X)

def shelf (L l : ℕ) := shell l ×ˢ (Icc 1 (L/l) ×ˢ range (2*L/l+1))

theorem in_shelf (hd : D ≠ 0) (hX : Regular L D X) (he : level X = l) :
    tag L X ∈ shelf L l := by
  obtain rfl := he
  have hp := regular_data hd hX
  exact mem_product.mpr ⟨mem_shell rfl,mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp.nonzero,(Nat.le_div_iff_mul_le hp.pos).mpr hp.le⟩,
     mem_range.mpr (Nat.lt_succ_of_le (upper_bucket hX hp.pos))⟩⟩

theorem card_shelf (hl : 0 < l) (hl' : l ≤ L) : l*#(shelf L l) ≤ 24*L^2 := by
  rw [shelf,card_product,card_product,Nat.card_Icc,card_range,Nat.add_sub_cancel]
  have h1 := Nat.div_mul_le_self L l
  have h2 := Nat.div_mul_le_self (2*L) l
  calc
    _ ≤ l*(8*l*(L/l*(2*L/l+1))) := by gcongr; exact card_shell hl
    _ = 8*(L/l*l)*((2*L/l+1)*l) := by ring
    _ ≤ 8*L*(3*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by rw [Nat.succ_mul]; omega)
    _ = _ := by ring

theorem tag_inj (hd : D ≠ 0) (hX : Regular L D X) (hY : Regular L D Y)
    (h : tag L X = tag L Y) : X = Y := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  obtain ⟨hc,hb⟩ := Prod.mk.inj h2
  exact tag_unique hd hX hY rfl h1.symm hc (by simpa only [← h1] using hb)

end
end PaperII.Grid
