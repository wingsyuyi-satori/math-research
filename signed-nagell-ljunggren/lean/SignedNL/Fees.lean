import SignedNL.Metrics

/-! The archimedean and scalar terms in reciprocal coordinates.
A cell is ordered by increasing reciprocal frequency. -/
namespace SignedNL
open Real
noncomputable section

structure Cell where
  l : ℝ
  h : ℝ
  b : ℝ

def Profile.cells : Profile → List Cell
  | .X => [⟨1/4,1,2⟩]
  | .P => [⟨5/22,5/21,1⟩,⟨5/21,5/9,2⟩,⟨5/9,1,1⟩]

namespace Cell
def F (x : ℝ) := x*log x

def diagonal (G : ℝ) (i : Cell) :=
  i.b^2 * (F i.h - F i.l - F (i.h-i.l) - (i.h-i.l)*G)/2

def cross (i j : Cell) :=
  if i.h ≤ j.l then
    i.b*j.b * (F (j.h-i.l) - F (j.l-i.l) - F (j.h-i.h) + F (j.l-i.h))/2
  else 0

def reflection (i j : Cell) :=
  i.b*j.b * (F (i.h+j.h) - F (i.h+j.l) - F (i.l+j.h) + F (i.l+j.l))/4

def contact (r : ℝ) (i j : Cell) :=
  i.b*j.b * max 0 (min i.h (j.h/r) - max i.l (j.l/r))

def pairs (f : Cell → Cell → ℝ) (cs : List Cell) : ℝ :=
  (cs.map fun i => (cs.map (f i)).sum).sum
end Cell

namespace Profile

def same (a : Profile) (G : ℝ) :=
  (a.cells.map (Cell.diagonal G)).sum - Cell.pairs Cell.cross a.cells
def reflect (a : Profile) := Cell.pairs Cell.reflection a.cells
def contacts (a : Profile) :=
  log 2 * Cell.pairs (Cell.contact 2) a.cells +
  log 3 * Cell.pairs (Cell.contact 3) a.cells +
  log 2 * Cell.pairs (Cell.contact 4) a.cells

def cost (a : Profile) (G : ℝ) :=
  (a.same G + a.reflect + a.contacts)/(2*a.mass)

theorem mass_cells (a : Profile) :
    (a.cells.map (fun i => i.b*(i.h-i.l))).sum = a.mass ∧
    (a.cells.map (fun i => if i.b=2 then i.h-i.l else 0)).sum / a.mass = a.W := by
  cases a <;> norm_num [cells,mass,W]

theorem no_contacts (a : Profile) {r : ℝ} (hr : 5 ≤ r) :
    Cell.pairs (Cell.contact r) a.cells = 0 := by
  have hr' : 0 < r := by linarith
  have h (i j : Cell) (hi : (1:ℝ)/5 ≤ i.l) (hj : j.h ≤ 1) :
      Cell.contact r i j = 0 := by
    have hh : j.h / r ≤ 1/5 := (div_le_iff₀ hr').mpr (by linarith)
    have e : min i.h (j.h/r) ≤ max i.l (j.l/r) :=
      (min_le_right _ _).trans ((hh.trans hi).trans (le_max_left _ _))
    rw [Cell.contact,max_eq_left (sub_nonpos.mpr e),mul_zero]
  have bound : ∀ i ∈ a.cells, (1:ℝ)/5 ≤ i.l ∧ i.h ≤ 1 := by
    cases a <;> norm_num [cells]
  unfold Cell.pairs
  have hi (i : Cell) (hi' : i ∈ a.cells) :
      (a.cells.map (Cell.contact r i)).sum = 0 := by
    suffices he : a.cells.map (Cell.contact r i) = a.cells.map (fun _ => (0:ℝ)) by simp [he]
    exact List.map_congr_left (fun j hj => h i j (bound i hi').1 (bound j hj).2)
  suffices he : a.cells.map (fun i => (a.cells.map (Cell.contact r i)).sum) =
      a.cells.map (fun _ => (0:ℝ)) by simp [he]
  exact List.map_congr_left hi

end Profile
end
end SignedNL
