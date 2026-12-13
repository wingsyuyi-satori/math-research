module

public import LUPlus.Continuant.Examples

@[expose] public section

/-!
# Denominator thirteen

The table contains all reduced positive numerators at most 49 for t = 13.
The statements below certify the upper witnesses. Minimality uses the finite
exclusions explained in the manuscript and checked by scripts/table13.py.
-/

namespace LU.Continuant

def rows13 : List (ℕ × ℕ × List ℤ) := [
  (1, 2, [-13,1]),
  (2, 3, [-6,1,78]),
  (3, 3, [-4,1,52]),
  (4, 3, [-3,1,39]),
  (5, 5, [-213,-3,1,-19,5707]),
  (6, 3, [-2,1,26]),
  (7, 3, [-2,1,-26]),
  (8, 5, [-4,-2,1,-5,-325]),
  (9, 5, [39,-1,1,3,-13]),
  (10, 5, [-1,-1,1,-3,130]),
  (11, 5, [78,-1,1,6,-13]),
  (12, 3, [-1,1,13]),
  (14, 3, [-1,1,-13]),
  (15, 5, [13,-1,1,-13,1]),
  (16, 5, [-52,-1,1,-4,-13]),
  (17, 5, [3,-1,1,29,13]),
  (18, 7, [-2,3,-1,1,-128,-5,-13]),
  (19, 5, [-26,-1,1,-2,-13]),
  (20, 5, [26,-1,1,-2,13]),
  (21, 5, [2,-1,1,-6,39]),
  (22, 7, [117,4,-1,1,-2,8,-26]),
  (23, 7, [1976,1,-1,1,2,-5,-91]),
  (24, 5, [1,-1,1,3,-26]),
  (25, 5, [-13,-1,1,-1,-13]),
  (27, 5, [13,-1,1,-1,13]),
  (28, 7, [507,1,-1,1,-3,-1,13273]),
  (29, 9, [6227,11,1,-1,1,-2,-4,-4,1170]),
  (30, 7, [-130,1,-1,1,-2,3,13]),
  (31, 9, [1677,-18,1,-1,1,-2,1,156,-68]),
  (32, 9, [34,-13,1,1,1,-1,1,-1,-3237]),
  (33, 9, [13,-2,8,1,-1,1,-1,-6,-52]),
  (34, 5, [1,-1,1,-1,-104]),
  (35, 7, [299,1,-1,1,-1,4,-52]),
  (36, 7, [-2,1,-1,1,-1,-19,-104]),
  (37, 9, [-65,-4,1,-1,1,-1,2,-7,-13]),
  (38, 11, [11336,1,-1,1,-1,1,2,-2,1,-27,-13]),
  (40, 11, [-1457,1,-1,1,-1,1,-3,1,-1,-1118,-2857]),
  (41, 11, [-29198,2,-1,1,-1,1,-1,3,104,1,-54]),
  (42, 9, [-13,-1,1,-1,1,-1,1,13,94]),
  (43, 13, [-33215,-513,1,-1,1,-1,1,-1,2,2,-491,7,247]),
  (44, 13, [108459,-97,1,-1,1,-1,1,-1,1,2,8541,4,36]),
  (45, 15, [151347872,-8511,-1,1,-1,1,-1,1,-1,2,-5,1,-214182,-2,-36686]),
  (46, 15, [2877621,-1560,-9,1,-1,1,-1,1,-1,1,-1,160,-15782,-2,-4030]),
  (47, 15, [-175913855,1,-1,1,-1,1,-1,1,-1,1,14,-48,2,746,-13]),
  (48, 17, [-13,172,-19,-1,1,-1,1,-1,1,-1,1,-1,1,-3,-104,191190,-13]),
  (49, 19, [-60892,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,-10,-7,-47973,-3,67,-195])]

def validRow (r : ℕ × ℕ × List ℤ) : Bool :=
  r.2.2.length == r.2.1 && (r.2.2.all fun n => n != 0) &&
    D (r.1 / 13 : ℚ) r.2.2 == 0

theorem full_range13 :
    rows13.map Prod.fst = (List.range 50).filter (fun s => s % 13 != 0) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem verified13 : rows13.all validRow = true := by
  decide +kernel

theorem roots13 (s d : ℕ) (ns : List ℤ) (hr : (s,d,ns) ∈ rows13)
    (u : ℂ) (hu : u^2 = -((s : ℂ)/13)) :
    Nonzero ns ∧ ns.length = d ∧ (K ns).natDegree = d ∧
    (K ns).eval₂ (Int.castRingHom ℂ) u = 0 := by
  have h := (List.all_eq_true.mp verified13) _ hr
  simp only [validRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨hl,hn⟩,he⟩ := h
  refine ⟨hn,hl,(K_degree hn).trans hl,?_⟩
  have hp := eval_pair (s/13 : ℚ) u (by simpa using hu) ns (ns.length/2)
  by_cases hk : ns.length % 2 = 0
  · simpa [he] using (hp.1 (by omega)).1
  · simpa [he] using (hp.2 (by omega)).1

theorem printed33 :
    D (33/13) [13,-2,9,1,-1,1,-1,-6,-52] = 4225 ∧
    D (33/13) [13,-2,8,1,-1,1,-1,-6,-52] = 0 := by
  decide +kernel

end LU.Continuant
