module

public import LUPlus.Continuant.Interval

@[expose] public section

/-!
# Explicit examples for the generalized Chebyshev tests

The eleven integers at 41/13 certify a root at degree eleven.
A separate list of length fifteen gives the stronger matrix closure.
All checks use rational arithmetic in the Lean kernel.
-/

namespace LU.Continuant

def list11 : List ℤ := [-29198,2,-1,1,-1,1,-1,3,104,1,-54]

def list15 : List ℤ := [3,-1,1,-1,1,-1,2,182,-3,1,-1,1,-1,1,-2]

theorem check11 : Nonzero list11 ∧ list11.length = 11 ∧
    D (41/13) list11 = 0 ∧ prevD (41/13) list11 = 1 ∧
    D (41/13) list11.tail.dropLast = -1/169 := by
  refine ⟨by simp [Nonzero, list11], by decide, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem degree_eleven (u : ℂ) (hu : u ^ 2 = -((41 : ℂ)/13)) :
    Nonzero list11 ∧ (K list11).natDegree = 11 ∧
    (K list11).eval₂ (Int.castRingHom ℂ) u = 0 ∧
    (prevK list11).eval₂ (Int.castRingHom ℂ) u = -1 := by
  obtain ⟨hn,hl,hd,hp,_⟩ := check11
  have he := (eval_pair (41/13) u (by simpa using hu) list11 5).2 hl
  rw [hd, hp] at he
  refine ⟨hn, (K_degree hn).trans hl, ?_, ?_⟩
  · simpa using he.1
  · norm_num at he
    exact he.2

theorem check15 : Nonzero list15 ∧ list15.length = 15 ∧
    D (41/13) list15 = 0 ∧ prevD (41/13) list15 = 1 ∧
    D (41/13) list15.tail.dropLast = 182 := by
  refine ⟨by simp [Nonzero, list15], by decide, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem check5 : let ns : List ℤ := [2,-1,1,-1,2]
    D (5/2) ns = 0 ∧ prevD (5/2) ns = 1 ∧ D (5/2) ns.tail.dropLast = 1/2 := by
  decide +kernel

end LU.Continuant
