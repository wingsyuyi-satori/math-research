module

public import PaperIILevels

@[expose] public section
/-!
# Weighted pigeonholing of the dyadic level sum

Each pair of chosen levels has the same mass after weighting its choices
by 2 to the negative total level.
-/
namespace PaperII.Levels
open Finset
noncomputable section

abbrev Pick := Choice × Choice
abbrev Picking := List Pick

def menu (m R : ℕ) := options 1 R ×ˢ options m R
def vectors (m R : ℕ) : ℕ → Finset Picking
  | 0 => {[]}
  | k+1 => Stop.branch (menu m R) (fun _ => vectors m R k)

def level (p : Pick) := (p.1.1+1)+(p.2.1+1)
def total (v : Picking) := (v.map level).sum

variable {v : Picking} {k m R : ℕ}

theorem menu_weight (hm : 0 < m) (R : ℕ) :
    ∑ p ∈ menu m R, ((2:ℝ)^level p)⁻¹ = (m:ℝ)*R^2 := by
  have h := sum_mul_sum (options 1 R) (options m R) weight weight
  rw [level_sum Nat.one_pos,level_sum hm] at h
  rw [menu,sum_product]
  simp only [level,pow_add,mul_inv_rev]
  have ht : (m:ℝ)*R^2 = (R:ℝ)*(↑(1:ℕ)) * (R*m) := by push_cast; ring
  rw [ht,h]
  simp only [weight,pow_add,mul_inv_rev]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] theorem total_cons (p : Pick) (v : Picking) : total (p::v) = level p+total v :=
  by simp [total]

theorem total_weight (hm : 0 < m) (R k : ℕ) :
    ∑ v ∈ vectors m R k, ((2:ℝ)^total v)⁻¹ = ((m:ℝ)*R^2)^k := by
  induction k with
  | zero => simp [vectors,total]
  | succ k ih =>
    rw [vectors,Stop.branch_sum,pow_succ',← menu_weight hm R,Finset.sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [menu_weight hm R,← ih,Finset.mul_sum]
    exact sum_congr rfl fun l _ => by rw [total_cons,pow_add,mul_inv_rev,mul_comm]

theorem length_levels (hm : 0 < m) (h : v ∈ vectors m R k) :
    v.length = k ∧ 2*k ≤ total v ∧ total v ≤ 2*R*k ∧ ∀ p ∈ v, p ∈ menu m R := by
  induction k generalizing v with
  | zero =>
    simp [vectors] at h
    simp [h,total]
  | succ k ih =>
    rw [vectors] at h
    obtain ⟨p,hp,l,hl,rfl⟩ := Stop.branch_iff.mp h
    obtain ⟨h1,h2,h3,h4⟩ := ih hl
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have ha := (option_info Nat.one_pos hx).1
    have hb := (option_info hm hy).1
    rw [total_cons,level,List.length_cons,Nat.mul_succ,Nat.mul_succ (2*R)]
    exact ⟨by omega,by omega,by omega,List.forall_mem_cons.mpr ⟨hp,h4⟩⟩

def slice (m R k D : ℕ) := {v ∈ vectors m R k | total v = D}

theorem selected (hm : 0 < m) (hR : 0 < R) (hk : 0 < k) :
    ∃ D ∈ Icc 1 (2*R*k),
      (2:ℝ)^D * ((m:ℝ)*R^2)^k ≤ (2*(R:ℝ)*k)*#(slice m R k D) := by
  let S := Icc 1 (2*R*k)
  have hS : #S = 2*R*k := by simp [S,Nat.card_Icc]
  have hne : S.Nonempty := card_pos.mp (by rw [hS]; positivity)
  let F := fun D => (#(slice m R k D) : ℝ) * ((2:ℝ)^D)⁻¹
  have he : ∑ D ∈ S, F D = ((m:ℝ)*R^2)^k := by
    have ht (v) (hv : v ∈ vectors m R k) : total v ∈ S := by
      obtain ⟨_,ha,hb,_⟩ := length_levels hm hv
      exact mem_Icc.mpr ⟨by omega,hb⟩
    rw [← total_weight hm R k,← sum_fiberwise_of_maps_to ht]
    refine sum_congr rfl fun D _ => ?_
    unfold F slice
    symm
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  obtain ⟨D,hD,hd⟩ := exists_max_image S F hne
  have hu := sum_le_sum hd
  rw [he,sum_const,nsmul_eq_mul,hS,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hu
  refine ⟨D,hD,?_⟩
  unfold F at hu
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm] at hu
  exact hu

end
end PaperII.Levels
