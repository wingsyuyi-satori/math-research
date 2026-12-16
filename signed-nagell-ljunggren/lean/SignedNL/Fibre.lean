import SignedNL.Assembly
import SignedNL.Spectral

/-! The complete fibre, including the reducible case. For the final
classification the opposite-pair estimate already suffices. Here we
also record the comparison averaged over all six roots. -/
namespace SignedNL
open Real
noncomputable section
instance : Fintype Ray := ⟨{.r0,.r1,.r2},by intro i; cases i <;> simp⟩
abbrev Index6 := Bool × Ray
theorem size_index : Fintype.card Index6 = 6 := by decide

def branch (w U : Omega) (i : Index6) :=
  U * signed i.1 (i.2.root w)

theorem branch_pow {w : Omega} (hw : Eisen w) (U : Omega) (i : Index6) :
    branch w U i ^ 6 = U^6 := by
  have he : i.2.root w ^ 6 = 1 := by
    rw [show 6=3*2 by decide,pow_mul,Ray.root_cube hw,one_pow]
  rw [branch,mul_pow]
  by_cases b : i.1=true <;> simp [signed,b,he]

theorem ray_injective {w : Omega} (hw : Eisen w) : Function.Injective (Ray.root w) := by
  have h0 : w ≠ 1 := by
    intro h
    unfold Eisen at hw
    rw [h] at hw
    norm_num at hw
  have h1 : w^2 ≠ 1 := by
    intro h
    have he := hw.cube
    rw [pow_succ,h,one_mul] at he
    exact h0 he
  have h2 : w ≠ w^2 := by
    intro h
    exact h0 (mul_left_cancel₀ hw.nonzero (by rw [mul_one,← sq]; exact h.symm))
  intro i j h
  cases i <;> cases j <;> simp_all [Ray.root,Ne.symm h0,Ne.symm h1,Ne.symm h2]

theorem branch_injective {w U : Omega} (hw : Eisen w) (hu : U ≠ 0) :
    Function.Injective (branch w U) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ he
  have h := mul_left_cancel₀ hu he
  change signed i (r.root w) = signed j (s.root w) at h
  have cube : (signed i (r.root w))^3 = (signed j (s.root w))^3 := congrArg (· ^ 3) h
  have hsgn : i=j := by
    have hneg (x : Omega) : (-x)^3= -(x^3) := by ring
    cases i <;> cases j <;> first | rfl | norm_num [signed,hneg,Ray.root_cube hw] at cube
  subst j
  have hr : r.root w = s.root w := by cases i <;> simpa [signed] using h
  rw [ray_injective hw hr]

theorem branch_range {w U V : Omega} (hw : Eisen w) (hu : U ≠ 0) :
    (∃ i : Index6, branch w U i = V) ↔ V^6=U^6 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact branch_pow hw U i
  intro hv
  let z := V/U
  have h6 : z^6 = 1 := by
    dsimp only [z]
    rw [div_pow,hv,div_self (pow_ne_zero _ hu)]
  have hs : ∃ j : Bool, (signed j z)^3 = 1 := by
    have he : (z^3-1)*(z^3+1)=0 := by linear_combination h6
    rcases mul_eq_zero.mp he with h|h
    · exact ⟨false,sub_eq_zero.mp h⟩
    refine ⟨true,?_⟩
    change (-z)^3=1
    linear_combination -h
  obtain ⟨j,hj⟩ := hs
  have h0 := (split_cube hw (signed j z)).trans (sub_eq_zero.mpr hj)
  have h : ∃ i : Ray, i.root w = signed j z := by
    rcases mul_eq_zero.mp h0 with h|h
    · exact ⟨.r0,(sub_eq_zero.mp h).symm⟩
    rcases mul_eq_zero.mp h with h|h
    · exact ⟨.r1,(sub_eq_zero.mp h).symm⟩
    exact ⟨.r2,(sub_eq_zero.mp h).symm⟩
  obtain ⟨i,hi⟩ := h
  refine ⟨(j,i),?_⟩
  change U * signed j (i.root w) = V
  rw [hi]
  cases j <;> simp [signed,z,mul_div_cancel₀ _ hu]

theorem six_roots {w U : Omega} (hw : Eisen w) (hu : U ≠ 0) :
    ∃ t : Finset Omega, t.card = 6 ∧ ∀ V, V ∈ t ↔ V^6=U^6 := by
  classical
  refine ⟨Finset.univ.image (branch w U),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (branch_injective hw hu),Finset.card_univ,size_index]
  intro V
  simp [branch_range hw hu]

theorem master (h : Hypothesis21) (a : Profile) {x : ℤ} {n : ℕ}
    (hx : 10000 ≤ x.natAbs) (hn : 5 ≤ n) {U w : Omega} (hw : Eisen w)
    (hu : U^6=(x:Omega)^n) {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (cover : support x n ⊆ S) :
    ∃ q : Places, Normalized S q ∧ ∀ g : Index6 → Scores,
      (∀ i : Index6, ∀ p ∈ S, ∀ u ∈ q p,
        Offer u.J (mark w (branch w U i)) a (g i p u)) →
      (∑ i : Index6, volumeSum S q (g i))/(6*a.mass) ≤ archCost x n + a.cost gammaTerm := by
  classical
  have h₂ := cover (show 2 ∈ support x n by simp [support])
  have h₃ := cover (show 3 ∈ support x n by simp [support])
  let P (i : Index6) := mark w (branch w U i)
  obtain ⟨q,hq,hq'⟩ := h a S hs h₂ h₃ (Finset.univ.image P)
  refine ⟨q,hq,?_⟩
  intro g hg
  have hp (i : Index6) : volumeSum S q (g i) ≤ spectralBound a (archCost x n) := by
    have hvalid : ValidMark S (P i) (archCost x n) := by
      have hv := valid_twist hx hn hw ((branch_pow hw U i).trans hu)
      exact ⟨hv.1,fun p h0 => hv.2 p (fun hp => h0 (cover hp))⟩
    have hh := hq' (P i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    exact hh.constant hs h₂ h₃ hq hvalid (g i) (hg i)
  apply (div_le_iff₀ (mul_pos (by norm_num) a.mass_pos)).mpr
  refine le_trans (Finset.sum_le_sum fun i _ => hp i) ?_
  rw [Finset.sum_const,Finset.card_univ,size_index,nsmul_eq_mul,spectral_identity]
  push_cast
  exact le_of_eq (by ring)
end
end SignedNL
