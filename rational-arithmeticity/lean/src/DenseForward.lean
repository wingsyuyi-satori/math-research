module

public import DenseLattice
public import DensePlaces
public import DenseFinite

@[expose] public section

/-!
# From the interval theorem to the classification for arbitrary support

The same lower-left entry and the same numerator are used for every
finite set of primes. In particular this argument never approximates
the subgroup by ones whose principal levels need not agree.
-/

noncomputable section
namespace Route.DenseIV

open Claim.IV Claim.Greenberg LU.Arithmetic LU.Arithmetic.Greenberg

variable {G : Subgroup (SL ℚ)} {g : SL ℚ}

theorem principal_fixed (h : Interval) (hu : U 1 ∈ G) (hs : SmallEntry G)
    (hg : g ∈ G) (hzero : g.val 0 0 = 0) (hne : g.val 1 0 ≠ 0) :
    Contains G (ringOf (bottom G)) := by
  let c := g.val 1 0
  have hc : c^2 ≠ 0 := pow_ne_zero _ hne
  refine ⟨(c^2).num.natAbs,Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc),?_⟩
  intro z hz
  obtain ⟨t,ht,hsub,hz⟩ := finite_witness (bottom_primes G) (bottom_nonempty hs) hz
  obtain ⟨k,hi,_,hle⟩ := small_retained (neg_ne_zero.mpr hc) ht
  let y := (1:ℚ)/(t:ℚ)^k
  let r := -c^2 * y
  have hr : Interior r := hi
  have hy : U y ∈ G := upper_ring h hu hs _ (hsub (Local.oneOver_mem ht k))
  have hpair : Γ r ≤ G := pivot_pair hu hg hzero hy
  apply hpair
  have he : (Γ r : Set (SL ℚ)) = level r.num r.den :=
    (Certified.IV.rational r (abs_pos.mp hr.1)).1.mp (h r hr.1 hr.2.1)
  change z ∈ (Γ r : Set (SL ℚ))
  rw [he]
  obtain ⟨w,hw,hw'⟩ := level_factor (r:=r) (z:=c) (k:=k) ht rfl
  refine principal_level hz ?_ hw hw'
  rw [Certified.IV.rat_ring r.den_pos]
  exact hle

theorem normalized (h : Interval) (hu : U 1 ∈ G) (hs : SmallEntry G) :
    ∃ S : Set ℕ, S.Nonempty ∧ Primes S ∧ Form G S := by
  obtain ⟨g,hg,hp,hl⟩ := hs
  let c := g.val 0 0 / g.val 1 0
  let P := (U c).val
  have hP : P.det ≠ 0 := by change (U c).val.det ≠ 0;rw [(U c).property];exact one_ne_zero
  let H := G.map (basis P hP).toMonoidHom
  let x := basis P hP g
  have hx : x ∈ H := ⟨g,hg,rfl⟩
  have hu' : U 1 ∈ H := ⟨_,hu,upper_fixed c hP⟩
  obtain ⟨hz,hc⟩ : x.val 0 0 = 0 ∧ x.val 1 0 = g.val 1 0 :=
    pivot (g:=g) rfl (abs_pos.mp hp) hP
  have hx' : x.val 1 0 ≠ 0 := hc.trans_ne (abs_pos.mp hp)
  have hsmall : SmallEntry H := ⟨x,hx,by rwa [hc],by rwa [hc]⟩
  refine ⟨bottom H,bottom_nonempty hsmall,bottom_primes H,form_of_map P hP ?_⟩
  exact form_of_contains (principal_fixed h hu' hsmall hx hz hx') (fun _ hy => bottom_mem hy)
    ⟨x,hx,hx'⟩

theorem forward (h : Interval) (hd : DenseReal G) (hu : UnipotentIn G) :
    ∃ S : Set ℕ, S.Nonempty ∧ Primes S ∧ Form G S := by
  obtain ⟨u,hu,hne,ht⟩ := hu
  obtain ⟨P,hp,he⟩ := LU.Arithmetic.Greenberg.normalize hne ht
  have hd' := (dense_iff P hp G).mpr hd
  obtain ⟨S,hs,hp',hform⟩ := normalized (G:=G.map (basis P hp).toMonoidHom) h ⟨u,hu,he⟩ (Certified.Greenberg.dense_small hd')
  exact ⟨S,hs,hp',form_of_map P hp hform⟩

theorem classification (h : Interval) : Classification := by
  intro G
  constructor
  · exact fun ⟨hd,hu⟩ => forward h hd hu
  rintro ⟨S,hne,hs,hf⟩
  exact of_form hs hne hf

theorem finite_iff {S : Set ℕ} (hs : Primes S) (hne : S.Nonempty) (h : Form G S) :
    Group.FG G ↔ S.Finite := by
  constructor
  · intro hf
    rw [form_places hs h]
    exact finite_places hf
  exact form_fg hs hne h

#print axioms principal_fixed
#print axioms classification
#print axioms finite_iff

end Route.DenseIV
