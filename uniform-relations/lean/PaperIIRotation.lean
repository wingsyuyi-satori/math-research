module

public import PaperIIPaths
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Zero displacement and rotation at a minimum

Two independent walks of equal duration and equal displacement give
a bridge by flipping all the moves of the second walk. This avoids
a separate unimodality argument for polynomial coefficients.
-/
namespace PaperII.Paths
noncomputable section
open Finset
variable {e n : ℕ} {f b : ℝ}

def Safe (w : Walk e) : Prop := ∀ a b, w = a++b → 0 ≤ drift a
def bridges (e n : ℕ) := (paths e n).filter fun w => drift w = 0
open Classical in
def excursions (e n : ℕ) := (bridges e n).filter Safe

@[simp] theorem mem_bridges {w : Walk e} : w ∈ bridges e n ↔ time w = n ∧ drift w = 0 := by
  simp [bridges]
@[simp] theorem mem_excursions {w : Walk e} :
    w ∈ excursions e n ↔ (time w = n ∧ drift w = 0) ∧ Safe w := by
  simp [excursions]

theorem minimum_prefix (w : Walk e) :
    ∃ a b, w = a++b ∧ ∀ u v, w = u++v → drift a ≤ drift u := by
  induction w with
  | nil =>
    refine ⟨[],[],rfl,?_⟩
    rintro (_|⟨_,_⟩) v hv
    · exact le_rfl
    cases hv
  | cons x w ih =>
    obtain ⟨a,b,he,ha⟩ := ih
    by_cases h : delta x + drift a ≤ 0
    · refine ⟨x::a,b,by rw [he,List.cons_append],?_⟩
      rintro (_|⟨y,u⟩) v hv
      · simpa only [drift_cons,drift_nil] using h
      have h' : x = y ∧ w = u++v := List.cons.inj hv
      rw [drift_cons,drift_cons,← h'.1]
      exact add_le_add_right (ha u v h'.2) (delta x)
    refine ⟨[],x::w,rfl,?_⟩
    rintro (_|⟨y,u⟩) v hv
    · exact le_rfl
    have h' : x = y ∧ w = u++v := List.cons.inj hv
    have := ha u v h'.2
    rw [drift_nil,drift_cons,← h'.1]
    omega

theorem shift_min {w : Walk e} (hw : drift w = 0) :
    ∃ a b, w = a++b ∧ Safe (b++a) := by
  obtain ⟨a,b,he,hmin⟩ := minimum_prefix w
  refine ⟨a,b,he,?_⟩
  rw [he,drift_append] at hw
  intro u v h
  rcases List.append_eq_append_iff.mp h with ⟨c,hu,ha⟩|⟨c,hb,_⟩
  · have hm := hmin c (v++b) (by rw [he,ha,List.append_assoc])
    rw [hu,drift_append]
    omega
  have hm := hmin (a++u) c (by rw [he,hb,List.append_assoc])
  rw [drift_append] at hm
  omega

theorem bridge_rotated (hn : 0 < n) {w : Walk e} (hw : w ∈ bridges e n) :
    ∃ v ∈ excursions e n, ∃ i < n, v.rotate i = w := by
  obtain ⟨ht,hd⟩ := mem_bridges.mp hw
  obtain ⟨a,b,he,ha⟩ := shift_min hd
  rw [he,time_append] at ht
  rw [he,drift_append] at hd
  rw [he]
  refine ⟨b++a,mem_excursions.mpr ⟨⟨by rw [time_append,add_comm,ht],
    by rw [drift_append,add_comm,hd]⟩,ha⟩,?_⟩
  by_cases h : a = []
  · exact ⟨0,hn,by simp [h]⟩
  have hc := length_le_time b
  have hp : time a ≠ 0 := fun ht => h (time_eq_zero ht)
  exact ⟨b.length,by omega,List.rotate_append_length_eq b a⟩

@[simp] theorem mass_rotate (f b : ℝ) (w : Walk e) (i : ℕ) :
    mass f b (w.rotate i) = mass f b w := by
  rw [List.rotate_eq_drop_append_take_mod,mass_append,mul_comm,← mass_append,List.take_append_drop]

theorem rotation (hf : 0 ≤ f) (hb : 0 ≤ b) (e : ℕ) (hn : 0 < n) :
    ∑ w ∈ bridges e n, mass f b w ≤ (n:ℝ) * ∑ w ∈ excursions e n, mass f b w := by
  let S := excursions e n ×ˢ range n
  let rot : Walk e × ℕ → Walk e := fun z => z.1.rotate z.2
  have hs : bridges e n ⊆ S.image rot := by
    intro w hw
    obtain ⟨v,hv,i,hi,he⟩ := bridge_rotated hn hw
    exact mem_image.mpr ⟨(v,i),mem_product.mpr ⟨hv,mem_range.mpr hi⟩,he⟩
  calc
    _ ≤ ∑ w ∈ S.image rot, mass f b w :=
      sum_le_sum_of_subset_of_nonneg hs fun w _ _ => nonneg hf hb w
    _ ≤ ∑ z ∈ S, mass f b (rot z) := sum_image_le_of_nonneg (fun w _ => nonneg hf hb w)
    _ = _ := by
      unfold S rot
      rw [sum_product]
      simp [← Finset.mul_sum]

def total (e n : ℕ) (f b : ℝ) := ∑ w ∈ paths e n, mass f b w

def zone (e n : ℕ) : Finset ℤ := Icc (-((n:ℤ)*e)) ((n:ℤ)*e)

theorem zone_card (e n : ℕ) : (zone e n).card = 2*n*e+1 := by
  rw [zone,Int.card_Icc]
  have : 0 ≤ (n:ℤ)*e := by positivity
  rw [mul_assoc]
  omega

theorem zone_mem {w : Walk e} (hw : w ∈ paths e n) : drift w ∈ zone e n := by
  rw [← mem_paths.mp hw]
  exact mem_Icc.mpr (drift_bound _)

def twins (e n : ℕ) : Finset (Walk e × Walk e) :=
  (paths e n ×ˢ paths e n).filter fun z => drift z.1 = drift z.2

def join (z : Walk e × Walk e) := z.1 ++ flip z.2

theorem join_inj (e n : ℕ) : Set.InjOn (join (e := e)) (twins e n : Set (Walk e × Walk e)) := by
  rintro ⟨u,v⟩ h ⟨s,t⟩ h' he
  have hu := mem_paths.mp (mem_product.mp (mem_filter.mp h).1).1
  have hs := mem_paths.mp (mem_product.mp (mem_filter.mp h').1).1
  obtain ⟨ha,hb⟩ := split_unique (b := flip v) (d := flip t) he (hu.trans hs.symm)
  apply Prod.ext ha
  simpa only [flip_flip] using congrArg flip hb

theorem join_mem (e n : ℕ) : (twins e n).image join ⊆ bridges e (2*n) := by
  intro w hw
  obtain ⟨⟨a,b⟩,ht,rfl⟩ := mem_image.mp hw
  simp only [twins,mem_filter,mem_product,mem_paths] at ht
  simp [join,ht.1.1,ht.1.2,ht.2,two_mul]

theorem shared_mass (e n : ℕ) (f b : ℝ) :
    ∑ i ∈ zone e n, (∑ w ∈ paths e n with drift w = i, mass f b w)^2 =
      ∑ z ∈ twins e n, mass f b (join z) := by
  rw [← sum_fiberwise_of_maps_to (s := twins e n) (t := zone e n)
    (g := fun z => drift z.1) (fun _ hz => zone_mem (mem_product.mp (mem_filter.mp hz).1).1)
    (fun z => mass f b (join z))]
  refine sum_congr rfl ?_
  intro i _
  let A := (paths e n).filter fun w => drift w = i
  have he : ((twins e n).filter fun z => drift z.1 = i) = A ×ˢ A := by
    ext ⟨u,v⟩
    simp only [A,twins,mem_filter,mem_product]
    grind
  rw [he,sum_product,pow_two,Finset.sum_mul]
  refine sum_congr rfl ?_
  intro u _
  rw [Finset.mul_sum]
  simp [join,A]

theorem centered (hf : 0 ≤ f) (hb : 0 ≤ b) (e n : ℕ) :
    (total e n f b)^2 ≤ (↑(2*n*e+1) : ℝ) * ∑ w ∈ bridges e (2*n), mass f b w := by
  have he := sq_sum_le_card_mul_sum_sq (s := zone e n)
    (f := fun i => ∑ w ∈ paths e n with drift w = i, mass f b w)
  rw [sum_fiberwise_of_maps_to (s := paths e n) (fun _ hw => zone_mem hw) (mass f b),zone_card,
    shared_mass,← sum_image (join_inj e n)] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (join_mem e n) (fun w _ _ => nonneg hf hb w))
    (by positivity))

end
end PaperII.Paths
