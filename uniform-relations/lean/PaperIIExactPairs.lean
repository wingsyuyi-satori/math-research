module

public import PaperIIFirst

@[expose] public section

namespace PaperII.Levels
open LU Blocks Runs Finset Suffix
noncomputable section

variable {s t M m R L k g : ℕ}

theorem explicit_pairs (ht : 0 < t) (hs : 0 < s) (hst : s < 4*t) (hM : 0 < M)
    (hm : 0 < m) (hmt : m ≤ t) (hc : m = 1 ∨ s/(t:ℝ)*m ≤ 1)
    (hR : 0 < R) (hL : R ≤ L) (hg : 2^(2+g) ≤ m*R^2)
    (hk : 0 < k) (o : Bool) :
    ∃ d D, First s t M R L k g d o D ∧
      ∀ w ∈ D, ∃ ps : Pairs, ps.length = k ∧ w = ordered o ps ∧
        ∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (ordered o [p]).length ≤ (t+1)*2^L ∧
          Cost.cost s t M (ordered o [p]) ≤ 1 := by
  obtain ⟨d,hd,hl⟩ := selected hm hR hk
  have hi : Set.InjOn (read o) ↑(slice m R k d) := by
    intro v hv w hw he
    exact (read_unique (o := o) (a := []) (b := []) hm hk
      (mem_filter.mp hv).1 (mem_filter.mp hw).1
      (by simp [Separate]) (by simp [Separate]) he).1
  refine ⟨d,(slice m R k d).image (read o),?_,?_⟩
  case refine_2 =>
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨h₁,_,_,h₂⟩ := length_levels hm (mem_filter.mp hx).1
    refine ⟨strip x,by simp [strip,h₁],rfl,?_⟩
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ha,hb,hc'⟩ := pair_bounds hm hmt hL (h₂ z hz)
    refine ⟨ha,hb,?_,cost_word s t hM o [pair z]⟩
    cases o <;> simpa [ordered,word,wordA,wordB,Nat.add_comm] using hc'
  refine ⟨mem_Icc.mp hd,?_,?_,?_⟩
  · rw [card_image_iff.mpr hi,pow_add,pow_mul (2:ℝ) (2+g)]
    apply le_trans _ hl
    have hg' : (2:ℝ)^(2+g) ≤ (m:ℝ)*R^2 := by exact_mod_cast hg
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg' k) (by positivity)
  · intro u hu v hv a b ha hb he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨eq,h⟩ := read_unique hm hk (mem_filter.mp hx).1 (mem_filter.mp hy).1 ha hb he
    exact ⟨h,congrArg _ eq⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨hv,he⟩ := mem_filter.mp hx
  obtain ⟨h1,h2⟩ := vector_code hm hk hv o
  obtain ⟨h3,_,_,h4⟩ := length_levels hm hv
  refine ⟨⟨h1.red,h1.beginAt,h1.endAt⟩,by rw [σ,h1.content,h2],?_,?_,?_⟩
  · have hw := (strip_bounds hm hmt hL h4).2
    rw [h3] at hw
    cases o <;> simpa [read,ordered] using hw
  · exact (cost_word s t hM o (strip x)).trans_eq (by simp [strip,h3])
  have hq : 0 < s/(t:ℝ) := by positivity
  have hq' : s/(t:ℝ) ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hst.le)
  have h := size_bound hm h4 hq hq' hc
  rw [h3,he] at h
  exact (ordered_small hq.le o _).mono h
end
end PaperII.Levels
