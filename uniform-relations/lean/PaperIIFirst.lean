module

public import PaperIILevelCode

@[expose] public section

/-! First-phase suffixes in both orders with the exact dyadic loss. -/
namespace PaperII.Levels
open LU Blocks Runs Finset Suffix
noncomputable section

variable {s t M m R L k g d : ℕ} {v w : Picking} {o : Bool}

theorem costA (s t : ℕ) (_hM : 0 < M) (i : ℤ) : Cost.Raw s t M 1 (wordA i) := by
  unfold wordA
  split <;> exact Cost.Raw.lower _ rfl _

theorem costB (s t : ℕ) (hM : 0 < M) (i : ℤ) : Cost.Raw s t M 0 (wordB i) := by
  unfold wordB
  split
  · exact Cost.run s t hM .b _
  exact Cost.run s t hM .bi _

theorem cost_word (s t : ℕ) (hM : 0 < M) (o : Bool) (ps : Pairs) :
    Cost.cost s t M (ordered o ps) ≤ ps.length := by
  suffices h : Cost.Raw s t M ps.length (ordered o ps) from h.paid.bound
  induction ps with
  | nil => cases o <;> exact Cost.Raw.nil _ _ _
  | cons p ps ih =>
    obtain ⟨j,i⟩ := p
    cases o
    · have ha : (wordA i).reverse = wordA i := by simp [wordA]
      have hb : (wordB j).reverse = wordB j := by simp [wordB]
      change Cost.Raw s t M _ (word ((j,i)::ps)).reverse
      rw [word,List.reverse_append,List.reverse_append,ha,hb,List.length_cons]
      exact ih.append ((costA s t hM i).append (costB s t hM j))
    change Cost.Raw s t M _ (word ((j,i)::ps))
    rw [word,List.length_cons,add_comm]
    exact ((costB s t hM j).append (costA s t hM i)).append ih

def read (o : Bool) (v : Picking) := ordered o (strip v)

theorem vector_code (hm : 0 < m) (hk : 0 < k) (hv : v ∈ vectors m R k) (o : Bool) :
    Code o (!o) (read o v) (labels o (strip v)) ∧
      (labels o (strip v)).length = 2*k := by
  obtain ⟨hl,_,_,hp⟩ := length_levels hm hv
  have he : (strip v).length = k := by simp [strip,hl]
  refine ⟨ordered_code (strip_bounds hm le_rfl le_rfl hp).1 ?_ o,by rw [labels_length,he]⟩
  intro h
  simp [h] at he
  omega

theorem read_unique (hm : 0 < m) (hk : 0 < k) (hv : v ∈ vectors m R k)
    (hw : w ∈ vectors m R k) {a b : Word} (ha : Separate a (read o v))
    (hb : Separate b (read o w)) (he : a++read o v = b++read o w) : v = w ∧ a = b := by
  obtain ⟨h1,h2⟩ := vector_code hm hk hv o
  obtain ⟨h3,h4⟩ := vector_code hm hk hw o
  have hc := congrArg (fun l => (LU.Continuant.powers l).reverse) he
  rw [ha.powers_append,hb.powers_append,h1.content,h3.content,
    List.reverse_append,List.reverse_append] at hc
  have h := List.append_inj_left hc (by rw [List.length_reverse,List.length_reverse,h2,h4])
  have eq := strip_inj hm (length_levels hm hv).2.2.2 (length_levels hm hw).2.2.2
    (labels_injective o (List.reverse_injective h))
  rw [eq] at he
  exact ⟨eq,List.append_cancel_right he⟩

structure First (s t M R L k g d : ℕ) (o : Bool) (D : Finset Word) : Prop where
  bound : 1 ≤ d ∧ d ≤ 2*R*k
  cardinal : (2:ℝ)^(d+(2+g)*k) ≤ (2*(R:ℝ)*k)*#D
  decode : Decode D
  good : ∀ w ∈ D, Shape o w ∧ σ w = 2*k ∧ w.length ≤ k*((t+1)*2^L) ∧
    Cost.cost s t M w ≤ k ∧ Small ((2:ℝ)^(d+2*k)) (eval (s/(t:ℝ)) w)

theorem first (ht : 0 < t) (hs : 0 < s) (hst : s < 4*t) (hM : 0 < M)
    (hm : 0 < m) (hmt : m ≤ t) (hc : m = 1 ∨ s/(t:ℝ)*m ≤ 1)
    (hR : 0 < R) (hL : R ≤ L) (hg : 2^(2+g) ≤ m*R^2)
    (hk : 0 < k) (o : Bool) :
    ∃ d D, First s t M R L k g d o D := by
  obtain ⟨d,hd,hl⟩ := selected hm hR hk
  have hi : Set.InjOn (read o) ↑(slice m R k d) := by
    intro v hv w hw he
    exact (read_unique (o := o) (a := []) (b := []) hm hk
      (mem_filter.mp hv).1 (mem_filter.mp hw).1
      (by simp [Separate]) (by simp [Separate]) he).1
  refine ⟨d,(slice m R k d).image (read o),mem_Icc.mp hd,?_,?_,?_⟩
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
