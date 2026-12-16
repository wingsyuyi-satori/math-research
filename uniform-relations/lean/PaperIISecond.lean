module

public import PaperIICostLaw

@[expose] public section

/-!
# Paper II, second suffix family

The threshold is checked from the right end. In addition to exact
cardinality and norm inequalities the theorem supplies integral matrices,
zero cost, both end types, and unique decoding from an arbitrary prefix
at a syllable boundary.
-/
namespace PaperII.Suffix
open LU Runs Columns Blocks Finset
open scoped Classical
noncomputable section
variable {s t M R z W : ℕ} {o : Bool} {l : Blocks.Chain}

def Shape (o : Bool) (w : Word) : Prop := Reduced w ∧ starts o w ∧ ends (!o) w

def Decode (D : Finset Word) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ u v : Word, Separate u a → Separate v b →
    u++a = v++b → u = v ∧ a = b

def Parameters (s t M R z : ℕ) : Prop :=
  0 < t ∧ 0 < s ∧ s < 4*t ∧ t.Coprime s ∧ 2 ≤ M ∧ 0 < z ∧
    ∃ (u : ℕ) (b y : ℝ), t ≤ 2^u ∧ y < 1 ∧ b+4*u+6 ≤ (z:ℝ)*y ∧
      1 ≤ (4:ℝ)^R*(1-y)^z ∧ 0 ≤ b ∧ (s:ℝ)^M ≤ b^(2*M)*Dval t M

def chains (s t M R W : ℕ) (o : Bool) :=
  Stop.leaves (family s t M R o) (size (s/(t:ℝ))) W (2^W)

def tails (s t M R W : ℕ) (o : Bool) := (chains s t M R W o).image (encode o)

structure Second (s t M R z W : ℕ) (o : Bool) (D : Finset Word) : Prop where
  cardinal : ((2:ℝ)^W)^(1+2/(z:ℝ)) ≤ (#D:ℝ)
  decode : Decode D
  good : ∀ w ∈ D, Shape o w ∧
    (∃ P : ℕ, σ w = 2*P ∧ 2*P < W+2*M ∧ w.length ≤ P*((t+1)*2^R)) ∧
    Cost.cost s t M w = 0 ∧ Den t 0 (eval (s/(t:ℝ)) w) ∧
    Small ((2:ℝ)^(W+M*(2*R+2))) (eval (s/(t:ℝ)) w)

theorem count_chains (hp : Parameters s t M R z) (W : ℕ) (o : Bool) :
    ((2:ℝ)^W)^(1+2/(z:ℝ)) ≤ (#(chains s t M R W o):ℝ) := by
  obtain ⟨ht,hs,hst,hc,hm,hz,u,b,y,hu,hy,hb,hr,hb',hbmin⟩ := hp
  refine Stop.leaf_number (by positivity) ?_ ?_ W
  · intro p h
    exact (le_self_pow₀ (by norm_num) (by omega : 2*M ≠ 0)).trans (family_size hs ht hst h).1
  simpa only [sub_eq_add_neg] using
    (block_mass ht hs hst hc hm hu hz hy hb hr hb' hbmin o)

theorem decode_chains (ht : 0 < t) (hs : 0 < s) (hM : 0 < M)
    (R W : ℕ) (o : Bool) : Decode (tails s t M R W o) := by
  intro a ha b hb u v hu hv he
  obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  obtain ⟨h,h'⟩ := suffix_injective ht hs hM hl hk hu hv he
  exact ⟨h',congrArg _ h⟩

theorem encode_inj (ht : 0 < t) (hs : 0 < s) (hM : 0 < M)
    (R W : ℕ) (o : Bool) : Set.InjOn (encode o) ↑(chains s t M R W o) := by
  intro l hl k hk he
  exact (suffix_injective (u := []) (v := []) ht hs hM hl hk
    (by simp [Separate]) (by simp [Separate]) he).1

theorem second (hp : Parameters s t M R z) (hW : 0 < W) (o : Bool) :
    Second s t M R z W o (tails s t M R W o) := by
  have hn := count_chains hp W o
  obtain ⟨ht,hs,hst,_,hm,_⟩ := hp
  have hM : 0 < M := by omega
  refine ⟨by rwa [tails,card_image_iff.mpr (encode_inj ht hs hM R W o)],
    decode_chains ht hs hM R W o,?_⟩
  intro w hw
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
  have ha := Stop.letters hl
  have hf := Stop.leaf_cost (C := M*(2*R+2)) hW hM
    (fun _ h => (family_size hs ht hst h).1)
    (fun _ h => (family_size hs ht hst h).2) hl
  have hne : l ≠ [] := by
    intro he
    have h' := hf.1
    rw [he,Stop.nil_value] at h'
    exact (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hW.ne').not_ge h'
  have hc := chain_code ht hs hM ha hne
  obtain ⟨h1,h2⟩ := chain_length ht hs hM ha
  refine ⟨⟨hc.red,hc.beginAt,hc.endAt⟩,⟨M*l.length,?_,?_,h2⟩,
    Cost.free_chain ht hs hM ha,chain_integral ha,(chain_norm hs ht ha).mono hf.2.1.le⟩
  · rw [σ,hc.content,List.length_reverse,h1,mul_assoc]
  rw [← mul_assoc]
  exact hf.2.2

end
end PaperII.Suffix
