module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU006
public import XUCommon

@[expose] public section

-- Source module OAI.NumberTheory.PrimeGaps.ProfileSymmetry
section
namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

theorem cumulative_square_limit {n K : ℕ} {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1) (hlam : 0<lam)
    (a : ℕ → ℕ) (ha : ∀ᶠ X : ℕ in atTop,a X≤K*blockLength lam X)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsym : SymmetricFunction f) :
    Tendsto (fun X : ℕ => average X (fun m =>
      weightedBlock X (blockLength lam X) (a X) (cumulativeProfile tau f) (subsetCoefficient n) m^2))
      atTop (𝓝 (alpha lam n*l2Mass f)) := by
  cases Nat.eq_zero_or_pos n with
  | inl hn =>
    subst n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    simp only [weightedBlock_zero,cumulativeProfile_fin_zero f hsf,
      subsetCoefficient,↓reduceIte,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul]
    rw [average_const (by omega : X≠0),l2Mass_fin_zero]
    simp [alpha]
  | inr hn =>
    have hh := cumulative_pair_limit (by omega : 0<n+n) htau htau2 hlam a ha
      f f hf hf hfs hfs hsf hsf
    rw [cumulative_square_pattern_sum lam f hf hfs hsf hsym] at hh
    have hh' := Complex.continuous_re.continuousAt.tendsto.comp hh
    simpa [Function.comp_def,Complex.mul_re,←pow_two] using hh'

theorem cumulative_cross_limit {n p K : ℕ} (hnp : n≠p) {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1) (hlam : 0<lam)
    (a : ℕ → ℕ) (ha : ∀ᶠ X : ℕ in atTop,a X≤K*blockLength lam X)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau) :
    Tendsto (fun X : ℕ => average X (fun m =>
      weightedBlock X (blockLength lam X) (a X) (cumulativeProfile tau f) (subsetCoefficient n) m*
      weightedBlock X (blockLength lam X) (a X) (cumulativeProfile tau g) (subsetCoefficient p) m))
      atTop (𝓝 0) := by
  have hh := cumulative_pair_limit (by omega : 0<n+p) htau htau2 hlam a ha
    f g hf hg hfs hgs hsf hsg
  rw [cumulative_cross_pattern_sum hnp lam f g hf hg hfs hgs hsf hsg] at hh
  exact Complex.continuous_re.continuousAt.tendsto.comp hh

theorem orderedWeight_second_limit {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => average X (fun m => orderedWeight tau lam k f X m^2))
      atTop (𝓝 (familyW lam k f)) := by
  classical
  let H := fun (j : Fin (k+1)) X m => weightedBlock X (blockLength lam X) (blockLength lam X+1)
       (cumulativeProfile tau (f j)) (subsetCoefficient j) m
  have hp (i j : Fin (k+1)) :
      Tendsto (fun X : ℕ => average X (fun m => H i X m*H j X m)) atTop
        (𝓝 (if i=j then alpha lam i*l2Mass (f i) else 0)) := by
    have hfi := hf.2.1 i (by omega : (i:ℕ)≤k)
    have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
    by_cases hij : i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using cumulative_square_limit htau htau2 hlam
        (fun X => blockLength lam X+1) (blockOffset_eventually hlam)
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2
    · simp only [ite_eq_right hij]
      have hne : (i:ℕ)≠(j:ℕ) := fun h => hij (Fin.ext h)
      exact cumulative_cross_limit hne htau htau2 hlam
        (fun X => blockLength lam X+1) (blockOffset_eventually hlam)
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1
  have hs := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hp i j
  have he (X : ℕ) : average X (fun m => orderedWeight tau lam k f X m^2)=
      ∑ i : Fin (k+1),∑ j : Fin (k+1),average X (fun m => H i X m*H j X m) := by
    unfold orderedWeight
    simp only [pow_two,Finset.sum_mul_sum,average_finset_sum]
    rfl
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at hs
  have hv : (∑ i : Fin (k+1),alpha lam i*l2Mass (f i))=familyW lam k f := by
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => alpha lam j*l2Mass (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X => (he X).symm)

theorem cumulativeProfile_perm_orthant {n : ℕ} {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (hsupp : tsupport f⊆positiveSimplex n tau)
    (hsym : SymmetricFunction f) (e : Equiv.Perm (Fin n))
    (v : Fin n → ℝ) (hv : ∀ i,0≤v i) :
    cumulativeProfile tau f (v ∘ e)=cumulativeProfile tau f v := by
  change cumulativeProfile tau f (fun i => v (e i))=cumulativeProfile tau f v
  rw [cumulativeProfile_tail tau f hsupp _ (fun i => hv (e i)),
    cumulativeProfile_tail tau f hsupp _ hv]
  let q := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have hq : MeasurePreserving q volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have hq_apply (x : Fin n → ℝ) : q x=x ∘ e := by
    funext i
    simp [q,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  have he : q ⁻¹' {x : Fin n → ℝ | ∀ i,v (e i)≤x i}={x : Fin n → ℝ | ∀ i,v i≤x i} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,hq_apply,Function.comp_apply]
    constructor
    · intro h i
      simpa using h (e.symm i)
    · intro h i
      exact h (e i)
  have hh := hq.integral_comp' (fun x => ({x : Fin n → ℝ | ∀ i,v (e i)≤x i}).indicator f x)
  have hefun : (fun x => ({x : Fin n → ℝ | ∀ i,v (e i)≤x i}).indicator f (q x))=
      ({x : Fin n → ℝ | ∀ i,v i≤x i}).indicator f := by
    funext x
    have hx : (∀ i,v (e i)≤q x i) ↔ ∀ i,v i≤x i := by
      simpa only [Set.mem_preimage,Set.mem_ofPred_eq] using
        (Set.ext_iff.mp he x)
    have hm : q x∈{x : Fin n → ℝ | ∀ i,v (e i)≤x i} ↔ x∈{x : Fin n → ℝ | ∀ i,v i≤x i} := hx
    by_cases hvx : x∈{x : Fin n → ℝ | ∀ i,v i≤x i}
    · rw [Set.indicator_of_mem (hm.mpr hvx),Set.indicator_of_mem hvx,hq_apply,hsym]
    · rw [Set.indicator_of_notMem (fun h => hvx (hm.mp h)),Set.indicator_of_notMem hvx]
  rw [hefun,integral_indicator (by measurability), integral_indicator (by measurability)] at hh
  exact hh.symm

theorem divisorSum_perm_orthant {n X m : ℕ} (hX : 2≤X)
    (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (e : Equiv.Perm (Fin n)) v,(∀ i,0≤v i) → F (v ∘ e)=F v)
    (e : Equiv.Perm (Fin n)) (b : Fin n → ℕ) :
    divisorSum X F m (b ∘ e)=divisorSum X F m b := by
  classical
  unfold divisorSum
  symm
  apply Finset.sum_equiv (functionPerm e)
  · intro d
    simp only [Fintype.mem_piFinset,functionPerm,Equiv.coe_fn_mk,Function.comp_apply]
    exact e.surjective.forall
  · intro d hd
    change divisorCoefficient X F d=divisorCoefficient X F (d ∘ e)
    unfold divisorCoefficient
    have hp : ∀ i,0<d i := fun i => Nat.pos_of_mem_divisors ((Fintype.mem_piFinset.mp hd) i)
    have he : logCoordinates X (d ∘ e)=(logCoordinates X d) ∘ e := rfl
    rw [he,hF e _ (logCoordinates_nonneg hX hp)]
    congr 1
    exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm

noncomputable def subsetEnumeration {h n : ℕ}
    (S : {S : Finset (Fin h) // S.card=n}) : Fin n ↪ Fin h :=
  S.1.orderEmbOfFin S.2 |>.toEmbedding

theorem subsetEnumeration_image {h n : ℕ} (S : {S : Finset (Fin h) // S.card=n}) :
    Finset.univ.image (subsetEnumeration S)=S.1 := by
  classical
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (S.1.orderIsoOfFin S.2 i).2
  · intro hx
    refine ⟨(S.1.orderIsoOfFin S.2).symm ⟨x,hx⟩,?_⟩
    change ((S.1.orderIsoOfFin S.2) ((S.1.orderIsoOfFin S.2).symm ⟨x,hx⟩)).val=x
    simp

noncomputable def enumeratePerm {h n : ℕ}
    (t : {S : Finset (Fin h) // S.card=n} × Equiv.Perm (Fin n)) :
    {b : Fin n → Fin h // Function.Injective b} :=
  ⟨subsetEnumeration t.1 ∘ t.2,(subsetEnumeration t.1).injective.comp t.2.injective⟩

theorem enumeratePerm_image {h n : ℕ}
    (t : {S : Finset (Fin h) // S.card=n} × Equiv.Perm (Fin n)) :
    Finset.univ.image (enumeratePerm t).val=t.1.1 := by
  classical
  rw [←subsetEnumeration_image t.1]
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and,enumeratePerm,Function.comp_apply]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨t.2 i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨t.2.symm i,by simpa using hi⟩

theorem enumeratePerm_bijective (h n : ℕ) :
    Function.Bijective (enumeratePerm (h:=h) (n:=n)) := by
  classical
  constructor
  · rintro ⟨S,e⟩ ⟨T,d⟩ he
    have hST : S=T := by
      apply Subtype.ext
      rw [←enumeratePerm_image (S,e),←enumeratePerm_image (T,d),he]
    subst T
    have hed : e=d := by
      apply Equiv.ext
      intro i
      apply (subsetEnumeration S).injective
      exact congrFun (congrArg Subtype.val he) i
    subst d
    rfl
  · intro b
    let S : {S : Finset (Fin h) // S.card=n} :=
      ⟨Finset.univ.image b.val,by rw [Finset.card_image_of_injective _ b.2]; simp⟩
    have he : Set.range (subsetEnumeration S)=Set.range b.val := by
      ext x
      have hh := Finset.ext_iff.mp (subsetEnumeration_image S) x
      simpa only [Finset.mem_image,Finset.mem_univ,true_and,S,Set.mem_range] using hh
    obtain ⟨e,he⟩ := injective_same_range_perm (subsetEnumeration S) b.val b.2 he
    exact ⟨(S,e),Subtype.ext he.symm⟩

noncomputable def unorderedBlock {n : ℕ} (X h a : ℕ)
    (F : (Fin n → ℝ) → ℝ) (m : ℕ) : ℝ :=
  ∑ S : {S : Finset (Fin h) // S.card=n},
    divisorSum X F m (fun i => a+(subsetEnumeration S i:ℕ))

theorem weightedBlock_eq_unordered {n X h a m : ℕ} (hX : 2≤X)
    (F : (Fin n → ℝ) → ℝ)
    (hsym : ∀ (e : Equiv.Perm (Fin n)) v,(∀ i,0≤v i) → F (v ∘ e)=F v) :
    weightedBlock X h a F (subsetCoefficient n) m=unorderedBlock X h a F m := by
  classical
  unfold weightedBlock
  have he : (∑ b : Fin n → Fin h, subsetCoefficient n (Setoid.ker b)*
      divisorSum X F m (fun i => a+(b i:ℕ)))=
      ∑ b : {b : Fin n → Fin h // Function.Injective b},
        (n.factorial:ℝ)⁻¹*divisorSum X F m (fun i => a+(b.val i:ℕ)) := by
    simp only [subsetCoefficient,Setoid.ker_eq_bot_iff,ite_mul,zero_mul]
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype (p:=fun b : Fin n → Fin h => Function.Injective b)
      (Finset.univ.filter fun b : Fin n → Fin h => Function.Injective b) (by simp) _
  rw [he]
  rw [←Fintype.sum_equiv (Equiv.ofBijective enumeratePerm (enumeratePerm_bijective h n))
    (fun t => (n.factorial:ℝ)⁻¹*divisorSum X F m (fun i => a+((enumeratePerm t).val i:ℕ)))
    _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  unfold unorderedBlock
  apply Finset.sum_congr rfl
  intro S _
  have hd (e : Equiv.Perm (Fin n)) :
      divisorSum X F m (fun i => a+((enumeratePerm (S,e)).val i:ℕ))=
      divisorSum X F m (fun i => a+(subsetEnumeration S i:ℕ)) :=
    divisorSum_perm_orthant hX F hsym e (fun i => a+(subsetEnumeration S i:ℕ))
  simp only [hd,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hn : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

noncomputable def unorderedWeight (tau lam : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (X m : ℕ) : ℝ :=
  ∑ j : Fin (k+1), unorderedBlock X (blockLength lam X) (blockLength lam X+1)
    (cumulativeProfile tau (f j)) m

theorem orderedWeight_eq_unordered {tau lam : ℝ} {k X : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (hX : 2≤X) (m : ℕ) : orderedWeight tau lam k f X m=unorderedWeight tau lam k f X m := by
  unfold orderedWeight unorderedWeight
  apply Finset.sum_congr rfl
  intro j _
  have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
  exact weightedBlock_eq_unordered hX _ (cumulativeProfile_perm_orthant _ hfj.2.2.1 hfj.2.2.2)

theorem unorderedWeight_second_limit {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => average X (fun m => unorderedWeight tau lam k f X m^2))
      atTop (𝓝 (familyW lam k f)) := by
  apply (orderedWeight_second_limit f hf htau htau2 hlam).congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  congr 1
  funext m
  rw [orderedWeight_eq_unordered f hf hX m]

theorem unorderedWeight_fourth_bound {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (htau4 : 4*tau<1) (hlam : 0<lam) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ X : ℕ in atTop,
      average X (fun m => unorderedWeight tau lam k f X m^4)≤M := by
  obtain ⟨M,hM,h⟩ := orderedWeight_fourth_bound f hf htau htau4 hlam
  refine ⟨M,hM,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with X hX hX2
  simpa only [orderedWeight_eq_unordered f hf hX2] using hX

noncomputable def separatedOffsets (s h : ℕ) : Fin (s+1) → ℕ :=
  Fin.snoc (fun _ => h+1) 1

theorem separatedBox_mem {s h : ℕ} (u : Fin s → Fin h) (c : Fin h) :
    Fin.snoc u c∈distinctBox (fun j => (separatedOffsets s h j:ℤ)) ↔
      u∈distinctBox (fun _ : Fin s => ((h+1:ℕ):ℤ)) := by
  classical
  simp only [distinctBox,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hu i j hij
    have he : boxTuple (fun j => (separatedOffsets s h j:ℤ)) (Fin.snoc u c) i.castSucc=
        boxTuple (fun j => (separatedOffsets s h j:ℤ)) (Fin.snoc u c) j.castSucc := by
      simpa [boxTuple,separatedOffsets] using hij
    exact Fin.castSucc_injective s (hu he)
  · intro hu i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
        have hj := (u j).isLt
        have hc := c.isLt
        simp only [boxTuple,separatedOffsets,Fin.snoc_last,Fin.snoc_castSucc,Nat.cast_one,Nat.cast_add] at hij
        omega
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        have hi := (u i).isLt
        have hc := c.isLt
        simp only [boxTuple,separatedOffsets,Fin.snoc_last,Fin.snoc_castSucc,Nat.cast_one,Nat.cast_add] at hij
        omega
      | cast j =>
        congr 1
        apply hu
        simpa [boxTuple,separatedOffsets] using hij

noncomputable def separatedBoxEquiv (s h : ℕ) :
    ({u // u∈distinctBox (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ))} × Fin h) ≃
    {u // u∈distinctBox (s:=s+1) (h:=h) (fun j => (separatedOffsets s h j:ℤ))} where
  toFun t := ⟨Fin.snoc t.1.1 t.2,(separatedBox_mem t.1.1 t.2).mpr t.1.2⟩
  invFun v := (⟨Fin.init v.1,by
      have hv : Fin.snoc (Fin.init v.1) (v.1 (Fin.last s))=v.1 := Fin.snoc_init_self v.1
      exact (separatedBox_mem _ _).mp (hv.symm ▸ v.2)⟩,v.1 (Fin.last s))
  left_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [Fin.init]
    · simp
  right_inv v := by
    apply Subtype.ext
    exact Fin.snoc_init_self v.1

theorem separated_double_sum {s h : ℕ} (F : (Fin (s+1) → Fin h) → ℂ) :
    (∑ u∈distinctBox (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ)),∑ c : Fin h,F (Fin.snoc u c))=
      ∑ v∈distinctBox (s:=s+1) (h:=h) (fun j => (separatedOffsets s h j:ℤ)),F v := by
  classical
  conv_lhs => rw [←Finset.sum_coe_sort]
  conv_rhs => rw [←Finset.sum_coe_sort]
  calc
    _ = ∑ t : {u // u∈distinctBox (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ))} × Fin h,
      F (Fin.snoc t.1.val t.2) := (Fintype.sum_prod_type _).symm
    _ = _ := Fintype.sum_equiv (separatedBoxEquiv s h) _ _ (fun _ => rfl)

theorem pattern_marked_sum_eq_box {n : ℕ} (r : Setoid (Fin n)) (h X : ℕ)
    (F : (Fin n → ℝ) → ℝ) :
    (∑ b∈patternClass (α:=Fin h) r,∑ c : Fin h,
      (average X (fun m => divisorSum X F m (fun i => h+1+(b i:ℕ))*theta (m+(1+(c:ℕ)))):ℂ)/(Real.log X:ℂ))=
    ∑ v∈distinctBox (s:=Fintype.card (Quotient r)+1) (h:=h)
      (fun j => (separatedOffsets (Fintype.card (Quotient r)) h j:ℤ)),
      (average X (fun m => divisorSum X F m
        (patternBoxShifts (patternLabels r) (fun j => separatedOffsets _ h j.castSucc)
          (fun j => v j.castSucc))*
        theta (m+(separatedOffsets (Fintype.card (Quotient r)) h (Fin.last (Fintype.card (Quotient r)))+(v (Fin.last _):ℕ)))):ℂ)/(Real.log X:ℂ) := by
  classical
  rw [←separated_double_sum]
  simp only [separatedOffsets,Fin.snoc_castSucc,Fin.snoc_last]
  conv_lhs => rw [←Finset.sum_coe_sort]
  conv_rhs => rw [←Finset.sum_coe_sort]
  apply Fintype.sum_equiv (patternTupleEquiv r h ((h+1:ℕ):ℤ))
  intro b
  have he := patternTupleEquiv_labels r h (h+1) b
  simp only [he]

theorem separatedOffsets_eventually {lam : ℝ} (hlam : 0<lam) (s : ℕ) :
    ∀ᶠ X : ℕ in atTop,∀ j,separatedOffsets s (blockLength lam X) j≤2*blockLength lam X := by
  filter_upwards [blockOffset_eventually hlam] with X hX j
  cases j using Fin.lastCases with
  | last => simp only [separatedOffsets,Fin.snoc_last]; omega
  | cast j => simpa only [separatedOffsets,Fin.snoc_castSucc] using hX

theorem marked_pattern_limit (hBV : BombieriVinogradov) {n : ℕ}
    {lam : ℝ} (hlam : 0<lam) (r : Setoid (Fin n))
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : HasBudget F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X : ℕ => ∑ b∈patternClass (α:=Fin (blockLength lam X)) r,∑ c : Fin (blockLength lam X),
      (average X (fun m => divisorSum X F m (fun i => blockLength lam X+1+(b i:ℕ))*
        theta (m+(1+(c:ℕ)))):ℂ)/(Real.log X:ℂ)) atTop
      (𝓝 ((lam:ℂ)^(Fintype.card (Quotient r)+1)*kernelConstant
        (sourceFourier (fourierCoordinateSum (Fin n))
          (fun v => (F v.ofLp:ℂ)) hF hFs)
        (shiftFamily (fun i => (numericPattern r i:ℤ))))) := by
  have hh := marked_box_pattern_limit hBV hlam (patternLabels r) (patternLabels_surjective r)
    (fun X => separatedOffsets _ (blockLength lam X)) (separatedOffsets_eventually hlam _)
    F rho hrho hrhohalf hbudget hF hFs M hM hbound
  apply hh.congr'
  exact Eventually.of_forall fun X => (pattern_marked_sum_eq_box r _ X F).symm

noncomputable def orderedDetector (X h m : ℕ) : ℝ :=
  (∑ c : Fin h,theta (m+(1+(c:ℕ))))/Real.log X

theorem average_div (X : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    average X (fun m => f m/a)=average X f/a := by
  simpa only [div_eq_mul_inv,mul_comm] using average_const_mul X a⁻¹ f

theorem markedBlock_average_expansion {n X h : ℕ}
    (F : (Fin n → ℝ) → ℝ) (k : Setoid (Fin n) → ℝ) :
    (average X (fun m => weightedBlock X h (h+1) F k m*orderedDetector X h m):ℂ)=
      ∑ b : Fin n → Fin h,(k (Setoid.ker b):ℂ)*∑ c : Fin h,
        (average X (fun m => divisorSum X F m (fun i => h+1+(b i:ℕ))*theta (m+(1+(c:ℕ)))):ℂ)/(Real.log X:ℂ) := by
  classical
  have he (m : ℕ) : weightedBlock X h (h+1) F k m*orderedDetector X h m=
      ∑ b : Fin n → Fin h,∑ c : Fin h,
        k (Setoid.ker b)*(divisorSum X F m (fun i => h+1+(b i:ℕ))*theta (m+(1+(c:ℕ))))/Real.log X := by
    unfold weightedBlock orderedDetector
    rw [←mul_div_assoc,Finset.sum_mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    rw [mul_assoc]
  simp only [he,average_finset_sum,average_div,average_const_mul,
    Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.mul_sum,mul_div_assoc]

theorem markedBlock_average_limit (hBV : BombieriVinogradov) {n : ℕ}
    {lam : ℝ} (hlam : 0<lam)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : HasBudget F rho)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (k : Setoid (Fin n) → ℝ) :
    Tendsto (fun X : ℕ => (average X (fun m =>
      weightedBlock X (blockLength lam X) (blockLength lam X+1) F k m*
        orderedDetector X (blockLength lam X) m):ℂ)) atTop
      (𝓝 (∑ r : Setoid (Fin n),(k r:ℂ)*((lam:ℂ)^(Fintype.card (Quotient r)+1)*kernelConstant
        (sourceFourier (fourierCoordinateSum (Fin n))
          (fun v => (F v.ofLp:ℂ)) (realEuclidean_compact F hF) (realEuclidean_smooth F hFs))
        (equalityPatternFamily r)))) := by
  classical
  obtain ⟨M,hM⟩ := hFs.continuous.bounded_above_of_compact_support hF
  have hh := tendsto_finsetSum Finset.univ (fun r _ =>
    (marked_pattern_limit hBV hlam r F rho hrho hrhohalf hbudget
      (realEuclidean_compact F hF) (realEuclidean_smooth F hFs) M
      ((norm_nonneg (F 0)).trans (hM 0)) (fun v _ => by simpa only [Real.norm_eq_abs] using hM v)).const_mul (k r:ℂ))
  apply hh.congr'
  exact Eventually.of_forall (fun X => by
    dsimp only
    rw [markedBlock_average_expansion]
    calc
      (∑ r : Setoid (Fin n), (k r:ℂ)*∑ b∈patternClass (α:=Fin (blockLength lam X)) r,
        ∑ c : Fin (blockLength lam X),
        (average X (fun m => divisorSum X F m (fun i => blockLength lam X+1+(b i:ℕ))*
          theta (m+(1+(c:ℕ)))):ℂ)/(Real.log X:ℂ)) =
        ∑ r : Setoid (Fin n),∑ b∈patternClass (α:=Fin (blockLength lam X)) r,
          (k (Setoid.ker b):ℂ)*∑ c : Fin (blockLength lam X),
            (average X (fun m => divisorSum X F m (fun i => blockLength lam X+1+(b i:ℕ))*
              theta (m+(1+(c:ℕ)))):ℂ)/(Real.log X:ℂ) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        rw [(mem_patternClass r b).mp hb]
      _ = _ := sum_patterns _
    apply Finset.sum_congr (by ext b; simp)
    intro b _
    rfl)

theorem marked_cumulative_pair_limit (hBV : BombieriVinogradov) {n p : ℕ} {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau) :
    Tendsto (fun X : ℕ => (average X (fun m =>
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau f) (subsetCoefficient n) m*
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau g) (subsetCoefficient p) m*
      orderedDetector X (blockLength lam X) m):ℂ))
      atTop (𝓝 ((lam:ℂ)*∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^Fintype.card (Quotient r)*cumulativePatternKernel (tau+tau) (tensorProfile f g)
          (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs) r))) := by
  have hh := markedBlock_average_limit hBV hlam
    (cumulativeProfile (tau+tau) (tensorProfile f g)) (tau+tau) (by positivity) (by linarith)
    (cumulativeProfile_budget _ _ (tensorProfile_tsupport f g hsf hsg))
    (cumulativeProfile_compact _ _ (tensorProfile_compact f g hf hg))
    (cumulativeProfile_smooth _ _ (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs))
    (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p))
  have he : (∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^(Fintype.card (Quotient r)+1)*cumulativePatternKernel (tau+tau) (tensorProfile f g)
          (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs) r))=
      (lam:ℂ)*∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^Fintype.card (Quotient r)*cumulativePatternKernel (tau+tau) (tensorProfile f g)
          (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs) r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_succ]
    ring
  change Tendsto _ _ (𝓝 (∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^(Fintype.card (Quotient r)+1)*cumulativePatternKernel (tau+tau) (tensorProfile f g)
          (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs) r))) at hh
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  congr 2
  funext m
  rw [weightedBlock_cumulative_mul hX _ _ m f g hsf hsg _ _]

theorem marked_cumulative_square_limit (hBV : BombieriVinogradov) {n : ℕ} {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsym : SymmetricFunction f) :
    Tendsto (fun X : ℕ => average X (fun m =>
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau f) (subsetCoefficient n) m^2*
      orderedDetector X (blockLength lam X) m))
      atTop (𝓝 (lam*alpha lam n*l2Mass f)) := by
  have hh := marked_cumulative_pair_limit hBV htau htau2 hlam f f hf hf hfs hfs hsf hsf
  rw [cumulative_square_pattern_sum lam f hf hfs hsf hsym] at hh
  have hh' := Complex.continuous_re.continuousAt.tendsto.comp hh
  simpa [Function.comp_def,Complex.mul_re,←pow_two,mul_assoc] using hh'

theorem marked_cumulative_cross_limit (hBV : BombieriVinogradov) {n p : ℕ} (hnp : n≠p) {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau) :
    Tendsto (fun X : ℕ => average X (fun m =>
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau f) (subsetCoefficient n) m*
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau g) (subsetCoefficient p) m*
      orderedDetector X (blockLength lam X) m))
      atTop (𝓝 0) := by
  have hh := marked_cumulative_pair_limit hBV htau htau2 hlam f g hf hg hfs hgs hsf hsg
  rw [cumulative_cross_pattern_sum hnp lam f g hf hg hfs hgs hsf hsg,mul_zero] at hh
  exact Complex.continuous_re.continuousAt.tendsto.comp hh

end LargePrimeGaps

end OAI

end

-- Source module OAI.NumberTheory.PrimeGaps.MarkedMoments
section
namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

theorem orderedWeight_marked_limit (hBV : BombieriVinogradov) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => average X (fun m => orderedWeight tau lam k f X m^2*
      orderedDetector X (blockLength lam X) m))
      atTop (𝓝 (lam*familyW lam k f)) := by
  classical
  let H := fun (j : Fin (k+1)) X m => weightedBlock X (blockLength lam X) (blockLength lam X+1)
       (cumulativeProfile tau (f j)) (subsetCoefficient j) m
  have hp (i j : Fin (k+1)) :
      Tendsto (fun X : ℕ => average X (fun m => H i X m*H j X m*orderedDetector X (blockLength lam X) m)) atTop
        (𝓝 (if i=j then lam*alpha lam i*l2Mass (f i) else 0)) := by
    have hfi := hf.2.1 i (by omega : (i:ℕ)≤k)
    have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
    by_cases hij : i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using marked_cumulative_square_limit hBV htau htau2 hlam
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2
    · simp only [ite_eq_right hij]
      have hne : (i:ℕ)≠(j:ℕ) := fun h => hij (Fin.ext h)
      exact marked_cumulative_cross_limit hBV hne htau htau2 hlam
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1
  have hs := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hp i j
  have he (X : ℕ) : average X (fun m => orderedWeight tau lam k f X m^2*orderedDetector X (blockLength lam X) m)=
      ∑ i : Fin (k+1),∑ j : Fin (k+1),average X (fun m => H i X m*H j X m*orderedDetector X (blockLength lam X) m) := by
    unfold orderedWeight
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum,average_finset_sum]
    rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at hs
  have hv : (∑ i : Fin (k+1),lam*alpha lam i*l2Mass (f i))=lam*familyW lam k f := by
    simp only [mul_assoc,←Finset.mul_sum]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => alpha lam j*l2Mass (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X => (he X).symm)

theorem deleteCoordinate_smooth {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deleteCoordinate f) := by
  let K := (fun v : Fin (n+1) → ℝ => -v (Fin.last n)) '' tsupport f
  have hK : IsCompact K := hf.isCompact.image (continuous_apply _ |>.neg)
  let g : (Fin n → ℝ) → ℝ → ℝ := fun t u => f (Fin.snoc t (-u))
  have hgs : ∀ t u,t∈(Set.univ : Set (Fin n → ℝ)) → u∉K → g t u=0 := by
    intro t u _ hu
    by_contra hn
    apply hu
    refine ⟨Fin.snoc t (-u),subset_tsupport f hn,?_⟩
    simp
  have hsm : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 (-p.2) : Fin (n+1) → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.lastCases with
    | last => simpa using contDiff_snd.neg
    | cast i => simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_fst
  have hh := MeasureTheory.contDiffOn_convolution_right_with_param
    (μ:=volume) (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ hK hgs
    (f:=fun _ : ℝ => (1:ℝ)) (continuous_const.locallyIntegrable) (hfs.comp hsm).contDiffOn
  have hg : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ =>
      ((fun _ : ℝ => (1:ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] g p.1) p.2) := by
    rwa [Set.univ_prod_univ,contDiffOn_univ] at hh
  have H := hg.comp (contDiff_id.prodMk (contDiff_const (c:=(0:ℝ))))
  change ContDiff ℝ ∞ (fun x => ∫ t : ℝ, f (Fin.snoc x t))
  simpa only [Function.comp_def,convolution_def,ContinuousLinearMap.mul_apply',one_mul,
    zero_sub,g,neg_neg,deleteCoordinate,id_eq] using H

theorem deleteCoordinate_tsupport_subset {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : HasCompactSupport f) :
    tsupport (deleteCoordinate f) ⊆
      (fun v : Fin (n+1) → ℝ => fun i : Fin n => v i.castSucc) '' tsupport f := by
  have hk := hf.isCompact.image (continuous_pi (fun i : Fin n => continuous_apply i.castSucc))
  apply closure_minimal _ hk.isClosed
  intro t ht
  by_contra hn
  apply ht
  unfold deleteCoordinate
  apply integral_eq_zero_of_ae
  filter_upwards [] with u
  by_contra hfu
  exact hn ⟨Fin.snoc t u,subset_tsupport f hfu,by ext i; simp⟩

theorem deleteCoordinate_compact {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : HasCompactSupport f) : HasCompactSupport (deleteCoordinate f) := by
  exact (hf.isCompact.image (continuous_pi (fun i : Fin n => continuous_apply i.castSucc))).of_isClosed_subset
    (isClosed_tsupport _) (deleteCoordinate_tsupport_subset f hf)

theorem deleteCoordinate_interior_support {n : ℕ} {tau : ℝ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : HasCompactSupport f)
    (hs : tsupport f⊆positiveSimplex (n+1) tau) :
    tsupport (deleteCoordinate f) ⊆positiveSimplex n tau := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := deleteCoordinate_tsupport_subset f hf ht
  have hv' := hs hv
  refine ⟨fun i => hv'.1 i.castSucc,?_⟩
  have hh : coordinateSum v=coordinateSum (fun i : Fin n => v i.castSucc)+v (Fin.last n) := by
    exact Fin.sum_univ_castSucc (fun i => v i)
  have hp := hv'.1 (Fin.last n)
  linarith [hv'.2]

noncomputable def fixLastPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin 1))).trans finSumFinEquiv)

@[simp] theorem fixLastPerm_castSucc {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    fixLastPerm e i.castSucc=(e i).castSucc := by
  change finSumFinEquiv ((Equiv.sumCongr e (Equiv.refl (Fin 1)))
    (finSumFinEquiv.symm (Fin.castAdd 1 i)))=Fin.castAdd 1 (e i)
  simp

@[simp] theorem fixLastPerm_last {n : ℕ} (e : Equiv.Perm (Fin n)) :
    fixLastPerm e (Fin.last n)=Fin.last n := by
  change finSumFinEquiv ((Equiv.sumCongr e (Equiv.refl (Fin 1)))
    (finSumFinEquiv.symm (Fin.natAdd n (0 : Fin 1))))=Fin.natAdd n (0 : Fin 1)
  simp

theorem deleteCoordinate_symmetric {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hs : SymmetricFunction f) : SymmetricFunction (deleteCoordinate f) := by
  intro e t
  unfold deleteCoordinate
  apply integral_congr_ae
  filter_upwards [] with u
  have he : Fin.snoc (t ∘ e) u=(Fin.snoc t u : Fin (n+1) → ℝ) ∘ fixLastPerm e := by
    ext i
    cases i using Fin.lastCases <;> simp
  rw [he,hs]

theorem pi_restrict_Ici {n : ℕ} (v : Fin n → ℝ) :
    Measure.pi (fun i => volume.restrict (Ici (v i)))=volume.restrict (Ici v) := by
  rw [←Measure.restrict_pi_pi]
  congr 1
  ext x
  simp

theorem integral_Ici_snoc {n : ℕ} (v : Fin (n+1) → ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : IntegrableOn f (Ici v)) :
    (∫ x in Ici v,f x)=∫ y in Ici (fun i : Fin n => v i.castSucc),
      ∫ a in Ici (v (Fin.last n)),f (Fin.snoc y a) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hm := measurePreserving_piFinSuccAbove
    (fun i : Fin (n+1) => volume.restrict (Ici (v i))) (Fin.last n)
  have he : ∀ p : ℝ × (Fin n → ℝ), e.symm p=Fin.snoc p.2 p.1 := by
    intro p
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hfi : Integrable f (Measure.pi (fun i => volume.restrict (Ici (v i)))) := by
    rw [pi_restrict_Ici]
    exact hf
  have hh := hm.symm.integral_comp' f
  have hi := (hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hfi
  dsimp only [e] at he
  simp only [Fin.succAbove_last_apply,he,Function.comp_def,pi_restrict_Ici] at hh hi
  rw [←hh]
  exact integral_prod_symm _ hi

theorem cumulativeProfile_delete_tail {n : ℕ} {tau : ℝ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : HasCompactSupport f)
    (hfs : ContDiff ℝ ∞ f) (hs : tsupport f⊆positiveSimplex (n+1) tau)
    (v : Fin n → ℝ) (hv : ∀ i,0≤v i) :
    cumulativeProfile tau f (Fin.snoc v 0)=cumulativeProfile tau (deleteCoordinate f) v := by
  have hs' := deleteCoordinate_interior_support f hf hs
  rw [cumulativeProfile_tail tau f hs,cumulativeProfile_tail tau _ hs' _ hv]
  · rw [integral_Ici_snoc _ _ (hfs.continuous.integrable_of_hasCompactSupport hf).integrableOn]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    exact (deleteCoordinate_eq_orthant_integral (fun _ h => (hs (subset_tsupport f h)).1) t).symm
  · intro i
    cases i using Fin.lastCases <;> simp [hv]

noncomputable def deletedFamily (f : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (j : ℕ) (t : Fin j → ℝ) : ℝ := f j t+deleteCoordinate (f (j+1)) t

theorem AdmissibleFamily.all_properties {tau : ℝ} {k : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f) (j : ℕ) :
    ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j)⊆positiveSimplex j tau ∧ SymmetricFunction (f j) := by
  by_cases hj : j≤k
  · exact hf.2.1 j hj
  · rw [hf.2.2 j (by omega)]
    refine ⟨contDiff_const,HasCompactSupport.zero,by simp,?_⟩
    intro e v
    rfl

theorem deletedFamily_admissible {tau : ℝ} {k : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f) :
    AdmissibleFamily tau k (deletedFamily f) := by
  refine ⟨hf.1,?_,?_⟩
  · intro j _
    obtain ⟨hjs,hjc,hjt,hjy⟩ := hf.all_properties j
    obtain ⟨hns,hnc,hnt,hny⟩ := hf.all_properties (j+1)
    refine ⟨hjs.add (deleteCoordinate_smooth _ hnc hns),
      hjc.add (deleteCoordinate_compact _ hnc),?_,?_⟩
    · exact (tsupport_add (f j) (deleteCoordinate (f (j+1)))).trans
        (Set.union_subset hjt (deleteCoordinate_interior_support _ hnc hnt))
    · intro e v
      exact congrArg₂ (·+·) (hjy e v) (deleteCoordinate_symmetric _ hny e v)
  · intro j hj
    have h1 := hf.2.2 j hj
    have h2 := hf.2.2 (j+1) (by omega)
    ext t
    simp [deletedFamily,h1,h2]

theorem cumulativeProfile_deletedFamily {tau : ℝ} {k : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f)
    (j : ℕ) (v : Fin j → ℝ) (hv : ∀ i,0≤v i) :
    cumulativeProfile tau (deletedFamily f j) v=
      cumulativeProfile tau (f j) v+cumulativeProfile tau (f (j+1)) (Fin.snoc v 0) := by
  obtain ⟨hjs,hjc,hjt,hjy⟩ := hf.all_properties j
  obtain ⟨hns,hnc,hnt,hny⟩ := hf.all_properties (j+1)
  have hg := (deletedFamily_admissible hf).all_properties j
  rw [cumulativeProfile_delete_tail _ hnc hns hnt v hv,
    cumulativeProfile_tail tau _ hg.2.2.1 _ hv,cumulativeProfile_tail tau _ hjt _ hv,
    cumulativeProfile_tail tau _ (deleteCoordinate_interior_support _ hnc hnt) _ hv]
  exact integral_add (hjs.continuous.integrable_of_hasCompactSupport hjc).integrableOn
    ((deleteCoordinate_smooth _ hnc hns).continuous.integrable_of_hasCompactSupport
      (deleteCoordinate_compact _ hnc)).integrableOn

theorem divisorSum_add {n : ℕ} (X M : ℕ) (F G : (Fin n → ℝ) → ℝ) (b : Fin n → ℕ) :
    divisorSum X (F+G) M b=divisorSum X F M b+divisorSum X G M b := by
  simp only [divisorSum,divisorCoefficient,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem divisorSum_internal_family_delete {tau : ℝ} {k X M a : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f)
    (htau : tau<1) (hX : 2≤X) (hM : X<M+a) (hp : Nat.Prime (M+a))
    (j : ℕ) (b : Fin j → ℕ) :
    divisorSum X (cumulativeProfile tau (f j)) M b+
      divisorSum X (cumulativeProfile tau (f (j+1))) M (Fin.snoc b a)=
      divisorSum X (cumulativeProfile tau (deletedFamily f j)) M b := by
  have hn := hf.all_properties (j+1)
  rw [divisorSum_prime_delete hX hM hp _ htau (cumulativeProfile_budget tau _ hn.2.2.1)]
  rw [←divisorSum_add]
  apply divisorSum_congr_orthant hX
  intro v hv
  exact (cumulativeProfile_deletedFamily hf j v hv).symm

theorem orderedDetector_eq_detector (X h m : ℕ) :
    orderedDetector X h m=detector X (Finset.Ioc 0 h) m := by
  unfold orderedDetector detector
  congr 1
  have he : Finset.Ioc 0 h=Finset.Ico 1 (h+1) := by
    ext i
    simp only [Finset.mem_Ioc,Finset.mem_Ico]
    omega
  rw [he,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_right]
  exact Fin.sum_univ_eq_sum_range (fun c : ℕ => theta (m+(1+c))) h

theorem unorderedWeight_external_marked_limit (hBV : BombieriVinogradov) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => average X (fun m => unorderedWeight tau lam k f X m^2*
      detector X (Finset.Ioc 0 (blockLength lam X)) m))
      atTop (𝓝 (lam*familyW lam k f)) := by
  apply (orderedWeight_marked_limit hBV f hf htau htau2 hlam).congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  simp only [orderedWeight_eq_unordered f hf hX,orderedDetector_eq_detector]

noncomputable def setDivisor (F : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (X M h a : ℕ) (S : Finset (Fin h)) : ℝ :=
  divisorSum X (F S.card) M (fun i => a+(subsetEnumeration ⟨S,rfl⟩ i:ℕ))

theorem subsetEnumeration_range {h n : ℕ} (S : {S : Finset (Fin h) // S.card=n}) :
    Set.range (subsetEnumeration S)=(S.val : Set (Fin h)) := by
  ext x
  have hh := Finset.ext_iff.mp (subsetEnumeration_image S) x
  simpa only [Set.mem_range,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_coe] using hh

theorem setDivisor_eq_enumeration {X M h a n : ℕ} (hX : 2≤X)
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (hF : ∀ j (e : Equiv.Perm (Fin j)) v,(∀ i,0≤v i) → F j (v ∘ e)=F j v)
    (S : Finset (Fin h)) (hn : S.card=n) (b : Fin n → Fin h)
    (hb : Function.Injective b) (hr : Set.range b=(S:Set (Fin h))) :
    setDivisor F X M h a S=divisorSum X (F n) M (fun i => a+(b i:ℕ)) := by
  subst n
  obtain ⟨e,he⟩ := injective_same_range_perm (subsetEnumeration ⟨S,rfl⟩) b hb
    ((subsetEnumeration_range ⟨S,rfl⟩).trans hr.symm)
  rw [he]
  exact (divisorSum_perm_orthant hX (F S.card) (hF S.card) e
    (fun i => a+(subsetEnumeration ⟨S,rfl⟩ i:ℕ))).symm

theorem snoc_subsetEnumeration_injective {h : ℕ} (S : Finset (Fin h)) {c : Fin h} (hc : c∉S) :
    Function.Injective (Fin.snoc (subsetEnumeration ⟨S,rfl⟩) c) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.snoc_last,Fin.snoc_castSucc] at hij
      have hj : subsetEnumeration ⟨S,rfl⟩ j∈S := by
        have hh : subsetEnumeration ⟨S,rfl⟩ j∈Set.range (subsetEnumeration ⟨S,rfl⟩) := ⟨j,rfl⟩
        rwa [subsetEnumeration_range] at hh
      exact False.elim (hc (hij.symm ▸ hj))
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last,Fin.snoc_castSucc] at hij
      have hi : subsetEnumeration ⟨S,rfl⟩ i∈S := by
        have hh : subsetEnumeration ⟨S,rfl⟩ i∈Set.range (subsetEnumeration ⟨S,rfl⟩) := ⟨i,rfl⟩
        rwa [subsetEnumeration_range] at hh
      exact False.elim (hc (hij ▸ hi))
    | cast j =>
      simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc ((subsetEnumeration ⟨S,rfl⟩).injective hij)

theorem snoc_subsetEnumeration_range {h : ℕ} (S : Finset (Fin h)) (c : Fin h) :
    Set.range (Fin.snoc (subsetEnumeration ⟨S,rfl⟩) c)=↑(insert c S : Finset (Fin h)) := by
  ext x
  simp only [Set.mem_range,Finset.mem_coe,Finset.mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      right
      simp only [Fin.snoc_castSucc]
      have hh : subsetEnumeration ⟨S,rfl⟩ i∈Set.range (subsetEnumeration ⟨S,rfl⟩) := ⟨i,rfl⟩
      rwa [subsetEnumeration_range] at hh
  · rintro (rfl | hx)
    · exact ⟨Fin.last _,by simp⟩
    · have hx' : x∈Set.range (subsetEnumeration ⟨S,rfl⟩) := by rwa [subsetEnumeration_range]
      obtain ⟨i,rfl⟩ := hx'
      exact ⟨i.castSucc,by simp⟩

theorem setDivisor_insert_eq_snoc {X M h a : ℕ} (hX : 2≤X)
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (hF : ∀ j (e : Equiv.Perm (Fin j)) v,(∀ i,0≤v i) → F j (v ∘ e)=F j v)
    (S : Finset (Fin h)) {c : Fin h} (hc : c∉S) :
    setDivisor F X M h a (insert c S)=
      divisorSum X (F (S.card+1)) M
        (Fin.snoc (fun i => a+(subsetEnumeration ⟨S,rfl⟩ i:ℕ)) (a+(c:ℕ))) := by
  rw [setDivisor_eq_enumeration hX F hF _ (Finset.card_insert_of_notMem hc)
    _ (snoc_subsetEnumeration_injective S hc) (snoc_subsetEnumeration_range S c)]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp

noncomputable def finiteSubsetWeight (tau : ℝ) (f : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (X M h a : ℕ) (B : Finset (Fin h)) : ℝ :=
  ∑ S∈B.powerset,setDivisor (fun j => cumulativeProfile tau (f j)) X M h a S

theorem finiteSubsetWeight_prime_delete {tau : ℝ} {k X M h a : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f)
    (htau : tau<1) (hX : 2≤X) (c : Fin h) (hM : X<M+(a+(c:ℕ)))
    (hp : Nat.Prime (M+(a+(c:ℕ)))) :
    finiteSubsetWeight tau f X M h a Finset.univ=
      finiteSubsetWeight tau (deletedFamily f) X M h a (Finset.univ.erase c) := by
  classical
  have hsym : ∀ j (e : Equiv.Perm (Fin j)) v,(∀ i,0≤v i) →
      cumulativeProfile tau (f j) (v ∘ e)=cumulativeProfile tau (f j) v := by
    intro j
    have hj := hf.all_properties j
    exact cumulativeProfile_perm_orthant _ hj.2.2.1 hj.2.2.2
  have he : (Finset.univ : Finset (Fin h))=insert c (Finset.univ.erase c) := by simp
  unfold finiteSubsetWeight
  conv_lhs => rw [he,Finset.sum_powerset_insert (Finset.notMem_erase c Finset.univ),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hc : c∉S := fun h => Finset.notMem_erase c Finset.univ ((Finset.mem_powerset.mp hS) h)
  rw [setDivisor_insert_eq_snoc hX _ hsym S hc]
  exact divisorSum_internal_family_delete hf htau hX hM hp S.card _

theorem setDivisor_fixed_card {X M h a n : ℕ}
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ) (S : Finset (Fin h)) (hn : S.card=n) :
    setDivisor F X M h a S=
      divisorSum X (F n) M (fun i => a+(subsetEnumeration ⟨S,hn⟩ i:ℕ)) := by
  subst n
  rfl

theorem setDivisor_level_sum (X M h a n : ℕ)
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ) :
    (∑ S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin h)),setDivisor F X M h a S)=
      unorderedBlock X h a (F n) M := by
  classical
  rw [Finset.sum_subtype (p:=fun S : Finset (Fin h) => S.card=n)
    (Finset.powersetCard n Finset.univ) (by intro S; simp)]
  unfold unorderedBlock
  apply Finset.sum_congr rfl
  intro S _
  exact setDivisor_fixed_card F S.val S.property

@[simp] theorem cumulativeProfile_zero (tau : ℝ) (n : ℕ) :
    cumulativeProfile tau (0 : (Fin n → ℝ) → ℝ)=0 := by
  ext v
  simp [cumulativeProfile,cumulativeExtension,convolution_def]

@[simp] theorem divisorSum_zero (X M : ℕ) {n : ℕ} (b : Fin n → ℕ) :
    divisorSum X (0 : (Fin n → ℝ) → ℝ) M b=0 := by
  simp [divisorSum,divisorCoefficient]

@[simp] theorem unorderedBlock_zero (X h a M n : ℕ) :
    unorderedBlock X h a (0 : (Fin n → ℝ) → ℝ) M=0 := by
  simp [unorderedBlock]

theorem finiteSubsetWeight_eq_unordered_levels {tau : ℝ} {k X M h a : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f) (hk : k≤h) :
    finiteSubsetWeight tau f X M h a Finset.univ=
      ∑ j : Fin (k+1),unorderedBlock X h a (cumulativeProfile tau (f j)) M := by
  unfold finiteSubsetWeight
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ,Fintype.card_fin,setDivisor_level_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => unorderedBlock X h a (cumulativeProfile tau (f j)) M) (k+1)]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : k+1≤h+1))
  intro j _ hj
  have hjk : k<j := by simp only [Finset.mem_range,not_lt] at hj; omega
  rw [hf.2.2 j hjk,cumulativeProfile_zero,unorderedBlock_zero]

theorem unorderedWeight_eq_finiteSubsetWeight {tau lam : ℝ} {k X M : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f)
    (hk : k≤blockLength lam X) :
    unorderedWeight tau lam k f X M=
      finiteSubsetWeight tau f X M (blockLength lam X) (blockLength lam X+1) Finset.univ := by
  exact (finiteSubsetWeight_eq_unordered_levels hf hk).symm

noncomputable def restrictedUnorderedBlock {n : ℕ} (X h a : ℕ)
    (F : (Fin n → ℝ) → ℝ) (B : Finset (Fin h)) (m : ℕ) : ℝ :=
  ∑ S : {S : Finset (Fin h) // S.card=n},
    if S.val⊆B then divisorSum X F m (fun i => a+(subsetEnumeration S i:ℕ)) else 0

noncomputable def restrictedBlock {n : ℕ} (X h a : ℕ)
    (F : (Fin n → ℝ) → ℝ) (A : Setoid (Fin n) → ℝ) (B : Finset (Fin h)) (m : ℕ) : ℝ :=
  ∑ b : Fin n → Fin h,A (Setoid.ker b)*
    (if ∀ i,b i∈B then divisorSum X F m (fun i => a+(b i:ℕ)) else 0)

theorem enumeratePerm_subset_iff {h n : ℕ}
    (S : {S : Finset (Fin h) // S.card=n}) (e : Equiv.Perm (Fin n)) (B : Finset (Fin h)) :
    (∀ i,(enumeratePerm (S,e)).val i∈B) ↔ S.val⊆B := by
  constructor
  · intro hi x hx
    rw [←enumeratePerm_image (S,e)] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hi i
  · intro hS i
    apply hS
    rw [←enumeratePerm_image (S,e)]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem restrictedBlock_eq_unordered {n X h a m : ℕ} (hX : 2≤X)
    (F : (Fin n → ℝ) → ℝ) (B : Finset (Fin h))
    (hsym : ∀ (e : Equiv.Perm (Fin n)) v,(∀ i,0≤v i) → F (v ∘ e)=F v) :
    restrictedBlock X h a F (subsetCoefficient n) B m=restrictedUnorderedBlock X h a F B m := by
  classical
  unfold restrictedBlock
  have he : (∑ b : Fin n → Fin h,subsetCoefficient n (Setoid.ker b)*
      (if ∀ i,b i∈B then divisorSum X F m (fun i => a+(b i:ℕ)) else 0))=
      ∑ b : {b : Fin n → Fin h // Function.Injective b},
        (n.factorial:ℝ)⁻¹*(if ∀ i,b.val i∈B then divisorSum X F m (fun i => a+(b.val i:ℕ)) else 0) := by
    simp only [subsetCoefficient,Setoid.ker_eq_bot_iff,ite_mul,zero_mul]
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype (p:=fun b : Fin n → Fin h => Function.Injective b)
      (Finset.univ.filter fun b : Fin n → Fin h => Function.Injective b) (by simp) _
  rw [he]
  rw [←Fintype.sum_equiv (Equiv.ofBijective enumeratePerm (enumeratePerm_bijective h n))
    (fun t => (n.factorial:ℝ)⁻¹*(if ∀ i,(enumeratePerm t).val i∈B then
      divisorSum X F m (fun i => a+((enumeratePerm t).val i:ℕ)) else 0)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  unfold restrictedUnorderedBlock
  apply Finset.sum_congr rfl
  intro S _
  have hd (e : Equiv.Perm (Fin n)) :
      divisorSum X F m (fun i => a+((enumeratePerm (S,e)).val i:ℕ))=
      divisorSum X F m (fun i => a+(subsetEnumeration S i:ℕ)) :=
    divisorSum_perm_orthant hX F hsym e (fun i => a+(subsetEnumeration S i:ℕ))
  simp only [hd,enumeratePerm_subset_iff,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hn : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [←mul_assoc, mul_inv_cancel₀ hn,one_mul]

theorem setDivisor_subset_level_sum (X M h a n : ℕ)
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ) (B : Finset (Fin h)) :
    (∑ S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin h)),
      if S⊆B then setDivisor F X M h a S else 0)=
      restrictedUnorderedBlock X h a (F n) B M := by
  classical
  rw [Finset.sum_subtype (p:=fun S : Finset (Fin h) => S.card=n)
    (Finset.powersetCard n Finset.univ) (by intro S; simp)]
  unfold restrictedUnorderedBlock
  apply Finset.sum_congr rfl
  intro S _
  rw [setDivisor_fixed_card F S.val S.property]

@[simp] theorem restrictedUnorderedBlock_zero (X h a M n : ℕ) (B : Finset (Fin h)) :
    restrictedUnorderedBlock X h a (0 : (Fin n → ℝ) → ℝ) B M=0 := by
  simp [restrictedUnorderedBlock]

end LargePrimeGaps

end OAI

end

-- Source module OAI.NumberTheory.PrimeGaps.RestrictedWeights
section
namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

theorem finiteSubsetWeight_eq_restricted_levels {tau : ℝ} {k X M h a : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f) (hk : k≤h)
    (B : Finset (Fin h)) :
    finiteSubsetWeight tau f X M h a B=
      ∑ j : Fin (k+1),restrictedUnorderedBlock X h a (cumulativeProfile tau (f j)) B M := by
  classical
  unfold finiteSubsetWeight
  have he : B.powerset=(Finset.univ.powerset : Finset (Finset (Fin h))).filter (fun S => S⊆B) := by
    ext S
    simp
  rw [he,Finset.sum_filter,Finset.sum_powerset]
  simp only [Finset.card_univ,Fintype.card_fin,setDivisor_subset_level_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => restrictedUnorderedBlock X h a (cumulativeProfile tau (f j)) B M) (k+1)]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : k+1≤h+1))
  intro j _ hj
  have hjk : k<j := by simp only [Finset.mem_range,not_lt] at hj; omega
  rw [hf.2.2 j hjk,cumulativeProfile_zero,restrictedUnorderedBlock_zero]

noncomputable def restrictedWeight (tau lam : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (X m : ℕ) (c : Fin (blockLength lam X)) : ℝ :=
  ∑ j : Fin (k+1),restrictedBlock X (blockLength lam X) (blockLength lam X+1)
    (cumulativeProfile tau (f j)) (subsetCoefficient j) (Finset.univ.erase c) m

theorem restrictedWeight_eq_finiteSubsetWeight {tau lam : ℝ} {k X m : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f)
    (hX : 2≤X) (hk : k≤blockLength lam X) (c : Fin (blockLength lam X)) :
    restrictedWeight tau lam k f X m c=
      finiteSubsetWeight tau f X m (blockLength lam X) (blockLength lam X+1) (Finset.univ.erase c) := by
  rw [finiteSubsetWeight_eq_restricted_levels hf hk]
  unfold restrictedWeight
  apply Finset.sum_congr rfl
  intro j _
  have hj := hf.all_properties j
  exact restrictedBlock_eq_unordered hX _ _ (cumulativeProfile_perm_orthant _ hj.2.2.1 hj.2.2.2)

theorem unorderedWeight_prime_delete {tau lam : ℝ} {k X m : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : AdmissibleFamily tau k f)
    (htau : tau<1) (hX : 2≤X) (hk : k≤blockLength lam X) (hm : X < m)
    (c : Fin (blockLength lam X)) (hp : Nat.Prime (m+(blockLength lam X+1+(c:ℕ)))) :
    unorderedWeight tau lam k f X m=restrictedWeight tau lam k (deletedFamily f) X m c := by
  rw [unorderedWeight_eq_finiteSubsetWeight hf hk,
    restrictedWeight_eq_finiteSubsetWeight (deletedFamily_admissible hf) hX hk]
  exact finiteSubsetWeight_prime_delete hf htau hX c (by omega) hp

theorem coincident_double_sum {s h : ℕ} (a : ℤ) (F : (Fin (s+1) → Fin h) → ℂ) :
    (∑ u∈distinctBox (s:=s) (h:=h) (fun _ => a),∑ c : Fin h,
       if ∀ j,u j≠c then F (Fin.snoc u c) else 0)=
      ∑ v∈distinctBox (s:=s+1) (h:=h) (fun _ => a),F v := by
  classical
  simp only [distinctBox,Finset.sum_filter,constant_boxTuple_injective_iff]
  have he (u : Fin s → Fin h) :
      (if Function.Injective u then ∑ c : Fin h,if ∀ j,u j≠c then F (Fin.snoc u c) else 0 else 0)=
        ∑ c : Fin h,if Function.Injective u ∧ c∉Set.range u then F (Fin.snoc u c) else 0 := by
    by_cases hu : Function.Injective u <;> simp [hu,Set.mem_range]
  simp only [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ t : Fin h × (Fin s → Fin h),
        if Function.Injective t.2 ∧ t.1∉Set.range t.2 then F (Fin.snoc t.2 t.1) else 0 :=
      (Fintype.sum_prod_type _).symm
    _ = _ := by
      apply Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (s+1) => Fin h))
      intro t
      change (if Function.Injective t.2 ∧ t.1∉Set.range t.2 then F (Fin.snoc t.2 t.1) else 0)=
        (if Function.Injective (Fin.snoc t.2 t.1) then F (Fin.snoc t.2 t.1) else 0)
      exact if_congr Fin.snoc_injective_iff.symm rfl rfl

theorem patternTupleEquiv_avoid {n h : ℕ} (r : Setoid (Fin n)) (a : ℕ)
    (b : {b // b∈patternClass (α:=Fin h) r}) (c : Fin h) :
    (∀ i,b.val i≠c) ↔ ∀ j,(patternTupleEquiv r h a b).val j≠c := by
  constructor
  · intro hb j
    obtain ⟨i,hi⟩ := (patternLabels_surjective r) j
    have he := congrFun (patternTupleEquiv_labels r h a b) i
    simp only [patternBoxShifts,hi] at he
    have hv : (patternTupleEquiv r h a b).val j=b.val i := by
      apply Fin.ext
      omega
    simpa only [hv] using hb i
  · intro hb i
    have he := congrFun (patternTupleEquiv_labels r h a b) i
    simp only [patternBoxShifts] at he
    have hv : (patternTupleEquiv r h a b).val (patternLabels r i)=b.val i := by
      apply Fin.ext
      omega
    simpa only [hv] using hb (patternLabels r i)

theorem pattern_restricted_marked_sum_eq_box {n : ℕ} (r : Setoid (Fin n)) (h X : ℕ)
    (F : (Fin n → ℝ) → ℝ) :
    (∑ b∈patternClass (α:=Fin h) r,∑ c : Fin h,if ∀ i,b i≠c then
      (average X (fun m => divisorSum X F m (fun i => h+1+(b i:ℕ))*theta (m+(h+1+(c:ℕ)))):ℂ)/(Real.log X:ℂ)
      else 0)=
    ∑ v∈distinctBox (s:=Fintype.card (Quotient r)+1) (h:=h) (fun _ => ((h+1:ℕ):ℤ)),
      (average X (fun m => divisorSum X F m
        (patternBoxShifts (patternLabels r) (fun _ => h+1) (fun j => v j.castSucc))*
        theta (m+(h+1+(v (Fin.last _):ℕ)))):ℂ)/(Real.log X:ℂ) := by
  classical
  rw [←coincident_double_sum]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  conv_lhs => rw [←Finset.sum_coe_sort]
  conv_rhs => rw [←Finset.sum_coe_sort]
  apply Fintype.sum_equiv (patternTupleEquiv r h ((h+1:ℕ):ℤ))
  intro b
  rw [patternTupleEquiv_labels r h (h+1) b]
  apply Finset.sum_congr rfl
  intro c _
  simp only [←patternTupleEquiv_avoid r (h+1) b c]

theorem restricted_marked_pattern_limit (hBV : BombieriVinogradov) {n : ℕ}
    {lam : ℝ} (hlam : 0<lam) (r : Setoid (Fin n))
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : HasBudget F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X : ℕ => ∑ b∈patternClass (α:=Fin (blockLength lam X)) r,∑ c : Fin (blockLength lam X),
      if ∀ i,b i≠c then (average X (fun m => divisorSum X F m (fun i => blockLength lam X+1+(b i:ℕ))*
        theta (m+(blockLength lam X+1+(c:ℕ)))):ℂ)/(Real.log X:ℂ) else 0) atTop
      (𝓝 ((lam:ℂ)^(Fintype.card (Quotient r)+1)*kernelConstant
        (sourceFourier (fourierCoordinateSum (Fin n))
          (fun v => (F v.ofLp:ℂ)) hF hFs)
        (shiftFamily (fun i => (numericPattern r i:ℤ))))) := by
  have ha : ∀ᶠ X : ℕ in atTop,∀ _j : Fin (Fintype.card (Quotient r)+1),
      blockLength lam X+1≤2*blockLength lam X := by
    filter_upwards [blockOffset_eventually hlam] with X hX j
    exact hX
  have hh := marked_box_pattern_limit hBV hlam (patternLabels r) (patternLabels_surjective r)
    (fun X _ => blockLength lam X+1) ha F rho hrho hrhohalf hbudget hF hFs M hM hbound
  apply hh.congr'
  exact Eventually.of_forall fun X => (pattern_restricted_marked_sum_eq_box r _ X F).symm

noncomputable def internalMarked (X h : ℕ) (H : ℕ → Fin h → ℝ) : ℝ :=
  average X (fun m => ∑ c : Fin h,H m c*theta (m+(h+1+(c:ℕ)))/Real.log X)

theorem restrictedBlock_marked_expansion {n X h : ℕ}
    (F : (Fin n → ℝ) → ℝ) (k : Setoid (Fin n) → ℝ) :
    (internalMarked X h (fun m c => restrictedBlock X h (h+1) F k (Finset.univ.erase c) m):ℂ)=
      ∑ b : Fin n → Fin h,(k (Setoid.ker b):ℂ)*∑ c : Fin h,if ∀ i,b i≠c then
        (average X (fun m => divisorSum X F m (fun i => h+1+(b i:ℕ))*theta (m+(h+1+(c:ℕ)))):ℂ)/(Real.log X:ℂ)
        else 0 := by
  classical
  unfold internalMarked restrictedBlock
  simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.sum_mul,Finset.sum_div,
    average_finset_sum,Complex.ofReal_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hb : ∀ i,b i≠c
  · simp only [ite_eq_left hb]
    simp only [←mul_div_assoc,average_div]
    simp only [mul_assoc,average_const_mul,Complex.ofReal_div,Complex.ofReal_mul]
  · simp only [ite_eq_right hb,mul_zero,zero_mul,zero_div]
    simp [average]

theorem restrictedBlock_marked_limit (hBV : BombieriVinogradov) {n : ℕ}
    {lam : ℝ} (hlam : 0<lam)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : HasBudget F rho)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (k : Setoid (Fin n) → ℝ) :
    Tendsto (fun X : ℕ => (internalMarked X (blockLength lam X) (fun m c =>
      restrictedBlock X (blockLength lam X) (blockLength lam X+1) F k (Finset.univ.erase c) m):ℂ)) atTop
      (𝓝 (∑ r : Setoid (Fin n),(k r:ℂ)*((lam:ℂ)^(Fintype.card (Quotient r)+1)*kernelConstant
        (sourceFourier (fourierCoordinateSum (Fin n))
          (fun v => (F v.ofLp:ℂ)) (realEuclidean_compact F hF) (realEuclidean_smooth F hFs))
        (equalityPatternFamily r)))) := by
  classical
  obtain ⟨M,hM⟩ := hFs.continuous.bounded_above_of_compact_support hF
  have hh := tendsto_finsetSum Finset.univ (fun r _ =>
    (restricted_marked_pattern_limit hBV hlam r F rho hrho hrhohalf hbudget
      (realEuclidean_compact F hF) (realEuclidean_smooth F hFs) M
      ((norm_nonneg (F 0)).trans (hM 0)) (fun v _ => by simpa only [Real.norm_eq_abs] using hM v)).const_mul (k r:ℂ))
  apply hh.congr'
  exact Eventually.of_forall (fun X => by
    dsimp only
    rw [restrictedBlock_marked_expansion]
    calc
      (∑ r : Setoid (Fin n), (k r:ℂ)*∑ b∈patternClass (α:=Fin (blockLength lam X)) r,
        ∑ c : Fin (blockLength lam X),if ∀ i,b i≠c then
        (average X (fun m => divisorSum X F m (fun i => blockLength lam X+1+(b i:ℕ))*
          theta (m+(blockLength lam X+1+(c:ℕ)))):ℂ)/(Real.log X:ℂ) else 0) =
        ∑ r : Setoid (Fin n),∑ b∈patternClass (α:=Fin (blockLength lam X)) r,
          (k (Setoid.ker b):ℂ)*∑ c : Fin (blockLength lam X),if ∀ i,b i≠c then
            (average X (fun m => divisorSum X F m (fun i => blockLength lam X+1+(b i:ℕ))*
              theta (m+(blockLength lam X+1+(c:ℕ)))):ℂ)/(Real.log X:ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        rw [(mem_patternClass r b).mp hb]
      _ = _ := sum_patterns _
    apply Finset.sum_congr (by ext b; simp)
    intro b _
    rfl)

theorem restrictedBlock_mul {n p : ℕ} (X h a m : ℕ)
    (F : (Fin n → ℝ) → ℝ) (G : (Fin p → ℝ) → ℝ)
    (k : Setoid (Fin n) → ℝ) (l : Setoid (Fin p) → ℝ) (B : Finset (Fin h)) :
    restrictedBlock X h a F k B m*restrictedBlock X h a G l B m=
      restrictedBlock X h a (tensorProfile F G) (tensorCoefficient k l) B m := by
  classical
  unfold restrictedBlock
  rw [Finset.sum_mul_sum,←Finset.sum_product']
  apply Finset.sum_equiv (Fin.appendEquiv n p)
  · intro bc; simp
  intro bc _
  rw [show (Fin.appendEquiv n p) bc=Fin.append bc.1 bc.2 from rfl]
  simp only [tensorCoefficient,append_ker_left,append_ker_right]
  have he : (fun i => a+((Fin.append bc.1 bc.2 i :Fin h):ℕ))=
      Fin.append (fun i => a+(bc.1 i:ℕ)) (fun i => a+(bc.2 i:ℕ)) := by
    funext i
    cases i using Fin.addCases <;> simp
  rw [he,divisorSum_tensor]
  have hc : (∀ i,Fin.append bc.1 bc.2 i∈B) ↔ (∀ i,bc.1 i∈B) ∧ (∀ j,bc.2 j∈B) := by
    simp only [Fin.forall_fin_add,Fin.append_left,Fin.append_right]
  simp only [hc]
  split_ifs <;> simp_all
  all_goals ring

theorem restrictedBlock_congr_orthant {n X : ℕ} (hX : 2≤X) (h a m : ℕ)
    (F G : (Fin n → ℝ) → ℝ) (k : Setoid (Fin n) → ℝ) (B : Finset (Fin h))
    (hFG : ∀ v,(∀ i,0≤v i) → F v=G v) :
    restrictedBlock X h a F k B m=restrictedBlock X h a G k B m := by
  apply Finset.sum_congr rfl
  intro b _
  rw [divisorSum_congr_orthant hX m _ F G hFG]

theorem restrictedBlock_cumulative_mul {n p X : ℕ} (hX : 2≤X) (h a m : ℕ) {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : tsupport f⊆positiveSimplex n tau) (hg : tsupport g⊆positiveSimplex p tau)
    (k : Setoid (Fin n) → ℝ) (l : Setoid (Fin p) → ℝ) (B : Finset (Fin h)) :
    restrictedBlock X h a (cumulativeProfile tau f) k B m*
      restrictedBlock X h a (cumulativeProfile tau g) l B m=
    restrictedBlock X h a (cumulativeProfile (tau+tau) (tensorProfile f g)) (tensorCoefficient k l) B m := by
  rw [restrictedBlock_mul]
  apply restrictedBlock_congr_orthant hX
  intro v hv
  let v1 := fun i : Fin n => v (i.castAdd p)
  let v2 := fun i : Fin p => v (i.natAdd n)
  have he : v=Fin.append v1 v2 := by
    funext i
    cases i using Fin.addCases <;> simp [v1,v2]
  rw [he,tensorProfile_append]
  exact (cumulativeProfile_tensor f g hf hg v1 v2 (fun i => hv _) (fun i => hv _)).symm

theorem internalMarked_congr {X h : ℕ} {H G : ℕ → Fin h → ℝ}
    (he : ∀ m c,H m c=G m c) : internalMarked X h H=internalMarked X h G := by
  unfold internalMarked
  congr 1
  funext m
  exact Finset.sum_congr rfl fun c _ => by rw [he]

theorem internalMarked_finset_sum {α : Type*} (X h : ℕ) (S : Finset α)
    (H : α → ℕ → Fin h → ℝ) :
    internalMarked X h (fun m c => ∑ i∈S,H i m c)=∑ i∈S,internalMarked X h (H i) := by
  unfold internalMarked
  simp only [Finset.sum_mul,Finset.sum_div,average_finset_sum]
  rw [Finset.sum_comm]

theorem restricted_cumulative_pair_limit (hBV : BombieriVinogradov) {n p : ℕ} {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau) :
    Tendsto (fun X : ℕ => (internalMarked X (blockLength lam X) (fun m c =>
      restrictedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau f) (subsetCoefficient n) (Finset.univ.erase c) m*
      restrictedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau g) (subsetCoefficient p) (Finset.univ.erase c) m):ℂ))
      atTop (𝓝 ((lam:ℂ)*∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^Fintype.card (Quotient r)*cumulativePatternKernel (tau+tau) (tensorProfile f g)
          (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs) r))) := by
  have hh := restrictedBlock_marked_limit hBV hlam
    (cumulativeProfile (tau+tau) (tensorProfile f g)) (tau+tau) (by positivity) (by linarith)
    (cumulativeProfile_budget _ _ (tensorProfile_tsupport f g hsf hsg))
    (cumulativeProfile_compact _ _ (tensorProfile_compact f g hf hg))
    (cumulativeProfile_smooth _ _ (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs))
    (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p))
  have he : (∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^(Fintype.card (Quotient r)+1)*cumulativePatternKernel (tau+tau) (tensorProfile f g)
          (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs) r))=
      (lam:ℂ)*∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^Fintype.card (Quotient r)*cumulativePatternKernel (tau+tau) (tensorProfile f g)
          (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs) r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_succ]
    ring
  change Tendsto _ _ (𝓝 (∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^(Fintype.card (Quotient r)+1)*cumulativePatternKernel (tau+tau) (tensorProfile f g)
          (tensorProfile_compact f g hf hg) (tensorProfile_smooth f g hfs hgs) r))) at hh
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  apply congrArg (fun z : ℝ => (z:ℂ))
  symm
  apply internalMarked_congr
  intro m c
  exact restrictedBlock_cumulative_mul hX _ _ m f g hsf hsg _ _ _

theorem restricted_cumulative_square_limit (hBV : BombieriVinogradov) {n : ℕ} {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsym : SymmetricFunction f) :
    Tendsto (fun X : ℕ => internalMarked X (blockLength lam X) (fun m c =>
      restrictedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau f) (subsetCoefficient n) (Finset.univ.erase c) m^2))
      atTop (𝓝 (lam*alpha lam n*l2Mass f)) := by
  have hh := restricted_cumulative_pair_limit hBV htau htau2 hlam f f hf hf hfs hfs hsf hsf
  rw [cumulative_square_pattern_sum lam f hf hfs hsf hsym] at hh
  have hh' := Complex.continuous_re.continuousAt.tendsto.comp hh
  simpa [Function.comp_def,Complex.mul_re,←pow_two,mul_assoc] using hh'

theorem restricted_cumulative_cross_limit (hBV : BombieriVinogradov) {n p : ℕ} (hnp : n≠p) {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau) :
    Tendsto (fun X : ℕ => internalMarked X (blockLength lam X) (fun m c =>
      restrictedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau f) (subsetCoefficient n) (Finset.univ.erase c) m*
      restrictedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau g) (subsetCoefficient p) (Finset.univ.erase c) m))
      atTop (𝓝 0) := by
  have hh := restricted_cumulative_pair_limit hBV htau htau2 hlam f g hf hg hfs hgs hsf hsg
  rw [cumulative_cross_pattern_sum hnp lam f g hf hg hfs hgs hsf hsg,mul_zero] at hh
  exact Complex.continuous_re.continuousAt.tendsto.comp hh

theorem restrictedWeight_marked_limit (hBV : BombieriVinogradov) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => internalMarked X (blockLength lam X) (fun m c => restrictedWeight tau lam k f X m c^2))
      atTop (𝓝 (lam*familyW lam k f)) := by
  classical
  let H := fun (j : Fin (k+1)) X m (c : Fin (blockLength lam X)) =>
    restrictedBlock X (blockLength lam X) (blockLength lam X+1)
      (cumulativeProfile tau (f j)) (subsetCoefficient j) (Finset.univ.erase c) m
  have hp (i j : Fin (k+1)) :
      Tendsto (fun X : ℕ => internalMarked X (blockLength lam X) (fun m c => H i X m c*H j X m c)) atTop
        (𝓝 (if i=j then lam*alpha lam i*l2Mass (f i) else 0)) := by
    have hfi := hf.2.1 i (by omega : (i:ℕ)≤k)
    have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
    by_cases hij : i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using restricted_cumulative_square_limit hBV htau htau2 hlam
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2
    · simp only [ite_eq_right hij]
      have hne : (i:ℕ)≠(j:ℕ) := fun h => hij (Fin.ext h)
      exact restricted_cumulative_cross_limit hBV hne htau htau2 hlam
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1
  have hs := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hp i j
  have he (X : ℕ) : internalMarked X (blockLength lam X) (fun m c => restrictedWeight tau lam k f X m c^2)=
      ∑ i : Fin (k+1),∑ j : Fin (k+1),internalMarked X (blockLength lam X) (fun m c => H i X m c*H j X m c) := by
    simp only [restrictedWeight,pow_two,Finset.sum_mul,Finset.mul_sum,internalMarked_finset_sum]
    rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at hs
  have hv : (∑ i : Fin (k+1),lam*alpha lam i*l2Mass (f i))=lam*familyW lam k f := by
    simp only [mul_assoc,←Finset.mul_sum]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => alpha lam j*l2Mass (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X => (he X).symm)

theorem detector_I_eq (X h m : ℕ) :
    detector X (Finset.Ioc h (2*h)) m=
      (∑ c : Fin h,theta (m+(h+1+(c:ℕ))))/Real.log X := by
  unfold detector
  congr 1
  have he : Finset.Ioc h (2*h)=Finset.Ico (h+1) (h+1+h) := by
    ext i
    simp only [Finset.mem_Ioc,Finset.mem_Ico]
    omega
  rw [he,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  symm
  exact Fin.sum_univ_eq_sum_range (fun c : ℕ => theta (m+(h+1+c))) h

theorem unorderedWeight_internal_delete_average {tau lam : ℝ} {k X : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : tau<1) (hX : 2≤X) (hk : k≤blockLength lam X) :
    average X (fun m => unorderedWeight tau lam k f X m^2*
      detector X (Finset.Ioc (blockLength lam X) (2*blockLength lam X)) m)=
      internalMarked X (blockLength lam X) (fun m c => restrictedWeight tau lam k (deletedFamily f) X m c^2) := by
  classical
  unfold internalMarked average
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  simp only [detector_I_eq,←mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hp : Nat.Prime (m+(blockLength lam X+1+(c:ℕ)))
  · rw [unorderedWeight_prime_delete hf htau hX hk (Finset.mem_Ioc.mp hm).1 c hp]
  · simp [theta,hp]

theorem unorderedWeight_internal_marked_limit (hBV : BombieriVinogradov) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => average X (fun m => unorderedWeight tau lam k f X m^2*
      detector X (Finset.Ioc (blockLength lam X) (2*blockLength lam X)) m))
      atTop (𝓝 (familyV lam k f)) := by
  have hh := restrictedWeight_marked_limit hBV (deletedFamily f) (deletedFamily_admissible hf)
    htau htau2 hlam
  change Tendsto _ _ (𝓝 (familyV lam k f)) at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2,(blockLength_tendsto hlam).eventually_ge_atTop k] with X hX hk
  exact (unorderedWeight_internal_delete_average f hf (by linarith) hX hk).symm

theorem cumulative_tensor_permuted_kernel_invariant {n : ℕ} (e : Equiv.Perm (Fin n)) {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ positiveSimplex n tau) (hsym : ∀ y, f (y ∘ e)=f y)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (n+n)) =>
      (cumulativeProfile (tau+tau) (tensorProfile f f) v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n+n)) =>
      (cumulativeProfile (tau+tau) (tensorProfile f f) v.ofLp:ℂ))) :
    kernelConstant (sourceFourier (fourierCoordinateSum (Fin (n+n)))
      (fun v => (cumulativeProfile (tau+tau) (tensorProfile f f) v.ofLp:ℂ)) hF hFs)
      (fiberSubsetFamily (permutedLabels e) Finset.univ) = (l2Mass f:ℂ) := by
  rw [permuted_kernelConstant]
  have he : (∫ y, signedDirections (coordinateDirectionList (Fin (n+n)))
      (fun v : EuclideanSpace ℝ (Fin (n+n)) =>
        (cumulativeProfile (tau+tau) (tensorProfile f f) v.ofLp:ℂ)) (rayVector (permutedRay e) y)
      ∂positiveOrthantMeasure (Fin n)) =
      ∫ y, (f y^2:ℂ) ∂positiveOrthantMeasure (Fin n) := by
    apply integral_congr_ae
    rw [positiveOrthantMeasure_eq_restrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioi))] with y hy
    rw [cumulativeProfile_signed_full (tau+tau) (tensorProfile f f)
      (tensorProfile_compact f f hf hf) (tensorProfile_smooth f f hfs hfs)
      (tensorProfile_tsupport f f hsupp hsupp)]
    · rw [rayVector_permuted,tensorProfile_append,hsym,pow_two]
      simp only [Complex.ofReal_mul]
    · intro i
      rw [rayVector_permuted]
      cases i using Fin.addCases with
      | left i => simpa using (hy i (Set.mem_univ i)).le
      | right i => simpa using (hy (e i) (Set.mem_univ (e i))).le
  rw [he]
  simp_rw [←Complex.ofReal_pow]
  rw [integral_complex_ofReal,positiveOrthantMeasure_eq_restrict]
  congr 1
  unfold l2Mass
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hfz : f y=0 := by
    by_contra hne
    exact hy (fun i _ => (hsupp (subset_tsupport f hne)).1 i)
  simp [hfz]

theorem l2Mass_tensor {n d : ℕ} (f : (Fin n → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ) :
    l2Mass (tensorProfile f g)=l2Mass f*l2Mass g := by
  unfold l2Mass
  rw [←(appendMeasurableEquiv_measurePreserving n d).integral_comp
    (appendMeasurableEquiv n d).measurableEmbedding]
  simp only [appendMeasurableEquiv_apply,tensorProfile_append,mul_pow]
  rw [Measure.volume_eq_prod]
  exact integral_prod_mul (fun x => f x^2) (fun y => g y^2)

noncomputable def extendPerm {n : ℕ} (e : Equiv.Perm (Fin n)) (d : ℕ) : Equiv.Perm (Fin (n+d)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin d))).trans finSumFinEquiv)

@[simp] theorem extendPerm_left {n d : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm e d (i.castAdd d)=(e i).castAdd d := by
  simp [extendPerm]

@[simp] theorem extendPerm_right {n d : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin d) :
    extendPerm e d (i.natAdd n)=i.natAdd n := by
  simp [extendPerm]

end LargePrimeGaps

end OAI

end

-- Source module OAI.NumberTheory.PrimeGaps.PairedDetectors
section
namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

theorem tensorProfile_extendPerm {n d : ℕ} (e : Equiv.Perm (Fin n))
    (f : (Fin n → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (hf : ∀ y,f (y ∘ e)=f y) (v : Fin (n+d) → ℝ) :
    tensorProfile f g (v ∘ extendPerm e d)=tensorProfile f g v := by
  simp only [tensorProfile,Function.comp_apply,extendPerm_left,extendPerm_right]
  congr 1
  exact hf (fun i => v (i.castAdd d))

noncomputable def extendLabels {n : ℕ} {α : Type*} (a : Fin n → α) (d : ℕ) :
    Fin (n+d) → α ⊕ Fin d := Fin.append (Sum.inl ∘ a) Sum.inr

@[simp] theorem extendLabels_left {n d : ℕ} {α : Type*} (a : Fin n → α) (i : Fin n) :
    extendLabels a d (i.castAdd d)=Sum.inl (a i) := by simp [extendLabels]

@[simp] theorem extendLabels_right {n d : ℕ} {α : Type*} (a : Fin n → α) (i : Fin d) :
    extendLabels a d (i.natAdd n)=Sum.inr i := by simp [extendLabels]

theorem extendLabels_injective {n : ℕ} {α : Type*} (a : Fin n → α) (d : ℕ)
    (ha : Function.Injective a) : Function.Injective (extendLabels a d) := by
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [extendLabels_left,extendLabels_right,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl] at h
  · exact congrArg (Fin.castAdd d) (ha h)
  · exact congrArg (Fin.natAdd n) h

theorem extendLabels_range_ne {n p : ℕ} {α : Type*} (a : Fin n → α) (b : Fin p → α)
    (d : ℕ) (hab : Set.range a≠Set.range b) :
    Set.range (extendLabels a d)≠Set.range (extendLabels b d) := by
  intro he
  apply hab
  ext x
  have hh : ∀ {n : ℕ} (a : Fin n → α), Sum.inl x∈Set.range (extendLabels a d) ↔ x∈Set.range a := by
    intro n a
    constructor
    · rintro ⟨i,hi⟩
      cases i using Fin.addCases with
      | left i => exact ⟨i,by simpa using hi⟩
      | right i => simp at hi
    · rintro ⟨i,rfl⟩; exact ⟨i.castAdd d,by simp⟩
  rw [←hh a,←hh b,he]

noncomputable def extraPairLabels {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    Fin ((n+d)+(p+d)) → ℕ ⊕ Fin d :=
  Fin.append (extendLabels (fun i : Fin n => numericPattern r (i.castAdd p)) d)
    (extendLabels (fun i : Fin p => numericPattern r (i.natAdd n)) d)

noncomputable def extraPairFamily {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    Finset (Finset (Fin ((n+d)+(p+d)))) := by
  classical
  exact fiberSubsetFamily (extraPairLabels r d) (Finset.univ.image (extraPairLabels r d))

theorem castAdd_ne_natAdd {n d : ℕ} (i : Fin n) (j : Fin d) : i.castAdd d≠j.natAdd n := by
  intro h
  have hh := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
  have hi := i.isLt
  omega

theorem natAdd_ne_castAdd {n d : ℕ} (i : Fin d) (j : Fin n) : i.natAdd n≠j.castAdd d :=
  (castAdd_ne_natAdd j i).symm

theorem extraPairFamily_matched {n d : ℕ} (e : Equiv.Perm (Fin n)) :
    extraPairFamily (n:=n) (p:=n) (matchedPattern e) d=
      fiberSubsetFamily (permutedLabels (extendPerm e d)) Finset.univ := by
  classical
  have he := fiberSubsetFamily_image_eq_of_kernel (extraPairLabels (n:=n) (p:=n) (matchedPattern e) d)
    (permutedLabels (extendPerm e d))
  have hh : ∀ i j, extraPairLabels (n:=n) (p:=n) (matchedPattern e) d i=extraPairLabels (n:=n) (p:=n) (matchedPattern e) d j ↔
      permutedLabels (extendPerm e d) i=permutedLabels (extendPerm e d) j := by
    intro i j
    have hr (i j : Fin (n+n)) : numericPattern (matchedPattern e) i=numericPattern (matchedPattern e) j ↔
        permutedLabels e i=permutedLabels e j := by
      change (Setoid.ker (numericPattern (matchedPattern e))) i j ↔ _
      rw [numericPattern_ker]
      rfl
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [extraPairLabels,Fin.append_left,Fin.append_right,permutedLabels] <;>
      rename_i i j <;> cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [extendLabels_left,extendLabels_right,extendPerm_left,extendPerm_right,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Fin.castAdd_inj,Fin.natAdd_inj,
        hr,permutedLabels,Fin.append_left,Fin.append_right,Function.id_def,Equiv.apply_eq_iff_eq,
        castAdd_ne_natAdd,natAdd_ne_castAdd]
  have he' : extraPairFamily (matchedPattern e) d=
      fiberSubsetFamily (permutedLabels (extendPerm e d))
        (Finset.univ.image (permutedLabels (extendPerm e d))) := by
    ext S
    simpa only [extraPairFamily,mem_fiberSubsetFamily_image] using Finset.ext_iff.mp (he hh) S
  rw [he']
  congr 1
  ext i
  simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
  exact ⟨i.castAdd (n+d),by simp [permutedLabels]⟩

noncomputable def extraPairProfile {n p d : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ) :
    (Fin ((n+d)+(p+d)) → ℝ) → ℝ := tensorProfile (tensorProfile f w) (tensorProfile g w)

theorem extraPairProfile_compact {n p d : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hw : HasCompactSupport w) :
    HasCompactSupport (extraPairProfile f g w) :=
  tensorProfile_compact _ _ (tensorProfile_compact f w hf hw) (tensorProfile_compact g w hg hw)

theorem extraPairProfile_smooth {n p d : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (extraPairProfile f g w) :=
  tensorProfile_smooth _ _ (tensorProfile_smooth f w hf hw) (tensorProfile_smooth g w hg hw)

noncomputable def extraPairKernel {n p d : ℕ} (tau sigma : ℝ)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hw : HasCompactSupport w)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g) (hws : ContDiff ℝ ∞ w)
    (r : Setoid (Fin (n+p))) : ℂ :=
  kernelConstant (sourceFourier (fourierCoordinateSum (Fin ((n+d)+(p+d))))
    (fun v => (cumulativeProfile ((tau+sigma)+(tau+sigma)) (extraPairProfile f g w) v.ofLp:ℂ))
    (realEuclidean_compact _ (cumulativeProfile_compact _ _ (extraPairProfile_compact f g w hf hg hw)))
    (realEuclidean_smooth _ (cumulativeProfile_smooth _ _
      (extraPairProfile_compact f g w hf hg hw) (extraPairProfile_smooth f g w hfs hgs hws))))
      (extraPairFamily r d)

theorem extraPairKernel_unmatched {n p d : ℕ} {tau sigma : ℝ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hw : HasCompactSupport w)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g) (hws : ContDiff ℝ ∞ w)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau)
    (hsw : tsupport w⊆positiveSimplex d sigma)
    (r : Setoid (Fin (n+p)))
    (hl : Setoid.comap (Fin.castAdd p) r=⊥) (hr : Setoid.comap (Fin.natAdd n) r=⊥)
    (hne : Set.range (fun i : Fin n => numericPattern r (i.castAdd p))≠
      Set.range (fun i : Fin p => numericPattern r (i.natAdd n))) :
    extraPairKernel tau sigma f g w hf hg hw hfs hgs hws r=0 := by
  unfold extraPairKernel
  convert cumulative_tensor_unmatched_kernel_zero (tensorProfile f w) (tensorProfile g w)
    (tensorProfile_compact f w hf hw) (tensorProfile_compact g w hg hw)
    (tensorProfile_smooth f w hfs hws) (tensorProfile_smooth g w hgs hws)
    (tensorProfile_tsupport f w hsf hsw) (tensorProfile_tsupport g w hsg hsw)
    (extendLabels _ d) (extendLabels _ d)
    (extendLabels_injective _ d (numericPattern_left_injective r hl))
    (extendLabels_injective _ d (numericPattern_right_injective r hr))
    (extendLabels_range_ne _ _ d hne)
    (realEuclidean_compact _ (cumulativeProfile_compact _ _ (extraPairProfile_compact f g w hf hg hw)))
    (realEuclidean_smooth _ (cumulativeProfile_smooth _ _ (extraPairProfile_compact f g w hf hg hw)
      (extraPairProfile_smooth f g w hfs hgs hws))) using 1
  congr 2
  ext x
  simp only [extraPairFamily,extraPairLabels,mem_fiberSubsetFamily_image]

theorem extraPairKernel_matched {n d : ℕ} {tau sigma : ℝ}
    (f : (Fin n → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hw : HasCompactSupport w)
    (hfs : ContDiff ℝ ∞ f) (hws : ContDiff ℝ ∞ w)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsw : tsupport w⊆positiveSimplex d sigma)
    (hsym : SymmetricFunction f) (e : Equiv.Perm (Fin n)) :
    extraPairKernel tau sigma f f w hf hf hw hfs hfs hws (matchedPattern e)=
      (l2Mass f*l2Mass w:ℂ) := by
  unfold extraPairKernel
  rw [extraPairFamily_matched]
  have hh := cumulative_tensor_permuted_kernel_invariant (extendPerm e d) (tensorProfile f w)
    (tensorProfile_compact f w hf hw) (tensorProfile_smooth f w hfs hws)
    (tensorProfile_tsupport f w hsf hsw) (tensorProfile_extendPerm e f w (fun y => hsym e y))
    (realEuclidean_compact _ (cumulativeProfile_compact _ _ (extraPairProfile_compact f f w hf hf hw)))
    (realEuclidean_smooth _ (cumulativeProfile_smooth _ _ (extraPairProfile_compact f f w hf hf hw)
      (extraPairProfile_smooth f f w hfs hfs hws)))
  rw [l2Mass_tensor,Complex.ofReal_mul] at hh
  convert hh using 1
  rfl

noncomputable def splitOffsets (s d h : ℕ) : Fin (s+d) → ℕ :=
  Fin.append (fun _ => h+1) (fun _ => 1)

theorem splitBox_mem {s d h : ℕ} (u : Fin s → Fin h) (v : Fin d → Fin h) :
    Fin.append u v∈distinctBox (fun j => (splitOffsets s d h j:ℤ)) ↔
      u∈distinctBox (fun _ => ((h+1:ℕ):ℤ)) ∧ v∈distinctBox (fun _ => (1:ℤ)) := by
  classical
  simp only [distinctBox,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hu
    constructor
    · intro i j hij
      have he : boxTuple (fun k => (splitOffsets s d h k:ℤ)) (Fin.append u v) (i.castAdd d)=
          boxTuple (fun k => (splitOffsets s d h k:ℤ)) (Fin.append u v) (j.castAdd d) := by
        simpa [boxTuple,splitOffsets] using hij
      exact Fin.castAdd_inj.mp (hu he)
    · intro i j hij
      have he : boxTuple (fun k => (splitOffsets s d h k:ℤ)) (Fin.append u v) (i.natAdd s)=
          boxTuple (fun k => (splitOffsets s d h k:ℤ)) (Fin.append u v) (j.natAdd s) := by
        simpa [boxTuple,splitOffsets] using hij
      have he' := congrArg Fin.val (hu he)
      simp only [Fin.val_natAdd] at he'
      exact Fin.ext (Nat.add_left_cancel he')
  · rintro ⟨hu,hv⟩ i j hij
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        congr 1
        apply hu
        simpa [boxTuple,splitOffsets] using hij
      | right j =>
        have hi := (u i).isLt
        have hj := (v j).isLt
        simp only [boxTuple,splitOffsets,Fin.append_left,Fin.append_right,Nat.cast_add,Nat.cast_one] at hij
        omega
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        have hi := (v i).isLt
        have hj := (u j).isLt
        simp only [boxTuple,splitOffsets,Fin.append_left,Fin.append_right,Nat.cast_add,Nat.cast_one] at hij
        omega
      | right j =>
        congr 1
        apply hv
        simpa [boxTuple,splitOffsets] using hij

noncomputable def splitBoxEquiv (s d h : ℕ) :
    ({u // u∈distinctBox (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ))} ×
      {v // v∈distinctBox (s:=d) (h:=h) (fun _ => (1:ℤ))}) ≃
    {u // u∈distinctBox (s:=s+d) (h:=h) (fun j => (splitOffsets s d h j:ℤ))} where
  toFun t := ⟨Fin.append t.1.1 t.2.1,(splitBox_mem t.1.1 t.2.1).mpr ⟨t.1.2,t.2.2⟩⟩
  invFun v := by
    let v1 := fun i : Fin s => v.1 (i.castAdd d)
    let v2 := fun i : Fin d => v.1 (i.natAdd s)
    have he : Fin.append v1 v2=v.1 := by
      funext i
      cases i using Fin.addCases <;> simp [v1,v2]
    have hv : v1∈distinctBox (fun _ => ((h+1:ℕ):ℤ)) ∧ v2∈distinctBox (fun _ => (1:ℤ)) :=
      (splitBox_mem v1 v2).mp (he.symm ▸ v.2)
    exact (⟨v1,hv.1⟩,⟨v2,hv.2⟩)
  left_inv t := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> simp
  right_inv v := by
    apply Subtype.ext
    funext i
    cases i using Fin.addCases <;> simp

theorem split_double_sum {s d h : ℕ} {K : Type*} [AddCommMonoid K]
    (F : (Fin (s+d) → Fin h) → K) :
    (∑ u∈distinctBox (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ)),
      ∑ v∈distinctBox (s:=d) (h:=h) (fun _ => (1:ℤ)),F (Fin.append u v))=
      ∑ w∈distinctBox (s:=s+d) (h:=h) (fun j => (splitOffsets s d h j:ℤ)),F w := by
  classical
  conv_lhs => rw [←Finset.sum_coe_sort]; arg 2; ext u; rw [←Finset.sum_coe_sort]
  conv_rhs => rw [←Finset.sum_coe_sort]
  calc
    _ = ∑ t : {u // u∈distinctBox (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ))} ×
      {v // v∈distinctBox (s:=d) (h:=h) (fun _ => (1:ℤ))},F (Fin.append t.1.val t.2.val) :=
        (Fintype.sum_prod_type _).symm
    _ = _ := Fintype.sum_equiv (splitBoxEquiv s d h) _ _ (fun _ => rfl)

theorem splitOffsets_eventually {lam : ℝ} (hlam : 0<lam) (s d : ℕ) :
    ∀ᶠ X : ℕ in atTop,∀ j,splitOffsets s d (blockLength lam X) j≤2*blockLength lam X := by
  filter_upwards [blockOffset_eventually hlam] with X hX j
  cases j using Fin.addCases with
  | left j => simpa only [splitOffsets,Fin.append_left] using hX
  | right j => simp only [splitOffsets,Fin.append_right]; omega

noncomputable def extraBoxLabels {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    Fin ((n+d)+(p+d)) → Fin (Fintype.card (Quotient r)+d) :=
  Fin.append
    (Fin.append (fun i : Fin n => (patternLabels r (i.castAdd p)).castAdd d) (Fin.natAdd _))
    (Fin.append (fun i : Fin p => (patternLabels r (i.natAdd n)).castAdd d) (Fin.natAdd _))

theorem extraBoxLabels_surjective {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    Function.Surjective (extraBoxLabels r d) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j,hj⟩ := patternLabels_surjective r i
    cases j using Fin.addCases with
    | left j => exact ⟨(j.castAdd d).castAdd (p+d),by simp [extraBoxLabels,hj]⟩
    | right j => exact ⟨(j.castAdd d).natAdd (n+d),by simp [extraBoxLabels,hj]⟩
  | right i => exact ⟨(i.natAdd n).castAdd (p+d),by simp [extraBoxLabels]⟩

noncomputable def extraShifts {n p d h : ℕ} (b : Fin (n+p) → Fin h) (c : Fin d → Fin h) :
    Fin ((n+d)+(p+d)) → ℕ :=
  Fin.append
    (Fin.append (fun i : Fin n => h+1+(b (i.castAdd p):ℕ)) (fun i => 1+(c i:ℕ)))
    (Fin.append (fun i : Fin p => h+1+(b (i.natAdd n):ℕ)) (fun i => 1+(c i:ℕ)))

theorem extraBoxShifts_eq {n p d h : ℕ} (r : Setoid (Fin (n+p)))
    (b : {b // b∈patternClass (α:=Fin h) r}) (c : Fin d → Fin h) :
    patternBoxShifts (extraBoxLabels r d) (splitOffsets _ d h)
      (Fin.append (patternTupleEquiv r h (h+1) b).val c)=extraShifts b.val c := by
  funext i
  have hb := patternTupleEquiv_labels r h (h+1) b
  cases i using Fin.addCases <;> rename_i i <;> cases i using Fin.addCases <;>
    simp only [extraBoxLabels,extraShifts,Fin.append_left,Fin.append_right,patternBoxShifts,
      splitOffsets,Fin.append_left,Fin.append_right]
  · exact congrFun hb _
  · exact congrFun hb _

theorem extra_pattern_sum_eq_box {n p d h X : ℕ} (r : Setoid (Fin (n+p)))
    (F : (Fin ((n+d)+(p+d)) → ℝ) → ℝ) :
    (∑ b∈patternClass (α:=Fin h) r,∑ c∈distinctBox (s:=d) (h:=h) (fun _ => (1:ℤ)),
      (average X (fun m => divisorSum X F m (extraShifts b c)):ℂ))=
    ∑ v∈distinctBox (s:=Fintype.card (Quotient r)+d) (h:=h)
      (fun j => (splitOffsets _ d h j:ℤ)),
      (average X (fun m => divisorSum X F m (patternBoxShifts (extraBoxLabels r d)
        (splitOffsets _ d h) v)):ℂ) := by
  classical
  rw [←split_double_sum]
  conv_lhs => rw [←Finset.sum_coe_sort]
  conv_rhs => rw [←Finset.sum_coe_sort]
  apply Fintype.sum_equiv (patternTupleEquiv r h ((h+1:ℕ):ℤ))
  intro b
  apply Finset.sum_congr rfl
  intro c _
  have he := extraBoxShifts_eq r b c
  convert congrArg (fun sh => (average X (fun m => divisorSum X F m sh):ℂ)) he.symm using 1
  norm_cast

theorem extra_square_pattern_sum {n d : ℕ} {tau sigma : ℝ} (lam : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsym : SymmetricFunction f)
    (w : (Fin d → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆positiveSimplex d sigma) :
    (∑ r : Setoid (Fin (n+n)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient n) r:ℂ)*
        ((lam:ℂ)^Fintype.card (Quotient r)*extraPairKernel tau sigma f f w hf hf hw hfs hfs hws r))=
      (alpha lam n*l2Mass f*l2Mass w:ℂ) := by
  classical
  let A := fun r : Setoid (Fin (n+n)) =>
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient n) r:ℂ)*
        ((lam:ℂ)^Fintype.card (Quotient r)*extraPairKernel tau sigma f f w hf hf hw hfs hfs hws r)
  have hz : ∀ r,r∉Set.range (@matchedPattern n) → A r=0 := by
    intro r hr
    by_cases hl : Setoid.comap (Fin.castAdd n) r=⊥
    · by_cases hr' : Setoid.comap (Fin.natAdd n) r=⊥
      · have hne : Set.range (fun i : Fin n => numericPattern r (i.castAdd n))≠
            Set.range (fun i : Fin n => numericPattern r (i.natAdd n)) := by
          intro he
          obtain ⟨e,rfl⟩ := matching_pattern_eq r hl hr' he
          exact hr ⟨e,rfl⟩
        simp only [A,extraPairKernel_unmatched f f w hf hf hw hfs hfs hws hsf hsf hsw r hl hr' hne,mul_zero]
      · simp only [A,tensorCoefficient,subsetCoefficient,ite_eq_right hr',mul_zero,Complex.ofReal_zero,zero_mul]
    · simp only [A,tensorCoefficient,subsetCoefficient,ite_eq_right hl,zero_mul,Complex.ofReal_zero]
  have hv : ∀ e : Equiv.Perm (Fin n), A (matchedPattern e)=
      ((n.factorial:ℂ)⁻¹)^2*((lam:ℂ)^n*((l2Mass f:ℂ)*(l2Mass w:ℂ))) := by
    intro e
    simp only [A,tensorCoefficient,matchedPattern_left,matchedPattern_right,subsetCoefficient,
      ↓reduceIte,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
      matchedPattern_quotient_card,extraPairKernel_matched f w hf hw hfs hws hsf hsw hsym e,Complex.ofReal_mul,pow_two]
  have hh := sum_matched_patterns _ A hz hv
  change (∑ r,A r)=_
  rw [hh]
  have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
  simp only [alpha,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  field_simp

theorem extra_cross_pattern_sum {m n d : ℕ} (hmn : m≠n) {tau sigma : ℝ} (lam : ℝ)
    (f : (Fin m → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆positiveSimplex m tau) (hsg : tsupport g⊆positiveSimplex n tau)
    (w : (Fin d → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆positiveSimplex d sigma) :
    (∑ r : Setoid (Fin (m+n)),
      (tensorCoefficient (subsetCoefficient m) (subsetCoefficient n) r:ℂ)*
        ((lam:ℂ)^Fintype.card (Quotient r)*extraPairKernel tau sigma f g w hf hg hw hfs hgs hws r))=0 := by
  apply Finset.sum_eq_zero
  intro r _
  by_cases hl : Setoid.comap (Fin.castAdd n) r=⊥
  · by_cases hr : Setoid.comap (Fin.natAdd m) r=⊥
    · have hne : Set.range (fun i : Fin m => numericPattern r (i.castAdd n))≠
          Set.range (fun i : Fin n => numericPattern r (i.natAdd m)) := by
        intro he
        exact hmn (injective_ranges_card _ _ (numericPattern_left_injective r hl)
          (numericPattern_right_injective r hr) he)
      rw [extraPairKernel_unmatched f g w hf hg hw hfs hgs hws hsf hsg hsw r hl hr hne,mul_zero,mul_zero]
    · simp only [tensorCoefficient,subsetCoefficient,ite_eq_right hr,mul_zero,Complex.ofReal_zero,zero_mul]
  · simp only [tensorCoefficient,subsetCoefficient,ite_eq_right hl,zero_mul,Complex.ofReal_zero]

theorem extraBoxLabels_family {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    shiftFamily (fun i => ((extraBoxLabels r d i).val:ℤ))=extraPairFamily r d := by
  classical
  have he : ∀ i j, (extraBoxLabels r d i).val=(extraBoxLabels r d j).val ↔
      extraPairLabels r d i=extraPairLabels r d j := by
    intro i j
    rw [Fin.val_inj]
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [extraPairLabels,extraBoxLabels,Fin.append_left,Fin.append_right] <;>
      rename_i i j <;> cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,extendLabels_left,extendLabels_right,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Fin.castAdd_inj,Fin.natAdd_inj,
        castAdd_ne_natAdd,natAdd_ne_castAdd,numericPattern,patternLabels,Fin.val_inj]
  ext S
  simp only [shiftFamily,extraPairFamily,mem_fiberSubsetFamily_image,Int.natCast_inj,he]

theorem extra_pattern_limit {n p d : ℕ} {lam : ℝ} (hlam : 0<lam)
    (r : Setoid (Fin (n+p)))
    (F : (Fin ((n+(d+1))+(p+(d+1))) → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : HasBudget F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1)))) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1)))) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X : ℕ => ∑ b∈patternClass (α:=Fin (blockLength lam X)) r,
      ∑ c∈distinctBox (s:=d+1) (h:=blockLength lam X) (fun _ => (1:ℤ)),
        (average X (fun m => divisorSum X F m (extraShifts b c)):ℂ)) atTop
      (𝓝 ((lam:ℂ)^(Fintype.card (Quotient r)+(d+1))*kernelConstant
        (sourceFourier (fourierCoordinateSum (Fin ((n+(d+1))+(p+(d+1)))))
          (fun v => (F v.ofLp:ℂ)) hF hFs) (extraPairFamily r (d+1)))) := by
  have hh := unmarked_box_pattern_limit hlam (extraBoxLabels r (d+1))
    (extraBoxLabels_surjective r (d+1)) (fun X => splitOffsets _ (d+1) (blockLength lam X))
    (splitOffsets_eventually hlam _ (d+1)) F rho hrho hrho1 hbudget hF hFs M hM hbound
  convert hh using 1
  · funext X
    exact extra_pattern_sum_eq_box r F
  · congr 3
    exact (extraBoxLabels_family (n:=n) (p:=p) r (d+1)).symm

noncomputable def extraAverage {d : ℕ} (X h : ℕ) (H : ℕ → ℝ)
    (W : (Fin d → ℝ) → ℝ) : ℝ :=
  average X (fun m => ∑ c∈distinctBox (s:=d) (h:=h) (fun _ => (1:ℤ)),
    H m * divisorSum X W m (fun i => 1+(c i:ℕ))^2)

theorem extraAverage_finset_sum {d : ℕ} {α : Type*} (X h : ℕ) (S : Finset α)
    (H : α → ℕ → ℝ) (W : (Fin d → ℝ) → ℝ) :
    extraAverage X h (fun m => ∑ i∈S,H i m) W=∑ i∈S,extraAverage X h (H i) W := by
  unfold extraAverage
  simp only [Finset.sum_mul,average_finset_sum]
  rw [Finset.sum_comm]

theorem extra_divisor_product {n p d X h : ℕ} {tau sigma : ℝ} (hX : 2≤X)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau)
    (hsw : tsupport w⊆positiveSimplex d sigma)
    (M : ℕ) (b : Fin (n+p) → Fin h) (c : Fin d → Fin h) :
    divisorSum X (cumulativeProfile ((tau+sigma)+(tau+sigma)) (extraPairProfile f g w)) M (extraShifts b c)=
      divisorSum X (cumulativeProfile tau f) M (fun i => h+1+(b (i.castAdd p):ℕ))*
      divisorSum X (cumulativeProfile tau g) M (fun i => h+1+(b (i.natAdd n):ℕ))*
      divisorSum X (cumulativeProfile sigma w) M (fun i => 1+(c i:ℕ))^2 := by
  unfold extraPairProfile extraShifts
  rw [divisorSum_cumulative_tensor _ _ (tensorProfile_tsupport f w hsf hsw)
    (tensorProfile_tsupport g w hsg hsw) hX,
    divisorSum_cumulative_tensor f w hsf hsw hX,
    divisorSum_cumulative_tensor g w hsg hsw hX]
  ring

theorem extra_block_expansion {n p d X : ℕ} {tau sigma : ℝ} (hX : 2≤X) (h : ℕ)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau)
    (hsw : tsupport w⊆positiveSimplex d sigma)
    (k : Setoid (Fin n) → ℝ) (l : Setoid (Fin p) → ℝ) :
    (extraAverage X h (fun m => weightedBlock X h (h+1) (cumulativeProfile tau f) k m*
      weightedBlock X h (h+1) (cumulativeProfile tau g) l m) (cumulativeProfile sigma w):ℂ)=
      ∑ b : Fin (n+p) → Fin h,(tensorCoefficient k l (Setoid.ker b):ℂ)*
        ∑ c∈distinctBox (s:=d) (h:=h) (fun _ => (1:ℤ)),
        (average X (fun m => divisorSum X (cumulativeProfile ((tau+sigma)+(tau+sigma))
          (extraPairProfile f g w)) m (extraShifts b c)):ℂ) := by
  have he (m : ℕ) (c : Fin d → Fin h) :
      weightedBlock X h (h+1) (cumulativeProfile tau f) k m*
      weightedBlock X h (h+1) (cumulativeProfile tau g) l m*
      divisorSum X (cumulativeProfile sigma w) m (fun i => 1+(c i:ℕ))^2=
      ∑ b : Fin (n+p) → Fin h,tensorCoefficient k l (Setoid.ker b)*
        divisorSum X (cumulativeProfile ((tau+sigma)+(tau+sigma)) (extraPairProfile f g w)) m (extraShifts b c) := by
    simp only [weightedBlock,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm,←Finset.sum_product']
    apply Finset.sum_equiv (Fin.appendEquiv n p)
    · intro bc; simp
    intro bc _
    rw [show (Fin.appendEquiv n p) bc=Fin.append bc.1 bc.2 from rfl,
      extra_divisor_product hX f g w hsf hsg hsw]
    simp only [tensorCoefficient,append_ker_left,append_ker_right,Fin.append_left,Fin.append_right]
    ring
  unfold extraAverage
  simp only [he,average_finset_sum,average_const_mul,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]

theorem extra_labeled_limit {n p d : ℕ} {lam : ℝ} (hlam : 0<lam)
    (F : (Fin ((n+(d+1))+(p+(d+1))) → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : HasBudget F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1)))) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1)))) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M)
    (k : Setoid (Fin (n+p)) → ℝ) :
    Tendsto (fun X : ℕ => ∑ b : Fin (n+p) → Fin (blockLength lam X),(k (Setoid.ker b):ℂ)*
      ∑ c∈distinctBox (s:=d+1) (h:=blockLength lam X) (fun _ => (1:ℤ)),
        (average X (fun m => divisorSum X F m (extraShifts b c)):ℂ)) atTop
      (𝓝 (∑ r : Setoid (Fin (n+p)),(k r:ℂ)*((lam:ℂ)^(Fintype.card (Quotient r)+(d+1))*kernelConstant
        (sourceFourier (fourierCoordinateSum (Fin ((n+(d+1))+(p+(d+1)))))
          (fun v => (F v.ofLp:ℂ)) hF hFs) (extraPairFamily r (d+1))))) := by
  have hh := tendsto_finsetSum Finset.univ (fun r _ =>
    (extra_pattern_limit hlam r F rho hrho hrho1 hbudget hF hFs M hM hbound).const_mul (k r:ℂ))
  apply hh.congr'
  exact Eventually.of_forall fun X => by
    dsimp only
    calc
      (∑ r : Setoid (Fin (n+p)),(k r:ℂ)*∑ b∈patternClass (α:=Fin (blockLength lam X)) r,
        ∑ c∈distinctBox (s:=d+1) (h:=blockLength lam X) (fun _ => (1:ℤ)),
          (average X (fun m => divisorSum X F m (extraShifts b c)):ℂ)) =
        ∑ r : Setoid (Fin (n+p)),∑ b∈patternClass (α:=Fin (blockLength lam X)) r,
          (k (Setoid.ker b):ℂ)*∑ c∈distinctBox (s:=d+1) (h:=blockLength lam X) (fun _ => (1:ℤ)),
          (average X (fun m => divisorSum X F m (extraShifts b c)):ℂ) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        rw [(mem_patternClass r b).mp hb]
      _ = _ := sum_patterns _
    apply Finset.sum_congr (by ext b; simp)
    intro b _
    rfl

end LargePrimeGaps

end OAI

end

-- Source module OAI.NumberTheory.PrimeGaps.DetectorMoments
section
namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

theorem extra_cumulative_pair_limit {n p d : ℕ} {tau sigma lam : ℝ}
    (htau : 0≤tau) (hsigma : 0 ≤ sigma) (hbudget : 2*(tau+sigma)<1) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau)
    (w : (Fin (d+1) → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆positiveSimplex (d+1) sigma) :
    Tendsto (fun X : ℕ => (extraAverage X (blockLength lam X) (fun m =>
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau f) (subsetCoefficient n) m*
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau g) (subsetCoefficient p) m)
      (cumulativeProfile sigma w):ℂ)) atTop
      (𝓝 ((lam:ℂ)^(d+1)*∑ r : Setoid (Fin (n+p)),
        (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^Fintype.card (Quotient r)*extraPairKernel tau sigma f g w hf hg hw hfs hgs hws r))) := by
  let P := extraPairProfile f g w
  have hPc : HasCompactSupport P := extraPairProfile_compact f g w hf hg hw
  have hPs : ContDiff ℝ ∞ P := extraPairProfile_smooth f g w hfs hgs hws
  have hPb : tsupport P⊆positiveSimplex _ ((tau+sigma)+(tau+sigma)) :=
    tensorProfile_tsupport _ _ (tensorProfile_tsupport f w hsf hsw) (tensorProfile_tsupport g w hsg hsw)
  let F := cumulativeProfile ((tau+sigma)+(tau+sigma)) P
  have hFc := cumulativeProfile_compact ((tau+sigma)+(tau+sigma)) P hPc
  have hFs := cumulativeProfile_smooth ((tau+sigma)+(tau+sigma)) P hPc hPs
  obtain ⟨M,hMb⟩ := hFs.continuous.bounded_above_of_compact_support hFc
  have hh := extra_labeled_limit (n:=n) (p:=p) (d:=d) hlam F ((tau+sigma)+(tau+sigma))
    (by positivity) (by linarith) (cumulativeProfile_budget _ P hPb)
    (realEuclidean_compact F hFc) (realEuclidean_smooth F hFs)
    (max 0 M) (le_max_left _ _) (fun v _ => by simpa only [Real.norm_eq_abs] using (hMb v).trans (le_max_right 0 M))
    (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p))
  have he : (∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^(Fintype.card (Quotient r)+(d+1))*extraPairKernel tau sigma f g w hf hg hw hfs hgs hws r)) =
      (lam:ℂ)^(d+1)*∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^Fintype.card (Quotient r)*extraPairKernel tau sigma f g w hf hg hw hfs hgs hws r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_add]
    ring
  change Tendsto _ _ (𝓝 (∑ r : Setoid (Fin (n+p)),
      (tensorCoefficient (subsetCoefficient n) (subsetCoefficient p) r:ℂ)*
        ((lam:ℂ)^(Fintype.card (Quotient r)+(d+1))*extraPairKernel tau sigma f g w hf hg hw hfs hgs hws r))) at hh
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  exact (extra_block_expansion hX _ f g w hsf hsg hsw _ _).symm

theorem extra_cumulative_square_limit {n d : ℕ} {tau sigma lam : ℝ}
    (htau : 0≤tau) (hsigma : 0 ≤ sigma) (hbudget : 2*(tau+sigma)<1) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsym : SymmetricFunction f)
    (w : (Fin (d+1) → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆positiveSimplex (d+1) sigma) :
    Tendsto (fun X : ℕ => extraAverage X (blockLength lam X) (fun m =>
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau f) (subsetCoefficient n) m^2)
      (cumulativeProfile sigma w)) atTop
      (𝓝 (lam^(d+1)*alpha lam n*l2Mass f*l2Mass w)) := by
  have hh := extra_cumulative_pair_limit htau hsigma hbudget hlam f f hf hf hfs hfs hsf hsf w hw hws hsw
  rw [extra_square_pattern_sum lam f hf hfs hsf hsym w hw hws hsw] at hh
  have hh' := Complex.continuous_re.continuousAt.tendsto.comp hh
  simpa [Function.comp_def,←Complex.ofReal_pow,Complex.mul_re,←pow_two,mul_assoc] using hh'

theorem extra_cumulative_cross_limit {n p d : ℕ} (hnp : n≠p) {tau sigma lam : ℝ}
    (htau : 0≤tau) (hsigma : 0 ≤ sigma) (hbudget : 2*(tau+sigma)<1) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆positiveSimplex n tau) (hsg : tsupport g⊆positiveSimplex p tau)
    (w : (Fin (d+1) → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆positiveSimplex (d+1) sigma) :
    Tendsto (fun X : ℕ => extraAverage X (blockLength lam X) (fun m =>
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau f) (subsetCoefficient n) m*
      weightedBlock X (blockLength lam X) (blockLength lam X+1) (cumulativeProfile tau g) (subsetCoefficient p) m)
      (cumulativeProfile sigma w)) atTop (𝓝 0) := by
  have hh := extra_cumulative_pair_limit htau hsigma hbudget hlam f g hf hg hfs hgs hsf hsg w hw hws hsw
  rw [extra_cross_pattern_sum hnp lam f g hf hg hfs hgs hsf hsg w hw hws hsw,mul_zero] at hh
  exact Complex.continuous_re.continuousAt.tendsto.comp hh

theorem orderedWeight_extra_limit {tau sigma lam : ℝ} {k d : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (hsigma : 0 ≤ sigma) (hbudget : 2*(tau+sigma)<1) (hlam : 0<lam)
    (w : (Fin (d+1) → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆positiveSimplex (d+1) sigma) :
    Tendsto (fun X : ℕ => extraAverage X (blockLength lam X) (fun m => orderedWeight tau lam k f X m^2)
      (cumulativeProfile sigma w)) atTop (𝓝 (lam^(d+1)*l2Mass w*familyW lam k f)) := by
  classical
  let H := fun (j : Fin (k+1)) X m => weightedBlock X (blockLength lam X) (blockLength lam X+1)
       (cumulativeProfile tau (f j)) (subsetCoefficient j) m
  have hp (i j : Fin (k+1)) :
      Tendsto (fun X : ℕ => extraAverage X (blockLength lam X) (fun m => H i X m*H j X m)
        (cumulativeProfile sigma w)) atTop
        (𝓝 (if i=j then lam^(d+1)*alpha lam i*l2Mass (f i)*l2Mass w else 0)) := by
    have hfi := hf.2.1 i (by omega : (i:ℕ)≤k)
    have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
    by_cases hij : i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using extra_cumulative_square_limit htau hsigma hbudget hlam
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2 w hw hws hsw
    · simp only [ite_eq_right hij]
      have hne : (i:ℕ)≠(j:ℕ) := fun h => hij (Fin.ext h)
      exact extra_cumulative_cross_limit hne htau hsigma hbudget hlam
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1 w hw hws hsw
  have hs := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hp i j
  have he (X : ℕ) : extraAverage X (blockLength lam X) (fun m => orderedWeight tau lam k f X m^2)
      (cumulativeProfile sigma w)=
      ∑ i : Fin (k+1),∑ j : Fin (k+1),extraAverage X (blockLength lam X) (fun m => H i X m*H j X m)
        (cumulativeProfile sigma w) := by
    unfold orderedWeight
    simp only [pow_two,Finset.sum_mul_sum,extraAverage_finset_sum]
    rfl
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at hs
  have hv : (∑ i : Fin (k+1),lam^(d+1)*alpha lam i*l2Mass (f i)*l2Mass w)=
      lam^(d+1)*l2Mass w*familyW lam k f := by
    have he : ∀ i : Fin (k+1),lam^(d+1)*alpha lam i*l2Mass (f i)*l2Mass w=
        (lam^(d+1)*l2Mass w)*(alpha lam i*l2Mass (f i)) := fun _ => by ring
    simp only [he,←Finset.mul_sum]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => alpha lam j*l2Mass (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X => (he X).symm)

theorem distinctBox_pair_iff {h : ℕ} (b : Fin 2 → Fin h) :
    b∈distinctBox (fun _ => (1:ℤ)) ↔ b 0≠b 1 := by
  simp only [distinctBox,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hb he
    have hh : boxTuple (fun _ => (1:ℤ)) b 0=boxTuple (fun _ => (1:ℤ)) b 1 := by simp only [boxTuple,he]
    have hi := hb hh
    exact (by decide : (0:Fin 2)≠1) hi
  · intro hb i j hij
    have he : b i=b j := by
      apply Fin.ext
      exact_mod_cast (add_left_cancel (show (1:ℤ)+(b i:ℤ)=1+(b j:ℤ) from hij))
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hb he)
    · exact False.elim (hb he.symm)
    · rfl

theorem sum_distinctBox_pair {h : ℕ} (F : Fin h → Fin h → ℝ) :
    (∑ v∈distinctBox (s:=2) (h:=h) (fun _ => (1:ℤ)),F (v 0) (v 1))=
      ∑ b : Fin h,∑ c : Fin h,if b≠c then F b c else 0 := by
  classical
  have he : distinctBox (s:=2) (h:=h) (fun _ => (1:ℤ))=Finset.univ.filter (fun b => b 0≠b 1) := by
    ext b
    simp only [distinctBox_pair_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [he,Finset.sum_filter]
  calc
    _ = ∑ bc : Fin h × Fin h, if bc.1≠bc.2 then F bc.1 bc.2 else 0 :=
      Fintype.sum_equiv (finTwoArrowEquiv (Fin h)) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

theorem sum_first_interval (h : ℕ) (F : ℕ → ℝ) :
    (∑ b∈Finset.Ioc 0 h,F b)=∑ b : Fin h,F (1+b) := by
  have he : Finset.Ioc 0 h=Finset.Ico 1 (h+1) := by
    ext b
    simp only [Finset.mem_Ioc,Finset.mem_Ico]
    omega
  rw [he,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel,Finset.sum_range]

theorem sum_first_offdiagonal (h : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ b∈Finset.Ioc 0 h,∑ c∈(Finset.Ioc 0 h).erase b,F b c)=
      ∑ b : Fin h,∑ c : Fin h,if b≠c then F (1+b) (1+c) else 0 := by
  classical
  have he (b : ℕ) : (∑ c∈(Finset.Ioc 0 h).erase b,F b c)=
      ∑ c∈Finset.Ioc 0 h,if b≠c then F b c else 0 := by
    rw [←Finset.filter_ne,Finset.sum_filter]
  simp_rw [he,sum_first_interval]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  simp only [ne_eq,Nat.add_left_cancel_iff,Fin.val_inj]

theorem extraAverage_pair_identity {tau : ℝ} {X : ℕ} (hX : 2≤X) (h : ℕ)
    (H : ℕ → ℝ) (g : (Fin 1 → ℝ) → ℝ)
    (hgs : tsupport g⊆positiveSimplex 1 tau) :
    extraAverage X h H (cumulativeProfile (tau+tau) (tensorProfile g g))=
      ∑ b∈Finset.Ioc 0 h,∑ c∈(Finset.Ioc 0 h).erase b,
        average X (fun m => H m*divisorSum X (cumulativeProfile tau g) m (fun _ => b)^2*
          divisorSum X (cumulativeProfile tau g) m (fun _ => c)^2) := by
  classical
  have hd (m : ℕ) (v : Fin 2 → Fin h) :
      divisorSum X (cumulativeProfile (tau+tau) (tensorProfile g g)) m (fun i => 1+(v i:ℕ))=
        divisorSum X (cumulativeProfile tau g) m (fun _ => 1+(v 0:ℕ))*
        divisorSum X (cumulativeProfile tau g) m (fun _ => 1+(v 1:ℕ)) := by
    convert divisorSum_cumulative_tensor g g hgs hgs hX m
      (fun _ => 1+(v 0:ℕ)) (fun _ => 1+(v 1:ℕ)) using 1
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold extraAverage
  simp_rw [hd,mul_pow,←mul_assoc]
  rw [average_finset_sum]
  rw [sum_distinctBox_pair (fun b c : Fin h => average X (fun m =>
    H m*divisorSum X (cumulativeProfile tau g) m (fun _ => 1+(b:ℕ))^2*
      divisorSum X (cumulativeProfile tau g) m (fun _ => 1+(c:ℕ))^2)),
    sum_first_offdiagonal]

theorem unorderedWeight_extra_pair_limit {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (hbudget : 6*tau<1) (hlam : 0<lam)
    (g : (Fin 1 → ℝ) → ℝ) (hgc : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    (hgt : tsupport g⊆positiveSimplex 1 tau) :
    Tendsto (fun X : ℕ => extraAverage X (blockLength lam X)
      (fun m => unorderedWeight tau lam k f X m^2)
      (cumulativeProfile (tau+tau) (tensorProfile g g)))
      atTop (𝓝 (lam^2*l2Mass g^2*familyW lam k f)) := by
  have hh := orderedWeight_extra_limit f hf htau (by linarith : 0≤tau+tau)
    (by linarith : 2*(tau+(tau+tau))<1) hlam (d:=1) (tensorProfile g g)
    (tensorProfile_compact g g hgc hgc) (tensorProfile_smooth g g hgs hgs)
    (tensorProfile_tsupport g g hgt hgt)
  rw [l2Mass_tensor,←pow_two] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  simp only [orderedWeight_eq_unordered f hf hX]

theorem unorderedWeight_detector_bound (hBV : BombieriVinogradov) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : AdmissibleFamily tau k f)
    (htau : 0≤tau) (hbudget : 6*tau<1) (hlam : 0<lam)
    (hw : 0<familyW lam k f)
    (g : (Fin 1 → ℝ) → ℝ) (hgc : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    (hgt : tsupport g⊆positiveSimplex 1 tau) (hg0 : cumulativeProfile tau g 0=1) :
    ∀ᶠ X : ℕ in atTop,
      average X (fun m => unorderedWeight tau lam k f X m^2*
        detector X (Finset.Ioc 0 (blockLength lam X)) m^2)≤
      (lam+lam^2*l2Mass g^2+1)*familyW lam k f := by
  let q := fun X : ℕ => Real.log (2*X+2*blockLength lam X)/Real.log X
  let Z := unorderedWeight tau lam k f
  let E := fun X : ℕ => extraAverage X (blockLength lam X) (fun m => Z X m^2)
    (cumulativeProfile (tau+tau) (tensorProfile g g))
  have hlim := ((detector_log_ratio_tendsto hlam.le).mul
    (unorderedWeight_external_marked_limit hBV f hf htau (by linarith) hlam)).add
    (((detector_log_ratio_tendsto hlam.le).pow 2).mul
      (unorderedWeight_extra_pair_limit f hf htau hbudget hlam g hgc hgs hgt))
  simp only [one_mul,one_pow] at hlim
  have hlim' : Tendsto (fun X : ℕ => q X*average X (fun m => Z X m^2*
      detector X (Finset.Ioc 0 (blockLength lam X)) m)+q X^2*E X)
      atTop (𝓝 ((lam+lam^2*l2Mass g^2)*familyW lam k f)) := by
    convert hlim using 1
    congr 1
    ring
  have hstrict : (lam+lam^2*l2Mass g^2)*familyW lam k f<
      (lam+lam^2*l2Mass g^2+1)*familyW lam k f := by nlinarith
  have hu := hlim'.eventually_lt_const hstrict
  filter_upwards [eventually_ge_atTop 2,hu] with X hX hU
  apply le_trans _ hU.le
  have hh := weighted_detector_square_majorant (X:=X) (Y:=2*X+2*blockLength lam X)
    hX (by omega) (Finset.Ioc 0 (blockLength lam X))
    (by intro m hm b hb; have := Finset.mem_Ioc.mp hm; have := Finset.mem_Ioc.mp hb; omega)
    (by intro m hm b hb; have := Finset.mem_Ioc.mp hm; have := Finset.mem_Ioc.mp hb; omega)
    (fun m => Z X m^2) (fun _ _ => sq_nonneg _) (cumulativeProfile tau g)
    (by linarith : tau<1) (cumulativeProfile_budget tau g hgt) hg0
  rw [←extraAverage_pair_identity hX (blockLength lam X) (fun m => Z X m^2) g hgt] at hh
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,q,E] using hh

theorem index_density_of_bombieriVinogradov (hBV : BombieriVinogradov)
    (C : ℝ) (hC : 0<C) :
    ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      c*(N:ℝ)≤((largeGapIndices C N).card:ℝ) := by
  let tau : ℝ := 1/8
  let lam : ℝ := C+1
  have htau : 0<tau := by norm_num [tau]
  have hlam : 0<lam := by dsimp [lam]; linarith
  obtain ⟨g,hgs,hgc,hgt,_hgb,_hGc,_hGcompact,hg0⟩ := exists_detector_profile htau
  let D := lam+lam^2*l2Mass g^2+1
  have hD : 0<D := by dsimp [D]; positivity
  let eps := lam^2/(16*D)
  have heps : 0<eps := by dsimp [eps]; positivity
  obtain ⟨k,f,hf,_hf0,hw,hv⟩ := exists_family_small_marked_ratio hlam htau heps
  let w := familyW lam k f
  have hw' : 0<w := hw
  let a := lam*w/2
  let K := D*w
  let b := 2*(eps*w)
  have ha : 0<a := by dsimp [a]; positivity
  have hK : 0<K := mul_pos hD hw'
  have hab : a^2/K=4*(eps*w) := by
    dsimp [a,K,eps]
    field_simp
    ring
  have hb : b<a^2/K := by
    rw [hab]
    dsimp [b]
    nlinarith [mul_pos heps hw']
  obtain ⟨M,hM,hfourth⟩ := unorderedWeight_fourth_bound f hf htau.le
    (by norm_num [tau] : 4*tau<1) hlam
  apply index_density_from_weight_estimates hC
    (fun X m => unorderedWeight tau lam k f X m^2) a K b M ha hK hM hb
  · exact Eventually.of_forall fun _ _ _ => sq_nonneg _
  · have hlim := unorderedWeight_external_marked_limit hBV f hf htau.le
      (by norm_num [tau] : 2*tau<1/2) hlam
    have hlt : a<lam*familyW lam k f := by
      change lam*w/2<lam*w
      nlinarith [mul_pos hlam hw']
    exact Eventually.mono ((tendsto_order.mp hlim).1 a hlt) fun _ h => h.le
  · exact unorderedWeight_detector_bound hBV f hf htau.le
      (by norm_num [tau] : 6*tau<1) hlam hw g hgc hgs hgt hg0
  · have hlim := unorderedWeight_internal_marked_limit hBV f hf htau.le
      (by norm_num [tau] : 2*tau<1/2) hlam
    have hV : familyV lam k f≤eps*w := (div_le_iff₀ hw).mp hv
    have hlt : familyV lam k f<b := by
      dsimp [b]
      nlinarith [mul_pos heps hw']
    exact Eventually.mono ((tendsto_order.mp hlim).2 b hlt) fun _ h => h.le
  · filter_upwards [hfourth] with X hX
    simpa only [←pow_mul] using hX

end LargePrimeGaps

end OAI

end
