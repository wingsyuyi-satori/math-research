module

public import LyndonUllman.Words

@[expose] public section

/-! Cutting the common prefix and bounding each fibre of the collision map. -/
namespace LU

variable {p d e l m t : ℕ} {u v h k w : Word} {C D : Finset Word}

def quotWord (p : ℕ) (u h v k : Word) : Word :=
  invWord k ++ invWord (v.drop p) ++ u.drop p ++ h

theorem quot_length (p : ℕ) (u h v k : Word) :
    (quotWord p u h v k).length =
      k.length + (v.length - p) + (u.length - p) + h.length := by
  simp only [quotWord, List.length_append, invWord_length, List.length_drop]

theorem quot_shaped (hu : Shaped u) (hh : Shaped h) (hv : Shaped v) (hk : Shaped k)
    (hne : u ≠ v) (hlen : u.length = v.length) (ht : 0 < t)
    (hp : commonLen u v = p) :
    Shaped (List.replicate t .a ++ quotWord p u h v k) := by
  have hpu : p < u.length := hp ▸ common_lt hne hlen
  have hpv : p < v.length := hpu.trans_le hlen.le
  have hmid : Reduced (invWord (v.drop p) ++ u.drop p) := by
    rw [← hp]
    exact (common_cut hu.1 hv.1 hne).1
  have hmid_start : BStart (invWord (v.drop p) ++ u.drop p) :=
    (hv.2.2.drop hpv).inv_start.append _
  have hmid_end : BEnd (invWord (v.drop p) ++ u.drop p) :=
    (hu.2.2.drop hpu).append _
  have hrest : Reduced (invWord k ++ (invWord (v.drop p) ++ u.drop p)) :=
    hk.1.invWord.append_AB hmid hk.2.1.inv_end hmid_start
  have hquot : Reduced (quotWord p u h v k) := by
    have ht' := hrest.append_BA hh.1 (hmid_end.append _) hh.2.1
    simpa only [quotWord, List.append_assoc] using ht'
  have hstart : BStart (quotWord p u h v k) :=
    ((hk.2.2.inv_start.append _).append _).append _
  have hend : BEnd (quotWord p u h v k) := hh.2.2.append _
  have ha : AStart (List.replicate t .a) := by
    cases t with
    | zero => omega
    | succ t => rw [List.replicate_succ]; exact Or.inl rfl
  have he : AEnd (List.replicate t .a) := by
    cases t with
    | zero => omega
    | succ t =>
      rw [List.replicate_succ']
      exact AEnd.append (v := [.a]) (Or.inl rfl) _
  exact ⟨(reduced_replicate t .a).append_AB hquot he hstart, ha.append _, hend.append _⟩

/-- At a fixed cut the two suffixes and the integer-word factors are readable. -/
theorem quot_read {u' h' v' k' : Word}
    (hU : u.length = u'.length) (hV : v.length = v'.length)
    (hK : k.length = k'.length)
    (he : quotWord p u h v k = quotWord p u' h' v' k') :
    u.drop p = u'.drop p ∧ h = h' ∧ v.drop p = v'.drop p ∧ k = k' := by
  simp only [quotWord, List.append_assoc] at he
  obtain ⟨ek, e1⟩ := List.append_inj he (by simp only [invWord_length, hK])
  obtain ⟨ev, e2⟩ := List.append_inj e1 (by simp only [invWord_length, List.length_drop, hV])
  obtain ⟨eu, eh⟩ := List.append_inj e2 (by simp only [List.length_drop, hU])
  exact ⟨eu, eh, invWord_injective ev, invWord_injective ek⟩

theorem quot_inj_of_take {u' h' v' k' : Word}
    (hU : u.length = u'.length) (hV : v.length = v'.length)
    (hK : k.length = k'.length)
    (h₁ : commonLen u v = p) (h₂ : commonLen u' v' = p)
    (he : quotWord p u h v k = quotWord p u' h' v' k')
    (hp : u.take p = u'.take p) :
    ((u,h),(v,k)) = ((u',h'),(v',k')) := by
  obtain ⟨eu, eh, ev, ek⟩ := quot_read hU hV hK he
  have hL : u.take p = v.take p := h₁ ▸ common_take u v
  have hR : u'.take p = v'.take p := h₂ ▸ common_take u' v'
  have hpv := hL.symm.trans (hp.trans hR)
  have ueq : u = u' := by
    simpa only [List.take_append_drop] using congrArg₂ (fun x y : Word => x ++ y) hp eu
  have veq : v = v' := by
    simpa only [List.take_append_drop] using congrArg₂ (fun x y : Word => x ++ y) hpv ev
  exact Prod.ext (Prod.ext ueq eh) (Prod.ext veq ek)

theorem quot_fiber_card {F : Finset ((Word × Word) × Word × Word)}
    (hC : Good C d) (hD : Good D e) (hd : 0 < d)
    (hF : ∀ z ∈ F, z.1.1 ∈ seqs C m ∧ z.1.2 ∈ seqs D l ∧
      z.2.1 ∈ seqs C m ∧ z.2.2 ∈ seqs D l ∧ z.1.1 ≠ z.2.1 ∧
      commonLen z.1.1 z.2.1 = p ∧ quotWord p z.1.1 z.1.2 z.2.1 z.2.2 = w) :
    F.card ≤ C.card ^ (p/d + 1) := by
  rw [← seqs_card hC]
  apply Finset.card_le_card_of_injOn
    (fun z : (Word × Word) × Word × Word => z.1.1.take ((p/d+1)*d))
  · intro z hz
    obtain ⟨hu, _, hv, _, hne, hp, _⟩ := hF z hz
    have hx := common_lt hne ((seqs_length hC hu).trans (seqs_length hC hv).symm)
    rw [hp, seqs_length hC hu] at hx
    exact seqs_take hC hu ((Nat.div_lt_iff_lt_mul hd).mpr hx)
  · rintro ⟨⟨u,h⟩,⟨v,k⟩⟩ hz ⟨⟨u',h'⟩,⟨v',k'⟩⟩ hz' he
    obtain ⟨hu, _, hv, hk, _, hp, hq⟩ := hF _ hz
    obtain ⟨hu', _, hv', hk', _, hp', hq'⟩ := hF _ hz'
    have htr := congrArg (List.take p) he
    have hle : p ≤ (p/d+1)*d := by
      rw [Nat.mul_comm]
      exact (Nat.lt_mul_div_succ p hd).le
    simp only [List.take_take, min_eq_left hle] at htr
    exact quot_inj_of_take ((seqs_length hC hu).trans (seqs_length hC hu').symm)
      ((seqs_length hC hv).trans (seqs_length hC hv').symm)
      ((seqs_length hD hk).trans (seqs_length hD hk').symm)
      hp hp' (hq.trans hq'.symm) htr

end LU
