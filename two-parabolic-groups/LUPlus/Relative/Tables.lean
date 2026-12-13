module

public import LUPlus.Relative.Cost
import all LyndonUllman.Initial

@[expose] public section

/-!
Two kinds of tables for arbitrary real 0 < q < 4.
Adapted from LyndonUllman.Initial and LyndonUllman.Integral.
The first kind can be arbitrarily large. The second costs zero
and has cardinality strictly larger than the real size bound.
-/

namespace LU.Relative

open InitialProof in
theorem seed_table (q : ℝ) (t r : ℕ) (hs : 0 < q) (hq : q < 4) :
    ∃ (n d : ℕ) (C : Finset Word), 0<n ∧ 0<d ∧ Good C d ∧ C.card=2^r ∧
    ∀ w∈C, Paid t n (freeWord w) ∧ Bound 4 (eval q w) := by
  obtain ⟨k,hk,hb⟩ := orbit_seed q hs hq (r+2)
  let d := k*2+r*(k*2)+k*2
  have hd : 0<d := by dsimp [d]; positivity
  have hg := table_good k hk r
  refine ⟨d,d,table k r,hd,hd,hg,table_card k hk r,?_⟩
  intro w hw
  constructor
  · have h := paid_length t w
    rw [(hg w hw).1] at h
    exact h
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨_,_,l,hl,hh,he⟩ := mid_properties q hv
    let M := (P q)^k
    have h : eval q (U k ++ v ++ U k) = (M :: l ++ [M]).prod := by
      simp [eval_append,u_eval k q,he,M]
    change Bound 4 (eval q (U k ++ v ++ U k))
    rw [h]
    refine hb _ (by simp [hl,Nat.add_assoc]) ?_
    intro X hX
    simp at hX
    rcases hX with rfl|hX|rfl
    · exact Or.inl rfl
    · exact hh X hX
    · exact Or.inl rfl


open Integral

private theorem single_run {q : ℝ} {s t i j : ℕ}
    (hp : Bound (2*(s+1)) (eval q (List.replicate t .a))) (hi : i<2^(j+1)) :
    Bound (2^(s+3+j)) (eval q (run t i)) := by
  rw [run, eval_append]
  apply (hp.mul (bound_Bpow q i)).mono
  have hs : s+1 ≤ 2^s := Nat.lt_two_pow_self
  calc
    _ ≤ 2 * 2^s * (2 * 2^(j+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) (Nat.mul_le_mul_left 2 hi)
    _ = _ := by rw [pow_succ, pow_add, pow_add]; ring

private theorem tab_values {q : ℝ} {s t J : ℕ} {w : Word}
    (hp : Bound (2*(s+1)) (eval q (List.replicate t .a))) (hw : w ∈ tab t J) :
    Paid t 0 (freeWord w) ∧ Bound (2^(2*(s+3)+J)) (eval q w) := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
  have hj : z.1 < J := Finset.mem_range.mp (Finset.mem_product.mp hz).1
  constructor
  · simp only [pair, run, fw_mul]
    exact ((paid_pad t).mul (paid_b t _)).mul ((paid_pad t).mul (paid_b t _))
  · rw [pair, eval_append, show 2*(s+3)+J=s+3+z.1+(s+3+(J-z.1)) by omega, pow_add]
    exact (single_run hp (lo_spec z).2).mul (single_run hp (hi_spec hz).2)

theorem zero_table (q : ℝ) (s t : ℕ) (ht : 0<t)
    (hp : Bound (2*(s+1)) (eval q (List.replicate t .a))) :
    ∃ (c e : ℕ) (D : Finset Word), 0 < c ∧ 0 < e ∧ Good D e ∧
    D.card = 2^(c+1) ∧ ∀ w ∈ D, Paid t 0 (freeWord w) ∧
      Bound (2^c) (eval q w) := by
  let J := 2^(2*(s+3)+2)
  let a := 2*(s+3)+J
  let L := 2*t+2^(J+2)
  obtain ⟨m, hm, hgap⟩ := count_gap L a (by unfold L; positivity)
  let U := seqs (tab t J) m
  let c := a*m
  have hcard : U.card = (2^(a+2))^m := by
    rw [show U = seqs (tab t J) m from rfl, many_card _ _ _ ht]
    have hr : J * 2^J = 2^(a+2) := by
      rw [show a+2=(2*(s+3)+2)+J by unfold a; omega, pow_add]
    rw [hr]
  have hshape : ∀ w ∈ U, Shaped w ∧ w.length ≤ m*L := by
    intro w hw
    obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x ∈ tab t J, ∃ y, x ++ y = w ∧ (y=[] ∨ Shaped y) := by
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_seqs_succ.mp hw
        exact ⟨x,hx,y,rfl,(many_props ht hy).1⟩
    refine ⟨?_,(many_props ht hw).2⟩
    rw [←hy]
    rcases hxy with rfl|h
    · simpa using (tab_props ht hx s).1
    · exact (tab_props ht hx s).1.append h
  have hgood : ∃ e ∈ Finset.range (m*L+1),
      2^(c+1) ≤ (U.filter (fun w => w.length=e)).card := by
    by_contra hex
    have hb : U.card ≤ (Finset.range (m*L+1)).card * 2^(c+1) := by
      apply fiber_upper U _ List.length
      · exact fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (hshape x hx).2)
      · intro y hy
        exact le_of_not_ge (fun h => hex ⟨y,hy,h⟩)
    rw [Finset.card_range, hcard] at hb
    exact (not_le.mpr hgap) hb
  obtain ⟨e,_,he⟩ := hgood
  obtain ⟨D,hD,hnum⟩ := Finset.exists_subset_card_eq he
  have hd : Good D e := by
    intro w hw
    obtain ⟨hu,hwe⟩ := Finset.mem_filter.mp (hD hw)
    exact ⟨hwe,(hshape w hu).1⟩
  have hepos : 0<e := by
    have hn : D.Nonempty := Finset.card_pos.mp (hnum.symm ▸ (by positivity : 0 < (2:ℕ)^(c+1)))
    obtain ⟨w,hw⟩ := hn
    obtain ⟨hwe,_,hstart,_⟩ := hd w hw
    cases w with
    | nil => simp [AStart] at hstart
    | cons x w => simp [← hwe]
  have hc : 0 < c := by unfold c a; positivity
  refine ⟨c,e,D,hc,hepos,hd,hnum,?_⟩
  intro w hw
  have hu : w ∈ seqs (tab t J) m := (Finset.mem_filter.mp (hD hw)).1
  constructor
  · simpa using (paid_seqs (n:=0) (t:=t) (fun z hz => (tab_values hp hz).1) hu)
  · change Bound (2^(a*m)) _
    rw [pow_mul]
    exact seqs_bound (D:=2^a) (fun z hz => (tab_values hp hz).2) hm hu

end LU.Relative
