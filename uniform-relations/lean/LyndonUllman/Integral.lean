module

public import LyndonUllman.Words
public import LyndonUllman.Count
public import LyndonUllman.Algebra

@[expose] public section

/-! Equal-length integral words with more choices than their real size. -/
namespace LU

variable {t s m d : ℕ} {w v : Word}

theorem seqs_bound {S : Finset Word} {q : ℝ} {D : ℕ}
    (hs : ∀ z ∈ S, Bound D (eval q z)) (hm : 0 < m) (hw : w ∈ seqs S m) :
    Bound (D^m) (eval q w) := by
  induction m generalizing w with
  | zero => omega
  | succ m ih =>
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_seqs_succ.mp hw
    by_cases h : m = 0
    · subst m
      simp [seqs] at hy
      simpa [hy] using hs x hx
    · rw [eval_append, pow_succ']
      exact (hs x hx).mul (ih (by omega) hy)

theorem seqs_den {S : Finset Word} {q : ℝ} {r : ℕ}
    (hs : ∀ z ∈ S, Den t r (eval q z)) (hw : w ∈ seqs S m) :
    Den t (m*r) (eval q w) := by
  induction m generalizing w with
  | zero =>
    simp [seqs] at hw
    simpa [hw] using den_one t
  | succ m ih =>
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_seqs_succ.mp hw
    rw [eval_append, Nat.succ_mul, Nat.add_comm]
    exact (hs x hx).mul (ih hy)

namespace Integral

def run (t i : ℕ) : Word := List.replicate t .a ++ List.replicate i .b

lemma run_shape {i : ℕ} (ht : 0<t) (hi : 0 < i) : Shaped (run t i) := by
  cases t <;> cases i <;> try omega
  exact shaped_replicates _ _

lemma run_bound (s : ℕ) {i j : ℕ} (ht : 0<t) (hi : i<2^(j+1)) :
    Bound (2^(s+3+j)) (eval ((s:ℝ)/t) (run t i)) := by
  rw [run, eval_append, eval_pad s t ht]
  apply ((bound_A s).mul (bound_Bpow ((s:ℝ)/t) i)).mono
  have hs : s+1 ≤ 2^s := Nat.lt_two_pow_self
  calc
    _ ≤ 2 * 2^s * (2 * 2^(j+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) (Nat.mul_le_mul_left 2 hi)
    _ = _ := by rw [pow_succ, pow_add, pow_add]; ring

lemma run_den (s : ℕ) {i : ℕ} (ht : 0<t) :
    Den t 0 (eval ((s:ℝ)/t) (run t i)) := by
  rw [run, eval_append, eval_pad s t ht]
  exact (den_A s t).mul (den_Bpow _ i t)

lemma b_prefix {i j : ℕ} (hw : w.head? ≠ some .b) (hv : v.head? ≠ some .b)
    (he : List.replicate i Letter.b ++ w = List.replicate j Letter.b ++ v) :
    i = j ∧ w = v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using he
    | succ j =>
      simp [List.replicate_succ] at he
      subst w
      simp at hw
  | succ i ih =>
    cases j with
    | zero =>
      simp [List.replicate_succ] at he
      subst v
      simp at hv
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at he
      obtain ⟨rfl, hv⟩ := ih he
      exact ⟨rfl,hv⟩

lemma run_inj {i j : ℕ} (hw : w.head? ≠ some .b) (hv : v.head? ≠ some .b)
    (he : run t i ++ w = run t j ++ v) : i = j ∧ w = v := by
  simp only [run, List.append_assoc] at he
  exact b_prefix hw hv (List.append_cancel_left he)

def lo (z : ℕ × ℕ) := 2^z.1 + z.2 % 2^z.1
def hi (J : ℕ) (z : ℕ × ℕ) := 2^(J-z.1) + z.2 / 2^z.1
def pair (t J : ℕ) (z : ℕ × ℕ) := run t (lo z) ++ run t (hi J z)
def dom (J : ℕ) := Finset.range J ×ˢ Finset.range (2^J)
def tab (t J : ℕ) := (dom J).image (pair t J)

lemma lo_spec (z : ℕ × ℕ) : 2^z.1 ≤ lo z ∧ lo z < 2^(z.1+1) := by
  have hh := Nat.mod_lt z.2 (by positivity : 0<(2:ℕ)^z.1)
  unfold lo
  rw [pow_succ]
  omega

lemma hi_spec {J : ℕ} {z : ℕ × ℕ} (hz : z ∈ dom J) :
    2^(J-z.1) ≤ hi J z ∧ hi J z < 2^(J-z.1+1) := by
  simp [dom] at hz
  have hv : z.2 / (2^z.1) < 2^(J-z.1) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← pow_add, Nat.sub_add_cancel hz.1.le]
    exact hz.2
  unfold hi
  rw [pow_succ]
  exact ⟨Nat.le_add_right _ _, by rw [Nat.mul_two]; exact Nat.add_lt_add_left hv _⟩

lemma pair_head {J : ℕ} {z : ℕ × ℕ} (ht : 0<t) (u : Word) :
    (run t (hi J z) ++ u).head? ≠ some .b := by
  cases t with
  | zero => omega
  | succ t => simp [run, List.replicate_succ]

lemma pair_inj {J : ℕ} {x y : ℕ × ℕ} (ht : 0<t)
    (hw : w.head? ≠ some .b) (hv : v.head? ≠ some .b)
    (he : pair t J x ++ w = pair t J y ++ v) : x = y ∧ w = v := by
  simp only [pair, List.append_assoc] at he
  obtain ⟨hl, he'⟩ := run_inj (pair_head ht w) (pair_head ht v) he
  obtain ⟨hu, hwv⟩ := run_inj hw hv he'
  have hxy : x.1 = y.1 := by
    rcases lt_trichotomy x.1 y.1 with h|h|h
    · have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
      exact False.elim ((lo_spec x).2.not_ge (ha.trans ((lo_spec y).1.trans hl.ge)))
    · exact h
    · have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
      exact False.elim ((lo_spec y).2.not_ge (ha.trans ((lo_spec x).1.trans hl.le)))
  unfold lo at hl
  unfold hi at hu
  rw [hxy] at hl hu
  have hs := Nat.add_left_cancel hl
  have hd := Nat.add_left_cancel hu
  refine ⟨Prod.ext hxy ?_, hwv⟩
  have hx := Nat.mod_add_div x.2 (2^y.1)
  rw [hs,hd,Nat.mod_add_div] at hx
  exact hx.symm

lemma pair_card (t J : ℕ) (ht : 0<t) : (tab t J).card = J*2^J := by
  unfold tab
  rw [Finset.card_image_of_injOn]
  · simp [dom]
  · intro x _ y _ h
    have he : pair t J x ++ [] = pair t J y ++ [] := by rw [h]
    exact (pair_inj ht (by simp) (by simp) he).1

lemma props {J : ℕ} {z : ℕ × ℕ} (ht : 0 < t) (hz : z ∈ dom J) (s : ℕ) :
    Shaped (pair t J z) ∧ (pair t J z).length ≤ 2*t+2^(J+2) ∧
    Den t 0 (eval ((s:ℝ)/t) (pair t J z)) ∧
    Bound (2^(2*(s+3)+J)) (eval ((s:ℝ)/t) (pair t J z)) := by
  have hj : z.1 < J := (Finset.mem_range.mp (Finset.mem_product.mp hz).1)
  have ha := lo_spec z
  have hb := hi_spec hz
  have hl : 0 < lo z := lt_of_lt_of_le (by positivity) ha.1
  have hh : 0 < hi J z := lt_of_lt_of_le (by positivity) hb.1
  refine ⟨(run_shape ht hl).append (run_shape ht hh), ?_, ?_, ?_⟩
  · have hx := ha.2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hj.le))
    have hy := hb.2.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.sub_le J z.1)))
    simp only [pair, run, List.length_append, List.length_replicate]
    rw [show J+2=J+1+1 by omega, pow_succ _ (J+1)]
    omega
  · rw [pair, eval_append]
    exact (run_den s ht).mul (run_den s ht)
  · rw [pair, eval_append, show 2*(s+3)+J=s+3+z.1+(s+3+(J-z.1)) by omega, pow_add]
    exact (run_bound s ht ha.2).mul (run_bound s ht hb.2)

lemma tab_props {J : ℕ} (ht : 0 < t) (hw : w ∈ tab t J) (s : ℕ) :
    Shaped w ∧ w.length ≤ 2*t+2^(J+2) ∧
    Den t 0 (eval ((s:ℝ)/t) w) ∧
    Bound (2^(2*(s+3)+J)) (eval ((s:ℝ)/t) w) := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  exact props ht hz s

lemma many_props {J : ℕ} (ht : 0 < t) (hw : w ∈ seqs (tab t J) m) :
    (w = [] ∨ Shaped w) ∧ w.length ≤ m*(2*t+2^(J+2)) := by
  induction m generalizing w with
  | zero =>
    simp [seqs] at hw
    simp [hw]
  | succ m ih =>
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_seqs_succ.mp hw
    obtain ⟨hshape, hlen, _⟩ := tab_props ht hx 1
    obtain ⟨hys, hyl⟩ := ih hy
    constructor
    · right
      rcases hys with rfl|h
      · simpa using hshape
      · exact hshape.append h
    · rw [List.length_append, Nat.succ_mul]
      omega

lemma after {J : ℕ} (ht : 0 < t) (hw : w ∈ seqs (tab t J) m) :
    w.head? ≠ some .b := by
  rcases (many_props ht hw).1 with rfl | h
  · simp
  · rcases h.2.1 with h|h <;> simp [h]

lemma many_card (t J m : ℕ) (ht : 0 < t) : (seqs (tab t J) m).card = (J*2^J)^m := by
  induction m with
  | zero => simp [seqs]
  | succ m ih =>
    rw [seqs, Finset.card_image_of_injOn]
    · rw [Finset.card_product, pair_card _ _ ht, ih, pow_succ']
    · rintro ⟨x,u⟩ hxu ⟨y,v⟩ hyv he
      obtain ⟨hx, hu⟩ := Finset.mem_product.mp hxu
      obtain ⟨hy, hv⟩ := Finset.mem_product.mp hyv
      obtain ⟨xx, _, hxx⟩ := Finset.mem_image.mp hx
      obtain ⟨yy, _, hyy⟩ := Finset.mem_image.mp hy
      change x ++ u = y ++ v at he
      change pair t J xx = x at hxx
      change pair t J yy = y at hyy
      rw [←hxx,←hyy] at he
      obtain ⟨rfl, huv⟩ := pair_inj ht (after ht hu) (after ht hv) he
      exact Prod.ext (hxx.symm.trans hyy) huv

lemma count_gap (L a : ℕ) (hL : 0<L) :
    ∃ m : ℕ, 0<m ∧ (m*L+1)*2^(a*m+1) < (2^(a+2))^m := by
  let m := 2*(L+1)
  have hm : 0 < m := by omega
  refine ⟨m, hm, ?_⟩
  have hh : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have h2 : (m*L+1)*2 < (m+1)*(m+1) := by
    unfold m
    nlinarith
  have h3 : (m*L+1)*2 < 2^m * 2^m := h2.trans_le (Nat.mul_le_mul hh hh)
  calc
    _ = ((m*L+1)*2)*2^(a*m) := by rw [pow_succ]; ring
    _ < (2^m * 2^m) * 2^(a*m) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; ring

end Integral

open Integral in
theorem integer_table (s t : ℕ) (ht : 0<t) :
    ∃ (c e : ℕ) (D : Finset Word), 0 < c ∧ 0 < e ∧ Good D e ∧
    D.card = 2^(c+1) ∧ ∀ w ∈ D, Den t 0 (eval ((s:ℝ)/t) w) ∧
      Bound (2^c) (eval ((s:ℝ)/t) w) := by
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
  · simpa using (seqs_den (r:=0) (t:=t) (q:=(s:ℝ)/t)
      (fun z hz => (tab_props ht hz s).2.2.1) hu)
  · change Bound (2^(a*m)) _
    rw [pow_mul]
    exact seqs_bound (D:=2^a) (fun z hz => (tab_props ht hz s).2.2.2) hm hu

end LU
