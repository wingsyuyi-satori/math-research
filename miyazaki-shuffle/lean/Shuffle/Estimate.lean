import Shuffle.Local

namespace Shuffle
open Real
variable {S L W m n e : ℕ}

private theorem base_member {p : ℕ} (hp : Nat.Prime p)
    (t : Case S L W m n e) (div : p ∣ S ∨ p ∣ L ∨ p ∣ W) :
    p ∈ Relevant (S^m) (L^n) (W^e) := by
  have hpS := t.s
  have hpL := t.l
  have hpW := t.w
  have hm : m ≠ 0 := by have := t.mn; omega
  have hn : n ≠ 0 := by have := t.lo; omega
  have he : e ≠ 0 := by have := t.ee; omega
  simp only [Relevant,Nat.primeFactors_pow _ hm,Nat.primeFactors_pow _ hn,
    Nat.primeFactors_pow _ he,Finset.mem_union,Nat.mem_primeFactors]
  rcases div with hd|hd|hd
  · exact .inl (.inl ⟨hp,hd,by omega⟩)
  · exact .inl (.inr ⟨hp,hd,by omega⟩)
  · exact .inr ⟨hp,hd,by omega⟩

theorem Case.ratio_bound (t : Case S L W m n e) (hn : 7 ≤ n) (d : ℕ)
    (hd : 2*d ≤ L^5) :
    d*W^e ≤ max (S^m) (L^n) := by
  have hL := t.l
  calc
    d*W^e ≤ d*(2*L^2) := Nat.mul_le_mul_left _ (t.we t.ee).le
    _ = 2*d * L^2 := by ring
    _ ≤ L^5 * L^2 := Nat.mul_le_mul_right _ hd
    _ = L^7 := by ring
    _ ≤ L^n := Nat.pow_le_pow_right (by omega) hn
    _ ≤ _ := le_max_right _ _

theorem Case.estimate (t : Case S L W m n e) (spec : DihedralInput)
    (hn : 7 ≤ n) (hm : 9 ≤ m) :
    0.04653 * n * log (L:ℝ) < 0.309*log (W:ℝ) +
      (arch (max (S^m) (L^n)) (W^e) + log 3 / 4 - 0.371 - bonus W*log 2 + loss W*log 3) := by
  have hs := t.s
  have hl := t.l
  have hw := t.w
  have hp := t.ratio_bound hn 125 (by have := Nat.pow_le_pow_left hl 5; omega)
  have h2 := base_member Nat.prime_two t t.residue.1
  have h3 := base_member Nat.prime_three t t.residue.2.1
  have hxy := (t.slco.pow_left m).pow_right n
  have hxd := (t.swco.pow_left m).pow_right e
  have hyd := (t.lwco.pow_left n).pow_right e
  have hh := spec (S^m) (L^n) (W^e) (by positivity) (by positivity) (by positivity)
    hxy hxd hyd t.near hp h2 h3 (goalAt (S^m) (L^n) W)
    (fun _ h => t.local_short hm h) (fun _ h => t.local_long hn h) (fun _ h => t.local_gap h)
  have he : e ≠ 0 := by have := t.ee; omega
  have hx : (S^m).primeFactors ⊆ Relevant (S^m) (L^n) (W^e) := by
    intro p h; exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h)))
  have hy : (L^n).primeFactors ⊆ Relevant (S^m) (L^n) (W^e) := by
    intro p h; exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h)))
  have hz : W.primeFactors ⊆ Relevant (S^m) (L^n) (W^e) := by
    intro p h
    exact Finset.mem_union.mpr (.inr (by rwa [Nat.primeFactors_pow _ he]))
  rw [exact_sum hx hy hz h2 h3] at hh
  rw [mul_assoc (0.04653:ℝ), ←log_pow, ← Nat.cast_pow] -- replace n log L with log of the power
  have hnn : 0 ≤ log (L^n:ℕ) := log_nonneg (by exact_mod_cast
    (show 1 ≤ L^n from Nat.one_le_pow _ _ (by omega)))
  rcases le_total (S^m) (L^n) with h | h
  · rw [max_eq_right h, min_eq_left h] at hh
    rw [max_eq_right h]
    linarith
  · have hlog := log_le_log (show (0:ℝ)<(↑(L^n:ℕ):ℝ) by positivity)
      (show (↑(L^n:ℕ):ℝ) ≤ ↑(S^m:ℕ) by exact_mod_cast h)
    rw [max_eq_left h,min_eq_right h] at hh
    rw [max_eq_left h]
    linarith

theorem Case.general_bound (t : Case S L W m n e) (spec : DihedralInput)
    (hn : 7 ≤ n) (hm : 9 ≤ m) :
    0.04653 * n * log (L:ℝ) < 0.309*log (W:ℝ) + 0.162 := by
  have hh := t.estimate spec hn hm
  unfold arch at hh
  split at hh
  · linarith [fee_tiny W]
  · linarith [fee_regular W]

theorem Case.large_bound (t : Case S L W m n e) (spec : DihedralInput)
    (hn : 7 ≤ n) (hm : 9 ≤ m) (big : 16384 ≤ L) :
    0.04653 * n * log (L:ℝ) < 0.309*log (W:ℝ) + 0.155 := by
  have hh := t.estimate spec hn hm
  have hr := t.ratio_bound hn 131072 (by have := Nat.pow_le_pow_left big 5; omega)
  rw [arch,ite_eq_left hr] at hh
  linarith [fee_tiny W]

end Shuffle
