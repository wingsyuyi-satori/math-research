module

public import PaperIIPackedSetup

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Quota LU Runs

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def report (s t : ℕ) :=
  let X := setup s t 64 (4/7)
  (X.u,bits s,seed s t 64,X.g,X.R₀,X.z,X.R,X.V,X.h,X.I,X.J,
    bits (2*X.d X.N),bits (2*X.f X.N))


theorem first_lengths :
    bits (2*firstData.d firstData.N) = 38915 ∧
    bits (2*firstData.f firstData.N) = 38007 := by
  constructor <;> exact exact_bits (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel)

theorem first_example :
    report 399999999 100000000 =
      (27,29,710,14,800,1442,882,113051,800000,23289,993,38915,38007) := by
  unfold report
  have hv : bits 399999999 = 29 := exact_bits (by decide) (by decide) (by decide) (by decide)
  simp only [first_setup,seed_first,hv,first_lengths.1,first_lengths.2]
  rfl

theorem second_lengths :
    bits (2*secondData.d secondData.N) = 907 ∧
    bits (2*secondData.f secondData.N) = 741 := by
  constructor <;> exact exact_bits (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel)

theorem second_example :
    report 997 1000000000 =
      (30,10,1,15,4,223,137,17694,41,320,157,907,741) := by
  unfold report
  have hv : bits 997 = 10 := exact_bits (by decide) (by decide) (by decide) (by decide)
  simp only [second_setup,seed_second,hv,second_lengths.1,second_lengths.2]
  rfl

theorem actual_word {s t a b : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hc : s.Coprime t) (he : s < 4*t)
    (h : let X := setup s t 64 (4/7)
         bits (2*X.d X.N) = a ∧ bits (2*X.f X.N) = b) :
    ∃ w : Word, w ≠ [] ∧ Reduced w ∧ eval (s/(t:ℝ)) w = 1 ∧
      w.length ≤ 2^a ∧ σ w ≤ 2^b := by
  obtain ⟨w,hw,hr,hi,h₁,h₂⟩ := finite s t 64 (4/7) hs ht hc he
    (by decide) (by norm_num) (by norm_num)
  have sub {n k : ℕ} (h : bits n = k) : n ≤ 2^k := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact Nat.zero_le _
    exact (bits_iff hn k).mp h.le
  exact ⟨w,hw,hr,hi,h₁.trans (sub h.1),h₂.trans (sub h.2)⟩

theorem first_word :
    ∃ w : Word, w ≠ [] ∧ Reduced w ∧ eval (399999999/(100000000:ℝ)) w = 1 ∧
      w.length ≤ 2^38915 ∧ σ w ≤ 2^38007 := by
  apply actual_word (s:=399999999) (t:=100000000) (by decide) (by decide) (by decide) (by decide)
  rw [first_setup]
  exact first_lengths

theorem second_word :
    ∃ w : Word, w ≠ [] ∧ Reduced w ∧ eval (997/(1000000000:ℝ)) w = 1 ∧
      w.length ≤ 2^907 ∧ σ w ≤ 2^741 := by
  apply actual_word (s:=997) (t:=1000000000) (by decide) (by decide) (by decide) (by decide)
  rw [second_setup]
  exact second_lengths

end
end PaperII.Packed
