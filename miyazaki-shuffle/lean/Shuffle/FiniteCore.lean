import Std

namespace Shuffle

def allBelow (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => P k && allBelow P k

theorem below_true {P : Nat → Bool} {n : Nat} (h : allBelow P n = true)
    {i : Nat} (hi : i < n) : P i = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hh : i = k
    · exact hh ▸ h.1
    · exact ih h.2 (by omega)

def away (s l w : Nat) : Bool :=
  allBelow (fun j =>
    let n := j + 3
    let x := l ^ n
    allBelow (fun i =>
      let y := s ^ (n + 1 + i)
      let gap := (x - y) + (y - x)
      !(gap == w || gap == w*w)) (n-1)) 8

def testPair (f g : Nat) : Bool :=
  let a := f*f-g*g
  let b := 2*f*g
  let c := f*f+g*g
  away a c b && away b c a && away (min a b) (max a b) c

def testRow (k : Nat) : Bool := allBelow (fun i => testPair (k+1) (i+1)) k

set_option maxHeartbeats 0
set_option maxRecDepth 4000
private theorem in_batch {a k : Nat} (hb : allBelow (fun i => testRow (a+i)) 6 = true)
    (lo : a ≤ k) (hi : k < a + 6) : testRow k = true := by
  have h := below_true hb (show k-a < 6 by omega)
  simpa [Nat.add_sub_of_le lo] using h

private theorem batch0 : allBelow (fun i => testRow (0 + i)) 6 = true := by decide +kernel
private theorem batch1 : allBelow (fun i => testRow (6 + i)) 6 = true := by decide +kernel
private theorem batch2 : allBelow (fun i => testRow (12 + i)) 6 = true := by decide +kernel
private theorem batch3 : allBelow (fun i => testRow (18 + i)) 6 = true := by decide +kernel
private theorem batch4 : allBelow (fun i => testRow (24 + i)) 6 = true := by decide +kernel
private theorem batch5 : allBelow (fun i => testRow (30 + i)) 6 = true := by decide +kernel
private theorem batch6 : allBelow (fun i => testRow (36 + i)) 6 = true := by decide +kernel
private theorem batch7 : allBelow (fun i => testRow (42 + i)) 6 = true := by decide +kernel
private theorem batch8 : allBelow (fun i => testRow (48 + i)) 6 = true := by decide +kernel
private theorem batch9 : allBelow (fun i => testRow (54 + i)) 6 = true := by decide +kernel
private theorem batch10 : allBelow (fun i => testRow (60 + i)) 6 = true := by decide +kernel
private theorem batch11 : allBelow (fun i => testRow (66 + i)) 6 = true := by decide +kernel
private theorem batch12 : allBelow (fun i => testRow (72 + i)) 6 = true := by decide +kernel
private theorem batch13 : allBelow (fun i => testRow (78 + i)) 6 = true := by decide +kernel
private theorem batch14 : allBelow (fun i => testRow (84 + i)) 6 = true := by decide +kernel
private theorem batch15 : allBelow (fun i => testRow (90 + i)) 6 = true := by decide +kernel
private theorem batch16 : allBelow (fun i => testRow (96 + i)) 6 = true := by decide +kernel
private theorem batch17 : allBelow (fun i => testRow (102 + i)) 6 = true := by decide +kernel
private theorem batch18 : allBelow (fun i => testRow (108 + i)) 6 = true := by decide +kernel
private theorem batch19 : allBelow (fun i => testRow (114 + i)) 6 = true := by decide +kernel
private theorem batch20 : allBelow (fun i => testRow (120 + i)) 6 = true := by decide +kernel
private theorem batch21 : allBelow (fun i => testRow (126 + i)) 6 = true := by decide +kernel
private theorem batch22 : allBelow (fun i => testRow (132 + i)) 6 = true := by decide +kernel
private theorem batch23 : allBelow (fun i => testRow (138 + i)) 6 = true := by decide +kernel
private theorem batch24 : allBelow (fun i => testRow (144 + i)) 6 = true := by decide +kernel
private theorem batch25 : allBelow (fun i => testRow (150 + i)) 6 = true := by decide +kernel

theorem smallRows {k : Nat} (hk : k < 156) : testRow k = true := by
  by_cases hi6 : k < 6
  · exact in_batch batch0 (by omega) (by omega)
  by_cases hi12 : k < 12
  · exact in_batch batch1 (by omega) (by omega)
  by_cases hi18 : k < 18
  · exact in_batch batch2 (by omega) (by omega)
  by_cases hi24 : k < 24
  · exact in_batch batch3 (by omega) (by omega)
  by_cases hi30 : k < 30
  · exact in_batch batch4 (by omega) (by omega)
  by_cases hi36 : k < 36
  · exact in_batch batch5 (by omega) (by omega)
  by_cases hi42 : k < 42
  · exact in_batch batch6 (by omega) (by omega)
  by_cases hi48 : k < 48
  · exact in_batch batch7 (by omega) (by omega)
  by_cases hi54 : k < 54
  · exact in_batch batch8 (by omega) (by omega)
  by_cases hi60 : k < 60
  · exact in_batch batch9 (by omega) (by omega)
  by_cases hi66 : k < 66
  · exact in_batch batch10 (by omega) (by omega)
  by_cases hi72 : k < 72
  · exact in_batch batch11 (by omega) (by omega)
  by_cases hi78 : k < 78
  · exact in_batch batch12 (by omega) (by omega)
  by_cases hi84 : k < 84
  · exact in_batch batch13 (by omega) (by omega)
  by_cases hi90 : k < 90
  · exact in_batch batch14 (by omega) (by omega)
  by_cases hi96 : k < 96
  · exact in_batch batch15 (by omega) (by omega)
  by_cases hi102 : k < 102
  · exact in_batch batch16 (by omega) (by omega)
  by_cases hi108 : k < 108
  · exact in_batch batch17 (by omega) (by omega)
  by_cases hi114 : k < 114
  · exact in_batch batch18 (by omega) (by omega)
  by_cases hi120 : k < 120
  · exact in_batch batch19 (by omega) (by omega)
  by_cases hi126 : k < 126
  · exact in_batch batch20 (by omega) (by omega)
  by_cases hi132 : k < 132
  · exact in_batch batch21 (by omega) (by omega)
  by_cases hi138 : k < 138
  · exact in_batch batch22 (by omega) (by omega)
  by_cases hi144 : k < 144
  · exact in_batch batch23 (by omega) (by omega)
  by_cases hi150 : k < 150
  · exact in_batch batch24 (by omega) (by omega)
  exact in_batch batch25 (by omega) (by omega)
end Shuffle
