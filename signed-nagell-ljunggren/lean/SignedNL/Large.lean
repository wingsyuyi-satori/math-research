import SignedNL.Residue

/-! A complete local obstruction to fifth cyclotomic values below 2^84
with exponent at least seven. Uses no assumption on the sign of x. -/
namespace SignedNL
open Check

namespace Large

def masks : List (ℕ × ℕ) := [
  (150, 2724917393896854622351359152560137046050),
  (161, 1058382502096649778732924396753509629979561728294),
  (41, 888776322295),
  (209, 59089713371214472348795621145051586415101697104716564970969778),
  (211, 2441319350794858537131668245990437429100524171581985770524113775),
  (31, 2001463659),
  (241, 1666542893962167214866476186501680182876389050380757021949329958811179439),
  (61, 1525493613023625087),
  (197, 87627262879603133893888699911070270113035933825721254935866)]

def accepted (z : ℕ) : Bool :=
  masks.all (fun k => bit k.2 (z % k.1))

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid : masks.all (fun k => decide (0 < k.1) && covers k.1 k.2 phi5) = true := by
  decide +kernel

theorem accepts {x : ℤ} {z : ℕ} (e : phi5 x = z) : accepted z = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have h := List.all_eq_true.mp valid k hk
  rw [Bool.and_eq_true] at h
  rcases h with ⟨p,h⟩
  have g := cover_ok (of_decide_eq_true p) h (fun {a b} h₀ => phi5_congr h₀) x
  rw [e,res_nat] at g
  exact g

/-- At y^q >= 2^84 all later candidates can be discarded by monotonicity. -/
def search (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y =>
    let z := y^q
    if 2^84 ≤ z then true else !accepted z && search q n (y+1)

theorem search_ok {q n y b : ℕ} (h : search q n b = true) (l : b ≤ y) (t : y < b+n)
    (s : y^q < 2^84) : accepted (y^q) = false := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    have lt := lt_of_le_of_lt (Nat.pow_le_pow_left l q) s
    rw [search] at h
    simp only [ite_eq_right (not_le.mpr lt)] at h
    simp at h
    by_cases eq : b = y
    · subst y
      exact h.1
    · exact ih (b := b+1) h.2 (by omega) (by omega)

theorem empty : allLT 77 (fun j => search (j+7) 4094 2) = true := by
  decide +kernel

end Large

theorem no_large_exp {x : ℤ} {y q : ℕ} (hy : 2 ≤ y) (hq : 7 ≤ q)
    (small : y^q < 2^84) (e : phi5 x = (y:ℤ)^q) : False := by
  have hq' : q < 84 := by
    by_contra! h
    exact (not_le.mpr small) ((Nat.pow_le_pow_left hy 84).trans
      (Nat.pow_le_pow_right (by omega) h))
  have hy' : y < 4096 := by
    by_contra! h
    have h₁ := (Nat.pow_le_pow_left h 7).trans (Nat.pow_le_pow_right (by omega) hq)
    exact (not_le.mpr small) (le_trans (by decide : 2^84 ≤ (4096:ℕ)^7) h₁)
  have chk : Large.search q 4094 2 = true := by
    have s := all_ok (f := fun j => Large.search (j+7) 4094 2) Large.empty (show q-7 < 77 by omega)
    change Large.search (q-7+7) 4094 2 = true at s
    rwa [Nat.sub_add_cancel hq] at s
  have no := Large.search_ok chk hy (by omega) small
  rw [Large.accepts (x:=x) (show phi5 x = ((y^q : ℕ):ℤ) by rw [e,Int.natCast_pow])] at no
  contradiction

end SignedNL
