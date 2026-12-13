module

public import LUPlus.Squares.SieveDefs

@[expose] public section

/-!
# Soundness of the divisor enumeration

Every returned factor is prime. Its multiplicity need not be computed
by a trusted routine because the product is checked on every input.
-/
namespace LU.Squares.Sieve

private theorem first_prime_aux (n : ℕ) (hn : 2 ≤ n) (j i : ℕ) (hi : 2 ≤ i)
    (lower : ∀ m : ℕ, 2 ≤ m → m ∣ n → i ≤ m) : Nat.Prime (first n j i) := by
  induction j generalizing i with
  | zero => exact Nat.prime_two
  | succ j ih =>
    simp only [first,Nat.ble_eq,Nat.beq_eq]
    split
    · split
      · rename_i h
        exact Nat.prime_def_lt'.mpr ⟨hi,fun m hm hl hd =>
          (Nat.not_le_of_gt hl) (lower _ hm (hd.trans (Nat.dvd_of_mod_eq_zero h)))⟩
      · rename_i h
        refine ih (i+1) (by omega) ?_
        intro m hm hd
        have hle := lower m hm hd
        have hne : i ≠ m := by
          rintro rfl
          exact h (Nat.mod_eq_zero_of_dvd hd)
        omega
    · rename_i h
      by_contra hnot
      have hle := lower n.minFac (Nat.minFac_prime (by omega : n ≠ 1)).two_le (Nat.minFac_dvd _)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
      rw [Nat.pow_two] at hsq
      exact h ((Nat.mul_le_mul hle hle).trans hsq)

private def Primes (l : List (ℕ × ℕ)) := ∀ a ∈ l, Nat.Prime a.1

private theorem include_prime (p : ℕ) (hp : Nat.Prime p)
    (l : List (ℕ × ℕ)) (hl : Primes l) : Primes (includeFactor p l) := by
  match l with
  | [] => simpa [Primes,includeFactor] using hp
  | (q,k)::l =>
    rw [includeFactor]
    split
    · rintro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact hp
      · exact hl _ (List.mem_cons_of_mem _ h)
    · rintro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact hp
      · exact hl _ h

private theorem split_prime (j n : ℕ) : Primes (splitN j n) := by
  induction j generalizing n with
  | zero => simp [Primes,splitN]
  | succ j ih =>
    simp only [splitN,Nat.ble_eq]
    split
    · simp [Primes]
    · exact include_prime _ (first_prime_aux n (by omega) 135 2 le_rfl
        (fun _ h _ => h)) _ (ih _)

private theorem allPow_spec (p t : ℕ) (hp : 0 < p) (f : ℕ → Bool) (k v i : ℕ) (hi : i ≤ k)
    (h : allPow t p f k v = true) (hlt : p^i * v < t) : f (p^i * v) = true := by
  induction k generalizing v i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst i
    simp only [Nat.pow_zero,Nat.one_mul] at hlt ⊢
    rw [allPow,Bool.or_eq_true,Nat.ble_eq] at h
    exact h.resolve_left (Nat.not_le_of_gt hlt)
  | succ k ih =>
    rw [allPow,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at hlt ⊢
      exact (h.resolve_left (by omega)).1
    | succ i =>
      have hv : v ≤ p^(i+1)*v :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos hp)
      have htv : ¬ t ≤ v := by omega
      rw [Nat.pow_succ,Nat.mul_assoc] at hlt ⊢
      exact ih _ _ (by omega) (h.resolve_left htv).2 hlt

private theorem value_pos (l : List (ℕ × ℕ)) (hl : Primes l) : 0 < value l := by
  induction l with
  | nil => simp [value]
  | cons z l ih =>
    obtain ⟨p,k⟩ := z
    rw [value]
    exact Nat.mul_pos (Nat.pow_pos (hl (p,k) (by simp)).pos)
      (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)))

private theorem products_spec (t : ℕ) (f : ℕ → Bool) (l : List (ℕ × ℕ))
    (hl : Primes l) (v d : ℕ) (h : products t f l v = true)
    (hd : d ∣ (value l)^8) (hlt : d*v < t) : f (d*v) = true := by
  induction l generalizing d v with
  | nil =>
    simp [value] at hd
    subst d
    simpa [products] using h
  | cons z l ih =>
    obtain ⟨p,k⟩ := z
    have hp : Nat.Prime p := hl (p,k) (by simp)
    have hl' : Primes l := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    rw [value,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm k] at hd
    obtain ⟨g,b,hg,hb,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hg
    have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb (Nat.pow_pos (value_pos _ hl'))
    rw [products] at h
    rw [Nat.mul_comm (p^i) b,Nat.mul_assoc] at hlt ⊢
    have hpv := (Nat.le_mul_of_pos_left (p^i*v) hb0).trans_lt hlt
    exact ih hl' _ _ (allPow_spec p t hp.pos _ _ _ _ hi h hpv) hb hlt

theorem cell_spec (n d : ℕ) (ok : cell n = true) (hd : d ∣ n^8) (hlt : d < n^4) :
    testDiv n (n^4) ((n-1)^2) ((n+1)^2) d = true := by
  simp only [cell,Bool.and_eq_true,Nat.beq_eq,allDiv] at ok
  have h := products_spec _ _ _ (split_prime _ _) 1 d ok.2
    (by rw [ok.1]; exact hd) (by simpa using hlt)
  simpa using h

theorem groupCheck_spec (len start i : ℕ) (hi : i < len) (h : groupCheck len start = true) :
    cell (start+2*i) = true := by
  induction len generalizing start i with
  | zero => omega
  | succ len ih =>
    rw [groupCheck,Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [show start + 2*(i+1) = start + 2 + 2*i by omega]
      exact ih _ _ (by omega) h.2

end LU.Squares.Sieve
