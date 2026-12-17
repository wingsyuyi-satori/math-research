import Seven.Seeds

namespace Seven

theorem base_one : Tower 3 1 := one_tower seed_2

theorem oddPart_3 (c : ℕ) (hc : c % 2 = 1) (hb : c ≤ 39) : Tower 3 c := by
  have lo : 1 ≤ c := by omega
  interval_cases c <;> try omega
  · exact base_one
  · exact seed_3.tower
  · exact seed_5.tower
  · exact seed_7.tower
  · exact seed_9.tower
  · exact seed_11.tower
  · exact seed_13.tower
  · exact seed_15.tower
  · exact seed_17.tower
  · exact seed_19.tower
  · exact seed_21.tower
  · exact seed_23.tower
  · exact seed_25.tower
  · exact seed_27.tower
  · exact seed_29.tower
  · exact seed_31.tower
  · exact seed_33.tower
  · exact seed_35.tower
  · exact seed_37.tower
  · exact seed_39.tower

theorem bound_3 (c j : ℕ) (hc : c % 2 = 1) (hb : c ≤ 39) :
    HasNumerator 3 (7^(c*2^j)) := oddPart_3 c hc hb j

theorem oddPart_4 (c : ℕ) (hc : c % 2 = 1) (hb : c ≤ 53) : Tower 4 c := by
  by_cases ht : c ≤ 39
  · exact (oddPart_3 c hc ht).raise (by decide)
  have lo : 41 ≤ c := by omega
  interval_cases c <;> try omega
  · exact seed_41.tower
  · exact seed_43.tower
  · exact seed_45.tower
  · exact seed_47.tower
  · exact seed_49.tower
  · exact seed_51.tower
  · exact seed_53.tower

theorem bound_4 (c j : ℕ) (hc : c % 2 = 1) (hb : c ≤ 53) :
    HasNumerator 4 (7^(c*2^j)) := oddPart_4 c hc hb j

theorem oddPart_5 (c : ℕ) (hc : c % 2 = 1) (hb : c ≤ 73) : Tower 5 c := by
  by_cases ht : c ≤ 53
  · exact (oddPart_4 c hc ht).raise (by decide)
  have lo : 55 ≤ c := by omega
  interval_cases c <;> try omega
  · exact seed_55.tower
  · exact seed_57.tower
  · exact seed_59.tower
  · exact seed_61.tower
  · exact seed_63.tower
  · exact seed_65.tower
  · exact seed_67.tower
  · exact seed_69.tower
  · exact seed_71.tower
  · exact seed_73.tower

theorem bound_5 (c j : ℕ) (hc : c % 2 = 1) (hb : c ≤ 73) :
    HasNumerator 5 (7^(c*2^j)) := oddPart_5 c hc hb j

theorem family_47 (j : ℕ) : HasNumerator 5 (7^(47*2^j)) :=
  bound_5 47 j (by decide) (by decide)

private theorem decompose (n : ℕ) (hn : 0 < n) :
    ∃ c j : ℕ, c % 2=1 ∧ n=c*2^j ∧ c ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n%2=1
    · exact ⟨n,0,he,by simp,le_rfl⟩
    obtain ⟨c,j,hc,hj,hl⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨c,j+1,hc,by rw [pow_succ,← mul_assoc,← hj]; omega,by omega⟩

/-- Every positive exponent up to the next even integer is included. -/
theorem range_3 (n : ℕ) (hn : 0 < n) (hi : n ≤ 40) : HasNumerator 3 (7^n) := by
  obtain ⟨c,j,hc,hj,hl⟩ := decompose n hn
  rw [hj]
  exact bound_3 c j hc (by omega)

theorem range_4 (n : ℕ) (hn : 0 < n) (hi : n ≤ 54) : HasNumerator 4 (7^n) := by
  obtain ⟨c,j,hc,hj,hl⟩ := decompose n hn
  rw [hj]
  exact bound_4 c j hc (by omega)

theorem range_5 (n : ℕ) (hn : 0 < n) (hi : n ≤ 74) : HasNumerator 5 (7^n) := by
  obtain ⟨c,j,hc,hj,hl⟩ := decompose n hn
  rw [hj]
  exact bound_5 c j hc (by omega)

end Seven
