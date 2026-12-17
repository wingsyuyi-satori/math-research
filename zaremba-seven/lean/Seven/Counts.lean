import Seven.Main
import Seven.Small

namespace Seven

set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem rich_3 (c : ℕ) (hc : c % 2 = 1) (hb : c ≤ 39) : Rich 3 c := by
  by_cases ht : c ≤ 1
  · have : c = 1 := by omega
    rw [this]
    exact rich_one
  have lo : 3 ≤ c := by omega
  interval_cases c <;> try omega
  · exact rich_of_cert check_3 (by decide +kernel) (by decide)
  · exact rich_of_cert check_5 (by decide +kernel) (by decide)
  · exact rich_of_cert check_7 (by decide +kernel) (by decide)
  · exact rich_of_cert check_9 (by decide +kernel) (by decide)
  · exact rich_of_cert check_11 (by decide +kernel) (by decide)
  · exact rich_of_cert check_13 (by decide +kernel) (by decide)
  · exact rich_of_cert check_15 (by decide +kernel) (by decide)
  · exact rich_of_cert check_17 (by decide +kernel) (by decide)
  · exact rich_of_cert check_19 (by decide +kernel) (by decide)
  · exact rich_of_cert check_21 (by decide +kernel) (by decide)
  · exact rich_of_cert check_23 (by decide +kernel) (by decide)
  · exact rich_of_cert check_25 (by decide +kernel) (by decide)
  · exact rich_of_cert check_27 (by decide +kernel) (by decide)
  · exact rich_of_cert check_29 (by decide +kernel) (by decide)
  · exact rich_of_cert check_31 (by decide +kernel) (by decide)
  · exact rich_of_cert check_33 (by decide +kernel) (by decide)
  · exact rich_of_cert check_35 (by decide +kernel) (by decide)
  · exact rich_of_cert check_37 (by decide +kernel) (by decide)
  · exact rich_of_cert check_39 (by decide +kernel) (by decide)

theorem many_3 (c j : ℕ) (hc : c % 2 = 1) (hb : c ≤ 39) :
    Many 3 (7^(c*2^j)) (2^(j+2)) := rich_3 c hc hb j

theorem rich_4 (c : ℕ) (hc : c % 2 = 1) (hb : c ≤ 53) : Rich 4 c := by
  by_cases ht : c ≤ 39
  · exact (rich_3 c hc ht).raise (by decide)
  have lo : 41 ≤ c := by omega
  interval_cases c <;> try omega
  · exact rich_of_cert check_41 (by decide +kernel) (by decide)
  · exact rich_of_cert check_43 (by decide +kernel) (by decide)
  · exact rich_of_cert check_45 (by decide +kernel) (by decide)
  · exact rich_of_cert check_47 (by decide +kernel) (by decide)
  · exact rich_of_cert check_49 (by decide +kernel) (by decide)
  · exact rich_of_cert check_51 (by decide +kernel) (by decide)
  · exact rich_of_cert check_53 (by decide +kernel) (by decide)

theorem many_4 (c j : ℕ) (hc : c % 2 = 1) (hb : c ≤ 53) :
    Many 4 (7^(c*2^j)) (2^(j+2)) := rich_4 c hc hb j

theorem rich_5 (c : ℕ) (hc : c % 2 = 1) (hb : c ≤ 73) : Rich 5 c := by
  by_cases ht : c ≤ 53
  · exact (rich_4 c hc ht).raise (by decide)
  have lo : 55 ≤ c := by omega
  interval_cases c <;> try omega
  · exact rich_of_cert check_55 (by decide +kernel) (by decide)
  · exact rich_of_cert check_57 (by decide +kernel) (by decide)
  · exact rich_of_cert check_59 (by decide +kernel) (by decide)
  · exact rich_of_cert check_61 (by decide +kernel) (by decide)
  · exact rich_of_cert check_63 (by decide +kernel) (by decide)
  · exact rich_of_cert check_65 (by decide +kernel) (by decide)
  · exact rich_of_cert check_67 (by decide +kernel) (by decide)
  · exact rich_of_cert check_69 (by decide +kernel) (by decide)
  · exact rich_of_cert check_71 (by decide +kernel) (by decide)
  · exact rich_of_cert check_73 (by decide +kernel) (by decide)

theorem many_5 (c j : ℕ) (hc : c % 2 = 1) (hb : c ≤ 73) :
    Many 5 (7^(c*2^j)) (2^(j+2)) := rich_5 c hc hb j

end Seven
