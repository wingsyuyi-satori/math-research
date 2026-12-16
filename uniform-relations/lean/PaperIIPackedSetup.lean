module

public import PaperIIPackedData
public import PaperIIPackedSeeds

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Quota
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem first_setup : setup 399999999 100000000 64 (4/7) = firstData := by
  unfold firstData
  refine assemble
    (exact_bits (by decide) (by decide) (by decide) (by decide))
    (exact_bits (by decide) (by decide) (by decide) (by decide)) seed_first
    (exact_height (by decide) (by decide) (by decide) (by decide) (by decide)) gain_first
    level_first (by norm_num [window])
    (exact_radius (by decide) (by decide) (by decide +kernel) (by decide +kernel)) ?_ ?_
  · exact exact_rounds (a:=13030) (b:=13016) (x:=74649693312) (y:=1)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact exact_rounds (a:=1442) (b:=1440) (x:=1499) (y:=378)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel)

theorem second_setup : setup 997 1000000000 64 (4/7) = secondData := by
  unfold secondData
  refine assemble
    (exact_bits (by decide) (by decide) (by decide) (by decide))
    (exact_bits (by decide) (by decide) (by decide) (by decide)) seed_second
    (exact_height (by decide) (by decide) (by decide) (by decide) (by decide)) gain_second
    level_second (by unfold window;rw [Nat.ceil_eq_iff (by decide)];norm_num)
    (exact_radius (by decide) (by decide) (by decide +kernel) (by decide +kernel)) ?_ ?_
  · exact exact_rounds (a:=319) (b:=304) (x:=4838400) (y:=1)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel)
  · exact exact_rounds (a:=223) (b:=221) (x:=1845) (y:=450)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel)

end
end PaperII.Packed
