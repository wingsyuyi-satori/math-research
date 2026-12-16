module

public import PaperIIPackedTen

@[expose] public section

namespace PaperII.Packed
noncomputable section


open Quota Columns

theorem seed_first : seed 399999999 100000000 64 = 710 := by
  have h := exact_ten (e:=8) (by decide) (by decide +kernel) (by decide +kernel)
  rw [sample28,sample58] at h
  exact seed_exact (by decide) (by decide) (by decide) (by decide +kernel)
    h (by decide +kernel) (by decide +kernel)

theorem seed_second : seed 997 1000000000 64 = 1 := by
  have h := exact_ten (e:=9) (by decide) (by decide +kernel) (by decide +kernel)
  rw [sample29,sample59] at h
  exact seed_exact (by decide) (by decide) (by decide) (by decide +kernel)
    h (by decide +kernel) (by decide +kernel)

end
end PaperII.Packed
