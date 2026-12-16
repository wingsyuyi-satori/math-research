import SignedNL.Fees
import SignedNL.LogValues

/-! The C, D-plus, contact and total bounds from the first table. -/
namespace SignedNL.Profile
open Real LogCertificate
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem same_X  {G : ℝ} (hG : 2.41509272 ≤ G) : Profile.X.same G ≤ -2.49796879 := by
  norm_num [same,Cell.diagonal,Cell.cross,Cell.F,cells,Cell.pairs,Real.log_one,Real.log_zero]
  linarith only [hG,log_1_4.1,log_1_4.2,log_3_4.1,log_3_4.2]

theorem reflection_X : Profile.X.reflect ≤ 0.48186190 := by
  norm_num [reflect,Cell.reflection,Cell.F,cells,Cell.pairs,Real.log_one,Real.log_zero]
  linarith only [log_1_2.1,log_1_2.2,log_5_4.1,log_5_4.2,log_2.1,log_2.2]

theorem contacts_X : Profile.X.contacts ≤ 1.05935128 := by
  norm_num [contacts,Cell.contact,max_def,min_def,cells,Cell.pairs,Real.log_one,Real.log_zero]
  linarith only [log_2.1,log_2.2,log_3.1,log_3.2]

theorem same_P  {G : ℝ} (hG : 2.41509272 ≤ G) : Profile.P.same G ≤ -1.52860402 := by
  norm_num [same,Cell.diagonal,Cell.cross,Cell.F,cells,Cell.pairs,Real.log_one,Real.log_zero]
  linarith only [hG,log_5_462.1,log_5_462.2,log_5_22.1,log_5_22.2,log_5_21.1,log_5_21.2,log_20_63.1,log_20_63.2,log_65_198.1,log_65_198.2,log_4_9.1,log_4_9.2,log_5_9.1,log_5_9.2,log_16_21.1,log_16_21.2,log_17_22.1,log_17_22.2]

theorem reflection_P : Profile.P.reflect ≤ 0.29324232 := by
  norm_num [reflect,Cell.reflection,Cell.F,cells,Cell.pairs,Real.log_one,Real.log_zero]
  linarith only [log_5_11.1,log_5_11.2,log_215_462.1,log_215_462.2,log_10_21.1,log_10_21.2,log_155_198.1,log_155_198.2,log_50_63.1,log_50_63.2,log_10_9.1,log_10_9.2,log_27_22.1,log_27_22.2,log_26_21.1,log_26_21.2,log_14_9.1,log_14_9.2,log_2.1,log_2.2]

theorem contacts_P : Profile.P.contacts ≤ 0.67824629 := by
  norm_num [contacts,Cell.contact,max_def,min_def,cells,Cell.pairs,Real.log_one,Real.log_zero]
  linarith only [log_2.1,log_2.2,log_3.1,log_3.2]

theorem cost_le (a : Profile) {G : ℝ} (hG : 2.41509272 ≤ G) : a.cost G ≤ a.ceiling := by
  cases a with
  | X =>
    rw [cost]
    apply (div_le_iff₀ (by norm_num [mass])).mpr
    norm_num [ceiling,mass]
    linarith only [same_X hG,reflection_X,contacts_X]
  | P =>
    rw [cost]
    apply (div_le_iff₀ (by norm_num [mass])).mpr
    norm_num [ceiling,mass]
    linarith only [same_P hG,reflection_P,contacts_P]

end SignedNL.Profile
