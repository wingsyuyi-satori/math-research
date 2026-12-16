import SignedNL.Gains
import SignedNL.LogValues

/-! The five rows of the local-gain table. The breakpoints are witnesses
for the three interval tests in K_formula. -/
namespace SignedNL.Row
open Real LogCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem checkX30 : 0.273002 ≤ value .X3 false := by
  have h1 := K_formula (d:=2/3) (w:=34/75) (l:=1) (r:=4) (i:=25/17) (j:=50/17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1
  rw [h1]
  linarith only [log_34_25.1,log_34_25.2,log_25_17.1,log_25_17.2,log_2.1,log_2.2,log_3.1,log_3.2]

theorem checkX31 : 0.127381 ≤ value .X3 true := by
  have h1 := K_formula (d:=2/3) (w:=26/75) (l:=1) (r:=4) (i:=25/13) (j:=50/13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1
  rw [h1]
  linarith only [log_26_25.1,log_26_25.2,log_25_13.1,log_25_13.2,log_2.1,log_2.2,log_3.1,log_3.2]

theorem checkP10 : 0.105684 ≤ value .P1 false := by
  have h1 := K_formula (d:=1) (w:=57/100) (l:=1) (r:=9/5) (i:=100/57) (j:=100/57)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := K_formula (d:=0) (w:=57/100) (l:=9/5) (r:=21/5) (i:=9/5) (j:=200/57)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := K_formula (d:=1) (w:=57/100) (l:=21/5) (r:=22/5) (i:=21/5) (j:=21/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1 h2 h3
  rw [h1,h2,h3]
  linarith only [log_513_500.1,log_513_500.2,log_22_21.1,log_22_21.2,log_1197_1000.1,log_1197_1000.2,log_100_57.1,log_100_57.2,log_2.1,log_2.2,log_3.1,log_3.2]

theorem checkP11 : 0 ≤ value .P1 true := by
  have h1 := K_formula (d:=1) (w:=0) (l:=1) (r:=9/5) (i:=9/5) (j:=9/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := K_formula (d:=0) (w:=0) (l:=9/5) (r:=21/5) (i:=21/5) (j:=21/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := K_formula (d:=1) (w:=0) (l:=21/5) (r:=22/5) (i:=22/5) (j:=22/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1 h2 h3
  rw [h1,h2,h3]
  norm_num

theorem checkP20 : 0.225745 ≤ value .P2 false := by
  have h1 := K_formula (d:=1) (w:=79/200) (l:=1) (r:=9/5) (i:=9/5) (j:=9/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := K_formula (d:=1/2) (w:=79/200) (l:=9/5) (r:=21/5) (i:=9/5) (j:=300/79)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := K_formula (d:=1) (w:=79/200) (l:=21/5) (r:=22/5) (i:=21/5) (j:=21/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1 h2 h3
  rw [h1,h2,h3]
  linarith only [log_22_21.1,log_22_21.2,log_553_500.1,log_553_500.2,log_9_5.1,log_9_5.2,log_2.1,log_2.2,log_3.1,log_3.2]

theorem checkP21 : 0.059049 ≤ value .P2 true := by
  have h1 := K_formula (d:=1) (w:=3/10) (l:=1) (r:=9/5) (i:=9/5) (j:=9/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := K_formula (d:=1/2) (w:=3/10) (l:=9/5) (r:=21/5) (i:=9/5) (j:=21/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := K_formula (d:=1) (w:=3/10) (l:=21/5) (r:=22/5) (i:=21/5) (j:=21/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1 h2 h3
  rw [h1,h2,h3]
  linarith only [log_22_21.1,log_22_21.2,log_9_5.1,log_9_5.2,log_2.1,log_2.2,log_3.1,log_3.2]

theorem checkP50 : 0.295152 ≤ value .P5 false := by
  have h1 := K_formula (d:=1) (w:=79/200) (l:=1) (r:=9/5) (i:=9/5) (j:=9/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := K_formula (d:=4/5) (w:=79/200) (l:=9/5) (r:=21/5) (i:=160/79) (j:=240/79)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := K_formula (d:=1) (w:=79/200) (l:=21/5) (r:=22/5) (i:=21/5) (j:=21/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1 h2 h3
  rw [h1,h2,h3]
  linarith only [log_22_21.1,log_22_21.2,log_800_711.1,log_800_711.2,log_553_400.1,log_553_400.2,log_9_5.1,log_9_5.2,log_2.1,log_2.2,log_3.1,log_3.2]

theorem checkP51 : 0.121749 ≤ value .P5 true := by
  have h1 := K_formula (d:=1) (w:=3/10) (l:=1) (r:=9/5) (i:=9/5) (j:=9/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := K_formula (d:=4/5) (w:=3/10) (l:=9/5) (r:=21/5) (i:=8/3) (j:=4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := K_formula (d:=1) (w:=3/10) (l:=21/5) (r:=22/5) (i:=21/5) (j:=21/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1 h2 h3
  rw [h1,h2,h3]
  linarith only [log_22_21.1,log_22_21.2,log_21_20.1,log_21_20.2,log_40_27.1,log_40_27.2,log_9_5.1,log_9_5.2,log_2.1,log_2.2,log_3.1,log_3.2]

theorem checkP70 : 0.302472 ≤ value .P7 false := by
  have h1 := K_formula (d:=1) (w:=79/200) (l:=1) (r:=9/5) (i:=9/5) (j:=9/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := K_formula (d:=6/7) (w:=79/200) (l:=9/5) (r:=21/5) (i:=1200/553) (j:=1600/553)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := K_formula (d:=1) (w:=79/200) (l:=21/5) (r:=22/5) (i:=21/5) (j:=21/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1 h2 h3
  rw [h1,h2,h3]
  linarith only [log_22_21.1,log_22_21.2,log_2000_1659.1,log_2000_1659.2,log_11613_8000.1,log_11613_8000.2,log_9_5.1,log_9_5.2,log_2.1,log_2.2,log_3.1,log_3.2]

theorem checkP71 : 0.127308 ≤ value .P7 true := by
  have h1 := K_formula (d:=1) (w:=3/10) (l:=1) (r:=9/5) (i:=9/5) (j:=9/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := K_formula (d:=6/7) (w:=3/10) (l:=9/5) (r:=21/5) (i:=20/7) (j:=80/21)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := K_formula (d:=1) (w:=3/10) (l:=21/5) (r:=22/5) (i:=21/5) (j:=21/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,a,Profile.gain,Profile.mass,Profile.test,k,w,feeFlag]
  norm_num [piece,Real.log_one] at h1 h2 h3
  rw [h1,h2,h3]
  linarith only [log_22_21.1,log_22_21.2,log_441_400.1,log_441_400.2,log_100_63.1,log_100_63.2,log_9_5.1,log_9_5.2,log_2.1,log_2.2,log_3.1,log_3.2]

theorem table (r : Row) : r.rate ≤ (r.value false + r.value true)/2 := by
  cases r with
  | X3 => simp only [rate]; linarith only [checkX30,checkX31]
  | P1 => simp only [rate]; linarith only [checkP10,checkP11]
  | P2 => simp only [rate]; linarith only [checkP20,checkP21]
  | P5 => simp only [rate]; linarith only [checkP50,checkP51]
  | P7 => simp only [rate]; linarith only [checkP70,checkP71]

theorem lower (r : Row) {c d : ℝ} (hc : 0 ≤ c) (hd : c*(1-1/r.k) ≤ d) :
    r.rate*c ≤ r.pair c d :=
  r.threshold r.table hc hd

end SignedNL.Row
