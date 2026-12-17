import Seven.Multiplicity

namespace Seven

/- For c = 1 and K = 3 the first two levels need a separate count.
   At exponent four there are already eight suitable initial words. -/

private theorem small_1 : Many 3 (7^1) 4 := by
  refine ⟨fun i => [2,3,4,5].getD i 0,?_,?_⟩
  · intro i hi
    interval_cases i
    · exact euclid (K:=3) (w:=[3]) (d:=2) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[2]) (d:=3) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[1,1]) (d:=3) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[1,2]) (d:=2) (by simp [Valid]) (by decide) (by decide)
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;> decide +kernel

private theorem small_2 : Many 3 (7^2) 8 := by
  refine ⟨fun i => [13,15,18,19,30,31,34,36].getD i 0,?_,?_⟩
  · intro i hi
    interval_cases i
    · exact euclid (K:=3) (w:=[3,1,3]) (d:=3) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[3,3,1]) (d:=3) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[2,1,2,1,1]) (d:=2) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[2,1,1,2,1]) (d:=2) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[1,1,1,1,2,1]) (d:=2) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[1,1,1,2,1,1]) (d:=2) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[1,2,3,1]) (d:=3) (by simp [Valid]) (by decide) (by decide)
    · exact euclid (K:=3) (w:=[1,2,1,3]) (d:=3) (by simp [Valid]) (by decide) (by decide)
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;> decide +kernel

private theorem small_4 : Family (Ready 3 (7^4)) 8 := by
  refine ⟨fun i => [863,881,883,909,927,930,932,992].getD i 0,?_,?_⟩
  · intro i hi
    interval_cases i
    · exact ready_of_cert (show cert 3 4 863 2 2 [1,3,1,1,2,3,1,3] = true by decide +kernel)
    · exact ready_of_cert (show cert 3 4 881 2 2 [1,2,1,1,1,3,1,1,2,1] = true by decide +kernel)
    · exact ready_of_cert (show cert 3 4 883 2 2 [1,2,1,1,3,1,1,1,2,1] = true by decide +kernel)
    · exact ready_of_cert (show cert 3 4 909 2 2 [1,1,1,3,1,2,1,1,1,2] = true by decide +kernel)
    · exact ready_of_cert (show cert 3 4 927 2 2 [1,1,2,3,1,1,1,2,2] = true by decide +kernel)
    · exact ready_of_cert (show cert 3 4 930 2 2 [1,1,2,1,1,3,1,2,1,1] = true by decide +kernel)
    · exact ready_of_cert (show cert 3 4 932 2 2 [1,1,2,1,3,1,1,2,1,1] = true by decide +kernel)
    · exact ready_of_cert (show cert 3 4 992 2 2 [2,2,1,1,1,3,2,1,1] = true by decide +kernel)
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;> decide +kernel

theorem rich_one : Rich 3 1 := by
  intro j
  match j with
  | 0 => exact small_1
  | 1 => exact small_2
  | j+2 =>
    rw [show 1*2^(j+2)=4*2^j by rw [pow_add]; ring, pow_mul,
        show 2^(j+2+2)=8*2^j*2 by rw [pow_add,pow_add]; ring]
    exact (small_4.iterate (by decide) j).reflect

end Seven
