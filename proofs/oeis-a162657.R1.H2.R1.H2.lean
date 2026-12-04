import OMAReductions.R_oeis_a162657_R1_H2_R1
import Mathlib

-- The divisor sum is sigma 1 (ArithmeticFunction.sigma_one_apply).

theorem OMA.solution : OMA.R_oeis_a162657_R1_H2_R1.H2 := by
  intro m
  exact (ArithmeticFunction.sigma_one_apply m).symm
