import OMAReductions.R_oeis_a162657_R1_H1_R1
import Mathlib

-- Bridge: the divisor sum of m is the arithmetic function sigma 1 at m.

theorem OMA.solution : OMA.R_oeis_a162657_R1_H1_R1.H2 := by
  intro m
  rw [ArithmeticFunction.sigma_one_apply]
