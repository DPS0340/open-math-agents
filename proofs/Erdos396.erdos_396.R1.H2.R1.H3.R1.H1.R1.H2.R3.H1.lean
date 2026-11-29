import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3.H1 := by
  intro p m r hp _ hcarry
  exact Nat.le_log_of_pow_le hp.one_lt (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m (p ^ r))))
