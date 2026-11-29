import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R2.H1 := by
  intro p n j hp _ hle
  exact Nat.le_log_of_pow_le hp.one_lt (hle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
