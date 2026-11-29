import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W16P_R1H2R1H3R3H1R1H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro p n j hp hj hle
  have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hpow_le : p ^ j ≤ 2 * n := le_trans hle (by omega)
  have hpow_pos : 0 < p ^ j := pow_pos hp.pos j
  exact Nat.le_log_of_pow_le hp.one_lt hpow_le

end W16P_R1H2R1H3R3H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1.H1 :=
  W16P_R1H2R1H3R3H1R1H2R1H1.sol
