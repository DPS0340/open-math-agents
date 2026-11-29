import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R3.H3.R2.H1

Credit: @DPS0340
-/

namespace W78P_Erdos396_R3H2R1H2R2H3R3H3R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H1 := by
  intro k t p hp _ hpk
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpk) (k + 1)) t

end W78P_Erdos396_R3H2R1H2R2H3R3H3R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H1 :=
  W78P_Erdos396_R3H2R1H2R2H3R3H3R2H1.sol
