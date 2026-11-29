import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W29P_Erdos396_R1H2R1H2R3H2R2H3R1H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1.H1 := by
  intro n p r
  rw [pow_succ', Nat.div_div_eq_div_mul]

end W29P_Erdos396_R1H2R1H2R3H2R2H3R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1.H1 :=
  W29P_Erdos396_R1H2R1H2R3H2R2H3R1H2R1H1.sol
