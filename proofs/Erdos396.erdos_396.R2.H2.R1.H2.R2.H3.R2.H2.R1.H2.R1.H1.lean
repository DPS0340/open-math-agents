import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W43P_Erdos396_R2H2R1H2R2H3R2H2R1H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1.H1 := by
  intro n p
  rw [sq, Nat.div_div_eq_div_mul]

end W43P_Erdos396_R2H2R1H2R2H3R2H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1.H1 :=
  W43P_Erdos396_R2H2R1H2R2H3R2H2R1H2R1H1.sol
