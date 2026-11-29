import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2.R2.H2

Credit: @DPS0340
-/

namespace W46P_Erdos396_R1H2R3H2R2H2R1H3R2H2R2H2

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R2.H2 := by
  intro k _ h
  exact absurd Nat.lt_two_pow_self h

end W46P_Erdos396_R1H2R3H2R2H2R1H3R2H2R2H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R2.H2 :=
  W46P_Erdos396_R1H2R3H2R2H2R1H3R2H2R2H2.sol
