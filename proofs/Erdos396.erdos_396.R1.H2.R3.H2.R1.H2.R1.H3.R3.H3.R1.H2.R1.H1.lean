import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W43P_Erdos396_R1H2R3H2R1H2R1H3R3H3R1H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R1_H2_R1.H1 := by
  intro p m hp
  exact Nat.factorization_def m hp

end W43P_Erdos396_R1H2R3H2R1H2R1H3R3H3R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R1_H2_R1.H1 :=
  W43P_Erdos396_R1H2R3H2R1H2R1H3R3H3R1H2R1H1.sol
