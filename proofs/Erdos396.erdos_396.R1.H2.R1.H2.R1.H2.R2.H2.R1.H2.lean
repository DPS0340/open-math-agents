import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2

Credit: @DPS0340
-/

namespace W71P_Erdos396_R1H2R1H2R1H2R2H2R1H2

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro B p d hdp hle
  have h1 : p * (p + d) < 2 * p ^ 2 := by nlinarith
  nlinarith

end W71P_Erdos396_R1H2R1H2R1H2R2H2R1H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 :=
  W71P_Erdos396_R1H2R1H2R1H2R2H2R1H2.sol
