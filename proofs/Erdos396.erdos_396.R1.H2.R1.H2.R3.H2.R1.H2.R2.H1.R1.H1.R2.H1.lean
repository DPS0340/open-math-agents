import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1.H1.R2.H1

Credit: @DPS0340
-/

namespace W49P_Erdos396_R1H2R1H2R3H2R1H2R2H1R1H1R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2.H1 := by
  intro p x h
  rw [sq]
  exact Nat.le_sqrt.mp h

end W49P_Erdos396_R1H2R1H2R3H2R1H2R2H1R1H1R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2.H1 :=
  W49P_Erdos396_R1H2R1H2R3H2R1H2R2H1R1H1R2H1.sol
