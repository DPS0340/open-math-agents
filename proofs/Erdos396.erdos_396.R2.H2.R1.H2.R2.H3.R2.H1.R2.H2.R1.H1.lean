import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H1.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W55P_Erdos396_R2H2R1H2R2H3R2H1R2H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R1.H1 := by
  intro p x h
  rw [sq]
  exact Nat.le_sqrt.mp h

end W55P_Erdos396_R2H2R1H2R2H3R2H1R2H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R1.H1 :=
  W55P_Erdos396_R2H2R1H2R2H3R2H1R2H2R1H1.sol
