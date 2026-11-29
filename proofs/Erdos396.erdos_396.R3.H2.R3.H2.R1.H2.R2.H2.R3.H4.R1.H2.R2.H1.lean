import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R3.H4.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W55P_Erdos396_R3H2R3H2R1H2R2H2R3H4R1H2R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2.H1 := by
  intro p m hp
  exact Nat.factorization_def m hp

end W55P_Erdos396_R3H2R3H2R1H2R2H2R3H4R1H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2.H1 :=
  W55P_Erdos396_R3H2R3H2R1H2R2H2R3H4R1H2R2H1.sol
