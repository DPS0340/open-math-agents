import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1.H3.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W46P_Erdos396_R1H2R3H2R3H3R1H3R1H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R3.H1 :=
  fun _p m hp => (Nat.factorization_def m hp).symm

end W46P_Erdos396_R1H2R3H2R3H3R1H3R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R3.H1 :=
  W46P_Erdos396_R1H2R3H2R3H3R1H3R1H2R3H1.sol
