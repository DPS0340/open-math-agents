import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H1

Credit: @DPS0340
-/

namespace W74P_Erdos396_R1H2R1H2R1H2R2H2R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro i hi
  constructor
  · interval_cases i <;> decide
  · intro q hq hq17
    interval_cases q <;> first | (exfalso; revert hq; decide) | (interval_cases i <;> decide)

end W74P_Erdos396_R1H2R1H2R1H2R2H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H1 :=
  W74P_Erdos396_R1H2R1H2R1H2R2H2R2H1.sol
