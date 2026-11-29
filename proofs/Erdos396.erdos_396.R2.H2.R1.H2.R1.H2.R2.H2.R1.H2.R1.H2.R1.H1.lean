import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W39P_Erdos396_R2H2R1H2R1H2R2H2R1H2R1H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hmod hle
  exact ⟨0, by simpa [hmod] using hle⟩

end W39P_Erdos396_R2H2R1H2R1H2R2H2R1H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 :=
  W39P_Erdos396_R2H2R1H2R1H2R2H2R1H2R1H2R1H1.sol
