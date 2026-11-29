import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H3.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W56P_Erdos396_R2H2R1H2R3H3R3H3R1H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R1_H2_R1.H1 := by
  intro n p i hmod hle
  exact ⟨0, by simpa [hmod] using hle⟩

end W56P_Erdos396_R2H2R1H2R3H3R3H3R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R1_H2_R1.H1 :=
  W56P_Erdos396_R2H2R1H2R3H3R3H3R1H2R1H1.sol
