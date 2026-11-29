import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2.R2.H2

Credit: @DPS0340
-/

namespace W45P_Erdos1052_R3H2R2H2R1H3R2H2R2H2

theorem sol : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2.H2 := by
  exact ⟨7, fun _ _ h => by omega⟩

end W45P_Erdos1052_R3H2R2H2R1H3R2H2R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2.H2 :=
  W45P_Erdos1052_R3H2R2H2R1H3R2H2R2H2.sol
