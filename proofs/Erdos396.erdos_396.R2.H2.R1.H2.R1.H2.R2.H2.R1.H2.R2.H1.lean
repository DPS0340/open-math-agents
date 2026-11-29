import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W16P_R2H2R1H2R1H2R2H2R1H2R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R2.H1 := by
  intro n p i hmod hle
  exact ⟨1, le_rfl, by simpa [pow_one, hmod] using hle⟩

end W16P_R2H2R1H2R1H2R2H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R2.H1 :=
  W16P_R2H2R1H2R1H2R2H2R1H2R2H1.sol
