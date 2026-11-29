import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R3.H2

Credit: @DPS0340
-/

namespace W81P_Erdos396_R3H2R1H2R2H3R1H2R1H2R1H1R3H2

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro n p i hip hin hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hn : n = p * k + i := by omega
  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]

end W81P_Erdos396_R3H2R1H2R2H3R1H2R1H2R1H1R3H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H2 :=
  W81P_Erdos396_R3H2R1H2R2H3R1H2R1H2R1H1R3H2.sol
