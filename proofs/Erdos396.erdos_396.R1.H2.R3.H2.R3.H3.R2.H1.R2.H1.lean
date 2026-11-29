import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R2.H1

Credit: @DPS0340
-/

namespace W44P_Erdos396_R1H2R3H2R3H3R2H1R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2.H1 := by
  intro n p i hip hin hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hn : n = p * k + i := by omega
  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]

end W44P_Erdos396_R1H2R3H2R3H3R2H1R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2.H1 :=
  W44P_Erdos396_R1H2R3H2R3H3R2H1R2H1.sol
