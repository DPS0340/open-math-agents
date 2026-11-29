import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W46P_Erdos396_R1H2R1H3R1H1R1H2R1H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro X p h hd
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  omega

end W46P_Erdos396_R1H2R1H3R1H1R1H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 :=
  W46P_Erdos396_R1H2R1H3R1H1R1H2R1H2R1H1.sol
