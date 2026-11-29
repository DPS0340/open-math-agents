import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.H3

Credit: @DPS0340
-/

namespace ProofW13101R1H2R1H2R1H1R3H3R2H3

theorem h3 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H3 := by
  intro a; omega

end ProofW13101R1H2R1H2R1H1R3H3R2H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H3 :=
  ProofW13101R1H2R1H2R1H1R3H3R2H3.h3
