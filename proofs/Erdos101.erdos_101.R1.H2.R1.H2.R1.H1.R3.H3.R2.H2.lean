import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.H2

Credit: @DPS0340
-/

namespace ProofW13101R1H2R1H2R1H1R3H3R2H2

theorem h2 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H2 := by
  intro a b; ring

end ProofW13101R1H2R1H2R1H1R3H3R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H2 :=
  ProofW13101R1H2R1H2R1H1R3H3R2H2.h2
