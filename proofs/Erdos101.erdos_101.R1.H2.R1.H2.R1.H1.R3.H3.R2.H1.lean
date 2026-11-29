import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.H1

Credit: @DPS0340
-/

namespace ProofW13101R1H2R1H2R1H1R3H3R2H1

theorem h1 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H1 := by
  intro a b; omega

end ProofW13101R1H2R1H2R1H1R3H3R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H1 :=
  ProofW13101R1H2R1H2R1H1R3H3R2H1.h1
