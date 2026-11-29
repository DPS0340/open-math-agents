import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H2.R1.H1.R2.H1

Credit: @DPS0340
-/

namespace W25P_Erdos101_R1H1R1H1R1H2R2H2R1H1R2H1

theorem sol : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]

end W25P_Erdos101_R1H1R1H1R1H2R2H2R1H1R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2.H1 :=
  W25P_Erdos101_R1H1R1H1R1H2R2H2R1H1R2H1.sol
