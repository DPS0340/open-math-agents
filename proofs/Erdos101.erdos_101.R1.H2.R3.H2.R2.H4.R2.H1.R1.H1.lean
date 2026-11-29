import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2_H1_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R2.H1.R1.H1

Credit: @DPS0340
-/

namespace W23P_Erdos101_R1H2R3H2R2H4R2H1R1H1

theorem sol : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2_H1_R1.H1 := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]

end W23P_Erdos101_R1H2R3H2R2H4R2H1R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2_H1_R1.H1 :=
  W23P_Erdos101_R1H2R3H2R2H4R2H1R1H1.sol
