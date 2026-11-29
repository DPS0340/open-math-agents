import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H3.R2.H1

Credit: @DPS0340
-/

namespace W16P_R1H1R3H2R1H2R1H3R2H1

open EuclideanGeometry
open scoped Classical

theorem sol : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2.H1 := by
  intro W f h3
  calc W.card = ∑ L ∈ W.image f, (W.filter (fun p => f p = L)).card :=
        Finset.card_eq_sum_card_image f W
    _ ≤ ∑ _L ∈ W.image f, 3 := Finset.sum_le_sum h3
    _ = 3 * (W.image f).card := by simp [mul_comm]

end W16P_R1H1R3H2R1H2R1H3R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2.H1 :=
  W16P_R1H1R3H2R1H2R1H3R2H1.sol
