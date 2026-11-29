import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R1.H3

Credit: @DPS0340
-/

namespace W71P_Erdos396_R1H2R1H2R1H2R2H2R1H3

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro t i hi
  have hi18 : i < 18 := Finset.mem_range.mp hi
  have hdiv : 649 ≤ (2431 * Nat.factorial 18) / (i + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hmul : 649 * (i + 1) ≤ 649 * 18 := Nat.mul_le_mul_left 649 (by omega)
    have hval : 649 * 18 ≤ 2431 * Nat.factorial 18 := by decide
    omega
  have hmul : 649 ≤ (2431 * Nat.factorial 18) / (i + 1) * (t + 1) :=
    hdiv.trans (Nat.le_mul_of_pos_right _ (by omega))
  omega

end W71P_Erdos396_R1H2R1H2R1H2R2H2R1H3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H3 :=
  W71P_Erdos396_R1H2R1H2R1H2R2H2R1H3.sol
