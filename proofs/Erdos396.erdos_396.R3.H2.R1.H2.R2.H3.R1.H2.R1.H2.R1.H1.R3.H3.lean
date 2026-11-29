import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R3.H3

Credit: @DPS0340
-/

namespace W81P_Erdos396_R3H2R1H2R2H3R1H2R1H2R1H1R3H3

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro B k u hk hkB
  have h2le : 2 ≤ B.factorial := by
    have h2B : 2 ≤ B := by omega
    calc 2 = Nat.factorial 2 := by decide
      _ ≤ B.factorial := Nat.factorial_le h2B
  have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (k + 1) ≤ B.factorial ^ (k + 1) := Nat.pow_le_pow_left h2le (k + 1)
  have h3 : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos u)
  omega

end W81P_Erdos396_R3H2R1H2R2H3R1H2R1H2R1H1R3H3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H3 :=
  W81P_Erdos396_R3H2R1H2R2H3R1H2R1H2R1H1R3H3.sol
