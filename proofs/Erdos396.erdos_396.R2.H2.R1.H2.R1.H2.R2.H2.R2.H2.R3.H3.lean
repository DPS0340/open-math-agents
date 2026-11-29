import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3.H3

Credit: @DPS0340
-/

namespace W79P_Erdos396_R2H2R1H2R1H2R2H2R2H2R3H3

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H3 := by
  intro c p j hp hlt
  have hpos : 0 < p ^ j := pow_pos hp j
  by_contra hlt2
  have h2mod : 2 * (c % p ^ j) < p ^ j := by omega
  have h2c : 2 * c = p ^ j * (2 * (c / p ^ j)) + 2 * (c % p ^ j) := by
    have := Nat.div_add_mod c (p ^ j); linarith
  have hdiv : (2 * c) / p ^ j = 2 * (c / p ^ j) := by
    rw [h2c, Nat.mul_add_div hpos, Nat.div_eq_of_lt h2mod, add_zero]
  omega

end W79P_Erdos396_R2H2R1H2R1H2R2H2R2H2R3H3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H3 :=
  W79P_Erdos396_R2H2R1H2R1H2R2H2R2H2R3H3.sol
