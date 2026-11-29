import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W78P_Erdos396_R2H2R1H2R1H2R2H2R2H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H1 := by
  intro n p i h
  subst h
  by_cases hp : p = 0
  · simp [hp]
  · have h1 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    have h2 : n - n % p = p * (n / p) := by omega
    rw [h2, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]

end W78P_Erdos396_R2H2R1H2R1H2R2H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H1 :=
  W78P_Erdos396_R2H2R1H2R1H2R2H2R2H2R3H1.sol
