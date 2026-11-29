import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R2.H1

Credit: @DPS0340
-/

namespace W59P_Erdos396_R1H2R1H3R3H1R3H3R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R2.H1 := by
  intro m hm hfac
  rw [← Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_pos m).ne']
  intro p
  by_cases hp : p.Prime
  · exact hfac p hp
  · simp [Nat.factorization_eq_zero_of_not_prime m hp]

end W59P_Erdos396_R1H2R1H3R3H1R3H3R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R2.H1 :=
  W59P_Erdos396_R1H2R1H3R3H1R3H3R2H1.sol
