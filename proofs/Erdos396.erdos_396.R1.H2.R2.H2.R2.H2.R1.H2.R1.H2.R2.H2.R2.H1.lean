import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R2.H1

Credit: @DPS0340
-/

namespace W35P_Erdos396_R1H2R2H2R2H2R1H2R1H2R2H2R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro a b ha hb h
  rw [← Nat.factorization_le_iff_dvd ha.ne' hb.ne']
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end W35P_Erdos396_R1H2R2H2R2H2R1H2R1H2R2H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 :=
  W35P_Erdos396_R1H2R2H2R2H2R1H2R1H2R2H2R2H1.sol
